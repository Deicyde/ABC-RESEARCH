import AbcResearch.Slab.RationalConeAndArbitrarySplitSharpAbc

/-!
# 모듈 124: 다중-광선 $(D, N)$-유리원뿔 + 임의 분할 + 아르키메데스 교량(Archimedean-Bridge) 돌파 (`MultiConeArbitrarySplitAndArchimedeanBridgeAbc`)

모듈 120–123의 원시 기저 무-$n^n$ Baker 엔진 및 $(D, N)$-유리원뿔 부치 붕괴 위에,
**세 가지 새로운 구조적 돌파**를 정형화한다 (`sorry`, `admit`, 커스텀 `axiom` 0개):

1. **다중-광선 $(D, N)$-유리원뿔 붕괴 (`c_exp_arch_gap_multiCone_subpoly`, `c_exp_padic_per_prime_multiCone_subpoly`)**:
   임의의 $K$개 미지 지수 척도 $e_0, \dots, e_{K-1} \ge 1$ (소수 앵커 불필요!)와 임의의 소인수 부분집합 $S_{\mathrm{small}}$에 대해,
   $S_{\mathrm{small}}$ 바깥에서 $\exists i,\, D \cdot v_p = j \cdot e_i$ ($1 \le j \le N$)를 만족하는 **모든** 소수를
   `Fin.find`로 $K$개 서로소 광선으로 분할하여 **단 $2K + 2$개의 서로소 원시 기저**로 붕괴시킨다!
2. **아르키메데스 교량(Archimedean-Bridge) 단면 붕괴 주정리 (`unconditional_archimedean_bridge_one_side_collapse_abc`)**:
   세 항 $a + b = c$ 중 **단 한 변 $z$**만 $p$-진 Baker로 제어하고 나머지 두 변 $(x, y)$는 **아르키메데스 Baker 교량**으로
   $\log c \le \log z + \mathrm{ArchBaker}(x, y)$로 연결!
   → **비대칭 다중거듭제곱 Fermat–Catalan** $A \prod_{i=1}^{K_1} x_i^{p_i} + B \prod_{j=1}^{K_2} y_j^{q_j} = C z^r$ ($2 \mid z$) 및
   **단면 $P_0$-평활 다중거듭제곱 `abc`**에 대해 **모든 지수 $p_i, q_j, r_k$에 무관하고 지수적 근기항이 0인 순수 다항로그 상계** 달성!
3. **전역 다중-앵커 $(D, N)$-유리원뿔 + 임의 분할 4중 무비용 흡수 주정리 (`unconditional_global_multiAnchor_rational_cone_split_sharp_subpoly_abc`)**:
   모듈 119를 지수적으로 격파하고 모듈 123을 엄격 일반화:
   $M_{\mathrm{small}}$, $\mathrm{multiConeWeight}(K, N, R)$, $K \cdot Q_{\mathrm{anc}}$, $\log(D + 2)$ 네 척도 모두
   $B_{\mathrm{sm}}(R_{\mathrm{rem}})$ 이하에서 **100% 무비용 흡수**!
-/

namespace AbcResearch

open Nat Finset BigOperators
open scoped Classical

/-! ## Section 1: 다중-광선 $(D, N)$-유리원뿔 분해 및 원시 기저 Baker 엔진 -/

section MultiConeBasis

private lemma log_three_ge_one_m124 : (1 : ℝ) ≤ Real.log 3 := by
  have h : Real.exp 1 ≤ (3 : ℝ) := by linarith only [Real.exp_one_lt_d9]
  have h1 := Real.log_le_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at h1

private lemma log_two_ge_half_m124 : (1 : ℝ) / 2 ≤ Real.log 2 := by
  linarith only [Real.log_two_gt_d9]

private lemma log_two_le_one_m124 : Real.log 2 ≤ 1 := by
  linarith only [Real.log_two_lt_d9]

private lemma log_add_two_nonneg_m124 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.log (x + 2) :=
  Real.log_nonneg (by linarith only [hx])

private lemma log2R_gt_one_m124 (x : ℝ) : 1 < log2R x := by
  unfold log2R
  have h : Real.exp 1 < max 3 (Real.log x) :=
    lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) (le_max_left 3 _)
  have := Real.log_lt_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at this

private lemma log3R_gt_one_m124 (x : ℝ) : 1 < log3R x := by
  unfold log3R
  have h : Real.exp 1 < max 3 (log2R x) :=
    lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) (le_max_left 3 _)
  have := Real.log_lt_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at this

private lemma log2R_mono_m124 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2R x ≤ log2R y := by
  unfold log2R
  exact Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left 3 _))
    (max_le_max_left 3 (Real.log_le_log hx hxy))

private lemma log3R_mono_m124 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log3R x ≤ log3R y := by
  unfold log3R
  exact Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left 3 _))
    (max_le_max_left 3 (log2R_mono_m124 hx hxy))

private lemma prime_dvd_finset_prod_m124 {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hpi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma int_add_dvd_pow_add_pow_of_odd_m124 (x y : ℤ) {D : ℕ} (hodd : Odd D) :
    (x + y) ∣ (x ^ D + y ^ D) := by
  have h1 := sub_dvd_pow_sub_pow x (-y) D
  rw [sub_neg_eq_add, hodd.neg_pow, sub_neg_eq_add] at h1
  exact h1

private lemma int_add_dvd_pow_sub_pow_of_even_m124 (x y : ℤ) {D : ℕ} (heven : Even D) :
    (x + y) ∣ (x ^ D - y ^ D) := by
  rcases heven with ⟨k, rfl⟩
  have hsq : x ^ (k + k) - y ^ (k + k) = (x ^ 2) ^ k - (y ^ 2) ^ k := by
    rw [← pow_mul, ← pow_mul, two_mul]
  rw [hsq]
  exact dvd_trans ⟨x - y, by ring⟩ (sub_dvd_pow_sub_pow (x ^ 2) (y ^ 2) k)

/-- 2-분할 로그-거듭제곱 부등식: `(log(a + b + 2))^(4*(a + b)) ≤ (log(2*a + 2))^(8*a) * (log(2*b + 2))^(8*b)`. -/
private lemma log_add_pow_split_m124 (a b : ℕ) :
    (Real.log (((a + b : ℕ) : ℝ) + 2)) ^ (4 * (a + b)) ≤
      (Real.log (2 * (a : ℝ) + 2)) ^ (8 * a) * (Real.log (2 * (b : ℝ) + 2)) ^ (8 * b) := by
  have hlog2a_ge1 : (1 : ℝ) ≤ (Real.log (2 * (a : ℝ) + 2)) ^ (8 * a) := by
    by_cases ha : a = 0
    · subst ha; simp
    · have hge3 : (3 : ℝ) ≤ 2 * (a : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ 2 * a + 2)
      exact one_le_pow₀ (le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) hge3))
  have hlog2b_ge1 : (1 : ℝ) ≤ (Real.log (2 * (b : ℝ) + 2)) ^ (8 * b) := by
    by_cases hb : b = 0
    · subst hb; simp
    · have hge3 : (3 : ℝ) ≤ 2 * (b : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ 2 * b + 2)
      exact one_le_pow₀ (le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) hge3))
  by_cases hab : a ≤ b
  · by_cases hb : b = 0
    · have ha : a = 0 := by omega
      subst ha hb; simp
    · have hbase_ge1 : 1 ≤ Real.log (2 * (b : ℝ) + 2) :=
        le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ 2 * b + 2)))
      have hlog_le : Real.log (((a + b : ℕ) : ℝ) + 2) ≤ Real.log (2 * (b : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by push_cast; linarith [show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast hab])
      have h1 : (Real.log (((a + b : ℕ) : ℝ) + 2)) ^ (4 * (a + b)) ≤ (Real.log (2 * (b : ℝ) + 2)) ^ (4 * (a + b)) :=
        pow_le_pow_left₀ (log_add_two_nonneg_m124 (Nat.cast_nonneg _)) hlog_le _
      have h2 : (Real.log (2 * (b : ℝ) + 2)) ^ (4 * (a + b)) ≤ (Real.log (2 * (b : ℝ) + 2)) ^ (8 * b) :=
        pow_le_pow_right₀ hbase_ge1 (by omega)
      exact le_trans (le_trans h1 h2) (le_mul_of_one_le_left (by positivity) hlog2a_ge1)
  · push Not at hab
    have hbase_ge1 : 1 ≤ Real.log (2 * (a : ℝ) + 2) :=
      le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ 2 * a + 2)))
    have hlog_le : Real.log (((a + b : ℕ) : ℝ) + 2) ≤ Real.log (2 * (a : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by push_cast; linarith [show (b : ℝ) ≤ (a : ℝ) by exact_mod_cast (by omega : b ≤ a)])
    have h1 : (Real.log (((a + b : ℕ) : ℝ) + 2)) ^ (4 * (a + b)) ≤ (Real.log (2 * (a : ℝ) + 2)) ^ (4 * (a + b)) :=
      pow_le_pow_left₀ (log_add_two_nonneg_m124 (Nat.cast_nonneg _)) hlog_le _
    have h2 : (Real.log (2 * (a : ℝ) + 2)) ^ (4 * (a + b)) ≤ (Real.log (2 * (a : ℝ) + 2)) ^ (8 * a) :=
      pow_le_pow_right₀ hbase_ge1 (by omega)
    exact le_trans (le_trans h1 h2) (le_mul_of_one_le_right (by positivity) hlog2b_ge1)

private lemma card_primeFactors_le_four_log_div_log2_m124 {m R : ℕ}
    (hL3 : 3 ≤ Real.log (R : ℝ)) (hrad : rad m ≤ R) :
    (m.primeFactors.card : ℝ) ≤ 4 * Real.log (R : ℝ) / log2R (R : ℝ) := by
  set L : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := log2R (R : ℝ)
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_pos : 0 < L2 := by linarith only [log2R_gt_one_m124 (R : ℝ)]
  have hrad_pos : (0 : ℝ) < (rad m : ℝ) := by
    exact_mod_cast (show 0 < rad m by unfold rad; exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hlog_rad_le : Real.log (rad m : ℝ) ≤ L := Real.log_le_log hrad_pos (by exact_mod_cast hrad)
  have hsum_log : ∑ p ∈ m.primeFactors, Real.log (p : ℝ) ≤ L := by
    have hlog_prod : Real.log (rad m : ℝ) = ∑ p ∈ m.primeFactors, Real.log (p : ℝ) := by
      unfold rad; rw [Nat.cast_prod, Real.log_prod]
      intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    linarith only [hlog_rad_le, hlog_prod]
  set s_lo : Finset ℕ := m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt L)
  set s_hi : Finset ℕ := m.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt L)
  have hcard_split : m.primeFactors.card = s_lo.card + s_hi.card := by
    have hdisj : Disjoint s_lo s_hi := Finset.disjoint_left.mpr fun p hp1 hp2 =>
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    dsimp only [s_lo, s_hi]; rw [Finset.filter_union_filter_not_eq]
  have hlo_le : (s_lo.card : ℝ) ≤ Real.sqrt L := by
    have hsub : s_lo ⊆ Finset.Icc (1 : ℕ) ⌊Real.sqrt L⌋₊ := fun p hp => by
      have h1 := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors h1.1).pos, Nat.le_floor h1.2⟩
    have hcard : s_lo.card ≤ ⌊Real.sqrt L⌋₊ := by simpa [Nat.card_Icc] using Finset.card_le_card hsub
    exact le_trans (by exact_mod_cast hcard) (Nat.floor_le (Real.sqrt_nonneg L))
  have hhi_le : (s_hi.card : ℝ) * (L2 / 2) ≤ L := by
    have h1 : (s_hi.card : ℝ) * (L2 / 2) ≤ ∑ p ∈ s_hi, Real.log (p : ℝ) := by
      calc (s_hi.card : ℝ) * (L2 / 2) = ∑ _p ∈ s_hi, (L2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ s_hi, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hgt : Real.sqrt L < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
          have hlog := Real.log_le_log (Real.sqrt_pos.mpr hL_pos) hgt.le
          rwa [Real.log_sqrt hL_pos.le, ← hL2_eq] at hlog
    have h2 : ∑ p ∈ s_hi, Real.log (p : ℝ) ≤ ∑ p ∈ m.primeFactors, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log (p : ℝ)) (Finset.filter_subset _ _) fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    linarith only [h1, h2, hsum_log]
  have hhi_div : (s_hi.card : ℝ) ≤ 2 * L / L2 := by rw [le_div_iff₀ hL2_pos]; linarith only [hhi_le]
  have hsqrt_le : Real.sqrt L ≤ 2 * L / L2 := by
    rw [le_div_iff₀ hL2_pos]
    have hlog_sq : L2 ≤ 2 * Real.sqrt L := by
      rw [hL2_eq]
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
      rw [Real.log_sqrt hL_pos.le] at h; linarith only [h]
    have hmul := mul_le_mul_of_nonneg_left hlog_sq (Real.sqrt_nonneg L)
    rw [show Real.sqrt L * (2 * Real.sqrt L) = 2 * (Real.sqrt L * Real.sqrt L) by ring,
        Real.mul_self_sqrt hL_pos.le] at hmul
    exact hmul
  have hcast : (m.primeFactors.card : ℝ) = (s_lo.card : ℝ) + (s_hi.card : ℝ) := by exact_mod_cast hcard_split
  linarith only [hcast, hlo_le, hhi_div, hsqrt_le, show 2 * L / L2 + 2 * L / L2 = 4 * L / L2 by ring]

private lemma prod_log_primes_subpoly_m124 {s : Finset ℕ} {R : ℕ}
    (hL3 : 3 ≤ Real.log (R : ℝ)) (hs_pr : ∀ p ∈ s, p.Prime) (hprod_le : (∏ p ∈ s, p) ≤ R) :
    ∏ p ∈ s, Real.log (p : ℝ) ≤ Real.exp (2000 * (Real.log (R : ℝ) * log3R (R : ℝ) / log2R (R : ℝ))) := by
  set L : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := log2R (R : ℝ)
  set L3 : ℝ := log3R (R : ℝ)
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_gt1 : 1 < L2 := log2R_gt_one_m124 (R : ℝ)
  have hL3_gt1 : 1 < L3 := log3R_gt_one_m124 (R : ℝ)
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  by_cases hs0 : s.card = 0
  · rw [Finset.card_eq_zero.mp hs0, Finset.prod_empty]; exact Real.one_le_exp (by positivity)
  have hm_pos : 1 ≤ ∏ p ∈ s, p :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp => (hs_pr p hp).pos).ne'
  have hpf : (∏ p ∈ s, p).primeFactors = s := by
    ext p; simp only [Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_m124 hp hdvd
      rwa [(Nat.prime_dvd_prime_iff_eq hp (hs_pr q hq)).mp hqp]
    · intro hp; exact ⟨hs_pr p hp, Finset.dvd_prod_of_mem id hp, by omega⟩
  have hrad_eq : rad (∏ p ∈ s, p) = ∏ p ∈ s, p := by unfold rad; rw [hpf]
  have hcard_le : (s.card : ℝ) ≤ 4 * L / L2 := by
    have h1 := card_primeFactors_le_four_log_div_log2_m124 hL3 (by rw [hrad_eq]; exact hprod_le)
    rwa [hpf] at h1
  have hsum_log : ∑ p ∈ s, Real.log (p : ℝ) ≤ L := by
    have hlog_prod : Real.log ((∏ p ∈ s, p : ℕ) : ℝ) = ∑ p ∈ s, Real.log (p : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp; exact_mod_cast (hs_pr p hp).ne_zero
    rw [← hlog_prod]
    exact Real.log_le_log (by exact_mod_cast hm_pos) (by exact_mod_cast hprod_le)
  have hprod_pos : 0 < ∏ p ∈ s, Real.log (p : ℝ) :=
    Finset.prod_pos fun p hp => Real.log_pos (by exact_mod_cast (hs_pr p hp).one_lt)
  rw [← Real.log_le_iff_le_exp hprod_pos, Real.log_prod (fun p hp => (Real.log_pos (by exact_mod_cast (hs_pr p hp).one_lt)).ne')]
  have hk_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs0
  by_cases hsmall : (s.card : ℝ) ≤ L / (L2 ^ (2 : ℕ))
  · have hterm : ∀ p ∈ s, Real.log (Real.log (p : ℝ)) ≤ L2 := fun p hp => by
      have hp_le_nat : p ≤ R := le_trans (Nat.le_of_dvd hm_pos (Finset.dvd_prod_of_mem id hp)) hprod_le
      have hlogp_le : Real.log (p : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast (hs_pr p hp).pos) (by exact_mod_cast hp_le_nat)
      rw [hL2_eq]; exact Real.log_le_log (Real.log_pos (by exact_mod_cast (hs_pr p hp).one_lt)) hlogp_le
    have hsum1 : ∑ p ∈ s, Real.log (Real.log (p : ℝ)) ≤ (s.card : ℝ) * L2 := by
      calc ∑ p ∈ s, Real.log (Real.log (p : ℝ)) ≤ ∑ _p ∈ s, L2 := Finset.sum_le_sum hterm
        _ = (s.card : ℝ) * L2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_right hsmall (by linarith only [hL2_gt1])
    have hsimp : L / L2 ^ (2 : ℕ) * L2 = L / L2 := by field_simp [(by linarith only [hL2_gt1] : L2 ≠ 0)]
    have hfin : L / L2 ≤ 2000 * (L * L3 / L2) := by
      have hpos_div : 0 < L / L2 := div_pos hL_pos (by linarith only [hL2_gt1])
      have h1 : 1 ≤ 2000 * L3 := by linarith only [hL3_gt1]
      nlinarith only [hpos_div, h1, show (L / L2) * (2000 * L3) = 2000 * (L * L3 / L2) by ring]
    linarith only [hsum1, hmul, hsimp, hfin]
  · push Not at hsmall
    set avg : ℝ := L / (s.card : ℝ)
    have havg_pos : 0 < avg := div_pos hL_pos hk_pos
    have havg_le : avg ≤ L2 ^ (2 : ℕ) := by
      dsimp only [avg]; rw [div_le_iff₀ hk_pos]
      have h1 := (div_lt_iff₀ (pow_pos (by linarith only [hL2_gt1]) 2)).mp hsmall
      linarith only [h1]
    have hsum_jensen : ∑ p ∈ s, Real.log (Real.log (p : ℝ)) ≤ (s.card : ℝ) * Real.log avg := by
      have hstep : ∀ p ∈ s, Real.log (Real.log (p : ℝ)) ≤ Real.log avg + (Real.log (p : ℝ) / avg - 1) := fun p hp => by
        have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (hs_pr p hp).one_lt)
        have h1 := Real.log_le_sub_one_of_pos (div_pos hlp havg_pos)
        rw [Real.log_div hlp.ne' havg_pos.ne'] at h1; linarith only [h1]
      calc ∑ p ∈ s, Real.log (Real.log (p : ℝ))
          ≤ ∑ p ∈ s, (Real.log avg + (Real.log (p : ℝ) / avg - 1)) := Finset.sum_le_sum hstep
        _ = (s.card : ℝ) * Real.log avg + ((∑ p ∈ s, Real.log (p : ℝ)) / avg - (s.card : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
                nsmul_eq_mul, nsmul_eq_mul, mul_one, ← Finset.sum_div]
        _ ≤ (s.card : ℝ) * Real.log avg + (L / avg - (s.card : ℝ)) := by gcongr
        _ = (s.card : ℝ) * Real.log avg := by
            have hLa : L / avg = (s.card : ℝ) := by dsimp only [avg]; field_simp [hL_pos.ne', hk_pos.ne']
            linarith only [hLa]
    have hlog_avg : Real.log avg ≤ 2 * L3 := by
      have h1 := Real.log_le_log havg_pos havg_le
      rw [Real.log_pow] at h1; push_cast at h1
      have h2 : Real.log L2 ≤ L3 := by dsimp only [L3]; unfold log3R; exact Real.log_le_log (by linarith only [hL2_gt1]) (le_max_right 3 L2)
      linarith only [h1, h2]
    have hmul : (s.card : ℝ) * Real.log avg ≤ (4 * L / L2) * (2 * L3) := by
      by_cases hneg : Real.log avg ≤ 0
      · have h1 : (s.card : ℝ) * Real.log avg ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk_pos.le hneg
        have h2 : 0 ≤ (4 * L / L2) * (2 * L3) := by positivity
        linarith only [h1, h2]
      · push Not at hneg; exact mul_le_mul hcard_le hlog_avg hneg.le (by positivity)
    have hfin : (4 * L / L2) * (2 * L3) ≤ 2000 * (L * L3 / L2) := by
      have hpos : 0 < L * L3 / L2 := by positivity
      linarith only [hpos, show (4 * L / L2) * (2 * L3) = 8 * (L * L3 / L2) by ring]
    linarith only [hsum_jensen, hmul, hfin]

private lemma E_sub_le_two_L_m124 {R_rem : ℕ} (hL3 : 3 ≤ Real.log (R_rem : ℝ)) :
    Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ) ≤ 2 * Real.log (R_rem : ℝ) := by
  set L : ℝ := Real.log (R_rem : ℝ)
  set L2 : ℝ := log2R (R_rem : ℝ)
  set L3 : ℝ := log3R (R_rem : ℝ)
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_gt1 : 1 < L2 := log2R_gt_one_m124 (R_rem : ℝ)
  have hL3_le : L3 ≤ 2 * L2 := by
    dsimp only [L3]; unfold log3R
    have hmax : max 3 L2 ≤ 3 * L2 := max_le (by linarith only [hL2_gt1]) (by linarith only [hL2_gt1])
    have h1 := Real.log_le_log (by positivity) hmax
    rw [Real.log_mul (by norm_num) (by linarith only [hL2_gt1])] at h1
    have hlog3 : Real.log 3 ≤ 1.15 := by
      have : (3 : ℝ) ≤ Real.exp 1.15 := by
        have he1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have he2 : (1.15 : ℝ) ≤ Real.exp 0.15 := by linarith only [Real.add_one_le_exp (0.15 : ℝ)]
        have hmul : Real.exp 1.15 = Real.exp 1 * Real.exp 0.15 := by rw [← Real.exp_add]; norm_num
        nlinarith only [he1, he2, hmul]
      have h' := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at h'
    have hlogL2 : Real.log L2 ≤ L2 - 1 := Real.log_le_sub_one_of_pos (by linarith only [hL2_gt1])
    linarith only [h1, hlog3, hlogL2, hL2_gt1]
  have hdiv : L3 / L2 ≤ 2 := (div_le_iff₀ (by linarith only [hL2_gt1])).mpr hL3_le
  have hmul := mul_le_mul_of_nonneg_left hdiv hL_pos.le
  linarith only [hmul, show L * (L3 / L2) = L * L3 / L2 by ring]

/-- 다중-광선 `(D, N)`-유리원뿔 조건: `∃ i : Fin K, inRatCone D N (e i) m p`. -/
def inMultiRatCone (D N : ℕ) {K : ℕ} (e : Fin K → ℕ) (m p : ℕ) : Prop :=
  ∃ i : Fin K, inRatCone D N (e i) m p

/-- 다중-광선 소속 정준 인덱스 (`Classical.choose`로 서로소 광선 분할 보장!). -/
noncomputable def multiConeIdx (D N : ℕ) {K : ℕ} (e : Fin K → ℕ) (m p : ℕ) : Option (Fin K) :=
  if h : ∃ i : Fin K, inRatCone D N (e i) m p then some (Classical.choose h) else none

/-- `i`-번째 유리원뿔 광선에 속하는 소인수 집합 (서로 다른 `i ≠ j`에 대해 자동으로 서로소!). -/
noncomputable def multiConeRay (S_small : Finset ℕ) (D N : ℕ) {K : ℕ} (e : Fin K → ℕ) (m : ℕ) (i : Fin K) : Finset ℕ :=
  m.primeFactors.filter (fun p => p ∉ S_small ∧ multiConeIdx D N e m p = some i)

/-- 전체 다중-유리원뿔 소인수 집합 (`S_small` 바깥). -/
noncomputable def multiConePrimes (S_small : Finset ℕ) (D N : ℕ) {K : ℕ} (e : Fin K → ℕ) (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => p ∉ S_small ∧ inMultiRatCone D N e m p)

/-- 잔여 소인수 집합 (`S_small`에도 없고 어떤 유리원뿔 광선에도 없는 소인수). -/
noncomputable def multiConeRemPrimes (S_small : Finset ℕ) (D N : ℕ) {K : ℕ} (e : Fin K → ℕ) (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => p ∉ S_small ∧ ¬ inMultiRatCone D N e m p)

/-- 잔여 근기 `R_rem = ∏_{p ∈ multiConeRemPrimes} p`. -/
noncomputable def multiConeRemRad (S_small : Finset ℕ) (D N : ℕ) {K : ℕ} (e : Fin K → ℕ) (m : ℕ) : ℕ :=
  ∏ p ∈ multiConeRemPrimes S_small D N e m, p

/-- `i`-번째 광선 붕괴 기저 `U_i = ∏_{p ∈ multiConeRay ... i} p^{(D * v_p(m)) / e_i}`!
    핵심 항등식: `U_i ^ (e i) = (∏_{p ∈ multiConeRay ... i} p^{v_p(m)}) ^ D`! -/
noncomputable def multiConeRayBase (S_small : Finset ℕ) (D N : ℕ) {K : ℕ} (e : Fin K → ℕ) (m : ℕ) (i : Fin K) : ℕ :=
  ∏ p ∈ multiConeRay S_small D N e m i, p ^ ((D * m.factorization p) / (e i))

/-- 한 항 `m`에 대한 광선 원시 기저 집합 (`≤ K`개). -/
noncomputable def multiConeRayPrimSet (S_small : Finset ℕ) (D N : ℕ) {K : ℕ} (e : Fin K → ℕ) (m : ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun i : Fin K => 2 ≤ multiConeRayBase S_small D N e m i)).image
    (fun i : Fin K => primBase (multiConeRayBase S_small D N e m i))

/-- 다중-광선 + `S_small` 통합 원시 기저 (`n ≤ |rem| + 2*K + 2`!). -/
noncomputable def multiConeBasis (S_small : Finset ℕ) (D N : ℕ) {K : ℕ} (e : Fin K → ℕ) (x y : ℕ) : Finset ℕ :=
  (multiConeRemPrimes S_small D N e (x * y)) ∪
  (if 2 ≤ coneSmallPart S_small x then {primBase (coneSmallPart S_small x)} else ∅) ∪
  (if 2 ≤ coneSmallPart S_small y then {primBase (coneSmallPart S_small y)} else ∅) ∪
  (multiConeRayPrimSet S_small D N e x) ∪
  (multiConeRayPrimSet S_small D N e y)

/-- `multiConeBasis` 위에서 `x ^ D`를 표현하는 지수 함수! -/
noncomputable def multiConeExp (S_small : Finset ℕ) (D N : ℕ) {K : ℕ} (e : Fin K → ℕ) (x q : ℕ) : ℕ :=
  if q ∈ multiConeRemPrimes S_small D N e x then D * x.factorization q
  else if 2 ≤ coneSmallPart S_small x ∧ q = primBase (coneSmallPart S_small x) then
    D * primExp (coneSmallPart S_small x)
  else if h : ∃ i : Fin K,
      2 ≤ multiConeRayBase S_small D N e x i ∧ q = primBase (multiConeRayBase S_small D N e x i) then
    (e (Classical.choose h)) * primExp (multiConeRayBase S_small D N e x (Classical.choose h))
  else 0

/-- 다중-광선 복잡도 가중치 `M_cone(K, N, R) = (2^15)^(60*K + 60) * (log(4*K + 6))^(16*K + 16) * (N * log(R + 2) + 2)^(2*K + 1)`. -/
noncomputable def multiConeWeight (K N R : ℕ) : ℝ :=
  ((2 : ℝ) ^ (15 : ℕ)) ^ (60 * K + 60) * (Real.log (4 * (K : ℝ) + 6)) ^ (16 * K + 16) *
    ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) ^ (2 * K + 1)

lemma multiConeWeight_ge_two (K N R : ℕ) : 2 ≤ multiConeWeight K N R := by
  unfold multiConeWeight
  have h15 : (2 : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) := by norm_num
  have h1 : (2 : ℝ) ≤ ((2 : ℝ) ^ (15 : ℕ)) ^ (60 * K + 60) :=
    le_trans h15 (le_self_pow₀ (by linarith only [h15]) (by omega))
  have h2 : 1 ≤ (Real.log (4 * (K : ℝ) + 6)) ^ (16 * K + 16) :=
    one_le_pow₀ (le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) K])))
  have h3 : 1 ≤ ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) ^ (2 * K + 1) := by
    have hnn : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m124 (Nat.cast_nonneg R))
    exact one_le_pow₀ (by linarith only [hnn])
  have h23 : 1 ≤ (Real.log (4 * (K : ℝ) + 6)) ^ (16 * K + 16) * ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) ^ (2 * K + 1) :=
    one_le_mul_of_one_le_of_one_le h2 h3
  rw [mul_assoc]; exact le_trans h1 (le_mul_of_one_le_right (by positivity) h23)

lemma cone_log_le_multiConeWeight (K N R : ℕ) :
    (N : ℝ) * Real.log ((R : ℝ) + 2) + 2 ≤ multiConeWeight K N R := by
  unfold multiConeWeight
  have h15 : (1 : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) := by norm_num
  have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (15 : ℕ)) ^ (60 * K + 60) := one_le_pow₀ h15
  have h2 : (1 : ℝ) ≤ (Real.log (4 * (K : ℝ) + 6)) ^ (16 * K + 16) :=
    one_le_pow₀ (le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) K])))
  have hLcn_ge2 : 2 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) + 2 := by
    have hnn : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m124 (Nat.cast_nonneg R))
    linarith only [hnn]
  have h3 : (N : ℝ) * Real.log ((R : ℝ) + 2) + 2 ≤ ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) ^ (2 * K + 1) :=
    le_self_pow₀ (by linarith only [hLcn_ge2]) (by omega)
  have h12 : 1 ≤ ((2 : ℝ) ^ (15 : ℕ)) ^ (60 * K + 60) * (Real.log (4 * (K : ℝ) + 6)) ^ (16 * K + 16) :=
    one_le_mul_of_one_le_of_one_le h1 h2
  exact le_trans h3 (le_mul_of_one_le_left (pow_nonneg (by linarith only [hLcn_ge2]) _) h12)

lemma log_multiConeWeight_ge_K_terms (K N R : ℕ) :
    2 * (K : ℝ) + 2 * (K : ℝ) * Real.log (((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) + 2) ≤
      Real.log (multiConeWeight K N R + 2) := by
  set L_cn : ℝ := (N : ℝ) * Real.log ((R : ℝ) + 2) + 2
  have hLcn_ge2 : 2 ≤ L_cn := by
    have hnn : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m124 (Nat.cast_nonneg R))
    dsimp only [L_cn]; linarith only [hnn]
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := log_two_ge_half_m124
  have hlogLcn2 : Real.log (L_cn + 2) ≤ Real.log L_cn + 1 := by
    have h1 : L_cn + 2 ≤ 2 * L_cn := by linarith only [hLcn_ge2]
    have h := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by linarith only [hLcn_ge2])] at h
    linarith only [h, log_two_le_one_m124]
  have h1 : ((2 : ℝ) ^ (15 : ℕ)) ^ (60 * K + 60) * L_cn ^ (2 * K + 1) ≤ multiConeWeight K N R + 2 := by
    unfold multiConeWeight
    have hlogK_ge1 : 1 ≤ (Real.log (4 * (K : ℝ) + 6)) ^ (16 * K + 16) :=
      one_le_pow₀ (le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) K])))
    have hm := mul_le_mul_of_nonneg_left hlogK_ge1 (by positivity : 0 ≤ ((2 : ℝ) ^ (15 : ℕ)) ^ (60 * K + 60))
    have hm2 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ L_cn ^ (2 * K + 1))
    dsimp only [L_cn] at hm2 ⊢
    linarith only [hm2]
  have hlog := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hlogLcn_nn : 0 ≤ Real.log L_cn := Real.log_nonneg (by linarith only [hLcn_ge2])
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  nlinarith only [hlog, hlog2_ge, hlogLcn2, hlogLcn_nn, hK_nn]

lemma multiConeRemRad_pos (S_small : Finset ℕ) (D N : ℕ) {K : ℕ} (e : Fin K → ℕ) (m : ℕ) :
    1 ≤ multiConeRemRad S_small D N e m := by
  unfold multiConeRemRad
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne'

lemma multiConeRayBase_pos (S_small : Finset ℕ) (D N : ℕ) {K : ℕ} (e : Fin K → ℕ) (m : ℕ) (i : Fin K) :
    1 ≤ multiConeRayBase S_small D N e m i := by
  unfold multiConeRayBase
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _).ne'

lemma multiConeRay_inRatCone {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ} {m p : ℕ} {i : Fin K}
    (hp : p ∈ multiConeRay S_small D N e m i) : inRatCone D N (e i) m p := by
  have hfind : multiConeIdx D N e m p = some i := (Finset.mem_filter.mp hp).2.2
  unfold multiConeIdx at hfind
  split_ifs at hfind with hex
  have hi : Classical.choose hex = i := Option.some.inj hfind
  rw [← hi]; exact Classical.choose_spec hex

lemma multiConeRay_disjoint {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ} {m : ℕ} {i j : Fin K}
    (hij : i ≠ j) : Disjoint (multiConeRay S_small D N e m i) (multiConeRay S_small D N e m j) := by
  rw [Finset.disjoint_left]; intro p h1 h2
  have e1 := (Finset.mem_filter.mp h1).2.2
  have e2 := (Finset.mem_filter.mp h2).2.2
  rw [e1] at e2
  exact hij (Option.some.inj e2)

lemma multiConePrimes_eq_biUnion (S_small : Finset ℕ) (D N : ℕ) {K : ℕ} (e : Fin K → ℕ) (m : ℕ) :
    multiConePrimes S_small D N e m = Finset.univ.biUnion (multiConeRay S_small D N e m) := by
  ext p
  simp only [multiConePrimes, multiConeRay, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hpf, hns, hmc⟩
    have hmc' : ∃ i : Fin K, inRatCone D N (e i) m p := hmc
    exact ⟨Classical.choose hmc', hpf, hns, by unfold multiConeIdx; simp [hmc']⟩
  · rintro ⟨i, hpf, hns, hi⟩
    unfold multiConeIdx at hi
    split_ifs at hi with hex
    exact ⟨hpf, hns, hex⟩

lemma multiConeRayBase_pow_e {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ} {m : ℕ} (i : Fin K) :
    (multiConeRayBase S_small D N e m i) ^ (e i) =
      (∏ p ∈ multiConeRay S_small D N e m i, p ^ m.factorization p) ^ D := by
  unfold multiConeRayBase
  rw [← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← pow_mul, ← pow_mul]
  congr 1
  rcases multiConeRay_inRatCone hp with ⟨he0, j, _, _, hmul⟩
  rw [hmul, Nat.mul_div_cancel j (by omega)]
  linarith [hmul]

lemma multiConeRayBase_primeFactors_sub {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ} {m : ℕ} {i : Fin K} :
    (multiConeRayBase S_small D N e m i).primeFactors ⊆ multiConeRay S_small D N e m i := by
  intro p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ multiConeRayBase S_small D N e m i := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_m124 hpr hdvd
  have hqp' : p ∣ q := hpr.dvd_of_dvd_pow hqp
  have hqpr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  rwa [(Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hqp']

lemma multiConeRayBase_coprime_of_ne {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ} {m : ℕ} {i j : Fin K}
    (hij : i ≠ j) :
    (multiConeRayBase S_small D N e m i).Coprime (multiConeRayBase S_small D N e m j) := by
  refine coprime_of_primeFactors_disjoint (multiConeRayBase_pos _ _ _ _ _ _) (multiConeRayBase_pos _ _ _ _ _ _) ?_
  exact (multiConeRay_disjoint hij).mono multiConeRayBase_primeFactors_sub multiConeRayBase_primeFactors_sub

lemma multiConeRayBase_coprime_of_coprime {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ} {x y : ℕ}
    (hy : 1 ≤ y) (hcop : x.Coprime y) (i : Fin K) :
    (multiConeRayBase S_small D N e x i).Coprime y := by
  refine coprime_of_primeFactors_disjoint (multiConeRayBase_pos _ _ _ _ _ _) hy ?_
  rw [Finset.disjoint_left]; intro p hpx hpy
  have hp_pf : p ∈ x.primeFactors := (Finset.mem_filter.mp (multiConeRayBase_primeFactors_sub hpx)).1
  exact Finset.disjoint_left.mp (primeFactors_disjoint_of_coprime hcop) hp_pf hpy

lemma multiConeRayBase_coprime_small {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ} {m : ℕ} (i : Fin K) :
    (coneSmallPart S_small m).Coprime (multiConeRayBase S_small D N e m i) := by
  refine coprime_of_primeFactors_disjoint (coneSmallPart_pos _ _) (multiConeRayBase_pos _ _ _ _ _ _) ?_
  rw [Finset.disjoint_left]; intro p h1 h2
  exact (Finset.mem_filter.mp (multiConeRayBase_primeFactors_sub h2)).2.1
    (Finset.mem_filter.mp (coneSmallPart_primeFactors_sub h1)).2

lemma multiConeRemPrimes_mul_of_coprime {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ} {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    multiConeRemPrimes S_small D N e (x * y) =
      multiConeRemPrimes S_small D N e x ∪ multiConeRemPrimes S_small D N e y := by
  unfold multiConeRemPrimes
  ext p
  simp only [Finset.mem_filter, Finset.mem_union, hcop.primeFactors_mul]
  have hval_x : p ∈ x.primeFactors → (x * y).factorization p = x.factorization p := fun hpx => by
    have hpr := Nat.prime_of_mem_primeFactors hpx
    have hny : ¬ p ∣ y := fun h => hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpx) h)
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hny, add_zero]
  have hval_y : p ∈ y.primeFactors → (x * y).factorization p = y.factorization p := fun hpy => by
    have hpr := Nat.prime_of_mem_primeFactors hpy
    have hnx : ¬ p ∣ x := fun h => hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hpy))
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnx, zero_add]
  constructor
  · rintro ⟨hpx | hpy, hns, hnc⟩
    · left; refine ⟨hpx, hns, fun ⟨i, hi⟩ => hnc ⟨i, ?_⟩⟩
      unfold inRatCone at hi ⊢; rwa [hval_x hpx]
    · right; refine ⟨hpy, hns, fun ⟨i, hi⟩ => hnc ⟨i, ?_⟩⟩
      unfold inRatCone at hi ⊢; rwa [hval_y hpy]
  · rintro (⟨hpx, hns, hnc⟩ | ⟨hpy, hns, hnc⟩)
    · refine ⟨Or.inl hpx, hns, fun ⟨i, hi⟩ => hnc ⟨i, ?_⟩⟩
      unfold inRatCone at hi ⊢; rwa [hval_x hpx] at hi
    · refine ⟨Or.inr hpy, hns, fun ⟨i, hi⟩ => hnc ⟨i, ?_⟩⟩
      unfold inRatCone at hi ⊢; rwa [hval_y hpy] at hi

lemma multiConeRemRad_le_of_coprime_left {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ} {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    multiConeRemRad S_small D N e x ≤ multiConeRemRad S_small D N e (x * y) := by
  unfold multiConeRemRad
  rw [multiConeRemPrimes_mul_of_coprime hx hy hcop]
  have hpos : 0 < ∏ p ∈ multiConeRemPrimes S_small D N e x ∪ multiConeRemPrimes S_small D N e y, p :=
    Finset.prod_pos fun p hp => by
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1).pos
      · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1).pos
  exact Nat.le_of_dvd hpos (Finset.prod_dvd_prod_of_subset _ _ id Finset.subset_union_left)

lemma log_multiConeRayBase_le {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ} {m R : ℕ}
    (hrad : rad m ≤ R) (i : Fin K) :
    Real.log (multiConeRayBase S_small D N e m i : ℝ) ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) := by
  unfold multiConeRayBase
  rw [Nat.cast_prod, Real.log_prod]
  · have hterm : ∀ p ∈ multiConeRay S_small D N e m i,
        Real.log ((p ^ ((D * m.factorization p) / (e i)) : ℕ) : ℝ) ≤ (N : ℝ) * Real.log (p : ℝ) := fun p hp => by
      rw [Nat.cast_pow, Real.log_pow]
      rcases multiConeRay_inRatCone hp with ⟨he0, j, _, hjN, hmul⟩
      rw [hmul, Nat.mul_div_cancel j (by omega)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjN)
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le))
    calc ∑ p ∈ multiConeRay S_small D N e m i, Real.log ((p ^ ((D * m.factorization p) / (e i)) : ℕ) : ℝ)
        ≤ ∑ p ∈ multiConeRay S_small D N e m i, (N : ℝ) * Real.log (p : ℝ) := Finset.sum_le_sum hterm
      _ = (N : ℝ) * ∑ p ∈ multiConeRay S_small D N e m i, Real.log (p : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (N : ℝ) * ∑ p ∈ m.primeFactors, Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
            Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)) (Nat.cast_nonneg N)
      _ = (N : ℝ) * Real.log (rad m : ℝ) := by
          congr 1; unfold rad; rw [Nat.cast_prod, Real.log_prod]
          intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      _ ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) := by
          have hrad_pos : (0 : ℝ) < (rad m : ℝ) := by
            unfold rad; exact_mod_cast Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
          exact mul_le_mul_of_nonneg_left (Real.log_le_log hrad_pos (by exact_mod_cast (by omega : rad m ≤ R + 2))) (Nat.cast_nonneg N)
  · intro p hp
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)

lemma multiConeBasis_properties {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ} {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    (∀ q ∈ multiConeBasis S_small D N e x y, PrimitiveNat q) ∧
    (∀ q₁ ∈ multiConeBasis S_small D N e x y, ∀ q₂ ∈ multiConeBasis S_small D N e x y, q₁ ≠ q₂ → q₁.Coprime q₂) ∧
    (∀ q ∈ multiConeBasis S_small D N e x y, ∀ p : ℕ, p.Prime → p ∣ q → p ∣ x * y) ∧
    (multiConeBasis S_small D N e x y).card ≤ (multiConeRemPrimes S_small D N e (x * y)).card + 2 * K + 2 := by
  have hmem_cases : ∀ q ∈ multiConeBasis S_small D N e x y,
      q ∈ multiConeRemPrimes S_small D N e (x * y) ∨
      (2 ≤ coneSmallPart S_small x ∧ q = primBase (coneSmallPart S_small x)) ∨
      (2 ≤ coneSmallPart S_small y ∧ q = primBase (coneSmallPart S_small y)) ∨
      (∃ i : Fin K, 2 ≤ multiConeRayBase S_small D N e x i ∧ q = primBase (multiConeRayBase S_small D N e x i)) ∨
      (∃ i : Fin K, 2 ≤ multiConeRayBase S_small D N e y i ∧ q = primBase (multiConeRayBase S_small D N e y i)) := fun q hq => by
    unfold multiConeBasis at hq
    rcases Finset.mem_union.mp hq with h1234 | h5
    · rcases Finset.mem_union.mp h1234 with h123 | h4
      · rcases Finset.mem_union.mp h123 with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact Or.inl h1
          · split_ifs at h2 with hx2
            · exact Or.inr (Or.inl ⟨hx2, Finset.mem_singleton.mp h2⟩)
            · simp at h2
        · split_ifs at h3 with hy2
          · exact Or.inr (Or.inr (Or.inl ⟨hy2, Finset.mem_singleton.mp h3⟩))
          · simp at h3
      · rcases Finset.mem_image.mp h4 with ⟨i, hi, rfl⟩
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)))
    · rcases Finset.mem_image.mp h5 with ⟨i, hi, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)))
  have hcop_smx_smy : (coneSmallPart S_small x).Coprime (coneSmallPart S_small y) :=
    (hcop.coprime_dvd_left (coneSmallPart_dvd hx)).coprime_dvd_right (coneSmallPart_dvd hy)
  have hcop_rx_ry : ∀ i j : Fin K, (multiConeRayBase S_small D N e x i).Coprime (multiConeRayBase S_small D N e y j) := fun i j => by
    refine coprime_of_primeFactors_disjoint (multiConeRayBase_pos _ _ _ _ _ _) (multiConeRayBase_pos _ _ _ _ _ _) ?_
    rw [Finset.disjoint_left]; intro p h1 h2
    exact Finset.disjoint_left.mp (primeFactors_disjoint_of_coprime hcop)
      (Finset.mem_filter.mp (multiConeRayBase_primeFactors_sub h1)).1
      (Finset.mem_filter.mp (multiConeRayBase_primeFactors_sub h2)).1
  have hcop_smx_ry : ∀ i : Fin K, (coneSmallPart S_small x).Coprime (multiConeRayBase S_small D N e y i) := fun i =>
    (multiConeRayBase_coprime_of_coprime hx hcop.symm i).symm.coprime_dvd_left (coneSmallPart_dvd hx)
  have hcop_smy_rx : ∀ i : Fin K, (coneSmallPart S_small y).Coprime (multiConeRayBase S_small D N e x i) := fun i =>
    (multiConeRayBase_coprime_of_coprime hy hcop i).symm.coprime_dvd_left (coneSmallPart_dvd hy)
  have hrem_not_sm : ∀ p ∈ multiConeRemPrimes S_small D N e (x * y), ∀ m, ¬ p ∣ coneSmallPart S_small m := fun p hp m hdvd => by
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hpm : p ∈ (coneSmallPart S_small m).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by have := coneSmallPart_pos S_small m; omega⟩
    exact (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp (coneSmallPart_primeFactors_sub hpm)).2
  have hrem_not_ray : ∀ p ∈ multiConeRemPrimes S_small D N e (x * y), ∀ i : Fin K,
      ¬ p ∣ multiConeRayBase S_small D N e x i ∧ ¬ p ∣ multiConeRayBase S_small D N e y i := fun p hp i => by
    rw [multiConeRemPrimes_mul_of_coprime hx hy hcop] at hp
    have hpr : p.Prime := by
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1
      · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1
    constructor
    · intro hdvd
      have hpc := multiConeRayBase_primeFactors_sub (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by have := multiConeRayBase_pos S_small D N e x i; omega⟩)
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact (Finset.mem_filter.mp h1).2.2 ⟨i, multiConeRay_inRatCone hpc⟩
      · exact Finset.disjoint_left.mp (primeFactors_disjoint_of_coprime hcop)
          (Finset.mem_filter.mp hpc).1 (Finset.mem_filter.mp h2).1
    · intro hdvd
      have hpc := multiConeRayBase_primeFactors_sub (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by have := multiConeRayBase_pos S_small D N e y i; omega⟩)
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact Finset.disjoint_left.mp (primeFactors_disjoint_of_coprime hcop)
          (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp hpc).1
      · exact (Finset.mem_filter.mp h2).2.2 ⟨i, multiConeRay_inRatCone hpc⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases hmem_cases q hq with h1 | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩
    · exact PrimitiveNat.of_prime (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
    · exact primBase_primitive h
    · exact primBase_primitive h
    · exact primBase_primitive h
    · exact primBase_primitive h
  · intro q₁ hq₁ q₂ hq₂ hne
    rcases hmem_cases q₁ hq₁ with h1 | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;>
    rcases hmem_cases q₂ hq₂ with h2 | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
    · exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1)).mpr hne
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1).coprime_iff_not_dvd.mpr
        (primBase_not_dvd_of_not_dvd (hrem_not_sm q₁ h1 x))
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1).coprime_iff_not_dvd.mpr
        (primBase_not_dvd_of_not_dvd (hrem_not_sm q₁ h1 y))
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1).coprime_iff_not_dvd.mpr
        (primBase_not_dvd_of_not_dvd (hrem_not_ray q₁ h1 j).1)
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1).coprime_iff_not_dvd.mpr
        (primBase_not_dvd_of_not_dvd (hrem_not_ray q₁ h1 j).2)
    · exact ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1).coprime_iff_not_dvd.mpr
        (primBase_not_dvd_of_not_dvd (hrem_not_sm q₂ h2 x))).symm
    · exact absurd rfl hne
    · exact primBase_coprime hcop_smx_smy
    · exact primBase_coprime (multiConeRayBase_coprime_small j)
    · exact primBase_coprime (hcop_smx_ry j)
    · exact ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1).coprime_iff_not_dvd.mpr
        (primBase_not_dvd_of_not_dvd (hrem_not_sm q₂ h2 y))).symm
    · exact primBase_coprime hcop_smx_smy.symm
    · exact absurd rfl hne
    · exact primBase_coprime (hcop_smy_rx j)
    · exact primBase_coprime (multiConeRayBase_coprime_small j)
    · exact ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1).coprime_iff_not_dvd.mpr
        (primBase_not_dvd_of_not_dvd (hrem_not_ray q₂ h2 i).1)).symm
    · exact primBase_coprime (multiConeRayBase_coprime_small i).symm
    · exact primBase_coprime (hcop_smy_rx i).symm
    · have hij : i ≠ j := fun h => hne (by rw [h])
      exact primBase_coprime (multiConeRayBase_coprime_of_ne hij)
    · exact primBase_coprime (hcop_rx_ry i j)
    · exact ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1).coprime_iff_not_dvd.mpr
        (primBase_not_dvd_of_not_dvd (hrem_not_ray q₂ h2 i).2)).symm
    · exact primBase_coprime (hcop_smx_ry i).symm
    · exact primBase_coprime (multiConeRayBase_coprime_small i).symm
    · exact primBase_coprime (hcop_rx_ry j i).symm
    · have hij : i ≠ j := fun h => hne (by rw [h])
      exact primBase_coprime (multiConeRayBase_coprime_of_ne hij)
  · intro q hq p hp hpdvd
    rcases hmem_cases q hq with h1 | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · have hqpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1
      rw [(Nat.prime_dvd_prime_iff_eq hp hqpr).mp hpdvd]
      exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h1).1
    · exact dvd_mul_of_dvd_left (dvd_trans hpdvd (dvd_trans (primBase_dvd _) (coneSmallPart_dvd hx))) y
    · exact dvd_mul_of_dvd_right (dvd_trans hpdvd (dvd_trans (primBase_dvd _) (coneSmallPart_dvd hy))) x
    · have hpm : p ∈ (multiConeRayBase S_small D N e x i).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpdvd (primBase_dvd _), by have := multiConeRayBase_pos S_small D N e x i; omega⟩
      exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (multiConeRayBase_primeFactors_sub hpm)).1) y
    · have hpm : p ∈ (multiConeRayBase S_small D N e y i).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpdvd (primBase_dvd _), by have := multiConeRayBase_pos S_small D N e y i; omega⟩
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (multiConeRayBase_primeFactors_sub hpm)).1) x
  · unfold multiConeBasis
    have hc1 := Finset.card_union_le
      (((multiConeRemPrimes S_small D N e (x * y) ∪ (if 2 ≤ coneSmallPart S_small x then {primBase (coneSmallPart S_small x)} else ∅)) ∪
        (if 2 ≤ coneSmallPart S_small y then {primBase (coneSmallPart S_small y)} else ∅)) ∪
        multiConeRayPrimSet S_small D N e x)
      (multiConeRayPrimSet S_small D N e y)
    have hc2 := Finset.card_union_le
      ((multiConeRemPrimes S_small D N e (x * y) ∪ (if 2 ≤ coneSmallPart S_small x then {primBase (coneSmallPart S_small x)} else ∅)) ∪
        (if 2 ≤ coneSmallPart S_small y then {primBase (coneSmallPart S_small y)} else ∅))
      (multiConeRayPrimSet S_small D N e x)
    have hc3 := Finset.card_union_le
      (multiConeRemPrimes S_small D N e (x * y) ∪ (if 2 ≤ coneSmallPart S_small x then {primBase (coneSmallPart S_small x)} else ∅))
      (if 2 ≤ coneSmallPart S_small y then {primBase (coneSmallPart S_small y)} else ∅)
    have hc4 := Finset.card_union_le
      (multiConeRemPrimes S_small D N e (x * y))
      (if 2 ≤ coneSmallPart S_small x then {primBase (coneSmallPart S_small x)} else ∅)
    have hif1 : (if 2 ≤ coneSmallPart S_small x then ({primBase (coneSmallPart S_small x)} : Finset ℕ) else ∅).card ≤ 1 := by split_ifs <;> simp
    have hif2 : (if 2 ≤ coneSmallPart S_small y then ({primBase (coneSmallPart S_small y)} : Finset ℕ) else ∅).card ≤ 1 := by split_ifs <;> simp
    have hrx : (multiConeRayPrimSet S_small D N e x).card ≤ K := by
      unfold multiConeRayPrimSet
      exact le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) (by simp))
    have hry : (multiConeRayPrimSet S_small D N e y).card ≤ K := by
      unfold multiConeRayPrimSet
      exact le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) (by simp))
    omega

lemma multiConeBasis_comm (S_small : Finset ℕ) (D N : ℕ) {K : ℕ} (e : Fin K → ℕ) (x y : ℕ) :
    multiConeBasis S_small D N e x y = multiConeBasis S_small D N e y x := by
  unfold multiConeBasis
  rw [mul_comm x y]
  ext q; simp only [Finset.mem_union]; tauto

lemma multiConeBasis_prod_eq_left {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ} {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    ∏ q ∈ multiConeBasis S_small D N e x y, (q : ℤ) ^ (multiConeExp S_small D N e x q) = ((x ^ D : ℕ) : ℤ) := by
  set B_rem := multiConeRemPrimes S_small D N e x
  set B_sm : Finset ℕ := if 2 ≤ coneSmallPart S_small x then {primBase (coneSmallPart S_small x)} else ∅
  set B_rays : Finset ℕ := multiConeRayPrimSet S_small D N e x
  have hBrem_sub : B_rem ⊆ multiConeBasis S_small D N e x y := fun q hq => by
    unfold multiConeBasis
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_)))
    rw [multiConeRemPrimes_mul_of_coprime hx hy hcop]; exact Finset.mem_union_left _ hq
  have hBsm_sub : B_sm ⊆ multiConeBasis S_small D N e x y := fun q hq => by
    unfold multiConeBasis
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hq)))
  have hBrays_sub : B_rays ⊆ multiConeBasis S_small D N e x y := fun q hq => by
    unfold multiConeBasis
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hq)
  have hdisj_rem_sm : Disjoint B_rem B_sm := Finset.disjoint_left.mpr fun q h1 h2 => by
    dsimp only [B_sm] at h2; split_ifs at h2 with hx2
    · rw [Finset.mem_singleton.mp h2] at h1
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1
      have hpm := coneSmallPart_primeFactors_sub (Nat.mem_primeFactors.mpr ⟨hpr, primBase_dvd _, by have := coneSmallPart_pos S_small x; omega⟩)
      exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp hpm).2
    · simp at h2
  have hdisj_rem_rays : Disjoint B_rem B_rays := Finset.disjoint_left.mpr fun q h1 h2 => by
    rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1
    have hpm := multiConeRayBase_primeFactors_sub (Nat.mem_primeFactors.mpr ⟨hpr, primBase_dvd _, by have := multiConeRayBase_pos S_small D N e x i; omega⟩)
    exact (Finset.mem_filter.mp h1).2.2 ⟨i, multiConeRay_inRatCone hpm⟩
  have hdisj_sm_rays : Disjoint B_sm B_rays := Finset.disjoint_left.mpr fun q h1 h2 => by
    dsimp only [B_sm] at h1; split_ifs at h1 with hx2
    · rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
      have heq := Finset.mem_singleton.mp h1
      have hcop_sr := primBase_coprime (multiConeRayBase_coprime_small (S_small := S_small) (D := D) (N := N) (e := e) (m := x) i)
      rw [← heq] at hcop_sr
      have h2ge := primBase_ge_two (Finset.mem_filter.mp hi).2
      have hle := Nat.le_of_dvd (by omega) (hcop_sr ▸ Nat.dvd_gcd dvd_rfl dvd_rfl)
      omega
    · simp at h1
  have hsub : B_rem ∪ B_sm ∪ B_rays ⊆ multiConeBasis S_small D N e x y :=
    Finset.union_subset (Finset.union_subset hBrem_sub hBsm_sub) hBrays_sub
  have hprod_sub : ∏ q ∈ multiConeBasis S_small D N e x y, (q : ℤ) ^ (multiConeExp S_small D N e x q) =
      ∏ q ∈ B_rem ∪ B_sm ∪ B_rays, (q : ℤ) ^ (multiConeExp S_small D N e x q) := by
    refine (Finset.prod_subset hsub fun q _ hnot => ?_).symm
    have hnot_rem : q ∉ multiConeRemPrimes S_small D N e x := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hnot_sm : ¬ (2 ≤ coneSmallPart S_small x ∧ q = primBase (coneSmallPart S_small x)) := fun ⟨hx2, hq⟩ =>
      hnot (Finset.mem_union_left _ (Finset.mem_union_right _ (by dsimp only [B_sm]; simp [hx2, hq])))
    have hnot_ray : ¬ ∃ i : Fin K,
        2 ≤ multiConeRayBase S_small D N e x i ∧ q = primBase (multiConeRayBase S_small D N e x i) := by
      rintro ⟨i, hi2, hq⟩
      exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi2⟩, hq.symm⟩))
    simp [multiConeExp, hnot_rem, hnot_sm, hnot_ray]
  rw [hprod_sub, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_rem_rays, hdisj_sm_rays⟩), Finset.prod_union hdisj_rem_sm]
  have hprod_rem : ∏ q ∈ B_rem, (q : ℤ) ^ (multiConeExp S_small D N e x q) =
      (((∏ p ∈ B_rem, p ^ x.factorization p) ^ D : ℕ) : ℤ) := by
    rw [← Finset.prod_pow, Nat.cast_prod]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hq' : q ∈ multiConeRemPrimes S_small D N e x := hq
    simp only [multiConeExp, hq', ↓reduceIte]
    rw [mul_comm, pow_mul, ← Nat.cast_pow, ← Nat.cast_pow]
  have hprod_sm : ∏ q ∈ B_sm, (q : ℤ) ^ (multiConeExp S_small D N e x q) =
      ((coneSmallPart S_small x ^ D : ℕ) : ℤ) := by
    dsimp only [B_sm]; split_ifs with hx2
    · rw [Finset.prod_singleton]
      have hnot_rem : primBase (coneSmallPart S_small x) ∉ multiConeRemPrimes S_small D N e x := fun h =>
        Finset.disjoint_left.mp hdisj_rem_sm h (by dsimp only [B_sm]; simp [hx2])
      simp only [multiConeExp, hnot_rem, hx2, and_self, ↓reduceIte]
      rw [mul_comm, pow_mul, ← Nat.cast_pow, primBase_pow_primExp, ← Nat.cast_pow]
    · have h1 : coneSmallPart S_small x = 1 := by have := coneSmallPart_pos S_small x; omega
      simp [h1]
  have hinj_ray : Set.InjOn (fun i : Fin K => primBase (multiConeRayBase S_small D N e x i))
      (Finset.univ.filter (fun i : Fin K => 2 ≤ multiConeRayBase S_small D N e x i) : Set (Fin K)) := by
    intro i hi j hj heq
    dsimp only at heq
    by_contra hij
    have hcop_ij := primBase_coprime (multiConeRayBase_coprime_of_ne (S_small := S_small) (D := D) (N := N) (e := e) (m := x) hij)
    rw [heq] at hcop_ij
    have h2ge := primBase_ge_two (Finset.mem_filter.mp hj).2
    have hle := Nat.le_of_dvd (by omega) (hcop_ij ▸ Nat.dvd_gcd dvd_rfl dvd_rfl)
    omega
  have hprod_rays : ∏ q ∈ B_rays, (q : ℤ) ^ (multiConeExp S_small D N e x q) =
      (((∏ p ∈ multiConePrimes S_small D N e x, p ^ x.factorization p) ^ D : ℕ) : ℤ) := by
    dsimp only [B_rays, multiConeRayPrimSet]
    rw [Finset.prod_image hinj_ray]
    have hterm_ray : ∀ i ∈ Finset.univ.filter (fun i : Fin K => 2 ≤ multiConeRayBase S_small D N e x i),
        ((primBase (multiConeRayBase S_small D N e x i) : ℤ) ^
          multiConeExp S_small D N e x (primBase (multiConeRayBase S_small D N e x i))) =
        (((∏ p ∈ multiConeRay S_small D N e x i, p ^ x.factorization p) ^ D : ℕ) : ℤ) := fun i hi => by
      have hi2 : 2 ≤ multiConeRayBase S_small D N e x i := (Finset.mem_filter.mp hi).2
      have hmem_rays : primBase (multiConeRayBase S_small D N e x i) ∈ B_rays :=
        Finset.mem_image.mpr ⟨i, hi, rfl⟩
      have hnot_rem : primBase (multiConeRayBase S_small D N e x i) ∉ multiConeRemPrimes S_small D N e x := fun h =>
        Finset.disjoint_left.mp hdisj_rem_rays h hmem_rays
      have hnot_sm : ¬ (2 ≤ coneSmallPart S_small x ∧
          primBase (multiConeRayBase S_small D N e x i) = primBase (coneSmallPart S_small x)) := fun ⟨hx2, heq⟩ =>
        Finset.disjoint_left.mp hdisj_sm_rays (show primBase (multiConeRayBase S_small D N e x i) ∈ B_sm by dsimp only [B_sm]; simp [hx2, heq]) hmem_rays
      have hsome : ∃ j : Fin K, 2 ≤ multiConeRayBase S_small D N e x j ∧
          primBase (multiConeRayBase S_small D N e x i) = primBase (multiConeRayBase S_small D N e x j) := ⟨i, hi2, rfl⟩
      have hfind_eq : Classical.choose hsome = i := by
        have hspec := Classical.choose_spec hsome
        exact hinj_ray (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1⟩) hi hspec.2.symm
      simp only [multiConeExp, hnot_rem, hnot_sm, hsome, ↓reduceDIte, ↓reduceIte, hfind_eq]
      rw [mul_comm, pow_mul, ← Nat.cast_pow, primBase_pow_primExp, ← Nat.cast_pow, multiConeRayBase_pow_e]
    rw [Finset.prod_congr rfl hterm_ray]
    -- Extend product from `{i | 2 ≤ rayBase i}` to `Finset.univ` (since rayBase = 1 gives `(∏ ...)^D = 1`)!
    have hext : ∏ i ∈ Finset.univ.filter (fun i : Fin K => 2 ≤ multiConeRayBase S_small D N e x i),
          (((∏ p ∈ multiConeRay S_small D N e x i, p ^ x.factorization p) ^ D : ℕ) : ℤ) =
        ∏ i : Fin K, (((∏ p ∈ multiConeRay S_small D N e x i, p ^ x.factorization p) ^ D : ℕ) : ℤ) := by
      refine Finset.prod_subset (Finset.filter_subset _ _) fun i _ hni => ?_
      have h1 : multiConeRayBase S_small D N e x i = 1 := by
        have hpos := multiConeRayBase_pos S_small D N e x i
        have hlt : ¬ (2 ≤ multiConeRayBase S_small D N e x i) := fun h => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        omega
      have hpow := multiConeRayBase_pow_e (S_small := S_small) (D := D) (N := N) (e := e) (m := x) i
      rw [h1, one_pow] at hpow
      rw [← hpow]; simp
    rw [hext, ← Nat.cast_prod, multiConePrimes_eq_biUnion,
        Finset.prod_biUnion (fun i _ j _ hij => multiConeRay_disjoint hij), Finset.prod_pow]
  rw [hprod_rem, hprod_sm, hprod_rays, ← Nat.cast_mul, ← Nat.cast_mul, ← mul_pow, ← mul_pow]
  congr 1; congr 1
  unfold coneSmallPart B_rem multiConeRemPrimes multiConePrimes
  have hd1 : Disjoint (x.primeFactors.filter (fun p => p ∉ S_small ∧ ¬ inMultiRatCone D N e x p))
      (x.primeFactors.filter (· ∈ S_small)) :=
    Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2
  have hd2 : Disjoint ((x.primeFactors.filter (fun p => p ∉ S_small ∧ ¬ inMultiRatCone D N e x p)) ∪
      (x.primeFactors.filter (· ∈ S_small)))
      (x.primeFactors.filter (fun p => p ∉ S_small ∧ inMultiRatCone D N e x p)) :=
    Finset.disjoint_left.mpr fun p h1 h2 => by
      rcases Finset.mem_union.mp h1 with ha | hb
      · exact (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp h2).2.2
      · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp hb).2
  rw [← Finset.prod_union hd1, ← Finset.prod_union hd2]
  have hunion : ((x.primeFactors.filter (fun p => p ∉ S_small ∧ ¬ inMultiRatCone D N e x p)) ∪
      (x.primeFactors.filter (· ∈ S_small))) ∪
      (x.primeFactors.filter (fun p => p ∉ S_small ∧ inMultiRatCone D N e x p)) = x.primeFactors := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [hunion]
  exact (Nat.prod_primeFactors_pow_factorization (by omega : x ≠ 0)).symm

lemma multiConeBasis_prod_eq_right {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ} {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    ∏ q ∈ multiConeBasis S_small D N e x y, (q : ℤ) ^ (multiConeExp S_small D N e y q) = ((y ^ D : ℕ) : ℤ) := by
  rw [multiConeBasis_comm]
  exact multiConeBasis_prod_eq_left hy hx hcop.symm

set_option maxHeartbeats 800000 in
/-- **정리 124.1 (`c_exp_baker_prefactor_multiCone_subpoly`)**:
다중-광선 $(D, N)$-유리원뿔 + 임의 $S_{\mathrm{small}}$ 원시 기저 Baker 전치인자 상계! -/
theorem c_exp_baker_prefactor_multiCone_subpoly {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ} {x y R_rem M_sm R : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ))
    (hrem_le : multiConeRemRad S_small D N e (x * y) ≤ R_rem)
    (hsm_le : coneSmallPart S_small (x * y) ≤ M_sm)
    (hrad_le : rad (x * y) ≤ R) :
    let n := (multiConeBasis S_small D N e x y).card
    (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
      (∏ q ∈ multiConeBasis S_small D N e x y, Real.log (q : ℝ)) ≤
      multiConeWeight K N R *
        Real.exp (6500 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) := by
  intro n
  set L : ℝ := Real.log (R_rem : ℝ)
  set L2 : ℝ := log2R (R_rem : ℝ)
  set L3 : ℝ := log3R (R_rem : ℝ)
  set E_sub : ℝ := L * L3 / L2
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := log2R_gt_one_m124 (R_rem : ℝ)
  have hL3_gt1 : 1 < L3 := log3R_gt_one_m124 (R_rem : ℝ)
  have hL_div_L2_ge1 : 1 ≤ L / L2 := by
    rw [one_le_div (by linarith only [hL2_gt1])]
    have h1 : L2 ≤ L / 2 := by
      rw [hL2_eq]
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h
      linarith only [h, Real.log_two_lt_d9]
    linarith only [h1, hL3]
  have hLdiv_le_E : L / L2 ≤ E_sub := by
    have h := mul_le_mul_of_nonneg_left hL3_gt1.le (show 0 ≤ L / L2 by positivity)
    linarith only [h, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  have hE_ge1 : 1 ≤ E_sub := le_trans hL_div_L2_ge1 hLdiv_le_E
  set S_rem := multiConeRemPrimes S_small D N e (x * y)
  have hSrem_pr : ∀ p ∈ S_rem, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hSrem_pf : (multiConeRemRad S_small D N e (x * y)).primeFactors = S_rem := by
    ext p; simp only [Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_m124 hp hdvd
      rwa [(Nat.prime_dvd_prime_iff_eq hp (hSrem_pr q hq)).mp hqp]
    · intro hp
      exact ⟨hSrem_pr p hp, Finset.dvd_prod_of_mem id hp, by have := multiConeRemRad_pos S_small D N e (x * y); omega⟩
  have hSrem_rad : rad (multiConeRemRad S_small D N e (x * y)) = multiConeRemRad S_small D N e (x * y) := by
    unfold rad; rw [hSrem_pf]; rfl
  have hSrem_card : (S_rem.card : ℝ) ≤ 4 * L / L2 := by
    have h := card_primeFactors_le_four_log_div_log2_m124 hL3 (by rwa [hSrem_rad] : rad (multiConeRemRad S_small D N e (x * y)) ≤ R_rem)
    rwa [hSrem_pf] at h
  have hprops := multiConeBasis_properties (S_small := S_small) (D := D) (N := N) (e := e) hx hy hcop
  set n_rem : ℕ := S_rem.card
  set m_ext : ℕ := 2 * K + 2
  have hn_le : n ≤ n_rem + m_ext := by dsimp only [n, n_rem, m_ext]; omega
  -- Split `2^(450*n + 130) * (log(n+2))^(4*n)` into `R_rem` part and `K` part via `log_add_pow_split_m124`!
  have h12_split : (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤
      ((2 : ℝ) ^ (450 * n_rem + 130) * (Real.log (2 * (n_rem : ℝ) + 2)) ^ (8 * n_rem)) *
      (((2 : ℝ) ^ (15 : ℕ)) ^ (30 * m_ext) * (Real.log (2 * (m_ext : ℝ) + 2)) ^ (8 * m_ext)) := by
    have hpow2 : (2 : ℝ) ^ (450 * n + 130) ≤ (2 : ℝ) ^ (450 * n_rem + 130) * ((2 : ℝ) ^ (15 : ℕ)) ^ (30 * m_ext) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hlogn : (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤
        (Real.log (2 * (n_rem : ℝ) + 2)) ^ (8 * n_rem) * (Real.log (2 * (m_ext : ℝ) + 2)) ^ (8 * m_ext) := by
      have hge1 : 1 ≤ Real.log (((n_rem + m_ext : ℕ) : ℝ) + 2) :=
        le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n_rem + m_ext + 2)))
      have h1 : (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ (Real.log (((n_rem + m_ext : ℕ) : ℝ) + 2)) ^ (4 * (n_rem + m_ext)) := by
        have ha : (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ (Real.log (((n_rem + m_ext : ℕ) : ℝ) + 2)) ^ (4 * n) :=
          pow_le_pow_left₀ (log_add_two_nonneg_m124 (Nat.cast_nonneg n))
            (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n + 2 ≤ n_rem + m_ext + 2))) _
        exact le_trans ha (pow_le_pow_right₀ hge1 (by omega))
      exact le_trans h1 (log_add_pow_split_m124 n_rem m_ext)
    have hm := mul_le_mul hpow2 hlogn (pow_nonneg (log_add_two_nonneg_m124 (Nat.cast_nonneg n)) _) (by positivity)
    linarith only [hm,
      show (2 : ℝ) ^ (450 * n_rem + 130) * ((2 : ℝ) ^ (15 : ℕ)) ^ (30 * m_ext) *
          ((Real.log (2 * (n_rem : ℝ) + 2)) ^ (8 * n_rem) * (Real.log (2 * (m_ext : ℝ) + 2)) ^ (8 * m_ext)) =
        ((2 : ℝ) ^ (450 * n_rem + 130) * (Real.log (2 * (n_rem : ℝ) + 2)) ^ (8 * n_rem)) *
        (((2 : ℝ) ^ (15 : ℕ)) ^ (30 * m_ext) * (Real.log (2 * (m_ext : ℝ) + 2)) ^ (8 * m_ext)) by ring]
  -- Bound the `n_rem` part by `exp(4500 * E_sub)`!
  have hrem_exp : (2 : ℝ) ^ (450 * n_rem + 130) * (Real.log (2 * (n_rem : ℝ) + 2)) ^ (8 * n_rem) ≤
      Real.exp (4500 * E_sub) := by
    have hlog2nr_pos : 0 < Real.log (2 * (n_rem : ℝ) + 2) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n_rem])
    rw [← Real.log_le_iff_le_exp (mul_pos (by positivity) (pow_pos hlog2nr_pos _)),
        Real.log_mul (by positivity) (pow_pos hlog2nr_pos _).ne', Real.log_pow, Real.log_pow]
    push_cast
    have hnrem_le : (n_rem : ℝ) ≤ 4 * (L / L2) := by
      dsimp only [n_rem]; linarith only [hSrem_card, show 4 * L / L2 = 4 * (L / L2) by ring]
    have h1_lin : (450 * (n_rem : ℝ) + 130) * Real.log 2 ≤ 2000 * E_sub := by
      have ha : (450 * (n_rem : ℝ) + 130) * Real.log 2 ≤ (450 * (4 * (L / L2)) + 130) * 1 :=
        mul_le_mul (by linarith only [hnrem_le]) log_two_le_one_m124 (Real.log_nonneg (by norm_num)) (by positivity)
      linarith only [ha, hLdiv_le_E, hE_ge1]
    have h2_term : 8 * (n_rem : ℝ) * Real.log (Real.log (2 * (n_rem : ℝ) + 2)) ≤ 100 * E_sub := by
      have hloglog : Real.log (Real.log (2 * (n_rem : ℝ) + 2)) ≤ 2 * L3 := by
        have hnr2_le : 2 * (n_rem : ℝ) + 2 ≤ L ^ (3 : ℕ) := by
          have h1 : 2 * (n_rem : ℝ) + 2 ≤ 8 * L + 2 := by
            have : (n_rem : ℝ) ≤ 4 * L := le_trans hnrem_le (mul_le_mul_of_nonneg_left (div_le_self hL_pos.le hL2_gt1.le) (by norm_num))
            linarith only [this]
          have hLsq : 9 ≤ L ^ (2 : ℕ) := by nlinarith only [hL3]
          nlinarith only [h1, hLsq, hL3]
        have hlog1 : Real.log (2 * (n_rem : ℝ) + 2) ≤ 3 * L2 := by
          have h := Real.log_le_log (by positivity) hnr2_le
          rw [Real.log_pow, Nat.cast_ofNat, ← hL2_eq] at h; exact h
        have hlog2 := Real.log_le_log hlog2nr_pos hlog1
        rw [Real.log_mul (by norm_num) (by linarith only [hL2_gt1])] at hlog2
        have hlogL2 : Real.log L2 ≤ L3 := Real.log_le_log (by linarith only [hL2_gt1]) (le_max_right 3 L2)
        have hlog3 : Real.log 3 ≤ L3 := Real.log_le_log (by norm_num) (le_max_left 3 L2)
        linarith only [hlog2, hlogL2, hlog3]
      by_cases hneg : Real.log (Real.log (2 * (n_rem : ℝ) + 2)) ≤ 0
      · have : 8 * (n_rem : ℝ) * Real.log (Real.log (2 * (n_rem : ℝ) + 2)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
        linarith only [this, hE_ge1]
      · push Not at hneg
        have hm := mul_le_mul (show 8 * (n_rem : ℝ) ≤ 32 * (L / L2) by linarith only [hnrem_le]) hloglog hneg.le (by positivity)
        linarith only [hm, show 32 * (L / L2) * (2 * L3) = 64 * E_sub by dsimp only [E_sub]; ring, hE_ge1]
    linarith only [h1_lin, h2_term, hE_ge1]
  -- Bound the product `∏ q ∈ multiConeBasis, log q`!
  have hMsm_pos : 1 ≤ M_sm := le_trans (coneSmallPart_pos S_small (x * y)) hsm_le
  have hlogM_ge1 : 1 ≤ Real.log ((M_sm : ℝ) + 2) :=
    le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  set L_cn : ℝ := (N : ℝ) * Real.log ((R : ℝ) + 2) + 2
  have hLcn_ge2 : 2 ≤ L_cn := by
    have hnn : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m124 (Nat.cast_nonneg R))
    dsimp only [L_cn]; linarith only [hnn]
  have hprod_le : ∏ q ∈ multiConeBasis S_small D N e x y, Real.log (q : ℝ) ≤
      Real.exp (2000 * E_sub) * (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) * L_cn ^ (2 * K + 1) := by
    set S_x : Finset ℕ := if 2 ≤ coneSmallPart S_small x then {primBase (coneSmallPart S_small x)} else ∅
    set S_y : Finset ℕ := if 2 ≤ coneSmallPart S_small y then {primBase (coneSmallPart S_small y)} else ∅
    set R_x : Finset ℕ := multiConeRayPrimSet S_small D N e x
    set R_y : Finset ℕ := multiConeRayPrimSet S_small D N e y
    have hrad_sub : ∀ u v : ℕ, u.Coprime v → rad u ≤ rad (u * v) := fun u v huv => by
      unfold rad
      have hpos : 0 < ∏ q ∈ (u * v).primeFactors, q := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
      exact Nat.le_of_dvd hpos (Finset.prod_dvd_prod_of_subset _ _ id (by rw [huv.primeFactors_mul]; exact Finset.subset_union_left))
    have hlog_ge0 : ∀ q ∈ multiConeBasis S_small D N e x y, 0 ≤ Real.log (q : ℝ) := fun q hq =>
      Real.log_nonneg (by have := (hprops.1 q hq).1; exact_mod_cast (by omega : 1 ≤ q))
    -- Note: every element of `multiConeBasis` has `log q ≥ 0`; we can bound `∏_{A ∪ B} ≤ (∏_A) * (∏_B)` whenever `∀ q, 1 ≤ log q`?
    -- Wait: `log 2 ≈ 0.69 < 1`! So we use pairwise disjointness of the 5 pieces (just like Mod 123)!
    have hSrem_prod : ∏ q ∈ S_rem, Real.log (q : ℝ) ≤ Real.exp (2000 * E_sub) := by
      have hprod_le : (∏ p ∈ S_rem, p) ≤ R_rem := hrem_le
      exact prod_log_primes_subpoly_m124 hL3 hSrem_pr hprod_le
    have hSx_le : ∏ q ∈ S_x, Real.log (q : ℝ) ≤ Real.log ((M_sm : ℝ) + 2) := by
      dsimp only [S_x]; split_ifs with hx2
      · rw [Finset.prod_singleton]
        have hle : primBase (coneSmallPart S_small x) ≤ M_sm :=
          le_trans (primBase_le _) (le_trans (coneSmallPart_le_of_coprime_left hx hy hcop) hsm_le)
        exact Real.log_le_log (by have := primBase_ge_two hx2; positivity) (by exact_mod_cast (by omega : primBase (coneSmallPart S_small x) ≤ M_sm + 2))
      · rw [Finset.prod_empty]; exact hlogM_ge1
    have hSy_le : ∏ q ∈ S_y, Real.log (q : ℝ) ≤ Real.log ((M_sm : ℝ) + 2) := by
      dsimp only [S_y]; split_ifs with hy2
      · rw [Finset.prod_singleton]
        have hle : primBase (coneSmallPart S_small y) ≤ M_sm :=
          le_trans (primBase_le _) (le_trans (by rw [mul_comm] at hsm_le ⊢; exact coneSmallPart_le_of_coprime_left hy hx hcop.symm) hsm_le)
        exact Real.log_le_log (by have := primBase_ge_two hy2; positivity) (by exact_mod_cast (by omega : primBase (coneSmallPart S_small y) ≤ M_sm + 2))
      · rw [Finset.prod_empty]; exact hlogM_ge1
    have hRx_le : ∏ q ∈ R_x, Real.log (q : ℝ) ≤ L_cn ^ K := by
      have hterm : ∀ q ∈ R_x, Real.log (q : ℝ) ≤ L_cn := fun q hq => by
        rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
        have h1 : Real.log (primBase (multiConeRayBase S_small D N e x i) : ℝ) ≤
            Real.log (multiConeRayBase S_small D N e x i : ℝ) := log_primBase_le (multiConeRayBase_pos _ _ _ _ _ _)
        have h2 := log_multiConeRayBase_le (S_small := S_small) (D := D) (N := N) (e := e) (le_trans (hrad_sub x y hcop) hrad_le) i
        dsimp only [L_cn]; linarith only [h1, h2]
      have h1 : ∏ q ∈ R_x, Real.log (q : ℝ) ≤ ∏ _q ∈ R_x, L_cn :=
        Finset.prod_le_prod₀ (fun q hq => by
          rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
          exact Real.log_nonneg (by have := primBase_ge_two (Finset.mem_filter.mp hi).2; exact_mod_cast (by omega : 1 ≤ primBase _))) hterm
      rw [Finset.prod_const] at h1
      have hcard : R_x.card ≤ K := le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) (by simp))
      exact le_trans h1 (pow_le_pow_right₀ (by linarith only [hLcn_ge2]) hcard)
    have hRy_le : ∏ q ∈ R_y, Real.log (q : ℝ) ≤ L_cn ^ K := by
      have hterm : ∀ q ∈ R_y, Real.log (q : ℝ) ≤ L_cn := fun q hq => by
        rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
        have h1 : Real.log (primBase (multiConeRayBase S_small D N e y i) : ℝ) ≤
            Real.log (multiConeRayBase S_small D N e y i : ℝ) := log_primBase_le (multiConeRayBase_pos _ _ _ _ _ _)
        have hrad_y : rad y ≤ R := le_trans (by rw [mul_comm] at hrad_le ⊢; exact hrad_sub y x hcop.symm) hrad_le
        have h2 := log_multiConeRayBase_le (S_small := S_small) (D := D) (N := N) (e := e) hrad_y i
        dsimp only [L_cn]; linarith only [h1, h2]
      have h1 : ∏ q ∈ R_y, Real.log (q : ℝ) ≤ ∏ _q ∈ R_y, L_cn :=
        Finset.prod_le_prod₀ (fun q hq => by
          rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
          exact Real.log_nonneg (by have := primBase_ge_two (Finset.mem_filter.mp hi).2; exact_mod_cast (by omega : 1 ≤ primBase _))) hterm
      rw [Finset.prod_const] at h1
      have hcard : R_y.card ≤ K := le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) (by simp))
      exact le_trans h1 (pow_le_pow_right₀ (by linarith only [hLcn_ge2]) hcard)
    -- Pairwise disjointness of the 5 pieces!
    have hdisj_of_cop : ∀ A B : Finset ℕ, (∀ a ∈ A, 2 ≤ a) → (∀ a ∈ A, ∀ b ∈ B, a.Coprime b) → Disjoint A B :=
      fun A B hA2 hcopAB => Finset.disjoint_left.mpr fun a haA haB => by
        have hle := Nat.le_of_dvd (by have := hA2 a haA; omega) ((hcopAB a haA a haB) ▸ Nat.dvd_gcd dvd_rfl dvd_rfl)
        have := hA2 a haA; omega
    have hA_sub : S_rem ⊆ multiConeBasis S_small D N e x y ∧ S_x ⊆ multiConeBasis S_small D N e x y ∧
        S_y ⊆ multiConeBasis S_small D N e x y ∧ R_x ⊆ multiConeBasis S_small D N e x y ∧
        R_y ⊆ multiConeBasis S_small D N e x y := by
      unfold multiConeBasis
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro q hq; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hq)))
      · intro q hq; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hq)))
      · intro q hq; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hq))
      · intro q hq; exact Finset.mem_union_left _ (Finset.mem_union_right _ hq)
      · intro q hq; exact Finset.mem_union_right _ hq
    have hge2_of_sub : ∀ {A : Finset ℕ}, A ⊆ multiConeBasis S_small D N e x y → ∀ a ∈ A, 2 ≤ a :=
      fun hsub a ha => (hprops.1 a (hsub ha)).1
    have hd_rem_sx : Disjoint S_rem S_x := Finset.disjoint_left.mpr fun p hp1 hp2 => by
      dsimp only [S_x] at hp2; split_ifs at hp2 with hx2
      · rw [Finset.mem_singleton.mp hp2] at hp1
        have hpm := coneSmallPart_primeFactors_sub (Nat.mem_primeFactors.mpr
          ⟨hSrem_pr _ hp1, primBase_dvd _, by have := coneSmallPart_pos S_small x; omega⟩)
        exact (Finset.mem_filter.mp hp1).2.1 (Finset.mem_filter.mp hpm).2
      · simp at hp2
    have hd_rem_sy : Disjoint S_rem S_y := Finset.disjoint_left.mpr fun p hp1 hp2 => by
      dsimp only [S_y] at hp2; split_ifs at hp2 with hy2
      · rw [Finset.mem_singleton.mp hp2] at hp1
        have hpm := coneSmallPart_primeFactors_sub (Nat.mem_primeFactors.mpr
          ⟨hSrem_pr _ hp1, primBase_dvd _, by have := coneSmallPart_pos S_small y; omega⟩)
        exact (Finset.mem_filter.mp hp1).2.1 (Finset.mem_filter.mp hpm).2
      · simp at hp2
    have hd_rem_rx : Disjoint S_rem R_x := Finset.disjoint_left.mpr fun p hp1 hp2 => by
      rcases Finset.mem_image.mp hp2 with ⟨i, hi, rfl⟩
      have hpr := hSrem_pr _ hp1
      have hpm := multiConeRayBase_primeFactors_sub (Nat.mem_primeFactors.mpr
        ⟨hpr, primBase_dvd _, by have := multiConeRayBase_pos S_small D N e x i; omega⟩)
      dsimp only [S_rem] at hp1; rw [multiConeRemPrimes_mul_of_coprime hx hy hcop] at hp1
      rcases Finset.mem_union.mp hp1 with ha | hb
      · exact (Finset.mem_filter.mp ha).2.2 ⟨i, multiConeRay_inRatCone hpm⟩
      · exact Finset.disjoint_left.mp (primeFactors_disjoint_of_coprime hcop) (Finset.mem_filter.mp hpm).1 (Finset.mem_filter.mp hb).1
    have hd_rem_ry : Disjoint S_rem R_y := Finset.disjoint_left.mpr fun p hp1 hp2 => by
      rcases Finset.mem_image.mp hp2 with ⟨i, hi, rfl⟩
      have hpr := hSrem_pr _ hp1
      have hpm := multiConeRayBase_primeFactors_sub (Nat.mem_primeFactors.mpr
        ⟨hpr, primBase_dvd _, by have := multiConeRayBase_pos S_small D N e y i; omega⟩)
      dsimp only [S_rem] at hp1; rw [multiConeRemPrimes_mul_of_coprime hx hy hcop] at hp1
      rcases Finset.mem_union.mp hp1 with ha | hb
      · exact Finset.disjoint_left.mp (primeFactors_disjoint_of_coprime hcop) (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hpm).1
      · exact (Finset.mem_filter.mp hb).2.2 ⟨i, multiConeRay_inRatCone hpm⟩
    have hd_sx_sy : Disjoint S_x S_y := hdisj_of_cop S_x S_y (hge2_of_sub hA_sub.2.1) fun a ha b hb => by
      dsimp only [S_x] at ha; dsimp only [S_y] at hb
      split_ifs at ha with hx2 <;> [skip; simp at ha]
      split_ifs at hb with hy2 <;> [skip; simp at hb]
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      exact primBase_coprime ((hcop.coprime_dvd_left (coneSmallPart_dvd hx)).coprime_dvd_right (coneSmallPart_dvd hy))
    have hd_sx_rx : Disjoint S_x R_x := hdisj_of_cop S_x R_x (hge2_of_sub hA_sub.2.1) fun a ha b hb => by
      dsimp only [S_x] at ha; split_ifs at ha with hx2 <;> [skip; simp at ha]
      rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
      rw [Finset.mem_singleton.mp ha]
      exact primBase_coprime (multiConeRayBase_coprime_small i)
    have hd_sx_ry : Disjoint S_x R_y := hdisj_of_cop S_x R_y (hge2_of_sub hA_sub.2.1) fun a ha b hb => by
      dsimp only [S_x] at ha; split_ifs at ha with hx2 <;> [skip; simp at ha]
      rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
      rw [Finset.mem_singleton.mp ha]
      exact primBase_coprime ((multiConeRayBase_coprime_of_coprime hx hcop.symm i).symm.coprime_dvd_left (coneSmallPart_dvd hx))
    have hd_sy_rx : Disjoint S_y R_x := hdisj_of_cop S_y R_x (hge2_of_sub hA_sub.2.2.1) fun a ha b hb => by
      dsimp only [S_y] at ha; split_ifs at ha with hy2 <;> [skip; simp at ha]
      rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
      rw [Finset.mem_singleton.mp ha]
      exact primBase_coprime ((multiConeRayBase_coprime_of_coprime hy hcop i).symm.coprime_dvd_left (coneSmallPart_dvd hy))
    have hd_sy_ry : Disjoint S_y R_y := hdisj_of_cop S_y R_y (hge2_of_sub hA_sub.2.2.1) fun a ha b hb => by
      dsimp only [S_y] at ha; split_ifs at ha with hy2 <;> [skip; simp at ha]
      rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
      rw [Finset.mem_singleton.mp ha]
      exact primBase_coprime (multiConeRayBase_coprime_small i)
    have hd_rx_ry : Disjoint R_x R_y := hdisj_of_cop R_x R_y (hge2_of_sub hA_sub.2.2.2.1) fun a ha b hb => by
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
      refine primBase_coprime (coprime_of_primeFactors_disjoint (multiConeRayBase_pos _ _ _ _ _ _) (multiConeRayBase_pos _ _ _ _ _ _) ?_)
      rw [Finset.disjoint_left]; intro p h1 h2
      exact Finset.disjoint_left.mp (primeFactors_disjoint_of_coprime hcop)
        (Finset.mem_filter.mp (multiConeRayBase_primeFactors_sub h1)).1
        (Finset.mem_filter.mp (multiConeRayBase_primeFactors_sub h2)).1
    change ∏ q ∈ (((S_rem ∪ S_x) ∪ S_y) ∪ R_x) ∪ R_y, Real.log (q : ℝ) ≤ _
    rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_rem_ry, hd_sx_ry⟩, hd_sy_ry⟩, hd_rx_ry⟩),
        Finset.prod_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_rem_rx, hd_sx_rx⟩, hd_sy_rx⟩),
        Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hd_rem_sy, hd_sx_sy⟩),
        Finset.prod_union hd_rem_sx]
    have hp1 := Finset.prod_nonneg fun q hq => hlog_ge0 q (hA_sub.1 hq)
    have hp2 := Finset.prod_nonneg fun q hq => hlog_ge0 q (hA_sub.2.1 hq)
    have hp3 := Finset.prod_nonneg fun q hq => hlog_ge0 q (hA_sub.2.2.1 hq)
    have hp4 := Finset.prod_nonneg fun q hq => hlog_ge0 q (hA_sub.2.2.2.1 hq)
    have hp5 := Finset.prod_nonneg fun q hq => hlog_ge0 q (hA_sub.2.2.2.2 hq)
    have hm1 := mul_le_mul hSrem_prod hSx_le hp2 (Real.exp_pos _).le
    have hm2 := mul_le_mul hm1 hSy_le hp3 (by positivity)
    have hm3 := mul_le_mul hm2 hRx_le hp4 (by positivity)
    have hm4 := mul_le_mul hm3 hRy_le hp5 (by positivity)
    have hLcn_pow : L_cn ^ K * L_cn ^ K ≤ L_cn ^ (2 * K + 1) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hLcn_ge2]) (by omega)
    have hm5 := mul_le_mul_of_nonneg_left hLcn_pow (by positivity : 0 ≤ Real.exp (2000 * E_sub) * (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ))
    linarith only [hm4, hm5,
      show Real.exp (2000 * E_sub) * Real.log ((M_sm : ℝ) + 2) * Real.log ((M_sm : ℝ) + 2) * L_cn ^ K * L_cn ^ K =
        Real.exp (2000 * E_sub) * (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) * (L_cn ^ K * L_cn ^ K) by ring]
  -- Combine `h12_split`, `hrem_exp`, `hprod_le`!
  have hK_eq : ((2 : ℝ) ^ (15 : ℕ)) ^ (30 * m_ext) * (Real.log (2 * (m_ext : ℝ) + 2)) ^ (8 * m_ext) * L_cn ^ (2 * K + 1) =
      multiConeWeight K N R := by
    unfold multiConeWeight; dsimp only [m_ext, L_cn]
    have h1 : 30 * (2 * K + 2) = 60 * K + 60 := by ring
    have h2 : 8 * (2 * K + 2) = 16 * K + 16 := by ring
    have h3 : 2 * (((2 * K + 2 : ℕ) : ℝ)) + 2 = 4 * (K : ℝ) + 6 := by push_cast; ring
    rw [h1, h2, h3]
  have hmext_log_nn : 0 ≤ Real.log (2 * (m_ext : ℝ) + 2) := log_add_two_nonneg_m124 (by positivity)
  have hmext_fac_nn : 0 ≤ ((2 : ℝ) ^ (15 : ℕ)) ^ (30 * m_ext) * (Real.log (2 * (m_ext : ℝ) + 2)) ^ (8 * m_ext) :=
    mul_nonneg (pow_nonneg (pow_nonneg (by norm_num) 15) _) (pow_nonneg hmext_log_nn _)
  have hm1 := mul_le_mul_of_nonneg_right hrem_exp hmext_fac_nn
  have hm2 := le_trans h12_split hm1
  have hm3 := mul_le_mul hm2 hprod_le
    (Finset.prod_nonneg fun q hq => Real.log_nonneg (by have := (hprops.1 q hq).1; exact_mod_cast (by omega : 1 ≤ q)))
    (mul_nonneg (Real.exp_pos _).le hmext_fac_nn)
  have hexp_eq : Real.exp (4500 * E_sub) * Real.exp (2000 * E_sub) = Real.exp (6500 * E_sub) := by
    rw [← Real.exp_add, show 4500 * E_sub + 2000 * E_sub = 6500 * E_sub by ring]
  set P_K : ℝ := ((2 : ℝ) ^ (15 : ℕ)) ^ (30 * m_ext) * (Real.log (2 * (m_ext : ℝ) + 2)) ^ (8 * m_ext)
  have hrearr : Real.exp (4500 * E_sub) * P_K *
        (Real.exp (2000 * E_sub) * (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) * L_cn ^ (2 * K + 1)) =
      (P_K * L_cn ^ (2 * K + 1)) *
        (Real.exp (4500 * E_sub) * Real.exp (2000 * E_sub)) * (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) := by ring
  change _ ≤ Real.exp (4500 * E_sub) * P_K *
        (Real.exp (2000 * E_sub) * (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) * L_cn ^ (2 * K + 1)) at hm3
  rw [hrearr, show P_K * L_cn ^ (2 * K + 1) = multiConeWeight K N R from hK_eq, hexp_eq] at hm3
  exact hm3

set_option maxHeartbeats 1200000 in
/-- **정리 124.2 (`c_exp_arch_gap_multiCone_subpoly`)**:
다중-광선 $(D, N)$-유리원뿔 + 임의 $S_{\mathrm{small}}$ 아르키메데스 간극 상계!
(잔여 근기 `multiConeRemRad S_small D N e (u * c)`에만 지수적으로 의존 — `v`의 소인수분해와 완전 독립!) -/
theorem c_exp_arch_gap_multiCone_subpoly {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ} {u v c R_rem M_sm R : ℕ}
    (hD : 1 ≤ D) (hu : 1 ≤ u) (hv : 1 ≤ v) (hcop : u.Coprime v) (hrel : u + v = c)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ))
    (hrem_le : multiConeRemRad S_small D N e (u * c) ≤ R_rem)
    (hsm_le : coneSmallPart S_small (u * c) ≤ M_sm)
    (hrad_le : rad (u * c) ≤ R) :
    Real.log (c : ℝ) - Real.log (v : ℝ) ≤
      multiConeWeight K N R *
        Real.exp (6600 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) *
        (Real.log (R_rem : ℝ) + Real.log ((D : ℝ) + 2) +
          Real.log (Real.log ((M_sm : ℝ) + 2) + 2) +
          Real.log (multiConeWeight K N R + 2) +
          Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by
  have hc2 : 2 ≤ c := by omega
  have hcop_uc : u.Coprime c := by rw [← hrel]; exact Nat.coprime_self_add_right.mpr hcop
  set L : ℝ := Real.log (R_rem : ℝ)
  set L2 : ℝ := log2R (R_rem : ℝ)
  set L3 : ℝ := log3R (R_rem : ℝ)
  set E_sub : ℝ := L * L3 / L2
  set L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
  set W_mc : ℝ := multiConeWeight K N R
  set H_max : ℝ := max 2 (Real.log (c : ℝ))
  set U_w : ℝ := L + Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (W_mc + 2) + Real.log (H_max + 2)
  have hMsm_pos : 1 ≤ M_sm := le_trans (coneSmallPart_pos S_small (u * c)) hsm_le
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hWmc_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N R
  have hUw_ge3 : 3 ≤ U_w := by
    have h1 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg D)
    have h2 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have h3 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have h4 : 0 ≤ Real.log (H_max + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
    dsimp only [U_w]; linarith only [hL3, h1, h2, h3, h4]
  have hE_ge1 : 1 ≤ E_sub := by
    have hL2_gt1 := log2R_gt_one_m124 (R_rem : ℝ)
    have hL3_gt1 := log3R_gt_one_m124 (R_rem : ℝ)
    have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
    have hL_div : 1 ≤ L / L2 := by
      rw [one_le_div (by linarith only [hL2_gt1])]
      have h1 : L2 ≤ L / 2 := by
        rw [hL2_eq]
        have h := Real.log_le_sub_one_of_pos (div_pos (by linarith only [hL3]) (by norm_num : (0 : ℝ) < 2))
        rw [Real.log_div (by linarith only [hL3]) (by norm_num)] at h
        linarith only [h, Real.log_two_lt_d9]
      linarith only [h1, hL3]
    have hmul := mul_le_mul_of_nonneg_left hL3_gt1.le (show 0 ≤ L / L2 by positivity)
    linarith only [hL_div, hmul, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  by_cases hvu : u ≤ v
  · have hc_le2v : c ≤ 2 * v := by omega
    have hdiff_le : Real.log (c : ℝ) - Real.log (v : ℝ) ≤ 1 := by
      have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hc_le2v : (c : ℝ) ≤ ((2 * v : ℕ) : ℝ))
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)] at h1
      linarith only [h1, log_two_le_one_m124]
    have hrhs_ge1 : 1 ≤ W_mc * Real.exp (6600 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith only [hWmc_ge2]) (Real.one_le_exp (by positivity)))
          (one_le_pow₀ hLsm_ge1))
        (one_le_pow₀ (by linarith only [hUw_ge3]))
    linarith only [hdiff_le, hrhs_ge1]
  push Not at hvu
  set B_set := multiConeBasis S_small D N e u c
  have hprops := multiConeBasis_properties (S_small := S_small) (D := D) (N := N) (e := e) hu (by omega : 1 ≤ c) hcop_uc
  have hB_ne : B_set.Nonempty := by
    by_contra he
    have hempty : B_set = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    have hprod := multiConeBasis_prod_eq_right (S_small := S_small) (D := D) (N := N) (e := e) hu (by omega : 1 ≤ c) hcop_uc
    change ∏ q ∈ B_set, _ = _ at hprod
    rw [hempty, Finset.prod_empty] at hprod
    have hpow : 2 ≤ c ^ D := le_trans hc2 (Nat.le_self_pow (by omega) c)
    omega
  set n : ℕ := B_set.card
  have hn1 : 1 ≤ n := Finset.Nonempty.card_pos hB_ne
  let eB : Fin n ≃ B_set := (Fintype.equivFinOfCardEq (Fintype.card_coe B_set)).symm
  let qf : Fin n → ℕ := fun i => (eB i).1
  have hqf_mem : ∀ i : Fin n, qf i ∈ B_set := fun i => (eB i).2
  have hqf_inj : Function.Injective qf := fun i j h => eB.injective (Subtype.ext h)
  have hqf_prim : ∀ i : Fin n, PrimitiveNat (qf i) := fun i => hprops.1 (qf i) (hqf_mem i)
  have hqf_cop : ∀ i j : Fin n, i ≠ j → (qf i).Coprime (qf j) := fun i j hij =>
    hprops.2.1 (qf i) (hqf_mem i) (qf j) (hqf_mem j) (fun h => hij (hqf_inj h))
  let eu : Fin n → ℕ := fun i => multiConeExp S_small D N e u (qf i)
  let ec : Fin n → ℕ := fun i => multiConeExp S_small D N e c (qf i)
  let bf : Fin n → ℤ := fun i => (ec i : ℤ) - (eu i : ℤ)
  have heu_prod : ∏ i : Fin n, (qf i : ℤ) ^ (eu i) = ((u ^ D : ℕ) : ℤ) := by
    rw [← multiConeBasis_prod_eq_left (S_small := S_small) (D := D) (N := N) (e := e) hu (by omega : 1 ≤ c) hcop_uc]
    exact (Fintype.prod_equiv eB _ (fun x : B_set => (x.1 : ℤ) ^ (multiConeExp S_small D N e u x.1)) (fun _ => rfl)).trans
      (Finset.prod_coe_sort B_set (fun q => (q : ℤ) ^ (multiConeExp S_small D N e u q)))
  have hec_prod : ∏ i : Fin n, (qf i : ℤ) ^ (ec i) = ((c ^ D : ℕ) : ℤ) := by
    rw [← multiConeBasis_prod_eq_right (S_small := S_small) (D := D) (N := N) (e := e) hu (by omega : 1 ≤ c) hcop_uc]
    exact (Fintype.prod_equiv eB _ (fun x : B_set => (x.1 : ℤ) ^ (multiConeExp S_small D N e c x.1)) (fun _ => rfl)).trans
      (Finset.prod_coe_sort B_set (fun q => (q : ℤ) ^ (multiConeExp S_small D N e c q)))
  have hbf_ne : bf ≠ 0 := by
    intro h0
    have heq : ec = eu := funext fun i => by have h := congrFun h0 i; change (ec i : ℤ) - (eu i : ℤ) = 0 at h; omega
    have hpow_eq : ((c ^ D : ℕ) : ℤ) = ((u ^ D : ℕ) : ℤ) := by rw [← hec_prod, heq, heu_prod]
    have hpow_nat : c ^ D = u ^ D := by exact_mod_cast hpow_eq
    have hlt : u ^ D < c ^ D := Nat.pow_lt_pow_left (by omega : u < c) (by omega)
    omega
  have hlin_eq : ∑ i : Fin n, (bf i : ℝ) * Real.log (qf i : ℝ) = (D : ℝ) * (Real.log (c : ℝ) - Real.log (u : ℝ)) := by
    have hprod_log : ∀ (ef : Fin n → ℕ) (m : ℕ), 1 ≤ m →
        ∏ i : Fin n, (qf i : ℤ) ^ (ef i) = ((m ^ D : ℕ) : ℤ) →
        ∑ i : Fin n, (ef i : ℝ) * Real.log (qf i : ℝ) = (D : ℝ) * Real.log (m : ℝ) := fun ef m _ hpr => by
      have hr : (∏ i : Fin n, (qf i : ℝ) ^ (ef i)) = (m : ℝ) ^ D := by exact_mod_cast hpr
      rw [← Real.log_pow, ← hr, Real.log_prod (fun i _ => pow_ne_zero _ (by have := (hqf_prim i).1; exact_mod_cast (by omega : qf i ≠ 0)))]
      exact Finset.sum_congr rfl fun i _ => (Real.log_pow _ _).symm
    rw [mul_sub, ← hprod_log ec c (by omega) hec_prod, ← hprod_log eu u hu heu_prod, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [bf]; push_cast; ring
  have harch := c_exp_archimedean_n_log_baker_primitive hn1 hqf_prim hqf_cop hbf_ne
  dsimp only at harch; rw [hlin_eq] at harch
  have hdiff_pos : 0 < (D : ℝ) * (Real.log (c : ℝ) - Real.log (u : ℝ)) :=
    mul_pos (by exact_mod_cast (by omega : 0 < D))
      (by linarith only [Real.log_lt_log (by positivity) (by exact_mod_cast (by omega : u < c) : (u : ℝ) < (c : ℝ))])
  have hdiff_le : (D : ℝ) * (Real.log (c : ℝ) - Real.log (u : ℝ)) ≤ (D : ℝ) * ((v : ℝ) / (u : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg D)
    have hdiv : (c : ℝ) / (u : ℝ) = 1 + (v : ℝ) / (u : ℝ) := by
      have hcast : (c : ℝ) = (u : ℝ) + (v : ℝ) := by exact_mod_cast hrel.symm
      field_simp [(by positivity : (u : ℝ) ≠ 0)]; linarith only [hcast]
    rw [← Real.log_div (by positivity) (by positivity), hdiv]
    linarith only [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (v : ℝ) / (u : ℝ))]
  have hlog_vu : Real.log (u : ℝ) - Real.log (v : ℝ) ≤
      Real.log (D : ℝ) - Real.log (|(D : ℝ) * (Real.log (c : ℝ) - Real.log (u : ℝ))|) := by
    rw [abs_of_pos hdiff_pos]
    have h := Real.log_le_log hdiff_pos hdiff_le
    conv_rhs at h => rw [Real.log_mul (by exact_mod_cast (by omega : 0 < D) : (0 : ℝ) < (D : ℝ)).ne' (by positivity),
      Real.log_div (by positivity) (by positivity)]
    linarith only [h]
  have hlog_cu : Real.log (c : ℝ) - Real.log (u : ℝ) ≤ 1 := by
    have h1 := Real.log_le_log (by positivity) (by exact_mod_cast (by omega : c ≤ 2 * u) : (c : ℝ) ≤ ((2 * u : ℕ) : ℝ))
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)] at h1
    linarith only [h1, log_two_le_one_m124]
  set B_exp : ℕ := max 1 (Finset.univ.sup fun i : Fin n => (bf i).natAbs)
  set Ω : ℝ := ∏ i : Fin n, Real.log (qf i : ℝ)
  have hΩ_eq : Ω = ∏ q ∈ B_set, Real.log (q : ℝ) :=
    (Fintype.prod_equiv eB (fun i => Real.log (qf i : ℝ)) (fun x : B_set => Real.log (x.1 : ℝ)) (fun _ => rfl)).trans
      (Finset.prod_coe_sort B_set (fun q => Real.log (q : ℝ)))
  have hpref := c_exp_baker_prefactor_multiCone_subpoly (S_small := S_small) (D := D) (N := N) (e := e)
    hu (by omega : 1 ≤ c) hcop_uc hL3 hrem_le hsm_le hrad_le
  dsimp only at hpref; rw [← hΩ_eq] at hpref
  -- Bound `B_exp ≤ 2 * D * H_max`, `n ≤ 4 * L + 2 * K + 2`, `log(Ω * B_exp + 2) + n + 2 ≤ 15000 * U_w`!
  have hB_le : (B_exp : ℝ) ≤ 2 * (D : ℝ) * H_max := by
    have h1 : ∀ i : Fin n, ((bf i).natAbs : ℝ) ≤ 2 * (D : ℝ) * H_max := fun i => by
      have hterm : ∀ (ef : Fin n → ℕ) (m : ℕ), 1 ≤ m → m ≤ c →
          ∏ j : Fin n, (qf j : ℤ) ^ (ef j) = ((m ^ D : ℕ) : ℤ) → ((ef i : ℕ) : ℝ) ≤ 2 * (D : ℝ) * H_max := fun ef m hm hmc hpr => by
        have hq2 : (2 : ℕ) ≤ qf i := (hqf_prim i).1
        have hdvd : (qf i) ^ (ef i) ∣ m ^ D := by
          have hnat : ∏ j : Fin n, (qf j) ^ (ef j) = m ^ D := by exact_mod_cast hpr
          rw [← hnat]; exact Finset.dvd_prod_of_mem (fun j => (qf j) ^ (ef j)) (Finset.mem_univ i)
        have hle : (2 : ℕ) ^ (ef i) ≤ c ^ D :=
          le_trans (Nat.pow_le_pow_left hq2 _) (le_trans (Nat.le_of_dvd (pow_pos (by omega) D) hdvd) (Nat.pow_le_pow_left hmc D))
        have hlog := Real.log_le_log (by positivity) (by exact_mod_cast hle : ((2 ^ ef i : ℕ) : ℝ) ≤ ((c ^ D : ℕ) : ℝ))
        rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog
        have hlc : Real.log (c : ℝ) ≤ H_max := le_max_right 2 _
        have h1' : (ef i : ℝ) * (1 / 2) ≤ (D : ℝ) * H_max := by
          nlinarith only [hlog, log_two_ge_half_m124, hlc, Nat.cast_nonneg (α := ℝ) (ef i), Nat.cast_nonneg (α := ℝ) D]
        linarith only [h1']
      have hu_bd := hterm eu u hu (by omega) heu_prod
      have hc_bd := hterm ec c (by omega) le_rfl hec_prod
      have habs : ((bf i).natAbs : ℝ) ≤ max (ec i : ℝ) (eu i : ℝ) := by
        dsimp only [bf]
        by_cases hge : eu i ≤ ec i
        · have : ((ec i : ℤ) - (eu i : ℤ)).natAbs = ec i - eu i := by omega
          rw [this]; exact le_trans (by exact_mod_cast Nat.sub_le (ec i) (eu i)) (le_max_left _ _)
        · have : ((ec i : ℤ) - (eu i : ℤ)).natAbs = eu i - ec i := by omega
          rw [this]; exact le_trans (by exact_mod_cast Nat.sub_le (eu i) (ec i)) (le_max_right _ _)
      exact le_trans habs (max_le hc_bd hu_bd)
    have hsup : ((Finset.univ.sup fun i : Fin n => (bf i).natAbs : ℕ) : ℝ) ≤ 2 * (D : ℝ) * H_max := by
      rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin n)) with he | hne
      · simp [he]; positivity
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup _ hne (fun i : Fin n => (bf i).natAbs)
        rw [hi₀]; exact h1 i₀
    dsimp only [B_exp]; rw [Nat.cast_max, Nat.cast_one]
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hH2 : 2 ≤ H_max := le_max_left 2 _
    exact max_le (by nlinarith only [hD1, hH2]) hsup
  have hn_le_4LK : (n : ℝ) ≤ 4 * L + 2 * (K : ℝ) + 2 := by
    set S_rem := multiConeRemPrimes S_small D N e (u * c)
    have hSrem_pf : (multiConeRemRad S_small D N e (u * c)).primeFactors = S_rem := by
      ext p; simp only [Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_m124 hp hdvd
        rwa [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mp hqp]
      · intro hp
        exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, Finset.dvd_prod_of_mem id hp, by have := multiConeRemRad_pos S_small D N e (u * c); omega⟩
    have hrad_eq : rad (multiConeRemRad S_small D N e (u * c)) = multiConeRemRad S_small D N e (u * c) := by
      unfold rad; rw [hSrem_pf]; rfl
    have hcard := card_primeFactors_le_four_log_div_log2_m124 hL3 (by rwa [hrad_eq] : rad (multiConeRemRad S_small D N e (u * c)) ≤ R_rem)
    rw [hSrem_pf] at hcard
    have h4L : (S_rem.card : ℝ) ≤ 4 * L := le_trans hcard (div_le_self (by positivity) (log2R_gt_one_m124 _).le)
    have hn_r : (n : ℝ) ≤ (S_rem.card : ℝ) + 2 * (K : ℝ) + 2 := by exact_mod_cast hprops.2.2.2
    linarith only [h4L, hn_r]
  have h2K_le_logW : 2 * (K : ℝ) ≤ Real.log (W_mc + 2) := by
    have h := log_multiConeWeight_ge_K_terms K N R
    have hnn : 0 ≤ 2 * (K : ℝ) * Real.log (((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) + 2) := by
      have : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m124 (Nat.cast_nonneg R))
      exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [this]))
    dsimp only [W_mc]; linarith only [h, hnn]
  have hΩ_le : Ω ≤ W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n + 2)))))
    have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ => Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
    exact le_trans (le_mul_of_one_le_left hΩ_nn h1) hpref
  have hW_le : Real.log (Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 ≤ 15000 * U_w := by
    have harg : Ω * (B_exp : ℝ) + 2 ≤
        Real.exp (6500 * E_sub) * (W_mc + 2) * (L_sm + 2) ^ (2 : ℕ) * (2 * ((D : ℝ) + 2) * (H_max + 2)) * 2 := by
      have h1 : Ω * (B_exp : ℝ) ≤ (W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ)) * (2 * (D : ℝ) * H_max) :=
        mul_le_mul hΩ_le hB_le (Nat.cast_nonneg B_exp) (by positivity)
      have hL2' : L_sm ^ (2 : ℕ) ≤ (L_sm + 2) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hLsm_ge1]) (by linarith only [hLsm_ge1]) 2
      have hDH : 2 * (D : ℝ) * H_max ≤ 2 * ((D : ℝ) + 2) * (H_max + 2) := by
        have hH2 : 2 ≤ H_max := le_max_left 2 _
        nlinarith only [Nat.cast_nonneg (α := ℝ) D, hH2]
      have hge2 : 2 ≤ Real.exp (6500 * E_sub) * (W_mc + 2) * (L_sm + 2) ^ (2 : ℕ) * (2 * ((D : ℝ) + 2) * (H_max + 2)) := by
        have h1' : 1 ≤ Real.exp (6500 * E_sub) := Real.one_le_exp (by positivity)
        have h2' : 2 ≤ W_mc + 2 := by linarith only [hWmc_ge2]
        have h3' : 1 ≤ (L_sm + 2) ^ (2 : ℕ) := one_le_pow₀ (by linarith only [hLsm_ge1])
        have h4' : 1 ≤ 2 * ((D : ℝ) + 2) * (H_max + 2) := by
          have : 2 ≤ H_max := le_max_left 2 _; nlinarith only [Nat.cast_nonneg (α := ℝ) D, this]
        have ha : 2 ≤ Real.exp (6500 * E_sub) * (W_mc + 2) := le_trans h2' (le_mul_of_one_le_left (by linarith only [h2']) h1')
        exact le_trans ha (le_mul_of_one_le_right (by linarith only [ha]) (one_le_mul_of_one_le_of_one_le h3' h4')) |> fun h => by rwa [← mul_assoc] at h
      have hprod : (W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ)) * (2 * (D : ℝ) * H_max) ≤
          Real.exp (6500 * E_sub) * (W_mc + 2) * (L_sm + 2) ^ (2 : ℕ) * (2 * ((D : ℝ) + 2) * (H_max + 2)) := by
        have ha : W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) ≤ Real.exp (6500 * E_sub) * (W_mc + 2) * (L_sm + 2) ^ (2 : ℕ) := by
          have h1' := mul_le_mul (show W_mc ≤ W_mc + 2 by linarith) hL2' (sq_nonneg _) (by linarith only [hWmc_ge2])
          have h2' := mul_le_mul_of_nonneg_left h1' (Real.exp_pos (6500 * E_sub)).le
          linarith only [h2',
            show Real.exp (6500 * E_sub) * (W_mc * L_sm ^ (2 : ℕ)) = W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) by ring,
            show Real.exp (6500 * E_sub) * ((W_mc + 2) * (L_sm + 2) ^ (2 : ℕ)) = Real.exp (6500 * E_sub) * (W_mc + 2) * (L_sm + 2) ^ (2 : ℕ) by ring]
        exact mul_le_mul ha hDH (by positivity) (by positivity)
      linarith only [h1, hprod, hge2]
    have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ => Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
    have hlog := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog
    have hE_le : E_sub ≤ 2 * L := E_sub_le_two_L_m124 hL3
    have hLD_nn : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg D)
    have hLsm_nn : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have hWmc_nn : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have hHmax_nn : 0 ≤ Real.log (H_max + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
    dsimp only [U_w]
    linarith only [hlog, hE_le, hn_le_4LK, h2K_le_logW, log_two_le_one_m124, hL3, hLD_nn, hLsm_nn, hWmc_nn, hHmax_nn]
  have hW_nn : 0 ≤ Real.log (Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 := by
    have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ => Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
    have : 0 ≤ Real.log (Ω * (B_exp : ℝ) + 2) := log_add_two_nonneg_m124 (mul_nonneg hΩ_nn (Nat.cast_nonneg B_exp))
    linarith only [this, Nat.cast_nonneg (α := ℝ) n]
  have hW3 : (Real.log (Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) ≤ 15000 ^ (3 : ℕ) * U_w ^ (3 : ℕ) := by
    have h := pow_le_pow_left₀ hW_nn hW_le 3; rwa [mul_pow] at h
  have h15000_exp : (15000 : ℝ) ^ (3 : ℕ) + 2 ≤ Real.exp (100 * E_sub) := by
    have h1 : (15000 : ℝ) ^ (3 : ℕ) + 2 ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
    have h2 : (2 : ℝ) ^ (100 : ℕ) ≤ Real.exp 100 := by
      have ha : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ (100 : ℕ) ≤ (Real.exp 1) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) ha 100
        _ = Real.exp 100 := by rw [← Real.exp_natCast_mul]; norm_num
    exact le_trans (le_trans h1 h2) (Real.exp_le_exp.mpr (by linarith only [hE_ge1]))
  have hcomb1 : -Real.log (|(D : ℝ) * (Real.log (c : ℝ) - Real.log (u : ℝ))|) ≤
      W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * (15000 ^ (3 : ℕ) * U_w ^ (3 : ℕ)) := by
    have harch_log := Real.log_le_log (Real.exp_pos _) harch
    rw [Real.log_exp] at harch_log
    have hprod := mul_le_mul hpref hW3 (pow_nonneg hW_nn 3) (by positivity)
    linarith only [harch_log, hprod]
  have hlogD_le : Real.log (D : ℝ) + 1 ≤ 2 * (W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ)) := by
    have h1 : Real.log (D : ℝ) + 1 ≤ U_w := by
      have hD_le : Real.log (D : ℝ) ≤ Real.log ((D : ℝ) + 2) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < D)) (by linarith)
      have ha1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
      have ha2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
      have ha3 : 0 ≤ Real.log (H_max + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
      dsimp only [U_w]; linarith only [hD_le, hL3, ha1, ha2, ha3]
    have hU_le : U_w ≤ U_w ^ (3 : ℕ) := le_self_pow₀ (by linarith only [hUw_ge3]) (by omega)
    have hge1 : 1 ≤ W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith only [hWmc_ge2]) (Real.one_le_exp (by positivity)))
        (one_le_pow₀ hLsm_ge1)
    have h2 : U_w ^ (3 : ℕ) ≤ W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) :=
      le_mul_of_one_le_left (by positivity) hge1
    linarith only [h1, hU_le, h2, show 0 ≤ W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) by positivity]
  have hfin := mul_le_mul_of_nonneg_right h15000_exp
    (by positivity : 0 ≤ W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ))
  have hexp_eq : Real.exp (100 * E_sub) * (W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ)) =
      W_mc * Real.exp (6600 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) := by
    rw [show Real.exp (100 * E_sub) * (W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ)) =
        W_mc * (Real.exp (100 * E_sub) * Real.exp (6500 * E_sub)) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) by ring,
        ← Real.exp_add]; congr 4; ring
  linarith only [hlog_cu, hlog_vu, hcomb1, hlogD_le, hfin, hexp_eq]

set_option maxHeartbeats 1200000 in
/-- **정리 124.3 (`c_exp_padic_per_prime_multiCone_subpoly`)**:
다중-광선 $(D, N)$-유리원뿔 + 임의 $S_{\mathrm{small}}$ $p$-진 부치 상계!
(모든 $D \ge 1$ — 짝수·홀수 모두 성립, `z`의 소인수분해와 완전 독립!) -/
theorem c_exp_padic_per_prime_multiCone_subpoly {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ}
    {x y z R_rem M_sm R M_val p : ℕ}
    (hD : 1 ≤ D) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hrel : x + y = z ∨ x + z = y)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ))
    (hrem_le : multiConeRemRad S_small D N e (x * y) ≤ R_rem)
    (hsm_le : coneSmallPart S_small (x * y) ≤ M_sm)
    (hrad_le : rad (x * y) ≤ R)
    (hxM : x ≤ M_val) (hyM : y ≤ M_val)
    (hp : p.Prime) (hpz : p ∣ z) :
    (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
      (p : ℝ) * multiConeWeight K N R *
        Real.exp (6600 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) *
        (Real.log ((p : ℝ) + 2) + Real.log (R_rem : ℝ) + Real.log ((D : ℝ) + 2) +
          Real.log (Real.log ((M_sm : ℝ) + 2) + 2) +
          Real.log (multiConeWeight K N R + 2) +
          Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ (3 : ℕ) := by
  set L : ℝ := Real.log (R_rem : ℝ)
  set L2 : ℝ := log2R (R_rem : ℝ)
  set L3 : ℝ := log3R (R_rem : ℝ)
  set E_sub : ℝ := L * L3 / L2
  set L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
  set W_mc : ℝ := multiConeWeight K N R
  set H_max : ℝ := max 2 (Real.log (M_val : ℝ))
  set U_w : ℝ := Real.log ((p : ℝ) + 2) + L + Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (W_mc + 2) + Real.log (H_max + 2)
  have hMsm_pos : 1 ≤ M_sm := le_trans (coneSmallPart_pos S_small (x * y)) hsm_le
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hWmc_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N R
  have hUw_ge3 : 3 ≤ U_w := by
    have h0 : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg p)
    have h1 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg D)
    have h2 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have h3 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have h4 : 0 ≤ Real.log (H_max + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (M_val : ℝ))])
    dsimp only [U_w]; linarith only [hL3, h0, h1, h2, h3, h4]
  have hE_ge1 : 1 ≤ E_sub := by
    have hL2_gt1 := log2R_gt_one_m124 (R_rem : ℝ)
    have hL3_gt1 := log3R_gt_one_m124 (R_rem : ℝ)
    have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
    have hL_div : 1 ≤ L / L2 := by
      rw [one_le_div (by linarith only [hL2_gt1])]
      have h1 : L2 ≤ L / 2 := by
        rw [hL2_eq]
        have h := Real.log_le_sub_one_of_pos (div_pos (by linarith only [hL3]) (by norm_num : (0 : ℝ) < 2))
        rw [Real.log_div (by linarith only [hL3]) (by norm_num)] at h
        linarith only [h, Real.log_two_lt_d9]
      linarith only [h1, hL3]
    have hmul := mul_le_mul_of_nonneg_left hL3_gt1.le (show 0 ≤ L / L2 by positivity)
    linarith only [hL_div, hmul, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  by_cases hxy_eq : x = y
  · have hx1 : x = 1 := by
      subst hxy_eq
      have hle := Nat.le_of_dvd (by omega) (hcop_xy ▸ Nat.dvd_gcd dvd_rfl dvd_rfl)
      omega
    have hy1 : y = 1 := by omega
    have hz_le2 : z ≤ 2 := by rcases hrel with h | h <;> omega
    have hv_le : (z.factorization p : ℝ) * Real.log (p : ℝ) ≤ 1 := by
      have hpow : p ^ (z.factorization p) ≤ 2 := le_trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd z p)) hz_le2
      have h1 := Real.log_le_log (by exact_mod_cast pow_pos hp.pos _) (by exact_mod_cast hpow : ((p ^ (z.factorization p) : ℕ) : ℝ) ≤ 2)
      rw [Nat.cast_pow, Real.log_pow] at h1; linarith only [h1, log_two_le_one_m124]
    have hrhs_ge1 : 1 ≤ (p : ℝ) * W_mc * Real.exp (6600 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hp.one_le) (by linarith only [hWmc_ge2]))
            (Real.one_le_exp (by positivity)))
          (one_le_pow₀ hLsm_ge1))
        (one_le_pow₀ (by linarith only [hUw_ge3]))
    linarith only [hv_le, hrhs_ge1]
  have hxy_ge2 : 2 ≤ x * y := by
    have : 2 ≤ x ∨ 2 ≤ y := by omega
    rcases this with h | h <;> nlinarith only [h, hx, hy]
  set B_set := multiConeBasis S_small D N e x y
  have hprops := multiConeBasis_properties (S_small := S_small) (D := D) (N := N) (e := e) hx hy hcop_xy
  have hB_ne : B_set.Nonempty := by
    by_contra he
    have hempty : B_set = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    have hpx := multiConeBasis_prod_eq_left (S_small := S_small) (D := D) (N := N) (e := e) hx hy hcop_xy
    have hpy := multiConeBasis_prod_eq_right (S_small := S_small) (D := D) (N := N) (e := e) hx hy hcop_xy
    change ∏ q ∈ B_set, _ = _ at hpx hpy
    rw [hempty, Finset.prod_empty] at hpx hpy
    have h1 : x ^ D = 1 := by exact_mod_cast hpx.symm
    have h2 : y ^ D = 1 := by exact_mod_cast hpy.symm
    have hx1 : x = 1 := by by_contra hne; have : 2 ≤ x ^ D := le_trans (by omega) (Nat.le_self_pow (by omega) x); omega
    have hy1 : y = 1 := by by_contra hne; have : 2 ≤ y ^ D := le_trans (by omega) (Nat.le_self_pow (by omega) y); omega
    omega
  set n : ℕ := B_set.card
  have hn1 : 1 ≤ n := Finset.Nonempty.card_pos hB_ne
  let eB : Fin n ≃ B_set := (Fintype.equivFinOfCardEq (Fintype.card_coe B_set)).symm
  let qf : Fin n → ℕ := fun i => (eB i).1
  have hqf_mem : ∀ i : Fin n, qf i ∈ B_set := fun i => (eB i).2
  have hqf_inj : Function.Injective qf := fun i j h => eB.injective (Subtype.ext h)
  have hqf_prim : ∀ i : Fin n, PrimitiveNat (qf i) := fun i => hprops.1 (qf i) (hqf_mem i)
  have hqf_cop : ∀ i j : Fin n, i ≠ j → (qf i).Coprime (qf j) := fun i j hij =>
    hprops.2.1 (qf i) (hqf_mem i) (qf j) (hqf_mem j) (fun h => hij (hqf_inj h))
  have hqf_notp : ∀ i : Fin n, ¬ p ∣ qf i := fun i hpdvd => by
    have hp_xy : p ∣ x * y := hprops.2.2.1 (qf i) (hqf_mem i) p hp hpdvd
    rcases hp.dvd_mul.mp hp_xy with hpx | hpy
    · exact hp.not_dvd_one (hcop_xz ▸ Nat.dvd_gcd hpx hpz)
    · exact hp.not_dvd_one (hcop_yz ▸ Nat.dvd_gcd hpy hpz)
  let ex : Fin n → ℕ := fun i => multiConeExp S_small D N e x (qf i)
  let ey : Fin n → ℕ := fun i => multiConeExp S_small D N e y (qf i)
  have hex_prod : ∏ i : Fin n, (qf i : ℤ) ^ (ex i) = ((x ^ D : ℕ) : ℤ) := by
    rw [← multiConeBasis_prod_eq_left (S_small := S_small) (D := D) (N := N) (e := e) hx hy hcop_xy]
    exact (Fintype.prod_equiv eB _ (fun b : B_set => (b.1 : ℤ) ^ (multiConeExp S_small D N e x b.1)) (fun _ => rfl)).trans
      (Finset.prod_coe_sort B_set (fun q => (q : ℤ) ^ (multiConeExp S_small D N e x q)))
  have hey_prod : ∏ i : Fin n, (qf i : ℤ) ^ (ey i) = ((y ^ D : ℕ) : ℤ) := by
    rw [← multiConeBasis_prod_eq_right (S_small := S_small) (D := D) (N := N) (e := e) hx hy hcop_xy]
    exact (Fintype.prod_equiv eB _ (fun b : B_set => (b.1 : ℤ) ^ (multiConeExp S_small D N e y b.1)) (fun _ => rfl)).trans
      (Finset.prod_coe_sort B_set (fun q => (q : ℤ) ^ (multiConeExp S_small D N e y q)))
  have hex_ne_ey : ∏ i : Fin n, (qf i : ℤ) ^ (ex i) ≠ ∏ i : Fin n, (qf i : ℤ) ^ (ey i) := by
    rw [hex_prod, hey_prod]; intro heq
    have hnat : x ^ D = y ^ D := by exact_mod_cast heq
    exact hxy_eq ((Nat.pow_left_inj (by omega : D ≠ 0)).mp hnat)
  set V : ℕ := z.factorization p
  have hp_dvd_z : ((p : ℤ) ^ V) ∣ (z : ℤ) := by exact_mod_cast Nat.ordProj_dvd z p
  set B_exp : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((ex i : ℤ) - (ey i : ℤ)).natAbs)
  set Ω : ℝ := ∏ i : Fin n, Real.log (qf i : ℝ)
  have hΩ_eq : Ω = ∏ q ∈ B_set, Real.log (q : ℝ) :=
    (Fintype.prod_equiv eB (fun i => Real.log (qf i : ℝ)) (fun b : B_set => Real.log (b.1 : ℝ)) (fun _ => rfl)).trans
      (Finset.prod_coe_sort B_set (fun q => Real.log (q : ℝ)))
  have hpref := c_exp_baker_prefactor_multiCone_subpoly (S_small := S_small) (D := D) (N := N) (e := e)
    hx hy hcop_xy hL3 hrem_le hsm_le hrad_le
  dsimp only at hpref; rw [← hΩ_eq] at hpref
  have hpref_pad : (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤
      W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) := by
    have h2 : (2 : ℝ) ^ (255 * n + 105) ≤ (2 : ℝ) ^ (450 * n + 130) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ => Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
    have hnn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω :=
      mul_nonneg (pow_nonneg (log_add_two_nonneg_m124 (Nat.cast_nonneg n)) _) hΩ_nn
    have hm := mul_le_mul_of_nonneg_right h2 hnn
    linarith only [hpref, hm,
      show (2 : ℝ) ^ (255 * n + 105) * ((Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) =
        (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω by ring,
      show (2 : ℝ) ^ (450 * n + 130) * ((Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) =
        (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω by ring]
  have hB_le : (B_exp : ℝ) ≤ 2 * (D : ℝ) * H_max := by
    have h1 : ∀ i : Fin n, (((ex i : ℤ) - (ey i : ℤ)).natAbs : ℝ) ≤ 2 * (D : ℝ) * H_max := fun i => by
      have hterm : ∀ (ef : Fin n → ℕ) (m : ℕ), 1 ≤ m → m ≤ M_val →
          ∏ j : Fin n, (qf j : ℤ) ^ (ef j) = ((m ^ D : ℕ) : ℤ) → ((ef i : ℕ) : ℝ) ≤ 2 * (D : ℝ) * H_max := fun ef m hm hmM hpr => by
        have hq2 : (2 : ℕ) ≤ qf i := (hqf_prim i).1
        have hdvd : (qf i) ^ (ef i) ∣ m ^ D := by
          have hnat : ∏ j : Fin n, (qf j) ^ (ef j) = m ^ D := by exact_mod_cast hpr
          rw [← hnat]; exact Finset.dvd_prod_of_mem (fun j => (qf j) ^ (ef j)) (Finset.mem_univ i)
        have hle : (2 : ℕ) ^ (ef i) ≤ M_val ^ D :=
          le_trans (Nat.pow_le_pow_left hq2 _) (le_trans (Nat.le_of_dvd (pow_pos (by omega) D) hdvd) (Nat.pow_le_pow_left hmM D))
        have hlog := Real.log_le_log (by positivity) (by exact_mod_cast hle : ((2 ^ ef i : ℕ) : ℝ) ≤ ((M_val ^ D : ℕ) : ℝ))
        rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog
        have hlc : Real.log (M_val : ℝ) ≤ H_max := le_max_right 2 _
        have h1' : (ef i : ℝ) * (1 / 2) ≤ (D : ℝ) * H_max := by
          nlinarith only [hlog, log_two_ge_half_m124, hlc, Nat.cast_nonneg (α := ℝ) (ef i), Nat.cast_nonneg (α := ℝ) D]
        linarith only [h1']
      have hx_bd := hterm ex x hx hxM hex_prod
      have hy_bd := hterm ey y hy hyM hey_prod
      have habs : (((ex i : ℤ) - (ey i : ℤ)).natAbs : ℝ) ≤ max (ex i : ℝ) (ey i : ℝ) := by
        by_cases hge : ey i ≤ ex i
        · have : ((ex i : ℤ) - (ey i : ℤ)).natAbs = ex i - ey i := by omega
          rw [this]; exact le_trans (by exact_mod_cast Nat.sub_le (ex i) (ey i)) (le_max_left _ _)
        · have : ((ex i : ℤ) - (ey i : ℤ)).natAbs = ey i - ex i := by omega
          rw [this]; exact le_trans (by exact_mod_cast Nat.sub_le (ey i) (ex i)) (le_max_right _ _)
      exact le_trans habs (max_le hx_bd hy_bd)
    have hsup : ((Finset.univ.sup fun i : Fin n => ((ex i : ℤ) - (ey i : ℤ)).natAbs : ℕ) : ℝ) ≤ 2 * (D : ℝ) * H_max := by
      rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin n)) with he | hne
      · simp [he]; positivity
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup _ hne (fun i : Fin n => ((ex i : ℤ) - (ey i : ℤ)).natAbs)
        rw [hi₀]; exact h1 i₀
    dsimp only [B_exp]; rw [Nat.cast_max, Nat.cast_one]
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hH2 : 2 ≤ H_max := le_max_left 2 _
    exact max_le (by nlinarith only [hD1, hH2]) hsup
  have hn_le_4LK : (n : ℝ) ≤ 4 * L + 2 * (K : ℝ) + 2 := by
    set S_rem := multiConeRemPrimes S_small D N e (x * y)
    have hSrem_pf : (multiConeRemRad S_small D N e (x * y)).primeFactors = S_rem := by
      ext q; simp only [Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨hq, hdvd, _⟩
        obtain ⟨r, hr, hqr⟩ := prime_dvd_finset_prod_m124 hq hdvd
        rwa [(Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)).mp hqr]
      · intro hq
        exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1, Finset.dvd_prod_of_mem id hq, by have := multiConeRemRad_pos S_small D N e (x * y); omega⟩
    have hrad_eq : rad (multiConeRemRad S_small D N e (x * y)) = multiConeRemRad S_small D N e (x * y) := by
      unfold rad; rw [hSrem_pf]; rfl
    have hcard := card_primeFactors_le_four_log_div_log2_m124 hL3 (by rwa [hrad_eq] : rad (multiConeRemRad S_small D N e (x * y)) ≤ R_rem)
    rw [hSrem_pf] at hcard
    have h4L : (S_rem.card : ℝ) ≤ 4 * L := le_trans hcard (div_le_self (by positivity) (log2R_gt_one_m124 _).le)
    have hn_r : (n : ℝ) ≤ (S_rem.card : ℝ) + 2 * (K : ℝ) + 2 := by exact_mod_cast hprops.2.2.2
    linarith only [h4L, hn_r]
  have h2K_le_logW : 2 * (K : ℝ) ≤ Real.log (W_mc + 2) := by
    have h := log_multiConeWeight_ge_K_terms K N R
    have hnn : 0 ≤ 2 * (K : ℝ) * Real.log (((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) + 2) := by
      have : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m124 (Nat.cast_nonneg R))
      exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [this]))
    dsimp only [W_mc]; linarith only [h, hnn]
  have hΩ_le : Ω ≤ W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n + 2)))))
    have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ => Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
    exact le_trans (le_mul_of_one_le_left hΩ_nn h1) hpref
  have hW_le : Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 ≤ 15000 * U_w := by
    have harg : (p : ℝ) * Ω * (B_exp : ℝ) + 2 ≤
        ((p : ℝ) + 2) * Real.exp (6500 * E_sub) * (W_mc + 2) * (L_sm + 2) ^ (2 : ℕ) * (2 * ((D : ℝ) + 2) * (H_max + 2)) * 2 := by
      have h1 : (p : ℝ) * Ω * (B_exp : ℝ) ≤ ((p : ℝ) + 2) * (W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ)) * (2 * (D : ℝ) * H_max) := by
        have ha := mul_le_mul (show (p : ℝ) ≤ (p : ℝ) + 2 by linarith) hΩ_le
          (Finset.prod_nonneg fun i _ => Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))) (by positivity)
        exact mul_le_mul ha hB_le (Nat.cast_nonneg B_exp) (by positivity)
      have hL2' : L_sm ^ (2 : ℕ) ≤ (L_sm + 2) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hLsm_ge1]) (by linarith only [hLsm_ge1]) 2
      have hDH : 2 * (D : ℝ) * H_max ≤ 2 * ((D : ℝ) + 2) * (H_max + 2) := by
        have hH2 : 2 ≤ H_max := le_max_left 2 _; nlinarith only [Nat.cast_nonneg (α := ℝ) D, hH2]
      have hge2 : 2 ≤ ((p : ℝ) + 2) * Real.exp (6500 * E_sub) * (W_mc + 2) * (L_sm + 2) ^ (2 : ℕ) * (2 * ((D : ℝ) + 2) * (H_max + 2)) := by
        have hp2 : 2 ≤ (p : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) p]
        have h1' : 1 ≤ Real.exp (6500 * E_sub) := Real.one_le_exp (by positivity)
        have h2' : 1 ≤ W_mc + 2 := by linarith only [hWmc_ge2]
        have h3' : 1 ≤ (L_sm + 2) ^ (2 : ℕ) := one_le_pow₀ (by linarith only [hLsm_ge1])
        have h4' : 1 ≤ 2 * ((D : ℝ) + 2) * (H_max + 2) := by
          have : 2 ≤ H_max := le_max_left 2 _; nlinarith only [Nat.cast_nonneg (α := ℝ) D, this]
        have hrest : 1 ≤ Real.exp (6500 * E_sub) * (W_mc + 2) * (L_sm + 2) ^ (2 : ℕ) * (2 * ((D : ℝ) + 2) * (H_max + 2)) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1' h2') h3') h4'
        have hm := le_mul_of_one_le_right (by linarith only [hp2] : 0 ≤ (p : ℝ) + 2) hrest
        linarith only [hp2, hm,
          show ((p : ℝ) + 2) * (Real.exp (6500 * E_sub) * (W_mc + 2) * (L_sm + 2) ^ (2 : ℕ) * (2 * ((D : ℝ) + 2) * (H_max + 2))) =
            ((p : ℝ) + 2) * Real.exp (6500 * E_sub) * (W_mc + 2) * (L_sm + 2) ^ (2 : ℕ) * (2 * ((D : ℝ) + 2) * (H_max + 2)) by ring]
      have hprod : ((p : ℝ) + 2) * (W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ)) * (2 * (D : ℝ) * H_max) ≤
          ((p : ℝ) + 2) * Real.exp (6500 * E_sub) * (W_mc + 2) * (L_sm + 2) ^ (2 : ℕ) * (2 * ((D : ℝ) + 2) * (H_max + 2)) := by
        have ha : W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) ≤ Real.exp (6500 * E_sub) * (W_mc + 2) * (L_sm + 2) ^ (2 : ℕ) := by
          have h1' := mul_le_mul (show W_mc ≤ W_mc + 2 by linarith) hL2' (sq_nonneg _) (by linarith only [hWmc_ge2])
          have h2' := mul_le_mul_of_nonneg_left h1' (Real.exp_pos (6500 * E_sub)).le
          linarith only [h2',
            show Real.exp (6500 * E_sub) * (W_mc * L_sm ^ (2 : ℕ)) = W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) by ring,
            show Real.exp (6500 * E_sub) * ((W_mc + 2) * (L_sm + 2) ^ (2 : ℕ)) = Real.exp (6500 * E_sub) * (W_mc + 2) * (L_sm + 2) ^ (2 : ℕ) by ring]
        have hb := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (p : ℝ) + 2)
        have hc := mul_le_mul hb hDH (by positivity) (by positivity)
        linarith only [hc,
          show ((p : ℝ) + 2) * (Real.exp (6500 * E_sub) * (W_mc + 2) * (L_sm + 2) ^ (2 : ℕ)) * (2 * ((D : ℝ) + 2) * (H_max + 2)) =
            ((p : ℝ) + 2) * Real.exp (6500 * E_sub) * (W_mc + 2) * (L_sm + 2) ^ (2 : ℕ) * (2 * ((D : ℝ) + 2) * (H_max + 2)) by ring]
      linarith only [h1, hprod, hge2]
    have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ => Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
    have hlog := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog
    have hE_le : E_sub ≤ 2 * L := E_sub_le_two_L_m124 hL3
    have hlogp_nn : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg p)
    have hLD_nn : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg D)
    have hLsm_nn : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have hWmc_nn : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have hHmax_nn : 0 ≤ Real.log (H_max + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (M_val : ℝ))])
    dsimp only [U_w]
    linarith only [hlog, hE_le, hn_le_4LK, h2K_le_logW, log_two_le_one_m124, hL3, hlogp_nn, hLD_nn, hLsm_nn, hWmc_nn, hHmax_nn]
  have hW_nn : 0 ≤ Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 := by
    have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ => Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
    have : 0 ≤ Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) := log_add_two_nonneg_m124 (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hΩ_nn) (Nat.cast_nonneg B_exp))
    linarith only [this, Nat.cast_nonneg (α := ℝ) n]
  have hW3 : (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) ≤ 15000 ^ (3 : ℕ) * U_w ^ (3 : ℕ) := by
    have h := pow_le_pow_left₀ hW_nn hW_le 3; rwa [mul_pow] at h
  have h15000_exp : (15000 : ℝ) ^ (3 : ℕ) ≤ Real.exp (100 * E_sub) := by
    have h1 : (15000 : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
    have h2 : (2 : ℝ) ^ (100 : ℕ) ≤ Real.exp 100 := by
      have ha : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ (100 : ℕ) ≤ (Real.exp 1) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) ha 100
        _ = Real.exp 100 := by rw [← Real.exp_natCast_mul]; norm_num
    exact le_trans (le_trans h1 h2) (Real.exp_le_exp.mpr (by linarith only [hE_ge1]))
  have hV_step : (V : ℝ) * Real.log (p : ℝ) ≤
      (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
        (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) := by
    have hdiff_upgrade : ∀ (u v : Fin n → ℕ),
        ∏ i : Fin n, (qf i : ℤ) ^ (u i) ≠ ∏ i : Fin n, (qf i : ℤ) ^ (v i) →
        (max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)) = B_exp →
        ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (qf i : ℤ) ^ (u i) - ∏ i : Fin n, (qf i : ℤ) ^ (v i)) →
        (V : ℝ) * Real.log (p : ℝ) ≤
          (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
            (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) := fun u v huv hBeq hdvd => by
      have hpad := c_exp_padic_n_log_baker_primitive hn1 hp hqf_prim hqf_cop hqf_notp (fun h => huv (by rw [h])) hdvd
      dsimp only at hpad; rw [hBeq] at hpad
      have h95 : (2 : ℝ) ^ (255 * n + 95) ≤ (2 : ℝ) ^ (255 * n + 105) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ => Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
      have hnn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
          (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (log_add_two_nonneg_m124 (Nat.cast_nonneg n)) _) (Nat.cast_nonneg p)) hΩ_nn) (pow_nonneg hW_nn 3)
      have hmul := mul_le_mul_of_nonneg_right h95 hnn
      linarith only [hpad, hmul,
        show (2 : ℝ) ^ (255 * n + 95) * ((Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
            (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ)) =
          (2 : ℝ) ^ (255 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
            (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) by ring,
        show (2 : ℝ) ^ (255 * n + 105) * ((Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
            (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ)) =
          (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
            (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) by ring]
    rcases hrel with hsum | hdiff
    · rcases Nat.even_or_odd D with heven | hodd
      · have hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (qf i : ℤ) ^ (ex i) - ∏ i : Fin n, (qf i : ℤ) ^ (ey i)) := by
          rw [hex_prod, hey_prod, Nat.cast_pow, Nat.cast_pow]
          have h1 : (z : ℤ) = (x : ℤ) + (y : ℤ) := by omega
          exact dvd_trans hp_dvd_z (h1 ▸ int_add_dvd_pow_sub_pow_of_even_m124 (x : ℤ) (y : ℤ) heven)
        exact hdiff_upgrade ex ey hex_ne_ey rfl hdvd
      · have hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (qf i : ℤ) ^ (ex i) + ∏ i : Fin n, (qf i : ℤ) ^ (ey i)) := by
          rw [hex_prod, hey_prod, Nat.cast_pow, Nat.cast_pow]
          have h1 : (z : ℤ) = (x : ℤ) + (y : ℤ) := by omega
          exact dvd_trans hp_dvd_z (h1 ▸ int_add_dvd_pow_add_pow_of_odd_m124 (x : ℤ) (y : ℤ) hodd)
        exact c_exp_padic_n_log_baker_primitive_sum hn1 hp hqf_prim hqf_cop hqf_notp hdvd
    · have hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (qf i : ℤ) ^ (ey i) - ∏ i : Fin n, (qf i : ℤ) ^ (ex i)) := by
        rw [hey_prod, hex_prod, Nat.cast_pow, Nat.cast_pow]
        have h1 : (z : ℤ) = (y : ℤ) - (x : ℤ) := by omega
        exact dvd_trans hp_dvd_z (h1 ▸ sub_dvd_pow_sub_pow (y : ℤ) (x : ℤ) D)
      have hB_sym : (max 1 (Finset.univ.sup fun i : Fin n => ((ey i : ℤ) - (ex i : ℤ)).natAbs)) = B_exp := by
        congr 1; refine Finset.sup_congr rfl fun i _ => ?_
        rw [show (ey i : ℤ) - (ex i : ℤ) = -((ex i : ℤ) - (ey i : ℤ)) by ring, Int.natAbs_neg]
      exact hdiff_upgrade ey ex hex_ne_ey.symm hB_sym hdvd
  have hcomb1 : (V : ℝ) * Real.log (p : ℝ) ≤
      (p : ℝ) * (W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ)) * (15000 ^ (3 : ℕ) * U_w ^ (3 : ℕ)) := by
    have h1 := mul_le_mul_of_nonneg_left hpref_pad (Nat.cast_nonneg (α := ℝ) p)
    have h2 := mul_le_mul h1 hW3 (pow_nonneg hW_nn 3) (by positivity)
    linarith only [hV_step, h2,
      show (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
          (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) =
        (p : ℝ) * ((2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) *
          (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) by ring]
  have hfin := mul_le_mul_of_nonneg_right h15000_exp
    (by positivity : 0 ≤ (p : ℝ) * W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ))
  have hexp_eq : Real.exp (100 * E_sub) * ((p : ℝ) * W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ)) =
      (p : ℝ) * W_mc * Real.exp (6600 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) := by
    rw [show Real.exp (100 * E_sub) * ((p : ℝ) * W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ)) =
        (p : ℝ) * W_mc * (Real.exp (100 * E_sub) * Real.exp (6500 * E_sub)) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) by ring,
        ← Real.exp_add]; congr 4; ring
  linarith only [hcomb1, hfin, hexp_eq,
    show (p : ℝ) * (W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ)) * (15000 ^ (3 : ℕ) * U_w ^ (3 : ℕ)) =
      15000 ^ (3 : ℕ) * ((p : ℝ) * W_mc * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ)) by ring]

end MultiConeBasis

/-! ## Section 2: 아르키메데스 교량(Archimedean-Bridge) 단면 붕괴 및 비대칭 다중거듭제곱 Fermat–Catalan 돌파 -/

section ArchimedeanBridgeBreakthrough

private lemma log_le_three_rpow_third_m124 {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ 3 * t ^ ((1 : ℝ) / 3) := by
  have ht_pos : 0 < t := by linarith only [ht]
  have h1 : Real.log (t ^ ((1 : ℝ) / 3)) ≤ t ^ ((1 : ℝ) / 3) := by
    linarith only [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos ((1 : ℝ) / 3))]
  rw [Real.log_rpow ht_pos] at h1
  linarith only [h1]

private lemma universal_log_cube_bootstrap_m124 {H A C₁ C₂ : ℝ}
    (hA : 1 ≤ A) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hbd : H ≤ A * (Real.log (C₁ * H + 2) + C₂) ^ (3 : ℕ)) :
    H ≤ (2 : ℝ) ^ (20 : ℕ) * A * (Real.log (C₁ * A + 2) + C₂) ^ (3 : ℕ) := by
  set U : ℝ := Real.log (C₁ * A + 2) + C₂
  have hCA_ge1 : 1 ≤ C₁ * A := by nlinarith only [hA, hC₁]
  have hlogCA_ge1 : 1 ≤ Real.log (C₁ * A + 2) :=
    le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by linarith only [hCA_ge1]))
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
      linarith only [h1, hlogU, log_two_le_one_m124]
    nlinarith only [hsum, hU_ge2, hlogt_nn]
  have ht13_ge1 : 1 ≤ t ^ ((1 : ℝ) / 3) := Real.one_le_rpow ht_gt1.le (by norm_num)
  have hbase_le : Real.log t + 15 ≤ 18 * t ^ ((1 : ℝ) / 3) := by
    have hlt := log_le_three_rpow_third_m124 ht_gt1.le
    linarith only [hlt, ht13_ge1]
  have hcube_le : (Real.log (C₁ * H + 2) + C₂) ^ (3 : ℕ) ≤ 18 ^ (3 : ℕ) * t * U ^ (3 : ℕ) := by
    have hnn : 0 ≤ Real.log (C₁ * H + 2) + C₂ := by
      have hlog1 : 0 ≤ Real.log (C₁ * H + 2) := log_add_two_nonneg_m124 (mul_nonneg (by linarith only [hC₁]) (lt_trans hH₀_pos hgt).le)
      linarith only [hlog1, hC₂]
    have hc1 := pow_le_pow_left₀ hnn (le_trans hlog_le (mul_le_mul_of_nonneg_right hbase_le hU_pos.le)) 3
    have hrhs : (18 * t ^ ((1 : ℝ) / 3) * U) ^ (3 : ℕ) = 18 ^ (3 : ℕ) * t * U ^ (3 : ℕ) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (t ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul ht_pos.le]
      norm_num
    linarith only [hc1, hrhs]
  have hcontra : H ≤ 18 ^ (3 : ℕ) * t * A * U ^ (3 : ℕ) := by
    have h1 := mul_le_mul_of_nonneg_left hcube_le (by linarith only [hA])
    linarith only [hbd, h1, show A * (18 ^ (3 : ℕ) * t * U ^ (3 : ℕ)) = 18 ^ (3 : ℕ) * t * A * U ^ (3 : ℕ) by ring]
  rw [hH_eq] at hcontra
  have hAU : 0 < t * A * U ^ (3 : ℕ) := by positivity
  have hbig : 18 ^ (3 : ℕ) * (t * A * U ^ (3 : ℕ)) < (2 : ℝ) ^ (20 : ℕ) * (t * A * U ^ (3 : ℕ)) :=
    mul_lt_mul_of_pos_right (by norm_num) hAU
  have hH₀_rw : t * H₀ = (2 : ℝ) ^ (20 : ℕ) * (t * A * U ^ (3 : ℕ)) := by dsimp only [H₀]; ring
  linarith only [hcontra, hbig, hH₀_rw]

private lemma finsupp_sum_apply_m124 {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℕ) (p : ℕ) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private lemma log_five_prod_le_m124 {A K P W L : ℝ}
    (hA : 2 ≤ A) (hK : 2 ≤ K) (hP : 0 ≤ P) (hW : 2 ≤ W) (hL : 1 ≤ L)
    (harg : A + 2 ≤ 3 * (K + 2) * (P + 2) * (W + 2) ^ (2 : ℕ) * (L + 2) ^ (2 : ℕ)) :
    Real.log (A + 2) ≤ Real.log (K + 2) + Real.log (P + 2) + 2 * Real.log (W + 2) + 2 * Real.log (L + 2) + 2 := by
  have hA2 : 0 < A + 2 := by linarith only [hA]
  have hK2 : 0 < K + 2 := by linarith only [hK]
  have hP2 : 0 < P + 2 := by linarith only [hP]
  have hW2 : 0 < W + 2 := by linarith only [hW]
  have hL2 : 0 < L + 2 := by linarith only [hL]
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hlog := Real.log_le_log hA2 harg
  rw [Real.log_mul (mul_pos (mul_pos (mul_pos h3 hK2) hP2) (pow_pos hW2 2)).ne' (pow_pos hL2 2).ne',
      Real.log_mul (mul_pos (mul_pos h3 hK2) hP2).ne' (pow_pos hW2 2).ne',
      Real.log_mul (mul_pos h3 hK2).ne' hP2.ne',
      Real.log_mul h3.ne' hK2.ne', Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
    have h3e : (3 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [h1, h2]
    have h := Real.log_le_log h3 h3e; rwa [Real.log_exp] at h
  linarith only [hlog, hlog3]

private lemma log_four_prod_le_m124 {A K L M Q : ℝ}
    (hA : 2 ≤ A) (hK : 2 ≤ K) (hL : 1 ≤ L) (hM : 2 ≤ M) (hQ : 1 ≤ Q)
    (harg : A + 2 ≤ 3 * (K + 2) * (L + 2) ^ (2 : ℕ) * (M + 2) * (Q + 2)) :
    Real.log (A + 2) ≤ Real.log (K + 2) + 2 * Real.log (L + 2) + Real.log (M + 2) + Real.log (Q + 2) + 2 := by
  have hA2 : 0 < A + 2 := by linarith only [hA]
  have hK2 : 0 < K + 2 := by linarith only [hK]
  have hL2 : 0 < L + 2 := by linarith only [hL]
  have hM2 : 0 < M + 2 := by linarith only [hM]
  have hQ2 : 0 < Q + 2 := by linarith only [hQ]
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hlog := Real.log_le_log hA2 harg
  rw [Real.log_mul (mul_pos (mul_pos (mul_pos h3 hK2) (pow_pos hL2 2)) hM2).ne' hQ2.ne',
      Real.log_mul (mul_pos (mul_pos h3 hK2) (pow_pos hL2 2)).ne' hM2.ne',
      Real.log_mul (mul_pos h3 hK2).ne' (pow_pos hL2 2).ne',
      Real.log_mul h3.ne' hK2.ne', Real.log_pow] at hlog
  push_cast at hlog
  have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
    have h3e : (3 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [h1, h2]
    have h := Real.log_le_log h3 h3e; rwa [Real.log_exp] at h
  linarith only [hlog, hlog3]

/-- 교량 대상 단일 변 `z`의 잔여 소수 합 `P_rem(z)`:
    - `2 ∣ z`이면 `e2 = z.factorization 2`의 `(D, N)`-유리원뿔 바깥 잔여 소수 합 (`coneRemRad = 1`이면 `0`!).
    - `¬ 2 ∣ z`이면 `S_small` 바깥의 `z`의 소인수 합. -/
noncomputable def bridgePrimeSum (S_small : Finset ℕ) (D N z : ℕ) : ℕ :=
  if 2 ∣ z then ∑ p ∈ coneRemPrimes S_small D N (z.factorization 2) z, p
  else ∑ p ∈ z.primeFactors.filter (· ∉ S_small), p

private lemma bridge_log_z_decomp_even {S_small : Finset ℕ} {D N z : ℕ} (hz : 1 ≤ z) :
    Real.log (z : ℝ) ≤
      Real.log ((coneSmallPart S_small z : ℝ) + 2) +
      (∑ p ∈ conePrimes S_small D N (z.factorization 2) z, (z.factorization p : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ coneRemPrimes S_small D N (z.factorization 2) z, (z.factorization p : ℝ) * Real.log (p : ℝ)) := by
  have hlog_z : Real.log (z : ℝ) = ∑ p ∈ z.primeFactors, (z.factorization p : ℝ) * Real.log (p : ℝ) := by
    conv_lhs => arg 1; arg 1; rw [Nat.prod_primeFactors_pow_factorization (by omega : z ≠ 0)]
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
    · intro p hp; exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hs1 : ∑ p ∈ z.primeFactors, (z.factorization p : ℝ) * Real.log (p : ℝ) =
      (∑ p ∈ z.primeFactors.filter (· ∈ S_small), (z.factorization p : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ z.primeFactors.filter (· ∉ S_small), (z.factorization p : ℝ) * Real.log (p : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not z.primeFactors (· ∈ S_small)]
  have hs2 : ∑ p ∈ z.primeFactors.filter (· ∉ S_small), (z.factorization p : ℝ) * Real.log (p : ℝ) =
      (∑ p ∈ conePrimes S_small D N (z.factorization 2) z, (z.factorization p : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ coneRemPrimes S_small D N (z.factorization 2) z, (z.factorization p : ℝ) * Real.log (p : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (z.primeFactors.filter (· ∉ S_small))
          (fun p => inRatCone D N (z.factorization 2) z p)]
    congr 1
    · unfold conePrimes; rw [Finset.filter_filter]
    · unfold coneRemPrimes; rw [Finset.filter_filter]
  have hsm : ∑ p ∈ z.primeFactors.filter (· ∈ S_small), (z.factorization p : ℝ) * Real.log (p : ℝ) =
      Real.log (coneSmallPart S_small z : ℝ) := log_coneSmallPart_eq_sum.symm
  have hlogM : Real.log (coneSmallPart S_small z : ℝ) ≤ Real.log ((coneSmallPart S_small z : ℝ) + 2) :=
    Real.log_le_log (by exact_mod_cast coneSmallPart_pos S_small z)
      (by exact_mod_cast (by omega : coneSmallPart S_small z ≤ coneSmallPart S_small z + 2))
  linarith only [hlog_z, hs1, hs2, hsm, hlogM]

private lemma bridge_log_z_decomp_odd {S_small : Finset ℕ} {z : ℕ} (hz : 1 ≤ z) :
    Real.log (z : ℝ) ≤
      Real.log ((coneSmallPart S_small z : ℝ) + 2) +
      (∑ p ∈ z.primeFactors.filter (· ∉ S_small), (z.factorization p : ℝ) * Real.log (p : ℝ)) := by
  have hlog_z : Real.log (z : ℝ) = ∑ p ∈ z.primeFactors, (z.factorization p : ℝ) * Real.log (p : ℝ) := by
    conv_lhs => arg 1; arg 1; rw [Nat.prod_primeFactors_pow_factorization (by omega : z ≠ 0)]
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
    · intro p hp; exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hs1 : ∑ p ∈ z.primeFactors, (z.factorization p : ℝ) * Real.log (p : ℝ) =
      (∑ p ∈ z.primeFactors.filter (· ∈ S_small), (z.factorization p : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ z.primeFactors.filter (· ∉ S_small), (z.factorization p : ℝ) * Real.log (p : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not z.primeFactors (· ∈ S_small)]
  have hsm : ∑ p ∈ z.primeFactors.filter (· ∈ S_small), (z.factorization p : ℝ) * Real.log (p : ℝ) =
      Real.log (coneSmallPart S_small z : ℝ) := log_coneSmallPart_eq_sum.symm
  have hlogM : Real.log (coneSmallPart S_small z : ℝ) ≤ Real.log ((coneSmallPart S_small z : ℝ) + 2) :=
    Real.log_le_log (by exact_mod_cast coneSmallPart_pos S_small z)
      (by exact_mod_cast (by omega : coneSmallPart S_small z ≤ coneSmallPart S_small z + 2))
  linarith only [hlog_z, hs1, hsm, hlogM]

set_option maxHeartbeats 1200000 in
/-- **주정리 124.4 (`unconditional_archimedean_bridge_one_side_collapse_abc`)**:
**아르키메데스 교량(Archimedean-Bridge) 단면 붕괴 주정리!**
임의의 `R0 : ℕ`에 대해 `C > 0`가 존재하여, 임의의 `D ≥ 1, N, K`, 임의의 $K$개 미지 지수 척도 `e : Fin K → ℕ`
(**소수 앵커 불필요!**), 임의의 `S_small`, 서로소 `x, y, z ≥ 1` (`x + y = z ∨ x + z = y`)에 대해,
**오직 두 변 `x * y`의 잔여 근기만 `multiConeRemRad S_small D N e (x * y) ≤ R0`이면**,
단일 교량 변 `z`의 $p$-진 Baker + `(x, y)`의 아르키메데스 Baker 교량으로 `max y z`를 완전히 제어한다:
$$\log(\max(y, z)) \le C \cdot \left(1 + \frac{L_{\mathrm{cn}}}{D} + P_{\mathrm{rem}}(z)\right) \cdot W_{\mathrm{mc}} \cdot L_{\mathrm{sm}}^2 \cdot \left(\log(D + 2) + \log(P_{\mathrm{rem}}(z) + 2) + \log(L_{\mathrm{sm}} + 2) + \log(W_{\mathrm{mc}} + 2)\right)^3!$$ -/
theorem unconditional_archimedean_bridge_one_side_collapse_abc (R0 : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D N K : ℕ) (e : Fin K → ℕ) (S_small : Finset ℕ) (x y z : ℕ),
        1 ≤ D → 1 ≤ x → 1 ≤ y → 1 ≤ z →
        x.Coprime y → x.Coprime z → y.Coprime z →
        (x + y = z ∨ x + z = y) →
        multiConeRemRad S_small D N e (x * y) ≤ R0 →
        let M_sm : ℕ := coneSmallPart S_small (x * y * z)
        let R : ℕ := rad (x * y * z)
        let L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
        let L_cn : ℝ := (N : ℝ) * Real.log ((R : ℝ) + 2) + 2
        let W_mc : ℝ := multiConeWeight K N R
        let P_z : ℕ := bridgePrimeSum S_small D N z
        Real.log ((max y z : ℕ) : ℝ) ≤
          C * (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_mc * L_sm ^ (2 : ℕ) *
            (Real.log ((D : ℝ) + 2) + Real.log ((P_z : ℝ) + 2) +
              Real.log (L_sm + 2) + Real.log (W_mc + 2)) ^ (3 : ℕ) := by
  set R_b : ℕ := max R0 21
  have hRb_ge21 : 21 ≤ R_b := le_max_right R0 21
  have hL3 : 3 ≤ Real.log (R_b : ℝ) := by
    have he3 : Real.exp 3 ≤ (21 : ℝ) := by
      have h1 : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
      have h2 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
      have h3 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 3
      linarith only [h2, h3, show (2.72 : ℝ) ^ (3 : ℕ) ≤ 21 by norm_num]
    have h4 := Real.log_le_log (Real.exp_pos 3) (le_trans he3 (by exact_mod_cast hRb_ge21 : (21 : ℝ) ≤ (R_b : ℝ)))
    rwa [Real.log_exp] at h4
  set L_b : ℝ := Real.log (R_b : ℝ)
  set E_b : ℝ := L_b * log3R (R_b : ℝ) / log2R (R_b : ℝ)
  set K_b : ℝ := 6 * Real.exp (6600 * E_b)
  have hEb_nn : 0 ≤ E_b := by
    have := log2R_gt_one_m124 (R_b : ℝ); have := log3R_gt_one_m124 (R_b : ℝ); positivity
  have hKb_ge6 : 6 ≤ K_b := by
    have h1 : 1 ≤ Real.exp (6600 * E_b) := Real.one_le_exp (by positivity)
    dsimp only [K_b]; linarith only [h1]
  set C_big : ℝ := (2 : ℝ) ^ (20 : ℕ) * K_b * (Real.log (K_b + 2) + L_b + 12) ^ (3 : ℕ)
  have hC_pos : 0 < C_big := by
    have : 0 ≤ Real.log (K_b + 2) := Real.log_nonneg (by linarith only [hKb_ge6])
    positivity
  refine ⟨C_big, hC_pos, fun D N K e S_small x y z hD hx hy hz hcop_xy hcop_xz hcop_yz hrel hrem_le => ?_⟩
  intro M_sm R L_sm L_cn W_mc P_z
  set M_val : ℕ := max y z
  have hMval_ge1 : 1 ≤ M_val := le_trans hy (le_max_left y z)
  have hx_le_M : x ≤ M_val := by rcases hrel with h | h <;> dsimp only [M_val] <;> omega
  have hy_le_M : y ≤ M_val := le_max_left y z
  have hMsm_pos : 1 ≤ M_sm := coneSmallPart_pos S_small (x * y * z)
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hLcn_ge2 : 2 ≤ L_cn := by
    have hnn : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m124 (Nat.cast_nonneg R))
    dsimp only [L_cn]; linarith only [hnn]
  have hWmc_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N R
  have hLD_ge1 : 1 ≤ Real.log ((D : ℝ) + 2) :=
    le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ D + 2)))
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hsm_xy : coneSmallPart S_small (x * y) ≤ M_sm :=
    coneSmallPart_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) hz (hcop_xz.mul_left hcop_yz)
  have hsm_z : coneSmallPart S_small z ≤ M_sm := by
    have h1 : coneSmallPart S_small z ≤ coneSmallPart S_small (z * (x * y)) :=
      coneSmallPart_le_of_coprime_left hz (Nat.mul_pos (by omega) (by omega)) (hcop_xz.symm.mul_right hcop_yz.symm)
    have heq : z * (x * y) = x * y * z := by ring
    rwa [heq] at h1
  have hrad_sub : ∀ u v : ℕ, u.Coprime v → rad u ≤ rad (u * v) := fun u v huv => by
    unfold rad
    have hpos : 0 < ∏ q ∈ (u * v).primeFactors, q := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
    exact Nat.le_of_dvd hpos (Finset.prod_dvd_prod_of_subset _ _ id (by rw [huv.primeFactors_mul]; exact Finset.subset_union_left))
  have hrad_xy : rad (x * y) ≤ R := hrad_sub (x * y) z (hcop_xz.mul_left hcop_yz)
  have hrad_z : rad z ≤ R := by
    have h1 := hrad_sub z (x * y) (hcop_xz.symm.mul_right hcop_yz.symm)
    rwa [show z * (x * y) = x * y * z by ring] at h1
  have hrem_Rb : multiConeRemRad S_small D N e (x * y) ≤ R_b := le_trans hrem_le (le_max_left R0 21)
  set H : ℝ := max 2 (Real.log (M_val : ℝ))
  have hH_ge2 : 2 ≤ H := le_max_left 2 _
  have hlogM_le_H : Real.log (M_val : ℝ) ≤ H := le_max_right 2 _
  set C₂ : ℝ := 2 + L_b + Real.log ((D : ℝ) + 2) + Real.log ((P_z : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (W_mc + 2)
  have hC₂_ge6 : 6 ≤ C₂ := by
    have h1 : 0 ≤ Real.log ((P_z : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg P_z)
    have h2 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have h3 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    dsimp only [C₂]; linarith only [hL3, hLD_ge1, h1, h2, h3]
  have hlogH_nn : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_ge2])
  -- Helper: bound `v_p(z) * log p` for ANY prime `p ∣ z` with `p ≤ P_bound`!
  have hpad_z : ∀ p : ℕ, p.Prime → p ∣ z → (p : ℝ) ≤ (P_z : ℝ) + 2 →
      (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
        (p : ℝ) * W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := fun p hp hpz hp_le => by
    have hpad := c_exp_padic_per_prime_multiCone_subpoly (S_small := S_small) (D := D) (N := N) (e := e)
      (R_rem := R_b) (M_sm := M_sm) (R := R) (M_val := M_val)
      hD hx hy hz hcop_xy hcop_xz hcop_yz hrel hL3 hrem_Rb hsm_xy hrad_xy hx_le_M hy_le_M hp hpz
    have hlogp_le : Real.log ((p : ℝ) + 2) ≤ Real.log ((P_z : ℝ) + 2) + 2 := by
      have hp2 : (p : ℝ) + 2 ≤ 2 * ((P_z : ℝ) + 2) := by linarith only [hp_le, Nat.cast_nonneg (α := ℝ) P_z]
      have h := Real.log_le_log (by positivity) hp2
      rw [Real.log_mul (by norm_num) (by positivity)] at h
      linarith only [h, log_two_le_one_m124]
    have harg_le : Real.log ((p : ℝ) + 2) + L_b + Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) +
        Real.log (W_mc + 2) + Real.log (H + 2) ≤ Real.log (H + 2) + C₂ := by
      dsimp only [C₂]; linarith only [hlogp_le]
    have harg_nn : 0 ≤ Real.log ((p : ℝ) + 2) + L_b + Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) +
        Real.log (W_mc + 2) + Real.log (H + 2) := by
      have h0 : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg p)
      have h1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
      have h2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
      linarith only [h0, hL3, hLD_ge1, h1, h2, hlogH_nn]
    exact le_trans hpad (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ harg_nn harg_le 3) (by positivity))
  -- Step 1: Bound `Real.log z ≤ L_sm + (4 * L_cn / D + P_z) * W_mc * exp(6600 E_b) * L_sm^2 * (log(H+2) + C₂)^3`!
  have hlogz_bd : Real.log (z : ℝ) ≤ L_sm +
      (4 * L_cn / (D : ℝ) + (P_z : ℝ)) * W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) *
        (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
    have hlogM_z : Real.log ((coneSmallPart S_small z : ℝ) + 2) ≤ L_sm :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : coneSmallPart S_small z + 2 ≤ M_sm + 2))
    by_cases h2z : 2 ∣ z
    · have hPz_eq : P_z = ∑ p ∈ coneRemPrimes S_small D N (z.factorization 2) z, p := by
        dsimp only [P_z]; unfold bridgePrimeSum; simp [h2z]
      have hdec := bridge_log_z_decomp_even (S_small := S_small) (D := D) (N := N) hz
      -- Cone sum on `z` via `2`-adic Baker!
      have h2bd := hpad_z 2 Nat.prime_two h2z (by exact_mod_cast (by omega : 2 ≤ P_z + 2))
      have hcone_z : ∑ p ∈ conePrimes S_small D N (z.factorization 2) z, (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
          (4 * L_cn / (D : ℝ)) * W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
        set e2z : ℕ := z.factorization 2
        have hterm : ∀ p ∈ conePrimes S_small D N e2z z,
            (z.factorization p : ℝ) * Real.log (p : ℝ) ≤ ((N : ℝ) * (e2z : ℝ) / (D : ℝ)) * Real.log (p : ℝ) := fun p hp => by
          rcases (Finset.mem_filter.mp hp).2.2 with ⟨_, j, _, hjN, hmul⟩
          have hmul_r : (D : ℝ) * (z.factorization p : ℝ) = (j : ℝ) * (e2z : ℝ) := by exact_mod_cast hmul
          have hv_le : (z.factorization p : ℝ) ≤ (N : ℝ) * (e2z : ℝ) / (D : ℝ) := by
            rw [le_div_iff₀ hD_pos, mul_comm _ (D : ℝ), hmul_r]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) (Nat.cast_nonneg e2z)
          exact mul_le_mul_of_nonneg_right hv_le (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le))
        have hrad_sum : ∑ p ∈ conePrimes S_small D N e2z z, Real.log (p : ℝ) ≤ Real.log ((R : ℝ) + 2) := by
          calc ∑ p ∈ conePrimes S_small D N e2z z, Real.log (p : ℝ)
              ≤ ∑ p ∈ z.primeFactors, Real.log (p : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log (p : ℝ)) (Finset.filter_subset _ _) fun p hp _ =>
                  Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
            _ = Real.log (rad z : ℝ) := by
                unfold rad; rw [Nat.cast_prod, Real.log_prod]
                intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
            _ ≤ Real.log ((R : ℝ) + 2) := by
                have hpos : (0 : ℝ) < (rad z : ℝ) := by unfold rad; exact_mod_cast Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
                exact Real.log_le_log hpos (by exact_mod_cast (by omega : rad z ≤ R + 2))
        have h1 : ∑ p ∈ conePrimes S_small D N e2z z, (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
            (2 / (D : ℝ)) * ((e2z : ℝ) * Real.log 2) * L_cn := by
          have ha := calc ∑ p ∈ conePrimes S_small D N e2z z, (z.factorization p : ℝ) * Real.log (p : ℝ)
              ≤ ∑ p ∈ conePrimes S_small D N e2z z, ((N : ℝ) * (e2z : ℝ) / (D : ℝ)) * Real.log (p : ℝ) := Finset.sum_le_sum hterm
            _ = ((N : ℝ) * (e2z : ℝ) / (D : ℝ)) * ∑ p ∈ conePrimes S_small D N e2z z, Real.log (p : ℝ) := by rw [← Finset.mul_sum]
            _ ≤ ((N : ℝ) * (e2z : ℝ) / (D : ℝ)) * Real.log ((R : ℝ) + 2) := mul_le_mul_of_nonneg_left hrad_sum (by positivity)
          have he2 : (e2z : ℝ) ≤ 2 * ((e2z : ℝ) * Real.log 2) := by nlinarith only [log_two_ge_half_m124, Nat.cast_nonneg (α := ℝ) e2z]
          have hdiv : (e2z : ℝ) / (D : ℝ) ≤ (2 / (D : ℝ)) * ((e2z : ℝ) * Real.log 2) := by
            rw [show (2 / (D : ℝ)) * ((e2z : ℝ) * Real.log 2) = (2 * ((e2z : ℝ) * Real.log 2)) / (D : ℝ) by ring]
            exact div_le_div_of_nonneg_right he2 hD_pos.le
          have hN_le : (N : ℝ) * Real.log ((R : ℝ) + 2) ≤ L_cn := by dsimp only [L_cn]; linarith
          have hb := mul_le_mul hdiv hN_le (mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m124 (Nat.cast_nonneg R))) (by positivity)
          linarith only [ha, hb, show ((N : ℝ) * (e2z : ℝ) / (D : ℝ)) * Real.log ((R : ℝ) + 2) =
            ((e2z : ℝ) / (D : ℝ)) * ((N : ℝ) * Real.log ((R : ℝ) + 2)) by ring]
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2bd (by positivity : 0 ≤ 2 / (D : ℝ))) (by linarith only [hLcn_ge2] : 0 ≤ L_cn)
        simp only [Nat.cast_ofNat] at h2
        linarith only [h1, h2,
          show (2 / (D : ℝ)) * (2 * W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ)) * L_cn =
            (4 * L_cn / (D : ℝ)) * W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) by ring]
      -- Remainder sum on `z`!
      have hrem_z : ∑ p ∈ coneRemPrimes S_small D N (z.factorization 2) z, (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
          (P_z : ℝ) * W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
        have hterm : ∀ p ∈ coneRemPrimes S_small D N (z.factorization 2) z,
            (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
              (p : ℝ) * (W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ)) := fun p hp => by
          have hp_le : p ≤ P_z := by rw [hPz_eq]; exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hp
          have h1 := hpad_z p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
            (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1) (by exact_mod_cast (by omega : p ≤ P_z + 2))
          linarith only [h1,
            show (p : ℝ) * W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) =
              (p : ℝ) * (W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ)) by ring]
        calc ∑ p ∈ coneRemPrimes S_small D N (z.factorization 2) z, (z.factorization p : ℝ) * Real.log (p : ℝ)
            ≤ ∑ p ∈ coneRemPrimes S_small D N (z.factorization 2) z,
                (p : ℝ) * (W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ)) := Finset.sum_le_sum hterm
          _ = (∑ p ∈ coneRemPrimes S_small D N (z.factorization 2) z, (p : ℝ)) *
                (W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ)) := by rw [← Finset.sum_mul]
          _ = (P_z : ℝ) * W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
                rw [hPz_eq, Nat.cast_sum]; ring
      linarith only [hdec, hlogM_z, hcone_z, hrem_z,
        show (4 * L_cn / (D : ℝ) + (P_z : ℝ)) * W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) =
          (4 * L_cn / (D : ℝ)) * W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) +
          (P_z : ℝ) * W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) by ring]
    · have hPz_eq : P_z = ∑ p ∈ z.primeFactors.filter (· ∉ S_small), p := by
        dsimp only [P_z]; unfold bridgePrimeSum; simp [h2z]
      have hdec := bridge_log_z_decomp_odd (S_small := S_small) hz
      have hrem_z : ∑ p ∈ z.primeFactors.filter (· ∉ S_small), (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
          (P_z : ℝ) * W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
        have hterm : ∀ p ∈ z.primeFactors.filter (· ∉ S_small),
            (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
              (p : ℝ) * (W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ)) := fun p hp => by
          have hp_le : p ≤ P_z := by rw [hPz_eq]; exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hp
          have h1 := hpad_z p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
            (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1) (by exact_mod_cast (by omega : p ≤ P_z + 2))
          linarith only [h1,
            show (p : ℝ) * W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) =
              (p : ℝ) * (W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ)) by ring]
        calc ∑ p ∈ z.primeFactors.filter (· ∉ S_small), (z.factorization p : ℝ) * Real.log (p : ℝ)
            ≤ ∑ p ∈ z.primeFactors.filter (· ∉ S_small),
                (p : ℝ) * (W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ)) := Finset.sum_le_sum hterm
          _ = (∑ p ∈ z.primeFactors.filter (· ∉ S_small), (p : ℝ)) *
                (W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ)) := by rw [← Finset.sum_mul]
          _ = (P_z : ℝ) * W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
                rw [hPz_eq, Nat.cast_sum]; ring
      have hnn_extra : 0 ≤ (4 * L_cn / (D : ℝ)) * W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
        have : 0 ≤ Real.log (H + 2) + C₂ := by linarith only [hlogH_nn, hC₂_ge6]
        positivity
      linarith only [hdec, hlogM_z, hrem_z, hnn_extra,
        show (4 * L_cn / (D : ℝ) + (P_z : ℝ)) * W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) =
          (4 * L_cn / (D : ℝ)) * W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) +
          (P_z : ℝ) * W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) by ring]
  -- Step 2: ARCHIMEDEAN BRIDGE! Bound `Real.log M_val - Real.log z ≤ W_mc * exp(6600 E_b) * L_sm^2 * (log(H+2) + C₂)^3`!
  have hbridge : Real.log (M_val : ℝ) - Real.log (z : ℝ) ≤
      W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
    rcases hrel with hsum | hdiff
    · have hMz : M_val = z := max_eq_right (by omega)
      rw [hMz, sub_self]
      have : 0 ≤ Real.log (H + 2) + C₂ := by linarith only [hlogH_nn, hC₂_ge6]
      positivity
    · have hMy : M_val = y := max_eq_left (by omega)
      rw [hMy]
      have harch := c_exp_arch_gap_multiCone_subpoly (S_small := S_small) (D := D) (N := N) (e := e)
        (R_rem := R_b) (M_sm := M_sm) (R := R) hD hx hz hcop_xz hdiff hL3 hrem_Rb hsm_xy hrad_xy
      have hHy : max 2 (Real.log (y : ℝ)) = H := by rw [← hMy]
      rw [hHy] at harch
      have harg_le : L_b + Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (W_mc + 2) + Real.log (H + 2) ≤
          Real.log (H + 2) + C₂ := by
        have : 0 ≤ Real.log ((P_z : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg P_z)
        dsimp only [C₂]; linarith only [this]
      have harg_nn : 0 ≤ L_b + Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (W_mc + 2) + Real.log (H + 2) := by
        have h1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
        have h2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
        linarith only [hL3, hLD_ge1, h1, h2, hlogH_nn]
      exact le_trans harch (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ harg_nn harg_le 3) (by positivity))
  -- Step 3: Combine into `H ≤ A_b * (log(1 * H + 2) + C₂)^3` and bootstrap!
  set M_fac : ℝ := (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_mc * L_sm ^ (2 : ℕ)
  set A_b : ℝ := K_b * M_fac
  have hMfac_ge2 : 2 ≤ M_fac := by
    have h1 : 1 ≤ 1 + L_cn / (D : ℝ) + (P_z : ℝ) := by
      have : 0 ≤ L_cn / (D : ℝ) := by positivity
      linarith only [this, Nat.cast_nonneg (α := ℝ) P_z]
    have h2 : 1 ≤ L_sm ^ (2 : ℕ) := one_le_pow₀ hLsm_ge1
    have h12 : 2 ≤ (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_mc := le_trans hWmc_ge2 (le_mul_of_one_le_left (by linarith only [hWmc_ge2]) h1)
    dsimp only [M_fac]; exact le_trans h12 (le_mul_of_one_le_right (by linarith only [h12]) h2)
  have hAb_ge6 : 6 ≤ A_b := by dsimp only [A_b]; nlinarith only [hKb_ge6, hMfac_ge2]
  have hU3_ge1 : 1 ≤ (Real.log (H + 2) + C₂) ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hlogH_nn, hC₂_ge6])
  have hH_bd : H ≤ A_b * (Real.log (1 * H + 2) + C₂) ^ (3 : ℕ) := by
    rw [one_mul]
    have hLsm_le : L_sm ≤ W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
      have h1 : L_sm ≤ L_sm ^ (2 : ℕ) := by nlinarith only [hLsm_ge1]
      have h2 : 1 ≤ W_mc * Real.exp (6600 * E_b) :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hWmc_ge2]) (Real.one_le_exp (by positivity))
      have h3 := le_mul_of_one_le_left (sq_nonneg L_sm) h2
      have h4 := le_mul_of_one_le_right (by positivity : 0 ≤ W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ)) hU3_ge1
      linarith only [h1, h3, h4]
    have hlogM_le_rhs : Real.log (M_val : ℝ) ≤ A_b * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
      have hcoef : 2 + 4 * L_cn / (D : ℝ) + (P_z : ℝ) ≤ 6 * (1 + L_cn / (D : ℝ) + (P_z : ℝ)) := by
        have hnn_d : 0 ≤ L_cn / (D : ℝ) := by positivity
        have h4 : 4 * L_cn / (D : ℝ) = 4 * (L_cn / (D : ℝ)) := by ring
        linarith only [h4, hnn_d, Nat.cast_nonneg (α := ℝ) P_z]
      have hmul := mul_le_mul_of_nonneg_right hcoef
        (by positivity : 0 ≤ W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ))
      dsimp only [A_b, K_b, M_fac]
      linarith only [hlogz_bd, hbridge, hLsm_le, hmul,
        show (2 + 4 * L_cn / (D : ℝ) + (P_z : ℝ)) * (W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ)) =
          W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) +
          (4 * L_cn / (D : ℝ) + (P_z : ℝ)) * W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) +
          W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) by ring,
        show 6 * (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * (W_mc * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ)) =
          6 * Real.exp (6600 * E_b) * ((1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_mc * L_sm ^ (2 : ℕ)) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) by ring]
    exact max_le (by nlinarith only [hAb_ge6, hU3_ge1]) hlogM_le_rhs
  have hboot := universal_log_cube_bootstrap_m124 (by linarith only [hAb_ge6]) le_rfl (by linarith only [hC₂_ge6]) hH_bd
  -- Bound `log(A_b + 2) + C₂ ≤ (log(K_b + 2) + L_b + 12) * (log(D + 2) + log(P_z + 2) + log(L_sm + 2) + log(W_mc + 2))`!
  have hLcn_le_W : L_cn ≤ W_mc := cone_log_le_multiConeWeight K N R
  have hlogAb : Real.log (1 * A_b + 2) ≤ Real.log (K_b + 2) + Real.log ((P_z : ℝ) + 2) + 2 * Real.log (W_mc + 2) + 2 * Real.log (L_sm + 2) + 2 := by
    rw [one_mul]
    have harg : A_b + 2 ≤ 3 * (K_b + 2) * ((P_z : ℝ) + 2) * (W_mc + 2) ^ (2 : ℕ) * (L_sm + 2) ^ (2 : ℕ) := by
      have h1 : 1 + L_cn / (D : ℝ) + (P_z : ℝ) ≤ ((P_z : ℝ) + 2) * (W_mc + 2) := by
        have hdiv : L_cn / (D : ℝ) ≤ L_cn := div_le_self (by linarith only [hLcn_ge2]) (by exact_mod_cast hD)
        nlinarith only [hdiv, hLcn_le_W, hWmc_ge2, Nat.cast_nonneg (α := ℝ) P_z]
      have h2 : M_fac ≤ ((P_z : ℝ) + 2) * (W_mc + 2) ^ (2 : ℕ) * (L_sm + 2) ^ (2 : ℕ) := by
        have ha : (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_mc ≤ ((P_z : ℝ) + 2) * (W_mc + 2) ^ (2 : ℕ) := by
          have hm := mul_le_mul h1 (show W_mc ≤ W_mc + 2 by linarith) (by linarith only [hWmc_ge2])
            (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) P_z]) (by linarith only [hWmc_ge2]))
          linarith only [hm, show ((P_z : ℝ) + 2) * (W_mc + 2) * (W_mc + 2) = ((P_z : ℝ) + 2) * (W_mc + 2) ^ (2 : ℕ) by ring]
        have hb : L_sm ^ (2 : ℕ) ≤ (L_sm + 2) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hLsm_ge1]) (by linarith only [hLsm_ge1]) 2
        dsimp only [M_fac]
        exact mul_le_mul ha hb (sq_nonneg _) (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) P_z]) (sq_nonneg (W_mc + 2)))
      have hprod_ge1 : 1 ≤ ((P_z : ℝ) + 2) * (W_mc + 2) ^ (2 : ℕ) * (L_sm + 2) ^ (2 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) P_z])
          (one_le_pow₀ (by linarith only [hWmc_ge2]))) (one_le_pow₀ (by linarith only [hLsm_ge1]))
      have hA1 : A_b ≤ K_b * (((P_z : ℝ) + 2) * (W_mc + 2) ^ (2 : ℕ) * (L_sm + 2) ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left h2 (by linarith only [hKb_ge6])
      nlinarith only [hA1, hKb_ge6, hprod_ge1]
    exact log_five_prod_le_m124 (le_trans (by norm_num) hAb_ge6) (le_trans (by norm_num) hKb_ge6) (Nat.cast_nonneg P_z) hWmc_ge2 hLsm_ge1 harg
  set S_log : ℝ := Real.log ((D : ℝ) + 2) + Real.log ((P_z : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (W_mc + 2)
  have hU_fac : Real.log (1 * A_b + 2) + C₂ ≤ (Real.log (K_b + 2) + L_b + 12) * S_log := by
    have hlogK_nn : 0 ≤ Real.log (K_b + 2) := Real.log_nonneg (by linarith only [hKb_ge6])
    have hlogPz_nn : 0 ≤ Real.log ((P_z : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg P_z)
    have hlogLsm_nn : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have hlogW_nn : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have hSlog_ge1 : 1 ≤ S_log := by
      dsimp only [S_log]; linarith only [hLD_ge1, hlogPz_nn, hlogLsm_nn, hlogW_nn]
    have hsum_le : Real.log (1 * A_b + 2) + C₂ ≤ (Real.log (K_b + 2) + L_b + 4) + 3 * S_log := by
      dsimp only [C₂, S_log]; linarith only [hlogAb, hLD_ge1, hlogPz_nn, hlogLsm_nn, hlogW_nn]
    have hm1 : Real.log (K_b + 2) + L_b + 4 ≤ (Real.log (K_b + 2) + L_b + 4) * S_log :=
      le_mul_of_one_le_right (by linarith only [hlogK_nn, hL3]) hSlog_ge1
    have h3 : 3 * S_log ≤ 8 * S_log := by linarith only [hSlog_ge1]
    linarith only [hsum_le, hm1, h3,
      show (Real.log (K_b + 2) + L_b + 12) * S_log = (Real.log (K_b + 2) + L_b + 4) * S_log + 8 * S_log by ring]
  have hU3 : (Real.log (1 * A_b + 2) + C₂) ^ (3 : ℕ) ≤
      (Real.log (K_b + 2) + L_b + 12) ^ (3 : ℕ) * S_log ^ (3 : ℕ) := by
    have hnn : 0 ≤ Real.log (1 * A_b + 2) + C₂ := by
      have : 0 ≤ Real.log (1 * A_b + 2) := Real.log_nonneg (by linarith only [hAb_ge6])
      linarith only [this, hC₂_ge6]
    have h := pow_le_pow_left₀ hnn hU_fac 3; rwa [mul_pow] at h
  have hfin := le_trans hlogM_le_H (le_trans hboot (mul_le_mul_of_nonneg_left hU3 (mul_nonneg (by norm_num) (by linarith only [hAb_ge6]))))
  dsimp only [C_big, A_b, M_fac, S_log] at hfin ⊢
  have hrearr : ∀ (a b c d e f g : ℝ), (a * (b * (d * e * f))) * (c * g) = a * b * c * d * e * f * g := fun _ _ _ _ _ _ _ => by ring
  rwa [hrearr] at hfin

/-- **따름정리 124.5 (`unconditional_polylog_asymmetric_multi_power_fermat_catalan`)**:
**임의 $(K_1, K_2)$-다중거듭제곱 비대칭 Fermat–Catalan 순수 다항로그 돌파!**
절대 상수 $C_0 > 0$가 존재하여, 임의의 $K_1, K_2 \in \mathbb{N}$, 임의의 (무제곱 조건 없음!) 양의 정수
$A, B, C, z \ge 1$ ($2 \mid z$), $x : \mathrm{Fin}\; K_1 \to \mathbb{N}$, $y : \mathrm{Fin}\; K_2 \to \mathbb{N}$
(각 항 내부 기저들 및 계수가 서로소)와 **완전히 임의의 독립 지수** $p_i, q_j, r \ge 1$에 대해,
$X = A \prod_i x_i^{p_i}$, $Y = B \prod_j y_j^{q_j}$, $Z = C z^r$가 서로소이고 $X + Y = Z$ 또는 $X + Z = Y$이면,
**모든 지수 $p_i, q_j, r$에 완전히 무관하고 지수적 근기항이 0인 순수 다항로그 상계**가 성립한다! -/
theorem unconditional_polylog_asymmetric_multi_power_fermat_catalan :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (K₁ K₂ : ℕ) (A B C z r : ℕ) (xs ps : Fin K₁ → ℕ) (ys qs : Fin K₂ → ℕ),
        1 ≤ A → 1 ≤ B → 1 ≤ C → 1 ≤ z → 1 ≤ r → 2 ∣ z →
        (∀ i, 1 ≤ xs i) → (∀ i, 1 ≤ ps i) → (∀ j, 1 ≤ ys j) → (∀ j, 1 ≤ qs j) →
        (∀ i, A.Coprime (xs i)) → (∀ i₁ i₂, i₁ ≠ i₂ → (xs i₁).Coprime (xs i₂)) →
        (∀ j, B.Coprime (ys j)) → (∀ j₁ j₂, j₁ ≠ j₂ → (ys j₁).Coprime (ys j₂)) →
        C.Coprime z →
        let X : ℕ := A * ∏ i : Fin K₁, (xs i) ^ (ps i)
        let Y : ℕ := B * ∏ j : Fin K₂, (ys j) ^ (qs j)
        let Z : ℕ := C * z ^ r
        X.Coprime Y → X.Coprime Z → Y.Coprime Z →
        (X + Y = Z ∨ X + Z = Y) →
        let M_base : ℕ := A * B * C * (∏ i : Fin K₁, xs i) * (∏ j : Fin K₂, ys j) * z
        let N_val : ℕ := (Nat.log 2 M_base + 1) ^ (2 : ℕ)
        let R : ℕ := rad (X * Y * Z)
        let L_sm : ℝ := Real.log (((A * B * C : ℕ) : ℝ) + 2)
        let L_cn : ℝ := (N_val : ℝ) * Real.log ((R : ℝ) + 2) + 2
        let W_mc : ℝ := multiConeWeight (K₁ + K₂) N_val R
        Real.log ((max Y Z : ℕ) : ℝ) ≤
          C₀ * (1 + L_cn / (z.factorization 2 : ℝ)) * W_mc * L_sm ^ (2 : ℕ) *
            (Real.log ((z.factorization 2 : ℝ) + 2) + Real.log (2 : ℝ) +
              Real.log (L_sm + 2) + Real.log (W_mc + 2)) ^ (3 : ℕ) := by
  obtain ⟨C₀, hC₀_pos, hbridge⟩ := unconditional_archimedean_bridge_one_side_collapse_abc 1
  refine ⟨C₀, hC₀_pos, fun K₁ K₂ A B C z r xs ps ys qs hA hB hC hz hr h2z hxs hps hys hqs hA_xs hxs_cop hB_ys hys_cop hCz => ?_⟩
  intro X Y Z hXY hXZ hYZ hrel M_base N_val R L_sm L_cn W_mc
  have hX_pos : 1 ≤ X := Nat.mul_pos (by omega) (Finset.prod_pos fun i _ => pow_pos (by have := hxs i; omega) _)
  have hY_pos : 1 ≤ Y := Nat.mul_pos (by omega) (Finset.prod_pos fun j _ => pow_pos (by have := hys j; omega) _)
  have hZ_pos : 1 ≤ Z := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hprod_xs_pos : 1 ≤ ∏ i : Fin K₁, xs i := Finset.prod_pos (f := xs) fun i _ => by have := hxs i; omega
  have hprod_ys_pos : 1 ≤ ∏ j : Fin K₂, ys j := Finset.prod_pos (f := ys) fun j _ => by have := hys j; omega
  set D : ℕ := z.factorization 2
  have hD_pos : 1 ≤ D := by
    have hmem : 2 ∈ z.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2z, by omega⟩
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  set S_small : Finset ℕ := (A * B * C).primeFactors
  let e : Fin (K₁ + K₂) → ℕ := fun k =>
    if h : k.1 < K₁ then ps ⟨k.1, h⟩ else qs ⟨k.1 - K₁, by omega⟩
  have hsm_le : coneSmallPart S_small (X * Y * Z) ≤ A * B * C := by
    have hcop_ABC : (A * B * C).Coprime ((∏ i : Fin K₁, (xs i) ^ (ps i)) * (∏ j : Fin K₂, (ys j) ^ (qs j)) * z ^ r) := by
      have hA_px : A.Coprime (∏ i : Fin K₁, (xs i) ^ (ps i)) :=
        Nat.coprime_prod_right_iff.mpr fun i _ => (hA_xs i).pow_right (ps i)
      have hB_py : B.Coprime (∏ j : Fin K₂, (ys j) ^ (qs j)) :=
        Nat.coprime_prod_right_iff.mpr fun j _ => (hB_ys j).pow_right (qs j)
      have hC_zr : C.Coprime (z ^ r) := hCz.pow_right r
      have hA_Y : A.Coprime Y := hXY.coprime_dvd_left (dvd_mul_right A _)
      have hA_Z : A.Coprime Z := hXZ.coprime_dvd_left (dvd_mul_right A _)
      have hB_X : B.Coprime X := hXY.symm.coprime_dvd_left (dvd_mul_right B _)
      have hB_Z : B.Coprime Z := hYZ.coprime_dvd_left (dvd_mul_right B _)
      have hC_X : C.Coprime X := hXZ.symm.coprime_dvd_left (dvd_mul_right C _)
      have hC_Y : C.Coprime Y := hYZ.symm.coprime_dvd_left (dvd_mul_right C _)
      have hA_all : A.Coprime ((∏ i : Fin K₁, (xs i) ^ (ps i)) * (∏ j : Fin K₂, (ys j) ^ (qs j)) * z ^ r) :=
        (hA_px.mul_right (hA_Y.coprime_dvd_right (dvd_mul_left _ B))).mul_right (hA_Z.coprime_dvd_right (dvd_mul_left _ C))
      have hB_all : B.Coprime ((∏ i : Fin K₁, (xs i) ^ (ps i)) * (∏ j : Fin K₂, (ys j) ^ (qs j)) * z ^ r) :=
        ((hB_X.coprime_dvd_right (dvd_mul_left _ A)).mul_right hB_py).mul_right (hB_Z.coprime_dvd_right (dvd_mul_left _ C))
      have hC_all : C.Coprime ((∏ i : Fin K₁, (xs i) ^ (ps i)) * (∏ j : Fin K₂, (ys j) ^ (qs j)) * z ^ r) :=
        ((hC_X.coprime_dvd_right (dvd_mul_left _ A)).mul_right (hC_Y.coprime_dvd_right (dvd_mul_left _ B))).mul_right hC_zr
      exact (hA_all.mul_left hB_all).mul_left hC_all
    have hXYZ_eq : X * Y * Z = (A * B * C) * ((∏ i : Fin K₁, (xs i) ^ (ps i)) * (∏ j : Fin K₂, (ys j) ^ (qs j)) * z ^ r) := by
      dsimp only [X, Y, Z]; ring
    have hdvd : coneSmallPart S_small (X * Y * Z) ∣ A * B * C := by
      have hd1 : coneSmallPart S_small (X * Y * Z) ∣ (A * B * C) * ((∏ i : Fin K₁, (xs i) ^ (ps i)) * (∏ j : Fin K₂, (ys j) ^ (qs j)) * z ^ r) := by
        rw [← hXYZ_eq]
        exact coneSmallPart_dvd (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
      have hcop_sm : (coneSmallPart S_small (X * Y * Z)).Coprime ((∏ i : Fin K₁, (xs i) ^ (ps i)) * (∏ j : Fin K₂, (ys j) ^ (qs j)) * z ^ r) := by
        refine coprime_of_primeFactors_disjoint (coneSmallPart_pos _ _)
          (Nat.mul_pos (Nat.mul_pos (Finset.prod_pos fun i _ => pow_pos (by have := hxs i; omega) _)
            (Finset.prod_pos fun j _ => pow_pos (by have := hys j; omega) _)) (pow_pos (by omega) _)) ?_
        rw [Finset.disjoint_left]; intro p h1 h2
        have hpm : p ∈ (A * B * C).primeFactors := (Finset.mem_filter.mp (coneSmallPart_primeFactors_sub h1)).2
        exact Finset.disjoint_left.mp (primeFactors_disjoint_of_coprime hcop_ABC) hpm h2
      exact hcop_sm.dvd_of_dvd_mul_right hd1
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hdvd
  set N1 : ℕ := Nat.log 2 M_base + 1
  have hval_le_N1 : ∀ m p : ℕ, 1 ≤ m → m ≤ M_base → p.Prime → m.factorization p ≤ N1 := fun m p hm hmM hp => by
    have hpow : 2 ^ (m.factorization p) ≤ M_base :=
      le_trans (Nat.pow_le_pow_left hp.two_le _) (le_trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)) hmM)
    have hlog := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hpow
    dsimp only [N1]; omega
  have hz_le_M : z ≤ M_base := by
    have hpos : 1 ≤ A * B * C * (∏ i : Fin K₁, xs i) * (∏ j : Fin K₂, ys j) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hprod_xs_pos) hprod_ys_pos
    dsimp only [M_base]; nlinarith only [hpos, hz]
  have hD_le_N1 : D ≤ N1 := hval_le_N1 z 2 hz hz_le_M Nat.prime_two
  have hN1_le_N : N1 ≤ N_val := by
    have h1 : N1 ≤ N1 ^ (2 : ℕ) := Nat.le_self_pow (by norm_num) N1
    simpa only [N_val, N1] using h1
  have hPz_zero : bridgePrimeSum S_small D N_val Z = 0 := by
    have h2Z : 2 ∣ Z := dvd_mul_of_dvd_right (dvd_pow h2z (by omega)) C
    unfold bridgePrimeSum; simp only [h2Z, ↓reduceIte]
    have hempty : coneRemPrimes S_small D N_val (Z.factorization 2) Z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have h1 := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors h1.1
      have hpdvd : p ∣ C * z ^ r := Nat.dvd_of_mem_primeFactors h1.1
      have hnotC : ¬ p ∣ C := fun h => h1.2.1 (Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_of_dvd_right h (A * B),
        by have := Nat.mul_pos (Nat.mul_pos (by omega : 0 < A) (by omega : 0 < B)) (by omega : 0 < C); omega⟩)
      have hpz : p ∣ z := hpr.dvd_of_dvd_pow ((hpr.dvd_mul.mp hpdvd).resolve_left hnotC)
      have hnot2C : ¬ 2 ∣ C := fun h => Nat.prime_two.not_dvd_one (hCz ▸ Nat.dvd_gcd h h2z)
      have hv2Z : Z.factorization 2 = r * D := by
        dsimp only [Z, D]
        rw [Nat.factorization_mul (by omega) (pow_ne_zero r (by omega)), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnot2C, zero_add, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hvpZ : Z.factorization p = r * z.factorization p := by
        dsimp only [Z]
        rw [Nat.factorization_mul (by omega) (pow_ne_zero r (by omega)), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnotC, zero_add, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hvpz_pos : 1 ≤ z.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hpr, hpz, by omega⟩))
      have hvpz_le : z.factorization p ≤ N_val := le_trans (hval_le_N1 z p hz hz_le_M hpr) hN1_le_N
      apply h1.2.2
      refine ⟨by rw [hv2Z]; exact Nat.mul_pos hr hD_pos, z.factorization p, hvpz_pos, hvpz_le, ?_⟩
      rw [hvpZ, hv2Z]; ring
    rw [hempty, Finset.sum_empty]
  have hrem_XY_one : multiConeRemRad S_small D N_val e (X * Y) = 1 := by
    unfold multiConeRemRad
    have hempty : multiConeRemPrimes S_small D N_val e (X * Y) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have h1 := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors h1.1
      have hpdvd : p ∣ X * Y := Nat.dvd_of_mem_primeFactors h1.1
      have hnotA : ¬ p ∣ A := fun h => h1.2.1 (Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h B) C,
        by have := Nat.mul_pos (Nat.mul_pos (by omega : 0 < A) (by omega : 0 < B)) (by omega : 0 < C); omega⟩)
      have hnotB : ¬ p ∣ B := fun h => h1.2.1 (Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h A) C,
        by have := Nat.mul_pos (Nat.mul_pos (by omega : 0 < A) (by omega : 0 < B)) (by omega : 0 < C); omega⟩)
      rcases hpr.dvd_mul.mp hpdvd with hpX | hpY
      · have hnotY : ¬ p ∣ Y := fun h => hpr.not_dvd_one (hXY ▸ Nat.dvd_gcd hpX h)
        have hp_prod : p ∣ ∏ i : Fin K₁, (xs i) ^ (ps i) := (hpr.dvd_mul.mp hpX).resolve_left hnotA
        obtain ⟨i, _, hpi_pow⟩ := prime_dvd_finset_prod_m124 hpr hp_prod
        have hpi : p ∣ xs i := hpr.dvd_of_dvd_pow hpi_pow
        have hval_eq : (X * Y).factorization p = ps i * (xs i).factorization p := by
          rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnotY, add_zero]
          dsimp only [X]
          rw [Nat.factorization_mul (by omega) (Finset.prod_pos fun k _ => pow_pos (by have := hxs k; omega) _).ne',
              Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnotA, zero_add,
              Nat.factorization_prod (fun k _ => pow_ne_zero _ (by have := hxs k; omega))]
          rw [finsupp_sum_apply_m124]
          rw [Finset.sum_eq_single i]
          · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
          · intro k _ hki
            have hnk : ¬ p ∣ xs k := fun h => hpr.not_dvd_one (hxs_cop i k hki.symm ▸ Nat.dvd_gcd hpi h)
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hnk, mul_zero]
          · intro hni; exact absurd (Finset.mem_univ i) hni
        have hxi_le_M : xs i ≤ M_base := by
          have hd : xs i ∣ ∏ k : Fin K₁, xs k := Finset.dvd_prod_of_mem xs (Finset.mem_univ i)
          have hle1 : xs i ≤ ∏ k : Fin K₁, xs k := Nat.le_of_dvd hprod_xs_pos hd
          have hpos : 1 ≤ A * B * C * (∏ j : Fin K₂, ys j) * z :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hprod_ys_pos) (by omega)
          have hMeq : M_base = (∏ k : Fin K₁, xs k) * (A * B * C * (∏ j : Fin K₂, ys j) * z) := by dsimp only [M_base]; ring
          rw [hMeq]; nlinarith only [hle1, hpos]
        have hvp_pos : 1 ≤ (xs i).factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hpr, hpi, by have := hxs i; omega⟩))
        have hvp_le : (xs i).factorization p ≤ N1 := hval_le_N1 (xs i) p (hxs i) hxi_le_M hpr
        apply h1.2.2
        have he_eq : e ⟨i.1, by omega⟩ = ps i := by dsimp only [e]; simp [i.2]
        refine ⟨⟨i.1, by omega⟩, by rw [he_eq]; exact hps i, D * (xs i).factorization p, Nat.mul_pos hD_pos hvp_pos, ?_, ?_⟩
        · have hmul : D * (xs i).factorization p ≤ N1 * N1 := Nat.mul_le_mul hD_le_N1 hvp_le
          dsimp only [N_val]; rwa [sq]
        · rw [he_eq, hval_eq]; ring
      · have hnotX : ¬ p ∣ X := fun h => hpr.not_dvd_one (hXY ▸ Nat.dvd_gcd h hpY)
        have hp_prod : p ∣ ∏ j : Fin K₂, (ys j) ^ (qs j) := (hpr.dvd_mul.mp hpY).resolve_left hnotB
        obtain ⟨j, _, hpj_pow⟩ := prime_dvd_finset_prod_m124 hpr hp_prod
        have hpj : p ∣ ys j := hpr.dvd_of_dvd_pow hpj_pow
        have hval_eq : (X * Y).factorization p = qs j * (ys j).factorization p := by
          rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnotX, zero_add]
          dsimp only [Y]
          rw [Nat.factorization_mul (by omega) (Finset.prod_pos fun k _ => pow_pos (by have := hys k; omega) _).ne',
              Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnotB, zero_add,
              Nat.factorization_prod (fun k _ => pow_ne_zero _ (by have := hys k; omega))]
          rw [finsupp_sum_apply_m124]
          rw [Finset.sum_eq_single j]
          · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
          · intro k _ hkj
            have hnk : ¬ p ∣ ys k := fun h => hpr.not_dvd_one (hys_cop j k hkj.symm ▸ Nat.dvd_gcd hpj h)
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hnk, mul_zero]
          · intro hnj; exact absurd (Finset.mem_univ j) hnj
        have hyj_le_M : ys j ≤ M_base := by
          have hd : ys j ∣ ∏ k : Fin K₂, ys k := Finset.dvd_prod_of_mem ys (Finset.mem_univ j)
          have hle1 : ys j ≤ ∏ k : Fin K₂, ys k := Nat.le_of_dvd hprod_ys_pos hd
          have hpos : 1 ≤ A * B * C * (∏ i : Fin K₁, xs i) * z :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hprod_xs_pos) (by omega)
          have hMeq : M_base = (∏ k : Fin K₂, ys k) * (A * B * C * (∏ i : Fin K₁, xs i) * z) := by dsimp only [M_base]; ring
          rw [hMeq]; nlinarith only [hle1, hpos]
        have hvp_pos : 1 ≤ (ys j).factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hpr, hpj, by have := hys j; omega⟩))
        have hvp_le : (ys j).factorization p ≤ N1 := hval_le_N1 (ys j) p (hys j) hyj_le_M hpr
        apply h1.2.2
        have he_eq : e ⟨K₁ + j.1, by omega⟩ = qs j := by
          dsimp only [e]
          have hlt : ¬ (K₁ + j.1 < K₁) := by omega
          simp only [hlt, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        refine ⟨⟨K₁ + j.1, by omega⟩, by rw [he_eq]; exact hqs j, D * (ys j).factorization p, Nat.mul_pos hD_pos hvp_pos, ?_, ?_⟩
        · have hmul : D * (ys j).factorization p ≤ N1 * N1 := Nat.mul_le_mul hD_le_N1 hvp_le
          dsimp only [N_val]; rwa [sq]
        · rw [he_eq, hval_eq]; ring
    rw [hempty, Finset.prod_empty]
  have hspec := hbridge D N_val (K₁ + K₂) e S_small X Y Z hD_pos hX_pos hY_pos hZ_pos hXY hXZ hYZ hrel (by rw [hrem_XY_one])
  dsimp only at hspec
  rw [hPz_zero] at hspec
  simp only [Nat.cast_zero, add_zero, zero_add] at hspec
  have hLsm_mono : Real.log ((coneSmallPart S_small (X * Y * Z) : ℝ) + 2) ≤ L_sm :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : coneSmallPart S_small (X * Y * Z) + 2 ≤ A * B * C + 2))
  have hLsm_nn : 0 ≤ Real.log ((coneSmallPart S_small (X * Y * Z) : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg _)
  have hsq_le : (Real.log ((coneSmallPart S_small (X * Y * Z) : ℝ) + 2)) ^ (2 : ℕ) ≤ L_sm ^ (2 : ℕ) :=
    pow_le_pow_left₀ hLsm_nn hLsm_mono 2
  have hloglog_le : Real.log (Real.log ((coneSmallPart S_small (X * Y * Z) : ℝ) + 2) + 2) ≤ Real.log (L_sm + 2) :=
    Real.log_le_log (by linarith only [hLsm_nn]) (by linarith only [hLsm_mono])
  have hU3 : (Real.log ((D : ℝ) + 2) + Real.log 2 + Real.log (Real.log ((coneSmallPart S_small (X * Y * Z) : ℝ) + 2) + 2) + Real.log (W_mc + 2)) ^ (3 : ℕ) ≤
      (Real.log ((D : ℝ) + 2) + Real.log 2 + Real.log (L_sm + 2) + Real.log (W_mc + 2)) ^ (3 : ℕ) := by
    refine pow_le_pow_left₀ ?_ (by linarith only [hloglog_le]) 3
    have h1 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg D)
    have h2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ Real.log (Real.log ((coneSmallPart S_small (X * Y * Z) : ℝ) + 2) + 2) := log_add_two_nonneg_m124 hLsm_nn
    have h4 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [multiConeWeight_ge_two (K₁ + K₂) N_val R])
    linarith only [h1, h2, h3, h4]
  have hWmc_nn : 0 ≤ W_mc := by linarith only [multiConeWeight_ge_two (K₁ + K₂) N_val R]
  have hLcn_nn : 0 ≤ L_cn := by
    have : 0 ≤ (N_val : ℝ) * Real.log ((R : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N_val) (log_add_two_nonneg_m124 (Nat.cast_nonneg R))
    dsimp only [L_cn]; linarith only [this]
  have hpre_nn : 0 ≤ C₀ * (1 + L_cn / (D : ℝ)) * W_mc :=
    mul_nonneg (mul_nonneg hC₀_pos.le (by have : 0 ≤ L_cn / (D : ℝ) := div_nonneg hLcn_nn (Nat.cast_nonneg D); linarith only [this])) hWmc_nn
  have hm1 := mul_le_mul_of_nonneg_left hsq_le hpre_nn
  have hm2 := mul_le_mul hm1 hU3 (pow_nonneg (by
    have h1 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg D)
    have h2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ Real.log (Real.log ((coneSmallPart S_small (X * Y * Z) : ℝ) + 2) + 2) := log_add_two_nonneg_m124 hLsm_nn
    have h4 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [multiConeWeight_ge_two (K₁ + K₂) N_val R])
    linarith only [h1, h2, h3, h4]) 3) (mul_nonneg hpre_nn (sq_nonneg L_sm))
  exact le_trans hspec hm2

/-- **따름정리 124.6 (`unconditional_polylog_one_smooth_side_multi_power_abc`)**:
**단면 $P_0$-평활 다중거듭제곱 `abc` 돌파!**
절대 상수 $C_0 > 0$가 존재하여, $X = A \prod_{i=1}^{K_1} x_i^{p_i}$, $Y = B \prod_{j=1}^{K_2} y_j^{q_j}$의
기저들이 아무리 크고 지수 $p_i, q_j$가 완전히 임의이더라도,
세 번째 변 $Z$의 소인수($S_{\mathrm{small}}$ 바깥)가 모두 $P_0$ 이하이면($Z$ 내부의 모든 지수는 완전히 임의·독립!),
$P_0$에는 **다항식($P_0^2$)**, $X, Y$의 모든 거대 기저에는 **순수 다항로그** 상계가 성립한다! -/
theorem unconditional_polylog_one_smooth_side_multi_power_abc :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (P₀ K₁ K₂ : ℕ) (A B C Z : ℕ) (xs ps : Fin K₁ → ℕ) (ys qs : Fin K₂ → ℕ),
        1 ≤ A → 1 ≤ B → 1 ≤ C → 1 ≤ Z →
        (∀ i, 1 ≤ xs i) → (∀ i, 1 ≤ ps i) → (∀ j, 1 ≤ ys j) → (∀ j, 1 ≤ qs j) →
        (∀ i, A.Coprime (xs i)) → (∀ i₁ i₂, i₁ ≠ i₂ → (xs i₁).Coprime (xs i₂)) →
        (∀ j, B.Coprime (ys j)) → (∀ j₁ j₂, j₁ ≠ j₂ → (ys j₁).Coprime (ys j₂)) →
        (∀ p ∈ Z.primeFactors, p ∉ (A * B * C).primeFactors → p ≤ P₀) →
        let X : ℕ := A * ∏ i : Fin K₁, (xs i) ^ (ps i)
        let Y : ℕ := B * ∏ j : Fin K₂, (ys j) ^ (qs j)
        X.Coprime Y → X.Coprime Z → Y.Coprime Z →
        (X + Y = Z ∨ X + Z = Y) →
        let M_base : ℕ := A * B * C * (∏ i : Fin K₁, xs i) * (∏ j : Fin K₂, ys j)
        let N_val : ℕ := Nat.log 2 M_base + 1
        let R : ℕ := rad (X * Y * Z)
        let L_sm : ℝ := Real.log ((coneSmallPart (A * B * C).primeFactors (X * Y * Z) : ℝ) + 2)
        let L_cn : ℝ := (N_val : ℝ) * Real.log ((R : ℝ) + 2) + 2
        let W_mc : ℝ := multiConeWeight (K₁ + K₂) N_val R
        Real.log ((max Y Z : ℕ) : ℝ) ≤
          C₀ * (1 + L_cn + ((P₀ : ℝ) ^ (2 : ℕ))) * W_mc * L_sm ^ (2 : ℕ) *
            (Real.log (3 : ℝ) + Real.log (((P₀ : ℝ) ^ (2 : ℕ)) + 2) +
              Real.log (L_sm + 2) + Real.log (W_mc + 2)) ^ (3 : ℕ) := by
  obtain ⟨C₀, hC₀_pos, hbridge⟩ := unconditional_archimedean_bridge_one_side_collapse_abc 1
  refine ⟨C₀, hC₀_pos, fun P₀ K₁ K₂ A B C Z xs ps ys qs hA hB hC hZ hxs hps hys hqs hA_xs hxs_cop hB_ys hys_cop hZ_sm => ?_⟩
  intro X Y hXY hXZ hYZ hrel M_base N_val R L_sm L_cn W_mc
  have hX_pos : 1 ≤ X := Nat.mul_pos (by omega) (Finset.prod_pos fun i _ => pow_pos (by have := hxs i; omega) _)
  have hY_pos : 1 ≤ Y := Nat.mul_pos (by omega) (Finset.prod_pos fun j _ => pow_pos (by have := hys j; omega) _)
  have hprod_xs_pos : 1 ≤ ∏ i : Fin K₁, xs i := Finset.prod_pos (f := xs) fun i _ => by have := hxs i; omega
  have hprod_ys_pos : 1 ≤ ∏ j : Fin K₂, ys j := Finset.prod_pos (f := ys) fun j _ => by have := hys j; omega
  set S_small : Finset ℕ := (A * B * C).primeFactors
  let e : Fin (K₁ + K₂) → ℕ := fun k =>
    if h : k.1 < K₁ then ps ⟨k.1, h⟩ else qs ⟨k.1 - K₁, by omega⟩
  have hval_le_N : ∀ m p : ℕ, 1 ≤ m → m ≤ M_base → p.Prime → m.factorization p ≤ N_val := fun m p hm hmM hp => by
    have hpow : 2 ^ (m.factorization p) ≤ M_base :=
      le_trans (Nat.pow_le_pow_left hp.two_le _) (le_trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)) hmM)
    have hlog := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hpow
    dsimp only [N_val]; omega
  have hrem_XY_one : multiConeRemRad S_small 1 N_val e (X * Y) = 1 := by
    unfold multiConeRemRad
    have hempty : multiConeRemPrimes S_small 1 N_val e (X * Y) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have h1 := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors h1.1
      have hpdvd : p ∣ X * Y := Nat.dvd_of_mem_primeFactors h1.1
      have hnotA : ¬ p ∣ A := fun h => h1.2.1 (Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h B) C,
        by have := Nat.mul_pos (Nat.mul_pos (by omega : 0 < A) (by omega : 0 < B)) (by omega : 0 < C); omega⟩)
      have hnotB : ¬ p ∣ B := fun h => h1.2.1 (Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h A) C,
        by have := Nat.mul_pos (Nat.mul_pos (by omega : 0 < A) (by omega : 0 < B)) (by omega : 0 < C); omega⟩)
      rcases hpr.dvd_mul.mp hpdvd with hpX | hpY
      · have hnotY : ¬ p ∣ Y := fun h => hpr.not_dvd_one (hXY ▸ Nat.dvd_gcd hpX h)
        have hp_prod : p ∣ ∏ i : Fin K₁, (xs i) ^ (ps i) := (hpr.dvd_mul.mp hpX).resolve_left hnotA
        obtain ⟨i, _, hpi_pow⟩ := prime_dvd_finset_prod_m124 hpr hp_prod
        have hpi : p ∣ xs i := hpr.dvd_of_dvd_pow hpi_pow
        have hval_eq : (X * Y).factorization p = ps i * (xs i).factorization p := by
          rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnotY, add_zero]
          dsimp only [X]
          rw [Nat.factorization_mul (by omega) (Finset.prod_pos fun k _ => pow_pos (by have := hxs k; omega) _).ne',
              Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnotA, zero_add,
              Nat.factorization_prod (fun k _ => pow_ne_zero _ (by have := hxs k; omega))]
          rw [finsupp_sum_apply_m124]
          rw [Finset.sum_eq_single i]
          · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
          · intro k _ hki
            have hnk : ¬ p ∣ xs k := fun h => hpr.not_dvd_one (hxs_cop i k hki.symm ▸ Nat.dvd_gcd hpi h)
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hnk, mul_zero]
          · intro hni; exact absurd (Finset.mem_univ i) hni
        have hxi_le_M : xs i ≤ M_base := by
          have hle1 : xs i ≤ ∏ k : Fin K₁, xs k := Nat.le_of_dvd hprod_xs_pos (Finset.dvd_prod_of_mem xs (Finset.mem_univ i))
          have hpos : 1 ≤ A * B * C * (∏ j : Fin K₂, ys j) :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hprod_ys_pos
          have hMeq : M_base = (∏ k : Fin K₁, xs k) * (A * B * C * (∏ j : Fin K₂, ys j)) := by dsimp only [M_base]; ring
          rw [hMeq]; nlinarith only [hle1, hpos]
        have hvp_pos : 1 ≤ (xs i).factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hpr, hpi, by have := hxs i; omega⟩))
        apply h1.2.2
        have he_eq : e ⟨i.1, by omega⟩ = ps i := by dsimp only [e]; simp [i.2]
        refine ⟨⟨i.1, by omega⟩, by rw [he_eq]; exact hps i, (xs i).factorization p, hvp_pos, hval_le_N (xs i) p (hxs i) hxi_le_M hpr, ?_⟩
        rw [he_eq, hval_eq]; ring
      · have hnotX : ¬ p ∣ X := fun h => hpr.not_dvd_one (hXY ▸ Nat.dvd_gcd h hpY)
        have hp_prod : p ∣ ∏ j : Fin K₂, (ys j) ^ (qs j) := (hpr.dvd_mul.mp hpY).resolve_left hnotB
        obtain ⟨j, _, hpj_pow⟩ := prime_dvd_finset_prod_m124 hpr hp_prod
        have hpj : p ∣ ys j := hpr.dvd_of_dvd_pow hpj_pow
        have hval_eq : (X * Y).factorization p = qs j * (ys j).factorization p := by
          rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnotX, zero_add]
          dsimp only [Y]
          rw [Nat.factorization_mul (by omega) (Finset.prod_pos fun k _ => pow_pos (by have := hys k; omega) _).ne',
              Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnotB, zero_add,
              Nat.factorization_prod (fun k _ => pow_ne_zero _ (by have := hys k; omega))]
          rw [finsupp_sum_apply_m124]
          rw [Finset.sum_eq_single j]
          · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
          · intro k _ hkj
            have hnk : ¬ p ∣ ys k := fun h => hpr.not_dvd_one (hys_cop j k hkj.symm ▸ Nat.dvd_gcd hpj h)
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hnk, mul_zero]
          · intro hnj; exact absurd (Finset.mem_univ j) hnj
        have hyj_le_M : ys j ≤ M_base := by
          have hle1 : ys j ≤ ∏ k : Fin K₂, ys k := Nat.le_of_dvd hprod_ys_pos (Finset.dvd_prod_of_mem ys (Finset.mem_univ j))
          have hpos : 1 ≤ A * B * C * (∏ i : Fin K₁, xs i) :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hprod_xs_pos
          have hMeq : M_base = (∏ k : Fin K₂, ys k) * (A * B * C * (∏ i : Fin K₁, xs i)) := by dsimp only [M_base]; ring
          rw [hMeq]; nlinarith only [hle1, hpos]
        have hvp_pos : 1 ≤ (ys j).factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hpr, hpj, by have := hys j; omega⟩))
        apply h1.2.2
        have he_eq : e ⟨K₁ + j.1, by omega⟩ = qs j := by
          dsimp only [e]
          have hlt : ¬ (K₁ + j.1 < K₁) := by omega
          simp only [hlt, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        refine ⟨⟨K₁ + j.1, by omega⟩, by rw [he_eq]; exact hqs j, (ys j).factorization p, hvp_pos, hval_le_N (ys j) p (hys j) hyj_le_M hpr, ?_⟩
        rw [he_eq, hval_eq]; ring
    rw [hempty, Finset.prod_empty]
  -- Bound `bridgePrimeSum S_small 1 N_val Z ≤ P₀ ^ 2`!
  have hPz_le : bridgePrimeSum S_small 1 N_val Z ≤ P₀ ^ (2 : ℕ) := by
    have hsum_le : ∑ p ∈ Z.primeFactors.filter (· ∉ S_small), p ≤ P₀ ^ (2 : ℕ) := by
      have hsub : Z.primeFactors.filter (· ∉ S_small) ⊆ Finset.Icc 1 P₀ := fun p hp => by
        have h1 := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors h1.1).pos, hZ_sm p h1.1 h1.2⟩
      have hcard : (Z.primeFactors.filter (· ∉ S_small)).card ≤ P₀ := by
        simpa [Nat.card_Icc] using Finset.card_le_card hsub
      calc ∑ p ∈ Z.primeFactors.filter (· ∉ S_small), p
          ≤ ∑ _p ∈ Z.primeFactors.filter (· ∉ S_small), P₀ := Finset.sum_le_sum fun p hp =>
            hZ_sm p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
        _ = (Z.primeFactors.filter (· ∉ S_small)).card * P₀ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ P₀ * P₀ := Nat.mul_le_mul_right P₀ hcard
        _ = P₀ ^ (2 : ℕ) := by ring
    unfold bridgePrimeSum; split_ifs with h2Z
    · have hsub : coneRemPrimes S_small 1 N_val (Z.factorization 2) Z ⊆ Z.primeFactors.filter (· ∉ S_small) :=
        fun p hp => by have h1 := Finset.mem_filter.mp hp; exact Finset.mem_filter.mpr ⟨h1.1, h1.2.1⟩
      exact le_trans (Finset.sum_le_sum_of_subset hsub) hsum_le
    · exact hsum_le
  have hspec := hbridge 1 N_val (K₁ + K₂) e S_small X Y Z le_rfl hX_pos hY_pos hZ hXY hXZ hYZ hrel (by rw [hrem_XY_one])
  dsimp only at hspec
  simp only [Nat.cast_one, div_one, show (1 : ℝ) + 2 = 3 by norm_num] at hspec
  have hPz_r : (bridgePrimeSum S_small 1 N_val Z : ℝ) ≤ (P₀ : ℝ) ^ (2 : ℕ) := by exact_mod_cast hPz_le
  have hfac1 : 1 + L_cn + (bridgePrimeSum S_small 1 N_val Z : ℝ) ≤ 1 + L_cn + (P₀ : ℝ) ^ (2 : ℕ) := by linarith only [hPz_r]
  have hlog_pz : Real.log ((bridgePrimeSum S_small 1 N_val Z : ℝ) + 2) ≤ Real.log (((P₀ : ℝ) ^ (2 : ℕ)) + 2) :=
    Real.log_le_log (by positivity) (by linarith only [hPz_r])
  have hU3 : (Real.log 3 + Real.log ((bridgePrimeSum S_small 1 N_val Z : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (W_mc + 2)) ^ (3 : ℕ) ≤
      (Real.log 3 + Real.log (((P₀ : ℝ) ^ (2 : ℕ)) + 2) + Real.log (L_sm + 2) + Real.log (W_mc + 2)) ^ (3 : ℕ) := by
    refine pow_le_pow_left₀ ?_ (by linarith only [hlog_pz]) 3
    have h1 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log ((bridgePrimeSum S_small 1 N_val Z : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg _)
    have h3 : 0 ≤ Real.log (L_sm + 2) := log_add_two_nonneg_m124 (log_add_two_nonneg_m124 (Nat.cast_nonneg _))
    have h4 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [multiConeWeight_ge_two (K₁ + K₂) N_val R])
    linarith only [h1, h2, h3, h4]
  have hLcn_nn : 0 ≤ L_cn := by
    have : 0 ≤ (N_val : ℝ) * Real.log ((R : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N_val) (log_add_two_nonneg_m124 (Nat.cast_nonneg R))
    dsimp only [L_cn]; linarith only [this]
  have hWmc_nn : 0 ≤ W_mc := by linarith only [multiConeWeight_ge_two (K₁ + K₂) N_val R]
  have hm1a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac1 hC₀_pos.le) hWmc_nn
  have hm1 := mul_le_mul_of_nonneg_right hm1a (sq_nonneg L_sm)
  have harg_nn : 0 ≤ Real.log 3 + Real.log ((bridgePrimeSum S_small 1 N_val Z : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (W_mc + 2) := by
    have h1 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log ((bridgePrimeSum S_small 1 N_val Z : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg _)
    have h3 : 0 ≤ Real.log (L_sm + 2) := log_add_two_nonneg_m124 (log_add_two_nonneg_m124 (Nat.cast_nonneg _))
    have h4 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [multiConeWeight_ge_two (K₁ + K₂) N_val R])
    linarith only [h1, h2, h3, h4]
  have hrhs1_nn : 0 ≤ C₀ * (1 + L_cn + (P₀ : ℝ) ^ (2 : ℕ)) * W_mc * L_sm ^ (2 : ℕ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₀_pos.le (by have := sq_nonneg (P₀ : ℝ); linarith only [hLcn_nn, this])) hWmc_nn) (sq_nonneg L_sm)
  have hm2 := mul_le_mul hm1 hU3 (pow_nonneg harg_nn 3) hrhs1_nn
  exact le_trans hspec hm2

end ArchimedeanBridgeBreakthrough

/-! ## Section 3: 전역 다중-앵커 $(D, N)$-유리원뿔 + 임의 분할 4중 무비용 흡수 주정리 -/

section GlobalMultiAnchorConeSharpAbc

attribute [local irreducible] multiConeWeight

private lemma log_add_two_plus_one_cube_le_m124 {x : ℝ} (hx : 1 ≤ x) :
    (Real.log (x + 2) + 1) ^ (3 : ℕ) ≤ 81 * x := by
  have hpos : 0 < x + 2 := by linarith only [hx]
  have h1 : Real.log ((x + 2) ^ ((1 : ℝ) / 3)) ≤ (x + 2) ^ ((1 : ℝ) / 3) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos ((1 : ℝ) / 3))
  rw [Real.log_rpow hpos] at h1
  have h2 : Real.log (x + 2) + 1 ≤ 3 * (x + 2) ^ ((1 : ℝ) / 3) := by linarith only [h1]
  have hnn : 0 ≤ Real.log (x + 2) + 1 := by
    have hlog : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith only [hx])
    linarith only [hlog]
  have h3 := pow_le_pow_left₀ hnn h2 3
  rw [mul_pow, ← Real.rpow_natCast ((x + 2) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hpos.le] at h3
  norm_num at h3
  linarith only [h3, hx]

private lemma log_cube_le_sqrt_of_ge_exp100_m124 {x : ℝ} (hx : Real.exp 100 ≤ x) :
    (Real.log (x + 2)) ^ (3 : ℕ) ≤ x ^ ((1 : ℝ) / 2) := by
  have hx_ge_e100 : (2 : ℝ) ^ (100 : ℕ) ≤ x := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ Real.exp 100 := by
      calc (2 : ℝ) ^ (100 : ℕ) ≤ (Real.exp 1) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 100
        _ = Real.exp 100 := by rw [← Real.exp_natCast_mul]; norm_num
    linarith only [h1, hx]
  have hx2 : 2 ≤ x := le_trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 100)) hx_ge_e100
  have hx_pos : 0 < x := by linarith only [hx2]
  have hx2_le : x + 2 ≤ x ^ ((13 : ℝ) / 12) := by
    have h2_le : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 12) := by
      have h1 : (2 : ℝ) ^ (12 : ℕ) ≤ x := le_trans (pow_le_pow_right₀ (by norm_num) (by omega : 12 ≤ 100)) hx_ge_e100
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 12)
      rw [← Real.rpow_natCast (2 : ℝ) 12, ← Real.rpow_mul (by norm_num)] at h2
      norm_num at h2; exact h2
    have hstep : x + 2 ≤ x * x ^ ((1 : ℝ) / 12) := by
      have := mul_le_mul_of_nonneg_left h2_le hx_pos.le
      nlinarith only [this, hx2]
    have hmul : x * x ^ ((1 : ℝ) / 12) = x ^ ((13 : ℝ) / 12) := by
      calc x * x ^ ((1 : ℝ) / 12) = x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 12) := by rw [Real.rpow_one]
        _ = x ^ (1 + (1 : ℝ) / 12) := (Real.rpow_add hx_pos _ _).symm
        _ = x ^ ((13 : ℝ) / 12) := by norm_num
    linarith only [hstep, hmul]
  have hlog_le : Real.log (x + 2) ≤ 13 * x ^ ((1 : ℝ) / 12) := by
    have h1 := Real.log_le_log (by positivity) hx2_le
    rw [Real.log_rpow hx_pos] at h1
    have h2 : Real.log (x ^ ((1 : ℝ) / 12)) ≤ x ^ ((1 : ℝ) / 12) := by
      linarith only [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 12))]
    rw [Real.log_rpow hx_pos] at h2
    linarith only [h1, h2]
  have hcube : (Real.log (x + 2)) ^ (3 : ℕ) ≤ (13 : ℝ) ^ (3 : ℕ) * x ^ ((1 : ℝ) / 4) := by
    have hnn : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith only [hx2])
    have h := pow_le_pow_left₀ hnn hlog_le 3
    rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 12)) 3, ← Real.rpow_mul hx_pos.le] at h
    norm_num at h ⊢; exact h
  have h13_le : (13 : ℝ) ^ (3 : ℕ) ≤ x ^ ((1 : ℝ) / 4) := by
    have h1 : ((13 : ℝ) ^ (3 : ℕ)) ^ (4 : ℕ) ≤ x := by
      have h2 : ((13 : ℝ) ^ (3 : ℕ)) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
      linarith only [h2, hx_ge_e100]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
    rw [← Real.rpow_natCast ((13 : ℝ) ^ (3 : ℕ)) 4, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2 ⊢; exact h2
  have hmul := mul_le_mul_of_nonneg_right h13_le (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 4)).le
  have hadd : x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) = x ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hx_pos]; norm_num
  linarith only [hcube, hmul, hadd]

private lemma log_le_four_rpow_quarter_m124 {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have hx_pos : 0 < x := by linarith only [hx]
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 4))
  rw [Real.log_rpow hx_pos] at h; linarith only [h]

/-- 3-way 래퍼: 서로소 `a + b = c`와 임의의 `p ∈ (a * b * c).primeFactors`에 대한 다중-광선 유리원뿔 $p$-진 부치 상계! -/
theorem c_exp_padic_per_prime_abc_multiCone_subpoly {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ}
    {a b c R_rem M_sm R p : ℕ}
    (hD : 1 ≤ D) (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ))
    (hrem_le : multiConeRemRad S_small D N e (a * b * c) ≤ R_rem)
    (hsm_le : coneSmallPart S_small (a * b * c) ≤ M_sm)
    (hrad_le : rad (a * b * c) ≤ R)
    (hp_mem : p ∈ (a * b * c).primeFactors) :
    ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
      (p : ℝ) * multiConeWeight K N R *
        Real.exp (6600 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) *
        (Real.log ((p : ℝ) + 2) + Real.log (R_rem : ℝ) + Real.log ((D : ℝ) + 2) +
          Real.log (Real.log ((M_sm : ℝ) + 2) + 2) +
          Real.log (multiConeWeight K N R + 2) +
          Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by
  have hc : 1 ≤ c := by omega
  have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpdvd : p ∣ a * b * c := Nat.dvd_of_mem_primeFactors hp_mem
  have hrad_sub : ∀ u v : ℕ, u.Coprime v → rad u ≤ rad (u * v) := fun u v huv => by
    unfold rad
    have hpos : 0 < ∏ q ∈ (u * v).primeFactors, q := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
    exact Nat.le_of_dvd hpos (Finset.prod_dvd_prod_of_subset _ _ id (by rw [huv.primeFactors_mul]; exact Finset.subset_union_left))
  have hval_split : ∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → 1 ≤ z → x.Coprime z → y.Coprime z →
      p ∣ z → (x * y * z).factorization p = z.factorization p := fun x y z hx hy hz hxz hyz hpz => by
    have hnx : ¬ p ∣ x := fun h => hp.not_dvd_one (hxz ▸ Nat.dvd_gcd h hpz)
    have hny : ¬ p ∣ y := fun h => hp.not_dvd_one (hyz ▸ Nat.dvd_gcd h hpz)
    rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega),
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnx, Nat.factorization_eq_zero_of_not_dvd hny, zero_add, zero_add]
  rcases hp.dvd_mul.mp hpdvd with hab | hpc
  · rcases hp.dvd_mul.mp hab with hpa | hpb
    · have hveq : (a * b * c).factorization p = a.factorization p := by
        rw [show a * b * c = b * c * a by ring]; exact hval_split b c a hb hc ha hcop.symm hcop_ac.symm hpa
      rw [hveq]
      refine c_exp_padic_per_prime_multiCone_subpoly hD hb hc ha hcop_bc hcop.symm hcop_ac.symm (Or.inr (by omega)) hL3
        (le_trans (by rw [show a * b * c = (b * c) * a by ring] at hrem_le ⊢; exact multiConeRemRad_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) ha (hcop.symm.mul_left hcop_ac.symm)) hrem_le)
        (le_trans (by rw [show a * b * c = (b * c) * a by ring] at hsm_le ⊢; exact coneSmallPart_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) ha (hcop.symm.mul_left hcop_ac.symm)) hsm_le)
        (le_trans (by rw [show a * b * c = (b * c) * a by ring] at hrad_le ⊢; exact hrad_sub (b * c) a (hcop.symm.mul_left hcop_ac.symm)) hrad_le)
        (by omega) le_rfl hp hpa
    · have hveq : (a * b * c).factorization p = b.factorization p := by
        rw [show a * b * c = a * c * b by ring]; exact hval_split a c b ha hc hb hcop hcop_bc.symm hpb
      rw [hveq]
      refine c_exp_padic_per_prime_multiCone_subpoly hD ha hc hb hcop_ac hcop hcop_bc.symm (Or.inr habc) hL3
        (le_trans (by rw [show a * b * c = (a * c) * b by ring] at hrem_le ⊢; exact multiConeRemRad_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) hb (hcop.mul_left hcop_bc.symm)) hrem_le)
        (le_trans (by rw [show a * b * c = (a * c) * b by ring] at hsm_le ⊢; exact coneSmallPart_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) hb (hcop.mul_left hcop_bc.symm)) hsm_le)
        (le_trans (by rw [show a * b * c = (a * c) * b by ring] at hrad_le ⊢; exact hrad_sub (a * c) b (hcop.mul_left hcop_bc.symm)) hrad_le)
        (by omega) le_rfl hp hpb
  · have hveq : (a * b * c).factorization p = c.factorization p := hval_split a b c ha hb hc hcop_ac hcop_bc hpc
    rw [hveq]
    refine c_exp_padic_per_prime_multiCone_subpoly hD ha hb hc hcop hcop_ac hcop_bc (Or.inl habc) hL3
      (le_trans (multiConeRemRad_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) hc (hcop_ac.mul_left hcop_bc)) hrem_le)
      (le_trans (coneSmallPart_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) hc (hcop_ac.mul_left hcop_bc)) hsm_le)
      (le_trans (hrad_sub (a * b) c (hcop_ac.mul_left hcop_bc)) hrad_le)
      (by omega) (by omega) hp hpc

/-- 다중-앵커 유리원뿔 총 부치 합 상계 (`∑_{p ∈ multiConePrimes} v_p(abc) log p`)!
    `K`개의 앵커 소인수 `L_anc : Fin K → ℕ` (`Q_anc = sup L_anc`)에서 각각 $p$-진 Baker를 적용하여 합산한다! -/
theorem c_exp_multiAnchor_cone_sum_subpoly {S_small : Finset ℕ} {D N K : ℕ} {L_anc : Fin K → ℕ}
    {a b c R_rem M_sm R : ℕ}
    (hD : 1 ≤ D) (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hL_mem : ∀ i : Fin K, L_anc i ∈ (a * b * c).primeFactors)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ))
    (hrem_le : multiConeRemRad S_small D N (fun i => (a * b * c).factorization (L_anc i)) (a * b * c) ≤ R_rem)
    (hsm_le : coneSmallPart S_small (a * b * c) ≤ M_sm)
    (hrad_le : rad (a * b * c) ≤ R) :
    let e_anc : Fin K → ℕ := fun i => (a * b * c).factorization (L_anc i)
    let Q_anc : ℕ := Finset.univ.sup L_anc
    ∑ p ∈ multiConePrimes S_small D N e_anc (a * b * c),
        ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
      (2 / (D : ℝ)) * ((K : ℝ) * (Q_anc : ℝ) + 1) *
        multiConeWeight K N R * ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) *
        Real.exp (6600 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) *
        (Real.log ((Q_anc : ℝ) + 2) + Real.log (R_rem : ℝ) + Real.log ((D : ℝ) + 2) +
          Real.log (Real.log ((M_sm : ℝ) + 2) + 2) +
          Real.log (multiConeWeight K N R + 2) +
          Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by
  intro e_anc Q_anc
  set L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
  set L_cn : ℝ := (N : ℝ) * Real.log ((R : ℝ) + 2) + 2
  set W_mc : ℝ := multiConeWeight K N R
  set E_sub : ℝ := Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ)
  set U_Q : ℝ := Real.log ((Q_anc : ℝ) + 2) + Real.log (R_rem : ℝ) + Real.log ((D : ℝ) + 2) +
    Real.log (L_sm + 2) + Real.log (W_mc + 2) + Real.log (max 2 (Real.log (c : ℝ)) + 2)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hMsm_pos : 1 ≤ M_sm := le_trans (coneSmallPart_pos S_small (a * b * c)) hsm_le
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hWmc_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N R
  have hLcn_ge2 : 2 ≤ L_cn := by
    have hnn : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m124 (Nat.cast_nonneg R))
    dsimp only [L_cn]; linarith only [hnn]
  have hUQ_nn : 0 ≤ U_Q := by
    have h1 : 0 ≤ Real.log ((Q_anc : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg Q_anc)
    have h2 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg D)
    have h3 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have h4 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have h5 : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
    dsimp only [U_Q]; linarith only [h1, hL3, h2, h3, h4, h5]
  -- Step 1: Bound `∑_{p ∈ multiConePrimes} v_p log p ≤ (2 / D) * (∑ i, e_anc i * log(L_anc i)) * L_cn`!
  have hsum_le_anc : ∑ p ∈ multiConePrimes S_small D N e_anc (a * b * c),
      ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
      (2 / (D : ℝ)) * (∑ i : Fin K, (e_anc i : ℝ) * Real.log (L_anc i : ℝ)) * L_cn := by
    have hterm : ∀ p ∈ multiConePrimes S_small D N e_anc (a * b * c),
        ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
          ((N : ℝ) * (∑ i : Fin K, (e_anc i : ℝ)) / (D : ℝ)) * Real.log (p : ℝ) := fun p hp => by
      rcases (Finset.mem_filter.mp hp).2.2 with ⟨i, _, j, _, hjN, hmul⟩
      have hmul_r : (D : ℝ) * ((a * b * c).factorization p : ℝ) = (j : ℝ) * (e_anc i : ℝ) := by exact_mod_cast hmul
      have hei_le : (e_anc i : ℝ) ≤ ∑ k : Fin K, (e_anc k : ℝ) :=
        Finset.single_le_sum (fun k _ => Nat.cast_nonneg (e_anc k)) (Finset.mem_univ i)
      have hv_le : ((a * b * c).factorization p : ℝ) ≤ (N : ℝ) * (∑ k : Fin K, (e_anc k : ℝ)) / (D : ℝ) := by
        rw [le_div_iff₀ hD_pos, mul_comm _ (D : ℝ), hmul_r]
        exact mul_le_mul (by exact_mod_cast hjN) hei_le (Nat.cast_nonneg (e_anc i)) (Nat.cast_nonneg N)
      exact mul_le_mul_of_nonneg_right hv_le
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le))
    have hrad_sum : ∑ p ∈ multiConePrimes S_small D N e_anc (a * b * c), Real.log (p : ℝ) ≤ Real.log ((R : ℝ) + 2) := by
      calc ∑ p ∈ multiConePrimes S_small D N e_anc (a * b * c), Real.log (p : ℝ)
          ≤ ∑ p ∈ (a * b * c).primeFactors, Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log (p : ℝ)) (Finset.filter_subset _ _) fun p hp _ =>
              Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
        _ = Real.log (rad (a * b * c) : ℝ) := by
            unfold rad; rw [Nat.cast_prod, Real.log_prod]
            intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
        _ ≤ Real.log ((R : ℝ) + 2) := by
            have hpos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by
              unfold rad; exact_mod_cast Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
            exact Real.log_le_log hpos (by exact_mod_cast (by omega : rad (a * b * c) ≤ R + 2))
    have h1 : ∑ p ∈ multiConePrimes S_small D N e_anc (a * b * c), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
        ((N : ℝ) * (∑ k : Fin K, (e_anc k : ℝ)) / (D : ℝ)) * Real.log ((R : ℝ) + 2) := by
      calc ∑ p ∈ multiConePrimes S_small D N e_anc (a * b * c), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)
          ≤ ∑ p ∈ multiConePrimes S_small D N e_anc (a * b * c),
              ((N : ℝ) * (∑ k : Fin K, (e_anc k : ℝ)) / (D : ℝ)) * Real.log (p : ℝ) := Finset.sum_le_sum hterm
        _ = ((N : ℝ) * (∑ k : Fin K, (e_anc k : ℝ)) / (D : ℝ)) *
              ∑ p ∈ multiConePrimes S_small D N e_anc (a * b * c), Real.log (p : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ ((N : ℝ) * (∑ k : Fin K, (e_anc k : ℝ)) / (D : ℝ)) * Real.log ((R : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left hrad_sum (div_nonneg (mul_nonneg (Nat.cast_nonneg N) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) hD_pos.le)
    have hsum_e_le : ∑ k : Fin K, (e_anc k : ℝ) ≤ 2 * ∑ k : Fin K, (e_anc k : ℝ) * Real.log (L_anc k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hpr := Nat.prime_of_mem_primeFactors (hL_mem k)
      have hlog_ge : (1 : ℝ) / 2 ≤ Real.log (L_anc k : ℝ) :=
        le_trans log_two_ge_half_m124 (Real.log_le_log (by norm_num) (by exact_mod_cast hpr.two_le))
      nlinarith only [hlog_ge, Nat.cast_nonneg (α := ℝ) (e_anc k)]
    have hdiv : (∑ k : Fin K, (e_anc k : ℝ)) / (D : ℝ) ≤
        (2 / (D : ℝ)) * ∑ k : Fin K, (e_anc k : ℝ) * Real.log (L_anc k : ℝ) := by
      rw [show (2 / (D : ℝ)) * ∑ k : Fin K, (e_anc k : ℝ) * Real.log (L_anc k : ℝ) =
          (2 * ∑ k : Fin K, (e_anc k : ℝ) * Real.log (L_anc k : ℝ)) / (D : ℝ) by ring]
      exact div_le_div_of_nonneg_right hsum_e_le hD_pos.le
    have hN_le : (N : ℝ) * Real.log ((R : ℝ) + 2) ≤ L_cn := by dsimp only [L_cn]; linarith
    have h2 := mul_le_mul hdiv hN_le (mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m124 (Nat.cast_nonneg R)))
      (mul_nonneg (div_nonneg (by norm_num) hD_pos.le) (Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (hL_mem k)).one_le))))
    have hre : ((N : ℝ) * (∑ k : Fin K, (e_anc k : ℝ)) / (D : ℝ)) * Real.log ((R : ℝ) + 2) =
        ((∑ k : Fin K, (e_anc k : ℝ)) / (D : ℝ)) * ((N : ℝ) * Real.log ((R : ℝ) + 2)) := by ring
    linarith only [h1, h2, hre]
  -- Step 2: Bound each `e_anc i * log(L_anc i)` by `c_exp_padic_per_prime_abc_multiCone_subpoly`!
  have hanc_sum : ∑ i : Fin K, (e_anc i : ℝ) * Real.log (L_anc i : ℝ) ≤
      ((K : ℝ) * (Q_anc : ℝ) + 1) * (W_mc * Real.exp (6600 * E_sub) * L_sm ^ (2 : ℕ) * U_Q ^ (3 : ℕ)) := by
    have hterm : ∀ i : Fin K, (e_anc i : ℝ) * Real.log (L_anc i : ℝ) ≤
        (Q_anc : ℝ) * (W_mc * Real.exp (6600 * E_sub) * L_sm ^ (2 : ℕ) * U_Q ^ (3 : ℕ)) := fun i => by
      have hpad := c_exp_padic_per_prime_abc_multiCone_subpoly hD ha hb hcop habc hL3 hrem_le hsm_le hrad_le (hL_mem i)
      have hLi_le : L_anc i ≤ Q_anc := Finset.le_sup (f := L_anc) (Finset.mem_univ i)
      have hlogL : Real.log ((L_anc i : ℝ) + 2) ≤ Real.log ((Q_anc : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : L_anc i + 2 ≤ Q_anc + 2))
      have hU3 : (Real.log ((L_anc i : ℝ) + 2) + Real.log (R_rem : ℝ) + Real.log ((D : ℝ) + 2) +
          Real.log (L_sm + 2) + Real.log (W_mc + 2) + Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) ≤ U_Q ^ (3 : ℕ) := by
        refine pow_le_pow_left₀ ?_ (by dsimp only [U_Q]; linarith only [hlogL]) 3
        have h1 : 0 ≤ Real.log ((L_anc i : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg _)
        have h2 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg D)
        have h3 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
        have h4 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
        have h5 : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
        linarith only [h1, hL3, h2, h3, h4, h5]
      have hpre_nn : 0 ≤ W_mc * Real.exp (6600 * E_sub) * L_sm ^ (2 : ℕ) :=
        mul_nonneg (mul_nonneg (by linarith only [hWmc_ge2]) (Real.exp_pos _).le) (sq_nonneg L_sm)
      have hm1 := mul_le_mul_of_nonneg_right (by exact_mod_cast hLi_le : (L_anc i : ℝ) ≤ (Q_anc : ℝ)) hpre_nn
      have hm2 := mul_le_mul hm1 hU3 (pow_nonneg (by
        have h1 : 0 ≤ Real.log ((L_anc i : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg _)
        have h2 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg D)
        have h3 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
        have h4 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
        have h5 : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
        linarith only [h1, hL3, h2, h3, h4, h5]) 3) (mul_nonneg (Nat.cast_nonneg Q_anc) hpre_nn)
      have hre1 : ∀ (a b c d e : ℝ), a * b * c * d * e = a * (b * c * d) * e := fun _ _ _ _ _ => by ring
      have hre2 : ∀ (a b c d e : ℝ), a * (b * c * d) * e = a * (b * c * d * e) := fun _ _ _ _ _ => by ring
      rw [hre1] at hpad
      have hres := le_trans hpad hm2
      rwa [hre2] at hres
    have hsum1 : ∑ i : Fin K, (e_anc i : ℝ) * Real.log (L_anc i : ℝ) ≤
        ((K : ℝ) * (Q_anc : ℝ)) * (W_mc * Real.exp (6600 * E_sub) * L_sm ^ (2 : ℕ) * U_Q ^ (3 : ℕ)) := by
      calc ∑ i : Fin K, (e_anc i : ℝ) * Real.log (L_anc i : ℝ)
          ≤ ∑ _i : Fin K, (Q_anc : ℝ) * (W_mc * Real.exp (6600 * E_sub) * L_sm ^ (2 : ℕ) * U_Q ^ (3 : ℕ)) := Finset.sum_le_sum fun i _ => hterm i
        _ = (K : ℝ) * ((Q_anc : ℝ) * (W_mc * Real.exp (6600 * E_sub) * L_sm ^ (2 : ℕ) * U_Q ^ (3 : ℕ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ((K : ℝ) * (Q_anc : ℝ)) * (W_mc * Real.exp (6600 * E_sub) * L_sm ^ (2 : ℕ) * U_Q ^ (3 : ℕ)) := by ring
    have hfac_nn : 0 ≤ W_mc * Real.exp (6600 * E_sub) * L_sm ^ (2 : ℕ) * U_Q ^ (3 : ℕ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hWmc_ge2]) (Real.exp_pos _).le) (sq_nonneg L_sm)) (pow_nonneg hUQ_nn 3)
    exact le_trans hsum1 (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hfac_nn)
  have hcomb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hanc_sum (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hD_pos.le)) (by linarith only [hLcn_ge2] : 0 ≤ L_cn)
  have hre : ∀ (a b c d e f g : ℝ), a * (b * (c * d * e * f)) * g = a * b * c * g * d * e * f := fun _ _ _ _ _ _ _ => by ring
  rw [hre] at hcomb
  exact le_trans hsum_le_anc hcomb

/-- 다중-광선 복잡도 초과 인자 `A_mc(K, N, R, R_rem) = max 1 (multiConeWeight(K, N, R) * L_cn / B_sm(R_rem))`. -/
noncomputable def excessMultiConeLog (K N R R_rem : ℕ) : ℝ :=
  max 1 ((multiConeWeight K N R * ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2)) / smallPartBudget R_rem)

/-- 다중-앵커 소인수 초과 인자 `A_Q(K, Q_anc, R_rem) = max 1 ((K * Q_anc + 1) / B_sm(R_rem))`. -/
noncomputable def excessAnchorPrimeLog (K Q_anc R_rem : ℕ) : ℝ :=
  max 1 (((K : ℝ) * (Q_anc : ℝ) + 1) / smallPartBudget R_rem)

lemma excessMultiConeLog_ge_one (K N R R_rem : ℕ) : 1 ≤ excessMultiConeLog K N R R_rem :=
  le_max_left 1 _

lemma excessAnchorPrimeLog_ge_one (K Q_anc R_rem : ℕ) : 1 ≤ excessAnchorPrimeLog K Q_anc R_rem :=
  le_max_left 1 _

lemma multiCone_log_le_budget_mul_excess (K N R R_rem : ℕ) :
    multiConeWeight K N R * ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) ≤
      smallPartBudget R_rem * excessMultiConeLog K N R R_rem := by
  have hB_pos : 0 < smallPartBudget R_rem := lt_of_lt_of_le (by norm_num) (smallPartBudget_ge_one R_rem)
  have h1 : (multiConeWeight K N R * ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2)) / smallPartBudget R_rem ≤
      excessMultiConeLog K N R R_rem := le_max_right _ _
  have h2 := mul_le_mul_of_nonneg_left h1 hB_pos.le
  rwa [mul_div_cancel₀ _ hB_pos.ne'] at h2

lemma anchorPrime_log_le_budget_mul_excess (K Q_anc R_rem : ℕ) :
    (K : ℝ) * (Q_anc : ℝ) + 1 ≤ smallPartBudget R_rem * excessAnchorPrimeLog K Q_anc R_rem := by
  have hB_pos : 0 < smallPartBudget R_rem := lt_of_lt_of_le (by norm_num) (smallPartBudget_ge_one R_rem)
  have h1 : ((K : ℝ) * (Q_anc : ℝ) + 1) / smallPartBudget R_rem ≤ excessAnchorPrimeLog K Q_anc R_rem := le_max_right _ _
  have h2 := mul_le_mul_of_nonneg_left h1 hB_pos.le
  rwa [mul_div_cancel₀ _ hB_pos.ne'] at h2

private lemma logc_multiCone_three_way_decomp {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ} {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) :
    Real.log (c : ℝ) ≤
      Real.log ((coneSmallPart S_small (a * b * c) : ℝ) + 2) +
      (∑ p ∈ multiConePrimes S_small D N e (a * b * c), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ multiConeRemPrimes S_small D N e (a * b * c), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) := by
  have hc : 1 ≤ c := by omega
  have habc_pos : 1 ≤ a * b * c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hlog_abc : Real.log ((a * b * c : ℕ) : ℝ) =
      ∑ p ∈ (a * b * c).primeFactors, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) := by
    conv_lhs => arg 1; arg 1; rw [Nat.prod_primeFactors_pow_factorization (by omega : a * b * c ≠ 0)]
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
    · intro p hp; exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hsplit1 : ∑ p ∈ (a * b * c).primeFactors, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) =
      (∑ p ∈ (a * b * c).primeFactors.filter (· ∈ S_small), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ (a * b * c).primeFactors.filter (· ∉ S_small), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (a * b * c).primeFactors (· ∈ S_small)]
  have hsplit2 : ∑ p ∈ (a * b * c).primeFactors.filter (· ∉ S_small),
        ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) =
      (∑ p ∈ multiConePrimes S_small D N e (a * b * c), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ multiConeRemPrimes S_small D N e (a * b * c), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((a * b * c).primeFactors.filter (· ∉ S_small))
          (fun p => inMultiRatCone D N e (a * b * c) p)]
    congr 1
    · unfold multiConePrimes; rw [Finset.filter_filter]
    · unfold multiConeRemPrimes; rw [Finset.filter_filter]
  have hsm_eq : ∑ p ∈ (a * b * c).primeFactors.filter (· ∈ S_small),
      ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) =
      Real.log (coneSmallPart S_small (a * b * c) : ℝ) :=
    log_coneSmallPart_eq_sum.symm
  have hlogM_le : Real.log (coneSmallPart S_small (a * b * c) : ℝ) ≤
      Real.log ((coneSmallPart S_small (a * b * c) : ℝ) + 2) :=
    Real.log_le_log (by exact_mod_cast coneSmallPart_pos S_small (a * b * c))
      (by exact_mod_cast (by omega : coneSmallPart S_small (a * b * c) ≤ coneSmallPart S_small (a * b * c) + 2))
  have hc_le_abc : c ≤ a * b * c := by
    have : 1 ≤ a * b := Nat.mul_pos (by omega) (by omega)
    nlinarith only [this, hc]
  have hlogc_le : Real.log (c : ℝ) ≤ Real.log ((a * b * c : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hc_le_abc)
  linarith only [hlogc_le, hlog_abc, hsplit1, hsplit2, hsm_eq, hlogM_le]

set_option maxHeartbeats 1200000 in
/-- **정리 124.6b (`unconditional_polylog_abc_of_bounded_multiAnchor_cone_rem_radical`)**:
임의의 `R0 : ℕ`에 대해, 다중-앵커 잔여 근기 `multiConeRemRad S_small D N e_anc (a * b * c) ≤ R0`이면:
$$\log c \le C(R_0) \cdot L_{\mathrm{sm}}^2 \cdot M_{\mathrm{cn}} \cdot Q_{\mathrm{tot}} \cdot (\log(D+2) + \log(Q_{\mathrm{tot}}+2) + \log(L_{\mathrm{sm}}+2) + \log(M_{\mathrm{cn}}+2))^3!$$ -/
theorem unconditional_polylog_abc_of_bounded_multiAnchor_cone_rem_radical (R0 : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D N K a b c : ℕ) (L_anc : Fin K → ℕ) (S_small : Finset ℕ),
        1 ≤ D → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        (∀ i : Fin K, L_anc i ∈ (a * b * c).primeFactors) →
        multiConeRemRad S_small D N (fun i => (a * b * c).factorization (L_anc i)) (a * b * c) ≤ R0 →
        let R : ℕ := rad (a * b * c)
        let L_sm : ℝ := Real.log ((coneSmallPart S_small (a * b * c) : ℝ) + 2)
        let M_cn : ℝ := multiConeWeight K N R * ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2)
        let Q_tot : ℝ := (K : ℝ) * ((Finset.univ.sup L_anc : ℕ) : ℝ) + 1
        Real.log (c : ℝ) ≤
          C * L_sm ^ (2 : ℕ) * M_cn * Q_tot *
            (Real.log ((D : ℝ) + 2) + Real.log (Q_tot + 2) +
              Real.log (L_sm + 2) + Real.log (M_cn + 2)) ^ (3 : ℕ) := by
  set R_b : ℕ := max R0 21
  have hRb_ge21 : 21 ≤ R_b := le_max_right R0 21
  have hL3 : 3 ≤ Real.log (R_b : ℝ) := by
    have he3 : Real.exp 3 ≤ (21 : ℝ) := by
      have h1 : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
      have h2 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
      have h3 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 3
      linarith only [h2, h3, show (2.72 : ℝ) ^ (3 : ℕ) ≤ 21 by norm_num]
    have h4 := Real.log_le_log (Real.exp_pos 3) (le_trans he3 (by exact_mod_cast hRb_ge21 : (21 : ℝ) ≤ (R_b : ℝ)))
    rwa [Real.log_exp] at h4
  set L_b : ℝ := Real.log (R_b : ℝ)
  set E_b : ℝ := L_b * log3R (R_b : ℝ) / log2R (R_b : ℝ)
  set K_b : ℝ := ((R_b : ℝ) ^ (2 : ℕ) + 4) * Real.exp (6600 * E_b)
  have hEb_nn : 0 ≤ E_b := by
    have := log2R_gt_one_m124 (R_b : ℝ); have := log3R_gt_one_m124 (R_b : ℝ); positivity
  have hKb_ge4 : 4 ≤ K_b := by
    have h1 : (4 : ℝ) ≤ (R_b : ℝ) ^ (2 : ℕ) + 4 := by linarith [sq_nonneg (R_b : ℝ)]
    have h2 : 1 ≤ Real.exp (6600 * E_b) := Real.one_le_exp (by positivity)
    dsimp only [K_b]; nlinarith only [h1, h2]
  set C_big : ℝ := (2 : ℝ) ^ (20 : ℕ) * K_b * (Real.log (K_b + 2) + 2 * L_b + 12) ^ (3 : ℕ)
  have hC_pos : 0 < C_big := by
    have : 0 ≤ Real.log (K_b + 2) := Real.log_nonneg (by linarith only [hKb_ge4])
    positivity
  refine ⟨C_big, hC_pos, fun D N K a b c L_anc S_small hD ha hb hcop habc hL_mem hrem_le => ?_⟩
  intro R L_sm M_cn Q_tot
  set e_anc : Fin K → ℕ := fun i => (a * b * c).factorization (L_anc i)
  set Q_anc : ℕ := Finset.univ.sup L_anc
  set M_sm : ℕ := coneSmallPart S_small (a * b * c)
  set L_cn : ℝ := (N : ℝ) * Real.log ((R : ℝ) + 2) + 2
  set W_mc : ℝ := multiConeWeight K N R
  have hMsm_pos : 1 ≤ M_sm := coneSmallPart_pos S_small (a * b * c)
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hLcn_ge2 : 2 ≤ L_cn := by
    have hnn : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m124 (Nat.cast_nonneg R))
    dsimp only [L_cn]; linarith only [hnn]
  have hWmc_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N R
  have hMcn_ge4 : 4 ≤ M_cn := by
    have h1 : 2 * 2 ≤ W_mc * L_cn := mul_le_mul hWmc_ge2 hLcn_ge2 (by norm_num) (by linarith only [hWmc_ge2])
    dsimp only [M_cn, W_mc, L_cn] at h1 ⊢; linarith only [h1]
  have hWmc_le_Mcn : W_mc ≤ M_cn := by
    have h1 : W_mc ≤ W_mc * L_cn := le_mul_of_one_le_right (by linarith only [hWmc_ge2]) (by linarith only [hLcn_ge2])
    dsimp only [M_cn, W_mc, L_cn] at h1 ⊢; exact h1
  have hQtot_ge1 : 1 ≤ Q_tot := by
    have : 0 ≤ (K : ℝ) * (Q_anc : ℝ) := mul_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg Q_anc)
    dsimp only [Q_tot, Q_anc]; linarith only [this]
  have hQanc_le_Qtot : (Q_anc : ℝ) ≤ Q_tot := by
    by_cases hK : K = 0
    · subst hK
      have hQ0 : Q_anc = 0 := by dsimp only [Q_anc]; simp
      dsimp only [Q_tot]; rw [hQ0]; norm_num
    · have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
      have h1 : (Q_anc : ℝ) ≤ (K : ℝ) * (Q_anc : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg Q_anc) hK1
      dsimp only [Q_tot, Q_anc] at h1 ⊢; linarith only [h1]
  have hLD_ge1 : 1 ≤ Real.log ((D : ℝ) + 2) :=
    le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ D + 2)))
  have hrem_Rb : multiConeRemRad S_small D N e_anc (a * b * c) ≤ R_b := le_trans hrem_le (le_max_left R0 21)
  set H : ℝ := max 2 (Real.log (c : ℝ))
  have hH_ge2 : 2 ≤ H := le_max_left 2 _
  have hlogc_le_H : Real.log (c : ℝ) ≤ H := le_max_right 2 _
  set C₂ : ℝ := 2 * L_b + 2 + Real.log ((D : ℝ) + 2) + Real.log (Q_tot + 2) + Real.log (L_sm + 2) + Real.log (M_cn + 2)
  have hC₂_ge7 : 7 ≤ C₂ := by
    have h1 : 0 ≤ Real.log (Q_tot + 2) := Real.log_nonneg (by linarith only [hQtot_ge1])
    have h2 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have h3 : 0 ≤ Real.log (M_cn + 2) := Real.log_nonneg (by linarith only [hMcn_ge4])
    dsimp only [C₂]; linarith only [hL3, hLD_ge1, h1, h2, h3]
  have hlogH_nn : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_ge2])
  have hlogW_le_M : Real.log (W_mc + 2) ≤ Real.log (M_cn + 2) :=
    Real.log_le_log (by linarith only [hWmc_ge2]) (by linarith only [hWmc_le_Mcn])
  have hlogQ_le_Qtot : Real.log ((Q_anc : ℝ) + 2) ≤ Real.log (Q_tot + 2) :=
    Real.log_le_log (by positivity) (by linarith only [hQanc_le_Qtot])
  -- Bound cone sum!
  have hcone_sum : ∑ p ∈ multiConePrimes S_small D N e_anc (a * b * c),
        ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
      2 * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * M_cn * Q_tot * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
    have hcs := c_exp_multiAnchor_cone_sum_subpoly (S_small := S_small) (D := D) (N := N) (L_anc := L_anc)
      (R_rem := R_b) (M_sm := M_sm) (R := R) hD ha hb hcop habc hL_mem hL3 hrem_Rb le_rfl le_rfl
    dsimp only at hcs
    have h2D : (2 : ℝ) / (D : ℝ) ≤ 2 := div_le_self (by norm_num) (by exact_mod_cast hD)
    have hU3 : (Real.log ((Q_anc : ℝ) + 2) + L_b + Real.log ((D : ℝ) + 2) +
        Real.log (L_sm + 2) + Real.log (W_mc + 2) + Real.log (H + 2)) ^ (3 : ℕ) ≤ (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
      refine pow_le_pow_left₀ ?_ (by dsimp only [C₂]; linarith only [hlogQ_le_Qtot, hlogW_le_M, hL3]) 3
      have h1 : 0 ≤ Real.log ((Q_anc : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg Q_anc)
      have h2 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
      have h3 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
      linarith only [h1, hL3, hLD_ge1, h2, h3, hlogH_nn]
    have hfac_nn : 0 ≤ Q_tot * M_cn * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hQtot_ge1]) (by linarith only [hMcn_ge4])) (Real.exp_pos _).le) (sq_nonneg L_sm)
    have hre1 : ∀ (a b c d e f g : ℝ), a * b * c * d * e * f * g = a * (b * (c * d) * e * f) * g := fun _ _ _ _ _ _ _ => by ring
    rw [hre1] at hcs
    have hm1 := mul_le_mul_of_nonneg_right h2D hfac_nn
    have hm2 := mul_le_mul hm1 hU3 (pow_nonneg (by
      have h1 : 0 ≤ Real.log ((Q_anc : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg Q_anc)
      have h2 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
      have h3 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
      linarith only [h1, hL3, hLD_ge1, h2, h3, hlogH_nn]) 3) (mul_nonneg (by norm_num) hfac_nn)
    have hre2 : ∀ (b c d e g : ℝ), 2 * (b * c * d * e) * g = 2 * d * e * c * b * g := fun _ _ _ _ _ => by ring
    rw [hre2] at hm2
    exact le_trans hcs hm2
  -- Bound remainder sum (`≤ R_b^2 * ...`)!
  have hrem_sum : ∑ p ∈ multiConeRemPrimes S_small D N e_anc (a * b * c),
        ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
      (R_b : ℝ) ^ (2 : ℕ) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * M_cn * Q_tot * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
    have hcard_le : ((multiConeRemPrimes S_small D N e_anc (a * b * c)).card : ℝ) ≤ (R_b : ℝ) := by
      have hsub : multiConeRemPrimes S_small D N e_anc (a * b * c) ⊆ Finset.Icc 1 R_b := fun p hp => by
        have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hp_le : p ≤ R_b := le_trans (Nat.le_of_dvd (multiConeRemRad_pos S_small D N e_anc (a * b * c)) (Finset.dvd_prod_of_mem id hp)) hrem_Rb
        exact Finset.mem_Icc.mpr ⟨hpr.pos, hp_le⟩
      have h1 : (multiConeRemPrimes S_small D N e_anc (a * b * c)).card ≤ R_b := by
        simpa [Nat.card_Icc] using Finset.card_le_card hsub
      exact_mod_cast h1
    have hterm : ∀ p ∈ multiConeRemPrimes S_small D N e_anc (a * b * c),
        ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
          (R_b : ℝ) * (Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * M_cn * Q_tot * (Real.log (H + 2) + C₂) ^ (3 : ℕ)) := fun p hp => by
      have hp_le : p ≤ R_b := le_trans (Nat.le_of_dvd (multiConeRemRad_pos S_small D N e_anc (a * b * c)) (Finset.dvd_prod_of_mem id hp)) hrem_Rb
      have hpad := c_exp_padic_per_prime_abc_multiCone_subpoly (S_small := S_small) (D := D) (N := N) (e := e_anc)
        (R_rem := R_b) (M_sm := M_sm) (R := R) hD ha hb hcop habc hL3 hrem_Rb le_rfl le_rfl (Finset.mem_filter.mp hp).1
      have hlogp : Real.log ((p : ℝ) + 2) ≤ L_b + 1 := by
        have hp2 : (p : ℝ) + 2 ≤ 2 * (R_b : ℝ) := by exact_mod_cast (by omega : p + 2 ≤ 2 * R_b)
        have h := Real.log_le_log (by positivity) hp2
        rw [Real.log_mul (by norm_num) (by positivity)] at h
        linarith only [h, log_two_le_one_m124]
      have hU3 : (Real.log ((p : ℝ) + 2) + L_b + Real.log ((D : ℝ) + 2) +
          Real.log (L_sm + 2) + Real.log (W_mc + 2) + Real.log (H + 2)) ^ (3 : ℕ) ≤ (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
        refine pow_le_pow_left₀ ?_ (by
          have h1 : 0 ≤ Real.log (Q_tot + 2) := Real.log_nonneg (by linarith only [hQtot_ge1])
          dsimp only [C₂]; linarith only [hlogp, hlogW_le_M, hL3, h1]) 3
        have h1 : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg p)
        have h2 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
        have h3 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
        linarith only [h1, hL3, hLD_ge1, h2, h3, hlogH_nn]
      have hW_MQ : W_mc ≤ M_cn * Q_tot := le_trans hWmc_le_Mcn (le_mul_of_one_le_right (by linarith only [hMcn_ge4]) hQtot_ge1)
      have hm1 := mul_le_mul (by exact_mod_cast hp_le : (p : ℝ) ≤ (R_b : ℝ)) hW_MQ (by linarith only [hWmc_ge2]) (Nat.cast_nonneg R_b)
      have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm1 (Real.exp_pos (6600 * E_b)).le) (sq_nonneg L_sm)
      have hm3 := mul_le_mul hm2 hU3 (pow_nonneg (by
        have h1 : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg p)
        have h2 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
        have h3 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
        linarith only [h1, hL3, hLD_ge1, h2, h3, hlogH_nn]) 3)
        (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg R_b) (mul_nonneg (by linarith only [hMcn_ge4]) (by linarith only [hQtot_ge1]))) (Real.exp_pos _).le) (sq_nonneg L_sm))
      have hre : ∀ (a b c d e f : ℝ), a * (b * c) * d * e * f = a * (d * e * b * c * f) := fun _ _ _ _ _ _ => by ring
      rw [hre] at hm3
      exact le_trans hpad hm3
    have hfac_nn : 0 ≤ Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * M_cn * Q_tot * (Real.log (H + 2) + C₂) ^ (3 : ℕ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg L_sm)) (by linarith only [hMcn_ge4]))
        (by linarith only [hQtot_ge1])) (pow_nonneg (by linarith only [hlogH_nn, hC₂_ge7]) 3)
    have hsum1 := calc ∑ p ∈ multiConeRemPrimes S_small D N e_anc (a * b * c), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ _p ∈ multiConeRemPrimes S_small D N e_anc (a * b * c),
            (R_b : ℝ) * (Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * M_cn * Q_tot * (Real.log (H + 2) + C₂) ^ (3 : ℕ)) :=
          Finset.sum_le_sum hterm
      _ = ((multiConeRemPrimes S_small D N e_anc (a * b * c)).card : ℝ) *
            ((R_b : ℝ) * (Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * M_cn * Q_tot * (Real.log (H + 2) + C₂) ^ (3 : ℕ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R_b : ℝ) * ((R_b : ℝ) * (Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * M_cn * Q_tot * (Real.log (H + 2) + C₂) ^ (3 : ℕ))) :=
          mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (Nat.cast_nonneg R_b) hfac_nn)
    have hre : ∀ (a b c d e f : ℝ), a * (a * (b * c * d * e * f)) = a ^ (2 : ℕ) * b * c * d * e * f := fun _ _ _ _ _ _ => by ring
    rwa [hre] at hsum1
  -- Bootstrap `H ≤ A_b * (log(1 * H + 2) + C₂)^3`!
  set M_fac : ℝ := L_sm ^ (2 : ℕ) * M_cn * Q_tot
  set A_b : ℝ := K_b * M_fac
  have hMfac_ge4 : 4 ≤ M_fac := by
    have h1 : 4 ≤ L_sm ^ (2 : ℕ) * M_cn := le_trans hMcn_ge4 (le_mul_of_one_le_left (by linarith only [hMcn_ge4]) (one_le_pow₀ hLsm_ge1))
    dsimp only [M_fac]; exact le_trans h1 (le_mul_of_one_le_right (by linarith only [h1]) hQtot_ge1)
  have hAb_ge4 : 4 ≤ A_b := by dsimp only [A_b]; nlinarith only [hKb_ge4, hMfac_ge4]
  have hU3_ge1 : 1 ≤ (Real.log (H + 2) + C₂) ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hlogH_nn, hC₂_ge7])
  have hH_bd : H ≤ A_b * (Real.log (1 * H + 2) + C₂) ^ (3 : ℕ) := by
    rw [one_mul]
    have hdecomp := logc_multiCone_three_way_decomp (S_small := S_small) (D := D) (N := N) (e := e_anc) ha hb habc
    have hLsm_le : L_sm ≤ Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * M_cn * Q_tot * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
      have h1 : L_sm ≤ L_sm ^ (2 : ℕ) := by nlinarith only [hLsm_ge1]
      have h2 : L_sm ^ (2 : ℕ) ≤ Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) := le_mul_of_one_le_left (sq_nonneg L_sm) (Real.one_le_exp (by positivity))
      have h3 : Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) ≤ Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * M_cn :=
        le_mul_of_one_le_right (mul_nonneg (Real.exp_pos _).le (sq_nonneg L_sm)) (by linarith only [hMcn_ge4])
      have h4 : Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * M_cn ≤ Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * M_cn * Q_tot :=
        le_mul_of_one_le_right (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg L_sm)) (by linarith only [hMcn_ge4])) hQtot_ge1
      have h5 : Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * M_cn * Q_tot ≤
          Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * M_cn * Q_tot * (Real.log (H + 2) + C₂) ^ (3 : ℕ) :=
        le_mul_of_one_le_right (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg L_sm))
          (by linarith only [hMcn_ge4])) (by linarith only [hQtot_ge1])) hU3_ge1
      exact le_trans h1 (le_trans h2 (le_trans h3 (le_trans h4 h5)))
    have hfac_nn : 0 ≤ Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * M_cn * Q_tot * (Real.log (H + 2) + C₂) ^ (3 : ℕ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg L_sm)) (by linarith only [hMcn_ge4]))
        (by linarith only [hQtot_ge1])) (by linarith only [hU3_ge1])
    have hlogc_le_rhs : Real.log (c : ℝ) ≤ A_b * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
      have hre : ∀ (r e x y z u : ℝ), ((r ^ (2 : ℕ) + 4) * e * (x * y * z)) * u =
          e * x * y * z * u + 2 * e * x * y * z * u + r ^ (2 : ℕ) * e * x * y * z * u + e * x * y * z * u :=
        fun _ _ _ _ _ _ => by ring
      dsimp only [A_b, K_b, M_fac]
      rw [hre]
      linarith only [hdecomp, hLsm_le, hcone_sum, hrem_sum, hfac_nn]
    exact max_le (by nlinarith only [hAb_ge4, hU3_ge1]) hlogc_le_rhs
  have hboot := universal_log_cube_bootstrap_m124 (by linarith only [hAb_ge4]) le_rfl (by linarith only [hC₂_ge7]) hH_bd
  -- Factor `log(A_b + 2) + C₂ ≤ (log(K_b + 2) + 2 * L_b + 12) * S_log`!
  have hlogAb : Real.log (1 * A_b + 2) ≤ Real.log (K_b + 2) + 2 * Real.log (L_sm + 2) + Real.log (M_cn + 2) + Real.log (Q_tot + 2) + 2 := by
    rw [one_mul]
    have harg : A_b + 2 ≤ 3 * (K_b + 2) * (L_sm + 2) ^ (2 : ℕ) * (M_cn + 2) * (Q_tot + 2) := by
      have h1 : L_sm ^ (2 : ℕ) ≤ (L_sm + 2) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hLsm_ge1]) (by linarith only [hLsm_ge1]) 2
      have h12 : L_sm ^ (2 : ℕ) * M_cn ≤ (L_sm + 2) ^ (2 : ℕ) * (M_cn + 2) :=
        mul_le_mul h1 (by linarith) (by linarith only [hMcn_ge4]) (sq_nonneg (L_sm + 2))
      have hM : M_fac ≤ (L_sm + 2) ^ (2 : ℕ) * (M_cn + 2) * (Q_tot + 2) :=
        mul_le_mul h12 (by linarith) (by linarith only [hQtot_ge1]) (mul_nonneg (sq_nonneg (L_sm + 2)) (by linarith only [hMcn_ge4]))
      have hprod_ge1 : 1 ≤ (L_sm + 2) ^ (2 : ℕ) * (M_cn + 2) * (Q_tot + 2) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hLsm_ge1]))
          (by linarith only [hMcn_ge4])) (by linarith only [hQtot_ge1])
      have hA1 : A_b ≤ K_b * ((L_sm + 2) ^ (2 : ℕ) * (M_cn + 2) * (Q_tot + 2)) :=
        mul_le_mul_of_nonneg_left hM (by linarith only [hKb_ge4])
      nlinarith only [hA1, hKb_ge4, hprod_ge1]
    exact log_four_prod_le_m124 (le_trans (by norm_num) hAb_ge4) (le_trans (by norm_num) hKb_ge4) hLsm_ge1 (le_trans (by norm_num) hMcn_ge4) hQtot_ge1 harg
  set S_log : ℝ := Real.log ((D : ℝ) + 2) + Real.log (Q_tot + 2) + Real.log (L_sm + 2) + Real.log (M_cn + 2)
  have hU_fac : Real.log (1 * A_b + 2) + C₂ ≤ (Real.log (K_b + 2) + 2 * L_b + 12) * S_log := by
    have hlogK_nn : 0 ≤ Real.log (K_b + 2) := Real.log_nonneg (by linarith only [hKb_ge4])
    have hlogQ_nn : 0 ≤ Real.log (Q_tot + 2) := Real.log_nonneg (by linarith only [hQtot_ge1])
    have hlogLsm_nn : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have hlogM_nn : 0 ≤ Real.log (M_cn + 2) := Real.log_nonneg (by linarith only [hMcn_ge4])
    have hSlog_ge1 : 1 ≤ S_log := by dsimp only [S_log]; linarith only [hLD_ge1, hlogQ_nn, hlogLsm_nn, hlogM_nn]
    have hsum_le : Real.log (1 * A_b + 2) + C₂ ≤ (Real.log (K_b + 2) + 2 * L_b + 4) + 3 * S_log := by
      dsimp only [C₂, S_log]; linarith only [hlogAb, hLD_ge1, hlogQ_nn, hlogLsm_nn, hlogM_nn]
    have hm1 : Real.log (K_b + 2) + 2 * L_b + 4 ≤ (Real.log (K_b + 2) + 2 * L_b + 4) * S_log :=
      le_mul_of_one_le_right (by linarith only [hlogK_nn, hL3]) hSlog_ge1
    have h3 : 3 * S_log ≤ 8 * S_log := by linarith only [hSlog_ge1]
    linarith only [hsum_le, hm1, h3,
      show (Real.log (K_b + 2) + 2 * L_b + 12) * S_log = (Real.log (K_b + 2) + 2 * L_b + 4) * S_log + 8 * S_log by ring]
  have hU3 : (Real.log (1 * A_b + 2) + C₂) ^ (3 : ℕ) ≤
      (Real.log (K_b + 2) + 2 * L_b + 12) ^ (3 : ℕ) * S_log ^ (3 : ℕ) := by
    have hnn : 0 ≤ Real.log (1 * A_b + 2) + C₂ := by
      have h1 : 0 ≤ Real.log (1 * A_b + 2) := Real.log_nonneg (by linarith only [hAb_ge4])
      linarith only [h1, hC₂_ge7]
    have h := pow_le_pow_left₀ hnn hU_fac 3; rwa [mul_pow] at h
  have hfin := le_trans hlogc_le_H (le_trans hboot (mul_le_mul_of_nonneg_left hU3 (mul_nonneg (by norm_num) (by linarith only [hAb_ge4]))))
  dsimp only [C_big, A_b, M_fac, S_log] at hfin ⊢
  have hrearr : ∀ (a b c d e f g : ℝ), (a * (b * (d * e * f))) * (c * g) = a * b * c * d * e * f * g := fun _ _ _ _ _ _ _ => by ring
  rwa [hrearr] at hfin

set_option maxHeartbeats 2400000 in
/-- **주정리 124.7 (`unconditional_global_multiAnchor_rational_cone_split_sharp_subpoly_abc`)**:
**전역 다중-앵커 $(D, N)$-유리원뿔 + 임의 분할 4중 무비용 흡수 주정리!**
절대 상수 $C > 0$가 존재하여, **모든** $D \ge 1, N, K \in \mathbb{N}$, **모든** 서로소 $a + b = c$,
**모든** 앵커 소인수 열 `L_anc : Fin K → ℕ` (`∀ i, L_anc i ∈ (a * b * c).primeFactors`, `Q_anc = sup L_anc`),
**모든** 소인수 부분집합 `S_small`에 대해:
$$\log c \le \exp\!\left(C \log(R_{\mathrm{rem}} + 2)\frac{(\log_3(R_{\mathrm{rem}} + 2))^3}{\log_2(R_{\mathrm{rem}} + 2)}\right) \cdot
  A_{\mathrm{sm}}^3 \cdot A_{\mathrm{mc}}^3 \cdot A_Q^3 \cdot A_D^6,$$
여기서 $\log(M_{\mathrm{small}} + 2),\, W_{\mathrm{mc}} L_{\mathrm{cn}},\, K Q_{\mathrm{anc}} + 1,\, \log(D + 2) \le B_{\mathrm{sm}}(R_{\mathrm{rem}})$이면
**네 초과 인자 $A_{\mathrm{sm}} = A_{\mathrm{mc}} = A_Q = A_D = 1$ (4중 100% 무비용 흡수)**! -/
theorem unconditional_global_multiAnchor_rational_cone_split_sharp_subpoly_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D N K a b c : ℕ) (L_anc : Fin K → ℕ) (S_small : Finset ℕ),
        1 ≤ D → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        (∀ i : Fin K, L_anc i ∈ (a * b * c).primeFactors) →
        let e_anc : Fin K → ℕ := fun i => (a * b * c).factorization (L_anc i)
        let Q_anc : ℕ := Finset.univ.sup L_anc
        let R_rem : ℕ := multiConeRemRad S_small D N e_anc (a * b * c)
        let M_sm : ℕ := coneSmallPart S_small (a * b * c)
        let R : ℕ := rad (a * b * c)
        Real.log (c : ℝ) ≤
          Real.exp (C * Real.log ((R_rem : ℝ) + 2) *
              ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
            (excessSmallLog M_sm R_rem) ^ (3 : ℕ) *
            (excessMultiConeLog K N R R_rem) ^ (3 : ℕ) *
            (excessAnchorPrimeLog K Q_anc R_rem) ^ (3 : ℕ) *
            (excessDenomLog D R_rem) ^ (6 : ℕ) := by
  set R_thresh : ℕ := ⌈Real.exp (Real.exp ((10 : ℝ) ^ 40))⌉₊
  obtain ⟨C_sm, hCsm_pos, hCsm⟩ := unconditional_polylog_abc_of_bounded_multiAnchor_cone_rem_radical R_thresh
  set B_cap : ℝ := ((R_thresh : ℝ) + 2) ^ ((1 : ℝ) / 16)
  have hBcap_ge1 : 1 ≤ B_cap := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) R_thresh]) (by norm_num)
  set c_floor : ℝ := 1 / log2R ((R_thresh : ℝ) + 2)
  have hcfloor_pos : 0 < c_floor := div_pos one_pos (lt_trans zero_lt_one (log2R_gt_one_m124 _))
  set C_small_exp : ℝ := (Real.log (C_sm * 64 * 81 * 81 * 81 * B_cap ^ (10 : ℕ) + 2)) / c_floor + 1
  set C_glob : ℝ := max (10000000 : ℝ) C_small_exp
  have hCglob_pos : 0 < C_glob := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C_glob, hCglob_pos, fun D N K a b c L_anc S_small hD ha hb hcop habc hL_mem => ?_⟩
  intro e_anc Q_anc R_rem M_sm R
  set A_sm : ℝ := excessSmallLog M_sm R_rem
  set A_mc : ℝ := excessMultiConeLog K N R R_rem
  set A_Q : ℝ := excessAnchorPrimeLog K Q_anc R_rem
  set A_D : ℝ := excessDenomLog D R_rem
  have hRrem_pos_nat : 1 ≤ R_rem := multiConeRemRad_pos S_small D N e_anc (a * b * c)
  have hAsm_ge1 : 1 ≤ A_sm := excessSmallLog_ge_one M_sm R_rem
  have hAmc_ge1 : 1 ≤ A_mc := excessMultiConeLog_ge_one K N R R_rem
  have hAQ_ge1 : 1 ≤ A_Q := excessAnchorPrimeLog_ge_one K Q_anc R_rem
  have hAD_ge1 : 1 ≤ A_D := excessDenomLog_ge_one D R_rem
  set L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
  set L_cn : ℝ := (N : ℝ) * Real.log ((R : ℝ) + 2) + 2
  set W_mc : ℝ := multiConeWeight K N R
  set M_cn : ℝ := W_mc * L_cn
  set Q_tot : ℝ := (K : ℝ) * (Q_anc : ℝ) + 1
  set L_D : ℝ := Real.log ((D : ℝ) + 2)
  have hMsm_pos : 1 ≤ M_sm := coneSmallPart_pos S_small (a * b * c)
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hLcn_ge2 : 2 ≤ L_cn := by
    have hnn : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m124 (Nat.cast_nonneg R))
    dsimp only [L_cn]; linarith only [hnn]
  have hWmc_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N R
  have hMcn_ge4 : 4 ≤ M_cn := by
    have h1 : 2 * 2 ≤ W_mc * L_cn := mul_le_mul hWmc_ge2 hLcn_ge2 (by norm_num) (by linarith only [hWmc_ge2])
    dsimp only [M_cn]; linarith only [h1]
  have hWmc_le_Mcn : W_mc ≤ M_cn := by
    dsimp only [M_cn]; exact le_mul_of_one_le_right (by linarith only [hWmc_ge2]) (by linarith only [hLcn_ge2])
  have hQtot_ge1 : 1 ≤ Q_tot := by
    have : 0 ≤ (K : ℝ) * (Q_anc : ℝ) := mul_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg Q_anc)
    dsimp only [Q_tot]; linarith only [this]
  have hQanc_le_Qtot : (Q_anc : ℝ) ≤ Q_tot := by
    by_cases hK : K = 0
    · subst hK
      have hQ0 : Q_anc = 0 := by dsimp only [Q_anc]; simp
      dsimp only [Q_tot]; rw [hQ0]; norm_num
    · have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
      have h1 : (Q_anc : ℝ) ≤ (K : ℝ) * (Q_anc : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg Q_anc) hK1
      dsimp only [Q_tot]; linarith only [h1]
  have hLD_ge1 : 1 ≤ L_D :=
    le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ D + 2)))
  by_cases hsmall : R_rem ≤ R_thresh
  · -- Small regime: `R_rem ≤ R_thresh`!
    have hbd := hCsm D N K a b c L_anc S_small hD ha hb hcop habc hL_mem hsmall
    dsimp only at hbd
    have hfac2 : (L_D + Real.log (Q_tot + 2) + Real.log (L_sm + 2) + Real.log (M_cn + 2)) ^ (3 : ℕ) ≤
        64 * 81 * 81 * 81 * L_D ^ (3 : ℕ) * Q_tot * L_sm * M_cn := by
      have h1 : 1 ≤ Real.log (Q_tot + 2) + 1 := by have := Real.log_nonneg (by linarith only [hQtot_ge1] : 1 ≤ Q_tot + 2); linarith only [this]
      have h2 : 1 ≤ Real.log (L_sm + 2) + 1 := by have := Real.log_nonneg (by linarith only [hLsm_ge1] : 1 ≤ L_sm + 2); linarith only [this]
      have h3 : 1 ≤ Real.log (M_cn + 2) + 1 := by have := Real.log_nonneg (by linarith only [hMcn_ge4] : 1 ≤ M_cn + 2); linarith only [this]
      have h12 : 1 ≤ (Real.log (Q_tot + 2) + 1) * (Real.log (L_sm + 2) + 1) := one_le_mul_of_one_le_of_one_le h1 h2
      have h123 : 1 ≤ (Real.log (Q_tot + 2) + 1) * (Real.log (L_sm + 2) + 1) * (Real.log (M_cn + 2) + 1) := one_le_mul_of_one_le_of_one_le h12 h3
      have hP_eq : L_D * (Real.log (Q_tot + 2) + 1) * (Real.log (L_sm + 2) + 1) * (Real.log (M_cn + 2) + 1) =
          L_D * ((Real.log (Q_tot + 2) + 1) * (Real.log (L_sm + 2) + 1) * (Real.log (M_cn + 2) + 1)) := by ring
      have hp1 : L_D ≤ L_D * (Real.log (Q_tot + 2) + 1) * (Real.log (L_sm + 2) + 1) * (Real.log (M_cn + 2) + 1) := by
        rw [hP_eq]; exact le_mul_of_one_le_right (by linarith only [hLD_ge1]) h123
      have hp2 : Real.log (Q_tot + 2) ≤ L_D * (Real.log (Q_tot + 2) + 1) * (Real.log (L_sm + 2) + 1) * (Real.log (M_cn + 2) + 1) := by
        have ha : Real.log (Q_tot + 2) ≤ L_D * (Real.log (Q_tot + 2) + 1) := by nlinarith only [hLD_ge1, h1]
        have hb : L_D * (Real.log (Q_tot + 2) + 1) ≤ L_D * (Real.log (Q_tot + 2) + 1) * (Real.log (L_sm + 2) + 1) :=
          le_mul_of_one_le_right (mul_nonneg (by linarith only [hLD_ge1]) (by linarith only [h1])) h2
        have hc : L_D * (Real.log (Q_tot + 2) + 1) * (Real.log (L_sm + 2) + 1) ≤
            L_D * (Real.log (Q_tot + 2) + 1) * (Real.log (L_sm + 2) + 1) * (Real.log (M_cn + 2) + 1) :=
          le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by linarith only [hLD_ge1]) (by linarith only [h1])) (by linarith only [h2])) h3
        exact le_trans ha (le_trans hb hc)
      have hp3 : Real.log (L_sm + 2) ≤ L_D * (Real.log (Q_tot + 2) + 1) * (Real.log (L_sm + 2) + 1) * (Real.log (M_cn + 2) + 1) := by
        have ha : Real.log (L_sm + 2) ≤ (Real.log (Q_tot + 2) + 1) * (Real.log (L_sm + 2) + 1) := by nlinarith only [h1, h2]
        have hb : (Real.log (Q_tot + 2) + 1) * (Real.log (L_sm + 2) + 1) ≤
            L_D * ((Real.log (Q_tot + 2) + 1) * (Real.log (L_sm + 2) + 1)) :=
          le_mul_of_one_le_left (mul_nonneg (by linarith only [h1]) (by linarith only [h2])) hLD_ge1
        have hc : L_D * ((Real.log (Q_tot + 2) + 1) * (Real.log (L_sm + 2) + 1)) ≤
            L_D * ((Real.log (Q_tot + 2) + 1) * (Real.log (L_sm + 2) + 1)) * (Real.log (M_cn + 2) + 1) :=
          le_mul_of_one_le_right (mul_nonneg (by linarith only [hLD_ge1]) (mul_nonneg (by linarith only [h1]) (by linarith only [h2]))) h3
        have h3' := le_trans ha (le_trans hb hc)
        rwa [← mul_assoc L_D] at h3'
      have hp4 : Real.log (M_cn + 2) ≤ L_D * (Real.log (Q_tot + 2) + 1) * (Real.log (L_sm + 2) + 1) * (Real.log (M_cn + 2) + 1) := by
        have ha : Real.log (M_cn + 2) ≤ Real.log (M_cn + 2) + 1 := by linarith
        have hb : Real.log (M_cn + 2) + 1 ≤
            L_D * ((Real.log (Q_tot + 2) + 1) * (Real.log (L_sm + 2) + 1)) * (Real.log (M_cn + 2) + 1) :=
          le_mul_of_one_le_left (by linarith only [h3]) (one_le_mul_of_one_le_of_one_le hLD_ge1 h12)
        have h4' := le_trans ha hb
        rwa [← mul_assoc L_D] at h4'
      have ha1 : L_D + Real.log (Q_tot + 2) + Real.log (L_sm + 2) + Real.log (M_cn + 2) ≤
          4 * L_D * (Real.log (Q_tot + 2) + 1) * (Real.log (L_sm + 2) + 1) * (Real.log (M_cn + 2) + 1) := by
        linarith only [hp1, hp2, hp3, hp4]
      have hnn : 0 ≤ L_D + Real.log (Q_tot + 2) + Real.log (L_sm + 2) + Real.log (M_cn + 2) := by
        have a1 : 0 ≤ Real.log (Q_tot + 2) := Real.log_nonneg (by linarith only [hQtot_ge1])
        have a2 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
        have a3 : 0 ≤ Real.log (M_cn + 2) := Real.log_nonneg (by linarith only [hMcn_ge4])
        linarith only [hLD_ge1, a1, a2, a3]
      have hcub := pow_le_pow_left₀ hnn ha1 3
      rw [mul_pow, mul_pow, mul_pow, mul_pow] at hcub
      have hc1 := log_add_two_plus_one_cube_le_m124 hQtot_ge1
      have hc2 := log_add_two_plus_one_cube_le_m124 hLsm_ge1
      have hc3 := log_add_two_plus_one_cube_le_m124 (by linarith only [hMcn_ge4] : 1 ≤ M_cn)
      have hm1 := mul_le_mul hc1 hc2 (pow_nonneg (by linarith only [h2]) 3) (mul_nonneg (by norm_num) (by linarith only [hQtot_ge1]))
      have hm2 := mul_le_mul hm1 hc3 (pow_nonneg (by linarith only [h3]) 3)
        (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hQtot_ge1])) (mul_nonneg (by norm_num) (by linarith only [hLsm_ge1])))
      have hm3 := mul_le_mul_of_nonneg_left hm2 (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) 3) (pow_nonneg (by linarith only [hLD_ge1]) 3))
      have hre1 : ∀ (a b c d : ℝ), a * b * c * d = a * (b * c * d) := fun _ _ _ _ => by ring
      rw [hre1] at hcub
      have hfin := le_trans hcub hm3
      have hre2 : ∀ (x y z w : ℝ), (4 : ℝ) ^ (3 : ℕ) * x * (81 * y * (81 * z) * (81 * w)) = 64 * 81 * 81 * 81 * x * y * z * w :=
        fun _ _ _ _ => by ring
      rwa [hre2] at hfin
    have hpoly : Real.log (c : ℝ) ≤ C_sm * 64 * 81 * 81 * 81 * L_sm ^ (3 : ℕ) * M_cn ^ (2 : ℕ) * Q_tot ^ (2 : ℕ) * L_D ^ (3 : ℕ) := by
      have hpre_nn : 0 ≤ C_sm * L_sm ^ (2 : ℕ) * M_cn * Q_tot :=
        mul_nonneg (mul_nonneg (mul_nonneg hCsm_pos.le (sq_nonneg L_sm)) (by linarith only [hMcn_ge4])) (by linarith only [hQtot_ge1])
      have hm := mul_le_mul_of_nonneg_left hfac2 hpre_nn
      have hfin := le_trans hbd hm
      have hre : ∀ (C x y z w : ℝ), C * x ^ (2 : ℕ) * y * z * (64 * 81 * 81 * 81 * w ^ (3 : ℕ) * z * x * y) =
          C * 64 * 81 * 81 * 81 * x ^ (3 : ℕ) * y ^ (2 : ℕ) * z ^ (2 : ℕ) * w ^ (3 : ℕ) := fun _ _ _ _ _ => by ring
      rwa [hre] at hfin
    have hB_le_cap : smallPartBudget R_rem ≤ B_cap :=
      le_trans (smallPartBudget_le_rpow_sixteenth R_rem)
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : R_rem + 2 ≤ R_thresh + 2)) (by norm_num))
    have hLsm_cap : L_sm ≤ B_cap * A_sm :=
      le_trans (log_small_le_budget_mul_excess M_sm R_rem) (mul_le_mul_of_nonneg_right hB_le_cap (by linarith only [hAsm_ge1]))
    have hMcn_cap : M_cn ≤ B_cap * A_mc :=
      le_trans (multiCone_log_le_budget_mul_excess K N R R_rem) (mul_le_mul_of_nonneg_right hB_le_cap (by linarith only [hAmc_ge1]))
    have hQtot_cap : Q_tot ≤ B_cap * A_Q :=
      le_trans (anchorPrime_log_le_budget_mul_excess K Q_anc R_rem) (mul_le_mul_of_nonneg_right hB_le_cap (by linarith only [hAQ_ge1]))
    have hLD_cap : L_D ≤ B_cap * A_D :=
      le_trans (denom_log_le_budget_mul_excess D R_rem) (mul_le_mul_of_nonneg_right hB_le_cap (by linarith only [hAD_ge1]))
    have hLsm3 : L_sm ^ (3 : ℕ) ≤ B_cap ^ (3 : ℕ) * A_sm ^ (3 : ℕ) := by
      have h := pow_le_pow_left₀ (by linarith only [hLsm_ge1]) hLsm_cap 3; rwa [mul_pow] at h
    have hMcn2 : M_cn ^ (2 : ℕ) ≤ B_cap ^ (2 : ℕ) * A_mc ^ (3 : ℕ) := by
      have h := pow_le_pow_left₀ (by linarith only [hMcn_ge4]) hMcn_cap 2; rw [mul_pow B_cap A_mc 2] at h
      exact le_trans h (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hAmc_ge1 (by omega : 2 ≤ 3)) (sq_nonneg B_cap))
    have hQtot2 : Q_tot ^ (2 : ℕ) ≤ B_cap ^ (2 : ℕ) * A_Q ^ (3 : ℕ) := by
      have h := pow_le_pow_left₀ (by linarith only [hQtot_ge1]) hQtot_cap 2; rw [mul_pow B_cap A_Q 2] at h
      exact le_trans h (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hAQ_ge1 (by omega : 2 ≤ 3)) (sq_nonneg B_cap))
    have hLD3 : L_D ^ (3 : ℕ) ≤ B_cap ^ (3 : ℕ) * A_D ^ (6 : ℕ) := by
      have h := pow_le_pow_left₀ (by linarith only [hLD_ge1]) hLD_cap 3; rw [mul_pow B_cap A_D 3] at h
      exact le_trans h (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hAD_ge1 (by omega : 3 ≤ 6)) (pow_nonneg (by linarith only [hBcap_ge1]) 3))
    have hprod_cap : L_sm ^ (3 : ℕ) * M_cn ^ (2 : ℕ) * Q_tot ^ (2 : ℕ) * L_D ^ (3 : ℕ) ≤
        B_cap ^ (10 : ℕ) * (A_sm ^ (3 : ℕ) * A_mc ^ (3 : ℕ) * A_Q ^ (3 : ℕ) * A_D ^ (6 : ℕ)) := by
      have h12 := mul_le_mul hLsm3 hMcn2 (sq_nonneg M_cn) (mul_nonneg (pow_nonneg (by linarith only [hBcap_ge1]) 3) (pow_nonneg (by linarith only [hAsm_ge1]) 3))
      have h123 := mul_le_mul h12 hQtot2 (sq_nonneg Q_tot)
        (mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hBcap_ge1]) 3) (pow_nonneg (by linarith only [hAsm_ge1]) 3))
          (mul_nonneg (sq_nonneg B_cap) (pow_nonneg (by linarith only [hAmc_ge1]) 3)))
      have h1234 := mul_le_mul h123 hLD3 (pow_nonneg (by linarith only [hLD_ge1]) 3)
        (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hBcap_ge1]) 3) (pow_nonneg (by linarith only [hAsm_ge1]) 3))
          (mul_nonneg (sq_nonneg B_cap) (pow_nonneg (by linarith only [hAmc_ge1]) 3)))
          (mul_nonneg (sq_nonneg B_cap) (pow_nonneg (by linarith only [hAQ_ge1]) 3)))
      have hre : ∀ (B a b c d : ℝ),
          B ^ (3 : ℕ) * a ^ (3 : ℕ) * (B ^ (2 : ℕ) * b ^ (3 : ℕ)) * (B ^ (2 : ℕ) * c ^ (3 : ℕ)) * (B ^ (3 : ℕ) * d ^ (6 : ℕ)) =
          B ^ (10 : ℕ) * (a ^ (3 : ℕ) * b ^ (3 : ℕ) * c ^ (3 : ℕ) * d ^ (6 : ℕ)) := fun _ _ _ _ _ => by ring
      rwa [hre] at h1234
    have hstep1 : Real.log (c : ℝ) ≤ (C_sm * 64 * 81 * 81 * 81 * B_cap ^ (10 : ℕ)) *
        (A_sm ^ (3 : ℕ) * A_mc ^ (3 : ℕ) * A_Q ^ (3 : ℕ) * A_D ^ (6 : ℕ)) := by
      have h := mul_le_mul_of_nonneg_left hprod_cap (by positivity : 0 ≤ C_sm * 64 * 81 * 81 * 81)
      have hre1 : ∀ (K x y z w : ℝ), K * x * y * z * w = K * (x * y * z * w) := fun _ _ _ _ _ => by ring
      have hre2 : ∀ (K B A : ℝ), K * (B * A) = (K * B) * A := fun _ _ _ => by ring
      rw [hre1] at hpoly
      have hcomb := le_trans hpoly h
      rwa [hre2] at hcomb
    have hfloor : c_floor ≤ Real.log ((R_rem : ℝ) + 2) *
        ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by
      have hlog_ge1 : 1 ≤ Real.log ((R_rem : ℝ) + 2) :=
        le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R_rem + 2)))
      have hL3_ge1 : 1 ≤ (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) := one_le_pow₀ (log3R_gt_one_m124 _).le
      have hL2_le : log2R ((R_rem : ℝ) + 2) ≤ log2R ((R_thresh : ℝ) + 2) :=
        log2R_mono_m124 (by positivity) (by exact_mod_cast (by omega : R_rem + 2 ≤ R_thresh + 2))
      have hdiv_ge : c_floor ≤ (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2) :=
        div_le_div₀ (by positivity) hL3_ge1 (lt_trans zero_lt_one (log2R_gt_one_m124 _)) hL2_le
      exact le_trans hdiv_ge (le_mul_of_one_le_left
        (div_nonneg (pow_nonneg (by linarith only [log3R_gt_one_m124 ((R_rem : ℝ) + 2)]) 3)
          (lt_trans zero_lt_one (log2R_gt_one_m124 _)).le) hlog_ge1)
    have hC_ge : C_small_exp ≤ C_glob := le_max_right _ _
    have hexp_ge : C_sm * 64 * 81 * 81 * 81 * B_cap ^ (10 : ℕ) ≤
        Real.exp (C_glob * Real.log ((R_rem : ℝ) + 2) *
          ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) := by
      have harg_ge : Real.log (C_sm * 64 * 81 * 81 * 81 * B_cap ^ (10 : ℕ) + 2) ≤
          C_glob * Real.log ((R_rem : ℝ) + 2) *
            ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by
        have h1 : Real.log (C_sm * 64 * 81 * 81 * 81 * B_cap ^ (10 : ℕ) + 2) ≤ C_small_exp * c_floor := by
          dsimp only [C_small_exp]
          rw [add_mul, div_mul_cancel₀ _ hcfloor_pos.ne']
          linarith only [hcfloor_pos]
        have h2 := mul_le_mul hC_ge hfloor hcfloor_pos.le hCglob_pos.le
        rw [← mul_assoc] at h2
        linarith only [h1, h2]
      have h3 := Real.exp_le_exp.mpr harg_ge
      rw [Real.exp_log (by positivity)] at h3
      linarith only [h3]
    have hA_nn : 0 ≤ A_sm ^ (3 : ℕ) * A_mc ^ (3 : ℕ) * A_Q ^ (3 : ℕ) * A_D ^ (6 : ℕ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hAsm_ge1]) 3) (pow_nonneg (by linarith only [hAmc_ge1]) 3))
        (pow_nonneg (by linarith only [hAQ_ge1]) 3)) (pow_nonneg (by linarith only [hAD_ge1]) 6)
    have hfin := le_trans hstep1 (mul_le_mul_of_nonneg_right hexp_ge hA_nn)
    have hre : ∀ (E a b c d : ℝ), E * (a * b * c * d) = E * a * b * c * d := fun _ _ _ _ _ => by ring
    rwa [hre] at hfin
  · -- Large regime: `R_rem > R_thresh`! Invoke `subset_sheared_abc_contradiction` on `P_hi = multiConeRemPrimes`!
    push Not at hsmall
    have hRrem_gt : Real.exp (Real.exp ((10 : ℝ) ^ 40)) < (R_rem : ℝ) := by
      have h1 : (R_thresh : ℝ) < (R_rem : ℝ) := by exact_mod_cast hsmall
      exact lt_of_le_of_lt (Nat.le_ceil _) h1
    set P_hi : Finset ℕ := multiConeRemPrimes S_small D N e_anc (a * b * c)
    have hPhi_sub : P_hi ⊆ (a * b * c).primeFactors := Finset.filter_subset _ _
    have hR_eq : R_rem = ∏ p ∈ P_hi, p := rfl
    set L : ℝ := Real.log (R_rem : ℝ)
    set L2 : ℝ := log2R (R_rem : ℝ)
    set L3 : ℝ := log3R (R_rem : ℝ)
    set ε : ℝ := 4000000 * (L3 ^ (3 : ℕ) / L2)
    set L_scale : ℝ := A_sm * A_mc * A_Q * A_D ^ (2 : ℕ)
    set L_R : ℝ := max L L_scale
    have hRrem_ge2 : (2 : ℝ) ≤ (R_rem : ℝ) := by
      have ha1 := Real.add_one_le_exp ((10 : ℝ) ^ 40)
      have ha2 := Real.add_one_le_exp (Real.exp ((10 : ℝ) ^ 40))
      linarith only [ha1, ha2, hRrem_gt]
    have hRrem_pos : (0 : ℝ) < (R_rem : ℝ) := by linarith only [hRrem_ge2]
    have hL_ge_exp40 : Real.exp ((10 : ℝ) ^ 40) ≤ L := by
      have h := Real.log_le_log (Real.exp_pos _) hRrem_gt.le; rwa [Real.log_exp] at h
    have hL_ge_exp100 : Real.exp 100 ≤ L :=
      le_trans (Real.exp_le_exp.mpr (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ 40)) hL_ge_exp40
    have hL_ge3 : 3 ≤ L := le_trans (by have := Real.add_one_le_exp (100 : ℝ); linarith only [this]) hL_ge_exp100
    have hL_pos : 0 < L := by linarith only [hL_ge3]
    have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL_ge3]
    have hL2_ge : (10 : ℝ) ^ 40 ≤ L2 := by
      have h := Real.log_le_log (Real.exp_pos _) hL_ge_exp40; rw [Real.log_exp] at h; rwa [hL2_eq]
    have hL2_gt1 : 1 < L2 := log2R_gt_one_m124 (R_rem : ℝ)
    have hL3_eq : L3 = Real.log L2 := by
      dsimp only [L3, log3R]; rw [max_eq_right (by linarith only [hL2_ge] : 3 ≤ L2)]
    have hL3_ge2 : 2 ≤ L3 := by
      have he2 : Real.exp 2 ≤ (10 : ℝ) ^ 40 := by
        have h1 : Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
        have h2 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
        have h3 := pow_le_pow_left₀ (Real.exp_pos 1).le h2 2
        linarith only [h1, h3]
      have h := Real.log_le_log (Real.exp_pos 2) (le_trans he2 hL2_ge)
      rwa [Real.log_exp, ← hL3_eq] at h
    have hL3_cube_div_L2_le : L3 ^ (3 : ℕ) / L2 ≤ (1 : ℝ) / 100000000 := by
      have h1 : L3 ≤ 4 * L2 ^ ((1 : ℝ) / 4) := by rw [hL3_eq]; exact log_le_four_rpow_quarter_m124 (by linarith only [hL2_ge])
      have h3 : L3 ^ (3 : ℕ) ≤ 64 * L2 ^ ((3 : ℝ) / 4) := by
        have h := pow_le_pow_left₀ (by linarith only [hL3_ge2]) h1 3
        rw [mul_pow, ← Real.rpow_natCast (L2 ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul (by linarith only [hL2_ge])] at h
        norm_num at h; exact h
      have hq : (6400000000 : ℝ) ≤ L2 ^ ((1 : ℝ) / 4) := by
        have h1' : (6400000000 : ℝ) ^ (4 : ℕ) ≤ L2 := by
          have : (6400000000 : ℝ) ^ (4 : ℕ) ≤ (10 : ℝ) ^ 40 := by norm_num
          linarith only [this, hL2_ge]
        have h2' := Real.rpow_le_rpow (by positivity) h1' (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
        rw [← Real.rpow_natCast (6400000000 : ℝ) 4, ← Real.rpow_mul (by positivity)] at h2'
        norm_num at h2'; exact h2'
      rw [div_le_iff₀ (by linarith only [hL2_gt1])]
      have hmul := mul_le_mul_of_nonneg_left hq (Real.rpow_pos_of_pos (by linarith only [hL2_gt1]) ((3 : ℝ) / 4)).le
      have hadd : L2 ^ ((3 : ℝ) / 4) * L2 ^ ((1 : ℝ) / 4) = L2 := by
        rw [← Real.rpow_add (by linarith only [hL2_gt1])]; norm_num
      linarith only [h3, hmul, hadd]
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    have hε_le : ε ≤ 1 / 10 := by dsimp only [ε]; linarith only [hL3_cube_div_L2_le]
    have hLscale_ge1 : 1 ≤ L_scale :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hAsm_ge1 hAmc_ge1) hAQ_ge1) (one_le_pow₀ hAD_ge1)
    have hLR_ge_L : L ≤ L_R := le_max_left L L_scale
    have hLR_ge_Lscale : L_scale ≤ L_R := le_max_right L L_scale
    have hLR_ge_exp100 : Real.exp 100 ≤ L_R := le_trans hL_ge_exp100 hLR_ge_L
    have hLR_ge1 : 1 ≤ L_R := le_trans (by linarith only [hL_ge3]) hLR_ge_L
    have hAsm_le_LR : A_sm ≤ L_R :=
      le_trans (le_mul_of_one_le_right (by linarith only [hAsm_ge1])
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hAmc_ge1 hAQ_ge1) (one_le_pow₀ hAD_ge1)) |>
        fun h => by rwa [← mul_assoc, ← mul_assoc] at h) hLR_ge_Lscale
    have hAmc_le_LR : A_mc ≤ L_R := by
      have h1 : A_mc ≤ A_sm * A_mc := le_mul_of_one_le_left (by linarith only [hAmc_ge1]) hAsm_ge1
      have h2 : A_sm * A_mc ≤ L_scale := by
        have ha := le_mul_of_one_le_right (mul_nonneg (by linarith only [hAsm_ge1]) (by linarith only [hAmc_ge1]))
          (one_le_mul_of_one_le_of_one_le hAQ_ge1 (one_le_pow₀ (n := 2) hAD_ge1))
        dsimp only [L_scale]; rwa [← mul_assoc] at ha
      exact le_trans h1 (le_trans h2 hLR_ge_Lscale)
    have hAQ_le_LR : A_Q ≤ L_R := by
      have h1 : A_Q ≤ (A_sm * A_mc) * A_Q := le_mul_of_one_le_left (by linarith only [hAQ_ge1]) (one_le_mul_of_one_le_of_one_le hAsm_ge1 hAmc_ge1)
      have h2 : (A_sm * A_mc) * A_Q ≤ L_scale :=
        le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by linarith only [hAsm_ge1]) (by linarith only [hAmc_ge1])) (by linarith only [hAQ_ge1])) (one_le_pow₀ hAD_ge1)
      exact le_trans h1 (le_trans h2 hLR_ge_Lscale)
    -- Key domination: `A_sm^2 * A_mc * A_Q * A_D^3 ≤ L_scale^2 ≤ L_R^2`!
    have hA_dom_LR2 : A_sm ^ (2 : ℕ) * A_mc * A_Q * A_D ^ (3 : ℕ) ≤ L_R ^ (2 : ℕ) := by
      have hmc : A_mc ≤ A_mc ^ (2 : ℕ) := by nlinarith only [hAmc_ge1]
      have hq : A_Q ≤ A_Q ^ (2 : ℕ) := by nlinarith only [hAQ_ge1]
      have hd : A_D ^ (3 : ℕ) ≤ A_D ^ (4 : ℕ) := pow_le_pow_right₀ hAD_ge1 (by omega)
      have h1 := mul_le_mul_of_nonneg_left hmc (sq_nonneg A_sm)
      have h2 := mul_le_mul h1 hq (by linarith only [hAQ_ge1]) (mul_nonneg (sq_nonneg A_sm) (sq_nonneg A_mc))
      have h3 := mul_le_mul h2 hd (pow_nonneg (by linarith only [hAD_ge1]) 3)
        (mul_nonneg (mul_nonneg (sq_nonneg A_sm) (sq_nonneg A_mc)) (sq_nonneg A_Q))
      have hre : A_sm ^ (2 : ℕ) * A_mc ^ (2 : ℕ) * A_Q ^ (2 : ℕ) * A_D ^ (4 : ℕ) = L_scale ^ (2 : ℕ) := by
        dsimp only [L_scale]; ring
      rw [hre] at h3
      exact le_trans h3 (pow_le_pow_left₀ (by linarith only [hLscale_ge1]) hLR_ge_Lscale 2)
    have hA_dom2_LR2 : A_sm ^ (2 : ℕ) * A_mc * A_D ^ (3 : ℕ) ≤ L_R ^ (2 : ℕ) := by
      have h1 : A_sm ^ (2 : ℕ) * A_mc ≤ A_sm ^ (2 : ℕ) * A_mc * A_Q :=
        le_mul_of_one_le_right (mul_nonneg (sq_nonneg A_sm) (by linarith only [hAmc_ge1])) hAQ_ge1
      exact le_trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith only [hAD_ge1]) 3)) hA_dom_LR2
    have hlogLR_cube : (Real.log (L_R + 2)) ^ (3 : ℕ) ≤ L_R ^ ((1 : ℝ) / 2) :=
      log_cube_le_sqrt_of_ge_exp100_m124 hLR_ge_exp100
    have hBR_sq_le : (Real.log (L_R + 2)) ^ (2 : ℕ) ≤ L_R ^ ((1 : ℝ) / 2) := by
      have hlogLR_ge1 : 1 ≤ Real.log (L_R + 2) :=
        le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by linarith only [hLR_ge1]))
      exact le_trans (by nlinarith only [hlogLR_ge1]) hlogLR_cube
    -- Micro-bounds in terms of `R_rem ^ (ε / ...)`
    have hBsm_le_rpow : smallPartBudget R_rem ≤ (R_rem : ℝ) ^ (ε / 1000000) := by
      unfold smallPartBudget
      have hmin : min ((1 : ℝ) / 16) (L3 ^ (3 : ℕ) / L2) = L3 ^ (3 : ℕ) / L2 :=
        min_eq_right (by linarith only [hL3_cube_div_L2_le])
      rw [hmin]
      have hR2 : (R_rem : ℝ) + 2 ≤ (R_rem : ℝ) ^ (2 : ℕ) := by nlinarith only [hRrem_ge2]
      have h1 := Real.rpow_le_rpow (by positivity) hR2 (by positivity : 0 ≤ L3 ^ (3 : ℕ) / L2)
      rw [← Real.rpow_natCast (R_rem : ℝ) 2, ← Real.rpow_mul hRrem_pos.le] at h1
      have hexp_le : (2 : ℝ) * (L3 ^ (3 : ℕ) / L2) ≤ ε / 1000000 := by
        dsimp only [ε]; linarith only [show 0 < L3 ^ (3 : ℕ) / L2 by positivity]
      exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) hexp_le)
    have hLsm_le_BA : L_sm ≤ (R_rem : ℝ) ^ (ε / 1000000) * A_sm :=
      le_trans (log_small_le_budget_mul_excess M_sm R_rem) (mul_le_mul_of_nonneg_right hBsm_le_rpow (by linarith only [hAsm_ge1]))
    have hMcn_le_BA : M_cn ≤ (R_rem : ℝ) ^ (ε / 1000000) * A_mc :=
      le_trans (multiCone_log_le_budget_mul_excess K N R R_rem) (mul_le_mul_of_nonneg_right hBsm_le_rpow (by linarith only [hAmc_ge1]))
    have hWmc_le_BA : W_mc ≤ (R_rem : ℝ) ^ (ε / 1000000) * A_mc := le_trans hWmc_le_Mcn hMcn_le_BA
    have hQtot_le_BA : Q_tot ≤ (R_rem : ℝ) ^ (ε / 1000000) * A_Q :=
      le_trans (anchorPrime_log_le_budget_mul_excess K Q_anc R_rem) (mul_le_mul_of_nonneg_right hBsm_le_rpow (by linarith only [hAQ_ge1]))
    have hLD_le_BA : L_D ≤ (R_rem : ℝ) ^ (ε / 1000000) * A_D :=
      le_trans (denom_log_le_budget_mul_excess D R_rem) (mul_le_mul_of_nonneg_right hBsm_le_rpow (by linarith only [hAD_ge1]))
    have hLsm_sq_le : L_sm ^ (2 : ℕ) ≤ (R_rem : ℝ) ^ (ε / 500000) * A_sm ^ (2 : ℕ) := by
      have h := pow_le_pow_left₀ (by linarith only [hLsm_ge1]) hLsm_le_BA 2
      rw [mul_pow, ← Real.rpow_natCast ((R_rem : ℝ) ^ (ε / 1000000)) 2, ← Real.rpow_mul hRrem_pos.le] at h
      have h2 : ε / 1000000 * (2 : ℝ) = ε / 500000 := by ring
      simpa [h2] using h
    have hexp6600_le : Real.exp (6600 * (L * L3 / L2)) ≤ (R_rem : ℝ) ^ (ε / 500) := by
      rw [Real.rpow_def_of_pos hRrem_pos]
      refine Real.exp_le_exp.mpr ?_
      have hL3_le_cube : L3 ≤ L3 ^ (3 : ℕ) := le_self_pow₀ (by linarith only [hL3_ge2]) (by omega)
      have hdiv : L3 / L2 ≤ L3 ^ (3 : ℕ) / L2 := div_le_div_of_nonneg_right hL3_le_cube (by linarith only [hL2_gt1])
      have hcoef : 6600 * (L3 / L2) ≤ ε / 500 := by dsimp only [ε]; linarith only [hdiv, show 0 < L3 ^ (3 : ℕ) / L2 by positivity]
      have hmul := mul_le_mul_of_nonneg_left hcoef hL_pos.le
      linarith only [hmul, show L * (6600 * (L3 / L2)) = 6600 * (L * L3 / L2) by ring]
    have hL_pow_le : L ^ (4 : ℕ) ≤ (R_rem : ℝ) ^ (ε / 1000) := by
      rw [Real.rpow_def_of_pos hRrem_pos, ← Real.log_le_iff_le_exp (pow_pos hL_pos 4), Real.log_pow]
      push_cast
      have hL2_le : L2 ≤ 4 * L ^ ((1 : ℝ) / 4) := by rw [hL2_eq]; exact log_le_four_rpow_quarter_m124 (by linarith only [hL_ge3])
      have hL2_sq : L2 ^ (2 : ℕ) ≤ 16 * L ^ ((1 : ℝ) / 2) := by
        have h := pow_le_pow_left₀ (by linarith only [hL2_gt1]) hL2_le 2
        rw [mul_pow, ← Real.rpow_natCast (L ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hL_pos.le] at h
        norm_num at h; exact h
      have h16_le : 16 ≤ L ^ ((1 : ℝ) / 2) := by
        have h256_exp : (256 : ℝ) ≤ Real.exp 100 := by
          have ha : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          calc (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
            _ ≤ (Real.exp 1) ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) ha 8
            _ = Real.exp 8 := by rw [← Real.exp_natCast_mul]; norm_num
            _ ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
        have h := Real.rpow_le_rpow (by positivity) (le_trans h256_exp hL_ge_exp100) (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
        have h16 : (256 : ℝ) ^ ((1 : ℝ) / 2) = 16 := by
          rw [show (256 : ℝ) = (16 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (16 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith only [h, h16]
      have hL2_sq_le_L : L2 ^ (2 : ℕ) ≤ L := by
        have hmul := mul_le_mul_of_nonneg_right h16_le (Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 2)).le
        have hadd : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by rw [← Real.rpow_add hL_pos]; norm_num
        linarith only [hL2_sq, hmul, hadd]
      have hL3_3_ge8 : 8 ≤ L3 ^ (3 : ℕ) := by
        have h := pow_le_pow_left₀ (by norm_num) hL3_ge2 3; norm_num at h; exact h
      have hdiv_step : 4 * L2 ≤ L * (4000 * (L3 ^ (3 : ℕ) / L2)) := by
        rw [show L * (4000 * (L3 ^ (3 : ℕ) / L2)) = (4000 * L * L3 ^ (3 : ℕ)) / L2 by ring,
            le_div_iff₀ (by linarith only [hL2_gt1])]
        have hmul : 4 * L2 * L2 ≤ 4 * L := by nlinarith only [hL2_sq_le_L]
        nlinarith only [hmul, hL3_3_ge8, hL_pos]
      rw [← hL2_eq]
      have hε_rw : ε / 1000 = 4000 * (L3 ^ (3 : ℕ) / L2) := by dsimp only [ε]; ring
      rw [hε_rw]; exact hdiv_step
    have hPhi_card : (P_hi.card : ℝ) ≤ 4 * L := by
      have hpf : R_rem.primeFactors = P_hi := by
        ext p; simp only [Nat.mem_primeFactors, ne_eq]
        constructor
        · rintro ⟨hp, hdvd, _⟩
          obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_m124 hp hdvd
          have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hPhi_sub hq))).mp hqp
          rwa [heq]
        · intro hp
          exact ⟨Nat.prime_of_mem_primeFactors (hPhi_sub hp), Finset.dvd_prod_of_mem id hp, by omega⟩
      have hrad_eq : rad R_rem = R_rem := by unfold rad; rw [hpf]; rfl
      have hcard := card_primeFactors_le_four_log_div_log2_m124 hL_ge3 (by rw [hrad_eq])
      rw [hpf] at hcard
      exact le_trans hcard (div_le_self (by positivity) hL2_gt1.le)
    have hr1_le : (R_rem : ℝ) ^ (ε / 1000000) ≤ (R_rem : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (show ε / 1000000 ≤ 1 by linarith only [hε_le])
      rwa [Real.rpow_one] at h
    have hlogQanc_bd : Real.log ((Q_anc : ℝ) + 2) ≤ L + Real.log (L_R + 2) := by
      have h1 : (Q_anc : ℝ) + 2 ≤ (R_rem : ℝ) * (L_R + 2) := by
        have h2 := le_trans (le_trans hQanc_le_Qtot hQtot_le_BA) (mul_le_mul hr1_le hAQ_le_LR (by linarith only [hAQ_ge1]) hRrem_pos.le)
        nlinarith only [h2, hRrem_ge2]
      have h := Real.log_le_log (by positivity) h1
      rwa [Real.log_mul hRrem_pos.ne' (by linarith only [hLR_ge1])] at h
    -- Step A: Prove `hH_upper : Real.log c ≤ R_rem ^ 7 * L_R ^ 4`!
    have hH_upper : Real.log (c : ℝ) ≤ (R_rem : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) := by
      by_contra hgt_H
      push Not at hgt_H
      set H : ℝ := Real.log (c : ℝ)
      have hH_ge_big : (R_rem : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) < H := hgt_H
      have hH_ge2 : 2 ≤ H := by
        have h1 : (2 : ℝ) ≤ (R_rem : ℝ) ^ (7 : ℕ) := le_trans hRrem_ge2 (le_self_pow₀ (by linarith only [hRrem_ge2]) (by omega))
        have h2 : 1 ≤ L_R ^ (4 : ℕ) := one_le_pow₀ hLR_ge1
        nlinarith only [h1, h2, hH_ge_big]
      have hH_pos : 0 < H := by linarith only [hH_ge2]
      have hdecomp := logc_multiCone_three_way_decomp (S_small := S_small) (D := D) (N := N) (e := e_anc) ha hb habc
      have hRLR_le_H : (R_rem : ℝ) * L_R + 2 ≤ H := by
        have hR6 : 2 * (R_rem : ℝ) ≤ (R_rem : ℝ) ^ (7 : ℕ) := by
          have hR5 : 1 ≤ (R_rem : ℝ) ^ (5 : ℕ) := one_le_pow₀ (by linarith only [hRrem_ge2])
          have hmul : 2 * (R_rem : ℝ) ≤ (R_rem : ℝ) ^ (2 : ℕ) := by nlinarith only [hRrem_ge2]
          have hmul2 := mul_le_mul_of_nonneg_left hR5 (sq_nonneg (R_rem : ℝ))
          linarith only [hmul, hmul2, show (R_rem : ℝ) ^ (2 : ℕ) * (R_rem : ℝ) ^ (5 : ℕ) = (R_rem : ℝ) ^ (7 : ℕ) by ring]
        have hL4 : L_R ≤ L_R ^ (4 : ℕ) := le_self_pow₀ hLR_ge1 (by omega)
        nlinarith only [hR6, hL4, hRrem_ge2, hLR_ge1, hH_ge_big]
      have hUw3_H : ∀ extra : ℝ, 0 ≤ extra → extra ≤ 2 * L + Real.log (L_R + 2) →
          (extra + L + L_D + Real.log (L_sm + 2) + Real.log (W_mc + 2) + Real.log (max 2 H + 2)) ^ (3 : ℕ) ≤
            (86 : ℝ) ^ (3 : ℕ) * (R_rem : ℝ) ^ (3 * ε / 1000000) * H ^ ((1 : ℝ) / 4) * A_D ^ (3 : ℕ) := fun extra he0 he2L => by
        have hL_le_logH : L ≤ Real.log H :=
          Real.log_le_log hRrem_pos (by nlinarith only [hRLR_le_H, hLR_ge1, hRrem_ge2])
        have hlogLR_le_logH : Real.log (L_R + 2) ≤ Real.log H :=
          Real.log_le_log (by linarith only [hLR_ge1]) (by nlinarith only [hRLR_le_H, hLR_ge1, hRrem_ge2])
        have hlogLsm : Real.log (L_sm + 2) ≤ Real.log H := by
          have ha1 := le_trans hLsm_le_BA (mul_le_mul hr1_le hAsm_le_LR (by linarith only [hAsm_ge1]) hRrem_pos.le)
          exact Real.log_le_log (by linarith only [hLsm_ge1]) (by linarith only [ha1, hRLR_le_H])
        have hlogWmc : Real.log (W_mc + 2) ≤ Real.log H := by
          have ha1 := le_trans hWmc_le_BA (mul_le_mul hr1_le hAmc_le_LR (by linarith only [hAmc_ge1]) hRrem_pos.le)
          exact Real.log_le_log (by linarith only [hWmc_ge2]) (by linarith only [ha1, hRLR_le_H])
        have hlogH2 : Real.log (max 2 H + 2) ≤ Real.log H + 1 := by
          rw [max_eq_right hH_ge2]
          have h := Real.log_le_log (by positivity) (show H + 2 ≤ 2 * H by linarith only [hH_ge2])
          rw [Real.log_mul (by norm_num) hH_pos.ne'] at h
          linarith only [h, log_two_le_one_m124]
        have hlogH_rpow : Real.log H ≤ 12 * H ^ ((1 : ℝ) / 12) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hH_pos ((1 : ℝ) / 12))
          rw [Real.log_rpow hH_pos] at h; linarith only [h]
        have hH12_ge1 : 1 ≤ H ^ ((1 : ℝ) / 12) := Real.one_le_rpow (by linarith only [hH_ge2]) (by norm_num)
        have hRe_ge1 : 1 ≤ (R_rem : ℝ) ^ (ε / 1000000) := Real.one_le_rpow (by linarith only [hRrem_ge2]) (by positivity)
        have hsum1 : extra + L + Real.log (L_sm + 2) + Real.log (W_mc + 2) + Real.log (max 2 H + 2) ≤
            85 * ((R_rem : ℝ) ^ (ε / 1000000) * H ^ ((1 : ℝ) / 12) * A_D) := by
          have h0 : extra + L + Real.log (L_sm + 2) + Real.log (W_mc + 2) + Real.log (max 2 H + 2) ≤ 85 * H ^ ((1 : ℝ) / 12) := by
            linarith only [he2L, hL_le_logH, hlogLR_le_logH, hlogLsm, hlogWmc, hlogH2, hlogH_rpow, hH12_ge1]
          have hprod_ge : H ^ ((1 : ℝ) / 12) ≤ (R_rem : ℝ) ^ (ε / 1000000) * H ^ ((1 : ℝ) / 12) * A_D :=
            le_trans (le_mul_of_one_le_left (Real.rpow_pos_of_pos hH_pos _).le hRe_ge1)
              (le_mul_of_one_le_right (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (Real.rpow_pos_of_pos hH_pos _).le) hAD_ge1)
          linarith only [h0, hprod_ge]
        have hLD_prod : L_D ≤ (R_rem : ℝ) ^ (ε / 1000000) * H ^ ((1 : ℝ) / 12) * A_D := by
          have hm : (R_rem : ℝ) ^ (ε / 1000000) * 1 ≤ (R_rem : ℝ) ^ (ε / 1000000) * H ^ ((1 : ℝ) / 12) :=
            mul_le_mul_of_nonneg_left hH12_ge1 (Real.rpow_pos_of_pos hRrem_pos (ε / 1000000)).le
          rw [mul_one] at hm
          have hm2 := mul_le_mul_of_nonneg_right hm (by linarith only [hAD_ge1] : 0 ≤ A_D)
          linarith only [hLD_le_BA, hm2]
        have htot : extra + L + L_D + Real.log (L_sm + 2) + Real.log (W_mc + 2) + Real.log (max 2 H + 2) ≤
            86 * ((R_rem : ℝ) ^ (ε / 1000000) * H ^ ((1 : ℝ) / 12) * A_D) := by
          linarith only [hsum1, hLD_prod]
        have hnn : 0 ≤ extra + L + L_D + Real.log (L_sm + 2) + Real.log (W_mc + 2) + Real.log (max 2 H + 2) := by
          have a1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
          have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
          have a3 : 0 ≤ Real.log (max 2 H + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) H])
          linarith only [he0, hL_pos, hLD_ge1, a1, a2, a3]
        have h3 := pow_le_pow_left₀ hnn htot 3
        rw [mul_pow, mul_pow, mul_pow,
            ← Real.rpow_natCast ((R_rem : ℝ) ^ (ε / 1000000)) 3, ← Real.rpow_mul hRrem_pos.le,
            ← Real.rpow_natCast (H ^ ((1 : ℝ) / 12)) 3, ← Real.rpow_mul hH_pos.le] at h3
        have he1 : ε / 1000000 * (3 : ℝ) = 3 * ε / 1000000 := by ring
        have he2 : ((1 : ℝ) / 12) * (3 : ℝ) = (1 : ℝ) / 4 := by norm_num
        rw [Nat.cast_ofNat, he1, he2] at h3
        have hre : ∀ (a b c d : ℝ), a * (b * c * d) = a * b * c * d := fun _ _ _ _ => by ring
        rwa [hre] at h3
      have hC86_le : 4 * (86 : ℝ) ^ (3 : ℕ) * L ≤ (R_rem : ℝ) := by
        have hconst_le : 8 * (86 : ℝ) ^ (3 : ℕ) ≤ (R_rem : ℝ) ^ ((1 : ℝ) / 2) := by
          have hsq : (8 * (86 : ℝ) ^ (3 : ℕ)) ^ (2 : ℕ) ≤ (R_rem : ℝ) := by
            have h1 : (8 * (86 : ℝ) ^ (3 : ℕ)) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
            have h2 : (2 : ℝ) ^ (100 : ℕ) ≤ Real.exp 100 := by
              have ha : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
              calc (2 : ℝ) ^ (100 : ℕ) ≤ (Real.exp 1) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) ha 100
                _ = Real.exp 100 := by rw [← Real.exp_natCast_mul]; norm_num
            have h4 : L ≤ (R_rem : ℝ) := by linarith only [Real.log_le_sub_one_of_pos hRrem_pos]
            linarith only [h1, h2, hL_ge_exp100, h4]
          have h := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
          rw [← Real.rpow_natCast (8 * (86 : ℝ) ^ (3 : ℕ)) 2, ← Real.rpow_mul (by positivity)] at h
          norm_num at h ⊢; exact h
        have hL_le2 : L ≤ 2 * (R_rem : ℝ) ^ ((1 : ℝ) / 2) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hRrem_pos ((1 : ℝ) / 2))
          rw [Real.log_rpow hRrem_pos] at h; linarith only [h]
        have hmul := mul_le_mul hconst_le (show L / 2 ≤ (R_rem : ℝ) ^ ((1 : ℝ) / 2) by linarith only [hL_le2])
          (by linarith only [hL_pos]) (by positivity)
        have hadd : (R_rem : ℝ) ^ ((1 : ℝ) / 2) * (R_rem : ℝ) ^ ((1 : ℝ) / 2) = (R_rem : ℝ) := by
          rw [← Real.rpow_add hRrem_pos]; norm_num
        linarith only [hmul, hadd]
      have hH14_ge1 : 1 ≤ H ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith only [hH_ge2]) (by norm_num)
      -- Part 1: `L_sm ≤ R_rem^3 * L_R^2 * H^(1/4)`
      have hpart1 : L_sm ≤ (R_rem : ℝ) ^ (3 : ℕ) * L_R ^ (2 : ℕ) * H ^ ((1 : ℝ) / 4) := by
        have h1 : L_sm ≤ (R_rem : ℝ) * L_R := le_trans hLsm_le_BA (mul_le_mul hr1_le hAsm_le_LR (by linarith only [hAsm_ge1]) hRrem_pos.le)
        have hR : (R_rem : ℝ) ≤ (R_rem : ℝ) ^ (3 : ℕ) := le_self_pow₀ (by linarith only [hRrem_ge2]) (by omega)
        have hL2' : L_R ≤ L_R ^ (2 : ℕ) := by nlinarith only [hLR_ge1]
        exact le_trans h1 (le_trans (mul_le_mul hR hL2' (by linarith only [hLR_ge1]) (pow_nonneg hRrem_pos.le 3))
          (le_mul_of_one_le_right (mul_nonneg (pow_nonneg hRrem_pos.le 3) (sq_nonneg L_R)) hH14_ge1))
      -- Part 2: `multiConePrimes` sum `≤ R_rem^3 * L_R^2 * H^(1/4)`
      have hpart2 : ∑ p ∈ multiConePrimes S_small D N e_anc (a * b * c),
            ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
          (R_rem : ℝ) ^ (3 : ℕ) * L_R ^ (2 : ℕ) * H ^ ((1 : ℝ) / 4) := by
        have hcs := c_exp_multiAnchor_cone_sum_subpoly (S_small := S_small) (D := D) (N := N) (L_anc := L_anc)
          (R_rem := R_rem) (M_sm := M_sm) (R := R) hD ha hb hcop habc hL_mem hL_ge3 le_rfl le_rfl le_rfl
        dsimp only at hcs
        have hU3 := hUw3_H (Real.log ((Q_anc : ℝ) + 2)) (log_add_two_nonneg_m124 (Nat.cast_nonneg Q_anc))
          (by linarith only [hlogQanc_bd, hL_pos])
        have h2D : (2 : ℝ) / (D : ℝ) ≤ 2 := div_le_self (by norm_num) (by exact_mod_cast hD)
        have hre_cs : ∀ (a b c d e f g : ℝ), a * b * c * d * e * f * g = a * b * (c * d) * e * f * g := fun _ _ _ _ _ _ _ => by ring
        rw [hre_cs] at hcs
        have hm1 := mul_le_mul h2D hQtot_le_BA (by linarith only [hQtot_ge1]) (by norm_num)
        have hm2 := mul_le_mul hm1 hMcn_le_BA (by linarith only [hMcn_ge4])
          (mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAQ_ge1])))
        have hm3 := mul_le_mul hm2 hexp6600_le (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAQ_ge1])))
            (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAmc_ge1])))
        have hm4 := mul_le_mul hm3 hLsm_sq_le (sq_nonneg L_sm)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAQ_ge1])))
            (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAmc_ge1]))) (Real.rpow_pos_of_pos hRrem_pos _).le)
        have hm5 := mul_le_mul hm4 hU3 (pow_nonneg (by
          have a0 : 0 ≤ Real.log ((Q_anc : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg Q_anc)
          have a1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
          have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
          have a3 : 0 ≤ Real.log (max 2 H + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) H])
          linarith only [a0, hL_pos, hLD_ge1, a1, a2, a3]) 3)
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAQ_ge1])))
            (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAmc_ge1]))) (Real.rpow_pos_of_pos hRrem_pos _).le)
            (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (sq_nonneg A_sm)))
        have hstep := le_trans hcs hm5
        have hr_pow : 2 * (86 : ℝ) ^ (3 : ℕ) * ((R_rem : ℝ) ^ (ε / 1000000) * (R_rem : ℝ) ^ (ε / 1000000) *
            (R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (3 * ε / 1000000)) ≤ (R_rem : ℝ) ^ (3 : ℕ) := by
          have ha : 2 * (86 : ℝ) ^ (3 : ℕ) ≤ (R_rem : ℝ) := by
            have : 2 * (86 : ℝ) ^ (3 : ℕ) ≤ 4 * (86 : ℝ) ^ (3 : ℕ) * L := by nlinarith only [hL_ge3]
            linarith only [this, hC86_le]
          have hb : (R_rem : ℝ) ^ (ε / 1000000) * (R_rem : ℝ) ^ (ε / 1000000) * (R_rem : ℝ) ^ (ε / 500) *
              (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (3 * ε / 1000000) ≤ (R_rem : ℝ) ^ (2 : ℕ) := by
            rw [← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos,
                ← Real.rpow_natCast (R_rem : ℝ) 2]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_le])
          have hc := mul_le_mul ha hb (by positivity) hRrem_pos.le
          linarith only [hc, show (R_rem : ℝ) * (R_rem : ℝ) ^ (2 : ℕ) = (R_rem : ℝ) ^ (3 : ℕ) by ring]
        have hfin := mul_le_mul_of_nonneg_right (mul_le_mul hr_pow hA_dom_LR2
          (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg A_sm) (by linarith only [hAmc_ge1])) (by linarith only [hAQ_ge1])) (pow_nonneg (by linarith only [hAD_ge1]) 3))
          (pow_nonneg hRrem_pos.le 3)) (Real.rpow_pos_of_pos hH_pos ((1 : ℝ) / 4)).le
        have hre2 : ∀ (r1 r2 r3 r4 c86 aQ aM aS aD h4 : ℝ),
            2 * (r1 * aQ) * (r1 * aM) * r2 * (r3 * aS) * (c86 * r4 * h4 * aD) =
            (2 * c86 * (r1 * r1 * r2 * r3 * r4)) * (aS * aM * aQ * aD) * h4 := fun _ _ _ _ _ _ _ _ _ _ => by ring
        rw [hre2] at hstep
        exact le_trans hstep hfin
      -- Part 3: `P_hi` sum `≤ R_rem^3 * L_R^2 * H^(1/4)`
      have hpart3 : ∑ p ∈ P_hi, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
          (R_rem : ℝ) ^ (3 : ℕ) * L_R ^ (2 : ℕ) * H ^ ((1 : ℝ) / 4) := by
        have hterm : ∀ p ∈ P_hi, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
            (R_rem : ℝ) * ((R_rem : ℝ) ^ (ε / 1000000) * A_mc) * (R_rem : ℝ) ^ (ε / 500) *
              ((R_rem : ℝ) ^ (ε / 500000) * A_sm ^ (2 : ℕ)) *
              ((86 : ℝ) ^ (3 : ℕ) * (R_rem : ℝ) ^ (3 * ε / 1000000) * H ^ ((1 : ℝ) / 4) * A_D ^ (3 : ℕ)) := fun p hp => by
          have hp_le : p ≤ R_rem := Nat.le_of_dvd (by omega) (Finset.dvd_prod_of_mem id hp)
          have hpad := c_exp_padic_per_prime_abc_multiCone_subpoly (S_small := S_small) (D := D) (N := N) (e := e_anc)
            (R_rem := R_rem) (M_sm := M_sm) (R := R) hD ha hb hcop habc hL_ge3 le_rfl le_rfl le_rfl (hPhi_sub hp)
          have hlogp : Real.log ((p : ℝ) + 2) ≤ 2 * L := by
            have hp2 : (p : ℝ) + 2 ≤ (R_rem : ℝ) ^ (2 : ℕ) := by
              have : (p : ℝ) ≤ (R_rem : ℝ) := by exact_mod_cast hp_le
              nlinarith only [this, hRrem_ge2]
            have h := Real.log_le_log (by positivity) hp2
            rw [Real.log_pow] at h; push_cast at h; exact h
          have hU3 := hUw3_H (Real.log ((p : ℝ) + 2)) (log_add_two_nonneg_m124 (Nat.cast_nonneg p))
            (by have := Real.log_nonneg (by linarith only [hLR_ge1] : 1 ≤ L_R + 2); linarith only [hlogp, this])
          have hm1 := mul_le_mul (by exact_mod_cast hp_le : (p : ℝ) ≤ (R_rem : ℝ)) hWmc_le_BA (by linarith only [hWmc_ge2]) hRrem_pos.le
          have hm2 := mul_le_mul hm1 hexp6600_le (Real.exp_pos _).le (mul_nonneg hRrem_pos.le (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAmc_ge1])))
          have hm3 := mul_le_mul hm2 hLsm_sq_le (sq_nonneg L_sm)
            (mul_nonneg (mul_nonneg hRrem_pos.le (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAmc_ge1]))) (Real.rpow_pos_of_pos hRrem_pos _).le)
          have hm4 := mul_le_mul hm3 hU3 (pow_nonneg (by
            have a0 : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg p)
            have a1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
            have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
            have a3 : 0 ≤ Real.log (max 2 H + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) H])
            linarith only [a0, hL_pos, hLD_ge1, a1, a2, a3]) 3)
            (mul_nonneg (mul_nonneg (mul_nonneg hRrem_pos.le (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAmc_ge1]))) (Real.rpow_pos_of_pos hRrem_pos _).le)
              (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (sq_nonneg A_sm)))
          exact le_trans hpad hm4
        have hsum_bd := calc ∑ p ∈ P_hi, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)
            ≤ ∑ _p ∈ P_hi, ((R_rem : ℝ) * ((R_rem : ℝ) ^ (ε / 1000000) * A_mc) * (R_rem : ℝ) ^ (ε / 500) *
                ((R_rem : ℝ) ^ (ε / 500000) * A_sm ^ (2 : ℕ)) *
                ((86 : ℝ) ^ (3 : ℕ) * (R_rem : ℝ) ^ (3 * ε / 1000000) * H ^ ((1 : ℝ) / 4) * A_D ^ (3 : ℕ))) := Finset.sum_le_sum hterm
          _ = (P_hi.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * L) * _ := mul_le_mul_of_nonneg_right hPhi_card (by positivity)
        have hr_pow : (4 * (86 : ℝ) ^ (3 : ℕ) * L) * (R_rem : ℝ) *
            ((R_rem : ℝ) ^ (ε / 1000000) * (R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) *
              (R_rem : ℝ) ^ (3 * ε / 1000000)) ≤ (R_rem : ℝ) ^ (3 : ℕ) := by
          have hb : (R_rem : ℝ) ^ (ε / 1000000) * (R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) *
              (R_rem : ℝ) ^ (3 * ε / 1000000) ≤ (R_rem : ℝ) := by
            rw [← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos]
            have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (show ε / 1000000 + ε / 500 + ε / 500000 + 3 * ε / 1000000 ≤ 1 by linarith only [hε_le])
            rwa [Real.rpow_one] at h
          have hc := mul_le_mul (mul_le_mul_of_nonneg_right hC86_le hRrem_pos.le) hb (by positivity) (mul_nonneg hRrem_pos.le hRrem_pos.le)
          linarith only [hc, show (R_rem : ℝ) * (R_rem : ℝ) * (R_rem : ℝ) = (R_rem : ℝ) ^ (3 : ℕ) by ring]
        have hfin := mul_le_mul_of_nonneg_right (mul_le_mul hr_pow hA_dom2_LR2
          (mul_nonneg (mul_nonneg (sq_nonneg A_sm) (by linarith only [hAmc_ge1])) (pow_nonneg (by linarith only [hAD_ge1]) 3))
          (pow_nonneg hRrem_pos.le 3)) (Real.rpow_pos_of_pos hH_pos ((1 : ℝ) / 4)).le
        have hre : ∀ (l Rr r1 r2 r3 r4 c86 aM aS aD h4 : ℝ),
            (4 * l) * (Rr * (r1 * aM) * r2 * (r3 * aS) * (c86 * r4 * h4 * aD)) =
            (4 * c86 * l) * Rr * (r1 * r2 * r3 * r4) * (aS * aM * aD) * h4 := fun _ _ _ _ _ _ _ _ _ _ _ => by ring
        rw [hre] at hsum_bd
        exact le_trans hsum_bd hfin
      -- Contradiction from `H ≤ 3 * R_rem^3 * L_R^2 * H^(1/4) ≤ R_rem^4 * L_R^2 * H^(1/4)`!
      have hH_le_rhs : H ≤ (R_rem : ℝ) ^ (4 : ℕ) * L_R ^ (2 : ℕ) * H ^ ((1 : ℝ) / 4) := by
        have hR3 : 3 ≤ (R_rem : ℝ) := by
          have ha1 := Real.add_one_le_exp ((10 : ℝ) ^ 40)
          have ha2 := Real.add_one_le_exp (Real.exp ((10 : ℝ) ^ 40))
          linarith only [ha1, ha2, hRrem_gt]
        have hm := mul_le_mul_of_nonneg_right hR3 (by positivity : 0 ≤ (R_rem : ℝ) ^ (3 : ℕ) * L_R ^ (2 : ℕ) * H ^ ((1 : ℝ) / 4))
        linarith only [hdecomp, hpart1, hpart2, hpart3, hm,
          show (R_rem : ℝ) * ((R_rem : ℝ) ^ (3 : ℕ) * L_R ^ (2 : ℕ) * H ^ ((1 : ℝ) / 4)) =
            (R_rem : ℝ) ^ (4 : ℕ) * L_R ^ (2 : ℕ) * H ^ ((1 : ℝ) / 4) by ring]
      have hH34 : H ^ ((3 : ℝ) / 4) ≤ (R_rem : ℝ) ^ (4 : ℕ) * L_R ^ (2 : ℕ) := by
        have hmul : H ^ ((3 : ℝ) / 4) * H ^ ((1 : ℝ) / 4) = H := by rw [← Real.rpow_add hH_pos]; norm_num
        conv_lhs at hH_le_rhs => rw [← hmul]
        exact le_of_mul_le_mul_right hH_le_rhs (Real.rpow_pos_of_pos hH_pos ((1 : ℝ) / 4))
      have hH3_le : H ^ (3 : ℕ) ≤ ((R_rem : ℝ) ^ (4 : ℕ) * L_R ^ (2 : ℕ)) ^ (4 : ℕ) := by
        have h := pow_le_pow_left₀ (Real.rpow_pos_of_pos hH_pos _).le hH34 4
        rw [← Real.rpow_natCast (H ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hH_pos.le] at h
        norm_num at h; exact_mod_cast h
      have hH3_gt : ((R_rem : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ)) ^ (3 : ℕ) < H ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hH_ge_big (by positivity) (by omega)
      have hR_pow_le : ((R_rem : ℝ) ^ (4 : ℕ) * L_R ^ (2 : ℕ)) ^ (4 : ℕ) ≤ ((R_rem : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ)) ^ (3 : ℕ) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        exact mul_le_mul (pow_le_pow_right₀ (by linarith only [hRrem_ge2]) (by omega))
          (pow_le_pow_right₀ hLR_ge1 (by omega)) (by positivity) (by positivity)
      linarith only [hH3_le, hH3_gt, hR_pow_le]
    -- Step B: Prove `Real.log c ≤ R_rem ^ ε * L_R ^ 3` via `subset_sheared_abc_contradiction`!
    have hlogc_le_sheared : Real.log (c : ℝ) ≤ (R_rem : ℝ) ^ ε * L_R ^ (3 : ℕ) := by
      by_contra hH_big_full
      push Not at hH_big_full
      have hUw3_bd : ∀ extra : ℝ, 0 ≤ extra → extra ≤ 2 * L + Real.log (L_R + 2) →
          (extra + L + L_D + Real.log (L_sm + 2) + Real.log (W_mc + 2) +
            Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) ≤
            (R_rem : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2) * A_D ^ (3 : ℕ) := fun extra he0 he2L => by
        have hlogLsm : Real.log (L_sm + 2) ≤ L + Real.log (L_R + 2) := by
          have h1 : L_sm + 2 ≤ (R_rem : ℝ) * (L_R + 2) := by
            have h2 := le_trans hLsm_le_BA (mul_le_mul hr1_le hAsm_le_LR (by linarith only [hAsm_ge1]) hRrem_pos.le)
            nlinarith only [h2, hRrem_ge2]
          have h := Real.log_le_log (by linarith only [hLsm_ge1]) h1
          rwa [Real.log_mul hRrem_pos.ne' (by linarith only [hLR_ge1])] at h
        have hlogWmc : Real.log (W_mc + 2) ≤ L + Real.log (L_R + 2) := by
          have h1 : W_mc + 2 ≤ (R_rem : ℝ) * (L_R + 2) := by
            have h2 := le_trans hWmc_le_BA (mul_le_mul hr1_le hAmc_le_LR (by linarith only [hAmc_ge1]) hRrem_pos.le)
            nlinarith only [h2, hRrem_ge2]
          have h := Real.log_le_log (by linarith only [hWmc_ge2]) h1
          rwa [Real.log_mul hRrem_pos.ne' (by linarith only [hLR_ge1])] at h
        have hlogH : Real.log (max 2 (Real.log (c : ℝ)) + 2) ≤ 8 * L + 4 * Real.log (L_R + 2) := by
          have hmax_le : max 2 (Real.log (c : ℝ)) ≤ (R_rem : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) :=
            max_le (by
              have h1 : (2 : ℝ) ≤ (R_rem : ℝ) ^ (7 : ℕ) := le_trans hRrem_ge2 (le_self_pow₀ (by linarith only [hRrem_ge2]) (by omega))
              have h2 : 1 ≤ L_R ^ (4 : ℕ) := one_le_pow₀ hLR_ge1
              nlinarith only [h1, h2]) hH_upper
          have harg : max 2 (Real.log (c : ℝ)) + 2 ≤ (R_rem : ℝ) ^ (8 : ℕ) * (L_R + 2) ^ (4 : ℕ) := by
            have hL4 : L_R ^ (4 : ℕ) ≤ (L_R + 2) ^ (4 : ℕ) := pow_le_pow_left₀ (by linarith only [hLR_ge1]) (by linarith only [hLR_ge1]) 4
            have hL4_ge1 : 1 ≤ (L_R + 2) ^ (4 : ℕ) := one_le_pow₀ (by linarith only [hLR_ge1])
            have hR7 : (R_rem : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) ≤ (R_rem : ℝ) ^ (7 : ℕ) * (L_R + 2) ^ (4 : ℕ) :=
              mul_le_mul_of_nonneg_left hL4 (pow_nonneg hRrem_pos.le 7)
            have h2_le : 2 ≤ (R_rem : ℝ) ^ (7 : ℕ) * (L_R + 2) ^ (4 : ℕ) := by
              have : (2 : ℝ) ≤ (R_rem : ℝ) ^ (7 : ℕ) := le_trans hRrem_ge2 (le_self_pow₀ (by linarith only [hRrem_ge2]) (by omega))
              nlinarith only [this, hL4_ge1]
            have hR8 : 2 * (R_rem : ℝ) ^ (7 : ℕ) ≤ (R_rem : ℝ) ^ (8 : ℕ) := by
              have h := mul_le_mul_of_nonneg_right hRrem_ge2 (pow_nonneg hRrem_pos.le 7)
              linarith only [h, show (R_rem : ℝ) * (R_rem : ℝ) ^ (7 : ℕ) = (R_rem : ℝ) ^ (8 : ℕ) by ring]
            nlinarith only [hmax_le, hR7, h2_le, hR8, hL4_ge1]
          have h := Real.log_le_log (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))]) harg
          rw [Real.log_mul (pow_pos hRrem_pos 8).ne' (pow_pos (by linarith only [hLR_ge1]) 4).ne', Real.log_pow, Real.log_pow] at h
          push_cast at h; exact h
        have hsum_le : extra + L + L_D + Real.log (L_sm + 2) + Real.log (W_mc + 2) +
            Real.log (max 2 (Real.log (c : ℝ)) + 2) ≤
            (13 * L + 7 * Real.log (L_R + 2) + (R_rem : ℝ) ^ (ε / 1000000)) * A_D := by
          have hlogLR_nn : 0 ≤ Real.log (L_R + 2) := Real.log_nonneg (by linarith only [hLR_ge1])
          have h1 : extra + L + Real.log (L_sm + 2) + Real.log (W_mc + 2) +
              Real.log (max 2 (Real.log (c : ℝ)) + 2) ≤ 13 * L + 7 * Real.log (L_R + 2) := by
            linarith only [he2L, hlogLsm, hlogWmc, hlogH, hL_pos, hlogLR_nn]
          have h2 : 13 * L + 7 * Real.log (L_R + 2) ≤ (13 * L + 7 * Real.log (L_R + 2)) * A_D :=
            le_mul_of_one_le_right (by linarith only [hL_pos, hlogLR_nn]) hAD_ge1
          linarith only [h1, h2, hLD_le_BA,
            show (13 * L + 7 * Real.log (L_R + 2) + (R_rem : ℝ) ^ (ε / 1000000)) * A_D =
              (13 * L + 7 * Real.log (L_R + 2)) * A_D + (R_rem : ℝ) ^ (ε / 1000000) * A_D by ring]
        have hnn : 0 ≤ extra + L + L_D + Real.log (L_sm + 2) + Real.log (W_mc + 2) +
            Real.log (max 2 (Real.log (c : ℝ)) + 2) := by
          have a1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
          have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
          have a3 : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
          linarith only [he0, hL_pos, hLD_ge1, a1, a2, a3]
        have hcube1 := pow_le_pow_left₀ hnn hsum_le 3
        rw [mul_pow] at hcube1
        have h3cub : (13 * L + 7 * Real.log (L_R + 2) + (R_rem : ℝ) ^ (ε / 1000000)) ^ (3 : ℕ) ≤
            (R_rem : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2) := by
          set X1 : ℝ := 13 * L
          set X2 : ℝ := 7 * Real.log (L_R + 2)
          set X3 : ℝ := (R_rem : ℝ) ^ (ε / 1000000)
          have hX1_nn : 0 ≤ X1 := by dsimp only [X1]; linarith only [hL_pos]
          have hX2_nn : 0 ≤ X2 := by dsimp only [X2]; have := Real.log_nonneg (by linarith only [hLR_ge1] : 1 ≤ L_R + 2); linarith only [this]
          have hX3_nn : 0 ≤ X3 := Real.rpow_pos_of_pos hRrem_pos _ |>.le
          have htri : (X1 + X2 + X3) ^ (3 : ℕ) ≤ 16 * (X1 ^ (3 : ℕ) + X2 ^ (3 : ℕ) + X3 ^ (3 : ℕ)) := by
            have h1 : (X1 + X2 + X3) ^ (3 : ℕ) ≤ 4 * ((X1 + X2) ^ (3 : ℕ) + X3 ^ (3 : ℕ)) := by
              nlinarith [sq_nonneg ((X1 + X2) - X3), hX1_nn, hX2_nn, hX3_nn]
            have h2 : (X1 + X2) ^ (3 : ℕ) ≤ 4 * (X1 ^ (3 : ℕ) + X2 ^ (3 : ℕ)) := by
              nlinarith [sq_nonneg (X1 - X2), hX1_nn, hX2_nn]
            linarith only [h1, h2, pow_nonneg hX3_nn 3]
          have hLR12_ge1 : 1 ≤ L_R ^ ((1 : ℝ) / 2) := Real.one_le_rpow hLR_ge1 (by norm_num)
          have hRe_ge1 : 1 ≤ (R_rem : ℝ) ^ (ε / 1000) := Real.one_le_rpow (by linarith only [hRrem_ge2]) (by positivity)
          have hL3_le : L ^ (3 : ℕ) ≤ (R_rem : ℝ) ^ (ε / 1000) :=
            le_trans (pow_le_pow_right₀ (by linarith only [hL_ge3]) (by omega : 3 ≤ 4)) hL_pow_le
          have hX1_cub : X1 ^ (3 : ℕ) ≤ 2197 * ((R_rem : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2)) := by
            have h1 : L ^ (3 : ℕ) ≤ (R_rem : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2) :=
              le_trans hL3_le (le_mul_of_one_le_right (Real.rpow_pos_of_pos hRrem_pos _).le hLR12_ge1)
            dsimp only [X1]; rw [mul_pow]; norm_num; linarith only [h1]
          have hX2_cub : X2 ^ (3 : ℕ) ≤ 343 * ((R_rem : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2)) := by
            have h1 : (Real.log (L_R + 2)) ^ (3 : ℕ) ≤ (R_rem : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2) := by
              nlinarith only [hlogLR_cube, hRe_ge1, Real.rpow_pos_of_pos (by linarith only [hLR_ge1] : 0 < L_R) ((1 : ℝ) / 2)]
            dsimp only [X2]; rw [mul_pow]; norm_num; linarith only [h1]
          have hX3_cub : X3 ^ (3 : ℕ) ≤ (R_rem : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2) := by
            have h1 : X3 ^ (3 : ℕ) ≤ (R_rem : ℝ) ^ (ε / 1000) := by
              dsimp only [X3]
              rw [← Real.rpow_natCast ((R_rem : ℝ) ^ (ε / 1000000)) 3, ← Real.rpow_mul hRrem_pos.le]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_pos])
            exact le_trans h1 (le_mul_of_one_le_right (Real.rpow_pos_of_pos hRrem_pos _).le hLR12_ge1)
          have hconst_le : (16 : ℝ) * 2541 ≤ (R_rem : ℝ) ^ (ε / 1000) := by
            have h15 : (15 : ℝ) ≤ L := le_trans (by
              have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
              have h2 : (16 : ℝ) ≤ Real.exp 100 := by
                calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
                  _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 4
                  _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
                  _ ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
              linarith only [h2]) hL_ge_exp100
            have h4 := pow_le_pow_left₀ (by norm_num) h15 4
            norm_num at h4
            exact le_trans (by linarith only [h4] : (16 : ℝ) * 2541 ≤ L ^ (4 : ℕ)) hL_pow_le
          have hm := mul_le_mul_of_nonneg_right hconst_le
            (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos (ε / 1000)).le (Real.rpow_pos_of_pos (by linarith only [hLR_ge1] : 0 < L_R) ((1 : ℝ) / 2)).le)
          have hadd : (R_rem : ℝ) ^ (ε / 1000) * ((R_rem : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2)) ≤
              (R_rem : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2) := by
            rw [← mul_assoc, ← Real.rpow_add hRrem_pos]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_pos]))
              (Real.rpow_pos_of_pos (by linarith only [hLR_ge1] : 0 < L_R) ((1 : ℝ) / 2)).le
          have h16_assoc : (16 : ℝ) * (2541 * ((R_rem : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2))) =
              (16 * 2541) * ((R_rem : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2)) := by ring
          linarith only [htri, hX1_cub, hX2_cub, hX3_cub, hm, hadd, h16_assoc]
        exact le_trans hcube1 (mul_le_mul_of_nonneg_right h3cub (pow_nonneg (by linarith only [hAD_ge1]) 3))
      -- Verify `hgap_a'` and `hgap_b'`
      have hgap_helper : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → u.Coprime v → u + v = c →
          multiConeRemRad S_small D N e_anc (u * c) ≤ R_rem → coneSmallPart S_small (u * c) ≤ M_sm →
          rad (u * c) ≤ R →
          Real.log (c : ℝ) - Real.log (v : ℝ) ≤ (R_rem : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) :=
        fun u v hu hv hcop_uv huv hrem_uc hsm_uc hrad_uc => by
          have hg := c_exp_arch_gap_multiCone_subpoly (S_small := S_small) (D := D) (N := N) (e := e_anc)
            (R_rem := R_rem) (M_sm := M_sm) (R := R) hD hu hv hcop_uv huv hL_ge3 hrem_uc hsm_uc hrad_uc
          have hU3 := hUw3_bd 0 le_rfl (by have := Real.log_nonneg (by linarith only [hLR_ge1] : 1 ≤ L_R + 2); linarith only [hL_pos, this])
          rw [zero_add] at hU3
          have hm1 := mul_le_mul hWmc_le_BA hexp6600_le (Real.exp_pos _).le (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAmc_ge1]))
          have hm2 := mul_le_mul hm1 hLsm_sq_le (sq_nonneg L_sm)
            (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAmc_ge1])) (Real.rpow_pos_of_pos hRrem_pos _).le)
          have hm3 := mul_le_mul hm2 hU3 (pow_nonneg (by
            have a1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
            have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
            have a3 : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
            linarith only [hL_pos, hLD_ge1, a1, a2, a3]) 3)
            (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAmc_ge1])) (Real.rpow_pos_of_pos hRrem_pos _).le)
              (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (sq_nonneg A_sm)))
          have hrpow_R : (R_rem : ℝ) ^ (ε / 1000000) * (R_rem : ℝ) ^ (ε / 500) *
              (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 200) ≤ (R_rem : ℝ) ^ (ε / 16) := by
            rw [← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_pos])
          have hrpow_LR : L_R ^ (2 : ℕ) * L_R ^ ((1 : ℝ) / 2) = L_R ^ ((5 : ℝ) / 2) := by
            rw [← Real.rpow_natCast L_R 2, ← Real.rpow_add (by linarith only [hLR_ge1] : 0 < L_R)]; norm_num
          have hfin := mul_le_mul_of_nonneg_right (mul_le_mul hrpow_R hA_dom2_LR2
            (mul_nonneg (mul_nonneg (sq_nonneg A_sm) (by linarith only [hAmc_ge1])) (pow_nonneg (by linarith only [hAD_ge1]) 3))
            (Real.rpow_pos_of_pos hRrem_pos _).le) (Real.rpow_pos_of_pos (by linarith only [hLR_ge1] : 0 < L_R) ((1 : ℝ) / 2)).le
          conv_rhs at hfin => rw [mul_assoc, hrpow_LR]
          have hre : ∀ (r1 r2 r3 r4 aM aS aD l2 : ℝ),
              (r1 * aM) * r2 * (r3 * aS) * (r4 * l2 * aD) = (r1 * r2 * r3 * r4) * (aS * aM * aD) * l2 :=
            fun _ _ _ _ _ _ _ _ => by ring
          rw [hre] at hm3
          exact le_trans hg (le_trans hm3 hfin)
      have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
      have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
      have hrad_sub : ∀ u v : ℕ, u.Coprime v → rad u ≤ rad (u * v) := fun u v huv => by
        unfold rad
        have hpos : 0 < ∏ q ∈ (u * v).primeFactors, q := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
        exact Nat.le_of_dvd hpos (Finset.prod_dvd_prod_of_subset _ _ id (by rw [huv.primeFactors_mul]; exact Finset.subset_union_left))
      have hgap_a' : Real.log (c : ℝ) - Real.log (a : ℝ) ≤ (R_rem : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) :=
        hgap_helper b a hb ha hcop.symm (by omega)
          (by dsimp only [R_rem]; rw [show a * b * c = (b * c) * a by ring]
              exact multiConeRemRad_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) ha (hcop.symm.mul_left hcop_ac.symm))
          (by dsimp only [M_sm]; rw [show a * b * c = (b * c) * a by ring]
              exact coneSmallPart_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) ha (hcop.symm.mul_left hcop_ac.symm))
          (by dsimp only [R]; rw [show a * b * c = (b * c) * a by ring]
              exact hrad_sub (b * c) a (hcop.symm.mul_left hcop_ac.symm))
      have hgap_b' : Real.log (c : ℝ) - Real.log (b : ℝ) ≤ (R_rem : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) :=
        hgap_helper a b ha hb hcop habc
          (by dsimp only [R_rem]; rw [show a * b * c = (a * c) * b by ring]
              exact multiConeRemRad_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) hb (hcop.mul_left hcop_bc.symm))
          (by dsimp only [M_sm]; rw [show a * b * c = (a * c) * b by ring]
              exact coneSmallPart_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) hb (hcop.mul_left hcop_bc.symm))
          (by dsimp only [R]; rw [show a * b * c = (a * c) * b by ring]
              exact hrad_sub (a * c) b (hcop.mul_left hcop_bc.symm))
      -- Verify `hsmooth` via 3-way split: `S_small` (≤ 1/4) + `multiConePrimes` (≤ 1/4) + `P_hi ∩ {≤ R_rem^(ε/8)}` (≤ 1/2)!
      have hsmooth : ∑ q ∈ (a * b * c).primeFactors.filter (fun q : ℕ => q ∉ P_hi ∨ (q : ℝ) ≤ (R_rem : ℝ) ^ (ε / 8)),
          ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤ (R_rem : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) := by
        set S_filt := (a * b * c).primeFactors.filter (fun q : ℕ => q ∉ P_hi ∨ (q : ℝ) ≤ (R_rem : ℝ) ^ (ε / 8))
        set S_sm := (a * b * c).primeFactors.filter (· ∈ S_small)
        set S_cn := multiConePrimes S_small D N e_anc (a * b * c)
        set S_in := P_hi.filter (fun q : ℕ => (q : ℝ) ≤ (R_rem : ℝ) ^ (ε / 8))
        have hd1 : Disjoint S_sm S_cn := Finset.disjoint_left.mpr fun p h1 h2 =>
          (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
        have hd2 : Disjoint (S_sm ∪ S_cn) S_in := Finset.disjoint_left.mpr fun p h1 h2 => by
          have hp2 := Finset.mem_filter.mp (Finset.mem_filter.mp h2).1
          rcases Finset.mem_union.mp h1 with ha1 | hb1
          · exact hp2.2.1 (Finset.mem_filter.mp ha1).2
          · exact hp2.2.2 (Finset.mem_filter.mp hb1).2.2
        have hsub_u : S_filt ⊆ (S_sm ∪ S_cn) ∪ S_in := fun q hq => by
          have hq' := Finset.mem_filter.mp hq
          by_cases hmem : q ∈ P_hi
          · rcases hq'.2 with hn | hle
            · exact absurd hmem hn
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, hle⟩)
          · refine Finset.mem_union_left _ ?_
            by_cases hsm : q ∈ S_small
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq'.1, hsm⟩)
            · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq'.1, hsm, ?_⟩)
              by_contra hncone
              exact hmem (Finset.mem_filter.mpr ⟨hq'.1, hsm, hncone⟩)
        have hsum_le_u : ∑ q ∈ S_filt, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤
            (∑ q ∈ S_sm, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ)) +
            (∑ q ∈ S_cn, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ)) +
            (∑ q ∈ S_in, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ)) := by
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ))
            hsub_u fun q hq _ => mul_nonneg (Nat.cast_nonneg _)
              (Real.log_nonneg (by
                have hqpf : q ∈ (a * b * c).primeFactors := by
                  rcases Finset.mem_union.mp hq with h12 | h3
                  · rcases Finset.mem_union.mp h12 with h1 | h2
                    · exact (Finset.mem_filter.mp h1).1
                    · exact (Finset.mem_filter.mp h2).1
                  · exact hPhi_sub (Finset.mem_filter.mp h3).1
                exact_mod_cast (Nat.prime_of_mem_primeFactors hqpf).one_le))
          rw [Finset.sum_union hd2, Finset.sum_union hd1] at h1
          exact h1
        have hrpow_LR : L_R ^ (2 : ℕ) * L_R ^ ((1 : ℝ) / 2) = L_R ^ ((5 : ℝ) / 2) := by
          rw [← Real.rpow_natCast L_R 2, ← Real.rpow_add (by linarith only [hLR_ge1] : 0 < L_R)]; norm_num
        have h16_le : (16 : ℝ) ≤ (R_rem : ℝ) ^ (ε / 1000) := by
          have h1 : (16 : ℝ) ≤ L ^ (4 : ℕ) := by
            have h3 := pow_le_pow_left₀ (by norm_num) hL_ge3 4; norm_num at h3; linarith only [h3]
          exact le_trans h1 hL_pow_le
        -- Piece 1 (`S_sm`): `≤ (1/4) * R_rem^(ε/4) * L_R^(5/2)`
        have hP1 : ∑ q ∈ S_sm, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤
            (1 : ℝ) / 4 * (R_rem : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) := by
          rw [← log_coneSmallPart_eq_sum]
          have hlogM : Real.log (M_sm : ℝ) ≤ L_sm :=
            Real.log_le_log (by exact_mod_cast hMsm_pos) (by exact_mod_cast (by omega : M_sm ≤ M_sm + 2))
          have hLR52 : A_sm ≤ L_R ^ ((5 : ℝ) / 2) := by
            have h1 : L_R ≤ L_R ^ ((5 : ℝ) / 2) := by
              have h := Real.rpow_le_rpow_of_exponent_le hLR_ge1 (by norm_num : (1 : ℝ) ≤ (5 : ℝ) / 2)
              rwa [Real.rpow_one] at h
            exact le_trans hAsm_le_LR h1
          have hr1 : (R_rem : ℝ) ^ (ε / 1000000) ≤ (1 : ℝ) / 4 * (R_rem : ℝ) ^ (ε / 4) := by
            have h1 : (4 : ℝ) * (R_rem : ℝ) ^ (ε / 1000000) ≤ (R_rem : ℝ) ^ (ε / 1000) * (R_rem : ℝ) ^ (ε / 1000000) :=
              mul_le_mul_of_nonneg_right (by linarith only [h16_le]) (Real.rpow_pos_of_pos hRrem_pos _).le
            rw [← Real.rpow_add hRrem_pos] at h1
            have h2 := Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (show ε / 1000 + ε / 1000000 ≤ ε / 4 by linarith only [hε_pos])
            linarith only [h1, h2]
          exact le_trans hlogM (le_trans hLsm_le_BA (mul_le_mul hr1 hLR52 (by linarith only [hAsm_ge1]) (by positivity)))
        -- Piece 2 (`S_cn`): `≤ (1/4) * R_rem^(ε/4) * L_R^(5/2)`
        have hP2 : ∑ q ∈ S_cn, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤
            (1 : ℝ) / 4 * (R_rem : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) := by
          have hcs := c_exp_multiAnchor_cone_sum_subpoly (S_small := S_small) (D := D) (N := N) (L_anc := L_anc)
            (R_rem := R_rem) (M_sm := M_sm) (R := R) hD ha hb hcop habc hL_mem hL_ge3 le_rfl le_rfl le_rfl
          dsimp only at hcs
          have hre_cs : ∀ (a b c d e f g : ℝ), a * b * c * d * e * f * g = a * b * (c * d) * e * f * g := fun _ _ _ _ _ _ _ => by ring
          rw [hre_cs] at hcs
          have hU3 := hUw3_bd (Real.log ((Q_anc : ℝ) + 2)) (log_add_two_nonneg_m124 (Nat.cast_nonneg Q_anc))
            (by linarith only [hlogQanc_bd, hL_pos])
          have h2D : (2 : ℝ) / (D : ℝ) ≤ 2 := div_le_self (by norm_num) (by exact_mod_cast hD)
          have hm1 := mul_le_mul h2D hQtot_le_BA (by linarith only [hQtot_ge1]) (by norm_num)
          have hm2 := mul_le_mul hm1 hMcn_le_BA (by linarith only [hMcn_ge4])
            (mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAQ_ge1])))
          have hm3 := mul_le_mul hm2 hexp6600_le (Real.exp_pos _).le
            (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAQ_ge1])))
              (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAmc_ge1])))
          have hm4 := mul_le_mul hm3 hLsm_sq_le (sq_nonneg L_sm)
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAQ_ge1])))
              (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAmc_ge1]))) (Real.rpow_pos_of_pos hRrem_pos _).le)
          have hm5 := mul_le_mul hm4 hU3 (pow_nonneg (by
            have a0 : 0 ≤ Real.log ((Q_anc : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg Q_anc)
            have a1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
            have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
            have a3 : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
            linarith only [a0, hL_pos, hLD_ge1, a1, a2, a3]) 3)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAQ_ge1])))
              (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAmc_ge1]))) (Real.rpow_pos_of_pos hRrem_pos _).le)
              (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (sq_nonneg A_sm)))
          have hr_tot : 8 * (R_rem : ℝ) ^ (ε / 1000000) * (R_rem : ℝ) ^ (ε / 1000000) * (R_rem : ℝ) ^ (ε / 500) *
              (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 200) ≤ (R_rem : ℝ) ^ (ε / 4) := by
            have h1 := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ (R_rem : ℝ) ^ (ε / 1000) by linarith only [h16_le])
              (by positivity : 0 ≤ (R_rem : ℝ) ^ (ε / 1000000) * (R_rem : ℝ) ^ (ε / 1000000) * (R_rem : ℝ) ^ (ε / 500) *
                (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 200))
            have hrpow : (R_rem : ℝ) ^ (ε / 1000) * ((R_rem : ℝ) ^ (ε / 1000000) * (R_rem : ℝ) ^ (ε / 1000000) *
                (R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 200)) ≤ (R_rem : ℝ) ^ (ε / 4) := by
              rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
                  ← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos,
                  ← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_pos])
            have hre : ∀ (a b c d e : ℝ), 8 * a * b * c * d * e = 8 * (a * b * c * d * e) := fun _ _ _ _ _ => by ring
            rw [hre]; exact le_trans h1 hrpow
          have hfin := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul hr_tot hA_dom_LR2
            (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg A_sm) (by linarith only [hAmc_ge1])) (by linarith only [hAQ_ge1])) (pow_nonneg (by linarith only [hAD_ge1]) 3))
            (Real.rpow_pos_of_pos hRrem_pos _).le) (Real.rpow_pos_of_pos (by linarith only [hLR_ge1] : 0 < L_R) ((1 : ℝ) / 2)).le)
            (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
          have hre_rhs : ∀ (x y z : ℝ), (1 : ℝ) / 4 * (x * y * z) = (1 : ℝ) / 4 * x * (y * z) := fun _ _ _ => by ring
          rw [hre_rhs ((R_rem : ℝ) ^ (ε / 4)), hrpow_LR] at hfin
          have hre2 : ∀ (r1 r2 r3 r4 aQ aM aS aD l2 : ℝ),
              2 * (r1 * aQ) * (r1 * aM) * r2 * (r3 * aS) * (r4 * l2 * aD) =
              (1 : ℝ) / 4 * ((8 * r1 * r1 * r2 * r3 * r4) * (aS * aM * aQ * aD) * l2) := fun _ _ _ _ _ _ _ _ _ => by ring
          rw [hre2] at hm5
          exact le_trans hcs (le_trans hm5 hfin)
        -- Piece 3 (`S_in`): `≤ (1/2) * R_rem^(ε/4) * L_R^(5/2)`
        have hP3 : ∑ q ∈ S_in, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤
            (1 : ℝ) / 2 * (R_rem : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) := by
          have hcard_in : (S_in.card : ℝ) ≤ 4 * L :=
            le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hPhi_card
          have hterm : ∀ q ∈ S_in, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤
              (R_rem : ℝ) ^ (ε / 8) * ((R_rem : ℝ) ^ (ε / 1000000) * A_mc) * (R_rem : ℝ) ^ (ε / 500) *
                ((R_rem : ℝ) ^ (ε / 500000) * A_sm ^ (2 : ℕ)) *
                ((R_rem : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2) * A_D ^ (3 : ℕ)) := fun q hq => by
            have hq' := Finset.mem_filter.mp hq
            have hpad := c_exp_padic_per_prime_abc_multiCone_subpoly (S_small := S_small) (D := D) (N := N) (e := e_anc)
              (R_rem := R_rem) (M_sm := M_sm) (R := R) hD ha hb hcop habc hL_ge3 le_rfl le_rfl le_rfl (hPhi_sub hq'.1)
            have hq_le_R : (q : ℝ) ≤ (R_rem : ℝ) := by
              have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (show ε / 8 ≤ 1 by linarith only [hε_le])
              rw [Real.rpow_one] at h1; exact le_trans hq'.2 h1
            have hlogq : Real.log ((q : ℝ) + 2) ≤ 2 * L := by
              have hq2 : (q : ℝ) + 2 ≤ (R_rem : ℝ) ^ (2 : ℕ) := by nlinarith only [hq_le_R, hRrem_ge2]
              have h := Real.log_le_log (by positivity) hq2
              rw [Real.log_pow] at h; push_cast at h; exact h
            have hU3 := hUw3_bd (Real.log ((q : ℝ) + 2)) (log_add_two_nonneg_m124 (Nat.cast_nonneg q))
              (by have := Real.log_nonneg (by linarith only [hLR_ge1] : 1 ≤ L_R + 2); linarith only [hlogq, this])
            have hm1 := mul_le_mul hq'.2 hWmc_le_BA (by linarith only [hWmc_ge2]) (Real.rpow_pos_of_pos hRrem_pos _).le
            have hm2 := mul_le_mul hm1 hexp6600_le (Real.exp_pos _).le
              (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAmc_ge1])))
            have hm3 := mul_le_mul hm2 hLsm_sq_le (sq_nonneg L_sm)
              (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAmc_ge1]))) (Real.rpow_pos_of_pos hRrem_pos _).le)
            have hm4 := mul_le_mul hm3 hU3 (pow_nonneg (by
              have a0 : 0 ≤ Real.log ((q : ℝ) + 2) := log_add_two_nonneg_m124 (Nat.cast_nonneg q)
              have a1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
              have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
              have a3 : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
              linarith only [a0, hL_pos, hLD_ge1, a1, a2, a3]) 3)
              (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (by linarith only [hAmc_ge1]))) (Real.rpow_pos_of_pos hRrem_pos _).le)
                (mul_nonneg (Real.rpow_pos_of_pos hRrem_pos _).le (sq_nonneg A_sm)))
            exact le_trans hpad hm4
          have hsum_bd := calc ∑ q ∈ S_in, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ)
              ≤ ∑ _q ∈ S_in, ((R_rem : ℝ) ^ (ε / 8) * ((R_rem : ℝ) ^ (ε / 1000000) * A_mc) *
                  (R_rem : ℝ) ^ (ε / 500) * ((R_rem : ℝ) ^ (ε / 500000) * A_sm ^ (2 : ℕ)) *
                  ((R_rem : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2) * A_D ^ (3 : ℕ))) := Finset.sum_le_sum hterm
            _ = (S_in.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (4 * L) * _ := mul_le_mul_of_nonneg_right hcard_in (by positivity)
          have h8L_le : 8 * L ≤ (R_rem : ℝ) ^ (ε / 1000) := by
            have hL3_ge27 : 27 ≤ L ^ (3 : ℕ) := by
              have h := pow_le_pow_left₀ (by norm_num) hL_ge3 3; norm_num at h; exact h
            exact le_trans (by nlinarith only [hL3_ge27, hL_pos] : 8 * L ≤ L ^ (4 : ℕ)) hL_pow_le
          have hr_tot : (8 * L) * (R_rem : ℝ) ^ (ε / 8) * (R_rem : ℝ) ^ (ε / 1000000) *
              (R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 200) ≤
              (R_rem : ℝ) ^ (ε / 4) := by
            have h1 := mul_le_mul_of_nonneg_right h8L_le (by positivity : 0 ≤ (R_rem : ℝ) ^ (ε / 8) *
              (R_rem : ℝ) ^ (ε / 1000000) * (R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 200))
            have hrpow : (R_rem : ℝ) ^ (ε / 1000) * ((R_rem : ℝ) ^ (ε / 8) * (R_rem : ℝ) ^ (ε / 1000000) *
                (R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 200)) ≤
                (R_rem : ℝ) ^ (ε / 4) := by
              rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
                  ← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos,
                  ← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_pos])
            have hre : ∀ (l a b c d e : ℝ), l * a * b * c * d * e = l * (a * b * c * d * e) := fun _ _ _ _ _ _ => by ring
            rw [hre]; exact le_trans h1 hrpow
          have hfin := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul hr_tot hA_dom2_LR2
            (mul_nonneg (mul_nonneg (sq_nonneg A_sm) (by linarith only [hAmc_ge1])) (pow_nonneg (by linarith only [hAD_ge1]) 3))
            (Real.rpow_pos_of_pos hRrem_pos _).le) (Real.rpow_pos_of_pos (by linarith only [hLR_ge1] : 0 < L_R) ((1 : ℝ) / 2)).le)
            (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
          have hre_rhs : ∀ (x y z : ℝ), (1 : ℝ) / 2 * (x * y * z) = (1 : ℝ) / 2 * x * (y * z) := fun _ _ _ => by ring
          rw [hre_rhs ((R_rem : ℝ) ^ (ε / 4)), hrpow_LR] at hfin
          have hre2 : ∀ (l r0 r1 r2 r3 r4 aM aS aD l2 : ℝ),
              (4 * l) * (r0 * (r1 * aM) * r2 * (r3 * aS) * (r4 * l2 * aD)) =
              (1 : ℝ) / 2 * (((8 * l) * r0 * r1 * r2 * r3 * r4) * (aS * aM * aD) * l2) := fun _ _ _ _ _ _ _ _ _ _ => by ring
          rw [hre2] at hsum_bd
          exact le_trans hsum_bd hfin
        linarith only [hsum_le_u, hP1, hP2, hP3]
      exact subset_sheared_abc_contradiction ha hb hcop habc hPhi_sub hR_eq hRrem_gt rfl
        hLR_ge1 hLR_ge_L hBR_sq_le hH_big_full hH_upper hgap_a' hgap_b' hsmooth
    -- Step C: Convert `R_rem^ε * L_R^3 ≤ exp(C_glob * f(R_rem)) * A_sm^3 * A_mc^3 * A_Q^3 * A_D^6`!
    have hLR3_le : L_R ^ (3 : ℕ) ≤ L ^ (3 : ℕ) * (A_sm ^ (3 : ℕ) * A_mc ^ (3 : ℕ) * A_Q ^ (3 : ℕ) * A_D ^ (6 : ℕ)) := by
      have h1 : L_R ≤ L * L_scale := max_le (by nlinarith only [hL_pos, hLscale_ge1]) (by nlinarith only [hL_ge3, hLscale_ge1])
      have h2 := pow_le_pow_left₀ (by linarith only [hLR_ge1]) h1 3
      rw [mul_pow] at h2
      dsimp only [L_scale] at h2
      have hre : (A_sm * A_mc * A_Q * A_D ^ (2 : ℕ)) ^ (3 : ℕ) = A_sm ^ (3 : ℕ) * A_mc ^ (3 : ℕ) * A_Q ^ (3 : ℕ) * A_D ^ (6 : ℕ) := by ring
      rwa [hre] at h2
    have hL3_le_R : L ^ (3 : ℕ) ≤ (R_rem : ℝ) ^ (ε / 1000) :=
      le_trans (pow_le_pow_right₀ (by linarith only [hL_ge3]) (by omega : 3 ≤ 4)) hL_pow_le
    have hA_nn : 0 ≤ A_sm ^ (3 : ℕ) * A_mc ^ (3 : ℕ) * A_Q ^ (3 : ℕ) * A_D ^ (6 : ℕ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hAsm_ge1]) 3) (pow_nonneg (by linarith only [hAmc_ge1]) 3))
        (pow_nonneg (by linarith only [hAQ_ge1]) 3)) (pow_nonneg (by linarith only [hAD_ge1]) 6)
    have hstep1 : Real.log (c : ℝ) ≤ (R_rem : ℝ) ^ (2 * ε) * (A_sm ^ (3 : ℕ) * A_mc ^ (3 : ℕ) * A_Q ^ (3 : ℕ) * A_D ^ (6 : ℕ)) := by
      have h1 := mul_le_mul_of_nonneg_left hLR3_le (Real.rpow_pos_of_pos hRrem_pos ε).le
      have h2 := mul_le_mul_of_nonneg_left hL3_le_R (Real.rpow_pos_of_pos hRrem_pos ε).le
      rw [← Real.rpow_add hRrem_pos] at h2
      have h3 : (R_rem : ℝ) ^ (ε + ε / 1000) ≤ (R_rem : ℝ) ^ (2 * ε) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_pos])
      have h4 := mul_le_mul_of_nonneg_right (le_trans h2 h3) hA_nn
      rw [← mul_assoc] at h1
      exact le_trans hlogc_le_sheared (le_trans h1 h4)
    have hL2_shift : log2R ((R_rem : ℝ) + 2) ≤ (5 : ℝ) / 4 * L2 := by
      have hR2 : (R_rem : ℝ) + 2 ≤ (R_rem : ℝ) ^ (2 : ℕ) := by nlinarith only [hRrem_ge2]
      have hlog_le : Real.log ((R_rem : ℝ) + 2) ≤ 2 * L := by
        have h := Real.log_le_log (by positivity) hR2; rw [Real.log_pow] at h; push_cast at h; exact h
      have hlog_ge3 : 3 ≤ Real.log ((R_rem : ℝ) + 2) :=
        le_trans hL_ge3 (Real.log_le_log hRrem_pos (by linarith))
      unfold log2R; rw [max_eq_right hlog_ge3]
      have h1 := Real.log_le_log (by linarith only [hlog_ge3]) hlog_le
      rw [Real.log_mul (by norm_num) hL_pos.ne', ← hL2_eq] at h1
      linarith only [h1, log_two_le_one_m124, hL2_ge]
    have hL3_mono : L3 ≤ log3R ((R_rem : ℝ) + 2) := log3R_mono_m124 hRrem_pos (by linarith)
    have hL_mono : L ≤ Real.log ((R_rem : ℝ) + 2) := Real.log_le_log hRrem_pos (by linarith)
    have hC_ge : (10000000 : ℝ) ≤ C_glob := le_max_left _ _
    have hexp_cmp : 2 * ε * L ≤ C_glob * Real.log ((R_rem : ℝ) + 2) *
        ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by
      have hL3_cube : L3 ^ (3 : ℕ) ≤ (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by linarith only [hL3_ge2]) hL3_mono 3
      have hdiv : (4 : ℝ) / 5 * (L3 ^ (3 : ℕ) / L2) ≤
          (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2) := by
        have h1 : L3 ^ (3 : ℕ) / ((5 : ℝ) / 4 * L2) ≤
            (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2) :=
          div_le_div₀ (pow_nonneg (by linarith only [log3R_gt_one_m124 ((R_rem : ℝ) + 2)]) 3) hL3_cube
            (lt_trans zero_lt_one (log2R_gt_one_m124 _)) hL2_shift
        have h2 : (4 : ℝ) / 5 * (L3 ^ (3 : ℕ) / L2) = L3 ^ (3 : ℕ) / ((5 : ℝ) / 4 * L2) := by ring
        linarith only [h1, h2]
      have hmul1 : (10000000 : ℝ) * L * ((4 : ℝ) / 5 * (L3 ^ (3 : ℕ) / L2)) ≤
          C_glob * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by
        have ha1 := mul_le_mul hC_ge hL_mono hL_pos.le hCglob_pos.le
        have hdiv_nn : 0 ≤ (4 : ℝ) / 5 * (L3 ^ (3 : ℕ) / L2) := by positivity
        have ha1_nn : 0 ≤ C_glob * Real.log ((R_rem : ℝ) + 2) := mul_nonneg hCglob_pos.le (log_add_two_nonneg_m124 (Nat.cast_nonneg R_rem))
        exact mul_le_mul ha1 hdiv hdiv_nn ha1_nn
      have heq_lhs : 2 * ε * L = (10000000 : ℝ) * L * ((4 : ℝ) / 5 * (L3 ^ (3 : ℕ) / L2)) := by
        dsimp only [ε]; ring
      linarith only [hmul1, heq_lhs]
    have hrpow_le : (R_rem : ℝ) ^ (2 * ε) ≤
        Real.exp (C_glob * Real.log ((R_rem : ℝ) + 2) *
          ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) := by
      rw [Real.rpow_def_of_pos hRrem_pos]
      refine Real.exp_le_exp.mpr ?_
      linarith only [hexp_cmp, show L * (2 * ε) = 2 * ε * L by ring]
    have hfin := le_trans hstep1 (mul_le_mul_of_nonneg_right hrpow_le hA_nn)
    have hre : ∀ (E a b c d : ℝ), E * (a * b * c * d) = E * a * b * c * d := fun _ _ _ _ _ => by ring
    rwa [hre] at hfin

/-- **따름정리 124.8 (`unconditional_global_multiAnchor_rational_cone_split_sharp_subpoly_frey_szpiro`)**:
**Frey–Szpiro 타원곡선 버전!**
임의의 $D \ge 1, N, K \in \mathbb{N}$, 임의의 앵커 소인수 열 `L_anc : Fin K → ℕ`, 임의의 `S_small`, 서로소 `a + b = c`에 대해
Frey 곡선의 최소 판별식 $\Delta = 16 (abc)^2$의 4중 무비용 흡수 로그 상계! -/
theorem unconditional_global_multiAnchor_rational_cone_split_sharp_subpoly_frey_szpiro :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D N K a b c : ℕ) (L_anc : Fin K → ℕ) (S_small : Finset ℕ),
        1 ≤ D → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        (∀ i : Fin K, L_anc i ∈ (a * b * c).primeFactors) →
        let e_anc : Fin K → ℕ := fun i => (a * b * c).factorization (L_anc i)
        let Q_anc : ℕ := Finset.univ.sup L_anc
        let R_rem : ℕ := multiConeRemRad S_small D N e_anc (a * b * c)
        let M_sm : ℕ := coneSmallPart S_small (a * b * c)
        let R : ℕ := rad (a * b * c)
        Real.log ((16 * (a * b * c) ^ (2 : ℕ) : ℕ) : ℝ) ≤
          Real.exp (C * Real.log ((R_rem : ℝ) + 2) *
              ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
            (excessSmallLog M_sm R_rem) ^ (3 : ℕ) *
            (excessMultiConeLog K N R R_rem) ^ (3 : ℕ) *
            (excessAnchorPrimeLog K Q_anc R_rem) ^ (3 : ℕ) *
            (excessDenomLog D R_rem) ^ (6 : ℕ) := by
  obtain ⟨C, hC_pos, hmain⟩ := unconditional_global_multiAnchor_rational_cone_split_sharp_subpoly_abc
  refine ⟨C + 4, by positivity, fun D N K a b c L_anc S_small hD ha hb hcop habc hL_mem => ?_⟩
  intro e_anc Q_anc R_rem M_sm R
  have hspec := hmain D N K a b c L_anc S_small hD ha hb hcop habc hL_mem
  dsimp only at hspec
  have hc2 : 2 ≤ c := by omega
  have hlogc_ge : (1 : ℝ) / 2 ≤ Real.log (c : ℝ) :=
    le_trans log_two_ge_half_m124 (Real.log_le_log (by norm_num) (by exact_mod_cast hc2))
  have hΔ_le : Real.log ((16 * (a * b * c) ^ (2 : ℕ) : ℕ) : ℝ) ≤ 12 * Real.log (c : ℝ) := by
    have habc_le : (a * b * c : ℝ) ≤ (c : ℝ) ^ (3 : ℕ) := by
      have h1 : (a : ℝ) * (b : ℝ) ≤ (c : ℝ) * (c : ℝ) :=
        mul_le_mul (by exact_mod_cast (by omega : a ≤ c)) (by exact_mod_cast (by omega : b ≤ c)) (by positivity) (by positivity)
      nlinarith only [h1, show (0 : ℝ) < (c : ℝ) by positivity]
    have hlog16 : Real.log (16 : ℝ) ≤ 3 := by
      have h16e : (16 : ℝ) ≤ Real.exp 3 := by
        have he1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h3 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
        have hp := pow_le_pow_left₀ (by norm_num) he1 3
        linarith only [h3, hp, show (16 : ℝ) ≤ (2.71 : ℝ) ^ (3 : ℕ) by norm_num]
      have h := Real.log_le_log (by norm_num) h16e; rwa [Real.log_exp] at h
    have hlogΔ : Real.log ((16 * (a * b * c) ^ (2 : ℕ) : ℕ) : ℝ) =
        Real.log 16 + 2 * Real.log ((a * b * c : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (by norm_num) (by positivity), Nat.cast_pow, Real.log_pow]; norm_num
    have hlog_abc : Real.log ((a * b * c : ℕ) : ℝ) ≤ 3 * Real.log (c : ℝ) := by
      have habc_le' : ((a * b * c : ℕ) : ℝ) ≤ (c : ℝ) ^ (3 : ℕ) := by push_cast; exact habc_le
      have h := Real.log_le_log (by positivity) habc_le'
      rw [Real.log_pow, show ((3 : ℕ) : ℝ) = 3 by norm_num] at h; exact h
    linarith only [hlogΔ, hlog16, hlog_abc, hlogc_ge]
  have h12_le_exp : (12 : ℝ) ≤ Real.exp (4 * Real.log ((R_rem : ℝ) + 2) *
      ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) := by
    have hR1 : 1 ≤ R_rem := multiConeRemRad_pos S_small D N e_anc (a * b * c)
    set x : ℝ := Real.log ((R_rem : ℝ) + 2)
    have hx_ge1 : 1 ≤ x :=
      le_trans log_three_ge_one_m124 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R_rem + 2)))
    have hL2_le : log2R ((R_rem : ℝ) + 2) ≤ 1.2 * x := by
      unfold log2R
      by_cases hx3 : x ≤ 3
      · rw [max_eq_left hx3]
        have hlog3 : Real.log 3 ≤ 1.2 := by
          have : (3 : ℝ) ≤ Real.exp 1.2 := by
            have he1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
            have he2 : (1.2 : ℝ) ≤ Real.exp 0.2 := by linarith only [Real.add_one_le_exp (0.2 : ℝ)]
            have hm : Real.exp 1.2 = Real.exp 1 * Real.exp 0.2 := by rw [← Real.exp_add]; norm_num
            nlinarith only [he1, he2, hm]
          have h := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at h
        linarith only [hlog3, hx_ge1]
      · push Not at hx3
        rw [max_eq_right hx3.le]
        linarith only [Real.log_le_sub_one_of_pos (by linarith only [hx_ge1] : 0 < x), hx_ge1]
    have hdiv_ge : (1 : ℝ) / 1.2 ≤ x / log2R ((R_rem : ℝ) + 2) := by
      rw [div_le_div_iff₀ (by norm_num) (lt_trans zero_lt_one (log2R_gt_one_m124 _))]
      linarith only [hL2_le]
    have hL3_ge1 : 1 ≤ (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) := one_le_pow₀ (log3R_gt_one_m124 _).le
    have harg_ge3 : 3 ≤ 4 * x * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by
      have hpos : 0 < x / log2R ((R_rem : ℝ) + 2) := div_pos (by linarith only [hx_ge1]) (lt_trans zero_lt_one (log2R_gt_one_m124 _))
      have h1 : 4 * (x / log2R ((R_rem : ℝ) + 2)) ≤ 4 * x * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by
        nlinarith only [hpos, hL3_ge1,
          show 4 * x * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) =
            4 * (x / log2R ((R_rem : ℝ) + 2)) * (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) by ring]
      linarith only [hdiv_ge, h1]
    have h12e : (12 : ℝ) ≤ Real.exp 3 := by
      have he1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h3 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
      have hp := pow_le_pow_left₀ (by norm_num) he1 3
      linarith only [h3, hp, show (12 : ℝ) ≤ (2.71 : ℝ) ^ (3 : ℕ) by norm_num]
    exact le_trans h12e (Real.exp_le_exp.mpr harg_ge3)
  have hmul := mul_le_mul_of_nonneg_left hspec (by norm_num : (0 : ℝ) ≤ 12)
  have hrhs_nn : 0 ≤ Real.exp (C * Real.log ((R_rem : ℝ) + 2) *
        ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
      (excessSmallLog M_sm R_rem) ^ (3 : ℕ) * (excessMultiConeLog K N R R_rem) ^ (3 : ℕ) *
      (excessAnchorPrimeLog K Q_anc R_rem) ^ (3 : ℕ) * (excessDenomLog D R_rem) ^ (6 : ℕ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (by linarith only [excessSmallLog_ge_one M_sm R_rem]) 3))
      (pow_nonneg (by linarith only [excessMultiConeLog_ge_one K N R R_rem]) 3))
      (pow_nonneg (by linarith only [excessAnchorPrimeLog_ge_one K Q_anc R_rem]) 3))
      (pow_nonneg (by linarith only [excessDenomLog_ge_one D R_rem]) 6)
  have hfin := le_trans hΔ_le (le_trans hmul (mul_le_mul_of_nonneg_right h12_le_exp hrhs_nn))
  have hexp_eq : ∀ (x y a b c d : ℝ), Real.exp x * (Real.exp y * a * b * c * d) = Real.exp (y + x) * a * b * c * d :=
    fun x y a b c d => by rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Real.exp_add, add_comm]
  rw [hexp_eq] at hfin
  have harg : C * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) +
      4 * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) =
      (C + 4) * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by ring
  rwa [harg] at hfin

end GlobalMultiAnchorConeSharpAbc

end AbcResearch
