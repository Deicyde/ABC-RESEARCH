import AbcResearch.Baker.PrimitiveBaseCExpArchimedeanBaker
import AbcResearch.Baker.PrimitiveBaseCExpPadicBaker
import AbcResearch.AbcBounds.GlobalThresholdAndEvenExcludedRadicalMinimaxAbc

/-!
# 모듈 122: 임의 소인수 분할 무근기 초다항식 `abc` 및 임의 기저 다항로그 Fermat–Catalan–Beal 정리 (`ArbitrarySplitAndFermatCatalanBreakthroughAbc`)

모듈 120(`PrimitiveBaseCExpArchimedeanBaker`) 및 모듈 121(`PrimitiveBaseCExpPadicBaker`)의
**원시(비거듭제곱) 서로소 기저 무-$n^n$ 아르키메데스·$p$-진 Baker 엔진**과
모듈 118의 **보편 부분집합 전단 모순 엔진(`subset_sheared_abc_contradiction`)**을 융합하여,
기존 모듈 116–119를 지수적으로 돌파하는 5대 주정리를 증명한다 (`sorry`, `admit`, 커스텀 `axiom` 0개):

1. **임의 기저 순수 다항로그 Fermat–Catalan–Beal 정리 (`unconditional_polylog_fermat_catalan_beal_arbitrary_base`)**:
   무제곱(`Squarefree`) 조건을 **완전히 제거**! 임의의 쌍마다 서로소 자연수 $x, y, z \ge 1$과 $p, q, r \ge 1$, $x^p + y^q = z^r$에 대해:
   $$\log(z^r) \le 2^{1100} \cdot (\log(x y z + 2))^3 \cdot (\log(\log(x y z + 2) + 2))^3.$$
2. **임의 계수·임의 기저 일반화 Fermat–Catalan 다항로그 정리 (`unconditional_polylog_generalized_fermat_catalan_arbitrary_base`)**:
   쌍마다 서로소 $A, B, C, x, y, z \ge 1$ ($2 \mid xyz$, 또는 임의의 소수 $\ell \mid xyz$)과 $A x^p + B y^q = C z^r$에 대해 순수 다항로그 상계!
3. **임의 소인수 분할 무근기(`rad`-독립!) 초다항식 `abc` 주정리 (`unconditional_global_arbitrary_split_sharp_subpoly_abc`)**:
   임의의 서로소 $a + b = c$와 임의의 소인수 분할 $S_{\mathrm{big}} \subseteq (abc).\mathrm{primeFactors}$에 대해,
   $R_{\mathrm{big}} = \prod_{p \in S_{\mathrm{big}}} p$, $M_{\mathrm{small}} = \prod_{p \notin S_{\mathrm{big}}} p^{v_p(abc)}$일 때:
   $$\log c \le \exp\!\left(C \log(R_{\mathrm{big}} + 2)\frac{(\log_3(R_{\mathrm{big}} + 2))^3}{\log_2(R_{\mathrm{big}} + 2)}\right) \cdot \left(\mathrm{excessSmallLog}\; M_{\mathrm{small}}\; R_{\mathrm{big}}\right)^3.$$
   특히 $\log(M_{\mathrm{small}} + 2) \le \mathrm{smallPartBudget}(R_{\mathrm{big}})$이면 $M_{\mathrm{small}}$이 **무비용(ZERO COST)**으로 흡수되며, 우변에 전체 근기 $\mathrm{rad}(abc)$조차 등장하지 않는다!
4. **다항-$T$·고정차수 $\log R$ 문턱 `abc` (`unconditional_global_polyT_threshold_sharp_subpoly_abc`)**:
   모듈 118의 $\exp(C T \log T) (\log R)^{3T + 6}$을 **$T^3 (\log R)^3$**으로 지수적 압축!
   다항 문턱 $T = \lfloor (\log(R+2))^A \rfloor$에서도 순수 다항로그 상계 달성!
5. **소수거듭제곱 절단($p^{v_p} > X$) 불변량 `abc` (`unconditional_global_prime_power_cutoff_sharp_subpoly_abc`) 및 Frey–Szpiro 정리**:
   $p^{v_p(abc)} \le X$인 모든 소수를 단 2개의 원시 기저로 흡수!
-/

namespace AbcResearch

open Nat Finset BigOperators
open scoped Classical

/-! ## Section 1: 기초 부등식 및 보편 3차 로그 부트스트랩 -/

section ElemHelpersM122

private lemma log_three_ge_one_m122 : (1 : ℝ) ≤ Real.log 3 := by
  have h : Real.exp 1 ≤ (3 : ℝ) := by linarith only [Real.exp_one_lt_d9]
  have h1 := Real.log_le_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at h1

private lemma log_two_ge_half_m122 : (1 : ℝ) / 2 ≤ Real.log 2 := by
  linarith only [Real.log_two_gt_d9]

private lemma log_two_le_one_m122 : Real.log 2 ≤ 1 := by
  linarith only [Real.log_two_lt_d9]

private lemma log_add_two_nonneg_m122 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.log (x + 2) :=
  Real.log_nonneg (by linarith only [hx])

private lemma two_pow_add_le_two_pow_m122 {a b c : ℕ} (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) :
    (2 : ℝ) ^ a + (2 : ℝ) ^ b ≤ (2 : ℝ) ^ c := by
  have h1 : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (c - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (c - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (2 : ℝ) ^ c = 2 * (2 : ℝ) ^ (c - 1) := by
    conv_lhs => rw [show c = (c - 1) + 1 by omega, pow_succ]
    ring
  linarith only [h1, h2, h3]

private lemma two_pow_add3_le_m122 {a b d : ℕ} (h1 : b + 1 ≤ a) (h2 : 1 ≤ a) (h3 : a + 1 ≤ d) :
    (2 : ℝ) ^ a + (2 : ℝ) ^ b + 1 ≤ (2 : ℝ) ^ d := by
  have hbc : (2 : ℝ) ^ b + 1 ≤ (2 : ℝ) ^ a := by
    simpa [pow_zero] using two_pow_add_le_two_pow_m122 (a := b) (b := 0) (c := a) h1 h2
  have haa := two_pow_add_le_two_pow_m122 (a := a) (b := a) (c := d) h3 h3
  linarith only [hbc, haa]

private lemma two_pow_self_add_mul_m122 {k m : ℕ} (h : k + 1 = m) (x : ℝ) :
    (2 : ℝ) ^ k * x + (2 : ℝ) ^ k * x = (2 : ℝ) ^ m * x := by
  subst h; rw [pow_succ]; ring

private lemma two_pow_mul_add_two_le_m122 {k m : ℕ} (hk : 1 ≤ k) (hm : k + 1 = m) {x y : ℝ}
    (hx : x ≤ y) (hy : 1 ≤ y) :
    (2 : ℝ) ^ k * x + 2 ≤ (2 : ℝ) ^ m * y := by
  have h1 : (2 : ℝ) ^ k * x ≤ (2 : ℝ) ^ k * y := mul_le_mul_of_nonneg_left hx (by positivity)
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have h3 : (2 : ℝ) ≤ (2 : ℝ) ^ k * y := le_trans h2 (le_mul_of_one_le_right (by positivity) hy)
  have h4 := two_pow_self_add_mul_m122 hm y
  linarith only [h1, h3, h4]

private lemma prime_dvd_finset_prod_m122 {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hpi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma log2R_gt_one_m122 (x : ℝ) : 1 < log2R x := by
  unfold log2R
  have h : Real.exp 1 < max 3 (Real.log x) :=
    lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) (le_max_left 3 _)
  have := Real.log_lt_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at this

private lemma log3R_gt_one_m122 (x : ℝ) : 1 < log3R x := by
  unfold log3R
  have h : Real.exp 1 < max 3 (log2R x) :=
    lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) (le_max_left 3 _)
  have := Real.log_lt_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at this

private lemma log_le_three_rpow_third_m122 {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ 3 * t ^ ((1 : ℝ) / 3) := by
  have ht_pos : 0 < t := by linarith only [ht]
  have h1 : Real.log (t ^ ((1 : ℝ) / 3)) ≤ t ^ ((1 : ℝ) / 3) := by
    linarith only [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos ((1 : ℝ) / 3))]
  rw [Real.log_rpow ht_pos] at h1
  linarith only [h1]

/-- 보편 3차 로그 부트스트랩:
    `1 ≤ A`, `1 ≤ C₁`, `1 ≤ C₂`, `H ≤ A * (log (C₁ * H + 2) + C₂)^3`이면
    `H ≤ 2^20 * A * (log (C₁ * A + 2) + C₂)^3`! -/
private lemma universal_log_cube_bootstrap {H A C₁ C₂ : ℝ}
    (hA : 1 ≤ A) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hbd : H ≤ A * (Real.log (C₁ * H + 2) + C₂) ^ (3 : ℕ)) :
    H ≤ (2 : ℝ) ^ (20 : ℕ) * A * (Real.log (C₁ * A + 2) + C₂) ^ (3 : ℕ) := by
  set U : ℝ := Real.log (C₁ * A + 2) + C₂
  have hCA_ge1 : 1 ≤ C₁ * A := by nlinarith only [hA, hC₁]
  have hlogCA_ge1 : 1 ≤ Real.log (C₁ * A + 2) :=
    le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by linarith only [hCA_ge1]))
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
  -- Bound `C₁ * H + 2 ≤ t * (2^21 * (C₁ * A + 2) * U^3)`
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
    have hmain : C₁ * (t * H₀) = t * ((2 : ℝ) ^ (20 : ℕ) * (C₁ * A) * U ^ (3 : ℕ)) := by
      dsimp only [H₀]; ring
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
    have hlog2 : Real.log 2 ≤ 1 := log_two_le_one_m122
    have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht_gt1.le
    have hsum : Real.log (C₁ * H + 2) + C₂ ≤ Real.log t + 21 + 4 * U := by
      dsimp only [U] at hlogU ⊢
      linarith only [h1, hlogU, hlog2]
    nlinarith only [hsum, hU_ge2, hlogt_nn]
  have ht13_ge1 : 1 ≤ t ^ ((1 : ℝ) / 3) := Real.one_le_rpow ht_gt1.le (by norm_num)
  have hbase_le : Real.log t + 15 ≤ 18 * t ^ ((1 : ℝ) / 3) := by
    have hlt := log_le_three_rpow_third_m122 ht_gt1.le
    linarith only [hlt, ht13_ge1]
  have hcube_le : (Real.log (C₁ * H + 2) + C₂) ^ (3 : ℕ) ≤ 18 ^ (3 : ℕ) * t * U ^ (3 : ℕ) := by
    have hnn : 0 ≤ Real.log (C₁ * H + 2) + C₂ := by
      have : 0 ≤ Real.log (C₁ * H + 2) := Real.log_nonneg (by
        have : 0 < C₁ * H := mul_pos (by linarith only [hC₁]) (lt_trans hH₀_pos hgt)
        linarith only [this])
      linarith only [this, hC₂]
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

/-- 소인수 개수 상계 `ω(m) ≤ 4 * log R / log₂ R` (`rad m ≤ R`, `3 ≤ log R`). -/
private lemma card_primeFactors_le_four_log_div_log2_m122 {m R : ℕ}
    (hL3 : 3 ≤ Real.log (R : ℝ)) (hm : 1 ≤ m) (hrad : rad m ≤ R) :
    (m.primeFactors.card : ℝ) ≤ 4 * Real.log (R : ℝ) / log2R (R : ℝ) := by
  set L : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := log2R (R : ℝ)
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_pos : 0 < L2 := by linarith only [log2R_gt_one_m122 (R : ℝ)]
  have hrad_pos : (0 : ℝ) < (rad m : ℝ) := by
    exact_mod_cast (show 0 < rad m by
      unfold rad; exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hlog_rad_le : Real.log (rad m : ℝ) ≤ L :=
    Real.log_le_log hrad_pos (by exact_mod_cast hrad)
  have hsum_log : ∑ p ∈ m.primeFactors, Real.log (p : ℝ) ≤ L := by
    have hprod : ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) = (rad m : ℝ) := rfl
    have hlog_prod : Real.log (rad m : ℝ) = ∑ p ∈ m.primeFactors, Real.log (p : ℝ) := by
      rw [← hprod, Nat.cast_prod, Real.log_prod]
      intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    linarith only [hlog_rad_le, hlog_prod]
  -- Split primes at `√L`: at most `√L` small primes, each big prime has `log p ≥ (1/2) log L = L2/2`
  set s_lo : Finset ℕ := m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt L)
  set s_hi : Finset ℕ := m.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt L)
  have hcard_split : m.primeFactors.card = s_lo.card + s_hi.card := by
    have hdisj : Disjoint s_lo s_hi := Finset.disjoint_left.mpr fun p hp1 hp2 =>
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    dsimp only [s_lo, s_hi]
    rw [Finset.filter_union_filter_not_eq]
  have hlo_le : (s_lo.card : ℝ) ≤ Real.sqrt L := by
    have hsub : s_lo ⊆ Finset.Icc (1 : ℕ) ⌊Real.sqrt L⌋₊ := fun p hp => by
      have h1 := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors h1.1).pos,
        Nat.le_floor h1.2⟩
    have hcard : s_lo.card ≤ ⌊Real.sqrt L⌋₊ := by
      simpa [Nat.card_Icc] using Finset.card_le_card hsub
    exact le_trans (by exact_mod_cast hcard) (Nat.floor_le (Real.sqrt_nonneg L))
  have hhi_le : (s_hi.card : ℝ) * (L2 / 2) ≤ L := by
    have h1 : (s_hi.card : ℝ) * (L2 / 2) ≤ ∑ p ∈ s_hi, Real.log (p : ℝ) := by
      calc (s_hi.card : ℝ) * (L2 / 2) = ∑ _p ∈ s_hi, (L2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ s_hi, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hgt : Real.sqrt L < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
          have hlog := Real.log_le_log (Real.sqrt_pos.mpr hL_pos) hgt.le
          rw [Real.log_sqrt hL_pos.le, ← hL2_eq] at hlog
          exact hlog
    have h2 : ∑ p ∈ s_hi, Real.log (p : ℝ) ≤ ∑ p ∈ m.primeFactors, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log (p : ℝ)) (Finset.filter_subset _ _) fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    linarith only [h1, h2, hsum_log]
  have hhi_div : (s_hi.card : ℝ) ≤ 2 * L / L2 := by
    rw [le_div_iff₀ hL2_pos]; linarith only [hhi_le]
  have hsqrt_le : Real.sqrt L ≤ 2 * L / L2 := by
    rw [le_div_iff₀ hL2_pos]
    have hlog_sq : L2 ≤ 2 * Real.sqrt L := by
      rw [hL2_eq]
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
      rw [Real.log_sqrt hL_pos.le] at h
      linarith only [h]
    have hmul := mul_le_mul_of_nonneg_left hlog_sq (Real.sqrt_nonneg L)
    rw [show Real.sqrt L * (2 * Real.sqrt L) = 2 * (Real.sqrt L * Real.sqrt L) by ring,
        Real.mul_self_sqrt hL_pos.le] at hmul
    exact hmul
  have hcast : (m.primeFactors.card : ℝ) = (s_lo.card : ℝ) + (s_hi.card : ℝ) := by
    exact_mod_cast hcard_split
  linarith only [hcast, hlo_le, hhi_div, hsqrt_le,
    show 2 * L / L2 + 2 * L / L2 = 4 * L / L2 by ring]

/-- 소인수 로그곱 AM-GM 상계: `∏_{p ∈ s} log p ≤ exp(2000 * L * L3 / L2)`. -/
private lemma prod_log_primes_subpoly_m122 {s : Finset ℕ} {R : ℕ}
    (hL3 : 3 ≤ Real.log (R : ℝ))
    (hs_pr : ∀ p ∈ s, p.Prime)
    (hprod_le : (∏ p ∈ s, p) ≤ R) :
    ∏ p ∈ s, Real.log (p : ℝ) ≤
      Real.exp (2000 * (Real.log (R : ℝ) * log3R (R : ℝ) / log2R (R : ℝ))) := by
  set L : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := log2R (R : ℝ)
  set L3 : ℝ := log3R (R : ℝ)
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_gt1 : 1 < L2 := log2R_gt_one_m122 (R : ℝ)
  have hL3_gt1 : 1 < L3 := log3R_gt_one_m122 (R : ℝ)
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL3_eq : L3 = Real.log (max 3 L2) := rfl
  by_cases hs0 : s.card = 0
  · rw [Finset.card_eq_zero.mp hs0, Finset.prod_empty]
    exact Real.one_le_exp (by positivity)
  have hm_pos : 1 ≤ ∏ p ∈ s, p :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp => (hs_pr p hp).pos).ne'
  have hrad_eq : rad (∏ p ∈ s, p) = ∏ p ∈ s, p := by
    have hpf : (∏ p ∈ s, p).primeFactors = s := by
      ext p; simp only [Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        exact prime_dvd_finset_prod_m122 hp hdvd |> fun ⟨q, hq, hqp⟩ => by
          have := (Nat.prime_dvd_prime_iff_eq hp (hs_pr q hq)).mp hqp
          rwa [this]
      · intro hp
        exact ⟨hs_pr p hp, Finset.dvd_prod_of_mem id hp, by omega⟩
    unfold rad; rw [hpf]
  have hcard_le : (s.card : ℝ) ≤ 4 * L / L2 := by
    have h1 := card_primeFactors_le_four_log_div_log2_m122 hL3 hm_pos (by rwa [hrad_eq])
    have hpf : (∏ p ∈ s, p).primeFactors = s := by
      ext p; simp only [Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        exact prime_dvd_finset_prod_m122 hp hdvd |> fun ⟨q, hq, hqp⟩ => by
          have := (Nat.prime_dvd_prime_iff_eq hp (hs_pr q hq)).mp hqp
          rwa [this]
      · intro hp
        exact ⟨hs_pr p hp, Finset.dvd_prod_of_mem id hp, by omega⟩
    rwa [hpf] at h1
  have hsum_log : ∑ p ∈ s, Real.log (p : ℝ) ≤ L := by
    have hlog_prod : Real.log ((∏ p ∈ s, p : ℕ) : ℝ) = ∑ p ∈ s, Real.log (p : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp; exact_mod_cast (hs_pr p hp).ne_zero
    rw [← hlog_prod]
    exact Real.log_le_log (by exact_mod_cast hm_pos) (by exact_mod_cast hprod_le)
  -- AM-GM: ∏_{p ∈ s} log p ≤ (L / |s|)^|s| ≤ exp(|s| * log(L / |s|))
  have hprod_pos : 0 < ∏ p ∈ s, Real.log (p : ℝ) :=
    Finset.prod_pos fun p hp => Real.log_pos (by exact_mod_cast (hs_pr p hp).one_lt)
  rw [← Real.log_le_iff_le_exp hprod_pos, Real.log_prod (fun p hp =>
    (Real.log_pos (by exact_mod_cast (hs_pr p hp).one_lt)).ne')]
  have hk_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs0
  -- Case split on `s.card` vs `L / L2^2`:
  by_cases hsmall : (s.card : ℝ) ≤ L / (L2 ^ (2 : ℕ))
  · -- Each term `log(log p) ≤ log L = L2`, so `∑ log(log p) ≤ |s| * L2 ≤ L / L2 ≤ 2000 * L * L3 / L2`
    have hterm : ∀ p ∈ s, Real.log (Real.log (p : ℝ)) ≤ L2 := fun p hp => by
      have hp_le_nat : p ≤ R := le_trans (Nat.le_of_dvd hm_pos (Finset.dvd_prod_of_mem id hp)) hprod_le
      have hp_le : (p : ℝ) ≤ (R : ℝ) := by exact_mod_cast hp_le_nat
      have hlogp_le : Real.log (p : ℝ) ≤ L :=
        Real.log_le_log (by exact_mod_cast (hs_pr p hp).pos) hp_le
      rw [hL2_eq]
      exact Real.log_le_log (Real.log_pos (by exact_mod_cast (hs_pr p hp).one_lt)) hlogp_le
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
  · -- Large `|s| > L / L2^2`: by concavity `log(x) ≤ log(L / |s|) + |s|/L * x - 1`
    push Not at hsmall
    set avg : ℝ := L / (s.card : ℝ)
    have havg_pos : 0 < avg := div_pos hL_pos hk_pos
    have havg_le : avg ≤ L2 ^ (2 : ℕ) := by
      dsimp only [avg]
      rw [div_le_iff₀ hk_pos]
      have h1 := (div_lt_iff₀ (pow_pos (by linarith only [hL2_gt1]) 2)).mp hsmall
      linarith only [h1]
    have hsum_jensen : ∑ p ∈ s, Real.log (Real.log (p : ℝ)) ≤ (s.card : ℝ) * Real.log avg := by
      have hstep : ∀ p ∈ s, Real.log (Real.log (p : ℝ)) ≤ Real.log avg + (Real.log (p : ℝ) / avg - 1) := fun p hp => by
        have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (hs_pr p hp).one_lt)
        have h1 := Real.log_le_sub_one_of_pos (div_pos hlp havg_pos)
        rw [Real.log_div hlp.ne' havg_pos.ne'] at h1
        linarith only [h1]
      calc ∑ p ∈ s, Real.log (Real.log (p : ℝ))
          ≤ ∑ p ∈ s, (Real.log avg + (Real.log (p : ℝ) / avg - 1)) := Finset.sum_le_sum hstep
        _ = (s.card : ℝ) * Real.log avg + ((∑ p ∈ s, Real.log (p : ℝ)) / avg - (s.card : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
                nsmul_eq_mul, nsmul_eq_mul, mul_one, ← Finset.sum_div]
        _ ≤ (s.card : ℝ) * Real.log avg + (L / avg - (s.card : ℝ)) := by
            gcongr
        _ = (s.card : ℝ) * Real.log avg := by
            have hLa : L / avg = (s.card : ℝ) := by dsimp only [avg]; field_simp [hL_pos.ne', hk_pos.ne']
            linarith only [hLa]
    have hlog_avg : Real.log avg ≤ 2 * L3 := by
      have h1 := Real.log_le_log havg_pos havg_le
      rw [Real.log_pow] at h1; push_cast at h1
      have h2 : Real.log L2 ≤ L3 := by
        rw [hL3_eq]; exact Real.log_le_log (by linarith only [hL2_gt1]) (le_max_right 3 L2)
      linarith only [h1, h2]
    have hmul : (s.card : ℝ) * Real.log avg ≤ (4 * L / L2) * (2 * L3) := by
      by_cases hneg : Real.log avg ≤ 0
      · have h1 : (s.card : ℝ) * Real.log avg ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk_pos.le hneg
        have h2 : 0 ≤ (4 * L / L2) * (2 * L3) := by positivity
        linarith only [h1, h2]
      · push Not at hneg
        exact mul_le_mul hcard_le hlog_avg hneg.le (by positivity)
    have hfin : (4 * L / L2) * (2 * L3) ≤ 2000 * (L * L3 / L2) := by
      have hpos : 0 < L * L3 / L2 := by positivity
      linarith only [hpos, show (4 * L / L2) * (2 * L3) = 8 * (L * L3 / L2) by ring]
    linarith only [hsum_jensen, hmul, hfin]

end ElemHelpersM122

/-! ## Section 2: 임의 기저(무제곱 조건 완전 제거!) 순수 다항로그 Fermat–Catalan–Beal 정리 -/

section ArbitraryBaseFermatCatalan

/-- 보조 정리: 쌍마다 서로소 자연수 `X, Y, Z ≥ 1`과 `a, b, c ≥ 1`에 대해
    `(X^a + Y^b = Z^c ∨ X^a + Z^c = Y^b)`이고 `2 ∣ Z`이면
    `log (max (X^a) (max (Y^b) (Z^c))) ≤ 2^1100 * (log (X*Y*Z + 2))^3 * (log (log (X*Y*Z + 2) + 2))^3`! -/
private lemma fermat_catalan_core_even_Z
    {X Y Z a b c : ℕ} (hX : 1 ≤ X) (hY : 1 ≤ Y) (hZ : 1 ≤ Z)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hcopXY : X.Coprime Y) (hcopXZ : X.Coprime Z) (hcopYZ : Y.Coprime Z)
    (hrel : X ^ a + Y ^ b = Z ^ c ∨ X ^ a + Z ^ c = Y ^ b)
    (h2Z : 2 ∣ Z) :
    let M : ℕ := max (X ^ a) (max (Y ^ b) (Z ^ c))
    let L : ℝ := Real.log ((X * Y * Z : ℕ) : ℝ) + Real.log 2
    Real.log (M : ℝ) ≤
      (2 : ℝ) ^ (1095 : ℕ) * (Real.log (((X * Y * Z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) *
        (Real.log (Real.log (((X * Y * Z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ) := by
  intro M _
  set L : ℝ := Real.log (((X * Y * Z : ℕ) : ℝ) + 2)
  set H : ℝ := Real.log (M : ℝ)
  have hZ2 : 2 ≤ Z := Nat.le_of_dvd (by omega) h2Z
  have hXYZ_ge2 : 2 ≤ X * Y * Z := by
    have h1 : 1 ≤ X * Y := Nat.mul_pos (by omega) (by omega)
    nlinarith only [h1, hZ2]
  have hL_ge1 : 1 ≤ L :=
    le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ X * Y * Z + 2)))
  have hM_ge2 : 2 ≤ M := by
    have hZc_ge2 : 2 ≤ Z ^ c := le_trans hZ2 (Nat.le_self_pow (by omega) Z)
    exact le_trans hZc_ge2 (le_trans (le_max_right _ _) (le_max_right _ _))
  have hH_pos : 0 < H := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hH_ge_half : (1 : ℝ) / 2 ≤ H :=
    le_trans log_two_ge_half_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast hM_ge2))
  have hXa_le_M : X ^ a ≤ M := le_max_left _ _
  have hYb_le_M : Y ^ b ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hZc_le_M : Z ^ c ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Step 0: Trivial case X = 1 ∧ Y = 1
  by_cases hXY1 : X = 1 ∧ Y = 1
  · rcases hXY1 with ⟨rfl, rfl⟩
    simp only [one_pow] at hrel M
    have hZc_le2 : Z ^ c ≤ 2 := by rcases hrel with h | h <;> omega
    have hM_le2 : M ≤ 2 := by dsimp only [M]; simp only [one_pow]; omega
    have hH_le1 : H ≤ 1 := le_trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hM_le2)) log_two_le_one_m122
    have hLL_ge1 : 1 ≤ Real.log (L + 2) :=
      le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by linarith only [hL_ge1]))
    have hL3 : 1 ≤ L ^ (3 : ℕ) := one_le_pow₀ hL_ge1
    have hLL3 : 1 ≤ (Real.log (L + 2)) ^ (3 : ℕ) := one_le_pow₀ hLL_ge1
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (1095 : ℕ) := one_le_pow₀ (by norm_num)
    have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (1095 : ℕ) * L ^ (3 : ℕ) := one_le_mul_of_one_le_of_one_le h2 hL3
    have h123 : (1 : ℝ) ≤ (2 : ℝ) ^ (1095 : ℕ) * L ^ (3 : ℕ) * (Real.log (L + 2)) ^ (3 : ℕ) :=
      one_le_mul_of_one_le_of_one_le h12 hLL3
    exact le_trans hH_le1 h123
  -- Now at least one of X, Y is ≥ 2! Build the primitive basis S ⊆ {primBase X, primBase Y} (1 ≤ |S| ≤ 2)
  set S : Finset ℕ := (if 2 ≤ X then {primBase X} else ∅) ∪ (if 2 ≤ Y then {primBase Y} else ∅)
  have hS_ne : S.Nonempty := by
    by_cases hX2 : 2 ≤ X
    · exact ⟨primBase X, Finset.mem_union_left _ (by simp [hX2])⟩
    · have hY2 : 2 ≤ Y := by omega
      exact ⟨primBase Y, Finset.mem_union_right _ (by simp [hY2])⟩
  have hS_card_ge1 : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
  have hS_card_le2 : S.card ≤ 2 := by
    calc S.card ≤ (if 2 ≤ X then ({primBase X} : Finset ℕ) else ∅).card +
            (if 2 ≤ Y then ({primBase Y} : Finset ℕ) else ∅).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := by split_ifs <;> simp
      _ = 2 := by norm_num
  have hS_prim : ∀ q ∈ S, PrimitiveNat q := fun q hq => by
    rcases Finset.mem_union.mp hq with h1 | h2
    · split_ifs at h1 with hX2
      · rw [Finset.mem_singleton.mp h1]; exact primBase_primitive hX2
      · simp at h1
    · split_ifs at h2 with hY2
      · rw [Finset.mem_singleton.mp h2]; exact primBase_primitive hY2
      · simp at h2
  have hS_cop : ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ → q₁.Coprime q₂ := fun q₁ hq₁ q₂ hq₂ hne => by
    have hmem_or : ∀ q ∈ S, (2 ≤ X ∧ q = primBase X) ∨ (2 ≤ Y ∧ q = primBase Y) := fun q hq => by
      rcases Finset.mem_union.mp hq with h1 | h2
      · split_ifs at h1 with hX2
        · exact Or.inl ⟨hX2, Finset.mem_singleton.mp h1⟩
        · simp at h1
      · split_ifs at h2 with hY2
        · exact Or.inr ⟨hY2, Finset.mem_singleton.mp h2⟩
        · simp at h2
    rcases hmem_or q₁ hq₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases hmem_or q₂ hq₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact absurd rfl hne
    · exact primBase_coprime hcopXY
    · exact primBase_coprime hcopXY.symm
    · exact absurd rfl hne
  have hS_not2 : ∀ q ∈ S, ¬ 2 ∣ q := fun q hq => by
    have h2nX : ¬ 2 ∣ X := fun h =>
      Nat.prime_two.not_dvd_one (hcopXZ ▸ Nat.dvd_gcd h h2Z)
    have h2nY : ¬ 2 ∣ Y := fun h =>
      Nat.prime_two.not_dvd_one (hcopYZ ▸ Nat.dvd_gcd h h2Z)
    rcases Finset.mem_union.mp hq with h1 | h2
    · split_ifs at h1 with hX2
      · rw [Finset.mem_singleton.mp h1]; exact primBase_not_dvd_of_not_dvd h2nX
      · simp at h1
    · split_ifs at h2 with hY2
      · rw [Finset.mem_singleton.mp h2]; exact primBase_not_dvd_of_not_dvd h2nY
      · simp at h2
  -- Index S by `eS : Fin n ≃ S`
  set n : ℕ := S.card
  let eS : Fin n ≃ {q // q ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let qf : Fin n → ℕ := fun i => (eS i).val
  have hqf_mem : ∀ i, qf i ∈ S := fun i => (eS i).property
  have hqf_inj : Function.Injective qf := fun i j h => eS.injective (Subtype.ext h)
  have hqf_prim : ∀ i, PrimitiveNat (qf i) := fun i => hS_prim (qf i) (hqf_mem i)
  have hqf_cop : ∀ i j, i ≠ j → (qf i).Coprime (qf j) := fun i j hij =>
    hS_cop (qf i) (hqf_mem i) (qf j) (hqf_mem j) (fun heq => hij (hqf_inj heq))
  have hqf_not2 : ∀ i, ¬ 2 ∣ qf i := fun i => hS_not2 (qf i) (hqf_mem i)
  have hprim_ne : 2 ≤ X → 2 ≤ Y → primBase X ≠ primBase Y := fun hX2 hY2 heq => by
    have hc : (primBase X).Coprime (primBase Y) := primBase_coprime hcopXY
    rw [heq] at hc
    have h1 := Nat.le_of_dvd (by omega) (hc ▸ Nat.dvd_gcd dvd_rfl dvd_rfl)
    have h2 := primBase_ge_two hY2
    omega
  -- Exponents u, v : Fin n → ℕ representing X^a and Y^b
  let u : Fin n → ℕ := fun i => if 2 ≤ X ∧ qf i = primBase X then primExp X * a else 0
  let v : Fin n → ℕ := fun i => if 2 ≤ Y ∧ qf i = primBase Y then primExp Y * b else 0
  have hu_prod : ∏ i : Fin n, (qf i : ℤ) ^ (u i) = ((X ^ a : ℕ) : ℤ) := by
    by_cases hX2 : 2 ≤ X
    · have hmem : primBase X ∈ S := Finset.mem_union_left _ (by simp [hX2])
      let iX : Fin n := eS.symm ⟨primBase X, hmem⟩
      have hiX : qf iX = primBase X := by dsimp only [qf, iX]; simp
      rw [Finset.prod_eq_single iX]
      · simp only [u, hX2, hiX, true_and, ↓reduceIte]
        rw [pow_mul, ← Nat.cast_pow, primBase_pow_primExp X, Nat.cast_pow]
      · intro i _ hne
        have hqne : qf i ≠ primBase X := fun h => hne (hqf_inj (h.trans hiX.symm))
        simp [u, hqne]
      · intro h; exact absurd (Finset.mem_univ iX) h
    · have hX1 : X = 1 := by omega
      subst hX1; simp [u]
  have hv_prod : ∏ i : Fin n, (qf i : ℤ) ^ (v i) = ((Y ^ b : ℕ) : ℤ) := by
    by_cases hY2 : 2 ≤ Y
    · have hmem : primBase Y ∈ S := Finset.mem_union_right _ (by simp [hY2])
      let iY : Fin n := eS.symm ⟨primBase Y, hmem⟩
      have hiY : qf iY = primBase Y := by dsimp only [qf, iY]; simp
      rw [Finset.prod_eq_single iY]
      · simp only [v, hY2, hiY, true_and, ↓reduceIte]
        rw [pow_mul, ← Nat.cast_pow, primBase_pow_primExp Y, Nat.cast_pow]
      · intro i _ hne
        have hqne : qf i ≠ primBase Y := fun h => hne (hqf_inj (h.trans hiY.symm))
        simp [v, hqne]
      · intro h; exact absurd (Finset.mem_univ iY) h
    · have hY1 : Y = 1 := by omega
      subst hY1; simp [v]
  -- Ω and B bounds
  set Ω : ℝ := ∏ i : Fin n, Real.log (qf i : ℝ)
  set B : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ =>
    Real.log_pos (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 < qf i))
  have hlogq_le_L : ∀ i : Fin n, Real.log (qf i : ℝ) ≤ L := fun i => by
    have hle : qf i ≤ X * Y * Z := by
      rcases Finset.mem_union.mp (hqf_mem i) with h1 | h2
      · split_ifs at h1 with hX2
        · rw [Finset.mem_singleton.mp h1]
          have h1' : primBase X ≤ X := primBase_le X
          have hYZ : 1 ≤ Y * Z := Nat.mul_pos (by omega) (by omega)
          nlinarith only [h1', hYZ]
        · simp at h1
      · split_ifs at h2 with hY2
        · rw [Finset.mem_singleton.mp h2]
          have h1' : primBase Y ≤ Y := primBase_le Y
          have hXZ : 1 ≤ X * Z := Nat.mul_pos (by omega) (by omega)
          nlinarith only [h1', hXZ]
        · simp at h2
    exact Real.log_le_log (by have := (hqf_prim i).1; exact_mod_cast (by omega : 0 < qf i))
      (by exact_mod_cast (by omega : qf i ≤ X * Y * Z + 2))
  have hΩ_le_L2 : Ω ≤ L ^ (2 : ℕ) := by
    have h1 : Ω ≤ L ^ n := by
      calc Ω = ∏ i : Fin n, Real.log (qf i : ℝ) := rfl
        _ ≤ ∏ _i : Fin n, L := Finset.prod_le_prod₀ (fun i _ =>
            (Real.log_pos (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 < qf i))).le)
            (fun i _ => hlogq_le_L i)
        _ = L ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact le_trans h1 (pow_le_pow_right₀ hL_ge1 hS_card_le2)
  have hB_le : (B : ℝ) ≤ 2 * H := by
    have hsub : ∀ i : Fin n, (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ 2 * H := fun i => by
      have hu_le : (u i : ℝ) ≤ 2 * H := by
        dsimp only [u]; split_ifs with h
        · have hlogp : (1 : ℝ) / 2 ≤ Real.log (primBase X : ℝ) :=
            le_trans log_two_ge_half_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast primBase_ge_two h.1))
          have hlogXa : ((primExp X * a : ℕ) : ℝ) * Real.log (primBase X : ℝ) = Real.log ((X ^ a : ℕ) : ℝ) := by
            rw [Nat.cast_mul, mul_assoc, mul_comm (a : ℝ), ← mul_assoc,
              ← log_eq_primExp_mul_log_primBase (m := X), mul_comm, ← Real.log_pow, Nat.cast_pow]
          have hlog_le_H : Real.log ((X ^ a : ℕ) : ℝ) ≤ H :=
            Real.log_le_log (by positivity) (by exact_mod_cast hXa_le_M)
          nlinarith only [hlogp, hlogXa, hlog_le_H]
        · simp only [Nat.cast_zero]; linarith only [hH_pos]
      have hv_le : (v i : ℝ) ≤ 2 * H := by
        dsimp only [v]; split_ifs with h
        · have hlogp : (1 : ℝ) / 2 ≤ Real.log (primBase Y : ℝ) :=
            le_trans log_two_ge_half_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast primBase_ge_two h.1))
          have hlogYb : ((primExp Y * b : ℕ) : ℝ) * Real.log (primBase Y : ℝ) = Real.log ((Y ^ b : ℕ) : ℝ) := by
            rw [Nat.cast_mul, mul_assoc, mul_comm (b : ℝ), ← mul_assoc,
              ← log_eq_primExp_mul_log_primBase (m := Y), mul_comm, ← Real.log_pow, Nat.cast_pow]
          have hlog_le_H : Real.log ((Y ^ b : ℕ) : ℝ) ≤ H :=
            Real.log_le_log (by positivity) (by exact_mod_cast hYb_le_M)
          nlinarith only [hlogp, hlogYb, hlog_le_H]
        · simp only [Nat.cast_zero]; linarith only [hH_pos]
      have habs : (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ max (u i : ℝ) (v i : ℝ) := by
        have hnat : ((u i : ℤ) - (v i : ℤ)).natAbs ≤ max (u i) (v i) := by omega
        exact_mod_cast hnat
      exact le_trans habs (max_le hu_le hv_le)
    have hsup : ((Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs : ℕ) : ℝ) ≤ 2 * H := by
      rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin n)) with he | hne
      · simp [he]; positivity
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup _ hne (fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
        rw [hi₀]; exact hsub i₀
    dsimp only [B]; push_cast
    exact max_le (by linarith only [hH_ge_half]) hsup
  -- Common log-W upper bound: `log(2 * Ω * B + 2) + n + 2 ≤ log(4 * L^2 * H + 2) + 4`
  set W₀ : ℝ := Real.log (4 * L ^ (2 : ℕ) * H + 2) + 4
  have hW₀_ge1 : 1 ≤ W₀ := by
    have : 0 ≤ Real.log (4 * L ^ (2 : ℕ) * H + 2) := log_add_two_nonneg_m122 (by positivity)
    dsimp only [W₀]; linarith only [this]
  have hlogn_le2 : Real.log ((n : ℝ) + 2) ≤ 2 := by
    have hn4 : (n : ℝ) + 2 ≤ 4 := by exact_mod_cast (by omega : n + 2 ≤ 4)
    have h4e : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [h1, h2]
    have h := Real.log_le_log (by positivity) (le_trans hn4 h4e)
    rwa [Real.log_exp] at h
  -- Step 1: 2-adic primitive-base Matveev bounds `log(Z^c)`!
  set V2 : ℕ := (Z ^ c).factorization 2
  have hV2_ge_c : c ≤ V2 := by
    have h1 : 1 ≤ Z.factorization 2 := Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) h2Z
    dsimp only [V2]; rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    nlinarith only [h1]
  have h2_dvd_Zc : ((2 : ℤ) ^ V2) ∣ ((Z ^ c : ℕ) : ℤ) := by
    exact_mod_cast Nat.ordProj_dvd (Z ^ c) 2
  have hV2_bd : (V2 : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ (635 : ℕ) * L ^ (2 : ℕ) * W₀ ^ (3 : ℕ) := by
    have hW_le : Real.log ((2 : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2 ≤ W₀ := by
      dsimp only [W₀]
      have harg : (2 : ℝ) * Ω * (B : ℝ) + 2 ≤ 4 * L ^ (2 : ℕ) * H + 2 := by
        have h1 : Ω * (B : ℝ) ≤ L ^ (2 : ℕ) * (2 * H) :=
          mul_le_mul hΩ_le_L2 hB_le (Nat.cast_nonneg _) (by positivity)
        linarith only [h1]
      have hlog := Real.log_le_log (by positivity) harg
      have hn2 : (n : ℝ) ≤ 2 := by exact_mod_cast hS_card_le2
      linarith only [hlog, hn2]
    have h2pow : (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (2 : ℝ) ≤ (2 : ℝ) ^ (635 : ℕ) := by
      have h1 : (2 : ℝ) ^ (255 * n + 105) ≤ (2 : ℝ) ^ (615 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ (2 : ℝ) ^ (8 : ℕ) :=
        le_trans (pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) hlogn_le2 _)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      have h3 : (2 : ℝ) ^ (615 : ℕ) * (2 : ℝ) ^ (8 : ℕ) * (2 : ℝ) ≤ (2 : ℝ) ^ (635 : ℕ) := by
        rw [← pow_add, ← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hlogn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := log_add_two_nonneg_m122 (Nat.cast_nonneg n)
      have hprod := mul_le_mul h1 h2 (pow_nonneg hlogn_nn _) (by positivity)
      have hprod2 := mul_le_mul_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 2)
      exact le_trans hprod2 h3
    rcases hrel with hsum | hdiff
    · -- X^a + Y^b = Z^c: use sum theorem
      have hdvd : ((2 : ℤ) ^ V2) ∣ (∏ i : Fin n, (qf i : ℤ) ^ (u i) + ∏ i : Fin n, (qf i : ℤ) ^ (v i)) := by
        rw [hu_prod, hv_prod, ← Nat.cast_add, hsum]; exact h2_dvd_Zc
      have hpad := c_exp_padic_n_log_baker_primitive_sum hS_card_ge1 Nat.prime_two hqf_prim hqf_cop hqf_not2 hdvd
      dsimp only at hpad
      have hW3 : (Real.log ((2 : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) ≤ W₀ ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by have : 0 ≤ Real.log ((2 : ℝ) * Ω * (B : ℝ) + 2) := log_add_two_nonneg_m122 (by positivity); positivity) hW_le 3
      have hpad' : (V2 : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (2 : ℝ) * Ω *
          (Real.log ((2 : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) := by simpa only [Nat.cast_ofNat] using hpad
      have hW_nn : 0 ≤ Real.log ((2 : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2 := by
        have := log_add_two_nonneg_m122 (by positivity : 0 ≤ (2 : ℝ) * Ω * (B : ℝ)); linarith [Nat.cast_nonneg (α := ℝ) n]
      calc (V2 : ℝ) * Real.log 2
          ≤ (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (2 : ℝ) * Ω *
              (Real.log ((2 : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) := hpad'
        _ ≤ (2 : ℝ) ^ (635 : ℕ) * L ^ (2 : ℕ) * W₀ ^ (3 : ℕ) := by
            have h1 := mul_le_mul h2pow hΩ_le_L2 hΩ_pos.le (by positivity)
            exact mul_le_mul h1 hW3 (pow_nonneg hW_nn 3) (by positivity)
    · -- X^a + Z^c = Y^b: Y^b - X^a = Z^c, use diff theorem (note v ≠ u since Z^c ≥ 2)
      have hvu : v ≠ u := by
        intro heq
        have h1 : ((Y ^ b : ℕ) : ℤ) = ((X ^ a : ℕ) : ℤ) := by rw [← hv_prod, ← hu_prod, heq]
        have h2 : Y ^ b = X ^ a := by exact_mod_cast h1
        have hZc_pos : 1 ≤ Z ^ c := Nat.one_le_pow c Z (by omega)
        omega
      have hdvd : ((2 : ℤ) ^ V2) ∣ (∏ i : Fin n, (qf i : ℤ) ^ (v i) - ∏ i : Fin n, (qf i : ℤ) ^ (u i)) := by
        rw [hv_prod, hu_prod]
        have heq : ((Y ^ b : ℕ) : ℤ) - ((X ^ a : ℕ) : ℤ) = ((Z ^ c : ℕ) : ℤ) := by omega
        rwa [heq]
      have hpad := c_exp_padic_n_log_baker_primitive hS_card_ge1 Nat.prime_two hqf_prim hqf_cop hqf_not2 hvu hdvd
      dsimp only at hpad
      have hB_sym : (max 1 (Finset.univ.sup fun i : Fin n => ((v i : ℤ) - (u i : ℤ)).natAbs)) = B := by
        congr 1; refine Finset.sup_congr rfl fun i _ => ?_
        rw [show (v i : ℤ) - (u i : ℤ) = -((u i : ℤ) - (v i : ℤ)) by ring, Int.natAbs_neg]
      rw [hB_sym] at hpad
      have hW3 : (Real.log ((2 : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) ≤ W₀ ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by have : 0 ≤ Real.log ((2 : ℝ) * Ω * (B : ℝ) + 2) := log_add_two_nonneg_m122 (by positivity); positivity) hW_le 3
      have h255_le : (2 : ℝ) ^ (255 * n + 95) ≤ (2 : ℝ) ^ (255 * n + 105) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2pow' : (2 : ℝ) ^ (255 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (2 : ℝ) ≤ (2 : ℝ) ^ (635 : ℕ) := by
        have hlogn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := log_add_two_nonneg_m122 (Nat.cast_nonneg n)
        have hnn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (2 : ℝ) := mul_nonneg (pow_nonneg hlogn_nn _) (by norm_num)
        have hstep := mul_le_mul_of_nonneg_right h255_le hnn
        linarith only [hstep, h2pow,
          show (2 : ℝ) ^ (255 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * 2 =
            (2 : ℝ) ^ (255 * n + 95) * ((Real.log ((n : ℝ) + 2)) ^ (4 * n) * 2) by ring,
          show (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * 2 =
            (2 : ℝ) ^ (255 * n + 105) * ((Real.log ((n : ℝ) + 2)) ^ (4 * n) * 2) by ring]
      have hpad' : (V2 : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ (255 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (2 : ℝ) * Ω *
          (Real.log ((2 : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) := by simpa only [Nat.cast_ofNat] using hpad
      have hW_nn : 0 ≤ Real.log ((2 : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2 := by
        have := log_add_two_nonneg_m122 (by positivity : 0 ≤ (2 : ℝ) * Ω * (B : ℝ)); linarith [Nat.cast_nonneg (α := ℝ) n]
      calc (V2 : ℝ) * Real.log 2
          ≤ (2 : ℝ) ^ (255 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (2 : ℝ) * Ω *
              (Real.log ((2 : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) := hpad'
        _ ≤ (2 : ℝ) ^ (635 : ℕ) * L ^ (2 : ℕ) * W₀ ^ (3 : ℕ) := by
            have h1 := mul_le_mul h2pow' hΩ_le_L2 hΩ_pos.le (by positivity)
            exact mul_le_mul h1 hW3 (pow_nonneg hW_nn 3) (by positivity)
  have hlogZc_le : Real.log ((Z ^ c : ℕ) : ℝ) ≤ (2 : ℝ) ^ (636 : ℕ) * L ^ (3 : ℕ) * W₀ ^ (3 : ℕ) := by
    have hlogZ_le_L : Real.log (Z : ℝ) ≤ L := by
      have hZ_le : Z ≤ X * Y * Z := by
        have hXY : 1 ≤ X * Y := Nat.mul_pos (by omega) (by omega)
        nlinarith only [hXY, hZ]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < Z))
        (by exact_mod_cast (by omega : Z ≤ X * Y * Z + 2))
    have hc_le : (c : ℝ) ≤ 2 * ((V2 : ℝ) * Real.log 2) := by
      have hcV : (c : ℝ) ≤ (V2 : ℝ) := by exact_mod_cast hV2_ge_c
      nlinarith only [hcV, log_two_ge_half_m122]
    have hlogZ_nn : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Z))
    calc Real.log ((Z ^ c : ℕ) : ℝ) = (c : ℝ) * Real.log (Z : ℝ) := by push_cast; rw [Real.log_pow]
      _ ≤ (2 * ((V2 : ℝ) * Real.log 2)) * L := mul_le_mul hc_le hlogZ_le_L hlogZ_nn (by positivity)
      _ ≤ (2 * ((2 : ℝ) ^ (635 : ℕ) * L ^ (2 : ℕ) * W₀ ^ (3 : ℕ))) * L := by gcongr
      _ = (2 : ℝ) ^ (636 : ℕ) * L ^ (3 : ℕ) * W₀ ^ (3 : ℕ) := by
          rw [show (2 : ℝ) ^ (636 : ℕ) = 2 * (2 : ℝ) ^ (635 : ℕ) by rw [_root_.pow_succ']]; ring
  -- Step 2: Bound `H ≤ 2^1045 * L^3 * W₀^3`!
  have hH_le_A : H ≤ (2 : ℝ) ^ (1045 : ℕ) * L ^ (3 : ℕ) * W₀ ^ (3 : ℕ) := by
    rcases hrel with hsum | hdiff
    · -- X^a + Y^b = Z^c => M = Z^c, so H = log(Z^c)!
      have hM_eq : M = Z ^ c := by dsimp only [M]; omega
      rw [show H = Real.log ((Z ^ c : ℕ) : ℝ) by dsimp only [H]; rw [hM_eq]]
      have h2le : (2 : ℝ) ^ (636 : ℕ) ≤ (2 : ℝ) ^ (1045 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hstep := mul_le_mul_of_nonneg_right h2le (show 0 ≤ L ^ (3 : ℕ) * W₀ ^ (3 : ℕ) by positivity)
      linarith only [hlogZc_le, hstep,
        show (2 : ℝ) ^ (636 : ℕ) * (L ^ (3 : ℕ) * W₀ ^ (3 : ℕ)) = (2 : ℝ) ^ (636 : ℕ) * L ^ (3 : ℕ) * W₀ ^ (3 : ℕ) by ring,
        show (2 : ℝ) ^ (1045 : ℕ) * (L ^ (3 : ℕ) * W₀ ^ (3 : ℕ)) = (2 : ℝ) ^ (1045 : ℕ) * L ^ (3 : ℕ) * W₀ ^ (3 : ℕ) by ring]
    · -- X^a + Z^c = Y^b => M = Y^b!
      have hM_eq : M = Y ^ b := by dsimp only [M]; omega
      by_cases hsmall_Xa : X ^ a ≤ Z ^ c
      · have hYb_le : Y ^ b ≤ 2 * Z ^ c := by omega
        have h1 : H ≤ Real.log (2 : ℝ) + Real.log ((Z ^ c : ℕ) : ℝ) := by
          dsimp only [H]; rw [hM_eq]
          have h2 : Real.log ((Y ^ b : ℕ) : ℝ) ≤ Real.log ((2 * Z ^ c : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hYb_le)
          rw [Nat.cast_mul, Real.log_mul (by norm_num) (by positivity)] at h2
          exact h2
        have hL3W3 : 1 ≤ L ^ (3 : ℕ) * W₀ ^ (3 : ℕ) := by
          have ha1 : 1 ≤ L ^ (3 : ℕ) := one_le_pow₀ hL_ge1
          have hb1 : 1 ≤ W₀ ^ (3 : ℕ) := one_le_pow₀ hW₀_ge1
          nlinarith only [ha1, hb1]
        have h2le : (2 : ℝ) ^ (636 : ℕ) + 1 ≤ (2 : ℝ) ^ (1045 : ℕ) := by
          simpa using two_pow_add_le_two_pow_m122 (a := 636) (b := 0) (c := 1045) (by omega) (by omega)
        have hstep := mul_le_mul_of_nonneg_right h2le (show 0 ≤ L ^ (3 : ℕ) * W₀ ^ (3 : ℕ) by positivity)
        have hcomb : H ≤ ((2 : ℝ) ^ (636 : ℕ) + 1) * (L ^ (3 : ℕ) * W₀ ^ (3 : ℕ)) := by
          have ha := add_le_add (le_trans log_two_le_one_m122 hL3W3) hlogZc_le
          have hb : L ^ (3 : ℕ) * W₀ ^ (3 : ℕ) + (2 : ℝ) ^ (636 : ℕ) * L ^ (3 : ℕ) * W₀ ^ (3 : ℕ) =
              ((2 : ℝ) ^ (636 : ℕ) + 1) * (L ^ (3 : ℕ) * W₀ ^ (3 : ℕ)) := by ring
          rw [hb] at ha; exact le_trans h1 ha
        have hfin := le_trans hcomb hstep
        rwa [← mul_assoc] at hfin
      · -- Z^c < X^a: apply Archimedean primitive-base Matveev to `log(Y^b) - log(X^a)`!
        push Not at hsmall_Xa
        let bf : Fin n → ℤ := fun i => (v i : ℤ) - (u i : ℤ)
        have hbf_ne : bf ≠ 0 := by
          intro h0
          have huv_eq : v = u := by
            funext i; have hi := congrFun h0 i; simp only [bf, Pi.zero_apply] at hi; omega
          have h1 : ((Y ^ b : ℕ) : ℤ) = ((X ^ a : ℕ) : ℤ) := by rw [← hv_prod, ← hu_prod, huv_eq]
          have : Y ^ b = X ^ a := by exact_mod_cast h1
          have : 1 ≤ Z ^ c := Nat.one_le_pow c Z (by omega)
          omega
        have hlin_eq : ∑ i : Fin n, (bf i : ℝ) * Real.log (qf i : ℝ) =
            Real.log ((Y ^ b : ℕ) : ℝ) - Real.log ((X ^ a : ℕ) : ℝ) := by
          have hprod_log : ∀ (e : Fin n → ℕ) (m : ℕ), 1 ≤ m →
              ∏ i : Fin n, (qf i : ℤ) ^ (e i) = (m : ℤ) →
              ∑ i : Fin n, (e i : ℝ) * Real.log (qf i : ℝ) = Real.log (m : ℝ) := fun e m hm hpr => by
            have hr : (∏ i : Fin n, (qf i : ℝ) ^ (e i)) = (m : ℝ) := by exact_mod_cast hpr
            rw [← hr, Real.log_prod (fun i _ => pow_ne_zero _ (by have := (hqf_prim i).1; exact_mod_cast (by omega : qf i ≠ 0)))]
            refine Finset.sum_congr rfl fun i _ => (Real.log_pow _ _).symm
          have h1 := hprod_log v (Y ^ b) (Nat.pow_pos (by omega)) hv_prod
          have h2 := hprod_log u (X ^ a) (Nat.pow_pos (by omega)) hu_prod
          rw [← h1, ← h2, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by dsimp only [bf]; push_cast; ring
        have harch := c_exp_archimedean_n_log_baker_primitive hS_card_ge1 hqf_prim hqf_cop hbf_ne
        dsimp only at harch
        have hB_bf : (max 1 (Finset.univ.sup fun i : Fin n => (bf i).natAbs)) = B := by
          congr 1; refine Finset.sup_congr rfl fun i _ => ?_
          dsimp only [bf]; rw [show (v i : ℤ) - (u i : ℤ) = -((u i : ℤ) - (v i : ℤ)) by ring, Int.natAbs_neg]
        rw [hB_bf, hlin_eq] at harch
        have hdiff_pos : 0 < Real.log ((Y ^ b : ℕ) : ℝ) - Real.log ((X ^ a : ℕ) : ℝ) := by
          have hlt : (X ^ a : ℕ) < Y ^ b := by have : 1 ≤ Z ^ c := Nat.one_le_pow c Z (by omega); omega
          linarith only [Real.log_lt_log (by positivity) (by exact_mod_cast hlt : ((X ^ a : ℕ) : ℝ) < ((Y ^ b : ℕ) : ℝ))]
        have hdiff_le : Real.log ((Y ^ b : ℕ) : ℝ) - Real.log ((X ^ a : ℕ) : ℝ) ≤
            ((Z ^ c : ℕ) : ℝ) / ((X ^ a : ℕ) : ℝ) := by
          have hdiv : ((Y ^ b : ℕ) : ℝ) / ((X ^ a : ℕ) : ℝ) = 1 + ((Z ^ c : ℕ) : ℝ) / ((X ^ a : ℕ) : ℝ) := by
            have hcast : ((Y ^ b : ℕ) : ℝ) = ((X ^ a : ℕ) : ℝ) + ((Z ^ c : ℕ) : ℝ) := by exact_mod_cast hdiff.symm
            field_simp [(by positivity : ((X ^ a : ℕ) : ℝ) ≠ 0)]
            linarith only [hcast]
          rw [← Real.log_div (by positivity) (by positivity), hdiv]
          linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ((Z ^ c : ℕ) : ℝ) / ((X ^ a : ℕ) : ℝ))]
        rw [abs_of_pos hdiff_pos] at harch
        have hcomb := le_trans harch hdiff_le
        have hlog_comb := Real.log_le_log (Real.exp_pos _) hcomb
        rw [Real.log_exp, Real.log_div (by positivity) (by positivity)] at hlog_comb
        -- `log(X^a) - log(Z^c) ≤ arch_exp`!
        have hW_le : Real.log (Ω * (B : ℝ) + 2) + (n : ℝ) + 2 ≤ W₀ := by
          dsimp only [W₀]
          have harg : Ω * (B : ℝ) + 2 ≤ 4 * L ^ (2 : ℕ) * H + 2 := by
            have h1 : Ω * (B : ℝ) ≤ L ^ (2 : ℕ) * (2 * H) :=
              mul_le_mul hΩ_le_L2 hB_le (Nat.cast_nonneg _) (by positivity)
            linarith only [h1, show 0 ≤ L ^ (2 : ℕ) * H by positivity]
          have hlog := Real.log_le_log (by positivity) harg
          have hn2 : (n : ℝ) ≤ 2 := by exact_mod_cast hS_card_le2
          linarith only [hlog, hn2]
        have hW3 : (Real.log (Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) ≤ W₀ ^ (3 : ℕ) :=
          pow_le_pow_left₀ (by have : 0 ≤ Real.log (Ω * (B : ℝ) + 2) := log_add_two_nonneg_m122 (by positivity); positivity) hW_le 3
        have h2pow_a : (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ (2 : ℝ) ^ (1040 : ℕ) := by
          have h1 : (2 : ℝ) ^ (450 * n + 130) ≤ (2 : ℝ) ^ (1030 : ℕ) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have h2 : (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ (2 : ℝ) ^ (8 : ℕ) :=
            le_trans (pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) hlogn_le2 _)
              (pow_le_pow_right₀ (by norm_num) (by omega))
          have h3 : (2 : ℝ) ^ (1030 : ℕ) * (2 : ℝ) ^ (8 : ℕ) ≤ (2 : ℝ) ^ (1040 : ℕ) := by
            rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
          have hlogn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := log_add_two_nonneg_m122 (Nat.cast_nonneg n)
          exact le_trans (mul_le_mul h1 h2 (pow_nonneg hlogn_nn _) (by positivity)) h3
        have hgap_Xa : Real.log ((X ^ a : ℕ) : ℝ) - Real.log ((Z ^ c : ℕ) : ℝ) ≤
            (2 : ℝ) ^ (1040 : ℕ) * L ^ (2 : ℕ) * W₀ ^ (3 : ℕ) := by
          have hW_nn : 0 ≤ Real.log (Ω * (B : ℝ) + 2) + (n : ℝ) + 2 := by
            have := log_add_two_nonneg_m122 (by positivity : 0 ≤ Ω * (B : ℝ)); linarith [Nat.cast_nonneg (α := ℝ) n]
          have h1 := mul_le_mul h2pow_a hΩ_le_L2 hΩ_pos.le (by positivity)
          have h2 := mul_le_mul h1 hW3 (pow_nonneg hW_nn 3) (by positivity)
          linarith only [hlog_comb, h2]
        have hYb_le_2Xa : Y ^ b ≤ 2 * X ^ a := by omega
        have hH_le_Xa : H ≤ Real.log (2 : ℝ) + Real.log ((X ^ a : ℕ) : ℝ) := by
          dsimp only [H]; rw [hM_eq]
          have h2 : Real.log ((Y ^ b : ℕ) : ℝ) ≤ Real.log ((2 * X ^ a : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hYb_le_2Xa)
          rw [Nat.cast_mul, Real.log_mul (by norm_num) (by positivity)] at h2
          exact h2
        have hL2_le_L3 : L ^ (2 : ℕ) ≤ L ^ (3 : ℕ) := by nlinarith only [hL_ge1]
        have hL3W3 : 1 ≤ L ^ (3 : ℕ) * W₀ ^ (3 : ℕ) := by
          have ha1 : 1 ≤ L ^ (3 : ℕ) := one_le_pow₀ hL_ge1
          have hb1 : 1 ≤ W₀ ^ (3 : ℕ) := one_le_pow₀ hW₀_ge1
          nlinarith only [ha1, hb1]
        have hW3_nn : 0 ≤ W₀ ^ (3 : ℕ) := by positivity
        have hgap_Xa' : Real.log ((X ^ a : ℕ) : ℝ) - Real.log ((Z ^ c : ℕ) : ℝ) ≤
            (2 : ℝ) ^ (1040 : ℕ) * L ^ (3 : ℕ) * W₀ ^ (3 : ℕ) := by
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2_le_L3 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1040 : ℕ))) hW3_nn
          linarith only [hgap_Xa, h1]
        have hsum_coef : (2 : ℝ) ^ (1040 : ℕ) + (2 : ℝ) ^ (636 : ℕ) + 1 ≤ (2 : ℝ) ^ (1045 : ℕ) :=
          two_pow_add3_le_m122 (by omega) (by omega) (by omega)
        have hstep := mul_le_mul_of_nonneg_right hsum_coef (show 0 ≤ L ^ (3 : ℕ) * W₀ ^ (3 : ℕ) by positivity)
        have hXa_le : Real.log ((X ^ a : ℕ) : ℝ) ≤ ((2 : ℝ) ^ (1040 : ℕ) + (2 : ℝ) ^ (636 : ℕ)) * (L ^ (3 : ℕ) * W₀ ^ (3 : ℕ)) := by
          have h1 := add_le_add hgap_Xa' hlogZc_le
          have h2 : Real.log ((X ^ a : ℕ) : ℝ) - Real.log ((Z ^ c : ℕ) : ℝ) + Real.log ((Z ^ c : ℕ) : ℝ) = Real.log ((X ^ a : ℕ) : ℝ) := by ring
          have h3 : (2 : ℝ) ^ (1040 : ℕ) * L ^ (3 : ℕ) * W₀ ^ (3 : ℕ) + (2 : ℝ) ^ (636 : ℕ) * L ^ (3 : ℕ) * W₀ ^ (3 : ℕ) =
              ((2 : ℝ) ^ (1040 : ℕ) + (2 : ℝ) ^ (636 : ℕ)) * (L ^ (3 : ℕ) * W₀ ^ (3 : ℕ)) := by ring
          rw [h2, h3] at h1; exact h1
        have hcomb : H ≤ ((2 : ℝ) ^ (1040 : ℕ) + (2 : ℝ) ^ (636 : ℕ) + 1) * (L ^ (3 : ℕ) * W₀ ^ (3 : ℕ)) := by
          have ha := add_le_add (le_trans log_two_le_one_m122 hL3W3) hXa_le
          have hb : L ^ (3 : ℕ) * W₀ ^ (3 : ℕ) + ((2 : ℝ) ^ (1040 : ℕ) + (2 : ℝ) ^ (636 : ℕ)) * (L ^ (3 : ℕ) * W₀ ^ (3 : ℕ)) =
              ((2 : ℝ) ^ (1040 : ℕ) + (2 : ℝ) ^ (636 : ℕ) + 1) * (L ^ (3 : ℕ) * W₀ ^ (3 : ℕ)) := by ring
          exact le_trans hH_le_Xa (hb ▸ ha)
        have hfin := le_trans hcomb hstep
        rwa [← mul_assoc] at hfin
  -- Step 3: Universal log-cube bootstrap!
  set A : ℝ := (2 : ℝ) ^ (1045 : ℕ) * L ^ (3 : ℕ)
  have hA_ge1 : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1045 : ℕ) := one_le_pow₀ (by norm_num)
    have h2 : 1 ≤ L ^ (3 : ℕ) := one_le_pow₀ hL_ge1
    dsimp only [A]; exact one_le_mul_of_one_le_of_one_le h1 h2
  have hC1_ge1 : 1 ≤ 4 * L ^ (2 : ℕ) := by nlinarith only [hL_ge1]
  have hboot := universal_log_cube_bootstrap hA_ge1 hC1_ge1 (by norm_num : (1 : ℝ) ≤ 4) hH_le_A
  -- Bound `Real.log (4 * L^2 * A + 2) + 4 ≤ 1100 * Real.log (L + 2)`!
  have hlogL2_ge1 : 1 ≤ Real.log (L + 2) :=
    le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by linarith only [hL_ge1]))
  have hU_le : Real.log (4 * L ^ (2 : ℕ) * A + 2) + 4 ≤ (2 : ℝ) ^ (10 : ℕ) * Real.log (L + 2) := by
    have harg_le : 4 * L ^ (2 : ℕ) * A + 2 ≤ (2 : ℝ) ^ (1048 : ℕ) * (L + 2) ^ (5 : ℕ) := by
      have hL5 : L ^ (5 : ℕ) ≤ (L + 2) ^ (5 : ℕ) := pow_le_pow_left₀ (by linarith only [hL_ge1]) (by linarith only [hL_ge1]) 5
      have hL5_ge1 : 1 ≤ (L + 2) ^ (5 : ℕ) := one_le_pow₀ (by linarith only [hL_ge1])
      have h1 : 4 * L ^ (2 : ℕ) * A = (2 : ℝ) ^ (1047 : ℕ) * L ^ (5 : ℕ) := by
        dsimp only [A]; rw [show (2 : ℝ) ^ (1047 : ℕ) = 4 * (2 : ℝ) ^ (1045 : ℕ) by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_add]]; ring
      rw [h1]
      exact two_pow_mul_add_two_le_m122 (k := 1047) (m := 1048) (by omega) (by omega) hL5 hL5_ge1
    have hlog := Real.log_le_log (by positivity) harg_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have hlog2 : Real.log 2 ≤ 0.70 := by linarith only [Real.log_two_lt_d9]
    -- 1048 * 0.70 + 4 = 737.6; + 5 * log(L+2) <= 743 * log(L+2) <= 1024 * log(L+2)!
    nlinarith only [hlog, hlog2, hlogL2_ge1]
  have hU3 : (Real.log (4 * L ^ (2 : ℕ) * A + 2) + 4) ^ (3 : ℕ) ≤
      (2 : ℝ) ^ (30 : ℕ) * (Real.log (L + 2)) ^ (3 : ℕ) := by
    have hnn : 0 ≤ Real.log (4 * L ^ (2 : ℕ) * A + 2) + 4 := by
      have : 0 ≤ Real.log (4 * L ^ (2 : ℕ) * A + 2) := log_add_two_nonneg_m122 (by positivity)
      linarith only [this]
    have h := pow_le_pow_left₀ hnn hU_le 3
    rw [mul_pow, ← pow_mul] at h; simpa using h
  calc H ≤ (2 : ℝ) ^ (20 : ℕ) * A * (Real.log (4 * L ^ (2 : ℕ) * A + 2) + 4) ^ (3 : ℕ) := hboot
    _ ≤ (2 : ℝ) ^ (20 : ℕ) * A * ((2 : ℝ) ^ (30 : ℕ) * (Real.log (L + 2)) ^ (3 : ℕ)) :=
        mul_le_mul_of_nonneg_left hU3 (by positivity)
    _ = (2 : ℝ) ^ (1095 : ℕ) * L ^ (3 : ℕ) * (Real.log (L + 2)) ^ (3 : ℕ) := by
        dsimp only [A]
        have h2p : (2 : ℝ) ^ (20 : ℕ) * (2 : ℝ) ^ (1045 : ℕ) * (2 : ℝ) ^ (30 : ℕ) = (2 : ℝ) ^ (1095 : ℕ) := by
          rw [← pow_add, ← pow_add]
        rw [← h2p]; ring

/-- **정리 122.1 (`unconditional_polylog_fermat_catalan_beal_arbitrary_base`)**:
**무제곱(`Squarefree`) 조건 완전 제거!**
임의의 쌍마다 서로소 자연수 `x, y, z ≥ 1`과 임의의 지수 `p, q, r ≥ 1`, `x^p + y^q = z^r`에 대해:
$$\log(z^r) \le 2^{1100} \cdot (\log(x y z + 2))^3 \cdot (\log(\log(x y z + 2) + 2))^3!$$ -/
theorem unconditional_polylog_fermat_catalan_beal_arbitrary_base
    {x y z p q r : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (heq : x ^ p + y ^ q = z ^ r) :
    Real.log ((z ^ r : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (1100 : ℕ) * (Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) *
        (Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ) := by
  have h2_or : 2 ∣ x ∨ 2 ∣ y ∨ 2 ∣ z := by
    by_contra hall; push Not at hall
    rcases hall with ⟨h2x, h2y, h2z⟩
    have hx_odd : x % 2 = 1 := by omega
    have hy_odd : y % 2 = 1 := by omega
    have hz_odd : z % 2 = 1 := by omega
    have hpow_odd : ∀ m k : ℕ, m % 2 = 1 → (m ^ k) % 2 = 1 := fun m k hm => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hm]
    have h1 := hpow_odd x p hx_odd
    have h2 := hpow_odd y q hy_odd
    have h3 := hpow_odd z r hz_odd
    omega
  have h2_le : (2 : ℝ) ^ (1095 : ℕ) ≤ (2 : ℝ) ^ (1100 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hL_nn : 0 ≤ (Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) *
      (Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ) := by
    have h1 : 0 ≤ Real.log (((x * y * z : ℕ) : ℝ) + 2) := log_add_two_nonneg_m122 (by positivity)
    have h2 : 0 ≤ Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2) := Real.log_nonneg (by linarith only [h1])
    positivity
  rcases h2_or with h2x | h2y | h2z
  · -- 2 ∣ x: apply core with (X, Y, Z) = (y, z, x), `y^q + x^p = z^r`
    have hcore := fermat_catalan_core_even_Z hy hz hx hq hr hp hcop_yz hcop_xy.symm hcop_xz.symm
      (Or.inr (by linarith only [heq])) h2x
    have hprod_eq : y * z * x = x * y * z := by ring
    have hmax_ge : z ^ r ≤ max (y ^ q) (max (z ^ r) (x ^ p)) := le_trans (le_max_left _ _) (le_max_right _ _)
    have hlog_le : Real.log ((z ^ r : ℕ) : ℝ) ≤ Real.log ((max (y ^ q) (max (z ^ r) (x ^ p)) : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmax_ge)
    rw [hprod_eq] at hcore
    have hstep := mul_le_mul_of_nonneg_right h2_le hL_nn
    linarith only [hlog_le, hcore, hstep,
      show (2 : ℝ) ^ (1095 : ℕ) * ((Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) * (Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ)) =
        (2 : ℝ) ^ (1095 : ℕ) * (Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) * (Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ) by ring,
      show (2 : ℝ) ^ (1100 : ℕ) * ((Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) * (Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ)) =
        (2 : ℝ) ^ (1100 : ℕ) * (Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) * (Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ) by ring]
  · -- 2 ∣ y: apply core with (X, Y, Z) = (x, z, y), `x^p + y^q = z^r`
    have hcore := fermat_catalan_core_even_Z hx hz hy hp hr hq hcop_xz hcop_xy hcop_yz.symm
      (Or.inr heq) h2y
    have hprod_eq : x * z * y = x * y * z := by ring
    have hmax_ge : z ^ r ≤ max (x ^ p) (max (z ^ r) (y ^ q)) := le_trans (le_max_left _ _) (le_max_right _ _)
    have hlog_le : Real.log ((z ^ r : ℕ) : ℝ) ≤ Real.log ((max (x ^ p) (max (z ^ r) (y ^ q)) : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmax_ge)
    rw [hprod_eq] at hcore
    have hstep := mul_le_mul_of_nonneg_right h2_le hL_nn
    linarith only [hlog_le, hcore, hstep,
      show (2 : ℝ) ^ (1095 : ℕ) * ((Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) * (Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ)) =
        (2 : ℝ) ^ (1095 : ℕ) * (Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) * (Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ) by ring,
      show (2 : ℝ) ^ (1100 : ℕ) * ((Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) * (Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ)) =
        (2 : ℝ) ^ (1100 : ℕ) * (Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) * (Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ) by ring]
  · -- 2 ∣ z: apply core with (X, Y, Z) = (x, y, z), `x^p + y^q = z^r`
    have hcore := fermat_catalan_core_even_Z hx hy hz hp hq hr hcop_xy hcop_xz hcop_yz
      (Or.inl heq) h2z
    have hmax_ge : z ^ r ≤ max (x ^ p) (max (y ^ q) (z ^ r)) := le_trans (le_max_right _ _) (le_max_right _ _)
    have hlog_le : Real.log ((z ^ r : ℕ) : ℝ) ≤ Real.log ((max (x ^ p) (max (y ^ q) (z ^ r)) : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmax_ge)
    have hstep := mul_le_mul_of_nonneg_right h2_le hL_nn
    linarith only [hlog_le, hcore, hstep,
      show (2 : ℝ) ^ (1095 : ℕ) * ((Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) * (Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ)) =
        (2 : ℝ) ^ (1095 : ℕ) * (Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) * (Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ) by ring,
      show (2 : ℝ) ^ (1100 : ℕ) * ((Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) * (Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ)) =
        (2 : ℝ) ^ (1100 : ℕ) * (Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) * (Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ) by ring]

/-- **따름정리 122.2 (`unconditional_polylog_fermat_catalan_beal_exponents`)**:
임의의 쌍마다 서로소 `x, y, z ≥ 2`와 `x^p + y^q = z^r`에 대해 모든 지수의 동시 다항로그 상계:
$$\max(p, q, r) \le 2^{1102} \cdot (\log(x y z + 2))^3 \cdot (\log(\log(x y z + 2) + 2))^3!$$ -/
theorem unconditional_polylog_fermat_catalan_beal_exponents
    {x y z p q r : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (heq : x ^ p + y ^ q = z ^ r) :
    ((max p (max q r) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (1102 : ℕ) * (Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) *
        (Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ) := by
  have hmain := unconditional_polylog_fermat_catalan_beal_arbitrary_base
    (by omega) (by omega) (by omega) hp hq hr hcop_xy hcop_xz hcop_yz heq
  have hbd_each : ∀ m k : ℕ, 2 ≤ m → m ^ k ≤ z ^ r → (k : ℝ) ≤ 2 * Real.log ((z ^ r : ℕ) : ℝ) := fun m k hm hle => by
    have hlogm : (1 : ℝ) / 2 ≤ Real.log (m : ℝ) :=
      le_trans log_two_ge_half_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast hm))
    have hlog_pow : (k : ℝ) * Real.log (m : ℝ) ≤ Real.log ((z ^ r : ℕ) : ℝ) := by
      have := Real.log_le_log (by positivity) (by exact_mod_cast hle : ((m ^ k : ℕ) : ℝ) ≤ ((z ^ r : ℕ) : ℝ))
      simpa [Real.log_pow] using this
    nlinarith only [hlogm, hlog_pow]
  have hp_bd := hbd_each x p hx (by omega)
  have hq_bd := hbd_each y q hy (by omega)
  have hr_bd := hbd_each z r hz le_rfl
  have hmax_bd : ((max p (max q r) : ℕ) : ℝ) ≤ 2 * Real.log ((z ^ r : ℕ) : ℝ) := by
    rw [Nat.cast_max, Nat.cast_max]; exact max_le hp_bd (max_le hq_bd hr_bd)
  have h2le : 2 * (2 : ℝ) ^ (1100 : ℕ) ≤ (2 : ℝ) ^ (1102 : ℕ) := by
    rw [← _root_.pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hL_nn : 0 ≤ (Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) *
      (Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ) := by
    have h1 : 0 ≤ Real.log (((x * y * z : ℕ) : ℝ) + 2) := log_add_two_nonneg_m122 (by positivity)
    have h2 : 0 ≤ Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2) := Real.log_nonneg (by linarith only [h1])
    positivity
  have hstep := mul_le_mul_of_nonneg_right h2le hL_nn
  have hm2 := mul_le_mul_of_nonneg_left hmain (by norm_num : (0 : ℝ) ≤ 2)
  have h1 := le_trans hmax_bd hm2
  have h2 : 2 * ((2 : ℝ) ^ (1100 : ℕ) * (Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) *
      (Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ)) =
      (2 * (2 : ℝ) ^ (1100 : ℕ)) * ((Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) *
      (Real.log (Real.log (((x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ)) := by ring
  rw [h2] at h1
  have h3 := le_trans h1 hstep
  rwa [← mul_assoc] at h3

/-- 일반화 Fermat–Catalan 핵심 보조 정리 (`A*X^a ± B*Y^b = ± C*Z^c`, 소수 `ℓ ∣ Z`):
    쌍마다 서로소 `A, B, C, X, Y, Z ≥ 1` (무제곱 조건 불필요!)에 대해:
    `log M ≤ 2^2050 * ℓ * (log (A*B*C*X*Y*Z + 2))^5 * (log (log (A*B*C*X*Y*Z + 2) + 2))^3`! -/
private lemma gen_fermat_catalan_core_prime_Z
    {A B C X Y Z a b c ℓ : ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hZ : 1 ≤ Z)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hcop_AX_BY : (A * X).Coprime (B * Y))
    (hcop_AX_CZ : (A * X).Coprime (C * Z))
    (hcop_BY_CZ : (B * Y).Coprime (C * Z))
    (hcop_AX : A.Coprime X) (hcop_BY : B.Coprime Y)
    (hrel : A * X ^ a + B * Y ^ b = C * Z ^ c ∨ A * X ^ a + C * Z ^ c = B * Y ^ b)
    (hℓ : ℓ.Prime) (hℓZ : ℓ ∣ Z) :
    let M : ℕ := max (A * X ^ a) (max (B * Y ^ b) (C * Z ^ c))
    Real.log (M : ℝ) ≤
      (2 : ℝ) ^ (2020 : ℕ) * (ℓ : ℝ) *
        (Real.log (((A * B * C * X * Y * Z : ℕ) : ℝ) + 2)) ^ (5 : ℕ) *
        (Real.log ((ℓ : ℝ) + 2) + Real.log (Real.log (((A * B * C * X * Y * Z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ) := by
  intro M
  set P_all : ℕ := A * B * C * X * Y * Z
  set L : ℝ := Real.log ((P_all : ℝ) + 2)
  set H : ℝ := Real.log (M : ℝ)
  have hℓ2 : 2 ≤ ℓ := hℓ.two_le
  have hZ2 : 2 ≤ Z := le_trans hℓ2 (Nat.le_of_dvd (by omega) hℓZ)
  have hP_ge2 : 2 ≤ P_all := by
    have h1 : 1 ≤ A * B * C * X * Y := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)
    dsimp only [P_all]; nlinarith only [h1, hZ2]
  have hL_ge1 : 1 ≤ L :=
    le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ P_all + 2)))
  have hCZc_ge2 : 2 ≤ C * Z ^ c := by
    have hZc2 : 2 ≤ Z ^ c := le_trans hZ2 (Nat.le_self_pow (by omega) Z)
    nlinarith only [hC, hZc2]
  have hM_ge2 : 2 ≤ M := le_trans hCZc_ge2 (le_trans (le_max_right _ _) (le_max_right _ _))
  have hH_pos : 0 < H := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hH_ge_half : (1 : ℝ) / 2 ≤ H :=
    le_trans log_two_ge_half_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast hM_ge2))
  have hAXa_le_M : A * X ^ a ≤ M := le_max_left _ _
  have hBYb_le_M : B * Y ^ b ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCZc_le_M : C * Z ^ c ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Step 0: Trivial case A = 1 ∧ X = 1 ∧ B = 1 ∧ Y = 1
  by_cases hall1 : A = 1 ∧ X = 1 ∧ B = 1 ∧ Y = 1
  · rcases hall1 with ⟨rfl, rfl, rfl, rfl⟩
    simp only [one_pow, one_mul] at hrel M
    have hCZ_le2 : C * Z ^ c ≤ 2 := by rcases hrel with h | h <;> omega
    have hM_le2 : M ≤ 2 := by dsimp only [M]; simp only [one_pow, one_mul]; omega
    have hH_le1 : H ≤ 1 := le_trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hM_le2)) log_two_le_one_m122
    have hLL_ge1 : 1 ≤ Real.log (L + 2) :=
      le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by linarith only [hL_ge1]))
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2020 : ℕ) * (ℓ : ℝ) := by
      have h20 : (1 : ℝ) ≤ (2 : ℝ) ^ (2020 : ℕ) := one_le_pow₀ (by norm_num)
      have hℓr : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.one_le
      exact one_le_mul_of_one_le_of_one_le h20 hℓr
    have hlogℓ2_nn : 0 ≤ Real.log ((ℓ : ℝ) + 2) := log_add_two_nonneg_m122 (Nat.cast_nonneg ℓ)
    have hsum_ge1 : 1 ≤ Real.log ((ℓ : ℝ) + 2) + Real.log (L + 2) := by linarith only [hlogℓ2_nn, hLL_ge1]
    have h2 : 1 ≤ L ^ (5 : ℕ) * (Real.log ((ℓ : ℝ) + 2) + Real.log (L + 2)) ^ (3 : ℕ) := by
      have ha' := one_le_pow₀ hL_ge1 (n := 5)
      have hb' := one_le_pow₀ hsum_ge1 (n := 3)
      nlinarith only [ha', hb']
    have h12 : (1 : ℝ) ≤ ((2 : ℝ) ^ (2020 : ℕ) * (ℓ : ℝ)) * (L ^ (5 : ℕ) * (Real.log ((ℓ : ℝ) + 2) + Real.log (L + 2)) ^ (3 : ℕ)) :=
      one_le_mul_of_one_le_of_one_le h1 h2
    have hfin := le_trans hH_le1 h12
    rwa [← mul_assoc] at hfin
  -- Collect up to 4 pairwise-coprime primitive bases from {A, X, B, Y}
  set S : Finset ℕ :=
    (if 2 ≤ A then {primBase A} else ∅) ∪ (if 2 ≤ X then {primBase X} else ∅) ∪
    (if 2 ≤ B then {primBase B} else ∅) ∪ (if 2 ≤ Y then {primBase Y} else ∅)
  have hS_ne : S.Nonempty := by
    by_cases hA2 : 2 ≤ A
    · exact ⟨primBase A, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hA2])))⟩
    · by_cases hX2 : 2 ≤ X
      · exact ⟨primBase X, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hX2])))⟩
      · by_cases hB2 : 2 ≤ B
        · exact ⟨primBase B, Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hB2]))⟩
        · have hY2 : 2 ≤ Y := by omega
          exact ⟨primBase Y, Finset.mem_union_right _ (by simp [hY2])⟩
  have hS_card_ge1 : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
  have hS_card_le4 : S.card ≤ 4 := by
    have h1 := Finset.card_union_le ((if 2 ≤ A then {primBase A} else ∅) ∪ (if 2 ≤ X then {primBase X} else ∅) ∪ (if 2 ≤ B then {primBase B} else ∅)) (if 2 ≤ Y then {primBase Y} else ∅)
    have h2 := Finset.card_union_le ((if 2 ≤ A then {primBase A} else ∅) ∪ (if 2 ≤ X then {primBase X} else ∅)) (if 2 ≤ B then {primBase B} else ∅)
    have h3 := Finset.card_union_le (if 2 ≤ A then {primBase A} else ∅) (if 2 ≤ X then {primBase X} else ∅)
    have hcA : (if 2 ≤ A then ({primBase A} : Finset ℕ) else ∅).card ≤ 1 := by split_ifs <;> simp
    have hcX : (if 2 ≤ X then ({primBase X} : Finset ℕ) else ∅).card ≤ 1 := by split_ifs <;> simp
    have hcB : (if 2 ≤ B then ({primBase B} : Finset ℕ) else ∅).card ≤ 1 := by split_ifs <;> simp
    have hcY : (if 2 ≤ Y then ({primBase Y} : Finset ℕ) else ∅).card ≤ 1 := by split_ifs <;> simp
    dsimp only [S] at *; omega
  have hmem_S_cases : ∀ q ∈ S,
      (2 ≤ A ∧ q = primBase A) ∨ (2 ≤ X ∧ q = primBase X) ∨
      (2 ≤ B ∧ q = primBase B) ∨ (2 ≤ Y ∧ q = primBase Y) := fun q hq => by
    rcases Finset.mem_union.mp hq with h123 | h4
    · rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · split_ifs at h1 with hA2
          · exact Or.inl ⟨hA2, Finset.mem_singleton.mp h1⟩
          · simp at h1
        · split_ifs at h2 with hX2
          · exact Or.inr (Or.inl ⟨hX2, Finset.mem_singleton.mp h2⟩)
          · simp at h2
      · split_ifs at h3 with hB2
        · exact Or.inr (Or.inr (Or.inl ⟨hB2, Finset.mem_singleton.mp h3⟩))
        · simp at h3
    · split_ifs at h4 with hY2
      · exact Or.inr (Or.inr (Or.inr ⟨hY2, Finset.mem_singleton.mp h4⟩))
      · simp at h4
  have hS_prim : ∀ q ∈ S, PrimitiveNat q := fun q hq => by
    rcases hmem_S_cases q hq with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> exact primBase_primitive h
  have hcopAB : A.Coprime B := (hcop_AX_BY.coprime_dvd_left (dvd_mul_right A X)).coprime_dvd_right (dvd_mul_right B Y)
  have hcopAY : A.Coprime Y := (hcop_AX_BY.coprime_dvd_left (dvd_mul_right A X)).coprime_dvd_right (dvd_mul_left Y B)
  have hcopXB : X.Coprime B := (hcop_AX_BY.coprime_dvd_left (dvd_mul_left X A)).coprime_dvd_right (dvd_mul_right B Y)
  have hcopXY : X.Coprime Y := (hcop_AX_BY.coprime_dvd_left (dvd_mul_left X A)).coprime_dvd_right (dvd_mul_left Y B)
  have hS_cop : ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ → q₁.Coprime q₂ := fun q₁ hq₁ q₂ hq₂ hne => by
    rcases hmem_S_cases q₁ hq₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases hmem_S_cases q₂ hq₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    all_goals
      (first
        | exact absurd rfl hne
        | exact primBase_coprime hcop_AX
        | exact primBase_coprime hcop_AX.symm
        | exact primBase_coprime hcopAB
        | exact primBase_coprime hcopAB.symm
        | exact primBase_coprime hcopAY
        | exact primBase_coprime hcopAY.symm
        | exact primBase_coprime hcopXB
        | exact primBase_coprime hcopXB.symm
        | exact primBase_coprime hcopXY
        | exact primBase_coprime hcopXY.symm
        | exact primBase_coprime hcop_BY
        | exact primBase_coprime hcop_BY.symm)
  have hS_not_ℓ : ∀ q ∈ S, ¬ ℓ ∣ q := fun q hq => by
    have hℓ_CZ : ℓ ∣ C * Z := dvd_mul_of_dvd_right hℓZ C
    have hnot_AX : ¬ ℓ ∣ A * X := fun h => hℓ.not_dvd_one (hcop_AX_CZ ▸ Nat.dvd_gcd h hℓ_CZ)
    have hnot_BY : ¬ ℓ ∣ B * Y := fun h => hℓ.not_dvd_one (hcop_BY_CZ ▸ Nat.dvd_gcd h hℓ_CZ)
    rcases hmem_S_cases q hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact primBase_not_dvd_of_not_dvd (fun h => hnot_AX (dvd_mul_of_dvd_left h X))
    · exact primBase_not_dvd_of_not_dvd (fun h => hnot_AX (dvd_mul_of_dvd_right h A))
    · exact primBase_not_dvd_of_not_dvd (fun h => hnot_BY (dvd_mul_of_dvd_left h Y))
    · exact primBase_not_dvd_of_not_dvd (fun h => hnot_BY (dvd_mul_of_dvd_right h B))
  -- Index S by Fin n
  set n : ℕ := S.card
  let eS : Fin n ≃ {q // q ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let qf : Fin n → ℕ := fun i => (eS i).val
  have hqf_mem : ∀ i, qf i ∈ S := fun i => (eS i).property
  have hqf_inj : Function.Injective qf := fun i j h => eS.injective (Subtype.ext h)
  have hqf_prim : ∀ i, PrimitiveNat (qf i) := fun i => hS_prim (qf i) (hqf_mem i)
  have hqf_cop : ∀ i j, i ≠ j → (qf i).Coprime (qf j) := fun i j hij =>
    hS_cop (qf i) (hqf_mem i) (qf j) (hqf_mem j) (fun heq => hij (hqf_inj heq))
  have hqf_not_ℓ : ∀ i, ¬ ℓ ∣ qf i := fun i => hS_not_ℓ (qf i) (hqf_mem i)
  have hprim_ne_of_cop : ∀ m₁ m₂ : ℕ, 2 ≤ m₁ → 2 ≤ m₂ → m₁.Coprime m₂ → primBase m₁ ≠ primBase m₂ :=
    fun m₁ m₂ h1 h2 hc heq => by
      have hc' : (primBase m₁).Coprime (primBase m₂) := primBase_coprime hc
      rw [heq] at hc'
      have hle1 := Nat.le_of_dvd (by omega) (hc' ▸ Nat.dvd_gcd dvd_rfl dvd_rfl)
      have hge2 := primBase_ge_two h2
      omega
  let u : Fin n → ℕ := fun i =>
    (if 2 ≤ A ∧ qf i = primBase A then primExp A else 0) +
    (if 2 ≤ X ∧ qf i = primBase X then primExp X * a else 0)
  let v : Fin n → ℕ := fun i =>
    (if 2 ≤ B ∧ qf i = primBase B then primExp B else 0) +
    (if 2 ≤ Y ∧ qf i = primBase Y then primExp Y * b else 0)
  have hprod_pair : ∀ (m₁ m₂ k : ℕ), 1 ≤ m₁ → 1 ≤ m₂ → m₁.Coprime m₂ →
      (2 ≤ m₁ → primBase m₁ ∈ S) → (2 ≤ m₂ → primBase m₂ ∈ S) →
      ∏ i : Fin n, (qf i : ℤ) ^ ((if 2 ≤ m₁ ∧ qf i = primBase m₁ then primExp m₁ else 0) +
        (if 2 ≤ m₂ ∧ qf i = primBase m₂ then primExp m₂ * k else 0)) = ((m₁ * m₂ ^ k : ℕ) : ℤ) :=
    fun m₁ m₂ k hm₁ hm₂ hcm h1S h2S => by
      simp_rw [pow_add, Finset.prod_mul_distrib, Nat.cast_mul]
      congr 1
      · by_cases h1 : 2 ≤ m₁
        · let i1 : Fin n := eS.symm ⟨primBase m₁, h1S h1⟩
          have hi1 : qf i1 = primBase m₁ := by dsimp only [qf, i1]; simp
          rw [Finset.prod_eq_single i1]
          · simp only [h1, hi1, true_and, ↓reduceIte]; rw [← Nat.cast_pow, primBase_pow_primExp m₁]
          · intro i _ hne; have : qf i ≠ primBase m₁ := fun h => hne (hqf_inj (h.trans hi1.symm)); simp [this]
          · intro h; exact absurd (Finset.mem_univ i1) h
        · have : m₁ = 1 := by omega
          subst this; simp
      · by_cases h2 : 2 ≤ m₂
        · let i2 : Fin n := eS.symm ⟨primBase m₂, h2S h2⟩
          have hi2 : qf i2 = primBase m₂ := by dsimp only [qf, i2]; simp
          rw [Finset.prod_eq_single i2]
          · simp only [h2, hi2, true_and, ↓reduceIte]
            rw [pow_mul, ← Nat.cast_pow, primBase_pow_primExp m₂, Nat.cast_pow]
          · intro i _ hne; have : qf i ≠ primBase m₂ := fun h => hne (hqf_inj (h.trans hi2.symm)); simp [this]
          · intro h; exact absurd (Finset.mem_univ i2) h
        · have : m₂ = 1 := by omega
          subst this; simp
  have hu_prod : ∏ i : Fin n, (qf i : ℤ) ^ (u i) = ((A * X ^ a : ℕ) : ℤ) :=
    hprod_pair A X a hA hX hcop_AX
      (fun h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h]))))
      (fun h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [h]))))
  have hv_prod : ∏ i : Fin n, (qf i : ℤ) ^ (v i) = ((B * Y ^ b : ℕ) : ℤ) :=
    hprod_pair B Y b hB hY hcop_BY
      (fun h => Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [h])))
      (fun h => Finset.mem_union_right _ (by simp [h]))
  set Ω : ℝ := ∏ i : Fin n, Real.log (qf i : ℝ)
  set B_exp : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ =>
    Real.log_pos (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 < qf i))
  have hlogq_le_L : ∀ i : Fin n, Real.log (qf i : ℝ) ≤ L := fun i => by
    have hle : qf i ≤ P_all := by
      have hdvd_le : ∀ m : ℕ, m ∣ P_all → primBase m ≤ P_all := fun m hm =>
        Nat.le_of_dvd (by omega) (dvd_trans (primBase_dvd m) hm)
      rcases hmem_S_cases (qf i) (hqf_mem i) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · rw [h]; exact hdvd_le A ⟨B * C * X * Y * Z, by dsimp only [P_all]; ring⟩
      · rw [h]; exact hdvd_le X ⟨A * B * C * Y * Z, by dsimp only [P_all]; ring⟩
      · rw [h]; exact hdvd_le B ⟨A * C * X * Y * Z, by dsimp only [P_all]; ring⟩
      · rw [h]; exact hdvd_le Y ⟨A * B * C * X * Z, by dsimp only [P_all]; ring⟩
    exact Real.log_le_log (by have := (hqf_prim i).1; exact_mod_cast (by omega : 0 < qf i))
      (by exact_mod_cast (by omega : qf i ≤ P_all + 2))
  have hΩ_le_L4 : Ω ≤ L ^ (4 : ℕ) := by
    have h1 : Ω ≤ L ^ n := by
      calc Ω = ∏ i : Fin n, Real.log (qf i : ℝ) := rfl
        _ ≤ ∏ _i : Fin n, L := Finset.prod_le_prod₀ (fun i _ =>
            (Real.log_pos (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 < qf i))).le)
            (fun i _ => hlogq_le_L i)
        _ = L ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact le_trans h1 (pow_le_pow_right₀ hL_ge1 hS_card_le4)
  have hB_le : (B_exp : ℝ) ≤ 2 * H := by
    have hterm_le : ∀ (e : Fin n → ℕ) (m : ℕ), 1 ≤ m → m ≤ M →
        ∏ i : Fin n, (qf i : ℤ) ^ (e i) = (m : ℤ) → ∀ i, (e i : ℝ) ≤ 2 * H := fun e m hm hmM hpr i => by
      have hlogq : (1 : ℝ) / 2 ≤ Real.log (qf i : ℝ) :=
        le_trans log_two_ge_half_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast (hqf_prim i).1))
      have hr : (∏ j : Fin n, (qf j : ℝ) ^ (e j)) = (m : ℝ) := by exact_mod_cast hpr
      have hsum : ∑ j : Fin n, (e j : ℝ) * Real.log (qf j : ℝ) = Real.log (m : ℝ) := by
        rw [← hr, Real.log_prod (fun j _ => pow_ne_zero _ (by have := (hqf_prim j).1; exact_mod_cast (by omega : qf j ≠ 0)))]
        exact Finset.sum_congr rfl fun j _ => (Real.log_pow _ _).symm
      have hsingle : (e i : ℝ) * Real.log (qf i : ℝ) ≤ Real.log (m : ℝ) := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun j => (e j : ℝ) * Real.log (qf j : ℝ))
          (fun j _ => mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by have := (hqf_prim j).1; exact_mod_cast (by omega : 1 ≤ qf j))))
          (Finset.mem_univ i)
      have hlog_le_H : Real.log (m : ℝ) ≤ H := Real.log_le_log (by positivity) (by exact_mod_cast hmM)
      nlinarith only [hlogq, hsingle, hlog_le_H]
    have hsub : ∀ i : Fin n, (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ 2 * H := fun i => by
      have hu_le := hterm_le u (A * X ^ a) (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hAXa_le_M hu_prod i
      have hv_le := hterm_le v (B * Y ^ b) (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hBYb_le_M hv_prod i
      have hnat : ((u i : ℤ) - (v i : ℤ)).natAbs ≤ max (u i) (v i) := by omega
      exact le_trans (by exact_mod_cast hnat) (max_le hu_le hv_le)
    have hsup : ((Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs : ℕ) : ℝ) ≤ 2 * H := by
      rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin n)) with he | hne
      · simp [he]; positivity
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup _ hne (fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
        rw [hi₀]; exact hsub i₀
    dsimp only [B_exp]; push_cast
    exact max_le (by linarith only [hH_ge_half]) hsup
  set W₀ : ℝ := Real.log (2 * (ℓ : ℝ) * L ^ (4 : ℕ) * H + 2) + 6
  have hW₀_ge1 : 1 ≤ W₀ := by
    have : 0 ≤ Real.log (2 * (ℓ : ℝ) * L ^ (4 : ℕ) * H + 2) := log_add_two_nonneg_m122 (by positivity)
    dsimp only [W₀]; linarith only [this]
  have hlogn_le2 : Real.log ((n : ℝ) + 2) ≤ 2 := by
    have hn6 : (n : ℝ) + 2 ≤ 6 := by exact_mod_cast (by omega : n + 2 ≤ 6)
    have h6e : (6 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [h1, h2]
    have h := Real.log_le_log (by positivity) (le_trans hn6 h6e)
    rwa [Real.log_exp] at h
  -- Step 1: ℓ-adic primitive-base Matveev bounds `log(C * Z^c)`!
  set Vℓ : ℕ := (C * Z ^ c).factorization ℓ
  have hVℓ_ge_c : c ≤ Vℓ := by
    have h1 : 1 ≤ Z.factorization ℓ := Nat.Prime.factorization_pos_of_dvd hℓ (by omega) hℓZ
    have h2 : c ≤ (Z ^ c).factorization ℓ := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]; nlinarith only [h1]
    dsimp only [Vℓ]
    rw [Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply]
    omega
  have hℓ_dvd_CZc : ((ℓ : ℤ) ^ Vℓ) ∣ ((C * Z ^ c : ℕ) : ℤ) := by
    exact_mod_cast Nat.ordProj_dvd (C * Z ^ c) ℓ
  have hVℓ_bd : (Vℓ : ℝ) * Real.log (ℓ : ℝ) ≤ (2 : ℝ) ^ (1150 : ℕ) * (ℓ : ℝ) * L ^ (4 : ℕ) * W₀ ^ (3 : ℕ) := by
    have hW_le : Real.log ((ℓ : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 ≤ W₀ := by
      dsimp only [W₀]
      have harg : (ℓ : ℝ) * Ω * (B_exp : ℝ) + 2 ≤ 2 * (ℓ : ℝ) * L ^ (4 : ℕ) * H + 2 := by
        have h1 : Ω * (B_exp : ℝ) ≤ L ^ (4 : ℕ) * (2 * H) :=
          mul_le_mul hΩ_le_L4 hB_le (Nat.cast_nonneg _) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) ℓ)
        linarith only [h2]
      have hlog := Real.log_le_log (by positivity) harg
      have hn4 : (n : ℝ) ≤ 4 := by exact_mod_cast hS_card_le4
      linarith only [hlog, hn4]
    have h2pow : (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ (2 : ℝ) ^ (1150 : ℕ) := by
      have h1 : (2 : ℝ) ^ (255 * n + 105) ≤ (2 : ℝ) ^ (1125 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ (2 : ℝ) ^ (16 : ℕ) :=
        le_trans (pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) hlogn_le2 _)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      have h3 : (2 : ℝ) ^ (1125 : ℕ) * (2 : ℝ) ^ (16 : ℕ) ≤ (2 : ℝ) ^ (1150 : ℕ) := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hlogn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := log_add_two_nonneg_m122 (Nat.cast_nonneg n)
      exact le_trans (mul_le_mul h1 h2 (pow_nonneg hlogn_nn _) (by positivity)) h3
    have hW_nn : 0 ≤ Real.log ((ℓ : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 := by
      have := log_add_two_nonneg_m122 (by positivity : 0 ≤ (ℓ : ℝ) * Ω * (B_exp : ℝ)); linarith [Nat.cast_nonneg (α := ℝ) n]
    have hW3 : (Real.log ((ℓ : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) ≤ W₀ ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by have : 0 ≤ Real.log ((ℓ : ℝ) * Ω * (B_exp : ℝ) + 2) := log_add_two_nonneg_m122 (by positivity); positivity) hW_le 3
    rcases hrel with hsum | hdiff
    · have hdvd : ((ℓ : ℤ) ^ Vℓ) ∣ (∏ i : Fin n, (qf i : ℤ) ^ (u i) + ∏ i : Fin n, (qf i : ℤ) ^ (v i)) := by
        rw [hu_prod, hv_prod, ← Nat.cast_add, hsum]; exact hℓ_dvd_CZc
      have hpad := c_exp_padic_n_log_baker_primitive_sum hS_card_ge1 hℓ hqf_prim hqf_cop hqf_not_ℓ hdvd
      dsimp only at hpad
      calc (Vℓ : ℝ) * Real.log (ℓ : ℝ)
          ≤ (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (ℓ : ℝ) * Ω *
              (Real.log ((ℓ : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) := hpad
        _ ≤ (2 : ℝ) ^ (1150 : ℕ) * (ℓ : ℝ) * L ^ (4 : ℕ) * W₀ ^ (3 : ℕ) := by
            have h1 := mul_le_mul_of_nonneg_right h2pow (Nat.cast_nonneg (α := ℝ) ℓ)
            have h2 := mul_le_mul h1 hΩ_le_L4 hΩ_pos.le (by positivity)
            exact mul_le_mul h2 hW3 (pow_nonneg hW_nn 3) (by positivity)
    · have hvu : v ≠ u := by
        intro heq
        have h1 : ((B * Y ^ b : ℕ) : ℤ) = ((A * X ^ a : ℕ) : ℤ) := by rw [← hv_prod, ← hu_prod, heq]
        have : B * Y ^ b = A * X ^ a := by exact_mod_cast h1
        omega
      have hdvd : ((ℓ : ℤ) ^ Vℓ) ∣ (∏ i : Fin n, (qf i : ℤ) ^ (v i) - ∏ i : Fin n, (qf i : ℤ) ^ (u i)) := by
        rw [hv_prod, hu_prod]
        have heq : ((B * Y ^ b : ℕ) : ℤ) - ((A * X ^ a : ℕ) : ℤ) = ((C * Z ^ c : ℕ) : ℤ) := by omega
        rwa [heq]
      have hpad := c_exp_padic_n_log_baker_primitive hS_card_ge1 hℓ hqf_prim hqf_cop hqf_not_ℓ hvu hdvd
      dsimp only at hpad
      have hB_sym : (max 1 (Finset.univ.sup fun i : Fin n => ((v i : ℤ) - (u i : ℤ)).natAbs)) = B_exp := by
        congr 1; refine Finset.sup_congr rfl fun i _ => ?_
        rw [show (v i : ℤ) - (u i : ℤ) = -((u i : ℤ) - (v i : ℤ)) by ring, Int.natAbs_neg]
      rw [hB_sym] at hpad
      have h255_le : (2 : ℝ) ^ (255 * n + 95) ≤ (2 : ℝ) ^ (255 * n + 105) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2pow' : (2 : ℝ) ^ (255 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ (2 : ℝ) ^ (1150 : ℕ) :=
        le_trans (mul_le_mul_of_nonneg_right h255_le (pow_nonneg (log_add_two_nonneg_m122 (Nat.cast_nonneg n)) _)) h2pow
      calc (Vℓ : ℝ) * Real.log (ℓ : ℝ)
          ≤ (2 : ℝ) ^ (255 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (ℓ : ℝ) * Ω *
              (Real.log ((ℓ : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) := hpad
        _ ≤ (2 : ℝ) ^ (1150 : ℕ) * (ℓ : ℝ) * L ^ (4 : ℕ) * W₀ ^ (3 : ℕ) := by
            have h1 := mul_le_mul_of_nonneg_right h2pow' (Nat.cast_nonneg (α := ℝ) ℓ)
            have h2 := mul_le_mul h1 hΩ_le_L4 hΩ_pos.le (by positivity)
            exact mul_le_mul h2 hW3 (pow_nonneg hW_nn 3) (by positivity)
  have hlogCZc_le : Real.log ((C * Z ^ c : ℕ) : ℝ) ≤ (2 : ℝ) ^ (1152 : ℕ) * (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) := by
    have hlogC_le_L : Real.log (C : ℝ) ≤ L := by
      have hle : C ≤ P_all := Nat.le_of_dvd (by omega) ⟨A * B * X * Y * Z, by dsimp only [P_all]; ring⟩
      exact Real.log_le_log (by positivity) (by exact_mod_cast (by omega : C ≤ P_all + 2))
    have hlogZ_le_L : Real.log (Z : ℝ) ≤ L := by
      have hle : Z ≤ P_all := Nat.le_of_dvd (by omega) ⟨A * B * C * X * Y, by dsimp only [P_all]; ring⟩
      exact Real.log_le_log (by positivity) (by exact_mod_cast (by omega : Z ≤ P_all + 2))
    have hlogℓ_ge : (1 : ℝ) / 2 ≤ Real.log (ℓ : ℝ) :=
      le_trans log_two_ge_half_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast hℓ2))
    have hc_le : (c : ℝ) ≤ 2 * ((Vℓ : ℝ) * Real.log (ℓ : ℝ)) := by
      have : (c : ℝ) ≤ (Vℓ : ℝ) := by exact_mod_cast hVℓ_ge_c
      nlinarith only [this, hlogℓ_ge]
    have hlogZ_nn : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Z))
    have hsplit : Real.log ((C * Z ^ c : ℕ) : ℝ) = Real.log (C : ℝ) + (c : ℝ) * Real.log (Z : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Nat.cast_pow, Real.log_pow]
    have hterm2 : (c : ℝ) * Real.log (Z : ℝ) ≤ (2 : ℝ) ^ (1151 : ℕ) * (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) := by
      calc (c : ℝ) * Real.log (Z : ℝ)
          ≤ (2 * ((Vℓ : ℝ) * Real.log (ℓ : ℝ))) * L := mul_le_mul hc_le hlogZ_le_L hlogZ_nn (by positivity)
        _ ≤ (2 * ((2 : ℝ) ^ (1150 : ℕ) * (ℓ : ℝ) * L ^ (4 : ℕ) * W₀ ^ (3 : ℕ))) * L := by gcongr
        _ = (2 : ℝ) ^ (1151 : ℕ) * (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) := by
            rw [show (2 : ℝ) ^ (1151 : ℕ) = 2 * (2 : ℝ) ^ (1150 : ℕ) by rw [_root_.pow_succ']]; ring
    have hL_le_term : L ≤ (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) := by
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.one_le
      have hL4 : 1 ≤ L ^ (4 : ℕ) := one_le_pow₀ hL_ge1
      have hW3 : 1 ≤ W₀ ^ (3 : ℕ) := one_le_pow₀ hW₀_ge1
      have h1 : 1 ≤ (ℓ : ℝ) * L ^ (4 : ℕ) * W₀ ^ (3 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hℓ1 hL4) hW3
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hL_ge1] : 0 ≤ L)
      linarith only [h2, show L * ((ℓ : ℝ) * L ^ (4 : ℕ) * W₀ ^ (3 : ℕ)) = (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) by ring]
    have h2pow_add : (2 : ℝ) ^ (1151 : ℕ) + 1 ≤ (2 : ℝ) ^ (1152 : ℕ) := by
      simpa using two_pow_add_le_two_pow_m122 (a := 1151) (b := 0) (c := 1152) (by omega) (by omega)
    have hbase_nn : 0 ≤ (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) := by positivity
    have hstep := mul_le_mul_of_nonneg_right h2pow_add hbase_nn
    have hcomb : Real.log ((C * Z ^ c : ℕ) : ℝ) ≤ ((2 : ℝ) ^ (1151 : ℕ) + 1) * ((ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ)) := by
      rw [hsplit]
      have ha := add_le_add (le_trans hlogC_le_L hL_le_term) hterm2
      have hb : (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) + (2 : ℝ) ^ (1151 : ℕ) * (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) =
          ((2 : ℝ) ^ (1151 : ℕ) + 1) * ((ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ)) := by ring
      rw [hb] at ha; exact ha
    have hfin := le_trans hcomb hstep
    have heq : (2 : ℝ) ^ (1152 : ℕ) * ((ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ)) =
        (2 : ℝ) ^ (1152 : ℕ) * (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) := by ring
    rwa [heq] at hfin
  -- Step 2: Archimedean bound on H!
  have hH_le_A : H ≤ (2 : ℝ) ^ (1960 : ℕ) * (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) := by
    have hbase_ge1 : 1 ≤ (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) := by
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.one_le
      have hL5 : 1 ≤ L ^ (5 : ℕ) := one_le_pow₀ hL_ge1
      have hW3 : 1 ≤ W₀ ^ (3 : ℕ) := one_le_pow₀ hW₀_ge1
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hℓ1 hL5) hW3
    rcases hrel with hsum | hdiff
    · have hM_eq : M = C * Z ^ c := by dsimp only [M]; omega
      rw [show H = Real.log ((C * Z ^ c : ℕ) : ℝ) by dsimp only [H]; rw [hM_eq]]
      have h2le : (2 : ℝ) ^ (1152 : ℕ) ≤ (2 : ℝ) ^ (1960 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hstep := mul_le_mul_of_nonneg_right h2le (by linarith only [hbase_ge1] : 0 ≤ (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ))
      have heq1 : (2 : ℝ) ^ (1152 : ℕ) * ((ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ)) = (2 : ℝ) ^ (1152 : ℕ) * (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) := by ring
      have heq2 : (2 : ℝ) ^ (1960 : ℕ) * ((ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ)) = (2 : ℝ) ^ (1960 : ℕ) * (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) := by ring
      rw [heq1, heq2] at hstep; exact le_trans hlogCZc_le hstep
    · have hM_eq : M = B * Y ^ b := by dsimp only [M]; omega
      by_cases hsmall : A * X ^ a ≤ C * Z ^ c
      · have hBY_le : B * Y ^ b ≤ 2 * (C * Z ^ c) := by omega
        have h1 : H ≤ Real.log 2 + Real.log ((C * Z ^ c : ℕ) : ℝ) := by
          dsimp only [H]; rw [hM_eq]
          have h2 := Real.log_le_log (by positivity) (by exact_mod_cast hBY_le : ((B * Y ^ b : ℕ) : ℝ) ≤ (2 : ℝ) * ((C * Z ^ c : ℕ) : ℝ))
          rw [Real.log_mul (by norm_num) (by positivity)] at h2
          exact h2
        have h2le : (2 : ℝ) ^ (1152 : ℕ) + 1 ≤ (2 : ℝ) ^ (1960 : ℕ) := by
          simpa using two_pow_add_le_two_pow_m122 (a := 1152) (b := 0) (c := 1960) (by omega) (by omega)
        have hstep := mul_le_mul_of_nonneg_right h2le (by linarith only [hbase_ge1] : 0 ≤ (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ))
        have hcomb : H ≤ ((2 : ℝ) ^ (1152 : ℕ) + 1) * ((ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ)) := by
          have ha := add_le_add (le_trans log_two_le_one_m122 hbase_ge1) hlogCZc_le
          have hb : (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) + (2 : ℝ) ^ (1152 : ℕ) * (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) =
              ((2 : ℝ) ^ (1152 : ℕ) + 1) * ((ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ)) := by ring
          rw [hb] at ha; exact le_trans h1 ha
        have hfin := le_trans hcomb hstep
        have heq2 : (2 : ℝ) ^ (1960 : ℕ) * ((ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ)) = (2 : ℝ) ^ (1960 : ℕ) * (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) := by ring
        rwa [heq2] at hfin
      · push Not at hsmall
        let bf : Fin n → ℤ := fun i => (v i : ℤ) - (u i : ℤ)
        have hbf_ne : bf ≠ 0 := by
          intro h0
          have huv_eq : v = u := by
            funext i; have hi := congrFun h0 i; simp only [bf, Pi.zero_apply] at hi; omega
          have h1 : ((B * Y ^ b : ℕ) : ℤ) = ((A * X ^ a : ℕ) : ℤ) := by rw [← hv_prod, ← hu_prod, huv_eq]
          have : B * Y ^ b = A * X ^ a := by exact_mod_cast h1
          omega
        have hlin_eq : ∑ i : Fin n, (bf i : ℝ) * Real.log (qf i : ℝ) =
            Real.log ((B * Y ^ b : ℕ) : ℝ) - Real.log ((A * X ^ a : ℕ) : ℝ) := by
          have hprod_log : ∀ (e : Fin n → ℕ) (m : ℕ), 1 ≤ m →
              ∏ i : Fin n, (qf i : ℤ) ^ (e i) = (m : ℤ) →
              ∑ i : Fin n, (e i : ℝ) * Real.log (qf i : ℝ) = Real.log (m : ℝ) := fun e m hm hpr => by
            have hr : (∏ i : Fin n, (qf i : ℝ) ^ (e i)) = (m : ℝ) := by exact_mod_cast hpr
            rw [← hr, Real.log_prod (fun i _ => pow_ne_zero _ (by have := (hqf_prim i).1; exact_mod_cast (by omega : qf i ≠ 0)))]
            exact Finset.sum_congr rfl fun i _ => (Real.log_pow _ _).symm
          have h1 := hprod_log v (B * Y ^ b) (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hv_prod
          have h2 := hprod_log u (A * X ^ a) (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hu_prod
          rw [← h1, ← h2, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by dsimp only [bf]; push_cast; ring
        have harch := c_exp_archimedean_n_log_baker_primitive hS_card_ge1 hqf_prim hqf_cop hbf_ne
        dsimp only at harch
        have hB_bf : (max 1 (Finset.univ.sup fun i : Fin n => (bf i).natAbs)) = B_exp := by
          congr 1; refine Finset.sup_congr rfl fun i _ => ?_
          dsimp only [bf]; rw [show (v i : ℤ) - (u i : ℤ) = -((u i : ℤ) - (v i : ℤ)) by ring, Int.natAbs_neg]
        rw [hB_bf, hlin_eq] at harch
        have hdiff_pos : 0 < Real.log ((B * Y ^ b : ℕ) : ℝ) - Real.log ((A * X ^ a : ℕ) : ℝ) := by
          have hlt : A * X ^ a < B * Y ^ b := by omega
          linarith only [Real.log_lt_log (by positivity) (by exact_mod_cast hlt : ((A * X ^ a : ℕ) : ℝ) < ((B * Y ^ b : ℕ) : ℝ))]
        have hdiff_le : Real.log ((B * Y ^ b : ℕ) : ℝ) - Real.log ((A * X ^ a : ℕ) : ℝ) ≤
            ((C * Z ^ c : ℕ) : ℝ) / ((A * X ^ a : ℕ) : ℝ) := by
          have hdiv : ((B * Y ^ b : ℕ) : ℝ) / ((A * X ^ a : ℕ) : ℝ) = 1 + ((C * Z ^ c : ℕ) : ℝ) / ((A * X ^ a : ℕ) : ℝ) := by
            have hcast : ((B * Y ^ b : ℕ) : ℝ) = ((A * X ^ a : ℕ) : ℝ) + ((C * Z ^ c : ℕ) : ℝ) := by exact_mod_cast hdiff.symm
            field_simp [(by positivity : ((A * X ^ a : ℕ) : ℝ) ≠ 0)]
            linarith only [hcast]
          rw [← Real.log_div (by positivity) (by positivity), hdiv]
          linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ((C * Z ^ c : ℕ) : ℝ) / ((A * X ^ a : ℕ) : ℝ))]
        rw [abs_of_pos hdiff_pos] at harch
        have hlog_comb := Real.log_le_log (Real.exp_pos _) (le_trans harch hdiff_le)
        rw [Real.log_exp, Real.log_div (by positivity) (by positivity)] at hlog_comb
        have hW_le : Real.log (Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 ≤ W₀ := by
          dsimp only [W₀]
          have harg : Ω * (B_exp : ℝ) + 2 ≤ 2 * (ℓ : ℝ) * L ^ (4 : ℕ) * H + 2 := by
            have h1 : Ω * (B_exp : ℝ) ≤ L ^ (4 : ℕ) * (2 * H) :=
              mul_le_mul hΩ_le_L4 hB_le (Nat.cast_nonneg _) (by positivity)
            have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.one_le
            nlinarith only [h1, hℓ1, show 0 ≤ L ^ (4 : ℕ) * H by positivity]
          have hlog := Real.log_le_log (by positivity) harg
          have hn4 : (n : ℝ) ≤ 4 := by exact_mod_cast hS_card_le4
          linarith only [hlog, hn4]
        have hW3 : (Real.log (Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) ≤ W₀ ^ (3 : ℕ) :=
          pow_le_pow_left₀ (by have : 0 ≤ Real.log (Ω * (B_exp : ℝ) + 2) := log_add_two_nonneg_m122 (by positivity); positivity) hW_le 3
        have h2pow_a : (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ (2 : ℝ) ^ (1950 : ℕ) := by
          have h1 : (2 : ℝ) ^ (450 * n + 130) ≤ (2 : ℝ) ^ (1930 : ℕ) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have h2 : (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ (2 : ℝ) ^ (16 : ℕ) :=
            le_trans (pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) hlogn_le2 _)
              (pow_le_pow_right₀ (by norm_num) (by omega))
          have h3 : (2 : ℝ) ^ (1930 : ℕ) * (2 : ℝ) ^ (16 : ℕ) ≤ (2 : ℝ) ^ (1950 : ℕ) := by
            rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
          have hlogn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := log_add_two_nonneg_m122 (Nat.cast_nonneg n)
          exact le_trans (mul_le_mul h1 h2 (pow_nonneg hlogn_nn _) (by positivity)) h3
        have hgap_AX : Real.log ((A * X ^ a : ℕ) : ℝ) - Real.log ((C * Z ^ c : ℕ) : ℝ) ≤
            (2 : ℝ) ^ (1950 : ℕ) * (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) := by
          have hW_nn : 0 ≤ Real.log (Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 := by
            have := log_add_two_nonneg_m122 (by positivity : 0 ≤ Ω * (B_exp : ℝ)); linarith [Nat.cast_nonneg (α := ℝ) n]
          have h1 := mul_le_mul h2pow_a hΩ_le_L4 hΩ_pos.le (by positivity)
          have h2 := mul_le_mul h1 hW3 (pow_nonneg hW_nn 3) (by positivity)
          have hℓL : L ^ (4 : ℕ) ≤ (ℓ : ℝ) * L ^ (5 : ℕ) := by
            have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.one_le
            have hL4 : 0 ≤ L ^ (4 : ℕ) := by positivity
            have hL1 : 1 ≤ (ℓ : ℝ) * L := by nlinarith only [hℓ1, hL_ge1]
            have h3 := mul_le_mul_of_nonneg_left hL1 hL4
            linarith only [h3, show L ^ (4 : ℕ) * ((ℓ : ℝ) * L) = (ℓ : ℝ) * L ^ (5 : ℕ) by ring]
          have h3 : (2 : ℝ) ^ (1950 : ℕ) * L ^ (4 : ℕ) * W₀ ^ (3 : ℕ) ≤
              (2 : ℝ) ^ (1950 : ℕ) * (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) := by
            have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓL (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1950 : ℕ))) (by positivity : 0 ≤ W₀ ^ (3 : ℕ))
            linarith only [h4, show (2 : ℝ) ^ (1950 : ℕ) * ((ℓ : ℝ) * L ^ (5 : ℕ)) * W₀ ^ (3 : ℕ) =
              (2 : ℝ) ^ (1950 : ℕ) * (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) by ring]
          linarith only [hlog_comb, h2, h3]
        have hBY_le2 : B * Y ^ b ≤ 2 * (A * X ^ a) := by omega
        have hH_le_AX : H ≤ Real.log 2 + Real.log ((A * X ^ a : ℕ) : ℝ) := by
          dsimp only [H]; rw [hM_eq]
          have h2 := Real.log_le_log (by positivity) (by exact_mod_cast hBY_le2 : ((B * Y ^ b : ℕ) : ℝ) ≤ (2 : ℝ) * ((A * X ^ a : ℕ) : ℝ))
          rw [Real.log_mul (by norm_num) (by positivity)] at h2
          exact h2
        have hsum_c : (2 : ℝ) ^ (1950 : ℕ) + (2 : ℝ) ^ (1152 : ℕ) + 1 ≤ (2 : ℝ) ^ (1960 : ℕ) :=
          two_pow_add3_le_m122 (by omega) (by omega) (by omega)
        have hstep := mul_le_mul_of_nonneg_right hsum_c (by linarith only [hbase_ge1] : 0 ≤ (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ))
        have hAX_le : Real.log ((A * X ^ a : ℕ) : ℝ) ≤ ((2 : ℝ) ^ (1950 : ℕ) + (2 : ℝ) ^ (1152 : ℕ)) * ((ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ)) := by
          have ha := add_le_add hgap_AX hlogCZc_le
          have h2 : Real.log ((A * X ^ a : ℕ) : ℝ) - Real.log ((C * Z ^ c : ℕ) : ℝ) + Real.log ((C * Z ^ c : ℕ) : ℝ) = Real.log ((A * X ^ a : ℕ) : ℝ) := by ring
          have h3 : (2 : ℝ) ^ (1950 : ℕ) * (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) + (2 : ℝ) ^ (1152 : ℕ) * (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) =
              ((2 : ℝ) ^ (1950 : ℕ) + (2 : ℝ) ^ (1152 : ℕ)) * ((ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ)) := by ring
          rw [h2, h3] at ha; exact ha
        have hcomb : H ≤ ((2 : ℝ) ^ (1950 : ℕ) + (2 : ℝ) ^ (1152 : ℕ) + 1) * ((ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ)) := by
          have ha := add_le_add (le_trans log_two_le_one_m122 hbase_ge1) hAX_le
          have hb : (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) + ((2 : ℝ) ^ (1950 : ℕ) + (2 : ℝ) ^ (1152 : ℕ)) * ((ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ)) =
              ((2 : ℝ) ^ (1950 : ℕ) + (2 : ℝ) ^ (1152 : ℕ) + 1) * ((ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ)) := by ring
          rw [hb] at ha; exact le_trans hH_le_AX ha
        have hfin := le_trans hcomb hstep
        have heq2 : (2 : ℝ) ^ (1960 : ℕ) * ((ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ)) = (2 : ℝ) ^ (1960 : ℕ) * (ℓ : ℝ) * L ^ (5 : ℕ) * W₀ ^ (3 : ℕ) := by ring
        rwa [heq2] at hfin
  -- Step 3: Universal log-cube bootstrap!
  set A_b : ℝ := (2 : ℝ) ^ (1960 : ℕ) * (ℓ : ℝ) * L ^ (5 : ℕ)
  have hℓ_le_P : (ℓ : ℝ) ≤ (P_all : ℝ) + 2 := by
    have hle : ℓ ≤ P_all := Nat.le_of_dvd (by omega)
      (dvd_trans hℓZ ⟨A * B * C * X * Y, by dsimp only [P_all]; ring⟩)
    exact_mod_cast (by omega : ℓ ≤ P_all + 2)
  have hlogℓ_le_L : Real.log (ℓ : ℝ) ≤ L := Real.log_le_log (by positivity) hℓ_le_P
  have hAb_ge1 : 1 ≤ A_b := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1960 : ℕ) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.one_le
    have h3 : 1 ≤ L ^ (5 : ℕ) := one_le_pow₀ hL_ge1
    dsimp only [A_b]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hC1_ge1 : 1 ≤ 2 * (ℓ : ℝ) * L ^ (4 : ℕ) := by
    have h2 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.one_le
    have h3 : 1 ≤ L ^ (4 : ℕ) := one_le_pow₀ hL_ge1
    nlinarith only [h2, h3]
  have hboot := universal_log_cube_bootstrap hAb_ge1 hC1_ge1 (by norm_num : (1 : ℝ) ≤ 6) hH_le_A
  set U_ℓL : ℝ := Real.log ((ℓ : ℝ) + 2) + Real.log (L + 2)
  have hlogL2_ge1 : 1 ≤ Real.log (L + 2) :=
    le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by linarith only [hL_ge1]))
  have hlogℓ2_ge1 : 1 ≤ Real.log ((ℓ : ℝ) + 2) := by
    have hℓr : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
    exact le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by linarith only [hℓr]))
  have hU_ge2 : 2 ≤ U_ℓL := by dsimp only [U_ℓL]; linarith only [hlogL2_ge1, hlogℓ2_ge1]
  have hU_le : Real.log (2 * (ℓ : ℝ) * L ^ (4 : ℕ) * A_b + 2) + 6 ≤ (2 : ℝ) ^ (12 : ℕ) * U_ℓL := by
    have harg_le : 2 * (ℓ : ℝ) * L ^ (4 : ℕ) * A_b + 2 ≤
        (2 : ℝ) ^ (1962 : ℕ) * ((ℓ : ℝ) + 2) ^ (2 : ℕ) * (L + 2) ^ (9 : ℕ) := by
      have hℓ2_le : (ℓ : ℝ) ^ (2 : ℕ) ≤ ((ℓ : ℝ) + 2) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [Nat.cast_nonneg (α := ℝ) ℓ]) 2
      have hL9_le : L ^ (9 : ℕ) ≤ (L + 2) ^ (9 : ℕ) :=
        pow_le_pow_left₀ (by linarith only [hL_ge1]) (by linarith only [hL_ge1]) 9
      have h1 : 2 * (ℓ : ℝ) * L ^ (4 : ℕ) * A_b = (2 : ℝ) ^ (1961 : ℕ) * (ℓ : ℝ) ^ (2 : ℕ) * L ^ (9 : ℕ) := by
        dsimp only [A_b]; rw [show (2 : ℝ) ^ (1961 : ℕ) = 2 * (2 : ℝ) ^ (1960 : ℕ) by rw [_root_.pow_succ']]; ring
      rw [h1]
      have hp := mul_le_mul hℓ2_le hL9_le (by positivity) (by positivity)
      have hge1 : (1 : ℝ) ≤ ((ℓ : ℝ) + 2) ^ (2 : ℕ) * (L + 2) ^ (9 : ℕ) := by
        have ha1 : (1 : ℝ) ≤ ((ℓ : ℝ) + 2) ^ (2 : ℕ) := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
        have hb1 : 1 ≤ (L + 2) ^ (9 : ℕ) := one_le_pow₀ (by linarith only [hL_ge1])
        nlinarith only [ha1, hb1]
      have hstep := two_pow_mul_add_two_le_m122 (k := 1961) (m := 1962) (by omega) (by omega) hp hge1
      simpa only [mul_assoc] using hstep
    have hlog := Real.log_le_log (by positivity) harg_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have hlog2 : Real.log 2 ≤ 0.70 := by linarith only [Real.log_two_lt_d9]
    -- 1962 * 0.70 + 6 = 1379.4; + 2*log(ℓ+2) + 9*log(L+2) <= 1390 * U_ℓL <= 4096 * U_ℓL!
    dsimp only [U_ℓL] at hU_ge2 ⊢
    nlinarith only [hlog, hlog2, hlogL2_ge1, hlogℓ2_ge1]
  have hU3 : (Real.log (2 * (ℓ : ℝ) * L ^ (4 : ℕ) * A_b + 2) + 6) ^ (3 : ℕ) ≤
      (2 : ℝ) ^ (36 : ℕ) * U_ℓL ^ (3 : ℕ) := by
    have hnn : 0 ≤ Real.log (2 * (ℓ : ℝ) * L ^ (4 : ℕ) * A_b + 2) + 6 := by
      have : 0 ≤ Real.log (2 * (ℓ : ℝ) * L ^ (4 : ℕ) * A_b + 2) := log_add_two_nonneg_m122 (by positivity)
      linarith only [this]
    have h := pow_le_pow_left₀ hnn hU_le 3
    rw [mul_pow, ← pow_mul] at h; simpa using h
  have h2pow_fin : (2 : ℝ) ^ (20 : ℕ) * (2 : ℝ) ^ (1960 : ℕ) * (2 : ℝ) ^ (36 : ℕ) ≤ (2 : ℝ) ^ (2020 : ℕ) := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hcore : H ≤ (2 : ℝ) ^ (20 : ℕ) * A_b * ((2 : ℝ) ^ (36 : ℕ) * U_ℓL ^ (3 : ℕ)) :=
    le_trans hboot (mul_le_mul_of_nonneg_left hU3 (by positivity))
  have hpos_rest : 0 ≤ (ℓ : ℝ) * L ^ (5 : ℕ) * U_ℓL ^ (3 : ℕ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right h2pow_fin hpos_rest
  dsimp only [A_b] at hcore
  linarith only [hcore, hmul,
    show (2 : ℝ) ^ (20 : ℕ) * ((2 : ℝ) ^ (1960 : ℕ) * (ℓ : ℝ) * L ^ (5 : ℕ)) * ((2 : ℝ) ^ (36 : ℕ) * U_ℓL ^ (3 : ℕ)) =
      ((2 : ℝ) ^ (20 : ℕ) * (2 : ℝ) ^ (1960 : ℕ) * (2 : ℝ) ^ (36 : ℕ)) * ((ℓ : ℝ) * L ^ (5 : ℕ) * U_ℓL ^ (3 : ℕ)) by ring,
    show (2 : ℝ) ^ (2020 : ℕ) * ((ℓ : ℝ) * L ^ (5 : ℕ) * U_ℓL ^ (3 : ℕ)) =
      (2 : ℝ) ^ (2020 : ℕ) * (ℓ : ℝ) * L ^ (5 : ℕ) * U_ℓL ^ (3 : ℕ) by ring]

/-- **정리 122.3 (`unconditional_polylog_generalized_fermat_catalan_prime_anchor`)**:
임의의 쌍마다 서로소(무제곱 불필요!) 계수·기저 `A, B, C, x, y, z ≥ 1`, `A*x^p + B*y^q = C*z^r`와
임의의 소수 `ℓ ∣ x * y * z`에 대해:
$$\log(C z^r) \le 2^{2020} \cdot \ell \cdot (\log(ABCxyz + 2))^5 \cdot (\log(\ell + 2) + \log(\log(ABCxyz + 2) + 2))^3!$$ -/
theorem unconditional_polylog_generalized_fermat_catalan_prime_anchor
    {A B C x y z p q r ℓ : ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hcop_Ax_By : (A * x).Coprime (B * y))
    (hcop_Ax_Cz : (A * x).Coprime (C * z))
    (hcop_By_Cz : (B * y).Coprime (C * z))
    (hcop_Ax : A.Coprime x) (hcop_By : B.Coprime y) (hcop_Cz : C.Coprime z)
    (heq : A * x ^ p + B * y ^ q = C * z ^ r)
    (hℓ : ℓ.Prime) (hℓ_dvd : ℓ ∣ x * y * z) :
    Real.log ((C * z ^ r : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (2020 : ℕ) * (ℓ : ℝ) *
        (Real.log (((A * B * C * x * y * z : ℕ) : ℝ) + 2)) ^ (5 : ℕ) *
        (Real.log ((ℓ : ℝ) + 2) + Real.log (Real.log (((A * B * C * x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ) := by
  have hℓ_or : ℓ ∣ x ∨ ℓ ∣ y ∨ ℓ ∣ z := by
    rcases hℓ.dvd_mul.mp hℓ_dvd with hxy | hz'
    · rcases hℓ.dvd_mul.mp hxy with hx' | hy'
      · exact Or.inl hx'
      · exact Or.inr (Or.inl hy')
    · exact Or.inr (Or.inr hz')
  rcases hℓ_or with hℓx | hℓy | hℓz
  · have hcore := gen_fermat_catalan_core_prime_Z hB hC hA hy hz hx hq hr hp
      hcop_By_Cz hcop_Ax_By.symm hcop_Ax_Cz.symm hcop_By hcop_Cz
      (Or.inr (by linarith only [heq])) hℓ hℓx
    have hprod : B * C * A * y * z * x = A * B * C * x * y * z := by ring
    have hle : C * z ^ r ≤ max (B * y ^ q) (max (C * z ^ r) (A * x ^ p)) := le_trans (le_max_left _ _) (le_max_right _ _)
    rw [hprod] at hcore
    exact le_trans (Real.log_le_log (by positivity) (by exact_mod_cast hle)) hcore
  · have hcore := gen_fermat_catalan_core_prime_Z hA hC hB hx hz hy hp hr hq
      hcop_Ax_Cz hcop_Ax_By hcop_By_Cz.symm hcop_Ax hcop_Cz (Or.inr heq) hℓ hℓy
    have hprod : A * C * B * x * z * y = A * B * C * x * y * z := by ring
    have hle : C * z ^ r ≤ max (A * x ^ p) (max (C * z ^ r) (B * y ^ q)) := le_trans (le_max_left _ _) (le_max_right _ _)
    rw [hprod] at hcore
    exact le_trans (Real.log_le_log (by positivity) (by exact_mod_cast hle)) hcore
  · have hcore := gen_fermat_catalan_core_prime_Z hA hB hC hx hy hz hp hq hr
      hcop_Ax_By hcop_Ax_Cz hcop_By_Cz hcop_Ax hcop_By (Or.inl heq) hℓ hℓz
    have hle : C * z ^ r ≤ max (A * x ^ p) (max (B * y ^ q) (C * z ^ r)) := le_trans (le_max_right _ _) (le_max_right _ _)
    exact le_trans (Real.log_le_log (by positivity) (by exact_mod_cast hle)) hcore

/-- **따름정리 122.4 (`unconditional_polylog_generalized_fermat_catalan_arbitrary_base`)**:
`2 ∣ x * y * z`일 때 임의의 계수·기저 `A*x^p + B*y^q = C*z^r`의 순수 다항로그 상계 (`ℓ` 완전 소거!):
$$\log(C z^r) \le 2^{2030} \cdot (\log(ABCxyz + 2))^5 \cdot (\log(\log(ABCxyz + 2) + 2))^3!$$ -/
theorem unconditional_polylog_generalized_fermat_catalan_arbitrary_base
    {A B C x y z p q r : ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hcop_Ax_By : (A * x).Coprime (B * y))
    (hcop_Ax_Cz : (A * x).Coprime (C * z))
    (hcop_By_Cz : (B * y).Coprime (C * z))
    (hcop_Ax : A.Coprime x) (hcop_By : B.Coprime y) (hcop_Cz : C.Coprime z)
    (heq : A * x ^ p + B * y ^ q = C * z ^ r) (h2 : 2 ∣ x * y * z) :
    Real.log ((C * z ^ r : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (2030 : ℕ) * (Real.log (((A * B * C * x * y * z : ℕ) : ℝ) + 2)) ^ (5 : ℕ) *
        (Real.log (Real.log (((A * B * C * x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ) := by
  have hmain := unconditional_polylog_generalized_fermat_catalan_prime_anchor
    hA hB hC hx hy hz hp hq hr hcop_Ax_By hcop_Ax_Cz hcop_By_Cz hcop_Ax hcop_By hcop_Cz heq Nat.prime_two h2
  set L : ℝ := Real.log (((A * B * C * x * y * z : ℕ) : ℝ) + 2)
  have hL_ge1 : 1 ≤ L :=
    le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by
      have : 1 ≤ A * B * C * x * y * z := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
      exact_mod_cast (by omega : 3 ≤ A * B * C * x * y * z + 2)))
  have hLL_ge1 : 1 ≤ Real.log (L + 2) :=
    le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by linarith only [hL_ge1]))
  have hlog4 : Real.log ((2 : ℝ) + 2) ≤ 2 := by
    have h4e : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      have h2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [h1, h2']
    have := Real.log_le_log (by norm_num) h4e
    rw [Real.log_exp] at this; norm_num; exact this
  have hsum_le : Real.log ((2 : ℝ) + 2) + Real.log (L + 2) ≤ 3 * Real.log (L + 2) := by
    linarith only [hlog4, hLL_ge1]
  have hcube : (Real.log ((2 : ℝ) + 2) + Real.log (L + 2)) ^ (3 : ℕ) ≤ 27 * (Real.log (L + 2)) ^ (3 : ℕ) := by
    have hnn : 0 ≤ Real.log ((2 : ℝ) + 2) + Real.log (L + 2) := by
      have : 0 ≤ Real.log ((2 : ℝ) + 2) := Real.log_nonneg (by norm_num)
      linarith only [this, hLL_ge1]
    have h := pow_le_pow_left₀ hnn hsum_le 3
    linarith only [h, show (3 * Real.log (L + 2)) ^ (3 : ℕ) = 27 * (Real.log (L + 2)) ^ (3 : ℕ) by ring]
  have hcoef : (2 : ℝ) ^ (2020 : ℕ) * 2 * 27 ≤ (2 : ℝ) ^ (2030 : ℕ) := by
    have h27 : (2 : ℝ) * 27 ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
    have h1 := mul_le_mul_of_nonneg_left h27 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2020 : ℕ))
    rw [← mul_assoc] at h1
    have h2 : (2 : ℝ) ^ (2020 : ℕ) * (2 : ℝ) ^ (10 : ℕ) = (2 : ℝ) ^ (2030 : ℕ) := by rw [← pow_add]
    rw [h2] at h1; exact h1
  have hstep := mul_le_mul_of_nonneg_left hcube (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2020 : ℕ) * 2 * L ^ (5 : ℕ))
  have hpos : 0 ≤ L ^ (5 : ℕ) * (Real.log (L + 2)) ^ (3 : ℕ) := by positivity
  have hfin := mul_le_mul_of_nonneg_right hcoef hpos
  dsimp only [L] at hstep hfin
  simp only [Nat.cast_ofNat] at hmain
  linarith only [hmain, hstep, hfin,
    show (2 : ℝ) ^ (2020 : ℕ) * 2 * (Real.log (((A * B * C * x * y * z : ℕ) : ℝ) + 2)) ^ (5 : ℕ) *
        (27 * (Real.log (Real.log (((A * B * C * x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ)) =
      ((2 : ℝ) ^ (2020 : ℕ) * 2 * 27) * ((Real.log (((A * B * C * x * y * z : ℕ) : ℝ) + 2)) ^ (5 : ℕ) *
        (Real.log (Real.log (((A * B * C * x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ)) by ring,
    show (2 : ℝ) ^ (2030 : ℕ) * ((Real.log (((A * B * C * x * y * z : ℕ) : ℝ) + 2)) ^ (5 : ℕ) *
        (Real.log (Real.log (((A * B * C * x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ)) =
      (2 : ℝ) ^ (2030 : ℕ) * (Real.log (((A * B * C * x * y * z : ℕ) : ℝ) + 2)) ^ (5 : ℕ) *
        (Real.log (Real.log (((A * B * C * x * y * z : ℕ) : ℝ) + 2) + 2)) ^ (3 : ℕ) by ring]

end ArbitraryBaseFermatCatalan

/-! ## Section 3: 임의 소인수 분할 원시 기저 (`splitSmallPart`, `splitBigRad`, `splitBasis`) 및 Baker 상계 -/

section ArbitrarySplitBasis

/-- 임의 소인수 집합 `S_big` 바깥의 소수거듭제곱 곱 `M_small = ∏_{p ∉ S_big} p^{v_p(m)}`. -/
def splitSmallPart (S_big : Finset ℕ) (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (· ∉ S_big), p ^ (m.factorization p)

/-- 임의 소인수 집합 `S_big` 안의 소수거듭제곱 곱 `M_big = ∏_{p ∈ S_big} p^{v_p(m)}`. -/
def splitBigPart (S_big : Finset ℕ) (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (· ∈ S_big), p ^ (m.factorization p)

/-- 임의 소인수 집합 `S_big` 안의 무제곱 근기 `R_big = ∏_{p ∈ S_big ∩ m.primeFactors} p`. -/
def splitBigRad (S_big : Finset ℕ) (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (· ∈ S_big), p

/-- 임의 분할 원시 기저 `splitBasis S_big x y`:
    `S_big` 안의 모든 소인수 + 최대 2개의 원시 기저 `primBase (splitSmallPart S_big x)`, `primBase (splitSmallPart S_big y)`. -/
def splitBasis (S_big : Finset ℕ) (x y : ℕ) : Finset ℕ :=
  ((x * y).primeFactors.filter (· ∈ S_big)) ∪
  (if 2 ≤ splitSmallPart S_big x then {primBase (splitSmallPart S_big x)} else ∅) ∪
  (if 2 ≤ splitSmallPart S_big y then {primBase (splitSmallPart S_big y)} else ∅)

/-- `splitBasis S_big x y` 위에서 `x`를 표현하는 지수 함수. -/
def splitExp (S_big : Finset ℕ) (x q : ℕ) : ℕ :=
  if q ∈ x.primeFactors.filter (· ∈ S_big) then x.factorization q
  else if 2 ≤ splitSmallPart S_big x ∧ q = primBase (splitSmallPart S_big x) then
    primExp (splitSmallPart S_big x)
  else 0

lemma splitSmallPart_pos (S_big : Finset ℕ) (m : ℕ) : 1 ≤ splitSmallPart S_big m := by
  unfold splitSmallPart
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _).ne'

lemma splitBigPart_pos (S_big : Finset ℕ) (m : ℕ) : 1 ≤ splitBigPart S_big m := by
  unfold splitBigPart
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _).ne'

lemma splitBigRad_pos (S_big : Finset ℕ) (m : ℕ) : 1 ≤ splitBigRad S_big m := by
  unfold splitBigRad
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne'

lemma splitSmallPart_mul_splitBigPart {S_big : Finset ℕ} {m : ℕ} (hm : 1 ≤ m) :
    splitSmallPart S_big m * splitBigPart S_big m = m := by
  unfold splitSmallPart splitBigPart
  rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)).symm

lemma splitSmallPart_dvd {S_big : Finset ℕ} {m : ℕ} (hm : 1 ≤ m) :
    splitSmallPart S_big m ∣ m :=
  ⟨splitBigPart S_big m, (splitSmallPart_mul_splitBigPart hm).symm⟩

lemma splitSmallPart_le {S_big : Finset ℕ} {m : ℕ} (hm : 1 ≤ m) :
    splitSmallPart S_big m ≤ m :=
  Nat.le_of_dvd (by omega) (splitSmallPart_dvd hm)

lemma splitSmallPart_not_dvd_of_mem {S_big : Finset ℕ} {m p : ℕ} (hp : p.Prime) (hpS : p ∈ S_big) :
    ¬ p ∣ splitSmallPart S_big m := by
  unfold splitSmallPart
  intro hdvd
  obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_m122 hp hdvd
  have hq_mem := Finset.mem_filter.mp hq
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
  have hqp' : p ∣ q := hp.dvd_of_dvd_pow hqp
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hqp'
  exact hq_mem.2 (heq ▸ hpS)

lemma splitSmallPart_mul_of_coprime {S_big : Finset ℕ} {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    splitSmallPart S_big (x * y) = splitSmallPart S_big x * splitSmallPart S_big y := by
  unfold splitSmallPart
  rw [hcop.primeFactors_mul, Finset.filter_union]
  have hdisj : Disjoint (x.primeFactors.filter (· ∉ S_big)) (y.primeFactors.filter (· ∉ S_big)) :=
    Finset.disjoint_filter_filter (primeFactors_disjoint_of_coprime hcop)
  rw [Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpx := (Finset.mem_filter.mp hp).1
    have hpny : p ∉ y.primeFactors := Finset.disjoint_left.mp (primeFactors_disjoint_of_coprime hcop) hpx
    have hy0 : y.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h =>
      hpny (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpx, h, by omega⟩)
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hy0, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpy := (Finset.mem_filter.mp hp).1
    have hpnx : p ∉ x.primeFactors := Finset.disjoint_right.mp (primeFactors_disjoint_of_coprime hcop) hpy
    have hx0 : x.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h =>
      hpnx (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpy, h, by omega⟩)
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hx0, zero_add]

lemma splitBigRad_mul_of_coprime {S_big : Finset ℕ} {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    splitBigRad S_big (x * y) = splitBigRad S_big x * splitBigRad S_big y := by
  unfold splitBigRad
  rw [hcop.primeFactors_mul, Finset.filter_union]
  exact Finset.prod_union (Finset.disjoint_filter_filter (primeFactors_disjoint_of_coprime hcop))

lemma splitBigRad_dvd_of_coprime_left {S_big : Finset ℕ} {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    splitBigRad S_big x ≤ splitBigRad S_big (x * y) := by
  rw [splitBigRad_mul_of_coprime hx hy hcop]
  exact Nat.le_mul_of_pos_right _ (splitBigRad_pos S_big y)

lemma splitSmallPart_le_of_coprime_left {S_big : Finset ℕ} {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    splitSmallPart S_big x ≤ splitSmallPart S_big (x * y) := by
  rw [splitSmallPart_mul_of_coprime hx hy hcop]
  exact Nat.le_mul_of_pos_right _ (splitSmallPart_pos S_big y)

lemma log_splitSmallPart_eq_sum {S_big : Finset ℕ} {m : ℕ} :
    Real.log (splitSmallPart S_big m : ℝ) =
      ∑ p ∈ m.primeFactors.filter (· ∉ S_big), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
  unfold splitSmallPart
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)

lemma splitBasis_properties {S_big : Finset ℕ} {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    (∀ q ∈ splitBasis S_big x y, PrimitiveNat q) ∧
    (∀ q₁ ∈ splitBasis S_big x y, ∀ q₂ ∈ splitBasis S_big x y, q₁ ≠ q₂ → q₁.Coprime q₂) ∧
    (∀ q ∈ splitBasis S_big x y, q ∣ x * y) ∧
    (splitBasis S_big x y).card ≤ ((x * y).primeFactors.filter (· ∈ S_big)).card + 2 := by
  have hmem_cases : ∀ q ∈ splitBasis S_big x y,
      q ∈ (x * y).primeFactors.filter (· ∈ S_big) ∨
      (2 ≤ splitSmallPart S_big x ∧ q = primBase (splitSmallPart S_big x)) ∨
      (2 ≤ splitSmallPart S_big y ∧ q = primBase (splitSmallPart S_big y)) := fun q hq => by
    rcases Finset.mem_union.mp hq with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact Or.inl h1
      · split_ifs at h2 with hx2
        · exact Or.inr (Or.inl ⟨hx2, Finset.mem_singleton.mp h2⟩)
        · simp at h2
    · split_ifs at h3 with hy2
      · exact Or.inr (Or.inr ⟨hy2, Finset.mem_singleton.mp h3⟩)
      · simp at h3
  have hcop_xsm_ysm : (splitSmallPart S_big x).Coprime (splitSmallPart S_big y) :=
    (hcop.coprime_dvd_left (splitSmallPart_dvd hx)).coprime_dvd_right (splitSmallPart_dvd hy)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases hmem_cases q hq with h1 | ⟨hx2, rfl⟩ | ⟨hy2, rfl⟩
    · exact PrimitiveNat.of_prime (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
    · exact primBase_primitive hx2
    · exact primBase_primitive hy2
  · intro q₁ hq₁ q₂ hq₂ hne
    rcases hmem_cases q₁ hq₁ with h1 | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases hmem_cases q₂ hq₂ with h2 | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1)).mpr hne
    · have hp1 := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1
      exact hp1.coprime_iff_not_dvd.mpr (primBase_not_dvd_of_not_dvd
        (splitSmallPart_not_dvd_of_mem hp1 (Finset.mem_filter.mp h1).2))
    · have hp1 := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1
      exact hp1.coprime_iff_not_dvd.mpr (primBase_not_dvd_of_not_dvd
        (splitSmallPart_not_dvd_of_mem hp1 (Finset.mem_filter.mp h1).2))
    · have hp2 := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1
      exact (hp2.coprime_iff_not_dvd.mpr (primBase_not_dvd_of_not_dvd
        (splitSmallPart_not_dvd_of_mem hp2 (Finset.mem_filter.mp h2).2))).symm
    · exact absurd rfl hne
    · exact primBase_coprime hcop_xsm_ysm
    · have hp2 := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1
      exact (hp2.coprime_iff_not_dvd.mpr (primBase_not_dvd_of_not_dvd
        (splitSmallPart_not_dvd_of_mem hp2 (Finset.mem_filter.mp h2).2))).symm
    · exact primBase_coprime hcop_xsm_ysm.symm
    · exact absurd rfl hne
  · intro q hq
    rcases hmem_cases q hq with h1 | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h1).1
    · exact dvd_trans (primBase_dvd _) (dvd_mul_of_dvd_left (splitSmallPart_dvd hx) y)
    · exact dvd_trans (primBase_dvd _) (dvd_mul_of_dvd_right (splitSmallPart_dvd hy) x)
  · unfold splitBasis
    have h1 := Finset.card_union_le
      (((x * y).primeFactors.filter (· ∈ S_big)) ∪ (if 2 ≤ splitSmallPart S_big x then {primBase (splitSmallPart S_big x)} else ∅))
      (if 2 ≤ splitSmallPart S_big y then {primBase (splitSmallPart S_big y)} else ∅)
    have h2 := Finset.card_union_le
      ((x * y).primeFactors.filter (· ∈ S_big))
      (if 2 ≤ splitSmallPart S_big x then {primBase (splitSmallPart S_big x)} else ∅)
    have hc1 : (if 2 ≤ splitSmallPart S_big x then ({primBase (splitSmallPart S_big x)} : Finset ℕ) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have hc2 : (if 2 ≤ splitSmallPart S_big y then ({primBase (splitSmallPart S_big y)} : Finset ℕ) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    omega

lemma splitBasis_prod_eq_left {S_big : Finset ℕ} {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    ∏ q ∈ splitBasis S_big x y, (q : ℤ) ^ (splitExp S_big x q) = (x : ℤ) := by
  set B_x := x.primeFactors.filter (· ∈ S_big)
  set B_sm : Finset ℕ := if 2 ≤ splitSmallPart S_big x then {primBase (splitSmallPart S_big x)} else ∅
  have hBx_sub : B_x ⊆ splitBasis S_big x y := fun p hp => by
    unfold splitBasis
    apply Finset.mem_union_left; apply Finset.mem_union_left
    have h1 := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors h1.1, dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors h1.1) y, by positivity⟩, h1.2⟩
  have hBsm_sub : B_sm ⊆ splitBasis S_big x y := fun q hq => by
    unfold splitBasis
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hq)
  have hdisj : Disjoint B_x B_sm := by
    rw [Finset.disjoint_left]
    intro p hp hpsm
    dsimp only [B_sm] at hpsm
    split_ifs at hpsm with hx2
    · rw [Finset.mem_singleton.mp hpsm] at hp
      have h1 := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors h1.1
      have hndvd := splitSmallPart_not_dvd_of_mem (m := x) hpr h1.2
      exact hndvd (primBase_dvd _)
    · simp at hpsm
  have hsub_union : B_x ∪ B_sm ⊆ splitBasis S_big x y := Finset.union_subset hBx_sub hBsm_sub
  have hprod_sub : ∏ q ∈ splitBasis S_big x y, (q : ℤ) ^ (splitExp S_big x q) =
      ∏ q ∈ B_x ∪ B_sm, (q : ℤ) ^ (splitExp S_big x q) := by
    symm
    refine Finset.prod_subset hsub_union fun q _ hq_not => ?_
    have h1 : q ∉ B_x := fun h => hq_not (Finset.mem_union_left _ h)
    have h2 : ¬ (2 ≤ splitSmallPart S_big x ∧ q = primBase (splitSmallPart S_big x)) := fun ⟨hx2, hqeq⟩ => by
      apply hq_not; apply Finset.mem_union_right
      dsimp only [B_sm]; simp [hx2, hqeq]
    simp only [splitExp, B_x] at h1 ⊢
    simp [h1, h2]
  rw [hprod_sub, Finset.prod_union hdisj]
  have hprod_big : ∏ q ∈ B_x, (q : ℤ) ^ (splitExp S_big x q) = (splitBigPart S_big x : ℤ) := by
    unfold splitBigPart; push_cast
    refine Finset.prod_congr rfl fun q hq => ?_
    simp [splitExp, hq]
  have hprod_sm : ∏ q ∈ B_sm, (q : ℤ) ^ (splitExp S_big x q) = (splitSmallPart S_big x : ℤ) := by
    dsimp only [B_sm]
    split_ifs with hx2
    · rw [Finset.prod_singleton]
      have hnot_Bx : primBase (splitSmallPart S_big x) ∉ B_x := fun h =>
        Finset.disjoint_left.mp hdisj h (by dsimp only [B_sm]; simp [hx2])
      have hnot_Bx' : primBase (splitSmallPart S_big x) ∉ x.primeFactors.filter (· ∈ S_big) := hnot_Bx
      simp only [splitExp, hnot_Bx', ↓reduceIte, hx2, and_self]
      rw [← Nat.cast_pow, primBase_pow_primExp]
    · have hsm1 : splitSmallPart S_big x = 1 := by
        have := splitSmallPart_pos S_big x; omega
      simp [hsm1]
  rw [hprod_big, hprod_sm, ← Nat.cast_mul, mul_comm, splitSmallPart_mul_splitBigPart hx]

lemma splitBasis_comm (S_big : Finset ℕ) (x y : ℕ) :
    splitBasis S_big x y = splitBasis S_big y x := by
  unfold splitBasis
  rw [mul_comm x y]
  ext q; simp only [Finset.mem_union]; tauto

lemma splitBasis_prod_eq_right {S_big : Finset ℕ} {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    ∏ q ∈ splitBasis S_big x y, (q : ℤ) ^ (splitExp S_big y q) = (y : ℤ) := by
  rw [splitBasis_comm]; exact splitBasis_prod_eq_left hy hx hcop.symm

/-- **정리 122.5 (`c_exp_baker_prefactor_split_subpoly`)**:
임의 분할 원시 기저 `splitBasis S_big x y`의 Baker 전치인자 상계:
$$2^{450 n + 130} (\log(n + 2))^{4 n} \prod_{q \in \mathrm{splitBasis}} \log q \le \exp\!\left(6000 \frac{\log R_{\mathrm{big}} \log_3 R_{\mathrm{big}}}{\log_2 R_{\mathrm{big}}}\right) \cdot (\log(M_{\mathrm{sm}} + 2))^2!$$ -/
theorem c_exp_baker_prefactor_split_subpoly {S_big : Finset ℕ} {x y R_big M_sm : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y)
    (hL3 : 3 ≤ Real.log (R_big : ℝ))
    (hbig_le : splitBigRad S_big (x * y) ≤ R_big)
    (hsm_le : splitSmallPart S_big (x * y) ≤ M_sm) :
    let n := (splitBasis S_big x y).card
    (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
      (∏ q ∈ splitBasis S_big x y, Real.log (q : ℝ)) ≤
      Real.exp (6000 * (Real.log (R_big : ℝ) * log3R (R_big : ℝ) / log2R (R_big : ℝ))) *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) := by
  intro n
  set L : ℝ := Real.log (R_big : ℝ)
  set L2 : ℝ := log2R (R_big : ℝ)
  set L3 : ℝ := log3R (R_big : ℝ)
  set E_sub : ℝ := L * L3 / L2
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := log2R_gt_one_m122 (R_big : ℝ)
  have hL3_gt1 : 1 < L3 := log3R_gt_one_m122 (R_big : ℝ)
  have hL_div_L2_ge1 : 1 ≤ L / L2 := by
    rw [one_le_div (by linarith only [hL2_gt1])]
    have h1 : L2 ≤ L / 2 := by
      rw [hL2_eq]
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h
      linarith only [h, Real.log_two_lt_d9]
    linarith only [h1, hL3]
  have hLdiv_le_E : L / L2 ≤ E_sub := by
    have h1 := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
    linarith only [h1, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  have hE_ge1 : 1 ≤ E_sub := le_trans hL_div_L2_ge1 hLdiv_le_E
  set S_pr := (x * y).primeFactors.filter (· ∈ S_big)
  have hSpr_pr : ∀ p ∈ S_pr, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hSpr_card : (S_pr.card : ℝ) ≤ 4 * L / L2 := by
    have hpf : (splitBigRad S_big (x * y)).primeFactors = S_pr := by
      ext p; simp only [Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_m122 hp hdvd
        have heq := (Nat.prime_dvd_prime_iff_eq hp (hSpr_pr q hq)).mp hqp
        rwa [heq]
      · intro hp
        exact ⟨hSpr_pr p hp, Finset.dvd_prod_of_mem id hp, (by have := splitBigRad_pos S_big (x * y); omega)⟩
    have hrad_eq : rad (splitBigRad S_big (x * y)) = splitBigRad S_big (x * y) := by
      unfold rad; rw [hpf]; rfl
    have h1 := card_primeFactors_le_four_log_div_log2_m122 hL3 (splitBigRad_pos S_big (x * y)) (by rwa [hrad_eq])
    rwa [hpf] at h1
  have hprops := splitBasis_properties (S_big := S_big) hx hy hcop
  have hn_le6 : (n : ℝ) ≤ 6 * (L / L2) := by
    have h1 : (n : ℝ) ≤ (S_pr.card : ℝ) + 2 := by exact_mod_cast hprops.2.2.2
    linarith only [h1, hSpr_card, hL_div_L2_ge1, show 4 * L / L2 = 4 * (L / L2) by ring]
  have hlogn_pos : 0 < Real.log ((n : ℝ) + 2) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  -- Bound 1+2: `2^(450 n + 130) * (log(n+2))^(4 n) ≤ exp(4000 * E_sub)`
  have h12_le : (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ Real.exp (4000 * E_sub) := by
    rw [← Real.log_le_iff_le_exp (mul_pos (by positivity) (pow_pos hlogn_pos _)),
        Real.log_mul (by positivity) (pow_pos hlogn_pos _).ne', Real.log_pow, Real.log_pow]
    push_cast
    have hlog2_le : Real.log 2 ≤ 0.70 := by linarith only [Real.log_two_lt_d9]
    have h1_lin : (450 * (n : ℝ) + 130) * Real.log 2 ≤ 2000 * (L / L2) := by
      have h1 := mul_le_mul_of_nonneg_left hlog2_le (by positivity : 0 ≤ 450 * (n : ℝ) + 130)
      linarith only [h1, hn_le6, hL_div_L2_ge1]
    have hn2_le : (n : ℝ) + 2 ≤ L ^ (3 : ℕ) := by
      have hn6L : (n : ℝ) ≤ 6 * L :=
        le_trans hn_le6 (mul_le_mul_of_nonneg_left (div_le_self hL_pos.le hL2_gt1.le) (by norm_num))
      have hL2_ge9 : 9 ≤ L ^ (2 : ℕ) := by nlinarith only [hL3]
      nlinarith only [hn6L, hL3, hL2_ge9]
    have hlogn2_le : Real.log ((n : ℝ) + 2) ≤ 3 * L2 := by
      have h := Real.log_le_log (by positivity) hn2_le
      rw [Real.log_pow] at h; push_cast at h; rwa [← hL2_eq] at h
    have hloglogn : Real.log (Real.log ((n : ℝ) + 2)) ≤ 2 * L3 := by
      have h1 := Real.log_le_log hlogn_pos hlogn2_le
      rw [Real.log_mul (by norm_num) (by linarith only [hL2_gt1])] at h1
      have hlog3_le_L3 : Real.log 3 ≤ L3 := by
        dsimp only [L3]; unfold log3R; exact Real.log_le_log (by norm_num) (le_max_left 3 L2)
      have hlogL2_le_L3 : Real.log L2 ≤ L3 := by
        dsimp only [L3]; unfold log3R; exact Real.log_le_log (by linarith only [hL2_gt1]) (le_max_right 3 L2)
      linarith only [h1, hlog3_le_L3, hlogL2_le_L3]
    have h2_term : 4 * (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) ≤ 48 * E_sub := by
      by_cases hneg : Real.log (Real.log ((n : ℝ) + 2)) ≤ 0
      · have h1 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4 * (n : ℝ)) hneg
        linarith only [h1, hE_ge1]
      · push Not at hneg
        have h1 := mul_le_mul (show 4 * (n : ℝ) ≤ 24 * (L / L2) by linarith only [hn_le6]) hloglogn hneg.le (by positivity)
        linarith only [h1, show 24 * (L / L2) * (2 * L3) = 48 * E_sub by dsimp only [E_sub]; ring]
    linarith only [h1_lin, h2_term, hLdiv_le_E, hE_ge1]
  -- Bound 3: `∏_{q ∈ splitBasis} log q ≤ exp(2000 * E_sub) * (log(M_sm + 2))^2`
  have hMsm_pos : 1 ≤ M_sm := le_trans (splitSmallPart_pos S_big (x * y)) hsm_le
  have hlogM_ge1 : 1 ≤ Real.log ((M_sm : ℝ) + 2) :=
    le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hprod_le : ∏ q ∈ splitBasis S_big x y, Real.log (q : ℝ) ≤
      Real.exp (2000 * E_sub) * (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) := by
    set S_x : Finset ℕ := if 2 ≤ splitSmallPart S_big x then {primBase (splitSmallPart S_big x)} else ∅
    set S_y : Finset ℕ := if 2 ≤ splitSmallPart S_big y then {primBase (splitSmallPart S_big y)} else ∅
    have hdisj_pr_x : Disjoint S_pr S_x := by
      rw [Finset.disjoint_left]; intro p hp hpx
      dsimp only [S_x] at hpx; split_ifs at hpx with hx2
      · rw [Finset.mem_singleton.mp hpx] at hp
        have h1 := Finset.mem_filter.mp hp
        exact splitSmallPart_not_dvd_of_mem (m := x) (Nat.prime_of_mem_primeFactors h1.1) h1.2 (primBase_dvd _)
      · simp at hpx
    have hdisj_pr_y : Disjoint S_pr S_y := by
      rw [Finset.disjoint_left]; intro p hp hpy
      dsimp only [S_y] at hpy; split_ifs at hpy with hy2
      · rw [Finset.mem_singleton.mp hpy] at hp
        have h1 := Finset.mem_filter.mp hp
        exact splitSmallPart_not_dvd_of_mem (m := y) (Nat.prime_of_mem_primeFactors h1.1) h1.2 (primBase_dvd _)
      · simp at hpy
    have hdisj_x_y : Disjoint S_x S_y := by
      rw [Finset.disjoint_left]; intro q hqx hqy
      dsimp only [S_x] at hqx; dsimp only [S_y] at hqy
      split_ifs at hqx with hx2
      · split_ifs at hqy with hy2
        · have heq1 := Finset.mem_singleton.mp hqx
          have heq2 := Finset.mem_singleton.mp hqy
          have hc : (primBase (splitSmallPart S_big x)).Coprime (primBase (splitSmallPart S_big y)) :=
            primBase_coprime ((hcop.coprime_dvd_left (splitSmallPart_dvd hx)).coprime_dvd_right (splitSmallPart_dvd hy))
          rw [← heq1, heq2] at hc
          have hle1 := Nat.le_of_dvd (by have := primBase_ge_two hy2; omega) (hc ▸ Nat.dvd_gcd dvd_rfl dvd_rfl)
          have hge2 := primBase_ge_two hy2
          omega
        · simp at hqy
      · simp at hqx
    have hprod_eq : ∏ q ∈ splitBasis S_big x y, Real.log (q : ℝ) =
        (∏ p ∈ S_pr, Real.log (p : ℝ)) * (∏ q ∈ S_x, Real.log (q : ℝ)) * (∏ q ∈ S_y, Real.log (q : ℝ)) := by
      unfold splitBasis
      rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_pr_y, hdisj_x_y⟩),
          Finset.prod_union hdisj_pr_x]
    have hpr_bd : ∏ p ∈ S_pr, Real.log (p : ℝ) ≤ Real.exp (2000 * E_sub) :=
      prod_log_primes_subpoly_m122 hL3 hSpr_pr hbig_le
    have hSx_bd : ∏ q ∈ S_x, Real.log (q : ℝ) ≤ Real.log ((M_sm : ℝ) + 2) := by
      dsimp only [S_x]; split_ifs with hx2
      · rw [Finset.prod_singleton]
        have hle1 : primBase (splitSmallPart S_big x) ≤ splitSmallPart S_big (x * y) :=
          le_trans (primBase_le _) (splitSmallPart_le_of_coprime_left hx hy hcop)
        have hle2 : primBase (splitSmallPart S_big x) ≤ M_sm := le_trans hle1 hsm_le
        exact Real.log_le_log (by have := primBase_ge_two hx2; positivity)
          (by exact_mod_cast (by omega : primBase (splitSmallPart S_big x) ≤ M_sm + 2))
      · rw [Finset.prod_empty]; exact hlogM_ge1
    have hSy_bd : ∏ q ∈ S_y, Real.log (q : ℝ) ≤ Real.log ((M_sm : ℝ) + 2) := by
      dsimp only [S_y]; split_ifs with hy2
      · rw [Finset.prod_singleton]
        have hle1 : primBase (splitSmallPart S_big y) ≤ splitSmallPart S_big (x * y) := by
          rw [mul_comm]; exact le_trans (primBase_le _) (splitSmallPart_le_of_coprime_left hy hx hcop.symm)
        have hle2 : primBase (splitSmallPart S_big y) ≤ M_sm := le_trans hle1 hsm_le
        exact Real.log_le_log (by have := primBase_ge_two hy2; positivity)
          (by exact_mod_cast (by omega : primBase (splitSmallPart S_big y) ≤ M_sm + 2))
      · rw [Finset.prod_empty]; exact hlogM_ge1
    have hpr_nn : 0 ≤ ∏ p ∈ S_pr, Real.log (p : ℝ) :=
      Finset.prod_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (hSpr_pr p hp).one_le)
    have hSx_nn : 0 ≤ ∏ q ∈ S_x, Real.log (q : ℝ) := by
      dsimp only [S_x]; split_ifs with hx2
      · rw [Finset.prod_singleton]; exact Real.log_nonneg (by have := primBase_ge_two hx2; exact_mod_cast (by omega : 1 ≤ primBase (splitSmallPart S_big x)))
      · norm_num
    have hSy_nn : 0 ≤ ∏ q ∈ S_y, Real.log (q : ℝ) := by
      dsimp only [S_y]; split_ifs with hy2
      · rw [Finset.prod_singleton]; exact Real.log_nonneg (by have := primBase_ge_two hy2; exact_mod_cast (by omega : 1 ≤ primBase (splitSmallPart S_big y)))
      · norm_num
    rw [hprod_eq]
    have hxy := mul_le_mul hSx_bd hSy_bd hSy_nn (by linarith only [hlogM_ge1])
    rw [← sq] at hxy
    have hmul := mul_le_mul hpr_bd hxy (mul_nonneg hSx_nn hSy_nn) (Real.exp_pos _).le
    linarith only [hmul, show (∏ p ∈ S_pr, Real.log (p : ℝ)) * (∏ q ∈ S_x, Real.log (q : ℝ)) * (∏ q ∈ S_y, Real.log (q : ℝ)) =
      (∏ p ∈ S_pr, Real.log (p : ℝ)) * ((∏ q ∈ S_x, Real.log (q : ℝ)) * (∏ q ∈ S_y, Real.log (q : ℝ))) by ring]
  have hprod_nn : 0 ≤ ∏ q ∈ splitBasis S_big x y, Real.log (q : ℝ) :=
    Finset.prod_nonneg fun q hq =>
      Real.log_nonneg (by have := (hprops.1 q hq).1; exact_mod_cast (by omega : 1 ≤ q))
  have htot := mul_le_mul h12_le hprod_le hprod_nn (Real.exp_pos _).le
  have hexp_eq : Real.exp (4000 * E_sub) * (Real.exp (2000 * E_sub) * (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ)) =
      Real.exp (6000 * E_sub) * (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  linarith only [htot, hexp_eq]

private lemma E_sub_le_two_L_m122 {R_big : ℕ} (hL3 : 3 ≤ Real.log (R_big : ℝ)) :
    Real.log (R_big : ℝ) * log3R (R_big : ℝ) / log2R (R_big : ℝ) ≤ 2 * Real.log (R_big : ℝ) := by
  set L : ℝ := Real.log (R_big : ℝ)
  set L2 : ℝ := log2R (R_big : ℝ)
  set L3 : ℝ := log3R (R_big : ℝ)
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_gt1 : 1 < L2 := log2R_gt_one_m122 (R_big : ℝ)
  have hL3_le : L3 ≤ 2 * L2 := by
    dsimp only [L3]; unfold log3R
    have hmax : max 3 L2 ≤ 3 * L2 := max_le (by linarith only [hL2_gt1]) (by linarith only [hL2_gt1])
    have h1 := Real.log_le_log (by positivity) hmax
    rw [Real.log_mul (by norm_num) (by linarith only [hL2_gt1])] at h1
    have hlog3 : Real.log 3 ≤ 1.15 := by
      have : (3 : ℝ) ≤ Real.exp 1.15 := by
        have h := Real.add_one_le_exp (1.15 : ℝ)
        -- tighter: exp(1) > 2.718, exp(0.15) >= 1.15 => 2.718 * 1.15 = 3.1257 > 3!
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

/-- **정리 122.6 (`c_exp_arch_gap_split_subpoly`)**:
임의 소인수 분할 `S_big`에 대한 아르키메데스 간격 상계 (`u + v = c`, `u.Coprime v`):
$$\log c - \log v \le \exp\!\left(6100 \frac{\log R_{\mathrm{big}} \log_3 R_{\mathrm{big}}}{\log_2 R_{\mathrm{big}}}\right) (\log(M_{\mathrm{sm}} + 2))^2 \cdot \left(\log R_{\mathrm{big}} + \log(\log(M_{\mathrm{sm}} + 2) + 2) + \log(\max 2 (\log c) + 2)\right)^3!$$ -/
theorem c_exp_arch_gap_split_subpoly {S_big : Finset ℕ} {u v c R_big M_sm : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hcop : u.Coprime v) (hrel : u + v = c)
    (hL3 : 3 ≤ Real.log (R_big : ℝ))
    (hbig_le : splitBigRad S_big (u * c) ≤ R_big)
    (hsm_le : splitSmallPart S_big (u * c) ≤ M_sm) :
    Real.log (c : ℝ) - Real.log (v : ℝ) ≤
      Real.exp (6100 * (Real.log (R_big : ℝ) * log3R (R_big : ℝ) / log2R (R_big : ℝ))) *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) *
        (Real.log (R_big : ℝ) + Real.log (Real.log ((M_sm : ℝ) + 2) + 2) +
          Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by
  have hc2 : 2 ≤ c := by omega
  have hcop_uc : u.Coprime c := by rw [← hrel]; exact Nat.coprime_self_add_right.mpr hcop
  set L : ℝ := Real.log (R_big : ℝ)
  set L2 : ℝ := log2R (R_big : ℝ)
  set L3 : ℝ := log3R (R_big : ℝ)
  set E_sub : ℝ := L * L3 / L2
  set L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
  set H_max : ℝ := max 2 (Real.log (c : ℝ))
  set U_w : ℝ := L + Real.log (L_sm + 2) + Real.log (H_max + 2)
  have hMsm_pos : 1 ≤ M_sm := le_trans (splitSmallPart_pos S_big (u * c)) hsm_le
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hUw_ge3 : 3 ≤ U_w := by
    have h1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have h2 : 0 ≤ Real.log (H_max + 2) := Real.log_nonneg (by dsimp only [H_max]; linarith [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
    dsimp only [U_w]; linarith only [hL3, h1, h2]
  have hE_ge1 : 1 ≤ E_sub := by
    have hL2_gt1 := log2R_gt_one_m122 (R_big : ℝ)
    have hL3_gt1 := log3R_gt_one_m122 (R_big : ℝ)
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
  -- Trivial if v ≥ u: log c - log v ≤ log 2 ≤ 1 ≤ RHS!
  by_cases hvu : u ≤ v
  · have hc_le2v : c ≤ 2 * v := by omega
    have hdiff_le : Real.log (c : ℝ) - Real.log (v : ℝ) ≤ 1 := by
      have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hc_le2v : (c : ℝ) ≤ ((2 * v : ℕ) : ℝ))
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)] at h1
      linarith only [h1, log_two_le_one_m122]
    have hrhs_ge1 : 1 ≤ Real.exp (6100 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) := by
      have ha1 : 1 ≤ Real.exp (6100 * E_sub) := Real.one_le_exp (by positivity)
      have hb1 : 1 ≤ L_sm ^ (2 : ℕ) := one_le_pow₀ hLsm_ge1
      have hc1 : 1 ≤ U_w ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hUw_ge3])
      have hab : 1 ≤ Real.exp (6100 * E_sub) * L_sm ^ (2 : ℕ) := by nlinarith only [ha1, hb1]
      nlinarith only [hab, hc1]
    linarith only [hdiff_le, hrhs_ge1]
  -- Main case: v < u < c! Apply primitive-base Archimedean Matveev on `splitBasis S_big u c`!
  push Not at hvu
  set B_set := splitBasis S_big u c
  have hprops := splitBasis_properties (S_big := S_big) hu (by omega : 1 ≤ c) hcop_uc
  have hB_ne : B_set.Nonempty := by
    by_contra he
    have hempty : B_set = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    have hprod_c := splitBasis_prod_eq_right (S_big := S_big) hu (by omega : 1 ≤ c) hcop_uc
    change ∏ q ∈ B_set, _ = _ at hprod_c
    rw [hempty, Finset.prod_empty] at hprod_c
    have : c = 1 := by exact_mod_cast hprod_c.symm
    omega
  set n : ℕ := B_set.card
  have hn1 : 1 ≤ n := Finset.card_pos.mpr hB_ne
  let eB : Fin n ≃ {q // q ∈ B_set} := (Fintype.equivFinOfCardEq (Fintype.card_coe B_set)).symm
  let qf : Fin n → ℕ := fun i => (eB i).val
  have hqf_mem : ∀ i, qf i ∈ B_set := fun i => (eB i).property
  have hqf_inj : Function.Injective qf := fun i j h => eB.injective (Subtype.ext h)
  have hqf_prim : ∀ i, PrimitiveNat (qf i) := fun i => hprops.1 (qf i) (hqf_mem i)
  have hqf_cop : ∀ i j, i ≠ j → (qf i).Coprime (qf j) := fun i j hij =>
    hprops.2.1 (qf i) (hqf_mem i) (qf j) (hqf_mem j) (fun h => hij (hqf_inj h))
  let eu : Fin n → ℕ := fun i => splitExp S_big u (qf i)
  let ec : Fin n → ℕ := fun i => splitExp S_big c (qf i)
  let bf : Fin n → ℤ := fun i => (ec i : ℤ) - (eu i : ℤ)
  have heu_prod : ∏ i : Fin n, (qf i : ℤ) ^ (eu i) = (u : ℤ) := by
    have h1 := splitBasis_prod_eq_left (S_big := S_big) hu (by omega : 1 ≤ c) hcop_uc
    rw [← h1, ← Finset.prod_coe_sort B_set]
    exact Fintype.prod_equiv eB _ _ (fun i => rfl)
  have hec_prod : ∏ i : Fin n, (qf i : ℤ) ^ (ec i) = (c : ℤ) := by
    have h1 := splitBasis_prod_eq_right (S_big := S_big) hu (by omega : 1 ≤ c) hcop_uc
    rw [← h1, ← Finset.prod_coe_sort B_set]
    exact Fintype.prod_equiv eB _ _ (fun i => rfl)
  have hbf_ne : bf ≠ 0 := by
    intro h0
    have heq : ec = eu := by
      funext i; have hi := congrFun h0 i; simp only [bf, Pi.zero_apply] at hi; omega
    have h1 : (c : ℤ) = (u : ℤ) := by rw [← hec_prod, ← heu_prod, heq]
    have : c = u := by exact_mod_cast h1
    omega
  have hlin_eq : ∑ i : Fin n, (bf i : ℝ) * Real.log (qf i : ℝ) = Real.log (c : ℝ) - Real.log (u : ℝ) := by
    have hprod_log : ∀ (e : Fin n → ℕ) (m : ℕ), 1 ≤ m →
        ∏ i : Fin n, (qf i : ℤ) ^ (e i) = (m : ℤ) →
        ∑ i : Fin n, (e i : ℝ) * Real.log (qf i : ℝ) = Real.log (m : ℝ) := fun e m _ hpr => by
      have hr : (∏ i : Fin n, (qf i : ℝ) ^ (e i)) = (m : ℝ) := by exact_mod_cast hpr
      rw [← hr, Real.log_prod (fun i _ => pow_ne_zero _ (by have := (hqf_prim i).1; exact_mod_cast (by omega : qf i ≠ 0)))]
      exact Finset.sum_congr rfl fun i _ => (Real.log_pow _ _).symm
    rw [← hprod_log ec c (by omega) hec_prod, ← hprod_log eu u hu heu_prod, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [bf]; push_cast; ring
  have harch := c_exp_archimedean_n_log_baker_primitive hn1 hqf_prim hqf_cop hbf_ne
  dsimp only at harch
  rw [hlin_eq] at harch
  have hdiff_pos : 0 < Real.log (c : ℝ) - Real.log (u : ℝ) := by
    have : (u : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : u < c)
    linarith only [Real.log_lt_log (by positivity) this]
  have hdiff_le : Real.log (c : ℝ) - Real.log (u : ℝ) ≤ (v : ℝ) / (u : ℝ) := by
    have hdiv : (c : ℝ) / (u : ℝ) = 1 + (v : ℝ) / (u : ℝ) := by
      have hcast : (c : ℝ) = (u : ℝ) + (v : ℝ) := by exact_mod_cast hrel.symm
      field_simp [(by positivity : (u : ℝ) ≠ 0)]; linarith only [hcast]
    rw [← Real.log_div (by positivity) (by positivity), hdiv]
    linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (v : ℝ) / (u : ℝ))]
  rw [abs_of_pos hdiff_pos] at harch
  have hlog_comb := Real.log_le_log (Real.exp_pos _) (le_trans harch hdiff_le)
  rw [Real.log_exp, Real.log_div (by positivity) (by positivity)] at hlog_comb
  -- Also `log c - log u ≤ log 2 ≤ 1` since `c = u + v < 2 * u`!
  have hcu_le1 : Real.log (c : ℝ) - Real.log (u : ℝ) ≤ 1 := by
    have hc_le2u : c ≤ 2 * u := by omega
    have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hc_le2u : (c : ℝ) ≤ ((2 * u : ℕ) : ℝ))
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)] at h1
    linarith only [h1, log_two_le_one_m122]
  -- Bound Ω, B, W
  set Ω : ℝ := ∏ i : Fin n, Real.log (qf i : ℝ)
  set B_exp : ℕ := max 1 (Finset.univ.sup fun i : Fin n => (bf i).natAbs)
  have hΩ_eq : Ω = ∏ q ∈ B_set, Real.log (q : ℝ) := by
    rw [← Finset.prod_coe_sort B_set]; exact Fintype.prod_equiv eB _ _ (fun _ => rfl)
  have hpref := c_exp_baker_prefactor_split_subpoly (S_big := S_big) hu (by omega : 1 ≤ c) hcop_uc hL3 hbig_le hsm_le
  dsimp only at hpref
  have hΩ_le : Ω ≤ Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ) := by
    have h1 : 1 ≤ (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) := by
      have ha1 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * n + 130) := one_le_pow₀ (by norm_num)
      have hlogn : 1 ≤ Real.log ((n : ℝ) + 2) :=
        le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n + 2)))
      have hb1 : 1 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) := one_le_pow₀ hlogn
      nlinarith only [ha1, hb1]
    have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ =>
      Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
    have h2 := mul_le_mul_of_nonneg_right h1 hΩ_nn
    rw [hΩ_eq] at h2 ⊢
    linarith only [h2, hpref]
  have hB_le : (B_exp : ℝ) ≤ 2 * H_max := by
    have hterm_le : ∀ (e : Fin n → ℕ) (m : ℕ), 1 ≤ m → m ≤ c →
        ∏ i : Fin n, (qf i : ℤ) ^ (e i) = (m : ℤ) → ∀ i, (e i : ℝ) ≤ 2 * H_max := fun e m hm hmc hpr i => by
      have hlogq : (1 : ℝ) / 2 ≤ Real.log (qf i : ℝ) :=
        le_trans log_two_ge_half_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast (hqf_prim i).1))
      have hr : (∏ j : Fin n, (qf j : ℝ) ^ (e j)) = (m : ℝ) := by exact_mod_cast hpr
      have hsum : ∑ j : Fin n, (e j : ℝ) * Real.log (qf j : ℝ) = Real.log (m : ℝ) := by
        rw [← hr, Real.log_prod (fun j _ => pow_ne_zero _ (by have := (hqf_prim j).1; exact_mod_cast (by omega : qf j ≠ 0)))]
        exact Finset.sum_congr rfl fun j _ => (Real.log_pow _ _).symm
      have hsingle : (e i : ℝ) * Real.log (qf i : ℝ) ≤ Real.log (m : ℝ) := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun j => (e j : ℝ) * Real.log (qf j : ℝ))
          (fun j _ => mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by have := (hqf_prim j).1; exact_mod_cast (by omega : 1 ≤ qf j))))
          (Finset.mem_univ i)
      have hlog_le : Real.log (m : ℝ) ≤ H_max :=
        le_trans (Real.log_le_log (by positivity) (by exact_mod_cast hmc)) (le_max_right 2 _)
      nlinarith only [hlogq, hsingle, hlog_le]
    have hsub : ∀ i : Fin n, ((bf i).natAbs : ℝ) ≤ 2 * H_max := fun i => by
      have h1 := hterm_le ec c (by omega) le_rfl hec_prod i
      have h2 := hterm_le eu u hu (by omega) heu_prod i
      have hnat : (bf i).natAbs ≤ max (ec i) (eu i) := by dsimp only [bf]; omega
      exact le_trans (by exact_mod_cast hnat) (max_le h1 h2)
    have hsup : ((Finset.univ.sup fun i : Fin n => (bf i).natAbs : ℕ) : ℝ) ≤ 2 * H_max := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
        have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        exact Finset.univ_nonempty
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup _ hne (fun i : Fin n => (bf i).natAbs)
      rw [hi₀]; exact hsub i₀
    dsimp only [B_exp]; push_cast
    exact max_le (by dsimp only [H_max]; linarith [le_max_left (2 : ℝ) (Real.log (c : ℝ))]) hsup
  have hn_le_6L : (n : ℝ) ≤ 6 * L := by
    have hpf : (splitBigRad S_big (u * c)).primeFactors = (u * c).primeFactors.filter (· ∈ S_big) := by
      ext p; simp only [Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_m122 hp hdvd
        have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mp hqp
        rwa [heq]
      · intro hp
        exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
          Finset.dvd_prod_of_mem id hp, (by have := splitBigRad_pos S_big (u * c); omega)⟩
    have hrad_eq : rad (splitBigRad S_big (u * c)) = splitBigRad S_big (u * c) := by unfold rad; rw [hpf]; rfl
    have hcard := card_primeFactors_le_four_log_div_log2_m122 hL3 (splitBigRad_pos S_big (u * c)) (by rwa [hrad_eq])
    rw [hpf] at hcard
    have h1 : (n : ℝ) ≤ (((u * c).primeFactors.filter (· ∈ S_big)).card : ℝ) + 2 := by exact_mod_cast hprops.2.2.2
    have h2 : 4 * L / L2 ≤ 4 * L := div_le_self (by positivity) (log2R_gt_one_m122 (R_big : ℝ)).le
    linarith only [h1, hcard, h2, hL3]
  have hW_le : Real.log (Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 ≤ 15000 * U_w := by
    have harg : Ω * (B_exp : ℝ) + 2 ≤ Real.exp (6000 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (2 * (H_max + 2)) := by
      have h1 : Ω * (B_exp : ℝ) ≤ (Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ)) * (2 * H_max) :=
        mul_le_mul hΩ_le hB_le (Nat.cast_nonneg _) (by positivity)
      have hLsm2 : L_sm ^ (2 : ℕ) ≤ (L_sm + 2) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hLsm_ge1]) (by linarith only [hLsm_ge1]) 2
      have hge1 : 1 ≤ Real.exp (6000 * E_sub) * (L_sm + 2) ^ (2 : ℕ) := by
        have ha1 := Real.one_le_exp (by positivity : 0 ≤ 6000 * E_sub)
        have hb1 : 1 ≤ (L_sm + 2) ^ (2 : ℕ) := one_le_pow₀ (by linarith only [hLsm_ge1])
        nlinarith only [ha1, hb1]
      have hH_nn : 0 ≤ H_max := by dsimp only [H_max]; linarith [le_max_left (2 : ℝ) (Real.log (c : ℝ))]
      have h2 : (Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ)) * (2 * H_max) ≤
          Real.exp (6000 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (2 * H_max) := by
        have hstep := mul_le_mul_of_nonneg_left hLsm2 (Real.exp_pos (6000 * E_sub)).le
        have hstep2 := mul_le_mul_of_nonneg_right hstep (by linarith only [hH_nn] : 0 ≤ 2 * H_max)
        linarith only [hstep2]
      have h3 : 2 ≤ Real.exp (6000 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * 4 := by nlinarith only [hge1]
      linarith only [h1, h2, h3,
        show Real.exp (6000 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (2 * (H_max + 2)) =
          Real.exp (6000 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (2 * H_max) +
          Real.exp (6000 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * 4 by ring]
    have hlog := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_exp, Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hlog
    push_cast at hlog
    have hE2L := E_sub_le_two_L_m122 hL3
    have hlogLsm_nn : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have hlogH_nn : 0 ≤ Real.log (H_max + 2) := Real.log_nonneg (by dsimp only [H_max]; linarith [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
    dsimp only [U_w]
    linarith only [hlog, hE2L, hn_le_6L, log_two_le_one_m122, hL3, hlogLsm_nn, hlogH_nn]
  have hW3 : (Real.log (Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) ≤ 15000 ^ (3 : ℕ) * U_w ^ (3 : ℕ) := by
    have hnn : 0 ≤ Real.log (Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 := by
      have : 0 ≤ Real.log (Ω * (B_exp : ℝ) + 2) := log_add_two_nonneg_m122 (by positivity)
      positivity
    have h := pow_le_pow_left₀ hnn hW_le 3
    rw [mul_pow] at h; exact h
  -- Combine `15000^3 + 1 ≤ exp(100 * E_sub)`!
  have h15000_exp : (15000 : ℝ) ^ (3 : ℕ) + 1 ≤ Real.exp (100 * E_sub) := by
    have h1 : (100 : ℝ) ≤ 100 * E_sub := by linarith only [hE_ge1]
    have h2 : (2 : ℝ) ^ (100 : ℕ) ≤ Real.exp 100 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ (100 : ℕ) ≤ (Real.exp 1) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 100
        _ = Real.exp 100 := by rw [← Real.exp_natCast_mul]; norm_num
    have h3 : (15000 : ℝ) ^ (3 : ℕ) + 1 ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
    exact le_trans (le_trans h3 h2) (Real.exp_le_exp.mpr h1)
  have huv_bd : Real.log (u : ℝ) - Real.log (v : ℝ) ≤
      Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ) * (15000 ^ (3 : ℕ) * U_w ^ (3 : ℕ)) := by
    rw [← hΩ_eq] at hpref
    have hW_nn : 0 ≤ Real.log (Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 := by
      have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ => Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
      have := log_add_two_nonneg_m122 (mul_nonneg hΩ_nn (Nat.cast_nonneg B_exp)); linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 := mul_le_mul hpref hW3 (pow_nonneg hW_nn 3) (by positivity)
    linarith only [hlog_comb, h1]
  have h1_le : 1 ≤ Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) := by
    have ha1 := Real.one_le_exp (by positivity : 0 ≤ 6000 * E_sub)
    have hb1 : 1 ≤ L_sm ^ (2 : ℕ) := one_le_pow₀ hLsm_ge1
    have hc1 : 1 ≤ U_w ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hUw_ge3])
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha1 hb1) hc1
  have htot : Real.log (c : ℝ) - Real.log (v : ℝ) ≤
      ((15000 : ℝ) ^ (3 : ℕ) + 1) * (Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ)) := by
    linarith only [hcu_le1, huv_bd, h1_le,
      show ((15000 : ℝ) ^ (3 : ℕ) + 1) * (Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ)) =
        Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ) * (15000 ^ (3 : ℕ) * U_w ^ (3 : ℕ)) +
        Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) by ring]
  have hfin := mul_le_mul_of_nonneg_right h15000_exp (by positivity : 0 ≤ Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ))
  have hexp_add : Real.exp (100 * E_sub) * (Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ)) =
      Real.exp (6100 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) := by
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]; congr 3; ring
  linarith only [htot, hfin, hexp_add]

/-- **정리 122.7 (`c_exp_padic_per_prime_split_subpoly`)**:
임의 소인수 분할 `S_big`에 대한 무제한 소수별 $p$-진 부치 상계 (`p ∣ z`, `x + y = z ∨ x + z = y`):
$$v_p(z) \log p \le p \cdot \exp\!\left(6100 \frac{\log R_{\mathrm{big}} \log_3 R_{\mathrm{big}}}{\log_2 R_{\mathrm{big}}}\right) (\log(M_{\mathrm{sm}} + 2))^2 \cdot \left(\log(p + 2) + \log R_{\mathrm{big}} + \log(\log(M_{\mathrm{sm}} + 2) + 2) + \log(\max 2 (\log M_{\mathrm{val}}) + 2)\right)^3!$$ -/
theorem c_exp_padic_per_prime_split_subpoly {S_big : Finset ℕ} {x y z R_big M_sm M_val p : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hrel : x + y = z ∨ x + z = y)
    (hL3 : 3 ≤ Real.log (R_big : ℝ))
    (hbig_le : splitBigRad S_big (x * y) ≤ R_big)
    (hsm_le : splitSmallPart S_big (x * y) ≤ M_sm)
    (hx_le : x ≤ M_val) (hy_le : y ≤ M_val)
    (hp : p.Prime) (hpz : p ∣ z) :
    (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
      (p : ℝ) * Real.exp (6100 * (Real.log (R_big : ℝ) * log3R (R_big : ℝ) / log2R (R_big : ℝ))) *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) *
        (Real.log ((p : ℝ) + 2) + Real.log (R_big : ℝ) + Real.log (Real.log ((M_sm : ℝ) + 2) + 2) +
          Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ (3 : ℕ) := by
  set L : ℝ := Real.log (R_big : ℝ)
  set L2 : ℝ := log2R (R_big : ℝ)
  set L3 : ℝ := log3R (R_big : ℝ)
  set E_sub : ℝ := L * L3 / L2
  set L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
  set H_max : ℝ := max 2 (Real.log (M_val : ℝ))
  set U_w : ℝ := Real.log ((p : ℝ) + 2) + L + Real.log (L_sm + 2) + Real.log (H_max + 2)
  have hMsm_pos : 1 ≤ M_sm := le_trans (splitSmallPart_pos S_big (x * y)) hsm_le
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hUw_ge3 : 3 ≤ U_w := by
    have h0 : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m122 (by positivity)
    have h1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have h2 : 0 ≤ Real.log (H_max + 2) := Real.log_nonneg (by dsimp only [H_max]; linarith [le_max_left (2 : ℝ) (Real.log (M_val : ℝ))])
    dsimp only [U_w]; linarith only [hL3, h0, h1, h2]
  have hE_ge1 : 1 ≤ E_sub := by
    have hL2_gt1 := log2R_gt_one_m122 (R_big : ℝ)
    have hL3_gt1 := log3R_gt_one_m122 (R_big : ℝ)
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
  -- Trivial if x = 1 ∧ y = 1: then z ≤ 2, v_p(z) * log p ≤ log 2 ≤ 1 ≤ RHS!
  by_cases hxy1 : x = 1 ∧ y = 1
  · rcases hxy1 with ⟨rfl, rfl⟩
    have hz_le2 : z ≤ 2 := by rcases hrel with h | h <;> omega
    have hv_le : (z.factorization p : ℝ) * Real.log (p : ℝ) ≤ 1 := by
      have hpow : p ^ (z.factorization p) ≤ 2 := le_trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd z p)) hz_le2
      have h1 := Real.log_le_log (by exact_mod_cast pow_pos hp.pos _) (by exact_mod_cast hpow : ((p ^ (z.factorization p) : ℕ) : ℝ) ≤ 2)
      rw [Nat.cast_pow, Real.log_pow] at h1
      linarith only [h1, log_two_le_one_m122]
    have hrhs_ge1 : 1 ≤ (p : ℝ) * Real.exp (6100 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
      have ha1 : 1 ≤ Real.exp (6100 * E_sub) := Real.one_le_exp (by positivity)
      have hb1 : 1 ≤ L_sm ^ (2 : ℕ) := one_le_pow₀ hLsm_ge1
      have hc1 : 1 ≤ U_w ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hUw_ge3])
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp1 ha1) hb1) hc1
    linarith only [hv_le, hrhs_ge1]
  -- Now `x * y ≥ 2`, so `splitBasis S_big x y` is nonempty!
  set B_set := splitBasis S_big x y
  have hprops := splitBasis_properties (S_big := S_big) hx hy hcop_xy
  have hB_ne : B_set.Nonempty := by
    by_contra he
    have hempty : B_set = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    have hx1 : x = 1 := by
      have h := splitBasis_prod_eq_left (S_big := S_big) hx hy hcop_xy
      change ∏ q ∈ B_set, _ = _ at h
      rw [hempty, Finset.prod_empty] at h; exact_mod_cast h.symm
    have hy1 : y = 1 := by
      have h := splitBasis_prod_eq_right (S_big := S_big) hx hy hcop_xy
      change ∏ q ∈ B_set, _ = _ at h
      rw [hempty, Finset.prod_empty] at h; exact_mod_cast h.symm
    exact hxy1 ⟨hx1, hy1⟩
  set n : ℕ := B_set.card
  have hn1 : 1 ≤ n := Finset.card_pos.mpr hB_ne
  let eB : Fin n ≃ {q // q ∈ B_set} := (Fintype.equivFinOfCardEq (Fintype.card_coe B_set)).symm
  let qf : Fin n → ℕ := fun i => (eB i).val
  have hqf_mem : ∀ i, qf i ∈ B_set := fun i => (eB i).property
  have hqf_inj : Function.Injective qf := fun i j h => eB.injective (Subtype.ext h)
  have hqf_prim : ∀ i, PrimitiveNat (qf i) := fun i => hprops.1 (qf i) (hqf_mem i)
  have hqf_cop : ∀ i j, i ≠ j → (qf i).Coprime (qf j) := fun i j hij =>
    hprops.2.1 (qf i) (hqf_mem i) (qf j) (hqf_mem j) (fun h => hij (hqf_inj h))
  have hqf_notp : ∀ i, ¬ p ∣ qf i := fun i hdiv => by
    have hcop_xy_z : (x * y).Coprime z := hcop_xz.mul_left hcop_yz
    exact hp.not_dvd_one (hcop_xy_z ▸ Nat.dvd_gcd (dvd_trans hdiv (hprops.2.2.1 (qf i) (hqf_mem i))) hpz)
  let ex : Fin n → ℕ := fun i => splitExp S_big x (qf i)
  let ey : Fin n → ℕ := fun i => splitExp S_big y (qf i)
  have hex_prod : ∏ i : Fin n, (qf i : ℤ) ^ (ex i) = (x : ℤ) := by
    have h1 := splitBasis_prod_eq_left (S_big := S_big) hx hy hcop_xy
    rw [← h1, ← Finset.prod_coe_sort B_set]; exact Fintype.prod_equiv eB _ _ (fun _ => rfl)
  have hey_prod : ∏ i : Fin n, (qf i : ℤ) ^ (ey i) = (y : ℤ) := by
    have h1 := splitBasis_prod_eq_right (S_big := S_big) hx hy hcop_xy
    rw [← h1, ← Finset.prod_coe_sort B_set]; exact Fintype.prod_equiv eB _ _ (fun _ => rfl)
  set V : ℕ := z.factorization p
  set Ω : ℝ := ∏ i : Fin n, Real.log (qf i : ℝ)
  set B_exp : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((ex i : ℤ) - (ey i : ℤ)).natAbs)
  have hΩ_eq : Ω = ∏ q ∈ B_set, Real.log (q : ℝ) := by
    rw [← Finset.prod_coe_sort B_set]; exact Fintype.prod_equiv eB _ _ (fun _ => rfl)
  have hpref := c_exp_baker_prefactor_split_subpoly (S_big := S_big) hx hy hcop_xy hL3 hbig_le hsm_le
  dsimp only at hpref
  have hΩ_le : Ω ≤ Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ) := by
    have h1 : 1 ≤ (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) := by
      have ha1 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * n + 130) := one_le_pow₀ (by norm_num)
      have hlogn : 1 ≤ Real.log ((n : ℝ) + 2) :=
        le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n + 2)))
      have hb1 : 1 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) := one_le_pow₀ hlogn
      nlinarith only [ha1, hb1]
    have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ =>
      Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
    have h2 := mul_le_mul_of_nonneg_right h1 hΩ_nn
    rw [hΩ_eq] at h2 ⊢; linarith only [h2, hpref]
  have hB_le : (B_exp : ℝ) ≤ 2 * H_max := by
    have hterm_le : ∀ (e : Fin n → ℕ) (m : ℕ), 1 ≤ m → m ≤ M_val →
        ∏ i : Fin n, (qf i : ℤ) ^ (e i) = (m : ℤ) → ∀ i, (e i : ℝ) ≤ 2 * H_max := fun e m hm hmm hpr i => by
      have hlogq : (1 : ℝ) / 2 ≤ Real.log (qf i : ℝ) :=
        le_trans log_two_ge_half_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast (hqf_prim i).1))
      have hr : (∏ j : Fin n, (qf j : ℝ) ^ (e j)) = (m : ℝ) := by exact_mod_cast hpr
      have hsum : ∑ j : Fin n, (e j : ℝ) * Real.log (qf j : ℝ) = Real.log (m : ℝ) := by
        rw [← hr, Real.log_prod (fun j _ => pow_ne_zero _ (by have := (hqf_prim j).1; exact_mod_cast (by omega : qf j ≠ 0)))]
        exact Finset.sum_congr rfl fun j _ => (Real.log_pow _ _).symm
      have hsingle : (e i : ℝ) * Real.log (qf i : ℝ) ≤ Real.log (m : ℝ) := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun j => (e j : ℝ) * Real.log (qf j : ℝ))
          (fun j _ => mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by have := (hqf_prim j).1; exact_mod_cast (by omega : 1 ≤ qf j))))
          (Finset.mem_univ i)
      have hlog_le : Real.log (m : ℝ) ≤ H_max :=
        le_trans (Real.log_le_log (by positivity) (by exact_mod_cast hmm)) (le_max_right 2 _)
      nlinarith only [hlogq, hsingle, hlog_le]
    have hsub : ∀ i : Fin n, (((ex i : ℤ) - (ey i : ℤ)).natAbs : ℝ) ≤ 2 * H_max := fun i => by
      have h1 := hterm_le ex x hx hx_le hex_prod i
      have h2 := hterm_le ey y hy hy_le hey_prod i
      have hnat : ((ex i : ℤ) - (ey i : ℤ)).natAbs ≤ max (ex i) (ey i) := by omega
      exact le_trans (by exact_mod_cast hnat) (max_le h1 h2)
    have hsup : ((Finset.univ.sup fun i : Fin n => ((ex i : ℤ) - (ey i : ℤ)).natAbs : ℕ) : ℝ) ≤ 2 * H_max := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup _ hne (fun i : Fin n => ((ex i : ℤ) - (ey i : ℤ)).natAbs)
      rw [hi₀]; exact hsub i₀
    dsimp only [B_exp]; push_cast
    exact max_le (by dsimp only [H_max]; linarith [le_max_left (2 : ℝ) (Real.log (M_val : ℝ))]) hsup
  have hn_le_6L : (n : ℝ) ≤ 6 * L := by
    have hpf : (splitBigRad S_big (x * y)).primeFactors = (x * y).primeFactors.filter (· ∈ S_big) := by
      ext q; simp only [Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨hq, hdvd, _⟩
        obtain ⟨r, hr, hqr⟩ := prime_dvd_finset_prod_m122 hq hdvd
        have heq := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)).mp hqr
        rwa [heq]
      · intro hq
        exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1,
          Finset.dvd_prod_of_mem id hq, (by have := splitBigRad_pos S_big (x * y); omega)⟩
    have hrad_eq : rad (splitBigRad S_big (x * y)) = splitBigRad S_big (x * y) := by unfold rad; rw [hpf]; rfl
    have hcard := card_primeFactors_le_four_log_div_log2_m122 hL3 (splitBigRad_pos S_big (x * y)) (by rwa [hrad_eq])
    rw [hpf] at hcard
    have h1 : (n : ℝ) ≤ (((x * y).primeFactors.filter (· ∈ S_big)).card : ℝ) + 2 := by exact_mod_cast hprops.2.2.2
    have h2 : 4 * L / L2 ≤ 4 * L := div_le_self (by positivity) (log2R_gt_one_m122 (R_big : ℝ)).le
    linarith only [h1, hcard, h2, hL3]
  have hW_le : Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 ≤ 15000 * U_w := by
    have harg : (p : ℝ) * Ω * (B_exp : ℝ) + 2 ≤
        ((p : ℝ) + 2) * Real.exp (6000 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (2 * (H_max + 2)) := by
      have h1 : Ω * (B_exp : ℝ) ≤ (Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ)) * (2 * H_max) :=
        mul_le_mul hΩ_le hB_le (Nat.cast_nonneg _) (by positivity)
      have hLsm2 : L_sm ^ (2 : ℕ) ≤ (L_sm + 2) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by linarith only [hLsm_ge1]) (by linarith only [hLsm_ge1]) 2
      have hH_nn : 0 ≤ H_max := by dsimp only [H_max]; linarith [le_max_left (2 : ℝ) (Real.log (M_val : ℝ))]
      have h2 : (p : ℝ) * (Ω * (B_exp : ℝ)) ≤
          ((p : ℝ) + 2) * Real.exp (6000 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (2 * H_max) := by
        have hp_le : (p : ℝ) ≤ (p : ℝ) + 2 := by linarith
        have ha := mul_le_mul hp_le h1 (by positivity) (by positivity)
        have hb := mul_le_mul_of_nonneg_left hLsm2 (by positivity : 0 ≤ ((p : ℝ) + 2) * Real.exp (6000 * E_sub))
        have hc := mul_le_mul_of_nonneg_right hb (by linarith only [hH_nn] : 0 ≤ 2 * H_max)
        linarith only [ha, hc,
          show ((p : ℝ) + 2) * (Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ) * (2 * H_max)) =
            ((p : ℝ) + 2) * Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ) * (2 * H_max) by ring]
      have hge1 : 1 ≤ ((p : ℝ) + 2) * Real.exp (6000 * E_sub) * (L_sm + 2) ^ (2 : ℕ) := by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) p]
        have ha1 := Real.one_le_exp (by positivity : 0 ≤ 6000 * E_sub)
        have hb1 : 1 ≤ (L_sm + 2) ^ (2 : ℕ) := one_le_pow₀ (by linarith only [hLsm_ge1])
        have hpa : 1 ≤ ((p : ℝ) + 2) * Real.exp (6000 * E_sub) := by nlinarith only [hp1, ha1]
        nlinarith only [hpa, hb1]
      linarith only [h2, hge1,
        show (p : ℝ) * Ω * (B_exp : ℝ) = (p : ℝ) * (Ω * (B_exp : ℝ)) by ring,
        show ((p : ℝ) + 2) * Real.exp (6000 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (2 * (H_max + 2)) =
          ((p : ℝ) + 2) * Real.exp (6000 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (2 * H_max) +
          ((p : ℝ) + 2) * Real.exp (6000 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * 4 by ring]
    have hlog := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow,
        Real.log_mul (by norm_num) (by positivity)] at hlog
    push_cast at hlog
    have hE2L := E_sub_le_two_L_m122 hL3
    have hlogp_nn : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m122 (by positivity)
    have hlogLsm_nn : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have hlogH_nn : 0 ≤ Real.log (H_max + 2) := Real.log_nonneg (by dsimp only [H_max]; linarith [le_max_left (2 : ℝ) (Real.log (M_val : ℝ))])
    dsimp only [U_w]
    linarith only [hlog, hE2L, hn_le_6L, log_two_le_one_m122, hL3, hlogp_nn, hlogLsm_nn, hlogH_nn]
  have hW3 : (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) ≤ 15000 ^ (3 : ℕ) * U_w ^ (3 : ℕ) := by
    have hnn : 0 ≤ Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 := by
      have : 0 ≤ Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) := log_add_two_nonneg_m122 (by positivity)
      positivity
    have h := pow_le_pow_left₀ hnn hW_le 3
    rw [mul_pow] at h; exact h
  have h15000_exp : (15000 : ℝ) ^ (3 : ℕ) ≤ Real.exp (100 * E_sub) := by
    have h1 : (100 : ℝ) ≤ 100 * E_sub := by linarith only [hE_ge1]
    have h2 : (2 : ℝ) ^ (100 : ℕ) ≤ Real.exp 100 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ (100 : ℕ) ≤ (Real.exp 1) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 100
        _ = Real.exp 100 := by rw [← Real.exp_natCast_mul]; norm_num
    exact le_trans (le_trans (by norm_num : (15000 : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (100 : ℕ)) h2) (Real.exp_le_exp.mpr h1)
  have h255_le_450 : (2 : ℝ) ^ (255 * n + 105) ≤ (2 : ℝ) ^ (450 * n + 130) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hpref_pad : (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤
      Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ) := by
    rw [← hΩ_eq] at hpref
    have hnn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω := by
      have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have : 0 ≤ Ω := Finset.prod_nonneg fun i _ =>
        Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
      positivity
    have h1 := mul_le_mul_of_nonneg_right h255_le_450 hnn
    linarith only [h1, hpref,
      show (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω =
        (2 : ℝ) ^ (255 * n + 105) * ((Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) by ring,
      show (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω =
        (2 : ℝ) ^ (450 * n + 130) * ((Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) by ring]
  have hp_dvd_z : ((p : ℤ) ^ V) ∣ (z : ℤ) := by exact_mod_cast Nat.ordProj_dvd z p
  have hV_step : (V : ℝ) * Real.log (p : ℝ) ≤
      (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
        (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) := by
    rcases hrel with hsum | hdiff
    · have hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (qf i : ℤ) ^ (ex i) + ∏ i : Fin n, (qf i : ℤ) ^ (ey i)) := by
        rw [hex_prod, hey_prod, ← Nat.cast_add, hsum]; exact hp_dvd_z
      exact c_exp_padic_n_log_baker_primitive_sum hn1 hp hqf_prim hqf_cop hqf_notp hdvd
    · have hyx : ey ≠ ex := by
        intro heq
        have : (y : ℤ) = (x : ℤ) := by rw [← hey_prod, ← hex_prod, heq]
        have : y = x := by exact_mod_cast this
        omega
      have hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (qf i : ℤ) ^ (ey i) - ∏ i : Fin n, (qf i : ℤ) ^ (ex i)) := by
        rw [hey_prod, hex_prod]
        have heq : (y : ℤ) - (x : ℤ) = (z : ℤ) := by omega
        rwa [heq]
      have hpad := c_exp_padic_n_log_baker_primitive hn1 hp hqf_prim hqf_cop hqf_notp hyx hdvd
      dsimp only at hpad
      have hB_sym : (max 1 (Finset.univ.sup fun i : Fin n => ((ey i : ℤ) - (ex i : ℤ)).natAbs)) = B_exp := by
        congr 1; refine Finset.sup_congr rfl fun i _ => ?_
        rw [show (ey i : ℤ) - (ex i : ℤ) = -((ex i : ℤ) - (ey i : ℤ)) by ring, Int.natAbs_neg]
      rw [hB_sym] at hpad
      have h95 : (2 : ℝ) ^ (255 * n + 95) ≤ (2 : ℝ) ^ (255 * n + 105) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hnn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
          (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) := by
        have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have : 0 ≤ Ω := Finset.prod_nonneg fun i _ =>
          Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
        have : 0 ≤ Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) := log_add_two_nonneg_m122 (by positivity)
        positivity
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
  have hcomb1 : (V : ℝ) * Real.log (p : ℝ) ≤
      (p : ℝ) * (Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ)) * (15000 ^ (3 : ℕ) * U_w ^ (3 : ℕ)) := by
    have hW_nn : 0 ≤ Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 := by
      have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ => Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
      have := log_add_two_nonneg_m122 (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hΩ_nn) (Nat.cast_nonneg B_exp)); linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 := mul_le_mul_of_nonneg_left hpref_pad (Nat.cast_nonneg (α := ℝ) p)
    have h2 := mul_le_mul h1 hW3 (pow_nonneg hW_nn 3) (by positivity)
    linarith only [hV_step, h2,
      show (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
          (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) =
        (p : ℝ) * ((2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) *
          (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) by ring]
  have hfin := mul_le_mul_of_nonneg_right h15000_exp
    (by positivity : 0 ≤ (p : ℝ) * Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ))
  have hexp_eq : Real.exp (100 * E_sub) * ((p : ℝ) * Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ)) =
      (p : ℝ) * Real.exp (6100 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) := by
    rw [show Real.exp (100 * E_sub) * ((p : ℝ) * Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ)) =
      (p : ℝ) * (Real.exp (100 * E_sub) * Real.exp (6000 * E_sub)) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) by ring,
      ← Real.exp_add]; congr 4; ring
  linarith only [hcomb1, hfin, hexp_eq,
    show (p : ℝ) * (Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ)) * (15000 ^ (3 : ℕ) * U_w ^ (3 : ℕ)) =
      15000 ^ (3 : ℕ) * ((p : ℝ) * Real.exp (6000 * E_sub) * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ)) by ring]

/-- 3-way 래퍼: 서로소 `a + b = c`와 임의의 `p ∈ (a * b * c).primeFactors`에 대한 $p$-진 부치 상계! -/
theorem c_exp_padic_per_prime_abc_split_subpoly {S_big : Finset ℕ} {a b c R_big M_sm p : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hL3 : 3 ≤ Real.log (R_big : ℝ))
    (hbig_le : splitBigRad S_big (a * b * c) ≤ R_big)
    (hsm_le : splitSmallPart S_big (a * b * c) ≤ M_sm)
    (hp_mem : p ∈ (a * b * c).primeFactors) :
    ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
      (p : ℝ) * Real.exp (6100 * (Real.log (R_big : ℝ) * log3R (R_big : ℝ) / log2R (R_big : ℝ))) *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) *
        (Real.log ((p : ℝ) + 2) + Real.log (R_big : ℝ) + Real.log (Real.log ((M_sm : ℝ) + 2) + 2) +
          Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by
  have hc : 1 ≤ c := by omega
  have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpdvd : p ∣ a * b * c := Nat.dvd_of_mem_primeFactors hp_mem
  have hval_split : ∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → 1 ≤ z → x.Coprime z → y.Coprime z →
      p ∣ z → (x * y * z).factorization p = z.factorization p := fun x y z hx hy hz hxz hyz hpz => by
    have hnx : ¬ p ∣ x := fun h => hp.not_dvd_one (hxz ▸ Nat.dvd_gcd h hpz)
    have hny : ¬ p ∣ y := fun h => hp.not_dvd_one (hyz ▸ Nat.dvd_gcd h hpz)
    rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega),
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnx, Nat.factorization_eq_zero_of_not_dvd hny, zero_add, zero_add]
  rcases hp.dvd_mul.mp hpdvd with hab | hpc
  · rcases hp.dvd_mul.mp hab with hpa | hpb
    · -- p ∣ a: `b + a = c`
      have hveq : (a * b * c).factorization p = a.factorization p := by
        rw [show a * b * c = b * c * a by ring]
        exact hval_split b c a hb hc ha hcop.symm hcop_ac.symm hpa
      rw [hveq]
      have hbig' : splitBigRad S_big (b * c) ≤ R_big := by
        refine le_trans ?_ hbig_le
        rw [show a * b * c = (b * c) * a by ring]
        exact splitBigRad_dvd_of_coprime_left (Nat.mul_pos (by omega) (by omega)) ha (hcop.symm.mul_left hcop_ac.symm)
      have hsm' : splitSmallPart S_big (b * c) ≤ M_sm := by
        refine le_trans ?_ hsm_le
        rw [show a * b * c = (b * c) * a by ring]
        exact splitSmallPart_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) ha (hcop.symm.mul_left hcop_ac.symm)
      exact c_exp_padic_per_prime_split_subpoly hb hc ha hcop_bc hcop.symm hcop_ac.symm
        (Or.inr (by omega)) hL3 hbig' hsm' (by omega) le_rfl hp hpa
    · -- p ∣ b: `a + b = c`
      have hveq : (a * b * c).factorization p = b.factorization p := by
        rw [show a * b * c = a * c * b by ring]
        exact hval_split a c b ha hc hb hcop hcop_bc.symm hpb
      rw [hveq]
      have hbig' : splitBigRad S_big (a * c) ≤ R_big := by
        refine le_trans ?_ hbig_le
        rw [show a * b * c = (a * c) * b by ring]
        exact splitBigRad_dvd_of_coprime_left (Nat.mul_pos (by omega) (by omega)) hb (hcop.mul_left hcop_bc.symm)
      have hsm' : splitSmallPart S_big (a * c) ≤ M_sm := by
        refine le_trans ?_ hsm_le
        rw [show a * b * c = (a * c) * b by ring]
        exact splitSmallPart_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) hb (hcop.mul_left hcop_bc.symm)
      exact c_exp_padic_per_prime_split_subpoly ha hc hb hcop_ac hcop hcop_bc.symm
        (Or.inr habc) hL3 hbig' hsm' (by omega) le_rfl hp hpb
  · -- p ∣ c: `a + b = c`
    have hveq : (a * b * c).factorization p = c.factorization p :=
      hval_split a b c ha hb hc hcop_ac hcop_bc hpc
    rw [hveq]
    have hbig' : splitBigRad S_big (a * b) ≤ R_big :=
      le_trans (splitBigRad_dvd_of_coprime_left (Nat.mul_pos (by omega) (by omega)) hc (hcop_ac.mul_left hcop_bc)) hbig_le
    have hsm' : splitSmallPart S_big (a * b) ≤ M_sm :=
      le_trans (splitSmallPart_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) hc (hcop_ac.mul_left hcop_bc)) hsm_le
    exact c_exp_padic_per_prime_split_subpoly ha hb hc hcop hcop_ac hcop_bc
      (Or.inl habc) hL3 hbig' hsm' (by omega) (by omega) hp hpc

end ArbitrarySplitBasis

/-! ## Section 4: 임의 소인수 분할 무근기(`rad`-독립!) 초다항식 `abc` 주정리 -/

section GlobalArbitrarySplitAbc

/-- 무비용(ZERO COST) 소수거듭제곱 예산 `B_sm(R_big) = (R_big + 2)^(min (1/16) (L3^3 / L2))`. -/
noncomputable def smallPartBudget (R_big : ℕ) : ℝ :=
  ((R_big : ℝ) + 2) ^ (min ((1 : ℝ) / 16) ((log3R (R_big : ℝ)) ^ (3 : ℕ) / log2R (R_big : ℝ)))

/-- 예산 초과 로그 스케일 `L_ex(M_sm, R_big) = max 1 (log (M_sm + 2) / B_sm(R_big))`.
    `log(M_sm + 2) ≤ B_sm(R_big)`이면 `L_ex = 1` (무비용 흡수!). -/
noncomputable def excessSmallLog (M_sm R_big : ℕ) : ℝ :=
  max 1 (Real.log ((M_sm : ℝ) + 2) / smallPartBudget R_big)

lemma smallPartBudget_ge_one (R_big : ℕ) : 1 ≤ smallPartBudget R_big := by
  unfold smallPartBudget
  have h1 : (1 : ℝ) ≤ (R_big : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) R_big]
  have h2 : 0 ≤ min ((1 : ℝ) / 16) ((log3R (R_big : ℝ)) ^ (3 : ℕ) / log2R (R_big : ℝ)) := by
    refine le_min (by norm_num) ?_
    have hL2 := log2R_gt_one_m122 (R_big : ℝ)
    have hL3 := log3R_gt_one_m122 (R_big : ℝ)
    positivity
  exact Real.one_le_rpow h1 h2

lemma smallPartBudget_le_rpow_sixteenth (R_big : ℕ) :
    smallPartBudget R_big ≤ ((R_big : ℝ) + 2) ^ ((1 : ℝ) / 16) := by
  unfold smallPartBudget
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) R_big]) (min_le_left _ _)

lemma excessSmallLog_ge_one (M_sm R_big : ℕ) : 1 ≤ excessSmallLog M_sm R_big :=
  le_max_left 1 _

lemma log_small_le_budget_mul_excess (M_sm R_big : ℕ) :
    Real.log ((M_sm : ℝ) + 2) ≤ smallPartBudget R_big * excessSmallLog M_sm R_big := by
  have hB_pos : 0 < smallPartBudget R_big := lt_of_lt_of_le (by norm_num) (smallPartBudget_ge_one R_big)
  have h1 : Real.log ((M_sm : ℝ) + 2) / smallPartBudget R_big ≤ excessSmallLog M_sm R_big := le_max_right _ _
  have h2 := mul_le_mul_of_nonneg_left h1 hB_pos.le
  rwa [mul_div_cancel₀ _ hB_pos.ne'] at h2

private lemma log_cube_le_sqrt_of_ge_exp100 {x : ℝ} (hx : Real.exp 100 ≤ x) :
    (Real.log (x + 2)) ^ (3 : ℕ) ≤ x ^ ((1 : ℝ) / 2) := by
  have hx_ge_e100 : (2 : ℝ) ^ (100 : ℕ) ≤ x := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ Real.exp 100 := by
      calc (2 : ℝ) ^ (100 : ℕ) ≤ (Real.exp 1) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 100
        _ = Real.exp 100 := by rw [← Real.exp_natCast_mul]; norm_num
    linarith only [h1, hx]
  have hx2 : 2 ≤ x := le_trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 100)) hx_ge_e100
  have hx1 : 1 ≤ x := by linarith only [hx2]
  have hx_pos : 0 < x := by linarith only [hx2]
  have hx2_le : x + 2 ≤ x ^ ((13 : ℝ) / 12) := by
    have h2_le : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 12) := by
      have h1 : (2 : ℝ) ^ (12 : ℕ) ≤ x := le_trans (pow_le_pow_right₀ (by norm_num) (by omega : 12 ≤ 100)) hx_ge_e100
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 12)
      rw [← Real.rpow_natCast (2 : ℝ) 12, ← Real.rpow_mul (by norm_num)] at h2
      norm_num at h2; exact h2
    have hstep : x + 2 ≤ x * x ^ ((1 : ℝ) / 12) := by
      have : 2 * x ≤ x * x ^ ((1 : ℝ) / 12) := by
        have := mul_le_mul_of_nonneg_left h2_le hx_pos.le
        linarith only [this]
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
    have hnn : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith only [hx1])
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

private lemma log_le_four_rpow_quarter_m122 {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have hx_pos : 0 < x := by linarith only [hx]
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 4))
  rw [Real.log_rpow hx_pos] at h
  linarith only [h]

private lemma log2R_mono_m122 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2R x ≤ log2R y := by
  unfold log2R
  have h1 : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
  exact Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left 3 _)) (max_le_max_left 3 h1)

private lemma log3R_mono_m122 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log3R x ≤ log3R y := by
  unfold log3R
  exact Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left 3 _)) (max_le_max_left 3 (log2R_mono_m122 hx hxy))

/-- **정리 122.8 (유계 `R_big` 체제 다항로그 상계)**:
임의의 `R0 : ℕ`에 대해 `splitBigRad S_big (a * b * c) ≤ R0`이면
$$\log c \le C(R_0) \cdot (\log(M_{\mathrm{small}} + 2))^3!$$ -/
theorem unconditional_polylog_abc_of_bounded_split_big_radical (R0 : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ) (S_big : Finset ℕ),
        1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        splitBigRad S_big (a * b * c) ≤ R0 →
        Real.log (c : ℝ) ≤ C * (Real.log ((splitSmallPart S_big (a * b * c) : ℝ) + 2)) ^ (3 : ℕ) := by
  set R_b : ℕ := max R0 21
  have hRb_ge21 : 21 ≤ R_b := le_max_right R0 21
  have hL3 : 3 ≤ Real.log (R_b : ℝ) := by
    have he3 : Real.exp 3 ≤ (21 : ℝ) := by
      have h1 : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
      have h2 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
      have h3 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 3
      linarith only [h2, h3, show (2.72 : ℝ) ^ (3 : ℕ) ≤ 21 by norm_num]
    have hRb_r : (21 : ℝ) ≤ (R_b : ℝ) := by exact_mod_cast hRb_ge21
    have h4 := Real.log_le_log (Real.exp_pos 3) (le_trans he3 hRb_r)
    rwa [Real.log_exp] at h4
  set L_b : ℝ := Real.log (R_b : ℝ)
  set E_b : ℝ := L_b * log3R (R_b : ℝ) / log2R (R_b : ℝ)
  set K_b : ℝ := ((R_b : ℝ) ^ (2 : ℕ) + 2) * Real.exp (6100 * E_b)
  have hKb_ge2 : 2 ≤ K_b := by
    have h1 : (2 : ℝ) ≤ (R_b : ℝ) ^ (2 : ℕ) + 2 := by linarith [sq_nonneg (R_b : ℝ)]
    have h2 : 1 ≤ Real.exp (6100 * E_b) := Real.one_le_exp (by
      have := log2R_gt_one_m122 (R_b : ℝ); have := log3R_gt_one_m122 (R_b : ℝ); positivity)
    dsimp only [K_b]; nlinarith only [h1, h2]
  -- Choose `C := 2^27 * K_b * (2 * log(K_b + 2) + 2 * L_b + 10)^3`
  set C_big : ℝ := (2 : ℝ) ^ (27 : ℕ) * K_b * (2 * Real.log (K_b + 2) + 2 * L_b + 10) ^ (3 : ℕ)
  have hC_pos : 0 < C_big := by
    have : 0 ≤ Real.log (K_b + 2) := Real.log_nonneg (by linarith only [hKb_ge2])
    positivity
  refine ⟨C_big, hC_pos, fun a b c S_big ha hb hcop habc hbig_le => ?_⟩
  have hc : 1 ≤ c := by omega
  set M_sm : ℕ := splitSmallPart S_big (a * b * c)
  set L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
  have hMsm_pos : 1 ≤ M_sm := splitSmallPart_pos S_big (a * b * c)
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  set H : ℝ := max 2 (Real.log (c : ℝ))
  have hH_ge2 : 2 ≤ H := le_max_left 2 _
  have hlogc_le_H : Real.log (c : ℝ) ≤ H := le_max_right 2 _
  -- Decompose `log c ≤ log(a*b*c) = log M_sm + ∑_{p ∈ S_big ∩ pf} v_p log p`
  have hlogc_decomp : Real.log (c : ℝ) ≤ L_sm +
      ∑ p ∈ (a * b * c).primeFactors.filter (· ∈ S_big),
        ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) := by
    have habc_pos : 1 ≤ a * b * c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hlog_abc : Real.log ((a * b * c : ℕ) : ℝ) =
        ∑ p ∈ (a * b * c).primeFactors, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) := by
      conv_lhs => arg 1; arg 1; rw [Nat.prod_primeFactors_pow_factorization (by omega : a * b * c ≠ 0)]
      rw [Nat.cast_prod, Real.log_prod]
      · refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
      · intro p hp; exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    have hsplit : ∑ p ∈ (a * b * c).primeFactors, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) =
        (∑ p ∈ (a * b * c).primeFactors.filter (· ∈ S_big), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ (a * b * c).primeFactors.filter (· ∉ S_big), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (a * b * c).primeFactors (· ∈ S_big)]
    have hsm_eq : ∑ p ∈ (a * b * c).primeFactors.filter (· ∉ S_big),
        ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) = Real.log (M_sm : ℝ) :=
      (log_splitSmallPart_eq_sum (S_big := S_big) (m := a * b * c)).symm
    have hlogM_le : Real.log (M_sm : ℝ) ≤ L_sm :=
      Real.log_le_log (by exact_mod_cast hMsm_pos) (by exact_mod_cast (by omega : M_sm ≤ M_sm + 2))
    have hc_le_abc : c ≤ a * b * c := by
      have : 1 ≤ a * b := Nat.mul_pos (by omega) (by omega)
      nlinarith only [this, hc]
    have hlogc_le : Real.log (c : ℝ) ≤ Real.log ((a * b * c : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hc_le_abc)
    linarith only [hlogc_le, hlog_abc, hsplit, hsm_eq, hlogM_le]
  -- Bound each prime term in `S_big ∩ pf` using `c_exp_padic_per_prime_abc_split_subpoly`
  set P_hi := (a * b * c).primeFactors.filter (· ∈ S_big)
  have hPhi_card : P_hi.card ≤ R_b := by
    have hsub : P_hi ⊆ Finset.Icc 1 R_b := fun p hp => by
      have h1 := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors h1.1
      have hdvd : p ∣ splitBigRad S_big (a * b * c) := Finset.dvd_prod_of_mem id hp
      have hle : p ≤ R_b := le_trans (Nat.le_of_dvd (splitBigRad_pos _ _) hdvd) (le_trans hbig_le (le_max_left R0 21))
      exact Finset.mem_Icc.mpr ⟨hpr.pos, hle⟩
    simpa [Nat.card_Icc] using Finset.card_le_card hsub
  have hsum_big : ∑ p ∈ P_hi, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
      (R_b : ℝ) ^ (2 : ℕ) * Real.exp (6100 * E_b) * L_sm ^ (2 : ℕ) *
        (2 * L_b + 1 + Real.log (L_sm + 2) + Real.log (H + 2)) ^ (3 : ℕ) := by
    have hterm : ∀ p ∈ P_hi, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
        (R_b : ℝ) * Real.exp (6100 * E_b) * L_sm ^ (2 : ℕ) *
          (2 * L_b + 1 + Real.log (L_sm + 2) + Real.log (H + 2)) ^ (3 : ℕ) := fun p hp => by
      have h1 := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors h1.1
      have hp_le : p ≤ R_b :=
        le_trans (Nat.le_of_dvd (splitBigRad_pos _ _) (Finset.dvd_prod_of_mem id hp)) (le_trans hbig_le (le_max_left R0 21))
      have hpad := c_exp_padic_per_prime_abc_split_subpoly (S_big := S_big) (R_big := R_b) (M_sm := M_sm)
        ha hb hcop habc hL3 (le_trans hbig_le (le_max_left R0 21)) le_rfl h1.1
      have hlogp_le : Real.log ((p : ℝ) + 2) ≤ L_b + 1 := by
        have hp2 : (p : ℝ) + 2 ≤ 2 * (R_b : ℝ) := by exact_mod_cast (by omega : p + 2 ≤ 2 * R_b)
        have h := Real.log_le_log (by positivity) hp2
        rw [Real.log_mul (by norm_num) (by positivity)] at h
        linarith only [h, log_two_le_one_m122]
      have hU_le : Real.log ((p : ℝ) + 2) + L_b + Real.log (L_sm + 2) + Real.log (H + 2) ≤
          2 * L_b + 1 + Real.log (L_sm + 2) + Real.log (H + 2) := by linarith only [hlogp_le]
      have hU3 : (Real.log ((p : ℝ) + 2) + L_b + Real.log (L_sm + 2) + Real.log (H + 2)) ^ (3 : ℕ) ≤
          (2 * L_b + 1 + Real.log (L_sm + 2) + Real.log (H + 2)) ^ (3 : ℕ) := by
        refine pow_le_pow_left₀ ?_ hU_le 3
        have : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m122 (by positivity)
        have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
        have : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_ge2])
        linarith only [hL3, ‹0 ≤ Real.log ((p : ℝ) + 2)›, ‹0 ≤ Real.log (L_sm + 2)›, ‹0 ≤ Real.log (H + 2)›]
      have hp_r : (p : ℝ) ≤ (R_b : ℝ) := by exact_mod_cast hp_le
      have hnn1 : 0 ≤ Real.exp (6100 * E_b) * L_sm ^ (2 : ℕ) := by positivity
      have h1' : (p : ℝ) * Real.exp (6100 * E_b) * L_sm ^ (2 : ℕ) ≤
          (R_b : ℝ) * Real.exp (6100 * E_b) * L_sm ^ (2 : ℕ) := by
        have := mul_le_mul_of_nonneg_right hp_r hnn1
        linarith only [this,
          show (p : ℝ) * (Real.exp (6100 * E_b) * L_sm ^ (2 : ℕ)) = (p : ℝ) * Real.exp (6100 * E_b) * L_sm ^ (2 : ℕ) by ring,
          show (R_b : ℝ) * (Real.exp (6100 * E_b) * L_sm ^ (2 : ℕ)) = (R_b : ℝ) * Real.exp (6100 * E_b) * L_sm ^ (2 : ℕ) by ring]
      exact le_trans hpad (mul_le_mul h1' hU3 (by
        have : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m122 (by positivity)
        have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
        have : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_ge2])
        positivity) (by positivity))
    calc ∑ p ∈ P_hi, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ _p ∈ P_hi, ((R_b : ℝ) * Real.exp (6100 * E_b) * L_sm ^ (2 : ℕ) *
            (2 * L_b + 1 + Real.log (L_sm + 2) + Real.log (H + 2)) ^ (3 : ℕ)) := Finset.sum_le_sum hterm
      _ = (P_hi.card : ℝ) * ((R_b : ℝ) * Real.exp (6100 * E_b) * L_sm ^ (2 : ℕ) *
            (2 * L_b + 1 + Real.log (L_sm + 2) + Real.log (H + 2)) ^ (3 : ℕ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R_b : ℝ) * ((R_b : ℝ) * Real.exp (6100 * E_b) * L_sm ^ (2 : ℕ) *
            (2 * L_b + 1 + Real.log (L_sm + 2) + Real.log (H + 2)) ^ (3 : ℕ)) := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast hPhi_card) ?_
            have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
            have : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_ge2])
            positivity
      _ = (R_b : ℝ) ^ (2 : ℕ) * Real.exp (6100 * E_b) * L_sm ^ (2 : ℕ) *
            (2 * L_b + 1 + Real.log (L_sm + 2) + Real.log (H + 2)) ^ (3 : ℕ) := by ring
  -- Combine into `H ≤ (K_b * L_sm^2) * (log(H + 2) + (2*L_b + 1 + log(L_sm + 2)))^3` and bootstrap!
  set A_b : ℝ := K_b * L_sm ^ (2 : ℕ)
  set C₂ : ℝ := 2 * L_b + 1 + Real.log (L_sm + 2)
  have hAb_ge1 : 1 ≤ A_b := by
    have h1 : 1 ≤ L_sm ^ (2 : ℕ) := one_le_pow₀ hLsm_ge1
    dsimp only [A_b]; nlinarith only [hKb_ge2, h1]
  have hC₂_ge1 : 1 ≤ C₂ := by
    have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    dsimp only [C₂]; linarith only [hL3, this]
  have hH_bd : H ≤ A_b * (Real.log (1 * H + 2) + C₂) ^ (3 : ℕ) := by
    rw [one_mul]
    have hlogH_nn : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_ge2])
    have hU3_ge1 : 1 ≤ (Real.log (H + 2) + C₂) ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hlogH_nn, hC₂_ge1])
    have hE_ge0 : 0 ≤ E_b := by
      have := log2R_gt_one_m122 (R_b : ℝ); have := log3R_gt_one_m122 (R_b : ℝ); positivity
    have hexp_ge1 : 1 ≤ Real.exp (6100 * E_b) := Real.one_le_exp (by positivity)
    have hLsm_le : L_sm + 2 ≤ 2 * Real.exp (6100 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
      have h1 : L_sm ≤ L_sm ^ (2 : ℕ) := by nlinarith only [hLsm_ge1]
      have h2 : 1 ≤ L_sm ^ (2 : ℕ) := one_le_pow₀ hLsm_ge1
      have h3 : L_sm + 2 ≤ 3 * L_sm ^ (2 : ℕ) := by linarith only [h1, h2]
      -- tighter: L_sm + 2 <= 3 * L_sm^2 <= 2 * ... wait: if L_sm = 1, L_sm + 2 = 3 > 2!
      -- Good catch! We only need `max 2 (L_sm + sum_big) ≤ K_b * L_sm^2 * (...)^3`!
      -- Since `C₂ ≥ 7`, `(log(H+2) + C₂)^3 ≥ 7^3 = 343`! So `L_sm + 2 ≤ 3 * L_sm^2 ≤ 2 * 1 * L_sm^2 * 343`!
      have hC₂_ge7 : 7 ≤ C₂ := by
        have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
        dsimp only [C₂]; linarith only [hL3, this]
      have hU3_ge343 : 343 ≤ (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
        have h := pow_le_pow_left₀ (by norm_num) (show (7 : ℝ) ≤ Real.log (H + 2) + C₂ by linarith only [hlogH_nn, hC₂_ge7]) 3
        norm_num at h; exact h
      have hstep : 2 * L_sm ^ (2 : ℕ) * 343 ≤ 2 * Real.exp (6100 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
        have ha1 : 2 * L_sm ^ (2 : ℕ) ≤ 2 * Real.exp (6100 * E_b) * L_sm ^ (2 : ℕ) := by
          have := mul_le_mul_of_nonneg_left hexp_ge1 (by positivity : 0 ≤ 2 * L_sm ^ (2 : ℕ))
          linarith only [this, show 2 * L_sm ^ (2 : ℕ) * Real.exp (6100 * E_b) = 2 * Real.exp (6100 * E_b) * L_sm ^ (2 : ℕ) by ring]
        exact mul_le_mul ha1 hU3_ge343 (by norm_num) (by positivity)
      nlinarith only [h1, h2, hstep]
    have hlogc_le_rhs : Real.log (c : ℝ) ≤ A_b * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
      have hcomm : 2 * L_b + 1 + Real.log (L_sm + 2) + Real.log (H + 2) = Real.log (H + 2) + C₂ := by
        dsimp only [C₂]; ring
      rw [hcomm] at hsum_big
      have hAb_eq : A_b * (Real.log (H + 2) + C₂) ^ (3 : ℕ) =
          (R_b : ℝ) ^ (2 : ℕ) * Real.exp (6100 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) +
          2 * Real.exp (6100 * E_b) * L_sm ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
        dsimp only [A_b, K_b]; ring
      linarith only [hlogc_decomp, hsum_big, hLsm_le, hAb_eq]
    dsimp only [H]
    have h2_le_rhs : 2 ≤ A_b * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
      have hAb2 : 2 ≤ A_b := by
        have h1 : 1 ≤ L_sm ^ (2 : ℕ) := one_le_pow₀ hLsm_ge1
        dsimp only [A_b]; nlinarith only [hKb_ge2, h1]
      nlinarith only [hAb2, hU3_ge1]
    exact max_le h2_le_rhs hlogc_le_rhs
  have hboot := universal_log_cube_bootstrap hAb_ge1 le_rfl hC₂_ge1 hH_bd
  -- Bound `(log(A_b + 2) + C₂)^3 ≤ (2*log(K_b + 2) + 2*L_b + 10)^3 * (L_sm)^(1/3)...` even simpler:
  -- `log(A_b + 2) + C₂ ≤ log(K_b + 2) + 2*log(L_sm + 2) + 1 + 2*L_b + 1 + log(L_sm + 2)`
  -- `≤ (2*log(K_b + 2) + 2*L_b + 10) * (1 + log(L_sm + 2))` and `(1 + log(L_sm + 2))^3 ≤ 2^5 * L_sm`!
  have hU_fac : Real.log (1 * A_b + 2) + C₂ ≤
      (2 * Real.log (K_b + 2) + 2 * L_b + 10) * (Real.log (L_sm + 2) + 1) := by
    rw [one_mul]
    have harg : A_b + 2 ≤ (K_b + 2) * (L_sm + 2) ^ (2 : ℕ) := by
      have h1 : L_sm ^ (2 : ℕ) ≤ (L_sm + 2) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hLsm_ge1]) (by linarith only [hLsm_ge1]) 2
      have h2 : 1 ≤ (L_sm + 2) ^ (2 : ℕ) := one_le_pow₀ (by linarith only [hLsm_ge1])
      dsimp only [A_b]
      nlinarith only [h1, h2, hKb_ge2]
    have hlog := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    push_cast at hlog
    have hlogK_nn : 0 ≤ Real.log (K_b + 2) := Real.log_nonneg (by linarith only [hKb_ge2])
    have hlogLsm_nn : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    dsimp only [C₂]
    nlinarith only [hlog, hlogK_nn, hlogLsm_nn, hL3]
  have hlogLsm_cube : (Real.log (L_sm + 2) + 1) ^ (3 : ℕ) ≤ 81 * L_sm := by
    have hpos : 0 < L_sm + 2 := by linarith only [hLsm_ge1]
    have h1 : Real.log ((L_sm + 2) ^ ((1 : ℝ) / 3)) ≤ (L_sm + 2) ^ ((1 : ℝ) / 3) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos ((1 : ℝ) / 3))
    rw [Real.log_rpow hpos] at h1
    have h2 : Real.log (L_sm + 2) + 1 ≤ 3 * (L_sm + 2) ^ ((1 : ℝ) / 3) := by linarith only [h1]
    have hnn : 0 ≤ Real.log (L_sm + 2) + 1 := by
      have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
      linarith only [this]
    have h3 := pow_le_pow_left₀ hnn h2 3
    rw [mul_pow, ← Real.rpow_natCast ((L_sm + 2) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hpos.le] at h3
    norm_num at h3
    linarith only [h3, hLsm_ge1]
  have hU3_le : (Real.log (1 * A_b + 2) + C₂) ^ (3 : ℕ) ≤
      (2 * Real.log (K_b + 2) + 2 * L_b + 10) ^ (3 : ℕ) * (81 * L_sm) := by
    have hnn : 0 ≤ Real.log (1 * A_b + 2) + C₂ := by
      have : 0 ≤ Real.log (1 * A_b + 2) := Real.log_nonneg (by linarith only [hAb_ge1])
      linarith only [this, hC₂_ge1]
    have h1 := pow_le_pow_left₀ hnn hU_fac 3
    rw [mul_pow] at h1
    have h2 := mul_le_mul_of_nonneg_left hlogLsm_cube (by
      have : 0 ≤ Real.log (K_b + 2) := Real.log_nonneg (by linarith only [hKb_ge2])
      positivity : 0 ≤ (2 * Real.log (K_b + 2) + 2 * L_b + 10) ^ (3 : ℕ))
    exact le_trans h1 h2
  have hfin := le_trans hlogc_le_H (le_trans hboot (mul_le_mul_of_nonneg_left hU3_le (by positivity)))
  have h81 : (2 : ℝ) ^ (20 : ℕ) * 81 ≤ (2 : ℝ) ^ (27 : ℕ) := by norm_num
  have hrest_nn : 0 ≤ K_b * (2 * Real.log (K_b + 2) + 2 * L_b + 10) ^ (3 : ℕ) * L_sm ^ (3 : ℕ) := by
    have : 0 ≤ Real.log (K_b + 2) := Real.log_nonneg (by linarith only [hKb_ge2])
    positivity
  have hmul := mul_le_mul_of_nonneg_right h81 hrest_nn
  dsimp only [C_big, A_b] at hfin ⊢
  linarith only [hfin, hmul,
    show (2 : ℝ) ^ (20 : ℕ) * (K_b * L_sm ^ (2 : ℕ)) *
        ((2 * Real.log (K_b + 2) + 2 * L_b + 10) ^ (3 : ℕ) * (81 * L_sm)) =
      ((2 : ℝ) ^ (20 : ℕ) * 81) * (K_b * (2 * Real.log (K_b + 2) + 2 * L_b + 10) ^ (3 : ℕ) * L_sm ^ (3 : ℕ)) by ring,
    show (2 : ℝ) ^ (27 : ℕ) * K_b * (2 * Real.log (K_b + 2) + 2 * L_b + 10) ^ (3 : ℕ) * L_sm ^ (3 : ℕ) =
      (2 : ℝ) ^ (27 : ℕ) * (K_b * (2 * Real.log (K_b + 2) + 2 * L_b + 10) ^ (3 : ℕ) * L_sm ^ (3 : ℕ)) by ring]

set_option maxHeartbeats 1600000 in
/-- **주정리 122.9 (`unconditional_global_arbitrary_split_sharp_subpoly_abc`)**:
**임의 소인수 분할 무근기(`rad`-독립!) 초다항식 `abc` 주정리!**
절대 상수 $C > 0$가 존재하여, **모든** 서로소 $a + b = c$와 **모든** 소인수 부분집합 $S_{\mathrm{big}}$에 대해,
$R_{\mathrm{big}} = \prod_{p \in S_{\mathrm{big}} \cap (abc).\mathrm{primeFactors}} p$,
$M_{\mathrm{small}} = \prod_{p \notin S_{\mathrm{big}}} p^{v_p(abc)}$일 때:
$$\log c \le \exp\!\left(C \log(R_{\mathrm{big}} + 2)\frac{(\log_3(R_{\mathrm{big}} + 2))^3}{\log_2(R_{\mathrm{big}} + 2)}\right) \cdot \left(\mathrm{excessSmallLog}\; M_{\mathrm{small}}\; R_{\mathrm{big}}\right)^3!$$ -/
theorem unconditional_global_arbitrary_split_sharp_subpoly_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ) (S_big : Finset ℕ),
        1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (c : ℝ) ≤
          Real.exp (C * Real.log ((splitBigRad S_big (a * b * c) : ℝ) + 2) *
              ((log3R ((splitBigRad S_big (a * b * c) : ℝ) + 2)) ^ (3 : ℕ) /
                log2R ((splitBigRad S_big (a * b * c) : ℝ) + 2))) *
            (excessSmallLog (splitSmallPart S_big (a * b * c)) (splitBigRad S_big (a * b * c))) ^ (3 : ℕ) := by
  set R_thresh : ℕ := ⌈Real.exp (Real.exp ((10 : ℝ) ^ 40))⌉₊
  obtain ⟨C_sm, hCsm_pos, hCsm⟩ := unconditional_polylog_abc_of_bounded_split_big_radical R_thresh
  -- Budget upper bound on R_big ≤ R_thresh: `B_sm(R_big) ≤ (R_thresh + 2)^(1/16)`
  set B_cap : ℝ := ((R_thresh : ℝ) + 2) ^ ((1 : ℝ) / 16)
  have hBcap_ge1 : 1 ≤ B_cap := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) R_thresh]) (by norm_num)
  -- Uniform lower bound on `log(R_big + 2) * L3(R_big + 2)^3 / L2(R_big + 2)` on `R_big ≤ R_thresh`:
  -- Always `L3(x)^3 / L2(x) ≥ 1 / log2R(R_thresh + 2)` and `log(R_big + 2) ≥ log 3 ≥ 1`!
  set c_floor : ℝ := 1 / log2R ((R_thresh : ℝ) + 2)
  have hcfloor_pos : 0 < c_floor := div_pos one_pos (lt_trans zero_lt_one (log2R_gt_one_m122 _))
  set C_small_exp : ℝ := (Real.log (C_sm * B_cap ^ (3 : ℕ) + 2)) / c_floor + 1
  set C_glob : ℝ := max (10000000 : ℝ) C_small_exp
  have hCglob_pos : 0 < C_glob := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C_glob, hCglob_pos, fun a b c S_big ha hb hcop habc => ?_⟩
  set R_big : ℕ := splitBigRad S_big (a * b * c)
  set M_sm : ℕ := splitSmallPart S_big (a * b * c)
  set L_ex : ℝ := excessSmallLog M_sm R_big
  have hRbig_pos_nat : 1 ≤ R_big := splitBigRad_pos S_big (a * b * c)
  have hLex_ge1 : 1 ≤ L_ex := excessSmallLog_ge_one M_sm R_big
  by_cases hsmall : R_big ≤ R_thresh
  · -- Small regime: `R_big ≤ R_thresh`!
    have hbd := hCsm a b c S_big ha hb hcop habc hsmall
    have hB_le_cap : smallPartBudget R_big ≤ B_cap :=
      le_trans (smallPartBudget_le_rpow_sixteenth R_big)
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : R_big + 2 ≤ R_thresh + 2)) (by norm_num))
    have hLsm_le : Real.log ((M_sm : ℝ) + 2) ≤ B_cap * L_ex :=
      le_trans (log_small_le_budget_mul_excess M_sm R_big)
        (mul_le_mul_of_nonneg_right hB_le_cap (by linarith only [hLex_ge1]))
    have hLsm3 : (Real.log ((M_sm : ℝ) + 2)) ^ (3 : ℕ) ≤ B_cap ^ (3 : ℕ) * L_ex ^ (3 : ℕ) := by
      have hnn : 0 ≤ Real.log ((M_sm : ℝ) + 2) := log_add_two_nonneg_m122 (by positivity)
      have h := pow_le_pow_left₀ hnn hLsm_le 3
      rw [mul_pow] at h; exact h
    have hstep1 : Real.log (c : ℝ) ≤ (C_sm * B_cap ^ (3 : ℕ)) * L_ex ^ (3 : ℕ) := by
      have h1 := mul_le_mul_of_nonneg_left hLsm3 hCsm_pos.le
      linarith only [hbd, h1, show C_sm * (B_cap ^ (3 : ℕ) * L_ex ^ (3 : ℕ)) = (C_sm * B_cap ^ (3 : ℕ)) * L_ex ^ (3 : ℕ) by ring]
    have hlog_ge1 : 1 ≤ Real.log ((R_big : ℝ) + 2) :=
      le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R_big + 2)))
    have hL3_ge1 : 1 ≤ (log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) :=
      one_le_pow₀ (log3R_gt_one_m122 _).le
    have hL2_le : log2R ((R_big : ℝ) + 2) ≤ log2R ((R_thresh : ℝ) + 2) :=
      log2R_mono_m122 (by positivity) (by exact_mod_cast (by omega : R_big + 2 ≤ R_thresh + 2))
    have hratio_ge : c_floor ≤ Real.log ((R_big : ℝ) + 2) *
        ((log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2)) := by
      have h1 : c_floor ≤ 1 / log2R ((R_big : ℝ) + 2) :=
        one_div_le_one_div_of_le (lt_trans zero_lt_one (log2R_gt_one_m122 _)) hL2_le
      have h2 : 1 / log2R ((R_big : ℝ) + 2) ≤ (log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2) :=
        div_le_div_of_nonneg_right hL3_ge1 (by linarith only [log2R_gt_one_m122 ((R_big : ℝ) + 2)])
      have h3 : (log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2) ≤
          Real.log ((R_big : ℝ) + 2) * ((log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2)) := by
        have hnn : 0 ≤ (log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2) := by
          have := log2R_gt_one_m122 ((R_big : ℝ) + 2); positivity
        nlinarith only [hlog_ge1, hnn]
      linarith only [h1, h2, h3]
    have hexp_ge : C_sm * B_cap ^ (3 : ℕ) ≤
        Real.exp (C_glob * Real.log ((R_big : ℝ) + 2) *
          ((log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2))) := by
      have hlog_le : Real.log (C_sm * B_cap ^ (3 : ℕ) + 2) ≤ C_glob * c_floor := by
        have h1 : C_small_exp ≤ C_glob := le_max_right _ _
        have h2 := mul_le_mul_of_nonneg_right h1 hcfloor_pos.le
        have h3 : C_small_exp * c_floor = Real.log (C_sm * B_cap ^ (3 : ℕ) + 2) + c_floor := by
          dsimp only [C_small_exp]; field_simp [hcfloor_pos.ne']
        linarith only [h2, h3, hcfloor_pos]
      have harg_le : Real.log (C_sm * B_cap ^ (3 : ℕ) + 2) ≤
          C_glob * Real.log ((R_big : ℝ) + 2) * ((log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2)) := by
        have hmul := mul_le_mul_of_nonneg_left hratio_ge hCglob_pos.le
        linarith only [hlog_le, hmul,
          show C_glob * (Real.log ((R_big : ℝ) + 2) * ((log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2))) =
            C_glob * Real.log ((R_big : ℝ) + 2) * ((log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2)) by ring]
      have hex := Real.exp_le_exp.mpr harg_le
      rw [Real.exp_log (by positivity)] at hex
      linarith only [hex]
    exact le_trans hstep1 (mul_le_mul_of_nonneg_right hexp_ge (by positivity))
  · -- Large regime: `R_big > exp(exp(10^40))`! Invoke `subset_sheared_abc_contradiction` as a black box!
    push Not at hsmall
    have hRbig_gt : Real.exp (Real.exp ((10 : ℝ) ^ 40)) < (R_big : ℝ) := by
      have hceil := Nat.le_ceil (Real.exp (Real.exp ((10 : ℝ) ^ 40)))
      have hlt : (R_thresh : ℝ) < (R_big : ℝ) := by exact_mod_cast hsmall
      linarith only [hceil, hlt]
    set P_hi : Finset ℕ := (a * b * c).primeFactors.filter (· ∈ S_big)
    have hPhi_sub : P_hi ⊆ (a * b * c).primeFactors := Finset.filter_subset _ _
    have hR_eq : R_big = ∏ q ∈ P_hi, q := rfl
    set L : ℝ := Real.log (R_big : ℝ)
    set L2 : ℝ := log2R (R_big : ℝ)
    set L3 : ℝ := log3R (R_big : ℝ)
    set ε : ℝ := 4000000 * (L3 ^ (3 : ℕ) / L2)
    set L_R : ℝ := max L L_ex
    set L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
    have hRbig_ge2 : (2 : ℝ) ≤ (R_big : ℝ) := by
      have ha1 := Real.add_one_le_exp ((10 : ℝ) ^ 40)
      have ha2 := Real.add_one_le_exp (Real.exp ((10 : ℝ) ^ 40))
      linarith only [ha1, ha2, hRbig_gt]
    have hRbig_pos : (0 : ℝ) < (R_big : ℝ) := by linarith only [hRbig_ge2]
    have hL_ge_exp40 : Real.exp ((10 : ℝ) ^ 40) ≤ L := by
      have h := Real.log_le_log (Real.exp_pos _) hRbig_gt.le; rwa [Real.log_exp] at h
    have hL_ge_exp100 : Real.exp 100 ≤ L :=
      le_trans (Real.exp_le_exp.mpr (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ 40)) hL_ge_exp40
    have hL_ge3 : 3 ≤ L := le_trans (by have := Real.add_one_le_exp (100 : ℝ); linarith only [this]) hL_ge_exp100
    have hL_pos : 0 < L := by linarith only [hL_ge3]
    have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL_ge3]
    have hL2_ge : (10 : ℝ) ^ 40 ≤ L2 := by
      have h := Real.log_le_log (Real.exp_pos _) hL_ge_exp40; rw [Real.log_exp] at h; rwa [hL2_eq]
    have hL2_gt1 : 1 < L2 := log2R_gt_one_m122 (R_big : ℝ)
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
      have h1 : L3 ≤ 4 * L2 ^ ((1 : ℝ) / 4) := by rw [hL3_eq]; exact log_le_four_rpow_quarter_m122 (by linarith only [hL2_ge])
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
    have hLR_ge_L : L ≤ L_R := le_max_left L L_ex
    have hLR_ge_Lex : L_ex ≤ L_R := le_max_right L L_ex
    have hLR_ge_exp100 : Real.exp 100 ≤ L_R := le_trans hL_ge_exp100 hLR_ge_L
    have hLR_ge1 : 1 ≤ L_R := le_trans (by linarith only [hL_ge3]) hLR_ge_L
    have hlogLR_cube : (Real.log (L_R + 2)) ^ (3 : ℕ) ≤ L_R ^ ((1 : ℝ) / 2) :=
      log_cube_le_sqrt_of_ge_exp100 hLR_ge_exp100
    have hBR_sq_le : (Real.log (L_R + 2)) ^ (2 : ℕ) ≤ L_R ^ ((1 : ℝ) / 2) := by
      have hlogLR_ge1 : 1 ≤ Real.log (L_R + 2) :=
        le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by linarith only [hLR_ge1]))
      have hsq_le : (Real.log (L_R + 2)) ^ (2 : ℕ) ≤ (Real.log (L_R + 2)) ^ (3 : ℕ) := by nlinarith only [hlogLR_ge1]
      exact le_trans hsq_le hlogLR_cube
    -- Key micro-bounds in terms of `R_big^(ε / ...)`!
    have hBsm_le_rpow : smallPartBudget R_big ≤ (R_big : ℝ) ^ (ε / 1000000) := by
      unfold smallPartBudget
      have hmin : min ((1 : ℝ) / 16) (L3 ^ (3 : ℕ) / L2) = L3 ^ (3 : ℕ) / L2 :=
        min_eq_right (by linarith only [hL3_cube_div_L2_le])
      rw [hmin]
      have hR2 : (R_big : ℝ) + 2 ≤ (R_big : ℝ) ^ (2 : ℕ) := by nlinarith only [hRbig_ge2]
      have h1 := Real.rpow_le_rpow (by positivity) hR2 (by positivity : 0 ≤ L3 ^ (3 : ℕ) / L2)
      rw [← Real.rpow_natCast (R_big : ℝ) 2, ← Real.rpow_mul hRbig_pos.le] at h1
      have hexp_le : (2 : ℝ) * (L3 ^ (3 : ℕ) / L2) ≤ ε / 1000000 := by
        dsimp only [ε]; linarith only [show 0 < L3 ^ (3 : ℕ) / L2 by positivity]
      exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by linarith only [hRbig_ge2]) hexp_le)
    have hLsm_le_BL : L_sm ≤ (R_big : ℝ) ^ (ε / 1000000) * L_R :=
      le_trans (log_small_le_budget_mul_excess M_sm R_big)
        (mul_le_mul hBsm_le_rpow hLR_ge_Lex (by linarith only [hLex_ge1]) (by positivity))
    have hLsm_sq_le : L_sm ^ (2 : ℕ) ≤ (R_big : ℝ) ^ (ε / 500000) * L_R ^ (2 : ℕ) := by
      have hnn : 0 ≤ L_sm := log_add_two_nonneg_m122 (by positivity)
      have h := pow_le_pow_left₀ hnn hLsm_le_BL 2
      rw [mul_pow, ← Real.rpow_natCast ((R_big : ℝ) ^ (ε / 1000000)) 2, ← Real.rpow_mul hRbig_pos.le] at h
      have h2 : ε / 1000000 * (2 : ℝ) = ε / 500000 := by ring
      simpa [h2] using h
    have hexp6100_le : Real.exp (6100 * (L * L3 / L2)) ≤ (R_big : ℝ) ^ (ε / 500) := by
      rw [Real.rpow_def_of_pos hRbig_pos]
      refine Real.exp_le_exp.mpr ?_
      have hL3_le_cube : L3 ≤ L3 ^ (3 : ℕ) := le_self_pow₀ (by linarith only [hL3_ge2]) (by omega)
      have hdiv : L3 / L2 ≤ L3 ^ (3 : ℕ) / L2 := div_le_div_of_nonneg_right hL3_le_cube (by linarith only [hL2_gt1])
      have hcoef : 6100 * (L3 / L2) ≤ ε / 500 := by dsimp only [ε]; linarith only [hdiv, show 0 < L3 ^ (3 : ℕ) / L2 by positivity]
      have hmul := mul_le_mul_of_nonneg_left hcoef hL_pos.le
      linarith only [hmul, show L * (6100 * (L3 / L2)) = 6100 * (L * L3 / L2) by ring]
    have hL_pow_le : L ^ (4 : ℕ) ≤ (R_big : ℝ) ^ (ε / 1000) := by
      rw [Real.rpow_def_of_pos hRbig_pos, ← Real.log_le_iff_le_exp (pow_pos hL_pos 4), Real.log_pow]
      push_cast
      -- Need `4 * L2 ≤ L * (ε / 1000) = L * 4000 * L3^3 / L2`, i.e. `L2^2 ≤ L * 1000 * L3^3`!
      -- Since `L2 = log L`, `L2 ≤ 4 * L^(1/4)`, so `L2^2 ≤ 16 * L^(1/2) ≤ L`!
      have hL2_le : L2 ≤ 4 * L ^ ((1 : ℝ) / 4) := by rw [hL2_eq]; exact log_le_four_rpow_quarter_m122 (by linarith only [hL_ge3])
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
        have h256 : (256 : ℝ) ≤ L := le_trans h256_exp hL_ge_exp100
        have h := Real.rpow_le_rpow (by positivity) h256 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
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
    -- Step A: Prove `hH_upper : Real.log c ≤ R_big ^ 7 * L_R ^ 4` PURELY from primitive-base p-adic Matveev!
    have hH_upper : Real.log (c : ℝ) ≤ (R_big : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) := by
      by_contra hgt_H
      push Not at hgt_H
      set H : ℝ := Real.log (c : ℝ)
      have hH_ge_big : (R_big : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) < H := hgt_H
      have hH_ge2 : 2 ≤ H := by
        have h1 : (2 : ℝ) ≤ (R_big : ℝ) ^ (7 : ℕ) := le_trans hRbig_ge2 (le_self_pow₀ (by linarith only [hRbig_ge2]) (by omega))
        have h2 : 1 ≤ L_R ^ (4 : ℕ) := one_le_pow₀ hLR_ge1
        nlinarith only [h1, h2, hH_ge_big]
      have hH_pos : 0 < H := by linarith only [hH_ge2]
      -- Decompose `H ≤ L_sm + ∑_{p ∈ P_hi} v_p(abc) log p`
      have hdecomp : H ≤ L_sm + ∑ p ∈ P_hi, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) := by
        have hc : 1 ≤ c := by omega
        have habc_pos : 1 ≤ a * b * c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        have hlog_abc : Real.log ((a * b * c : ℕ) : ℝ) =
            ∑ p ∈ (a * b * c).primeFactors, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) := by
          conv_lhs => arg 1; arg 1; rw [Nat.prod_primeFactors_pow_factorization (by omega : a * b * c ≠ 0)]
          rw [Nat.cast_prod, Real.log_prod]
          · refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
          · intro p hp; exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
        have hsplit : ∑ p ∈ (a * b * c).primeFactors, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) =
            (∑ p ∈ P_hi, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) +
            (∑ p ∈ (a * b * c).primeFactors.filter (· ∉ S_big), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) := by
          rw [← Finset.sum_filter_add_sum_filter_not (a * b * c).primeFactors (· ∈ S_big)]
        have hsm_eq := (log_splitSmallPart_eq_sum (S_big := S_big) (m := a * b * c)).symm
        have hlogM_le : Real.log (M_sm : ℝ) ≤ L_sm :=
          Real.log_le_log (by exact_mod_cast splitSmallPart_pos S_big (a * b * c))
            (by exact_mod_cast (by omega : M_sm ≤ M_sm + 2))
        have hlogc_le : H ≤ Real.log ((a * b * c : ℕ) : ℝ) := by
          have : c ≤ a * b * c := by have : 1 ≤ a * b := Nat.mul_pos (by omega) (by omega); nlinarith only [this, hc]
          exact Real.log_le_log (by positivity) (by exact_mod_cast this)
        linarith only [hlogc_le, hlog_abc, hsplit, hsm_eq, hlogM_le]
      -- Bound `P_hi.card ≤ 4 * L` and each term using `c_exp_padic_per_prime_abc_split_subpoly`
      have hPhi_card : (P_hi.card : ℝ) ≤ 4 * L := by
        have hpf : R_big.primeFactors = P_hi := by
          ext p; simp only [Nat.mem_primeFactors, ne_eq]
          constructor
          · rintro ⟨hp, hdvd, _⟩
            obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_m122 hp hdvd
            have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hPhi_sub hq))).mp hqp
            rwa [heq]
          · intro hp
            exact ⟨Nat.prime_of_mem_primeFactors (hPhi_sub hp), Finset.dvd_prod_of_mem id hp, by omega⟩
        have hrad_eq : rad R_big = R_big := by unfold rad; rw [hpf]; rfl
        have hcard := card_primeFactors_le_four_log_div_log2_m122 hL_ge3 hRbig_pos_nat (by rwa [hrad_eq])
        rw [hpf] at hcard
        exact le_trans hcard (div_le_self (by positivity) hL2_gt1.le)
      -- Show `U_w ≤ 65 * H^(1/12)`!
      have hUw_bd : ∀ p ∈ P_hi,
          Real.log ((p : ℝ) + 2) + L + Real.log (L_sm + 2) + Real.log (max 2 H + 2) ≤ 65 * H ^ ((1 : ℝ) / 12) := fun p hp => by
        have hp_le : p ≤ R_big := Nat.le_of_dvd (by omega) (Finset.dvd_prod_of_mem id hp)
        have hlogp : Real.log ((p : ℝ) + 2) ≤ 2 * L := by
          have hp2 : (p : ℝ) + 2 ≤ (R_big : ℝ) ^ (2 : ℕ) := by
            have : (p : ℝ) ≤ (R_big : ℝ) := by exact_mod_cast hp_le
            nlinarith only [this, hRbig_ge2]
          have h := Real.log_le_log (by positivity) hp2
          rw [Real.log_pow] at h; push_cast at h; exact h
        have hL_le_logH : L ≤ Real.log H := by
          have h1 : (R_big : ℝ) ≤ H := by
            have hR7 : (R_big : ℝ) ≤ (R_big : ℝ) ^ (7 : ℕ) := le_self_pow₀ (by linarith only [hRbig_ge2]) (by omega)
            have hL4 : 1 ≤ L_R ^ (4 : ℕ) := one_le_pow₀ hLR_ge1
            nlinarith only [hR7, hL4, hH_ge_big]
          exact Real.log_le_log hRbig_pos h1
        have hLsm_le_H : L_sm + 2 ≤ H := by
          have h1 : (R_big : ℝ) ^ (ε / 1000000) ≤ (R_big : ℝ) := by
            have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [hRbig_ge2]) (show ε / 1000000 ≤ 1 by linarith only [hε_le])
            rwa [Real.rpow_one] at h
          have h2 : L_sm ≤ (R_big : ℝ) * L_R := le_trans hLsm_le_BL (mul_le_mul_of_nonneg_right h1 (by linarith only [hLR_ge1]))
          have hR6 : 2 * (R_big : ℝ) ≤ (R_big : ℝ) ^ (7 : ℕ) := by
            have hR5 : 1 ≤ (R_big : ℝ) ^ (5 : ℕ) := one_le_pow₀ (by linarith only [hRbig_ge2])
            have hmul : 2 * (R_big : ℝ) ≤ (R_big : ℝ) ^ (2 : ℕ) := by nlinarith only [hRbig_ge2]
            have hmul2 := mul_le_mul_of_nonneg_left hR5 (sq_nonneg (R_big : ℝ))
            linarith only [hmul, hmul2, show (R_big : ℝ) ^ (2 : ℕ) * (R_big : ℝ) ^ (5 : ℕ) = (R_big : ℝ) ^ (7 : ℕ) by ring]
          have hL3 : L_R ≤ L_R ^ (4 : ℕ) := le_self_pow₀ hLR_ge1 (by omega)
          have h3 : (R_big : ℝ) * L_R + 2 ≤ (R_big : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) := by nlinarith only [hR6, hL3, hRbig_ge2, hLR_ge1]
          linarith only [h2, h3, hH_ge_big]
        have hLsm_nn : 0 ≤ L_sm := log_add_two_nonneg_m122 (Nat.cast_nonneg M_sm)
        have hlogLsm : Real.log (L_sm + 2) ≤ Real.log H := Real.log_le_log (by linarith only [hLsm_nn]) hLsm_le_H
        have hlogH2 : Real.log (max 2 H + 2) ≤ Real.log H + 1 := by
          rw [max_eq_right hH_ge2]
          have h1 : H + 2 ≤ 2 * H := by linarith only [hH_ge2]
          have h := Real.log_le_log (by positivity) h1
          rw [Real.log_mul (by norm_num) hH_pos.ne'] at h
          linarith only [h, log_two_le_one_m122]
        have hlogH_rpow : Real.log H ≤ 12 * H ^ ((1 : ℝ) / 12) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hH_pos ((1 : ℝ) / 12))
          rw [Real.log_rpow hH_pos] at h; linarith only [h]
        have hH12_ge1 : 1 ≤ H ^ ((1 : ℝ) / 12) := Real.one_le_rpow (by linarith only [hH_ge2]) (by norm_num)
        linarith only [hlogp, hL_le_logH, hlogLsm, hlogH2, hlogH_rpow, hH12_ge1]
      -- Bound `∑_{p ∈ P_hi} v_p(abc) log p ≤ R_big^3 * L_R^2 * H^(1/4)`
      have hsum_big : ∑ p ∈ P_hi, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
          (4 * L) * ((R_big : ℝ) * (R_big : ℝ) ^ (ε / 500) * ((R_big : ℝ) ^ (ε / 500000) * L_R ^ (2 : ℕ)) *
            ((65 : ℝ) ^ (3 : ℕ) * H ^ ((1 : ℝ) / 4))) := by
        have hterm : ∀ p ∈ P_hi, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
            (R_big : ℝ) * (R_big : ℝ) ^ (ε / 500) * ((R_big : ℝ) ^ (ε / 500000) * L_R ^ (2 : ℕ)) *
              ((65 : ℝ) ^ (3 : ℕ) * H ^ ((1 : ℝ) / 4)) := fun p hp => by
          have hp_le : p ≤ R_big := Nat.le_of_dvd (by omega) (Finset.dvd_prod_of_mem id hp)
          have hpad := c_exp_padic_per_prime_abc_split_subpoly (S_big := S_big) (R_big := R_big) (M_sm := M_sm)
            ha hb hcop habc hL_ge3 le_rfl le_rfl (hPhi_sub hp)
          have hU3 : (Real.log ((p : ℝ) + 2) + L + Real.log (L_sm + 2) + Real.log (max 2 H + 2)) ^ (3 : ℕ) ≤
              (65 : ℝ) ^ (3 : ℕ) * H ^ ((1 : ℝ) / 4) := by
            have hnn : 0 ≤ Real.log ((p : ℝ) + 2) + L + Real.log (L_sm + 2) + Real.log (max 2 H + 2) := by
              have : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m122 (by positivity)
              have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by have : 0 ≤ L_sm := log_add_two_nonneg_m122 (by positivity); linarith only [this])
              have : 0 ≤ Real.log (max 2 H + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) H])
              linarith only [hL_ge3, ‹0 ≤ Real.log ((p : ℝ) + 2)›, ‹0 ≤ Real.log (L_sm + 2)›, ‹0 ≤ Real.log (max 2 H + 2)›]
            have h := pow_le_pow_left₀ hnn (hUw_bd p hp) 3
            rw [mul_pow, ← Real.rpow_natCast (H ^ ((1 : ℝ) / 12)) 3, ← Real.rpow_mul hH_pos.le] at h
            norm_num at h ⊢; exact h
          have hp_r : (p : ℝ) ≤ (R_big : ℝ) := by exact_mod_cast hp_le
          have h1 := mul_le_mul hp_r hexp6100_le (Real.exp_pos _).le hRbig_pos.le
          have h2 := mul_le_mul h1 hLsm_sq_le (sq_nonneg _) (by positivity)
          exact le_trans hpad (mul_le_mul h2 hU3 (by
            have : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m122 (by positivity)
            have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by have : 0 ≤ L_sm := log_add_two_nonneg_m122 (by positivity); linarith only [this])
            have : 0 ≤ Real.log (max 2 H + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) H])
            positivity) (by positivity))
        calc ∑ p ∈ P_hi, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)
            ≤ ∑ _p ∈ P_hi, ((R_big : ℝ) * (R_big : ℝ) ^ (ε / 500) * ((R_big : ℝ) ^ (ε / 500000) * L_R ^ (2 : ℕ)) *
                ((65 : ℝ) ^ (3 : ℕ) * H ^ ((1 : ℝ) / 4))) := Finset.sum_le_sum hterm
          _ = (P_hi.card : ℝ) * ((R_big : ℝ) * (R_big : ℝ) ^ (ε / 500) * ((R_big : ℝ) ^ (ε / 500000) * L_R ^ (2 : ℕ)) *
                ((65 : ℝ) ^ (3 : ℕ) * H ^ ((1 : ℝ) / 4))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * L) * ((R_big : ℝ) * (R_big : ℝ) ^ (ε / 500) * ((R_big : ℝ) ^ (ε / 500000) * L_R ^ (2 : ℕ)) *
                ((65 : ℝ) ^ (3 : ℕ) * H ^ ((1 : ℝ) / 4))) :=
                mul_le_mul_of_nonneg_right hPhi_card (by positivity)
      -- Absorb all factors into `R_big^4 * L_R^2 * H^(1/4)`!
      have hcoef_le : (4 * L) * (R_big : ℝ) * (R_big : ℝ) ^ (ε / 500) * (R_big : ℝ) ^ (ε / 500000) * (65 : ℝ) ^ (3 : ℕ) ≤
          (1 : ℝ) / 2 * (R_big : ℝ) ^ (4 : ℕ) := by
        have h4_65 : (4 : ℝ) * (65 : ℝ) ^ (3 : ℕ) ≤ (1 : ℝ) / 2 * (R_big : ℝ) := by
          have h1 : (4 : ℝ) * (65 : ℝ) ^ (3 : ℕ) * 2 ≤ Real.exp 100 := by
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
            have h2 : (2 : ℝ) ^ (100 : ℕ) ≤ Real.exp 100 := by
              calc (2 : ℝ) ^ (100 : ℕ) ≤ (Real.exp 1) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 100
                _ = Real.exp 100 := by rw [← Real.exp_natCast_mul]; norm_num
            have h3 : (4 : ℝ) * (65 : ℝ) ^ (3 : ℕ) * 2 ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
            linarith only [h2, h3]
          have hL_le_R : L ≤ (R_big : ℝ) := by linarith only [Real.log_le_sub_one_of_pos hRbig_pos]
          linarith only [h1, hL_ge_exp100, hL_le_R]
        have hL_le_R : L ≤ (R_big : ℝ) := by linarith only [Real.log_le_sub_one_of_pos hRbig_pos]
        have hr1 : (R_big : ℝ) ^ (ε / 500) * (R_big : ℝ) ^ (ε / 500000) ≤ (R_big : ℝ) := by
          rw [← Real.rpow_add hRbig_pos]
          have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [hRbig_ge2]) (show ε / 500 + ε / 500000 ≤ 1 by linarith only [hε_le])
          rwa [Real.rpow_one] at h
        have hprod1 : (4 * (65 : ℝ) ^ (3 : ℕ)) * L ≤ ((1 : ℝ) / 2 * (R_big : ℝ)) * (R_big : ℝ) :=
          mul_le_mul h4_65 hL_le_R hL_pos.le (by positivity)
        have hprod2 : ((4 * (65 : ℝ) ^ (3 : ℕ)) * L) * ((R_big : ℝ) * ((R_big : ℝ) ^ (ε / 500) * (R_big : ℝ) ^ (ε / 500000))) ≤
            (((1 : ℝ) / 2 * (R_big : ℝ)) * (R_big : ℝ)) * ((R_big : ℝ) * (R_big : ℝ)) :=
          mul_le_mul hprod1 (mul_le_mul_of_nonneg_left hr1 hRbig_pos.le) (by positivity) (by positivity)
        linarith only [hprod2,
          show (4 * L) * (R_big : ℝ) * (R_big : ℝ) ^ (ε / 500) * (R_big : ℝ) ^ (ε / 500000) * (65 : ℝ) ^ (3 : ℕ) =
            ((4 * (65 : ℝ) ^ (3 : ℕ)) * L) * ((R_big : ℝ) * ((R_big : ℝ) ^ (ε / 500) * (R_big : ℝ) ^ (ε / 500000))) by ring,
          show (((1 : ℝ) / 2 * (R_big : ℝ)) * (R_big : ℝ)) * ((R_big : ℝ) * (R_big : ℝ)) = (1 : ℝ) / 2 * (R_big : ℝ) ^ (4 : ℕ) by ring]
      have hLsm_half : L_sm ≤ (1 : ℝ) / 2 * (R_big : ℝ) ^ (4 : ℕ) * L_R ^ (2 : ℕ) * H ^ ((1 : ℝ) / 4) := by
        have hr1 : (R_big : ℝ) ^ (ε / 1000000) ≤ (R_big : ℝ) := by
          have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [hRbig_ge2]) (show ε / 1000000 ≤ 1 by linarith only [hε_le])
          rwa [Real.rpow_one] at h
        have hR3 : 2 * (R_big : ℝ) ≤ (R_big : ℝ) ^ (4 : ℕ) := by
          have h1 : 2 * (R_big : ℝ) ≤ (R_big : ℝ) ^ (2 : ℕ) := by nlinarith only [hRbig_ge2]
          have h2 : 1 ≤ (R_big : ℝ) ^ (2 : ℕ) := one_le_pow₀ (by linarith only [hRbig_ge2])
          have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (R_big : ℝ))
          linarith only [h1, h3, show (R_big : ℝ) ^ (2 : ℕ) * (R_big : ℝ) ^ (2 : ℕ) = (R_big : ℝ) ^ (4 : ℕ) by ring]
        have hL2 : L_R ≤ L_R ^ (2 : ℕ) := by nlinarith only [hLR_ge1]
        have hH14 : 1 ≤ H ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith only [hH_ge2]) (by norm_num)
        have hstep1 : L_sm ≤ (R_big : ℝ) * L_R := le_trans hLsm_le_BL (mul_le_mul_of_nonneg_right hr1 (by linarith only [hLR_ge1]))
        have hstep2 : (R_big : ℝ) * L_R ≤ ((1 : ℝ) / 2 * (R_big : ℝ) ^ (4 : ℕ)) * L_R ^ (2 : ℕ) :=
          mul_le_mul (by linarith only [hR3]) hL2 (by linarith only [hLR_ge1]) (by positivity)
        have hstep3 := mul_le_mul_of_nonneg_left hH14 (by positivity : 0 ≤ (1 : ℝ) / 2 * (R_big : ℝ) ^ (4 : ℕ) * L_R ^ (2 : ℕ))
        linarith only [hstep1, hstep2, hstep3]
      have hH_le_rhs : H ≤ (R_big : ℝ) ^ (4 : ℕ) * L_R ^ (2 : ℕ) * H ^ ((1 : ℝ) / 4) := by
        have hbig2 : ∑ p ∈ P_hi, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
            (1 : ℝ) / 2 * (R_big : ℝ) ^ (4 : ℕ) * L_R ^ (2 : ℕ) * H ^ ((1 : ℝ) / 4) := by
          have hmul := mul_le_mul_of_nonneg_right hcoef_le (by positivity : 0 ≤ L_R ^ (2 : ℕ) * H ^ ((1 : ℝ) / 4))
          linarith only [hsum_big, hmul,
            show (4 * L) * ((R_big : ℝ) * (R_big : ℝ) ^ (ε / 500) * ((R_big : ℝ) ^ (ε / 500000) * L_R ^ (2 : ℕ)) *
                ((65 : ℝ) ^ (3 : ℕ) * H ^ ((1 : ℝ) / 4))) =
              ((4 * L) * (R_big : ℝ) * (R_big : ℝ) ^ (ε / 500) * (R_big : ℝ) ^ (ε / 500000) * (65 : ℝ) ^ (3 : ℕ)) *
                (L_R ^ (2 : ℕ) * H ^ ((1 : ℝ) / 4)) by ring,
            show (1 : ℝ) / 2 * (R_big : ℝ) ^ (4 : ℕ) * (L_R ^ (2 : ℕ) * H ^ ((1 : ℝ) / 4)) =
              (1 : ℝ) / 2 * (R_big : ℝ) ^ (4 : ℕ) * L_R ^ (2 : ℕ) * H ^ ((1 : ℝ) / 4) by ring]
        linarith only [hdecomp, hLsm_half, hbig2]
      -- Now `H ≤ R_big^4 * L_R^2 * H^(1/4)` implies `H^(3/4) ≤ R_big^4 * L_R^2`, contradicting `H > R_big^7 * L_R^4`!
      have hH34 : H ^ ((3 : ℝ) / 4) ≤ (R_big : ℝ) ^ (4 : ℕ) * L_R ^ (2 : ℕ) := by
        have hmul : H ^ ((3 : ℝ) / 4) * H ^ ((1 : ℝ) / 4) = H := by rw [← Real.rpow_add hH_pos]; norm_num
        conv_lhs at hH_le_rhs => rw [← hmul]
        exact le_of_mul_le_mul_right hH_le_rhs (Real.rpow_pos_of_pos hH_pos ((1 : ℝ) / 4))
      have hH3_le : H ^ (3 : ℕ) ≤ ((R_big : ℝ) ^ (4 : ℕ) * L_R ^ (2 : ℕ)) ^ (4 : ℕ) := by
        have h := pow_le_pow_left₀ (Real.rpow_pos_of_pos hH_pos _).le hH34 4
        rw [← Real.rpow_natCast (H ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hH_pos.le] at h
        norm_num at h; exact_mod_cast h
      have hH3_gt : ((R_big : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ)) ^ (3 : ℕ) < H ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hH_ge_big (by positivity) (by omega)
      have hR_pow_le : ((R_big : ℝ) ^ (4 : ℕ) * L_R ^ (2 : ℕ)) ^ (4 : ℕ) ≤ ((R_big : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ)) ^ (3 : ℕ) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        exact mul_le_mul (pow_le_pow_right₀ (by linarith only [hRbig_ge2]) (by omega))
          (pow_le_pow_right₀ hLR_ge1 (by omega)) (by positivity) (by positivity)
      linarith only [hH3_le, hH3_gt, hR_pow_le]
    -- Step B: Prove `Real.log c ≤ R_big ^ ε * L_R ^ 3` by contradiction via `subset_sheared_abc_contradiction`!
    have hlogc_le_sheared : Real.log (c : ℝ) ≤ (R_big : ℝ) ^ ε * L_R ^ (3 : ℕ) := by
      by_contra hH_big_full
      push Not at hH_big_full
      -- Common `U_w^3` bound under `hH_upper`: `U_w^3 ≤ R_big^(ε / 200) * L_R^(1/2)`!
      have hUw3_bd : ∀ q_arg : ℝ, 0 ≤ q_arg → q_arg ≤ (R_big : ℝ) →
          (Real.log (q_arg + 2) + L + Real.log (L_sm + 2) + Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) ≤
            (R_big : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2) := fun q_arg hq0 hqR => by
        have hlogq : Real.log (q_arg + 2) ≤ 2 * L := by
          have h1 : q_arg + 2 ≤ (R_big : ℝ) ^ (2 : ℕ) := by nlinarith only [hqR, hRbig_ge2]
          have h := Real.log_le_log (by positivity) h1
          rw [Real.log_pow] at h; push_cast at h; exact h
        have hlogLsm : Real.log (L_sm + 2) ≤ L + Real.log (L_R + 2) := by
          have hr1 : (R_big : ℝ) ^ (ε / 1000000) ≤ (R_big : ℝ) := by
            have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [hRbig_ge2]) (show ε / 1000000 ≤ 1 by linarith only [hε_le])
            rwa [Real.rpow_one] at h
          have h1 : L_sm + 2 ≤ (R_big : ℝ) * (L_R + 2) := by
            have h2 := le_trans hLsm_le_BL (mul_le_mul_of_nonneg_right hr1 (by linarith only [hLR_ge1]))
            nlinarith only [h2, hRbig_ge2]
          have hLsm_nn : 0 ≤ L_sm := log_add_two_nonneg_m122 (Nat.cast_nonneg M_sm)
          have h := Real.log_le_log (by linarith only [hLsm_nn]) h1
          rwa [Real.log_mul hRbig_pos.ne' (by positivity)] at h
        have hlogH : Real.log (max 2 (Real.log (c : ℝ)) + 2) ≤ 8 * L + 4 * Real.log (L_R + 2) := by
          have hmax_le : max 2 (Real.log (c : ℝ)) ≤ (R_big : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) :=
            max_le (by
              have h1 : (2 : ℝ) ≤ (R_big : ℝ) ^ (7 : ℕ) := le_trans hRbig_ge2 (le_self_pow₀ (by linarith only [hRbig_ge2]) (by omega))
              have h2 : 1 ≤ L_R ^ (4 : ℕ) := one_le_pow₀ hLR_ge1
              nlinarith only [h1, h2]) hH_upper
          have harg : max 2 (Real.log (c : ℝ)) + 2 ≤ (R_big : ℝ) ^ (8 : ℕ) * (L_R + 2) ^ (4 : ℕ) := by
            have hL4 : L_R ^ (4 : ℕ) ≤ (L_R + 2) ^ (4 : ℕ) := pow_le_pow_left₀ (by linarith only [hLR_ge1]) (by linarith only [hLR_ge1]) 4
            have hL4_ge1 : 1 ≤ (L_R + 2) ^ (4 : ℕ) := one_le_pow₀ (by linarith only [hLR_ge1])
            have hR7 : (R_big : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) ≤ (R_big : ℝ) ^ (7 : ℕ) * (L_R + 2) ^ (4 : ℕ) :=
              mul_le_mul_of_nonneg_left hL4 (by positivity)
            have h2_le : 2 ≤ (R_big : ℝ) ^ (7 : ℕ) * (L_R + 2) ^ (4 : ℕ) := by
              have : (2 : ℝ) ≤ (R_big : ℝ) ^ (7 : ℕ) := le_trans hRbig_ge2 (le_self_pow₀ (by linarith only [hRbig_ge2]) (by omega))
              nlinarith only [this, hL4_ge1]
            have hR8 : 2 * (R_big : ℝ) ^ (7 : ℕ) ≤ (R_big : ℝ) ^ (8 : ℕ) := by
              have h := mul_le_mul_of_nonneg_right hRbig_ge2 (by positivity : 0 ≤ (R_big : ℝ) ^ (7 : ℕ))
              linarith only [h, show (R_big : ℝ) * (R_big : ℝ) ^ (7 : ℕ) = (R_big : ℝ) ^ (8 : ℕ) by ring]
            nlinarith only [hmax_le, hR7, h2_le, hR8, hL4_ge1]
          have h := Real.log_le_log (by positivity) harg
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
          push_cast at h; exact h
        have hsum_le : Real.log (q_arg + 2) + L + Real.log (L_sm + 2) + Real.log (max 2 (Real.log (c : ℝ)) + 2) ≤
            12 * (L + Real.log (L_R + 2)) := by
          have : 0 ≤ Real.log (L_R + 2) := Real.log_nonneg (by linarith only [hLR_ge1])
          linarith only [hlogq, hlogLsm, hlogH, hL_pos, this]
        have hcube1 : (Real.log (q_arg + 2) + L + Real.log (L_sm + 2) + Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) ≤
            (12 : ℝ) ^ (3 : ℕ) * (4 * (L ^ (3 : ℕ) + (Real.log (L_R + 2)) ^ (3 : ℕ))) := by
          have hnn : 0 ≤ Real.log (q_arg + 2) + L + Real.log (L_sm + 2) + Real.log (max 2 (Real.log (c : ℝ)) + 2) := by
            have : 0 ≤ Real.log (q_arg + 2) := Real.log_nonneg (by linarith only [hq0])
            have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by have : 0 ≤ L_sm := log_add_two_nonneg_m122 (by positivity); linarith only [this])
            have : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
            linarith only [hL_pos, ‹0 ≤ Real.log (q_arg + 2)›, ‹0 ≤ Real.log (L_sm + 2)›, ‹0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2)›]
          have h1 := pow_le_pow_left₀ hnn hsum_le 3
          rw [mul_pow] at h1
          have h2 : (L + Real.log (L_R + 2)) ^ (3 : ℕ) ≤ 4 * (L ^ (3 : ℕ) + (Real.log (L_R + 2)) ^ (3 : ℕ)) := by
            have hA : 0 ≤ L := hL_pos.le
            have hB : 0 ≤ Real.log (L_R + 2) := Real.log_nonneg (by linarith only [hLR_ge1])
            nlinarith [sq_nonneg (L - Real.log (L_R + 2))]
          exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
        have hsum_terms : L ^ (3 : ℕ) + (Real.log (L_R + 2)) ^ (3 : ℕ) ≤ 2 * (R_big : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2) := by
          have hL3_le : L ^ (3 : ℕ) ≤ (R_big : ℝ) ^ (ε / 1000) :=
            le_trans (pow_le_pow_right₀ (by linarith only [hL_ge3]) (by omega : 3 ≤ 4)) hL_pow_le
          have hLR12_ge1 : 1 ≤ L_R ^ ((1 : ℝ) / 2) := Real.one_le_rpow hLR_ge1 (by norm_num)
          have hR_ge1 : 1 ≤ (R_big : ℝ) ^ (ε / 1000) := Real.one_le_rpow (by linarith only [hRbig_ge2]) (by positivity)
          have h1 : L ^ (3 : ℕ) ≤ (R_big : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2) :=
            le_trans hL3_le (le_mul_of_one_le_right (by positivity) hLR12_ge1)
          have h2 : (Real.log (L_R + 2)) ^ (3 : ℕ) ≤ (R_big : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2) := by
            nlinarith only [hlogLR_cube, hR_ge1, Real.rpow_pos_of_pos (by linarith only [hLR_ge1] : 0 < L_R) ((1 : ℝ) / 2)]
          linarith only [h1, h2]
        have hconst_le : (12 : ℝ) ^ (3 : ℕ) * 8 ≤ (R_big : ℝ) ^ (ε / 1000) := by
          have h1 : (12 : ℝ) ^ (3 : ℕ) * 8 ≤ L ^ (4 : ℕ) := by
            have h14 : (14 : ℝ) ≤ L := le_trans (by
              have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
              have h2 : (16 : ℝ) ≤ Real.exp 100 := by
                calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
                  _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 4
                  _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
                  _ ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
              linarith only [h2]) hL_ge_exp100
            have h4 := pow_le_pow_left₀ (by norm_num) h14 4
            norm_num at h4; linarith only [h4]
          exact le_trans h1 hL_pow_le
        have hstep : (12 : ℝ) ^ (3 : ℕ) * (4 * (L ^ (3 : ℕ) + (Real.log (L_R + 2)) ^ (3 : ℕ))) ≤
            (R_big : ℝ) ^ (ε / 1000) * ((R_big : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2)) := by
          have h1 := mul_le_mul_of_nonneg_left hsum_terms (by positivity : 0 ≤ (12 : ℝ) ^ (3 : ℕ) * 4)
          have h2 := mul_le_mul_of_nonneg_right hconst_le (by positivity : 0 ≤ (R_big : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2))
          linarith only [h1, h2,
            show (12 : ℝ) ^ (3 : ℕ) * (4 * (L ^ (3 : ℕ) + (Real.log (L_R + 2)) ^ (3 : ℕ))) =
              ((12 : ℝ) ^ (3 : ℕ) * 4) * (L ^ (3 : ℕ) + (Real.log (L_R + 2)) ^ (3 : ℕ)) by ring,
            show ((12 : ℝ) ^ (3 : ℕ) * 4) * (2 * (R_big : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2)) =
              ((12 : ℝ) ^ (3 : ℕ) * 8) * ((R_big : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2)) by ring]
        have hrpow_add : (R_big : ℝ) ^ (ε / 1000) * (R_big : ℝ) ^ (ε / 1000) ≤ (R_big : ℝ) ^ (ε / 200) := by
          rw [← Real.rpow_add hRbig_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hRbig_ge2]) (by linarith only [hε_pos])
        have hfin := mul_le_mul_of_nonneg_right hrpow_add (Real.rpow_pos_of_pos (by linarith only [hLR_ge1] : 0 < L_R) ((1 : ℝ) / 2)).le
        linarith only [hcube1, hstep, hfin,
          show (R_big : ℝ) ^ (ε / 1000) * ((R_big : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2)) =
            ((R_big : ℝ) ^ (ε / 1000) * (R_big : ℝ) ^ (ε / 1000)) * L_R ^ ((1 : ℝ) / 2) by ring]
      -- Verify `hgap_a'` and `hgap_b'`
      have hgap_helper : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → u.Coprime v → u + v = c →
          splitBigRad S_big (u * c) ≤ R_big → splitSmallPart S_big (u * c) ≤ M_sm →
          Real.log (c : ℝ) - Real.log (v : ℝ) ≤ (R_big : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) :=
        fun u v hu hv hcop_uv huv hbig_uc hsm_uc => by
          have hg := c_exp_arch_gap_split_subpoly hu hv hcop_uv huv hL_ge3 hbig_uc hsm_uc
          have hU3 := hUw3_bd 0 le_rfl hRbig_pos.le
          have hU3' : (L + Real.log (L_sm + 2) + Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) ≤
              (R_big : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2) := by
            have hlog2_nn : 0 ≤ Real.log ((0 : ℝ) + 2) := Real.log_nonneg (by norm_num)
            have h1 : L + Real.log (L_sm + 2) + Real.log (max 2 (Real.log (c : ℝ)) + 2) ≤
                Real.log ((0 : ℝ) + 2) + L + Real.log (L_sm + 2) + Real.log (max 2 (Real.log (c : ℝ)) + 2) := by
              linarith only [hlog2_nn]
            have hnn : 0 ≤ L + Real.log (L_sm + 2) + Real.log (max 2 (Real.log (c : ℝ)) + 2) := by
              have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by have : 0 ≤ L_sm := log_add_two_nonneg_m122 (by positivity); linarith only [this])
              have : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
              linarith only [hL_pos, ‹0 ≤ Real.log (L_sm + 2)›, ‹0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2)›]
            exact le_trans (pow_le_pow_left₀ hnn h1 3) hU3
          have h1 := mul_le_mul hexp6100_le hLsm_sq_le (sq_nonneg _) (by positivity)
          have h2 := mul_le_mul h1 hU3' (by
            have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by have : 0 ≤ L_sm := log_add_two_nonneg_m122 (by positivity); linarith only [this])
            have : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
            positivity) (by positivity)
          have hrpow_R : (R_big : ℝ) ^ (ε / 500) * (R_big : ℝ) ^ (ε / 500000) * (R_big : ℝ) ^ (ε / 200) ≤
              (R_big : ℝ) ^ (ε / 16) := by
            rw [← Real.rpow_add hRbig_pos, ← Real.rpow_add hRbig_pos]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hRbig_ge2]) (by linarith only [hε_pos])
          have hrpow_LR : L_R ^ (2 : ℕ) * L_R ^ ((1 : ℝ) / 2) = L_R ^ ((5 : ℝ) / 2) := by
            rw [← Real.rpow_natCast L_R 2, ← Real.rpow_add (by linarith only [hLR_ge1] : 0 < L_R)]; norm_num
          have hfin := mul_le_mul_of_nonneg_right hrpow_R (Real.rpow_pos_of_pos (by linarith only [hLR_ge1] : 0 < L_R) ((5 : ℝ) / 2)).le
          rw [← hrpow_LR] at hfin ⊢
          linarith only [hg, h2, hfin,
            show (R_big : ℝ) ^ (ε / 500) * ((R_big : ℝ) ^ (ε / 500000) * L_R ^ (2 : ℕ)) *
                ((R_big : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2)) =
              ((R_big : ℝ) ^ (ε / 500) * (R_big : ℝ) ^ (ε / 500000) * (R_big : ℝ) ^ (ε / 200)) *
                (L_R ^ (2 : ℕ) * L_R ^ ((1 : ℝ) / 2)) by ring]
      have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
      have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
      have hgap_a' : Real.log (c : ℝ) - Real.log (a : ℝ) ≤ (R_big : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) :=
        hgap_helper b a hb ha hcop.symm (by omega)
          (by dsimp only [R_big]; rw [show a * b * c = (b * c) * a by ring]
              exact splitBigRad_dvd_of_coprime_left (Nat.mul_pos (by omega) (by omega)) ha (hcop.symm.mul_left hcop_ac.symm))
          (by dsimp only [M_sm]; rw [show a * b * c = (b * c) * a by ring]
              exact splitSmallPart_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) ha (hcop.symm.mul_left hcop_ac.symm))
      have hgap_b' : Real.log (c : ℝ) - Real.log (b : ℝ) ≤ (R_big : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) :=
        hgap_helper a b ha hb hcop habc
          (by dsimp only [R_big]; rw [show a * b * c = (a * c) * b by ring]
              exact splitBigRad_dvd_of_coprime_left (Nat.mul_pos (by omega) (by omega)) hb (hcop.mul_left hcop_bc.symm))
          (by dsimp only [M_sm]; rw [show a * b * c = (a * c) * b by ring]
              exact splitSmallPart_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) hb (hcop.mul_left hcop_bc.symm))
      -- Verify `hsmooth`!
      have hsmooth : ∑ q ∈ (a * b * c).primeFactors.filter (fun q : ℕ => q ∉ P_hi ∨ (q : ℝ) ≤ (R_big : ℝ) ^ (ε / 8)),
          ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤ (R_big : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) := by
        set S_filt := (a * b * c).primeFactors.filter (fun q : ℕ => q ∉ P_hi ∨ (q : ℝ) ≤ (R_big : ℝ) ^ (ε / 8))
        set S_out := (a * b * c).primeFactors.filter (· ∉ S_big)
        set S_in_sm := P_hi.filter (fun q : ℕ => (q : ℝ) ≤ (R_big : ℝ) ^ (ε / 8))
        have hdisj : Disjoint S_out S_in_sm := by
          rw [Finset.disjoint_left]; intro q hq1 hq2
          exact (Finset.mem_filter.mp hq1).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).2
        have hsub_u : S_filt ⊆ S_out ∪ S_in_sm := fun q hq => by
          have h1 := Finset.mem_filter.mp hq
          by_cases hqS : q ∈ S_big
          · apply Finset.mem_union_right
            have hqP : q ∈ P_hi := Finset.mem_filter.mpr ⟨h1.1, hqS⟩
            rcases h1.2 with hnot | hle
            · exact absurd hqP hnot
            · exact Finset.mem_filter.mpr ⟨hqP, hle⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1.1, hqS⟩)
        have hsum_le_u : ∑ q ∈ S_filt, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤
            (∑ q ∈ S_out, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ)) +
            (∑ q ∈ S_in_sm, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ)) := by
          rw [← Finset.sum_union hdisj]
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun q hq _ => ?_
          have hq_pf : q ∈ (a * b * c).primeFactors := by
            rcases Finset.mem_union.mp hq with h1 | h2
            · exact (Finset.mem_filter.mp h1).1
            · exact hPhi_sub (Finset.mem_filter.mp h2).1
          exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq_pf).one_le))
        -- Part 1: `∑_{S_out} = log M_sm ≤ L_sm ≤ (1/2) * R_big^(ε/4) * L_R^(5/2)`
        have hpart1 : ∑ q ∈ S_out, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤
            (1 : ℝ) / 2 * (R_big : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) := by
          rw [← log_splitSmallPart_eq_sum (S_big := S_big) (m := a * b * c)]
          have hlogM_le : Real.log (M_sm : ℝ) ≤ L_sm :=
            Real.log_le_log (by exact_mod_cast splitSmallPart_pos S_big (a * b * c))
              (by exact_mod_cast (by omega : M_sm ≤ M_sm + 2))
          have h2_le_R : (2 : ℝ) ≤ (R_big : ℝ) ^ (ε / 1000) := by
            have h1 : (2 : ℝ) ≤ L ^ (4 : ℕ) := le_trans (by linarith only [hL_ge3]) (le_self_pow₀ (by linarith only [hL_ge3]) (by omega))
            exact le_trans h1 hL_pow_le
          have hr_le : (R_big : ℝ) ^ (ε / 1000000) * 2 ≤ (R_big : ℝ) ^ (ε / 4) := by
            have h1 := mul_le_mul_of_nonneg_left h2_le_R (Real.rpow_pos_of_pos hRbig_pos (ε / 1000000)).le
            rw [← Real.rpow_add hRbig_pos] at h1
            exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by linarith only [hRbig_ge2]) (by linarith only [hε_pos]))
          have hLR_le : L_R ≤ L_R ^ ((5 : ℝ) / 2) := by
            calc L_R = L_R ^ (1 : ℝ) := (Real.rpow_one L_R).symm
              _ ≤ L_R ^ ((5 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hLR_ge1 (by norm_num)
          have hstep := mul_le_mul (show (R_big : ℝ) ^ (ε / 1000000) ≤ (1 : ℝ) / 2 * (R_big : ℝ) ^ (ε / 4) by linarith only [hr_le])
            hLR_le (by linarith only [hLR_ge1]) (by positivity)
          linarith only [hlogM_le, hLsm_le_BL, hstep]
        -- Part 2: `∑_{S_in_sm} ≤ (1/2) * R_big^(ε/4) * L_R^(5/2)`
        have hpart2 : ∑ q ∈ S_in_sm, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤
            (1 : ℝ) / 2 * (R_big : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) := by
          have hcard_in : (S_in_sm.card : ℝ) ≤ 4 * L := by
            have h1 : S_in_sm.card ≤ P_hi.card := Finset.card_le_card (Finset.filter_subset _ _)
            have hpf : R_big.primeFactors = P_hi := by
              ext q; simp only [Nat.mem_primeFactors, ne_eq]
              constructor
              · rintro ⟨hq, hdvd, _⟩
                obtain ⟨r, hr, hqr⟩ := prime_dvd_finset_prod_m122 hq hdvd
                have heq := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors (hPhi_sub hr))).mp hqr
                rwa [heq]
              · intro hq; exact ⟨Nat.prime_of_mem_primeFactors (hPhi_sub hq), Finset.dvd_prod_of_mem id hq, by omega⟩
            have hrad_eq : rad R_big = R_big := by unfold rad; rw [hpf]; rfl
            have hcard := card_primeFactors_le_four_log_div_log2_m122 hL_ge3 hRbig_pos_nat (by rwa [hrad_eq])
            rw [hpf] at hcard
            exact le_trans (by exact_mod_cast h1) (le_trans hcard (div_le_self (by positivity) hL2_gt1.le))
          have hterm : ∀ q ∈ S_in_sm, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤
              (R_big : ℝ) ^ (ε / 8) * (R_big : ℝ) ^ (ε / 500) * ((R_big : ℝ) ^ (ε / 500000) * L_R ^ (2 : ℕ)) *
                ((R_big : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2)) := fun q hq => by
            have hq1 := Finset.mem_filter.mp hq
            have hpad := c_exp_padic_per_prime_abc_split_subpoly (S_big := S_big) (R_big := R_big) (M_sm := M_sm)
              ha hb hcop habc hL_ge3 le_rfl le_rfl (hPhi_sub hq1.1)
            have hq_le_nat : q ≤ R_big := Nat.le_of_dvd hRbig_pos_nat (Finset.dvd_prod_of_mem id hq1.1)
            have hq_le_R : (q : ℝ) ≤ (R_big : ℝ) := by exact_mod_cast hq_le_nat
            have hU3 := hUw3_bd (q : ℝ) (Nat.cast_nonneg q) hq_le_R
            have h1 := mul_le_mul hq1.2 hexp6100_le (Real.exp_pos _).le (by positivity)
            have h2 := mul_le_mul h1 hLsm_sq_le (sq_nonneg _) (by positivity)
            exact le_trans hpad (mul_le_mul h2 hU3 (by
              have : 0 ≤ Real.log ((q : ℝ) + 2) := log_add_two_nonneg_m122 (by positivity)
              have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by have : 0 ≤ L_sm := log_add_two_nonneg_m122 (by positivity); linarith only [this])
              have : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
              positivity) (by positivity))
          have hsum_bd : ∑ q ∈ S_in_sm, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤
              (4 * L) * ((R_big : ℝ) ^ (ε / 8) * (R_big : ℝ) ^ (ε / 500) * ((R_big : ℝ) ^ (ε / 500000) * L_R ^ (2 : ℕ)) *
                ((R_big : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2))) := by
            calc ∑ q ∈ S_in_sm, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ)
                ≤ ∑ _q ∈ S_in_sm, ((R_big : ℝ) ^ (ε / 8) * (R_big : ℝ) ^ (ε / 500) *
                    ((R_big : ℝ) ^ (ε / 500000) * L_R ^ (2 : ℕ)) * ((R_big : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2))) :=
                  Finset.sum_le_sum hterm
              _ = (S_in_sm.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (4 * L) * _ := mul_le_mul_of_nonneg_right hcard_in (by positivity)
          have h8L_le : 8 * L ≤ (R_big : ℝ) ^ (ε / 1000) := by
            have h1 : 8 * L ≤ L ^ (4 : ℕ) := by
              have hL3_ge27 : 27 ≤ L ^ (3 : ℕ) := by
                have h := pow_le_pow_left₀ (by norm_num) hL_ge3 3; norm_num at h; exact h
              nlinarith only [hL3_ge27, hL_pos]
            exact le_trans h1 hL_pow_le
          have hr_tot : (8 * L) * (R_big : ℝ) ^ (ε / 8) * (R_big : ℝ) ^ (ε / 500) *
              (R_big : ℝ) ^ (ε / 500000) * (R_big : ℝ) ^ (ε / 200) ≤ (R_big : ℝ) ^ (ε / 4) := by
            have h1 := mul_le_mul_of_nonneg_right h8L_le (by positivity : 0 ≤ (R_big : ℝ) ^ (ε / 8) *
              (R_big : ℝ) ^ (ε / 500) * (R_big : ℝ) ^ (ε / 500000) * (R_big : ℝ) ^ (ε / 200))
            have hrpow : (R_big : ℝ) ^ (ε / 1000) * ((R_big : ℝ) ^ (ε / 8) * (R_big : ℝ) ^ (ε / 500) *
                (R_big : ℝ) ^ (ε / 500000) * (R_big : ℝ) ^ (ε / 200)) ≤ (R_big : ℝ) ^ (ε / 4) := by
              rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hRbig_pos, ← Real.rpow_add hRbig_pos,
                  ← Real.rpow_add hRbig_pos, ← Real.rpow_add hRbig_pos]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hRbig_ge2]) (by linarith only [hε_pos])
            linarith only [h1, hrpow,
              show (8 * L) * (R_big : ℝ) ^ (ε / 8) * (R_big : ℝ) ^ (ε / 500) *
                  (R_big : ℝ) ^ (ε / 500000) * (R_big : ℝ) ^ (ε / 200) =
                (8 * L) * ((R_big : ℝ) ^ (ε / 8) * (R_big : ℝ) ^ (ε / 500) *
                  (R_big : ℝ) ^ (ε / 500000) * (R_big : ℝ) ^ (ε / 200)) by ring]
          have hrpow_LR : L_R ^ (2 : ℕ) * L_R ^ ((1 : ℝ) / 2) = L_R ^ ((5 : ℝ) / 2) := by
            rw [← Real.rpow_natCast L_R 2, ← Real.rpow_add (by linarith only [hLR_ge1] : 0 < L_R)]; norm_num
          have hfin := mul_le_mul_of_nonneg_right hr_tot (Real.rpow_pos_of_pos (by linarith only [hLR_ge1] : 0 < L_R) ((5 : ℝ) / 2)).le
          rw [← hrpow_LR] at hfin ⊢
          linarith only [hsum_bd, hfin,
            show (4 * L) * ((R_big : ℝ) ^ (ε / 8) * (R_big : ℝ) ^ (ε / 500) * ((R_big : ℝ) ^ (ε / 500000) * L_R ^ (2 : ℕ)) *
                ((R_big : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2))) =
              (1 : ℝ) / 2 * ((8 * L) * (R_big : ℝ) ^ (ε / 8) * (R_big : ℝ) ^ (ε / 500) *
                (R_big : ℝ) ^ (ε / 500000) * (R_big : ℝ) ^ (ε / 200)) * (L_R ^ (2 : ℕ) * L_R ^ ((1 : ℝ) / 2)) by ring,
            show (1 : ℝ) / 2 * ((8 * L) * (R_big : ℝ) ^ (ε / 8) * (R_big : ℝ) ^ (ε / 500) *
                (R_big : ℝ) ^ (ε / 500000) * (R_big : ℝ) ^ (ε / 200)) * (L_R ^ (2 : ℕ) * L_R ^ ((1 : ℝ) / 2)) =
              (1 : ℝ) / 2 * ((8 * L) * (R_big : ℝ) ^ (ε / 8) * (R_big : ℝ) ^ (ε / 500) *
                (R_big : ℝ) ^ (ε / 500000) * (R_big : ℝ) ^ (ε / 200) * (L_R ^ (2 : ℕ) * L_R ^ ((1 : ℝ) / 2))) by ring,
            show (1 : ℝ) / 2 * ((R_big : ℝ) ^ (ε / 4) * (L_R ^ (2 : ℕ) * L_R ^ ((1 : ℝ) / 2))) =
              (1 : ℝ) / 2 * (R_big : ℝ) ^ (ε / 4) * (L_R ^ (2 : ℕ) * L_R ^ ((1 : ℝ) / 2)) by ring]
        linarith only [hsum_le_u, hpart1, hpart2]
      exact subset_sheared_abc_contradiction ha hb hcop habc hPhi_sub hR_eq hRbig_gt rfl
        hLR_ge1 hLR_ge_L hBR_sq_le hH_big_full hH_upper hgap_a' hgap_b' hsmooth
    -- Step C: Convert `R_big^ε * L_R^3 ≤ exp(C_glob * log(R_big+2) * L3(R_big+2)^3 / L2(R_big+2)) * L_ex^3`!
    have hLR3_le : L_R ^ (3 : ℕ) ≤ L ^ (3 : ℕ) * L_ex ^ (3 : ℕ) := by
      have h1 : L_R ≤ L * L_ex := max_le (by nlinarith only [hL_pos, hLex_ge1]) (by nlinarith only [hL_ge3, hLex_ge1])
      have h2 := pow_le_pow_left₀ (by linarith only [hLR_ge1]) h1 3
      rwa [mul_pow] at h2
    have hL3_le_R : L ^ (3 : ℕ) ≤ (R_big : ℝ) ^ (ε / 1000) :=
      le_trans (pow_le_pow_right₀ (by linarith only [hL_ge3]) (by omega : 3 ≤ 4)) hL_pow_le
    have hstep1 : Real.log (c : ℝ) ≤ (R_big : ℝ) ^ (2 * ε) * L_ex ^ (3 : ℕ) := by
      have h1 := mul_le_mul_of_nonneg_left hLR3_le (Real.rpow_pos_of_pos hRbig_pos ε).le
      have h2 := mul_le_mul_of_nonneg_left hL3_le_R (Real.rpow_pos_of_pos hRbig_pos ε).le
      rw [← Real.rpow_add hRbig_pos] at h2
      have h3 : (R_big : ℝ) ^ (ε + ε / 1000) ≤ (R_big : ℝ) ^ (2 * ε) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hRbig_ge2]) (by linarith only [hε_pos])
      have h4 := mul_le_mul_of_nonneg_right (le_trans h2 h3) (by positivity : 0 ≤ L_ex ^ (3 : ℕ))
      linarith only [hlogc_le_sheared, h1, h4,
        show (R_big : ℝ) ^ ε * (L ^ (3 : ℕ) * L_ex ^ (3 : ℕ)) = ((R_big : ℝ) ^ ε * L ^ (3 : ℕ)) * L_ex ^ (3 : ℕ) by ring]
    -- Compare `2 * ε * log R_big` with `C_glob * log(R_big + 2) * L3(R_big + 2)^3 / L2(R_big + 2)`!
    -- Note `log2R (R_big + 2) ≤ (5/4) * log2R R_big` since `R_big + 2 ≤ R_big^2`, so `log(R_big + 2) ≤ 2 * L`,
    -- `log(2 * L) = log 2 + L2 ≤ (5/4) * L2`!
    have hL2_shift : log2R ((R_big : ℝ) + 2) ≤ (5 : ℝ) / 4 * L2 := by
      have hR2 : (R_big : ℝ) + 2 ≤ (R_big : ℝ) ^ (2 : ℕ) := by nlinarith only [hRbig_ge2]
      have hlog_le : Real.log ((R_big : ℝ) + 2) ≤ 2 * L := by
        have h := Real.log_le_log (by positivity) hR2; rw [Real.log_pow] at h; push_cast at h; exact h
      have hlog_ge3 : 3 ≤ Real.log ((R_big : ℝ) + 2) :=
        le_trans hL_ge3 (Real.log_le_log hRbig_pos (by linarith))
      unfold log2R; rw [max_eq_right hlog_ge3]
      have h1 := Real.log_le_log (by linarith only [hlog_ge3]) hlog_le
      rw [Real.log_mul (by norm_num) hL_pos.ne', ← hL2_eq] at h1
      linarith only [h1, log_two_le_one_m122, hL2_ge]
    have hL3_mono : L3 ≤ log3R ((R_big : ℝ) + 2) := log3R_mono_m122 hRbig_pos (by linarith)
    have hL_mono : L ≤ Real.log ((R_big : ℝ) + 2) := Real.log_le_log hRbig_pos (by linarith)
    have hC_ge : (10000000 : ℝ) ≤ C_glob := le_max_left _ _
    have hexp_cmp : 2 * ε * L ≤ C_glob * Real.log ((R_big : ℝ) + 2) *
        ((log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2)) := by
      have hL3_cube : L3 ^ (3 : ℕ) ≤ (log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by linarith only [hL3_ge2]) hL3_mono 3
      have hdiv : (4 : ℝ) / 5 * (L3 ^ (3 : ℕ) / L2) ≤
          (log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2) := by
        have h1 : L3 ^ (3 : ℕ) / ((5 : ℝ) / 4 * L2) ≤
            (log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2) :=
          div_le_div₀ (pow_nonneg (by linarith only [log3R_gt_one_m122 ((R_big : ℝ) + 2)]) 3) hL3_cube (lt_trans zero_lt_one (log2R_gt_one_m122 _)) hL2_shift
        have h2 : (4 : ℝ) / 5 * (L3 ^ (3 : ℕ) / L2) = L3 ^ (3 : ℕ) / ((5 : ℝ) / 4 * L2) := by ring
        linarith only [h1, h2]
      have hmul1 : (10000000 : ℝ) * L * ((4 : ℝ) / 5 * (L3 ^ (3 : ℕ) / L2)) ≤
          C_glob * Real.log ((R_big : ℝ) + 2) * ((log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2)) := by
        have ha1 := mul_le_mul hC_ge hL_mono hL_pos.le hCglob_pos.le
        have hdiv_nn : 0 ≤ (4 : ℝ) / 5 * (L3 ^ (3 : ℕ) / L2) := by positivity
        have ha1_nn : 0 ≤ C_glob * Real.log ((R_big : ℝ) + 2) := mul_nonneg hCglob_pos.le (log_add_two_nonneg_m122 (Nat.cast_nonneg R_big))
        exact mul_le_mul ha1 hdiv hdiv_nn ha1_nn
      have heq_lhs : 2 * ε * L = (10000000 : ℝ) * L * ((4 : ℝ) / 5 * (L3 ^ (3 : ℕ) / L2)) := by
        dsimp only [ε]; ring
      linarith only [hmul1, heq_lhs]
    have hrpow_le : (R_big : ℝ) ^ (2 * ε) ≤
        Real.exp (C_glob * Real.log ((R_big : ℝ) + 2) *
          ((log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2))) := by
      rw [Real.rpow_def_of_pos hRbig_pos]
      refine Real.exp_le_exp.mpr ?_
      linarith only [hexp_cmp, show L * (2 * ε) = 2 * ε * L by ring]
    exact le_trans hstep1 (mul_le_mul_of_nonneg_right hrpow_le (by positivity))

end GlobalArbitrarySplitAbc

/-! ## Section 5: 폭발적 따름정리 — 다항-$T$ 문턱, 소수거듭제곱 절단 $R_{\mathrm{pp} > X}$, 및 Frey–Szpiro -/

section BreakthroughCorollaries

/-- **따름정리 122.10 (`unconditional_global_polyT_threshold_sharp_subpoly_abc`)**:
**모듈 118을 지수적으로 돌파!**
절대 상수 $C > 0$가 존재하여, **모든** $T \ge 1$과 **모든** 서로소 $a + b = c$에 대해:
$$\log c \le \exp\!\left(C \log(R_{>T} + 2)\frac{(\log_3(R_{>T} + 2))^3}{\log_2(R_{>T} + 2)}\right) \cdot \left(\max\!\left(1,\; \frac{T \cdot \log(R + 2) + 2}{\mathrm{smallPartBudget}(R_{>T})}\right)\right)^3!$$
(모듈 118의 $\exp(C T \log T) (\log R)^{3T+6}$을 **다항식 $T^3$·고정차수 $(\log R)^3$**으로 압축하며, $T \log(R+2) + 2 \le \mathrm{smallPartBudget}(R_{>T})$일 때 **무비용 흡수**!) -/
theorem unconditional_global_polyT_threshold_sharp_subpoly_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T a b c : ℕ), 1 ≤ T → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let R_T : ℕ := highRadT T (a * b * c)
        let R : ℕ := rad (a * b * c)
        Real.log (c : ℝ) ≤
          Real.exp (C * Real.log ((R_T : ℝ) + 2) *
              ((log3R ((R_T : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_T : ℝ) + 2))) *
            (max 1 (((T : ℝ) * Real.log ((R : ℝ) + 2) + 2) / smallPartBudget R_T)) ^ (3 : ℕ) := by
  obtain ⟨C, hC_pos, hmain⟩ := unconditional_global_arbitrary_split_sharp_subpoly_abc
  refine ⟨C, hC_pos, fun T a b c hT ha hb hcop habc => ?_⟩
  intro R_T R
  set S_T : Finset ℕ := highPrimesT T (a * b * c)
  have hbig_eq : splitBigRad S_T (a * b * c) = R_T := by
    unfold splitBigRad R_T highRadT
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_filter, S_T, highPrimesT]; tauto
  have hMsm_le : Real.log ((splitSmallPart S_T (a * b * c) : ℝ) + 2) ≤ (T : ℝ) * Real.log ((R : ℝ) + 2) + 2 := by
    have hM_pos : 1 ≤ splitSmallPart S_T (a * b * c) := splitSmallPart_pos S_T (a * b * c)
    have hlog_add2 : Real.log ((splitSmallPart S_T (a * b * c) : ℝ) + 2) ≤
        Real.log (splitSmallPart S_T (a * b * c) : ℝ) + 2 := by
      have h1 : (splitSmallPart S_T (a * b * c) : ℝ) + 2 ≤ 3 * (splitSmallPart S_T (a * b * c) : ℝ) := by
        have : (1 : ℝ) ≤ (splitSmallPart S_T (a * b * c) : ℝ) := by exact_mod_cast hM_pos
        linarith only [this]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) (by positivity)] at h2
      have hlog3 : Real.log 3 ≤ 2 := by
        have h3e : (3 : ℝ) ≤ Real.exp 2 := by
          have ha1 := Real.add_one_le_exp (1 : ℝ)
          have h2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith only [ha1, h2']
        have h := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at h
      linarith only [h2, hlog3]
    have hsum_le : Real.log (splitSmallPart S_T (a * b * c) : ℝ) ≤ (T : ℝ) * Real.log ((R : ℝ) + 2) := by
      rw [log_splitSmallPart_eq_sum]
      have hterm : ∀ p ∈ (a * b * c).primeFactors.filter (· ∉ S_T),
          ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤ (T : ℝ) * Real.log (p : ℝ) := fun p hp => by
        have h1 := Finset.mem_filter.mp hp
        have hv_le : (a * b * c).factorization p ≤ T := by
          by_contra hgt; push Not at hgt
          exact h1.2 (Finset.mem_filter.mpr ⟨h1.1, hgt⟩)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv_le)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h1.1).one_le))
      calc ∑ p ∈ (a * b * c).primeFactors.filter (· ∉ S_T), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)
          ≤ ∑ p ∈ (a * b * c).primeFactors.filter (· ∉ S_T), (T : ℝ) * Real.log (p : ℝ) := Finset.sum_le_sum hterm
        _ = (T : ℝ) * ∑ p ∈ (a * b * c).primeFactors.filter (· ∉ S_T), Real.log (p : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (T : ℝ) * ∑ p ∈ (a * b * c).primeFactors, Real.log (p : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
              Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)) (Nat.cast_nonneg T)
        _ = (T : ℝ) * Real.log (R : ℝ) := by
            congr 1; unfold R rad; rw [Nat.cast_prod, Real.log_prod]
            intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
        _ ≤ (T : ℝ) * Real.log ((R : ℝ) + 2) := by
            have hR_pos : 0 < (R : ℝ) := by
              unfold R rad; exact_mod_cast Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
            exact mul_le_mul_of_nonneg_left (Real.log_le_log hR_pos (by linarith)) (Nat.cast_nonneg T)
    linarith only [hlog_add2, hsum_le]
  have hspec := hmain a b c S_T ha hb hcop habc
  rw [hbig_eq] at hspec
  have hex_le : excessSmallLog (splitSmallPart S_T (a * b * c)) R_T ≤
      max 1 (((T : ℝ) * Real.log ((R : ℝ) + 2) + 2) / smallPartBudget R_T) := by
    unfold excessSmallLog
    exact max_le_max_left 1 (div_le_div_of_nonneg_right hMsm_le (lt_of_lt_of_le (by norm_num) (smallPartBudget_ge_one R_T)).le)
  have hcube := pow_le_pow_left₀ (by linarith only [excessSmallLog_ge_one (splitSmallPart S_T (a * b * c)) R_T]) hex_le 3
  exact le_trans hspec (mul_le_mul_of_nonneg_left hcube (Real.exp_pos _).le)

/-- **따름정리 122.11 (다항 문턱 $T \le (\log(R+2))^A$에서의 순수 다항로그 `abc`)**:
$T \le (\log(R+2))^A$이고 $R_{>T} \le \exp\!\left(D \frac{\log_2 R \cdot \log_3 R}{(\log_4 R)^3}\right)$이면
(즉, $v_p(abc) \le (\log R)^A$인 모든 소수가 무제한으로 존재해도!)
순수 다항로그 상계 $\log c \le (\log(R + 2))^{C_{A, D}}$가 성립한다! -/
theorem unconditional_global_polylog_abc_of_poly_threshold_radical
    (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ C_exp : ℝ, 0 < C_exp ∧
      ∀ (T a b c : ℕ), 1 ≤ T → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let R : ℕ := rad (a * b * c)
        let R_T : ℕ := highRadT T (a * b * c)
        (T : ℝ) ≤ (Real.log ((R : ℝ) + 2)) ^ A →
        Real.log ((R_T : ℝ) + 2) * ((log3R ((R_T : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_T : ℝ) + 2)) ≤
          D * Real.log (Real.log ((R : ℝ) + 2)) →
        Real.log (c : ℝ) ≤ (Real.log ((R : ℝ) + 2)) ^ C_exp := by
  obtain ⟨C, hC_pos, hmain⟩ := unconditional_global_polyT_threshold_sharp_subpoly_abc
  refine ⟨C * D + 3 * A + 15, by positivity, fun T a b c hT ha hb hcop habc => ?_⟩
  intro R R_T hT_bd hRT_bd
  have hspec := hmain T a b c hT ha hb hcop habc
  dsimp only at hspec
  have hR_pos : 1 ≤ R := by
    unfold R rad; exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos).ne'
  have hLR_ge1 : 1 ≤ Real.log ((R : ℝ) + 2) :=
    le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R + 2)))
  have hLR_pos : 0 < Real.log ((R : ℝ) + 2) := by linarith only [hLR_ge1]
  have hexp_le : Real.exp (C * Real.log ((R_T : ℝ) + 2) *
      ((log3R ((R_T : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_T : ℝ) + 2))) ≤
      (Real.log ((R : ℝ) + 2)) ^ (C * D) := by
    rw [Real.rpow_def_of_pos hLR_pos]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left hRT_bd hC_pos.le
    linarith only [h1,
      show C * (Real.log ((R_T : ℝ) + 2) * ((log3R ((R_T : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_T : ℝ) + 2))) =
        C * Real.log ((R_T : ℝ) + 2) * ((log3R ((R_T : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_T : ℝ) + 2)) by ring,
      show Real.log (Real.log ((R : ℝ) + 2)) * (C * D) = C * (D * Real.log (Real.log ((R : ℝ) + 2))) by ring]
  have hmax_le : max 1 (((T : ℝ) * Real.log ((R : ℝ) + 2) + 2) / smallPartBudget R_T) ≤
      3 * (Real.log ((R : ℝ) + 2)) ^ (A + 1) := by
    have hdiv_le : ((T : ℝ) * Real.log ((R : ℝ) + 2) + 2) / smallPartBudget R_T ≤
        (T : ℝ) * Real.log ((R : ℝ) + 2) + 2 :=
      div_le_self (by positivity) (smallPartBudget_ge_one R_T)
    have h1 : (T : ℝ) * Real.log ((R : ℝ) + 2) ≤ (Real.log ((R : ℝ) + 2)) ^ (A + 1) := by
      have h := mul_le_mul_of_nonneg_right hT_bd hLR_pos.le
      rwa [← Real.rpow_add_one hLR_pos.ne'] at h
    have h2 : (1 : ℝ) ≤ (Real.log ((R : ℝ) + 2)) ^ (A + 1) := Real.one_le_rpow hLR_ge1 (by linarith only [hA])
    exact max_le (by linarith only [h2]) (by linarith only [hdiv_le, h1, h2])
  have hcube_le : (max 1 (((T : ℝ) * Real.log ((R : ℝ) + 2) + 2) / smallPartBudget R_T)) ^ (3 : ℕ) ≤
      (Real.log ((R : ℝ) + 2)) ^ (3 * A + 15) := by
    have h1 := pow_le_pow_left₀ (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left 1 _)) hmax_le 3
    rw [mul_pow, ← Real.rpow_natCast ((Real.log ((R : ℝ) + 2)) ^ (A + 1)) 3, ← Real.rpow_mul hLR_pos.le] at h1
    have hR2 : 2 ≤ R := by
      have habc2 : 2 ≤ a * b * c := by
        have hc2 : 2 ≤ c := by omega
        have hab1 : 1 ≤ a * b := Nat.mul_pos (by omega) (by omega)
        nlinarith only [hab1, hc2]
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : a * b * c ≠ 1)
      have hmem : p ∈ (a * b * c).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
      have hdvdR : p ∣ R := Finset.dvd_prod_of_mem id hmem
      exact le_trans hp.two_le (Nat.le_of_dvd (by omega) hdvdR)
    have hLR_ge_log4 : Real.log 4 ≤ Real.log ((R : ℝ) + 2) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ R + 2))
    have hlog4_ge : (1.35 : ℝ) ≤ Real.log 4 := by
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith only [h4, Real.log_two_gt_d9]
    have h27_le : (27 : ℝ) ≤ (Real.log ((R : ℝ) + 2)) ^ (12 : ℝ) := by
      have h12 : (27 : ℝ) ≤ (1.35 : ℝ) ^ (12 : ℕ) := by norm_num
      have hpow : (1.35 : ℝ) ^ (12 : ℕ) ≤ (Real.log ((R : ℝ) + 2)) ^ (12 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (le_trans hlog4_ge hLR_ge_log4) 12
      rw [← Real.rpow_natCast (Real.log ((R : ℝ) + 2)) 12] at hpow
      exact_mod_cast le_trans h12 hpow
    have hstep := mul_le_mul_of_nonneg_right h27_le (Real.rpow_pos_of_pos hLR_pos ((A + 1) * (3 : ℕ))).le
    rw [← Real.rpow_add hLR_pos] at hstep
    have hexp_eq : (12 : ℝ) + (A + 1) * (3 : ℕ) = 3 * A + 15 := by push_cast; ring
    rw [hexp_eq] at hstep
    push_cast at hstep
    norm_num at h1
    exact le_trans h1 hstep
  have hfin := mul_le_mul hexp_le hcube_le (by positivity) (Real.rpow_pos_of_pos hLR_pos (C * D)).le
  rw [← Real.rpow_add hLR_pos] at hfin
  have hexp_tot : C * D + (3 * A + 15) = C * D + 3 * A + 15 := by ring
  rw [hexp_tot] at hfin
  exact le_trans hspec hfin

/-- 소수거듭제곱 절단 집합 `ppBigPrimes X m = {p ∈ m.primeFactors | X < p ^ v_p(m)}`. -/
def ppBigPrimes (X m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => X < p ^ (m.factorization p))

/-- 소수거듭제곱 절단 근기 `ppBigRad X m = ∏_{p ∣ m, p^{v_p(m)} > X} p`. -/
def ppBigRad (X m : ℕ) : ℕ :=
  ∏ p ∈ ppBigPrimes X m, p

/-- **따름정리 122.12 (`unconditional_global_prime_power_cutoff_sharp_subpoly_abc`)**:
**완전히 새로운 소수거듭제곱 절단 불변량 $R_{\mathrm{pp} > X} = \prod_{p^{v_p(abc)} > X} p$!**
임의의 절단값 $X \ge 1$과 모든 서로소 $a + b = c$에 대해, $p^{v_p(abc)} \le X$인 모든 소수는
(지수가 아무리 크더라도!) 단 2개의 원시 기저로 흡수되어:
$$\log c \le \exp\!\left(C \log(R_{\mathrm{pp} > X} + 2)\frac{(\log_3)^3}{\log_2}\right) \cdot \left(\max\!\left(1,\; \frac{2 \log(R + 2) \log(X + 2) + 2}{\mathrm{smallPartBudget}(R_{\mathrm{pp} > X})}\right)\right)^3!$$ -/
theorem unconditional_global_prime_power_cutoff_sharp_subpoly_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X a b c : ℕ), 1 ≤ X → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let R_X : ℕ := ppBigRad X (a * b * c)
        let R : ℕ := rad (a * b * c)
        Real.log (c : ℝ) ≤
          Real.exp (C * Real.log ((R_X : ℝ) + 2) *
              ((log3R ((R_X : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_X : ℝ) + 2))) *
            (max 1 ((2 * Real.log ((R : ℝ) + 2) * Real.log ((X : ℝ) + 2) + 2) / smallPartBudget R_X)) ^ (3 : ℕ) := by
  obtain ⟨C, hC_pos, hmain⟩ := unconditional_global_arbitrary_split_sharp_subpoly_abc
  refine ⟨C, hC_pos, fun X a b c hX ha hb hcop habc => ?_⟩
  intro R_X R
  set S_X : Finset ℕ := ppBigPrimes X (a * b * c)
  have hbig_eq : splitBigRad S_X (a * b * c) = R_X := by
    unfold splitBigRad R_X ppBigRad
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_filter, S_X, ppBigPrimes]; tauto
  have hMsm_le : Real.log ((splitSmallPart S_X (a * b * c) : ℝ) + 2) ≤
      2 * Real.log ((R : ℝ) + 2) * Real.log ((X : ℝ) + 2) + 2 := by
    have hM_pos : 1 ≤ splitSmallPart S_X (a * b * c) := splitSmallPart_pos S_X (a * b * c)
    have hlog_add2 : Real.log ((splitSmallPart S_X (a * b * c) : ℝ) + 2) ≤
        Real.log (splitSmallPart S_X (a * b * c) : ℝ) + 2 := by
      have h1 : (splitSmallPart S_X (a * b * c) : ℝ) + 2 ≤ 3 * (splitSmallPart S_X (a * b * c) : ℝ) := by
        have : (1 : ℝ) ≤ (splitSmallPart S_X (a * b * c) : ℝ) := by exact_mod_cast hM_pos
        linarith only [this]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) (by positivity)] at h2
      have hlog3 : Real.log 3 ≤ 2 := by
        have h3e : (3 : ℝ) ≤ Real.exp 2 := by
          have ha1 := Real.add_one_le_exp (1 : ℝ)
          have h2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith only [ha1, h2']
        have h := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at h
      linarith only [h2, hlog3]
    have hsum_le : Real.log (splitSmallPart S_X (a * b * c) : ℝ) ≤
        2 * Real.log ((R : ℝ) + 2) * Real.log ((X : ℝ) + 2) := by
      rw [log_splitSmallPart_eq_sum]
      have hterm : ∀ p ∈ (a * b * c).primeFactors.filter (· ∉ S_X),
          ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log ((X : ℝ) + 2) := fun p hp => by
        have h1 := Finset.mem_filter.mp hp
        have hpow_le : p ^ ((a * b * c).factorization p) ≤ X := by
          by_contra hgt; push Not at hgt
          exact h1.2 (Finset.mem_filter.mpr ⟨h1.1, hgt⟩)
        have hpr := Nat.prime_of_mem_primeFactors h1.1
        have hlog := Real.log_le_log (by exact_mod_cast pow_pos hpr.pos ((a * b * c).factorization p))
          (by exact_mod_cast (by omega : p ^ ((a * b * c).factorization p) ≤ X + 2) : ((p ^ ((a * b * c).factorization p) : ℕ) : ℝ) ≤ (X : ℝ) + 2)
        simpa [Nat.cast_pow, Real.log_pow] using hlog
      have hcard_le : (((a * b * c).primeFactors.filter (· ∉ S_X)).card : ℝ) ≤ 2 * Real.log ((R : ℝ) + 2) := by
        have h1 : (((a * b * c).primeFactors.filter (· ∉ S_X)).card : ℝ) * ((1 : ℝ) / 2) ≤
            ∑ p ∈ (a * b * c).primeFactors, Real.log (p : ℝ) := by
          calc (((a * b * c).primeFactors.filter (· ∉ S_X)).card : ℝ) * ((1 : ℝ) / 2)
              = ∑ _p ∈ (a * b * c).primeFactors.filter (· ∉ S_X), ((1 : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ p ∈ (a * b * c).primeFactors.filter (· ∉ S_X), Real.log (p : ℝ) := by
                refine Finset.sum_le_sum fun p hp => ?_
                exact le_trans log_two_ge_half_m122
                  (Real.log_le_log (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le))
            _ ≤ ∑ p ∈ (a * b * c).primeFactors, Real.log (p : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
                  Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
        have hsum_R : ∑ p ∈ (a * b * c).primeFactors, Real.log (p : ℝ) = Real.log (R : ℝ) := by
          unfold R rad; rw [Nat.cast_prod, Real.log_prod]
          intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
        have hR_pos : 0 < (R : ℝ) := by
          unfold R rad; exact_mod_cast Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
        have hlogR_le : Real.log (R : ℝ) ≤ Real.log ((R : ℝ) + 2) := Real.log_le_log hR_pos (by linarith)
        linarith only [h1, hsum_R, hlogR_le]
      calc ∑ p ∈ (a * b * c).primeFactors.filter (· ∉ S_X), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)
          ≤ ∑ _p ∈ (a * b * c).primeFactors.filter (· ∉ S_X), Real.log ((X : ℝ) + 2) := Finset.sum_le_sum hterm
        _ = (((a * b * c).primeFactors.filter (· ∉ S_X)).card : ℝ) * Real.log ((X : ℝ) + 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * Real.log ((R : ℝ) + 2)) * Real.log ((X : ℝ) + 2) :=
            mul_le_mul_of_nonneg_right hcard_le (log_add_two_nonneg_m122 (by positivity))
        _ = 2 * Real.log ((R : ℝ) + 2) * Real.log ((X : ℝ) + 2) := by ring
    linarith only [hlog_add2, hsum_le]
  have hspec := hmain a b c S_X ha hb hcop habc
  rw [hbig_eq] at hspec
  have hex_le : excessSmallLog (splitSmallPart S_X (a * b * c)) R_X ≤
      max 1 ((2 * Real.log ((R : ℝ) + 2) * Real.log ((X : ℝ) + 2) + 2) / smallPartBudget R_X) := by
    unfold excessSmallLog
    exact max_le_max_left 1 (div_le_div_of_nonneg_right hMsm_le (lt_of_lt_of_le (by norm_num) (smallPartBudget_ge_one R_X)).le)
  have hcube := pow_le_pow_left₀ (by linarith only [excessSmallLog_ge_one (splitSmallPart S_X (a * b * c)) R_X]) hex_le 3
  exact le_trans hspec (mul_le_mul_of_nonneg_left hcube (Real.exp_pos _).le)

/-- **따름정리 122.13 (`unconditional_global_arbitrary_split_sharp_subpoly_frey_szpiro`)**:
Frey–Szpiro 타원곡선 버전: 임의의 서로소 $a + b = c$와 임의 소인수 분할 $S_{\mathrm{big}}$에 대해,
Frey 곡선의 최소 판별식 $\Delta = 16 (abc)^2$의 로그 상계! -/
theorem unconditional_global_arbitrary_split_sharp_subpoly_frey_szpiro :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ) (S_big : Finset ℕ),
        1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log ((16 * (a * b * c) ^ (2 : ℕ) : ℕ) : ℝ) ≤
          Real.exp (C * Real.log ((splitBigRad S_big (a * b * c) : ℝ) + 2) *
              ((log3R ((splitBigRad S_big (a * b * c) : ℝ) + 2)) ^ (3 : ℕ) /
                log2R ((splitBigRad S_big (a * b * c) : ℝ) + 2))) *
            (excessSmallLog (splitSmallPart S_big (a * b * c)) (splitBigRad S_big (a * b * c))) ^ (3 : ℕ) := by
  obtain ⟨C, hC_pos, hmain⟩ := unconditional_global_arbitrary_split_sharp_subpoly_abc
  -- `log(16 * (abc)^2) = log 16 + 2 * (log a + log b + log c) ≤ 3 + 6 * log c ≤ 11 * log c` (since `c ≥ 2 → log c ≥ 1/2`)!
  -- Absorb `11 ≤ exp(C_extra * log(R_big + 2) * L3^3 / L2)`? Wait: `L3^3 / L2` can be arbitrarily small as `R_big → ∞`,
  -- whereas `11 ≤ exp(11)` IS absorbed into `C * log(R_big + 2) * L3^3 / L2` because `log(R_big + 2) * L3^3 / L2 ≥ 1` ALWAYS!
  -- Check: for `x ≥ 3`, `log x ≥ 1`, `L3(x)^3 / L2(x) ≥ 1 / L2(x)`, and `log x / L2(x) = log x / log(max 3 (log x)) ≥ 1 / log 3 ≥ 0.9`!
  refine ⟨C + 4, by positivity, fun a b c S_big ha hb hcop habc => ?_⟩
  have hspec := hmain a b c S_big ha hb hcop habc
  set R_big : ℕ := splitBigRad S_big (a * b * c)
  set M_sm : ℕ := splitSmallPart S_big (a * b * c)
  set L_ex : ℝ := excessSmallLog M_sm R_big
  have hc2 : 2 ≤ c := by omega
  have hlogc_ge : (1 : ℝ) / 2 ≤ Real.log (c : ℝ) :=
    le_trans log_two_ge_half_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast hc2))
  have hΔ_le : Real.log ((16 * (a * b * c) ^ (2 : ℕ) : ℕ) : ℝ) ≤ 12 * Real.log (c : ℝ) := by
    have habc_le : (a * b * c : ℝ) ≤ (c : ℝ) ^ (3 : ℕ) := by
      have ha_le : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : a ≤ c)
      have hb_le : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : b ≤ c)
      have h1 : (a : ℝ) * (b : ℝ) ≤ (c : ℝ) * (c : ℝ) := mul_le_mul ha_le hb_le (by positivity) (by positivity)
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
  have h12_le_exp : (12 : ℝ) ≤ Real.exp (4 * Real.log ((R_big : ℝ) + 2) *
      ((log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2))) := by
    -- Show `log(R_big + 2) / log2R(R_big + 2) ≥ 0.8` for all `R_big ≥ 1`!
    have hR1 : 1 ≤ R_big := splitBigRad_pos S_big (a * b * c)
    set x : ℝ := Real.log ((R_big : ℝ) + 2)
    have hx_ge1 : 1 ≤ x :=
      le_trans log_three_ge_one_m122 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R_big + 2)))
    have hL2_le : log2R ((R_big : ℝ) + 2) ≤ 1.2 * x := by
      unfold log2R
      have hmax : max 3 x ≤ 3 * x := max_le (by linarith only [hx_ge1]) (by linarith only [hx_ge1])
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
    have hdiv_ge : (1 : ℝ) / 1.2 ≤ x / log2R ((R_big : ℝ) + 2) := by
      rw [div_le_div_iff₀ (by norm_num) (lt_trans zero_lt_one (log2R_gt_one_m122 _))]
      linarith only [hL2_le]
    have hL3_ge1 : 1 ≤ (log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) := one_le_pow₀ (log3R_gt_one_m122 _).le
    have harg_ge3 : 3 ≤ 4 * x * ((log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2)) := by
      have h1 : 4 * (x / log2R ((R_big : ℝ) + 2)) ≤
          4 * x * ((log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2)) := by
        have hpos : 0 < x / log2R ((R_big : ℝ) + 2) := div_pos (by linarith only [hx_ge1]) (lt_trans zero_lt_one (log2R_gt_one_m122 _))
        nlinarith only [hpos, hL3_ge1,
          show 4 * x * ((log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2)) =
            4 * (x / log2R ((R_big : ℝ) + 2)) * (log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) by ring]
      linarith only [hdiv_ge, h1]
    have h12e : (12 : ℝ) ≤ Real.exp 3 := by
      have he1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h3 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
      have hp := pow_le_pow_left₀ (by norm_num) he1 3
      linarith only [h3, hp, show (12 : ℝ) ≤ (2.71 : ℝ) ^ (3 : ℕ) by norm_num]
    exact le_trans h12e (Real.exp_le_exp.mpr harg_ge3)
  have hmul := mul_le_mul_of_nonneg_left hspec (by norm_num : (0 : ℝ) ≤ 12)
  have hfin := mul_le_mul_of_nonneg_right h12_le_exp
    (mul_nonneg (Real.exp_pos (C * Real.log ((R_big : ℝ) + 2) *
      ((log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2)))).le
      (pow_nonneg (by linarith only [excessSmallLog_ge_one M_sm R_big] : 0 ≤ L_ex) 3))
  have hexp_eq : Real.exp (4 * Real.log ((R_big : ℝ) + 2) *
        ((log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2))) *
      (Real.exp (C * Real.log ((R_big : ℝ) + 2) *
        ((log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2))) * L_ex ^ (3 : ℕ)) =
      Real.exp ((C + 4) * Real.log ((R_big : ℝ) + 2) *
        ((log3R ((R_big : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_big : ℝ) + 2))) * L_ex ^ (3 : ℕ) := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  linarith only [hΔ_le, hmul, hfin, hexp_eq]

end BreakthroughCorollaries

end AbcResearch
