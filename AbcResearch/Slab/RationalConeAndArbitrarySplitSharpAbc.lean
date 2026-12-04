import AbcResearch.AbcBounds.ArbitrarySplitAndFermatCatalanBreakthroughAbc

/-!
# 모듈 123: $(D, N)$-유리원뿔 부치 붕괴 + 임의 소인수 분할 융합 초다항식 `abc` (`RationalConeAndArbitrarySplitSharpAbc`)

모듈 120–122의 원시(비거듭제곱) 기저 무-$n^n$ 아르키메데스·$p$-진 Baker 엔진과
모듈 118의 보편 부분집합 전단 모순 엔진(`subset_sheared_abc_contradiction`) 위에,
**$D$-제곱 리프팅($a^D, b^D, c^D$)을 통한 $(D, N)$-유리원뿔(Rational-Cone / Farey-Ray) 부치 붕괴**를 새롭게 발견·정형화한다!

## 핵심 수학적 돌파 (`sorry`, `admit`, 커스텀 `axiom` 0개)
임의의 서로소 $a + b = c$에서 $e_2 = v_2(abc) \ge 1$는 항상 존재한다.
임의의 소인수 부분집합 $S_{\mathrm{small}}$(소수거듭제곱 곱 $M_{\mathrm{small}}$),
임의의 분모 $D \ge 1$ 및 분자 상한 $N \ge 1$에 대해,
**$(D, N)$-유리원뿔**
$$S_{\mathrm{cone}} = \left\{ p \in (abc).\mathrm{primeFactors} \setminus S_{\mathrm{small}} \;\middle|\; \exists j \in \{1, \dots, N\},\; D \cdot v_p(abc) = j \cdot e_2 \right\}$$
에 속하는 **모든 $N$개의 유리수 배수 부치 준위 $\frac{1}{D} e_2, \frac{2}{D} e_2, \dots, \frac{N}{D} e_2$**를
$a^D, b^D, c^D$ 상에서 **단 2개의 원시 기저 $U_x, U_y$** (높이 $\le N \log R$)로 완전히 붕괴시킨다!
(이때 $D$는 기저 높이가 아니라 지수 $B$에만 곱해져 Baker 전치인자 밖에는 **오직 $\log D$**로만 등장하며,
짝수 $D$에서도 $x + y \mid x^2 - y^2 \mid x^D - y^D$, 홀수 $D$에서는 $x + y \mid x^D + y^D$로 모든 $D \ge 1$에 대해 $p$-진 Baker가 성립한다!)

## 주요 수출 정리
1. `c_exp_baker_prefactor_cone_subpoly`, `c_exp_arch_gap_cone_subpoly`, `c_exp_padic_per_prime_abc_cone_subpoly`:
   $(D, N)$-유리원뿔 + 임의 $S_{\mathrm{small}}$ 통합 원시 기저 Baker 상계.
2. `unconditional_pure_polylog_rational_cone_abc` (**무지수 순수 다항로그 유리원뿔 `abc`**):
   $R_{\mathrm{rem}} = 1$ (즉, $S_{\mathrm{small}}$ 바깥의 모든 소인수가 $\left\{\frac{1}{D} e_2, \dots, \frac{N}{D} e_2\right\}$에 속할 때)
   $\omega(abc) \to \infty$에 완전히 무관한 순수 다항로그 상계!
3. `unconditional_global_rational_cone_split_sharp_subpoly_abc` (**전역 초다항식 + 3중 무비용 흡수 주정리**):
   $$\log c \le \exp\!\left(C \log(R_{\mathrm{rem}} + 2)\frac{(\log_3)^3}{\log_2}\right) \cdot A_{\mathrm{sm}}^3 \cdot A_{\mathrm{cone}}^6 \cdot A_D^6,$$
   여기서 $\log(M_{\mathrm{small}} + 2),\, N \log(R + 2) + 2,\, \log(D + 2) \le B_{\mathrm{sm}}(R_{\mathrm{rem}})$이면
   세 초과 인자가 모두 $1$로 **100% 무비용 흡수**!
4. `unconditional_global_farey_cone_threshold_sharp_subpoly_abc` (**Farey 유리수 $\frac{a}{q}$ ($1 \le a, q \le M$) + 다항-$T$ 문턱 융합 정리**).
5. `unconditional_global_polylog_abc_of_poly_threshold_and_rational_cone` (**다항 문턱 + 다항 유리원뿔 순수 다항로그 정리**).
6. `unconditional_global_rational_cone_split_sharp_subpoly_frey_szpiro` (**Frey–Szpiro 타원곡선 버전**).
-/

namespace AbcResearch

open Nat Finset BigOperators
open scoped Classical

/-! ## Section 1: 기초 보조 정리 (지수가 $D$일 때 가분성 및 로그/부트스트랩) -/

section ConeElemHelpers

private lemma log_three_ge_one_m123 : (1 : ℝ) ≤ Real.log 3 := by
  have h : Real.exp 1 ≤ (3 : ℝ) := by linarith only [Real.exp_one_lt_d9]
  have h1 := Real.log_le_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at h1

private lemma log_two_ge_half_m123 : (1 : ℝ) / 2 ≤ Real.log 2 := by
  linarith only [Real.log_two_gt_d9]

private lemma log_two_le_one_m123 : Real.log 2 ≤ 1 := by
  linarith only [Real.log_two_lt_d9]

private lemma log_add_two_nonneg_m123 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.log (x + 2) :=
  Real.log_nonneg (by linarith only [hx])

private lemma log2R_gt_one_m123 (x : ℝ) : 1 < log2R x := by
  unfold log2R
  have h : Real.exp 1 < max 3 (Real.log x) :=
    lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) (le_max_left 3 _)
  have := Real.log_lt_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at this

private lemma log3R_gt_one_m123 (x : ℝ) : 1 < log3R x := by
  unfold log3R
  have h : Real.exp 1 < max 3 (log2R x) :=
    lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) (le_max_left 3 _)
  have := Real.log_lt_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at this

private lemma log2R_mono_m123 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2R x ≤ log2R y := by
  unfold log2R
  exact Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left 3 _))
    (max_le_max_left 3 (Real.log_le_log hx hxy))

private lemma log3R_mono_m123 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log3R x ≤ log3R y := by
  unfold log3R
  exact Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left 3 _))
    (max_le_max_left 3 (log2R_mono_m123 hx hxy))

private lemma prime_dvd_finset_prod_m123 {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hpi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

/-- 정수 차분 가분성: 임의의 `D : ℕ`에 대해 `(y - x) ∣ (y^D - x^D)`! -/
private lemma int_sub_dvd_pow_sub_pow_m123 (y x : ℤ) (D : ℕ) : (y - x) ∣ (y ^ D - x ^ D) :=
  sub_dvd_pow_sub_pow y x D

/-- 홀수 `D`에 대한 정수 합 가분성: `Odd D → (x + y) ∣ (x^D + y^D)`! -/
private lemma int_add_dvd_pow_add_pow_of_odd_m123 (x y : ℤ) {D : ℕ} (hodd : Odd D) :
    (x + y) ∣ (x ^ D + y ^ D) := by
  have h1 := sub_dvd_pow_sub_pow x (-y) D
  rw [sub_neg_eq_add, hodd.neg_pow, sub_neg_eq_add] at h1
  exact h1

/-- 짝수 `D ≥ 2`에 대한 정수 합-차분 가분성: `Even D → (x + y) ∣ (x^D - y^D)`! -/
private lemma int_add_dvd_pow_sub_pow_of_even_m123 (x y : ℤ) {D : ℕ} (heven : Even D) :
    (x + y) ∣ (x ^ D - y ^ D) := by
  rcases heven with ⟨k, rfl⟩
  have hsq : x ^ (k + k) - y ^ (k + k) = (x ^ 2) ^ k - (y ^ 2) ^ k := by
    rw [← pow_mul, ← pow_mul, two_mul]
  rw [hsq]
  have h1 : (x + y) ∣ (x ^ 2 - y ^ 2) := ⟨x - y, by ring⟩
  exact dvd_trans h1 (sub_dvd_pow_sub_pow (x ^ 2) (y ^ 2) k)

/-- 서로소 `a + b = c`에 대해 `2 ∣ a * b * c` (따라서 `1 ≤ (a * b * c).factorization 2`)! -/
lemma two_dvd_abc_of_add {a b c : ℕ} (habc : a + b = c) : 2 ∣ a * b * c := by
  by_cases ha : 2 ∣ a
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha b) c
  · by_cases hb : 2 ∣ b
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb a) c
    · have hc : 2 ∣ c := by omega
      exact dvd_mul_of_dvd_right hc (a * b)

lemma e2_pos_of_add {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) :
    1 ≤ (a * b * c).factorization 2 := by
  have hpos : a * b * c ≠ 0 := by
    have : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega
  exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two hpos (two_dvd_abc_of_add habc)

private lemma log_le_three_rpow_third_m123 {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ 3 * t ^ ((1 : ℝ) / 3) := by
  have ht_pos : 0 < t := by linarith only [ht]
  have h1 : Real.log (t ^ ((1 : ℝ) / 3)) ≤ t ^ ((1 : ℝ) / 3) := by
    linarith only [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos ((1 : ℝ) / 3))]
  rw [Real.log_rpow ht_pos] at h1
  linarith only [h1]

private lemma universal_log_cube_bootstrap_m123 {H A C₁ C₂ : ℝ}
    (hA : 1 ≤ A) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hbd : H ≤ A * (Real.log (C₁ * H + 2) + C₂) ^ (3 : ℕ)) :
    H ≤ (2 : ℝ) ^ (20 : ℕ) * A * (Real.log (C₁ * A + 2) + C₂) ^ (3 : ℕ) := by
  set U : ℝ := Real.log (C₁ * A + 2) + C₂
  have hCA_ge1 : 1 ≤ C₁ * A := by nlinarith only [hA, hC₁]
  have hlogCA_ge1 : 1 ≤ Real.log (C₁ * A + 2) :=
    le_trans log_three_ge_one_m123 (Real.log_le_log (by norm_num) (by linarith only [hCA_ge1]))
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
      linarith only [h1, hlogU, log_two_le_one_m123]
    nlinarith only [hsum, hU_ge2, hlogt_nn]
  have ht13_ge1 : 1 ≤ t ^ ((1 : ℝ) / 3) := Real.one_le_rpow ht_gt1.le (by norm_num)
  have hbase_le : Real.log t + 15 ≤ 18 * t ^ ((1 : ℝ) / 3) := by
    have hlt := log_le_three_rpow_third_m123 ht_gt1.le
    linarith only [hlt, ht13_ge1]
  have hcube_le : (Real.log (C₁ * H + 2) + C₂) ^ (3 : ℕ) ≤ 18 ^ (3 : ℕ) * t * U ^ (3 : ℕ) := by
    have hnn : 0 ≤ Real.log (C₁ * H + 2) + C₂ := by
      have : 0 ≤ Real.log (C₁ * H + 2) := log_add_two_nonneg_m123 (mul_nonneg (by linarith only [hC₁]) (lt_trans hH₀_pos hgt).le)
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

private lemma card_primeFactors_le_four_log_div_log2_m123 {m R : ℕ}
    (hL3 : 3 ≤ Real.log (R : ℝ)) (hrad : rad m ≤ R) :
    (m.primeFactors.card : ℝ) ≤ 4 * Real.log (R : ℝ) / log2R (R : ℝ) := by
  set L : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := log2R (R : ℝ)
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_pos : 0 < L2 := by linarith only [log2R_gt_one_m123 (R : ℝ)]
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
    dsimp only [s_lo, s_hi]
    rw [Finset.filter_union_filter_not_eq]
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

private lemma prod_log_primes_subpoly_m123 {s : Finset ℕ} {R : ℕ}
    (hL3 : 3 ≤ Real.log (R : ℝ)) (hs_pr : ∀ p ∈ s, p.Prime) (hprod_le : (∏ p ∈ s, p) ≤ R) :
    ∏ p ∈ s, Real.log (p : ℝ) ≤ Real.exp (2000 * (Real.log (R : ℝ) * log3R (R : ℝ) / log2R (R : ℝ))) := by
  set L : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := log2R (R : ℝ)
  set L3 : ℝ := log3R (R : ℝ)
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_gt1 : 1 < L2 := log2R_gt_one_m123 (R : ℝ)
  have hL3_gt1 : 1 < L3 := log3R_gt_one_m123 (R : ℝ)
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  by_cases hs0 : s.card = 0
  · rw [Finset.card_eq_zero.mp hs0, Finset.prod_empty]; exact Real.one_le_exp (by positivity)
  have hm_pos : 1 ≤ ∏ p ∈ s, p :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp => (hs_pr p hp).pos).ne'
  have hpf : (∏ p ∈ s, p).primeFactors = s := by
    ext p; simp only [Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_m123 hp hdvd
      rwa [(Nat.prime_dvd_prime_iff_eq hp (hs_pr q hq)).mp hqp]
    · intro hp; exact ⟨hs_pr p hp, Finset.dvd_prod_of_mem id hp, by omega⟩
  have hrad_eq : rad (∏ p ∈ s, p) = ∏ p ∈ s, p := by unfold rad; rw [hpf]
  have hcard_le : (s.card : ℝ) ≤ 4 * L / L2 := by
    have h1 := card_primeFactors_le_four_log_div_log2_m123 hL3 (by rw [hrad_eq]; exact hprod_le)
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

private lemma E_sub_le_two_L_m123 {R_rem : ℕ} (hL3 : 3 ≤ Real.log (R_rem : ℝ)) :
    Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ) ≤ 2 * Real.log (R_rem : ℝ) := by
  set L : ℝ := Real.log (R_rem : ℝ)
  set L2 : ℝ := log2R (R_rem : ℝ)
  set L3 : ℝ := log3R (R_rem : ℝ)
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_gt1 : 1 < L2 := log2R_gt_one_m123 (R_rem : ℝ)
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

private lemma log_cube_le_sqrt_of_ge_exp100_m123 {x : ℝ} (hx : Real.exp 100 ≤ x) :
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

private lemma log_le_four_rpow_quarter_m123 {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have hx_pos : 0 < x := by linarith only [hx]
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 4))
  rw [Real.log_rpow hx_pos] at h; linarith only [h]

end ConeElemHelpers

/-! ## Section 2: $(D, N)$-유리원뿔 + 임의 $S_{\mathrm{small}}$ 통합 원시 기저 및 Baker 상계 -/

section RationalConeBasis

/-- 소인수 `p`가 기준 부치 `e0 ≥ 1`의 `(D, N)`-유리원뿔에 속하는 조건:
    `∃ j, 1 ≤ j ∧ j ≤ N ∧ D * m.factorization p = j * e0`. -/
def inRatCone (D N e0 m p : ℕ) : Prop :=
  1 ≤ e0 ∧ ∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧ D * m.factorization p = j * e0

/-- `m`의 소인수 중 `S_small`에 속하지 않고 `(D, N)`-유리원뿔에 속하는 소인수 집합. -/
noncomputable def conePrimes (S_small : Finset ℕ) (D N e0 m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => p ∉ S_small ∧ inRatCone D N e0 m p)

/-- `m`의 소인수 중 `S_small`에도 없고 `(D, N)`-유리원뿔에도 없는 잔여 소인수 집합. -/
noncomputable def coneRemPrimes (S_small : Finset ℕ) (D N e0 m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => p ∉ S_small ∧ ¬ inRatCone D N e0 m p)

/-- 잔여 소인수의 무제곱 근기 `R_rem = ∏_{p ∈ coneRemPrimes} p`. -/
noncomputable def coneRemRad (S_small : Finset ℕ) (D N e0 m : ℕ) : ℕ :=
  ∏ p ∈ coneRemPrimes S_small D N e0 m, p

/-- `S_small` 위의 소수거듭제곱 곱 `M_small = ∏_{p ∈ m.pf ∩ S_small} p^{v_p(m)}`. -/
def coneSmallPart (S_small : Finset ℕ) (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (· ∈ S_small), p ^ (m.factorization p)

/-- `(D, N)`-유리원뿔 위의 붕괴 기저 `U_cone = ∏_{p ∈ conePrimes} p^{(D * v_p(m)) / e0}`!
    핵심 항등식: `U_cone ^ e0 = (∏_{p ∈ conePrimes} p^{v_p(m)}) ^ D`! -/
noncomputable def coneCollapseBase (S_small : Finset ℕ) (D N e0 m : ℕ) : ℕ :=
  ∏ p ∈ conePrimes S_small D N e0 m, p ^ ((D * m.factorization p) / e0)

/-- `(D, N)`-유리원뿔 + `S_small` 통합 원시 기저 (`n ≤ |rem| + 4`!). -/
noncomputable def coneBasis (S_small : Finset ℕ) (D N e0 x y : ℕ) : Finset ℕ :=
  (coneRemPrimes S_small D N e0 (x * y)) ∪
  (if 2 ≤ coneSmallPart S_small x then {primBase (coneSmallPart S_small x)} else ∅) ∪
  (if 2 ≤ coneSmallPart S_small y then {primBase (coneSmallPart S_small y)} else ∅) ∪
  (if 2 ≤ coneCollapseBase S_small D N e0 x then {primBase (coneCollapseBase S_small D N e0 x)} else ∅) ∪
  (if 2 ≤ coneCollapseBase S_small D N e0 y then {primBase (coneCollapseBase S_small D N e0 y)} else ∅)

/-- `coneBasis` 위에서 `x^D`를 표현하는 지수 함수! -/
noncomputable def coneExp (S_small : Finset ℕ) (D N e0 x q : ℕ) : ℕ :=
  if q ∈ coneRemPrimes S_small D N e0 x then D * x.factorization q
  else if 2 ≤ coneSmallPart S_small x ∧ q = primBase (coneSmallPart S_small x) then
    D * primExp (coneSmallPart S_small x)
  else if 2 ≤ coneCollapseBase S_small D N e0 x ∧ q = primBase (coneCollapseBase S_small D N e0 x) then
    e0 * primExp (coneCollapseBase S_small D N e0 x)
  else 0

lemma coneRemRad_pos (S_small : Finset ℕ) (D N e0 m : ℕ) : 1 ≤ coneRemRad S_small D N e0 m := by
  unfold coneRemRad
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne'

lemma coneSmallPart_pos (S_small : Finset ℕ) (m : ℕ) : 1 ≤ coneSmallPart S_small m := by
  unfold coneSmallPart
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _).ne'

lemma coneCollapseBase_pos (S_small : Finset ℕ) (D N e0 m : ℕ) : 1 ≤ coneCollapseBase S_small D N e0 m := by
  unfold coneCollapseBase
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _).ne'

lemma coneSmallPart_dvd {S_small : Finset ℕ} {m : ℕ} (hm : 1 ≤ m) : coneSmallPart S_small m ∣ m := by
  unfold coneSmallPart
  have hsub : m.primeFactors.filter (· ∈ S_small) ⊆ m.primeFactors := Finset.filter_subset _ _
  have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ m.factorization p) hsub
  rwa [← Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)] at h1

lemma coneCollapseBase_pow_e0 {S_small : Finset ℕ} {D N e0 m : ℕ} :
    (coneCollapseBase S_small D N e0 m) ^ e0 =
      (∏ p ∈ conePrimes S_small D N e0 m, p ^ m.factorization p) ^ D := by
  unfold coneCollapseBase
  rw [← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← pow_mul, ← pow_mul]
  congr 1
  rcases (Finset.mem_filter.mp hp).2.2 with ⟨he0, j, _, _, hmul⟩
  rw [hmul, Nat.mul_div_cancel j (by omega)]
  linarith [hmul]

lemma coneCollapseBase_primeFactors_sub {S_small : Finset ℕ} {D N e0 m : ℕ} :
    (coneCollapseBase S_small D N e0 m).primeFactors ⊆ conePrimes S_small D N e0 m := by
  intro p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ coneCollapseBase S_small D N e0 m := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_m123 hpr hdvd
  have hqp' : p ∣ q := hpr.dvd_of_dvd_pow hqp
  have hqpr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  rwa [(Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hqp']

lemma coneSmallPart_primeFactors_sub {S_small : Finset ℕ} {m : ℕ} :
    (coneSmallPart S_small m).primeFactors ⊆ m.primeFactors.filter (· ∈ S_small) := by
  intro p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ coneSmallPart S_small m := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_m123 hpr hdvd
  have hqp' : p ∣ q := hpr.dvd_of_dvd_pow hqp
  have hqpr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  rwa [(Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hqp']

lemma coprime_of_primeFactors_disjoint {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hdisj : Disjoint a.primeFactors b.primeFactors) : a.Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpdvd (Nat.gcd_dvd_left a b), by omega⟩
  have hpb : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpdvd (Nat.gcd_dvd_right a b), by omega⟩
  exact Finset.disjoint_left.mp hdisj hpa hpb

lemma coneCollapseBase_not_dvd_of_coprime {S_small : Finset ℕ} {D N e0 m z : ℕ}
    (_hm : 1 ≤ m) (hz : 1 ≤ z) (hcop : m.Coprime z) :
    (coneCollapseBase S_small D N e0 m).Coprime z := by
  refine coprime_of_primeFactors_disjoint (coneCollapseBase_pos _ _ _ _ _) hz ?_
  rw [Finset.disjoint_left]; intro p hpc hpz
  have hpm : p ∈ m.primeFactors := (Finset.mem_filter.mp (coneCollapseBase_primeFactors_sub hpc)).1
  exact Finset.disjoint_left.mp (primeFactors_disjoint_of_coprime hcop) hpm hpz

lemma coneRemPrimes_mul_of_coprime {S_small : Finset ℕ} {D N e0 x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    coneRemPrimes S_small D N e0 (x * y) =
      coneRemPrimes S_small D N e0 x ∪ coneRemPrimes S_small D N e0 y := by
  unfold coneRemPrimes
  ext p
  simp only [Finset.mem_filter, Finset.mem_union, hcop.primeFactors_mul]
  have hfac_x : p ∈ x.primeFactors → (x * y).factorization p = x.factorization p := fun hpx => by
    have hpny : p ∉ y.primeFactors := Finset.disjoint_left.mp (primeFactors_disjoint_of_coprime hcop) hpx
    have hy0 : y.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h =>
      hpny (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpx, h, by omega⟩)
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hy0, add_zero]
  have hfac_y : p ∈ y.primeFactors → (x * y).factorization p = y.factorization p := fun hpy => by
    have hpnx : p ∉ x.primeFactors := Finset.disjoint_right.mp (primeFactors_disjoint_of_coprime hcop) hpy
    have hx0 : x.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h =>
      hpnx (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpy, h, by omega⟩)
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hx0, zero_add]
  constructor
  · rintro ⟨hpx | hpy, hns, hnc⟩
    · exact Or.inl ⟨hpx, hns, fun hc => hnc (by unfold inRatCone at hc ⊢; rwa [hfac_x hpx])⟩
    · exact Or.inr ⟨hpy, hns, fun hc => hnc (by unfold inRatCone at hc ⊢; rwa [hfac_y hpy])⟩
  · rintro (⟨hpx, hns, hnc⟩ | ⟨hpy, hns, hnc⟩)
    · exact ⟨Or.inl hpx, hns, fun hc => hnc (by unfold inRatCone at hc ⊢; rwa [← hfac_x hpx])⟩
    · exact ⟨Or.inr hpy, hns, fun hc => hnc (by unfold inRatCone at hc ⊢; rwa [← hfac_y hpy])⟩

lemma coneRemRad_mul_of_coprime {S_small : Finset ℕ} {D N e0 x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    coneRemRad S_small D N e0 (x * y) = coneRemRad S_small D N e0 x * coneRemRad S_small D N e0 y := by
  unfold coneRemRad
  rw [coneRemPrimes_mul_of_coprime hx hy hcop]
  have hdisj : Disjoint (coneRemPrimes S_small D N e0 x) (coneRemPrimes S_small D N e0 y) :=
    Finset.disjoint_filter_filter (primeFactors_disjoint_of_coprime hcop)
  exact Finset.prod_union hdisj

lemma coneRemRad_le_of_coprime_left {S_small : Finset ℕ} {D N e0 x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    coneRemRad S_small D N e0 x ≤ coneRemRad S_small D N e0 (x * y) := by
  rw [coneRemRad_mul_of_coprime hx hy hcop]
  exact Nat.le_mul_of_pos_right _ (coneRemRad_pos _ _ _ _ _)

lemma coneSmallPart_mul_of_coprime {S_small : Finset ℕ} {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    coneSmallPart S_small (x * y) = coneSmallPart S_small x * coneSmallPart S_small y := by
  unfold coneSmallPart
  rw [hcop.primeFactors_mul, Finset.filter_union,
      Finset.prod_union (Finset.disjoint_filter_filter (primeFactors_disjoint_of_coprime hcop))]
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

lemma coneSmallPart_le_of_coprime_left {S_small : Finset ℕ} {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    coneSmallPart S_small x ≤ coneSmallPart S_small (x * y) := by
  rw [coneSmallPart_mul_of_coprime hx hy hcop]
  exact Nat.le_mul_of_pos_right _ (coneSmallPart_pos _ _)

lemma log_coneSmallPart_eq_sum {S_small : Finset ℕ} {m : ℕ} :
    Real.log (coneSmallPart S_small m : ℝ) =
      ∑ p ∈ m.primeFactors.filter (· ∈ S_small), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
  unfold coneSmallPart
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)

lemma log_coneCollapseBase_le {S_small : Finset ℕ} {D N e0 m R : ℕ}
    (hR : rad m ≤ R) :
    Real.log (coneCollapseBase S_small D N e0 m : ℝ) ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) := by
  unfold coneCollapseBase
  rw [Nat.cast_prod, Real.log_prod]
  · have hterm : ∀ p ∈ conePrimes S_small D N e0 m,
        Real.log ((p ^ ((D * m.factorization p) / e0) : ℕ) : ℝ) ≤ (N : ℝ) * Real.log (p : ℝ) := fun p hp => by
      rw [Nat.cast_pow, Real.log_pow]
      rcases (Finset.mem_filter.mp hp).2.2 with ⟨he0, j, _, hjN, hmul⟩
      rw [hmul, Nat.mul_div_cancel j (by omega)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjN)
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le))
    calc ∑ p ∈ conePrimes S_small D N e0 m, Real.log ((p ^ ((D * m.factorization p) / e0) : ℕ) : ℝ)
        ≤ ∑ p ∈ conePrimes S_small D N e0 m, (N : ℝ) * Real.log (p : ℝ) := Finset.sum_le_sum hterm
      _ = (N : ℝ) * ∑ p ∈ conePrimes S_small D N e0 m, Real.log (p : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (N : ℝ) * ∑ p ∈ m.primeFactors, Real.log (p : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log (p : ℝ))
            (Finset.filter_subset _ _) fun p hp _ =>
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

lemma coneBasis_properties {S_small : Finset ℕ} {D N e0 x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    (∀ q ∈ coneBasis S_small D N e0 x y, PrimitiveNat q) ∧
    (∀ q₁ ∈ coneBasis S_small D N e0 x y, ∀ q₂ ∈ coneBasis S_small D N e0 x y, q₁ ≠ q₂ → q₁.Coprime q₂) ∧
    (∀ q ∈ coneBasis S_small D N e0 x y, ∀ p : ℕ, p.Prime → p ∣ q → p ∣ x * y) ∧
    (coneBasis S_small D N e0 x y).card ≤ (coneRemPrimes S_small D N e0 (x * y)).card + 4 := by
  have hmem_cases : ∀ q ∈ coneBasis S_small D N e0 x y,
      q ∈ coneRemPrimes S_small D N e0 (x * y) ∨
      (2 ≤ coneSmallPart S_small x ∧ q = primBase (coneSmallPart S_small x)) ∨
      (2 ≤ coneSmallPart S_small y ∧ q = primBase (coneSmallPart S_small y)) ∨
      (2 ≤ coneCollapseBase S_small D N e0 x ∧ q = primBase (coneCollapseBase S_small D N e0 x)) ∨
      (2 ≤ coneCollapseBase S_small D N e0 y ∧ q = primBase (coneCollapseBase S_small D N e0 y)) := fun q hq => by
    unfold coneBasis at hq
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
      · split_ifs at h4 with hcx
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hcx, Finset.mem_singleton.mp h4⟩)))
        · simp at h4
    · split_ifs at h5 with hcy
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hcy, Finset.mem_singleton.mp h5⟩)))
      · simp at h5
  -- Pairwise coprimality of the 5 families via disjoint primeFactors!
  have hdisj_sm_cone_x : (coneSmallPart S_small x).Coprime (coneCollapseBase S_small D N e0 x) := by
    refine coprime_of_primeFactors_disjoint (coneSmallPart_pos _ _) (coneCollapseBase_pos _ _ _ _ _) ?_
    rw [Finset.disjoint_left]; intro p hp1 hp2
    exact (Finset.mem_filter.mp (coneCollapseBase_primeFactors_sub hp2)).2.1
      (Finset.mem_filter.mp (coneSmallPart_primeFactors_sub hp1)).2
  have hdisj_sm_cone_y : (coneSmallPart S_small y).Coprime (coneCollapseBase S_small D N e0 y) := by
    refine coprime_of_primeFactors_disjoint (coneSmallPart_pos _ _) (coneCollapseBase_pos _ _ _ _ _) ?_
    rw [Finset.disjoint_left]; intro p hp1 hp2
    exact (Finset.mem_filter.mp (coneCollapseBase_primeFactors_sub hp2)).2.1
      (Finset.mem_filter.mp (coneSmallPart_primeFactors_sub hp1)).2
  have hcop_smx_smy : (coneSmallPart S_small x).Coprime (coneSmallPart S_small y) :=
    (hcop.coprime_dvd_left (coneSmallPart_dvd hx)).coprime_dvd_right (coneSmallPart_dvd hy)
  have hcop_cx_cy : (coneCollapseBase S_small D N e0 x).Coprime (coneCollapseBase S_small D N e0 y) := by
    refine coprime_of_primeFactors_disjoint (coneCollapseBase_pos _ _ _ _ _) (coneCollapseBase_pos _ _ _ _ _) ?_
    rw [Finset.disjoint_left]; intro p hp1 hp2
    exact Finset.disjoint_left.mp (primeFactors_disjoint_of_coprime hcop)
      (Finset.mem_filter.mp (coneCollapseBase_primeFactors_sub hp1)).1
      (Finset.mem_filter.mp (coneCollapseBase_primeFactors_sub hp2)).1
  have hcop_smx_cy : (coneSmallPart S_small x).Coprime (coneCollapseBase S_small D N e0 y) :=
    (coneCollapseBase_not_dvd_of_coprime hy hx hcop.symm).symm.coprime_dvd_left (coneSmallPart_dvd hx)
  have hcop_smy_cx : (coneSmallPart S_small y).Coprime (coneCollapseBase S_small D N e0 x) :=
    (coneCollapseBase_not_dvd_of_coprime hx hy hcop).symm.coprime_dvd_left (coneSmallPart_dvd hy)
  have hrem_not_sm : ∀ p ∈ coneRemPrimes S_small D N e0 (x * y), ∀ m, ¬ p ∣ coneSmallPart S_small m := fun p hp m hdvd => by
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hpm : p ∈ (coneSmallPart S_small m).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpr, hdvd, (by have := coneSmallPart_pos S_small m; omega)⟩
    exact (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp (coneSmallPart_primeFactors_sub hpm)).2
  have hrem_not_cone : ∀ p ∈ coneRemPrimes S_small D N e0 (x * y),
      ¬ p ∣ coneCollapseBase S_small D N e0 x ∧ ¬ p ∣ coneCollapseBase S_small D N e0 y := fun p hp => by
    rw [coneRemPrimes_mul_of_coprime hx hy hcop] at hp
    have hpr : p.Prime := by
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1
      · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1
    constructor
    · intro hdvd
      have hpc : p ∈ conePrimes S_small D N e0 x := coneCollapseBase_primeFactors_sub
        (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by have := coneCollapseBase_pos S_small D N e0 x; omega⟩)
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp hpc).2.2
      · exact Finset.disjoint_left.mp (primeFactors_disjoint_of_coprime hcop)
          (Finset.mem_filter.mp hpc).1 (Finset.mem_filter.mp h2).1
    · intro hdvd
      have hpc : p ∈ conePrimes S_small D N e0 y := coneCollapseBase_primeFactors_sub
        (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by have := coneCollapseBase_pos S_small D N e0 y; omega⟩)
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact Finset.disjoint_left.mp (primeFactors_disjoint_of_coprime hcop)
          (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp hpc).1
      · exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp hpc).2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases hmem_cases q hq with h1 | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact PrimitiveNat.of_prime (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
    · exact primBase_primitive h
    · exact primBase_primitive h
    · exact primBase_primitive h
    · exact primBase_primitive h
  · intro q₁ hq₁ q₂ hq₂ hne
    rcases hmem_cases q₁ hq₁ with h1 | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases hmem_cases q₂ hq₂ with h2 | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1)).mpr hne
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1).coprime_iff_not_dvd.mpr
        (primBase_not_dvd_of_not_dvd (hrem_not_sm q₁ h1 x))
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1).coprime_iff_not_dvd.mpr
        (primBase_not_dvd_of_not_dvd (hrem_not_sm q₁ h1 y))
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1).coprime_iff_not_dvd.mpr
        (primBase_not_dvd_of_not_dvd (hrem_not_cone q₁ h1).1)
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1).coprime_iff_not_dvd.mpr
        (primBase_not_dvd_of_not_dvd (hrem_not_cone q₁ h1).2)
    · exact ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1).coprime_iff_not_dvd.mpr
        (primBase_not_dvd_of_not_dvd (hrem_not_sm q₂ h2 x))).symm
    · exact absurd rfl hne
    · exact primBase_coprime hcop_smx_smy
    · exact primBase_coprime hdisj_sm_cone_x
    · exact primBase_coprime hcop_smx_cy
    · exact ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1).coprime_iff_not_dvd.mpr
        (primBase_not_dvd_of_not_dvd (hrem_not_sm q₂ h2 y))).symm
    · exact primBase_coprime hcop_smx_smy.symm
    · exact absurd rfl hne
    · exact primBase_coprime hcop_smy_cx
    · exact primBase_coprime hdisj_sm_cone_y
    · exact ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1).coprime_iff_not_dvd.mpr
        (primBase_not_dvd_of_not_dvd (hrem_not_cone q₂ h2).1)).symm
    · exact primBase_coprime hdisj_sm_cone_x.symm
    · exact primBase_coprime hcop_smy_cx.symm
    · exact absurd rfl hne
    · exact primBase_coprime hcop_cx_cy
    · exact ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1).coprime_iff_not_dvd.mpr
        (primBase_not_dvd_of_not_dvd (hrem_not_cone q₂ h2).2)).symm
    · exact primBase_coprime hcop_smx_cy.symm
    · exact primBase_coprime hdisj_sm_cone_y.symm
    · exact primBase_coprime hcop_cx_cy.symm
    · exact absurd rfl hne
  · intro q hq p hp hpdvd
    rcases hmem_cases q hq with h1 | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have hqpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1
      rw [(Nat.prime_dvd_prime_iff_eq hp hqpr).mp hpdvd]
      exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h1).1
    · exact dvd_mul_of_dvd_left (dvd_trans hpdvd (dvd_trans (primBase_dvd _) (coneSmallPart_dvd hx))) y
    · exact dvd_mul_of_dvd_right (dvd_trans hpdvd (dvd_trans (primBase_dvd _) (coneSmallPart_dvd hy))) x
    · have hpm : p ∈ (coneCollapseBase S_small D N e0 x).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpdvd (primBase_dvd _), by have := coneCollapseBase_pos S_small D N e0 x; omega⟩
      exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (coneCollapseBase_primeFactors_sub hpm)).1) y
    · have hpm : p ∈ (coneCollapseBase S_small D N e0 y).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpdvd (primBase_dvd _), by have := coneCollapseBase_pos S_small D N e0 y; omega⟩
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (coneCollapseBase_primeFactors_sub hpm)).1) x
  · unfold coneBasis
    have hc1 := Finset.card_union_le
      (((coneRemPrimes S_small D N e0 (x * y) ∪ (if 2 ≤ coneSmallPart S_small x then {primBase (coneSmallPart S_small x)} else ∅)) ∪
        (if 2 ≤ coneSmallPart S_small y then {primBase (coneSmallPart S_small y)} else ∅)) ∪
        (if 2 ≤ coneCollapseBase S_small D N e0 x then {primBase (coneCollapseBase S_small D N e0 x)} else ∅))
      (if 2 ≤ coneCollapseBase S_small D N e0 y then {primBase (coneCollapseBase S_small D N e0 y)} else ∅)
    have hc2 := Finset.card_union_le
      ((coneRemPrimes S_small D N e0 (x * y) ∪ (if 2 ≤ coneSmallPart S_small x then {primBase (coneSmallPart S_small x)} else ∅)) ∪
        (if 2 ≤ coneSmallPart S_small y then {primBase (coneSmallPart S_small y)} else ∅))
      (if 2 ≤ coneCollapseBase S_small D N e0 x then {primBase (coneCollapseBase S_small D N e0 x)} else ∅)
    have hc3 := Finset.card_union_le
      (coneRemPrimes S_small D N e0 (x * y) ∪ (if 2 ≤ coneSmallPart S_small x then {primBase (coneSmallPart S_small x)} else ∅))
      (if 2 ≤ coneSmallPart S_small y then {primBase (coneSmallPart S_small y)} else ∅)
    have hc4 := Finset.card_union_le
      (coneRemPrimes S_small D N e0 (x * y))
      (if 2 ≤ coneSmallPart S_small x then {primBase (coneSmallPart S_small x)} else ∅)
    have ha1 : (if 2 ≤ coneSmallPart S_small x then ({primBase (coneSmallPart S_small x)} : Finset ℕ) else ∅).card ≤ 1 := by split_ifs <;> simp
    have ha2 : (if 2 ≤ coneSmallPart S_small y then ({primBase (coneSmallPart S_small y)} : Finset ℕ) else ∅).card ≤ 1 := by split_ifs <;> simp
    have ha3 : (if 2 ≤ coneCollapseBase S_small D N e0 x then ({primBase (coneCollapseBase S_small D N e0 x)} : Finset ℕ) else ∅).card ≤ 1 := by split_ifs <;> simp
    have ha4 : (if 2 ≤ coneCollapseBase S_small D N e0 y then ({primBase (coneCollapseBase S_small D N e0 y)} : Finset ℕ) else ∅).card ≤ 1 := by split_ifs <;> simp
    omega

lemma coneBasis_prod_eq_left {S_small : Finset ℕ} {D N e0 x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    ∏ q ∈ coneBasis S_small D N e0 x y, (q : ℤ) ^ (coneExp S_small D N e0 x q) = ((x ^ D : ℕ) : ℤ) := by
  set B_rem := coneRemPrimes S_small D N e0 x
  set B_sm : Finset ℕ := if 2 ≤ coneSmallPart S_small x then {primBase (coneSmallPart S_small x)} else ∅
  set B_cn : Finset ℕ := if 2 ≤ coneCollapseBase S_small D N e0 x then {primBase (coneCollapseBase S_small D N e0 x)} else ∅
  have hBrem_sub : B_rem ⊆ coneBasis S_small D N e0 x y := fun p hp => by
    unfold coneBasis
    apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
    rw [coneRemPrimes_mul_of_coprime hx hy hcop]
    exact Finset.mem_union_left _ hp
  have hBsm_sub : B_sm ⊆ coneBasis S_small D N e0 x y := fun q hq => by
    unfold coneBasis
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hq)))
  have hBcn_sub : B_cn ⊆ coneBasis S_small D N e0 x y := fun q hq => by
    unfold coneBasis
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hq)
  have hdisj_rem_sm : Disjoint B_rem B_sm := by
    rw [Finset.disjoint_left]; intro p hp hpsm
    dsimp only [B_sm] at hpsm; split_ifs at hpsm with hx2
    · rw [Finset.mem_singleton.mp hpsm] at hp
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hpm : primBase (coneSmallPart S_small x) ∈ (coneSmallPart S_small x).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpr, primBase_dvd _, by have := coneSmallPart_pos S_small x; omega⟩
      exact (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp (coneSmallPart_primeFactors_sub hpm)).2
    · simp at hpsm
  have hdisj_rem_cn : Disjoint B_rem B_cn := by
    rw [Finset.disjoint_left]; intro p hp hpcn
    dsimp only [B_cn] at hpcn; split_ifs at hpcn with hx2
    · rw [Finset.mem_singleton.mp hpcn] at hp
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hpc : primBase (coneCollapseBase S_small D N e0 x) ∈ conePrimes S_small D N e0 x :=
        coneCollapseBase_primeFactors_sub (Nat.mem_primeFactors.mpr ⟨hpr, primBase_dvd _, by have := coneCollapseBase_pos S_small D N e0 x; omega⟩)
      exact (Finset.mem_filter.mp hp).2.2 (Finset.mem_filter.mp hpc).2.2
    · simp at hpcn
  have hdisj_sm_cn : Disjoint B_sm B_cn := by
    rw [Finset.disjoint_left]; intro q hq1 hq2
    dsimp only [B_sm] at hq1; dsimp only [B_cn] at hq2
    split_ifs at hq1 with hx2
    · split_ifs at hq2 with hc2
      · have heq1 := Finset.mem_singleton.mp hq1
        have heq2 := Finset.mem_singleton.mp hq2
        have hcop_sc : (coneSmallPart S_small x).Coprime (coneCollapseBase S_small D N e0 x) := by
          refine coprime_of_primeFactors_disjoint (coneSmallPart_pos _ _) (coneCollapseBase_pos _ _ _ _ _) ?_
          rw [Finset.disjoint_left]; intro p hp1 hp2
          exact (Finset.mem_filter.mp (coneCollapseBase_primeFactors_sub hp2)).2.1
            (Finset.mem_filter.mp (coneSmallPart_primeFactors_sub hp1)).2
        have hc : (primBase (coneSmallPart S_small x)).Coprime (primBase (coneCollapseBase S_small D N e0 x)) :=
          primBase_coprime hcop_sc
        rw [← heq1, heq2] at hc
        have hle1 := Nat.le_of_dvd (by have := primBase_ge_two hc2; omega) (hc ▸ Nat.dvd_gcd dvd_rfl dvd_rfl)
        have hge2 := primBase_ge_two hc2
        omega
      · simp at hq2
    · simp at hq1
  have hsub : B_rem ∪ B_sm ∪ B_cn ⊆ coneBasis S_small D N e0 x y :=
    Finset.union_subset (Finset.union_subset hBrem_sub hBsm_sub) hBcn_sub
  have hprod_sub : ∏ q ∈ coneBasis S_small D N e0 x y, (q : ℤ) ^ (coneExp S_small D N e0 x q) =
      ∏ q ∈ B_rem ∪ B_sm ∪ B_cn, (q : ℤ) ^ (coneExp S_small D N e0 x q) := by
    symm
    refine Finset.prod_subset hsub fun q _ hq_not => ?_
    have h1 : q ∉ B_rem := fun h => hq_not (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have h2 : ¬ (2 ≤ coneSmallPart S_small x ∧ q = primBase (coneSmallPart S_small x)) := fun ⟨hx2, hqeq⟩ =>
      hq_not (Finset.mem_union_left _ (Finset.mem_union_right _ (by dsimp only [B_sm]; simp [hx2, hqeq])))
    have h3 : ¬ (2 ≤ coneCollapseBase S_small D N e0 x ∧ q = primBase (coneCollapseBase S_small D N e0 x)) := fun ⟨hc2, hqeq⟩ =>
      hq_not (Finset.mem_union_right _ (by dsimp only [B_cn]; simp [hc2, hqeq]))
    have h1' : q ∉ coneRemPrimes S_small D N e0 x := h1
    simp only [coneExp, h1', h2, h3, ↓reduceIte, pow_zero]
  rw [hprod_sub, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_rem_cn, hdisj_sm_cn⟩),
      Finset.prod_union hdisj_rem_sm]
  have hprod_rem : ∏ q ∈ B_rem, (q : ℤ) ^ (coneExp S_small D N e0 x q) =
      (((∏ p ∈ B_rem, p ^ x.factorization p) ^ D : ℕ) : ℤ) := by
    rw [← Finset.prod_pow]; push_cast
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp' : p ∈ coneRemPrimes S_small D N e0 x := hp
    simp only [coneExp, hp', ↓reduceIte]; rw [mul_comm, pow_mul]
  have hprod_sm : ∏ q ∈ B_sm, (q : ℤ) ^ (coneExp S_small D N e0 x q) =
      (((coneSmallPart S_small x) ^ D : ℕ) : ℤ) := by
    dsimp only [B_sm]; split_ifs with hx2
    · rw [Finset.prod_singleton]
      have hnot_rem : primBase (coneSmallPart S_small x) ∉ coneRemPrimes S_small D N e0 x := fun h =>
        Finset.disjoint_left.mp hdisj_rem_sm h (by dsimp only [B_sm]; simp [hx2])
      simp only [coneExp, hnot_rem, hx2, and_self, ↓reduceIte]
      rw [mul_comm, pow_mul, ← Nat.cast_pow, primBase_pow_primExp, Nat.cast_pow]
    · have h1 : coneSmallPart S_small x = 1 := by have := coneSmallPart_pos S_small x; omega
      simp [h1]
  have hprod_cn : ∏ q ∈ B_cn, (q : ℤ) ^ (coneExp S_small D N e0 x q) =
      (((∏ p ∈ conePrimes S_small D N e0 x, p ^ x.factorization p) ^ D : ℕ) : ℤ) := by
    dsimp only [B_cn]; split_ifs with hc2
    · rw [Finset.prod_singleton]
      have hnot_rem : primBase (coneCollapseBase S_small D N e0 x) ∉ coneRemPrimes S_small D N e0 x := fun h =>
        Finset.disjoint_left.mp hdisj_rem_cn h (by dsimp only [B_cn]; simp [hc2])
      have hnot_sm : ¬ (2 ≤ coneSmallPart S_small x ∧
          primBase (coneCollapseBase S_small D N e0 x) = primBase (coneSmallPart S_small x)) := fun ⟨hx2, heq⟩ =>
        Finset.disjoint_left.mp hdisj_sm_cn
          (show primBase (coneCollapseBase S_small D N e0 x) ∈ B_sm by dsimp only [B_sm]; simp [hx2, heq])
          (show primBase (coneCollapseBase S_small D N e0 x) ∈ B_cn by dsimp only [B_cn]; simp [hc2])
      simp only [coneExp, hnot_rem, hnot_sm, hc2, and_self, ↓reduceIte]
      rw [mul_comm, pow_mul, ← Nat.cast_pow, primBase_pow_primExp, ← Nat.cast_pow, coneCollapseBase_pow_e0]
    · have h1 : coneCollapseBase S_small D N e0 x = 1 := by have := coneCollapseBase_pos S_small D N e0 x; omega
      have h2 := coneCollapseBase_pow_e0 (S_small := S_small) (D := D) (N := N) (e0 := e0) (m := x)
      rw [h1, one_pow] at h2
      rw [← h2]; simp
  rw [hprod_rem, hprod_sm, hprod_cn, ← Nat.cast_mul, ← Nat.cast_mul, ← mul_pow, ← mul_pow]
  congr 1; congr 1
  -- Show `(∏ p ∈ B_rem, p^{v_p}) * coneSmallPart * (∏ p ∈ conePrimes, p^{v_p}) = x`!
  unfold coneSmallPart B_rem coneRemPrimes conePrimes
  have hd1 : Disjoint (x.primeFactors.filter (fun p => p ∉ S_small ∧ ¬ inRatCone D N e0 x p))
      (x.primeFactors.filter (fun p => p ∉ S_small ∧ inRatCone D N e0 x p)) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 => (Finset.mem_filter.mp hp1).2.2 (Finset.mem_filter.mp hp2).2.2
  have hu1 : (x.primeFactors.filter (fun p => p ∉ S_small ∧ ¬ inRatCone D N e0 x p)) ∪
      (x.primeFactors.filter (fun p => p ∉ S_small ∧ inRatCone D N e0 x p)) =
      x.primeFactors.filter (· ∉ S_small) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [mul_right_comm, ← Finset.prod_union hd1, hu1, mul_comm, Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization (by omega : x ≠ 0)).symm

lemma coneBasis_comm (S_small : Finset ℕ) (D N e0 x y : ℕ) :
    coneBasis S_small D N e0 x y = coneBasis S_small D N e0 y x := by
  unfold coneBasis
  rw [mul_comm x y]
  ext q; simp only [Finset.mem_union]; tauto

lemma coneBasis_prod_eq_right {S_small : Finset ℕ} {D N e0 x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    ∏ q ∈ coneBasis S_small D N e0 x y, (q : ℤ) ^ (coneExp S_small D N e0 y q) = ((y ^ D : ℕ) : ℤ) := by
  rw [coneBasis_comm]; exact coneBasis_prod_eq_left hy hx hcop.symm

/-- **정리 123.1 (`c_exp_baker_prefactor_cone_subpoly`)**:
`(D, N)`-유리원뿔 + 임의 `S_small` 통합 원시 기저의 Baker 전치인자 상계:
$$2^{450 n + 130} (\log(n + 2))^{4 n} \prod_{q \in \mathrm{coneBasis}} \log q \le \exp\!\left(6500 \frac{\log R_{\mathrm{rem}} \log_3 R_{\mathrm{rem}}}{\log_2 R_{\mathrm{rem}}}\right) \cdot (\log(M_{\mathrm{sm}} + 2))^2 \cdot (N \log(R + 2) + 2)^2!$$ -/
theorem c_exp_baker_prefactor_cone_subpoly {S_small : Finset ℕ} {D N e0 x y R_rem M_sm R : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ))
    (hrem_le : coneRemRad S_small D N e0 (x * y) ≤ R_rem)
    (hsm_le : coneSmallPart S_small (x * y) ≤ M_sm)
    (hrad_le : rad (x * y) ≤ R) :
    let n := (coneBasis S_small D N e0 x y).card
    (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
      (∏ q ∈ coneBasis S_small D N e0 x y, Real.log (q : ℝ)) ≤
      Real.exp (6500 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) *
        ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) ^ (2 : ℕ) := by
  intro n
  set L : ℝ := Real.log (R_rem : ℝ)
  set L2 : ℝ := log2R (R_rem : ℝ)
  set L3 : ℝ := log3R (R_rem : ℝ)
  set E_sub : ℝ := L * L3 / L2
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := log2R_gt_one_m123 (R_rem : ℝ)
  have hL3_gt1 : 1 < L3 := log3R_gt_one_m123 (R_rem : ℝ)
  have hL_div_L2_ge1 : 1 ≤ L / L2 := by
    rw [one_le_div (by linarith only [hL2_gt1])]
    have h1 : L2 ≤ L / 2 := by
      rw [hL2_eq]
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h
      linarith only [h, Real.log_two_lt_d9]
    linarith only [h1, hL3]
  have hLdiv_le_E : L / L2 ≤ E_sub := by
    have h1 := mul_le_mul_of_nonneg_left hL3_gt1.le (show 0 ≤ L / L2 by positivity)
    linarith only [h1, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  have hE_ge1 : 1 ≤ E_sub := le_trans hL_div_L2_ge1 hLdiv_le_E
  set S_rem := coneRemPrimes S_small D N e0 (x * y)
  have hSrem_pr : ∀ p ∈ S_rem, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hSrem_card : (S_rem.card : ℝ) ≤ 4 * L / L2 := by
    have hpf : (coneRemRad S_small D N e0 (x * y)).primeFactors = S_rem := by
      ext p; simp only [Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_m123 hp hdvd
        rwa [(Nat.prime_dvd_prime_iff_eq hp (hSrem_pr q hq)).mp hqp]
      · intro hp; exact ⟨hSrem_pr p hp, Finset.dvd_prod_of_mem id hp, by have := coneRemRad_pos S_small D N e0 (x * y); omega⟩
    have hrad_eq : rad (coneRemRad S_small D N e0 (x * y)) = coneRemRad S_small D N e0 (x * y) := by unfold rad; rw [hpf]; rfl
    have h1 := card_primeFactors_le_four_log_div_log2_m123 hL3 (by rw [hrad_eq]; exact hrem_le)
    rwa [hpf] at h1
  have hprops := coneBasis_properties (S_small := S_small) (D := D) (N := N) (e0 := e0) hx hy hcop
  have hn_le8 : (n : ℝ) ≤ 8 * (L / L2) := by
    have h1 : (n : ℝ) ≤ (S_rem.card : ℝ) + 4 := by exact_mod_cast hprops.2.2.2
    linarith only [h1, hSrem_card, hL_div_L2_ge1, show 4 * L / L2 = 4 * (L / L2) by ring]
  have hlogn_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  -- Bound 1+2: `2^(450 n + 130) * (log(n+2))^(4 n) ≤ exp(4500 * E_sub)`
  have h12_le : (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ Real.exp (4500 * E_sub) := by
    rw [← Real.log_le_iff_le_exp (mul_pos (by positivity) (pow_pos hlogn_pos _)),
        Real.log_mul (by positivity) (pow_pos hlogn_pos _).ne', Real.log_pow, Real.log_pow]
    push_cast
    have hlog2_le : Real.log 2 ≤ 0.70 := by linarith only [Real.log_two_lt_d9]
    have h1_lin : (450 * (n : ℝ) + 130) * Real.log 2 ≤ 2700 * (L / L2) := by
      have h1 := mul_le_mul_of_nonneg_left hlog2_le (by positivity : 0 ≤ 450 * (n : ℝ) + 130)
      linarith only [h1, hn_le8, hL_div_L2_ge1]
    have hn2_le : (n : ℝ) + 2 ≤ L ^ (3 : ℕ) := by
      have hn8L : (n : ℝ) ≤ 8 * L := le_trans hn_le8 (mul_le_mul_of_nonneg_left (div_le_self hL_pos.le hL2_gt1.le) (by norm_num))
      have hL2_ge9 : 9 ≤ L ^ (2 : ℕ) := by nlinarith only [hL3]
      nlinarith only [hn8L, hL3, hL2_ge9]
    have hlogn2_le : Real.log ((n : ℝ) + 2) ≤ 3 * L2 := by
      have h := Real.log_le_log (by positivity) hn2_le
      rw [Real.log_pow] at h; push_cast at h; rwa [← hL2_eq] at h
    have hloglogn : Real.log (Real.log ((n : ℝ) + 2)) ≤ 2 * L3 := by
      have h1 := Real.log_le_log hlogn_pos hlogn2_le
      rw [Real.log_mul (by norm_num) (by linarith only [hL2_gt1])] at h1
      have hlog3_le_L3 : Real.log 3 ≤ L3 := by dsimp only [L3]; unfold log3R; exact Real.log_le_log (by norm_num) (le_max_left 3 L2)
      have hlogL2_le_L3 : Real.log L2 ≤ L3 := by dsimp only [L3]; unfold log3R; exact Real.log_le_log (by linarith only [hL2_gt1]) (le_max_right 3 L2)
      linarith only [h1, hlog3_le_L3, hlogL2_le_L3]
    have h2_term : 4 * (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) ≤ 64 * E_sub := by
      by_cases hneg : Real.log (Real.log ((n : ℝ) + 2)) ≤ 0
      · have h1 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4 * (n : ℝ)) hneg
        linarith only [h1, hE_ge1]
      · push Not at hneg
        have h1 := mul_le_mul (show 4 * (n : ℝ) ≤ 32 * (L / L2) by linarith only [hn_le8]) hloglogn hneg.le (by positivity)
        linarith only [h1, show 32 * (L / L2) * (2 * L3) = 64 * E_sub by dsimp only [E_sub]; ring]
    linarith only [h1_lin, h2_term, hLdiv_le_E, hE_ge1]
  -- Bound 3: product of log q over the 5 pairwise-disjoint pieces of `coneBasis`!
  have hMsm_pos : 1 ≤ M_sm := le_trans (coneSmallPart_pos S_small (x * y)) hsm_le
  have hlogM_ge1 : 1 ≤ Real.log ((M_sm : ℝ) + 2) :=
    le_trans log_three_ge_one_m123 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  set L_cn : ℝ := (N : ℝ) * Real.log ((R : ℝ) + 2) + 2
  have hLcn_ge2 : 2 ≤ L_cn := by
    have hnn : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) :=
      mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m123 (Nat.cast_nonneg R))
    dsimp only [L_cn]; linarith only [hnn]
  have hprod_le : ∏ q ∈ coneBasis S_small D N e0 x y, Real.log (q : ℝ) ≤
      Real.exp (2000 * E_sub) * (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) * L_cn ^ (2 : ℕ) := by
    -- Split `coneBasis = S_rem ∪ S_rest` where `S_rest = S_x ∪ S_y ∪ C_x ∪ C_y` (disjoint from `S_rem` and pairwise disjoint!)
    set S_x : Finset ℕ := if 2 ≤ coneSmallPart S_small x then {primBase (coneSmallPart S_small x)} else ∅
    set S_y : Finset ℕ := if 2 ≤ coneSmallPart S_small y then {primBase (coneSmallPart S_small y)} else ∅
    set C_x : Finset ℕ := if 2 ≤ coneCollapseBase S_small D N e0 x then {primBase (coneCollapseBase S_small D N e0 x)} else ∅
    set C_y : Finset ℕ := if 2 ≤ coneCollapseBase S_small D N e0 y then {primBase (coneCollapseBase S_small D N e0 y)} else ∅
    -- Helper: if two sets in `coneBasis` have pairwise-coprime elements (all ≥ 2), they are disjoint!
    have hdisj_of_cop : ∀ A B : Finset ℕ, (∀ a ∈ A, 2 ≤ a) → (∀ a ∈ A, ∀ b ∈ B, a.Coprime b) → Disjoint A B :=
      fun A B hA2 hcopAB => Finset.disjoint_left.mpr fun a haA haB => by
        have hc := hcopAB a haA a haB
        have hle1 := Nat.le_of_dvd (by have := hA2 a haA; omega) (hc ▸ Nat.dvd_gcd dvd_rfl dvd_rfl)
        have := hA2 a haA; omega
    have hA_sub_basis : S_rem ⊆ coneBasis S_small D N e0 x y ∧ S_x ⊆ coneBasis S_small D N e0 x y ∧
        S_y ⊆ coneBasis S_small D N e0 x y ∧ C_x ⊆ coneBasis S_small D N e0 x y ∧ C_y ⊆ coneBasis S_small D N e0 x y := by
      unfold coneBasis
      exact ⟨fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))),
        fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))),
        fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
        fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h),
        fun _ h => Finset.mem_union_right _ h⟩
    -- Prove pairwise disjointness directly from prime supports (or `hdisj_of_cop`)!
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
        have hle : primBase (coneSmallPart S_small y) ≤ M_sm := by
          have h1 : coneSmallPart S_small y ≤ coneSmallPart S_small (x * y) := by
            rw [mul_comm]; exact coneSmallPart_le_of_coprime_left hy hx hcop.symm
          exact le_trans (primBase_le _) (le_trans h1 hsm_le)
        exact Real.log_le_log (by have := primBase_ge_two hy2; positivity) (by exact_mod_cast (by omega : primBase (coneSmallPart S_small y) ≤ M_sm + 2))
      · rw [Finset.prod_empty]; exact hlogM_ge1
    have hrad_x_le : rad x ≤ R := by
      have hdvd : rad x ∣ rad (x * y) := by
        unfold rad; exact Finset.prod_dvd_prod_of_subset _ _ id (by rw [hcop.primeFactors_mul]; exact Finset.subset_union_left)
      have hpos : 0 < rad (x * y) := by unfold rad; exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
      exact le_trans (Nat.le_of_dvd hpos hdvd) hrad_le
    have hrad_y_le : rad y ≤ R := by
      have hdvd : rad y ∣ rad (x * y) := by
        unfold rad; exact Finset.prod_dvd_prod_of_subset _ _ id (by rw [hcop.primeFactors_mul]; exact Finset.subset_union_right)
      have hpos : 0 < rad (x * y) := by unfold rad; exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
      exact le_trans (Nat.le_of_dvd hpos hdvd) hrad_le
    have hCx_le : ∏ q ∈ C_x, Real.log (q : ℝ) ≤ L_cn := by
      dsimp only [C_x]; split_ifs with hc2
      · rw [Finset.prod_singleton]
        have h1 := log_primBase_le (coneCollapseBase_pos S_small D N e0 x)
        have h2 := log_coneCollapseBase_le (S_small := S_small) (D := D) (N := N) (e0 := e0) hrad_x_le
        dsimp only [L_cn]; linarith only [h1, h2]
      · rw [Finset.prod_empty]; linarith only [hLcn_ge2]
    have hCy_le : ∏ q ∈ C_y, Real.log (q : ℝ) ≤ L_cn := by
      dsimp only [C_y]; split_ifs with hc2
      · rw [Finset.prod_singleton]
        have h1 := log_primBase_le (coneCollapseBase_pos S_small D N e0 y)
        have h2 := log_coneCollapseBase_le (S_small := S_small) (D := D) (N := N) (e0 := e0) hrad_y_le
        dsimp only [L_cn]; linarith only [h1, h2]
      · rw [Finset.prod_empty]; linarith only [hLcn_ge2]
    -- Show `∏ q ∈ coneBasis, log q = (∏_{S_rem}) * (∏_{S_x}) * (∏_{S_y}) * (∏_{C_x}) * (∏_{C_y})`!
    -- Wait: instead of proving 10 separate `Disjoint` lemmas, notice that for `q ∈ B \ A`,
    -- wait: all 5 sets ARE pairwise disjoint by checking primeFactors! Let's prove a 4-line uniform disjointness helper!
    have hprod_split : ∏ q ∈ coneBasis S_small D N e0 x y, Real.log (q : ℝ) =
        (∏ q ∈ S_rem, Real.log (q : ℝ)) * (∏ q ∈ S_x, Real.log (q : ℝ)) *
        (∏ q ∈ S_y, Real.log (q : ℝ)) * (∏ q ∈ C_x, Real.log (q : ℝ)) * (∏ q ∈ C_y, Real.log (q : ℝ)) := by
      -- Prove the 10 pairwise disjointness facts cleanly in 1 line each via prime factors!
      have hd_rem_sx : Disjoint S_rem S_x := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        dsimp only [S_x] at hp2; split_ifs at hp2 with hx2
        · rw [Finset.mem_singleton.mp hp2] at hp1
          have hpm : primBase (coneSmallPart S_small x) ∈ (coneSmallPart S_small x).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp1).1, primBase_dvd _, by have := coneSmallPart_pos S_small x; omega⟩
          exact (Finset.mem_filter.mp hp1).2.1 (Finset.mem_filter.mp (coneSmallPart_primeFactors_sub hpm)).2
        · simp at hp2
      have hd_rem_sy : Disjoint S_rem S_y := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        dsimp only [S_y] at hp2; split_ifs at hp2 with hy2
        · rw [Finset.mem_singleton.mp hp2] at hp1
          have hpm : primBase (coneSmallPart S_small y) ∈ (coneSmallPart S_small y).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp1).1, primBase_dvd _, by have := coneSmallPart_pos S_small y; omega⟩
          exact (Finset.mem_filter.mp hp1).2.1 (Finset.mem_filter.mp (coneSmallPart_primeFactors_sub hpm)).2
        · simp at hp2
      have hd_rem_cx : Disjoint S_rem C_x := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        dsimp only [C_x] at hp2; split_ifs at hp2 with hc2
        · rw [Finset.mem_singleton.mp hp2] at hp1
          have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp1).1
          have hpc := coneCollapseBase_primeFactors_sub (Nat.mem_primeFactors.mpr ⟨hpr, primBase_dvd _, by have := coneCollapseBase_pos S_small D N e0 x; omega⟩)
          dsimp only [S_rem] at hp1; rw [coneRemPrimes_mul_of_coprime hx hy hcop] at hp1
          rcases Finset.mem_union.mp hp1 with ha | hb
          · exact (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp hpc).2.2
          · exact Finset.disjoint_left.mp (primeFactors_disjoint_of_coprime hcop) (Finset.mem_filter.mp hpc).1 (Finset.mem_filter.mp hb).1
        · simp at hp2
      have hd_rem_cy : Disjoint S_rem C_y := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        dsimp only [C_y] at hp2; split_ifs at hp2 with hc2
        · rw [Finset.mem_singleton.mp hp2] at hp1
          have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp1).1
          have hpc := coneCollapseBase_primeFactors_sub (Nat.mem_primeFactors.mpr ⟨hpr, primBase_dvd _, by have := coneCollapseBase_pos S_small D N e0 y; omega⟩)
          dsimp only [S_rem] at hp1; rw [coneRemPrimes_mul_of_coprime hx hy hcop] at hp1
          rcases Finset.mem_union.mp hp1 with ha | hb
          · exact Finset.disjoint_left.mp (primeFactors_disjoint_of_coprime hcop) (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hpc).1
          · exact (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp hpc).2.2
        · simp at hp2
      have hd_sing : ∀ {u v : ℕ}, u.Coprime v →
          Disjoint (if 2 ≤ u then ({primBase u} : Finset ℕ) else ∅) (if 2 ≤ v then ({primBase v} : Finset ℕ) else ∅) :=
        fun {u v} hc => by
          rw [Finset.disjoint_left]; intro q h1 h2
          split_ifs at h1 with hu
          · split_ifs at h2 with hv
            · have he1 := Finset.mem_singleton.mp h1
              have he2 := Finset.mem_singleton.mp h2
              have hpc : (primBase u).Coprime (primBase v) := primBase_coprime hc
              rw [← he1, he2] at hpc
              have hle1 := Nat.le_of_dvd (by have := primBase_ge_two hv; omega) (hpc ▸ Nat.dvd_gcd dvd_rfl dvd_rfl)
              have := primBase_ge_two hv; omega
            · simp at h2
          · simp at h1
      have hcop_sx_sy : (coneSmallPart S_small x).Coprime (coneSmallPart S_small y) :=
        (hcop.coprime_dvd_left (coneSmallPart_dvd hx)).coprime_dvd_right (coneSmallPart_dvd hy)
      have hcop_sx_cx : (coneSmallPart S_small x).Coprime (coneCollapseBase S_small D N e0 x) :=
        coprime_of_primeFactors_disjoint (coneSmallPart_pos _ _) (coneCollapseBase_pos _ _ _ _ _)
          (Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_filter.mp (coneCollapseBase_primeFactors_sub h2)).2.1 (Finset.mem_filter.mp (coneSmallPart_primeFactors_sub h1)).2)
      have hcop_sy_cy : (coneSmallPart S_small y).Coprime (coneCollapseBase S_small D N e0 y) :=
        coprime_of_primeFactors_disjoint (coneSmallPart_pos _ _) (coneCollapseBase_pos _ _ _ _ _)
          (Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_filter.mp (coneCollapseBase_primeFactors_sub h2)).2.1 (Finset.mem_filter.mp (coneSmallPart_primeFactors_sub h1)).2)
      have hcop_sx_cy : (coneSmallPart S_small x).Coprime (coneCollapseBase S_small D N e0 y) :=
        (coneCollapseBase_not_dvd_of_coprime hy hx hcop.symm).symm.coprime_dvd_left (coneSmallPart_dvd hx)
      have hcop_sy_cx : (coneSmallPart S_small y).Coprime (coneCollapseBase S_small D N e0 x) :=
        (coneCollapseBase_not_dvd_of_coprime hx hy hcop).symm.coprime_dvd_left (coneSmallPart_dvd hy)
      have hcop_cx_cy : (coneCollapseBase S_small D N e0 x).Coprime (coneCollapseBase S_small D N e0 y) :=
        coprime_of_primeFactors_disjoint (coneCollapseBase_pos _ _ _ _ _) (coneCollapseBase_pos _ _ _ _ _)
          (Finset.disjoint_left.mpr fun p h1 h2 => Finset.disjoint_left.mp (primeFactors_disjoint_of_coprime hcop)
            (Finset.mem_filter.mp (coneCollapseBase_primeFactors_sub h1)).1
            (Finset.mem_filter.mp (coneCollapseBase_primeFactors_sub h2)).1)
      have hd_sx_sy : Disjoint S_x S_y := hd_sing hcop_sx_sy
      have hd_sx_cx : Disjoint S_x C_x := hd_sing hcop_sx_cx
      have hd_sx_cy : Disjoint S_x C_y := hd_sing hcop_sx_cy
      have hd_sy_cx : Disjoint S_y C_x := hd_sing hcop_sy_cx
      have hd_sy_cy : Disjoint S_y C_y := hd_sing hcop_sy_cy
      have hd_cx_cy : Disjoint C_x C_y := hd_sing hcop_cx_cy
      unfold coneBasis
      rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_rem_cy, hd_sx_cy⟩, hd_sy_cy⟩, hd_cx_cy⟩),
          Finset.prod_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_rem_cx, hd_sx_cx⟩, hd_sy_cx⟩),
          Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hd_rem_sy, hd_sx_sy⟩),
          Finset.prod_union hd_rem_sx]
    have hrem_bd : ∏ p ∈ S_rem, Real.log (p : ℝ) ≤ Real.exp (2000 * E_sub) :=
      prod_log_primes_subpoly_m123 hL3 hSrem_pr hrem_le
    have hnn_piece : ∀ A : Finset ℕ, A ⊆ coneBasis S_small D N e0 x y → 0 ≤ ∏ q ∈ A, Real.log (q : ℝ) := fun A hA =>
      Finset.prod_nonneg fun q hq => Real.log_nonneg (by have := (hprops.1 q (hA hq)).1; exact_mod_cast (by omega : 1 ≤ q))
    rw [hprod_split]
    have h1 := mul_le_mul hrem_bd hSx_le (hnn_piece S_x hA_sub_basis.2.1) (Real.exp_pos _).le
    have h2 := mul_le_mul h1 hSy_le (hnn_piece S_y hA_sub_basis.2.2.1) (by positivity)
    have h3 := mul_le_mul h2 hCx_le (hnn_piece C_x hA_sub_basis.2.2.2.1) (by positivity)
    have h4 := mul_le_mul h3 hCy_le (hnn_piece C_y hA_sub_basis.2.2.2.2) (by positivity)
    linarith only [h4, show Real.exp (2000 * E_sub) * Real.log ((M_sm : ℝ) + 2) * Real.log ((M_sm : ℝ) + 2) * L_cn * L_cn =
      Real.exp (2000 * E_sub) * (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) * L_cn ^ (2 : ℕ) by ring]
  have hprod_nn : 0 ≤ ∏ q ∈ coneBasis S_small D N e0 x y, Real.log (q : ℝ) :=
    Finset.prod_nonneg fun q hq => Real.log_nonneg (by have := (hprops.1 q hq).1; exact_mod_cast (by omega : 1 ≤ q))
  have htot := mul_le_mul h12_le hprod_le hprod_nn (Real.exp_pos _).le
  have hexp_eq : Real.exp (4500 * E_sub) * (Real.exp (2000 * E_sub) * (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) * L_cn ^ (2 : ℕ)) =
      Real.exp (6500 * E_sub) * (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) * L_cn ^ (2 : ℕ) := by
    rw [show Real.exp (4500 * E_sub) * (Real.exp (2000 * E_sub) * (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) * L_cn ^ (2 : ℕ)) =
      (Real.exp (4500 * E_sub) * Real.exp (2000 * E_sub)) * (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) * L_cn ^ (2 : ℕ) by ring,
      ← Real.exp_add]; congr 4; ring
  linarith only [htot, hexp_eq]

/-- **정리 123.2 (`c_exp_arch_gap_cone_subpoly`)**:
`(D, N)`-유리원뿔 + 임의 `S_small` 통합 아르키메데스 간격 상계 (`u + v = c`, `u.Coprime v`)!
(분모 `D`는 오직 `log (D + 2)` 안으로만 진입!) -/
theorem c_exp_arch_gap_cone_subpoly {S_small : Finset ℕ} {D N e0 u v c R_rem M_sm R : ℕ}
    (hD : 1 ≤ D) (hu : 1 ≤ u) (hv : 1 ≤ v) (hcop : u.Coprime v) (hrel : u + v = c)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ))
    (hrem_le : coneRemRad S_small D N e0 (u * c) ≤ R_rem)
    (hsm_le : coneSmallPart S_small (u * c) ≤ M_sm)
    (hrad_le : rad (u * c) ≤ R) :
    Real.log (c : ℝ) - Real.log (v : ℝ) ≤
      Real.exp (6600 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) *
        ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) ^ (2 : ℕ) *
        (Real.log (R_rem : ℝ) + Real.log ((D : ℝ) + 2) + Real.log (Real.log ((M_sm : ℝ) + 2) + 2) +
          Real.log ((N : ℝ) * Real.log ((R : ℝ) + 2) + 4) + Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by
  have hc2 : 2 ≤ c := by omega
  have hcop_uc : u.Coprime c := by rw [← hrel]; exact Nat.coprime_self_add_right.mpr hcop
  set L : ℝ := Real.log (R_rem : ℝ)
  set L2 : ℝ := log2R (R_rem : ℝ)
  set L3 : ℝ := log3R (R_rem : ℝ)
  set E_sub : ℝ := L * L3 / L2
  set L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
  set L_cn : ℝ := (N : ℝ) * Real.log ((R : ℝ) + 2) + 2
  set H_max : ℝ := max 2 (Real.log (c : ℝ))
  set U_w : ℝ := L + Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (L_cn + 2) + Real.log (H_max + 2)
  have hMsm_pos : 1 ≤ M_sm := le_trans (coneSmallPart_pos S_small (u * c)) hsm_le
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m123 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hLcn_ge2 : 2 ≤ L_cn := by
    have hnn : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) :=
      mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m123 (Nat.cast_nonneg R))
    dsimp only [L_cn]; linarith only [hnn]
  have hLcn_add2 : L_cn + 2 = (N : ℝ) * Real.log ((R : ℝ) + 2) + 4 := by dsimp only [L_cn]; ring
  rw [← hLcn_add2]
  have hUw_ge3 : 3 ≤ U_w := by
    have h0 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m123 (Nat.cast_nonneg D)
    have h1 : 0 ≤ Real.log (L_sm + 2) := log_add_two_nonneg_m123 (by linarith only [hLsm_ge1])
    have h2 : 0 ≤ Real.log (L_cn + 2) := log_add_two_nonneg_m123 (by linarith only [hLcn_ge2])
    have h3 : 0 ≤ Real.log (H_max + 2) := log_add_two_nonneg_m123 (by dsimp only [H_max]; linarith [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
    dsimp only [U_w]; linarith only [hL3, h0, h1, h2, h3]
  have hE_ge1 : 1 ≤ E_sub := by
    have hL2_gt1 := log2R_gt_one_m123 (R_rem : ℝ)
    have hL3_gt1 := log3R_gt_one_m123 (R_rem : ℝ)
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
      linarith only [h1, log_two_le_one_m123]
    have hrhs_ge1 : 1 ≤ Real.exp (6600 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) * U_w ^ (3 : ℕ) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (one_le_pow₀ hLsm_ge1))
          (one_le_pow₀ (by linarith only [hLcn_ge2])))
        (one_le_pow₀ (by linarith only [hUw_ge3]))
    linarith only [hdiff_le, hrhs_ge1]
  push Not at hvu
  set B_set := coneBasis S_small D N e0 u c
  have hprops := coneBasis_properties (S_small := S_small) (D := D) (N := N) (e0 := e0) hu (by omega : 1 ≤ c) hcop_uc
  have hB_ne : B_set.Nonempty := by
    by_contra he
    have hempty : B_set = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    have hprod_c := coneBasis_prod_eq_right (S_small := S_small) (D := D) (N := N) (e0 := e0) hu (by omega : 1 ≤ c) hcop_uc
    change ∏ q ∈ B_set, _ = _ at hprod_c
    rw [hempty, Finset.prod_empty] at hprod_c
    have hcD1 : c ^ D = 1 := by exact_mod_cast hprod_c.symm
    have : 2 ≤ c ^ D := le_trans hc2 (Nat.le_self_pow (by omega) c)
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
  let eu : Fin n → ℕ := fun i => coneExp S_small D N e0 u (qf i)
  let ec : Fin n → ℕ := fun i => coneExp S_small D N e0 c (qf i)
  let bf : Fin n → ℤ := fun i => (ec i : ℤ) - (eu i : ℤ)
  have heu_prod : ∏ i : Fin n, (qf i : ℤ) ^ (eu i) = ((u ^ D : ℕ) : ℤ) := by
    have h1 := coneBasis_prod_eq_left (S_small := S_small) (D := D) (N := N) (e0 := e0) hu (by omega : 1 ≤ c) hcop_uc
    rw [← h1, ← Finset.prod_coe_sort B_set]; exact Fintype.prod_equiv eB _ _ (fun _ => rfl)
  have hec_prod : ∏ i : Fin n, (qf i : ℤ) ^ (ec i) = ((c ^ D : ℕ) : ℤ) := by
    have h1 := coneBasis_prod_eq_right (S_small := S_small) (D := D) (N := N) (e0 := e0) hu (by omega : 1 ≤ c) hcop_uc
    rw [← h1, ← Finset.prod_coe_sort B_set]; exact Fintype.prod_equiv eB _ _ (fun _ => rfl)
  have hbf_ne : bf ≠ 0 := by
    intro h0
    have heq : ec = eu := by funext i; have hi := congrFun h0 i; simp only [bf, Pi.zero_apply] at hi; omega
    have h1 : ((c ^ D : ℕ) : ℤ) = ((u ^ D : ℕ) : ℤ) := by rw [← hec_prod, ← heu_prod, heq]
    have h2 : c ^ D = u ^ D := by exact_mod_cast h1
    have hlt : u ^ D < c ^ D := Nat.pow_lt_pow_left (by omega : u < c) (by omega)
    omega
  have hlin_eq : ∑ i : Fin n, (bf i : ℝ) * Real.log (qf i : ℝ) = (D : ℝ) * (Real.log (c : ℝ) - Real.log (u : ℝ)) := by
    have hprod_log : ∀ (e : Fin n → ℕ) (m : ℕ), 1 ≤ m →
        ∏ i : Fin n, (qf i : ℤ) ^ (e i) = ((m ^ D : ℕ) : ℤ) →
        ∑ i : Fin n, (e i : ℝ) * Real.log (qf i : ℝ) = (D : ℝ) * Real.log (m : ℝ) := fun e m _ hpr => by
      have hr : (∏ i : Fin n, (qf i : ℝ) ^ (e i)) = (m : ℝ) ^ D := by exact_mod_cast hpr
      rw [← Real.log_pow, ← hr, Real.log_prod (fun i _ => pow_ne_zero _ (by have := (hqf_prim i).1; exact_mod_cast (by omega : qf i ≠ 0)))]
      exact Finset.sum_congr rfl fun i _ => (Real.log_pow _ _).symm
    rw [mul_sub, ← hprod_log ec c (by omega) hec_prod, ← hprod_log eu u hu heu_prod, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [bf]; push_cast; ring
  have harch := c_exp_archimedean_n_log_baker_primitive hn1 hqf_prim hqf_cop hbf_ne
  dsimp only at harch; rw [hlin_eq] at harch
  have hdiff_pos : 0 < (D : ℝ) * (Real.log (c : ℝ) - Real.log (u : ℝ)) := by
    have h1 : 0 < Real.log (c : ℝ) - Real.log (u : ℝ) := by
      linarith only [Real.log_lt_log (by positivity) (by exact_mod_cast (by omega : u < c) : (u : ℝ) < (c : ℝ))]
    exact mul_pos (by exact_mod_cast (by omega : 0 < D)) h1
  have hdiff_le : (D : ℝ) * (Real.log (c : ℝ) - Real.log (u : ℝ)) ≤ (D : ℝ) * ((v : ℝ) / (u : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg D)
    have hdiv : (c : ℝ) / (u : ℝ) = 1 + (v : ℝ) / (u : ℝ) := by
      have hcast : (c : ℝ) = (u : ℝ) + (v : ℝ) := by exact_mod_cast hrel.symm
      field_simp [(by positivity : (u : ℝ) ≠ 0)]; linarith only [hcast]
    rw [← Real.log_div (by positivity) (by positivity), hdiv]
    linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (v : ℝ) / (u : ℝ))]
  rw [abs_of_pos hdiff_pos] at harch
  have hlog_comb := Real.log_le_log (Real.exp_pos _) (le_trans harch hdiff_le)
  rw [Real.log_exp, Real.log_mul (by exact_mod_cast (by omega : D ≠ 0)) (by positivity),
      Real.log_div (by positivity) (by positivity)] at hlog_comb
  have hcu_le1 : Real.log (c : ℝ) - Real.log (u : ℝ) ≤ 1 := by
    have hc_le2u : c ≤ 2 * u := by omega
    have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hc_le2u : (c : ℝ) ≤ ((2 * u : ℕ) : ℝ))
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)] at h1
    linarith only [h1, log_two_le_one_m123]
  set Ω : ℝ := ∏ i : Fin n, Real.log (qf i : ℝ)
  set B_exp : ℕ := max 1 (Finset.univ.sup fun i : Fin n => (bf i).natAbs)
  have hΩ_eq : Ω = ∏ q ∈ B_set, Real.log (q : ℝ) := by
    rw [← Finset.prod_coe_sort B_set]; exact Fintype.prod_equiv eB _ _ (fun _ => rfl)
  have hpref := c_exp_baker_prefactor_cone_subpoly (S_small := S_small) (D := D) (N := N) (e0 := e0)
    hu (by omega : 1 ≤ c) hcop_uc hL3 hrem_le hsm_le hrad_le
  dsimp only at hpref
  have hΩ_le : Ω ≤ Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) := by
    have h1 : 1 ≤ (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (le_trans log_three_ge_one_m123 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n + 2)))))
    have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ =>
      Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
    have h2 := mul_le_mul_of_nonneg_right h1 hΩ_nn
    rw [hΩ_eq] at h2 ⊢; linarith only [h2, hpref]
  have hB_le : (B_exp : ℝ) ≤ 2 * (D : ℝ) * H_max := by
    have hterm_le : ∀ (e : Fin n → ℕ) (m : ℕ), 1 ≤ m → m ≤ c →
        ∏ i : Fin n, (qf i : ℤ) ^ (e i) = ((m ^ D : ℕ) : ℤ) → ∀ i, (e i : ℝ) ≤ 2 * (D : ℝ) * H_max :=
      fun e m hm hmc hpr i => by
        have hlogq : (1 : ℝ) / 2 ≤ Real.log (qf i : ℝ) :=
          le_trans log_two_ge_half_m123 (Real.log_le_log (by norm_num) (by exact_mod_cast (hqf_prim i).1))
        have hr : (∏ j : Fin n, (qf j : ℝ) ^ (e j)) = (m : ℝ) ^ D := by exact_mod_cast hpr
        have hsum : ∑ j : Fin n, (e j : ℝ) * Real.log (qf j : ℝ) = (D : ℝ) * Real.log (m : ℝ) := by
          rw [← Real.log_pow, ← hr, Real.log_prod (fun j _ => pow_ne_zero _ (by have := (hqf_prim j).1; exact_mod_cast (by omega : qf j ≠ 0)))]
          exact Finset.sum_congr rfl fun j _ => (Real.log_pow _ _).symm
        have hsingle : (e i : ℝ) * Real.log (qf i : ℝ) ≤ (D : ℝ) * Real.log (m : ℝ) := by
          rw [← hsum]
          exact Finset.single_le_sum (f := fun j => (e j : ℝ) * Real.log (qf j : ℝ))
            (fun j _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by have := (hqf_prim j).1; exact_mod_cast (by omega : 1 ≤ qf j))))
            (Finset.mem_univ i)
        have hlog_le : Real.log (m : ℝ) ≤ H_max :=
          le_trans (Real.log_le_log (by positivity) (by exact_mod_cast hmc)) (le_max_right 2 _)
        have hD_le := mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg D)
        nlinarith only [hlogq, hsingle, hD_le]
    have hsub : ∀ i : Fin n, ((bf i).natAbs : ℝ) ≤ 2 * (D : ℝ) * H_max := fun i => by
      have h1 := hterm_le ec c (by omega) le_rfl hec_prod i
      have h2 := hterm_le eu u hu (by omega) heu_prod i
      have hnat : (bf i).natAbs ≤ max (ec i) (eu i) := by dsimp only [bf]; omega
      exact le_trans (by exact_mod_cast hnat) (max_le h1 h2)
    have hsup : ((Finset.univ.sup fun i : Fin n => (bf i).natAbs : ℕ) : ℝ) ≤ 2 * (D : ℝ) * H_max := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup _ hne (fun i : Fin n => (bf i).natAbs)
      rw [hi₀]; exact hsub i₀
    dsimp only [B_exp]; push_cast
    have hDH : 1 ≤ 2 * (D : ℝ) * H_max := by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hH2 : (2 : ℝ) ≤ H_max := le_max_left 2 _
      nlinarith only [hD1, hH2]
    exact max_le hDH hsup
  have hn_le_8L : (n : ℝ) ≤ 8 * L := by
    have hpf : (coneRemRad S_small D N e0 (u * c)).primeFactors = coneRemPrimes S_small D N e0 (u * c) := by
      ext p; simp only [Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_m123 hp hdvd
        rwa [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mp hqp]
      · intro hp; exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
          Finset.dvd_prod_of_mem id hp, by have := coneRemRad_pos S_small D N e0 (u * c); omega⟩
    have hrad_eq : rad (coneRemRad S_small D N e0 (u * c)) = coneRemRad S_small D N e0 (u * c) := by unfold rad; rw [hpf]; rfl
    have hcard := card_primeFactors_le_four_log_div_log2_m123 hL3 (by rw [hrad_eq]; exact hrem_le)
    rw [hpf] at hcard
    have h1 : (n : ℝ) ≤ ((coneRemPrimes S_small D N e0 (u * c)).card : ℝ) + 4 := by exact_mod_cast hprops.2.2.2
    have h2 : 4 * L / L2 ≤ 4 * L := div_le_self (by positivity) (log2R_gt_one_m123 (R_rem : ℝ)).le
    linarith only [h1, hcard, h2, hL3]
  have hW_le : Real.log (Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 ≤ 15000 * U_w := by
    have harg : Ω * (B_exp : ℝ) + 2 ≤
        Real.exp (6500 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (2 : ℕ) * ((D : ℝ) + 2) * (2 * (H_max + 2)) := by
      have h1 : Ω * (B_exp : ℝ) ≤ (Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ)) * (2 * (D : ℝ) * H_max) :=
        mul_le_mul hΩ_le hB_le (Nat.cast_nonneg _) (by positivity)
      have hLsm2 : L_sm ^ (2 : ℕ) ≤ (L_sm + 2) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hLsm_ge1]) (by linarith only [hLsm_ge1]) 2
      have hLcn2 : L_cn ^ (2 : ℕ) ≤ (L_cn + 2) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hLcn_ge2]) (by linarith only [hLcn_ge2]) 2
      have hD2 : (D : ℝ) ≤ (D : ℝ) + 2 := by linarith
      have hH_nn : 0 ≤ H_max := by dsimp only [H_max]; linarith [le_max_left (2 : ℝ) (Real.log (c : ℝ))]
      have hstep1 : Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) ≤
          Real.exp (6500 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (2 : ℕ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hLsm2 (Real.exp_pos _).le) hLcn2 (sq_nonneg _) (by positivity)
      have hstep2 : (Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ)) * (2 * (D : ℝ) * H_max) ≤
          (Real.exp (6500 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (2 : ℕ)) * (((D : ℝ) + 2) * (2 * H_max)) := by
        have hDH : 2 * (D : ℝ) * H_max ≤ ((D : ℝ) + 2) * (2 * H_max) := by nlinarith only [hD2, hH_nn]
        exact mul_le_mul hstep1 hDH (by positivity) (by positivity)
      have hge1 : 1 ≤ Real.exp (6500 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (2 : ℕ) * ((D : ℝ) + 2) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
            (one_le_pow₀ (by linarith only [hLsm_ge1]))) (one_le_pow₀ (by linarith only [hLcn_ge2])))
          (by linarith [Nat.cast_nonneg (α := ℝ) D])
      linarith only [h1, hstep2, hge1,
        show Real.exp (6500 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (2 : ℕ) * ((D : ℝ) + 2) * (2 * (H_max + 2)) =
          (Real.exp (6500 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (2 : ℕ)) * (((D : ℝ) + 2) * (2 * H_max)) +
          Real.exp (6500 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (2 : ℕ) * ((D : ℝ) + 2) * 4 by ring]
    have hlog := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_exp, Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hlog
    push_cast at hlog
    have hE2L := E_sub_le_two_L_m123 hL3
    have h0 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m123 (Nat.cast_nonneg D)
    have h1 : 0 ≤ Real.log (L_sm + 2) := log_add_two_nonneg_m123 (by linarith only [hLsm_ge1])
    have h2 : 0 ≤ Real.log (L_cn + 2) := log_add_two_nonneg_m123 (by linarith only [hLcn_ge2])
    have h3 : 0 ≤ Real.log (H_max + 2) := log_add_two_nonneg_m123 (by dsimp only [H_max]; linarith [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
    dsimp only [U_w]
    linarith only [hlog, hE2L, hn_le_8L, log_two_le_one_m123, hL3, h0, h1, h2, h3]
  have hW_nn : 0 ≤ Real.log (Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 := by
    have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ => Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
    have := log_add_two_nonneg_m123 (mul_nonneg hΩ_nn (Nat.cast_nonneg B_exp)); linarith [Nat.cast_nonneg (α := ℝ) n]
  have hW3 : (Real.log (Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) ≤ 15000 ^ (3 : ℕ) * U_w ^ (3 : ℕ) := by
    have h := pow_le_pow_left₀ hW_nn hW_le 3; rwa [mul_pow] at h
  have h15000_exp : (15000 : ℝ) ^ (3 : ℕ) + 2 ≤ Real.exp (100 * E_sub) := by
    have h1 : (100 : ℝ) ≤ 100 * E_sub := by linarith only [hE_ge1]
    have h2 : (2 : ℝ) ^ (100 : ℕ) ≤ Real.exp 100 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ (100 : ℕ) ≤ (Real.exp 1) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 100
        _ = Real.exp 100 := by rw [← Real.exp_natCast_mul]; norm_num
    exact le_trans (le_trans (by norm_num : (15000 : ℝ) ^ (3 : ℕ) + 2 ≤ (2 : ℝ) ^ (100 : ℕ)) h2) (Real.exp_le_exp.mpr h1)
  have huv_bd : Real.log (u : ℝ) - Real.log (v : ℝ) ≤
      Real.log (D : ℝ) + Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) * (15000 ^ (3 : ℕ) * U_w ^ (3 : ℕ)) := by
    rw [← hΩ_eq] at hpref
    have h1 := mul_le_mul hpref hW3 (pow_nonneg hW_nn 3) (by positivity)
    linarith only [hlog_comb, h1]
  have hlogD_le_U : Real.log (D : ℝ) ≤ Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) * U_w ^ (3 : ℕ) := by
    have hlogD_le : Real.log (D : ℝ) ≤ U_w := by
      have h1 : Real.log (D : ℝ) ≤ Real.log ((D : ℝ) + 2) := Real.log_le_log (by exact_mod_cast (by omega : 0 < D)) (by linarith)
      have h2 : 0 ≤ Real.log (L_sm + 2) := log_add_two_nonneg_m123 (by linarith only [hLsm_ge1])
      have h3 : 0 ≤ Real.log (L_cn + 2) := log_add_two_nonneg_m123 (by linarith only [hLcn_ge2])
      have h4 : 0 ≤ Real.log (H_max + 2) := log_add_two_nonneg_m123 (by dsimp only [H_max]; linarith [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
      dsimp only [U_w]; linarith only [h1, hL3, h2, h3, h4]
    have hU_le_U3 : U_w ≤ U_w ^ (3 : ℕ) := le_self_pow₀ (by linarith only [hUw_ge3]) (by omega)
    have hpre1 : 1 ≤ Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (one_le_pow₀ hLsm_ge1))
        (one_le_pow₀ (by linarith only [hLcn_ge2]))
    exact le_trans (le_trans hlogD_le hU_le_U3) (le_mul_of_one_le_left (by positivity) hpre1)
  have h1_le : 1 ≤ Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) * U_w ^ (3 : ℕ) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (one_le_pow₀ hLsm_ge1))
        (one_le_pow₀ (by linarith only [hLcn_ge2])))
      (one_le_pow₀ (by linarith only [hUw_ge3]))
  have htot : Real.log (c : ℝ) - Real.log (v : ℝ) ≤
      ((15000 : ℝ) ^ (3 : ℕ) + 2) * (Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) * U_w ^ (3 : ℕ)) := by
    linarith only [hcu_le1, huv_bd, hlogD_le_U, h1_le,
      show ((15000 : ℝ) ^ (3 : ℕ) + 2) * (Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) * U_w ^ (3 : ℕ)) =
        Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) * (15000 ^ (3 : ℕ) * U_w ^ (3 : ℕ)) +
        2 * (Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) * U_w ^ (3 : ℕ)) by ring]
  have hfin := mul_le_mul_of_nonneg_right h15000_exp (by positivity : 0 ≤ Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) * U_w ^ (3 : ℕ))
  have hexp_add : Real.exp (100 * E_sub) * (Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) * U_w ^ (3 : ℕ)) =
      Real.exp (6600 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) * U_w ^ (3 : ℕ) := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← Real.exp_add]; congr 4; ring
  linarith only [htot, hfin, hexp_add]

/-- **정리 123.3 (`c_exp_padic_per_prime_cone_subpoly`)**:
`(D, N)`-유리원뿔 + 임의 `S_small` 통합 무제한 소수별 $p$-진 부치 상계 (`p ∣ z`, `x + y = z ∨ x + z = y`)!
**모든 `D ≥ 1` (홀수·짝수 모두!)**에 대해 성립! -/
theorem c_exp_padic_per_prime_cone_subpoly {S_small : Finset ℕ} {D N e0 x y z R_rem M_sm R M_val p : ℕ}
    (hD : 1 ≤ D) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hrel : x + y = z ∨ x + z = y)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ))
    (hrem_le : coneRemRad S_small D N e0 (x * y) ≤ R_rem)
    (hsm_le : coneSmallPart S_small (x * y) ≤ M_sm)
    (hrad_le : rad (x * y) ≤ R)
    (hx_le : x ≤ M_val) (hy_le : y ≤ M_val)
    (hp : p.Prime) (hpz : p ∣ z) :
    (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
      (p : ℝ) * Real.exp (6600 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) *
        ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) ^ (2 : ℕ) *
        (Real.log ((p : ℝ) + 2) + Real.log (R_rem : ℝ) + Real.log ((D : ℝ) + 2) +
          Real.log (Real.log ((M_sm : ℝ) + 2) + 2) + Real.log ((N : ℝ) * Real.log ((R : ℝ) + 2) + 4) +
          Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ (3 : ℕ) := by
  set L : ℝ := Real.log (R_rem : ℝ)
  set L2 : ℝ := log2R (R_rem : ℝ)
  set L3 : ℝ := log3R (R_rem : ℝ)
  set E_sub : ℝ := L * L3 / L2
  set L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
  set L_cn : ℝ := (N : ℝ) * Real.log ((R : ℝ) + 2) + 2
  set H_max : ℝ := max 2 (Real.log (M_val : ℝ))
  set U_w : ℝ := Real.log ((p : ℝ) + 2) + L + Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) +
    Real.log (L_cn + 2) + Real.log (H_max + 2)
  have hMsm_pos : 1 ≤ M_sm := le_trans (coneSmallPart_pos S_small (x * y)) hsm_le
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m123 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hLcn_ge2 : 2 ≤ L_cn := by
    have hnn : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) :=
      mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m123 (Nat.cast_nonneg R))
    dsimp only [L_cn]; linarith only [hnn]
  have hLcn_add2 : L_cn + 2 = (N : ℝ) * Real.log ((R : ℝ) + 2) + 4 := by dsimp only [L_cn]; ring
  rw [← hLcn_add2]
  have hUw_ge3 : 3 ≤ U_w := by
    have h0 : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m123 (Nat.cast_nonneg p)
    have h1 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m123 (Nat.cast_nonneg D)
    have h2 : 0 ≤ Real.log (L_sm + 2) := log_add_two_nonneg_m123 (by linarith only [hLsm_ge1])
    have h3 : 0 ≤ Real.log (L_cn + 2) := log_add_two_nonneg_m123 (by linarith only [hLcn_ge2])
    have h4 : 0 ≤ Real.log (H_max + 2) := log_add_two_nonneg_m123 (by dsimp only [H_max]; linarith [le_max_left (2 : ℝ) (Real.log (M_val : ℝ))])
    dsimp only [U_w]; linarith only [hL3, h0, h1, h2, h3, h4]
  have hE_ge1 : 1 ≤ E_sub := by
    have hL2_gt1 := log2R_gt_one_m123 (R_rem : ℝ)
    have hL3_gt1 := log3R_gt_one_m123 (R_rem : ℝ)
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
  -- Trivial if `x = y` (by coprimality `x = y = 1`, `z ≤ 2`!)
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
      rw [Nat.cast_pow, Real.log_pow] at h1; linarith only [h1, log_two_le_one_m123]
    have hrhs_ge1 : 1 ≤ (p : ℝ) * Real.exp (6600 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) * U_w ^ (3 : ℕ) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hp.one_le) (Real.one_le_exp (by positivity)))
            (one_le_pow₀ hLsm_ge1))
          (one_le_pow₀ (by linarith only [hLcn_ge2])))
        (one_le_pow₀ (by linarith only [hUw_ge3]))
    linarith only [hv_le, hrhs_ge1]
  -- Now `x ≠ y`, so `x^D ≠ y^D` AND `coneBasis` is nonempty!
  set B_set := coneBasis S_small D N e0 x y
  have hprops := coneBasis_properties (S_small := S_small) (D := D) (N := N) (e0 := e0) hx hy hcop_xy
  have hB_ne : B_set.Nonempty := by
    by_contra he
    have hempty : B_set = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    have hxD1 : x ^ D = 1 := by
      have h := coneBasis_prod_eq_left (S_small := S_small) (D := D) (N := N) (e0 := e0) hx hy hcop_xy
      change ∏ q ∈ B_set, _ = _ at h; rw [hempty, Finset.prod_empty] at h; exact_mod_cast h.symm
    have hyD1 : y ^ D = 1 := by
      have h := coneBasis_prod_eq_right (S_small := S_small) (D := D) (N := N) (e0 := e0) hx hy hcop_xy
      change ∏ q ∈ B_set, _ = _ at h; rw [hempty, Finset.prod_empty] at h; exact_mod_cast h.symm
    have hx1 : x = 1 := by by_contra h; have : 2 ≤ x ^ D := le_trans (by omega : 2 ≤ x) (Nat.le_self_pow (by omega) x); omega
    have hy1 : y = 1 := by by_contra h; have : 2 ≤ y ^ D := le_trans (by omega : 2 ≤ y) (Nat.le_self_pow (by omega) y); omega
    exact hxy_eq (by omega)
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
    exact hp.not_dvd_one (hcop_xy_z ▸ Nat.dvd_gcd (hprops.2.2.1 (qf i) (hqf_mem i) p hp hdiv) hpz)
  let ex : Fin n → ℕ := fun i => coneExp S_small D N e0 x (qf i)
  let ey : Fin n → ℕ := fun i => coneExp S_small D N e0 y (qf i)
  have hex_prod : ∏ i : Fin n, (qf i : ℤ) ^ (ex i) = ((x ^ D : ℕ) : ℤ) := by
    have h1 := coneBasis_prod_eq_left (S_small := S_small) (D := D) (N := N) (e0 := e0) hx hy hcop_xy
    rw [← h1, ← Finset.prod_coe_sort B_set]; exact Fintype.prod_equiv eB _ _ (fun _ => rfl)
  have hey_prod : ∏ i : Fin n, (qf i : ℤ) ^ (ey i) = ((y ^ D : ℕ) : ℤ) := by
    have h1 := coneBasis_prod_eq_right (S_small := S_small) (D := D) (N := N) (e0 := e0) hx hy hcop_xy
    rw [← h1, ← Finset.prod_coe_sort B_set]; exact Fintype.prod_equiv eB _ _ (fun _ => rfl)
  have hex_ne_ey : ex ≠ ey := fun heq => by
    have h1 : ((x ^ D : ℕ) : ℤ) = ((y ^ D : ℕ) : ℤ) := by rw [← hex_prod, ← hey_prod, heq]
    have h2 : x ^ D = y ^ D := by exact_mod_cast h1
    rcases lt_trichotomy x y with hlt | heq' | hgt
    · exact (Nat.pow_lt_pow_left hlt (by omega)).ne h2
    · exact hxy_eq heq'
    · exact (Nat.pow_lt_pow_left hgt (by omega)).ne' h2
  set V : ℕ := z.factorization p
  set Ω : ℝ := ∏ i : Fin n, Real.log (qf i : ℝ)
  set B_exp : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((ex i : ℤ) - (ey i : ℤ)).natAbs)
  have hΩ_eq : Ω = ∏ q ∈ B_set, Real.log (q : ℝ) := by
    rw [← Finset.prod_coe_sort B_set]; exact Fintype.prod_equiv eB _ _ (fun _ => rfl)
  have hpref := c_exp_baker_prefactor_cone_subpoly (S_small := S_small) (D := D) (N := N) (e0 := e0)
    hx hy hcop_xy hL3 hrem_le hsm_le hrad_le
  dsimp only at hpref
  have hΩ_le : Ω ≤ Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) := by
    have h1 : 1 ≤ (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (le_trans log_three_ge_one_m123 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n + 2)))))
    have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ =>
      Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
    have h2 := mul_le_mul_of_nonneg_right h1 hΩ_nn
    rw [hΩ_eq] at h2 ⊢; linarith only [h2, hpref]
  have hB_le : (B_exp : ℝ) ≤ 2 * (D : ℝ) * H_max := by
    have hterm_le : ∀ (e : Fin n → ℕ) (m : ℕ), 1 ≤ m → m ≤ M_val →
        ∏ i : Fin n, (qf i : ℤ) ^ (e i) = ((m ^ D : ℕ) : ℤ) → ∀ i, (e i : ℝ) ≤ 2 * (D : ℝ) * H_max :=
      fun e m hm hmm hpr i => by
        have hlogq : (1 : ℝ) / 2 ≤ Real.log (qf i : ℝ) :=
          le_trans log_two_ge_half_m123 (Real.log_le_log (by norm_num) (by exact_mod_cast (hqf_prim i).1))
        have hr : (∏ j : Fin n, (qf j : ℝ) ^ (e j)) = (m : ℝ) ^ D := by exact_mod_cast hpr
        have hsum : ∑ j : Fin n, (e j : ℝ) * Real.log (qf j : ℝ) = (D : ℝ) * Real.log (m : ℝ) := by
          rw [← Real.log_pow, ← hr, Real.log_prod (fun j _ => pow_ne_zero _ (by have := (hqf_prim j).1; exact_mod_cast (by omega : qf j ≠ 0)))]
          exact Finset.sum_congr rfl fun j _ => (Real.log_pow _ _).symm
        have hsingle : (e i : ℝ) * Real.log (qf i : ℝ) ≤ (D : ℝ) * Real.log (m : ℝ) := by
          rw [← hsum]
          exact Finset.single_le_sum (f := fun j => (e j : ℝ) * Real.log (qf j : ℝ))
            (fun j _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by have := (hqf_prim j).1; exact_mod_cast (by omega : 1 ≤ qf j))))
            (Finset.mem_univ i)
        have hlog_le : Real.log (m : ℝ) ≤ H_max :=
          le_trans (Real.log_le_log (by positivity) (by exact_mod_cast hmm)) (le_max_right 2 _)
        have hD_le := mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg D)
        nlinarith only [hlogq, hsingle, hD_le]
    have hsub : ∀ i : Fin n, (((ex i : ℤ) - (ey i : ℤ)).natAbs : ℝ) ≤ 2 * (D : ℝ) * H_max := fun i => by
      have h1 := hterm_le ex x hx hx_le hex_prod i
      have h2 := hterm_le ey y hy hy_le hey_prod i
      have hnat : ((ex i : ℤ) - (ey i : ℤ)).natAbs ≤ max (ex i) (ey i) := by omega
      exact le_trans (by exact_mod_cast hnat) (max_le h1 h2)
    have hsup : ((Finset.univ.sup fun i : Fin n => ((ex i : ℤ) - (ey i : ℤ)).natAbs : ℕ) : ℝ) ≤ 2 * (D : ℝ) * H_max := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup _ hne (fun i : Fin n => ((ex i : ℤ) - (ey i : ℤ)).natAbs)
      rw [hi₀]; exact hsub i₀
    dsimp only [B_exp]; push_cast
    have hDH : 1 ≤ 2 * (D : ℝ) * H_max := by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hH2 : (2 : ℝ) ≤ H_max := le_max_left 2 _
      nlinarith only [hD1, hH2]
    exact max_le hDH hsup
  have hn_le_8L : (n : ℝ) ≤ 8 * L := by
    have hpf : (coneRemRad S_small D N e0 (x * y)).primeFactors = coneRemPrimes S_small D N e0 (x * y) := by
      ext q; simp only [Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨hq, hdvd, _⟩
        obtain ⟨r, hr, hqr⟩ := prime_dvd_finset_prod_m123 hq hdvd
        rwa [(Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)).mp hqr]
      · intro hq; exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1,
          Finset.dvd_prod_of_mem id hq, by have := coneRemRad_pos S_small D N e0 (x * y); omega⟩
    have hrad_eq : rad (coneRemRad S_small D N e0 (x * y)) = coneRemRad S_small D N e0 (x * y) := by unfold rad; rw [hpf]; rfl
    have hcard := card_primeFactors_le_four_log_div_log2_m123 hL3 (by rw [hrad_eq]; exact hrem_le)
    rw [hpf] at hcard
    have h1 : (n : ℝ) ≤ ((coneRemPrimes S_small D N e0 (x * y)).card : ℝ) + 4 := by exact_mod_cast hprops.2.2.2
    have h2 : 4 * L / L2 ≤ 4 * L := div_le_self (by positivity) (log2R_gt_one_m123 (R_rem : ℝ)).le
    linarith only [h1, hcard, h2, hL3]
  have hW_le : Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 ≤ 15000 * U_w := by
    have harg : (p : ℝ) * Ω * (B_exp : ℝ) + 2 ≤
        ((p : ℝ) + 2) * Real.exp (6500 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (2 : ℕ) * ((D : ℝ) + 2) * (2 * (H_max + 2)) := by
      have h1 : Ω * (B_exp : ℝ) ≤ (Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ)) * (2 * (D : ℝ) * H_max) :=
        mul_le_mul hΩ_le hB_le (Nat.cast_nonneg _) (by positivity)
      have hLsm2 : L_sm ^ (2 : ℕ) ≤ (L_sm + 2) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hLsm_ge1]) (by linarith only [hLsm_ge1]) 2
      have hLcn2 : L_cn ^ (2 : ℕ) ≤ (L_cn + 2) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hLcn_ge2]) (by linarith only [hLcn_ge2]) 2
      have hD2 : (D : ℝ) ≤ (D : ℝ) + 2 := by linarith
      have hH_nn : 0 ≤ H_max := by dsimp only [H_max]; linarith [le_max_left (2 : ℝ) (Real.log (M_val : ℝ))]
      have hstep1 : Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) ≤
          Real.exp (6500 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (2 : ℕ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hLsm2 (Real.exp_pos _).le) hLcn2 (sq_nonneg _) (by positivity)
      have hstep2 : (p : ℝ) * (Ω * (B_exp : ℝ)) ≤
          ((p : ℝ) + 2) * (Real.exp (6500 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (2 : ℕ)) * (((D : ℝ) + 2) * (2 * H_max)) := by
        have hDH : 2 * (D : ℝ) * H_max ≤ ((D : ℝ) + 2) * (2 * H_max) := by nlinarith only [hD2, hH_nn]
        have ha := mul_le_mul (show (p : ℝ) ≤ (p : ℝ) + 2 by linarith) h1 (by positivity) (by positivity)
        have hb := mul_le_mul (mul_le_mul_of_nonneg_left hstep1 (by positivity : 0 ≤ (p : ℝ) + 2)) hDH (by positivity) (by positivity)
        linarith only [ha, hb,
          show ((p : ℝ) + 2) * ((Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ)) * (2 * (D : ℝ) * H_max)) =
            (((p : ℝ) + 2) * (Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ))) * (2 * (D : ℝ) * H_max) by ring,
          show (((p : ℝ) + 2) * (Real.exp (6500 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (2 : ℕ))) * (((D : ℝ) + 2) * (2 * H_max)) =
            ((p : ℝ) + 2) * (Real.exp (6500 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (2 : ℕ)) * (((D : ℝ) + 2) * (2 * H_max)) by ring]
      have hge1 : 1 ≤ ((p : ℝ) + 2) * Real.exp (6500 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (2 : ℕ) * ((D : ℝ) + 2) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) p]) (Real.one_le_exp (by positivity)))
              (one_le_pow₀ (by linarith only [hLsm_ge1])))
            (one_le_pow₀ (by linarith only [hLcn_ge2])))
          (by linarith [Nat.cast_nonneg (α := ℝ) D])
      linarith only [hstep2, hge1,
        show (p : ℝ) * Ω * (B_exp : ℝ) = (p : ℝ) * (Ω * (B_exp : ℝ)) by ring,
        show ((p : ℝ) + 2) * Real.exp (6500 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (2 : ℕ) * ((D : ℝ) + 2) * (2 * (H_max + 2)) =
          ((p : ℝ) + 2) * (Real.exp (6500 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (2 : ℕ)) * (((D : ℝ) + 2) * (2 * H_max)) +
          ((p : ℝ) + 2) * Real.exp (6500 * E_sub) * (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (2 : ℕ) * ((D : ℝ) + 2) * 4 by ring]
    have hlog := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_exp, Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hlog
    push_cast at hlog
    have hE2L := E_sub_le_two_L_m123 hL3
    have h0 : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m123 (Nat.cast_nonneg p)
    have h1 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m123 (Nat.cast_nonneg D)
    have h2 : 0 ≤ Real.log (L_sm + 2) := log_add_two_nonneg_m123 (by linarith only [hLsm_ge1])
    have h3 : 0 ≤ Real.log (L_cn + 2) := log_add_two_nonneg_m123 (by linarith only [hLcn_ge2])
    have h4 : 0 ≤ Real.log (H_max + 2) := log_add_two_nonneg_m123 (by dsimp only [H_max]; linarith [le_max_left (2 : ℝ) (Real.log (M_val : ℝ))])
    dsimp only [U_w]
    linarith only [hlog, hE2L, hn_le_8L, log_two_le_one_m123, hL3, h0, h1, h2, h3, h4]
  have hW_nn : 0 ≤ Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 := by
    have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ => Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
    have := log_add_two_nonneg_m123 (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hΩ_nn) (Nat.cast_nonneg B_exp))
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hW3 : (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) ≤ 15000 ^ (3 : ℕ) * U_w ^ (3 : ℕ) := by
    have h := pow_le_pow_left₀ hW_nn hW_le 3; rwa [mul_pow] at h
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
      Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) := by
    rw [← hΩ_eq] at hpref
    have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ => Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
    have hnn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω := mul_nonneg (pow_nonneg (log_add_two_nonneg_m123 (Nat.cast_nonneg n)) _) hΩ_nn
    have h1 := mul_le_mul_of_nonneg_right h255_le_450 hnn
    linarith only [h1, hpref,
      show (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω =
        (2 : ℝ) ^ (255 * n + 105) * ((Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) by ring,
      show (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω =
        (2 : ℝ) ^ (450 * n + 130) * ((Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) by ring]
  have hp_dvd_z : ((p : ℤ) ^ V) ∣ (z : ℤ) := by exact_mod_cast Nat.ordProj_dvd z p
  -- Dispatch by `hrel` AND parity of `D`!
  have hV_step : (V : ℝ) * Real.log (p : ℝ) ≤
      (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
        (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) := by
    have hdiff_upgrade : ∀ (u v : Fin n → ℕ), u ≠ v →
        (max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)) = B_exp →
        ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (qf i : ℤ) ^ (u i) - ∏ i : Fin n, (qf i : ℤ) ^ (v i)) →
        (V : ℝ) * Real.log (p : ℝ) ≤
          (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
            (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) := fun u v huv hBeq hdvd => by
      have hpad := c_exp_padic_n_log_baker_primitive hn1 hp hqf_prim hqf_cop hqf_notp huv hdvd
      dsimp only at hpad; rw [hBeq] at hpad
      have h95 : (2 : ℝ) ^ (255 * n + 95) ≤ (2 : ℝ) ^ (255 * n + 105) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ => Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
      have hnn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
          (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (log_add_two_nonneg_m123 (Nat.cast_nonneg n)) _) (Nat.cast_nonneg p)) hΩ_nn) (pow_nonneg hW_nn 3)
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
      · -- Even D: `(x + y) ∣ (x^D - y^D)`!
        have hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (qf i : ℤ) ^ (ex i) - ∏ i : Fin n, (qf i : ℤ) ^ (ey i)) := by
          rw [hex_prod, hey_prod, Nat.cast_pow, Nat.cast_pow]
          have h1 : (z : ℤ) = (x : ℤ) + (y : ℤ) := by omega
          exact dvd_trans hp_dvd_z (h1 ▸ int_add_dvd_pow_sub_pow_of_even_m123 (x : ℤ) (y : ℤ) heven)
        exact hdiff_upgrade ex ey hex_ne_ey rfl hdvd
      · -- Odd D: `(x + y) ∣ (x^D + y^D)`!
        have hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (qf i : ℤ) ^ (ex i) + ∏ i : Fin n, (qf i : ℤ) ^ (ey i)) := by
          rw [hex_prod, hey_prod, Nat.cast_pow, Nat.cast_pow]
          have h1 : (z : ℤ) = (x : ℤ) + (y : ℤ) := by omega
          exact dvd_trans hp_dvd_z (h1 ▸ int_add_dvd_pow_add_pow_of_odd_m123 (x : ℤ) (y : ℤ) hodd)
        exact c_exp_padic_n_log_baker_primitive_sum hn1 hp hqf_prim hqf_cop hqf_notp hdvd
    · -- Difference: `(y - x) ∣ (y^D - x^D)` for ALL `D ≥ 1`!
      have hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (qf i : ℤ) ^ (ey i) - ∏ i : Fin n, (qf i : ℤ) ^ (ex i)) := by
        rw [hey_prod, hex_prod, Nat.cast_pow, Nat.cast_pow]
        have h1 : (z : ℤ) = (y : ℤ) - (x : ℤ) := by omega
        exact dvd_trans hp_dvd_z (h1 ▸ int_sub_dvd_pow_sub_pow_m123 (y : ℤ) (x : ℤ) D)
      have hB_sym : (max 1 (Finset.univ.sup fun i : Fin n => ((ey i : ℤ) - (ex i : ℤ)).natAbs)) = B_exp := by
        congr 1; refine Finset.sup_congr rfl fun i _ => ?_
        rw [show (ey i : ℤ) - (ex i : ℤ) = -((ex i : ℤ) - (ey i : ℤ)) by ring, Int.natAbs_neg]
      exact hdiff_upgrade ey ex hex_ne_ey.symm hB_sym hdvd
  have hcomb1 : (V : ℝ) * Real.log (p : ℝ) ≤
      (p : ℝ) * (Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ)) * (15000 ^ (3 : ℕ) * U_w ^ (3 : ℕ)) := by
    have h1 := mul_le_mul_of_nonneg_left hpref_pad (Nat.cast_nonneg (α := ℝ) p)
    have h2 := mul_le_mul h1 hW3 (pow_nonneg hW_nn 3) (by positivity)
    linarith only [hV_step, h2,
      show (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
          (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) =
        (p : ℝ) * ((2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) *
          (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) by ring]
  have hfin := mul_le_mul_of_nonneg_right h15000_exp
    (by positivity : 0 ≤ (p : ℝ) * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) * U_w ^ (3 : ℕ))
  have hexp_eq : Real.exp (100 * E_sub) * ((p : ℝ) * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) * U_w ^ (3 : ℕ)) =
      (p : ℝ) * Real.exp (6600 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) * U_w ^ (3 : ℕ) := by
    rw [show Real.exp (100 * E_sub) * ((p : ℝ) * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) * U_w ^ (3 : ℕ)) =
      (p : ℝ) * (Real.exp (100 * E_sub) * Real.exp (6500 * E_sub)) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) * U_w ^ (3 : ℕ) by ring,
      ← Real.exp_add]; congr 5; ring
  linarith only [hcomb1, hfin, hexp_eq,
    show (p : ℝ) * (Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ)) * (15000 ^ (3 : ℕ) * U_w ^ (3 : ℕ)) =
      15000 ^ (3 : ℕ) * ((p : ℝ) * Real.exp (6500 * E_sub) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) * U_w ^ (3 : ℕ)) by ring]

/-- 3-way 래퍼: 서로소 `a + b = c`와 임의의 `p ∈ (a * b * c).primeFactors`에 대한 `(D, N)`-유리원뿔 $p$-진 부치 상계! -/
theorem c_exp_padic_per_prime_abc_cone_subpoly {S_small : Finset ℕ} {D N e0 a b c R_rem M_sm R p : ℕ}
    (hD : 1 ≤ D) (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ))
    (hrem_le : coneRemRad S_small D N e0 (a * b * c) ≤ R_rem)
    (hsm_le : coneSmallPart S_small (a * b * c) ≤ M_sm)
    (hrad_le : rad (a * b * c) ≤ R)
    (hp_mem : p ∈ (a * b * c).primeFactors) :
    ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
      (p : ℝ) * Real.exp (6600 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) *
        ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) ^ (2 : ℕ) *
        (Real.log ((p : ℝ) + 2) + Real.log (R_rem : ℝ) + Real.log ((D : ℝ) + 2) +
          Real.log (Real.log ((M_sm : ℝ) + 2) + 2) + Real.log ((N : ℝ) * Real.log ((R : ℝ) + 2) + 4) +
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
      refine c_exp_padic_per_prime_cone_subpoly hD hb hc ha hcop_bc hcop.symm hcop_ac.symm (Or.inr (by omega)) hL3
        (le_trans (by rw [show a * b * c = (b * c) * a by ring] at hrem_le ⊢; exact coneRemRad_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) ha (hcop.symm.mul_left hcop_ac.symm)) hrem_le)
        (le_trans (by rw [show a * b * c = (b * c) * a by ring] at hsm_le ⊢; exact coneSmallPart_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) ha (hcop.symm.mul_left hcop_ac.symm)) hsm_le)
        (le_trans (by rw [show a * b * c = (b * c) * a by ring] at hrad_le ⊢; exact hrad_sub (b * c) a (hcop.symm.mul_left hcop_ac.symm)) hrad_le)
        (by omega) le_rfl hp hpa
    · have hveq : (a * b * c).factorization p = b.factorization p := by
        rw [show a * b * c = a * c * b by ring]; exact hval_split a c b ha hc hb hcop hcop_bc.symm hpb
      rw [hveq]
      refine c_exp_padic_per_prime_cone_subpoly hD ha hc hb hcop_ac hcop hcop_bc.symm (Or.inr habc) hL3
        (le_trans (by rw [show a * b * c = (a * c) * b by ring] at hrem_le ⊢; exact coneRemRad_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) hb (hcop.mul_left hcop_bc.symm)) hrem_le)
        (le_trans (by rw [show a * b * c = (a * c) * b by ring] at hsm_le ⊢; exact coneSmallPart_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) hb (hcop.mul_left hcop_bc.symm)) hsm_le)
        (le_trans (by rw [show a * b * c = (a * c) * b by ring] at hrad_le ⊢; exact hrad_sub (a * c) b (hcop.mul_left hcop_bc.symm)) hrad_le)
        (by omega) le_rfl hp hpb
  · have hveq : (a * b * c).factorization p = c.factorization p := hval_split a b c ha hb hc hcop_ac hcop_bc hpc
    rw [hveq]
    refine c_exp_padic_per_prime_cone_subpoly hD ha hb hc hcop hcop_ac hcop_bc (Or.inl habc) hL3
      (le_trans (coneRemRad_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) hc (hcop_ac.mul_left hcop_bc)) hrem_le)
      (le_trans (coneSmallPart_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) hc (hcop_ac.mul_left hcop_bc)) hsm_le)
      (le_trans (hrad_sub (a * b) c (hcop_ac.mul_left hcop_bc)) hrad_le)
      (by omega) (by omega) hp hpc

/-- `(D, N)`-유리원뿔 위의 총 부치 합 상계 (`∑_{p ∈ conePrimes} v_p(abc) log p`)!
    `2`-진 Baker 상계로 `e2 * log 2`를 제어하고 `∑ j_p log p ≤ N log(R + 2)`를 곱한다! -/
theorem c_exp_cone_sum_subpoly {S_small : Finset ℕ} {D N a b c R_rem M_sm R : ℕ}
    (hD : 1 ≤ D) (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ))
    (hrem_le : coneRemRad S_small D N ((a * b * c).factorization 2) (a * b * c) ≤ R_rem)
    (hsm_le : coneSmallPart S_small (a * b * c) ≤ M_sm)
    (hrad_le : rad (a * b * c) ≤ R) :
    let e2 : ℕ := (a * b * c).factorization 2
    ∑ p ∈ conePrimes S_small D N e2 (a * b * c),
        ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
      (4 / (D : ℝ)) * Real.exp (6600 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) *
        ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) ^ (3 : ℕ) *
        (2 + Real.log (R_rem : ℝ) + Real.log ((D : ℝ) + 2) +
          Real.log (Real.log ((M_sm : ℝ) + 2) + 2) + Real.log ((N : ℝ) * Real.log ((R : ℝ) + 2) + 4) +
          Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by
  intro e2
  have h2mem : 2 ∈ (a * b * c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_abc_of_add habc, by have := Nat.mul_pos (Nat.mul_pos (by omega : 0 < a) (by omega : 0 < b)) (by omega : 0 < c); omega⟩
  have hpad2 := c_exp_padic_per_prime_abc_cone_subpoly hD ha hb hcop habc hL3 hrem_le hsm_le hrad_le h2mem
  have hlog4 : Real.log ((2 : ℝ) + 2) ≤ 2 := by
    have h4e : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      have h2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [h1, h2']
    have := Real.log_le_log (by norm_num) h4e; rw [Real.log_exp] at this; norm_num; exact this
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  -- `∑_{p ∈ conePrimes} v_p log p = (e2 / D) * ∑ j_p log p ≤ (2 / D) * (e2 * log 2) * (N * log(R + 2) + 2)`!
  have hsum_le_e2 : ∑ p ∈ conePrimes S_small D N e2 (a * b * c),
      ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
      (2 / (D : ℝ)) * ((e2 : ℝ) * Real.log 2) * ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) := by
    have hterm : ∀ p ∈ conePrimes S_small D N e2 (a * b * c),
        ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤ ((N : ℝ) * (e2 : ℝ) / (D : ℝ)) * Real.log (p : ℝ) := fun p hp => by
      rcases (Finset.mem_filter.mp hp).2.2 with ⟨_, j, _, hjN, hmul⟩
      have hmul_r : (D : ℝ) * ((a * b * c).factorization p : ℝ) = (j : ℝ) * (e2 : ℝ) := by exact_mod_cast hmul
      have hv_le : ((a * b * c).factorization p : ℝ) ≤ (N : ℝ) * (e2 : ℝ) / (D : ℝ) := by
        rw [le_div_iff₀ hD_pos, mul_comm _ (D : ℝ), hmul_r]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) (Nat.cast_nonneg e2)
      exact mul_le_mul_of_nonneg_right hv_le
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le))
    have hrad_sum : ∑ p ∈ conePrimes S_small D N e2 (a * b * c), Real.log (p : ℝ) ≤ Real.log ((R : ℝ) + 2) := by
      calc ∑ p ∈ conePrimes S_small D N e2 (a * b * c), Real.log (p : ℝ)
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
    have h1 : ∑ p ∈ conePrimes S_small D N e2 (a * b * c), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
        ((N : ℝ) * (e2 : ℝ) / (D : ℝ)) * Real.log ((R : ℝ) + 2) := by
      calc ∑ p ∈ conePrimes S_small D N e2 (a * b * c), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)
          ≤ ∑ p ∈ conePrimes S_small D N e2 (a * b * c), ((N : ℝ) * (e2 : ℝ) / (D : ℝ)) * Real.log (p : ℝ) := Finset.sum_le_sum hterm
        _ = ((N : ℝ) * (e2 : ℝ) / (D : ℝ)) * ∑ p ∈ conePrimes S_small D N e2 (a * b * c), Real.log (p : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ ((N : ℝ) * (e2 : ℝ) / (D : ℝ)) * Real.log ((R : ℝ) + 2) := mul_le_mul_of_nonneg_left hrad_sum (by positivity)
    have he2_le : (e2 : ℝ) ≤ 2 * ((e2 : ℝ) * Real.log 2) := by nlinarith only [log_two_ge_half_m123, Nat.cast_nonneg (α := ℝ) e2]
    have hlogR_nn : 0 ≤ Real.log ((R : ℝ) + 2) := log_add_two_nonneg_m123 (Nat.cast_nonneg R)
    have hNlogR_le : (N : ℝ) * Real.log ((R : ℝ) + 2) ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) + 2 := by linarith
    have h2 : ((N : ℝ) * (e2 : ℝ) / (D : ℝ)) * Real.log ((R : ℝ) + 2) ≤
        (2 / (D : ℝ)) * ((e2 : ℝ) * Real.log 2) * ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) := by
      have ha1 : (e2 : ℝ) / (D : ℝ) ≤ (2 / (D : ℝ)) * ((e2 : ℝ) * Real.log 2) := by
        rw [show (2 / (D : ℝ)) * ((e2 : ℝ) * Real.log 2) = (2 * ((e2 : ℝ) * Real.log 2)) / (D : ℝ) by ring]
        exact div_le_div_of_nonneg_right he2_le hD_pos.le
      have hb1 := mul_le_mul ha1 hNlogR_le (mul_nonneg (Nat.cast_nonneg N) hlogR_nn) (by positivity)
      linarith only [hb1, show ((N : ℝ) * (e2 : ℝ) / (D : ℝ)) * Real.log ((R : ℝ) + 2) =
        ((e2 : ℝ) / (D : ℝ)) * ((N : ℝ) * Real.log ((R : ℝ) + 2)) by ring]
    exact le_trans h1 h2
  -- Plug `hpad2` into `hsum_le_e2`!
  have hlog_cmp : (Real.log (((2 : ℕ) : ℝ) + 2) + Real.log (R_rem : ℝ) + Real.log ((D : ℝ) + 2) +
      Real.log (Real.log ((M_sm : ℝ) + 2) + 2) + Real.log ((N : ℝ) * Real.log ((R : ℝ) + 2) + 4) +
      Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) ≤
      (2 + Real.log (R_rem : ℝ) + Real.log ((D : ℝ) + 2) +
        Real.log (Real.log ((M_sm : ℝ) + 2) + 2) + Real.log ((N : ℝ) * Real.log ((R : ℝ) + 2) + 4) +
        Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by
    refine pow_le_pow_left₀ ?_ (by simp only [Nat.cast_ofNat]; linarith only [hlog4]) 3
    have : 0 ≤ Real.log (((2 : ℕ) : ℝ) + 2) := log_add_two_nonneg_m123 (by norm_num)
    have : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m123 (Nat.cast_nonneg D)
    have : 0 ≤ Real.log (Real.log ((M_sm : ℝ) + 2) + 2) := log_add_two_nonneg_m123 (log_add_two_nonneg_m123 (Nat.cast_nonneg M_sm))
    have : 0 ≤ Real.log ((N : ℝ) * Real.log ((R : ℝ) + 2) + 4) := Real.log_nonneg (by
      have : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m123 (Nat.cast_nonneg R))
      linarith only [this])
    have : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := log_add_two_nonneg_m123 (by linarith [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
    linarith only [hL3, ‹0 ≤ Real.log (((2 : ℕ) : ℝ) + 2)›, ‹0 ≤ Real.log ((D : ℝ) + 2)›,
      ‹0 ≤ Real.log (Real.log ((M_sm : ℝ) + 2) + 2)›, ‹0 ≤ Real.log ((N : ℝ) * Real.log ((R : ℝ) + 2) + 4)›,
      ‹0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2)›]
  have hpad2' : (e2 : ℝ) * Real.log 2 ≤
      2 * Real.exp (6600 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) * ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) ^ (2 : ℕ) *
        (2 + Real.log (R_rem : ℝ) + Real.log ((D : ℝ) + 2) +
          Real.log (Real.log ((M_sm : ℝ) + 2) + 2) + Real.log ((N : ℝ) * Real.log ((R : ℝ) + 2) + 4) +
          Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_cmp
      (by positivity : 0 ≤ ((2 : ℕ) : ℝ) * Real.exp (6600 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) * ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) ^ (2 : ℕ))
    have hfin := le_trans hpad2 hmul
    simpa only [Nat.cast_ofNat] using hfin
  have hLcn_nn : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) + 2 := by
    have : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m123 (Nat.cast_nonneg R))
    linarith only [this]
  have hcomb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpad2' (by positivity : 0 ≤ 2 / (D : ℝ))) hLcn_nn
  linarith only [hsum_le_e2, hcomb,
    show (2 / (D : ℝ)) * (2 * Real.exp (6600 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) * ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) ^ (2 : ℕ) *
        (2 + Real.log (R_rem : ℝ) + Real.log ((D : ℝ) + 2) +
          Real.log (Real.log ((M_sm : ℝ) + 2) + 2) + Real.log ((N : ℝ) * Real.log ((R : ℝ) + 2) + 4) +
          Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ)) * ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) =
      (4 / (D : ℝ)) * Real.exp (6600 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) * ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) ^ (3 : ℕ) *
        (2 + Real.log (R_rem : ℝ) + Real.log ((D : ℝ) + 2) +
          Real.log (Real.log ((M_sm : ℝ) + 2) + 2) + Real.log ((N : ℝ) * Real.log ((R : ℝ) + 2) + 4) +
          Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) by ring]

end RationalConeBasis

/-! ## Section 3: 유계 잔여 근기 체제 및 무지수 순수 다항로그 유리원뿔 `abc` -/

section BoundedConeRemAndPurePolylog

/-- 원뿔 기저 높이 초과 인자 `A_cone(N, R, R_rem) = max 1 ((N * log(R + 2) + 2) / B_sm(R_rem))`. -/
noncomputable def excessConeLog (N R R_rem : ℕ) : ℝ :=
  max 1 (((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) / smallPartBudget R_rem)

/-- 분모 로그 초과 인자 `A_D(D, R_rem) = max 1 (log(D + 2) / B_sm(R_rem))`. -/
noncomputable def excessDenomLog (D R_rem : ℕ) : ℝ :=
  max 1 (Real.log ((D : ℝ) + 2) / smallPartBudget R_rem)

lemma excessConeLog_ge_one (N R R_rem : ℕ) : 1 ≤ excessConeLog N R R_rem :=
  le_max_left 1 _

lemma excessDenomLog_ge_one (D R_rem : ℕ) : 1 ≤ excessDenomLog D R_rem :=
  le_max_left 1 _

lemma cone_log_le_budget_mul_excess (N R R_rem : ℕ) :
    (N : ℝ) * Real.log ((R : ℝ) + 2) + 2 ≤ smallPartBudget R_rem * excessConeLog N R R_rem := by
  have hB_pos : 0 < smallPartBudget R_rem := lt_of_lt_of_le (by norm_num) (smallPartBudget_ge_one R_rem)
  have h1 : ((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) / smallPartBudget R_rem ≤ excessConeLog N R R_rem :=
    le_max_right _ _
  have h2 := mul_le_mul_of_nonneg_left h1 hB_pos.le
  rwa [mul_div_cancel₀ _ hB_pos.ne'] at h2

lemma denom_log_le_budget_mul_excess (D R_rem : ℕ) :
    Real.log ((D : ℝ) + 2) ≤ smallPartBudget R_rem * excessDenomLog D R_rem := by
  have hB_pos : 0 < smallPartBudget R_rem := lt_of_lt_of_le (by norm_num) (smallPartBudget_ge_one R_rem)
  have h1 : Real.log ((D : ℝ) + 2) / smallPartBudget R_rem ≤ excessDenomLog D R_rem :=
    le_max_right _ _
  have h2 := mul_le_mul_of_nonneg_left h1 hB_pos.le
  rwa [mul_div_cancel₀ _ hB_pos.ne'] at h2

private lemma logc_cone_three_way_decomp {S_small : Finset ℕ} {D N e0 a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) :
    Real.log (c : ℝ) ≤
      Real.log ((coneSmallPart S_small (a * b * c) : ℝ) + 2) +
      (∑ p ∈ conePrimes S_small D N e0 (a * b * c), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ coneRemPrimes S_small D N e0 (a * b * c), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) := by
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
      (∑ p ∈ conePrimes S_small D N e0 (a * b * c), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ coneRemPrimes S_small D N e0 (a * b * c), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((a * b * c).primeFactors.filter (· ∉ S_small))
          (fun p => inRatCone D N e0 (a * b * c) p)]
    congr 1
    · unfold conePrimes; rw [Finset.filter_filter]
    · unfold coneRemPrimes; rw [Finset.filter_filter]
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

private lemma log_add_two_plus_one_cube_le_m123 {x : ℝ} (hx : 1 ≤ x) :
    (Real.log (x + 2) + 1) ^ (3 : ℕ) ≤ 81 * x := by
  have hpos : 0 < x + 2 := by linarith only [hx]
  have h1 : Real.log ((x + 2) ^ ((1 : ℝ) / 3)) ≤ (x + 2) ^ ((1 : ℝ) / 3) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos ((1 : ℝ) / 3))
  rw [Real.log_rpow hpos] at h1
  have h2 : Real.log (x + 2) + 1 ≤ 3 * (x + 2) ^ ((1 : ℝ) / 3) := by linarith only [h1]
  have hnn : 0 ≤ Real.log (x + 2) + 1 := by
    have : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith only [hx])
    linarith only [this]
  have h3 := pow_le_pow_left₀ hnn h2 3
  rw [mul_pow, ← Real.rpow_natCast ((x + 2) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hpos.le] at h3
  norm_num at h3
  linarith only [h3, hx]

set_option maxHeartbeats 800000 in
/-- **정리 123.3 (`unconditional_polylog_abc_of_bounded_cone_rem_radical`)**:
임의의 `R0 : ℕ`에 대해, 잔여 근기 `coneRemRad S_small D N e2 (a * b * c) ≤ R0`이면:
$$\log c \le C(R_0) \cdot L_{\mathrm{sm}}^2 \cdot \left(\frac{L_{\mathrm{cn}}^3}{D} + L_{\mathrm{cn}}^2\right) \cdot \left(\log(D + 2) + \log(L_{\mathrm{sm}} + 2) + \log(L_{\mathrm{cn}} + 2)\right)^3!$$ -/
theorem unconditional_polylog_abc_of_bounded_cone_rem_radical (R0 : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D N a b c : ℕ) (S_small : Finset ℕ),
        1 ≤ D → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        coneRemRad S_small D N ((a * b * c).factorization 2) (a * b * c) ≤ R0 →
        let L_sm : ℝ := Real.log ((coneSmallPart S_small (a * b * c) : ℝ) + 2)
        let L_cn : ℝ := (N : ℝ) * Real.log ((rad (a * b * c) : ℝ) + 2) + 2
        Real.log (c : ℝ) ≤
          C * L_sm ^ (2 : ℕ) * (L_cn ^ (3 : ℕ) / (D : ℝ) + L_cn ^ (2 : ℕ)) *
            (Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (L_cn + 2)) ^ (3 : ℕ) := by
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
  set K_b : ℝ := ((R_b : ℝ) ^ (2 : ℕ) + 6) * Real.exp (6600 * E_b)
  have hEb_nn : 0 ≤ E_b := by
    have := log2R_gt_one_m123 (R_b : ℝ); have := log3R_gt_one_m123 (R_b : ℝ); positivity
  have hKb_ge6 : 6 ≤ K_b := by
    have h1 : (6 : ℝ) ≤ (R_b : ℝ) ^ (2 : ℕ) + 6 := by linarith [sq_nonneg (R_b : ℝ)]
    have h2 : 1 ≤ Real.exp (6600 * E_b) := Real.one_le_exp (by positivity)
    dsimp only [K_b]; nlinarith only [h1, h2]
  set C_big : ℝ := (2 : ℝ) ^ (20 : ℕ) * K_b * (Real.log (K_b + 2) + 2 * L_b + 10) ^ (3 : ℕ)
  have hC_pos : 0 < C_big := by
    have : 0 ≤ Real.log (K_b + 2) := Real.log_nonneg (by linarith only [hKb_ge6])
    positivity
  refine ⟨C_big, hC_pos, fun D N a b c S_small hD ha hb hcop habc hrem_le => ?_⟩
  intro L_sm L_cn
  have hc : 1 ≤ c := by omega
  set e2 : ℕ := (a * b * c).factorization 2
  set M_sm : ℕ := coneSmallPart S_small (a * b * c)
  set R : ℕ := rad (a * b * c)
  have hMsm_pos : 1 ≤ M_sm := coneSmallPart_pos S_small (a * b * c)
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m123 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hLcn_ge2 : 2 ≤ L_cn := by
    have hnn : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) :=
      mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m123 (Nat.cast_nonneg R))
    dsimp only [L_cn]; linarith only [hnn]
  have hLD_ge1 : 1 ≤ Real.log ((D : ℝ) + 2) :=
    le_trans log_three_ge_one_m123 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ D + 2)))
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  set H : ℝ := max 2 (Real.log (c : ℝ))
  have hH_ge2 : 2 ≤ H := le_max_left 2 _
  have hlogc_le_H : Real.log (c : ℝ) ≤ H := le_max_right 2 _
  have hdecomp := logc_cone_three_way_decomp (S_small := S_small) (D := D) (N := N) (e0 := e2) ha hb habc
  have hrem_Rb : coneRemRad S_small D N e2 (a * b * c) ≤ R_b := le_trans hrem_le (le_max_left R0 21)
  set C₂ : ℝ := 2 * L_b + 2 + Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (L_cn + 2)
  have hC₂_ge7 : 7 ≤ C₂ := by
    have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have : 0 ≤ Real.log (L_cn + 2) := Real.log_nonneg (by linarith only [hLcn_ge2])
    dsimp only [C₂]; linarith only [hL3, hLD_ge1, ‹0 ≤ Real.log (L_sm + 2)›, ‹0 ≤ Real.log (L_cn + 2)›]
  have hlogH_nn : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_ge2])
  -- Bound 1: conePrimes sum via `c_exp_cone_sum_subpoly`
  have hcone_sum : ∑ p ∈ conePrimes S_small D N e2 (a * b * c),
        ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
      (4 / (D : ℝ)) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) *
        (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
    have hcs := c_exp_cone_sum_subpoly (S_small := S_small) (D := D) (N := N) (R_rem := R_b) (M_sm := M_sm) (R := R)
      hD ha hb hcop habc hL3 hrem_Rb le_rfl le_rfl
    dsimp only at hcs
    have hLcn_add2 : (N : ℝ) * Real.log ((R : ℝ) + 2) + 4 = L_cn + 2 := by dsimp only [L_cn]; ring
    rw [hLcn_add2] at hcs
    have harg_le : 2 + L_b + Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (L_cn + 2) + Real.log (H + 2) ≤
        Real.log (H + 2) + C₂ := by dsimp only [C₂]; linarith only [hL3]
    have harg_nn : 0 ≤ 2 + L_b + Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (L_cn + 2) + Real.log (H + 2) := by
      have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
      have : 0 ≤ Real.log (L_cn + 2) := Real.log_nonneg (by linarith only [hLcn_ge2])
      linarith only [hL3, hLD_ge1, hlogH_nn, ‹0 ≤ Real.log (L_sm + 2)›, ‹0 ≤ Real.log (L_cn + 2)›]
    have hcube := pow_le_pow_left₀ harg_nn harg_le 3
    have hmul := mul_le_mul_of_nonneg_left hcube
      (by positivity : 0 ≤ (4 / (D : ℝ)) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ))
    exact le_trans hcs hmul
  -- Bound 2: coneRemPrimes sum via `c_exp_padic_per_prime_abc_cone_subpoly`
  set P_rem := coneRemPrimes S_small D N e2 (a * b * c)
  have hPrem_card : P_rem.card ≤ R_b := by
    have hsub : P_rem ⊆ Finset.Icc 1 R_b := fun p hp => by
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hdvd : p ∣ coneRemRad S_small D N e2 (a * b * c) := Finset.dvd_prod_of_mem id hp
      exact Finset.mem_Icc.mpr ⟨hpr.pos, le_trans (Nat.le_of_dvd (coneRemRad_pos _ _ _ _ _) hdvd) hrem_Rb⟩
    simpa [Nat.card_Icc] using Finset.card_le_card hsub
  have hrem_sum : ∑ p ∈ P_rem, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
      (R_b : ℝ) ^ (2 : ℕ) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) *
        (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
    have hterm : ∀ p ∈ P_rem, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
        (R_b : ℝ) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) *
          (Real.log (H + 2) + C₂) ^ (3 : ℕ) := fun p hp => by
      have hp_le : p ≤ R_b :=
        le_trans (Nat.le_of_dvd (coneRemRad_pos _ _ _ _ _) (Finset.dvd_prod_of_mem id hp)) hrem_Rb
      have hpad := c_exp_padic_per_prime_abc_cone_subpoly (S_small := S_small) (D := D) (N := N) (e0 := e2)
        (R_rem := R_b) (M_sm := M_sm) (R := R) hD ha hb hcop habc hL3 hrem_Rb le_rfl le_rfl (Finset.mem_filter.mp hp).1
      have hLcn_add2 : (N : ℝ) * Real.log ((R : ℝ) + 2) + 4 = L_cn + 2 := by dsimp only [L_cn]; ring
      rw [hLcn_add2] at hpad
      have hlogp_le : Real.log ((p : ℝ) + 2) ≤ L_b + 1 := by
        have hp2 : (p : ℝ) + 2 ≤ 2 * (R_b : ℝ) := by exact_mod_cast (by omega : p + 2 ≤ 2 * R_b)
        have h := Real.log_le_log (by positivity) hp2
        rw [Real.log_mul (by norm_num) (by positivity)] at h
        linarith only [h, log_two_le_one_m123]
      have harg_le : Real.log ((p : ℝ) + 2) + L_b + Real.log ((D : ℝ) + 2) +
          Real.log (L_sm + 2) + Real.log (L_cn + 2) + Real.log (H + 2) ≤ Real.log (H + 2) + C₂ := by
        dsimp only [C₂]; linarith only [hlogp_le]
      have harg_nn : 0 ≤ Real.log ((p : ℝ) + 2) + L_b + Real.log ((D : ℝ) + 2) +
          Real.log (L_sm + 2) + Real.log (L_cn + 2) + Real.log (H + 2) := by
        have : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m123 (Nat.cast_nonneg p)
        have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
        have : 0 ≤ Real.log (L_cn + 2) := Real.log_nonneg (by linarith only [hLcn_ge2])
        linarith only [hL3, hLD_ge1, hlogH_nn, ‹0 ≤ Real.log ((p : ℝ) + 2)›, ‹0 ≤ Real.log (L_sm + 2)›, ‹0 ≤ Real.log (L_cn + 2)›]
      have hU3 := pow_le_pow_left₀ harg_nn harg_le 3
      have h1' : (p : ℝ) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) ≤
          (R_b : ℝ) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) := by
        have hp_r : (p : ℝ) ≤ (R_b : ℝ) := by exact_mod_cast hp_le
        have hnn : 0 ≤ Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) := by positivity
        have hm := mul_le_mul_of_nonneg_right hp_r hnn
        linarith only [hm,
          show (p : ℝ) * (Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ)) =
            (p : ℝ) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) by ring,
          show (R_b : ℝ) * (Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ)) =
            (R_b : ℝ) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) by ring]
      exact le_trans hpad (mul_le_mul h1' hU3 (pow_nonneg harg_nn 3) (by positivity))
    calc ∑ p ∈ P_rem, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ _p ∈ P_rem, ((R_b : ℝ) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) *
            (Real.log (H + 2) + C₂) ^ (3 : ℕ)) := Finset.sum_le_sum hterm
      _ = (P_rem.card : ℝ) * ((R_b : ℝ) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) *
            (Real.log (H + 2) + C₂) ^ (3 : ℕ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R_b : ℝ) * ((R_b : ℝ) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) *
            (Real.log (H + 2) + C₂) ^ (3 : ℕ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hPrem_card) (by positivity)
      _ = (R_b : ℝ) ^ (2 : ℕ) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) *
            (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by ring
  -- Combine into `H ≤ A_b * (log(1 * H + 2) + C₂)^3` and bootstrap!
  set M_fac : ℝ := L_sm ^ (2 : ℕ) * (L_cn ^ (3 : ℕ) / (D : ℝ) + L_cn ^ (2 : ℕ))
  set A_b : ℝ := K_b * M_fac
  have hMfac_ge4 : 4 ≤ M_fac := by
    have h1 : 1 ≤ L_sm ^ (2 : ℕ) := one_le_pow₀ hLsm_ge1
    have h2 : 4 ≤ L_cn ^ (2 : ℕ) := by nlinarith only [hLcn_ge2]
    have h3 : 0 ≤ L_cn ^ (3 : ℕ) / (D : ℝ) := by positivity
    dsimp only [M_fac]; nlinarith only [h1, h2, h3]
  have hAb_ge2 : 2 ≤ A_b := by dsimp only [A_b]; nlinarith only [hKb_ge6, hMfac_ge4]
  have hU3_ge1 : 1 ≤ (Real.log (H + 2) + C₂) ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hlogH_nn, hC₂_ge7])
  have hH_bd : H ≤ A_b * (Real.log (1 * H + 2) + C₂) ^ (3 : ℕ) := by
    rw [one_mul]
    have hLsm_le : L_sm ≤ 2 * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) *
        (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
      have h1 : L_sm ≤ L_sm ^ (2 : ℕ) := by nlinarith only [hLsm_ge1]
      have h2 : 1 ≤ L_cn ^ (2 : ℕ) := one_le_pow₀ (by linarith only [hLcn_ge2])
      have h3 : 1 ≤ Real.exp (6600 * E_b) := Real.one_le_exp (by positivity)
      have ha1 : L_sm ^ (2 : ℕ) ≤ 2 * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) := by nlinarith only [h3, sq_nonneg L_sm]
      have ha2 := mul_le_mul ha1 h2 (by norm_num) (by positivity)
      have ha3 := mul_le_mul ha2 hU3_ge1 (by norm_num) (by positivity)
      linarith only [h1, ha3]
    have hsum_comb : L_sm +
        (4 / (D : ℝ)) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) +
        (R_b : ℝ) ^ (2 : ℕ) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) ≤
        A_b * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
      have hterm1 : (4 / (D : ℝ)) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) ≤
          4 * Real.exp (6600 * E_b) * M_fac := by
        have hle : L_cn ^ (3 : ℕ) / (D : ℝ) ≤ L_cn ^ (3 : ℕ) / (D : ℝ) + L_cn ^ (2 : ℕ) := by linarith [sq_nonneg L_cn]
        have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ))
        dsimp only [M_fac]; linarith only [hm,
          show (4 / (D : ℝ)) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) =
            4 * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (L_cn ^ (3 : ℕ) / (D : ℝ)) by ring,
          show 4 * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (L_cn ^ (3 : ℕ) / (D : ℝ) + L_cn ^ (2 : ℕ)) =
            4 * Real.exp (6600 * E_b) * (L_sm ^ (2 : ℕ) * (L_cn ^ (3 : ℕ) / (D : ℝ) + L_cn ^ (2 : ℕ))) by ring]
      have hterm2 : ((R_b : ℝ) ^ (2 : ℕ) + 2) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (2 : ℕ) ≤
          ((R_b : ℝ) ^ (2 : ℕ) + 2) * Real.exp (6600 * E_b) * M_fac := by
        have hle : L_cn ^ (2 : ℕ) ≤ L_cn ^ (3 : ℕ) / (D : ℝ) + L_cn ^ (2 : ℕ) := by linarith [show 0 ≤ L_cn ^ (3 : ℕ) / (D : ℝ) by positivity]
        have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ ((R_b : ℝ) ^ (2 : ℕ) + 2) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ))
        dsimp only [M_fac]; linarith only [hm,
          show ((R_b : ℝ) ^ (2 : ℕ) + 2) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * (L_cn ^ (3 : ℕ) / (D : ℝ) + L_cn ^ (2 : ℕ)) =
            ((R_b : ℝ) ^ (2 : ℕ) + 2) * Real.exp (6600 * E_b) * (L_sm ^ (2 : ℕ) * (L_cn ^ (3 : ℕ) / (D : ℝ) + L_cn ^ (2 : ℕ))) by ring]
      have hadd := mul_le_mul_of_nonneg_right (add_le_add hterm1 hterm2) (by positivity : 0 ≤ (Real.log (H + 2) + C₂) ^ (3 : ℕ))
      dsimp only [A_b, K_b] at hadd ⊢
      linarith only [hLsm_le, hadd,
        show (4 * Real.exp (6600 * E_b) * M_fac + ((R_b : ℝ) ^ (2 : ℕ) + 2) * Real.exp (6600 * E_b) * M_fac) *
            (Real.log (H + 2) + C₂) ^ (3 : ℕ) =
          (((R_b : ℝ) ^ (2 : ℕ) + 6) * Real.exp (6600 * E_b) * M_fac) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) by ring]
    have hlogc_le_rhs : Real.log (c : ℝ) ≤ A_b * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
      linarith only [hdecomp, hcone_sum, hrem_sum, hsum_comb]
    exact max_le (by nlinarith only [hAb_ge2, hU3_ge1]) hlogc_le_rhs
  have hboot := universal_log_cube_bootstrap_m123 (by linarith only [hAb_ge2]) le_rfl (by linarith only [hC₂_ge7]) hH_bd
  -- Factor `log(A_b + 2) + C₂ ≤ (log(K_b + 2) + 2 * L_b + 10) * (log(D + 2) + log(L_sm + 2) + log(L_cn + 2))`!
  have hMfac_le : M_fac ≤ 2 * L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hdiv : L_cn ^ (3 : ℕ) / (D : ℝ) ≤ L_cn ^ (3 : ℕ) := div_le_self (by positivity) hD1
    have hsq : L_cn ^ (2 : ℕ) ≤ L_cn ^ (3 : ℕ) := by nlinarith only [hLcn_ge2]
    have hm := mul_le_mul_of_nonneg_left (show L_cn ^ (3 : ℕ) / (D : ℝ) + L_cn ^ (2 : ℕ) ≤ 2 * L_cn ^ (3 : ℕ) by linarith only [hdiv, hsq]) (sq_nonneg L_sm)
    dsimp only [M_fac]; linarith only [hm]
  have hlogAb : Real.log (1 * A_b + 2) ≤ Real.log (K_b + 2) + 2 * Real.log (L_sm + 2) + 3 * Real.log (L_cn + 2) + 2 := by
    rw [one_mul]
    have harg : A_b + 2 ≤ 3 * (K_b + 2) * (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (3 : ℕ) := by
      have h1 : L_sm ^ (2 : ℕ) ≤ (L_sm + 2) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hLsm_ge1]) (by linarith only [hLsm_ge1]) 2
      have h2 : L_cn ^ (3 : ℕ) ≤ (L_cn + 2) ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith only [hLcn_ge2]) (by linarith only [hLcn_ge2]) 3
      have h12 : L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) ≤ (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (3 : ℕ) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have hprod_ge1 : 1 ≤ (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (3 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hLsm_ge1])) (one_le_pow₀ (by linarith only [hLcn_ge2]))
      have hA1 : A_b ≤ 2 * K_b * ((L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (3 : ℕ)) := by
        have hM2 : M_fac ≤ 2 * ((L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (3 : ℕ)) := by linarith only [hMfac_le, h12]
        have hm := mul_le_mul_of_nonneg_left hM2 (by linarith only [hKb_ge6] : 0 ≤ K_b)
        dsimp only [A_b]; linarith only [hm]
      nlinarith only [hA1, hKb_ge6, hprod_ge1]
    have hlog := Real.log_le_log (by linarith only [hAb_ge2]) harg
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
      have h3e : (3 : ℝ) ≤ Real.exp 2 := by
        have h1 := Real.add_one_le_exp (1 : ℝ)
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [h1, h2]
      have h := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at h
    linarith only [hlog, hlog3]
  set S_log : ℝ := Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (L_cn + 2)
  have hSlog_ge1 : 1 ≤ S_log := by
    have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have : 0 ≤ Real.log (L_cn + 2) := Real.log_nonneg (by linarith only [hLcn_ge2])
    dsimp only [S_log]; linarith only [hLD_ge1, ‹0 ≤ Real.log (L_sm + 2)›, ‹0 ≤ Real.log (L_cn + 2)›]
  have hU_fac : Real.log (1 * A_b + 2) + C₂ ≤ (Real.log (K_b + 2) + 2 * L_b + 10) * S_log := by
    have hlogK_nn : 0 ≤ Real.log (K_b + 2) := Real.log_nonneg (by linarith only [hKb_ge6])
    have hlogLsm_nn : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have hlogLcn_nn : 0 ≤ Real.log (L_cn + 2) := Real.log_nonneg (by linarith only [hLcn_ge2])
    dsimp only [C₂, S_log] at hlogAb ⊢
    nlinarith only [hlogAb, hlogK_nn, hlogLsm_nn, hlogLcn_nn, hL3, hLD_ge1]
  have hU3 : (Real.log (1 * A_b + 2) + C₂) ^ (3 : ℕ) ≤
      (Real.log (K_b + 2) + 2 * L_b + 10) ^ (3 : ℕ) * S_log ^ (3 : ℕ) := by
    have hnn : 0 ≤ Real.log (1 * A_b + 2) + C₂ := by
      have : 0 ≤ Real.log (1 * A_b + 2) := Real.log_nonneg (by linarith only [hAb_ge2])
      linarith only [this, hC₂_ge7]
    have h := pow_le_pow_left₀ hnn hU_fac 3
    rwa [mul_pow] at h
  have hfin := le_trans hlogc_le_H (le_trans hboot (mul_le_mul_of_nonneg_left hU3 (by positivity)))
  dsimp only [C_big, A_b, M_fac, S_log] at hfin ⊢
  linarith only [hfin,
    show (2 : ℝ) ^ (20 : ℕ) * (K_b * (L_sm ^ (2 : ℕ) * (L_cn ^ (3 : ℕ) / (D : ℝ) + L_cn ^ (2 : ℕ)))) *
        ((Real.log (K_b + 2) + 2 * L_b + 10) ^ (3 : ℕ) *
          (Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (L_cn + 2)) ^ (3 : ℕ)) =
      (2 : ℝ) ^ (20 : ℕ) * K_b * (Real.log (K_b + 2) + 2 * L_b + 10) ^ (3 : ℕ) *
        L_sm ^ (2 : ℕ) * (L_cn ^ (3 : ℕ) / (D : ℝ) + L_cn ^ (2 : ℕ)) *
        (Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (L_cn + 2)) ^ (3 : ℕ) by ring]

set_option maxHeartbeats 800000 in
/-- **주정리 123.4 (`unconditional_pure_polylog_rational_cone_abc`)**:
**무지수 순수 다항로그 유리원뿔 `abc` 돌파!**
절대 상수 $C_0 > 0$가 존재하여, 임의의 $D \ge 1, N \in \mathbb{N}$, 임의의 $S_{\mathrm{small}}$, 서로소 $a + b = c$에서
$S_{\mathrm{small}}$ 바깥의 **모든** 소인수가 $(D, N)$-유리원뿔 $\left\{\frac{1}{D} e_2, \dots, \frac{N}{D} e_2\right\}$에 속하면
(즉 `coneRemRad S_small D N e2 (a * b * c) = 1`),
소인수 개수 $\omega(abc) \to \infty$에 완전히 무관한 **순수 다항로그 상계**:
$$\log c \le C_0 \cdot \left(L_{\mathrm{sm}} + \frac{L_{\mathrm{sm}}^2 \cdot L_{\mathrm{cn}}^3}{D}\right) \cdot \left(\log(D + 2) + \log(L_{\mathrm{sm}} + 2) + \log(L_{\mathrm{cn}} + 2)\right)^3!$$ -/
theorem unconditional_pure_polylog_rational_cone_abc :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (D N a b c : ℕ) (S_small : Finset ℕ),
        1 ≤ D → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        coneRemRad S_small D N ((a * b * c).factorization 2) (a * b * c) = 1 →
        let L_sm : ℝ := Real.log ((coneSmallPart S_small (a * b * c) : ℝ) + 2)
        let L_cn : ℝ := (N : ℝ) * Real.log ((rad (a * b * c) : ℝ) + 2) + 2
        Real.log (c : ℝ) ≤
          C₀ * (L_sm + L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) / (D : ℝ)) *
            (Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (L_cn + 2)) ^ (3 : ℕ) := by
  set R_b : ℕ := 21
  have hL3 : 3 ≤ Real.log (R_b : ℝ) := by
    have he3 : Real.exp 3 ≤ (21 : ℝ) := by
      have h1 : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
      have h2 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
      have h3 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 3
      linarith only [h2, h3, show (2.72 : ℝ) ^ (3 : ℕ) ≤ 21 by norm_num]
    have h4 := Real.log_le_log (Real.exp_pos 3) he3
    rwa [Real.log_exp] at h4
  set L_b : ℝ := Real.log (R_b : ℝ)
  set E_b : ℝ := L_b * log3R (R_b : ℝ) / log2R (R_b : ℝ)
  set K_b : ℝ := 5 * Real.exp (6600 * E_b)
  have hEb_nn : 0 ≤ E_b := by
    have := log2R_gt_one_m123 (R_b : ℝ); have := log3R_gt_one_m123 (R_b : ℝ); positivity
  have hKb_ge5 : 5 ≤ K_b := by
    have h1 : 1 ≤ Real.exp (6600 * E_b) := Real.one_le_exp (by positivity)
    dsimp only [K_b]; linarith only [h1]
  set C₀ : ℝ := (2 : ℝ) ^ (20 : ℕ) * K_b * (Real.log (K_b + 2) + L_b + 10) ^ (3 : ℕ)
  have hC₀_pos : 0 < C₀ := by
    have : 0 ≤ Real.log (K_b + 2) := Real.log_nonneg (by linarith only [hKb_ge5])
    positivity
  refine ⟨C₀, hC₀_pos, fun D N a b c S_small hD ha hb hcop habc hrem1 => ?_⟩
  intro L_sm L_cn
  set e2 : ℕ := (a * b * c).factorization 2
  set M_sm : ℕ := coneSmallPart S_small (a * b * c)
  set R : ℕ := rad (a * b * c)
  have hMsm_pos : 1 ≤ M_sm := coneSmallPart_pos S_small (a * b * c)
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m123 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hLcn_ge2 : 2 ≤ L_cn := by
    have hnn : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) :=
      mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m123 (Nat.cast_nonneg R))
    dsimp only [L_cn]; linarith only [hnn]
  have hLD_ge1 : 1 ≤ Real.log ((D : ℝ) + 2) :=
    le_trans log_three_ge_one_m123 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ D + 2)))
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  set H : ℝ := max 2 (Real.log (c : ℝ))
  have hH_ge2 : 2 ≤ H := le_max_left 2 _
  have hlogc_le_H : Real.log (c : ℝ) ≤ H := le_max_right 2 _
  -- `coneRemRad = 1` implies `coneRemPrimes = ∅`!
  have hPrem_empty : coneRemPrimes S_small D N e2 (a * b * c) = ∅ := by
    by_contra hne
    obtain ⟨p, hp⟩ := Finset.ne_empty_iff_nonempty.mp hne
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hdvd : p ∣ coneRemRad S_small D N e2 (a * b * c) := Finset.dvd_prod_of_mem id hp
    rw [hrem1] at hdvd
    exact hpr.not_dvd_one hdvd
  have hdecomp := logc_cone_three_way_decomp (S_small := S_small) (D := D) (N := N) (e0 := e2) ha hb habc
  rw [hPrem_empty, Finset.sum_empty, add_zero] at hdecomp
  set C₂ : ℝ := 2 + L_b + Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (L_cn + 2)
  have hC₂_ge5 : 5 ≤ C₂ := by
    have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have : 0 ≤ Real.log (L_cn + 2) := Real.log_nonneg (by linarith only [hLcn_ge2])
    dsimp only [C₂]; linarith only [hL3, hLD_ge1, ‹0 ≤ Real.log (L_sm + 2)›, ‹0 ≤ Real.log (L_cn + 2)›]
  have hlogH_nn : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_ge2])
  have hcone_sum : ∑ p ∈ conePrimes S_small D N e2 (a * b * c),
        ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
      (4 / (D : ℝ)) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) *
        (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
    have hcs := c_exp_cone_sum_subpoly (S_small := S_small) (D := D) (N := N) (R_rem := R_b) (M_sm := M_sm) (R := R)
      hD ha hb hcop habc hL3 (by omega : coneRemRad S_small D N e2 (a * b * c) ≤ R_b) le_rfl le_rfl
    dsimp only at hcs
    have hLcn_add2 : (N : ℝ) * Real.log ((R : ℝ) + 2) + 4 = L_cn + 2 := by dsimp only [L_cn]; ring
    rw [hLcn_add2] at hcs
    have heq : 2 + L_b + Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (L_cn + 2) + Real.log (H + 2) =
        Real.log (H + 2) + C₂ := by dsimp only [C₂]; ring
    rwa [heq] at hcs
  set M_fac : ℝ := L_sm + L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) / (D : ℝ)
  set A_b : ℝ := K_b * M_fac
  have hMfac_ge1 : 1 ≤ M_fac := by
    have : 0 ≤ L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) / (D : ℝ) := by positivity
    dsimp only [M_fac]; linarith only [hLsm_ge1, this]
  have hAb_ge5 : 5 ≤ A_b := by dsimp only [A_b]; nlinarith only [hKb_ge5, hMfac_ge1]
  have hU3_ge1 : 1 ≤ (Real.log (H + 2) + C₂) ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hlogH_nn, hC₂_ge5])
  have hH_bd : H ≤ A_b * (Real.log (1 * H + 2) + C₂) ^ (3 : ℕ) := by
    rw [one_mul]
    have hexp_ge1 : 1 ≤ Real.exp (6600 * E_b) := Real.one_le_exp (by positivity)
    have hLsm_le : L_sm ≤ Real.exp (6600 * E_b) * M_fac * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
      have h1 : L_sm ≤ M_fac := by
        have : 0 ≤ L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) / (D : ℝ) := by positivity
        dsimp only [M_fac]; linarith only [this]
      have h2 := mul_le_mul hexp_ge1 h1 (by linarith only [hLsm_ge1]) (by positivity)
      have h3 := mul_le_mul h2 hU3_ge1 (by norm_num) (by positivity)
      linarith only [h3]
    have hcone_le : (4 / (D : ℝ)) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) *
        (Real.log (H + 2) + C₂) ^ (3 : ℕ) ≤
        4 * Real.exp (6600 * E_b) * M_fac * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
      have h1 : L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) / (D : ℝ) ≤ M_fac := by dsimp only [M_fac]; linarith only [hLsm_ge1]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * Real.exp (6600 * E_b))
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (Real.log (H + 2) + C₂) ^ (3 : ℕ))
      linarith only [h3,
        show (4 / (D : ℝ)) * Real.exp (6600 * E_b) * L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) =
          (4 * Real.exp (6600 * E_b) * (L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) / (D : ℝ))) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) by ring]
    have hlogc_le_rhs : Real.log (c : ℝ) ≤ A_b * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
      dsimp only [A_b, K_b]
      linarith only [hdecomp, hcone_sum, hLsm_le, hcone_le,
        show (5 * Real.exp (6600 * E_b) * M_fac) * (Real.log (H + 2) + C₂) ^ (3 : ℕ) =
          Real.exp (6600 * E_b) * M_fac * (Real.log (H + 2) + C₂) ^ (3 : ℕ) +
          4 * Real.exp (6600 * E_b) * M_fac * (Real.log (H + 2) + C₂) ^ (3 : ℕ) by ring]
    exact max_le (by nlinarith only [hAb_ge5, hU3_ge1]) hlogc_le_rhs
  have hboot := universal_log_cube_bootstrap_m123 (by linarith only [hAb_ge5]) le_rfl (by linarith only [hC₂_ge5]) hH_bd
  have hMfac_le : M_fac ≤ 2 * L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have h1 : L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) / (D : ℝ) ≤ L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) :=
      div_le_self (by positivity) hD1
    have h2 : L_sm ≤ L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) := by
      have ha : L_sm ≤ L_sm ^ (2 : ℕ) := by nlinarith only [hLsm_ge1]
      have hb : 1 ≤ L_cn ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hLcn_ge2])
      nlinarith only [ha, hb, hLsm_ge1]
    dsimp only [M_fac]; linarith only [h1, h2]
  have hlogAb : Real.log (1 * A_b + 2) ≤ Real.log (K_b + 2) + 2 * Real.log (L_sm + 2) + 3 * Real.log (L_cn + 2) + 2 := by
    rw [one_mul]
    have harg : A_b + 2 ≤ 3 * (K_b + 2) * (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (3 : ℕ) := by
      have h1 : L_sm ^ (2 : ℕ) ≤ (L_sm + 2) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hLsm_ge1]) (by linarith only [hLsm_ge1]) 2
      have h2 : L_cn ^ (3 : ℕ) ≤ (L_cn + 2) ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith only [hLcn_ge2]) (by linarith only [hLcn_ge2]) 3
      have h12 : L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) ≤ (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (3 : ℕ) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have hprod_ge1 : 1 ≤ (L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (3 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hLsm_ge1])) (one_le_pow₀ (by linarith only [hLcn_ge2]))
      have hA1 : A_b ≤ 2 * K_b * ((L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (3 : ℕ)) := by
        have hM2 : M_fac ≤ 2 * ((L_sm + 2) ^ (2 : ℕ) * (L_cn + 2) ^ (3 : ℕ)) := by linarith only [hMfac_le, h12]
        have hm := mul_le_mul_of_nonneg_left hM2 (by linarith only [hKb_ge5] : 0 ≤ K_b)
        dsimp only [A_b]; linarith only [hm]
      nlinarith only [hA1, hKb_ge5, hprod_ge1]
    have hlog := Real.log_le_log (by linarith only [hAb_ge5]) harg
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
      have h3e : (3 : ℝ) ≤ Real.exp 2 := by
        have h1 := Real.add_one_le_exp (1 : ℝ)
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [h1, h2]
      have h := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at h
    linarith only [hlog, hlog3]
  set S_log : ℝ := Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (L_cn + 2)
  have hU_fac : Real.log (1 * A_b + 2) + C₂ ≤ (Real.log (K_b + 2) + L_b + 10) * S_log := by
    have hlogK_nn : 0 ≤ Real.log (K_b + 2) := Real.log_nonneg (by linarith only [hKb_ge5])
    have hlogLsm_nn : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have hlogLcn_nn : 0 ≤ Real.log (L_cn + 2) := Real.log_nonneg (by linarith only [hLcn_ge2])
    dsimp only [C₂, S_log] at hlogAb ⊢
    nlinarith only [hlogAb, hlogK_nn, hlogLsm_nn, hlogLcn_nn, hL3, hLD_ge1]
  have hU3 : (Real.log (1 * A_b + 2) + C₂) ^ (3 : ℕ) ≤
      (Real.log (K_b + 2) + L_b + 10) ^ (3 : ℕ) * S_log ^ (3 : ℕ) := by
    have hnn : 0 ≤ Real.log (1 * A_b + 2) + C₂ := by
      have : 0 ≤ Real.log (1 * A_b + 2) := Real.log_nonneg (by linarith only [hAb_ge5])
      linarith only [this, hC₂_ge5]
    have h := pow_le_pow_left₀ hnn hU_fac 3
    rwa [mul_pow] at h
  have hfin := le_trans hlogc_le_H (le_trans hboot (mul_le_mul_of_nonneg_left hU3 (by positivity)))
  dsimp only [C₀, A_b, M_fac, S_log] at hfin ⊢
  linarith only [hfin,
    show (2 : ℝ) ^ (20 : ℕ) * (K_b * (L_sm + L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) / (D : ℝ))) *
        ((Real.log (K_b + 2) + L_b + 10) ^ (3 : ℕ) *
          (Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (L_cn + 2)) ^ (3 : ℕ)) =
      (2 : ℝ) ^ (20 : ℕ) * K_b * (Real.log (K_b + 2) + L_b + 10) ^ (3 : ℕ) *
        (L_sm + L_sm ^ (2 : ℕ) * L_cn ^ (3 : ℕ) / (D : ℝ)) *
        (Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (L_cn + 2)) ^ (3 : ℕ) by ring]

end BoundedConeRemAndPurePolylog

/-! ## Section 4: 전역 초다항식 $(D, N)$-유리원뿔 + 임의 분할 주정리 및 폭발적 따름정리 -/

section GlobalRationalConeSharpAbc

set_option maxHeartbeats 2400000 in
/-- **주정리 123.5 (`unconditional_global_rational_cone_split_sharp_subpoly_abc`)**:
**전역 초다항식 $(D, N)$-유리원뿔 + 임의 분할 3중 무비용 흡수 주정리!**
절대 상수 $C > 0$가 존재하여, **모든** $D \ge 1, N \in \mathbb{N}$, **모든** 서로소 $a + b = c$, **모든** 소인수 부분집합 $S_{\mathrm{small}}$에 대해:
$$\log c \le \exp\!\left(C \log(R_{\mathrm{rem}} + 2)\frac{(\log_3(R_{\mathrm{rem}} + 2))^3}{\log_2(R_{\mathrm{rem}} + 2)}\right) \cdot A_{\mathrm{sm}}^3 \cdot A_{\mathrm{cone}}^6 \cdot A_D^6,$$
여기서 $\log(M_{\mathrm{small}} + 2),\, N \log(R + 2) + 2,\, \log(D + 2) \le \mathrm{smallPartBudget}(R_{\mathrm{rem}})$이면
세 초과 인자 $A_{\mathrm{sm}} = A_{\mathrm{cone}} = A_D = 1$ (**100% 무비용 흡수**)! -/
theorem unconditional_global_rational_cone_split_sharp_subpoly_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D N a b c : ℕ) (S_small : Finset ℕ),
        1 ≤ D → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let e2 : ℕ := (a * b * c).factorization 2
        let R_rem : ℕ := coneRemRad S_small D N e2 (a * b * c)
        let M_sm : ℕ := coneSmallPart S_small (a * b * c)
        let R : ℕ := rad (a * b * c)
        Real.log (c : ℝ) ≤
          Real.exp (C * Real.log ((R_rem : ℝ) + 2) *
              ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
            (excessSmallLog M_sm R_rem) ^ (3 : ℕ) *
            (excessConeLog N R R_rem) ^ (6 : ℕ) *
            (excessDenomLog D R_rem) ^ (6 : ℕ) := by
  set R_thresh : ℕ := ⌈Real.exp (Real.exp ((10 : ℝ) ^ 40))⌉₊
  obtain ⟨C_sm, hCsm_pos, hCsm⟩ := unconditional_polylog_abc_of_bounded_cone_rem_radical R_thresh
  set B_cap : ℝ := ((R_thresh : ℝ) + 2) ^ ((1 : ℝ) / 16)
  have hBcap_ge1 : 1 ≤ B_cap := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) R_thresh]) (by norm_num)
  set c_floor : ℝ := 1 / log2R ((R_thresh : ℝ) + 2)
  have hcfloor_pos : 0 < c_floor := div_pos one_pos (lt_trans zero_lt_one (log2R_gt_one_m123 _))
  set C_small_exp : ℝ := (Real.log (C_sm * 2 * 27 * 81 * 81 * B_cap ^ (10 : ℕ) + 2)) / c_floor + 1
  set C_glob : ℝ := max (10000000 : ℝ) C_small_exp
  have hCglob_pos : 0 < C_glob := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C_glob, hCglob_pos, fun D N a b c S_small hD ha hb hcop habc => ?_⟩
  intro e2 R_rem M_sm R
  set A_sm : ℝ := excessSmallLog M_sm R_rem
  set A_cn : ℝ := excessConeLog N R R_rem
  set A_D : ℝ := excessDenomLog D R_rem
  have hRrem_pos_nat : 1 ≤ R_rem := coneRemRad_pos S_small D N e2 (a * b * c)
  have hAsm_ge1 : 1 ≤ A_sm := excessSmallLog_ge_one M_sm R_rem
  have hAcn_ge1 : 1 ≤ A_cn := excessConeLog_ge_one N R R_rem
  have hAD_ge1 : 1 ≤ A_D := excessDenomLog_ge_one D R_rem
  set L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
  set L_cn : ℝ := (N : ℝ) * Real.log ((R : ℝ) + 2) + 2
  set L_D : ℝ := Real.log ((D : ℝ) + 2)
  have hMsm_pos : 1 ≤ M_sm := coneSmallPart_pos S_small (a * b * c)
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m123 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hLcn_ge2 : 2 ≤ L_cn := by
    have hnn : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) :=
      mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m123 (Nat.cast_nonneg R))
    dsimp only [L_cn]; linarith only [hnn]
  have hLD_ge1 : 1 ≤ L_D :=
    le_trans log_three_ge_one_m123 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ D + 2)))
  by_cases hsmall : R_rem ≤ R_thresh
  · -- Small regime: `R_rem ≤ R_thresh`!
    have hbd := hCsm D N a b c S_small hD ha hb hcop habc hsmall
    dsimp only at hbd
    -- Bound `(L_cn^3 / D + L_cn^2) ≤ 2 * L_cn^3` and `(L_D + log(L_sm+2) + log(L_cn+2))^3 ≤ 27 * 81 * 81 * L_D^3 * L_sm * L_cn`!
    have hfac1 : L_cn ^ (3 : ℕ) / (D : ℝ) + L_cn ^ (2 : ℕ) ≤ 2 * L_cn ^ (3 : ℕ) := by
      have h1 : L_cn ^ (3 : ℕ) / (D : ℝ) ≤ L_cn ^ (3 : ℕ) := div_le_self (by positivity) (by exact_mod_cast hD)
      have h2 : L_cn ^ (2 : ℕ) ≤ L_cn ^ (3 : ℕ) := by nlinarith only [hLcn_ge2]
      linarith only [h1, h2]
    have hfac2 : (L_D + Real.log (L_sm + 2) + Real.log (L_cn + 2)) ^ (3 : ℕ) ≤
        27 * 81 * 81 * L_D ^ (3 : ℕ) * L_sm * L_cn := by
      have ha1 : L_D + Real.log (L_sm + 2) + Real.log (L_cn + 2) ≤
          3 * L_D * (Real.log (L_sm + 2) + 1) * (Real.log (L_cn + 2) + 1) := by
        have h1 : 1 ≤ Real.log (L_sm + 2) + 1 := by linarith [Real.log_nonneg (by linarith only [hLsm_ge1] : 1 ≤ L_sm + 2)]
        have h2 : 1 ≤ Real.log (L_cn + 2) + 1 := by linarith [Real.log_nonneg (by linarith only [hLcn_ge2] : 1 ≤ L_cn + 2)]
        have h12 : 1 ≤ (Real.log (L_sm + 2) + 1) * (Real.log (L_cn + 2) + 1) := one_le_mul_of_one_le_of_one_le h1 h2
        have hp1 : L_D ≤ L_D * (Real.log (L_sm + 2) + 1) * (Real.log (L_cn + 2) + 1) := by
          rw [mul_assoc]; exact le_mul_of_one_le_right (by linarith only [hLD_ge1]) h12
        have hp2 : Real.log (L_sm + 2) ≤ L_D * (Real.log (L_sm + 2) + 1) * (Real.log (L_cn + 2) + 1) := by
          have ha : Real.log (L_sm + 2) ≤ L_D * (Real.log (L_sm + 2) + 1) := by nlinarith only [hLD_ge1, h1]
          exact le_trans ha (le_mul_of_one_le_right (by positivity) h2)
        have hp3 : Real.log (L_cn + 2) ≤ L_D * (Real.log (L_sm + 2) + 1) * (Real.log (L_cn + 2) + 1) := by
          have ha : Real.log (L_cn + 2) ≤ (Real.log (L_sm + 2) + 1) * (Real.log (L_cn + 2) + 1) := by nlinarith only [h1, h2]
          have hb : (Real.log (L_sm + 2) + 1) * (Real.log (L_cn + 2) + 1) ≤
              L_D * ((Real.log (L_sm + 2) + 1) * (Real.log (L_cn + 2) + 1)) :=
            le_mul_of_one_le_left (by positivity) hLD_ge1
          rw [mul_assoc]; exact le_trans ha hb
        linarith only [hp1, hp2, hp3]
      have hnn : 0 ≤ L_D + Real.log (L_sm + 2) + Real.log (L_cn + 2) := by
        have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
        have : 0 ≤ Real.log (L_cn + 2) := Real.log_nonneg (by linarith only [hLcn_ge2])
        linarith only [hLD_ge1, ‹0 ≤ Real.log (L_sm + 2)›, ‹0 ≤ Real.log (L_cn + 2)›]
      have h3 := pow_le_pow_left₀ hnn ha1 3
      rw [mul_pow, mul_pow, mul_pow] at h3
      have hc1 := log_add_two_plus_one_cube_le_m123 hLsm_ge1
      have hc2 := log_add_two_plus_one_cube_le_m123 (by linarith only [hLcn_ge2] : 1 ≤ L_cn)
      have hlogcn_nn : 0 ≤ Real.log (L_cn + 2) + 1 := by
        have : 0 ≤ Real.log (L_cn + 2) := Real.log_nonneg (by linarith only [hLcn_ge2])
        linarith only [this]
      have hprod := mul_le_mul hc1 hc2 (pow_nonneg hlogcn_nn 3) (by positivity)
      have hm := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (3 : ℝ) ^ (3 : ℕ) * L_D ^ (3 : ℕ))
      rw [mul_assoc ((3 : ℝ) ^ (3 : ℕ) * L_D ^ (3 : ℕ))] at h3
      have hfin := le_trans h3 hm
      linarith only [hfin,
        show (3 : ℝ) ^ (3 : ℕ) * L_D ^ (3 : ℕ) * (81 * L_sm * (81 * L_cn)) =
          27 * 81 * 81 * L_D ^ (3 : ℕ) * L_sm * L_cn by ring]
    have hpoly : Real.log (c : ℝ) ≤ C_sm * 2 * 27 * 81 * 81 * L_sm ^ (3 : ℕ) * L_cn ^ (4 : ℕ) * L_D ^ (3 : ℕ) := by
      have h1 := mul_le_mul_of_nonneg_left hfac1 (by positivity : 0 ≤ C_sm * L_sm ^ (2 : ℕ))
      have h2 := mul_le_mul h1 hfac2 (pow_nonneg (by
        have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
        have : 0 ≤ Real.log (L_cn + 2) := Real.log_nonneg (by linarith only [hLcn_ge2])
        linarith only [hLD_ge1, ‹0 ≤ Real.log (L_sm + 2)›, ‹0 ≤ Real.log (L_cn + 2)›]) 3) (by positivity)
      linarith only [hbd, h2,
        show C_sm * L_sm ^ (2 : ℕ) * (2 * L_cn ^ (3 : ℕ)) * (27 * 81 * 81 * L_D ^ (3 : ℕ) * L_sm * L_cn) =
          C_sm * 2 * 27 * 81 * 81 * L_sm ^ (3 : ℕ) * L_cn ^ (4 : ℕ) * L_D ^ (3 : ℕ) by ring]
    have hB_le_cap : smallPartBudget R_rem ≤ B_cap :=
      le_trans (smallPartBudget_le_rpow_sixteenth R_rem)
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : R_rem + 2 ≤ R_thresh + 2)) (by norm_num))
    have hLsm_cap : L_sm ≤ B_cap * A_sm :=
      le_trans (log_small_le_budget_mul_excess M_sm R_rem) (mul_le_mul_of_nonneg_right hB_le_cap (by linarith only [hAsm_ge1]))
    have hLcn_cap : L_cn ≤ B_cap * A_cn :=
      le_trans (cone_log_le_budget_mul_excess N R R_rem) (mul_le_mul_of_nonneg_right hB_le_cap (by linarith only [hAcn_ge1]))
    have hLD_cap : L_D ≤ B_cap * A_D :=
      le_trans (denom_log_le_budget_mul_excess D R_rem) (mul_le_mul_of_nonneg_right hB_le_cap (by linarith only [hAD_ge1]))
    have hLsm3 : L_sm ^ (3 : ℕ) ≤ B_cap ^ (3 : ℕ) * A_sm ^ (3 : ℕ) := by
      have h := pow_le_pow_left₀ (by linarith only [hLsm_ge1]) hLsm_cap 3; rwa [mul_pow] at h
    have hLcn4 : L_cn ^ (4 : ℕ) ≤ B_cap ^ (4 : ℕ) * A_cn ^ (6 : ℕ) := by
      have h := pow_le_pow_left₀ (by linarith only [hLcn_ge2]) hLcn_cap 4
      rw [mul_pow] at h
      exact le_trans h (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hAcn_ge1 (by omega : 4 ≤ 6)) (by positivity))
    have hLD3 : L_D ^ (3 : ℕ) ≤ B_cap ^ (3 : ℕ) * A_D ^ (6 : ℕ) := by
      have h := pow_le_pow_left₀ (by linarith only [hLD_ge1]) hLD_cap 3
      rw [mul_pow] at h
      exact le_trans h (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hAD_ge1 (by omega : 3 ≤ 6)) (by positivity))
    have hprod_cap : L_sm ^ (3 : ℕ) * L_cn ^ (4 : ℕ) * L_D ^ (3 : ℕ) ≤
        B_cap ^ (10 : ℕ) * (A_sm ^ (3 : ℕ) * A_cn ^ (6 : ℕ) * A_D ^ (6 : ℕ)) := by
      have h12 := mul_le_mul hLsm3 hLcn4 (by positivity) (by positivity)
      have h123 := mul_le_mul h12 hLD3 (by positivity) (by positivity)
      linarith only [h123,
        show B_cap ^ (3 : ℕ) * A_sm ^ (3 : ℕ) * (B_cap ^ (4 : ℕ) * A_cn ^ (6 : ℕ)) * (B_cap ^ (3 : ℕ) * A_D ^ (6 : ℕ)) =
          B_cap ^ (10 : ℕ) * (A_sm ^ (3 : ℕ) * A_cn ^ (6 : ℕ) * A_D ^ (6 : ℕ)) by ring]
    have hstep1 : Real.log (c : ℝ) ≤ (C_sm * 2 * 27 * 81 * 81 * B_cap ^ (10 : ℕ)) *
        (A_sm ^ (3 : ℕ) * A_cn ^ (6 : ℕ) * A_D ^ (6 : ℕ)) := by
      have h := mul_le_mul_of_nonneg_left hprod_cap (by positivity : 0 ≤ C_sm * 2 * 27 * 81 * 81)
      linarith only [hpoly, h,
        show C_sm * 2 * 27 * 81 * 81 * L_sm ^ (3 : ℕ) * L_cn ^ (4 : ℕ) * L_D ^ (3 : ℕ) =
          (C_sm * 2 * 27 * 81 * 81) * (L_sm ^ (3 : ℕ) * L_cn ^ (4 : ℕ) * L_D ^ (3 : ℕ)) by ring,
        show C_sm * 2 * 27 * 81 * 81 * (B_cap ^ (10 : ℕ) * (A_sm ^ (3 : ℕ) * A_cn ^ (6 : ℕ) * A_D ^ (6 : ℕ))) =
          (C_sm * 2 * 27 * 81 * 81 * B_cap ^ (10 : ℕ)) * (A_sm ^ (3 : ℕ) * A_cn ^ (6 : ℕ) * A_D ^ (6 : ℕ)) by ring]
    have hfloor : c_floor ≤ Real.log ((R_rem : ℝ) + 2) *
        ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by
      have hlog_ge1 : 1 ≤ Real.log ((R_rem : ℝ) + 2) :=
        le_trans log_three_ge_one_m123 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R_rem + 2)))
      have hL3_ge1 : 1 ≤ (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) := one_le_pow₀ (log3R_gt_one_m123 _).le
      have hL2_le : log2R ((R_rem : ℝ) + 2) ≤ log2R ((R_thresh : ℝ) + 2) :=
        log2R_mono_m123 (by positivity) (by exact_mod_cast (by omega : R_rem + 2 ≤ R_thresh + 2))
      have hdiv_ge : c_floor ≤ (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2) :=
        div_le_div₀ (by positivity) hL3_ge1 (lt_trans zero_lt_one (log2R_gt_one_m123 _)) hL2_le
      exact le_trans hdiv_ge (le_mul_of_one_le_left
        (div_nonneg (pow_nonneg (by linarith only [log3R_gt_one_m123 ((R_rem : ℝ) + 2)]) 3)
          (lt_trans zero_lt_one (log2R_gt_one_m123 _)).le) hlog_ge1)
    have hC_ge : C_small_exp ≤ C_glob := le_max_right _ _
    have hexp_ge : C_sm * 2 * 27 * 81 * 81 * B_cap ^ (10 : ℕ) ≤
        Real.exp (C_glob * Real.log ((R_rem : ℝ) + 2) *
          ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) := by
      have harg_ge : Real.log (C_sm * 2 * 27 * 81 * 81 * B_cap ^ (10 : ℕ) + 2) ≤
          C_glob * Real.log ((R_rem : ℝ) + 2) *
            ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by
        have h1 : Real.log (C_sm * 2 * 27 * 81 * 81 * B_cap ^ (10 : ℕ) + 2) ≤ C_small_exp * c_floor := by
          dsimp only [C_small_exp]
          rw [add_mul, div_mul_cancel₀ _ hcfloor_pos.ne']
          linarith only [hcfloor_pos]
        have h2 := mul_le_mul hC_ge hfloor hcfloor_pos.le hCglob_pos.le
        linarith only [h1, h2,
          show C_glob * (Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) =
            C_glob * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) by ring]
      have h3 := Real.exp_le_exp.mpr harg_ge
      rw [Real.exp_log (by positivity)] at h3
      linarith only [h3]
    have hfin := mul_le_mul_of_nonneg_right hexp_ge (by positivity : 0 ≤ A_sm ^ (3 : ℕ) * A_cn ^ (6 : ℕ) * A_D ^ (6 : ℕ))
    linarith only [hstep1, hfin,
      show Real.exp (C_glob * Real.log ((R_rem : ℝ) + 2) *
          ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
          (A_sm ^ (3 : ℕ) * A_cn ^ (6 : ℕ) * A_D ^ (6 : ℕ)) =
        Real.exp (C_glob * Real.log ((R_rem : ℝ) + 2) *
          ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
          A_sm ^ (3 : ℕ) * A_cn ^ (6 : ℕ) * A_D ^ (6 : ℕ) by ring]
  · -- Large regime: `R_rem > R_thresh`! Invoke `subset_sheared_abc_contradiction` on `P_hi = coneRemPrimes`!
    push Not at hsmall
    have hRrem_gt : Real.exp (Real.exp ((10 : ℝ) ^ 40)) < (R_rem : ℝ) := by
      have h1 : (R_thresh : ℝ) < (R_rem : ℝ) := by exact_mod_cast hsmall
      exact lt_of_le_of_lt (Nat.le_ceil _) h1
    set P_hi : Finset ℕ := coneRemPrimes S_small D N e2 (a * b * c)
    have hPhi_sub : P_hi ⊆ (a * b * c).primeFactors := Finset.filter_subset _ _
    have hR_eq : R_rem = ∏ p ∈ P_hi, p := rfl
    set L : ℝ := Real.log (R_rem : ℝ)
    set L2 : ℝ := log2R (R_rem : ℝ)
    set L3 : ℝ := log3R (R_rem : ℝ)
    set ε : ℝ := 4000000 * (L3 ^ (3 : ℕ) / L2)
    set L_scale : ℝ := A_sm * A_cn ^ (2 : ℕ) * A_D ^ (2 : ℕ)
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
    have hL2_gt1 : 1 < L2 := log2R_gt_one_m123 (R_rem : ℝ)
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
      have h1 : L3 ≤ 4 * L2 ^ ((1 : ℝ) / 4) := by rw [hL3_eq]; exact log_le_four_rpow_quarter_m123 (by linarith only [hL2_ge])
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
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hAsm_ge1 (one_le_pow₀ hAcn_ge1)) (one_le_pow₀ hAD_ge1)
    have hLR_ge_L : L ≤ L_R := le_max_left L L_scale
    have hLR_ge_Lscale : L_scale ≤ L_R := le_max_right L L_scale
    have hLR_ge_exp100 : Real.exp 100 ≤ L_R := le_trans hL_ge_exp100 hLR_ge_L
    have hLR_ge1 : 1 ≤ L_R := le_trans (by linarith only [hL_ge3]) hLR_ge_L
    have hAsm_le_LR : A_sm ≤ L_R :=
      le_trans (le_mul_of_one_le_right (by linarith only [hAsm_ge1]) (one_le_pow₀ hAcn_ge1) |>
        fun h => le_trans h (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hAD_ge1))) hLR_ge_Lscale
    have hAcn_le_LR : A_cn ≤ L_R := by
      have h1 : A_cn ≤ A_cn ^ (2 : ℕ) := by nlinarith only [hAcn_ge1]
      have h2 : A_cn ^ (2 : ℕ) ≤ A_sm * A_cn ^ (2 : ℕ) := le_mul_of_one_le_left (sq_nonneg A_cn) hAsm_ge1
      have h3 : A_sm * A_cn ^ (2 : ℕ) ≤ L_scale := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hAD_ge1)
      exact le_trans h1 (le_trans h2 (le_trans h3 hLR_ge_Lscale))
    have hAD_le_LR : A_D ≤ L_R := by
      have h1 : A_D ≤ A_D ^ (2 : ℕ) := by nlinarith only [hAD_ge1]
      have h2 : 1 ≤ A_sm * A_cn ^ (2 : ℕ) := one_le_mul_of_one_le_of_one_le hAsm_ge1 (one_le_pow₀ hAcn_ge1)
      exact le_trans h1 (le_trans (le_mul_of_one_le_left (sq_nonneg A_D) h2) hLR_ge_Lscale)
    -- Key domination: `A_sm^2 * A_cn^3 * A_D^3 ≤ L_scale^2 ≤ L_R^2`!
    have hA_dom_LR2 : A_sm ^ (2 : ℕ) * A_cn ^ (3 : ℕ) * A_D ^ (3 : ℕ) ≤ L_R ^ (2 : ℕ) := by
      have h1 : A_cn ^ (3 : ℕ) ≤ A_cn ^ (4 : ℕ) := pow_le_pow_right₀ hAcn_ge1 (by omega)
      have h2 : A_D ^ (3 : ℕ) ≤ A_D ^ (4 : ℕ) := pow_le_pow_right₀ hAD_ge1 (by omega)
      have h3 : A_sm ^ (2 : ℕ) * A_cn ^ (3 : ℕ) * A_D ^ (3 : ℕ) ≤ L_scale ^ (2 : ℕ) := by
        have ha := mul_le_mul_of_nonneg_left h1 (sq_nonneg A_sm)
        have hb := mul_le_mul ha h2 (by positivity) (by positivity)
        dsimp only [L_scale]; linarith only [hb,
          show A_sm ^ (2 : ℕ) * A_cn ^ (4 : ℕ) * A_D ^ (4 : ℕ) = (A_sm * A_cn ^ (2 : ℕ) * A_D ^ (2 : ℕ)) ^ (2 : ℕ) by ring]
      exact le_trans h3 (pow_le_pow_left₀ (by positivity) hLR_ge_Lscale 2)
    have hA_dom2_LR2 : A_sm ^ (2 : ℕ) * A_cn ^ (2 : ℕ) * A_D ^ (3 : ℕ) ≤ L_R ^ (2 : ℕ) := by
      have h1 : A_cn ^ (2 : ℕ) ≤ A_cn ^ (3 : ℕ) := pow_le_pow_right₀ hAcn_ge1 (by omega)
      have ha := mul_le_mul_of_nonneg_left h1 (sq_nonneg A_sm)
      have hb := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ A_D ^ (3 : ℕ))
      exact le_trans hb hA_dom_LR2
    have hlogLR_cube : (Real.log (L_R + 2)) ^ (3 : ℕ) ≤ L_R ^ ((1 : ℝ) / 2) :=
      log_cube_le_sqrt_of_ge_exp100_m123 hLR_ge_exp100
    have hBR_sq_le : (Real.log (L_R + 2)) ^ (2 : ℕ) ≤ L_R ^ ((1 : ℝ) / 2) := by
      have hlogLR_ge1 : 1 ≤ Real.log (L_R + 2) :=
        le_trans log_three_ge_one_m123 (Real.log_le_log (by norm_num) (by linarith only [hLR_ge1]))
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
    have hLcn_le_BA : L_cn ≤ (R_rem : ℝ) ^ (ε / 1000000) * A_cn :=
      le_trans (cone_log_le_budget_mul_excess N R R_rem) (mul_le_mul_of_nonneg_right hBsm_le_rpow (by linarith only [hAcn_ge1]))
    have hLD_le_BA : L_D ≤ (R_rem : ℝ) ^ (ε / 1000000) * A_D :=
      le_trans (denom_log_le_budget_mul_excess D R_rem) (mul_le_mul_of_nonneg_right hBsm_le_rpow (by linarith only [hAD_ge1]))
    have hLsm_sq_le : L_sm ^ (2 : ℕ) ≤ (R_rem : ℝ) ^ (ε / 500000) * A_sm ^ (2 : ℕ) := by
      have h := pow_le_pow_left₀ (by linarith only [hLsm_ge1]) hLsm_le_BA 2
      rw [mul_pow, ← Real.rpow_natCast ((R_rem : ℝ) ^ (ε / 1000000)) 2, ← Real.rpow_mul hRrem_pos.le] at h
      have h2 : ε / 1000000 * (2 : ℝ) = ε / 500000 := by ring
      simpa [h2] using h
    have hLcn_sq_le : L_cn ^ (2 : ℕ) ≤ (R_rem : ℝ) ^ (ε / 500000) * A_cn ^ (2 : ℕ) := by
      have h := pow_le_pow_left₀ (by linarith only [hLcn_ge2]) hLcn_le_BA 2
      rw [mul_pow, ← Real.rpow_natCast ((R_rem : ℝ) ^ (ε / 1000000)) 2, ← Real.rpow_mul hRrem_pos.le] at h
      have h2 : ε / 1000000 * (2 : ℝ) = ε / 500000 := by ring
      simpa [h2] using h
    have hLcn_cube_le : L_cn ^ (3 : ℕ) ≤ (R_rem : ℝ) ^ (3 * ε / 1000000) * A_cn ^ (3 : ℕ) := by
      have h := pow_le_pow_left₀ (by linarith only [hLcn_ge2]) hLcn_le_BA 3
      rw [mul_pow, ← Real.rpow_natCast ((R_rem : ℝ) ^ (ε / 1000000)) 3, ← Real.rpow_mul hRrem_pos.le] at h
      have h3 : ε / 1000000 * (3 : ℝ) = 3 * ε / 1000000 := by ring
      simpa [h3] using h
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
      have hL2_le : L2 ≤ 4 * L ^ ((1 : ℝ) / 4) := by rw [hL2_eq]; exact log_le_four_rpow_quarter_m123 (by linarith only [hL_ge3])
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
          obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_m123 hp hdvd
          have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hPhi_sub hq))).mp hqp
          rwa [heq]
        · intro hp
          exact ⟨Nat.prime_of_mem_primeFactors (hPhi_sub hp), Finset.dvd_prod_of_mem id hp, by omega⟩
      have hrad_eq : rad R_rem = R_rem := by unfold rad; rw [hpf]; rfl
      have hcard := card_primeFactors_le_four_log_div_log2_m123 hL_ge3 (by rw [hrad_eq])
      rw [hpf] at hcard
      exact le_trans hcard (div_le_self (by positivity) hL2_gt1.le)
    -- Step A: Prove `hH_upper : Real.log c ≤ R_rem ^ 7 * L_R ^ 4` purely from `c_exp_cone_sum_subpoly` + `c_exp_padic_per_prime_abc_cone_subpoly`!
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
      have hdecomp := logc_cone_three_way_decomp (S_small := S_small) (D := D) (N := N) (e0 := e2) ha hb habc
      have hr1_le : (R_rem : ℝ) ^ (ε / 1000000) ≤ (R_rem : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (show ε / 1000000 ≤ 1 by linarith only [hε_le])
        rwa [Real.rpow_one] at h
      have hRLR_le_H : (R_rem : ℝ) * L_R + 2 ≤ H := by
        have hR6 : 2 * (R_rem : ℝ) ≤ (R_rem : ℝ) ^ (7 : ℕ) := by
          have hR5 : 1 ≤ (R_rem : ℝ) ^ (5 : ℕ) := one_le_pow₀ (by linarith only [hRrem_ge2])
          have hmul : 2 * (R_rem : ℝ) ≤ (R_rem : ℝ) ^ (2 : ℕ) := by nlinarith only [hRrem_ge2]
          have hmul2 := mul_le_mul_of_nonneg_left hR5 (sq_nonneg (R_rem : ℝ))
          linarith only [hmul, hmul2, show (R_rem : ℝ) ^ (2 : ℕ) * (R_rem : ℝ) ^ (5 : ℕ) = (R_rem : ℝ) ^ (7 : ℕ) by ring]
        have hL4 : L_R ≤ L_R ^ (4 : ℕ) := le_self_pow₀ hLR_ge1 (by omega)
        nlinarith only [hR6, hL4, hRrem_ge2, hLR_ge1, hH_ge_big]
      -- Universal `U_w^3 ≤ 75^3 * R_rem^(3 ε / 1000000) * H^(1/4) * A_D^3` for any `0 ≤ extra ≤ 2 * L`!
      have hUw3_H : ∀ extra : ℝ, 0 ≤ extra → extra ≤ 2 * L →
          (extra + L + L_D + Real.log (L_sm + 2) + Real.log (L_cn + 2) + Real.log (max 2 H + 2)) ^ (3 : ℕ) ≤
            (75 : ℝ) ^ (3 : ℕ) * (R_rem : ℝ) ^ (3 * ε / 1000000) * H ^ ((1 : ℝ) / 4) * A_D ^ (3 : ℕ) := fun extra he0 he2L => by
        have hL_le_logH : L ≤ Real.log H := by
          have h1 : (R_rem : ℝ) ≤ H := by nlinarith only [hRLR_le_H, hLR_ge1, hRrem_ge2]
          exact Real.log_le_log hRrem_pos h1
        have hlogLsm : Real.log (L_sm + 2) ≤ Real.log H := by
          have h1 : L_sm + 2 ≤ H := by
            have ha1 := le_trans hLsm_le_BA (mul_le_mul hr1_le hAsm_le_LR (by positivity) (by positivity))
            linarith only [ha1, hRLR_le_H]
          exact Real.log_le_log (by linarith only [hLsm_ge1]) h1
        have hlogLcn : Real.log (L_cn + 2) ≤ Real.log H := by
          have h1 : L_cn + 2 ≤ H := by
            have ha1 := le_trans hLcn_le_BA (mul_le_mul hr1_le hAcn_le_LR (by positivity) (by positivity))
            linarith only [ha1, hRLR_le_H]
          exact Real.log_le_log (by linarith only [hLcn_ge2]) h1
        have hlogH2 : Real.log (max 2 H + 2) ≤ Real.log H + 1 := by
          rw [max_eq_right hH_ge2]
          have h := Real.log_le_log (by positivity) (show H + 2 ≤ 2 * H by linarith only [hH_ge2])
          rw [Real.log_mul (by norm_num) hH_pos.ne'] at h
          linarith only [h, log_two_le_one_m123]
        have hlogH_rpow : Real.log H ≤ 12 * H ^ ((1 : ℝ) / 12) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hH_pos ((1 : ℝ) / 12))
          rw [Real.log_rpow hH_pos] at h; linarith only [h]
        have hH12_ge1 : 1 ≤ H ^ ((1 : ℝ) / 12) := Real.one_le_rpow (by linarith only [hH_ge2]) (by norm_num)
        have hRe_ge1 : 1 ≤ (R_rem : ℝ) ^ (ε / 1000000) := Real.one_le_rpow (by linarith only [hRrem_ge2]) (by positivity)
        have hsum1 : extra + L + Real.log (L_sm + 2) + Real.log (L_cn + 2) + Real.log (max 2 H + 2) ≤
            73 * ((R_rem : ℝ) ^ (ε / 1000000) * H ^ ((1 : ℝ) / 12) * A_D) := by
          have h0 : extra + L + Real.log (L_sm + 2) + Real.log (L_cn + 2) + Real.log (max 2 H + 2) ≤ 73 * H ^ ((1 : ℝ) / 12) := by
            linarith only [he2L, hL_le_logH, hlogLsm, hlogLcn, hlogH2, hlogH_rpow, hH12_ge1]
          have hprod_ge : H ^ ((1 : ℝ) / 12) ≤ (R_rem : ℝ) ^ (ε / 1000000) * H ^ ((1 : ℝ) / 12) * A_D := by
            have ha := le_mul_of_one_le_left (by positivity : 0 ≤ H ^ ((1 : ℝ) / 12)) hRe_ge1
            exact le_trans ha (le_mul_of_one_le_right (by positivity) hAD_ge1)
          linarith only [h0, hprod_ge]
        have hLD_prod : L_D ≤ (R_rem : ℝ) ^ (ε / 1000000) * H ^ ((1 : ℝ) / 12) * A_D := by
          have hm := mul_le_mul_of_nonneg_left hH12_ge1 (by positivity : 0 ≤ (R_rem : ℝ) ^ (ε / 1000000))
          have hm2 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ A_D)
          linarith only [hLD_le_BA, hm2]
        have htot : extra + L + L_D + Real.log (L_sm + 2) + Real.log (L_cn + 2) + Real.log (max 2 H + 2) ≤
            75 * ((R_rem : ℝ) ^ (ε / 1000000) * H ^ ((1 : ℝ) / 12) * A_D) := by
          have : 0 ≤ (R_rem : ℝ) ^ (ε / 1000000) * H ^ ((1 : ℝ) / 12) * A_D := by positivity
          linarith only [hsum1, hLD_prod, this]
        have hnn : 0 ≤ extra + L + L_D + Real.log (L_sm + 2) + Real.log (L_cn + 2) + Real.log (max 2 H + 2) := by
          have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
          have : 0 ≤ Real.log (L_cn + 2) := Real.log_nonneg (by linarith only [hLcn_ge2])
          have : 0 ≤ Real.log (max 2 H + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) H])
          linarith only [he0, hL_pos, hLD_ge1, ‹0 ≤ Real.log (L_sm + 2)›, ‹0 ≤ Real.log (L_cn + 2)›, ‹0 ≤ Real.log (max 2 H + 2)›]
        have h3 := pow_le_pow_left₀ hnn htot 3
        rw [mul_pow, mul_pow, mul_pow,
            ← Real.rpow_natCast ((R_rem : ℝ) ^ (ε / 1000000)) 3, ← Real.rpow_mul hRrem_pos.le,
            ← Real.rpow_natCast (H ^ ((1 : ℝ) / 12)) 3, ← Real.rpow_mul hH_pos.le] at h3
        have he1 : ε / 1000000 * (3 : ℝ) = 3 * ε / 1000000 := by ring
        have he2 : ((1 : ℝ) / 12) * (3 : ℝ) = (1 : ℝ) / 4 := by norm_num
        rw [Nat.cast_ofNat, he1, he2] at h3
        linarith only [h3,
          show (75 : ℝ) ^ (3 : ℕ) * ((R_rem : ℝ) ^ (3 * ε / 1000000) * H ^ ((1 : ℝ) / 4) * A_D ^ (3 : ℕ)) =
            (75 : ℝ) ^ (3 : ℕ) * (R_rem : ℝ) ^ (3 * ε / 1000000) * H ^ ((1 : ℝ) / 4) * A_D ^ (3 : ℕ) by ring]
      have hC75_le : 4 * (75 : ℝ) ^ (3 : ℕ) * L ≤ (R_rem : ℝ) := by
        have hconst_le : 8 * (75 : ℝ) ^ (3 : ℕ) ≤ (R_rem : ℝ) ^ ((1 : ℝ) / 2) := by
          have hsq : (8 * (75 : ℝ) ^ (3 : ℕ)) ^ (2 : ℕ) ≤ (R_rem : ℝ) := by
            have h1 : (8 * (75 : ℝ) ^ (3 : ℕ)) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
            have h2 : (2 : ℝ) ^ (100 : ℕ) ≤ Real.exp 100 := by
              have ha : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
              calc (2 : ℝ) ^ (100 : ℕ) ≤ (Real.exp 1) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) ha 100
                _ = Real.exp 100 := by rw [← Real.exp_natCast_mul]; norm_num
            have h3 : Real.exp 100 ≤ L := hL_ge_exp100
            have h4 : L ≤ (R_rem : ℝ) := by linarith only [Real.log_le_sub_one_of_pos hRrem_pos]
            linarith only [h1, h2, h3, h4]
          have h := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
          rw [← Real.rpow_natCast (8 * (75 : ℝ) ^ (3 : ℕ)) 2, ← Real.rpow_mul (by positivity)] at h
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
        have h1 : L_sm ≤ (R_rem : ℝ) * L_R := le_trans hLsm_le_BA (mul_le_mul hr1_le hAsm_le_LR (by positivity) (by positivity))
        have hR : (R_rem : ℝ) ≤ (R_rem : ℝ) ^ (3 : ℕ) := le_self_pow₀ (by linarith only [hRrem_ge2]) (by omega)
        have hL2' : L_R ≤ L_R ^ (2 : ℕ) := by nlinarith only [hLR_ge1]
        have h2 := mul_le_mul hR hL2' (by positivity) (by positivity)
        exact le_trans h1 (le_trans h2 (le_mul_of_one_le_right (by positivity) hH14_ge1))
      -- Part 2: `conePrimes` sum `≤ R_rem^3 * L_R^2 * H^(1/4)`
      have hpart2 : ∑ p ∈ conePrimes S_small D N e2 (a * b * c),
            ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
          (R_rem : ℝ) ^ (3 : ℕ) * L_R ^ (2 : ℕ) * H ^ ((1 : ℝ) / 4) := by
        have hcs := c_exp_cone_sum_subpoly (S_small := S_small) (D := D) (N := N) (R_rem := R_rem) (M_sm := M_sm) (R := R)
          hD ha hb hcop habc hL_ge3 le_rfl le_rfl le_rfl
        dsimp only at hcs
        have hLcn_add2 : (N : ℝ) * Real.log ((R : ℝ) + 2) + 4 = L_cn + 2 := by dsimp only [L_cn]; ring
        rw [hLcn_add2] at hcs
        have hU3 := hUw3_H 2 (by norm_num) (by linarith only [hL_ge3])
        have h4D : (4 : ℝ) / (D : ℝ) ≤ 4 := div_le_self (by norm_num) (by exact_mod_cast hD)
        have hm1 := mul_le_mul h4D hexp6600_le (Real.exp_pos _).le (by norm_num)
        have hm2 := mul_le_mul hm1 hLsm_sq_le (sq_nonneg _) (by positivity)
        have hm3 := mul_le_mul hm2 hLcn_cube_le (by positivity) (by positivity)
        have hm4 := mul_le_mul hm3 hU3 (by
          have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
          have : 0 ≤ Real.log (L_cn + 2) := Real.log_nonneg (by linarith only [hLcn_ge2])
          have : 0 ≤ Real.log (max 2 H + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) H])
          positivity) (by positivity)
        have hstep := le_trans hcs hm4
        have hr_pow : 4 * (75 : ℝ) ^ (3 : ℕ) * ((R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) *
            (R_rem : ℝ) ^ (3 * ε / 1000000) * (R_rem : ℝ) ^ (3 * ε / 1000000)) ≤ (R_rem : ℝ) ^ (3 : ℕ) := by
          have ha : 4 * (75 : ℝ) ^ (3 : ℕ) ≤ (R_rem : ℝ) := by
            have : 4 * (75 : ℝ) ^ (3 : ℕ) ≤ 4 * (75 : ℝ) ^ (3 : ℕ) * L := by nlinarith only [hL_ge3]
            linarith only [this, hC75_le]
          have hb : (R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) *
              (R_rem : ℝ) ^ (3 * ε / 1000000) * (R_rem : ℝ) ^ (3 * ε / 1000000) ≤ (R_rem : ℝ) ^ (2 : ℕ) := by
            rw [← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos, ← Real.rpow_natCast (R_rem : ℝ) 2]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_le])
          have hc := mul_le_mul ha hb (by positivity) (by positivity)
          linarith only [hc, show (R_rem : ℝ) * (R_rem : ℝ) ^ (2 : ℕ) = (R_rem : ℝ) ^ (3 : ℕ) by ring]
        have hfin := mul_le_mul_of_nonneg_right (mul_le_mul hr_pow hA_dom_LR2 (by positivity) (by positivity))
          (Real.rpow_pos_of_pos hH_pos ((1 : ℝ) / 4)).le
        linarith only [hstep, hfin,
          show 4 * (R_rem : ℝ) ^ (ε / 500) * ((R_rem : ℝ) ^ (ε / 500000) * A_sm ^ (2 : ℕ)) *
              ((R_rem : ℝ) ^ (3 * ε / 1000000) * A_cn ^ (3 : ℕ)) *
              ((75 : ℝ) ^ (3 : ℕ) * (R_rem : ℝ) ^ (3 * ε / 1000000) * H ^ ((1 : ℝ) / 4) * A_D ^ (3 : ℕ)) =
            (4 * (75 : ℝ) ^ (3 : ℕ) * ((R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) *
              (R_rem : ℝ) ^ (3 * ε / 1000000) * (R_rem : ℝ) ^ (3 * ε / 1000000))) *
              (A_sm ^ (2 : ℕ) * A_cn ^ (3 : ℕ) * A_D ^ (3 : ℕ)) * H ^ ((1 : ℝ) / 4) by ring]
      -- Part 3: `P_hi` sum `≤ R_rem^3 * L_R^2 * H^(1/4)`
      have hpart3 : ∑ p ∈ P_hi, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
          (R_rem : ℝ) ^ (3 : ℕ) * L_R ^ (2 : ℕ) * H ^ ((1 : ℝ) / 4) := by
        have hterm : ∀ p ∈ P_hi, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
            (R_rem : ℝ) * (R_rem : ℝ) ^ (ε / 500) * ((R_rem : ℝ) ^ (ε / 500000) * A_sm ^ (2 : ℕ)) *
              ((R_rem : ℝ) ^ (ε / 500000) * A_cn ^ (2 : ℕ)) *
              ((75 : ℝ) ^ (3 : ℕ) * (R_rem : ℝ) ^ (3 * ε / 1000000) * H ^ ((1 : ℝ) / 4) * A_D ^ (3 : ℕ)) := fun p hp => by
          have hp_le : p ≤ R_rem := Nat.le_of_dvd (by omega) (Finset.dvd_prod_of_mem id hp)
          have hpad := c_exp_padic_per_prime_abc_cone_subpoly (S_small := S_small) (D := D) (N := N) (e0 := e2)
            (R_rem := R_rem) (M_sm := M_sm) (R := R) hD ha hb hcop habc hL_ge3 le_rfl le_rfl le_rfl (hPhi_sub hp)
          have hLcn_add2 : (N : ℝ) * Real.log ((R : ℝ) + 2) + 4 = L_cn + 2 := by dsimp only [L_cn]; ring
          rw [hLcn_add2] at hpad
          have hlogp : Real.log ((p : ℝ) + 2) ≤ 2 * L := by
            have hp2 : (p : ℝ) + 2 ≤ (R_rem : ℝ) ^ (2 : ℕ) := by
              have : (p : ℝ) ≤ (R_rem : ℝ) := by exact_mod_cast hp_le
              nlinarith only [this, hRrem_ge2]
            have h := Real.log_le_log (by positivity) hp2
            rw [Real.log_pow] at h; push_cast at h; exact h
          have hU3 := hUw3_H (Real.log ((p : ℝ) + 2)) (log_add_two_nonneg_m123 (Nat.cast_nonneg p)) hlogp
          have hm1 := mul_le_mul (by exact_mod_cast hp_le : (p : ℝ) ≤ (R_rem : ℝ)) hexp6600_le (Real.exp_pos _).le (by positivity)
          have hm2 := mul_le_mul hm1 hLsm_sq_le (sq_nonneg _) (by positivity)
          have hm3 := mul_le_mul hm2 hLcn_sq_le (sq_nonneg _) (by positivity)
          have hm4 := mul_le_mul hm3 hU3 (by
            have : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m123 (Nat.cast_nonneg p)
            have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
            have : 0 ≤ Real.log (L_cn + 2) := Real.log_nonneg (by linarith only [hLcn_ge2])
            have : 0 ≤ Real.log (max 2 H + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) H])
            positivity) (by positivity)
          exact le_trans hpad hm4
        have hsum := calc ∑ p ∈ P_hi, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)
            ≤ ∑ _p ∈ P_hi, ((R_rem : ℝ) * (R_rem : ℝ) ^ (ε / 500) * ((R_rem : ℝ) ^ (ε / 500000) * A_sm ^ (2 : ℕ)) *
                ((R_rem : ℝ) ^ (ε / 500000) * A_cn ^ (2 : ℕ)) *
                ((75 : ℝ) ^ (3 : ℕ) * (R_rem : ℝ) ^ (3 * ε / 1000000) * H ^ ((1 : ℝ) / 4) * A_D ^ (3 : ℕ))) :=
              Finset.sum_le_sum hterm
          _ = (P_hi.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * L) * _ := mul_le_mul_of_nonneg_right hPhi_card (by positivity)
        have hr_pow : (4 * (75 : ℝ) ^ (3 : ℕ) * L) * (R_rem : ℝ) *
            ((R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 500000) *
              (R_rem : ℝ) ^ (3 * ε / 1000000)) ≤ (R_rem : ℝ) ^ (3 : ℕ) := by
          have hb : (R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 500000) *
              (R_rem : ℝ) ^ (3 * ε / 1000000) ≤ (R_rem : ℝ) := by
            rw [← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos]
            have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (show ε / 500 + ε / 500000 + ε / 500000 + 3 * ε / 1000000 ≤ 1 by linarith only [hε_le])
            rwa [Real.rpow_one] at h
          have ha := mul_le_mul_of_nonneg_right hC75_le hRrem_pos.le
          have hc := mul_le_mul ha hb (by positivity) (by positivity)
          linarith only [hc, show (R_rem : ℝ) * (R_rem : ℝ) * (R_rem : ℝ) = (R_rem : ℝ) ^ (3 : ℕ) by ring]
        have hfin := mul_le_mul_of_nonneg_right (mul_le_mul hr_pow hA_dom2_LR2 (by positivity) (by positivity))
          (Real.rpow_pos_of_pos hH_pos ((1 : ℝ) / 4)).le
        linarith only [hsum, hfin,
          show (4 * L) * ((R_rem : ℝ) * (R_rem : ℝ) ^ (ε / 500) * ((R_rem : ℝ) ^ (ε / 500000) * A_sm ^ (2 : ℕ)) *
              ((R_rem : ℝ) ^ (ε / 500000) * A_cn ^ (2 : ℕ)) *
              ((75 : ℝ) ^ (3 : ℕ) * (R_rem : ℝ) ^ (3 * ε / 1000000) * H ^ ((1 : ℝ) / 4) * A_D ^ (3 : ℕ))) =
            ((4 * (75 : ℝ) ^ (3 : ℕ) * L) * (R_rem : ℝ) *
              ((R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 500000) *
                (R_rem : ℝ) ^ (3 * ε / 1000000))) *
              (A_sm ^ (2 : ℕ) * A_cn ^ (2 : ℕ) * A_D ^ (3 : ℕ)) * H ^ ((1 : ℝ) / 4) by ring]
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
    -- Step B: Prove `Real.log c ≤ R_rem ^ ε * L_R ^ 3` by contradiction via `subset_sheared_abc_contradiction`!
    have hlogc_le_sheared : Real.log (c : ℝ) ≤ (R_rem : ℝ) ^ ε * L_R ^ (3 : ℕ) := by
      by_contra hH_big_full
      push Not at hH_big_full
      -- Universal `U_w^3 ≤ R_rem^(ε / 200) * L_R^(1/2) * A_D^3` under `hH_upper`!
      have hUw3_bd : ∀ extra : ℝ, 0 ≤ extra → extra ≤ 2 * L →
          (extra + L + L_D + Real.log (L_sm + 2) + Real.log (L_cn + 2) +
            Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) ≤
            (R_rem : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2) * A_D ^ (3 : ℕ) := fun extra he0 he2L => by
        have hr1 : (R_rem : ℝ) ^ (ε / 1000000) ≤ (R_rem : ℝ) := by
          have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (show ε / 1000000 ≤ 1 by linarith only [hε_le])
          rwa [Real.rpow_one] at h
        have hlogLsm : Real.log (L_sm + 2) ≤ L + Real.log (L_R + 2) := by
          have h1 : L_sm + 2 ≤ (R_rem : ℝ) * (L_R + 2) := by
            have h2 := le_trans hLsm_le_BA (mul_le_mul hr1 hAsm_le_LR (by positivity) (by positivity))
            nlinarith only [h2, hRrem_ge2]
          have h := Real.log_le_log (by linarith only [hLsm_ge1]) h1
          rwa [Real.log_mul hRrem_pos.ne' (by positivity)] at h
        have hlogLcn : Real.log (L_cn + 2) ≤ L + Real.log (L_R + 2) := by
          have h1 : L_cn + 2 ≤ (R_rem : ℝ) * (L_R + 2) := by
            have h2 := le_trans hLcn_le_BA (mul_le_mul hr1 hAcn_le_LR (by positivity) (by positivity))
            nlinarith only [h2, hRrem_ge2]
          have h := Real.log_le_log (by linarith only [hLcn_ge2]) h1
          rwa [Real.log_mul hRrem_pos.ne' (by positivity)] at h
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
              mul_le_mul_of_nonneg_left hL4 (by positivity)
            have h2_le : 2 ≤ (R_rem : ℝ) ^ (7 : ℕ) * (L_R + 2) ^ (4 : ℕ) := by
              have : (2 : ℝ) ≤ (R_rem : ℝ) ^ (7 : ℕ) := le_trans hRrem_ge2 (le_self_pow₀ (by linarith only [hRrem_ge2]) (by omega))
              nlinarith only [this, hL4_ge1]
            have hR8 : 2 * (R_rem : ℝ) ^ (7 : ℕ) ≤ (R_rem : ℝ) ^ (8 : ℕ) := by
              have h := mul_le_mul_of_nonneg_right hRrem_ge2 (by positivity : 0 ≤ (R_rem : ℝ) ^ (7 : ℕ))
              linarith only [h, show (R_rem : ℝ) * (R_rem : ℝ) ^ (7 : ℕ) = (R_rem : ℝ) ^ (8 : ℕ) by ring]
            nlinarith only [hmax_le, hR7, h2_le, hR8, hL4_ge1]
          have h := Real.log_le_log (by positivity) harg
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
          push_cast at h; exact h
        have hsum_le : extra + L + L_D + Real.log (L_sm + 2) + Real.log (L_cn + 2) +
            Real.log (max 2 (Real.log (c : ℝ)) + 2) ≤
            (13 * L + 6 * Real.log (L_R + 2) + (R_rem : ℝ) ^ (ε / 1000000)) * A_D := by
          have hlogLR_nn : 0 ≤ Real.log (L_R + 2) := Real.log_nonneg (by linarith only [hLR_ge1])
          have h1 : extra + L + Real.log (L_sm + 2) + Real.log (L_cn + 2) +
              Real.log (max 2 (Real.log (c : ℝ)) + 2) ≤ 13 * L + 6 * Real.log (L_R + 2) := by
            linarith only [he2L, hlogLsm, hlogLcn, hlogH, hL_pos, hlogLR_nn]
          have h2 : 13 * L + 6 * Real.log (L_R + 2) ≤ (13 * L + 6 * Real.log (L_R + 2)) * A_D :=
            le_mul_of_one_le_right (by linarith only [hL_pos, hlogLR_nn]) hAD_ge1
          linarith only [h1, h2, hLD_le_BA,
            show (13 * L + 6 * Real.log (L_R + 2) + (R_rem : ℝ) ^ (ε / 1000000)) * A_D =
              (13 * L + 6 * Real.log (L_R + 2)) * A_D + (R_rem : ℝ) ^ (ε / 1000000) * A_D by ring]
        have hnn : 0 ≤ extra + L + L_D + Real.log (L_sm + 2) + Real.log (L_cn + 2) +
            Real.log (max 2 (Real.log (c : ℝ)) + 2) := by
          have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
          have : 0 ≤ Real.log (L_cn + 2) := Real.log_nonneg (by linarith only [hLcn_ge2])
          have : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
          linarith only [he0, hL_pos, hLD_ge1, ‹0 ≤ Real.log (L_sm + 2)›, ‹0 ≤ Real.log (L_cn + 2)›, ‹0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2)›]
        have hcube1 := pow_le_pow_left₀ hnn hsum_le 3
        rw [mul_pow] at hcube1
        -- Bound `(13*L + 6*log(L_R+2) + R_rem^(ε/1000000))^3 ≤ R_rem^(ε/200) * L_R^(1/2)`!
        have h3cub : (13 * L + 6 * Real.log (L_R + 2) + (R_rem : ℝ) ^ (ε / 1000000)) ^ (3 : ℕ) ≤
            (R_rem : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2) := by
          set X1 : ℝ := 13 * L
          set X2 : ℝ := 6 * Real.log (L_R + 2)
          set X3 : ℝ := (R_rem : ℝ) ^ (ε / 1000000)
          have hX1_nn : 0 ≤ X1 := by dsimp only [X1]; linarith only [hL_pos]
          have hX2_nn : 0 ≤ X2 := by dsimp only [X2]; have := Real.log_nonneg (by linarith only [hLR_ge1] : 1 ≤ L_R + 2); linarith only [this]
          have hX3_nn : 0 ≤ X3 := by dsimp only [X3]; positivity
          have htri : (X1 + X2 + X3) ^ (3 : ℕ) ≤ 16 * (X1 ^ (3 : ℕ) + X2 ^ (3 : ℕ) + X3 ^ (3 : ℕ)) := by
            have h1 : (X1 + X2 + X3) ^ (3 : ℕ) ≤ 4 * ((X1 + X2) ^ (3 : ℕ) + X3 ^ (3 : ℕ)) := by
              nlinarith [sq_nonneg ((X1 + X2) - X3), hX1_nn, hX2_nn, hX3_nn]
            have h2 : (X1 + X2) ^ (3 : ℕ) ≤ 4 * (X1 ^ (3 : ℕ) + X2 ^ (3 : ℕ)) := by
              nlinarith [sq_nonneg (X1 - X2), hX1_nn, hX2_nn]
            linarith only [h1, h2, show 0 ≤ X3 ^ (3 : ℕ) by positivity]
          have hLR12_ge1 : 1 ≤ L_R ^ ((1 : ℝ) / 2) := Real.one_le_rpow hLR_ge1 (by norm_num)
          have hRe_ge1 : 1 ≤ (R_rem : ℝ) ^ (ε / 1000) := Real.one_le_rpow (by linarith only [hRrem_ge2]) (by positivity)
          have hL3_le : L ^ (3 : ℕ) ≤ (R_rem : ℝ) ^ (ε / 1000) :=
            le_trans (pow_le_pow_right₀ (by linarith only [hL_ge3]) (by omega : 3 ≤ 4)) hL_pow_le
          have hX1_cub : X1 ^ (3 : ℕ) ≤ 2197 * ((R_rem : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2)) := by
            have h1 : L ^ (3 : ℕ) ≤ (R_rem : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2) :=
              le_trans hL3_le (le_mul_of_one_le_right (by positivity) hLR12_ge1)
            dsimp only [X1]; rw [mul_pow]; norm_num; linarith only [h1]
          have hX2_cub : X2 ^ (3 : ℕ) ≤ 216 * ((R_rem : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2)) := by
            have h1 : (Real.log (L_R + 2)) ^ (3 : ℕ) ≤ (R_rem : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2) := by
              nlinarith only [hlogLR_cube, hRe_ge1, Real.rpow_pos_of_pos (by linarith only [hLR_ge1] : 0 < L_R) ((1 : ℝ) / 2)]
            dsimp only [X2]; rw [mul_pow]; norm_num; linarith only [h1]
          have hX3_cub : X3 ^ (3 : ℕ) ≤ (R_rem : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2) := by
            have h1 : X3 ^ (3 : ℕ) ≤ (R_rem : ℝ) ^ (ε / 1000) := by
              dsimp only [X3]
              rw [← Real.rpow_natCast ((R_rem : ℝ) ^ (ε / 1000000)) 3, ← Real.rpow_mul hRrem_pos.le]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_pos])
            exact le_trans h1 (le_mul_of_one_le_right (by positivity) hLR12_ge1)
          have hconst_le : (16 : ℝ) * 2414 ≤ (R_rem : ℝ) ^ (ε / 1000) := by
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
            exact le_trans (by linarith only [h4] : (16 : ℝ) * 2414 ≤ L ^ (4 : ℕ)) hL_pow_le
          have hm := mul_le_mul_of_nonneg_right hconst_le (by positivity : 0 ≤ (R_rem : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2))
          have hadd : (R_rem : ℝ) ^ (ε / 1000) * ((R_rem : ℝ) ^ (ε / 1000) * L_R ^ ((1 : ℝ) / 2)) ≤
              (R_rem : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2) := by
            rw [← mul_assoc, ← Real.rpow_add hRrem_pos]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_pos]))
              (by positivity)
          linarith only [htri, hX1_cub, hX2_cub, hX3_cub, hm, hadd]
        exact le_trans hcube1 (mul_le_mul_of_nonneg_right h3cub (by positivity))
      -- Verify `hgap_a'` and `hgap_b'`
      have hgap_helper : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → u.Coprime v → u + v = c →
          coneRemRad S_small D N e2 (u * c) ≤ R_rem → coneSmallPart S_small (u * c) ≤ M_sm →
          rad (u * c) ≤ R →
          Real.log (c : ℝ) - Real.log (v : ℝ) ≤ (R_rem : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) :=
        fun u v hu hv hcop_uv huv hrem_uc hsm_uc hrad_uc => by
          have hg := c_exp_arch_gap_cone_subpoly (S_small := S_small) (D := D) (N := N) (e0 := e2)
            (R_rem := R_rem) (M_sm := M_sm) (R := R) hD hu hv hcop_uv huv hL_ge3 hrem_uc hsm_uc hrad_uc
          have hLcn_add2 : (N : ℝ) * Real.log ((R : ℝ) + 2) + 4 = L_cn + 2 := by dsimp only [L_cn]; ring
          rw [hLcn_add2] at hg
          have hU3 := hUw3_bd 0 le_rfl (by linarith only [hL_pos])
          rw [zero_add] at hU3
          have hm1 := mul_le_mul hexp6600_le hLsm_sq_le (sq_nonneg _) (by positivity)
          have hm2 := mul_le_mul hm1 hLcn_sq_le (sq_nonneg _) (by positivity)
          have hm3 := mul_le_mul hm2 hU3 (by
            have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
            have : 0 ≤ Real.log (L_cn + 2) := Real.log_nonneg (by linarith only [hLcn_ge2])
            have : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
            positivity) (by positivity)
          have hrpow_R : (R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) *
              (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 200) ≤ (R_rem : ℝ) ^ (ε / 16) := by
            rw [← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_pos])
          have hrpow_LR : L_R ^ (2 : ℕ) * L_R ^ ((1 : ℝ) / 2) = L_R ^ ((5 : ℝ) / 2) := by
            rw [← Real.rpow_natCast L_R 2, ← Real.rpow_add (by linarith only [hLR_ge1] : 0 < L_R)]; norm_num
          have hfin := mul_le_mul_of_nonneg_right (mul_le_mul hrpow_R hA_dom2_LR2 (by positivity) (by positivity))
            (Real.rpow_pos_of_pos (by linarith only [hLR_ge1] : 0 < L_R) ((1 : ℝ) / 2)).le
          conv_rhs at hfin => rw [mul_assoc, hrpow_LR]
          linarith only [hg, hm3, hfin,
            show (R_rem : ℝ) ^ (ε / 500) * ((R_rem : ℝ) ^ (ε / 500000) * A_sm ^ (2 : ℕ)) *
                ((R_rem : ℝ) ^ (ε / 500000) * A_cn ^ (2 : ℕ)) *
                ((R_rem : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2) * A_D ^ (3 : ℕ)) =
              ((R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 500000) *
                (R_rem : ℝ) ^ (ε / 200)) * (A_sm ^ (2 : ℕ) * A_cn ^ (2 : ℕ) * A_D ^ (3 : ℕ)) * L_R ^ ((1 : ℝ) / 2) by ring]
      have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
      have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
      have hrad_sub : ∀ u v : ℕ, u.Coprime v → rad u ≤ rad (u * v) := fun u v huv => by
        unfold rad
        have hpos : 0 < ∏ q ∈ (u * v).primeFactors, q := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
        exact Nat.le_of_dvd hpos (Finset.prod_dvd_prod_of_subset _ _ id (by rw [huv.primeFactors_mul]; exact Finset.subset_union_left))
      have hgap_a' : Real.log (c : ℝ) - Real.log (a : ℝ) ≤ (R_rem : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) :=
        hgap_helper b a hb ha hcop.symm (by omega)
          (by dsimp only [R_rem]; rw [show a * b * c = (b * c) * a by ring]
              exact coneRemRad_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) ha (hcop.symm.mul_left hcop_ac.symm))
          (by dsimp only [M_sm]; rw [show a * b * c = (b * c) * a by ring]
              exact coneSmallPart_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) ha (hcop.symm.mul_left hcop_ac.symm))
          (by dsimp only [R]; rw [show a * b * c = (b * c) * a by ring]
              exact hrad_sub (b * c) a (hcop.symm.mul_left hcop_ac.symm))
      have hgap_b' : Real.log (c : ℝ) - Real.log (b : ℝ) ≤ (R_rem : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) :=
        hgap_helper a b ha hb hcop habc
          (by dsimp only [R_rem]; rw [show a * b * c = (a * c) * b by ring]
              exact coneRemRad_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) hb (hcop.mul_left hcop_bc.symm))
          (by dsimp only [M_sm]; rw [show a * b * c = (a * c) * b by ring]
              exact coneSmallPart_le_of_coprime_left (Nat.mul_pos (by omega) (by omega)) hb (hcop.mul_left hcop_bc.symm))
          (by dsimp only [R]; rw [show a * b * c = (a * c) * b by ring]
              exact hrad_sub (a * c) b (hcop.mul_left hcop_bc.symm))
      -- Verify `hsmooth` via 3-way split: `S_small` (≤ 1/4) + `conePrimes` (≤ 1/4) + `P_hi ∩ {≤ R_rem^(ε/8)}` (≤ 1/2)!
      have hsmooth : ∑ q ∈ (a * b * c).primeFactors.filter (fun q : ℕ => q ∉ P_hi ∨ (q : ℝ) ≤ (R_rem : ℝ) ^ (ε / 8)),
          ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤ (R_rem : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) := by
        set S_filt := (a * b * c).primeFactors.filter (fun q : ℕ => q ∉ P_hi ∨ (q : ℝ) ≤ (R_rem : ℝ) ^ (ε / 8))
        set S_sm := (a * b * c).primeFactors.filter (· ∈ S_small)
        set S_cn := conePrimes S_small D N e2 (a * b * c)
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
              mul_le_mul_of_nonneg_right (by linarith only [h16_le]) (by positivity)
            rw [← Real.rpow_add hRrem_pos] at h1
            have h2 := Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (show ε / 1000 + ε / 1000000 ≤ ε / 4 by linarith only [hε_pos])
            linarith only [h1, h2]
          exact le_trans hlogM (le_trans hLsm_le_BA (mul_le_mul hr1 hLR52 (by positivity) (by positivity)))
        -- Piece 2 (`S_cn`): `≤ (1/4) * R_rem^(ε/4) * L_R^(5/2)`
        have hP2 : ∑ q ∈ S_cn, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤
            (1 : ℝ) / 4 * (R_rem : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) := by
          have hcs := c_exp_cone_sum_subpoly (S_small := S_small) (D := D) (N := N) (R_rem := R_rem) (M_sm := M_sm) (R := R)
            hD ha hb hcop habc hL_ge3 le_rfl le_rfl le_rfl
          dsimp only at hcs
          have hLcn_add2 : (N : ℝ) * Real.log ((R : ℝ) + 2) + 4 = L_cn + 2 := by dsimp only [L_cn]; ring
          rw [hLcn_add2] at hcs
          have hU3 := hUw3_bd 2 (by norm_num) (by linarith only [hL_ge3])
          have h4D : (4 : ℝ) / (D : ℝ) ≤ 4 := div_le_self (by norm_num) (by exact_mod_cast hD)
          have hm1 := mul_le_mul h4D hexp6600_le (Real.exp_pos _).le (by norm_num)
          have hm2 := mul_le_mul hm1 hLsm_sq_le (sq_nonneg _) (by positivity)
          have hm3 := mul_le_mul hm2 hLcn_cube_le (by positivity) (by positivity)
          have hm4 := mul_le_mul hm3 hU3 (by
            have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
            have : 0 ≤ Real.log (L_cn + 2) := Real.log_nonneg (by linarith only [hLcn_ge2])
            have : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
            positivity) (by positivity)
          have hr_tot : 16 * (R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) *
              (R_rem : ℝ) ^ (3 * ε / 1000000) * (R_rem : ℝ) ^ (ε / 200) ≤ (R_rem : ℝ) ^ (ε / 4) := by
            have h1 := mul_le_mul_of_nonneg_right h16_le (by positivity : 0 ≤ (R_rem : ℝ) ^ (ε / 500) *
              (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (3 * ε / 1000000) * (R_rem : ℝ) ^ (ε / 200))
            have hrpow : (R_rem : ℝ) ^ (ε / 1000) * ((R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) *
                (R_rem : ℝ) ^ (3 * ε / 1000000) * (R_rem : ℝ) ^ (ε / 200)) ≤ (R_rem : ℝ) ^ (ε / 4) := by
              rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos,
                  ← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_pos])
            linarith only [h1, hrpow,
              show 16 * (R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) *
                  (R_rem : ℝ) ^ (3 * ε / 1000000) * (R_rem : ℝ) ^ (ε / 200) =
                16 * ((R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) *
                  (R_rem : ℝ) ^ (3 * ε / 1000000) * (R_rem : ℝ) ^ (ε / 200)) by ring]
          have hfin := mul_le_mul_of_nonneg_right (mul_le_mul hr_tot hA_dom_LR2 (by positivity) (by positivity))
            (Real.rpow_pos_of_pos (by linarith only [hLR_ge1] : 0 < L_R) ((1 : ℝ) / 2)).le
          conv_rhs at hfin => rw [mul_assoc, hrpow_LR]
          linarith only [hcs, hm4, hfin,
            show 4 * (R_rem : ℝ) ^ (ε / 500) * ((R_rem : ℝ) ^ (ε / 500000) * A_sm ^ (2 : ℕ)) *
                ((R_rem : ℝ) ^ (3 * ε / 1000000) * A_cn ^ (3 : ℕ)) *
                ((R_rem : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2) * A_D ^ (3 : ℕ)) =
              (1 : ℝ) / 4 * ((16 * (R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) *
                (R_rem : ℝ) ^ (3 * ε / 1000000) * (R_rem : ℝ) ^ (ε / 200)) *
                (A_sm ^ (2 : ℕ) * A_cn ^ (3 : ℕ) * A_D ^ (3 : ℕ)) * L_R ^ ((1 : ℝ) / 2)) by ring]
        -- Piece 3 (`S_in`): `≤ (1/2) * R_rem^(ε/4) * L_R^(5/2)`
        have hP3 : ∑ q ∈ S_in, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤
            (1 : ℝ) / 2 * (R_rem : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) := by
          have hcard_in : (S_in.card : ℝ) ≤ 4 * L :=
            le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hPhi_card
          have hterm : ∀ q ∈ S_in, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤
              (R_rem : ℝ) ^ (ε / 8) * (R_rem : ℝ) ^ (ε / 500) * ((R_rem : ℝ) ^ (ε / 500000) * A_sm ^ (2 : ℕ)) *
                ((R_rem : ℝ) ^ (ε / 500000) * A_cn ^ (2 : ℕ)) *
                ((R_rem : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2) * A_D ^ (3 : ℕ)) := fun q hq => by
            have hq' := Finset.mem_filter.mp hq
            have hpad := c_exp_padic_per_prime_abc_cone_subpoly (S_small := S_small) (D := D) (N := N) (e0 := e2)
              (R_rem := R_rem) (M_sm := M_sm) (R := R) hD ha hb hcop habc hL_ge3 le_rfl le_rfl le_rfl (hPhi_sub hq'.1)
            have hLcn_add2 : (N : ℝ) * Real.log ((R : ℝ) + 2) + 4 = L_cn + 2 := by dsimp only [L_cn]; ring
            rw [hLcn_add2] at hpad
            have hq_le_R : (q : ℝ) ≤ (R_rem : ℝ) := by
              have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (show ε / 8 ≤ 1 by linarith only [hε_le])
              rw [Real.rpow_one] at h1; exact le_trans hq'.2 h1
            have hlogq : Real.log ((q : ℝ) + 2) ≤ 2 * L := by
              have hq2 : (q : ℝ) + 2 ≤ (R_rem : ℝ) ^ (2 : ℕ) := by nlinarith only [hq_le_R, hRrem_ge2]
              have h := Real.log_le_log (by positivity) hq2
              rw [Real.log_pow] at h; push_cast at h; exact h
            have hU3 := hUw3_bd (Real.log ((q : ℝ) + 2)) (log_add_two_nonneg_m123 (Nat.cast_nonneg q)) hlogq
            have hm1 := mul_le_mul hq'.2 hexp6600_le (Real.exp_pos _).le (by positivity)
            have hm2 := mul_le_mul hm1 hLsm_sq_le (sq_nonneg _) (by positivity)
            have hm3 := mul_le_mul hm2 hLcn_sq_le (sq_nonneg _) (by positivity)
            have hm4 := mul_le_mul hm3 hU3 (by
              have : 0 ≤ Real.log ((q : ℝ) + 2) := log_add_two_nonneg_m123 (Nat.cast_nonneg q)
              have : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
              have : 0 ≤ Real.log (L_cn + 2) := Real.log_nonneg (by linarith only [hLcn_ge2])
              have : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
              positivity) (by positivity)
            exact le_trans hpad hm4
          have hsum_bd := calc ∑ q ∈ S_in, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ)
              ≤ ∑ _q ∈ S_in, ((R_rem : ℝ) ^ (ε / 8) * (R_rem : ℝ) ^ (ε / 500) *
                  ((R_rem : ℝ) ^ (ε / 500000) * A_sm ^ (2 : ℕ)) *
                  ((R_rem : ℝ) ^ (ε / 500000) * A_cn ^ (2 : ℕ)) *
                  ((R_rem : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2) * A_D ^ (3 : ℕ))) := Finset.sum_le_sum hterm
            _ = (S_in.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (4 * L) * _ := mul_le_mul_of_nonneg_right hcard_in (by positivity)
          have h8L_le : 8 * L ≤ (R_rem : ℝ) ^ (ε / 1000) := by
            have hL3_ge27 : 27 ≤ L ^ (3 : ℕ) := by
              have h := pow_le_pow_left₀ (by norm_num) hL_ge3 3; norm_num at h; exact h
            exact le_trans (by nlinarith only [hL3_ge27, hL_pos] : 8 * L ≤ L ^ (4 : ℕ)) hL_pow_le
          have hr_tot : (8 * L) * (R_rem : ℝ) ^ (ε / 8) * (R_rem : ℝ) ^ (ε / 500) *
              (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 200) ≤
              (R_rem : ℝ) ^ (ε / 4) := by
            have h1 := mul_le_mul_of_nonneg_right h8L_le (by positivity : 0 ≤ (R_rem : ℝ) ^ (ε / 8) *
              (R_rem : ℝ) ^ (ε / 500) * (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 200))
            have hrpow : (R_rem : ℝ) ^ (ε / 1000) * ((R_rem : ℝ) ^ (ε / 8) * (R_rem : ℝ) ^ (ε / 500) *
                (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 200)) ≤
                (R_rem : ℝ) ^ (ε / 4) := by
              rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
                  ← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos,
                  ← Real.rpow_add hRrem_pos, ← Real.rpow_add hRrem_pos]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_pos])
            linarith only [h1, hrpow,
              show (8 * L) * (R_rem : ℝ) ^ (ε / 8) * (R_rem : ℝ) ^ (ε / 500) *
                  (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 200) =
                (8 * L) * ((R_rem : ℝ) ^ (ε / 8) * (R_rem : ℝ) ^ (ε / 500) *
                  (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 200)) by ring]
          have hfin := mul_le_mul_of_nonneg_right (mul_le_mul hr_tot hA_dom2_LR2 (by positivity) (by positivity))
            (Real.rpow_pos_of_pos (by linarith only [hLR_ge1] : 0 < L_R) ((1 : ℝ) / 2)).le
          conv_rhs at hfin => rw [mul_assoc, hrpow_LR]
          linarith only [hsum_bd, hfin,
            show (4 * L) * ((R_rem : ℝ) ^ (ε / 8) * (R_rem : ℝ) ^ (ε / 500) *
                ((R_rem : ℝ) ^ (ε / 500000) * A_sm ^ (2 : ℕ)) *
                ((R_rem : ℝ) ^ (ε / 500000) * A_cn ^ (2 : ℕ)) *
                ((R_rem : ℝ) ^ (ε / 200) * L_R ^ ((1 : ℝ) / 2) * A_D ^ (3 : ℕ))) =
              (1 : ℝ) / 2 * (((8 * L) * (R_rem : ℝ) ^ (ε / 8) * (R_rem : ℝ) ^ (ε / 500) *
                (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 500000) * (R_rem : ℝ) ^ (ε / 200)) *
                (A_sm ^ (2 : ℕ) * A_cn ^ (2 : ℕ) * A_D ^ (3 : ℕ)) * L_R ^ ((1 : ℝ) / 2)) by ring]
        linarith only [hsum_le_u, hP1, hP2, hP3]
      exact subset_sheared_abc_contradiction ha hb hcop habc hPhi_sub hR_eq hRrem_gt rfl
        hLR_ge1 hLR_ge_L hBR_sq_le hH_big_full hH_upper hgap_a' hgap_b' hsmooth
    -- Step C: Convert `R_rem^ε * L_R^3 ≤ exp(C_glob * log(R_rem+2) * L3^3 / L2) * A_sm^3 * A_cn^6 * A_D^6`!
    have hLR3_le : L_R ^ (3 : ℕ) ≤ L ^ (3 : ℕ) * (A_sm ^ (3 : ℕ) * A_cn ^ (6 : ℕ) * A_D ^ (6 : ℕ)) := by
      have h1 : L_R ≤ L * L_scale := max_le (by nlinarith only [hL_pos, hLscale_ge1]) (by nlinarith only [hL_ge3, hLscale_ge1])
      have h2 := pow_le_pow_left₀ (by linarith only [hLR_ge1]) h1 3
      rw [mul_pow] at h2
      dsimp only [L_scale] at h2
      linarith only [h2, show (A_sm * A_cn ^ (2 : ℕ) * A_D ^ (2 : ℕ)) ^ (3 : ℕ) = A_sm ^ (3 : ℕ) * A_cn ^ (6 : ℕ) * A_D ^ (6 : ℕ) by ring]
    have hL3_le_R : L ^ (3 : ℕ) ≤ (R_rem : ℝ) ^ (ε / 1000) :=
      le_trans (pow_le_pow_right₀ (by linarith only [hL_ge3]) (by omega : 3 ≤ 4)) hL_pow_le
    have hstep1 : Real.log (c : ℝ) ≤ (R_rem : ℝ) ^ (2 * ε) * (A_sm ^ (3 : ℕ) * A_cn ^ (6 : ℕ) * A_D ^ (6 : ℕ)) := by
      have h1 := mul_le_mul_of_nonneg_left hLR3_le (Real.rpow_pos_of_pos hRrem_pos ε).le
      have h2 := mul_le_mul_of_nonneg_left hL3_le_R (Real.rpow_pos_of_pos hRrem_pos ε).le
      rw [← Real.rpow_add hRrem_pos] at h2
      have h3 : (R_rem : ℝ) ^ (ε + ε / 1000) ≤ (R_rem : ℝ) ^ (2 * ε) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_pos])
      have h4 := mul_le_mul_of_nonneg_right (le_trans h2 h3) (by positivity : 0 ≤ A_sm ^ (3 : ℕ) * A_cn ^ (6 : ℕ) * A_D ^ (6 : ℕ))
      linarith only [hlogc_le_sheared, h1, h4,
        show (R_rem : ℝ) ^ ε * (L ^ (3 : ℕ) * (A_sm ^ (3 : ℕ) * A_cn ^ (6 : ℕ) * A_D ^ (6 : ℕ))) =
          ((R_rem : ℝ) ^ ε * L ^ (3 : ℕ)) * (A_sm ^ (3 : ℕ) * A_cn ^ (6 : ℕ) * A_D ^ (6 : ℕ)) by ring]
    have hL2_shift : log2R ((R_rem : ℝ) + 2) ≤ (5 : ℝ) / 4 * L2 := by
      have hR2 : (R_rem : ℝ) + 2 ≤ (R_rem : ℝ) ^ (2 : ℕ) := by nlinarith only [hRrem_ge2]
      have hlog_le : Real.log ((R_rem : ℝ) + 2) ≤ 2 * L := by
        have h := Real.log_le_log (by positivity) hR2; rw [Real.log_pow] at h; push_cast at h; exact h
      have hlog_ge3 : 3 ≤ Real.log ((R_rem : ℝ) + 2) :=
        le_trans hL_ge3 (Real.log_le_log hRrem_pos (by linarith))
      unfold log2R; rw [max_eq_right hlog_ge3]
      have h1 := Real.log_le_log (by linarith only [hlog_ge3]) hlog_le
      rw [Real.log_mul (by norm_num) hL_pos.ne', ← hL2_eq] at h1
      linarith only [h1, log_two_le_one_m123, hL2_ge]
    have hL3_mono : L3 ≤ log3R ((R_rem : ℝ) + 2) := log3R_mono_m123 hRrem_pos (by linarith)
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
          div_le_div₀ (pow_nonneg (by linarith only [log3R_gt_one_m123 ((R_rem : ℝ) + 2)]) 3) hL3_cube
            (lt_trans zero_lt_one (log2R_gt_one_m123 _)) hL2_shift
        have h2 : (4 : ℝ) / 5 * (L3 ^ (3 : ℕ) / L2) = L3 ^ (3 : ℕ) / ((5 : ℝ) / 4 * L2) := by ring
        linarith only [h1, h2]
      have hmul1 : (10000000 : ℝ) * L * ((4 : ℝ) / 5 * (L3 ^ (3 : ℕ) / L2)) ≤
          C_glob * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by
        have ha1 := mul_le_mul hC_ge hL_mono hL_pos.le hCglob_pos.le
        have hdiv_nn : 0 ≤ (4 : ℝ) / 5 * (L3 ^ (3 : ℕ) / L2) := by positivity
        have ha1_nn : 0 ≤ C_glob * Real.log ((R_rem : ℝ) + 2) := mul_nonneg hCglob_pos.le (log_add_two_nonneg_m123 (Nat.cast_nonneg R_rem))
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
    have hfin := le_trans hstep1 (mul_le_mul_of_nonneg_right hrpow_le (by positivity))
    linarith only [hfin,
      show Real.exp (C_glob * Real.log ((R_rem : ℝ) + 2) *
          ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
          (A_sm ^ (3 : ℕ) * A_cn ^ (6 : ℕ) * A_D ^ (6 : ℕ)) =
        Real.exp (C_glob * Real.log ((R_rem : ℝ) + 2) *
          ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
          A_sm ^ (3 : ℕ) * A_cn ^ (6 : ℕ) * A_D ^ (6 : ℕ) by ring]

/-- 문턱 `T` + `(D, N)`-유리원뿔 잔여 소인수 집합: `v_p(m) > T` 이고 `(D, N)`-유리원뿔에도 없는 소인수! -/
noncomputable def coneThresholdRemPrimes (T D N e0 m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => T < m.factorization p ∧ ¬ inRatCone D N e0 m p)

/-- 문턱 `T` + `(D, N)`-유리원뿔 잔여 근기 `R_{>T, ¬cone}`. -/
noncomputable def coneThresholdRemRad (T D N e0 m : ℕ) : ℕ :=
  ∏ p ∈ coneThresholdRemPrimes T D N e0 m, p

/-- **따름정리 123.6 (`unconditional_global_cone_threshold_sharp_subpoly_abc`)**:
**다항-$T$ 문턱 + $(D, N)$-유리원뿔 동시 흡수 전역 초다항식 `abc`!**
임의의 $T \ge 1, D \ge 1, N \in \mathbb{N}$에 대해, $v_p(abc) \le T$인 모든 소수와
$D \cdot v_p(abc) \in \{e_2, 2 e_2, \dots, N e_2\}$인 모든 소수를 동시에 단 4개의 원시 기저로 흡수한다! -/
theorem unconditional_global_cone_threshold_sharp_subpoly_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T D N a b c : ℕ), 1 ≤ T → 1 ≤ D → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let e2 : ℕ := (a * b * c).factorization 2
        let R_rem : ℕ := coneThresholdRemRad T D N e2 (a * b * c)
        let R : ℕ := rad (a * b * c)
        Real.log (c : ℝ) ≤
          Real.exp (C * Real.log ((R_rem : ℝ) + 2) *
              ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
            (max 1 (((T : ℝ) * Real.log ((R : ℝ) + 2) + 2) / smallPartBudget R_rem)) ^ (3 : ℕ) *
            (excessConeLog N R R_rem) ^ (6 : ℕ) *
            (excessDenomLog D R_rem) ^ (6 : ℕ) := by
  obtain ⟨C, hC_pos, hmain⟩ := unconditional_global_rational_cone_split_sharp_subpoly_abc
  refine ⟨C, hC_pos, fun T D N a b c hT hD ha hb hcop habc => ?_⟩
  intro e2 R_rem R
  set S_T : Finset ℕ := (a * b * c).primeFactors.filter (fun p => (a * b * c).factorization p ≤ T)
  have hrem_eq : coneRemRad S_T D N e2 (a * b * c) = R_rem := by
    unfold coneRemRad coneRemPrimes R_rem coneThresholdRemRad coneThresholdRemPrimes
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_filter, S_T]; constructor
    · rintro ⟨hp, hnot, hnc⟩
      exact ⟨hp, by by_contra hle; push Not at hle; exact hnot ⟨hp, hle⟩, hnc⟩
    · rintro ⟨hp, hgt, hnc⟩
      exact ⟨hp, fun ⟨_, hle⟩ => by omega, hnc⟩
  have hMsm_le : Real.log ((coneSmallPart S_T (a * b * c) : ℝ) + 2) ≤ (T : ℝ) * Real.log ((R : ℝ) + 2) + 2 := by
    have hM_pos : 1 ≤ coneSmallPart S_T (a * b * c) := coneSmallPart_pos S_T (a * b * c)
    have hlog_add2 : Real.log ((coneSmallPart S_T (a * b * c) : ℝ) + 2) ≤
        Real.log (coneSmallPart S_T (a * b * c) : ℝ) + 2 := by
      have h1 : (coneSmallPart S_T (a * b * c) : ℝ) + 2 ≤ 3 * (coneSmallPart S_T (a * b * c) : ℝ) := by
        have : (1 : ℝ) ≤ (coneSmallPart S_T (a * b * c) : ℝ) := by exact_mod_cast hM_pos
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
    have hsum_le : Real.log (coneSmallPart S_T (a * b * c) : ℝ) ≤ (T : ℝ) * Real.log ((R : ℝ) + 2) := by
      rw [log_coneSmallPart_eq_sum]
      have hterm : ∀ p ∈ (a * b * c).primeFactors.filter (· ∈ S_T),
          ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤ (T : ℝ) * Real.log (p : ℝ) := fun p hp => by
        have h1 := Finset.mem_filter.mp hp
        have hv_le : (a * b * c).factorization p ≤ T := (Finset.mem_filter.mp h1.2).2
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv_le)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h1.1).one_le))
      calc ∑ p ∈ (a * b * c).primeFactors.filter (· ∈ S_T), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)
          ≤ ∑ p ∈ (a * b * c).primeFactors.filter (· ∈ S_T), (T : ℝ) * Real.log (p : ℝ) := Finset.sum_le_sum hterm
        _ = (T : ℝ) * ∑ p ∈ (a * b * c).primeFactors.filter (· ∈ S_T), Real.log (p : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (T : ℝ) * ∑ p ∈ (a * b * c).primeFactors, Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
              Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)) (Nat.cast_nonneg T)
        _ = (T : ℝ) * Real.log (R : ℝ) := by
            congr 1; unfold R rad; rw [Nat.cast_prod, Real.log_prod]
            intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
        _ ≤ (T : ℝ) * Real.log ((R : ℝ) + 2) := by
            have hR_pos : 0 < (R : ℝ) := by
              unfold R rad; exact_mod_cast Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
            exact mul_le_mul_of_nonneg_left (Real.log_le_log hR_pos (by linarith)) (Nat.cast_nonneg T)
    linarith only [hlog_add2, hsum_le]
  have hspec := hmain D N a b c S_T hD ha hb hcop habc
  dsimp only at hspec
  rw [hrem_eq] at hspec
  have hex_le : excessSmallLog (coneSmallPart S_T (a * b * c)) R_rem ≤
      max 1 (((T : ℝ) * Real.log ((R : ℝ) + 2) + 2) / smallPartBudget R_rem) := by
    unfold excessSmallLog
    exact max_le_max_left 1 (div_le_div_of_nonneg_right hMsm_le (lt_of_lt_of_le (by norm_num) (smallPartBudget_ge_one R_rem)).le)
  have hcube := pow_le_pow_left₀ (by linarith only [excessSmallLog_ge_one (coneSmallPart S_T (a * b * c)) R_rem]) hex_le 3
  have hm1 := mul_le_mul_of_nonneg_left hcube
    (Real.exp_pos (C * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)))).le
  have hm2 := mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ (excessConeLog N R R_rem) ^ (6 : ℕ))
  have hm3 := mul_le_mul_of_nonneg_right hm2 (by positivity : 0 ≤ (excessDenomLog D R_rem) ^ (6 : ℕ))
  exact le_trans hspec hm3

/-- Farey 분수 원뿔 조건: `∃ a ∈ [1, A], q ∈ [1, Q], q * v_p(m) = a * e0`. -/
def inFareyCone (A Q e0 m p : ℕ) : Prop :=
  1 ≤ e0 ∧ ∃ a q : ℕ, 1 ≤ a ∧ a ≤ A ∧ 1 ≤ q ∧ q ≤ Q ∧ q * m.factorization p = a * e0

/-- 문턱 `T` + `(A, Q)`-Farey 유리원뿔 잔여 소인수 집합. -/
noncomputable def fareyThresholdRemPrimes (T A Q e0 m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => T < m.factorization p ∧ ¬ inFareyCone A Q e0 m p)

/-- 문턱 `T` + `(A, Q)`-Farey 유리원뿔 잔여 근기. -/
noncomputable def fareyThresholdRemRad (T A Q e0 m : ℕ) : ℕ :=
  ∏ p ∈ fareyThresholdRemPrimes T A Q e0 m, p

private lemma sharp_subpoly_f_mono_m123 {R₁ R₂ : ℕ} (h1 : 1 ≤ R₁) (h12 : R₁ ≤ R₂) :
    Real.log ((R₁ : ℝ) + 2) * ((log3R ((R₁ : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R₁ : ℝ) + 2)) ≤
      4 * (Real.log ((R₂ : ℝ) + 2) * ((log3R ((R₂ : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R₂ : ℝ) + 2))) := by
  set x₁ : ℝ := Real.log ((R₁ : ℝ) + 2)
  set x₂ : ℝ := Real.log ((R₂ : ℝ) + 2)
  have hx₁_ge1 : 1 ≤ x₁ :=
    le_trans log_three_ge_one_m123 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R₁ + 2)))
  have hx₁₂ : x₁ ≤ x₂ := Real.log_le_log (by positivity) (by exact_mod_cast (by omega : R₁ + 2 ≤ R₂ + 2))
  have hx₂_ge1 : 1 ≤ x₂ := le_trans hx₁_ge1 hx₁₂
  have hL2_1_pos : 0 < log2R ((R₁ : ℝ) + 2) := lt_trans zero_lt_one (log2R_gt_one_m123 _)
  have hL2_2_pos : 0 < log2R ((R₂ : ℝ) + 2) := lt_trans zero_lt_one (log2R_gt_one_m123 _)
  have hL3_mono : (log3R ((R₁ : ℝ) + 2)) ^ (3 : ℕ) ≤ (log3R ((R₂ : ℝ) + 2)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by linarith only [log3R_gt_one_m123 ((R₁ : ℝ) + 2)])
      (log3R_mono_m123 (by positivity) (by exact_mod_cast (by omega : R₁ + 2 ≤ R₂ + 2))) 3
  have hratio : x₁ / log2R ((R₁ : ℝ) + 2) ≤ 4 * (x₂ / log2R ((R₂ : ℝ) + 2)) := by
    by_cases hx2_3 : x₂ ≤ 3
    · have hx1_3 : x₁ ≤ 3 := le_trans hx₁₂ hx2_3
      have heq1 : log2R ((R₁ : ℝ) + 2) = Real.log 3 := by unfold log2R; exact congrArg Real.log (max_eq_left hx1_3)
      have heq2 : log2R ((R₂ : ℝ) + 2) = Real.log 3 := by unfold log2R; exact congrArg Real.log (max_eq_left hx2_3)
      rw [heq1, heq2]
      have hdiv := div_le_div_of_nonneg_right hx₁₂ (by linarith only [log_three_ge_one_m123])
      have hpos : 0 ≤ x₂ / Real.log 3 := div_nonneg (by linarith only [hx₂_ge1]) (by linarith only [log_three_ge_one_m123])
      linarith only [hdiv, hpos]
    · push Not at hx2_3
      have heq2 : log2R ((R₂ : ℝ) + 2) = Real.log x₂ := by unfold log2R; exact congrArg Real.log (max_eq_right hx2_3.le)
      rw [heq2]
      by_cases hx1_3 : x₁ ≤ 3
      · have heq1 : log2R ((R₁ : ℝ) + 2) = Real.log 3 := by unfold log2R; exact congrArg Real.log (max_eq_left hx1_3)
        rw [heq1]
        have h1 : x₁ / Real.log 3 ≤ 3 := by
          rw [div_le_iff₀ (by linarith only [log_three_ge_one_m123])]
          nlinarith only [hx1_3, log_three_ge_one_m123]
        have h2 : Real.log x₂ ≤ x₂ / 2 := by
          have h := Real.log_le_sub_one_of_pos (div_pos (by linarith only [hx2_3]) (by norm_num : (0 : ℝ) < 2))
          rw [Real.log_div (by linarith only [hx2_3]) (by norm_num)] at h
          linarith only [h, log_two_le_one_m123]
        have hlogx2_pos : 0 < Real.log x₂ := by
          have := Real.log_lt_log (by norm_num) hx2_3; linarith only [this, log_three_ge_one_m123]
        have h3 : 2 ≤ x₂ / Real.log x₂ := by rw [le_div_iff₀ hlogx2_pos]; linarith only [h2]
        linarith only [h1, h3]
      · push Not at hx1_3
        have heq1 : log2R ((R₁ : ℝ) + 2) = Real.log x₁ := by unfold log2R; exact congrArg Real.log (max_eq_right hx1_3.le)
        rw [heq1]
        have hlogx1_ge1 : 1 ≤ Real.log x₁ := le_trans log_three_ge_one_m123 (Real.log_le_log (by norm_num) hx1_3.le)
        have hlogx2_pos : 0 < Real.log x₂ := lt_of_lt_of_le (by linarith only [hlogx1_ge1]) (Real.log_le_log (by linarith only [hx₁_ge1]) hx₁₂)
        have hinc : x₁ / Real.log x₁ ≤ x₂ / Real.log x₂ := by
          rw [div_le_div_iff₀ (by linarith only [hlogx1_ge1]) hlogx2_pos]
          have h := Real.log_le_sub_one_of_pos (div_pos (by linarith only [hx₂_ge1]) (by linarith only [hx₁_ge1]))
          rw [Real.log_div (by linarith only [hx₂_ge1]) (by linarith only [hx₁_ge1])] at h
          have hm : x₁ * (Real.log x₂ - Real.log x₁) ≤ x₁ * (x₂ / x₁ - 1) :=
            mul_le_mul_of_nonneg_left h (by linarith only [hx₁_ge1])
          rw [mul_sub, mul_sub, mul_div_cancel₀ _ (by linarith only [hx₁_ge1] : x₁ ≠ 0), mul_one] at hm
          nlinarith only [hm, hx₁₂, hlogx1_ge1]
        have hpos : 0 ≤ x₂ / Real.log x₂ := div_nonneg (by linarith only [hx₂_ge1]) hlogx2_pos.le
        linarith only [hinc, hpos]
  have hfin := mul_le_mul hratio hL3_mono (pow_nonneg (by linarith only [log3R_gt_one_m123 ((R₁ : ℝ) + 2)]) 3) (by positivity)
  linarith only [hfin,
    show x₁ * ((log3R ((R₁ : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R₁ : ℝ) + 2)) =
      (x₁ / log2R ((R₁ : ℝ) + 2)) * (log3R ((R₁ : ℝ) + 2)) ^ (3 : ℕ) by ring,
    show 4 * (x₂ * ((log3R ((R₂ : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R₂ : ℝ) + 2))) =
      4 * (x₂ / log2R ((R₂ : ℝ) + 2)) * (log3R ((R₂ : ℝ) + 2)) ^ (3 : ℕ) by ring]

private lemma smallPartBudget_le_exp_two_f_m123 {R₂ : ℕ} (h2 : 1 ≤ R₂) :
    smallPartBudget R₂ ≤
      Real.exp (2 * (Real.log ((R₂ : ℝ) + 2) * ((log3R ((R₂ : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R₂ : ℝ) + 2)))) := by
  unfold smallPartBudget
  have hR2_pos : (0 : ℝ) < (R₂ : ℝ) + 2 := by positivity
  have hR2_ge1 : (1 : ℝ) ≤ (R₂ : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) R₂]
  have h1 : ((R₂ : ℝ) + 2) ^ (min ((1 : ℝ) / 16) ((log3R (R₂ : ℝ)) ^ (3 : ℕ) / log2R (R₂ : ℝ))) ≤
      ((R₂ : ℝ) + 2) ^ ((log3R (R₂ : ℝ)) ^ (3 : ℕ) / log2R (R₂ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hR2_ge1 (min_le_right _ _)
  conv_rhs at h1 => rw [Real.rpow_def_of_pos hR2_pos]
  refine le_trans h1 (Real.exp_le_exp.mpr ?_)
  have hL2_shift : log2R ((R₂ : ℝ) + 2) ≤ 2 * log2R (R₂ : ℝ) := by
    by_cases hle3 : Real.log ((R₂ : ℝ) + 2) ≤ 3
    · have heq : log2R ((R₂ : ℝ) + 2) = Real.log 3 := by unfold log2R; exact congrArg Real.log (max_eq_left hle3)
      have hge : Real.log 3 ≤ log2R (R₂ : ℝ) := Real.log_le_log (by norm_num) (le_max_left 3 _)
      linarith only [heq, hge, log_three_ge_one_m123]
    · push Not at hle3
      have hR2_ge18 : 18 ≤ R₂ := by
        by_contra hlt; push Not at hlt
        have h20 : (R₂ : ℝ) + 2 ≤ 20 := by exact_mod_cast (by omega : R₂ + 2 ≤ 20)
        have he3 : (20 : ℝ) ≤ Real.exp 3 := by
          have he1 : (2.715 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          have h3 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
          have hp := pow_le_pow_left₀ (by norm_num) he1 3
          linarith only [h3, hp, show (20 : ℝ) ≤ (2.715 : ℝ) ^ (3 : ℕ) by norm_num]
        have hlog := Real.log_le_log (by positivity) (le_trans h20 he3)
        rw [Real.log_exp] at hlog; linarith only [hle3, hlog]
      have hRsq : (R₂ : ℝ) + 2 ≤ (R₂ : ℝ) ^ (2 : ℕ) := by
        have h : (18 : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast hR2_ge18
        nlinarith only [h]
      have hlog_le : Real.log ((R₂ : ℝ) + 2) ≤ 2 * Real.log (R₂ : ℝ) := by
        have h := Real.log_le_log (by positivity) hRsq
        rw [Real.log_pow] at h; push_cast at h; exact h
      have hlogR2_pos : 0 < Real.log (R₂ : ℝ) := by linarith only [hle3, hlog_le]
      have heq : log2R ((R₂ : ℝ) + 2) = Real.log (Real.log ((R₂ : ℝ) + 2)) := by
        unfold log2R; exact congrArg Real.log (max_eq_right hle3.le)
      rw [heq]
      have hstep := Real.log_le_log (by linarith only [hle3]) hlog_le
      rw [Real.log_mul (by norm_num) hlogR2_pos.ne'] at hstep
      have hloglog : Real.log (Real.log (R₂ : ℝ)) ≤ log2R (R₂ : ℝ) :=
        Real.log_le_log hlogR2_pos (le_max_right 3 _)
      have hL2_gt1 := log2R_gt_one_m123 (R₂ : ℝ)
      linarith only [hstep, log_two_le_one_m123, hloglog, hL2_gt1]
  have hL3_mono : (log3R (R₂ : ℝ)) ^ (3 : ℕ) ≤ (log3R ((R₂ : ℝ) + 2)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by linarith only [log3R_gt_one_m123 (R₂ : ℝ)])
      (log3R_mono_m123 (by exact_mod_cast (by omega : 0 < R₂)) (by linarith)) 3
  have hdiv : (log3R (R₂ : ℝ)) ^ (3 : ℕ) / log2R (R₂ : ℝ) ≤
      2 * ((log3R ((R₂ : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R₂ : ℝ) + 2)) := by
    have hL2_1 : 0 < log2R (R₂ : ℝ) := lt_trans zero_lt_one (log2R_gt_one_m123 _)
    have hL2_2 : 0 < log2R ((R₂ : ℝ) + 2) := lt_trans zero_lt_one (log2R_gt_one_m123 _)
    rw [show 2 * ((log3R ((R₂ : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R₂ : ℝ) + 2)) =
        (2 * (log3R ((R₂ : ℝ) + 2)) ^ (3 : ℕ)) / log2R ((R₂ : ℝ) + 2) by ring,
        div_le_div_iff₀ hL2_1 hL2_2]
    have h1 := mul_le_mul hL3_mono hL2_shift hL2_2.le
      (pow_nonneg (by linarith only [log3R_gt_one_m123 ((R₂ : ℝ) + 2)]) 3)
    linarith only [h1]
  have hmul := mul_le_mul_of_nonneg_left hdiv (log_add_two_nonneg_m123 (Nat.cast_nonneg R₂))
  linarith only [hmul]

/-- **따름정리 123.7 (`unconditional_global_farey_cone_threshold_sharp_subpoly_abc`)**:
**모든 Farey 유리수 $\frac{a}{q} \in \mathbb{Q}_{>0}$ ($1 \le a \le A,\, 1 \le q \le Q$) + 문턱 $T$ 동시 흡수 전역 초다항식 `abc`!**
$D_Q = \mathrm{lcm}(1, \dots, Q) \le Q^Q$를 사용하여,
$v_p(abc) \le T$이거나 $\frac{v_p(abc)}{v_2(abc)} = \frac{a}{q}$ ($1 \le a \le A, 1 \le q \le Q$)인 **모든** 소수를 동시에 흡수한다! -/
theorem unconditional_global_farey_cone_threshold_sharp_subpoly_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T A Q a b c : ℕ), 1 ≤ T → 1 ≤ A → 1 ≤ Q → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let e2 : ℕ := (a * b * c).factorization 2
        let R_rem : ℕ := fareyThresholdRemRad T A Q e2 (a * b * c)
        let R : ℕ := rad (a * b * c)
        let D_Q : ℕ := (Finset.Icc 1 Q).lcm id
        Real.log (c : ℝ) ≤
          Real.exp (C * Real.log ((R_rem : ℝ) + 2) *
              ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
            (max 1 (((T : ℝ) * Real.log ((R : ℝ) + 2) + 2) / smallPartBudget R_rem)) ^ (3 : ℕ) *
            (excessConeLog (A * D_Q) R R_rem) ^ (6 : ℕ) *
            (excessDenomLog D_Q R_rem) ^ (6 : ℕ) := by
  obtain ⟨C, hC_pos, hmain⟩ := unconditional_global_cone_threshold_sharp_subpoly_abc
  refine ⟨4 * C + 30, by positivity, fun T A Q a b c hT hA hQ ha hb hcop habc => ?_⟩
  intro e2 R_rem R D_Q
  have hDQ_pos : 1 ≤ D_Q := by
    have hne : D_Q ≠ 0 := by
      intro h0
      have hdvd : D_Q ∣ ∏ k ∈ Finset.Icc 1 Q, k := Finset.lcm_dvd fun k hk => Finset.dvd_prod_of_mem id hk
      rw [h0, zero_dvd_iff] at hdvd
      have hpos : 0 < ∏ k ∈ Finset.Icc 1 Q, k := Finset.prod_pos fun k hk => (Finset.mem_Icc.mp hk).1
      omega
    omega
  have hfarey_imp : ∀ p : ℕ, inFareyCone A Q e2 (a * b * c) p → inRatCone D_Q (A * D_Q) e2 (a * b * c) p := by
    rintro p ⟨he2, av, qv, hav1, havA, hqv1, hqvQ, hmul⟩
    have hq_dvd : qv ∣ D_Q := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hqv1, hqvQ⟩)
    obtain ⟨r, hr⟩ := hq_dvd
    have hr1 : 1 ≤ r := by
      by_contra h0; push Not at h0
      have : r = 0 := by omega
      rw [this, mul_zero] at hr; omega
    have hr_le : r ≤ D_Q := Nat.le_of_dvd (by omega) ⟨qv, by rw [hr, mul_comm]⟩
    refine ⟨he2, r * av, Nat.mul_pos hr1 hav1, ?_, ?_⟩
    · rw [mul_comm r av]; exact Nat.mul_le_mul havA hr_le
    · calc D_Q * (a * b * c).factorization p = r * (qv * (a * b * c).factorization p) := by rw [hr]; ring
        _ = r * (av * e2) := by rw [hmul]
        _ = (r * av) * e2 := by ring
  set R₁ : ℕ := coneThresholdRemRad T D_Q (A * D_Q) e2 (a * b * c)
  have hR1_pos : 1 ≤ R₁ := by
    unfold R₁ coneThresholdRemRad
    exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne'
  have hR2_pos : 1 ≤ R_rem := by
    unfold R_rem fareyThresholdRemRad
    exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne'
  have hR1_le_R2 : R₁ ≤ R_rem := by
    have hsub : coneThresholdRemPrimes T D_Q (A * D_Q) e2 (a * b * c) ⊆ fareyThresholdRemPrimes T A Q e2 (a * b * c) :=
      fun p hp => by
        have h1 := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨h1.1, h1.2.1, fun hf => h1.2.2 (hfarey_imp p hf)⟩
    exact Nat.le_of_dvd (by omega) (Finset.prod_dvd_prod_of_subset _ _ id hsub)
  have hspec := hmain T D_Q (A * D_Q) a b c hT hDQ_pos ha hb hcop habc
  dsimp only at hspec
  -- Upgrade `R₁` to `R_rem`: `exp(C * f(R₁)) ≤ exp(4 * C * f(R_rem))` and `max 1 (X / B(R₁)) ≤ B(R_rem) * max 1 (X / B(R_rem))`!
  set f2 : ℝ := Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))
  have hexp_up : Real.exp (C * Real.log ((R₁ : ℝ) + 2) * ((log3R ((R₁ : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R₁ : ℝ) + 2))) ≤
      Real.exp (4 * C * f2) := by
    refine Real.exp_le_exp.mpr ?_
    have hm := mul_le_mul_of_nonneg_left (sharp_subpoly_f_mono_m123 hR1_pos hR1_le_R2) hC_pos.le
    dsimp only [f2] at hm ⊢; linarith only [hm]
  have hmax_up : ∀ X : ℝ, 0 ≤ X →
      max 1 (X / smallPartBudget R₁) ≤ smallPartBudget R_rem * max 1 (X / smallPartBudget R_rem) := fun X hX => by
    have hB1 : 1 ≤ smallPartBudget R₁ := smallPartBudget_ge_one R₁
    have hB2 : 1 ≤ smallPartBudget R_rem := smallPartBudget_ge_one R_rem
    have hB2_pos : 0 < smallPartBudget R_rem := by linarith only [hB2]
    refine max_le (le_trans hB2 (le_mul_of_one_le_right hB2_pos.le (le_max_left 1 _))) ?_
    have h1 : X / smallPartBudget R₁ ≤ X := div_le_self hX hB1
    have h2 : X = smallPartBudget R_rem * (X / smallPartBudget R_rem) := (mul_div_cancel₀ X hB2_pos.ne').symm
    have h3 : smallPartBudget R_rem * (X / smallPartBudget R_rem) ≤
        smallPartBudget R_rem * max 1 (X / smallPartBudget R_rem) :=
      mul_le_mul_of_nonneg_left (le_max_right 1 _) hB2_pos.le
    linarith only [h1, h2, h3]
  set B2 : ℝ := smallPartBudget R_rem
  have hB2_nn : 0 ≤ B2 := by linarith only [smallPartBudget_ge_one R_rem]
  have hT_up : (max 1 (((T : ℝ) * Real.log ((R : ℝ) + 2) + 2) / smallPartBudget R₁)) ^ (3 : ℕ) ≤
      B2 ^ (3 : ℕ) * (max 1 (((T : ℝ) * Real.log ((R : ℝ) + 2) + 2) / B2)) ^ (3 : ℕ) := by
    have hX : 0 ≤ (T : ℝ) * Real.log ((R : ℝ) + 2) + 2 := by
      have : 0 ≤ (T : ℝ) * Real.log ((R : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg T) (log_add_two_nonneg_m123 (Nat.cast_nonneg R))
      linarith only [this]
    have h := pow_le_pow_left₀ (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left 1 _)) (hmax_up _ hX) 3
    rwa [mul_pow] at h
  have hC_up : (excessConeLog (A * D_Q) R R₁) ^ (6 : ℕ) ≤
      B2 ^ (6 : ℕ) * (excessConeLog (A * D_Q) R R_rem) ^ (6 : ℕ) := by
    have hX : 0 ≤ (((A * D_Q : ℕ) : ℝ) * Real.log ((R : ℝ) + 2) + 2) := by
      have : 0 ≤ ((A * D_Q : ℕ) : ℝ) * Real.log ((R : ℝ) + 2) :=
        mul_nonneg (Nat.cast_nonneg _) (log_add_two_nonneg_m123 (Nat.cast_nonneg R))
      linarith only [this]
    have h1 := hmax_up _ hX
    have hnn : 0 ≤ max 1 ((((A * D_Q : ℕ) : ℝ) * Real.log ((R : ℝ) + 2) + 2) / smallPartBudget R₁) :=
      le_trans (by norm_num) (le_max_left 1 _)
    have h := pow_le_pow_left₀ hnn h1 6
    rw [mul_pow] at h; exact h
  have hD_up : (excessDenomLog D_Q R₁) ^ (6 : ℕ) ≤
      B2 ^ (6 : ℕ) * (excessDenomLog D_Q R_rem) ^ (6 : ℕ) := by
    have h1 := hmax_up _ (log_add_two_nonneg_m123 (Nat.cast_nonneg D_Q))
    have hnn : 0 ≤ max 1 (Real.log ((D_Q : ℝ) + 2) / smallPartBudget R₁) :=
      le_trans (by norm_num) (le_max_left 1 _)
    have h := pow_le_pow_left₀ hnn h1 6
    rw [mul_pow] at h; exact h
  have hB2_15 : B2 ^ (15 : ℕ) ≤ Real.exp (30 * f2) := by
    have h := pow_le_pow_left₀ hB2_nn (smallPartBudget_le_exp_two_f_m123 hR2_pos) 15
    rw [← Real.exp_natCast_mul] at h
    have heq : ((15 : ℕ) : ℝ) * (2 * f2) = 30 * f2 := by push_cast; ring
    rwa [heq] at h
  have hm1 := mul_le_mul hexp_up hT_up (by positivity) (Real.exp_pos _).le
  have hm2 := mul_le_mul hm1 hC_up (by positivity) (by positivity)
  have hm3 := mul_le_mul hm2 hD_up (by positivity) (by positivity)
  have hexp_tot : Real.exp (4 * C * f2) * B2 ^ (15 : ℕ) ≤ Real.exp ((4 * C + 30) * f2) := by
    have h := mul_le_mul_of_nonneg_left hB2_15 (Real.exp_pos (4 * C * f2)).le
    rw [← Real.exp_add] at h
    have heq : 4 * C * f2 + 30 * f2 = (4 * C + 30) * f2 := by ring
    rwa [heq] at h
  have hfin := mul_le_mul_of_nonneg_right hexp_tot
    (by positivity : 0 ≤ (max 1 (((T : ℝ) * Real.log ((R : ℝ) + 2) + 2) / B2)) ^ (3 : ℕ) *
      (excessConeLog (A * D_Q) R R_rem) ^ (6 : ℕ) * (excessDenomLog D_Q R_rem) ^ (6 : ℕ))
  have hstep := le_trans hspec hm3
  have hrw : (4 * C + 30) * f2 = (4 * C + 30) * Real.log ((R_rem : ℝ) + 2) *
      ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by dsimp only [f2]; ring
  rw [hrw] at hfin
  linarith only [hstep, hfin,
    show Real.exp (4 * C * f2) * (B2 ^ (3 : ℕ) * (max 1 (((T : ℝ) * Real.log ((R : ℝ) + 2) + 2) / B2)) ^ (3 : ℕ)) *
        (B2 ^ (6 : ℕ) * (excessConeLog (A * D_Q) R R_rem) ^ (6 : ℕ)) *
        (B2 ^ (6 : ℕ) * (excessDenomLog D_Q R_rem) ^ (6 : ℕ)) =
      (Real.exp (4 * C * f2) * B2 ^ (15 : ℕ)) *
        ((max 1 (((T : ℝ) * Real.log ((R : ℝ) + 2) + 2) / B2)) ^ (3 : ℕ) *
          (excessConeLog (A * D_Q) R R_rem) ^ (6 : ℕ) * (excessDenomLog D_Q R_rem) ^ (6 : ℕ)) by ring,
    show Real.exp ((4 * C + 30) * Real.log ((R_rem : ℝ) + 2) *
          ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
        ((max 1 (((T : ℝ) * Real.log ((R : ℝ) + 2) + 2) / B2)) ^ (3 : ℕ) *
          (excessConeLog (A * D_Q) R R_rem) ^ (6 : ℕ) * (excessDenomLog D_Q R_rem) ^ (6 : ℕ)) =
      Real.exp ((4 * C + 30) * Real.log ((R_rem : ℝ) + 2) *
          ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
        (max 1 (((T : ℝ) * Real.log ((R : ℝ) + 2) + 2) / B2)) ^ (3 : ℕ) *
        (excessConeLog (A * D_Q) R R_rem) ^ (6 : ℕ) * (excessDenomLog D_Q R_rem) ^ (6 : ℕ) by ring]

/-- **따름정리 123.8 (`unconditional_global_polylog_abc_of_poly_threshold_and_rational_cone`)**:
**다항 문턱 $T \le (\log R)^A$ + 다항 원뿔 $N \le (\log R)^B$ + 초지수 분모 $\log(D + 2) \le (\log R)^E$ 순수 다항로그 `abc`!**
잔여 근기 $R_{\mathrm{rem}}$이 초다항로그 크기 $\log(R_{\mathrm{rem}} + 2)\frac{L_3^3}{L_2} \le F \log_2(R + 2)$ 이하이면
(즉, $v_p \le (\log R)^A$인 소수들과 $D \cdot v_p \in \{e_2, \dots, N e_2\}$인 소수들이 무제한으로 존재해도!),
순수 다항로그 상계 $\log c \le (\log(R + 2))^{C_{A, B, E, F}}$가 성립한다! -/
theorem unconditional_global_polylog_abc_of_poly_threshold_and_rational_cone
    (A B E F : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    ∃ C_exp : ℝ, 0 < C_exp ∧
      ∀ (T D N a b c : ℕ), 1 ≤ T → 1 ≤ D → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let R : ℕ := rad (a * b * c)
        let e2 : ℕ := (a * b * c).factorization 2
        let R_rem : ℕ := coneThresholdRemRad T D N e2 (a * b * c)
        (T : ℝ) ≤ (Real.log ((R : ℝ) + 2)) ^ A →
        (N : ℝ) ≤ (Real.log ((R : ℝ) + 2)) ^ B →
        Real.log ((D : ℝ) + 2) ≤ (Real.log ((R : ℝ) + 2)) ^ E →
        Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) ≤
          F * Real.log (Real.log ((R : ℝ) + 2)) →
        Real.log (c : ℝ) ≤ (Real.log ((R : ℝ) + 2)) ^ C_exp := by
  obtain ⟨C, hC_pos, hmain⟩ := unconditional_global_cone_threshold_sharp_subpoly_abc
  refine ⟨C * F + 3 * A + 6 * B + 6 * E + 45, by positivity, fun T D N a b c hT hD ha hb hcop habc => ?_⟩
  intro R e2 R_rem hT_bd hN_bd hD_bd hRem_bd
  have hspec := hmain T D N a b c hT hD ha hb hcop habc
  dsimp only at hspec
  have hR_pos : 1 ≤ R := by
    unfold R rad; exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos).ne'
  have hR2 : 2 ≤ R := by
    have h2 : 2 ∈ (a * b * c).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_abc_of_add habc, by have := Nat.mul_pos (Nat.mul_pos (by omega : 0 < a) (by omega : 0 < b)) (by omega : 0 < c); omega⟩
    exact Nat.le_of_dvd (by omega) (Finset.dvd_prod_of_mem id h2)
  set LR : ℝ := Real.log ((R : ℝ) + 2)
  have hLR_ge_log4 : Real.log 4 ≤ LR :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ R + 2))
  have hlog4_ge : (1.35 : ℝ) ≤ Real.log 4 := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith only [h4, Real.log_two_gt_d9]
  have hLR_ge1 : 1 ≤ LR := by linarith only [hlog4_ge, hLR_ge_log4]
  have hLR_pos : 0 < LR := by linarith only [hLR_ge1]
  have hexp_le : Real.exp (C * Real.log ((R_rem : ℝ) + 2) *
      ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) ≤ LR ^ (C * F) := by
    rw [Real.rpow_def_of_pos hLR_pos]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left hRem_bd hC_pos.le
    linarith only [h1,
      show C * (Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) =
        C * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) by ring,
      show Real.log LR * (C * F) = C * (F * Real.log LR) by ring]
  have hT_le : max 1 (((T : ℝ) * LR + 2) / smallPartBudget R_rem) ≤ 3 * LR ^ (A + 1) := by
    have hdiv := div_le_self (by positivity : 0 ≤ (T : ℝ) * LR + 2) (smallPartBudget_ge_one R_rem)
    have h1 : (T : ℝ) * LR ≤ LR ^ (A + 1) := by
      have h := mul_le_mul_of_nonneg_right hT_bd hLR_pos.le
      rwa [← Real.rpow_add_one hLR_pos.ne'] at h
    have h2 : (1 : ℝ) ≤ LR ^ (A + 1) := Real.one_le_rpow hLR_ge1 (by linarith only [hA])
    exact max_le (by linarith only [h2]) (by linarith only [hdiv, h1, h2])
  have hN_le : excessConeLog N R R_rem ≤ 3 * LR ^ (B + 1) := by
    unfold excessConeLog
    have hdiv := div_le_self (by positivity : 0 ≤ (N : ℝ) * LR + 2) (smallPartBudget_ge_one R_rem)
    have h1 : (N : ℝ) * LR ≤ LR ^ (B + 1) := by
      have h := mul_le_mul_of_nonneg_right hN_bd hLR_pos.le
      rwa [← Real.rpow_add_one hLR_pos.ne'] at h
    have h2 : (1 : ℝ) ≤ LR ^ (B + 1) := Real.one_le_rpow hLR_ge1 (by linarith only [hB])
    exact max_le (by linarith only [h2]) (by linarith only [hdiv, h1, h2])
  have hD_le : excessDenomLog D R_rem ≤ LR ^ E := by
    unfold excessDenomLog
    have hdiv := div_le_self (log_add_two_nonneg_m123 (Nat.cast_nonneg D)) (smallPartBudget_ge_one R_rem)
    exact max_le (Real.one_le_rpow hLR_ge1 hE) (le_trans hdiv hD_bd)
  have h3_9_le : (3 : ℝ) ^ (9 : ℕ) ≤ LR ^ (36 : ℝ) := by
    have h1 : (3 : ℝ) ^ (9 : ℕ) ≤ (1.35 : ℝ) ^ (36 : ℕ) := by norm_num
    have h2 : (1.35 : ℝ) ^ (36 : ℕ) ≤ LR ^ (36 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (le_trans hlog4_ge hLR_ge_log4) 36
    rw [← Real.rpow_natCast LR 36] at h2
    exact_mod_cast le_trans h1 h2
  have hT3 : (max 1 (((T : ℝ) * LR + 2) / smallPartBudget R_rem)) ^ (3 : ℕ) ≤ (3 : ℝ) ^ (3 : ℕ) * LR ^ (3 * A + 3) := by
    have h := pow_le_pow_left₀ (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left 1 _)) hT_le 3
    rw [mul_pow, ← Real.rpow_natCast (LR ^ (A + 1)) 3, ← Real.rpow_mul hLR_pos.le] at h
    have heq : (A + 1) * ((3 : ℕ) : ℝ) = 3 * A + 3 := by push_cast; ring
    rwa [heq] at h
  have hN6 : (excessConeLog N R R_rem) ^ (6 : ℕ) ≤ (3 : ℝ) ^ (6 : ℕ) * LR ^ (6 * B + 6) := by
    have h := pow_le_pow_left₀ (by linarith only [excessConeLog_ge_one N R R_rem]) hN_le 6
    rw [mul_pow, ← Real.rpow_natCast (LR ^ (B + 1)) 6, ← Real.rpow_mul hLR_pos.le] at h
    have heq : (B + 1) * ((6 : ℕ) : ℝ) = 6 * B + 6 := by push_cast; ring
    rwa [heq] at h
  have hD6 : (excessDenomLog D R_rem) ^ (6 : ℕ) ≤ LR ^ (6 * E) := by
    have h := pow_le_pow_left₀ (by linarith only [excessDenomLog_ge_one D R_rem]) hD_le 6
    rw [← Real.rpow_natCast (LR ^ E) 6, ← Real.rpow_mul hLR_pos.le] at h
    have heq : E * ((6 : ℕ) : ℝ) = 6 * E := by push_cast; ring
    rwa [heq] at h
  have hm1 := mul_le_mul hexp_le hT3 (by positivity) (Real.rpow_pos_of_pos hLR_pos _).le
  have hm2 := mul_le_mul hm1 hN6 (by positivity) (by positivity)
  have hm3 := mul_le_mul hm2 hD6 (by positivity) (by positivity)
  have hstep := le_trans hspec hm3
  have hrpow_comb : LR ^ (C * F) * ((3 : ℝ) ^ (3 : ℕ) * LR ^ (3 * A + 3)) *
      ((3 : ℝ) ^ (6 : ℕ) * LR ^ (6 * B + 6)) * LR ^ (6 * E) ≤
      LR ^ (C * F + 3 * A + 6 * B + 6 * E + 45) := by
    have heq1 : LR ^ (C * F) * ((3 : ℝ) ^ (3 : ℕ) * LR ^ (3 * A + 3)) *
        ((3 : ℝ) ^ (6 : ℕ) * LR ^ (6 * B + 6)) * LR ^ (6 * E) =
        (3 : ℝ) ^ (9 : ℕ) * (LR ^ (C * F) * LR ^ (3 * A + 3) * LR ^ (6 * B + 6) * LR ^ (6 * E)) := by ring
    rw [heq1]
    have hmul := mul_le_mul_of_nonneg_right h3_9_le (by positivity : 0 ≤ LR ^ (C * F) * LR ^ (3 * A + 3) * LR ^ (6 * B + 6) * LR ^ (6 * E))
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
        ← Real.rpow_add hLR_pos, ← Real.rpow_add hLR_pos, ← Real.rpow_add hLR_pos, ← Real.rpow_add hLR_pos] at hmul
    have hexp_eq : (36 : ℝ) + (C * F + (3 * A + 3) + (6 * B + 6) + 6 * E) = C * F + 3 * A + 6 * B + 6 * E + 45 := by ring
    rw [hexp_eq] at hmul
    linarith only [hmul,
      show (3 : ℝ) ^ (9 : ℕ) * (LR ^ (C * F) * LR ^ (3 * A + 3) * LR ^ (6 * B + 6) * LR ^ (6 * E)) =
        (3 : ℝ) ^ (9 : ℕ) * LR ^ (C * F) * LR ^ (3 * A + 3) * LR ^ (6 * B + 6) * LR ^ (6 * E) by ring]
  exact le_trans hstep hrpow_comb

/-- **따름정리 123.9 (`unconditional_global_rational_cone_split_sharp_subpoly_frey_szpiro`)**:
**Frey–Szpiro 타원곡선 버전!**
임의의 $D \ge 1, N \in \mathbb{N}$, 임의의 소인수 부분집합 $S_{\mathrm{small}}$, 서로소 $a + b = c$에 대해,
Frey 곡선의 최소 판별식 $\Delta = 16 (abc)^2$의 로그 상계! -/
theorem unconditional_global_rational_cone_split_sharp_subpoly_frey_szpiro :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D N a b c : ℕ) (S_small : Finset ℕ),
        1 ≤ D → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let e2 : ℕ := (a * b * c).factorization 2
        let R_rem : ℕ := coneRemRad S_small D N e2 (a * b * c)
        let M_sm : ℕ := coneSmallPart S_small (a * b * c)
        let R : ℕ := rad (a * b * c)
        Real.log ((16 * (a * b * c) ^ (2 : ℕ) : ℕ) : ℝ) ≤
          Real.exp (C * Real.log ((R_rem : ℝ) + 2) *
              ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
            (excessSmallLog M_sm R_rem) ^ (3 : ℕ) *
            (excessConeLog N R R_rem) ^ (6 : ℕ) *
            (excessDenomLog D R_rem) ^ (6 : ℕ) := by
  obtain ⟨C, hC_pos, hmain⟩ := unconditional_global_rational_cone_split_sharp_subpoly_abc
  refine ⟨C + 4, by positivity, fun D N a b c S_small hD ha hb hcop habc => ?_⟩
  intro e2 R_rem M_sm R
  have hspec := hmain D N a b c S_small hD ha hb hcop habc
  dsimp only at hspec
  have hc2 : 2 ≤ c := by omega
  have hlogc_ge : (1 : ℝ) / 2 ≤ Real.log (c : ℝ) :=
    le_trans log_two_ge_half_m123 (Real.log_le_log (by norm_num) (by exact_mod_cast hc2))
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
    have hR1 : 1 ≤ R_rem := coneRemRad_pos S_small D N e2 (a * b * c)
    set x : ℝ := Real.log ((R_rem : ℝ) + 2)
    have hx_ge1 : 1 ≤ x :=
      le_trans log_three_ge_one_m123 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R_rem + 2)))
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
      rw [div_le_div_iff₀ (by norm_num) (lt_trans zero_lt_one (log2R_gt_one_m123 _))]
      linarith only [hL2_le]
    have hL3_ge1 : 1 ≤ (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) := one_le_pow₀ (log3R_gt_one_m123 _).le
    have harg_ge3 : 3 ≤ 4 * x * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by
      have hpos : 0 < x / log2R ((R_rem : ℝ) + 2) := div_pos (by linarith only [hx_ge1]) (lt_trans zero_lt_one (log2R_gt_one_m123 _))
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
      (excessSmallLog M_sm R_rem) ^ (3 : ℕ) * (excessConeLog N R R_rem) ^ (6 : ℕ) * (excessDenomLog D R_rem) ^ (6 : ℕ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (by linarith only [excessSmallLog_ge_one M_sm R_rem]) 3))
      (pow_nonneg (by linarith only [excessConeLog_ge_one N R R_rem]) 6))
      (pow_nonneg (by linarith only [excessDenomLog_ge_one D R_rem]) 6)
  have hfin := mul_le_mul_of_nonneg_right h12_le_exp hrhs_nn
  have hexp_eq : Real.exp (4 * Real.log ((R_rem : ℝ) + 2) *
        ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
      (Real.exp (C * Real.log ((R_rem : ℝ) + 2) *
        ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
        (excessSmallLog M_sm R_rem) ^ (3 : ℕ) * (excessConeLog N R R_rem) ^ (6 : ℕ) * (excessDenomLog D R_rem) ^ (6 : ℕ)) =
      Real.exp ((C + 4) * Real.log ((R_rem : ℝ) + 2) *
        ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
        (excessSmallLog M_sm R_rem) ^ (3 : ℕ) * (excessConeLog N R R_rem) ^ (6 : ℕ) * (excessDenomLog D R_rem) ^ (6 : ℕ) := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← Real.exp_add]
    congr 4; ring
  linarith only [hΔ_le, hmul, hfin, hexp_eq]

end GlobalRationalConeSharpAbc

end AbcResearch