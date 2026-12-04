import AbcResearch.Slab.CompositeRadicalDyadicShearedAbcUnboundedThirdTerm

/-!
# 모듈 113: 가중 이진-버킷 합성 근기 무제한 제3항 `abc` 주 정리 및 $S$-단위 + 제곱충만 방정식 부다항식 상계
# (`CompositeRadicalDyadicUnboundedThirdTermAbcTheorems`)

모듈 112(`CompositeRadicalDyadicShearedAbcUnboundedThirdTerm`)의
합성 근기 $p$-진 묶음 상계(`bundled_padic_composite_radical_bound`)와
합성 무제곱 법 $M_S$ 다중-스케일 전단 소멸 엔진(`composite_bundled_multiscale_sheared_kill`)을
**가중 이진 지수 버킷 이분법(`exists_weighted_dyadic_largeVal_bucket_dichotomy`)**,
모듈 62(`unconditional_global_sharp_subpolynomial_abc`),
모듈 93(`minimax_valuation_spectrum_archimedean_abc`)와 결합하여
**제3항 $z$의 고지수 소인수 개수 $|S_{>T}(z)|$, 전체 소인수 개수 $\omega(z)$, 심지어 $R \gg M_z$에도
전혀 오염되지 않는 순수 부다항식-$M_z$ `abc` 정리** (`sorry`, `admit`, 커스텀 `axiom` 0개)를 증명한다:

1. **정리 113.0 (`exists_weighted_dyadic_largeVal_bucket_dichotomy`)**:
   $\log M_j$ 가중 평균을 통해, 임의의 $\varepsilon > 0$에 대해 이진 버킷 $S_j$ 중
   - $M_j > M_a^{\varepsilon/2}$이면서 비중 $\gamma_j \ge \frac{\varepsilon}{16} \frac{W_{\mathrm{tot}}}{H}$ (**$R, H, B$ 완전 무관!**)인 버킷이 존재하거나,
   - $M_j \le M_a^{\varepsilon/2}$이면서 $\frac{3}{4} W_{\mathrm{tot}} \le B \cdot W_j$인 버킷이 존재한다.

2. **주 정리 113.1 (`unconditional_composite_radical_unbounded_third_term_abc`)**:
   절대 상수 $C_M > 0$가 존재하여, 모든 쌍별 서로소 $x, y, z \ge 1$ ($x + y = z$ 또는 $y + z = x$)와
   모든 임계치 $T \ge 1$에 대해 ($R = \operatorname{rad}(xyz)$, $k_{xy} = |S_{>T}(xy)|$,
   $M_z = \prod_{p \in S_{>T}(z)} p$, $c_{\max} = \max(x, \max(y, z))$):
   $$\log c_{\max} \;\le\;
     \exp\!\left(C_M \cdot \frac{\log(M_z + 2) \cdot (\log_3(M_z + 2))^3}{\log_2(M_z + 2)}\right)
     \cdot T^2 (\log(T + 2) + 2)^6 \cdot
     \exp\!\bigl(3000 (k_{xy} + 1)(\log(k_{xy} + 2) + \log(\log R + 2))\bigr).$$
   **$M_z \to \infty$에서 $R$이 아무리 크고 $|S_{>T}(z)|, \omega(z)$가 무한히 발산해도 순수 부다항식 $(M_z)^{o(1)}$!**

3. **따름정리 113.2 (`unconditional_sunit_plus_sunit_eq_squarefull_subpoly_abc`)**:
   서로소 $a + b = d w^2$ ($d$ 무제곱, $k_S = \omega(ab)$, $W = \operatorname{rad}(w)$)에서
   $\omega(w)$가 무제한이어도 $\log(d w^2)$는 $W$에 대해 순수 부다항식 $W^{O((\log_3 W)^3 / \log_2 W)}$로 억제된다!
-/

namespace AbcResearch

open Nat Finset
open scoped Classical

section CompositeRadicalUnboundedThirdTerm

/-- **정리 113.0 (`exists_weighted_dyadic_largeVal_bucket_dichotomy` — 가중 이진 지수 버킷 이분법)**:
임의의 $a$, $T \ge 1$, $B \ge 1$, $\varepsilon > 0$에 대해 `largeValPrimes a T`를 이진 지수 버킷
$S_j = \{p \in S_{>T}(a) : 2^j \le v_p(a) < 2^{j+1}\}$로 분할하면,
$\log M_j$ 가중 평균에 의해 다음 두 경우 중 하나를 만족하는 $j \in [1, B]$가 존재한다:
1. $M_j > M_a^{\varepsilon/2}$이고 $\frac{\varepsilon}{16} W_{\mathrm{tot}} \le 2^j \log M_j$ ($B$에 완전 무관!),
2. $M_j \le M_a^{\varepsilon/2}$이고 $\frac{3}{4} W_{\mathrm{tot}} \le B \cdot \sum_{p \in S_j} v_p(a) \log p$. -/
theorem exists_weighted_dyadic_largeVal_bucket_dichotomy
    {a T B : ℕ} {ε : ℝ} (hT : 1 ≤ T) (hB : 1 ≤ B) (hε_pos : 0 < ε)
    (hvp_lt : ∀ p ∈ a.primeFactors, a.factorization p < 2 ^ (B + 1))
    (hMa_ge2 : 2 ≤ ∏ p ∈ largeValPrimes a T, p)
    (hW_pos : 0 < ∑ p ∈ largeValPrimes a T, (a.factorization p : ℝ) * Real.log (p : ℝ)) :
    let M_a : ℕ := ∏ p ∈ largeValPrimes a T, p
    let W_tot : ℝ := ∑ p ∈ largeValPrimes a T, (a.factorization p : ℝ) * Real.log (p : ℝ)
    ∃ j ∈ Finset.Icc 1 B,
      let S_j := (largeValPrimes a T).filter (fun p => 2 ^ j ≤ a.factorization p ∧ a.factorization p < 2 ^ (j + 1))
      let M_j : ℕ := ∏ p ∈ S_j, p
      ((M_a : ℝ) ^ (ε / 2) < (M_j : ℝ) ∧
        (ε / 16) * W_tot ≤ ((2 ^ j : ℕ) : ℝ) * Real.log (M_j : ℝ)) ∨
      ((M_j : ℝ) ≤ (M_a : ℝ) ^ (ε / 2) ∧
        (3 / 4 : ℝ) * W_tot ≤ (B : ℝ) * (∑ p ∈ S_j, (a.factorization p : ℝ) * Real.log (p : ℝ))) := by
  intro M_a W_tot
  let S_fn : ℕ → Finset ℕ := fun j =>
    (largeValPrimes a T).filter (fun p => 2 ^ j ≤ a.factorization p ∧ a.factorization p < 2 ^ (j + 1))
  let M_fn : ℕ → ℕ := fun j => ∏ p ∈ S_fn j, p
  let W_fn : ℕ → ℝ := fun j => ∑ p ∈ S_fn j, (a.factorization p : ℝ) * Real.log (p : ℝ)
  have hcov : largeValPrimes a T = (Finset.Icc 1 B).biUnion S_fn := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_Icc, S_fn, Finset.mem_filter]
    constructor
    · intro hp
      rcases Finset.mem_filter.mp hp with ⟨hp_pf, hp_gtT⟩
      set v := a.factorization p
      have hv2 : 2 ≤ v := by omega
      have hv_lt : v < 2 ^ (B + 1) := hvp_lt p hp_pf
      set j := Nat.log 2 v
      have hj1 : 1 ≤ j := by
        have : 1 = Nat.log 2 2 := by decide
        rw [this]; exact Nat.log_mono_right hv2
      have hjB : j ≤ B := by
        by_contra hgt; push Not at hgt
        have h1 : 2 ^ (B + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ j ≤ v := Nat.pow_log_le_self 2 (by omega)
        omega
      exact ⟨j, ⟨hj1, hjB⟩, hp, Nat.pow_log_le_self 2 (by omega),
        Nat.lt_pow_succ_log_self (by norm_num) v⟩
    · rintro ⟨_, _, hp, _, _⟩; exact hp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 B) : Set ℕ) S_fn := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hsum_W : ∑ j ∈ Finset.Icc 1 B, W_fn j = W_tot := by
    dsimp only [W_tot]; conv_rhs => rw [hcov]
    exact (Finset.sum_biUnion hdisj).symm
  have hprod_M : ∏ j ∈ Finset.Icc 1 B, M_fn j = M_a := by
    dsimp only [M_a]; conv_rhs => rw [hcov]
    exact (Finset.prod_biUnion hdisj).symm
  have hMfn_pos : ∀ j ∈ Finset.Icc 1 B, 1 ≤ M_fn j := fun j _ =>
    Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).pos
  have hsum_logM : ∑ j ∈ Finset.Icc 1 B, Real.log (M_fn j : ℝ) = Real.log (M_a : ℝ) := by
    rw [← Real.log_prod (fun j hj => by exact_mod_cast (show 0 < M_fn j from hMfn_pos j hj).ne'),
        ← Nat.cast_prod, hprod_M]
  have hlogMa_pos : 0 < Real.log (M_a : ℝ) := Real.log_pos (by exact_mod_cast hMa_ge2)
  have hMa_pos : (0 : ℝ) < (M_a : ℝ) := by exact_mod_cast (by omega : 0 < M_a)
  -- Partition `Icc 1 B` into `Heavy` and `Light` buckets:
  let Heavy : Finset ℕ :=
    (Finset.Icc 1 B).filter (fun j => (1 / 4 : ℝ) * (Real.log (M_fn j : ℝ) / Real.log (M_a : ℝ)) * W_tot ≤ W_fn j)
  let Light : Finset ℕ :=
    (Finset.Icc 1 B).filter (fun j => ¬ ((1 / 4 : ℝ) * (Real.log (M_fn j : ℝ) / Real.log (M_a : ℝ)) * W_tot ≤ W_fn j))
  have hLight_le : ∑ j ∈ Light, W_fn j ≤ (1 / 4 : ℝ) * W_tot := by
    have h1 : ∑ j ∈ Light, W_fn j ≤
        ∑ j ∈ Light, (1 / 4 : ℝ) * (Real.log (M_fn j : ℝ) / Real.log (M_a : ℝ)) * W_tot := by
      refine Finset.sum_le_sum fun j hj => ?_
      exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hj).2)
    have h2 : ∑ j ∈ Light, (1 / 4 : ℝ) * (Real.log (M_fn j : ℝ) / Real.log (M_a : ℝ)) * W_tot =
        (1 / 4 : ℝ) * W_tot * ((∑ j ∈ Light, Real.log (M_fn j : ℝ)) / Real.log (M_a : ℝ)) := by
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    have hlog_sub : ∑ j ∈ Light, Real.log (M_fn j : ℝ) ≤ Real.log (M_a : ℝ) := by
      rw [← hsum_logM]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j hj _ => ?_
      exact Real.log_nonneg (by exact_mod_cast hMfn_pos j hj)
    have hdiv_le1 : (∑ j ∈ Light, Real.log (M_fn j : ℝ)) / Real.log (M_a : ℝ) ≤ 1 :=
      (div_le_one hlogMa_pos).mpr hlog_sub
    calc ∑ j ∈ Light, W_fn j
        ≤ (1 / 4 : ℝ) * W_tot * ((∑ j ∈ Light, Real.log (M_fn j : ℝ)) / Real.log (M_a : ℝ)) := by
          linarith only [h1, h2]
      _ ≤ (1 / 4 : ℝ) * W_tot * 1 := mul_le_mul_of_nonneg_left hdiv_le1 (by linarith only [hW_pos])
      _ = (1 / 4 : ℝ) * W_tot := mul_one _
  have hHeavy_ge : (3 / 4 : ℝ) * W_tot ≤ ∑ j ∈ Heavy, W_fn j := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 B)
      (fun j => (1 / 4 : ℝ) * (Real.log (M_fn j : ℝ) / Real.log (M_a : ℝ)) * W_tot ≤ W_fn j) W_fn
    change (∑ j ∈ Heavy, W_fn j) + (∑ j ∈ Light, W_fn j) = ∑ j ∈ Finset.Icc 1 B, W_fn j at hpart
    linarith only [hpart, hsum_W, hLight_le]
  by_cases hbig : ∃ j ∈ Heavy, (M_a : ℝ) ^ (ε / 2) < (M_fn j : ℝ)
  · obtain ⟨j₀, hj₀H, hj₀big⟩ := hbig
    have hj₀_mem : j₀ ∈ Finset.Icc 1 B := (Finset.mem_filter.mp hj₀H).1
    have hj₀_heavy : (1 / 4 : ℝ) * (Real.log (M_fn j₀ : ℝ) / Real.log (M_a : ℝ)) * W_tot ≤ W_fn j₀ :=
      (Finset.mem_filter.mp hj₀H).2
    have hlog_ge : ε / 2 ≤ Real.log (M_fn j₀ : ℝ) / Real.log (M_a : ℝ) := by
      rw [le_div_iff₀ hlogMa_pos]
      have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hMa_pos _) hj₀big
      rw [Real.log_rpow hMa_pos] at h1; linarith only [h1]
    have hW_ge : (ε / 8) * W_tot ≤ W_fn j₀ := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)) hW_pos.le
      linarith only [h1, hj₀_heavy]
    have hW_le : W_fn j₀ ≤ 2 * ((2 ^ j₀ : ℕ) : ℝ) * Real.log (M_fn j₀ : ℝ) := by
      have hlog_prod : Real.log (M_fn j₀ : ℝ) = ∑ p ∈ S_fn j₀, Real.log (p : ℝ) := by
        dsimp only [M_fn]; rw [Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).ne_zero
      rw [hlog_prod, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hvp_lt' : a.factorization p < 2 ^ (j₀ + 1) := (Finset.mem_filter.mp hp).2.2
      have hvp_le : (a.factorization p : ℝ) ≤ 2 * ((2 ^ j₀ : ℕ) : ℝ) := by
        have : a.factorization p ≤ 2 * 2 ^ j₀ := by rw [_root_.pow_succ'] at hvp_lt'; omega
        exact_mod_cast this
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).one_le)
      exact mul_le_mul_of_nonneg_right hvp_le hlogp_nn
    exact ⟨j₀, hj₀_mem, Or.inl ⟨hj₀big, by linarith only [hW_ge, hW_le]⟩⟩
  · push Not at hbig
    have hHeavy_ne : Heavy.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hHeavy_ge; linarith only [hHeavy_ge, hW_pos]
    obtain ⟨j₀, hj₀H, hj₀_max⟩ := Finset.exists_max_image Heavy W_fn hHeavy_ne
    have hj₀_mem : j₀ ∈ Finset.Icc 1 B := (Finset.mem_filter.mp hj₀H).1
    have hcard_le : (Heavy.card : ℝ) ≤ (B : ℝ) := by
      have h1 : Heavy.card ≤ (Finset.Icc 1 B).card := Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (Finset.Icc 1 B).card = B := by rw [Nat.card_Icc]; omega
      exact_mod_cast (by omega : Heavy.card ≤ B)
    have hWj0_nn : 0 ≤ W_fn j₀ := Finset.sum_nonneg fun p hp =>
      mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).one_le))
    have havg : (3 / 4 : ℝ) * W_tot ≤ (B : ℝ) * W_fn j₀ := by
      calc (3 / 4 : ℝ) * W_tot ≤ ∑ j ∈ Heavy, W_fn j := hHeavy_ge
        _ ≤ ∑ _j ∈ Heavy, W_fn j₀ := Finset.sum_le_sum fun j hj => hj₀_max j hj
        _ = (Heavy.card : ℝ) * W_fn j₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (B : ℝ) * W_fn j₀ := mul_le_mul_of_nonneg_right hcard_le hWj0_nn
    exact ⟨j₀, hj₀_mem, Or.inr ⟨hbig j₀ hj₀H, havg⟩⟩

private lemma ten_le_exp_three_m113 : (10 : ℝ) ≤ Real.exp 3 := by
  have he25 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : ((5 / 2 : ℝ)) ^ (3 : ℕ) ≤ (Real.exp 1) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) he25.le 3
  rw [← Real.exp_natCast_mul] at h3; norm_num at h3; linarith only [h3]

private lemma ten_pow_le_exp_three_mul_m113 (n : ℕ) :
    (10 : ℝ) ^ n ≤ Real.exp (3 * (n : ℝ)) := by
  have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) ten_le_exp_three_m113 n
  rw [← Real.exp_natCast_mul] at h1
  simpa only [mul_comm (n : ℝ) (3 : ℝ)] using h1

private lemma self_bootstrap_log_cube_lt_m113 {A H₀ H : ℝ}
    (hA_nn : 0 ≤ A) (hH₀_big : Real.exp 8 ≤ H₀) (hH_gt : H₀ < H)
    (hbase : A * (Real.log (H₀ + 2) + 2) ^ (3 : ℕ) ≤ H₀) :
    A * (Real.log (H + 2) + 2) ^ (3 : ℕ) < H := by
  have hH₀_pos : 0 < H₀ := lt_of_lt_of_le (Real.exp_pos 8) hH₀_big
  have hH_pos : 0 < H := lt_trans hH₀_pos hH_gt
  set u : ℝ := H / H₀
  have hu_gt1 : 1 < u := (one_lt_div hH₀_pos).mpr hH_gt
  have hu_pos : 0 < u := lt_trans zero_lt_one hu_gt1
  set v : ℝ := u ^ ((1 : ℝ) / 3)
  have hv_gt1 : 1 < v := Real.one_lt_rpow hu_gt1 (by norm_num)
  have hv_pos : 0 < v := lt_trans zero_lt_one hv_gt1
  have hv3 : v ^ (3 : ℕ) = u := by
    dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
  set L₀ : ℝ := Real.log (H₀ + 2) + 2
  have hL₀_ge10 : (10 : ℝ) ≤ L₀ := by
    have h2 := Real.log_le_log (Real.exp_pos 8) (by linarith only [hH₀_big] : Real.exp 8 ≤ H₀ + 2)
    rw [Real.log_exp] at h2; dsimp only [L₀]; linarith only [h2]
  have hlogH_le : Real.log (H + 2) + 2 ≤ Real.log u + L₀ := by
    have hprod : H + 2 ≤ u * (H₀ + 2) := by
      have huH : u * H₀ = H := div_mul_cancel₀ H hH₀_pos.ne'
      nlinarith only [huH, hu_gt1]
    have h1 := Real.log_le_log (by linarith only [hH_pos]) hprod
    rw [Real.log_mul hu_pos.ne' (by linarith only [hH₀_pos])] at h1
    dsimp only [L₀]; linarith only [h1]
  have hlogu_le : Real.log u ≤ 3 * (v - 1) := by
    have h1 : Real.log u = 3 * Real.log v := by rw [← hv3, Real.log_pow]; push_cast; rfl
    linarith only [h1, Real.log_le_sub_one_of_pos hv_pos]
  have hlogH_lt : Real.log (H + 2) + 2 < L₀ * v := by
    have hstrict : 3 * (v - 1) + L₀ < L₀ * v := by nlinarith only [hL₀_ge10, hv_gt1]
    linarith only [hlogH_le, hlogu_le, hstrict]
  have hlogH_nn : 0 ≤ Real.log (H + 2) + 2 := by
    have : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_pos])
    linarith only [this]
  have hcube : (Real.log (H + 2) + 2) ^ (3 : ℕ) < L₀ ^ (3 : ℕ) * u := by
    have h1 := pow_lt_pow_left₀ hlogH_lt hlogH_nn (by norm_num : 3 ≠ 0)
    rw [mul_pow, hv3] at h1; exact h1
  by_cases hA0 : A = 0
  · subst hA0; simp [hH_pos]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    calc A * (Real.log (H + 2) + 2) ^ (3 : ℕ)
        < A * (L₀ ^ (3 : ℕ) * u) := mul_lt_mul_of_pos_left hcube hA_pos
      _ = (A * L₀ ^ (3 : ℕ)) * u := by ring
      _ ≤ H₀ * u := mul_le_mul_of_nonneg_right hbase hu_pos.le
      _ = H := mul_div_cancel₀ H hH₀_pos.ne'

private lemma cube_div_six_le_exp_m113 {x : ℝ} (hx : 0 ≤ x) : x ^ (3 : ℕ) / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, Nat.cast_mul, div_one, zero_add] at h
  have hx2 : 0 ≤ x ^ (2 : ℕ) / 2 := by positivity
  linarith only [h, hx, hx2]

private lemma log2R_gt_one_m113 (x : ℝ) : 1 < log2R x := by
  dsimp only [log2R]
  have h3 : Real.exp 1 < max 3 (Real.log x) :=
    lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3) (le_max_left 3 _)
  have := Real.log_lt_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this

private lemma log3R_gt_one_m113 (x : ℝ) : 1 < log3R x := by
  dsimp only [log3R]
  have h3 : Real.exp 1 < max 3 (log2R x) :=
    lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3) (le_max_left 3 _)
  have := Real.log_lt_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this

private lemma log_cube_le_64_rpow_m113 {x : ℝ} (hx : 1 ≤ x) :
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

private lemma large_M_exp_dominance_m113 {M : ℕ} {ε : ℝ}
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
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    linarith only [hL2M, h1, hlog3]
  have hL2M_eq : L2M = Real.log (Real.log ((M : ℝ) + 2)) := by
    dsimp only [L2M, log2R]; rw [max_eq_right hL1M_ge3]
  have hexp_L2M : Real.exp L2M = Real.log ((M : ℝ) + 2) := by
    rw [hL2M_eq, Real.exp_log (by linarith only [hL1M_ge3])]
  have hL2M_cube : L2M ^ (3 : ℕ) / 6 ≤ Real.exp L2M := cube_div_six_le_exp_m113 hL2M_pos.le
  have hL2M_sq : (10 : ℝ) ^ 30 ≤ L2M ^ (2 : ℕ) := by nlinarith only [hL2M]
  have hL2M_cb : (10 : ℝ) ^ 45 ≤ L2M ^ (3 : ℕ) := by
    rw [show L2M ^ (3 : ℕ) = L2M ^ (2 : ℕ) * L2M by ring]; nlinarith only [hL2M_sq, hL2M]
  have hexp_huge : (10 : ℝ) ^ 44 ≤ Real.exp L2M := by linarith only [hL2M_cube, hL2M_cb]
  have hM_ge2 : 2 ≤ M := by
    by_contra hlt; push Not at hlt
    have hM3 : (M : ℝ) + 2 ≤ 3 := by exact_mod_cast (by omega : M + 2 ≤ 3)
    have hlog3 : Real.log ((M : ℝ) + 2) ≤ 2 :=
      le_trans (Real.log_le_log (by positivity) hM3)
        (by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith)
    linarith only [hexp_L2M, hexp_huge, hlog3]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_r2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
  have hlogM_le : Real.log (M : ℝ) ≤ Real.exp L2M := by
    rw [hexp_L2M]; exact Real.log_le_log hM_pos (by linarith)
  have hlogM_ge : Real.exp L2M / 2 ≤ Real.log (M : ℝ) := by
    have hM2 : (M : ℝ) + 2 ≤ 2 * (M : ℝ) := by linarith only [hM_r2]
    have h1 : Real.log ((M : ℝ) + 2) ≤ Real.log (2 * (M : ℝ)) := Real.log_le_log (by positivity) hM2
    rw [Real.log_mul (by norm_num) hM_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    linarith only [hexp_L2M, hexp_huge, h1, hlog2]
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
        simpa only [show 3 * ((7 : ℕ) : ℝ) = 21 by norm_num] using ten_pow_le_exp_three_mul_m113 7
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

/-- 분리된 Goal 4 마감 보조정리 (`composite_subcase2b_goal4_close`, `γ ≥ (5 / 128) * ε`). -/
private lemma composite_subcase2b_goal4_close
    {M_top T k_xy k_tot : ℕ} {ε H L1R L2R_plus M_k LT S M_fejer_r U_cnt_r δ M_bud : ℝ}
    (hM_ge2 : 2 ≤ M_top) (hT : 1 ≤ T) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hL1R_pos : (1 / 2 : ℝ) < L1R) (hL2R_eq : L2R_plus = Real.log (L1R + 2))
    (hL2R_le_Mk : L2R_plus ≤ M_k) (hM_ge1 : 1 ≤ M_k) (hLT_ge2 : 2 ≤ LT)
    (hk_tot_le : (k_tot : ℝ) ≤ 2 * M_k)
    (hS_ge : (10 : ℝ) ^ 10 ≤ S)
    (hS10_le : S ^ (10 : ℕ) ≤ (M_top : ℝ) ^ (ε / 20))
    (heps2S : (1 : ℝ) ≤ ε ^ 2 * S)
    (hinv_δ : 1 / δ ≤ 260 * S ^ (2 : ℕ))
    (hMbud_pos : 0 < M_bud)
    (hinv_Mbud : 1 / M_bud ≤ 5200 * S ^ (2 : ℕ))
    (hMf_le : M_fejer_r ≤ (10 : ℝ) ^ 24 * S ^ (8 : ℕ))
    (hU_nn : 0 ≤ U_cnt_r)
    (hU_le : U_cnt_r ≤ (10 : ℝ) ^ 119 * (L1R + 2) ^ (2 : ℕ) * M_k ^ (2 : ℕ) * S ^ (42 : ℕ) *
      (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k))
    (hH_gt : (M_top : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) < H) :
    max (8 * (T : ℝ) * L1R)
        ((4 * M_fejer_r + 8 / δ + 2) * U_cnt_r * (k_tot : ℝ) * L1R) +
      (U_cnt_r * (16 * (k_tot : ℝ) * (T : ℝ) * L1R ^ 2 / (ε * S)) + 4 * (T : ℝ) * L1R) / M_bud < H := by
  set L : ℝ := L1R + 2
  have hL_ge2 : (2 : ℝ) ≤ L := by dsimp only [L]; linarith only [hL1R_pos]
  have hL_pos : 0 < L := by linarith only [hL_ge2]
  have hL1R_le_L : L1R ≤ L := by dsimp only [L]; linarith
  have hM_pos : (0 : ℝ) < (M_top : ℝ) := by exact_mod_cast (by omega : 0 < M_top)
  have hM_ge1' : (1 : ℝ) ≤ (M_top : ℝ) := by exact_mod_cast (by omega : 1 ≤ M_top)
  have hT_r1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hS_pos : 0 < S := by linarith only [hS_ge]
  have hS_ge1 : 1 ≤ S := by linarith only [hS_ge]
  have hL_exp : L = Real.exp L2R_plus := by rw [hL2R_eq, Real.exp_log hL_pos]
  have hL4 : L ^ (4 : ℕ) ≤ Real.exp (4 * M_k) := by
    rw [hL_exp, ← Real.exp_natCast_mul]; push_cast
    exact Real.exp_le_exp.mpr (by linarith only [hL2R_le_Mk])
  have hMk3 : M_k ^ (3 : ℕ) ≤ 6 * Real.exp M_k := by
    have := cube_div_six_le_exp_m113 (by linarith only [hM_ge1]); linarith only [this]
  have hS50 : S ^ (50 : ℕ) ≤ (M_top : ℝ) ^ (ε / 4) := by
    have h1 : (S ^ (10 : ℕ)) ^ (5 : ℕ) ≤ ((M_top : ℝ) ^ (ε / 20)) ^ (5 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hS10_le 5
    rw [← pow_mul] at h1
    rw [← Real.rpow_natCast ((M_top : ℝ) ^ (ε / 20)) 5, ← Real.rpow_mul hM_pos.le] at h1
    have hexp : ε / 20 * ((5 : ℕ) : ℝ) = ε / 4 := by push_cast; ring
    rw [hexp] at h1; exact h1
  have hS44 : S ^ (44 : ℕ) ≤ S ^ (50 : ℕ) := pow_le_pow_right₀ hS_ge1 (by norm_num)
  have hBase_ge1 : (1 : ℝ) ≤ M_k ^ (3 : ℕ) * S ^ (50 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k) := by
    have h1 : (1 : ℝ) ≤ M_k ^ (3 : ℕ) := one_le_pow₀ hM_ge1
    have h2 : (1 : ℝ) ≤ S ^ (50 : ℕ) := one_le_pow₀ hS_ge1
    have h3 : (1 : ℝ) ≤ (M_top : ℝ) ^ (2 * ε) := Real.one_le_rpow hM_ge1' (by positivity)
    have h4 : (1 : ℝ) ≤ Real.exp (17 * M_k) := Real.one_le_exp (by linarith only [hM_ge1])
    have h12 : (1 : ℝ) ≤ M_k ^ (3 : ℕ) * S ^ (50 : ℕ) := by nlinarith only [h1, h2]
    have h123 : (1 : ℝ) ≤ M_k ^ (3 : ℕ) * S ^ (50 : ℕ) * (M_top : ℝ) ^ (2 * ε) := by nlinarith only [h12, h3]
    nlinarith only [h123, h4]
  set B_big : ℝ := (10 : ℝ) ^ 145 * L ^ (4 : ℕ) * M_k ^ (3 : ℕ) * (T : ℝ) * S ^ (50 : ℕ) *
      (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k)
  have hcoef1 : 4 * M_fejer_r + 8 / δ + 2 ≤ 5 * (10 : ℝ) ^ 24 * S ^ (8 : ℕ) := by
    have h8d : 8 / δ ≤ 2080 * S ^ (2 : ℕ) := by
      have : 8 / δ = 8 * (1 / δ) := by ring
      rw [this]; linarith only [hinv_δ]
    have hS28 : S ^ (2 : ℕ) ≤ S ^ (8 : ℕ) := pow_le_pow_right₀ hS_ge1 (by norm_num)
    have h18 : (1 : ℝ) ≤ S ^ (8 : ℕ) := one_le_pow₀ hS_ge1
    linarith only [hMf_le, h8d, hS28, h18]
  have hterm1b : (4 * M_fejer_r + 8 / δ + 2) * U_cnt_r * (k_tot : ℝ) * L1R ≤ B_big := by
    have h1 : (4 * M_fejer_r + 8 / δ + 2) * U_cnt_r ≤
        (5 * (10 : ℝ) ^ 24 * S ^ (8 : ℕ)) *
        ((10 : ℝ) ^ 119 * L ^ (2 : ℕ) * M_k ^ (2 : ℕ) * S ^ (42 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k)) :=
      mul_le_mul hcoef1 hU_le hU_nn (by positivity)
    have h2 : (k_tot : ℝ) * L1R ≤ (2 * M_k) * L :=
      mul_le_mul hk_tot_le hL1R_le_L (by linarith only [hL1R_pos]) (by linarith only [hM_ge1])
    have h3 : ((4 * M_fejer_r + 8 / δ + 2) * U_cnt_r) * ((k_tot : ℝ) * L1R) ≤
        ((5 * (10 : ℝ) ^ 24 * S ^ (8 : ℕ)) *
         ((10 : ℝ) ^ 119 * L ^ (2 : ℕ) * M_k ^ (2 : ℕ) * S ^ (42 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k))) *
        ((2 * M_k) * L) :=
      mul_le_mul h1 h2 (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hL1R_pos])) (by positivity)
    have hL34 : L ^ (3 : ℕ) ≤ L ^ (4 : ℕ) := pow_le_pow_right₀ (by linarith only [hL_ge2]) (by norm_num)
    calc (4 * M_fejer_r + 8 / δ + 2) * U_cnt_r * (k_tot : ℝ) * L1R
        = ((4 * M_fejer_r + 8 / δ + 2) * U_cnt_r) * ((k_tot : ℝ) * L1R) := by ring
      _ ≤ (10 : ℝ) ^ 144 * L ^ (3 : ℕ) * M_k ^ (3 : ℕ) * S ^ (50 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k) := by
          linarith only [h3, show ((5 * (10 : ℝ) ^ 24 * S ^ (8 : ℕ)) *
            ((10 : ℝ) ^ 119 * L ^ (2 : ℕ) * M_k ^ (2 : ℕ) * S ^ (42 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k))) *
            ((2 * M_k) * L) =
            (10 : ℝ) ^ 144 * L ^ (3 : ℕ) * M_k ^ (3 : ℕ) * S ^ (50 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k) by ring]
      _ ≤ (10 : ℝ) ^ 145 * L ^ (4 : ℕ) * M_k ^ (3 : ℕ) * (T : ℝ) * S ^ (50 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k) := by
          have ha : (10 : ℝ) ^ 144 * L ^ (3 : ℕ) ≤ (10 : ℝ) ^ 145 * L ^ (4 : ℕ) * (T : ℝ) := by
            have h1' : (10 : ℝ) ^ 144 * L ^ (3 : ℕ) ≤ (10 : ℝ) ^ 145 * L ^ (4 : ℕ) :=
              mul_le_mul (by norm_num) hL34 (by positivity) (by positivity)
            exact le_trans h1' (le_mul_of_one_le_right (by positivity) hT_r1)
          have hb := mul_le_mul_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ M_k ^ (3 : ℕ) * S ^ (50 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k))
          linarith only [hb,
            show ((10 : ℝ) ^ 144 * L ^ (3 : ℕ)) * (M_k ^ (3 : ℕ) * S ^ (50 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k)) =
              (10 : ℝ) ^ 144 * L ^ (3 : ℕ) * M_k ^ (3 : ℕ) * S ^ (50 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k) by ring,
            show ((10 : ℝ) ^ 145 * L ^ (4 : ℕ) * (T : ℝ)) * (M_k ^ (3 : ℕ) * S ^ (50 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k)) =
              (10 : ℝ) ^ 145 * L ^ (4 : ℕ) * M_k ^ (3 : ℕ) * (T : ℝ) * S ^ (50 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k) by ring]
  have hterm1a : 8 * (T : ℝ) * L1R ≤ B_big := by
    have hL14 : L1R ≤ L ^ (4 : ℕ) := le_trans hL1R_le_L (le_self_pow₀ (by linarith only [hL_ge2]) (by norm_num))
    have h8 : (8 : ℝ) ≤ (10 : ℝ) ^ 145 := by norm_num
    have hTL : (T : ℝ) * L1R ≤ L ^ (4 : ℕ) * (T : ℝ) := by nlinarith only [hL14, hT_r1]
    have h1 : 8 * (T : ℝ) * L1R ≤ (10 : ℝ) ^ 145 * L ^ (4 : ℕ) * (T : ℝ) := by
      have h0 : 0 ≤ (T : ℝ) * L1R := mul_nonneg (by linarith only [hT_r1]) (by linarith only [hL1R_pos])
      have ha := mul_le_mul h8 hTL h0 (by positivity)
      linarith only [ha, show (8 : ℝ) * ((T : ℝ) * L1R) = 8 * (T : ℝ) * L1R by ring,
        show (10 : ℝ) ^ 145 * (L ^ (4 : ℕ) * (T : ℝ)) = (10 : ℝ) ^ 145 * L ^ (4 : ℕ) * (T : ℝ) by ring]
    have h2 := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 145 * L ^ (4 : ℕ) * (T : ℝ)) hBase_ge1
    dsimp only [B_big]
    linarith only [h1, h2, show ((10 : ℝ) ^ 145 * L ^ (4 : ℕ) * (T : ℝ)) *
      (M_k ^ (3 : ℕ) * S ^ (50 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k)) =
      (10 : ℝ) ^ 145 * L ^ (4 : ℕ) * M_k ^ (3 : ℕ) * (T : ℝ) * S ^ (50 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k) by ring]
  have hterm2 : (U_cnt_r * (16 * (k_tot : ℝ) * (T : ℝ) * L1R ^ 2 / (ε * S)) + 4 * (T : ℝ) * L1R) / M_bud ≤ B_big := by
    have hinv_epsS : 1 / (ε * S) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : ε ≤ 1 := by linarith only [hε_le]
      nlinarith only [heps2S, this, hε_pos, hS_pos]
    have hinner : 16 * (k_tot : ℝ) * (T : ℝ) * L1R ^ 2 / (ε * S) ≤ 32 * M_k * (T : ℝ) * L ^ (2 : ℕ) := by
      have h1 : 16 * (k_tot : ℝ) * (T : ℝ) * L1R ^ 2 / (ε * S) ≤ 16 * (k_tot : ℝ) * (T : ℝ) * L1R ^ 2 := by
        rw [div_eq_mul_one_div]; exact mul_le_of_le_one_right (by positivity) hinv_epsS
      have hLsq : L1R ^ (2 : ℕ) ≤ L ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hL1R_pos]) hL1R_le_L 2
      have ha : 16 * (k_tot : ℝ) * (T : ℝ) ≤ 32 * M_k * (T : ℝ) := by
        have := mul_le_mul_of_nonneg_right hk_tot_le (by positivity : (0 : ℝ) ≤ (T : ℝ))
        linarith only [this]
      exact le_trans h1 (mul_le_mul ha hLsq (by positivity) (by positivity))
    have hUpart : U_cnt_r * (16 * (k_tot : ℝ) * (T : ℝ) * L1R ^ 2 / (ε * S)) ≤
        32 * (10 : ℝ) ^ 119 * L ^ (4 : ℕ) * M_k ^ (3 : ℕ) * (T : ℝ) * S ^ (42 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k) := by
      have h1 := mul_le_mul hU_le hinner (by positivity) (by positivity)
      linarith only [h1, show ((10 : ℝ) ^ 119 * L ^ (2 : ℕ) * M_k ^ (2 : ℕ) * S ^ (42 : ℕ) *
        (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k)) * (32 * M_k * (T : ℝ) * L ^ (2 : ℕ)) =
        32 * (10 : ℝ) ^ 119 * L ^ (4 : ℕ) * M_k ^ (3 : ℕ) * (T : ℝ) * S ^ (42 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k) by ring]
    have h4part : 4 * (T : ℝ) * L1R ≤
        4 * L ^ (4 : ℕ) * M_k ^ (3 : ℕ) * (T : ℝ) * S ^ (42 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k) := by
      have hL14 : L1R ≤ L ^ (4 : ℕ) := le_trans hL1R_le_L (le_self_pow₀ (by linarith only [hL_ge2]) (by norm_num))
      have h1 : (1 : ℝ) ≤ M_k ^ (3 : ℕ) := one_le_pow₀ hM_ge1
      have h2 : (1 : ℝ) ≤ S ^ (42 : ℕ) := one_le_pow₀ hS_ge1
      have h3 : (1 : ℝ) ≤ (M_top : ℝ) ^ (2 * ε) := Real.one_le_rpow hM_ge1' (by positivity)
      have h4 : (1 : ℝ) ≤ Real.exp (17 * M_k) := Real.one_le_exp (by linarith only [hM_ge1])
      have h12 : (1 : ℝ) ≤ M_k ^ (3 : ℕ) * S ^ (42 : ℕ) := by nlinarith only [h1, h2]
      have h123 : (1 : ℝ) ≤ M_k ^ (3 : ℕ) * S ^ (42 : ℕ) * (M_top : ℝ) ^ (2 * ε) := by nlinarith only [h12, h3]
      have hprod : (1 : ℝ) ≤ M_k ^ (3 : ℕ) * S ^ (42 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k) := by nlinarith only [h123, h4]
      have hA : 4 * (T : ℝ) * L1R ≤ 4 * (L ^ (4 : ℕ) * (T : ℝ)) := by nlinarith only [hL14, hT_r1]
      have hB := le_trans hA (le_mul_of_one_le_right (by positivity) hprod)
      linarith only [hB, show 4 * (L ^ (4 : ℕ) * (T : ℝ)) * (M_k ^ (3 : ℕ) * S ^ (42 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k)) =
        4 * L ^ (4 : ℕ) * M_k ^ (3 : ℕ) * (T : ℝ) * S ^ (42 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k) by ring]
    have hsum_num : U_cnt_r * (16 * (k_tot : ℝ) * (T : ℝ) * L1R ^ 2 / (ε * S)) + 4 * (T : ℝ) * L1R ≤
        36 * (10 : ℝ) ^ 119 * L ^ (4 : ℕ) * M_k ^ (3 : ℕ) * (T : ℝ) * S ^ (42 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k) := by
      have hpos : 0 ≤ L ^ (4 : ℕ) * M_k ^ (3 : ℕ) * (T : ℝ) * S ^ (42 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k) := by positivity
      linarith only [hUpart, h4part, hpos]
    rw [div_eq_mul_one_div]
    have hmul := mul_le_mul hsum_num hinv_Mbud (by positivity) (by positivity)
    have hcoef_S : (36 * (10 : ℝ) ^ 119 * 5200) * S ^ (44 : ℕ) ≤ (10 : ℝ) ^ 145 * S ^ (50 : ℕ) :=
      mul_le_mul (by norm_num) hS44 (by positivity) (by positivity)
    have hrest : 0 ≤ L ^ (4 : ℕ) * M_k ^ (3 : ℕ) * (T : ℝ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k) := by positivity
    have hfinal := mul_le_mul_of_nonneg_right hcoef_S hrest
    dsimp only [B_big]
    linarith only [hmul, hfinal,
      show (36 * (10 : ℝ) ^ 119 * L ^ (4 : ℕ) * M_k ^ (3 : ℕ) * (T : ℝ) * S ^ (42 : ℕ) *
        (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k)) * (5200 * S ^ (2 : ℕ)) =
        (36 * (10 : ℝ) ^ 119 * 5200) * S ^ (44 : ℕ) * (L ^ (4 : ℕ) * M_k ^ (3 : ℕ) * (T : ℝ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k)) by ring,
      show (10 : ℝ) ^ 145 * S ^ (50 : ℕ) * (L ^ (4 : ℕ) * M_k ^ (3 : ℕ) * (T : ℝ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k)) =
        (10 : ℝ) ^ 145 * L ^ (4 : ℕ) * M_k ^ (3 : ℕ) * (T : ℝ) * S ^ (50 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k) by ring]
  have h2B_le : 2 * B_big ≤ (M_top : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) := by
    have hMpow : S ^ (50 : ℕ) * (M_top : ℝ) ^ (2 * ε) ≤ (M_top : ℝ) ^ (20 * ε) := by
      calc S ^ (50 : ℕ) * (M_top : ℝ) ^ (2 * ε)
          ≤ (M_top : ℝ) ^ (ε / 4) * (M_top : ℝ) ^ (2 * ε) := mul_le_mul_of_nonneg_right hS50 (by positivity)
        _ = (M_top : ℝ) ^ (ε / 4 + 2 * ε) := (Real.rpow_add hM_pos _ _).symm
        _ ≤ (M_top : ℝ) ^ (20 * ε) := Real.rpow_le_rpow_of_exponent_le hM_ge1' (by linarith only [hε_pos])
    have hT_le : (T : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ) := by
      have h1 : (T : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := le_self_pow₀ hT_r1 (by norm_num)
      have h2 : (1 : ℝ) ≤ LT ^ (6 : ℕ) := one_le_pow₀ (by linarith only [hLT_ge2])
      nlinarith only [h1, h2, hT_r1]
    have hexp_all : 2 * (10 : ℝ) ^ 145 * L ^ (4 : ℕ) * M_k ^ (3 : ℕ) * Real.exp (17 * M_k) ≤
        Real.exp (3000 * M_k) := by
      have hc : 12 * (10 : ℝ) ^ 145 ≤ Real.exp 441 := by
        have h1 : (12 : ℝ) * (10 : ℝ) ^ 145 ≤ (10 : ℝ) ^ 147 := by norm_num
        have h2 := ten_pow_le_exp_three_mul_m113 147
        norm_num at h2; linarith only [h1, h2]
      have h1 : 2 * (10 : ℝ) ^ 145 * M_k ^ (3 : ℕ) ≤ Real.exp (442 * M_k) := by
        have ha : 2 * (10 : ℝ) ^ 145 * M_k ^ (3 : ℕ) ≤ 12 * (10 : ℝ) ^ 145 * Real.exp M_k := by
          have := mul_le_mul_of_nonneg_left hMk3 (by positivity : (0 : ℝ) ≤ 2 * (10 : ℝ) ^ 145)
          linarith only [this]
        have hb := mul_le_mul_of_nonneg_right hc (Real.exp_pos M_k).le
        rw [← Real.exp_add] at hb
        exact le_trans ha (le_trans hb (Real.exp_le_exp.mpr (by linarith only [hM_ge1])))
      have h2 : L ^ (4 : ℕ) * Real.exp (17 * M_k) ≤ Real.exp (21 * M_k) := by
        have := mul_le_mul_of_nonneg_right hL4 (Real.exp_pos (17 * M_k)).le
        rw [← Real.exp_add] at this
        exact le_trans this (Real.exp_le_exp.mpr (by linarith only [hM_ge1]))
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      rw [← Real.exp_add] at h3
      have h4 : Real.exp (442 * M_k + 21 * M_k) ≤ Real.exp (3000 * M_k) :=
        Real.exp_le_exp.mpr (by linarith only [hM_ge1])
      linarith only [h3, h4, show (2 * (10 : ℝ) ^ 145 * M_k ^ (3 : ℕ)) * (L ^ (4 : ℕ) * Real.exp (17 * M_k)) =
        2 * (10 : ℝ) ^ 145 * L ^ (4 : ℕ) * M_k ^ (3 : ℕ) * Real.exp (17 * M_k) by ring]
    have h1 := mul_le_mul hMpow hT_le (by positivity) (by positivity)
    have h2 := mul_le_mul h1 hexp_all (by positivity) (by positivity)
    dsimp only [B_big]
    linarith only [h2,
      show (S ^ (50 : ℕ) * (M_top : ℝ) ^ (2 * ε)) * (T : ℝ) *
        (2 * (10 : ℝ) ^ 145 * L ^ (4 : ℕ) * M_k ^ (3 : ℕ) * Real.exp (17 * M_k)) =
        2 * ((10 : ℝ) ^ 145 * L ^ (4 : ℕ) * M_k ^ (3 : ℕ) * (T : ℝ) * S ^ (50 : ℕ) *
        (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k)) by ring]
  have hmax_le : max (8 * (T : ℝ) * L1R) ((4 * M_fejer_r + 8 / δ + 2) * U_cnt_r * (k_tot : ℝ) * L1R) ≤ B_big :=
    max_le hterm1a hterm1b
  linarith only [hmax_le, hterm2, h2B_le, hH_gt]

set_option maxHeartbeats 800000 in
/-- 보조정리 (`composite_subcase2b_four_goals`, 가중 이진 버킷 비중 `γ ≥ (5 / 128) * ε` — `R` 완전 무관!). -/
private lemma composite_subcase2b_four_goals
    {R k_xy k_tot M_top T : ℕ} {H γ : ℝ}
    (hT : 1 ≤ T) (hk_tot : 1 ≤ k_tot) (hk_tot_le_xy : (k_tot : ℝ) ≤ (k_xy : ℝ) + 1)
    (hM_ge2 : 2 ≤ M_top)
    (hL1R_pos : (1 / 2 : ℝ) < Real.log (R : ℝ))
    (hL2M_ge15 : (10 : ℝ) ^ 15 ≤ log2R ((M_top : ℝ) + 2))
    (hε_big : (10 : ℝ) ^ 8 * ((log3R ((M_top : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_top : ℝ) + 2)) ≤ 1 / 10)
    (hlogM_ge : Real.exp (log2R ((M_top : ℝ) + 2)) / 2 ≤ Real.log (M_top : ℝ))
    (hlogM10_le : (Real.log (M_top : ℝ)) ^ (10 : ℕ) ≤
      (M_top : ℝ) ^ (((10 : ℝ) ^ 8 * ((log3R ((M_top : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_top : ℝ) + 2))) / 20))
    (heps2_logM : (1 : ℝ) ≤
      ((10 : ℝ) ^ 8 * ((log3R ((M_top : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_top : ℝ) + 2))) ^ 2 * Real.log (M_top : ℝ))
    (hγ_ge : (5 / 128 : ℝ) * ((10 : ℝ) ^ 8 * ((log3R ((M_top : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_top : ℝ) + 2))) ≤ γ)
    (hH_gt_H₀ :
      let ε : ℝ := (10 : ℝ) ^ 8 * ((log3R ((M_top : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_top : ℝ) + 2))
      let LT : ℝ := Real.log ((T : ℝ) + 2) + 2
      let M_k : ℝ := ((k_xy : ℝ) + 1) * (Real.log ((k_xy : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2))
      (M_top : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) < H) :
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
    let B_const : ℕ := ⌈1600 * Real.log (R : ℝ) / (ε ^ 2 * Real.log (M_top : ℝ))⌉₊ + 2
    let A_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 4 * C_eX) * (3 * Real.log (R : ℝ))
    let W_fejer : ℝ := 20 + 2 * ε * Real.log (M_top : ℝ) + (k_tot : ℝ) * Real.log (B_const : ℝ)
    let N_fib : ℕ := ⌈16 * (A_fejer * W_fejer) ^ 2⌉₊ + 100
    let U_cnt : ℕ := ⌈32 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot⌉₊ + 2
    (C_NK * 4 / (ε * Real.log (M_top : ℝ)) ≤ ε / 200) ∧
    ((2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) ≤ M_bud * H) ∧
    (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η * Real.log (M_top : ℝ) / γ ≤ H) ∧
    (max (8 * (T : ℝ) * Real.log (R : ℝ))
        ((4 * (M_fejer : ℝ) + 8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * Real.log (R : ℝ)) +
      ((U_cnt : ℝ) * (16 * (k_tot : ℝ) * (T : ℝ) * (Real.log (R : ℝ)) ^ 2 / (ε * Real.log (M_top : ℝ))) +
        4 * (T : ℝ) * Real.log (R : ℝ)) / M_bud < H) := by
  intro ε δ M_bud η k_sc K_step m_blk r C_NK N_buck M_fejer C_eX B_const A_fejer W_fejer N_fib U_cnt
  set L1R : ℝ := Real.log (R : ℝ)
  set L : ℝ := L1R + 2
  set L2R_plus : ℝ := Real.log L
  set M_k : ℝ := ((k_xy : ℝ) + 1) * (Real.log ((k_xy : ℝ) + 2) + L2R_plus)
  set L2M : ℝ := log2R ((M_top : ℝ) + 2)
  set L3M : ℝ := log3R ((M_top : ℝ) + 2)
  set LT : ℝ := Real.log ((T : ℝ) + 2) + 2
  set S : ℝ := Real.log (M_top : ℝ)
  set H₀ : ℝ := (M_top : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k)
  change ε ≤ 1 / 10 at hε_big
  change S ^ (10 : ℕ) ≤ (M_top : ℝ) ^ (ε / 20) at hlogM10_le
  change (1 : ℝ) ≤ ε ^ 2 * S at heps2_logM
  change (5 / 128 : ℝ) * ε ≤ γ at hγ_ge
  change H₀ < H at hH_gt_H₀
  have hM_ge1 : (1 : ℝ) ≤ (M_top : ℝ) := by exact_mod_cast (by omega : 1 ≤ M_top)
  have hL_ge2 : (2 : ℝ) ≤ L := by dsimp only [L]; linarith only [hL1R_pos]
  have hL_pos : 0 < L := by linarith only [hL_ge2]
  have hT_r1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hLT_ge2 : (2 : ℝ) ≤ LT := by
    have : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith only [hT_r1])
    dsimp only [LT]; linarith only [this]
  have hL2R_gt : (1 / 2 : ℝ) < L2R_plus := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hL_ge2
    linarith [Real.log_two_gt_d9]
  have hlk2_gt : (1 / 2 : ℝ) < Real.log ((k_xy : ℝ) + 2) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) k_xy] : (2 : ℝ) ≤ (k_xy : ℝ) + 2)
    linarith [Real.log_two_gt_d9]
  have hM_ge1_k : (1 : ℝ) ≤ M_k := by
    have hk1 : (1 : ℝ) ≤ (k_xy : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k_xy]
    dsimp only [M_k]; nlinarith only [hk1, hlk2_gt, hL2R_gt]
  have hL2R_le_Mk : L2R_plus ≤ M_k := by
    have hk1 : (1 : ℝ) ≤ (k_xy : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k_xy]
    dsimp only [M_k]; nlinarith only [hk1, hlk2_gt, hL2R_gt]
  have hk_tot_le_2Mk : (k_tot : ℝ) ≤ 2 * M_k := by
    have h1 : (1 : ℝ) ≤ Real.log ((k_xy : ℝ) + 2) + L2R_plus := by linarith only [hlk2_gt, hL2R_gt]
    have h2 : ((k_xy : ℝ) + 1) ≤ M_k := by
      dsimp only [M_k]; nlinarith only [h1, Nat.cast_nonneg (α := ℝ) k_xy]
    linarith only [hk_tot_le_xy, h2, hM_ge1_k]
  have hL2M_pos : 0 < L2M := by linarith only [hL2M_ge15]
  have hL3M_eq : L3M = Real.log L2M := by
    dsimp only [L3M, log3R]; rw [max_eq_right (by linarith only [hL2M_ge15] : 3 ≤ L2M)]
  have hL3M_gt1 : 1 < L3M := log3R_gt_one_m113 _
  have hL3M_pos : 0 < L3M := by linarith only [hL3M_gt1]
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_ge
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hMbud_pos : 0 < M_bud := by dsimp only [M_bud]; positivity
  have hL2M_le_exp : L2M ≤ Real.exp L2M / 2 := by
    have hcb := cube_div_six_le_exp_m113 hL2M_pos.le
    have hsq : (10 : ℝ) ^ 30 ≤ L2M ^ (2 : ℕ) := by nlinarith only [hL2M_ge15]
    have h3 : 12 * L2M ≤ L2M ^ (3 : ℕ) := by
      rw [show L2M ^ (3 : ℕ) = L2M ^ (2 : ℕ) * L2M by ring]; nlinarith only [hsq, hL2M_pos]
    linarith only [hcb, h3]
  have hL2M_le_S : L2M ≤ S := le_trans hL2M_le_exp hlogM_ge
  have hS_ge10 : (10 : ℝ) ^ 10 ≤ S := by linarith only [hL2M_ge15, hL2M_le_S]
  have hS_pos : 0 < S := by linarith only [hS_ge10]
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
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith only [hlog, hlog2, show (0 : ℝ) ≤ (Nat.clog 2 N_c : ℝ) - 1 by rw [← hsub]; exact Nat.cast_nonneg _]
    have hNc_r : (N_c : ℝ) ≤ 66562 / ε ^ 2 := by dsimp only [N_c]; push_cast; exact h256_δ
    have hlog_Nc : Real.log (N_c : ℝ) ≤ 14 * L3M := by
      have h1 : Real.log (N_c : ℝ) ≤ Real.log (66562 / ε ^ 2) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < N_c)) hNc_r
      rw [Real.log_div (by norm_num) (by positivity), Real.log_pow] at h1; push_cast at h1
      have hlog66 : Real.log (66562 : ℝ) ≤ 15 := by
        have h5 := ten_pow_le_exp_three_mul_m113 5; norm_num at h5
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
      have hcb := cube_div_six_le_exp_m113 (show (0 : ℝ) ≤ 3 * L2M / 4 by positivity)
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
  -- **Goal 2**: `(2 * C_NK * (r + 2) + 2) * L1R ≤ M_bud * H`
  have hgoal2 : (2 * C_NK * ((r : ℝ) + 2) + 2) * L1R ≤ M_bud * H := by
    rw [show M_bud * H = H / (1 / M_bud) by field_simp [hMbud_pos.ne'], le_div_iff₀ (by positivity)]
    have hCNK_r : 2 * C_NK * ((r : ℝ) + 2) + 2 ≤ 2 * (10 : ℝ) ^ 7 * S ^ (4 : ℕ) := by
      have hS3 : (1 : ℝ) ≤ S ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hS_ge10])
      have hr2 : (r : ℝ) + 2 ≤ 6 * (10 : ℝ) ^ 6 * S ^ (3 : ℕ) := by linarith only [hr_le_S3, hS3]
      have h1 := mul_le_mul hCNK_le_S hr2 (by positivity) hS_pos.le
      have hS4 : (1 : ℝ) ≤ S ^ (4 : ℕ) := one_le_pow₀ (by linarith only [hS_ge10])
      linarith only [h1, hS4, show S * (6 * (10 : ℝ) ^ 6 * S ^ (3 : ℕ)) = 6 * (10 : ℝ) ^ 6 * S ^ (4 : ℕ) by ring]
    have hLHS : (2 * C_NK * ((r : ℝ) + 2) + 2) * L1R * (1 / M_bud) ≤
        (2 * (10 : ℝ) ^ 7 * S ^ (4 : ℕ)) * L * (5200 * S ^ (2 : ℕ)) := by
      have h1 : (2 * C_NK * ((r : ℝ) + 2) + 2) * L1R ≤ (2 * (10 : ℝ) ^ 7 * S ^ (4 : ℕ)) * L :=
        mul_le_mul hCNK_r (by dsimp only [L]; linarith) (by linarith only [hL1R_pos]) (by positivity)
      exact mul_le_mul h1 hinv_Mbud_S2 (by positivity) (by positivity)
    have hS6 : S ^ (6 : ℕ) ≤ (M_top : ℝ) ^ (20 * ε) := by
      have h1 : S ^ (6 : ℕ) ≤ S ^ (10 : ℕ) := pow_le_pow_right₀ (by linarith only [hS_ge10]) (by norm_num)
      exact le_trans h1 (le_trans hlogM10_le (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hε_pos])))
    have hL_exp : 2 * (10 : ℝ) ^ 7 * 5200 * L ≤ Real.exp (3000 * M_k) := by
      have hL1 : L ≤ Real.exp M_k := by
        rw [show L = Real.exp L2R_plus by dsimp only [L2R_plus]; exact (Real.exp_log hL_pos).symm]
        exact Real.exp_le_exp.mpr hL2R_le_Mk
      have hc : (2 * (10 : ℝ) ^ 7 * 5200 : ℝ) ≤ Real.exp 36 := by
        have h1 : (2 * (10 : ℝ) ^ 7 * 5200 : ℝ) ≤ (10 : ℝ) ^ 12 := by norm_num
        have h2 := ten_pow_le_exp_three_mul_m113 12; norm_num at h2; linarith only [h1, h2]
      have hmul := mul_le_mul hc hL1 (by positivity) (by positivity)
      rw [← Real.exp_add] at hmul
      exact le_trans hmul (Real.exp_le_exp.mpr (by linarith only [hM_ge1_k]))
    have hT1 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ) := by
      have h1 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := one_le_pow₀ hT_r1
      have h2 : (1 : ℝ) ≤ LT ^ (6 : ℕ) := one_le_pow₀ (by linarith only [hLT_ge2])
      nlinarith only [h1, h2]
    have hH0_ge : (2 * (10 : ℝ) ^ 7 * S ^ (4 : ℕ)) * L * (5200 * S ^ (2 : ℕ)) ≤ H₀ := by
      have h1 := mul_le_mul hS6 hL_exp (by positivity) (by positivity)
      have h2 := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (M_top : ℝ) ^ (20 * ε) * Real.exp (3000 * M_k)) hT1
      dsimp only [H₀]
      linarith only [h1, h2,
        show (2 * (10 : ℝ) ^ 7 * S ^ (4 : ℕ)) * L * (5200 * S ^ (2 : ℕ)) = S ^ (6 : ℕ) * (2 * (10 : ℝ) ^ 7 * 5200 * L) by ring,
        show (M_top : ℝ) ^ (20 * ε) * Real.exp (3000 * M_k) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) =
          (M_top : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) by ring]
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
        (80 * (10 : ℝ) ^ 7 * 6150 * (10 : ℝ) ^ 6 * 26) * S ^ (8 : ℕ) := by
      have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hmul' := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 80 * (10 : ℝ) ^ 7)
      linarith only [hmul',
        show 80 * (10 : ℝ) ^ 7 * ((K_step : ℝ) * (r : ℝ) * ((1 / ε) * S * (1 / γ))) =
          80 * (10 : ℝ) ^ 7 * (K_step : ℝ) * (r : ℝ) * (1 / ε) * S * (1 / γ) by ring,
        show 80 * (10 : ℝ) ^ 7 * (6150 * (10 : ℝ) ^ 6 * S ^ (5 : ℕ) * (26 * S ^ (3 : ℕ))) =
          (80 * (10 : ℝ) ^ 7 * 6150 * (10 : ℝ) ^ 6 * 26) * S ^ (8 : ℕ) by ring]
    have hS8 : S ^ (8 : ℕ) ≤ (M_top : ℝ) ^ (20 * ε) := by
      have h1' : S ^ (8 : ℕ) ≤ S ^ (10 : ℕ) := pow_le_pow_right₀ (by linarith only [hS_ge10]) (by norm_num)
      exact le_trans h1' (le_trans hlogM10_le (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hε_pos])))
    have hc_exp : (80 * (10 : ℝ) ^ 7 * 6150 * (10 : ℝ) ^ 6 * 26 : ℝ) ≤ Real.exp (3000 * M_k) := by
      have h2' := ten_pow_le_exp_three_mul_m113 21; norm_num at h2'
      have h1' : (80 * (10 : ℝ) ^ 7 * 6150 * (10 : ℝ) ^ 6 * 26 : ℝ) ≤ Real.exp 63 := by linarith only [h2']
      exact le_trans h1' (Real.exp_le_exp.mpr (by linarith only [hM_ge1_k]))
    have hT1 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ) := by
      have h1' : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := one_le_pow₀ hT_r1
      have h2' : (1 : ℝ) ≤ LT ^ (6 : ℕ) := one_le_pow₀ (by linarith only [hLT_ge2])
      nlinarith only [h1', h2']
    have hH0_ge : (80 * (10 : ℝ) ^ 7 * 6150 * (10 : ℝ) ^ 6 * 26) * S ^ (8 : ℕ) ≤ H₀ := by
      have h1' := mul_le_mul hS8 hc_exp (by positivity) (by positivity)
      have h2' := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (M_top : ℝ) ^ (20 * ε) * Real.exp (3000 * M_k)) hT1
      dsimp only [H₀]
      linarith only [h1', h2',
        show S ^ (8 : ℕ) * (80 * (10 : ℝ) ^ 7 * 6150 * (10 : ℝ) ^ 6 * 26) =
          (80 * (10 : ℝ) ^ 7 * 6150 * (10 : ℝ) ^ 6 * 26) * S ^ (8 : ℕ) by ring,
        show (M_top : ℝ) ^ (20 * ε) * Real.exp (3000 * M_k) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) =
          (M_top : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) by ring]
    exact le_trans h3 (le_trans hH0_ge hH_gt_H₀.le)
  -- **Goal 4**: bound `M_fejer`, `A_fejer`, `W_fejer`, `N_fib`, `U_cnt`, delegate to `composite_subcase2b_goal4_close`!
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
  have hAfejer_le : A_fejer ≤ 2 * (10 : ℝ) ^ 56 * L * S ^ (20 : ℕ) := by
    dsimp only [A_fejer]
    have h14 : 1 + 4 * C_eX ≤ 2 * (10 : ℝ) ^ 6 * S ^ (4 : ℕ) := by
      have hS4 : (1 : ℝ) ≤ S ^ (4 : ℕ) := one_le_pow₀ (by linarith only [hS_ge10])
      linarith only [hCeX_le, hS4]
    have hMsq : (M_fejer : ℝ) ^ (2 : ℕ) ≤ 25 * (10 : ℝ) ^ 46 * S ^ (16 : ℕ) := by
      have hMf_tight : (M_fejer : ℝ) ≤ 5 * (10 : ℝ) ^ 23 * S ^ (8 : ℕ) := by
        dsimp only [M_fejer]; push_cast
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hNbuck_le 2
        have hpos : 0 ≤ S ^ (8 : ℕ) := by positivity
        linarith only [hsq, hpos, show ((10 : ℝ) ^ 11 * S ^ (4 : ℕ)) ^ (2 : ℕ) = (10 : ℝ) ^ 22 * S ^ (8 : ℕ) by ring]
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hMf_tight 2
      linarith only [this, show (5 * (10 : ℝ) ^ 23 * S ^ (8 : ℕ)) ^ (2 : ℕ) = 25 * (10 : ℝ) ^ 46 * S ^ (16 : ℕ) by ring]
    have h3L : 3 * L1R ≤ 3 * L := by dsimp only [L]; linarith
    have hCeX_nn : 0 ≤ C_eX := by dsimp only [C_eX]; positivity
    have hstep1 := mul_le_mul hMsq h14 (by linarith only [hCeX_nn]) (by positivity)
    have hstep2 := mul_le_mul hstep1 h3L (by linarith only [hL1R_pos]) (by positivity)
    have hstep3 := mul_le_mul_of_nonneg_left hstep2 (by norm_num : (0 : ℝ) ≤ 64)
    have h96 : (9600 * (10 : ℝ) ^ 52) ≤ 2 * (10 : ℝ) ^ 56 := by norm_num
    have hpos : 0 ≤ L * S ^ (20 : ℕ) := by positivity
    have h96' := mul_le_mul_of_nonneg_right h96 hpos
    calc 64 * (M_fejer : ℝ) ^ (2 : ℕ) * (1 + 4 * C_eX) * (3 * L1R)
        = 64 * ((M_fejer : ℝ) ^ (2 : ℕ) * (1 + 4 * C_eX) * (3 * L1R)) := by ring
      _ ≤ 64 * ((25 * (10 : ℝ) ^ 46 * S ^ (16 : ℕ)) * (2 * (10 : ℝ) ^ 6 * S ^ (4 : ℕ)) * (3 * L)) := hstep3
      _ = (9600 * (10 : ℝ) ^ 52) * (L * S ^ (20 : ℕ)) := by ring
      _ ≤ (2 * (10 : ℝ) ^ 56) * (L * S ^ (20 : ℕ)) := h96'
      _ = 2 * (10 : ℝ) ^ 56 * L * S ^ (20 : ℕ) := by ring
  have hBconst_le : (B_const : ℝ) ≤ 1600 * L := by
    dsimp only [B_const]; push_cast
    have hceil : (⌈1600 * L1R / (ε ^ 2 * S)⌉₊ : ℝ) < 1600 * L1R / (ε ^ 2 * S) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hdiv : 1600 * L1R / (ε ^ 2 * S) ≤ 1600 * L1R :=
      div_le_self (by linarith only [hL1R_pos]) heps2_logM
    dsimp only [L]; linarith only [hceil, hdiv]
  have hB_ge2 : (2 : ℝ) ≤ (B_const : ℝ) := by
    have : 2 ≤ B_const := by dsimp only [B_const]; omega
    exact_mod_cast this
  have hlogB_le : Real.log (B_const : ℝ) ≤ 17 * L2R_plus := by
    have hBpos : (0 : ℝ) < (B_const : ℝ) := by linarith only [hB_ge2]
    have h1 := Real.log_le_log hBpos hBconst_le
    rw [Real.log_mul (by norm_num) hL_pos.ne'] at h1
    have hlog1600_8 : Real.log (1600 : ℝ) ≤ 8 := by
      have he27 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h8 : ((27 / 10 : ℝ)) ^ (8 : ℕ) ≤ (Real.exp 1) ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) he27.le 8
      rw [← Real.exp_natCast_mul] at h8; norm_num at h8
      have h2 := Real.log_le_log (by norm_num) (show (1600 : ℝ) ≤ Real.exp 8 by linarith only [h8])
      rwa [Real.log_exp] at h2
    dsimp only [L2R_plus]; linarith only [h1, hlog1600_8, hL2R_gt]
  have hk_logB : (k_tot : ℝ) * Real.log (B_const : ℝ) ≤ 17 * M_k := by
    have h1 : (k_tot : ℝ) * Real.log (B_const : ℝ) ≤ ((k_xy : ℝ) + 1) * (17 * L2R_plus) :=
      mul_le_mul hk_tot_le_xy hlogB_le (Real.log_nonneg (by linarith only [hB_ge2])) (by positivity)
    have h2 : ((k_xy : ℝ) + 1) * L2R_plus ≤ M_k := by
      dsimp only [M_k]; nlinarith only [hlk2_gt, Nat.cast_nonneg (α := ℝ) k_xy]
    linarith only [h1, h2]
  have hWfejer_le : W_fejer ≤ 37 * M_k * S := by
    dsimp only [W_fejer]
    have h2e : 2 * ε * S ≤ S := by nlinarith only [hε_big, hS_pos]
    have h20 : (20 : ℝ) + S + 17 * M_k ≤ 37 * M_k * S := by nlinarith only [hM_ge1_k, hS_ge10]
    linarith only [h2e, hk_logB, h20]
  have hNfib_le : (N_fib : ℝ) ≤ (10 : ℝ) ^ 117 * L ^ (2 : ℕ) * M_k ^ (2 : ℕ) * S ^ (42 : ℕ) := by
    dsimp only [N_fib]; push_cast
    have hceil : (⌈16 * (A_fejer * W_fejer) ^ 2⌉₊ : ℝ) < 16 * (A_fejer * W_fejer) ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hW_nn : 0 ≤ W_fejer := by
      dsimp only [W_fejer]
      have : 0 ≤ Real.log (B_const : ℝ) := Real.log_nonneg (by linarith only [hB_ge2])
      positivity
    have hA_nn : 0 ≤ A_fejer := by
      dsimp only [A_fejer]
      have : 0 ≤ C_eX := by dsimp only [C_eX]; positivity
      have : 0 ≤ L1R := by linarith only [hL1R_pos]
      positivity
    have hAW : A_fejer * W_fejer ≤ 74 * (10 : ℝ) ^ 56 * L * M_k * S ^ (21 : ℕ) := by
      have h1 := mul_le_mul hAfejer_le hWfejer_le hW_nn (by positivity)
      linarith only [h1, show (2 * (10 : ℝ) ^ 56 * L * S ^ (20 : ℕ)) * (37 * M_k * S) =
        74 * (10 : ℝ) ^ 56 * L * M_k * S ^ (21 : ℕ) by ring]
    have hAW2 := pow_le_pow_left₀ (mul_nonneg hA_nn hW_nn) hAW 2
    have hbase : (1 : ℝ) ≤ L ^ (2 : ℕ) * M_k ^ (2 : ℕ) * S ^ (42 : ℕ) := by
      have h1 : (1 : ℝ) ≤ L ^ (2 : ℕ) := one_le_pow₀ (by linarith only [hL_ge2])
      have h2 : (1 : ℝ) ≤ M_k ^ (2 : ℕ) := one_le_pow₀ hM_ge1_k
      have h3 : (1 : ℝ) ≤ S ^ (42 : ℕ) := one_le_pow₀ (by linarith only [hS_ge10])
      have h12 : (1 : ℝ) ≤ L ^ (2 : ℕ) * M_k ^ (2 : ℕ) := by nlinarith only [h1, h2]
      nlinarith only [h12, h3]
    have h16_aw2 : 16 * (A_fejer * W_fejer) ^ 2 ≤
        (16 * 5476 * (10 : ℝ) ^ 112) * (L ^ (2 : ℕ) * M_k ^ (2 : ℕ) * S ^ (42 : ℕ)) := by
      have := mul_le_mul_of_nonneg_left hAW2 (by norm_num : (0 : ℝ) ≤ 16)
      linarith only [this, show 16 * (74 * (10 : ℝ) ^ 56 * L * M_k * S ^ (21 : ℕ)) ^ (2 : ℕ) =
        (16 * 5476 * (10 : ℝ) ^ 112) * (L ^ (2 : ℕ) * M_k ^ (2 : ℕ) * S ^ (42 : ℕ)) by ring]
    linarith only [hceil, h16_aw2, hbase]
  have hBpow : (B_const : ℝ) ^ k_tot ≤ Real.exp (17 * M_k) := by
    have hBpos : (0 : ℝ) < (B_const : ℝ) := by linarith only [hB_ge2]
    rw [← Real.exp_log (pow_pos hBpos k_tot), Real.log_pow]
    exact Real.exp_le_exp.mpr hk_logB
  have hUcnt_le : (U_cnt : ℝ) ≤ (10 : ℝ) ^ 119 * L ^ (2 : ℕ) * M_k ^ (2 : ℕ) * S ^ (42 : ℕ) *
      (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k) := by
    dsimp only [U_cnt]; push_cast
    have hceil : (⌈32 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot⌉₊ : ℝ) <
        32 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1 : (N_fib : ℝ) * (B_const : ℝ) ^ k_tot ≤
        ((10 : ℝ) ^ 117 * L ^ (2 : ℕ) * M_k ^ (2 : ℕ) * S ^ (42 : ℕ)) * Real.exp (17 * M_k) :=
      mul_le_mul hNfib_le hBpow (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (M_top : ℝ) ^ (2 * ε)))
      (by norm_num : (0 : ℝ) ≤ 32)
    have hbase : (1 : ℝ) ≤ L ^ (2 : ℕ) * M_k ^ (2 : ℕ) * S ^ (42 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k) := by
      have ha : (1 : ℝ) ≤ L ^ (2 : ℕ) := one_le_pow₀ (by linarith only [hL_ge2])
      have hb : (1 : ℝ) ≤ M_k ^ (2 : ℕ) := one_le_pow₀ hM_ge1_k
      have hc : (1 : ℝ) ≤ S ^ (42 : ℕ) := one_le_pow₀ (by linarith only [hS_ge10])
      have hd : (1 : ℝ) ≤ (M_top : ℝ) ^ (2 * ε) := Real.one_le_rpow hM_ge1 (by positivity)
      have he : (1 : ℝ) ≤ Real.exp (17 * M_k) := Real.one_le_exp (by linarith only [hM_ge1_k])
      have hab : (1 : ℝ) ≤ L ^ (2 : ℕ) * M_k ^ (2 : ℕ) := by nlinarith only [ha, hb]
      have habc : (1 : ℝ) ≤ L ^ (2 : ℕ) * M_k ^ (2 : ℕ) * S ^ (42 : ℕ) := by nlinarith only [hab, hc]
      have habcd : (1 : ℝ) ≤ L ^ (2 : ℕ) * M_k ^ (2 : ℕ) * S ^ (42 : ℕ) * (M_top : ℝ) ^ (2 * ε) := by nlinarith only [habc, hd]
      nlinarith only [habcd, he]
    linarith only [hceil, h2, hbase,
      show 32 * ((N_fib : ℝ) * (B_const : ℝ) ^ k_tot * (M_top : ℝ) ^ (2 * ε)) =
        32 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot by ring,
      show 32 * (((10 : ℝ) ^ 117 * L ^ (2 : ℕ) * M_k ^ (2 : ℕ) * S ^ (42 : ℕ)) * Real.exp (17 * M_k) * (M_top : ℝ) ^ (2 * ε)) =
        32 * (10 : ℝ) ^ 117 * (L ^ (2 : ℕ) * M_k ^ (2 : ℕ) * S ^ (42 : ℕ) * (M_top : ℝ) ^ (2 * ε) * Real.exp (17 * M_k)) by ring]
  have hgoal4 := composite_subcase2b_goal4_close (k_xy := k_xy)
    hM_ge2 hT hε_pos hε_big hL1R_pos rfl hL2R_le_Mk hM_ge1_k hLT_ge2 hk_tot_le_2Mk
    hS_ge10 hlogM10_le heps2_logM hinv_δ_S2 hMbud_pos hinv_Mbud_S2 hMfejer_le
    (Nat.cast_nonneg _) hUcnt_le hH_gt_H₀
  exact ⟨hgoal1, hgoal2, hgoal3, hgoal4⟩

set_option maxHeartbeats 1600000 in
/-- **주 정리 113.1 (`unconditional_composite_radical_unbounded_third_term_abc`)**:
절대 상수 $C_M > 0$가 존재하여, 모든 쌍별 서로소 $x, y, z \ge 1$ ($x + y = z$ 또는 $y + z = x$)와
모든 임계치 $T \ge 1$에 대해, $R = \operatorname{rad}(xyz)$, $k_{xy} = |S_{>T}(xy)|$,
$M_z = \prod_{p \in S_{>T}(z)} p$, $c_{\max} = \max(x, \max(y, z))$라 두면
$$\log c_{\max} \;\le\;
  \exp\!\left(C_M \cdot \frac{\log(M_z + 2) \cdot (\log_3(M_z + 2))^3}{\log_2(M_z + 2)}\right)
  \cdot T^2 (\log(T + 2) + 2)^6 \cdot
  \exp\!\bigl(3000 (k_{xy} + 1)(\log(k_{xy} + 2) + \log(\log R + 2))\bigr).$$
제3항 $z$의 고지수 소인수 개수 $|S_{>T}(z)|$, 전체 소인수 개수 $\omega(z)$, 그리고 $R \gg M_z$에도
**완전히 무관한 순수 부다항식-$M_z$ 상계**이다! -/
theorem unconditional_composite_radical_unbounded_third_term_abc :
    ∃ C_M : ℝ, 0 < C_M ∧
      ∀ {x y z T : ℕ},
        1 ≤ x → 1 ≤ y → 1 ≤ z →
        x.Coprime y → x.Coprime z → y.Coprime z →
        (x + y = z ∨ y + z = x) → 1 ≤ T →
        let R : ℕ := rad (x * y * z)
        let k_xy : ℕ := (largeValPrimes (x * y) T).card
        let M_z : ℕ := ∏ p ∈ largeValPrimes z T, p
        let c_max : ℕ := max x (max y z)
        Real.log (c_max : ℝ) ≤
          Real.exp (C_M * (Real.log ((M_z : ℝ) + 2) *
            ((log3R ((M_z : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_z : ℝ) + 2)))) *
            ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) *
            Real.exp (3000 * (((k_xy : ℝ) + 1) *
              (Real.log ((k_xy : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) := by
  obtain ⟨C_glob, hCglob_pos, hglob⟩ := unconditional_global_sharp_subpolynomial_abc
  set L2_thresh : ℝ := max ((10 : ℝ) ^ 15) (4 * (500 * (C_glob + 1)) ^ (4 : ℕ))
  set C_M : ℝ := max (20 * (10 : ℝ) ^ 8) (2 * L2_thresh)
  have hL2th_ge15 : (10 : ℝ) ^ 15 ≤ L2_thresh := le_max_left _ _
  have hCM_pos : 0 < C_M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_M, hCM_pos, ?_⟩
  intro x y z T hx hy hz hxy hxz hyz hrel hT R k_xy M_z c_max
  by_contra hnot
  push Not at hnot
  set H : ℝ := Real.log (c_max : ℝ)
  set L1R : ℝ := Real.log (R : ℝ)
  set L2R_plus : ℝ := Real.log (L1R + 2)
  set M_k : ℝ := ((k_xy : ℝ) + 1) * (Real.log ((k_xy : ℝ) + 2) + L2R_plus)
  set LT : ℝ := Real.log ((T : ℝ) + 2) + 2
  set L2M : ℝ := log2R ((M_z : ℝ) + 2)
  set L3M : ℝ := log3R ((M_z : ℝ) + 2)
  set E_M : ℝ := Real.log ((M_z : ℝ) + 2) * (L3M ^ (3 : ℕ) / L2M)
  set H_bound : ℝ := Real.exp (C_M * E_M) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k)
  have hH_gt : H_bound < H := hnot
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
    have hp_R : p ∣ R := Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by positivity⟩)
    exact le_trans hp_pr.two_le (Nat.le_of_dvd (rad_pos _) hp_R)
  have hR_r2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hL1R_pos : (1 / 2 : ℝ) < L1R := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hR_r2
    linarith [Real.log_two_gt_d9]
  have hL2R_gt : (1 / 2 : ℝ) < L2R_plus := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith only [hL1R_pos] : (2 : ℝ) ≤ L1R + 2)
    linarith [Real.log_two_gt_d9]
  have hlk2_gt : (1 / 2 : ℝ) < Real.log ((k_xy : ℝ) + 2) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) k_xy] : (2 : ℝ) ≤ (k_xy : ℝ) + 2)
    linarith [Real.log_two_gt_d9]
  have hM_ge1 : (1 : ℝ) ≤ M_k := by
    have hk1 : (1 : ℝ) ≤ (k_xy : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k_xy]
    dsimp only [M_k]; nlinarith only [hk1, hlk2_gt, hL2R_gt]
  have hT_r1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hLT_ge2 : (2 : ℝ) ≤ LT := by
    have : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith only [hT_r1])
    dsimp only [LT]; linarith only [this]
  have hL2M_gt1 : 1 < L2M := log2R_gt_one_m113 _
  have hL3M_gt1 : 1 < L3M := log3R_gt_one_m113 _
  have hEM_nn : 0 ≤ E_M := by
    have hlogM2 : 0 ≤ Real.log ((M_z : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M_z])
    dsimp only [E_M]; positivity
  have hexp_EM_ge1 : 1 ≤ Real.exp (C_M * E_M) := Real.one_le_exp (mul_nonneg hCM_pos.le hEM_nn)
  have hT_fac_ge1 : 1 ≤ (T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ) := by
    have h1 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := one_le_pow₀ hT_r1
    have h2 : (1 : ℝ) ≤ LT ^ (6 : ℕ) := one_le_pow₀ (by linarith only [hLT_ge2])
    nlinarith only [h1, h2]
  have hHb_ge_exp3000 : Real.exp 3000 ≤ H_bound := by
    have h1 : (1 : ℝ) ≤ Real.exp (C_M * E_M) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) := by
      nlinarith only [hexp_EM_ge1, hT_fac_ge1]
    have h2 : Real.exp 3000 ≤ Real.exp (3000 * M_k) := Real.exp_le_exp.mpr (by linarith only [hM_ge1])
    dsimp only [H_bound]; nlinarith only [h1, h2, Real.exp_pos 3000]
  have hH_gt_1000 : (1000 : ℝ) < H := by
    have h3000 : (1000 : ℝ) ≤ Real.exp 3000 := by have := Real.add_one_le_exp (3000 : ℝ); linarith only [this]
    linarith only [h3000, hHb_ge_exp3000, hH_gt]
  have hH_pos : 0 < H := by linarith only [hH_gt_1000]
  -- **Case A**: `z ≤ c_max ^ (399 / 400)` -> Archimedean Baker on `(x, y)` (depends ONLY on `k_xy`!)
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
      rw [hc_eq] at hz_small
      have hzy_lt : z < y := by
        by_contra hge; push Not at hge
        have h2z : (x : ℝ) ≤ 2 * (z : ℝ) := by exact_mod_cast (by omega : x ≤ 2 * z)
        have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
        have h1 : (x : ℝ) ^ ((1 : ℝ) / 400) ≤ 2 := by
          have hmul : (x : ℝ) ^ ((1 : ℝ) / 400) * (x : ℝ) ^ ((399 : ℝ) / 400) = (x : ℝ) := by
            rw [← Real.rpow_add hx_pos]; norm_num
          have hpos' : 0 < (x : ℝ) ^ ((399 : ℝ) / 400) := Real.rpow_pos_of_pos hx_pos _
          nlinarith only [h2z, hz_small, hmul, hpos']
        have h2 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) h1
        rw [Real.log_rpow hx_pos] at h2
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        have hlogx : H ≤ 400 := by
          have : H = Real.log (x : ℝ) := by dsimp only [H]; rw [hc_eq]
          linarith only [h2, hlog2, this]
        linarith only [hlogx, hH_gt_1000]
      have h93 := minimax_valuation_spectrum_archimedean_abc (η := 1 / 400)
        hz hzy_lt hyz.symm (by omega : z + y = x) hT (by norm_num) (by norm_num)
        (by rwa [show (1 : ℝ) - 1 / 400 = 399 / 400 by norm_num])
      have hR_eq : rad (z * y * x) = R := by dsimp only [R]; congr 1; ring
      have hk_eq : (largeValPrimes (y * x) T).card = k_xy := by dsimp only [k_xy]; rw [mul_comm]
      rw [hR_eq, hk_eq] at h93
      have hH_eq : H = Real.log (x : ℝ) := by dsimp only [H]; rw [hc_eq]
      have hfac_lt : ((Real.log (1 / (1 / 400 : ℝ) + 2) + 2) ^ (3 : ℕ) / (1 / 400 : ℝ)) *
          Real.exp (2000 * M_k) < Real.exp (3000 * M_k) := by
        have h402 : Real.log (1 / (1 / 400 : ℝ) + 2) + 2 ≤ 11 := by
          have h1 : (1 / (1 / 400 : ℝ) + 2 : ℝ) = 402 := by norm_num
          rw [h1]
          have h2 : (402 : ℝ) ≤ Real.exp 9 := by
            have h3 := ten_pow_le_exp_three_mul_m113 3; norm_num at h3; linarith only [h3]
          have h3 := Real.log_le_log (by norm_num) h2; rw [Real.log_exp] at h3; linarith only [h3]
        have hpre : ((Real.log (1 / (1 / 400 : ℝ) + 2) + 2) ^ (3 : ℕ) / (1 / 400 : ℝ)) ≤ 600000 := by
          have hnn : 0 ≤ Real.log (1 / (1 / 400 : ℝ) + 2) + 2 := by
            have : 0 ≤ Real.log (1 / (1 / 400 : ℝ) + 2) := Real.log_nonneg (by norm_num)
            linarith only [this]
          have hcb := pow_le_pow_left₀ hnn h402 3
          norm_num at hcb ⊢; linarith only [hcb]
        have hexp1000 : (600000 : ℝ) < Real.exp (1000 * M_k) := by
          have h1 := cube_div_six_le_exp_m113 (by linarith only [hM_ge1] : (0 : ℝ) ≤ 1000 * M_k)
          have h2 : (1000 : ℝ) ≤ 1000 * M_k := by linarith only [hM_ge1]
          have h3 := pow_le_pow_left₀ (by norm_num) h2 3
          norm_num at h3; linarith only [h1, h3]
        have hmul := mul_lt_mul_of_pos_right (lt_of_le_of_lt hpre hexp1000) (Real.exp_pos (2000 * M_k))
        rw [← Real.exp_add, show 1000 * M_k + 2000 * M_k = 3000 * M_k by ring] at hmul
        exact hmul
      have hH_le_Hb : H ≤ H_bound := by
        rw [hH_eq]
        have h93' : Real.log (x : ℝ) ≤
            ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) *
            (((Real.log (1 / (1 / 400 : ℝ) + 2) + 2) ^ (3 : ℕ) / (1 / 400 : ℝ)) * Real.exp (2000 * M_k)) := by
          dsimp only [LT, M_k] at h93 ⊢
          linarith only [h93, show ((Real.log (1 / (1 / 400 : ℝ) + 2) + 2) ^ (3 : ℕ) / (1 / 400 : ℝ)) *
            ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) *
            Real.exp (2000 * (((k_xy : ℝ) + 1) * (Real.log ((k_xy : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) =
            ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) *
            (((Real.log (1 / (1 / 400 : ℝ) + 2) + 2) ^ (3 : ℕ) / (1 / 400 : ℝ)) *
            Real.exp (2000 * (((k_xy : ℝ) + 1) * (Real.log ((k_xy : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2))))) by ring]
        have h2 := mul_le_mul_of_nonneg_left hfac_lt.le (show (0 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ) by positivity)
        have h3 : ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) ≤ H_bound := by
          dsimp only [H_bound]
          have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k)) hexp_EM_ge1
          linarith only [this]
        exact le_trans h93' (le_trans h2 h3)
      linarith only [hH_le_Hb, hH_gt]
  -- **Case B**: `z > c_max ^ (399 / 400)`!
  push Not at hz_small
  have hlogz_gt : (399 / 400 : ℝ) * H < Real.log (z : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hc_pos _) hz_small
    rw [Real.log_rpow hc_pos] at h1; exact h1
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
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hm_le : Real.log (max x y : ℝ) ≤ Real.log (x : ℝ) + Real.log (y : ℝ) := by
        rcases le_total (x : ℝ) (y : ℝ) with hle | hle
        · rw [max_eq_right hle]
          linarith [Real.log_nonneg (show (1 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx)]
        · rw [max_eq_left hle]
          linarith [Real.log_nonneg (show (1 : ℝ) ≤ (y : ℝ) by exact_mod_cast hy)]
      linarith only [h1, hlog2, hm_le, hH_gt_1000]
    · have hc_eq : c_max = x := by dsimp only [c_max]; omega
      have hlogx : Real.log (x : ℝ) = H := by dsimp only [H]; rw [hc_eq]
      have hlogy : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by exact_mod_cast hy)
      linarith only [hlogx, hlogy, hH_pos]
  -- Split `log z` into small-valuation part (`≤ T * L1R`) and `largeValPrimes z T`:
  have hlogz_eq : Real.log (z : ℝ) = ∑ p ∈ z.primeFactors, (z.factorization p : ℝ) * Real.log (p : ℝ) :=
    log_eq_sum_factorization_mul_log hz
  have hsmall_z : ∑ p ∈ z.primeFactors.filter (fun p => z.factorization p ≤ T),
      (z.factorization p : ℝ) * Real.log (p : ℝ) ≤ (T : ℝ) * L1R := by
    have h1 : ∑ p ∈ z.primeFactors.filter (fun p => z.factorization p ≤ T),
        (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
        ∑ p ∈ z.primeFactors, (T : ℝ) * Real.log (p : ℝ) := by
      calc ∑ p ∈ z.primeFactors.filter (fun p => z.factorization p ≤ T),
            (z.factorization p : ℝ) * Real.log (p : ℝ)
          ≤ ∑ p ∈ z.primeFactors.filter (fun p => z.factorization p ≤ T),
              (T : ℝ) * Real.log (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rcases Finset.mem_filter.mp hp with ⟨hp_pf, hv_le⟩
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv_le)
              (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp_pf).one_le))
        _ ≤ ∑ p ∈ z.primeFactors, (T : ℝ) * Real.log (p : ℝ) :=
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
          (Nat.primeFactors_mono (by exact ⟨x * y, by ring⟩) (by positivity))
      exact_mod_cast Nat.le_of_dvd (rad_pos _) hdvd
    rw [← Finset.mul_sum] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg T))
  have hT_L1R_small : (T : ℝ) * L1R ≤ (1 / 100 : ℝ) * H := by
    have hL1R_le_exp : L1R ≤ Real.exp M_k := by
      have h1 : L1R ≤ Real.exp L2R_plus := by
        rw [show Real.exp L2R_plus = L1R + 2 from Real.exp_log (by linarith only [hL1R_pos])]; linarith
      have h2 : L2R_plus ≤ M_k := by
        have hk1 : (1 : ℝ) ≤ (k_xy : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k_xy]
        dsimp only [M_k]; nlinarith only [hk1, hlk2_gt, hL2R_gt]
      exact le_trans h1 (Real.exp_le_exp.mpr h2)
    have h100 : 100 * ((T : ℝ) * L1R) ≤ H_bound := by
      have h1 : 100 * L1R ≤ Real.exp (3000 * M_k) := by
        have hc : (100 : ℝ) ≤ Real.exp 100 := by have := Real.add_one_le_exp (100 : ℝ); linarith only [this]
        have hm := mul_le_mul hc hL1R_le_exp (by linarith only [hL1R_pos]) (by positivity)
        rw [← Real.exp_add] at hm
        exact le_trans hm (Real.exp_le_exp.mpr (by linarith only [hM_ge1]))
      have h2 : (T : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ) := by
        have ha : (T : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := le_self_pow₀ hT_r1 (by norm_num)
        have hb : (1 : ℝ) ≤ LT ^ (6 : ℕ) := one_le_pow₀ (by linarith only [hLT_ge2])
        nlinarith only [ha, hb, hT_r1]
      have h3 := mul_le_mul h2 h1 (by positivity) (by positivity)
      have h4 := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k)) hexp_EM_ge1
      dsimp only [H_bound]
      linarith only [h3, h4, show (T : ℝ) * (100 * L1R) = 100 * ((T : ℝ) * L1R) by ring]
    linarith only [h100, hH_gt]
  have hlarge_z : (5 / 8 : ℝ) * H ≤
      ∑ p ∈ largeValPrimes z T, (z.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hpart : ∑ p ∈ z.primeFactors, (z.factorization p : ℝ) * Real.log (p : ℝ) =
        (∑ p ∈ largeValPrimes z T, (z.factorization p : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ z.primeFactors.filter (fun p => z.factorization p ≤ T), (z.factorization p : ℝ) * Real.log (p : ℝ)) := by
      have hcompl : z.primeFactors.filter (fun p => ¬ T < z.factorization p) =
          z.primeFactors.filter (fun p => z.factorization p ≤ T) := by
        ext p; simp only [Finset.mem_filter, not_lt]
      rw [← hcompl]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    linarith only [hlogz_eq, hpart, hlogz_gt, hsmall_z, hT_L1R_small, hH_pos]
  have hSz_ne : (largeValPrimes z T).Nonempty := by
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
        (Nat.primeFactors_mono (by exact ⟨x * y, by ring⟩) (by positivity))
    exact Nat.le_of_dvd (rad_pos _) hdvd
  have hrel_int : (x : ℤ) - (y : ℤ) = (z : ℤ) ∨ (x : ℤ) + (y : ℤ) = (z : ℤ) := by
    rcases hrel with h1 | h2
    · right; exact_mod_cast h1
    · left; omega
  have hR_comm : rad (z * y * x) = R := by dsimp only [R]; congr 1; ring
  have hk_comm : (largeValPrimes (y * x) T).card = k_xy := by dsimp only [k_xy]; rw [mul_comm]
  have hmax_le_c : max (y : ℝ) (x : ℝ) ≤ (c_max : ℝ) :=
    max_le (by exact_mod_cast le_trans (le_max_left y z) (le_max_right x (max y z)))
      (by exact_mod_cast le_max_left x (max y z))
  have hlog_max_le : Real.log (max (y : ℝ) (x : ℝ)) ≤ H :=
    Real.log_le_log (lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < y)) (le_max_left _ _)) hmax_le_c
  set ε : ℝ := (10 : ℝ) ^ 8 * (L3M ^ (3 : ℕ) / L2M)
  by_cases hreg1 : L2M < L2_thresh ∨ 1 / 10 < ε
  · -- **Regime 1**: `exp(C_M * E_M) ≥ M_z^2`, killed by `bundled_padic_composite_radical_bound`!
    have hMz2_le_exp : (M_z : ℝ) ^ (2 : ℕ) ≤ Real.exp (C_M * E_M) := by
      have h2log : 2 * Real.log ((M_z : ℝ) + 2) ≤ C_M * E_M := by
        have hD3 : (1 : ℝ) ≤ L3M ^ (3 : ℕ) := one_le_pow₀ hL3M_gt1.le
        have hlogM2_nn : 0 ≤ Real.log ((M_z : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M_z])
        rcases hreg1 with hlt | hε_gt
        · have hCM2 : 2 * L2_thresh ≤ C_M := le_max_right _ _
          have h1 : 2 ≤ C_M * (L3M ^ (3 : ℕ) / L2M) := by
            rw [show C_M * (L3M ^ (3 : ℕ) / L2M) = (C_M * L3M ^ (3 : ℕ)) / L2M by ring,
                le_div_iff₀ (by linarith only [hL2M_gt1])]
            have hCD : 2 * L2_thresh ≤ C_M * L3M ^ (3 : ℕ) :=
              le_trans hCM2 (le_mul_of_one_le_right hCM_pos.le hD3)
            linarith only [hlt, hCD]
          have := mul_le_mul_of_nonneg_right h1 hlogM2_nn
          dsimp only [E_M]; linarith only [this]
        · have hCM1 : 20 * (10 : ℝ) ^ 8 ≤ C_M := le_max_left _ _
          have h1 : 2 ≤ C_M * (L3M ^ (3 : ℕ) / L2M) := by
            have hmul := mul_le_mul_of_nonneg_right hCM1 (show (0 : ℝ) ≤ L3M ^ (3 : ℕ) / L2M by positivity)
            linarith only [hε_gt, hmul]
          have := mul_le_mul_of_nonneg_right h1 hlogM2_nn
          dsimp only [E_M]; linarith only [this]
      calc (M_z : ℝ) ^ (2 : ℕ) ≤ ((M_z : ℝ) + 2) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
        _ = Real.exp (2 * Real.log ((M_z : ℝ) + 2)) := by
            rw [show (2 : ℝ) * Real.log ((M_z : ℝ) + 2) = ((2 : ℕ) : ℝ) * Real.log ((M_z : ℝ) + 2) by norm_num,
                Real.exp_natCast_mul, Real.exp_log (by positivity)]
        _ ≤ Real.exp (C_M * E_M) := Real.exp_le_exp.mpr h2log
    have hpadic := bundled_padic_composite_radical_bound hz hy hx hyz.symm hxz.symm hxy.symm hrel_int hT
      (largeValPrimes z T) (Finset.filter_subset _ _)
    rw [hR_comm, hk_comm] at hpadic
    have hlogH_mono : (Real.log (Real.log (max (y : ℝ) (x : ℝ)) + 2) + 2) ^ (3 : ℕ) ≤
        (Real.log (H + 2) + 2) ^ (3 : ℕ) := by
      have hm1 : (1 : ℝ) ≤ max (y : ℝ) (x : ℝ) := le_trans (by exact_mod_cast hy) (le_max_left _ _)
      have hlog_nn : 0 ≤ Real.log (max (y : ℝ) (x : ℝ)) := Real.log_nonneg hm1
      have h1 : Real.log (Real.log (max (y : ℝ) (x : ℝ)) + 2) ≤ Real.log (H + 2) :=
        Real.log_le_log (by linarith only [hlog_nn]) (by linarith only [hlog_max_le])
      refine pow_le_pow_left₀ ?_ (by linarith only [h1]) 3
      have : 0 ≤ Real.log (Real.log (max (y : ℝ) (x : ℝ)) + 2) := Real.log_nonneg (by linarith only [hlog_nn])
      linarith only [this]
    set A_boot : ℝ := (8 / 5 : ℝ) * (M_z : ℝ) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * Real.exp (1150 * M_k)
    have hH_le_boot : H ≤ A_boot * (Real.log (H + 2) + 2) ^ (3 : ℕ) := by
      have hstep := mul_le_mul_of_nonneg_left hlogH_mono
        (show (0 : ℝ) ≤ (M_z : ℝ) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * Real.exp (1150 * M_k) by positivity)
      have hpadic' : ∑ p ∈ largeValPrimes z T, (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
          ((M_z : ℝ) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * Real.exp (1150 * M_k)) *
          (Real.log (Real.log (max (y : ℝ) (x : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
        dsimp only [M_z, LT, M_k]; linarith only [hpadic]
      have h1 := le_trans hlarge_z (le_trans hpadic' hstep)
      dsimp only [A_boot]; linarith only [h1]
    set H₀_r1 : ℝ := (M_z : ℝ) ^ (2 : ℕ) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k)
    have hH₀_le_Hb : H₀_r1 ≤ H_bound := by
      dsimp only [H₀_r1, H_bound]
      have := mul_le_mul_of_nonneg_right hMz2_le_exp (by positivity : (0 : ℝ) ≤ ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k))
      linarith only [this]
    have hH₀_ge_e8 : Real.exp 8 ≤ H₀_r1 := by
      have hM1 : (1 : ℝ) ≤ (M_z : ℝ) ^ (2 : ℕ) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ M_z))
      have h3000 : Real.exp 8 ≤ Real.exp (3000 * M_k) := Real.exp_le_exp.mpr (by linarith only [hM_ge1])
      have hMT : (1 : ℝ) ≤ (M_z : ℝ) ^ (2 : ℕ) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) := by nlinarith only [hM1, hT_fac_ge1]
      dsimp only [H₀_r1]; nlinarith only [hMT, h3000, Real.exp_pos 8]
    have hbase_r1 : A_boot * (Real.log (H₀_r1 + 2) + 2) ^ (3 : ℕ) ≤ H₀_r1 := by
      have hH₀_pos : 0 < H₀_r1 := lt_of_lt_of_le (Real.exp_pos 8) hH₀_ge_e8
      have hMz_r2 : (2 : ℝ) ≤ (M_z : ℝ) := by exact_mod_cast hMz_ge2
      have hMz_rpos : (0 : ℝ) < (M_z : ℝ) := by linarith only [hMz_r2]
      have hlog_H₀ : Real.log (H₀_r1 + 2) + 2 ≤ 3 * Real.log H₀_r1 := by
        have h1 : H₀_r1 + 2 ≤ 2 * H₀_r1 := by
          have : (2 : ℝ) ≤ Real.exp 8 := by have := Real.add_one_le_exp (8 : ℝ); linarith only [this]
          linarith only [this, hH₀_ge_e8]
        have h2 := Real.log_le_log (by linarith only [hH₀_pos]) h1
        rw [Real.log_mul (by norm_num) hH₀_pos.ne'] at h2
        have h3 : (8 : ℝ) ≤ Real.log H₀_r1 := by
          have := Real.log_le_log (Real.exp_pos 8) hH₀_ge_e8; rwa [Real.log_exp] at this
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        linarith only [h2, h3, hlog2]
      have hlog_H₀_split : Real.log H₀_r1 ≤ 2 * Real.log (M_z : ℝ) + 8 * LT + 3000 * M_k := by
        dsimp only [H₀_r1]
        rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
        push_cast
        have hlogT : Real.log (T : ℝ) ≤ LT := by
          have := Real.log_le_log (by positivity : (0 : ℝ) < (T : ℝ)) (by linarith : (T : ℝ) ≤ (T : ℝ) + 2)
          dsimp only [LT]; linarith only [this]
        have hlogLT : Real.log LT ≤ LT := by
          have := Real.log_le_sub_one_of_pos (by linarith only [hLT_ge2] : 0 < LT); linarith only [this]
        linarith only [hlogT, hlogLT]
      have hprod_le : Real.log (H₀_r1 + 2) + 2 ≤ (Real.log (M_z : ℝ) + 1) * LT * (9030 * M_k) := by
        have hlogMz_nn : 0 ≤ Real.log (M_z : ℝ) := Real.log_nonneg (by linarith only [hMz_r2])
        have hA : 2 * Real.log (M_z : ℝ) + 8 * LT + 3000 * M_k ≤ (Real.log (M_z : ℝ) + 1) * LT * (3010 * M_k) := by
          have h1 : (Real.log (M_z : ℝ) + 1) * LT ≥ 2 * (Real.log (M_z : ℝ) + 1) := by nlinarith only [hlogMz_nn, hLT_ge2]
          have h2 : (Real.log (M_z : ℝ) + 1) * LT ≥ LT := by nlinarith only [hlogMz_nn, hLT_ge2]
          have h3 : (Real.log (M_z : ℝ) + 1) * LT ≥ 2 := by nlinarith only [hlogMz_nn, hLT_ge2]
          nlinarith only [h1, h2, h3, hM_ge1, hlogMz_nn, hLT_ge2]
        linarith only [hlog_H₀, hlog_H₀_split, hA]
      have hnn : 0 ≤ Real.log (H₀_r1 + 2) + 2 := by
        have : 0 ≤ Real.log (H₀_r1 + 2) := Real.log_nonneg (by linarith only [hH₀_pos])
        linarith only [this]
      have hcube := pow_le_pow_left₀ hnn hprod_le 3
      rw [mul_pow, mul_pow, mul_pow] at hcube
      have hlogM_cb : (Real.log (M_z : ℝ) + 1) ^ (3 : ℕ) ≤ 64 * (M_z : ℝ) := by
        have h1 : Real.log (M_z : ℝ) + 1 ≤ 4 * (M_z : ℝ) ^ ((1 : ℝ) / 3) := by
          have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hMz_rpos ((1 : ℝ) / 3))
          rw [Real.log_rpow hMz_rpos] at hsub
          have hpow1 : (1 : ℝ) ≤ (M_z : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by linarith only [hMz_r2]) (by norm_num)
          linarith only [hsub, hpow1]
        have h3 := pow_le_pow_left₀ (by linarith [Real.log_nonneg (by linarith only [hMz_r2] : (1 : ℝ) ≤ (M_z : ℝ))]) h1 3
        rw [mul_pow, ← Real.rpow_natCast ((M_z : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hMz_rpos.le] at h3
        have hexp : ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 := by norm_num
        rw [hexp, Real.rpow_one] at h3; norm_num at h3; exact h3
      have hMk_cb : (8 / 5 : ℝ) * 64 * (9030 : ℝ) ^ (3 : ℕ) * M_k ^ (3 : ℕ) ≤ Real.exp (1850 * M_k) := by
        have hM3 : M_k ^ (3 : ℕ) ≤ 6 * Real.exp M_k := by
          have := cube_div_six_le_exp_m113 (x := M_k) (by linarith only [hM_ge1]); linarith only [this]
        have hc : (8 / 5 : ℝ) * 64 * (9030 : ℝ) ^ (3 : ℕ) * 6 ≤ Real.exp 48 := by
          have h2 := ten_pow_le_exp_three_mul_m113 16; norm_num at h2; linarith only [h2]
        have h1 : (8 / 5 : ℝ) * 64 * (9030 : ℝ) ^ (3 : ℕ) * M_k ^ (3 : ℕ) ≤
            ((8 / 5 : ℝ) * 64 * (9030 : ℝ) ^ (3 : ℕ) * 6) * Real.exp M_k := by
          have := mul_le_mul_of_nonneg_left hM3 (by positivity : (0 : ℝ) ≤ (8 / 5 : ℝ) * 64 * (9030 : ℝ) ^ (3 : ℕ))
          linarith only [this]
        have h2 := mul_le_mul_of_nonneg_right hc (Real.exp_pos M_k).le
        rw [← Real.exp_add] at h2
        exact le_trans h1 (le_trans h2 (Real.exp_le_exp.mpr (by linarith only [hM_ge1])))
      have h1 := mul_le_mul_of_nonneg_left hcube (show (0 : ℝ) ≤ A_boot by positivity)
      have h2 : A_boot * ((Real.log (M_z : ℝ) + 1) ^ (3 : ℕ) * LT ^ (3 : ℕ) * ((9030 : ℝ) ^ (3 : ℕ) * M_k ^ (3 : ℕ))) ≤ H₀_r1 := by
        have hA := mul_le_mul hlogM_cb hMk_cb (by positivity) (by positivity)
        have hB := mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ (M_z : ℝ) * (T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ) * Real.exp (1150 * M_k))
        have hexp_add : Real.exp (1850 * M_k) * Real.exp (1150 * M_k) = Real.exp (3000 * M_k) := by
          rw [← Real.exp_add]; congr 1; ring
        have h64_le : ((Real.log (M_z : ℝ) + 1) ^ (3 : ℕ) * ((8 / 5 : ℝ) * 64 * (9030 : ℝ) ^ (3 : ℕ) * M_k ^ (3 : ℕ))) *
            ((M_z : ℝ) * (T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ) * Real.exp (1150 * M_k)) / 64 ≤
            (64 * (M_z : ℝ) * Real.exp (1850 * M_k)) *
            ((M_z : ℝ) * (T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ) * Real.exp (1150 * M_k)) / 64 :=
          div_le_div_of_nonneg_right hB (by norm_num)
        dsimp only [A_boot, H₀_r1]
        calc (8 / 5 : ℝ) * (M_z : ℝ) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * Real.exp (1150 * M_k) *
              ((Real.log (M_z : ℝ) + 1) ^ (3 : ℕ) * LT ^ (3 : ℕ) * ((9030 : ℝ) ^ (3 : ℕ) * M_k ^ (3 : ℕ)))
            = ((Real.log (M_z : ℝ) + 1) ^ (3 : ℕ) * ((8 / 5 : ℝ) * 64 * (9030 : ℝ) ^ (3 : ℕ) * M_k ^ (3 : ℕ))) *
              ((M_z : ℝ) * (T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ) * Real.exp (1150 * M_k)) / 64 := by ring
          _ ≤ (64 * (M_z : ℝ) * Real.exp (1850 * M_k)) *
              ((M_z : ℝ) * (T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ) * Real.exp (1150 * M_k)) / 64 := h64_le
          _ = (M_z : ℝ) ^ (2 : ℕ) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * (Real.exp (1850 * M_k) * Real.exp (1150 * M_k)) := by ring
          _ = (M_z : ℝ) ^ (2 : ℕ) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) := by rw [hexp_add]
      exact le_trans h1 h2
    exact absurd hH_le_boot (not_le.mpr (self_bootstrap_log_cube_lt_m113 (by positivity) hH₀_ge_e8 (lt_of_le_of_lt hH₀_le_Hb hH_gt) hbase_r1))
  -- **Regime 2**: `L2_thresh ≤ L2M ∧ ε ≤ 1 / 10`
  push Not at hreg1
  rcases hreg1 with ⟨hL2M_ge_th, hε_le⟩
  have hL2M_ge15 : (10 : ℝ) ^ 15 ≤ L2M := le_trans hL2th_ge15 hL2M_ge_th
  have hε_ge : (10 : ℝ) ^ 8 / L2M ≤ ε := by
    have hD3 : (1 : ℝ) ≤ L3M ^ (3 : ℕ) := one_le_pow₀ hL3M_gt1.le
    dsimp only [ε]; rw [div_eq_mul_one_div, show (10 : ℝ) ^ 8 * (L3M ^ (3 : ℕ) / L2M) =
      (10 : ℝ) ^ 8 * (1 / L2M) * L3M ^ (3 : ℕ) by ring]
    exact le_mul_of_one_le_right (by positivity) hD3
  obtain ⟨_, hlogM_ge, _, hlogM10_le, hM_eps2, heps2_logM⟩ :=
    large_M_exp_dominance_m113 hL2M_ge15 hε_ge
  have hM_pos : (0 : ℝ) < (M_z : ℝ) := by exact_mod_cast (by omega : 0 < M_z)
  have hMz_ge1 : (1 : ℝ) ≤ (M_z : ℝ) := by exact_mod_cast (by omega : 1 ≤ M_z)
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_ge
  set H₀ : ℝ := (M_z : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k)
  have hH₀_le_Hb : H₀ ≤ H_bound := by
    have hpow : (M_z : ℝ) ^ (20 * ε) ≤ Real.exp (C_M * E_M) := by
      rw [Real.rpow_def_of_pos hM_pos]
      refine Real.exp_le_exp.mpr ?_
      have hlog_le : Real.log (M_z : ℝ) ≤ Real.log ((M_z : ℝ) + 2) := Real.log_le_log hM_pos (by linarith)
      have h1 : Real.log (M_z : ℝ) * (20 * ε) ≤ (20 * (10 : ℝ) ^ 8) * E_M := by
        have := mul_le_mul_of_nonneg_right hlog_le (show (0 : ℝ) ≤ 20 * ε by positivity)
        dsimp only [ε, E_M] at this ⊢; linarith only [this]
      exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hEM_nn)
    dsimp only [H₀, H_bound]
    have := mul_le_mul_of_nonneg_right hpow (by positivity : (0 : ℝ) ≤ ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k))
    linarith only [this]
  have hH_gt_H₀ : H₀ < H := lt_of_le_of_lt hH₀_le_Hb hH_gt
  -- Deduce `H ≤ (R : ℝ)` unconditionally from Module 62 (`unconditional_global_sharp_subpolynomial_abc`)!
  have hH_le_R : H ≤ (R : ℝ) := by
    have hR_ge_M : (M_z : ℝ) ≤ (R : ℝ) := by exact_mod_cast hMz_le_R
    have hlogR_ge : Real.exp L2M / 2 ≤ L1R := le_trans hlogM_ge (Real.log_le_log hM_pos hR_ge_M)
    have hL2R_ge_th : L2_thresh / 2 ≤ log2R (R : ℝ) := by
      have hL1R_ge3 : 3 ≤ L1R := by
        have hexp : L2M ^ (3 : ℕ) / 6 ≤ Real.exp L2M := cube_div_six_le_exp_m113 (by linarith only [hL2M_ge15])
        have hsq : (10 : ℝ) ^ 30 ≤ L2M ^ (2 : ℕ) := by nlinarith only [hL2M_ge15]
        have hcb : (10 : ℝ) ^ 45 ≤ L2M ^ (3 : ℕ) := by
          rw [show L2M ^ (3 : ℕ) = L2M ^ (2 : ℕ) * L2M by ring]; nlinarith only [hsq, hL2M_ge15]
        linarith only [hlogR_ge, hexp, hcb]
      have hL2R_eq : log2R (R : ℝ) = Real.log L1R := by dsimp only [log2R]; rw [max_eq_right hL1R_ge3]
      rw [hL2R_eq]
      have h1 := Real.log_le_log (by positivity) hlogR_ge
      rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      linarith only [h1, hlog2, hL2M_ge_th, hL2th_ge15]
    set L2R : ℝ := log2R (R : ℝ)
    set L3R : ℝ := log3R (R : ℝ)
    have hL2R_ge14 : (10 : ℝ) ^ 14 ≤ L2R := by linarith only [hL2R_ge_th, hL2th_ge15]
    have hL3R_eq : L3R = Real.log L2R := by
      dsimp only [L3R, log3R]; rw [max_eq_right (by linarith only [hL2R_ge14] : 3 ≤ L2R)]
    have hL3R_cube : L3R ^ (3 : ℕ) ≤ 64 * L2R ^ ((3 : ℝ) / 4) := by
      rw [hL3R_eq]; exact log_cube_le_64_rpow_m113 (by linarith only [hL2R_ge14])
    have hL2R_qtr : 500 * (C_glob + 1) ≤ L2R ^ ((1 : ℝ) / 4) := by
      have h1 : (500 * (C_glob + 1)) ^ (4 : ℕ) ≤ L2R := by
        have hth : 4 * (500 * (C_glob + 1)) ^ (4 : ℕ) ≤ L2_thresh := le_max_right _ _
        have hnn : 0 ≤ (500 * (C_glob + 1)) ^ (4 : ℕ) := by positivity
        linarith only [hL2R_ge_th, hth, hnn]
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (500 * (C_glob + 1)) 4, ← Real.rpow_mul (by positivity)] at h2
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
    have hglob_H : H ≤ Real.exp (C_glob * L1R * (L3R ^ (3 : ℕ) / L2R)) := by
      rcases hrel with hxyz | hyzx
      · have hc_eq : c_max = z := by dsimp only [c_max]; omega
        dsimp only [H]; rw [hc_eq]; exact hglob x y z hx hy hxy hxyz
      · have hc_eq : c_max = x := by dsimp only [c_max]; omega
        have hR_eq : rad (y * z * x) = R := by dsimp only [R]; congr 1; ring
        have h1 := hglob y z x hy hz hyz hyzx
        rw [hR_eq] at h1; dsimp only [H]; rw [hc_eq]; exact h1
    have hR_rpos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r2]
    calc H ≤ Real.exp (C_glob * L1R * (L3R ^ (3 : ℕ) / L2R)) := hglob_H
      _ = Real.exp ((C_glob * (L3R ^ (3 : ℕ) / L2R)) * L1R) := by congr 1; ring
      _ ≤ Real.exp (1 * L1R) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hratio]) (by linarith only [hL1R_pos]))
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
      have hexp : L2M ^ (3 : ℕ) / 6 ≤ Real.exp L2M := cube_div_six_le_exp_m113 (by linarith only [hL2M_ge15])
      have hsq : (10 : ℝ) ^ 30 ≤ L2M ^ (2 : ℕ) := by nlinarith only [hL2M_ge15]
      have hcb : (10 : ℝ) ^ 45 ≤ L2M ^ (3 : ℕ) := by
        rw [show L2M ^ (3 : ℕ) = L2M ^ (2 : ℕ) * L2M by ring]; nlinarith only [hsq, hL2M_ge15]
      have hlogR_ge : Real.exp L2M / 2 ≤ L1R := le_trans hlogM_ge (Real.log_le_log hM_pos (by exact_mod_cast hMz_le_R))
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
      have hlog := Real.log_lt_log (by positivity) h1r
      rw [Real.log_pow] at hlog
      have hpos_c : 1 ≤ Nat.clog 2 N_d := by
        by_contra h0; push Not at h0
        have heq0 : Nat.clog 2 N_d = 0 := by omega
        have hle := Nat.le_pow_clog (by norm_num : 1 < 2) N_d
        rw [heq0] at hle; omega
      have hsub : ((Nat.clog 2 N_d - 1 : ℕ) : ℝ) = (Nat.clog 2 N_d : ℝ) - 1 := by
        rw [Nat.cast_sub hpos_c]; simp
      rw [hsub] at hlog
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith only [hlog, hlog2, show (0 : ℝ) ≤ (Nat.clog 2 N_d : ℝ) - 1 by rw [← hsub]; exact Nat.cast_nonneg _]
    have hNd_le_4R : (N_d : ℝ) ≤ 4 * (R : ℝ) := by
      dsimp only [N_d]; push_cast
      have hceil : (⌈H / Real.log 2⌉₊ : ℝ) < H / Real.log 2 + 1 :=
        Nat.ceil_lt_add_one (div_nonneg hH_pos.le (Real.log_pos (by norm_num)).le)
      have hdiv : H / Real.log 2 ≤ 2 * (R : ℝ) := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith only [hH_le_R, hlog2, hR_r2]
      linarith only [hceil, hdiv, hR_r2]
    have hlog_Nd : Real.log (N_d : ℝ) ≤ L1R + 2 := by
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < N_d)) hNd_le_4R
      rw [Real.log_mul (by norm_num) (by linarith only [hR_r2])] at h1
      have hlog4 : Real.log 4 ≤ 2 := by
        have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [h4, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
      dsimp only [L1R]; linarith only [h1, hlog4]
    linarith only [hclog_le, hlog_Nd, hL1R_ge10]
  obtain ⟨j₀, hj₀_mem, hdich⟩ := exists_weighted_dyadic_largeVal_bucket_dichotomy
    (a := z) (T := T) (B := B_dyad) (ε := ε) hT hB_ge1 hε_pos hvp_lt hMz_ge2 (by linarith only [hlarge_z, hH_pos])
  set S_j : Finset ℕ := (largeValPrimes z T).filter (fun p => 2 ^ j₀ ≤ z.factorization p ∧ z.factorization p < 2 ^ (j₀ + 1))
  set m : ℕ := 2 ^ j₀
  set M_j : ℕ := ∏ p ∈ S_j, p
  have hSj_sub_Sz : S_j ⊆ largeValPrimes z T := Finset.filter_subset _ _
  have hSj_sub_z : S_j ⊆ z.primeFactors := Finset.Subset.trans hSj_sub_Sz (Finset.filter_subset _ _)
  rcases hdich with ⟨hMj_big, hmlog_ge⟩ | ⟨hMj_small, hB_Wj_ge⟩
  · -- **Subcase 2b (Heavy big bucket!)**: `M_z^(ε/2) < M_j` AND `γ ≥ (5 / 128) * ε` (ZERO `log R` loss)!
    have hSj_ne : S_j.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hMj1 : M_j = 1 := by dsimp only [M_j]; rw [hempty, Finset.prod_empty]
      have hgt1 : (1 : ℝ) < (M_z : ℝ) ^ (ε / 2) := Real.one_lt_rpow (by exact_mod_cast hMz_ge2) (by positivity)
      change (M_z : ℝ) ^ (ε / 2) < (M_j : ℝ) at hMj_big
      rw [hMj1] at hMj_big; norm_num at hMj_big; linarith only [hMj_big, hgt1]
    have hMj_le_Mz : M_j ≤ M_z := Nat.le_of_dvd (by omega) (Finset.prod_dvd_prod_of_subset _ _ id hSj_sub_Sz)
    set γ : ℝ := (m : ℝ) * Real.log (M_j : ℝ) / H
    have hγ_ge : (5 / 128 : ℝ) * ε ≤ γ := by
      dsimp only [γ]; rw [le_div_iff₀ hH_pos]
      have h1 := mul_le_mul_of_nonneg_left hlarge_z (show (0 : ℝ) ≤ ε / 16 by positivity)
      linarith only [h1, hmlog_ge]
    have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_ge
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
    set k_tot : ℕ := max 1 k_xy
    have hk_tot_ge1 : 1 ≤ k_tot := le_max_left _ _
    have hk_tot_le_xy : (k_tot : ℝ) ≤ (k_xy : ℝ) + 1 := by
      dsimp only [k_tot]; push_cast
      exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) k_xy]) (by linarith)
    have hs_le : (largeValPrimes (x * y) T).card ≤ k_tot := le_max_right 1 k_xy
    have hm_pos : 1 ≤ m := by dsimp only [m]; exact Nat.one_le_pow j₀ 2 (by norm_num)
    have hm_le_val : ∀ p ∈ S_j, m ≤ z.factorization p := fun p hp => (Finset.mem_filter.mp hp).2.1
    have ⟨hg1, hg2, hg3, hg4⟩ :=
      composite_subcase2b_four_goals (R := R) (k_xy := k_xy) (k_tot := k_tot) (M_top := M_z) (T := T)
        (H := H) (γ := γ) hT hk_tot_ge1 hk_tot_le_xy hMz_ge2 hL1R_pos hL2M_ge15 hε_le
        hlogM_ge hlogM10_le heps2_logM hγ_ge hH_gt_H₀
    exact composite_bundled_multiscale_sheared_kill S_j hx hy hz hxy hxz hyz hrel
      hT hk_tot_ge1 hMz_ge2 hε_pos hε_le hH_pos hH_le_R hx_le_H hy_le_H hxy_sum
      hSj_ne hSj_sub_z hm_pos hm_le_val hMj_le_Mz hMj_big hs_le
      hγ_pos hγ_le1 hM_eps2 hg1 hg2 hg3 hg4
  · -- **Subcase 2a (Small heavy bucket)**: `M_j ≤ M_z^(ε/2)` AND `(3/4) W_tot ≤ B_dyad * W_j`!
    have hpadic := bundled_padic_composite_radical_bound hz hy hx hyz.symm hxz.symm hxy.symm hrel_int hT
      S_j hSj_sub_z
    rw [hR_comm, hk_comm] at hpadic
    have hlogH_mono : (Real.log (Real.log (max (y : ℝ) (x : ℝ)) + 2) + 2) ^ (3 : ℕ) ≤
        (Real.log (H + 2) + 2) ^ (3 : ℕ) := by
      have hm1 : (1 : ℝ) ≤ max (y : ℝ) (x : ℝ) := le_trans (by exact_mod_cast hy) (le_max_left _ _)
      have hlog_nn : 0 ≤ Real.log (max (y : ℝ) (x : ℝ)) := Real.log_nonneg hm1
      have h1 : Real.log (Real.log (max (y : ℝ) (x : ℝ)) + 2) ≤ Real.log (H + 2) :=
        Real.log_le_log (by linarith only [hlog_nn]) (by linarith only [hlog_max_le])
      refine pow_le_pow_left₀ ?_ (by linarith only [h1]) 3
      have : 0 ≤ Real.log (Real.log (max (y : ℝ) (x : ℝ)) + 2) := Real.log_nonneg (by linarith only [hlog_nn])
      linarith only [this]
    have hL1R_le_expMk : L1R ≤ Real.exp M_k := by
      have h1 : L1R ≤ Real.exp L2R_plus := by
        rw [show Real.exp L2R_plus = L1R + 2 from Real.exp_log (by linarith only [hL1R_pos])]; linarith
      have h2 : L2R_plus ≤ M_k := by
        have hk1 : (1 : ℝ) ≤ (k_xy : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k_xy]
        dsimp only [M_k]; nlinarith only [hk1, hlk2_gt, hL2R_gt]
      exact le_trans h1 (Real.exp_le_exp.mpr h2)
    set A_2a : ℝ := 10 * (M_z : ℝ) ^ (ε / 2) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * Real.exp (1151 * M_k)
    have hH_le_2a : H ≤ A_2a * (Real.log (H + 2) + 2) ^ (3 : ℕ) := by
      have hsum_le : ∑ p ∈ S_j, (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
          ((M_z : ℝ) ^ (ε / 2) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * Real.exp (1150 * M_k)) *
          (Real.log (H + 2) + 2) ^ (3 : ℕ) := by
        have h1 : (M_j : ℝ) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * Real.exp (1150 * M_k) ≤
            (M_z : ℝ) ^ (ε / 2) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * Real.exp (1150 * M_k) := by
          have := mul_le_mul_of_nonneg_right hMj_small (by positivity : (0 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * Real.exp (1150 * M_k))
          linarith only [this]
        have h2 := mul_le_mul h1 hlogH_mono (by
          have hm1 : (1 : ℝ) ≤ max (y : ℝ) (x : ℝ) := le_trans (by exact_mod_cast hy) (le_max_left _ _)
          have hlog_nn : 0 ≤ Real.log (max (y : ℝ) (x : ℝ)) := Real.log_nonneg hm1
          have : 0 ≤ Real.log (Real.log (max (y : ℝ) (x : ℝ)) + 2) := Real.log_nonneg (by linarith only [hlog_nn])
          positivity) (by positivity)
        have hpadic' : ∑ p ∈ S_j, (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
            ((M_j : ℝ) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * Real.exp (1150 * M_k)) *
            (Real.log (Real.log (max (y : ℝ) (x : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
          dsimp only [M_j, LT, M_k]; linarith only [hpadic]
        exact le_trans hpadic' h2
      have hB_exp : (B_dyad : ℝ) ≤ 4 * Real.exp M_k := by linarith only [hB_le_4L1R, hL1R_le_expMk]
      have hWj_nn : 0 ≤ ∑ p ∈ S_j, (z.factorization p : ℝ) * Real.log (p : ℝ) :=
        Finset.sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (hSj_sub_z hp)).one_le))
      have h1 : (15 / 32 : ℝ) * H ≤ (4 * Real.exp M_k) *
          (((M_z : ℝ) ^ (ε / 2) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * Real.exp (1150 * M_k)) *
          (Real.log (H + 2) + 2) ^ (3 : ℕ)) := by
        have ha : (15 / 32 : ℝ) * H ≤ (B_dyad : ℝ) * (∑ p ∈ S_j, (z.factorization p : ℝ) * Real.log (p : ℝ)) := by
          linarith only [hlarge_z, hB_Wj_ge]
        have hb := mul_le_mul hB_exp hsum_le hWj_nn (by positivity)
        exact le_trans ha hb
      have hexp_comb : Real.exp M_k * Real.exp (1150 * M_k) = Real.exp (1151 * M_k) := by
        rw [← Real.exp_add]; congr 1; ring
      have hnn : 0 ≤ (M_z : ℝ) ^ (ε / 2) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * Real.exp (1151 * M_k) *
          (Real.log (H + 2) + 2) ^ (3 : ℕ) := by
        have : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_pos])
        positivity
      have h1' : (15 / 32 : ℝ) * H ≤ 4 * ((M_z : ℝ) ^ (ε / 2) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) *
          Real.exp (1151 * M_k) * (Real.log (H + 2) + 2) ^ (3 : ℕ)) := by
        calc (15 / 32 : ℝ) * H
            ≤ (4 * Real.exp M_k) * (((M_z : ℝ) ^ (ε / 2) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * Real.exp (1150 * M_k)) *
                (Real.log (H + 2) + 2) ^ (3 : ℕ)) := h1
          _ = 4 * ((M_z : ℝ) ^ (ε / 2) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * (Real.exp M_k * Real.exp (1150 * M_k)) *
                (Real.log (H + 2) + 2) ^ (3 : ℕ)) := by ring
          _ = 4 * ((M_z : ℝ) ^ (ε / 2) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * Real.exp (1151 * M_k) *
                (Real.log (H + 2) + 2) ^ (3 : ℕ)) := by rw [hexp_comb]
      dsimp only [A_2a]; linarith only [h1', hnn]
    have hH₀_ge_e8 : Real.exp 8 ≤ H₀ := by
      have h1 : (1 : ℝ) ≤ (M_z : ℝ) ^ (20 * ε) := Real.one_le_rpow hMz_ge1 (by positivity)
      have h3000 : Real.exp 8 ≤ Real.exp (3000 * M_k) := Real.exp_le_exp.mpr (by linarith only [hM_ge1])
      have h12 : (1 : ℝ) ≤ (M_z : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) := by nlinarith only [h1, hT_fac_ge1]
      dsimp only [H₀]; nlinarith only [h12, h3000, Real.exp_pos 8]
    have hbase_2a : A_2a * (Real.log (H₀ + 2) + 2) ^ (3 : ℕ) ≤ H₀ := by
      have hH₀_pos : 0 < H₀ := lt_of_lt_of_le (Real.exp_pos 8) hH₀_ge_e8
      have hlogH₀_le : Real.log (H₀ + 2) + 2 ≤ 3 * Real.log H₀ := by
        have h1 : H₀ + 2 ≤ 2 * H₀ := by
          have : (2 : ℝ) ≤ Real.exp 8 := by have := Real.add_one_le_exp (8 : ℝ); linarith only [this]
          linarith only [this, hH₀_ge_e8]
        have h2 := Real.log_le_log (by linarith only [hH₀_pos]) h1
        rw [Real.log_mul (by norm_num) hH₀_pos.ne'] at h2
        have h3 : (8 : ℝ) ≤ Real.log H₀ := by
          have := Real.log_le_log (Real.exp_pos 8) hH₀_ge_e8; rwa [Real.log_exp] at this
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        linarith only [h2, h3, hlog2]
      have hlogH₀_split : Real.log H₀ ≤ (20 * ε) * Real.log (M_z : ℝ) + 8 * LT + 3000 * M_k := by
        dsimp only [H₀]
        rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_rpow hM_pos, Real.log_pow, Real.log_pow, Real.log_exp]
        push_cast
        have hlogT : Real.log (T : ℝ) ≤ LT := by
          have := Real.log_le_log (by positivity : (0 : ℝ) < (T : ℝ)) (by linarith : (T : ℝ) ≤ (T : ℝ) + 2)
          dsimp only [LT]; linarith only [this]
        have hlogLT : Real.log LT ≤ LT := by
          have := Real.log_le_sub_one_of_pos (by linarith only [hLT_ge2] : 0 < LT); linarith only [this]
        linarith only [hlogT, hlogLT]
      have hcube_bound : (Real.log (H₀ + 2) + 2) ^ (3 : ℕ) ≤
          (M_z : ℝ) ^ (19 * ε) * LT ^ (3 : ℕ) * Real.exp (1840 * M_k) := by
        have hS_ge2 : (2 : ℝ) ≤ Real.log (M_z : ℝ) := by
          have := cube_div_six_le_exp_m113 (by linarith only [hL2M_ge15] : 0 ≤ L2M)
          have hsq : (10 : ℝ) ^ 30 ≤ L2M ^ (2 : ℕ) := by nlinarith only [hL2M_ge15]
          have hcb : (10 : ℝ) ^ 45 ≤ L2M ^ (3 : ℕ) := by
            rw [show L2M ^ (3 : ℕ) = L2M ^ (2 : ℕ) * L2M by ring]; nlinarith only [hsq, hL2M_ge15]
          linarith only [hlogM_ge, this, hcb]
        have hS1 : (Real.log (M_z : ℝ)) ^ (3 : ℕ) ≤ (M_z : ℝ) ^ (ε / 20) :=
          le_trans (pow_le_pow_right₀ (by linarith only [hS_ge2]) (by norm_num : 3 ≤ 10)) hlogM10_le
        have hsum_le : Real.log (H₀ + 2) + 2 ≤ 3 * (2 * Real.log (M_z : ℝ) + 8 * LT + 3000 * M_k) := by
          have h20e : 20 * ε ≤ 2 := by linarith only [hε_le]
          have := mul_le_mul_of_nonneg_right h20e (Real.log_nonneg hMz_ge1)
          linarith only [hlogH₀_le, hlogH₀_split, this]
        have hprod_le : 3 * (2 * Real.log (M_z : ℝ) + 8 * LT + 3000 * M_k) ≤
            (Real.log (M_z : ℝ)) * LT * (9030 * M_k) := by
          have h1 : Real.log (M_z : ℝ) * LT ≥ 2 * Real.log (M_z : ℝ) := by nlinarith only [hS_ge2, hLT_ge2]
          have h2 : Real.log (M_z : ℝ) * LT ≥ 2 * LT := by nlinarith only [hS_ge2, hLT_ge2]
          have h3 : Real.log (M_z : ℝ) * LT ≥ 4 := by nlinarith only [hS_ge2, hLT_ge2]
          nlinarith only [h1, h2, h3, hM_ge1, hS_ge2, hLT_ge2]
        have hnn : 0 ≤ Real.log (H₀ + 2) + 2 := by
          have : 0 ≤ Real.log (H₀ + 2) := Real.log_nonneg (by linarith only [hH₀_pos])
          linarith only [this]
        have h3 := pow_le_pow_left₀ hnn (le_trans hsum_le hprod_le) 3
        rw [mul_pow, mul_pow, mul_pow] at h3
        have hMk3 : (9030 : ℝ) ^ (3 : ℕ) * M_k ^ (3 : ℕ) ≤ Real.exp (1840 * M_k) := by
          have hc : (9030 : ℝ) ^ (3 : ℕ) * 6 ≤ Real.exp 42 := by
            have h2' := ten_pow_le_exp_three_mul_m113 14; norm_num at h2'; linarith only [h2']
          have hM3 : M_k ^ (3 : ℕ) ≤ 6 * Real.exp M_k := by
            have := cube_div_six_le_exp_m113 (x := M_k) (by linarith only [hM_ge1]); linarith only [this]
          have h1 : (9030 : ℝ) ^ (3 : ℕ) * M_k ^ (3 : ℕ) ≤ ((9030 : ℝ) ^ (3 : ℕ) * 6) * Real.exp M_k := by
            have := mul_le_mul_of_nonneg_left hM3 (by positivity : (0 : ℝ) ≤ (9030 : ℝ) ^ (3 : ℕ))
            linarith only [this]
          have h2 := mul_le_mul_of_nonneg_right hc (Real.exp_pos M_k).le
          rw [← Real.exp_add] at h2
          exact le_trans h1 (le_trans h2 (Real.exp_le_exp.mpr (by linarith only [hM_ge1])))
        have hM19 : (Real.log (M_z : ℝ)) ^ (3 : ℕ) ≤ (M_z : ℝ) ^ (19 * ε) :=
          le_trans hS1 (Real.rpow_le_rpow_of_exponent_le hMz_ge1 (by linarith only [hε_pos]))
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hM19 (by positivity : (0 : ℝ) ≤ LT ^ (3 : ℕ)))
          hMk3 (by positivity) (by positivity)
        exact le_trans h3 hmul
      have h1 := mul_le_mul_of_nonneg_left hcube_bound (show (0 : ℝ) ≤ A_2a by positivity)
      have hMpow : (M_z : ℝ) ^ (ε / 2) * (M_z : ℝ) ^ (19 * ε) ≤ (M_z : ℝ) ^ (20 * ε) := by
        rw [← Real.rpow_add hM_pos]
        exact Real.rpow_le_rpow_of_exponent_le hMz_ge1 (by linarith only [hε_pos])
      have hexp10 : 10 * Real.exp (1151 * M_k) * Real.exp (1840 * M_k) ≤ Real.exp (3000 * M_k) := by
        have hprod : Real.exp (1151 * M_k) * Real.exp (1840 * M_k) = Real.exp (2991 * M_k) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [mul_assoc, hprod]
        have hm := mul_le_mul_of_nonneg_right ten_le_exp_three_m113 (Real.exp_pos (2991 * M_k)).le
        rw [← Real.exp_add] at hm
        exact le_trans hm (Real.exp_le_exp.mpr (by linarith only [hM_ge1]))
      have h2 := mul_le_mul hMpow hexp10 (by positivity) (by positivity)
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ))
      dsimp only [A_2a, H₀] at h1 ⊢
      linarith only [h1, h3,
        show 10 * (M_z : ℝ) ^ (ε / 2) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * Real.exp (1151 * M_k) *
          ((M_z : ℝ) ^ (19 * ε) * LT ^ (3 : ℕ) * Real.exp (1840 * M_k)) =
          ((M_z : ℝ) ^ (ε / 2) * (M_z : ℝ) ^ (19 * ε)) * (10 * Real.exp (1151 * M_k) * Real.exp (1840 * M_k)) *
          ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) by ring,
        show (M_z : ℝ) ^ (20 * ε) * Real.exp (3000 * M_k) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) =
          (M_z : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) by ring]
    exact absurd hH_le_2a (not_le.mpr (self_bootstrap_log_cube_lt_m113 (by positivity) hH₀_ge_e8 hH_gt_H₀ hbase_2a))

/-- **따름정리 113.2 (`unconditional_sunit_plus_sunit_eq_squarefull_subpoly_abc`)**:
임의의 서로소 $a, b \ge 1$와 무제곱 $d \ge 1$, 임의의 $w \ge 1$이 $a + b = d w^2$를 만족할 때
($k_S = \omega(a b)$, $R = \operatorname{rad}(a b d w^2)$, $W = \operatorname{rad}(w)$),
$w$의 소인수 개수 $\omega(w)$가 무제한이고 $d$가 아무리 커도 $\log(d w^2)$는
$W = \operatorname{rad}(w)$에 대해 **순수 부다항식** $W^{O((\log_3 W)^3 / \log_2 W)}$로 억제된다! -/
theorem unconditional_sunit_plus_sunit_eq_squarefull_subpoly_abc :
    ∃ C_M : ℝ, 0 < C_M ∧
      ∀ {a b d w : ℕ},
        1 ≤ a → 1 ≤ b → 1 ≤ d → 1 ≤ w →
        a.Coprime b → Squarefree d → a + b = d * w ^ 2 →
        let R : ℕ := rad (a * b * (d * w ^ 2))
        let k_S : ℕ := (a * b).primeFactors.card
        let W : ℕ := rad w
        Real.log ((d * w ^ 2 : ℕ) : ℝ) ≤
          Real.exp (C_M * (Real.log ((W : ℝ) + 2) *
            ((log3R ((W : ℝ) + 2)) ^ (3 : ℕ) / log2R ((W : ℝ) + 2)))) *
            ((Real.log (3 : ℝ) + 2) ^ (6 : ℕ)) *
            Real.exp (3000 * (((k_S : ℝ) + 1) *
              (Real.log ((k_S : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) := by
  obtain ⟨C_M, hCM_pos, hmain⟩ := unconditional_composite_radical_unbounded_third_term_abc
  refine ⟨C_M, hCM_pos, ?_⟩
  intro a b d w ha hb hd hw hcop hd_sqf hab R k_S W
  set z : ℕ := d * w ^ 2
  have hz : 1 ≤ z := by dsimp only [z]; exact Nat.mul_pos hd (pow_pos hw 2)
  have hxz : a.Coprime z := by rw [← hab]; exact (Nat.coprime_self_add_right).mpr hcop
  have hyz : b.Coprime z := by rw [← hab]; exact (Nat.coprime_add_self_right).mpr hcop.symm
  have h1 := hmain ha hb hz hcop hxz hyz (Or.inl hab) (le_refl 1)
  have hcmax : max a (max b z) = z := by omega
  rw [hcmax] at h1
  set M_z : ℕ := ∏ p ∈ largeValPrimes z 1, p
  have hMz_le_W : M_z ≤ W := by
    have hsub : largeValPrimes z 1 ⊆ w.primeFactors := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_pf, hv_gt1⟩
      have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
      refine Nat.mem_primeFactors.mpr ⟨hp_pr, ?_, by omega⟩
      have hv_add : z.factorization p = d.factorization p + 2 * w.factorization p := by
        dsimp only [z]
        rw [Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply,
            Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hd_le1 : d.factorization p ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hp2_dvd : p ^ 2 ∣ d :=
          dvd_trans (Nat.pow_dvd_pow p (by omega : 2 ≤ d.factorization p)) (Nat.ordProj_dvd d p)
        have hunit : IsUnit p := hd_sqf p (by rwa [sq] at hp2_dvd)
        have hp1 : p = 1 := Nat.isUnit_iff.mp hunit
        exact hp_pr.ne_one hp1
      have hw_pos : 1 ≤ w.factorization p := by omega
      exact (hp_pr.dvd_iff_one_le_factorization (by omega)).mpr hw_pos
    exact Nat.le_of_dvd (rad_pos w) (Finset.prod_dvd_prod_of_subset _ _ id hsub)
  have hE_mono : Real.log ((M_z : ℝ) + 2) * ((log3R ((M_z : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_z : ℝ) + 2)) ≤
      Real.log ((W : ℝ) + 2) * ((log3R ((W : ℝ) + 2)) ^ (3 : ℕ) / log2R ((W : ℝ) + 2)) := by
    set u : ℝ := Real.log ((M_z : ℝ) + 2)
    set v : ℝ := Real.log ((W : ℝ) + 2)
    have hu_le_v : u ≤ v := Real.log_le_log (by positivity) (by exact_mod_cast (by omega : M_z + 2 ≤ W + 2))
    have hu_pos : 0 < u := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) M_z])
    have hv_pos : 0 < v := lt_of_lt_of_le hu_pos hu_le_v
    have hL2_mono : log2R ((M_z : ℝ) + 2) ≤ log2R ((W : ℝ) + 2) := by
      dsimp only [log2R]; exact Real.log_le_log (by positivity) (max_le_max_left 3 hu_le_v)
    have hL3_mono : log3R ((M_z : ℝ) + 2) ≤ log3R ((W : ℝ) + 2) := by
      dsimp only [log3R]; exact Real.log_le_log (by positivity) (max_le_max_left 3 hL2_mono)
    have hfrac_le : u / log2R ((M_z : ℝ) + 2) ≤ v / log2R ((W : ℝ) + 2) := by
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      by_cases hv3 : v ≤ 3
      · have hu3 : u ≤ 3 := le_trans hu_le_v hv3
        have hdu : log2R ((M_z : ℝ) + 2) = Real.log 3 := by dsimp only [log2R]; rw [max_eq_left hu3]
        have hdv : log2R ((W : ℝ) + 2) = Real.log 3 := by dsimp only [log2R]; rw [max_eq_left hv3]
        rw [hdu, hdv]; exact div_le_div_of_nonneg_right hu_le_v hlog3_pos.le
      · push Not at hv3
        have hdv : log2R ((W : ℝ) + 2) = Real.log v := by dsimp only [log2R]; rw [max_eq_right hv3.le]
        have hlog_step : ∀ {p q : ℝ}, 3 ≤ p → p ≤ q → p / Real.log p ≤ q / Real.log q := by
          intro p q hp3 hpq
          have hp_pos : 0 < p := by linarith only [hp3]
          have hq_pos : 0 < q := by linarith only [hp3, hpq]
          have hlogp_ge1 : 1 ≤ Real.log p := by
            have := Real.log_le_log (Real.exp_pos 1) (le_trans (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) hp3)
            rwa [Real.log_exp] at this
          have hlogq_pos : 0 < Real.log q := lt_of_lt_of_le (by norm_num) (le_trans hlogp_ge1 (Real.log_le_log hp_pos hpq))
          rw [div_le_div_iff₀ (by linarith only [hlogp_ge1]) hlogq_pos]
          have hsub : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
          rw [Real.log_div hq_pos.ne' hp_pos.ne'] at hsub
          have h1' : p * (Real.log q - Real.log p) ≤ q - p := by
            have := mul_le_mul_of_nonneg_left hsub hp_pos.le
            have heq : p * (q / p - 1) = q - p := by field_simp [hp_pos.ne']
            linarith only [this, heq]
          nlinarith only [h1', hlogp_ge1, hpq]
        by_cases hu3 : u ≤ 3
        · have hdu : log2R ((M_z : ℝ) + 2) = Real.log 3 := by dsimp only [log2R]; rw [max_eq_left hu3]
          rw [hdu, hdv]
          exact le_trans (div_le_div_of_nonneg_right hu3 hlog3_pos.le) (hlog_step le_rfl hv3.le)
        · push Not at hu3
          have hdu : log2R ((M_z : ℝ) + 2) = Real.log u := by dsimp only [log2R]; rw [max_eq_right hu3.le]
          rw [hdu, hdv]; exact hlog_step hu3.le hu_le_v
    have hL3_nn : 0 ≤ log3R ((M_z : ℝ) + 2) := (lt_trans zero_lt_one (log3R_gt_one_m113 _)).le
    have hcube : (log3R ((M_z : ℝ) + 2)) ^ (3 : ℕ) ≤ (log3R ((W : ℝ) + 2)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ hL3_nn hL3_mono 3
    have hmul := mul_le_mul hfrac_le hcube (by positivity)
      (div_nonneg hv_pos.le (lt_trans zero_lt_one (log2R_gt_one_m113 _)).le)
    linarith only [hmul,
      show u / log2R ((M_z : ℝ) + 2) * (log3R ((M_z : ℝ) + 2)) ^ (3 : ℕ) =
        u * ((log3R ((M_z : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_z : ℝ) + 2)) by ring,
      show v / log2R ((W : ℝ) + 2) * (log3R ((W : ℝ) + 2)) ^ (3 : ℕ) =
        v * ((log3R ((W : ℝ) + 2)) ^ (3 : ℕ) / log2R ((W : ℝ) + 2)) by ring]
  have hk_le : (largeValPrimes (a * b) 1).card ≤ k_S := Finset.card_le_card (Finset.filter_subset _ _)
  have hMk_le : (((largeValPrimes (a * b) 1).card : ℝ) + 1) *
      (Real.log (((largeValPrimes (a * b) 1).card : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)) ≤
      ((k_S : ℝ) + 1) * (Real.log ((k_S : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)) := by
    have hkr : ((largeValPrimes (a * b) 1).card : ℝ) ≤ (k_S : ℝ) := by exact_mod_cast hk_le
    have hlog : Real.log (((largeValPrimes (a * b) 1).card : ℝ) + 2) ≤ Real.log ((k_S : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith only [hkr])
    have hR_nn : 0 ≤ Real.log (Real.log (R : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (R : ℝ) by exact_mod_cast (rad_pos _))])
    have hnn : 0 ≤ Real.log (((largeValPrimes (a * b) 1).card : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2) :=
      add_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (largeValPrimes (a * b) 1).card])) hR_nn
    exact mul_le_mul (by linarith only [hkr]) (by linarith only [hlog]) hnn (by positivity)
  have hT1_simp : ((1 : ℕ) : ℝ) ^ (2 : ℕ) * (Real.log (((1 : ℕ) : ℝ) + 2) + 2) ^ (6 : ℕ) =
      (Real.log (3 : ℝ) + 2) ^ (6 : ℕ) := by norm_num
  rw [hT1_simp] at h1
  have hexp1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hE_mono hCM_pos.le)
  have hexp2 := Real.exp_le_exp.mpr (show 3000 * ((((largeValPrimes (a * b) 1).card : ℝ) + 1) *
    (Real.log (((largeValPrimes (a * b) 1).card : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2))) ≤
    3000 * (((k_S : ℝ) + 1) * (Real.log ((k_S : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2))) by linarith only [hMk_le])
  have hlog3_nn : 0 ≤ (Real.log (3 : ℝ) + 2) ^ (6 : ℕ) := by
    have : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num); positivity
  have hstep1 := mul_le_mul_of_nonneg_right hexp1 hlog3_nn
  have hstep2 := mul_le_mul hstep1 hexp2 (Real.exp_pos _).le (by positivity)
  exact le_trans h1 hstep2

end CompositeRadicalUnboundedThirdTerm

end AbcResearch
