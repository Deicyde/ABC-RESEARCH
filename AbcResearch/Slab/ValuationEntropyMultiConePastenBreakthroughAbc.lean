import AbcResearch.Slab.MultiConeArbitrarySplitAndArchimedeanBridgeAbc

/-!
# 모듈 125: 잔여 부치 엔트로피 + 다중-광선 유리원뿔 + Pasten 부지수·아르키메데스 교량 융합 돌파 (`ValuationEntropyMultiConePastenBreakthroughAbc`)

모듈 120–124의 원시 기저 무-$n^n$ Baker 엔진, 다중-광선 $(D, N)$-유리원뿔 붕괴, 아르키메데스 교량 위에,
**네 가지 새로운 구조적 돌파**를 정형화한다 (`sorry`, `admit`, 커스텀 `axiom` 0개):

1. **잔여 소인수 개수 $k_{\mathrm{rem}}$ 직접 제어 다중-원뿔 Baker 엔진 (`c_exp_arch_gap_multiCone_by_card`, `c_exp_padic_per_prime_multiCone_by_card`)**:
   잔여 근기 $R_{\mathrm{rem}}$에 대한 **지수항이 완전히 0**!
   잔여 소인수가 $k_{\mathrm{rem}}$개뿐이면 소수들이 아무리 거대해도($p \to \infty$) **순수 다항로그 $(\log R_{\mathrm{rem}})^{k_{\mathrm{rem}}}$** 상계 달성!
2. **잔여 부치 엔트로피 $E_{\mathrm{val}}(S_{\mathrm{rem}}) = \sum_{p \in S_{\mathrm{rem}}} \log(v_p)$ 자동 최적화 부지수 Baker 엔진 (`c_exp_arch_gap_valEntropy_multiCone_subexp`, `c_exp_padic_per_prime_valEntropy_multiCone_subexp`)**:
   - $S_{\mathrm{small}}$의 모든 소수 기여 **0**!
   - 모든 $K$개 유리원뿔 광선의 소수 기여 **0**!
   - **원뿔 바깥의 모든 무제곱 소수($v_p = 1$, $\log 1 = 0$) 기여도 0**!
   - 임계치 $T = \lfloor \exp(\max(1, \sqrt{E_{\mathrm{val}} \cdot \log_2(R_{\mathrm{rem}} + 2)})) \rfloor$로 자동 분할하여
     `S_small_T := S_small ∪ S_{rem, ≤ T}`를 모듈 124의 `multiConeBasis`에 직접 주입함으로써
     $$\exp\!\left(C \sqrt{E_{\mathrm{val}}(S_{\mathrm{rem}}) \cdot \log_2(R_{\mathrm{rem}} + 2)}\right)$$
     달성 — **Pasten (2024, *Inventiones*) 및 모듈 67의 $\log A$ 폭발을 완전 제거하고, $E_{\mathrm{val}} = 0$일 때 순수 다항로그로 붕괴!**
3. **대칭 아르키메데스 교량 + 부치 엔트로피 + 무제곱 계수 붕괴 주정리**:
   - `unconditional_archimedean_bridge_valEntropy_multiCone_subexp_abc`:
     비대칭 가정($a \le c^{1-\eta}$) **0개**, 앵커 소수 **0개**, $R_{\mathrm{rem}}$ 상한 **0개**로 부지수 상계 달성!
   - `unconditional_polylog_squarefree_coeff_multi_power_fermat_catalan`:
     **임의의 거대 무제곱 계수 $u_{\mathrm{sq}}, v_{\mathrm{sq}}$** ($\omega \to \infty$!)가 곱해진 일반화 다중거듭제곱 Fermat–Catalan
     $A u_{\mathrm{sq}} \prod x_i^{p_i} + B v_{\mathrm{sq}} \prod y_j^{q_j} = C z^r$ ($2 \mid z$)에 대해
     $E_{\mathrm{val}} = 0$으로부터 **지수항이 0인 순수 다항로그 상계** 증명!
   - `unconditional_polylog_bounded_rem_card_archimedean_bridge_abc`:
     잔여 근기가 아니라 **잔여 소인수 개수 $|S_{\mathrm{rem}}| \le k_0$**만 유계여도 거대 잔여 소수들에 대해 순수 다항로그 달성!
4. **Pasten–Multi-Cone 비대칭 부지수 정리 (`unconditional_pasten_multiCone_valEntropy_asymmetric_subexp_abc`)**:
   Pasten (2024)과 모듈 67을 **모든 파라미터($R \to R_{\mathrm{rem}}$, $S_{\mathrm{small}}$ 제외, $K$-원뿔 제외, 무제곱 제외, $\log A$ 제거)에서 엄격 강화!**
-/

namespace AbcResearch

open Nat Finset BigOperators
open scoped Classical

/-! ## Section 1: 잔여 소인수 개수 $k_{\mathrm{rem}}$ 직접 제어 다중-광선 원시 기저 Baker 엔진 -/

section CardControlledMultiConeBaker

private lemma log_three_ge_one_m125 : (1 : ℝ) ≤ Real.log 3 := by
  have h : Real.exp 1 ≤ (3 : ℝ) := by linarith only [Real.exp_one_lt_d9]
  have h1 := Real.log_le_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at h1

private lemma log_two_ge_half_m125 : (1 : ℝ) / 2 ≤ Real.log 2 := by
  linarith only [Real.log_two_gt_d9]

private lemma log_two_le_one_m125 : Real.log 2 ≤ 1 := by
  linarith only [Real.log_two_lt_d9]

private lemma log_add_two_nonneg_m125 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.log (x + 2) :=
  Real.log_nonneg (by linarith only [hx])

private lemma log2R_gt_one_m125 (x : ℝ) : 1 < log2R x := by
  unfold log2R
  have h : Real.exp 1 < max 3 (Real.log x) :=
    lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) (le_max_left 3 _)
  have := Real.log_lt_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at this

private lemma int_add_dvd_pow_add_pow_of_odd_m125 (x y : ℤ) {D : ℕ} (hodd : Odd D) :
    (x + y) ∣ (x ^ D + y ^ D) := by
  have h1 := sub_dvd_pow_sub_pow x (-y) D
  rw [sub_neg_eq_add, hodd.neg_pow, sub_neg_eq_add] at h1
  exact h1

private lemma int_add_dvd_pow_sub_pow_of_even_m125 (x y : ℤ) {D : ℕ} (heven : Even D) :
    (x + y) ∣ (x ^ D - y ^ D) := by
  rcases heven with ⟨k, rfl⟩
  have hsq : x ^ (k + k) - y ^ (k + k) = (x ^ 2) ^ k - (y ^ 2) ^ k := by
    rw [← pow_mul, ← pow_mul, two_mul]
  rw [hsq]
  exact dvd_trans ⟨x - y, by ring⟩ (sub_dvd_pow_sub_pow (x ^ 2) (y ^ 2) k)

private lemma log_add_pow_split_m125 (a b : ℕ) :
    (Real.log (((a + b : ℕ) : ℝ) + 2)) ^ (4 * (a + b)) ≤
      (Real.log (2 * (a : ℝ) + 2)) ^ (8 * a) * (Real.log (2 * (b : ℝ) + 2)) ^ (8 * b) := by
  have hlog2a_ge1 : (1 : ℝ) ≤ (Real.log (2 * (a : ℝ) + 2)) ^ (8 * a) := by
    by_cases ha : a = 0
    · subst ha; simp
    · exact one_le_pow₀ (le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ 2 * a + 2))))
  have hlog2b_ge1 : (1 : ℝ) ≤ (Real.log (2 * (b : ℝ) + 2)) ^ (8 * b) := by
    by_cases hb : b = 0
    · subst hb; simp
    · exact one_le_pow₀ (le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ 2 * b + 2))))
  by_cases hab : a ≤ b
  · by_cases hb : b = 0
    · have ha : a = 0 := by omega
      subst ha hb; simp
    · have hbase_ge1 : 1 ≤ Real.log (2 * (b : ℝ) + 2) :=
        le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ 2 * b + 2)))
      have hlog_le : Real.log (((a + b : ℕ) : ℝ) + 2) ≤ Real.log (2 * (b : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by push_cast; linarith [show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast hab])
      have h1 : (Real.log (((a + b : ℕ) : ℝ) + 2)) ^ (4 * (a + b)) ≤ (Real.log (2 * (b : ℝ) + 2)) ^ (4 * (a + b)) :=
        pow_le_pow_left₀ (log_add_two_nonneg_m125 (Nat.cast_nonneg _)) hlog_le _
      have h2 : (Real.log (2 * (b : ℝ) + 2)) ^ (4 * (a + b)) ≤ (Real.log (2 * (b : ℝ) + 2)) ^ (8 * b) :=
        pow_le_pow_right₀ hbase_ge1 (by omega)
      exact le_trans (le_trans h1 h2) (le_mul_of_one_le_left (by positivity) hlog2a_ge1)
  · push Not at hab
    have hbase_ge1 : 1 ≤ Real.log (2 * (a : ℝ) + 2) :=
      le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ 2 * a + 2)))
    have hlog_le : Real.log (((a + b : ℕ) : ℝ) + 2) ≤ Real.log (2 * (a : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by push_cast; linarith [show (b : ℝ) ≤ (a : ℝ) by exact_mod_cast hab.le])
    have h1 : (Real.log (((a + b : ℕ) : ℝ) + 2)) ^ (4 * (a + b)) ≤ (Real.log (2 * (a : ℝ) + 2)) ^ (4 * (a + b)) :=
      pow_le_pow_left₀ (log_add_two_nonneg_m125 (Nat.cast_nonneg _)) hlog_le _
    have h2 : (Real.log (2 * (a : ℝ) + 2)) ^ (4 * (a + b)) ≤ (Real.log (2 * (a : ℝ) + 2)) ^ (8 * a) :=
      pow_le_pow_right₀ hbase_ge1 (by omega)
    exact le_trans (le_trans h1 h2) (le_mul_of_one_le_right (by positivity) hlog2b_ge1)

/-- 잔여 소인수 개수 `k_rem` 및 단일 로그 상한 `L_rem`에 대한 순수 다항로그 가중치:
    `C_rem(k, L) = (2^15)^(30*k + 10) * (log(2*k + 2))^(8*k) * (L + 2)^k`.
    (`k = 0`이면 절대 상수 `(2^15)^10`, `R_rem`에 대한 지수항 0!) -/
noncomputable def cardRemWeight (k_rem : ℕ) (L_rem : ℝ) : ℝ :=
  ((2 : ℝ) ^ (15 : ℕ)) ^ (30 * k_rem + 10) *
    (Real.log (2 * (k_rem : ℝ) + 2)) ^ (8 * k_rem) *
    (L_rem + 2) ^ k_rem

lemma cardRemWeight_ge_two {k_rem : ℕ} {L_rem : ℝ} (hL : 0 ≤ L_rem) :
    2 ≤ cardRemWeight k_rem L_rem := by
  unfold cardRemWeight
  have h15 : (2 : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) := by norm_num
  have h1 : (2 : ℝ) ≤ ((2 : ℝ) ^ (15 : ℕ)) ^ (30 * k_rem + 10) :=
    le_trans h15 (le_self_pow₀ (by linarith only [h15]) (by omega))
  have h2 : 1 ≤ (Real.log (2 * (k_rem : ℝ) + 2)) ^ (8 * k_rem) := by
    by_cases hk : k_rem = 0
    · subst hk; simp
    · exact one_le_pow₀ (le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ 2 * k_rem + 2))))
  have h3 : 1 ≤ (L_rem + 2) ^ k_rem := one_le_pow₀ (by linarith only [hL])
  have h23 : 1 ≤ (Real.log (2 * (k_rem : ℝ) + 2)) ^ (8 * k_rem) * (L_rem + 2) ^ k_rem :=
    one_le_mul_of_one_le_of_one_le h2 h3
  rw [mul_assoc]; exact le_trans h1 (le_mul_of_one_le_right (by linarith only [h1]) h23)

lemma log_cardRemWeight_ge_k {k_rem : ℕ} {L_rem : ℝ} (hL : 0 ≤ L_rem) :
    2 * (k_rem : ℝ) ≤ Real.log (cardRemWeight k_rem L_rem + 2) := by
  have h1 : ((2 : ℝ) ^ (15 : ℕ)) ^ (30 * k_rem + 10) ≤ cardRemWeight k_rem L_rem + 2 := by
    unfold cardRemWeight
    have h2 : 1 ≤ (Real.log (2 * (k_rem : ℝ) + 2)) ^ (8 * k_rem) := by
      by_cases hk : k_rem = 0
      · subst hk; simp
      · exact one_le_pow₀ (le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ 2 * k_rem + 2))))
    have h3 : 1 ≤ (L_rem + 2) ^ k_rem := one_le_pow₀ (by linarith only [hL])
    have h23 : 1 ≤ (Real.log (2 * (k_rem : ℝ) + 2)) ^ (8 * k_rem) * (L_rem + 2) ^ k_rem :=
      one_le_mul_of_one_le_of_one_le h2 h3
    have h15_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ (15 : ℕ)) ^ (30 * k_rem + 10) := pow_nonneg (pow_nonneg (by norm_num) 15) _
    have hm := le_mul_of_one_le_right h15_nn h23
    rw [← mul_assoc] at hm; linarith only [hm]
  have h15_pos : (0 : ℝ) < ((2 : ℝ) ^ (15 : ℕ)) ^ (30 * k_rem + 10) := pow_pos (pow_pos (by norm_num) 15) _
  have hlog := Real.log_le_log h15_pos h1
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hlog2 := log_two_ge_half_m125
  nlinarith only [hlog, hlog2, Nat.cast_nonneg (α := ℝ) k_rem]

private lemma log_arch_arg_le_m125 {Ω B W C L D H : ℝ}
    (hΩ_nn : 0 ≤ Ω) (hB_nn : 0 ≤ B) (hW : 2 ≤ W) (hC : 2 ≤ C) (hL : 1 ≤ L) (hD : 1 ≤ D) (hH : 2 ≤ H)
    (hΩ_le : Ω ≤ W * C * L ^ (2 : ℕ)) (hB_le : B ≤ 2 * D * H) :
    Real.log (Ω * B + 2) ≤
      Real.log (W + 2) + Real.log (C + 2) + 2 * Real.log (L + 2) + Real.log (D + 2) + Real.log (H + 2) + 4 := by
  have h1 : Ω * B ≤ (W * C * L ^ (2 : ℕ)) * (2 * D * H) :=
    mul_le_mul hΩ_le hB_le hB_nn (mul_nonneg (mul_nonneg (by linarith only [hW]) (by linarith only [hC])) (sq_nonneg L))
  have hL2 : L ^ (2 : ℕ) ≤ (L + 2) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hL]) (by linarith only [hL]) 2
  have hWCL : W * C * L ^ (2 : ℕ) ≤ (W + 2) * (C + 2) * (L + 2) ^ (2 : ℕ) :=
    mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith only [hC]) (by linarith only [hW])) hL2 (sq_nonneg L)
      (mul_nonneg (by linarith only [hW]) (by linarith only [hC]))
  have hDH : 2 * D * H ≤ 2 * ((D + 2) * (H + 2)) := by nlinarith only [hD, hH]
  have hprod : Ω * B ≤ 2 * (W + 2) * (C + 2) * (L + 2) ^ (2 : ℕ) * (D + 2) * (H + 2) := by
    have ha := mul_le_mul hWCL hDH (by nlinarith only [hD, hH])
      (mul_nonneg (mul_nonneg (by linarith only [hW]) (by linarith only [hC])) (sq_nonneg (L + 2)))
    have hre : ((W + 2) * (C + 2) * (L + 2) ^ (2 : ℕ)) * (2 * ((D + 2) * (H + 2))) =
        2 * (W + 2) * (C + 2) * (L + 2) ^ (2 : ℕ) * (D + 2) * (H + 2) := by ring
    linarith only [h1, ha, hre]
  have hge2 : 2 ≤ 2 * (W + 2) * (C + 2) * (L + 2) ^ (2 : ℕ) * (D + 2) * (H + 2) := by
    have hrest : 1 ≤ (W + 2) * (C + 2) * (L + 2) ^ (2 : ℕ) * (D + 2) * (H + 2) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith only [hW]) (by linarith only [hC]))
        (one_le_pow₀ (by linarith only [hL]))) (by linarith only [hD])) (by linarith only [hH])
    nlinarith only [hrest]
  have harg : Ω * B + 2 ≤ 4 * (W + 2) * (C + 2) * (L + 2) ^ (2 : ℕ) * (D + 2) * (H + 2) := by
    linarith only [hprod, hge2]
  have hW2 : 0 < W + 2 := by linarith only [hW]
  have hC2 : 0 < C + 2 := by linarith only [hC]
  have hL2p : 0 < L + 2 := by linarith only [hL]
  have hD2 : 0 < D + 2 := by linarith only [hD]
  have hH2 : 0 < H + 2 := by linarith only [hH]
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hlog := Real.log_le_log (by nlinarith only [hΩ_nn, hB_nn]) harg
  rw [Real.log_mul (mul_pos (mul_pos (mul_pos (mul_pos h4 hW2) hC2) (pow_pos hL2p 2)) hD2).ne' hH2.ne',
      Real.log_mul (mul_pos (mul_pos (mul_pos h4 hW2) hC2) (pow_pos hL2p 2)).ne' hD2.ne',
      Real.log_mul (mul_pos (mul_pos h4 hW2) hC2).ne' (pow_pos hL2p 2).ne',
      Real.log_mul (mul_pos h4 hW2).ne' hC2.ne',
      Real.log_mul h4.ne' hW2.ne', Real.log_pow] at hlog
  push_cast at hlog
  have hlog4 : Real.log (4 : ℝ) ≤ 4 := by
    have h4e : (4 : ℝ) ≤ Real.exp 4 := by linarith only [Real.add_one_le_exp (4 : ℝ)]
    have h := Real.log_le_log h4 h4e; rwa [Real.log_exp] at h
  linarith only [hlog, hlog4]

private lemma log_padic_arg_le_m125 {p Ω B W C L D H : ℝ}
    (hp : 0 ≤ p) (hΩ_nn : 0 ≤ Ω) (hB_nn : 0 ≤ B) (hW : 2 ≤ W) (hC : 2 ≤ C) (hL : 1 ≤ L) (hD : 1 ≤ D) (hH : 2 ≤ H)
    (hΩ_le : Ω ≤ W * C * L ^ (2 : ℕ)) (hB_le : B ≤ 2 * D * H) :
    Real.log (p * Ω * B + 2) ≤
      Real.log (p + 2) + Real.log (W + 2) + Real.log (C + 2) + 2 * Real.log (L + 2) + Real.log (D + 2) + Real.log (H + 2) + 4 := by
  have h1 : p * Ω * B ≤ (p + 2) * (W * C * L ^ (2 : ℕ)) * (2 * D * H) :=
    mul_le_mul (mul_le_mul (by linarith) hΩ_le hΩ_nn (by linarith only [hp])) hB_le hB_nn
      (mul_nonneg (by linarith only [hp]) (mul_nonneg (mul_nonneg (by linarith only [hW]) (by linarith only [hC])) (sq_nonneg L)))
  have hL2 : L ^ (2 : ℕ) ≤ (L + 2) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hL]) (by linarith only [hL]) 2
  have hWCL : (p + 2) * (W * C * L ^ (2 : ℕ)) ≤ (p + 2) * (W + 2) * (C + 2) * (L + 2) ^ (2 : ℕ) := by
    have hWC : W * C ≤ (W + 2) * (C + 2) :=
      mul_le_mul (by linarith only [hW] : W ≤ W + 2) (by linarith only [hC] : C ≤ C + 2) (by linarith only [hC]) (by linarith only [hW])
    have ha : W * C * L ^ (2 : ℕ) ≤ (W + 2) * (C + 2) * (L + 2) ^ (2 : ℕ) :=
      mul_le_mul hWC hL2 (sq_nonneg L) (mul_nonneg (by linarith only [hW]) (by linarith only [hC]))
    have hb := mul_le_mul_of_nonneg_left ha (by linarith only [hp] : 0 ≤ p + 2)
    have hre : (p + 2) * ((W + 2) * (C + 2) * (L + 2) ^ (2 : ℕ)) = (p + 2) * (W + 2) * (C + 2) * (L + 2) ^ (2 : ℕ) := by ring
    linarith only [hb, hre]
  have hDH : 2 * D * H ≤ 2 * ((D + 2) * (H + 2)) := by nlinarith only [hD, hH]
  have hprod : p * Ω * B ≤ 2 * (p + 2) * (W + 2) * (C + 2) * (L + 2) ^ (2 : ℕ) * (D + 2) * (H + 2) := by
    have ha := mul_le_mul hWCL hDH (by nlinarith only [hD, hH])
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hp]) (by linarith only [hW])) (by linarith only [hC])) (sq_nonneg (L + 2)))
    have hre : ((p + 2) * (W + 2) * (C + 2) * (L + 2) ^ (2 : ℕ)) * (2 * ((D + 2) * (H + 2))) =
        2 * (p + 2) * (W + 2) * (C + 2) * (L + 2) ^ (2 : ℕ) * (D + 2) * (H + 2) := by ring
    linarith only [h1, ha, hre]
  have hge2 : 2 ≤ 2 * (p + 2) * (W + 2) * (C + 2) * (L + 2) ^ (2 : ℕ) * (D + 2) * (H + 2) := by
    have hrest : 1 ≤ (p + 2) * (W + 2) * (C + 2) * (L + 2) ^ (2 : ℕ) * (D + 2) * (H + 2) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith only [hp]) (by linarith only [hW])) (by linarith only [hC]))
        (one_le_pow₀ (by linarith only [hL]))) (by linarith only [hD])) (by linarith only [hH])
    nlinarith only [hrest]
  have harg : p * Ω * B + 2 ≤ 4 * (p + 2) * (W + 2) * (C + 2) * (L + 2) ^ (2 : ℕ) * (D + 2) * (H + 2) := by
    linarith only [hprod, hge2]
  have hp2 : 0 < p + 2 := by linarith only [hp]
  have hW2 : 0 < W + 2 := by linarith only [hW]
  have hC2 : 0 < C + 2 := by linarith only [hC]
  have hL2p : 0 < L + 2 := by linarith only [hL]
  have hD2 : 0 < D + 2 := by linarith only [hD]
  have hH2 : 0 < H + 2 := by linarith only [hH]
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hlog := Real.log_le_log (by have := mul_nonneg (mul_nonneg hp hΩ_nn) hB_nn; linarith only [this]) harg
  rw [Real.log_mul (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h4 hp2) hW2) hC2) (pow_pos hL2p 2)) hD2).ne' hH2.ne',
      Real.log_mul (mul_pos (mul_pos (mul_pos (mul_pos h4 hp2) hW2) hC2) (pow_pos hL2p 2)).ne' hD2.ne',
      Real.log_mul (mul_pos (mul_pos (mul_pos h4 hp2) hW2) hC2).ne' (pow_pos hL2p 2).ne',
      Real.log_mul (mul_pos (mul_pos h4 hp2) hW2).ne' hC2.ne',
      Real.log_mul (mul_pos h4 hp2).ne' hW2.ne',
      Real.log_mul h4.ne' hp2.ne', Real.log_pow] at hlog
  push_cast at hlog
  have hlog4 : Real.log (4 : ℝ) ≤ 4 := by
    have h4e : (4 : ℝ) ≤ Real.exp 4 := by linarith only [Real.add_one_le_exp (4 : ℝ)]
    have h := Real.log_le_log h4 h4e; rwa [Real.log_exp] at h
  linarith only [hlog, hlog4]

set_option maxHeartbeats 800000 in
/-- **정리 125.1 (`c_exp_baker_prefactor_multiCone_by_card`)**:
잔여 소인수 개수 `k_rem`과 단일 소수 로그 상한 `L_rem`에 의한 다중-광선 Baker 전치인자 상계!
(잔여 근기 `R_rem`에 대한 지수항 **완전 0** — 순수 다항로그 `(L_rem + 2)^k_rem`!) -/
theorem c_exp_baker_prefactor_multiCone_by_card {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ}
    {x y k_rem M_sm R : ℕ} {L_rem : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y)
    (hL_nn : 0 ≤ L_rem)
    (hcard_le : (multiConeRemPrimes S_small D N e (x * y)).card ≤ k_rem)
    (hlog_le : ∀ p ∈ multiConeRemPrimes S_small D N e (x * y), Real.log (p : ℝ) ≤ L_rem)
    (hsm_le : coneSmallPart S_small (x * y) ≤ M_sm)
    (hrad_le : rad (x * y) ≤ R) :
    let n : ℕ := (multiConeBasis S_small D N e x y).card
    (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        (∏ q ∈ multiConeBasis S_small D N e x y, Real.log (q : ℝ)) ≤
      multiConeWeight K N R * cardRemWeight k_rem L_rem *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) := by
  intro n
  set S_rem := multiConeRemPrimes S_small D N e (x * y)
  have hprops := multiConeBasis_properties (S_small := S_small) (D := D) (N := N) (e := e) hx hy hcop
  set m_ext : ℕ := 2 * K + 2
  have hn_le : n ≤ k_rem + m_ext := by
    have h1 := hprops.2.2.2
    dsimp only [n, S_rem, m_ext] at h1 hcard_le ⊢; omega
  have h12_split : (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤
      (((2 : ℝ) ^ (15 : ℕ)) ^ (30 * k_rem + 10) * (Real.log (2 * (k_rem : ℝ) + 2)) ^ (8 * k_rem)) *
      (((2 : ℝ) ^ (15 : ℕ)) ^ (30 * m_ext) * (Real.log (2 * (m_ext : ℝ) + 2)) ^ (8 * m_ext)) := by
    have hpow2 : (2 : ℝ) ^ (450 * n + 130) ≤ ((2 : ℝ) ^ (15 : ℕ)) ^ (30 * k_rem + 10) * ((2 : ℝ) ^ (15 : ℕ)) ^ (30 * m_ext) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hlogn : (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤
        (Real.log (2 * (k_rem : ℝ) + 2)) ^ (8 * k_rem) * (Real.log (2 * (m_ext : ℝ) + 2)) ^ (8 * m_ext) := by
      have hge1 : 1 ≤ Real.log (((k_rem + m_ext : ℕ) : ℝ) + 2) :=
        le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ k_rem + m_ext + 2)))
      have h1 : (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ (Real.log (((k_rem + m_ext : ℕ) : ℝ) + 2)) ^ (4 * (k_rem + m_ext)) := by
        have ha : (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ (Real.log (((k_rem + m_ext : ℕ) : ℝ) + 2)) ^ (4 * n) :=
          pow_le_pow_left₀ (log_add_two_nonneg_m125 (Nat.cast_nonneg n))
            (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n + 2 ≤ k_rem + m_ext + 2))) _
        exact le_trans ha (pow_le_pow_right₀ hge1 (by omega))
      exact le_trans h1 (log_add_pow_split_m125 k_rem m_ext)
    have hm := mul_le_mul hpow2 hlogn (pow_nonneg (log_add_two_nonneg_m125 (Nat.cast_nonneg n)) _)
      (mul_nonneg (pow_nonneg (pow_nonneg (by norm_num) 15) _) (pow_nonneg (pow_nonneg (by norm_num) 15) _))
    have hre : ∀ (a b c d : ℝ), a * b * (c * d) = (a * c) * (b * d) := fun _ _ _ _ => by ring
    rwa [hre] at hm
  -- Bound `∏ q ∈ multiConeBasis, log q ≤ (L_rem + 2)^k_rem * L_sm^2 * L_cn^(2*K + 1)`!
  have hMsm_pos : 1 ≤ M_sm := le_trans (coneSmallPart_pos S_small (x * y)) hsm_le
  have hlogM_ge1 : 1 ≤ Real.log ((M_sm : ℝ) + 2) :=
    le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  set L_cn : ℝ := (N : ℝ) * Real.log ((R : ℝ) + 2) + 2
  have hLcn_ge2 : 2 ≤ L_cn := by
    have hnn : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m125 (Nat.cast_nonneg R))
    dsimp only [L_cn]; linarith only [hnn]
  have hprod_le : ∏ q ∈ multiConeBasis S_small D N e x y, Real.log (q : ℝ) ≤
      (L_rem + 2) ^ k_rem * (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) * L_cn ^ (2 * K + 1) := by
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
    have hSrem_prod : ∏ q ∈ S_rem, Real.log (q : ℝ) ≤ (L_rem + 2) ^ k_rem := by
      have h1 : ∏ q ∈ S_rem, Real.log (q : ℝ) ≤ ∏ _q ∈ S_rem, (L_rem + 2) :=
        Finset.prod_le_prod₀ (fun q hq => Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_le))
          (fun q hq => by linarith only [hlog_le q hq])
      rw [Finset.prod_const] at h1
      exact le_trans h1 (pow_le_pow_right₀ (by linarith only [hL_nn]) hcard_le)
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
        have h1 := log_primBase_le (multiConeRayBase_pos S_small D N e x i)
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
        have h1 := log_primBase_le (multiConeRayBase_pos S_small D N e y i)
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
        have hp_pf : primBase (coneSmallPart S_small x) ∈ (coneSmallPart S_small x).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp1).1,
            primBase_dvd _, by have := coneSmallPart_pos S_small x; omega⟩
        exact (Finset.mem_filter.mp hp1).2.1 (Finset.mem_filter.mp (coneSmallPart_primeFactors_sub hp_pf)).2
      · simp at hp2
    have hd_rem_sy : Disjoint S_rem S_y := Finset.disjoint_left.mpr fun p hp1 hp2 => by
      dsimp only [S_y] at hp2; split_ifs at hp2 with hy2
      · rw [Finset.mem_singleton.mp hp2] at hp1
        have hp_pf : primBase (coneSmallPart S_small y) ∈ (coneSmallPart S_small y).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp1).1,
            primBase_dvd _, by have := coneSmallPart_pos S_small y; omega⟩
        exact (Finset.mem_filter.mp hp1).2.1 (Finset.mem_filter.mp (coneSmallPart_primeFactors_sub hp_pf)).2
      · simp at hp2
    have hd_rem_rx : Disjoint S_rem R_x := Finset.disjoint_left.mpr fun p hp1 hp2 => by
      rcases Finset.mem_image.mp hp2 with ⟨i, hi, heq⟩
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp1).1
      have hp_ray : p ∈ multiConeRay S_small D N e x i :=
        multiConeRayBase_primeFactors_sub (Nat.mem_primeFactors.mpr ⟨hpr, heq ▸ primBase_dvd _, by have := multiConeRayBase_pos S_small D N e x i; omega⟩)
      have hnx : ¬ p ∣ y := fun h => hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp_ray).1) h)
      have hval : (x * y).factorization p = x.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnx, add_zero]
      apply (Finset.mem_filter.mp hp1).2.2
      refine ⟨i, ?_⟩
      have hrc := multiConeRay_inRatCone hp_ray; unfold inRatCone at hrc ⊢; rwa [hval]
    have hd_rem_ry : Disjoint S_rem R_y := Finset.disjoint_left.mpr fun p hp1 hp2 => by
      rcases Finset.mem_image.mp hp2 with ⟨i, hi, heq⟩
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp1).1
      have hp_ray : p ∈ multiConeRay S_small D N e y i :=
        multiConeRayBase_primeFactors_sub (Nat.mem_primeFactors.mpr ⟨hpr, heq ▸ primBase_dvd _, by have := multiConeRayBase_pos S_small D N e y i; omega⟩)
      have hnx : ¬ p ∣ x := fun h => hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp_ray).1))
      have hval : (x * y).factorization p = y.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnx, zero_add]
      apply (Finset.mem_filter.mp hp1).2.2
      refine ⟨i, ?_⟩
      have hrc := multiConeRay_inRatCone hp_ray; unfold inRatCone at hrc ⊢; rwa [hval]
    have hd_sx_sy : Disjoint S_x S_y := hdisj_of_cop S_x S_y (hge2_of_sub hA_sub.2.1) fun a ha b hb => by
      dsimp only [S_x] at ha; split_ifs at ha with hx2 <;> [skip; simp at ha]
      dsimp only [S_y] at hb; split_ifs at hb with hy2 <;> [skip; simp at hb]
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
    have hm1 := mul_le_mul hSrem_prod hSx_le hp2 (pow_nonneg (by linarith only [hL_nn]) _)
    have hm2 := mul_le_mul hm1 hSy_le hp3 (mul_nonneg (pow_nonneg (by linarith only [hL_nn]) _) (by linarith only [hlogM_ge1]))
    have hm3 := mul_le_mul hm2 hRx_le hp4 (mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hL_nn]) _) (by linarith only [hlogM_ge1])) (by linarith only [hlogM_ge1]))
    have hm4 := mul_le_mul hm3 hRy_le hp5 (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hL_nn]) _) (by linarith only [hlogM_ge1])) (by linarith only [hlogM_ge1])) (pow_nonneg (by linarith only [hLcn_ge2]) K))
    have hLcn_pow : L_cn ^ K * L_cn ^ K ≤ L_cn ^ (2 * K + 1) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hLcn_ge2]) (by omega)
    have hm5 := mul_le_mul_of_nonneg_left hLcn_pow
      (mul_nonneg (pow_nonneg (by linarith only [hL_nn] : 0 ≤ L_rem + 2) k_rem) (sq_nonneg (Real.log ((M_sm : ℝ) + 2))))
    have hre : ∀ (a b c d : ℝ), a * b * b * c * d = a * b ^ (2 : ℕ) * (c * d) := fun _ _ _ _ => by ring
    rw [hre] at hm4
    exact le_trans hm4 hm5
  -- Combine `h12_split` and `hprod_le`!
  have hK_eq : ((2 : ℝ) ^ (15 : ℕ)) ^ (30 * m_ext) * (Real.log (2 * (m_ext : ℝ) + 2)) ^ (8 * m_ext) * L_cn ^ (2 * K + 1) =
      multiConeWeight K N R := by
    unfold multiConeWeight; dsimp only [m_ext, L_cn]
    have h1 : 30 * (2 * K + 2) = 60 * K + 60 := by ring
    have h2 : 8 * (2 * K + 2) = 16 * K + 16 := by ring
    have h3 : 2 * (((2 * K + 2 : ℕ) : ℝ)) + 2 = 4 * (K : ℝ) + 6 := by push_cast; ring
    rw [h1, h2, h3]
  have hC_eq : ((2 : ℝ) ^ (15 : ℕ)) ^ (30 * k_rem + 10) * (Real.log (2 * (k_rem : ℝ) + 2)) ^ (8 * k_rem) * (L_rem + 2) ^ k_rem =
      cardRemWeight k_rem L_rem := rfl
  have hm_nn : 0 ≤ (((2 : ℝ) ^ (15 : ℕ)) ^ (30 * k_rem + 10) * (Real.log (2 * (k_rem : ℝ) + 2)) ^ (8 * k_rem)) *
      (((2 : ℝ) ^ (15 : ℕ)) ^ (30 * m_ext) * (Real.log (2 * (m_ext : ℝ) + 2)) ^ (8 * m_ext)) :=
    mul_nonneg (mul_nonneg (pow_nonneg (pow_nonneg (by norm_num) 15) _) (pow_nonneg (log_add_two_nonneg_m125 (by positivity)) _))
      (mul_nonneg (pow_nonneg (pow_nonneg (by norm_num) 15) _) (pow_nonneg (log_add_two_nonneg_m125 (by positivity)) _))
  have hm := mul_le_mul h12_split hprod_le
    (Finset.prod_nonneg fun q hq => Real.log_nonneg (by have := (hprops.1 q hq).1; exact_mod_cast (by omega : 1 ≤ q))) hm_nn
  have hre : ∀ (a b c d e : ℝ), (a * b) * (c * d * e) = (b * e) * (a * c) * d := fun _ _ _ _ _ => by ring
  rw [hre, hK_eq, hC_eq] at hm
  exact hm

attribute [local irreducible] multiConeWeight cardRemWeight

set_option maxHeartbeats 1200000 in
/-- **정리 125.2 (`c_exp_arch_gap_multiCone_by_card`)**:
잔여 소인수 개수 `k_rem` 직접 제어 다중-광선 아르키메데스 간극 상계!
(잔여 근기 `R_rem`에 대한 지수항 **완전 0**, `3 ≤ log R_rem` 조건도 불필요!) -/
theorem c_exp_arch_gap_multiCone_by_card {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ}
    {u v c k_rem M_sm R : ℕ} {L_rem : ℝ}
    (hD : 1 ≤ D) (hu : 1 ≤ u) (hv : 1 ≤ v) (hcop : u.Coprime v) (hrel : u + v = c)
    (hL_nn : 0 ≤ L_rem)
    (hcard_le : (multiConeRemPrimes S_small D N e (u * c)).card ≤ k_rem)
    (hlog_le : ∀ p ∈ multiConeRemPrimes S_small D N e (u * c), Real.log (p : ℝ) ≤ L_rem)
    (hsm_le : coneSmallPart S_small (u * c) ≤ M_sm)
    (hrad_le : rad (u * c) ≤ R) :
    Real.log (c : ℝ) - Real.log (v : ℝ) ≤
      10000 * multiConeWeight K N R * cardRemWeight k_rem L_rem *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) *
        (Real.log ((D : ℝ) + 2) + Real.log (Real.log ((M_sm : ℝ) + 2) + 2) +
          Real.log (multiConeWeight K N R + 2) + Real.log (cardRemWeight k_rem L_rem + 2) +
          Real.log (max 2 (Real.log (c : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
  have hc2 : 2 ≤ c := by omega
  have hcop_uc : u.Coprime c := by rw [← hrel]; exact Nat.coprime_self_add_right.mpr hcop
  set L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
  set W_mc : ℝ := multiConeWeight K N R
  set C_rm : ℝ := cardRemWeight k_rem L_rem
  set H_max : ℝ := max 2 (Real.log (c : ℝ))
  set U_w : ℝ := Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (W_mc + 2) + Real.log (C_rm + 2) + Real.log (H_max + 2) + 2
  have hMsm_pos : 1 ≤ M_sm := le_trans (coneSmallPart_pos S_small (u * c)) hsm_le
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hWmc_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N R
  have hCrm_ge2 : 2 ≤ C_rm := cardRemWeight_ge_two hL_nn
  have hLD_ge1 : 1 ≤ Real.log ((D : ℝ) + 2) :=
    le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ D + 2)))
  have hUw_ge3 : 3 ≤ U_w := by
    have h1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have h2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have h3 : 0 ≤ Real.log (C_rm + 2) := Real.log_nonneg (by linarith only [hCrm_ge2])
    have h4 : 0 ≤ Real.log (H_max + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
    dsimp only [U_w]; linarith only [hLD_ge1, h1, h2, h3, h4]
  by_cases hvu : u ≤ v
  · have hc_le2v : c ≤ 2 * v := by omega
    have hdiff_le : Real.log (c : ℝ) - Real.log (v : ℝ) ≤ 1 := by
      have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hc_le2v : (c : ℝ) ≤ ((2 * v : ℕ) : ℝ))
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)] at h1
      linarith only [h1, log_two_le_one_m125]
    have hrhs_ge1 : 1 ≤ 10000 * W_mc * C_rm * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith only [hWmc_ge2])) (by linarith only [hCrm_ge2]))
        (one_le_pow₀ hLsm_ge1)) (one_le_pow₀ (by linarith only [hUw_ge3]))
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
  let ec : Fin n → ℕ := fun i => multiConeExp S_small D N e c (qf i)
  let eu : Fin n → ℕ := fun i => multiConeExp S_small D N e u (qf i)
  let b : Fin n → ℤ := fun i => (ec i : ℤ) - (eu i : ℤ)
  have hprod_ec : ∏ i : Fin n, (qf i) ^ (ec i) = c ^ D := by
    have h1 : ∏ i : Fin n, (qf i : ℤ) ^ (ec i) = ((c ^ D : ℕ) : ℤ) := by
      rw [← multiConeBasis_prod_eq_right (S_small := S_small) (D := D) (N := N) (e := e) hu (by omega : 1 ≤ c) hcop_uc]
      exact (Fintype.prod_equiv eB _ (fun x : B_set => (x.1 : ℤ) ^ (multiConeExp S_small D N e c x.1)) (fun _ => rfl)).trans
        (Finset.prod_coe_sort B_set (fun q => (q : ℤ) ^ (multiConeExp S_small D N e c q)))
    exact_mod_cast h1
  have hprod_eu : ∏ i : Fin n, (qf i) ^ (eu i) = u ^ D := by
    have h1 : ∏ i : Fin n, (qf i : ℤ) ^ (eu i) = ((u ^ D : ℕ) : ℤ) := by
      rw [← multiConeBasis_prod_eq_left (S_small := S_small) (D := D) (N := N) (e := e) hu (by omega : 1 ≤ c) hcop_uc]
      exact (Fintype.prod_equiv eB _ (fun x : B_set => (x.1 : ℤ) ^ (multiConeExp S_small D N e u x.1)) (fun _ => rfl)).trans
        (Finset.prod_coe_sort B_set (fun q => (q : ℤ) ^ (multiConeExp S_small D N e u q)))
    exact_mod_cast h1
  have hΛ_eq : ∑ i : Fin n, (b i : ℝ) * Real.log (qf i : ℝ) = (D : ℝ) * (Real.log (c : ℝ) - Real.log (u : ℝ)) := by
    have hlc : ∑ i : Fin n, (ec i : ℝ) * Real.log (qf i : ℝ) = (D : ℝ) * Real.log (c : ℝ) := by
      have h1 : Real.log ((∏ i : Fin n, (qf i) ^ (ec i) : ℕ) : ℝ) = Real.log ((c ^ D : ℕ) : ℝ) := by rw [hprod_ec]
      rw [Nat.cast_prod, Real.log_prod (fun i _ => by have := (hqf_prim i).1; exact_mod_cast (pow_pos (by omega : 0 < qf i) _).ne'),
          Nat.cast_pow, Real.log_pow] at h1
      simpa only [Nat.cast_pow, Real.log_pow] using h1
    have hlu : ∑ i : Fin n, (eu i : ℝ) * Real.log (qf i : ℝ) = (D : ℝ) * Real.log (u : ℝ) := by
      have h1 : Real.log ((∏ i : Fin n, (qf i) ^ (eu i) : ℕ) : ℝ) = Real.log ((u ^ D : ℕ) : ℝ) := by rw [hprod_eu]
      rw [Nat.cast_prod, Real.log_prod (fun i _ => by have := (hqf_prim i).1; exact_mod_cast (pow_pos (by omega : 0 < qf i) _).ne'),
          Nat.cast_pow, Real.log_pow] at h1
      simpa only [Nat.cast_pow, Real.log_pow] using h1
    calc ∑ i : Fin n, (b i : ℝ) * Real.log (qf i : ℝ)
        = ∑ i : Fin n, ((ec i : ℝ) * Real.log (qf i : ℝ) - (eu i : ℝ) * Real.log (qf i : ℝ)) :=
          Finset.sum_congr rfl fun i _ => by dsimp only [b]; push_cast; ring
      _ = (∑ i : Fin n, (ec i : ℝ) * Real.log (qf i : ℝ)) - (∑ i : Fin n, (eu i : ℝ) * Real.log (qf i : ℝ)) :=
          Finset.sum_sub_distrib _ _
      _ = (D : ℝ) * (Real.log (c : ℝ) - Real.log (u : ℝ)) := by rw [hlc, hlu]; ring
  have hΛ_ne : ∑ i : Fin n, (b i : ℝ) * Real.log (qf i : ℝ) ≠ 0 := by
    rw [hΛ_eq]
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hlt : Real.log (u : ℝ) < Real.log (c : ℝ) := Real.log_lt_log (by positivity) (by exact_mod_cast (by omega : u < c))
    exact mul_ne_zero hD_pos.ne' (sub_pos.mpr hlt).ne'
  have hlog_cu : Real.log (c : ℝ) - Real.log (u : ℝ) ≤ (v : ℝ) / (u : ℝ) := by
    have h1 : Real.log ((c : ℝ) / (u : ℝ)) ≤ (c : ℝ) / (u : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h1
    have h2 : (c : ℝ) / (u : ℝ) - 1 = (v : ℝ) / (u : ℝ) := by
      have hc_eq : (c : ℝ) = (u : ℝ) + (v : ℝ) := by exact_mod_cast hrel.symm
      rw [hc_eq]; field_simp [(by positivity : (u : ℝ) ≠ 0)]; ring
    linarith only [h1, h2]
  have hlog_vu : Real.log (c : ℝ) - Real.log (v : ℝ) ≤ -Real.log (|(D : ℝ) * (Real.log (c : ℝ) - Real.log (u : ℝ))|) + Real.log (D : ℝ) + 1 := by
    have hcu_pos : 0 < Real.log (c : ℝ) - Real.log (u : ℝ) :=
      sub_pos.mpr (Real.log_lt_log (by positivity) (by exact_mod_cast (by omega : u < c)))
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have habs_eq : |(D : ℝ) * (Real.log (c : ℝ) - Real.log (u : ℝ))| = (D : ℝ) * (Real.log (c : ℝ) - Real.log (u : ℝ)) :=
      abs_of_pos (mul_pos hD_pos hcu_pos)
    rw [habs_eq, Real.log_mul hD_pos.ne' hcu_pos.ne']
    have hlog_step := Real.log_le_log hcu_pos hlog_cu
    rw [Real.log_div (by positivity) (by positivity)] at hlog_step
    have hcu2 : Real.log (c : ℝ) - Real.log (u : ℝ) ≤ 1 := by
      have h1 : (c : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast (by omega : c ≤ 2 * u)
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) (by positivity)] at h2; linarith only [h2, log_two_le_one_m125]
    linarith only [hlog_step, hcu2]
  have hb_ne : b ≠ 0 := by
    intro h0
    have heq : ec = eu := funext fun i => by have h := congrFun h0 i; change (ec i : ℤ) - (eu i : ℤ) = 0 at h; omega
    have hpow_eq : c ^ D = u ^ D := by rw [← hprod_ec, heq, hprod_eu]
    have hlt : u ^ D < c ^ D := Nat.pow_lt_pow_left (by omega : u < c) (by omega)
    omega
  have harch := c_exp_archimedean_n_log_baker_primitive hn1 hqf_prim hqf_cop hb_ne
  dsimp only at harch
  rw [hΛ_eq] at harch
  set Ω : ℝ := ∏ i : Fin n, Real.log (qf i : ℝ)
  set B_exp : ℕ := max 1 (Finset.univ.sup fun i : Fin n => (b i).natAbs)
  have hΩ_eq : Ω = ∏ q ∈ B_set, Real.log (q : ℝ) := by
    dsimp only [Ω, qf]
    exact (Fintype.prod_equiv eB _ (fun q : B_set => Real.log (q.1 : ℝ)) (fun _ => rfl)).trans
      (Finset.prod_coe_sort B_set (fun q => Real.log (q : ℝ)))
  have hpref : (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤ W_mc * C_rm * L_sm ^ (2 : ℕ) := by
    rw [hΩ_eq]
    exact c_exp_baker_prefactor_multiCone_by_card hu (by omega : 1 ≤ c) hcop_uc hL_nn hcard_le hlog_le hsm_le hrad_le
  have hB_le : (B_exp : ℝ) ≤ 2 * (D : ℝ) * H_max := by
    have h1 : ∀ i : Fin n, ((b i).natAbs : ℝ) ≤ 2 * (D : ℝ) * H_max := fun i => by
      have hq2 : 2 ≤ qf i := (hqf_prim i).1
      have hlogq : (1 : ℝ) / 2 ≤ Real.log (qf i : ℝ) :=
        le_trans log_two_ge_half_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast hq2))
      have h2_ec : (qf i) ^ (ec i) ≤ c ^ D :=
        Nat.le_of_dvd (pow_pos (by omega : 0 < c) D) (hprod_ec ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      have h2_eu : (qf i) ^ (eu i) ≤ u ^ D :=
        Nat.le_of_dvd (pow_pos (by omega : 0 < u) D) (hprod_eu ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      have hec_bd : (ec i : ℝ) ≤ 2 * (D : ℝ) * H_max := by
        have h := Real.log_le_log
          (by exact_mod_cast pow_pos (by omega : 0 < qf i) (ec i) : (0 : ℝ) < (((qf i) ^ (ec i) : ℕ) : ℝ))
          (by exact_mod_cast h2_ec : (((qf i) ^ (ec i) : ℕ) : ℝ) ≤ ((c ^ D : ℕ) : ℝ))
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow] at h
        have hlogc_le : Real.log (c : ℝ) ≤ H_max := le_max_right 2 _
        nlinarith only [h, hlogq, hlogc_le, Nat.cast_nonneg (α := ℝ) D, Nat.cast_nonneg (α := ℝ) (ec i)]
      have heu_bd : (eu i : ℝ) ≤ 2 * (D : ℝ) * H_max := by
        have h := Real.log_le_log
          (by exact_mod_cast pow_pos (by omega : 0 < qf i) (eu i) : (0 : ℝ) < (((qf i) ^ (eu i) : ℕ) : ℝ))
          (by exact_mod_cast h2_eu : (((qf i) ^ (eu i) : ℕ) : ℝ) ≤ ((u ^ D : ℕ) : ℝ))
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow] at h
        have hlogu_le : Real.log (u : ℝ) ≤ H_max :=
          le_trans (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : u ≤ c))) (le_max_right 2 _)
        nlinarith only [h, hlogq, hlogu_le, Nat.cast_nonneg (α := ℝ) D, Nat.cast_nonneg (α := ℝ) (eu i)]
      have habs : ((b i).natAbs : ℝ) ≤ max (ec i : ℝ) (eu i : ℝ) := by
        dsimp only [b]; rcases le_total (eu i) (ec i) with h | h
        · have : ((ec i : ℤ) - (eu i : ℤ)).natAbs = ec i - eu i := by omega
          rw [this]; exact le_trans (by exact_mod_cast Nat.sub_le (ec i) (eu i)) (le_max_left _ _)
        · have : ((ec i : ℤ) - (eu i : ℤ)).natAbs = eu i - ec i := by omega
          rw [this]; exact le_trans (by exact_mod_cast Nat.sub_le (eu i) (ec i)) (le_max_right _ _)
      exact le_trans habs (max_le hec_bd heu_bd)
    have hsup : ((Finset.univ.sup fun i : Fin n => (b i).natAbs : ℕ) : ℝ) ≤ 2 * (D : ℝ) * H_max := by
      rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin n)) with he | hne
      · simp [he]; positivity
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup _ hne (fun i : Fin n => (b i).natAbs)
        rw [hi₀]; exact h1 i₀
    dsimp only [B_exp]; rw [Nat.cast_max, Nat.cast_one]
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hH2 : 2 ≤ H_max := le_max_left 2 _
    exact max_le (by nlinarith only [hD1, hH2]) hsup
  have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ => Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
  have hΩ_le : Ω ≤ W_mc * C_rm * L_sm ^ (2 : ℕ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n + 2)))))
    exact le_trans (le_mul_of_one_le_left hΩ_nn h1) hpref
  have hn_le_log : (n : ℝ) ≤ Real.log (C_rm + 2) + Real.log (W_mc + 2) + 2 := by
    have hn_r : (n : ℝ) ≤ (k_rem : ℝ) + 2 * (K : ℝ) + 2 := by
      have h1 := hprops.2.2.2
      exact_mod_cast (show n ≤ k_rem + 2 * K + 2 by dsimp only [n]; omega)
    have h2K : 2 * (K : ℝ) ≤ Real.log (W_mc + 2) := by
      have h := log_multiConeWeight_ge_K_terms K N R
      have hnn : 0 ≤ 2 * (K : ℝ) * Real.log (((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) + 2) := by
        have : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m125 (Nat.cast_nonneg R))
        exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [this]))
      dsimp only [W_mc]; linarith only [h, hnn]
    have h2k : 2 * (k_rem : ℝ) ≤ Real.log (C_rm + 2) := log_cardRemWeight_ge_k hL_nn
    linarith only [hn_r, h2K, h2k, Nat.cast_nonneg (α := ℝ) k_rem]
  have hW_le : Real.log (Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 ≤ 20 * U_w := by
    have hlog_arg := log_arch_arg_le_m125 hΩ_nn (Nat.cast_nonneg B_exp) hWmc_ge2 hCrm_ge2 hLsm_ge1
      (by exact_mod_cast hD) (le_max_left 2 _) hΩ_le hB_le
    have h1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have h2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have h3 : 0 ≤ Real.log (C_rm + 2) := Real.log_nonneg (by linarith only [hCrm_ge2])
    have h4 : 0 ≤ Real.log (H_max + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
    dsimp only [U_w]
    linarith only [hlog_arg, hn_le_log, hLD_ge1, h1, h2, h3, h4]
  have hW_nn : 0 ≤ Real.log (Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 := by
    have : 0 ≤ Real.log (Ω * (B_exp : ℝ) + 2) := log_add_two_nonneg_m125 (mul_nonneg hΩ_nn (Nat.cast_nonneg B_exp))
    linarith only [this, Nat.cast_nonneg (α := ℝ) n]
  have hW3 : (Real.log (Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) ≤ 8000 * U_w ^ (3 : ℕ) := by
    have h := pow_le_pow_left₀ hW_nn hW_le 3
    rw [mul_pow] at h; norm_num at h; exact h
  have hcomb1 : -Real.log (|(D : ℝ) * (Real.log (c : ℝ) - Real.log (u : ℝ))|) ≤
      8000 * W_mc * C_rm * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) := by
    have harch_log := Real.log_le_log (Real.exp_pos _) harch
    rw [Real.log_exp] at harch_log
    have hprod := mul_le_mul hpref hW3 (pow_nonneg hW_nn 3)
      (mul_nonneg (mul_nonneg (by linarith only [hWmc_ge2]) (by linarith only [hCrm_ge2])) (sq_nonneg L_sm))
    have hre : ∀ (a b c d : ℝ), a * b * c * (8000 * d) = 8000 * a * b * c * d := fun _ _ _ _ => by ring
    rw [hre] at hprod; linarith only [harch_log, hprod]
  have hlogD_le : Real.log (D : ℝ) + 1 ≤ 2000 * W_mc * C_rm * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) := by
    have h1 : Real.log (D : ℝ) + 1 ≤ U_w := by
      have hD_le : Real.log (D : ℝ) ≤ Real.log ((D : ℝ) + 2) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < D)) (by linarith)
      have a1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
      have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
      have a3 : 0 ≤ Real.log (C_rm + 2) := Real.log_nonneg (by linarith only [hCrm_ge2])
      have a4 : 0 ≤ Real.log (H_max + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
      dsimp only [U_w]; linarith only [hD_le, a1, a2, a3, a4]
    have hU_le : U_w ≤ U_w ^ (3 : ℕ) := le_self_pow₀ (by linarith only [hUw_ge3]) (by omega)
    have hge1 : 1 ≤ 2000 * W_mc * C_rm * L_sm ^ (2 : ℕ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by norm_num) (by linarith only [hWmc_ge2])) (by linarith only [hCrm_ge2])) (one_le_pow₀ hLsm_ge1)
    exact le_trans (le_trans h1 hU_le) (le_mul_of_one_le_left (pow_nonneg (by linarith only [hUw_ge3]) 3) hge1)
  have hre : ∀ (a b c d : ℝ), 8000 * a * b * c * d + 2000 * a * b * c * d = 10000 * a * b * c * d := fun _ _ _ _ => by ring
  linarith only [hlog_vu, hcomb1, hlogD_le, hre W_mc C_rm (L_sm ^ (2 : ℕ)) (U_w ^ (3 : ℕ))]

set_option maxHeartbeats 1200000 in
/-- **정리 125.3 (`c_exp_padic_per_prime_multiCone_by_card`)**:
잔여 소인수 개수 `k_rem` 직접 제어 다중-광선 $p$-진 부치 상계!
(모든 $D \ge 1$ 성립, 잔여 근기 `R_rem`에 대한 지수항 **완전 0**!) -/
theorem c_exp_padic_per_prime_multiCone_by_card {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ}
    {x y z k_rem M_sm R M_val p : ℕ} {L_rem : ℝ}
    (hD : 1 ≤ D) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hrel : x + y = z ∨ x + z = y)
    (hL_nn : 0 ≤ L_rem)
    (hcard_le : (multiConeRemPrimes S_small D N e (x * y)).card ≤ k_rem)
    (hlog_le : ∀ q ∈ multiConeRemPrimes S_small D N e (x * y), Real.log (q : ℝ) ≤ L_rem)
    (hsm_le : coneSmallPart S_small (x * y) ≤ M_sm)
    (hrad_le : rad (x * y) ≤ R)
    (hxM : x ≤ M_val) (hyM : y ≤ M_val)
    (hp : p.Prime) (hpz : p ∣ z) :
    (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
      10000 * (p : ℝ) * multiConeWeight K N R * cardRemWeight k_rem L_rem *
        (Real.log ((M_sm : ℝ) + 2)) ^ (2 : ℕ) *
        (Real.log ((p : ℝ) + 2) + Real.log ((D : ℝ) + 2) + Real.log (Real.log ((M_sm : ℝ) + 2) + 2) +
          Real.log (multiConeWeight K N R + 2) + Real.log (cardRemWeight k_rem L_rem + 2) +
          Real.log (max 2 (Real.log (M_val : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
  set L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
  set W_mc : ℝ := multiConeWeight K N R
  set C_rm : ℝ := cardRemWeight k_rem L_rem
  set H_max : ℝ := max 2 (Real.log (M_val : ℝ))
  set U_w : ℝ := Real.log ((p : ℝ) + 2) + Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) +
    Real.log (W_mc + 2) + Real.log (C_rm + 2) + Real.log (H_max + 2) + 2
  have hMsm_pos : 1 ≤ M_sm := le_trans (coneSmallPart_pos S_small (x * y)) hsm_le
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hWmc_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N R
  have hCrm_ge2 : 2 ≤ C_rm := cardRemWeight_ge_two hL_nn
  have hLD_ge1 : 1 ≤ Real.log ((D : ℝ) + 2) :=
    le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ D + 2)))
  have hUw_ge3 : 3 ≤ U_w := by
    have h0 : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m125 (Nat.cast_nonneg p)
    have h1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have h2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have h3 : 0 ≤ Real.log (C_rm + 2) := Real.log_nonneg (by linarith only [hCrm_ge2])
    have h4 : 0 ≤ Real.log (H_max + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (M_val : ℝ))])
    dsimp only [U_w]; linarith only [h0, hLD_ge1, h1, h2, h3, h4]
  set V : ℕ := z.factorization p
  have hp_dvd_z : ((p : ℤ) ^ V) ∣ (z : ℤ) := by exact_mod_cast Nat.ordProj_dvd z p
  by_cases hxy1 : x = 1 ∧ y = 1
  · have hz_le2 : z ≤ 2 := by rcases hrel with h | h <;> omega
    have hV_le1 : V ≤ 1 := by
      have hpow : 2 ^ V ≤ z := le_trans (Nat.pow_le_pow_left hp.two_le V) (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd z p))
      by_contra h2; push Not at h2
      have : 4 ≤ 2 ^ V := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    have hlogp_le_p : Real.log (p : ℝ) ≤ (p : ℝ) := by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (p : ℝ) by exact_mod_cast hp.pos)]
    have hlhs : (V : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ) := by
      have h1 : (V : ℝ) ≤ 1 := by exact_mod_cast hV_le1
      nlinarith only [h1, hlogp_le_p, Real.log_nonneg (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp.one_le)]
    have hrhs_ge : (p : ℝ) ≤ 10000 * (p : ℝ) * W_mc * C_rm * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) := by
      have hge1 : 1 ≤ 10000 * W_mc * C_rm * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith only [hWmc_ge2])) (by linarith only [hCrm_ge2]))
          (one_le_pow₀ hLsm_ge1)) (one_le_pow₀ (by linarith only [hUw_ge3]))
      have hm := le_mul_of_one_le_right (Nat.cast_nonneg p) hge1
      have hre : (p : ℝ) * (10000 * W_mc * C_rm * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ)) =
          10000 * (p : ℝ) * W_mc * C_rm * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) := by ring
      linarith only [hm, hre]
    linarith only [hlhs, hrhs_ge]
  have hxy_ge2 : 2 ≤ x * y := by
    by_contra h; push Not at h
    exact hxy1 ⟨by nlinarith only [hx, hy, h], by nlinarith only [hx, hy, h]⟩
  have hne_xy : x ≠ y := fun heq => by
    subst heq
    have hx1 : x = 1 := by
      have h1 : x = Nat.gcd x x := (Nat.gcd_self x).symm
      rw [hcop_xy.gcd_eq_one] at h1; exact h1
    exact hxy1 ⟨hx1, hx1⟩
  set B_set := multiConeBasis S_small D N e x y
  have hprops := multiConeBasis_properties (S_small := S_small) (D := D) (N := N) (e := e) hx hy hcop_xy
  have hB_ne : B_set.Nonempty := by
    by_contra he
    have hempty : B_set = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    have hpx := multiConeBasis_prod_eq_left (S_small := S_small) (D := D) (N := N) (e := e) hx hy hcop_xy
    have hpy := multiConeBasis_prod_eq_right (S_small := S_small) (D := D) (N := N) (e := e) hx hy hcop_xy
    change ∏ q ∈ B_set, _ = _ at hpx hpy
    rw [hempty, Finset.prod_empty] at hpx hpy
    have hx1 : x ^ D = 1 := by exact_mod_cast hpx.symm
    have hy1 : y ^ D = 1 := by exact_mod_cast hpy.symm
    have h1 : x ^ D * y ^ D = 1 := by rw [hx1, hy1, mul_one]
    rw [← mul_pow] at h1
    have h2 : 2 ≤ (x * y) ^ D := le_trans hxy_ge2 (Nat.le_self_pow (by omega) (x * y))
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
  have hqf_notp : ∀ i : Fin n, ¬ p ∣ qf i := fun i hpi => by
    have hp_xy : p ∣ x * y := hprops.2.2.1 (qf i) (hqf_mem i) p hp hpi
    exact hp.not_dvd_one ((hcop_xz.mul_left hcop_yz) ▸ Nat.dvd_gcd hp_xy hpz)
  let ex : Fin n → ℕ := fun i => multiConeExp S_small D N e x (qf i)
  let ey : Fin n → ℕ := fun i => multiConeExp S_small D N e y (qf i)
  have hprod_ex : ∏ i : Fin n, (qf i) ^ (ex i) = x ^ D := by
    have h1 : ∏ i : Fin n, (qf i : ℤ) ^ (ex i) = ((x ^ D : ℕ) : ℤ) := by
      rw [← multiConeBasis_prod_eq_left (S_small := S_small) (D := D) (N := N) (e := e) hx hy hcop_xy]
      exact (Fintype.prod_equiv eB _ (fun q : B_set => (q.1 : ℤ) ^ (multiConeExp S_small D N e x q.1)) (fun _ => rfl)).trans
        (Finset.prod_coe_sort B_set (fun q => (q : ℤ) ^ (multiConeExp S_small D N e x q)))
    exact_mod_cast h1
  have hprod_ey : ∏ i : Fin n, (qf i) ^ (ey i) = y ^ D := by
    have h1 : ∏ i : Fin n, (qf i : ℤ) ^ (ey i) = ((y ^ D : ℕ) : ℤ) := by
      rw [← multiConeBasis_prod_eq_right (S_small := S_small) (D := D) (N := N) (e := e) hx hy hcop_xy]
      exact (Fintype.prod_equiv eB _ (fun q : B_set => (q.1 : ℤ) ^ (multiConeExp S_small D N e y q.1)) (fun _ => rfl)).trans
        (Finset.prod_coe_sort B_set (fun q => (q : ℤ) ^ (multiConeExp S_small D N e y q)))
    exact_mod_cast h1
  have hex_prod : ∏ i : Fin n, (qf i : ℤ) ^ (ex i) = ((x ^ D : ℕ) : ℤ) := by
    have h : ((∏ i : Fin n, (qf i) ^ (ex i) : ℕ) : ℤ) = ((x ^ D : ℕ) : ℤ) := by rw [hprod_ex]
    simpa only [Nat.cast_prod, Nat.cast_pow] using h
  have hey_prod : ∏ i : Fin n, (qf i : ℤ) ^ (ey i) = ((y ^ D : ℕ) : ℤ) := by
    have h : ((∏ i : Fin n, (qf i) ^ (ey i) : ℕ) : ℤ) = ((y ^ D : ℕ) : ℤ) := by rw [hprod_ey]
    simpa only [Nat.cast_prod, Nat.cast_pow] using h
  have hex_ne_ey : ∏ i : Fin n, (qf i : ℤ) ^ (ex i) ≠ ∏ i : Fin n, (qf i : ℤ) ^ (ey i) := by
    rw [hex_prod, hey_prod]
    intro heq
    have hnat : x ^ D = y ^ D := Int.ofNat.inj heq
    exact hne_xy ((Nat.pow_left_inj (by omega : D ≠ 0)).mp hnat)
  set Ω : ℝ := ∏ i : Fin n, Real.log (qf i : ℝ)
  set B_exp : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((ex i : ℤ) - (ey i : ℤ)).natAbs)
  have hΩ_eq : Ω = ∏ q ∈ B_set, Real.log (q : ℝ) := by
    dsimp only [Ω, qf]
    exact (Fintype.prod_equiv eB _ (fun q : B_set => Real.log (q.1 : ℝ)) (fun _ => rfl)).trans
      (Finset.prod_coe_sort B_set (fun q => Real.log (q : ℝ)))
  have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ => Real.log_nonneg (by have := (hqf_prim i).1; exact_mod_cast (by omega : 1 ≤ qf i))
  have hpref : (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤ W_mc * C_rm * L_sm ^ (2 : ℕ) := by
    rw [hΩ_eq]
    exact c_exp_baker_prefactor_multiCone_by_card hx hy hcop_xy hL_nn hcard_le hlog_le hsm_le hrad_le
  have hpref_pad : (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤ W_mc * C_rm * L_sm ^ (2 : ℕ) := by
    have hpow : (2 : ℝ) ^ (255 * n + 105) ≤ (2 : ℝ) ^ (450 * n + 130) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hnn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω := mul_nonneg (pow_nonneg (log_add_two_nonneg_m125 (Nat.cast_nonneg n)) _) hΩ_nn
    have hm := mul_le_mul_of_nonneg_right hpow hnn
    rw [← mul_assoc, ← mul_assoc] at hm
    exact le_trans hm hpref
  have hB_le : (B_exp : ℝ) ≤ 2 * (D : ℝ) * H_max := by
    have h1 : ∀ i : Fin n, (((ex i : ℤ) - (ey i : ℤ)).natAbs : ℝ) ≤ 2 * (D : ℝ) * H_max := fun i => by
      have hq2 : 2 ≤ qf i := (hqf_prim i).1
      have hlogq : (1 : ℝ) / 2 ≤ Real.log (qf i : ℝ) :=
        le_trans log_two_ge_half_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast hq2))
      have h2_ex : (qf i) ^ (ex i) ≤ x ^ D :=
        Nat.le_of_dvd (pow_pos (by omega : 0 < x) D) (hprod_ex ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      have h2_ey : (qf i) ^ (ey i) ≤ y ^ D :=
        Nat.le_of_dvd (pow_pos (by omega : 0 < y) D) (hprod_ey ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      have hx_bd : (ex i : ℝ) ≤ 2 * (D : ℝ) * H_max := by
        have h := Real.log_le_log
          (by exact_mod_cast pow_pos (by omega : 0 < qf i) (ex i) : (0 : ℝ) < (((qf i) ^ (ex i) : ℕ) : ℝ))
          (by exact_mod_cast h2_ex : (((qf i) ^ (ex i) : ℕ) : ℝ) ≤ ((x ^ D : ℕ) : ℝ))
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow] at h
        have hlogx : Real.log (x : ℝ) ≤ H_max :=
          le_trans (Real.log_le_log (by positivity) (by exact_mod_cast hxM)) (le_max_right 2 _)
        nlinarith only [h, hlogq, hlogx, Nat.cast_nonneg (α := ℝ) D, Nat.cast_nonneg (α := ℝ) (ex i)]
      have hy_bd : (ey i : ℝ) ≤ 2 * (D : ℝ) * H_max := by
        have h := Real.log_le_log
          (by exact_mod_cast pow_pos (by omega : 0 < qf i) (ey i) : (0 : ℝ) < (((qf i) ^ (ey i) : ℕ) : ℝ))
          (by exact_mod_cast h2_ey : (((qf i) ^ (ey i) : ℕ) : ℝ) ≤ ((y ^ D : ℕ) : ℝ))
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow] at h
        have hlogy : Real.log (y : ℝ) ≤ H_max :=
          le_trans (Real.log_le_log (by positivity) (by exact_mod_cast hyM)) (le_max_right 2 _)
        nlinarith only [h, hlogq, hlogy, Nat.cast_nonneg (α := ℝ) D, Nat.cast_nonneg (α := ℝ) (ey i)]
      have habs : (((ex i : ℤ) - (ey i : ℤ)).natAbs : ℝ) ≤ max (ex i : ℝ) (ey i : ℝ) := by
        rcases le_total (ey i) (ex i) with h | h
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
  have hΩ_le : Ω ≤ W_mc * C_rm * L_sm ^ (2 : ℕ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n + 2)))))
    exact le_trans (le_mul_of_one_le_left hΩ_nn h1) hpref
  have hn_le_log : (n : ℝ) ≤ Real.log (C_rm + 2) + Real.log (W_mc + 2) + 2 := by
    have hn_r : (n : ℝ) ≤ (k_rem : ℝ) + 2 * (K : ℝ) + 2 := by
      have h1 := hprops.2.2.2
      exact_mod_cast (show n ≤ k_rem + 2 * K + 2 by dsimp only [n]; omega)
    have h2K : 2 * (K : ℝ) ≤ Real.log (W_mc + 2) := by
      have h := log_multiConeWeight_ge_K_terms K N R
      have hnn : 0 ≤ 2 * (K : ℝ) * Real.log (((N : ℝ) * Real.log ((R : ℝ) + 2) + 2) + 2) := by
        have : 0 ≤ (N : ℝ) * Real.log ((R : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m125 (Nat.cast_nonneg R))
        exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [this]))
      dsimp only [W_mc]; linarith only [h, hnn]
    have h2k : 2 * (k_rem : ℝ) ≤ Real.log (C_rm + 2) := log_cardRemWeight_ge_k hL_nn
    linarith only [hn_r, h2K, h2k, Nat.cast_nonneg (α := ℝ) k_rem]
  have hW_le : Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 ≤ 20 * U_w := by
    have hlog_arg := log_padic_arg_le_m125 (Nat.cast_nonneg p) hΩ_nn (Nat.cast_nonneg B_exp) hWmc_ge2 hCrm_ge2 hLsm_ge1
      (by exact_mod_cast hD) (le_max_left 2 _) hΩ_le hB_le
    have h0 : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m125 (Nat.cast_nonneg p)
    have h1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
    have h2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have h3 : 0 ≤ Real.log (C_rm + 2) := Real.log_nonneg (by linarith only [hCrm_ge2])
    have h4 : 0 ≤ Real.log (H_max + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (M_val : ℝ))])
    dsimp only [U_w]
    linarith only [hlog_arg, hn_le_log, h0, hLD_ge1, h1, h2, h3, h4]
  have hW_nn : 0 ≤ Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2 := by
    have : 0 ≤ Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) := log_add_two_nonneg_m125 (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hΩ_nn) (Nat.cast_nonneg B_exp))
    linarith only [this, Nat.cast_nonneg (α := ℝ) n]
  have hW3 : (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) ≤ 8000 * U_w ^ (3 : ℕ) := by
    have h := pow_le_pow_left₀ hW_nn hW_le 3
    rw [mul_pow] at h; norm_num at h; exact h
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
      have hnn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
          (Real.log ((p : ℝ) * Ω * (B_exp : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (log_add_two_nonneg_m125 (Nat.cast_nonneg n)) _) (Nat.cast_nonneg p)) hΩ_nn) (pow_nonneg hW_nn 3)
      have hmul := mul_le_mul_of_nonneg_right h95 hnn
      have hre : ∀ (a b c d e : ℝ), a * (b * c * d * e) = a * b * c * d * e := fun _ _ _ _ _ => by ring
      rw [hre, hre] at hmul; exact le_trans hpad hmul
    rcases hrel with hsum | hdiff
    · rcases Nat.even_or_odd D with heven | hodd
      · have hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (qf i : ℤ) ^ (ex i) - ∏ i : Fin n, (qf i : ℤ) ^ (ey i)) := by
          rw [hex_prod, hey_prod, Nat.cast_pow, Nat.cast_pow]
          have h1 : (z : ℤ) = (x : ℤ) + (y : ℤ) := by omega
          exact dvd_trans hp_dvd_z (h1 ▸ int_add_dvd_pow_sub_pow_of_even_m125 (x : ℤ) (y : ℤ) heven)
        exact hdiff_upgrade ex ey hex_ne_ey rfl hdvd
      · have hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (qf i : ℤ) ^ (ex i) + ∏ i : Fin n, (qf i : ℤ) ^ (ey i)) := by
          rw [hex_prod, hey_prod, Nat.cast_pow, Nat.cast_pow]
          have h1 : (z : ℤ) = (x : ℤ) + (y : ℤ) := by omega
          exact dvd_trans hp_dvd_z (h1 ▸ int_add_dvd_pow_add_pow_of_odd_m125 (x : ℤ) (y : ℤ) hodd)
        exact c_exp_padic_n_log_baker_primitive_sum hn1 hp hqf_prim hqf_cop hqf_notp hdvd
    · have hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (qf i : ℤ) ^ (ey i) - ∏ i : Fin n, (qf i : ℤ) ^ (ex i)) := by
        rw [hey_prod, hex_prod, Nat.cast_pow, Nat.cast_pow]
        have h1 : (z : ℤ) = (y : ℤ) - (x : ℤ) := by omega
        exact dvd_trans hp_dvd_z (h1 ▸ sub_dvd_pow_sub_pow (y : ℤ) (x : ℤ) D)
      have hB_sym : (max 1 (Finset.univ.sup fun i : Fin n => ((ey i : ℤ) - (ex i : ℤ)).natAbs)) = B_exp := by
        congr 1; refine Finset.sup_congr rfl fun i _ => ?_
        rw [show (ey i : ℤ) - (ex i : ℤ) = -((ex i : ℤ) - (ey i : ℤ)) by ring, Int.natAbs_neg]
      exact hdiff_upgrade ey ex hex_ne_ey.symm hB_sym hdvd
  have h1 := mul_le_mul_of_nonneg_left hpref_pad (Nat.cast_nonneg (α := ℝ) p)
  have h2 := mul_le_mul h1 hW3 (pow_nonneg hW_nn 3)
    (mul_nonneg (Nat.cast_nonneg p) (mul_nonneg (mul_nonneg (by linarith only [hWmc_ge2]) (by linarith only [hCrm_ge2])) (sq_nonneg L_sm)))
  have hre1 : ∀ (a b p' o w : ℝ), a * b * p' * o * w = p' * (a * b * o) * w := fun _ _ _ _ _ => by ring
  have hre2 : ∀ (p' w c l u : ℝ), p' * (w * c * l) * (8000 * u) = 8000 * p' * w * c * l * u := fun _ _ _ _ _ => by ring
  rw [hre1] at hV_step; rw [hre2] at h2
  have h8_10 : 8000 * (p : ℝ) * W_mc * C_rm * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) ≤
      10000 * (p : ℝ) * W_mc * C_rm * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) := by
    have hnn : 0 ≤ (p : ℝ) * W_mc * C_rm * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) (by linarith only [hWmc_ge2]))
        (by linarith only [hCrm_ge2])) (sq_nonneg L_sm)) (pow_nonneg (by linarith only [hUw_ge3]) 3)
    nlinarith only [hnn, show 8000 * (p : ℝ) * W_mc * C_rm * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) = 8000 * ((p : ℝ) * W_mc * C_rm * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ)) by ring,
      show 10000 * (p : ℝ) * W_mc * C_rm * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ) = 10000 * ((p : ℝ) * W_mc * C_rm * L_sm ^ (2 : ℕ) * U_w ^ (3 : ℕ)) by ring]
  exact le_trans hV_step (le_trans h2 h8_10)

end CardControlledMultiConeBaker


/-! ## Section 2: 잔여 부치 엔트로피 $E_{\mathrm{val}}(S_{\mathrm{rem}})$ 자동 최적화 부지수 Baker 엔진 -/

section ValuationEntropyMultiConeBaker

attribute [local irreducible] multiConeWeight cardRemWeight

/-- 잔여 소인수 집합 `multiConeRemPrimes S_small D N e m` 위의 **부치 엔트로피**:
    `E_val(S_rem, m) = ∑_{p ∈ S_rem} log(v_p(m))`.
    - `S_small` 소수 기여 0,
    - `K`개 유리원뿔 광선 소수 기여 0,
    - 원뿔 바깥 **무제곱 소수 (`v_p(m) = 1`, `log 1 = 0`) 기여도 0!** -/
noncomputable def multiConeValEntropy (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) (m : ℕ) : ℝ :=
  ∑ p ∈ multiConeRemPrimes S_small D N e m, Real.log ((m.factorization p : ℕ) : ℝ)

lemma multiConeValEntropy_nonneg (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) (m : ℕ) :
    0 ≤ multiConeValEntropy S_small D N e m := by
  unfold multiConeValEntropy
  refine Finset.sum_nonneg fun p hp => ?_
  have hpf := (Finset.mem_filter.mp hp).1
  have hv : 1 ≤ m.factorization p := by
    have hne : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hpf)
    omega
  exact Real.log_nonneg (by exact_mod_cast hv)

lemma multiConeValEntropy_eq_zero_of_squarefree_rem {S_small : Finset ℕ} {D N K : ℕ}
    {e : Fin K → ℕ} {m : ℕ}
    (hsq : ∀ p ∈ multiConeRemPrimes S_small D N e m, m.factorization p ≤ 1) :
    multiConeValEntropy S_small D N e m = 0 := by
  unfold multiConeValEntropy
  refine Finset.sum_eq_zero fun p hp => ?_
  have hpf := (Finset.mem_filter.mp hp).1
  have hv_ge : 1 ≤ m.factorization p := by
    have hne : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hpf)
    omega
  have hv_eq : m.factorization p = 1 := by have := hsq p hp; omega
  rw [hv_eq, Nat.cast_one, Real.log_one]

/-- 임계치 `T` 이하 부치를 가진 잔여 소인수를 `S_small`에 주입하면, 새 잔여 집합은 정확히 `v_p > T`! -/
private lemma multiConeRemPrimes_union_le_eq_gt (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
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

/-- 주입된 `S_small ∪ S_le`의 소형 부분곱은 `coneSmallPart S_small m * (multiConeRemRad)^T` 이하! -/
private lemma coneSmallPart_union_le_le_mul_pow (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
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

/-- 고부치 잔여 소인수 개수 상계 1 (부치 엔트로피): `|S_gt| * log(T + 1) ≤ E_val`. -/
private lemma card_gt_mul_log_le_valEntropy (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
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

/-- 고부치 잔여 소인수 개수 상계 2 (잔여 근기): `|S_gt| ≤ 2 * log(R_rem + 2)`. -/
private lemma card_gt_le_two_log_remRad {S_small : Finset ℕ} {D N K : ℕ}
    {e : Fin K → ℕ} {m T R_rem : ℕ}
    (hrem_le : multiConeRemRad S_small D N e m ≤ R_rem) :
    let S_gt := (multiConeRemPrimes S_small D N e m).filter (fun p => T < m.factorization p)
    (S_gt.card : ℝ) ≤ 2 * Real.log ((R_rem : ℝ) + 2) := by
  intro S_gt
  have hpow : 2 ^ S_gt.card ≤ R_rem := by
    have h1 : ∏ _p ∈ S_gt, 2 ≤ ∏ p ∈ S_gt, p :=
      Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).two_le
    rw [Finset.prod_const] at h1
    have hpos : 0 < multiConeRemRad S_small D N e m := multiConeRemRad_pos S_small D N e m
    have h2 : ∏ p ∈ S_gt, p ≤ multiConeRemRad S_small D N e m :=
      Nat.le_of_dvd hpos (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
    exact le_trans h1 (le_trans h2 hrem_le)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ S_gt.card : ℕ) : ℝ))
    (by exact_mod_cast (by omega : 2 ^ S_gt.card ≤ R_rem + 2) : ((2 ^ S_gt.card : ℕ) : ℝ) ≤ (R_rem : ℝ) + 2)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  nlinarith only [hlog, log_two_ge_half_m125, Nat.cast_nonneg (α := ℝ) S_gt.card]

private lemma one_add_cube_le_six_exp_m125 {G : ℝ} (hG : 0 ≤ G) :
    (1 + G) ^ (3 : ℕ) ≤ 6 * Real.exp G := by
  have hsum := Real.sum_le_exp_of_nonneg hG 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    pow_zero, pow_one, div_one, zero_add] at hsum
  have hG2 : 0 ≤ G ^ (2 : ℕ) := sq_nonneg G
  nlinarith only [hsum, hG, hG2, show (1 + G) ^ (3 : ℕ) = 1 + 3 * G + 3 * G ^ (2 : ℕ) + G ^ (3 : ℕ) by ring,
    show G ^ (3 : ℕ) = G ^ 3 by ring]

private lemma log_four_le_two_m125 : Real.log (4 : ℝ) ≤ 2 := by
  have h4e : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.add_one_le_exp (1 : ℝ)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith only [h1, h2]
  have h := Real.log_le_log (by norm_num) h4e
  rwa [Real.log_exp] at h

private lemma log_eight_le_three_m125 : Real.log (8 : ℝ) ≤ 3 := by
  have h8e : (8 : ℝ) ≤ Real.exp 3 := by
    have h1 := Real.add_one_le_exp (1 : ℝ)
    have h2 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have he1 : 2 ≤ Real.exp 1 := by linarith only [h1]
    have hsq : 4 ≤ Real.exp 1 * Real.exp 1 := by nlinarith only [he1]
    nlinarith only [he1, hsq, h2]
  have h := Real.log_le_log (by norm_num) h8e
  rwa [Real.log_exp] at h

/-- **핵심 부지수 최적화 보조정리 (`cardRemWeight_le_exp_470_sqrt`)**:
    `k * max 1 G ≤ E_val` (`G = √(E_val * log₂(R_rem + 2))`) 및 `k ≤ 2 * log(R_rem + 2)`이면:
    `cardRemWeight k (log(R_rem + 2)) ≤ (2^15)^10 * exp(470 * G)`!
    (`E_val = 0`이면 `G = 0`, `k = 0`이 되어 정확히 `(2^15)^10` — 지수 손실 **0**!) -/
private lemma cardRemWeight_le_exp_470_sqrt {k R_rem : ℕ} {E_val : ℝ}
    (hE_nn : 0 ≤ E_val)
    (hk_ent : (k : ℝ) * max 1 (Real.sqrt (E_val * log2R ((R_rem : ℝ) + 2))) ≤ E_val)
    (hk_rad : (k : ℝ) ≤ 2 * Real.log ((R_rem : ℝ) + 2)) :
    cardRemWeight k (Real.log ((R_rem : ℝ) + 2)) ≤
      ((2 : ℝ) ^ (15 : ℕ)) ^ (10 : ℕ) * Real.exp (470 * Real.sqrt (E_val * log2R ((R_rem : ℝ) + 2))) := by
  set L_rem : ℝ := Real.log ((R_rem : ℝ) + 2)
  set L2 : ℝ := log2R ((R_rem : ℝ) + 2)
  set G : ℝ := Real.sqrt (E_val * L2)
  have hL2_gt1 : 1 < L2 := log2R_gt_one_m125 ((R_rem : ℝ) + 2)
  have hG_nn : 0 ≤ G := Real.sqrt_nonneg _
  have hLrem_ge_half : (1 : ℝ) / 2 ≤ L_rem :=
    le_trans log_two_ge_half_m125 (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) R_rem]))
  -- First show `k * L2 ≤ G`!
  have hkL2_le_G : (k : ℝ) * L2 ≤ G := by
    by_cases hE0 : E_val = 0
    · have hk0 : (k : ℝ) ≤ 0 := by
        have h1 : (k : ℝ) * 1 ≤ (k : ℝ) * max 1 G := mul_le_mul_of_nonneg_left (le_max_left 1 G) (Nat.cast_nonneg k)
        linarith only [h1, hk_ent, hE0]
      have hk_eq : (k : ℝ) = 0 := le_antisymm hk0 (Nat.cast_nonneg k)
      rw [hk_eq, zero_mul]; exact hG_nn
    · have hE_pos : 0 < E_val := lt_of_le_of_ne hE_nn (Ne.symm hE0)
      have hG_pos : 0 < G := Real.sqrt_pos.mpr (mul_pos hE_pos (lt_trans zero_lt_one hL2_gt1))
      have hkG : (k : ℝ) * G ≤ E_val :=
        le_trans (mul_le_mul_of_nonneg_left (le_max_right 1 G) (Nat.cast_nonneg k)) hk_ent
      have hsq : G * G = E_val * L2 := Real.mul_self_sqrt (mul_nonneg hE_nn (lt_trans zero_lt_one hL2_gt1).le)
      have hmul : ((k : ℝ) * L2) * G ≤ G * G := by
        have h1 := mul_le_mul_of_nonneg_right hkG (lt_trans zero_lt_one hL2_gt1).le
        have hre : (k : ℝ) * G * L2 = ((k : ℝ) * L2) * G := by ring
        linarith only [h1, hre, hsq]
      exact le_of_mul_le_mul_right hmul hG_pos
  -- Now unfold `cardRemWeight` locally via `rw [show cardRemWeight k L_rem = ...]`
  have hdef : cardRemWeight k L_rem =
      ((2 : ℝ) ^ (15 : ℕ)) ^ (30 * k + 10) * (Real.log (2 * (k : ℝ) + 2)) ^ (8 * k) * (L_rem + 2) ^ k := by
    with_unfolding_all rfl
  rw [hdef]
  have hpow_split : ((2 : ℝ) ^ (15 : ℕ)) ^ (30 * k + 10) =
      ((2 : ℝ) ^ (15 : ℕ)) ^ (10 : ℕ) * (((2 : ℝ) ^ (15 : ℕ)) ^ (30 : ℕ)) ^ k := by
    rw [pow_add, pow_mul, mul_comm]
  rw [hpow_split]
  have hbase1 : (((2 : ℝ) ^ (15 : ℕ)) ^ (30 : ℕ)) ^ k ≤ Real.exp (450 * (k : ℝ) * L2) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h1 : (((2 : ℝ) ^ (15 : ℕ)) ^ (30 : ℕ)) ^ k ≤ (Real.exp 1) ^ (450 * k) := by
      have hlhs : (((2 : ℝ) ^ (15 : ℕ)) ^ (30 : ℕ)) ^ k = (2 : ℝ) ^ (450 * k) := by
        rw [← pow_mul, ← pow_mul]; congr 1; ring
      rw [hlhs]; exact pow_le_pow_left₀ (by norm_num) h2e (450 * k)
    rw [← Real.exp_natCast_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    push_cast
    nlinarith only [hL2_gt1, Nat.cast_nonneg (α := ℝ) k]
  have hM3_ge3 : 3 ≤ max 3 L_rem := le_max_left 3 L_rem
  have hLrem_le_M3 : L_rem ≤ max 3 L_rem := le_max_right 3 L_rem
  have hL2_def : L2 = Real.log (max 3 L_rem) := rfl
  have hbase2 : (Real.log (2 * (k : ℝ) + 2)) ^ (8 * k) ≤ Real.exp (16 * (k : ℝ) * L2) := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := by omega
      have hlogk_ge1 : 1 ≤ Real.log (2 * (k : ℝ) + 2) :=
        le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ 2 * k + 2)))
      have h2k2_le : 2 * (k : ℝ) + 2 ≤ 8 * max 3 L_rem := by linarith only [hk_rad, hLrem_le_M3, hM3_ge3]
      have hlog2k2 : Real.log (2 * (k : ℝ) + 2) ≤ 4 * L2 := by
        have h1 := Real.log_le_log (by positivity) h2k2_le
        rw [Real.log_mul (by norm_num) (by linarith only [hM3_ge3]), ← hL2_def] at h1
        linarith only [h1, log_eight_le_three_m125, hL2_gt1]
      have hloglog : Real.log (Real.log (2 * (k : ℝ) + 2)) ≤ 2 * L2 := by
        have h1 := Real.log_le_log (by linarith only [hlogk_ge1]) hlog2k2
        rw [Real.log_mul (by norm_num) (lt_trans zero_lt_one hL2_gt1).ne'] at h1
        have h2 := Real.log_le_sub_one_of_pos (lt_trans zero_lt_one hL2_gt1)
        linarith only [h1, h2, log_four_le_two_m125, hL2_gt1]
      have hexp_base : Real.log (2 * (k : ℝ) + 2) ≤ Real.exp (2 * L2) := by
        have h := Real.exp_le_exp.mpr hloglog
        rwa [Real.exp_log (by linarith only [hlogk_ge1])] at h
      have hp := pow_le_pow_left₀ (by linarith only [hlogk_ge1]) hexp_base (8 * k)
      rw [← Real.exp_natCast_mul] at hp
      have heq : ((8 * k : ℕ) : ℝ) * (2 * L2) = 16 * (k : ℝ) * L2 := by push_cast; ring
      rwa [heq] at hp
  have hbase3 : (L_rem + 2) ^ k ≤ Real.exp (3 * (k : ℝ) * L2) := by
    have harg : L_rem + 2 ≤ 3 * max 3 L_rem := by linarith only [hLrem_le_M3, hM3_ge3]
    have hlog3 : Real.log (3 : ℝ) ≤ 2 := le_trans (Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 4)) log_four_le_two_m125
    have hlog_le : Real.log (L_rem + 2) ≤ 3 * L2 := by
      have h1 := Real.log_le_log (by linarith only [hLrem_ge_half]) harg
      rw [Real.log_mul (by norm_num) (by linarith only [hM3_ge3]), ← hL2_def] at h1
      linarith only [h1, hlog3, hL2_gt1]
    have hexp_base : L_rem + 2 ≤ Real.exp (3 * L2) := by
      have h := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (by linarith only [hLrem_ge_half])] at h
    have hp := pow_le_pow_left₀ (by linarith only [hLrem_ge_half]) hexp_base k
    rw [← Real.exp_natCast_mul] at hp
    have heq : (k : ℝ) * (3 * L2) = 3 * (k : ℝ) * L2 := by ring
    rwa [heq] at hp
  have hprod3 : (((2 : ℝ) ^ (15 : ℕ)) ^ (30 : ℕ)) ^ k * (Real.log (2 * (k : ℝ) + 2)) ^ (8 * k) * (L_rem + 2) ^ k ≤
      Real.exp (470 * G) := by
    have hm1 := mul_le_mul hbase1 hbase2
      (pow_nonneg (log_add_two_nonneg_m125 (by positivity)) _) (Real.exp_pos _).le
    have hm2 := mul_le_mul hm1 hbase3
      (pow_nonneg (by linarith only [hLrem_ge_half]) _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    rw [← Real.exp_add, ← Real.exp_add] at hm2
    refine le_trans hm2 (Real.exp_le_exp.mpr ?_)
    have hnn : 0 ≤ (k : ℝ) * L2 := mul_nonneg (Nat.cast_nonneg k) (lt_trans zero_lt_one hL2_gt1).le
    linarith only [hkL2_le_G, hnn]
  have h150_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ (15 : ℕ)) ^ (10 : ℕ) := by positivity
  have hm := mul_le_mul_of_nonneg_left hprod3 h150_nn
  have hre : ∀ (a b c d : ℝ), a * b * c * d = a * (b * c * d) := fun _ _ _ _ => by ring
  rwa [hre]

set_option maxHeartbeats 1200000 in
/-- **주정리 125.4 (`c_exp_arch_gap_valEntropy_multiCone_subexp`)**:
**잔여 부치 엔트로피 + 다중-광선 유리원뿔 부지수 아르키메데스 간극 정리!**
- $S_{\mathrm{small}}$ 소수 기여 0, $K$개 유리원뿔 광선 소수 기여 0, 원뿔 바깥 무제곱 소수($v_p = 1$) 기여 0!
- `E_val = 0`이면 `exp(480 * 0) = 1` — **100% 순수 다항로그 상계로 붕괴!** -/
theorem c_exp_arch_gap_valEntropy_multiCone_subexp {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ}
    {u v c R_rem M_sm R : ℕ} {E_val : ℝ}
    (hD : 1 ≤ D) (hu : 1 ≤ u) (hv : 1 ≤ v) (hcop : u.Coprime v) (hrel : u + v = c)
    (hrem_le : multiConeRemRad S_small D N e (u * c) ≤ R_rem)
    (hent_le : multiConeValEntropy S_small D N e (u * c) ≤ E_val)
    (hsm_le : coneSmallPart S_small (u * c) ≤ M_sm)
    (hrad_le : rad (u * c) ≤ R) :
    let L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
    let L_rem : ℝ := Real.log ((R_rem : ℝ) + 2)
    let W_mc : ℝ := multiConeWeight K N R
    Real.log (c : ℝ) - Real.log (v : ℝ) ≤
      (2 : ℝ) ^ (200 : ℕ) * W_mc *
        Real.exp (480 * Real.sqrt (E_val * log2R ((R_rem : ℝ) + 2))) *
        (L_sm + L_rem) ^ (2 : ℕ) *
        (Real.log ((D : ℝ) + 2) + Real.log (L_sm + L_rem + 2) +
          Real.log (W_mc + 2) + Real.log (max 2 (Real.log (c : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
  intro L_sm L_rem W_mc
  have hE_nn : 0 ≤ E_val := le_trans (multiConeValEntropy_nonneg S_small D N e (u * c)) hent_le
  set L2 : ℝ := log2R ((R_rem : ℝ) + 2)
  set G : ℝ := Real.sqrt (E_val * L2)
  have hG_nn : 0 ≤ G := Real.sqrt_nonneg _
  set T : ℕ := ⌊Real.exp (max 1 G)⌋₊
  set S_rem := multiConeRemPrimes S_small D N e (u * c)
  set S_le := S_rem.filter (fun p => (u * c).factorization p ≤ T)
  set S_gt := S_rem.filter (fun p => T < (u * c).factorization p)
  set S_small_T : Finset ℕ := S_small ∪ S_le
  set k : ℕ := S_gt.card
  set M_sm_T : ℕ := M_sm * R_rem ^ T
  have hrem_eq : multiConeRemPrimes S_small_T D N e (u * c) = S_gt :=
    multiConeRemPrimes_union_le_eq_gt S_small D N e (u * c) T
  have hcard_T : (multiConeRemPrimes S_small_T D N e (u * c)).card ≤ k := by rw [hrem_eq]
  have hlog_T : ∀ p ∈ multiConeRemPrimes S_small_T D N e (u * c), Real.log (p : ℝ) ≤ L_rem := fun p hp => by
    rw [hrem_eq] at hp
    have hp_rem : p ∈ S_rem := (Finset.mem_filter.mp hp).1
    have hp_le : p ≤ R_rem := le_trans (Nat.le_of_dvd (multiConeRemRad_pos S_small D N e (u * c)) (Finset.dvd_prod_of_mem id hp_rem)) hrem_le
    exact Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp_rem).1).pos)
      (by exact_mod_cast (by omega : p ≤ R_rem + 2))
  have hsm_T : coneSmallPart S_small_T (u * c) ≤ M_sm_T :=
    le_trans (coneSmallPart_union_le_le_mul_pow S_small D N e (u * c) T)
      (Nat.mul_le_mul hsm_le (Nat.pow_le_pow_left hrem_le T))
  have hLrem_nn : 0 ≤ L_rem := log_add_two_nonneg_m125 (Nat.cast_nonneg R_rem)
  have hLrem_ge_half : (1 : ℝ) / 2 ≤ L_rem :=
    le_trans log_two_ge_half_m125 (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) R_rem]))
  have hMsm_pos : 1 ≤ M_sm := le_trans (coneSmallPart_pos S_small (u * c)) hsm_le
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hWmc_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N R
  have hbase := c_exp_arch_gap_multiCone_by_card (S_small := S_small_T) (D := D) (N := N) (e := e)
    (k_rem := k) (M_sm := M_sm_T) (R := R) (L_rem := L_rem) hD hu hv hcop hrel hLrem_nn hcard_T hlog_T hsm_T hrad_le
  -- Bound `cardRemWeight k L_rem ≤ (2^15)^10 * exp(470 * G)`!
  have hT_log : max 1 G ≤ Real.log ((T : ℝ) + 1) := by
    have hlt : Real.exp (max 1 G) < (T : ℝ) + 1 := Nat.lt_floor_add_one _
    have h := Real.log_le_log (Real.exp_pos _) hlt.le
    rwa [Real.log_exp] at h
  have hk_ent : (k : ℝ) * max 1 G ≤ E_val :=
    le_trans (mul_le_mul_of_nonneg_left hT_log (Nat.cast_nonneg k))
      (le_trans (card_gt_mul_log_le_valEntropy S_small D N e (u * c) T) hent_le)
  have hk_rad : (k : ℝ) ≤ 2 * L_rem := card_gt_le_two_log_remRad hrem_le
  have hCrm_le : cardRemWeight k L_rem ≤ ((2 : ℝ) ^ (15 : ℕ)) ^ (10 : ℕ) * Real.exp (470 * G) :=
    cardRemWeight_le_exp_470_sqrt hE_nn hk_ent hk_rad
  -- Bound `L_sm_T := log(M_sm_T + 2) ≤ 4 * exp G * (L_sm + L_rem)`!
  set L_sm_T : ℝ := Real.log ((M_sm_T : ℝ) + 2)
  have hT_le : (T : ℝ) ≤ 3 * Real.exp G := by
    have h1 : (T : ℝ) ≤ Real.exp (max 1 G) := Nat.floor_le (Real.exp_pos _).le
    have h2 : max 1 G ≤ 1 + G := max_le (by linarith only [hG_nn]) (by linarith only [hG_nn])
    have h3 : Real.exp (max 1 G) ≤ Real.exp 1 * Real.exp G := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr h2
    have he1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    nlinarith only [h1, h3, he1, Real.exp_pos G]
  have hLsmT_le : L_sm_T ≤ 4 * Real.exp G * (L_sm + L_rem) := by
    have hpow_ge1 : (1 : ℝ) ≤ ((R_rem : ℝ) + 2) ^ T := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) R_rem])
    have harg : (M_sm_T : ℝ) + 2 ≤ ((M_sm : ℝ) + 2) * ((R_rem : ℝ) + 2) ^ T := by
      dsimp only [M_sm_T]; push_cast
      have hp : (R_rem : ℝ) ^ T ≤ ((R_rem : ℝ) + 2) ^ T :=
        pow_le_pow_left₀ (Nat.cast_nonneg R_rem) (by linarith) T
      nlinarith only [hp, hpow_ge1, Nat.cast_nonneg (α := ℝ) M_sm]
    have hlog := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    have h1 : L_sm_T ≤ L_sm + (T : ℝ) * L_rem := hlog
    have h2 : (T : ℝ) * L_rem ≤ 3 * Real.exp G * L_rem := mul_le_mul_of_nonneg_right hT_le hLrem_nn
    have h3 : 1 ≤ Real.exp G := Real.one_le_exp hG_nn
    nlinarith only [h1, h2, h3, hLsm_ge1, hLrem_nn]
  have hLsmT_nn : 0 ≤ L_sm_T := log_add_two_nonneg_m125 (Nat.cast_nonneg M_sm_T)
  have hLsmT_sq : L_sm_T ^ (2 : ℕ) ≤ 16 * Real.exp (2 * G) * (L_sm + L_rem) ^ (2 : ℕ) := by
    have h := pow_le_pow_left₀ hLsmT_nn hLsmT_le 2
    rw [mul_pow, mul_pow, ← Real.exp_natCast_mul] at h
    norm_num at h; exact h
  -- Bound the cube log factor `U_T^3 ≤ 200^3 * 6 * exp G * U_base^3`!
  set U_base : ℝ := Real.log ((D : ℝ) + 2) + Real.log (L_sm + L_rem + 2) +
    Real.log (W_mc + 2) + Real.log (max 2 (Real.log (c : ℝ)) + 2) + 2
  have hLD_ge1 : 1 ≤ Real.log ((D : ℝ) + 2) :=
    le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ D + 2)))
  have hUbase_ge3 : 3 ≤ U_base := by
    have a1 : 0 ≤ Real.log (L_sm + L_rem + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hLrem_nn])
    have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have a3 : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
    dsimp only [U_base]; linarith only [hLD_ge1, a1, a2, a3]
  have hlog_LsmT : Real.log (L_sm_T + 2) ≤ G + Real.log (L_sm + L_rem + 2) + 3 := by
    have harg : L_sm_T + 2 ≤ 6 * Real.exp G * (L_sm + L_rem + 2) := by
      have heG : 1 ≤ Real.exp G := Real.one_le_exp hG_nn
      nlinarith only [hLsmT_le, heG, hLsm_ge1, hLrem_nn]
    have h1 := Real.log_le_log (by linarith only [hLsmT_nn]) harg
    rw [Real.log_mul (mul_pos (by norm_num) (Real.exp_pos G)).ne' (by linarith only [hLsm_ge1, hLrem_nn]),
        Real.log_mul (by norm_num) (Real.exp_pos G).ne', Real.log_exp] at h1
    have hlog6 : Real.log (6 : ℝ) ≤ 3 := le_trans (Real.log_le_log (by norm_num) (by norm_num : (6 : ℝ) ≤ 8)) log_eight_le_three_m125
    linarith only [h1, hlog6]
  have hlog_Crm : Real.log (cardRemWeight k L_rem + 2) ≤ 470 * G + 153 := by
    have harg : cardRemWeight k L_rem + 2 ≤ 2 * (((2 : ℝ) ^ (15 : ℕ)) ^ (10 : ℕ) * Real.exp (470 * G)) := by
      have h1 : (2 : ℝ) ≤ ((2 : ℝ) ^ (15 : ℕ)) ^ (10 : ℕ) := by norm_num
      have h2 : 1 ≤ Real.exp (470 * G) := Real.one_le_exp (by positivity)
      nlinarith only [hCrm_le, h1, h2]
    have h1 := Real.log_le_log (by have := cardRemWeight_ge_two (k_rem := k) hLrem_nn; linarith only [this]) harg
    rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_pow, Real.log_pow, Real.log_exp] at h1
    push_cast at h1
    linarith only [h1, log_two_le_one_m125]
  have hUT_le : Real.log ((D : ℝ) + 2) + Real.log (L_sm_T + 2) +
      Real.log (W_mc + 2) + Real.log (cardRemWeight k L_rem + 2) +
      Real.log (max 2 (Real.log (c : ℝ)) + 2) + 2 ≤ 200 * (1 + G) * U_base := by
    have hsum : Real.log ((D : ℝ) + 2) + Real.log (L_sm_T + 2) +
        Real.log (W_mc + 2) + Real.log (cardRemWeight k L_rem + 2) +
        Real.log (max 2 (Real.log (c : ℝ)) + 2) + 2 ≤ U_base + (471 * G + 156) := by
      dsimp only [U_base]; linarith only [hlog_LsmT, hlog_Crm]
    nlinarith only [hsum, hUbase_ge3, hG_nn]
  have hUT_nn : 0 ≤ Real.log ((D : ℝ) + 2) + Real.log (L_sm_T + 2) +
      Real.log (W_mc + 2) + Real.log (cardRemWeight k L_rem + 2) +
      Real.log (max 2 (Real.log (c : ℝ)) + 2) + 2 := by
    have a1 : 0 ≤ Real.log (L_sm_T + 2) := Real.log_nonneg (by linarith only [hLsmT_nn])
    have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have a3 : 0 ≤ Real.log (cardRemWeight k L_rem + 2) := Real.log_nonneg (by have := cardRemWeight_ge_two (k_rem := k) hLrem_nn; linarith only [this])
    have a4 : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
    linarith only [hLD_ge1, a1, a2, a3, a4]
  have hUT3 : (Real.log ((D : ℝ) + 2) + Real.log (L_sm_T + 2) +
      Real.log (W_mc + 2) + Real.log (cardRemWeight k L_rem + 2) +
      Real.log (max 2 (Real.log (c : ℝ)) + 2) + 2) ^ (3 : ℕ) ≤
      200 ^ (3 : ℕ) * 6 * Real.exp G * U_base ^ (3 : ℕ) := by
    have h1 := pow_le_pow_left₀ hUT_nn hUT_le 3
    rw [mul_pow, mul_pow] at h1
    have h2 := one_add_cube_le_six_exp_m125 hG_nn
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (200 : ℝ) ^ (3 : ℕ)))
      (pow_nonneg (by linarith only [hUbase_ge3] : 0 ≤ U_base) 3)
    have hre : ∀ (a b c : ℝ), a * (6 * b) * c = a * 6 * b * c := fun _ _ _ => by ring
    rw [hre] at hm
    exact le_trans h1 hm
  -- Combine all factors!
  have hCrm_nn : 0 ≤ cardRemWeight k L_rem := by have := cardRemWeight_ge_two (k_rem := k) hLrem_nn; linarith only [this]
  have hm1 := mul_le_mul_of_nonneg_left hCrm_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10000) (by linarith only [hWmc_ge2]))
  have hm2 := mul_le_mul hm1 hLsmT_sq (sq_nonneg L_sm_T)
    (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hWmc_ge2])) (by positivity))
  have hm3 := mul_le_mul hm2 hUT3 (pow_nonneg hUT_nn 3)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hWmc_ge2])) (by positivity))
      (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (sq_nonneg (L_sm + L_rem))))
  have hconst : 10000 * ((2 : ℝ) ^ (15 : ℕ)) ^ (10 : ℕ) * 16 * (200 : ℝ) ^ (3 : ℕ) * 6 ≤ (2 : ℝ) ^ (200 : ℕ) := by norm_num
  have hexp_comb : Real.exp (470 * G) * Real.exp (2 * G) * Real.exp G ≤ Real.exp (480 * G) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hG_nn])
  have hre : ∀ (w e1 e2 e3 ls u3 : ℝ),
      10000 * w * (((2 : ℝ) ^ (15 : ℕ)) ^ (10 : ℕ) * e1) * (16 * e2 * ls) * ((200 : ℝ) ^ (3 : ℕ) * 6 * e3 * u3) =
      (10000 * ((2 : ℝ) ^ (15 : ℕ)) ^ (10 : ℕ) * 16 * (200 : ℝ) ^ (3 : ℕ) * 6) * w * (e1 * e2 * e3) * ls * u3 :=
    fun _ _ _ _ _ _ => by ring
  rw [hre] at hm3
  have hm4 : (10000 * ((2 : ℝ) ^ (15 : ℕ)) ^ (10 : ℕ) * 16 * (200 : ℝ) ^ (3 : ℕ) * 6) * W_mc *
      (Real.exp (470 * G) * Real.exp (2 * G) * Real.exp G) * (L_sm + L_rem) ^ (2 : ℕ) * U_base ^ (3 : ℕ) ≤
      (2 : ℝ) ^ (200 : ℕ) * W_mc * Real.exp (480 * G) * (L_sm + L_rem) ^ (2 : ℕ) * U_base ^ (3 : ℕ) := by
    have ha := mul_le_mul_of_nonneg_right hconst (by linarith only [hWmc_ge2] : 0 ≤ W_mc)
    have hb := mul_le_mul ha hexp_comb (by positivity) (mul_nonneg (by positivity) (by linarith only [hWmc_ge2]))
    have hc := mul_le_mul_of_nonneg_right hb (sq_nonneg (L_sm + L_rem))
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith only [hUbase_ge3]) 3)
  exact le_trans hbase (le_trans hm3 hm4)

set_option maxHeartbeats 1200000 in
/-- **주정리 125.5 (`c_exp_padic_per_prime_valEntropy_multiCone_subexp`)**:
**잔여 부치 엔트로피 + 다중-광선 유리원뿔 부지수 $p$-진 부치 상계!**
(모든 $D \ge 1$ 성립, `E_val = 0`이면 **100% 순수 다항로그 상계로 붕괴!**) -/
theorem c_exp_padic_per_prime_valEntropy_multiCone_subexp {S_small : Finset ℕ} {D N K : ℕ} {e : Fin K → ℕ}
    {x y z R_rem M_sm R M_val p : ℕ} {E_val : ℝ}
    (hD : 1 ≤ D) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hrel : x + y = z ∨ x + z = y)
    (hrem_le : multiConeRemRad S_small D N e (x * y) ≤ R_rem)
    (hent_le : multiConeValEntropy S_small D N e (x * y) ≤ E_val)
    (hsm_le : coneSmallPart S_small (x * y) ≤ M_sm)
    (hrad_le : rad (x * y) ≤ R)
    (hxM : x ≤ M_val) (hyM : y ≤ M_val)
    (hp : p.Prime) (hpz : p ∣ z) :
    let L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
    let L_rem : ℝ := Real.log ((R_rem : ℝ) + 2)
    let W_mc : ℝ := multiConeWeight K N R
    (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
      (2 : ℝ) ^ (200 : ℕ) * (p : ℝ) * W_mc *
        Real.exp (480 * Real.sqrt (E_val * log2R ((R_rem : ℝ) + 2))) *
        (L_sm + L_rem) ^ (2 : ℕ) *
        (Real.log ((p : ℝ) + 2) + Real.log ((D : ℝ) + 2) + Real.log (L_sm + L_rem + 2) +
          Real.log (W_mc + 2) + Real.log (max 2 (Real.log (M_val : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
  intro L_sm L_rem W_mc
  have hE_nn : 0 ≤ E_val := le_trans (multiConeValEntropy_nonneg S_small D N e (x * y)) hent_le
  set L2 : ℝ := log2R ((R_rem : ℝ) + 2)
  set G : ℝ := Real.sqrt (E_val * L2)
  have hG_nn : 0 ≤ G := Real.sqrt_nonneg _
  set T : ℕ := ⌊Real.exp (max 1 G)⌋₊
  set S_rem := multiConeRemPrimes S_small D N e (x * y)
  set S_le := S_rem.filter (fun q => (x * y).factorization q ≤ T)
  set S_gt := S_rem.filter (fun q => T < (x * y).factorization q)
  set S_small_T : Finset ℕ := S_small ∪ S_le
  set k : ℕ := S_gt.card
  set M_sm_T : ℕ := M_sm * R_rem ^ T
  have hrem_eq : multiConeRemPrimes S_small_T D N e (x * y) = S_gt :=
    multiConeRemPrimes_union_le_eq_gt S_small D N e (x * y) T
  have hcard_T : (multiConeRemPrimes S_small_T D N e (x * y)).card ≤ k := by rw [hrem_eq]
  have hlog_T : ∀ q ∈ multiConeRemPrimes S_small_T D N e (x * y), Real.log (q : ℝ) ≤ L_rem := fun q hq => by
    rw [hrem_eq] at hq
    have hq_rem : q ∈ S_rem := (Finset.mem_filter.mp hq).1
    have hq_le : q ≤ R_rem := le_trans (Nat.le_of_dvd (multiConeRemRad_pos S_small D N e (x * y)) (Finset.dvd_prod_of_mem id hq_rem)) hrem_le
    exact Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq_rem).1).pos)
      (by exact_mod_cast (by omega : q ≤ R_rem + 2))
  have hsm_T : coneSmallPart S_small_T (x * y) ≤ M_sm_T :=
    le_trans (coneSmallPart_union_le_le_mul_pow S_small D N e (x * y) T)
      (Nat.mul_le_mul hsm_le (Nat.pow_le_pow_left hrem_le T))
  have hLrem_nn : 0 ≤ L_rem := log_add_two_nonneg_m125 (Nat.cast_nonneg R_rem)
  have hMsm_pos : 1 ≤ M_sm := le_trans (coneSmallPart_pos S_small (x * y)) hsm_le
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hWmc_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N R
  have hbase := c_exp_padic_per_prime_multiCone_by_card (S_small := S_small_T) (D := D) (N := N) (e := e)
    (k_rem := k) (M_sm := M_sm_T) (R := R) (M_val := M_val) (L_rem := L_rem)
    hD hx hy hz hcop_xy hcop_xz hcop_yz hrel hLrem_nn hcard_T hlog_T hsm_T hrad_le hxM hyM hp hpz
  have hT_log : max 1 G ≤ Real.log ((T : ℝ) + 1) := by
    have hlt : Real.exp (max 1 G) < (T : ℝ) + 1 := Nat.lt_floor_add_one _
    have h := Real.log_le_log (Real.exp_pos _) hlt.le
    rwa [Real.log_exp] at h
  have hk_ent : (k : ℝ) * max 1 G ≤ E_val :=
    le_trans (mul_le_mul_of_nonneg_left hT_log (Nat.cast_nonneg k))
      (le_trans (card_gt_mul_log_le_valEntropy S_small D N e (x * y) T) hent_le)
  have hk_rad : (k : ℝ) ≤ 2 * L_rem := card_gt_le_two_log_remRad hrem_le
  have hCrm_le : cardRemWeight k L_rem ≤ ((2 : ℝ) ^ (15 : ℕ)) ^ (10 : ℕ) * Real.exp (470 * G) :=
    cardRemWeight_le_exp_470_sqrt hE_nn hk_ent hk_rad
  set L_sm_T : ℝ := Real.log ((M_sm_T : ℝ) + 2)
  have hT_le : (T : ℝ) ≤ 3 * Real.exp G := by
    have h1 : (T : ℝ) ≤ Real.exp (max 1 G) := Nat.floor_le (Real.exp_pos _).le
    have h2 : max 1 G ≤ 1 + G := max_le (by linarith only [hG_nn]) (by linarith only [hG_nn])
    have h3 : Real.exp (max 1 G) ≤ Real.exp 1 * Real.exp G := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr h2
    have he1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    nlinarith only [h1, h3, he1, Real.exp_pos G]
  have hLsmT_le : L_sm_T ≤ 4 * Real.exp G * (L_sm + L_rem) := by
    have hpow_ge1 : (1 : ℝ) ≤ ((R_rem : ℝ) + 2) ^ T := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) R_rem])
    have harg : (M_sm_T : ℝ) + 2 ≤ ((M_sm : ℝ) + 2) * ((R_rem : ℝ) + 2) ^ T := by
      dsimp only [M_sm_T]; push_cast
      have hp' : (R_rem : ℝ) ^ T ≤ ((R_rem : ℝ) + 2) ^ T :=
        pow_le_pow_left₀ (Nat.cast_nonneg R_rem) (by linarith) T
      nlinarith only [hp', hpow_ge1, Nat.cast_nonneg (α := ℝ) M_sm]
    have hlog := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    have h1 : L_sm_T ≤ L_sm + (T : ℝ) * L_rem := hlog
    have h2 : (T : ℝ) * L_rem ≤ 3 * Real.exp G * L_rem := mul_le_mul_of_nonneg_right hT_le hLrem_nn
    have h3 : 1 ≤ Real.exp G := Real.one_le_exp hG_nn
    nlinarith only [h1, h2, h3, hLsm_ge1, hLrem_nn]
  have hLsmT_nn : 0 ≤ L_sm_T := log_add_two_nonneg_m125 (Nat.cast_nonneg M_sm_T)
  have hLsmT_sq : L_sm_T ^ (2 : ℕ) ≤ 16 * Real.exp (2 * G) * (L_sm + L_rem) ^ (2 : ℕ) := by
    have h := pow_le_pow_left₀ hLsmT_nn hLsmT_le 2
    rw [mul_pow, mul_pow, ← Real.exp_natCast_mul] at h
    norm_num at h; exact h
  set U_base : ℝ := Real.log ((p : ℝ) + 2) + Real.log ((D : ℝ) + 2) + Real.log (L_sm + L_rem + 2) +
    Real.log (W_mc + 2) + Real.log (max 2 (Real.log (M_val : ℝ)) + 2) + 2
  have hLD_ge1 : 1 ≤ Real.log ((D : ℝ) + 2) :=
    le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ D + 2)))
  have hUbase_ge3 : 3 ≤ U_base := by
    have a0 : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m125 (Nat.cast_nonneg p)
    have a1 : 0 ≤ Real.log (L_sm + L_rem + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hLrem_nn])
    have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have a3 : 0 ≤ Real.log (max 2 (Real.log (M_val : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (M_val : ℝ))])
    dsimp only [U_base]; linarith only [a0, hLD_ge1, a1, a2, a3]
  have hlog_LsmT : Real.log (L_sm_T + 2) ≤ G + Real.log (L_sm + L_rem + 2) + 3 := by
    have harg : L_sm_T + 2 ≤ 6 * Real.exp G * (L_sm + L_rem + 2) := by
      have heG : 1 ≤ Real.exp G := Real.one_le_exp hG_nn
      nlinarith only [hLsmT_le, heG, hLsm_ge1, hLrem_nn]
    have h1 := Real.log_le_log (by linarith only [hLsmT_nn]) harg
    rw [Real.log_mul (mul_pos (by norm_num) (Real.exp_pos G)).ne' (by linarith only [hLsm_ge1, hLrem_nn]),
        Real.log_mul (by norm_num) (Real.exp_pos G).ne', Real.log_exp] at h1
    have hlog6 : Real.log (6 : ℝ) ≤ 3 := le_trans (Real.log_le_log (by norm_num) (by norm_num : (6 : ℝ) ≤ 8)) log_eight_le_three_m125
    linarith only [h1, hlog6]
  have hlog_Crm : Real.log (cardRemWeight k L_rem + 2) ≤ 470 * G + 153 := by
    have harg : cardRemWeight k L_rem + 2 ≤ 2 * (((2 : ℝ) ^ (15 : ℕ)) ^ (10 : ℕ) * Real.exp (470 * G)) := by
      have h1 : (2 : ℝ) ≤ ((2 : ℝ) ^ (15 : ℕ)) ^ (10 : ℕ) := by norm_num
      have h2 : 1 ≤ Real.exp (470 * G) := Real.one_le_exp (by positivity)
      nlinarith only [hCrm_le, h1, h2]
    have h1 := Real.log_le_log (by have := cardRemWeight_ge_two (k_rem := k) hLrem_nn; linarith only [this]) harg
    rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_pow, Real.log_pow, Real.log_exp] at h1
    push_cast at h1
    linarith only [h1, log_two_le_one_m125]
  have hUT_le : Real.log ((p : ℝ) + 2) + Real.log ((D : ℝ) + 2) + Real.log (L_sm_T + 2) +
      Real.log (W_mc + 2) + Real.log (cardRemWeight k L_rem + 2) +
      Real.log (max 2 (Real.log (M_val : ℝ)) + 2) + 2 ≤ 200 * (1 + G) * U_base := by
    have hsum : Real.log ((p : ℝ) + 2) + Real.log ((D : ℝ) + 2) + Real.log (L_sm_T + 2) +
        Real.log (W_mc + 2) + Real.log (cardRemWeight k L_rem + 2) +
        Real.log (max 2 (Real.log (M_val : ℝ)) + 2) + 2 ≤ U_base + (471 * G + 156) := by
      dsimp only [U_base]; linarith only [hlog_LsmT, hlog_Crm]
    nlinarith only [hsum, hUbase_ge3, hG_nn]
  have hUT_nn : 0 ≤ Real.log ((p : ℝ) + 2) + Real.log ((D : ℝ) + 2) + Real.log (L_sm_T + 2) +
      Real.log (W_mc + 2) + Real.log (cardRemWeight k L_rem + 2) +
      Real.log (max 2 (Real.log (M_val : ℝ)) + 2) + 2 := by
    have a0 : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m125 (Nat.cast_nonneg p)
    have a1 : 0 ≤ Real.log (L_sm_T + 2) := Real.log_nonneg (by linarith only [hLsmT_nn])
    have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have a3 : 0 ≤ Real.log (cardRemWeight k L_rem + 2) := Real.log_nonneg (by have := cardRemWeight_ge_two (k_rem := k) hLrem_nn; linarith only [this])
    have a4 : 0 ≤ Real.log (max 2 (Real.log (M_val : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (M_val : ℝ))])
    linarith only [a0, hLD_ge1, a1, a2, a3, a4]
  have hUT3 : (Real.log ((p : ℝ) + 2) + Real.log ((D : ℝ) + 2) + Real.log (L_sm_T + 2) +
      Real.log (W_mc + 2) + Real.log (cardRemWeight k L_rem + 2) +
      Real.log (max 2 (Real.log (M_val : ℝ)) + 2) + 2) ^ (3 : ℕ) ≤
      200 ^ (3 : ℕ) * 6 * Real.exp G * U_base ^ (3 : ℕ) := by
    have h1 := pow_le_pow_left₀ hUT_nn hUT_le 3
    rw [mul_pow, mul_pow] at h1
    have h2 := one_add_cube_le_six_exp_m125 hG_nn
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (200 : ℝ) ^ (3 : ℕ)))
      (pow_nonneg (by linarith only [hUbase_ge3] : 0 ≤ U_base) 3)
    have hre : ∀ (a b c : ℝ), a * (6 * b) * c = a * 6 * b * c := fun _ _ _ => by ring
    rw [hre] at hm
    exact le_trans h1 hm
  have hm1 := mul_le_mul_of_nonneg_left hCrm_le
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10000) (Nat.cast_nonneg p)) (by linarith only [hWmc_ge2]))
  have hm2 := mul_le_mul hm1 hLsmT_sq (sq_nonneg L_sm_T)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg p)) (by linarith only [hWmc_ge2])) (by positivity))
  have hm3 := mul_le_mul hm2 hUT3 (pow_nonneg hUT_nn 3)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg p)) (by linarith only [hWmc_ge2])) (by positivity))
      (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (sq_nonneg (L_sm + L_rem))))
  have hconst : 10000 * ((2 : ℝ) ^ (15 : ℕ)) ^ (10 : ℕ) * 16 * (200 : ℝ) ^ (3 : ℕ) * 6 ≤ (2 : ℝ) ^ (200 : ℕ) := by norm_num
  have hexp_comb : Real.exp (470 * G) * Real.exp (2 * G) * Real.exp G ≤ Real.exp (480 * G) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hG_nn])
  have hre : ∀ (p' w e1 e2 e3 ls u3 : ℝ),
      10000 * p' * w * (((2 : ℝ) ^ (15 : ℕ)) ^ (10 : ℕ) * e1) * (16 * e2 * ls) * ((200 : ℝ) ^ (3 : ℕ) * 6 * e3 * u3) =
      (10000 * ((2 : ℝ) ^ (15 : ℕ)) ^ (10 : ℕ) * 16 * (200 : ℝ) ^ (3 : ℕ) * 6) * p' * w * (e1 * e2 * e3) * ls * u3 :=
    fun _ _ _ _ _ _ _ => by ring
  rw [hre] at hm3
  have hm4 : (10000 * ((2 : ℝ) ^ (15 : ℕ)) ^ (10 : ℕ) * 16 * (200 : ℝ) ^ (3 : ℕ) * 6) * (p : ℝ) * W_mc *
      (Real.exp (470 * G) * Real.exp (2 * G) * Real.exp G) * (L_sm + L_rem) ^ (2 : ℕ) * U_base ^ (3 : ℕ) ≤
      (2 : ℝ) ^ (200 : ℕ) * (p : ℝ) * W_mc * Real.exp (480 * G) * (L_sm + L_rem) ^ (2 : ℕ) * U_base ^ (3 : ℕ) := by
    have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg p)) (by linarith only [hWmc_ge2] : 0 ≤ W_mc)
    have hb := mul_le_mul ha hexp_comb (by positivity)
      (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg p)) (by linarith only [hWmc_ge2]))
    have hc := mul_le_mul_of_nonneg_right hb (sq_nonneg (L_sm + L_rem))
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith only [hUbase_ge3]) 3)
  exact le_trans hbase (le_trans hm3 hm4)

end ValuationEntropyMultiConeBaker


/-! ## Section 3: 대칭 아르키메데스 교량 + 부치 엔트로피 + 무제곱 계수 붕괴 + Pasten–Multi-Cone 주정리 -/

section ValuationEntropyBridgeAndPastenBreakthroughs

attribute [local irreducible] multiConeWeight cardRemWeight

private lemma log_le_three_rpow_third_m125 {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ 3 * t ^ ((1 : ℝ) / 3) := by
  have ht_pos : 0 < t := by linarith only [ht]
  have h1 : Real.log (t ^ ((1 : ℝ) / 3)) ≤ t ^ ((1 : ℝ) / 3) := by
    linarith only [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos ((1 : ℝ) / 3))]
  rw [Real.log_rpow ht_pos] at h1
  linarith only [h1]

private lemma universal_log_cube_bootstrap_m125 {H A C₁ C₂ : ℝ}
    (hA : 1 ≤ A) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hbd : H ≤ A * (Real.log (C₁ * H + 2) + C₂) ^ (3 : ℕ)) :
    H ≤ (2 : ℝ) ^ (20 : ℕ) * A * (Real.log (C₁ * A + 2) + C₂) ^ (3 : ℕ) := by
  set U : ℝ := Real.log (C₁ * A + 2) + C₂
  have hCA_ge1 : 1 ≤ C₁ * A := by nlinarith only [hA, hC₁]
  have hlogCA_ge1 : 1 ≤ Real.log (C₁ * A + 2) :=
    le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by linarith only [hCA_ge1]))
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
      linarith only [h1, hlogU, log_two_le_one_m125]
    nlinarith only [hsum, hU_ge2, hlogt_nn]
  have ht13_ge1 : 1 ≤ t ^ ((1 : ℝ) / 3) := Real.one_le_rpow ht_gt1.le (by norm_num)
  have hbase_le : Real.log t + 15 ≤ 18 * t ^ ((1 : ℝ) / 3) := by
    have h := log_le_three_rpow_third_m125 ht_gt1.le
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

private lemma bridge_log_z_decomp_even_m125 {S_small : Finset ℕ} {D N z : ℕ} (hz : 1 ≤ z) :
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

private lemma bridge_log_z_decomp_odd_m125 {S_small : Finset ℕ} {z : ℕ} (hz : 1 ≤ z) :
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

private lemma finsupp_sum_apply_m125 {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℕ) (p : ℕ) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private lemma exists_two_pow_200_m125 :
    ∃ B : ℝ, B = (2 : ℝ) ^ (200 : ℕ) ∧ 1 ≤ B ∧ Real.log B ≤ 200 := by
  refine ⟨(2 : ℝ) ^ (200 : ℕ), rfl, ?_, ?_⟩
  · have h : (2 : ℝ) ^ (200 : ℕ) = ((2 : ℝ) ^ (20 : ℕ)) ^ (10 : ℕ) := by rw [← pow_mul]
    rw [h]; exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  · rw [Real.log_pow]; push_cast; linarith only [log_two_le_one_m125]

private lemma nat_prime_dvd_finset_prod_m125 {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp at h; exact absurd h hp.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hpi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

set_option maxHeartbeats 1600000 in
/-- **주정리 125.6 (`unconditional_archimedean_bridge_valEntropy_multiCone_subexp_abc`)**:
**대칭 아르키메데스 교량 + 잔여 부치 엔트로피 + 다중-광선 유리원뿔 부지수 주정리!**
- 비대칭 가정($a \le c^{1-\eta}$) **0개**, 앵커 소수 **0개**, $R_{\mathrm{rem}}$ 상한 **0개**!
- `x + y = z` 및 `x + z = y` 두 방향 모두 통합!
- `E_val = 0`(예: 원뿔 밖 잔여 소인수가 모두 무제곱)이면 `exp(500 * 0) = 1` — **100% 순수 다항로그 상계!** -/
theorem unconditional_archimedean_bridge_valEntropy_multiCone_subexp_abc :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (D N K x y z : ℕ) (e : Fin K → ℕ) (S_small : Finset ℕ),
        1 ≤ D → 1 ≤ x → 1 ≤ y → 1 ≤ z →
        x.Coprime y → x.Coprime z → y.Coprime z →
        (x + y = z ∨ x + z = y) →
        let R_rem : ℕ := multiConeRemRad S_small D N e (x * y)
        let E_val : ℝ := multiConeValEntropy S_small D N e (x * y)
        let M_sm : ℕ := coneSmallPart S_small (x * y)
        let M_z : ℕ := coneSmallPart S_small z
        let R : ℕ := rad (x * y)
        let L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
        let L_rem : ℝ := Real.log ((R_rem : ℝ) + 2)
        let L_z : ℝ := Real.log ((M_z : ℝ) + 2)
        let W_mc : ℝ := multiConeWeight K N R
        let L_cn : ℝ := (N : ℝ) * Real.log ((rad z : ℝ) + 2) + 2
        let P_br : ℝ := (bridgePrimeSum S_small D N z : ℝ)
        Real.log ((max y z : ℕ) : ℝ) ≤
          C₀ * (1 + L_cn + P_br) * W_mc *
            Real.exp (500 * Real.sqrt (E_val * log2R ((R_rem : ℝ) + 2))) *
            (L_sm + L_rem + L_z) ^ (2 : ℕ) *
            (Real.log (1 + L_cn + P_br + 2) + Real.log ((D : ℝ) + 2) +
              Real.log (W_mc + 2) + Real.log (L_sm + L_rem + L_z + 2) + 2) ^ (3 : ℕ) := by
  obtain ⟨B200, hB200_eq, hB200_ge1, hlogB200⟩ := exists_two_pow_200_m125
  have hB200_pos : 0 < B200 := by linarith only [hB200_ge1]
  obtain ⟨C₀, hC₀_eq⟩ : ∃ C₀ : ℝ, C₀ = (2 : ℝ) ^ (20 : ℕ) * 10 * B200 * (250 : ℝ) ^ (3 : ℕ) * 6 := ⟨_, rfl⟩
  have hC₀_pos : 0 < C₀ := by rw [hC₀_eq]; positivity
  refine ⟨C₀, hC₀_pos, fun D N K x y z e S_small hD hx hy hz hcop_xy hcop_xz hcop_yz hrel => ?_⟩
  intro R_rem E_val M_sm M_z R L_sm L_rem L_z W_mc L_cn P_br
  set M_val : ℕ := max y z
  have hxM : x ≤ M_val := by dsimp only [M_val]; rcases hrel with h | h <;> omega
  have hyM : y ≤ M_val := le_max_left y z
  have hzM : z ≤ M_val := le_max_right y z
  set H : ℝ := max 2 (Real.log (M_val : ℝ))
  have hH_ge2 : 2 ≤ H := le_max_left 2 _
  have hlogM_le_H : Real.log (M_val : ℝ) ≤ H := le_max_right 2 _
  have hE_nn : 0 ≤ E_val := multiConeValEntropy_nonneg S_small D N e (x * y)
  set G : ℝ := Real.sqrt (E_val * log2R ((R_rem : ℝ) + 2))
  have hG_nn : 0 ≤ G := Real.sqrt_nonneg _
  have hMsm_pos : 1 ≤ M_sm := coneSmallPart_pos S_small (x * y)
  have hMz_pos : 1 ≤ M_z := coneSmallPart_pos S_small z
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hLz_ge1 : 1 ≤ L_z :=
    le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_z + 2)))
  have hLrem_nn : 0 ≤ L_rem := log_add_two_nonneg_m125 (Nat.cast_nonneg R_rem)
  have hWmc_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N R
  have hLcn_ge2 : 2 ≤ L_cn := by
    have : 0 ≤ (N : ℝ) * Real.log ((rad z : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m125 (Nat.cast_nonneg _))
    dsimp only [L_cn]; linarith only [this]
  have hPbr_nn : 0 ≤ P_br := Nat.cast_nonneg _
  set L_tot : ℝ := L_sm + L_rem + L_z
  have hLtot_ge2 : 2 ≤ L_tot := by dsimp only [L_tot]; linarith only [hLsm_ge1, hLrem_nn, hLz_ge1]
  have hLD_ge1 : 1 ≤ Real.log ((D : ℝ) + 2) :=
    le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ D + 2)))
  set P_tot : ℝ := 1 + L_cn + P_br
  have hPtot_ge3 : 3 ≤ P_tot := by dsimp only [P_tot]; linarith only [hLcn_ge2, hPbr_nn]
  set C₂ : ℝ := Real.log (P_tot + 2) + Real.log ((D : ℝ) + 2) + Real.log (W_mc + 2) + Real.log (L_tot + 2) + 2
  have hC₂_ge3 : 3 ≤ C₂ := by
    have a1 : 0 ≤ Real.log (P_tot + 2) := Real.log_nonneg (by linarith only [hPtot_ge3])
    have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have a3 : 0 ≤ Real.log (L_tot + 2) := Real.log_nonneg (by linarith only [hLtot_ge2])
    dsimp only [C₂]; linarith only [hLD_ge1, a1, a2, a3]
  have hlogH_nn : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_ge2])
  set U_H : ℝ := Real.log (H + 2) + C₂
  have hUH_ge3 : 3 ≤ U_H := by dsimp only [U_H]; linarith only [hlogH_nn, hC₂_ge3]
  set F_unit : ℝ := B200 * W_mc * Real.exp (480 * G) * L_tot ^ (2 : ℕ) * U_H ^ (3 : ℕ)
  have hFunit_ge1 : 1 ≤ F_unit :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hB200_ge1 (by linarith only [hWmc_ge2]))
      (Real.one_le_exp (by positivity))) (one_le_pow₀ (by linarith only [hLtot_ge2])))
      (one_le_pow₀ (by linarith only [hUH_ge3]))
  -- Helper: any `p.Prime, p ∣ z, p ≤ P_tot` gives `v_p(z) log p ≤ p * F_unit`!
  have hpad_bound : ∀ p : ℕ, p.Prime → p ∣ z → (p : ℝ) ≤ P_tot →
      (z.factorization p : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ) * F_unit := fun p hp hpz hp_le => by
    have hpad := c_exp_padic_per_prime_valEntropy_multiCone_subexp (S_small := S_small) (D := D) (N := N) (e := e)
      (R_rem := R_rem) (M_sm := M_sm) (R := R) (M_val := M_val) (E_val := E_val)
      hD hx hy hz hcop_xy hcop_xz hcop_yz hrel le_rfl le_rfl le_rfl le_rfl hxM hyM hp hpz
    dsimp only at hpad
    rw [← hB200_eq] at hpad
    have hL2 : (L_sm + L_rem) ^ (2 : ℕ) ≤ L_tot ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by linarith only [hLsm_ge1, hLrem_nn]) (by dsimp only [L_tot]; linarith only [hLz_ge1]) 2
    have hlogp : Real.log ((p : ℝ) + 2) ≤ Real.log (P_tot + 2) :=
      Real.log_le_log (by positivity) (by linarith only [hp_le])
    have hlogL : Real.log (L_sm + L_rem + 2) ≤ Real.log (L_tot + 2) :=
      Real.log_le_log (by linarith only [hLsm_ge1, hLrem_nn]) (by dsimp only [L_tot]; linarith only [hLz_ge1])
    have hU3 : (Real.log ((p : ℝ) + 2) + Real.log ((D : ℝ) + 2) + Real.log (L_sm + L_rem + 2) +
        Real.log (W_mc + 2) + Real.log (H + 2) + 2) ^ (3 : ℕ) ≤ U_H ^ (3 : ℕ) := by
      refine pow_le_pow_left₀ ?_ (by dsimp only [U_H, C₂]; linarith only [hlogp, hlogL]) 3
      have a0 : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m125 (Nat.cast_nonneg p)
      have a1 : 0 ≤ Real.log (L_sm + L_rem + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hLrem_nn])
      have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
      linarith only [a0, hLD_ge1, a1, a2, hlogH_nn]
    have hpre_nn : 0 ≤ B200 * (p : ℝ) * W_mc * Real.exp (480 * G) :=
      mul_nonneg (mul_nonneg (mul_nonneg hB200_pos.le (Nat.cast_nonneg p)) (by linarith only [hWmc_ge2])) (Real.exp_pos _).le
    have hm1 := mul_le_mul_of_nonneg_left hL2 hpre_nn
    have hm2 := mul_le_mul hm1 hU3 (pow_nonneg (by
      have a0 : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m125 (Nat.cast_nonneg p)
      have a1 : 0 ≤ Real.log (L_sm + L_rem + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hLrem_nn])
      have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
      linarith only [a0, hLD_ge1, a1, a2, hlogH_nn]) 3) (mul_nonneg hpre_nn (sq_nonneg L_tot))
    have hre : B200 * (p : ℝ) * W_mc * Real.exp (480 * G) * L_tot ^ (2 : ℕ) * U_H ^ (3 : ℕ) = (p : ℝ) * F_unit := by
      dsimp only [F_unit]; ring
    exact le_trans hpad (le_trans hm2 (le_of_eq hre))
  -- Bound `Real.log (z : ℝ) ≤ (1 + 4 * L_cn + P_br) * F_unit`!
  have hlogz_bd : Real.log (z : ℝ) ≤ (1 + 4 * L_cn + P_br) * F_unit := by
    have hLz_le : L_z ≤ F_unit := by
      have h1 : L_z ≤ L_tot := by dsimp only [L_tot]; linarith only [hLsm_ge1, hLrem_nn]
      have h2 : L_tot ≤ L_tot ^ (2 : ℕ) := by
        rw [sq]; exact le_mul_of_one_le_left (by linarith only [hLtot_ge2]) (by linarith only [hLtot_ge2])
      have hrest : 1 ≤ B200 * W_mc * Real.exp (480 * G) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB200_ge1 (by linarith only [hWmc_ge2]))
          (Real.one_le_exp (by positivity))
      have h3 : L_tot ^ (2 : ℕ) ≤ (B200 * W_mc * Real.exp (480 * G)) * L_tot ^ (2 : ℕ) :=
        le_mul_of_one_le_left (sq_nonneg L_tot) hrest
      have h4 := le_mul_of_one_le_right
        (mul_nonneg (by linarith only [hrest] : 0 ≤ B200 * W_mc * Real.exp (480 * G)) (sq_nonneg L_tot))
        (one_le_pow₀ (by linarith only [hUH_ge3] : 1 ≤ U_H) : 1 ≤ U_H ^ (3 : ℕ))
      exact le_trans h1 (le_trans h2 (le_trans h3 h4))
    by_cases h2z : 2 ∣ z
    · have hdecomp := bridge_log_z_decomp_even_m125 (S_small := S_small) (D := D) (N := N) hz
      have hPbr_eq : P_br = ((∑ p ∈ coneRemPrimes S_small D N (z.factorization 2) z, p : ℕ) : ℝ) := by
        dsimp only [P_br, bridgePrimeSum]; simp only [h2z, ↓reduceIte]
      have hcone_bd : ∑ p ∈ conePrimes S_small D N (z.factorization 2) z, (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
          4 * L_cn * F_unit := by
        have hterm : ∀ p ∈ conePrimes S_small D N (z.factorization 2) z,
            (z.factorization p : ℝ) * Real.log (p : ℝ) ≤ ((N : ℝ) * (z.factorization 2 : ℝ) / (D : ℝ)) * Real.log (p : ℝ) := fun p hp => by
          rcases (Finset.mem_filter.mp hp).2.2 with ⟨_, j, _, hjN, hmul⟩
          have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
          have hmul_r : (D : ℝ) * (z.factorization p : ℝ) = (j : ℝ) * (z.factorization 2 : ℝ) := by exact_mod_cast hmul
          have hv : (z.factorization p : ℝ) ≤ (N : ℝ) * (z.factorization 2 : ℝ) / (D : ℝ) := by
            rw [le_div_iff₀ hD_pos, mul_comm _ (D : ℝ), hmul_r]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right hv (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le))
        have hrad_sum : ∑ p ∈ conePrimes S_small D N (z.factorization 2) z, Real.log (p : ℝ) ≤ Real.log ((rad z : ℝ) + 2) := by
          calc ∑ p ∈ conePrimes S_small D N (z.factorization 2) z, Real.log (p : ℝ)
              ≤ ∑ p ∈ z.primeFactors, Real.log (p : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log (p : ℝ)) (Finset.filter_subset _ _) fun p hp _ =>
                  Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
            _ = Real.log (rad z : ℝ) := by
                unfold rad; rw [Nat.cast_prod, Real.log_prod]
                intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
            _ ≤ Real.log ((rad z : ℝ) + 2) := by
                have hpos : (0 : ℝ) < (rad z : ℝ) := by
                  unfold rad; exact_mod_cast Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
                exact Real.log_le_log hpos (by linarith)
        have hsum1 : ∑ p ∈ conePrimes S_small D N (z.factorization 2) z, (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
            ((N : ℝ) * (z.factorization 2 : ℝ) / (D : ℝ)) * Real.log ((rad z : ℝ) + 2) := by
          calc ∑ p ∈ conePrimes S_small D N (z.factorization 2) z, (z.factorization p : ℝ) * Real.log (p : ℝ)
              ≤ ∑ p ∈ conePrimes S_small D N (z.factorization 2) z, ((N : ℝ) * (z.factorization 2 : ℝ) / (D : ℝ)) * Real.log (p : ℝ) :=
                Finset.sum_le_sum hterm
            _ = ((N : ℝ) * (z.factorization 2 : ℝ) / (D : ℝ)) * ∑ p ∈ conePrimes S_small D N (z.factorization 2) z, Real.log (p : ℝ) := by
                rw [← Finset.mul_sum]
            _ ≤ ((N : ℝ) * (z.factorization 2 : ℝ) / (D : ℝ)) * Real.log ((rad z : ℝ) + 2) :=
                mul_le_mul_of_nonneg_left hrad_sum (by positivity)
        have hpad2 := hpad_bound 2 Nat.prime_two h2z (by push_cast; linarith only [hPtot_ge3])
        have hv2_le : (z.factorization 2 : ℝ) ≤ 4 * F_unit := by
          rw [Nat.cast_ofNat] at hpad2
          have hh := mul_le_mul_of_nonneg_left log_two_ge_half_m125 (Nat.cast_nonneg (α := ℝ) (z.factorization 2))
          linarith only [hpad2, hh]
        have hN_le : (N : ℝ) * Real.log ((rad z : ℝ) + 2) ≤ L_cn := by dsimp only [L_cn]; linarith
        have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        have hdiv_le : (z.factorization 2 : ℝ) / (D : ℝ) ≤ 4 * F_unit :=
          le_trans (div_le_self (Nat.cast_nonneg _) hD1) hv2_le
        have hre : ((N : ℝ) * (z.factorization 2 : ℝ) / (D : ℝ)) * Real.log ((rad z : ℝ) + 2) =
            ((N : ℝ) * Real.log ((rad z : ℝ) + 2)) * ((z.factorization 2 : ℝ) / (D : ℝ)) := by ring
        have hm := mul_le_mul hN_le hdiv_le (by positivity) (by linarith only [hLcn_ge2])
        have hre2 : L_cn * (4 * F_unit) = 4 * L_cn * F_unit := by ring
        linarith only [hsum1, hre, hm, hre2]
      have hrem_bd : ∑ p ∈ coneRemPrimes S_small D N (z.factorization 2) z, (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
          P_br * F_unit := by
        have hterm : ∀ p ∈ coneRemPrimes S_small D N (z.factorization 2) z,
            (z.factorization p : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ) * F_unit := fun p hp => by
          have hpf := (Finset.mem_filter.mp hp).1
          have hp_le_sum : p ≤ ∑ q ∈ coneRemPrimes S_small D N (z.factorization 2) z, q :=
            Finset.single_le_sum (f := fun q : ℕ => q) (fun _ _ => Nat.zero_le _) hp
          have hp_le_Ptot : (p : ℝ) ≤ P_tot := by
            have : (p : ℝ) ≤ P_br := by rw [hPbr_eq]; exact_mod_cast hp_le_sum
            dsimp only [P_tot]; linarith only [this, hLcn_ge2]
          exact hpad_bound p (Nat.prime_of_mem_primeFactors hpf) (Nat.dvd_of_mem_primeFactors hpf) hp_le_Ptot
        calc ∑ p ∈ coneRemPrimes S_small D N (z.factorization 2) z, (z.factorization p : ℝ) * Real.log (p : ℝ)
            ≤ ∑ p ∈ coneRemPrimes S_small D N (z.factorization 2) z, (p : ℝ) * F_unit := Finset.sum_le_sum hterm
          _ = (∑ p ∈ coneRemPrimes S_small D N (z.factorization 2) z, (p : ℝ)) * F_unit := by rw [← Finset.sum_mul]
          _ = P_br * F_unit := by rw [hPbr_eq, Nat.cast_sum]
      linarith only [hdecomp, hLz_le, hcone_bd, hrem_bd]
    · have hdecomp := bridge_log_z_decomp_odd_m125 (S_small := S_small) hz
      have hPbr_eq : P_br = ((∑ p ∈ z.primeFactors.filter (· ∉ S_small), p : ℕ) : ℝ) := by
        dsimp only [P_br, bridgePrimeSum]; simp only [h2z, ↓reduceIte]
      have hrem_bd : ∑ p ∈ z.primeFactors.filter (· ∉ S_small), (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
          P_br * F_unit := by
        have hterm : ∀ p ∈ z.primeFactors.filter (· ∉ S_small),
            (z.factorization p : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ) * F_unit := fun p hp => by
          have hpf := (Finset.mem_filter.mp hp).1
          have hp_le_sum : p ≤ ∑ q ∈ z.primeFactors.filter (· ∉ S_small), q :=
            Finset.single_le_sum (f := fun q : ℕ => q) (fun _ _ => Nat.zero_le _) hp
          have hp_le_Ptot : (p : ℝ) ≤ P_tot := by
            have : (p : ℝ) ≤ P_br := by rw [hPbr_eq]; exact_mod_cast hp_le_sum
            dsimp only [P_tot]; linarith only [this, hLcn_ge2]
          exact hpad_bound p (Nat.prime_of_mem_primeFactors hpf) (Nat.dvd_of_mem_primeFactors hpf) hp_le_Ptot
        calc ∑ p ∈ z.primeFactors.filter (· ∉ S_small), (z.factorization p : ℝ) * Real.log (p : ℝ)
            ≤ ∑ p ∈ z.primeFactors.filter (· ∉ S_small), (p : ℝ) * F_unit := Finset.sum_le_sum hterm
          _ = (∑ p ∈ z.primeFactors.filter (· ∉ S_small), (p : ℝ)) * F_unit := by rw [← Finset.sum_mul]
          _ = P_br * F_unit := by rw [hPbr_eq, Nat.cast_sum]
      have h4_nn : 0 ≤ 4 * L_cn * F_unit := mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hLcn_ge2])) (by linarith only [hFunit_ge1])
      linarith only [hdecomp, hLz_le, hrem_bd, h4_nn]
  -- Bound `Real.log (M_val : ℝ) ≤ (2 + 4 * L_cn + P_br) * F_unit`!
  have hlogM_bd : Real.log (M_val : ℝ) ≤ (2 + 4 * L_cn + P_br) * F_unit := by
    rcases hrel with hsum | hdiff
    · have hMeq : M_val = z := by dsimp only [M_val]; omega
      rw [hMeq]; linarith only [hlogz_bd, hFunit_ge1]
    · have hMeq : M_val = y := by dsimp only [M_val]; omega
      rw [hMeq]
      have hgap := c_exp_arch_gap_valEntropy_multiCone_subexp (S_small := S_small) (D := D) (N := N) (e := e)
        (R_rem := R_rem) (M_sm := M_sm) (R := R) (E_val := E_val)
        hD hx hz hcop_xz hdiff le_rfl le_rfl le_rfl le_rfl
      dsimp only at hgap
      rw [← hB200_eq] at hgap
      have hL2 : (L_sm + L_rem) ^ (2 : ℕ) ≤ L_tot ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by linarith only [hLsm_ge1, hLrem_nn]) (by dsimp only [L_tot]; linarith only [hLz_ge1]) 2
      have hlogL : Real.log (L_sm + L_rem + 2) ≤ Real.log (L_tot + 2) :=
        Real.log_le_log (by linarith only [hLsm_ge1, hLrem_nn]) (by dsimp only [L_tot]; linarith only [hLz_ge1])
      have hU3 : (Real.log ((D : ℝ) + 2) + Real.log (L_sm + L_rem + 2) +
          Real.log (W_mc + 2) + Real.log (max 2 (Real.log (y : ℝ)) + 2) + 2) ^ (3 : ℕ) ≤ U_H ^ (3 : ℕ) := by
        have hHy : max 2 (Real.log (y : ℝ)) = H := by dsimp only [H]; rw [hMeq]
        rw [hHy]
        refine pow_le_pow_left₀ ?_ (by
          have a0 : 0 ≤ Real.log (P_tot + 2) := Real.log_nonneg (by linarith only [hPtot_ge3])
          dsimp only [U_H, C₂]; linarith only [hlogL, a0]) 3
        have a1 : 0 ≤ Real.log (L_sm + L_rem + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hLrem_nn])
        have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
        linarith only [hLD_ge1, a1, a2, hlogH_nn]
      have hpre_nn : 0 ≤ B200 * W_mc * Real.exp (480 * G) :=
        mul_nonneg (mul_nonneg hB200_pos.le (by linarith only [hWmc_ge2])) (Real.exp_pos _).le
      have hm1 := mul_le_mul_of_nonneg_left hL2 hpre_nn
      have hm2 := mul_le_mul hm1 hU3 (pow_nonneg (by
        have a1 : 0 ≤ Real.log (L_sm + L_rem + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hLrem_nn])
        have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
        have a3 : 0 ≤ Real.log (max 2 (Real.log (y : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (y : ℝ))])
        linarith only [hLD_ge1, a1, a2, a3]) 3) (mul_nonneg hpre_nn (sq_nonneg L_tot))
      have hgap_F : Real.log (y : ℝ) - Real.log (z : ℝ) ≤ F_unit := le_trans hgap hm2
      linarith only [hgap_F, hlogz_bd]
  -- Bootstrap `H ≤ A_0 * (log(1 * H + 2) + C₂)^3`!
  set A_0 : ℝ := 10 * B200 * P_tot * W_mc * Real.exp (480 * G) * L_tot ^ (2 : ℕ)
  have hA0_ge2 : 2 ≤ A_0 := by
    have h1 : 1 ≤ B200 * P_tot * W_mc * Real.exp (480 * G) * L_tot ^ (2 : ℕ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hB200_ge1 (by linarith only [hPtot_ge3]))
        (by linarith only [hWmc_ge2])) (Real.one_le_exp (by positivity))) (one_le_pow₀ (by linarith only [hLtot_ge2]))
    have hA : A_0 = 10 * (B200 * P_tot * W_mc * Real.exp (480 * G) * L_tot ^ (2 : ℕ)) := by dsimp only [A_0]; ring
    rw [hA]; linarith only [h1]
  have hH_bd : H ≤ A_0 * (Real.log (1 * H + 2) + C₂) ^ (3 : ℕ) := by
    rw [one_mul]
    have h24 : 2 + 4 * L_cn + P_br ≤ 10 * P_tot := by dsimp only [P_tot]; linarith only [hLcn_ge2, hPbr_nn]
    have h1 := le_trans hlogM_bd (mul_le_mul_of_nonneg_right h24 (by linarith only [hFunit_ge1]))
    have hre : 10 * P_tot * F_unit = A_0 * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by dsimp only [A_0, F_unit, U_H]; ring
    rw [hre] at h1
    have h2 : 2 ≤ A_0 * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by
      have hU1 : 1 ≤ (Real.log (H + 2) + C₂) ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hUH_ge3])
      exact le_trans hA0_ge2 (le_mul_of_one_le_right (by linarith only [hA0_ge2]) hU1)
    exact max_le h2 h1
  have hboot := universal_log_cube_bootstrap_m125 (by linarith only [hA0_ge2]) le_rfl (by linarith only [hC₂_ge3]) hH_bd
  -- Bound `Real.log (1 * A_0 + 2) + C₂ ≤ 250 * (1 + G) * C₂`!
  have hlogA0 : Real.log (1 * A_0 + 2) ≤ 480 * G + Real.log (P_tot + 2) + Real.log (W_mc + 2) + 2 * Real.log (L_tot + 2) + 210 := by
    rw [one_mul]
    have harg : A_0 + 2 ≤ 16 * B200 * Real.exp (480 * G) * (P_tot + 2) * (W_mc + 2) * (L_tot + 2) ^ (2 : ℕ) := by
      have hL2 : L_tot ^ (2 : ℕ) ≤ (L_tot + 2) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hLtot_ge2]) (by linarith) 2
      have hPW : P_tot * W_mc ≤ (P_tot + 2) * (W_mc + 2) :=
        mul_le_mul (by linarith) (by linarith) (by linarith only [hWmc_ge2]) (by linarith only [hPtot_ge3])
      have hPWL : P_tot * W_mc * L_tot ^ (2 : ℕ) ≤ (P_tot + 2) * (W_mc + 2) * (L_tot + 2) ^ (2 : ℕ) :=
        mul_le_mul hPW hL2 (sq_nonneg L_tot) (mul_nonneg (by linarith only [hPtot_ge3]) (by linarith only [hWmc_ge2]))
      have hpre_ge1 : 1 ≤ B200 * Real.exp (480 * G) :=
        one_le_mul_of_one_le_of_one_le hB200_ge1 (Real.one_le_exp (by positivity))
      have hrest_ge1 : 1 ≤ (P_tot + 2) * (W_mc + 2) * (L_tot + 2) ^ (2 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith only [hPtot_ge3]) (by linarith only [hWmc_ge2]))
          (one_le_pow₀ (by linarith only [hLtot_ge2]))
      have hm := mul_le_mul_of_nonneg_left hPWL (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) (by linarith only [hpre_ge1] : (0 : ℝ) ≤ B200 * Real.exp (480 * G)))
      have hre1 : A_0 = 10 * (B200 * Real.exp (480 * G)) * (P_tot * W_mc * L_tot ^ (2 : ℕ)) := by dsimp only [A_0]; ring
      have hre2 : 16 * B200 * Real.exp (480 * G) * (P_tot + 2) * (W_mc + 2) * (L_tot + 2) ^ (2 : ℕ) =
          16 * (B200 * Real.exp (480 * G)) * ((P_tot + 2) * (W_mc + 2) * (L_tot + 2) ^ (2 : ℕ)) := by ring
      rw [hre1, hre2]
      have hprod_ge1 : 1 ≤ (B200 * Real.exp (480 * G)) * ((P_tot + 2) * (W_mc + 2) * (L_tot + 2) ^ (2 : ℕ)) :=
        one_le_mul_of_one_le_of_one_le hpre_ge1 hrest_ge1
      linarith only [hm, hprod_ge1]
    have hlog := Real.log_le_log (by linarith only [hA0_ge2]) harg
    have hP2 : (0 : ℝ) < P_tot + 2 := by linarith only [hPtot_ge3]
    have hW2 : (0 : ℝ) < W_mc + 2 := by linarith only [hWmc_ge2]
    have hL2p : (0 : ℝ) < (L_tot + 2) ^ (2 : ℕ) := pow_pos (by linarith only [hLtot_ge2]) 2
    have q1 : (0 : ℝ) < 16 * B200 := mul_pos (by norm_num) hB200_pos
    have q2 : (0 : ℝ) < 16 * B200 * Real.exp (480 * G) := mul_pos q1 (Real.exp_pos _)
    have q3 : (0 : ℝ) < 16 * B200 * Real.exp (480 * G) * (P_tot + 2) := mul_pos q2 hP2
    have q4 : (0 : ℝ) < 16 * B200 * Real.exp (480 * G) * (P_tot + 2) * (W_mc + 2) := mul_pos q3 hW2
    rw [Real.log_mul q4.ne' hL2p.ne', Real.log_mul q3.ne' hW2.ne', Real.log_mul q2.ne' hP2.ne',
        Real.log_mul q1.ne' (Real.exp_pos _).ne', Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) hB200_pos.ne',
        Real.log_pow, Real.log_exp] at hlog
    push_cast at hlog
    have hlog16 : Real.log (16 : ℝ) ≤ 4 := by
      have h1 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h1, Real.log_pow]; push_cast; linarith only [log_two_le_one_m125]
    linarith only [hlog, hlog16, hlogB200]
  have hUC_le : Real.log (1 * A_0 + 2) + C₂ ≤ 250 * (1 + G) * C₂ := by
    have a1 : 0 ≤ Real.log (P_tot + 2) := Real.log_nonneg (by linarith only [hPtot_ge3])
    have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have a3 : 0 ≤ Real.log (L_tot + 2) := Real.log_nonneg (by linarith only [hLtot_ge2])
    have hsum : Real.log (1 * A_0 + 2) + C₂ ≤ 3 * C₂ + (480 * G + 210) := by
      dsimp only [C₂]; linarith only [hlogA0, hLD_ge1, a1, a2, a3]
    have hGC : 0 ≤ G * (C₂ - 3) := mul_nonneg hG_nn (by linarith only [hC₂_ge3])
    linarith only [hsum, hC₂_ge3, hG_nn, hGC]
  have hUC_nn : 0 ≤ Real.log (1 * A_0 + 2) + C₂ := by
    have := Real.log_nonneg (by linarith only [hA0_ge2] : 1 ≤ 1 * A_0 + 2); linarith only [this, hC₂_ge3]
  have hUC3 : (Real.log (1 * A_0 + 2) + C₂) ^ (3 : ℕ) ≤ (250 : ℝ) ^ (3 : ℕ) * 6 * Real.exp G * C₂ ^ (3 : ℕ) := by
    have h1 := pow_le_pow_left₀ hUC_nn hUC_le 3
    rw [mul_pow, mul_pow] at h1
    have h2 := one_add_cube_le_six_exp_m125 hG_nn
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (250 : ℝ) ^ (3 : ℕ)))
      (pow_nonneg (by linarith only [hC₂_ge3] : 0 ≤ C₂) 3)
    have hre : ∀ (a b c : ℝ), a * (6 * b) * c = a * 6 * b * c := fun _ _ _ => by ring
    rw [hre] at hm
    exact le_trans h1 hm
  have hfin := le_trans hlogM_le_H (le_trans hboot (mul_le_mul_of_nonneg_left hUC3 (mul_nonneg (by positivity) (by linarith only [hA0_ge2]))))
  have hexp_le : Real.exp (480 * G) * Real.exp G ≤ Real.exp (500 * G) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hG_nn])
  have hre_fin : (2 : ℝ) ^ (20 : ℕ) * A_0 * ((250 : ℝ) ^ (3 : ℕ) * 6 * Real.exp G * C₂ ^ (3 : ℕ)) =
      C₀ * P_tot * W_mc * (Real.exp (480 * G) * Real.exp G) * L_tot ^ (2 : ℕ) * C₂ ^ (3 : ℕ) := by
    rw [hC₀_eq]; dsimp only [A_0]; ring
  rw [hre_fin] at hfin
  have hmono : C₀ * P_tot * W_mc * (Real.exp (480 * G) * Real.exp G) * L_tot ^ (2 : ℕ) * C₂ ^ (3 : ℕ) ≤
      C₀ * P_tot * W_mc * Real.exp (500 * G) * L_tot ^ (2 : ℕ) * C₂ ^ (3 : ℕ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (mul_nonneg hC₀_pos.le (by linarith only [hPtot_ge3])) (by linarith only [hWmc_ge2])))
      (sq_nonneg L_tot)) (pow_nonneg (by linarith only [hC₂_ge3]) 3)
  exact le_trans hfin hmono

set_option maxHeartbeats 1200000 in
/-- **주정리 125.7 (`unconditional_polylog_squarefree_coeff_multi_power_fermat_catalan`)**:
**임의의 거대 무제곱 계수 $u_{\mathrm{sq}}, v_{\mathrm{sq}}$ ($\omega \to \infty$!)가 붙은 일반화 다중-거듭제곱 Fermat–Catalan 순수 다항로그 정리!**
방정식
$$A_0 \cdot u_{\mathrm{sq}} \cdot \prod_{i=1}^{K_1} x_i^{p_i} \;+\; B_0 \cdot v_{\mathrm{sq}} \cdot \prod_{j=1}^{K_2} y_j^{q_j} \;=\; C_0 \cdot z_0^r \qquad (2 \mid z_0,\, \gcd(C_0, z_0) = 1)$$
에 대해, $u_{\mathrm{sq}}, v_{\mathrm{sq}}$가 **임의의 거대 무제곱 정수**여도 잔여 부치 엔트로피 $E_{\mathrm{val}} = 0$ 및 교량합 $P_{\mathrm{br}} = 0$이 되어
**지수항이 완전히 0인 순수 다항로그 상계**를 얻는다! -/
theorem unconditional_polylog_squarefree_coeff_multi_power_fermat_catalan :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (K₁ K₂ A₀ B₀ C₀c u_sq v_sq z₀ r N : ℕ)
        (x_b : Fin K₁ → ℕ) (p_e : Fin K₁ → ℕ)
        (y_b : Fin K₂ → ℕ) (q_e : Fin K₂ → ℕ),
        1 ≤ A₀ → 1 ≤ B₀ → 1 ≤ C₀c → 1 ≤ u_sq → 1 ≤ v_sq → 2 ∣ z₀ → 1 ≤ z₀ → 1 ≤ r →
        Squarefree u_sq → Squarefree v_sq →
        A₀.Coprime (u_sq * ∏ i : Fin K₁, x_b i) →
        B₀.Coprime (v_sq * ∏ j : Fin K₂, y_b j) →
        u_sq.Coprime (∏ i : Fin K₁, x_b i) →
        v_sq.Coprime (∏ j : Fin K₂, y_b j) →
        C₀c.Coprime z₀ →
        (∀ i : Fin K₁, 1 ≤ x_b i ∧ 1 ≤ p_e i) →
        (∀ j : Fin K₂, 1 ≤ y_b j ∧ 1 ≤ q_e j) →
        (∀ i₁ i₂ : Fin K₁, i₁ ≠ i₂ → (x_b i₁).Coprime (x_b i₂)) →
        (∀ j₁ j₂ : Fin K₂, j₁ ≠ j₂ → (y_b j₁).Coprime (y_b j₂)) →
        (∀ i : Fin K₁, ∀ q, (x_b i).factorization q ≤ N) →
        (∀ j : Fin K₂, ∀ q, (y_b j).factorization q ≤ N) →
        (∀ q, z₀.factorization q ≤ N) →
        let x : ℕ := A₀ * u_sq * ∏ i : Fin K₁, (x_b i) ^ (p_e i)
        let y : ℕ := B₀ * v_sq * ∏ j : Fin K₂, (y_b j) ^ (q_e j)
        let z : ℕ := C₀c * z₀ ^ r
        x.Coprime y → x + y = z →
        let D : ℕ := z₀.factorization 2
        let R : ℕ := rad (x * y)
        let W_mc : ℝ := multiConeWeight (K₁ + K₂) N R
        let L_cn : ℝ := (N : ℝ) * Real.log ((rad z : ℝ) + 2) + 2
        let L_abc : ℝ := Real.log ((A₀ * B₀ * C₀c : ℝ) + 2)
        let L_sq : ℝ := Real.log ((u_sq * v_sq : ℝ) + 2)
        Real.log (z : ℝ) ≤
          C₀ * (1 + L_cn) * W_mc *
            (2 * L_abc + L_sq) ^ (2 : ℕ) *
            (Real.log (1 + L_cn + 2) + Real.log ((D : ℝ) + 2) +
              Real.log (W_mc + 2) + Real.log (2 * L_abc + L_sq + 2) + 2) ^ (3 : ℕ) := by
  obtain ⟨C₀, hC₀_pos, hmain⟩ := unconditional_archimedean_bridge_valEntropy_multiCone_subexp_abc
  refine ⟨C₀, hC₀_pos, fun K₁ K₂ A₀ B₀ C₀c u_sq v_sq z₀ r N x_b p_e y_b q_e
    hA₀ hB₀ hC₀c husq hvsq h2z₀ hz₀ hr hsf_u hsf_v hcop_A hcop_B hcop_u hcop_v hcop_Cz hxb hyb hcop_x hcop_y hNx hNy hNz => ?_⟩
  intro x y z hcop_xy hsum D R W_mc L_cn L_abc L_sq
  have hD_pos : 1 ≤ D := by
    have hne : z₀.factorization 2 ≠ 0 :=
      Finsupp.mem_support_iff.mp (Nat.support_factorization z₀ ▸ Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2z₀, by omega⟩)
    dsimp only [D]; omega
  have hpx_pos : 1 ≤ ∏ i : Fin K₁, (x_b i) ^ (p_e i) :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun i _ => pow_pos (by have := (hxb i).1; omega) _).ne'
  have hpy_pos : 1 ≤ ∏ j : Fin K₂, (y_b j) ^ (q_e j) :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun j _ => pow_pos (by have := (hyb j).1; omega) _).ne'
  have hx_pos : 1 ≤ x := Nat.mul_pos (Nat.mul_pos hA₀ husq) hpx_pos
  have hy_pos : 1 ≤ y := Nat.mul_pos (Nat.mul_pos hB₀ hvsq) hpy_pos
  have hz_pos : 1 ≤ z := Nat.mul_pos hC₀c (pow_pos hz₀ r)
  have hcop_xz : x.Coprime z := by rw [← hsum]; exact Nat.coprime_self_add_right.mpr hcop_xy
  have hcop_yz : y.Coprime z := by rw [← hsum, add_comm]; exact Nat.coprime_self_add_right.mpr hcop_xy.symm
  set S_small : Finset ℕ := (A₀ * B₀ * C₀c).primeFactors
  set e_vec : Fin (K₁ + K₂) → ℕ := Fin.addCases (fun i => D * p_e i) (fun j => D * q_e j)
  -- Helper 1: `bridgePrimeSum S_small D N z = 0`!
  have h2z : 2 ∣ z := dvd_mul_of_dvd_right (dvd_pow h2z₀ (by omega : r ≠ 0)) C₀c
  have hPbr_zero : bridgePrimeSum S_small D N z = 0 := by
    unfold bridgePrimeSum; simp only [h2z, ↓reduceIte]
    refine Finset.sum_eq_zero fun p hp => ?_
    exfalso
    have hp_filt := Finset.mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hp_filt.1
    have hp_not_sm : p ∉ S_small := hp_filt.2.1
    have hp_not_C0 : ¬ p ∣ C₀c := fun h => hp_not_sm (Nat.mem_primeFactors.mpr
      ⟨hpr, dvd_mul_of_dvd_right h (A₀ * B₀), by positivity⟩)
    have h2_not_C0 : ¬ 2 ∣ C₀c := fun h => Nat.prime_two.not_dvd_one (hcop_Cz ▸ Nat.dvd_gcd h h2z₀)
    have hvz_p : z.factorization p = r * z₀.factorization p := by
      dsimp only [z]
      rw [Nat.factorization_mul (by omega) (pow_ne_zero r (by omega)), Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hp_not_C0, zero_add, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hvz_2 : z.factorization 2 = r * D := by
      dsimp only [z, D]
      rw [Nat.factorization_mul (by omega) (pow_ne_zero r (by omega)), Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd h2_not_C0, zero_add, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hp_dvd_z0 : p ∣ z₀ := by
      have hpz : p ∣ C₀c * z₀ ^ r := Nat.dvd_of_mem_primeFactors hp_filt.1
      exact hpr.dvd_of_dvd_pow ((hpr.dvd_mul.mp hpz).resolve_left hp_not_C0)
    have hvz0_ge1 : 1 ≤ z₀.factorization p := by
      have hne : z₀.factorization p ≠ 0 :=
        Finsupp.mem_support_iff.mp (Nat.support_factorization z₀ ▸ Nat.mem_primeFactors.mpr ⟨hpr, hp_dvd_z0, by omega⟩)
      omega
    apply hp_filt.2.2
    refine ⟨by rw [hvz_2]; exact Nat.mul_pos hr hD_pos, z₀.factorization p, hvz0_ge1, hNz p, ?_⟩
    rw [hvz_p, hvz_2]; ring
  -- Helper 2: Every `p ∈ multiConeRemPrimes S_small D N e_vec (x * y)` divides `u_sq * v_sq` cleanly with valuation `1`!
  have hrem_sqfree : ∀ p ∈ multiConeRemPrimes S_small D N e_vec (x * y),
      p ∣ u_sq * v_sq ∧ (x * y).factorization p = 1 := fun p hp => by
    have hp_filt := Finset.mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hp_filt.1
    have hp_not_sm : p ∉ S_small := hp_filt.2.1
    have hp_not_A0 : ¬ p ∣ A₀ := fun h => hp_not_sm (Nat.mem_primeFactors.mpr
      ⟨hpr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h B₀) C₀c, by positivity⟩)
    have hp_not_B0 : ¬ p ∣ B₀ := fun h => hp_not_sm (Nat.mem_primeFactors.mpr
      ⟨hpr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h A₀) C₀c, by positivity⟩)
    have hp_xy : p ∣ x * y := Nat.dvd_of_mem_primeFactors hp_filt.1
    rcases hpr.dvd_mul.mp hp_xy with hpx | hpy
    · have hp_not_y : ¬ p ∣ y := fun h => hpr.not_dvd_one (hcop_xy ▸ Nat.dvd_gcd hpx h)
      have hv_xy : (x * y).factorization p = x.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hp_not_y, add_zero]
      have hp_not_prod : ¬ p ∣ ∏ i : Fin K₁, (x_b i) ^ (p_e i) := fun hprod => by
        obtain ⟨i₀, _, hi₀⟩ := nat_prime_dvd_finset_prod_m125 hpr hprod
        have hp_xi0 : p ∣ x_b i₀ := hpr.dvd_of_dvd_pow hi₀
        have hp_not_usq : ¬ p ∣ u_sq := fun hu =>
          hpr.not_dvd_one (hcop_u ▸ Nat.dvd_gcd hu (dvd_trans hp_xi0 (Finset.dvd_prod_of_mem x_b (Finset.mem_univ i₀))))
        have hv_x : x.factorization p = p_e i₀ * (x_b i₀).factorization p := by
          dsimp only [x]
          rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
              Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd hp_not_A0, Nat.factorization_eq_zero_of_not_dvd hp_not_usq,
              zero_add, zero_add, Nat.factorization_prod (fun i _ => pow_ne_zero _ (by have := (hxb i).1; omega)),
              finsupp_sum_apply_m125]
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
        have he_eq : e_vec (Fin.castAdd K₂ i₀) = D * p_e i₀ := by
          exact Fin.addCases_left (motive := fun _ => ℕ) i₀
        apply hp_filt.2.2
        refine ⟨Fin.castAdd K₂ i₀, ?_, (x_b i₀).factorization p, hxi_ge1, hNx i₀ p, ?_⟩
        · have h1 := (hxb i₀).2
          rw [he_eq]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        · rw [hv_xy, hv_x, he_eq]; ring
      have hp_usq : p ∣ u_sq := by
        dsimp only [x] at hpx
        exact ((hpr.dvd_mul.mp ((hpr.dvd_mul.mp hpx).resolve_right hp_not_prod)).resolve_left hp_not_A0)
      have hv_usq : u_sq.factorization p = 1 := by
        have hle : u_sq.factorization p ≤ 1 := by
          by_contra hgt; push Not at hgt
          have hsq : p * p ∣ u_sq := by
            have h := Nat.ordProj_dvd u_sq p
            exact dvd_trans (show p * p ∣ p ^ u_sq.factorization p by rw [← sq]; exact pow_dvd_pow p (by omega)) h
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
        obtain ⟨j₀, _, hj₀⟩ := nat_prime_dvd_finset_prod_m125 hpr hprod
        have hp_yj0 : p ∣ y_b j₀ := hpr.dvd_of_dvd_pow hj₀
        have hp_not_vsq : ¬ p ∣ v_sq := fun hv =>
          hpr.not_dvd_one (hcop_v ▸ Nat.dvd_gcd hv (dvd_trans hp_yj0 (Finset.dvd_prod_of_mem y_b (Finset.mem_univ j₀))))
        have hv_y : y.factorization p = q_e j₀ * (y_b j₀).factorization p := by
          dsimp only [y]
          rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
              Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd hp_not_B0, Nat.factorization_eq_zero_of_not_dvd hp_not_vsq,
              zero_add, zero_add, Nat.factorization_prod (fun j _ => pow_ne_zero _ (by have := (hyb j).1; omega)),
              finsupp_sum_apply_m125]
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
        have he_eq : e_vec (Fin.natAdd K₁ j₀) = D * q_e j₀ := by
          exact Fin.addCases_right (motive := fun _ => ℕ) j₀
        apply hp_filt.2.2
        refine ⟨Fin.natAdd K₁ j₀, ?_, (y_b j₀).factorization p, hyj_ge1, hNy j₀ p, ?_⟩
        · have h1 := (hyb j₀).2
          rw [he_eq]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        · rw [hv_xy, hv_y, he_eq]; ring
      have hp_vsq : p ∣ v_sq := by
        dsimp only [y] at hpy
        exact ((hpr.dvd_mul.mp ((hpr.dvd_mul.mp hpy).resolve_right hp_not_prod)).resolve_left hp_not_B0)
      have hv_vsq : v_sq.factorization p = 1 := by
        have hle : v_sq.factorization p ≤ 1 := by
          by_contra hgt; push Not at hgt
          have hsq : p * p ∣ v_sq := by
            have h := Nat.ordProj_dvd v_sq p
            exact dvd_trans (show p * p ∣ p ^ v_sq.factorization p by rw [← sq]; exact pow_dvd_pow p (by omega)) h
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
  -- Helper 3: `E_val = 0`, `R_rem ≤ u_sq * v_sq`, `M_sm ≤ A₀ * B₀ * C₀c`, `M_z ≤ A₀ * B₀ * C₀c`!
  have hEval_zero : multiConeValEntropy S_small D N e_vec (x * y) = 0 :=
    multiConeValEntropy_eq_zero_of_squarefree_rem fun p hp => (hrem_sqfree p hp).2.le
  have hRrem_le : multiConeRemRad S_small D N e_vec (x * y) ≤ u_sq * v_sq := by
    unfold multiConeRemRad
    have hsub : multiConeRemPrimes S_small D N e_vec (x * y) ⊆ (u_sq * v_sq).primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (hrem_sqfree p hp).1, by positivity⟩
    have hdvd : (∏ p ∈ multiConeRemPrimes S_small D N e_vec (x * y), p) ∣ (u_sq * v_sq) :=
      dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id hsub) (Nat.prod_primeFactors_dvd (u_sq * v_sq))
    exact Nat.le_of_dvd (by positivity) hdvd
  have hMsm_le : coneSmallPart S_small (x * y) ≤ A₀ * B₀ * C₀c := by
    have hdvd : coneSmallPart S_small (x * y) ∣ (A₀ * B₀) := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p k hpr hpk
      have hsub_pf : (coneSmallPart S_small (x * y)).primeFactors ⊆ (x * y).primeFactors.filter (· ∈ S_small) :=
        coneSmallPart_primeFactors_sub
      by_cases hk0 : k = 0
      · subst hk0; exact one_dvd _
      · have hp_dvd_sm : p ∣ coneSmallPart S_small (x * y) := dvd_trans (dvd_pow_self p hk0) hpk
        have hp_mem : p ∈ (x * y).primeFactors.filter (· ∈ S_small) :=
          hsub_pf (Nat.mem_primeFactors.mpr ⟨hpr, hp_dvd_sm, Nat.one_le_iff_ne_zero.mp (coneSmallPart_pos _ _)⟩)
        have hp_xy : p ∣ x * y := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp_mem).1
        have hp_abc : p ∣ A₀ * B₀ * C₀c := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp_mem).2
        have hpk_xy : p ^ k ∣ x * y := dvd_trans hpk (coneSmallPart_dvd (Nat.mul_pos hx_pos hy_pos))
        have hk_le_xy : k ≤ (x * y).factorization p := (hpr.pow_dvd_iff_le_factorization (Nat.mul_pos hx_pos hy_pos).ne').mp hpk_xy
        have hnot_C : ¬ p ∣ C₀c := fun hC => by
          have hpz : p ∣ z := dvd_mul_of_dvd_left hC (z₀ ^ r)
          exact hpr.not_dvd_one ((hcop_xz.mul_left hcop_yz) ▸ Nat.dvd_gcd hp_xy hpz)
        have hp_AB : p ∣ A₀ * B₀ := (hpr.dvd_mul.mp hp_abc).resolve_right hnot_C
        rcases hpr.dvd_mul.mp hp_AB with hpA | hpB
        · have hnot_y : ¬ p ∣ y := fun hy' => hpr.not_dvd_one (hcop_xy ▸ Nat.dvd_gcd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpA u_sq) _) hy')
          have hnot_usq : ¬ p ∣ u_sq := fun hu => hpr.not_dvd_one (hcop_A ▸ Nat.dvd_gcd hpA (dvd_mul_of_dvd_left hu _))
          have hnot_prod : ¬ p ∣ ∏ i : Fin K₁, (x_b i) ^ (p_e i) := fun hp' => by
            obtain ⟨i₀, _, hi₀⟩ := nat_prime_dvd_finset_prod_m125 hpr hp'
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
            obtain ⟨j₀, _, hj₀⟩ := nat_prime_dvd_finset_prod_m125 hpr hp'
            exact hpr.not_dvd_one (hcop_B ▸ Nat.dvd_gcd hpB (dvd_mul_of_dvd_right (dvd_trans (hpr.dvd_of_dvd_pow hj₀) (Finset.dvd_prod_of_mem y_b (Finset.mem_univ j₀))) v_sq))
          have hval : (x * y).factorization p = B₀.factorization p := by
            rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot_x, zero_add]
            dsimp only [y]
            rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
                Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
                Nat.factorization_eq_zero_of_not_dvd hnot_vsq, Nat.factorization_eq_zero_of_not_dvd hnot_prod, add_zero, add_zero]
          exact dvd_mul_of_dvd_right ((hpr.pow_dvd_iff_le_factorization (by omega)).mpr (hval ▸ hk_le_xy)) A₀
    exact Nat.le_of_dvd (by positivity) (dvd_mul_of_dvd_left hdvd C₀c)
  have hMz_le : coneSmallPart S_small z ≤ A₀ * B₀ * C₀c := by
    have hdvd : coneSmallPart S_small z ∣ C₀c := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p k hpr hpk
      by_cases hk0 : k = 0
      · subst hk0; exact one_dvd _
      · have hp_dvd_sm : p ∣ coneSmallPart S_small z := dvd_trans (dvd_pow_self p hk0) hpk
        have hp_mem : p ∈ z.primeFactors.filter (· ∈ S_small) :=
          coneSmallPart_primeFactors_sub (Nat.mem_primeFactors.mpr ⟨hpr, hp_dvd_sm, Nat.one_le_iff_ne_zero.mp (coneSmallPart_pos _ _)⟩)
        have hp_z : p ∣ z := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp_mem).1
        have hp_abc : p ∣ A₀ * B₀ * C₀c := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp_mem).2
        have hpk_z : p ^ k ∣ z := dvd_trans hpk (coneSmallPart_dvd hz_pos)
        have hk_le_z : k ≤ z.factorization p := (hpr.pow_dvd_iff_le_factorization (by omega)).mp hpk_z
        have hnot_A : ¬ p ∣ A₀ := fun hA => hpr.not_dvd_one (hcop_xz ▸ Nat.dvd_gcd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hA u_sq) _) hp_z)
        have hnot_B : ¬ p ∣ B₀ := fun hB => hpr.not_dvd_one (hcop_yz ▸ Nat.dvd_gcd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hB v_sq) _) hp_z)
        have hp_C : p ∣ C₀c := (hpr.dvd_mul.mp hp_abc).resolve_left (fun hAB => (hpr.dvd_mul.mp hAB).elim hnot_A hnot_B)
        have hnot_z0 : ¬ p ∣ z₀ ^ r := fun hz' => hpr.not_dvd_one (hcop_Cz ▸ Nat.dvd_gcd hp_C (hpr.dvd_of_dvd_pow hz'))
        have hval : z.factorization p = C₀c.factorization p := by
          dsimp only [z]
          rw [Nat.factorization_mul (by omega) (pow_ne_zero r (by omega)), Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd hnot_z0, add_zero]
        exact (hpr.pow_dvd_iff_le_factorization (by omega)).mpr (hval ▸ hk_le_z)
    exact Nat.le_of_dvd (by positivity) (dvd_mul_of_dvd_right hdvd (A₀ * B₀))
  -- Apply Theorem 125.6 and monotone-bound!
  have hspec := hmain D N (K₁ + K₂) x y z e_vec S_small hD_pos hx_pos hy_pos hz_pos hcop_xy hcop_xz hcop_yz (Or.inl hsum)
  dsimp only at hspec
  rw [hEval_zero, zero_mul, Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one, hPbr_zero, Nat.cast_zero, add_zero] at hspec
  have hmax_eq : max y z = z := max_eq_right (by omega)
  rw [hmax_eq] at hspec
  have hLsm_le : Real.log ((coneSmallPart S_small (x * y) : ℝ) + 2) ≤ L_abc :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : coneSmallPart S_small (x * y) + 2 ≤ A₀ * B₀ * C₀c + 2))
  have hLz_le : Real.log ((coneSmallPart S_small z : ℝ) + 2) ≤ L_abc :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : coneSmallPart S_small z + 2 ≤ A₀ * B₀ * C₀c + 2))
  have hLrem_le : Real.log ((multiConeRemRad S_small D N e_vec (x * y) : ℝ) + 2) ≤ L_sq :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : multiConeRemRad S_small D N e_vec (x * y) + 2 ≤ u_sq * v_sq + 2))
  have hLsum_le : Real.log ((coneSmallPart S_small (x * y) : ℝ) + 2) +
      Real.log ((multiConeRemRad S_small D N e_vec (x * y) : ℝ) + 2) +
      Real.log ((coneSmallPart S_small z : ℝ) + 2) ≤ 2 * L_abc + L_sq := by
    linarith only [hLsm_le, hLz_le, hLrem_le]
  have hLsum_nn : 0 ≤ Real.log ((coneSmallPart S_small (x * y) : ℝ) + 2) +
      Real.log ((multiConeRemRad S_small D N e_vec (x * y) : ℝ) + 2) +
      Real.log ((coneSmallPart S_small z : ℝ) + 2) := by
    have a1 := log_add_two_nonneg_m125 (Nat.cast_nonneg (coneSmallPart S_small (x * y)))
    have a2 := log_add_two_nonneg_m125 (Nat.cast_nonneg (multiConeRemRad S_small D N e_vec (x * y)))
    have a3 := log_add_two_nonneg_m125 (Nat.cast_nonneg (coneSmallPart S_small z))
    linarith only [a1, a2, a3]
  have hL2 : (Real.log ((coneSmallPart S_small (x * y) : ℝ) + 2) +
      Real.log ((multiConeRemRad S_small D N e_vec (x * y) : ℝ) + 2) +
      Real.log ((coneSmallPart S_small z : ℝ) + 2)) ^ (2 : ℕ) ≤ (2 * L_abc + L_sq) ^ (2 : ℕ) :=
    pow_le_pow_left₀ hLsum_nn hLsum_le 2
  have hlogL : Real.log (Real.log ((coneSmallPart S_small (x * y) : ℝ) + 2) +
      Real.log ((multiConeRemRad S_small D N e_vec (x * y) : ℝ) + 2) +
      Real.log ((coneSmallPart S_small z : ℝ) + 2) + 2) ≤ Real.log (2 * L_abc + L_sq + 2) :=
    Real.log_le_log (by linarith only [hLsum_nn]) (by linarith only [hLsum_le])
  have hLcn_ge2 : 2 ≤ L_cn := by
    have : 0 ≤ (N : ℝ) * Real.log ((rad z : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m125 (Nat.cast_nonneg _))
    dsimp only [L_cn]; linarith only [this]
  have hWmc_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two (K₁ + K₂) N R
  have hU_nn : 0 ≤ Real.log (1 + L_cn + 2) + Real.log ((D : ℝ) + 2) + Real.log (W_mc + 2) +
      Real.log (Real.log ((coneSmallPart S_small (x * y) : ℝ) + 2) +
        Real.log ((multiConeRemRad S_small D N e_vec (x * y) : ℝ) + 2) +
        Real.log ((coneSmallPart S_small z : ℝ) + 2) + 2) + 2 := by
    have a1 : 0 ≤ Real.log (1 + L_cn + 2) := Real.log_nonneg (by linarith only [hLcn_ge2])
    have a2 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m125 (Nat.cast_nonneg D)
    have a3 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have a4 : 0 ≤ Real.log (Real.log ((coneSmallPart S_small (x * y) : ℝ) + 2) +
        Real.log ((multiConeRemRad S_small D N e_vec (x * y) : ℝ) + 2) +
        Real.log ((coneSmallPart S_small z : ℝ) + 2) + 2) := Real.log_nonneg (by linarith only [hLsum_nn])
    linarith only [a1, a2, a3, a4]
  have hU3 : (Real.log (1 + L_cn + 2) + Real.log ((D : ℝ) + 2) + Real.log (W_mc + 2) +
      Real.log (Real.log ((coneSmallPart S_small (x * y) : ℝ) + 2) +
        Real.log ((multiConeRemRad S_small D N e_vec (x * y) : ℝ) + 2) +
        Real.log ((coneSmallPart S_small z : ℝ) + 2) + 2) + 2) ^ (3 : ℕ) ≤
      (Real.log (1 + L_cn + 2) + Real.log ((D : ℝ) + 2) + Real.log (W_mc + 2) +
        Real.log (2 * L_abc + L_sq + 2) + 2) ^ (3 : ℕ) :=
    pow_le_pow_left₀ hU_nn (by linarith only [hlogL]) 3
  have hpre_nn : 0 ≤ C₀ * (1 + L_cn) * W_mc :=
    mul_nonneg (mul_nonneg hC₀_pos.le (by linarith only [hLcn_ge2])) (by linarith only [hWmc_ge2])
  have hm1 := mul_le_mul_of_nonneg_left hL2 hpre_nn
  have hm2 := mul_le_mul hm1 hU3 (pow_nonneg hU_nn 3) (mul_nonneg hpre_nn (sq_nonneg (2 * L_abc + L_sq)))
  exact le_trans hspec hm2

set_option maxHeartbeats 1200000 in
/-- **주정리 125.8 (`unconditional_pasten_multiCone_valEntropy_asymmetric_subexp_abc`)**:
**Pasten (2024, *Inventiones*) + 다중-광선 유리원뿔 + 잔여 부치 엔트로피 엄격 강화 주정리!**
**모든** $D \ge 1, N, K$, **모든** $e : \mathrm{Fin}\,K \to \mathbb{N}$, **모든** $S_{\mathrm{small}}$, **모든** 서로소 $a + b = c$에 대해
(비대칭 가정 없이, `a`가 오른쪽 지수항에 전혀 들어가지 않는 형태!):
$$\log c \le 2 \log(a + 2) + C_0 \cdot W_{\mathrm{mc}} \cdot \exp\!\left(500 \sqrt{E_{\mathrm{val}}(b c) \cdot \log_2(R_{\mathrm{rem}}(b c) + 2)}\right) \cdot (L_{\mathrm{sm}} + L_{\mathrm{rem}})^2 \cdot (\log(D+2) + \log(W_{\mathrm{mc}}+2) + \log(L_{\mathrm{sm}} + L_{\mathrm{rem}} + 2) + 2)^3!$$
- Pasten (2024) 및 모듈 67의 $\log a$ 폭발 인자를 완전히 제거!
- $b c$의 원뿔 바깥 잔여 소인수가 모두 무제곱이면 $E_{\mathrm{val}}(b c) = 0 \implies$ **순수 다항로그!** -/
theorem unconditional_pasten_multiCone_valEntropy_asymmetric_subexp_abc :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (D N K a b c : ℕ) (e : Fin K → ℕ) (S_small : Finset ℕ),
        1 ≤ D → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let R_rem : ℕ := multiConeRemRad S_small D N e (b * c)
        let E_val : ℝ := multiConeValEntropy S_small D N e (b * c)
        let M_sm : ℕ := coneSmallPart S_small (b * c)
        let R : ℕ := rad (b * c)
        let L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
        let L_rem : ℝ := Real.log ((R_rem : ℝ) + 2)
        let W_mc : ℝ := multiConeWeight K N R
        Real.log (c : ℝ) ≤
          2 * Real.log ((a : ℝ) + 2) +
            C₀ * W_mc *
              Real.exp (500 * Real.sqrt (E_val * log2R ((R_rem : ℝ) + 2))) *
              (L_sm + L_rem) ^ (2 : ℕ) *
              (Real.log ((D : ℝ) + 2) + Real.log (W_mc + 2) +
                Real.log (L_sm + L_rem + 2) + 2) ^ (3 : ℕ) := by
  obtain ⟨B200, hB200_eq, hB200_ge1, hlogB200⟩ := exists_two_pow_200_m125
  have hB200_pos : 0 < B200 := by linarith only [hB200_ge1]
  obtain ⟨C₀, hC₀_eq⟩ : ∃ C₀ : ℝ, C₀ = (2 : ℝ) ^ (20 : ℕ) * 2 * B200 * (250 : ℝ) ^ (3 : ℕ) * 6 := ⟨_, rfl⟩
  have hC₀_pos : 0 < C₀ := by rw [hC₀_eq]; positivity
  refine ⟨C₀, hC₀_pos, fun D N K a b c e S_small hD ha hb hcop habc => ?_⟩
  intro R_rem E_val M_sm R L_sm L_rem W_mc
  have hE_nn : 0 ≤ E_val := multiConeValEntropy_nonneg S_small D N e (b * c)
  set G : ℝ := Real.sqrt (E_val * log2R ((R_rem : ℝ) + 2))
  have hG_nn : 0 ≤ G := Real.sqrt_nonneg _
  have hMsm_pos : 1 ≤ M_sm := coneSmallPart_pos S_small (b * c)
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hLrem_nn : 0 ≤ L_rem := log_add_two_nonneg_m125 (Nat.cast_nonneg R_rem)
  have hWmc_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N R
  have hLD_ge1 : 1 ≤ Real.log ((D : ℝ) + 2) :=
    le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ D + 2)))
  set C₂ : ℝ := Real.log ((D : ℝ) + 2) + Real.log (W_mc + 2) + Real.log (L_sm + L_rem + 2) + 2
  have hC₂_ge3 : 3 ≤ C₂ := by
    have a1 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have a2 : 0 ≤ Real.log (L_sm + L_rem + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hLrem_nn])
    dsimp only [C₂]; linarith only [hLD_ge1, a1, a2]
  have hrhs2_nn : 0 ≤ C₀ * W_mc * Real.exp (500 * G) * (L_sm + L_rem) ^ (2 : ℕ) * C₂ ^ (3 : ℕ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₀_pos.le (by linarith only [hWmc_ge2])) (Real.exp_pos _).le)
      (sq_nonneg (L_sm + L_rem))) (pow_nonneg (by linarith only [hC₂_ge3]) 3)
  by_cases hsmall : Real.log (c : ℝ) ≤ 2 * Real.log ((a : ℝ) + 2)
  · linarith only [hsmall, hrhs2_nn]
  push Not at hsmall
  have hloga_le : Real.log (a : ℝ) ≤ Real.log ((a : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hhalf_logc : Real.log (c : ℝ) ≤ 2 * (Real.log (c : ℝ) - Real.log (a : ℝ)) := by
    linarith only [hsmall, hloga_le]
  have hgap := c_exp_arch_gap_valEntropy_multiCone_subexp (S_small := S_small) (D := D) (N := N) (e := e)
    (R_rem := R_rem) (M_sm := M_sm) (R := R) (E_val := E_val)
    hD hb ha hcop.symm (by omega : b + a = c) le_rfl le_rfl le_rfl le_rfl
  dsimp only at hgap
  rw [← hB200_eq] at hgap
  set H : ℝ := max 2 (Real.log (c : ℝ))
  have hH_ge2 : 2 ≤ H := le_max_left 2 _
  have hlogc_le_H : Real.log (c : ℝ) ≤ H := le_max_right 2 _
  set A_0 : ℝ := 2 * B200 * W_mc * Real.exp (480 * G) * (L_sm + L_rem) ^ (2 : ℕ)
  have hA0_ge2 : 2 ≤ A_0 := by
    have h1 : 1 ≤ B200 * W_mc * Real.exp (480 * G) * (L_sm + L_rem) ^ (2 : ℕ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        hB200_ge1 (by linarith only [hWmc_ge2])) (Real.one_le_exp (by positivity)))
        (one_le_pow₀ (by linarith only [hLsm_ge1, hLrem_nn] : (1 : ℝ) ≤ L_sm + L_rem))
    have hA : A_0 = 2 * (B200 * W_mc * Real.exp (480 * G) * (L_sm + L_rem) ^ (2 : ℕ)) := by dsimp only [A_0]; ring
    rw [hA]; linarith only [h1]
  have hH_bd : H ≤ A_0 * (Real.log (1 * H + 2) + C₂) ^ (3 : ℕ) := by
    rw [one_mul]
    have hlogH_nn : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_ge2])
    have hU_eq : Real.log ((D : ℝ) + 2) + Real.log (L_sm + L_rem + 2) + Real.log (W_mc + 2) + Real.log (H + 2) + 2 =
        Real.log (H + 2) + C₂ := by dsimp only [C₂]; ring
    rw [hU_eq] at hgap
    have h2gap := mul_le_mul_of_nonneg_left hgap (by norm_num : (0 : ℝ) ≤ 2)
    have hre : 2 * (B200 * W_mc * Real.exp (480 * G) * (L_sm + L_rem) ^ (2 : ℕ) *
        (Real.log (H + 2) + C₂) ^ (3 : ℕ)) = A_0 * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by dsimp only [A_0]; ring
    rw [hre] at h2gap
    have hU1 : 1 ≤ (Real.log (H + 2) + C₂) ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hlogH_nn, hC₂_ge3])
    exact max_le (le_trans hA0_ge2 (le_mul_of_one_le_right (by linarith only [hA0_ge2]) hU1)) (le_trans hhalf_logc h2gap)
  have hboot := universal_log_cube_bootstrap_m125 (by linarith only [hA0_ge2]) le_rfl (by linarith only [hC₂_ge3]) hH_bd
  have hlogA0 : Real.log (1 * A_0 + 2) ≤ 480 * G + Real.log (W_mc + 2) + 2 * Real.log (L_sm + L_rem + 2) + 210 := by
    rw [one_mul]
    have harg : A_0 + 2 ≤ 4 * B200 * Real.exp (480 * G) * (W_mc + 2) * (L_sm + L_rem + 2) ^ (2 : ℕ) := by
      have hL2 : (L_sm + L_rem) ^ (2 : ℕ) ≤ (L_sm + L_rem + 2) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by linarith only [hLsm_ge1, hLrem_nn]) (by linarith) 2
      have hWL : W_mc * (L_sm + L_rem) ^ (2 : ℕ) ≤ (W_mc + 2) * (L_sm + L_rem + 2) ^ (2 : ℕ) :=
        mul_le_mul (by linarith) hL2 (sq_nonneg _) (by linarith only [hWmc_ge2])
      have hpre_ge1 : 1 ≤ B200 * Real.exp (480 * G) :=
        one_le_mul_of_one_le_of_one_le hB200_ge1 (Real.one_le_exp (by positivity))
      have hrest_ge1 : 1 ≤ (W_mc + 2) * (L_sm + L_rem + 2) ^ (2 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hWmc_ge2] : (1 : ℝ) ≤ W_mc + 2)
          (one_le_pow₀ (by linarith only [hLsm_ge1, hLrem_nn] : (1 : ℝ) ≤ L_sm + L_rem + 2))
      have hm := mul_le_mul_of_nonneg_left hWL (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith only [hpre_ge1] : (0 : ℝ) ≤ B200 * Real.exp (480 * G)))
      have hre1 : A_0 = 2 * (B200 * Real.exp (480 * G)) * (W_mc * (L_sm + L_rem) ^ (2 : ℕ)) := by dsimp only [A_0]; ring
      have hre2 : 4 * B200 * Real.exp (480 * G) * (W_mc + 2) * (L_sm + L_rem + 2) ^ (2 : ℕ) =
          4 * (B200 * Real.exp (480 * G)) * ((W_mc + 2) * (L_sm + L_rem + 2) ^ (2 : ℕ)) := by ring
      rw [hre1, hre2]
      have hprod_ge1 : 1 ≤ (B200 * Real.exp (480 * G)) * ((W_mc + 2) * (L_sm + L_rem + 2) ^ (2 : ℕ)) :=
        one_le_mul_of_one_le_of_one_le hpre_ge1 hrest_ge1
      linarith only [hm, hprod_ge1]
    have hlog := Real.log_le_log (by linarith only [hA0_ge2]) harg
    have hW2 : (0 : ℝ) < W_mc + 2 := by linarith only [hWmc_ge2]
    have hL2p : (0 : ℝ) < (L_sm + L_rem + 2) ^ (2 : ℕ) := pow_pos (by linarith only [hLsm_ge1, hLrem_nn]) 2
    have q1 : (0 : ℝ) < 4 * B200 := mul_pos (by norm_num) hB200_pos
    have q2 : (0 : ℝ) < 4 * B200 * Real.exp (480 * G) := mul_pos q1 (Real.exp_pos _)
    have q3 : (0 : ℝ) < 4 * B200 * Real.exp (480 * G) * (W_mc + 2) := mul_pos q2 hW2
    rw [Real.log_mul q3.ne' hL2p.ne', Real.log_mul q2.ne' hW2.ne',
        Real.log_mul q1.ne' (Real.exp_pos _).ne', Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hB200_pos.ne',
        Real.log_pow, Real.log_exp] at hlog
    push_cast at hlog
    linarith only [hlog, log_four_le_two_m125, hlogB200]
  have hUC_le : Real.log (1 * A_0 + 2) + C₂ ≤ 250 * (1 + G) * C₂ := by
    have a1 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have a2 : 0 ≤ Real.log (L_sm + L_rem + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hLrem_nn])
    have hsum : Real.log (1 * A_0 + 2) + C₂ ≤ 3 * C₂ + (480 * G + 210) := by
      dsimp only [C₂]; linarith only [hlogA0, hLD_ge1, a1, a2]
    have hGC : 0 ≤ G * (C₂ - 3) := mul_nonneg hG_nn (by linarith only [hC₂_ge3])
    linarith only [hsum, hC₂_ge3, hG_nn, hGC]
  have hUC_nn : 0 ≤ Real.log (1 * A_0 + 2) + C₂ := by
    have := Real.log_nonneg (by linarith only [hA0_ge2] : 1 ≤ 1 * A_0 + 2); linarith only [this, hC₂_ge3]
  have hUC3 : (Real.log (1 * A_0 + 2) + C₂) ^ (3 : ℕ) ≤ (250 : ℝ) ^ (3 : ℕ) * 6 * Real.exp G * C₂ ^ (3 : ℕ) := by
    have h1 := pow_le_pow_left₀ hUC_nn hUC_le 3
    rw [mul_pow, mul_pow] at h1
    have h2 := one_add_cube_le_six_exp_m125 hG_nn
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (250 : ℝ) ^ (3 : ℕ)))
      (pow_nonneg (by linarith only [hC₂_ge3] : 0 ≤ C₂) 3)
    have hre : ∀ (a b c : ℝ), a * (6 * b) * c = a * 6 * b * c := fun _ _ _ => by ring
    rw [hre] at hm
    exact le_trans h1 hm
  have hfin := le_trans hlogc_le_H (le_trans hboot (mul_le_mul_of_nonneg_left hUC3 (mul_nonneg (by positivity) (by linarith only [hA0_ge2]))))
  have hexp_le : Real.exp (480 * G) * Real.exp G ≤ Real.exp (500 * G) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hG_nn])
  have hre_fin : (2 : ℝ) ^ (20 : ℕ) * A_0 * ((250 : ℝ) ^ (3 : ℕ) * 6 * Real.exp G * C₂ ^ (3 : ℕ)) =
      C₀ * W_mc * (Real.exp (480 * G) * Real.exp G) * (L_sm + L_rem) ^ (2 : ℕ) * C₂ ^ (3 : ℕ) := by
    rw [hC₀_eq]; dsimp only [A_0]; ring
  rw [hre_fin] at hfin
  have hmono : C₀ * W_mc * (Real.exp (480 * G) * Real.exp G) * (L_sm + L_rem) ^ (2 : ℕ) * C₂ ^ (3 : ℕ) ≤
      C₀ * W_mc * Real.exp (500 * G) * (L_sm + L_rem) ^ (2 : ℕ) * C₂ ^ (3 : ℕ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hC₀_pos.le (by linarith only [hWmc_ge2])))
      (sq_nonneg (L_sm + L_rem))) (pow_nonneg (by linarith only [hC₂_ge3]) 3)
  have hloga_nn : 0 ≤ 2 * Real.log ((a : ℝ) + 2) := mul_nonneg (by norm_num) (log_add_two_nonneg_m125 (Nat.cast_nonneg a))
  linarith only [hfin, hmono, hloga_nn]

set_option maxHeartbeats 1600000 in
/-- **주정리 125.9 (`unconditional_polylog_bounded_rem_card_archimedean_bridge_abc`)**:
**잔여 소인수 개수 $k_{\mathrm{rem}} = |S_{\mathrm{rem}}(x y)|$ 직접 제어 순수 다항로그 아르키메데스 교량 주정리!**
잔여 근기 $R_{\mathrm{rem}}$이 아무리 거대하고 잔여 부치 $v_p$가 아무리 커도,
잔여 소인수 **개수 $k_{\mathrm{rem}}$**만 제어되면 **잔여 소수에 대해 순수 다항로그 $(\log R_{\mathrm{rem}})^{k_{\mathrm{rem}}}$** 상계 달성! -/
theorem unconditional_polylog_bounded_rem_card_archimedean_bridge_abc :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (D N K x y z : ℕ) (e : Fin K → ℕ) (S_small : Finset ℕ),
        1 ≤ D → 1 ≤ x → 1 ≤ y → 1 ≤ z →
        x.Coprime y → x.Coprime z → y.Coprime z →
        (x + y = z ∨ x + z = y) →
        let k_rem : ℕ := (multiConeRemPrimes S_small D N e (x * y)).card
        let L_rem : ℝ := Real.log ((multiConeRemRad S_small D N e (x * y) : ℝ) + 2)
        let M_sm : ℕ := coneSmallPart S_small (x * y)
        let M_z : ℕ := coneSmallPart S_small z
        let R : ℕ := rad (x * y)
        let L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
        let L_z : ℝ := Real.log ((M_z : ℝ) + 2)
        let W_mc : ℝ := multiConeWeight K N R
        let C_rm : ℝ := cardRemWeight k_rem L_rem
        let L_cn : ℝ := (N : ℝ) * Real.log ((rad z : ℝ) + 2) + 2
        let P_br : ℝ := (bridgePrimeSum S_small D N z : ℝ)
        Real.log ((max y z : ℕ) : ℝ) ≤
          C₀ * (1 + L_cn + P_br) * W_mc * C_rm *
            (L_sm + L_z) ^ (2 : ℕ) *
            (Real.log (1 + L_cn + P_br + 2) + Real.log ((D : ℝ) + 2) +
              Real.log (W_mc + 2) + Real.log (C_rm + 2) + Real.log (L_sm + L_z + 2) + 2) ^ (3 : ℕ) := by
  set C₀ : ℝ := (2 : ℝ) ^ (20 : ℕ) * 100000 * (20 : ℝ) ^ (3 : ℕ)
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀_pos, fun D N K x y z e S_small hD hx hy hz hcop_xy hcop_xz hcop_yz hrel => ?_⟩
  intro k_rem L_rem M_sm M_z R L_sm L_z W_mc C_rm L_cn P_br
  set M_val : ℕ := max y z
  have hxM : x ≤ M_val := by dsimp only [M_val]; rcases hrel with h | h <;> omega
  have hyM : y ≤ M_val := le_max_left y z
  set H : ℝ := max 2 (Real.log (M_val : ℝ))
  have hH_ge2 : 2 ≤ H := le_max_left 2 _
  have hlogM_le_H : Real.log (M_val : ℝ) ≤ H := le_max_right 2 _
  have hLrem_nn : 0 ≤ L_rem := log_add_two_nonneg_m125 (Nat.cast_nonneg _)
  have hlog_rem : ∀ p ∈ multiConeRemPrimes S_small D N e (x * y), Real.log (p : ℝ) ≤ L_rem := fun p hp => by
    have hp_le : p ≤ multiConeRemRad S_small D N e (x * y) :=
      Nat.le_of_dvd (multiConeRemRad_pos S_small D N e (x * y)) (Finset.dvd_prod_of_mem id hp)
    exact Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
      (by exact_mod_cast (by omega : p ≤ multiConeRemRad S_small D N e (x * y) + 2))
  have hMsm_pos : 1 ≤ M_sm := coneSmallPart_pos S_small (x * y)
  have hMz_pos : 1 ≤ M_z := coneSmallPart_pos S_small z
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hLz_ge1 : 1 ≤ L_z :=
    le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_z + 2)))
  have hWmc_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N R
  have hCrm_ge2 : 2 ≤ C_rm := cardRemWeight_ge_two hLrem_nn
  have hLcn_ge2 : 2 ≤ L_cn := by
    have : 0 ≤ (N : ℝ) * Real.log ((rad z : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m125 (Nat.cast_nonneg _))
    dsimp only [L_cn]; linarith only [this]
  have hPbr_nn : 0 ≤ P_br := Nat.cast_nonneg _
  set L_tot : ℝ := L_sm + L_z
  have hLtot_ge2 : 2 ≤ L_tot := by dsimp only [L_tot]; linarith only [hLsm_ge1, hLz_ge1]
  have hLD_ge1 : 1 ≤ Real.log ((D : ℝ) + 2) :=
    le_trans log_three_ge_one_m125 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ D + 2)))
  set P_tot : ℝ := 1 + L_cn + P_br
  have hPtot_ge3 : 3 ≤ P_tot := by dsimp only [P_tot]; linarith only [hLcn_ge2, hPbr_nn]
  set C₂ : ℝ := Real.log (P_tot + 2) + Real.log ((D : ℝ) + 2) + Real.log (W_mc + 2) + Real.log (C_rm + 2) + Real.log (L_tot + 2) + 2
  have hC₂_ge3 : 3 ≤ C₂ := by
    have a1 : 0 ≤ Real.log (P_tot + 2) := Real.log_nonneg (by linarith only [hPtot_ge3])
    have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have a3 : 0 ≤ Real.log (C_rm + 2) := Real.log_nonneg (by linarith only [hCrm_ge2])
    have a4 : 0 ≤ Real.log (L_tot + 2) := Real.log_nonneg (by linarith only [hLtot_ge2])
    dsimp only [C₂]; linarith only [hLD_ge1, a1, a2, a3, a4]
  have hlogH_nn : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_ge2])
  set U_H : ℝ := Real.log (H + 2) + C₂
  have hUH_ge3 : 3 ≤ U_H := by dsimp only [U_H]; linarith only [hlogH_nn, hC₂_ge3]
  set F_unit : ℝ := 10000 * W_mc * C_rm * L_tot ^ (2 : ℕ) * U_H ^ (3 : ℕ)
  have hFunit_ge1 : 1 ≤ F_unit :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith only [hWmc_ge2])) (by linarith only [hCrm_ge2]))
      (one_le_pow₀ (by linarith only [hLtot_ge2]))) (one_le_pow₀ (by linarith only [hUH_ge3]))
  have hpad_bound : ∀ p : ℕ, p.Prime → p ∣ z → (p : ℝ) ≤ P_tot →
      (z.factorization p : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ) * F_unit := fun p hp hpz hp_le => by
    have hpad := c_exp_padic_per_prime_multiCone_by_card (S_small := S_small) (D := D) (N := N) (e := e)
      (k_rem := k_rem) (M_sm := M_sm) (R := R) (M_val := M_val) (L_rem := L_rem)
      hD hx hy hz hcop_xy hcop_xz hcop_yz hrel hLrem_nn le_rfl hlog_rem le_rfl le_rfl hxM hyM hp hpz
    have hL2 : L_sm ^ (2 : ℕ) ≤ L_tot ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by linarith only [hLsm_ge1]) (by dsimp only [L_tot]; linarith only [hLz_ge1]) 2
    have hlogp : Real.log ((p : ℝ) + 2) ≤ Real.log (P_tot + 2) := Real.log_le_log (by positivity) (by linarith only [hp_le])
    have hlogL : Real.log (L_sm + 2) ≤ Real.log (L_tot + 2) :=
      Real.log_le_log (by linarith only [hLsm_ge1]) (by dsimp only [L_tot]; linarith only [hLz_ge1])
    have hU3 : (Real.log ((p : ℝ) + 2) + Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) +
        Real.log (W_mc + 2) + Real.log (C_rm + 2) + Real.log (H + 2) + 2) ^ (3 : ℕ) ≤ U_H ^ (3 : ℕ) := by
      refine pow_le_pow_left₀ ?_ (by dsimp only [U_H, C₂]; linarith only [hlogp, hlogL]) 3
      have a0 : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m125 (Nat.cast_nonneg p)
      have a1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
      have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
      have a3 : 0 ≤ Real.log (C_rm + 2) := Real.log_nonneg (by linarith only [hCrm_ge2])
      linarith only [a0, hLD_ge1, a1, a2, a3, hlogH_nn]
    have hpre_nn : 0 ≤ 10000 * (p : ℝ) * W_mc * C_rm :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg p)) (by linarith only [hWmc_ge2])) (by linarith only [hCrm_ge2])
    have hm1 := mul_le_mul_of_nonneg_left hL2 hpre_nn
    have hm2 := mul_le_mul hm1 hU3 (pow_nonneg (by
      have a0 : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m125 (Nat.cast_nonneg p)
      have a1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
      have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
      have a3 : 0 ≤ Real.log (C_rm + 2) := Real.log_nonneg (by linarith only [hCrm_ge2])
      linarith only [a0, hLD_ge1, a1, a2, a3, hlogH_nn]) 3) (mul_nonneg hpre_nn (sq_nonneg L_tot))
    have hre : 10000 * (p : ℝ) * W_mc * C_rm * L_tot ^ (2 : ℕ) * U_H ^ (3 : ℕ) = (p : ℝ) * F_unit := by
      dsimp only [F_unit]; ring
    exact le_trans hpad (le_trans hm2 (le_of_eq hre))
  have hlogz_bd : Real.log (z : ℝ) ≤ (1 + 4 * L_cn + P_br) * F_unit := by
    have hLz_le : L_z ≤ F_unit := by
      have h1 : L_z ≤ L_tot := by dsimp only [L_tot]; linarith only [hLsm_ge1]
      have h2 : L_tot ≤ L_tot ^ (2 : ℕ) := by
        rw [sq]; exact le_mul_of_one_le_left (by linarith only [hLtot_ge2]) (by linarith only [hLtot_ge2])
      have hrest : 1 ≤ 10000 * W_mc * C_rm :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith only [hWmc_ge2])) (by linarith only [hCrm_ge2])
      have h3 : L_tot ^ (2 : ℕ) ≤ (10000 * W_mc * C_rm) * L_tot ^ (2 : ℕ) := le_mul_of_one_le_left (sq_nonneg L_tot) hrest
      have h4 := le_mul_of_one_le_right
        (mul_nonneg (by linarith only [hrest] : 0 ≤ 10000 * W_mc * C_rm) (sq_nonneg L_tot))
        (one_le_pow₀ (by linarith only [hUH_ge3] : 1 ≤ U_H) : 1 ≤ U_H ^ (3 : ℕ))
      exact le_trans h1 (le_trans h2 (le_trans h3 h4))
    by_cases h2z : 2 ∣ z
    · have hdecomp := bridge_log_z_decomp_even_m125 (S_small := S_small) (D := D) (N := N) hz
      have hPbr_eq : P_br = ((∑ p ∈ coneRemPrimes S_small D N (z.factorization 2) z, p : ℕ) : ℝ) := by
        dsimp only [P_br, bridgePrimeSum]; simp only [h2z, ↓reduceIte]
      have hcone_bd : ∑ p ∈ conePrimes S_small D N (z.factorization 2) z, (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
          4 * L_cn * F_unit := by
        have hterm : ∀ p ∈ conePrimes S_small D N (z.factorization 2) z,
            (z.factorization p : ℝ) * Real.log (p : ℝ) ≤ ((N : ℝ) * (z.factorization 2 : ℝ) / (D : ℝ)) * Real.log (p : ℝ) := fun p hp => by
          rcases (Finset.mem_filter.mp hp).2.2 with ⟨_, j, _, hjN, hmul⟩
          have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
          have hmul_r : (D : ℝ) * (z.factorization p : ℝ) = (j : ℝ) * (z.factorization 2 : ℝ) := by exact_mod_cast hmul
          have hv : (z.factorization p : ℝ) ≤ (N : ℝ) * (z.factorization 2 : ℝ) / (D : ℝ) := by
            rw [le_div_iff₀ hD_pos, mul_comm _ (D : ℝ), hmul_r]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right hv (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le))
        have hrad_sum : ∑ p ∈ conePrimes S_small D N (z.factorization 2) z, Real.log (p : ℝ) ≤ Real.log ((rad z : ℝ) + 2) := by
          calc ∑ p ∈ conePrimes S_small D N (z.factorization 2) z, Real.log (p : ℝ)
              ≤ ∑ p ∈ z.primeFactors, Real.log (p : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log (p : ℝ)) (Finset.filter_subset _ _) fun p hp _ =>
                  Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
            _ = Real.log (rad z : ℝ) := by
                unfold rad; rw [Nat.cast_prod, Real.log_prod]
                intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
            _ ≤ Real.log ((rad z : ℝ) + 2) := by
                have hpos : (0 : ℝ) < (rad z : ℝ) := by
                  unfold rad; exact_mod_cast Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
                exact Real.log_le_log hpos (by linarith)
        have hsum1 : ∑ p ∈ conePrimes S_small D N (z.factorization 2) z, (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
            ((N : ℝ) * (z.factorization 2 : ℝ) / (D : ℝ)) * Real.log ((rad z : ℝ) + 2) := by
          calc ∑ p ∈ conePrimes S_small D N (z.factorization 2) z, (z.factorization p : ℝ) * Real.log (p : ℝ)
              ≤ ∑ p ∈ conePrimes S_small D N (z.factorization 2) z, ((N : ℝ) * (z.factorization 2 : ℝ) / (D : ℝ)) * Real.log (p : ℝ) :=
                Finset.sum_le_sum hterm
            _ = ((N : ℝ) * (z.factorization 2 : ℝ) / (D : ℝ)) * ∑ p ∈ conePrimes S_small D N (z.factorization 2) z, Real.log (p : ℝ) := by
                rw [← Finset.mul_sum]
            _ ≤ ((N : ℝ) * (z.factorization 2 : ℝ) / (D : ℝ)) * Real.log ((rad z : ℝ) + 2) :=
                mul_le_mul_of_nonneg_left hrad_sum (by positivity)
        have hpad2 := hpad_bound 2 Nat.prime_two h2z (by push_cast; linarith only [hPtot_ge3])
        have hv2_le : (z.factorization 2 : ℝ) ≤ 4 * F_unit := by
          rw [Nat.cast_ofNat] at hpad2
          have hh := mul_le_mul_of_nonneg_left log_two_ge_half_m125 (Nat.cast_nonneg (α := ℝ) (z.factorization 2))
          linarith only [hpad2, hh]
        have hN_le : (N : ℝ) * Real.log ((rad z : ℝ) + 2) ≤ L_cn := by dsimp only [L_cn]; linarith
        have hdiv_le : (z.factorization 2 : ℝ) / (D : ℝ) ≤ 4 * F_unit :=
          le_trans (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hD)) hv2_le
        have hre : ((N : ℝ) * (z.factorization 2 : ℝ) / (D : ℝ)) * Real.log ((rad z : ℝ) + 2) =
            ((N : ℝ) * Real.log ((rad z : ℝ) + 2)) * ((z.factorization 2 : ℝ) / (D : ℝ)) := by ring
        have hm := mul_le_mul hN_le hdiv_le (by positivity) (by linarith only [hLcn_ge2])
        have hre2 : L_cn * (4 * F_unit) = 4 * L_cn * F_unit := by ring
        linarith only [hsum1, hre, hm, hre2]
      have hrem_bd : ∑ p ∈ coneRemPrimes S_small D N (z.factorization 2) z, (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
          P_br * F_unit := by
        have hterm : ∀ p ∈ coneRemPrimes S_small D N (z.factorization 2) z,
            (z.factorization p : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ) * F_unit := fun p hp => by
          have hpf := (Finset.mem_filter.mp hp).1
          have hp_le_sum : p ≤ ∑ q ∈ coneRemPrimes S_small D N (z.factorization 2) z, q :=
            Finset.single_le_sum (f := fun q : ℕ => q) (fun _ _ => Nat.zero_le _) hp
          have hp_le_Ptot : (p : ℝ) ≤ P_tot := by
            have : (p : ℝ) ≤ P_br := by rw [hPbr_eq]; exact_mod_cast hp_le_sum
            dsimp only [P_tot]; linarith only [this, hLcn_ge2]
          exact hpad_bound p (Nat.prime_of_mem_primeFactors hpf) (Nat.dvd_of_mem_primeFactors hpf) hp_le_Ptot
        calc ∑ p ∈ coneRemPrimes S_small D N (z.factorization 2) z, (z.factorization p : ℝ) * Real.log (p : ℝ)
            ≤ ∑ p ∈ coneRemPrimes S_small D N (z.factorization 2) z, (p : ℝ) * F_unit := Finset.sum_le_sum hterm
          _ = (∑ p ∈ coneRemPrimes S_small D N (z.factorization 2) z, (p : ℝ)) * F_unit := by rw [← Finset.sum_mul]
          _ = P_br * F_unit := by rw [hPbr_eq, Nat.cast_sum]
      linarith only [hdecomp, hLz_le, hcone_bd, hrem_bd]
    · have hdecomp := bridge_log_z_decomp_odd_m125 (S_small := S_small) hz
      have hPbr_eq : P_br = ((∑ p ∈ z.primeFactors.filter (· ∉ S_small), p : ℕ) : ℝ) := by
        dsimp only [P_br, bridgePrimeSum]; simp only [h2z, ↓reduceIte]
      have hrem_bd : ∑ p ∈ z.primeFactors.filter (· ∉ S_small), (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
          P_br * F_unit := by
        have hterm : ∀ p ∈ z.primeFactors.filter (· ∉ S_small),
            (z.factorization p : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ) * F_unit := fun p hp => by
          have hpf := (Finset.mem_filter.mp hp).1
          have hp_le_sum : p ≤ ∑ q ∈ z.primeFactors.filter (· ∉ S_small), q :=
            Finset.single_le_sum (f := fun q : ℕ => q) (fun _ _ => Nat.zero_le _) hp
          have hp_le_Ptot : (p : ℝ) ≤ P_tot := by
            have : (p : ℝ) ≤ P_br := by rw [hPbr_eq]; exact_mod_cast hp_le_sum
            dsimp only [P_tot]; linarith only [this, hLcn_ge2]
          exact hpad_bound p (Nat.prime_of_mem_primeFactors hpf) (Nat.dvd_of_mem_primeFactors hpf) hp_le_Ptot
        calc ∑ p ∈ z.primeFactors.filter (· ∉ S_small), (z.factorization p : ℝ) * Real.log (p : ℝ)
            ≤ ∑ p ∈ z.primeFactors.filter (· ∉ S_small), (p : ℝ) * F_unit := Finset.sum_le_sum hterm
          _ = (∑ p ∈ z.primeFactors.filter (· ∉ S_small), (p : ℝ)) * F_unit := by rw [← Finset.sum_mul]
          _ = P_br * F_unit := by rw [hPbr_eq, Nat.cast_sum]
      have h4_nn : 0 ≤ 4 * L_cn * F_unit := mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hLcn_ge2])) (by linarith only [hFunit_ge1])
      linarith only [hdecomp, hLz_le, hrem_bd, h4_nn]
  have hlogM_bd : Real.log (M_val : ℝ) ≤ (2 + 4 * L_cn + P_br) * F_unit := by
    rcases hrel with hsum | hdiff
    · have hMeq : M_val = z := by dsimp only [M_val]; omega
      rw [hMeq]; linarith only [hlogz_bd, hFunit_ge1]
    · have hMeq : M_val = y := by dsimp only [M_val]; omega
      rw [hMeq]
      have hgap := c_exp_arch_gap_multiCone_by_card (S_small := S_small) (D := D) (N := N) (e := e)
        (k_rem := k_rem) (M_sm := M_sm) (R := R) (L_rem := L_rem)
        hD hx hz hcop_xz hdiff hLrem_nn le_rfl hlog_rem le_rfl le_rfl
      have hL2 : L_sm ^ (2 : ℕ) ≤ L_tot ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by linarith only [hLsm_ge1]) (by dsimp only [L_tot]; linarith only [hLz_ge1]) 2
      have hlogL : Real.log (L_sm + 2) ≤ Real.log (L_tot + 2) :=
        Real.log_le_log (by linarith only [hLsm_ge1]) (by dsimp only [L_tot]; linarith only [hLz_ge1])
      have hU3 : (Real.log ((D : ℝ) + 2) + Real.log (L_sm + 2) + Real.log (W_mc + 2) +
          Real.log (C_rm + 2) + Real.log (max 2 (Real.log (y : ℝ)) + 2) + 2) ^ (3 : ℕ) ≤ U_H ^ (3 : ℕ) := by
        have hHy : max 2 (Real.log (y : ℝ)) = H := by dsimp only [H]; rw [hMeq]
        rw [hHy]
        refine pow_le_pow_left₀ ?_ (by
          have a0 : 0 ≤ Real.log (P_tot + 2) := Real.log_nonneg (by linarith only [hPtot_ge3])
          dsimp only [U_H, C₂]; linarith only [hlogL, a0]) 3
        have a1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
        have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
        have a3 : 0 ≤ Real.log (C_rm + 2) := Real.log_nonneg (by linarith only [hCrm_ge2])
        linarith only [hLD_ge1, a1, a2, a3, hlogH_nn]
      have hpre_nn : 0 ≤ 10000 * W_mc * C_rm :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hWmc_ge2])) (by linarith only [hCrm_ge2])
      have hm1 := mul_le_mul_of_nonneg_left hL2 hpre_nn
      have hm2 := mul_le_mul hm1 hU3 (pow_nonneg (by
        have a1 : 0 ≤ Real.log (L_sm + 2) := Real.log_nonneg (by linarith only [hLsm_ge1])
        have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
        have a3 : 0 ≤ Real.log (C_rm + 2) := Real.log_nonneg (by linarith only [hCrm_ge2])
        have a4 : 0 ≤ Real.log (max 2 (Real.log (y : ℝ)) + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (y : ℝ))])
        linarith only [hLD_ge1, a1, a2, a3, a4]) 3) (mul_nonneg hpre_nn (sq_nonneg L_tot))
      have hgap_F : Real.log (y : ℝ) - Real.log (z : ℝ) ≤ F_unit := le_trans hgap hm2
      linarith only [hgap_F, hlogz_bd]
  set A_0 : ℝ := 100000 * P_tot * W_mc * C_rm * L_tot ^ (2 : ℕ)
  have hA0_ge2 : 2 ≤ A_0 := by
    have h1 : 1 ≤ P_tot * W_mc * C_rm * L_tot ^ (2 : ℕ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by linarith only [hPtot_ge3]) (by linarith only [hWmc_ge2])) (by linarith only [hCrm_ge2]))
        (one_le_pow₀ (by linarith only [hLtot_ge2]))
    have hA : A_0 = 100000 * (P_tot * W_mc * C_rm * L_tot ^ (2 : ℕ)) := by dsimp only [A_0]; ring
    rw [hA]; linarith only [h1]
  have hH_bd : H ≤ A_0 * (Real.log (1 * H + 2) + C₂) ^ (3 : ℕ) := by
    rw [one_mul]
    have h24 : 2 + 4 * L_cn + P_br ≤ 10 * P_tot := by dsimp only [P_tot]; linarith only [hLcn_ge2, hPbr_nn]
    have h1 := le_trans hlogM_bd (mul_le_mul_of_nonneg_right h24 (by linarith only [hFunit_ge1]))
    have hre : 10 * P_tot * F_unit = A_0 * (Real.log (H + 2) + C₂) ^ (3 : ℕ) := by dsimp only [A_0, F_unit, U_H]; ring
    rw [hre] at h1
    have hU1 : 1 ≤ (Real.log (H + 2) + C₂) ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hUH_ge3])
    exact max_le (le_trans hA0_ge2 (le_mul_of_one_le_right (by linarith only [hA0_ge2]) hU1)) h1
  have hboot := universal_log_cube_bootstrap_m125 (by linarith only [hA0_ge2]) le_rfl (by linarith only [hC₂_ge3]) hH_bd
  have hlogA0 : Real.log (1 * A_0 + 2) ≤ Real.log (P_tot + 2) + Real.log (W_mc + 2) + Real.log (C_rm + 2) + 2 * Real.log (L_tot + 2) + 20 := by
    rw [one_mul]
    have harg : A_0 + 2 ≤ 200000 * (P_tot + 2) * (W_mc + 2) * (C_rm + 2) * (L_tot + 2) ^ (2 : ℕ) := by
      have hL2 : L_tot ^ (2 : ℕ) ≤ (L_tot + 2) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hLtot_ge2]) (by linarith) 2
      have hPW : P_tot * W_mc ≤ (P_tot + 2) * (W_mc + 2) := mul_le_mul (by linarith) (by linarith) (by linarith only [hWmc_ge2]) (by linarith only [hPtot_ge3])
      have hPWC : P_tot * W_mc * C_rm ≤ (P_tot + 2) * (W_mc + 2) * (C_rm + 2) :=
        mul_le_mul hPW (by linarith) (by linarith only [hCrm_ge2]) (mul_nonneg (by linarith only [hPtot_ge3]) (by linarith only [hWmc_ge2]))
      have hPWCL : P_tot * W_mc * C_rm * L_tot ^ (2 : ℕ) ≤ (P_tot + 2) * (W_mc + 2) * (C_rm + 2) * (L_tot + 2) ^ (2 : ℕ) :=
        mul_le_mul hPWC hL2 (sq_nonneg L_tot) (mul_nonneg (mul_nonneg (by linarith only [hPtot_ge3]) (by linarith only [hWmc_ge2])) (by linarith only [hCrm_ge2]))
      have hrest_ge1 : 1 ≤ (P_tot + 2) * (W_mc + 2) * (C_rm + 2) * (L_tot + 2) ^ (2 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (by linarith only [hPtot_ge3]) (by linarith only [hWmc_ge2])) (by linarith only [hCrm_ge2]))
          (one_le_pow₀ (by linarith only [hLtot_ge2]))
      have hm := mul_le_mul_of_nonneg_left hPWCL (by norm_num : (0 : ℝ) ≤ 100000)
      have hre1 : A_0 = 100000 * (P_tot * W_mc * C_rm * L_tot ^ (2 : ℕ)) := by dsimp only [A_0]; ring
      have hre2 : 200000 * (P_tot + 2) * (W_mc + 2) * (C_rm + 2) * (L_tot + 2) ^ (2 : ℕ) =
          200000 * ((P_tot + 2) * (W_mc + 2) * (C_rm + 2) * (L_tot + 2) ^ (2 : ℕ)) := by ring
      rw [hre1, hre2]; linarith only [hm, hrest_ge1]
    have hlog := Real.log_le_log (by linarith only [hA0_ge2]) harg
    have hP2 : (0 : ℝ) < P_tot + 2 := by linarith only [hPtot_ge3]
    have hW2 : (0 : ℝ) < W_mc + 2 := by linarith only [hWmc_ge2]
    have hC2 : (0 : ℝ) < C_rm + 2 := by linarith only [hCrm_ge2]
    have hL2p : (0 : ℝ) < (L_tot + 2) ^ (2 : ℕ) := pow_pos (by linarith only [hLtot_ge2]) 2
    have q1 : (0 : ℝ) < 200000 * (P_tot + 2) := mul_pos (by norm_num) hP2
    have q2 : (0 : ℝ) < 200000 * (P_tot + 2) * (W_mc + 2) := mul_pos q1 hW2
    have q3 : (0 : ℝ) < 200000 * (P_tot + 2) * (W_mc + 2) * (C_rm + 2) := mul_pos q2 hC2
    rw [Real.log_mul q3.ne' hL2p.ne', Real.log_mul q2.ne' hC2.ne', Real.log_mul q1.ne' hW2.ne',
        Real.log_mul (by norm_num : (200000 : ℝ) ≠ 0) hP2.ne', Real.log_pow] at hlog
    push_cast at hlog
    have hlog200k : Real.log (200000 : ℝ) ≤ 20 := by
      have h1 : (200000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
      have h2 := Real.log_le_log (by norm_num) h1
      rw [Real.log_pow] at h2; push_cast at h2; linarith only [h2, log_two_le_one_m125]
    linarith only [hlog, hlog200k]
  have hUC_le : Real.log (1 * A_0 + 2) + C₂ ≤ 20 * C₂ := by
    have a1 : 0 ≤ Real.log (P_tot + 2) := Real.log_nonneg (by linarith only [hPtot_ge3])
    have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have a3 : 0 ≤ Real.log (C_rm + 2) := Real.log_nonneg (by linarith only [hCrm_ge2])
    have a4 : 0 ≤ Real.log (L_tot + 2) := Real.log_nonneg (by linarith only [hLtot_ge2])
    have hsum : Real.log (1 * A_0 + 2) + C₂ ≤ 3 * C₂ + 20 := by
      dsimp only [C₂]; linarith only [hlogA0, hLD_ge1, a1, a2, a3, a4]
    linarith only [hsum, hC₂_ge3]
  have hUC_nn : 0 ≤ Real.log (1 * A_0 + 2) + C₂ := by
    have := Real.log_nonneg (by linarith only [hA0_ge2] : 1 ≤ 1 * A_0 + 2); linarith only [this, hC₂_ge3]
  have hUC3 : (Real.log (1 * A_0 + 2) + C₂) ^ (3 : ℕ) ≤ (20 : ℝ) ^ (3 : ℕ) * C₂ ^ (3 : ℕ) := by
    have h1 := pow_le_pow_left₀ hUC_nn hUC_le 3; rwa [mul_pow] at h1
  have hfin := le_trans hlogM_le_H (le_trans hboot (mul_le_mul_of_nonneg_left hUC3 (mul_nonneg (by positivity) (by linarith only [hA0_ge2]))))
  have hre : (2 : ℝ) ^ (20 : ℕ) * A_0 * ((20 : ℝ) ^ (3 : ℕ) * C₂ ^ (3 : ℕ)) =
      C₀ * P_tot * W_mc * C_rm * L_tot ^ (2 : ℕ) * C₂ ^ (3 : ℕ) := by
    dsimp only [C₀, A_0]; ring
  rwa [hre] at hfin

end ValuationEntropyBridgeAndPastenBreakthroughs

end AbcResearch
