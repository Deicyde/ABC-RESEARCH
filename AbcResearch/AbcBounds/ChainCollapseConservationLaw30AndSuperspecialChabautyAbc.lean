import AbcResearch.AbcBounds.DistinctValuationCollapseAndSuperspecialCMTwistAbc

/-!
# 모듈 128: 사슬 붕괴(Chain Collapse) + 보존 법칙 #30 + 초특이 Chabauty 배제 (`ChainCollapseConservationLaw30AndSuperspecialChabautyAbc`)

1. **Part 1 — 보존 법칙 #30 (`conservation_law_30_cauchy_schwarz_multiscale_lucas_lock`)**:
   임의 개수의 블록, 임의의 척도비 $\lambda_i > 0$ ($\prod \lambda_i = 1/\delta$), 임의의 블록 주기
   $Q_i > 0$ ($\sum Q_i \le \theta D$)와 $r \ge 2 \sum \lambda_i D / Q_i$에 대해
   Cauchy–Schwarz와 $x \ge e \log x$에 의해 $r \ge \frac{e^2}{2\theta} (\log(1/\delta))^2$가 강제된다.
   또한 정확한 단체 비율 `exact_simplex_ratio_le_pow`:
   $\binom{D_0 + r}{r} / \binom{D_1 + r}{r} \le (D_0 / D_1)^r$ (가짜 $r^r$ 인자 제거).
2. **Part 2 — 비서로소 삼각-피벗 Besicovitch–Kummer 독립성 (`triangular_pivot_besicovitch_kummer_indep`)**:
   서로소 조건 없이 삼각 피벗 소수열만으로 $\ell$-거듭제곱 비자명 관계가 배제되며,
   모든 등차수열 부치 $v_p = a + k_p b$의 2-기저 $(B_2, B_1)$이 이 조건을 만족한다
   (`ap_two_base_triangular_pivot_besicovitch`, $\gcd(B_1, B_2)$가 임의로 커도 성립).
3. **Part 2' — 나눗셈-사슬 붕괴 (`unconditional_chain_cover_multiCone_archimedean_and_composite_abc`)**:
   임의의 $(D, M)$-사슬 덮개 $A$ (`IsChainCover`)에 대해 모듈 127 정리 127.1의 $\nu_{\mathrm{rem}}$
   ($E_{\mathrm{dist}}$)을 앵커 개수 $|A|$로 대체한 아르키메데스 교량 상계, 그리고 자동 정준
   2진-핵 덮개 $v = 2^e u$ ($2^e \le M$, `unconditional_dyadic_core_chain_collapse_archimedean_abc`).
   또한 모듈 126–127의 합성-전단 비유계 제3항 엔진과 결합한 사슬 덮개 버전
   (`unconditional_composite_sheared_chain_cover_unbounded_third_term_abc`),
   정준 2진-핵 덮개 버전 (`unconditional_composite_sheared_dyadic_core_chain_collapse_abc`),
   및 임계치-분할 사슬 엔트로피 $E_{\mathrm{chain}}(A)$ 버전
   (`unconditional_composite_sheared_chain_entropy_unbounded_third_term_abc`)을 증명한다.
4. **Part 3 — 초특이 나쁜-$d$ Coleman 정리 (`superspecial_colemanTrunc_exact_of_dtp_val_ge_one`)**:
   정리 127.5–127.6의 반-부치 법칙으로 모듈 81의 `1 ≤ v_q(t)`를 `1 ≤ v_q(d t^p)`로 상향
   (초특이 $q \equiv -1 \pmod p$ 및 $C_{5,d}$ 비활성 반-채널), 비소멸·정확 부치 $(j+1) v_q(t)$·
   날카로운 1차 강직성 $v_q(I_{j,N}(t) - t^{j+1}/(j+1)) \ge (j+1) v_q(t) + v_q(d t^p)$.
5. **Part 3b — 나쁜-$d$ Chabauty–Coleman `abc` 배제 (`superspecial_chabauty_bad_d_abc_exclusion`)**:
   $q \mid ab$ (즉 $v_q(ab) \ge 1$)만으로 랭크-0 소멸 $\int \omega_j = 0$ 불가능 및 일반 소멸
   미분형식 $\alpha$에 대한 상한 $v_q(ab) \le v_q(F_\alpha(t)) - v_q(t)$.
-/

namespace AbcResearch

open Finset BigOperators

/-! ## Section 1 (Part 1): 보존 법칙 #30 및 정확한 단체 비율 -/

section ConservationLaw30

/-- 보조정리 128.0a: 모든 `x > 0`에 대해 `e * log x ≤ x`. -/
lemma exp_one_mul_log_le_self {x : ℝ} (hx : 0 < x) : Real.exp 1 * Real.log x ≤ x := by
  have h := Real.add_one_le_exp (Real.log x - 1)
  rw [Real.exp_sub, Real.exp_log hx] at h
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  rw [le_div_iff₀ he] at h
  nlinarith only [h]

/-- **보존 법칙 #30 (`conservation_law_30_cauchy_schwarz_multiscale_lucas_lock`)**:
    임의의 유한 블록 집합 `s`, 척도비 `λ i > 0` (`∏ λ i = 1 / δ`, `0 < δ < 1`),
    블록 주기 `Q i > 0` (`∑ Q i ≤ θ * D`), 그리고 `r ≥ 2 * ∑ λ i * (D / Q i)`이면
    $$r \;\ge\; \frac{e^2}{2 \theta} \bigl(\log(1/\delta)\bigr)^2.$$
    증명: Cauchy–Schwarz `(∑ Q)(∑ λ/Q) ≥ (∑ √λ)^2`와 점별 부등식 `√λ ≥ e log √λ`. -/
theorem conservation_law_30_cauchy_schwarz_multiscale_lucas_lock {ι : Type*} (s : Finset ι)
    (lam Q : ι → ℝ) {δ θ D r : ℝ}
    (hlam : ∀ i ∈ s, 0 < lam i) (hQ : ∀ i ∈ s, 0 < Q i)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hθ : 0 < θ) (_hD : 0 < D)
    (hprod : ∏ i ∈ s, lam i = 1 / δ)
    (hsumQ : ∑ i ∈ s, Q i ≤ θ * D)
    (hr : 2 * ∑ i ∈ s, lam i * (D / Q i) ≤ r) :
    Real.exp 2 / (2 * θ) * (Real.log (1 / δ)) ^ 2 ≤ r := by
  set L := Real.log (1 / δ) with hL
  have hL_pos : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  -- `L = 2 ∑ log √λ`
  have hL_eq : L = 2 * ∑ i ∈ s, Real.log (Real.sqrt (lam i)) := by
    rw [hL, ← hprod, Real.log_prod (fun i hi => (hlam i hi).ne'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Real.log_sqrt (hlam i hi).le]; ring
  -- `∑ √λ ≥ (e/2) L`
  have hS : Real.exp 1 * L ≤ 2 * ∑ i ∈ s, Real.sqrt (lam i) := by
    rw [hL_eq, ← mul_assoc, mul_comm (Real.exp 1) 2, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by norm_num)
    exact exp_one_mul_log_le_self (Real.sqrt_pos.mpr (hlam i hi))
  -- Cauchy–Schwarz
  have hCS : (∑ i ∈ s, Real.sqrt (lam i)) ^ 2 ≤
      (∑ i ∈ s, Q i) * ∑ i ∈ s, lam i / Q i := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (Q i))
      (fun i => Real.sqrt (lam i / Q i))
    have h1 : ∀ i ∈ s, Real.sqrt (Q i) * Real.sqrt (lam i / Q i) = Real.sqrt (lam i) := by
      intro i hi
      rw [← Real.sqrt_mul (hQ i hi).le, mul_div_cancel₀ _ (hQ i hi).ne']
    rw [Finset.sum_congr rfl h1] at h
    simpa only [Real.sq_sqrt (hQ _ _).le, Real.sq_sqrt (div_nonneg (hlam _ _).le (hQ _ _).le),
      Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hQ i hi).le),
      Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (div_nonneg (hlam i hi).le (hQ i hi).le))]
      using h
  have hsum_eq : ∑ i ∈ s, lam i * (D / Q i) = D * ∑ i ∈ s, lam i / Q i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  set A := ∑ i ∈ s, Real.sqrt (lam i)
  set B := ∑ i ∈ s, lam i / Q i
  set SQ := ∑ i ∈ s, Q i
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i hi => div_nonneg (hlam i hi).le (hQ i hi).le
  have hSQ_nn : 0 ≤ SQ := Finset.sum_nonneg fun i hi => (hQ i hi).le
  have hr' : 2 * D * B ≤ r := by rw [hsum_eq] at hr; linarith
  have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  -- `(e L)^2 ≤ 4 A^2 ≤ 4 SQ B ≤ 4 θ D B ≤ 2 θ r`
  have hA_nn : 0 ≤ Real.exp 1 * L := mul_nonneg (Real.exp_pos 1).le hL_pos.le
  have h1 : (Real.exp 1 * L) ^ 2 ≤ (2 * A) ^ 2 := pow_le_pow_left₀ hA_nn hS 2
  have h2 : SQ * B ≤ θ * D * B := mul_le_mul_of_nonneg_right hsumQ hB_nn
  have h3 : (Real.exp 1 * L) ^ 2 ≤ 2 * θ * r := by nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), he2]
  nlinarith

/-- 보조정리 128.0b: 자연수 형태의 단체 비율 부등식
    `choose (D₀ + r) r * D₁ ^ r ≤ choose (D₁ + r) r * D₀ ^ r` (`D₁ ≤ D₀`). -/
lemma choose_mul_pow_le_choose_mul_pow {D₀ D₁ : ℕ} (h : D₁ ≤ D₀) (r : ℕ) :
    Nat.choose (D₀ + r) r * D₁ ^ r ≤ Nat.choose (D₁ + r) r * D₀ ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e0 := Nat.add_one_mul_choose_eq (D₀ + r) r
    have e1 := Nat.add_one_mul_choose_eq (D₁ + r) r
    have hA : Nat.choose (D₀ + (r + 1)) (r + 1) * D₁ ^ (r + 1) * (r + 1) =
        (D₀ + r + 1) * D₁ * (Nat.choose (D₀ + r) r * D₁ ^ r) := by
      rw [show D₀ + (r + 1) = D₀ + r + 1 by ring, pow_succ]
      have : Nat.choose (D₀ + r + 1) (r + 1) * (r + 1) = (D₀ + r + 1) * Nat.choose (D₀ + r) r := by
        rw [← e0]
      calc Nat.choose (D₀ + r + 1) (r + 1) * (D₁ ^ r * D₁) * (r + 1)
          = (Nat.choose (D₀ + r + 1) (r + 1) * (r + 1)) * (D₁ ^ r * D₁) := by ring
        _ = _ := by rw [this]; ring
    have hB : Nat.choose (D₁ + (r + 1)) (r + 1) * D₀ ^ (r + 1) * (r + 1) =
        (D₁ + r + 1) * D₀ * (Nat.choose (D₁ + r) r * D₀ ^ r) := by
      rw [show D₁ + (r + 1) = D₁ + r + 1 by ring, pow_succ]
      have : Nat.choose (D₁ + r + 1) (r + 1) * (r + 1) = (D₁ + r + 1) * Nat.choose (D₁ + r) r := by
        rw [← e1]
      calc Nat.choose (D₁ + r + 1) (r + 1) * (D₀ ^ r * D₀) * (r + 1)
          = (Nat.choose (D₁ + r + 1) (r + 1) * (r + 1)) * (D₀ ^ r * D₀) := by ring
        _ = _ := by rw [this]; ring
    have hkey : (D₀ + r + 1) * D₁ ≤ (D₁ + r + 1) * D₀ := by nlinarith
    have hle : Nat.choose (D₀ + (r + 1)) (r + 1) * D₁ ^ (r + 1) * (r + 1) ≤
        Nat.choose (D₁ + (r + 1)) (r + 1) * D₀ ^ (r + 1) * (r + 1) := by
      rw [hA, hB]
      exact Nat.mul_le_mul hkey ih
    exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos r)

/-- **보조정리 128.0c (`exact_simplex_ratio_le_pow`)**: 정확한 단체 비율
    $$\frac{\binom{D_0 + r}{r}}{\binom{D_1 + r}{r}} \;\le\; \Bigl(\frac{D_0}{D_1}\Bigr)^r
      \qquad (1 \le D_1 \le D_0),$$
    즉 모듈 62의 `C_NK = 1 + (16 r / η)^r`에 들어있던 가짜 `r^r` 인자가 사라진다. -/
theorem exact_simplex_ratio_le_pow {D₀ D₁ : ℕ} (hD₁ : 1 ≤ D₁) (h : D₁ ≤ D₀) (r : ℕ) :
    (Nat.choose (D₀ + r) r : ℝ) / (Nat.choose (D₁ + r) r : ℝ) ≤ ((D₀ : ℝ) / (D₁ : ℝ)) ^ r := by
  have hnat := choose_mul_pow_le_choose_mul_pow h r
  have hC1 : (0 : ℝ) < (Nat.choose (D₁ + r) r : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hD1 : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
  have hreal : (Nat.choose (D₀ + r) r : ℝ) * (D₁ : ℝ) ^ r ≤
      (Nat.choose (D₁ + r) r : ℝ) * (D₀ : ℝ) ^ r := by exact_mod_cast hnat
  rw [div_pow, div_le_div_iff₀ hC1 (pow_pos hD1 r)]
  linarith [hreal]

end ConservationLaw30

/-! ## Section 2 (Part 2): 비서로소 삼각-피벗 Besicovitch–Kummer 독립성 -/

section TriangularPivot

/-- **정리 128.2 (`triangular_pivot_besicovitch_kummer_indep`)**:
    소수 `ℓ`, `q : Fin n → ℕ` (`q i ≥ 2`)와 삼각 피벗 소수열 `piv : Fin n → ℕ`
    (`piv i` 소수, `j < i → piv i ∤ q j`, `ℓ ∤ v_{piv i}(q i)`)이 주어지면,
    **쌍별 서로소 조건 없이도** 비자명 지수 `a` (`∃ i, ℓ ∤ a i`)에 대해
    `∏ i, q i ^ a i`는 결코 `ℓ`-제곱수가 아니다. -/
theorem triangular_pivot_besicovitch_kummer_indep {n ℓ : ℕ} (hℓ : ℓ.Prime)
    (q piv : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i) (hpiv : ∀ i, (piv i).Prime)
    (htri : ∀ i j : Fin n, j < i → ¬ (piv i ∣ q j))
    (hval : ∀ i, ¬ (ℓ ∣ padicValNat (piv i) (q i)))
    (a : Fin n → ℕ) (ha : ∃ i, ¬ (ℓ ∣ a i)) :
    ¬ ∃ m : ℕ, ∏ i, q i ^ a i = m ^ ℓ := by
  rintro ⟨m, hm⟩
  classical
  set S : Finset (Fin n) := Finset.univ.filter (fun i => ¬ (ℓ ∣ a i)) with hS
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := ha
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  set i₀ := S.max' hSne
  have hi₀ : ¬ (ℓ ∣ a i₀) := (Finset.mem_filter.mp (S.max'_mem hSne)).2
  have hgt : ∀ i, i₀ < i → ℓ ∣ a i := by
    intro i hi
    by_contra hni
    have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni⟩
    exact absurd (S.le_max' i hmem) (not_le.mpr hi)
  set P := piv i₀
  have hq0 : ∀ i, q i ≠ 0 := fun i => by have := hq i; omega
  have hprod_ne : ∏ i, q i ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hq0 i)
  -- factorization of the product at `P`
  have hfac : (∏ i, q i ^ a i).factorization P = ∑ i, a i * (q i).factorization P := by
    rw [Nat.factorization_prod fun i _ => pow_ne_zero _ (hq0 i), Finset.sum_apply']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hfac_m : (m ^ ℓ).factorization P = ℓ * m.factorization P := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hdvd_total : ℓ ∣ ∑ i, a i * (q i).factorization P := by
    rw [← hfac, hm, hfac_m]; exact Dvd.intro _ rfl
  have hrest : ℓ ∣ ∑ i ∈ Finset.univ.erase i₀, a i * (q i).factorization P := by
    refine Finset.dvd_sum fun i hi => ?_
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h0 : (q i).factorization P = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (htri i₀ i hlt)
      rw [h0, mul_zero]; exact dvd_zero ℓ
    · exact Dvd.dvd.mul_right (hgt i hlt) _
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => a i * (q i).factorization P)
    (Finset.mem_univ i₀)
  have hlead : ℓ ∣ a i₀ * (q i₀).factorization P := by
    have h := (Nat.dvd_add_right hrest).mp (by rw [add_comm, hsplit]; exact hdvd_total)
    exact h
  rcases (Nat.Prime.dvd_mul hℓ).mp hlead with h | h
  · exact hi₀ h
  · apply hval i₀
    rw [Nat.factorization_def _ (hpiv i₀)] at h
    rw [Nat.padicValNat_def]
    exact h

/-- 보조정리 128.2a: 서로 다른 소수들의 거듭제곱곱의 정확한 소인수 지수. -/
lemma factorization_prod_prime_pow (P : Finset ℕ) (hP : ∀ r ∈ P, r.Prime) (e : ℕ → ℕ) (p : ℕ) :
    (∏ r ∈ P, r ^ e r).factorization p = if p ∈ P then e p else 0 := by
  classical
  rw [Nat.factorization_prod fun r hr => pow_ne_zero _ (hP r hr).ne_zero,
    Finset.sum_apply']
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  split_ifs with hp
  · rw [Finset.sum_eq_single p]
    · rw [(hP p hp).factorization_self, mul_one]
    · intro r hr hrp
      rw [(hP r hr).factorization, Finsupp.single_eq_of_ne hrp.symm, mul_zero]
    · intro h; exact absurd hp h
  · refine Finset.sum_eq_zero fun r hr => ?_
    have hrp : r ≠ p := fun h => hp (h ▸ hr)
    rw [(hP r hr).factorization, Finsupp.single_eq_of_ne hrp.symm, mul_zero]

/-- **따름정리 128.2b (`ap_two_base_triangular_pivot_besicovitch`)**:
    등차수열 부치 `v_p = a + k_p * b`를 재군집한 2-기저
    `B₁ = ∏_{p ∈ P} p`, `B₂ = ∏_{p ∈ P} p ^ (k p)`는 (`k p₀ = 0`인 최소 지점 `p₀`과
    `ℓ ∤ k p₁`인 원시성 지점 `p₁`이 존재하면) 서로소가 아님에도
    (`1 ≤ k p → p ∣ gcd B₁ B₂`) 순서 `(q₀, q₁) = (B₂, B₁)`가 삼각-피벗 조건을 만족하고,
    따라서 비자명 `ℓ`-제곱 관계 `B₂ ^ a₀ * B₁ ^ a₁ = m ^ ℓ`가 존재하지 않는다. -/
theorem ap_two_base_triangular_pivot_besicovitch {ℓ : ℕ} (hℓ : ℓ.Prime)
    (P : Finset ℕ) (hP : ∀ r ∈ P, r.Prime) (k : ℕ → ℕ)
    {p₀ p₁ : ℕ} (hp₀ : p₀ ∈ P) (hk₀ : k p₀ = 0) (hp₁ : p₁ ∈ P) (hk₁ : ¬ (ℓ ∣ k p₁)) :
    (∀ r ∈ P, 1 ≤ k r → r ∣ Nat.gcd (∏ s ∈ P, s) (∏ s ∈ P, s ^ k s)) ∧
    (∀ a : Fin 2 → ℕ, (∃ i, ¬ (ℓ ∣ a i)) →
      ¬ ∃ m : ℕ, (∏ s ∈ P, s ^ k s) ^ a 0 * (∏ s ∈ P, s) ^ a 1 = m ^ ℓ) := by
  classical
  set B₁ := ∏ s ∈ P, s
  set B₂ := ∏ s ∈ P, s ^ k s
  have hB₁ : B₁ = ∏ s ∈ P, s ^ (fun _ => 1) s := by simp [B₁]
  have hB₁_ne : B₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr => (hP r hr).ne_zero
  have hB₂_ne : B₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr => pow_ne_zero _ (hP r hr).ne_zero
  have hfac₁ : ∀ r ∈ P, B₁.factorization r = 1 := by
    intro r hr; rw [hB₁, factorization_prod_prime_pow P hP]; simp [hr]
  have hfac₂ : ∀ r ∈ P, B₂.factorization r = k r := by
    intro r hr; rw [factorization_prod_prime_pow P hP]; simp [hr]
  refine ⟨?_, ?_⟩
  · intro r hr hkr
    have h1 : r ∣ B₁ := Finset.dvd_prod_of_mem _ hr
    have h2 : r ∣ B₂ := by
      have : r ∣ r ^ k r := dvd_pow_self r (by omega)
      exact dvd_trans this (Finset.dvd_prod_of_mem (fun s => s ^ k s) hr)
    exact Nat.dvd_gcd h1 h2
  · intro a ha
    -- `B₁ ≥ 2` since `p₀ ∣ B₁`
    have hB₁_ge : 2 ≤ B₁ := by
      have h := Nat.le_of_dvd (Nat.pos_of_ne_zero hB₁_ne) (Finset.dvd_prod_of_mem (fun s => s) hp₀)
      exact le_trans (hP p₀ hp₀).two_le h
    have hB₂_ge : 2 ≤ B₂ := by
      have hk1pos : 1 ≤ k p₁ := by
        by_contra h0; push Not at h0
        exact hk₁ (by rw [show k p₁ = 0 by omega]; exact dvd_zero ℓ)
      have hdvd : p₁ ∣ B₂ := dvd_trans (dvd_pow_self p₁ (by omega))
        (Finset.dvd_prod_of_mem (fun s => s ^ k s) hp₁)
      exact le_trans (hP p₁ hp₁).two_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hB₂_ne) hdvd)
    have key := triangular_pivot_besicovitch_kummer_indep hℓ ![B₂, B₁] ![p₁, p₀]
      (by intro i; fin_cases i <;> simp [hB₁_ge, hB₂_ge])
      (by intro i; fin_cases i <;> simp [hP p₀ hp₀, hP p₁ hp₁])
      (by
        intro i j hji
        fin_cases i <;> fin_cases j <;> simp at hji ⊢
        -- remaining: `¬ p₀ ∣ B₂`
        intro hdvd
        have h := (Nat.Prime.dvd_iff_one_le_factorization (hP p₀ hp₀) hB₂_ne).mp hdvd
        rw [hfac₂ p₀ hp₀, hk₀] at h
        omega)
      (by
        intro i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          rw [Nat.padicValNat_def, ← Nat.factorization_def _ (hP p₁ hp₁), hfac₂ p₁ hp₁]
          exact hk₁
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [Nat.padicValNat_def, ← Nat.factorization_def _ (hP p₀ hp₀), hfac₁ p₀ hp₀]
          exact fun h => (Nat.Prime.one_lt hℓ).ne' (Nat.eq_one_of_dvd_one h))
      a ha
    simpa [Fin.prod_univ_two] using key

end TriangularPivot


/-! ## Section 3 (Part 2 — Theorem 128.1): 나눗셈-사슬 붕괴 (`E_chain ≪ E_dist`) 아르키메데스 교량 `abc` -/

section ChainCollapse

open scoped Classical

private lemma log_add_two_nonneg_m128 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.log (x + 2) :=
  Real.log_nonneg (by linarith only [hx])

/-- `e : Fin K → ℕ` 뒤에 사슬 앵커 집합 `A`의 광선 `a ∈ A`를 덧붙인 확장 광선 함수. -/
noncomputable def multiConeAppendChainRays {K : ℕ} (e : Fin K → ℕ) (A : Finset ℕ) :
    Fin (K + A.card) → ℕ :=
  Fin.append e (fun i => A.orderEmbOfFin rfl i)

/-- **`(D, M)`-나눗셈-사슬 덮개**: 잔여 소인수 `p ∈ S_rem` 중 `v_p(m) ≥ 2`인 모든 `p`에 대해
    앵커 `a ∈ A` (`a ≥ 1`)와 단계 `1 ≤ j ≤ M`이 존재하여 `D * v_p(m) = j * a`.
    (예: 사슬 `v ∈ {u, 2u, …, M u}`는 단일 앵커 `a = D u`로 덮인다!) -/
def IsChainCover (S_small : Finset ℕ) (D N : ℕ) {K : ℕ} (e : Fin K → ℕ) (m : ℕ)
    (A : Finset ℕ) (M : ℕ) : Prop :=
  ∀ p ∈ multiConeRemPrimes S_small D N e m, 2 ≤ m.factorization p →
    ∃ a ∈ A, 1 ≤ a ∧ ∃ j : ℕ, 1 ≤ j ∧ j ≤ M ∧ D * m.factorization p = j * a

/-- **핵심 보조정리 128.1a (사슬 주입)**: `(D, M)`-사슬 덮개 `A`가 주어지면,
    `S_small_1 := multiConeSmallExpand S_small D N e m 1`, `e' := e ++ A`, `N' := max N M`에서
    새 잔여 집합이 항등적으로 공집합이 된다. -/
theorem multiConeRemPrimes_empty_of_chainCover {S_small : Finset ℕ} {D N K : ℕ}
    {e : Fin K → ℕ} {m : ℕ} {A : Finset ℕ} {M : ℕ}
    (hcov : IsChainCover S_small D N e m A M) :
    multiConeRemPrimes (multiConeSmallExpand S_small D N e m 1) D (max N M)
      (multiConeAppendChainRays e A) m = ∅ := by
  set e' := multiConeAppendChainRays e A
  ext p
  simp only [Finset.notMem_empty, iff_false]
  intro hp
  obtain ⟨hpf, hp_not_S, hp_not_cone⟩ := Finset.mem_filter.mp hp
  have hp_not_S0 : p ∉ S_small := fun h => hp_not_S (Finset.mem_union_left _ h)
  have hp_not_cone0 : ¬ inMultiRatCone D N e m p := by
    rintro ⟨i, hi_pos, j, hj1, hjN, heq⟩
    apply hp_not_cone
    refine ⟨Fin.castAdd A.card i, ?_⟩
    have he'_left : e' (Fin.castAdd A.card i) = e i := by
      dsimp only [e', multiConeAppendChainRays]
      exact Fin.append_left e _ i
    rw [he'_left]
    exact ⟨hi_pos, j, hj1, le_trans hjN (le_max_left N M), heq⟩
  have hp_rem : p ∈ multiConeRemPrimes S_small D N e m :=
    Finset.mem_filter.mpr ⟨hpf, hp_not_S0, hp_not_cone0⟩
  have hv_gt : 1 < m.factorization p := by
    by_contra hle
    push Not at hle
    exact hp_not_S (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_rem, hle⟩))
  obtain ⟨a, haA, ha1, j, hj1, hjM, heq⟩ := hcov p hp_rem (by omega)
  have hrange := Finset.range_orderEmbOfFin A rfl
  have ha_in_range : a ∈ Set.range (A.orderEmbOfFin rfl) := by rw [hrange]; exact haA
  obtain ⟨idx, hidx⟩ := ha_in_range
  apply hp_not_cone
  refine ⟨Fin.natAdd K idx, ?_⟩
  have he'_right : e' (Fin.natAdd K idx) = a := by
    dsimp only [e', multiConeAppendChainRays]
    rw [Fin.append_right e _ idx]
    exact hidx
  rw [he'_right]
  exact ⟨ha1, j, hj1, le_trans hjM (le_max_right N M), heq⟩

lemma multiConeRemRad_eq_one_of_chainCover {S_small : Finset ℕ} {D N K : ℕ}
    {e : Fin K → ℕ} {m : ℕ} {A : Finset ℕ} {M : ℕ}
    (hcov : IsChainCover S_small D N e m A M) :
    multiConeRemRad (multiConeSmallExpand S_small D N e m 1) D (max N M)
      (multiConeAppendChainRays e A) m = 1 := by
  unfold multiConeRemRad
  rw [multiConeRemPrimes_empty_of_chainCover hcov, Finset.prod_empty]

attribute [local irreducible] multiConeWeight

/-- **주정리 128.1 (`unconditional_chain_cover_multiCone_archimedean_and_composite_abc`)**:
    **나눗셈-사슬 붕괴에 의한 순수 다항로그 아르키메데스 교량 `abc` 주정리!**
    임의의 `(D, M)`-사슬 덮개 `A` (`IsChainCover`)에 대해, 모듈 127의 정리 127.1에서
    고유-부치 개수 `ν_rem = |V_dist|` (고유-부치 엔트로피 `E_dist`)이 **사슬 앵커 개수 `|A|`**로
    대체된다: `W_chain := multiConeWeight (K + |A|) (max N M) R`.
    `M`-단계 사슬 `{u, 2u, …, M u}` 전체가 단 1개의 광선으로 붕괴하므로 `|A| ≪ ν_rem`이 가능하며,
    `|A|`와 `M`이 함께 유계(또는 `M ≤ (log R)^{O(1)}`)이면 **순수 다항로그 `(log R)^{O(K + |A|)}`**를 얻는다. -/
theorem unconditional_chain_cover_multiCone_archimedean_and_composite_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D N K : ℕ) (e : Fin K → ℕ) (S_small : Finset ℕ) (x y z : ℕ) (A : Finset ℕ) (M : ℕ),
        1 ≤ D → 1 ≤ x → 1 ≤ y → 1 ≤ z →
        x.Coprime y → x.Coprime z → y.Coprime z →
        (x + y = z ∨ x + z = y) →
        IsChainCover S_small D N e (x * y) A M →
        let N' : ℕ := max N M
        let M_sm : ℕ := coneSmallPart S_small (x * y * z)
        let R_rem : ℕ := multiConeRemRad S_small D N e (x * y)
        let R : ℕ := rad (x * y * z)
        let L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
        let L_rem : ℝ := Real.log ((R_rem : ℝ) + 2)
        let L_cn : ℝ := (N' : ℝ) * Real.log ((R : ℝ) + 2) + 2
        let W_chain : ℝ := multiConeWeight (K + A.card) N' R
        let P_z : ℕ := bridgePrimeSum S_small D N z
        Real.log ((max y z : ℕ) : ℝ) ≤
          C * (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_chain * (L_sm + L_rem) ^ (2 : ℕ) *
            (Real.log ((D : ℝ) + 2) + Real.log ((P_z : ℝ) + 2) +
              Real.log (L_sm + L_rem + 2) + Real.log (W_chain + 2)) ^ (3 : ℕ) := by
  obtain ⟨C, hC_pos, hmain⟩ := unconditional_archimedean_bridge_one_side_collapse_abc 1
  refine ⟨C, hC_pos, fun D N K e S_small x y z A M hD hx hy hz hcop_xy hcop_xz hcop_yz hrel hcov => ?_⟩
  intro N' M_sm R_rem R L_sm L_rem L_cn W_chain P_z
  set S_small_1 := multiConeSmallExpand S_small D N e (x * y) 1
  set e' := multiConeAppendChainRays e A
  have hrem1 : multiConeRemRad S_small_1 D N' e' (x * y) ≤ 1 := by
    rw [multiConeRemRad_eq_one_of_chainCover hcov]
  have hbound := hmain D N' (K + A.card) e' S_small_1 x y z hD hx hy hz hcop_xy hcop_xz hcop_yz
    hrel hrem1
  dsimp only at hbound
  have hP_le : bridgePrimeSum S_small_1 D N' z ≤ P_z :=
    bridgePrimeSum_mono_subset_N Finset.subset_union_left (le_max_left N M)
  have hcop_xyz : (x * y).Coprime z := Nat.Coprime.mul_left hcop_xz hcop_yz
  have hxy_pos : 1 ≤ x * y := Nat.mul_pos hx hy
  have hMsm'_le : coneSmallPart S_small_1 (x * y * z) ≤ M_sm * R_rem := by
    rw [coneSmallPart_mul_of_coprime_m127 hxy_pos hz hcop_xyz,
        coneSmallPart_multiConeSmallExpand_coprime_eq 1 hcop_xyz]
    have hMsm_eq : M_sm = coneSmallPart S_small (x * y) * coneSmallPart S_small z :=
      coneSmallPart_mul_of_coprime_m127 hxy_pos hz hcop_xyz
    have hxy_le : coneSmallPart S_small_1 (x * y) ≤ coneSmallPart S_small (x * y) * R_rem := by
      simpa only [pow_one] using coneSmallPart_multiConeSmallExpand_le (S_small := S_small)
        (D := D) (N := N) (e := e) (x * y) 1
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
  have hLsm'_nn : 0 ≤ Real.log ((coneSmallPart S_small_1 (x * y * z) : ℝ) + 2) :=
    log_add_two_nonneg_m128 (Nat.cast_nonneg _)
  have hLsm_nn : 0 ≤ L_sm + L_rem := by
    have h1 : 0 ≤ L_sm := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
    have h2 : 0 ≤ L_rem := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
    linarith only [h1, h2]
  have hW_ge2 : 2 ≤ W_chain := multiConeWeight_ge_two (K + A.card) N' R
  have hW_pos : 0 < W_chain := by linarith only [hW_ge2]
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
        mul_nonneg (Nat.cast_nonneg _) (log_add_two_nonneg_m128 (Nat.cast_nonneg _))
      dsimp only [L_cn]; linarith only [this]
    positivity
  have hf2 : (Real.log ((coneSmallPart S_small_1 (x * y * z) : ℝ) + 2)) ^ (2 : ℕ) ≤
      (L_sm + L_rem) ^ (2 : ℕ) :=
    pow_le_pow_left₀ hLsm'_nn hLsm'_le 2
  have hf3_nn : 0 ≤ Real.log ((D : ℝ) + 2) + Real.log ((bridgePrimeSum S_small_1 D N' z : ℝ) + 2) +
      Real.log (Real.log ((coneSmallPart S_small_1 (x * y * z) : ℝ) + 2) + 2) +
      Real.log (W_chain + 2) := by
    have a1 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
    have a2 : 0 ≤ Real.log ((bridgePrimeSum S_small_1 D N' z : ℝ) + 2) :=
      log_add_two_nonneg_m128 (Nat.cast_nonneg _)
    have a3 : 0 ≤ Real.log (Real.log ((coneSmallPart S_small_1 (x * y * z) : ℝ) + 2) + 2) :=
      log_add_two_nonneg_m128 hLsm'_nn
    have a4 : 0 ≤ Real.log (W_chain + 2) := log_add_two_nonneg_m128 hW_pos.le
    linarith only [a1, a2, a3, a4]
  have hf3 : (Real.log ((D : ℝ) + 2) + Real.log ((bridgePrimeSum S_small_1 D N' z : ℝ) + 2) +
        Real.log (Real.log ((coneSmallPart S_small_1 (x * y * z) : ℝ) + 2) + 2) +
        Real.log (W_chain + 2)) ^ (3 : ℕ) ≤
      (Real.log ((D : ℝ) + 2) + Real.log ((P_z : ℝ) + 2) +
        Real.log (L_sm + L_rem + 2) + Real.log (W_chain + 2)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ hf3_nn (by linarith only [hlogP_le, hlogLsm_le]) 3
  refine le_trans hbound ?_
  have hm1 := mul_le_mul_of_nonneg_left hf1 hC_pos.le
  have hm2 := mul_le_mul_of_nonneg_right hm1 hW_pos.le
  have hhm2_nn : 0 ≤ C * (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_chain :=
    mul_nonneg (mul_nonneg hC_pos.le (le_trans hf1_nn hf1)) hW_pos.le
  have hm3 := mul_le_mul hm2 hf2 (sq_nonneg _) hhm2_nn
  have hhm3_nn : 0 ≤ C * (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_chain * (L_sm + L_rem) ^ (2 : ℕ) :=
    mul_nonneg hhm2_nn (sq_nonneg _)
  exact mul_le_mul hm3 hf3 (pow_nonneg hf3_nn 3) hhm3_nn

/-- 정준 2진-핵(dyadic-core) 사슬 앵커: `A_dy := {D * oddPart(v) : v ∈ V_dist}`
    (`oddPart(v) = v / 2^{v_2(v)}`). -/
noncomputable def dyadicChainAnchors (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) (m : ℕ) : Finset ℕ :=
  (multiConeDistinctVals S_small D N e m).image (fun v => D * (v / 2 ^ (v.factorization 2)))

/-- **보조정리 128.1b (자동 정준 2진-핵 사슬 덮개)**: 모든 `v ∈ V_dist`의 2-부분이
    `2^{v_2(v)} ≤ M`이면 `A_dy`는 `(D, M)`-사슬 덮개이고 `|A_dy| ≤ ν_rem = |V_dist|`. -/
theorem dyadicChainAnchors_isChainCover {S_small : Finset ℕ} {D N K : ℕ}
    {e : Fin K → ℕ} {m M : ℕ} (hD : 1 ≤ D)
    (h2 : ∀ v ∈ multiConeDistinctVals S_small D N e m, 2 ^ (v.factorization 2) ≤ M) :
    IsChainCover S_small D N e m (dyadicChainAnchors S_small D N e m) M ∧
      (dyadicChainAnchors S_small D N e m).card ≤ (multiConeDistinctVals S_small D N e m).card := by
  refine ⟨?_, Finset.card_image_le⟩
  intro p hp hv2
  set v := m.factorization p
  have hvmem : v ∈ multiConeDistinctVals S_small D N e m :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, hv2⟩
  have hv_ne : v ≠ 0 := by omega
  have hdecomp : 2 ^ (v.factorization 2) * (v / 2 ^ (v.factorization 2)) = v :=
    Nat.ordProj_mul_ordCompl_eq_self v 2
  have hodd_pos : 1 ≤ v / 2 ^ (v.factorization 2) := by
    rcases Nat.eq_zero_or_pos (v / 2 ^ (v.factorization 2)) with h0 | h0
    · rw [h0, mul_zero] at hdecomp; exact absurd hdecomp.symm hv_ne
    · exact h0
  refine ⟨D * (v / 2 ^ (v.factorization 2)), Finset.mem_image.mpr ⟨v, hvmem, rfl⟩,
    Nat.mul_le_mul hD hodd_pos |>.trans_eq' (by ring), 2 ^ (v.factorization 2),
    Nat.one_le_two_pow, h2 v hvmem, ?_⟩
  calc D * v = D * (2 ^ (v.factorization 2) * (v / 2 ^ (v.factorization 2))) := by rw [hdecomp]
    _ = 2 ^ (v.factorization 2) * (D * (v / 2 ^ (v.factorization 2))) := by ring

/-- **따름정리 128.1c (`unconditional_dyadic_core_chain_collapse_archimedean_abc`)**:
    정준 2진-핵 덮개 `A_dy`를 정리 128.1에 대입: 모든 `v ∈ V_dist`의 2-부분이 `≤ M`이면
    `W = multiConeWeight (K + |A_dy|) (max N M) R` (`|A_dy| ≤ ν_rem`)로 동일한 상계가 성립한다. -/
theorem unconditional_dyadic_core_chain_collapse_archimedean_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D N K : ℕ) (e : Fin K → ℕ) (S_small : Finset ℕ) (x y z : ℕ) (M : ℕ),
        1 ≤ D → 1 ≤ x → 1 ≤ y → 1 ≤ z →
        x.Coprime y → x.Coprime z → y.Coprime z →
        (x + y = z ∨ x + z = y) →
        (∀ v ∈ multiConeDistinctVals S_small D N e (x * y), 2 ^ (v.factorization 2) ≤ M) →
        let A := dyadicChainAnchors S_small D N e (x * y)
        let N' : ℕ := max N M
        let M_sm : ℕ := coneSmallPart S_small (x * y * z)
        let R_rem : ℕ := multiConeRemRad S_small D N e (x * y)
        let R : ℕ := rad (x * y * z)
        let L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
        let L_rem : ℝ := Real.log ((R_rem : ℝ) + 2)
        let L_cn : ℝ := (N' : ℝ) * Real.log ((R : ℝ) + 2) + 2
        let W_chain : ℝ := multiConeWeight (K + A.card) N' R
        let P_z : ℕ := bridgePrimeSum S_small D N z
        A.card ≤ (multiConeDistinctVals S_small D N e (x * y)).card ∧
        Real.log ((max y z : ℕ) : ℝ) ≤
          C * (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_chain * (L_sm + L_rem) ^ (2 : ℕ) *
            (Real.log ((D : ℝ) + 2) + Real.log ((P_z : ℝ) + 2) +
              Real.log (L_sm + L_rem + 2) + Real.log (W_chain + 2)) ^ (3 : ℕ) := by
  obtain ⟨C, hC_pos, hmain⟩ := unconditional_chain_cover_multiCone_archimedean_and_composite_abc
  refine ⟨C, hC_pos, fun D N K e S_small x y z M hD hx hy hz hcop_xy hcop_xz hcop_yz hrel h2 => ?_⟩
  obtain ⟨hcov, hcard⟩ := dyadicChainAnchors_isChainCover (M := M) hD h2
  exact ⟨hcard, hmain D N K e S_small x y z _ M hD hx hy hz hcop_xy hcop_xz hcop_yz hrel hcov⟩

end ChainCollapse

/-! ## Section 3b (Part 2b): 사슬 엔트로피 `E_chain(A)` 및 합성-전단 비유계 제3항 `abc` (Module 126+127 연동) -/

section ChainCollapseCompositeSheared

open scoped Classical

private lemma log_three_ge_one_m128 : (1 : ℝ) ≤ Real.log 3 := by
  have h : Real.exp 1 ≤ (3 : ℝ) := by linarith only [Real.exp_one_lt_d9]
  have h1 := Real.log_le_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at h1

private lemma log_two_le_07_m128 : Real.log 2 ≤ 0.694 := by
  linarith only [Real.log_two_lt_d9]

private lemma log2R_gt_one_m128 (x : ℝ) : 1 < log2R x := by
  unfold log2R
  have h : Real.exp 1 < max 3 (Real.log x) :=
    lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) (le_max_left 3 _)
  have := Real.log_lt_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at this

/-- 사슬 앵커 집합 `A`의 **사슬 엔트로피**:
    `E_chain(A) := ∑_{a ∈ A, a ≥ 2} log a`. -/
noncomputable def chainCoverEntropy (A : Finset ℕ) : ℝ :=
  ∑ a ∈ A.filter (2 ≤ ·), Real.log (a : ℝ)

lemma chainCoverEntropy_nonneg (A : Finset ℕ) : 0 ≤ chainCoverEntropy A := by
  unfold chainCoverEntropy
  refine Finset.sum_nonneg fun a ha => ?_
  have ha2 : 2 ≤ a := (Finset.mem_filter.mp ha).2
  exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))

lemma chainCoverEntropy_mono {A B : Finset ℕ} (hAB : A ⊆ B) :
    chainCoverEntropy A ≤ chainCoverEntropy B := by
  unfold chainCoverEntropy
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hAB) fun a ha _ => ?_
  have ha2 : 2 ≤ a := (Finset.mem_filter.mp ha).2
  exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))

private lemma sum_image_le_sum_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (g : β → ℝ) (hg : ∀ x ∈ s, 0 ≤ g (f x)) :
    ∑ b ∈ s.image f, g b ≤ ∑ x ∈ s, g (f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    have hgs : ∀ x ∈ s, 0 ≤ g (f x) := fun x hx => hg x (Finset.mem_insert_of_mem hx)
    have hga : 0 ≤ g (f a) := hg a (Finset.mem_insert_self a s)
    by_cases hmem : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hmem]
      linarith only [ih hgs, hga]
    · rw [Finset.sum_insert hmem]
      linarith only [ih hgs]

/-- **보조정리 128.1e0 (`chainCoverEntropy_dyadic_le_distinctValEntropy`)**:
    `D = 1`일 때 정준 2진-핵 덮개 `A_dy`의 사슬 엔트로피는 항상 고유-부치 엔트로피 이하이다:
    `E_chain(A_dy) ≤ E_dist(S_rem)`. -/
theorem chainCoverEntropy_dyadic_le_distinctValEntropy (S_small : Finset ℕ) (N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) (m : ℕ) :
    chainCoverEntropy (dyadicChainAnchors S_small 1 N e m) ≤
      multiConeDistinctValEntropy S_small 1 N e m := by
  set V := multiConeDistinctVals S_small 1 N e m
  set f : ℕ → ℕ := fun v => 1 * (v / 2 ^ (v.factorization 2))
  have h1 : chainCoverEntropy (dyadicChainAnchors S_small 1 N e m) ≤
      ∑ a ∈ V.image f, Real.log (a : ℝ) := by
    unfold chainCoverEntropy dyadicChainAnchors
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a ha _ => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    have hv2 : 2 ≤ v := (Finset.mem_filter.mp hv).2
    have hdecomp : 2 ^ (v.factorization 2) * (v / 2 ^ (v.factorization 2)) = v :=
      Nat.ordProj_mul_ordCompl_eq_self v 2
    have hodd_pos : 1 ≤ v / 2 ^ (v.factorization 2) := by
      rcases Nat.eq_zero_or_pos (v / 2 ^ (v.factorization 2)) with h0 | h0
      · rw [h0, mul_zero] at hdecomp; omega
      · exact h0
    exact Real.log_nonneg (by exact_mod_cast (by rw [one_mul]; exact hodd_pos : 1 ≤ 1 * (v / 2 ^ (v.factorization 2))))
  have h2 : ∑ a ∈ V.image f, Real.log (a : ℝ) ≤ ∑ v ∈ V, Real.log ((f v : ℕ) : ℝ) := by
    refine sum_image_le_sum_of_nonneg V f (fun a => Real.log (a : ℝ)) fun v hv => ?_
    have hv2 : 2 ≤ v := (Finset.mem_filter.mp hv).2
    have hdecomp : 2 ^ (v.factorization 2) * (v / 2 ^ (v.factorization 2)) = v :=
      Nat.ordProj_mul_ordCompl_eq_self v 2
    have hodd_pos : 1 ≤ v / 2 ^ (v.factorization 2) := by
      rcases Nat.eq_zero_or_pos (v / 2 ^ (v.factorization 2)) with h0 | h0
      · rw [h0, mul_zero] at hdecomp; omega
      · exact h0
    exact Real.log_nonneg (by exact_mod_cast (by dsimp only [f]; rw [one_mul]; exact hodd_pos : 1 ≤ f v))
  have h3 : ∑ v ∈ V, Real.log ((f v : ℕ) : ℝ) ≤ multiConeDistinctValEntropy S_small 1 N e m := by
    unfold multiConeDistinctValEntropy
    refine Finset.sum_le_sum fun v hv => ?_
    have hv2 : 2 ≤ v := (Finset.mem_filter.mp hv).2
    have hdecomp : 2 ^ (v.factorization 2) * (v / 2 ^ (v.factorization 2)) = v :=
      Nat.ordProj_mul_ordCompl_eq_self v 2
    have hodd_pos : 1 ≤ v / 2 ^ (v.factorization 2) := by
      rcases Nat.eq_zero_or_pos (v / 2 ^ (v.factorization 2)) with h0 | h0
      · rw [h0, mul_zero] at hdecomp; omega
      · exact h0
    have hfv_le : f v ≤ v := by
      dsimp only [f]; rw [one_mul]; exact Nat.div_le_self v _
    have hfv_pos : 0 < f v := by dsimp only [f]; rw [one_mul]; omega
    exact Real.log_le_log (by exact_mod_cast hfv_pos) (by exact_mod_cast hfv_le)
  exact le_trans h1 (le_trans h2 h3)

/-- 보조정리 128.1e1 (최소 사슬 덮개 추출): 임의의 `(D, M)`-사슬 덮개 `A`에서
    부분집합 `A_min ⊆ A`를 추출하여 `IsChainCover ... A_min M`,
    `A_min.card ≤ (multiConeRemPrimes ...).card`, 및 `E_chain(A_min) ≤ E_chain(A)`를 동시에 만족시킨다. -/
lemma exists_minimal_chainCover {S_small : Finset ℕ} {D N K : ℕ}
    {e : Fin K → ℕ} {m : ℕ} {A : Finset ℕ} {M : ℕ}
    (hcov : IsChainCover S_small D N e m A M) :
    ∃ A_min : Finset ℕ, A_min ⊆ A ∧
      IsChainCover S_small D N e m A_min M ∧
      A_min.card ≤ (multiConeRemPrimes S_small D N e m).card ∧
      chainCoverEntropy A_min ≤ chainCoverEntropy A := by
  set S_ge2 := (multiConeRemPrimes S_small D N e m).filter (fun p => 2 ≤ m.factorization p)
  let chooseAnchor : ℕ → ℕ := fun p =>
    if h : p ∈ multiConeRemPrimes S_small D N e m ∧ 2 ≤ m.factorization p then
      Classical.choose (hcov p h.1 h.2)
    else 0
  set A_min := S_ge2.image chooseAnchor
  have hsub : A_min ⊆ A := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    have hcond := Finset.mem_filter.mp hp
    dsimp only [chooseAnchor]
    simp only [hcond]
    exact (Classical.choose_spec (hcov p hcond.1 hcond.2)).1
  refine ⟨A_min, hsub, ?_, ?_, chainCoverEntropy_mono hsub⟩
  · intro p hp hv2
    have hcond : p ∈ multiConeRemPrimes S_small D N e m ∧ 2 ≤ m.factorization p := ⟨hp, hv2⟩
    have hspec := Classical.choose_spec (hcov p hp hv2)
    refine ⟨chooseAnchor p, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr hcond, rfl⟩, ?_⟩
    dsimp only [chooseAnchor]
    simp only [hcond]
    exact hspec.2
  · exact le_trans Finset.card_image_le (Finset.card_filter_le _ _)

/-- 보조정리 128.1e2 (임계치 사슬 주입): `(D, M)`-사슬 덮개 `A` (`1 ≤ D`, `1 ≤ M`)와
    임계치 `T ≥ 1`에 대해 `A_gt := A.filter (T < ·)`만 광선으로 추가하고
    `S_small_{MT} := multiConeSmallExpand S_small D N e m (M * T)`로 확장하면
    새 잔여 집합이 항등적으로 공집합(`∅`)이 된다! -/
theorem multiConeRemPrimes_empty_of_chainCover_threshold {S_small : Finset ℕ} {D N K : ℕ}
    {e : Fin K → ℕ} {m : ℕ} {A : Finset ℕ} {M T : ℕ}
    (hD : 1 ≤ D) (hM : 1 ≤ M) (hT : 1 ≤ T)
    (hcov : IsChainCover S_small D N e m A M) :
    multiConeRemPrimes (multiConeSmallExpand S_small D N e m (M * T)) D (max N M)
      (multiConeAppendChainRays e (A.filter (T < ·))) m = ∅ := by
  set A_gt := A.filter (T < ·)
  set e' := multiConeAppendChainRays e A_gt
  ext p
  simp only [Finset.notMem_empty, iff_false]
  intro hp
  obtain ⟨hpf, hp_not_S, hp_not_cone⟩ := Finset.mem_filter.mp hp
  have hp_not_S0 : p ∉ S_small := fun h => hp_not_S (Finset.mem_union_left _ h)
  have hp_not_cone0 : ¬ inMultiRatCone D N e m p := by
    rintro ⟨i, hi_pos, j, hj1, hjN, heq⟩
    apply hp_not_cone
    refine ⟨Fin.castAdd A_gt.card i, ?_⟩
    have he'_left : e' (Fin.castAdd A_gt.card i) = e i := by
      dsimp only [e', multiConeAppendChainRays]
      exact Fin.append_left e _ i
    rw [he'_left]
    exact ⟨hi_pos, j, hj1, le_trans hjN (le_max_left N M), heq⟩
  have hp_rem : p ∈ multiConeRemPrimes S_small D N e m :=
    Finset.mem_filter.mpr ⟨hpf, hp_not_S0, hp_not_cone0⟩
  have hv_gt : M * T < m.factorization p := by
    by_contra hle
    push Not at hle
    exact hp_not_S (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_rem, hle⟩))
  have hMT_ge1 : 1 ≤ M * T := Nat.mul_pos hM hT
  obtain ⟨a, haA, ha1, j, hj1, hjM, heq⟩ := hcov p hp_rem (by omega)
  have ha_gt : T < a := by
    by_contra hale
    push Not at hale
    have h1 : j * a ≤ M * T := Nat.mul_le_mul hjM hale
    have h2 : m.factorization p ≤ D * m.factorization p := Nat.le_mul_of_pos_left _ hD
    omega
  have ha_mem : a ∈ A_gt := Finset.mem_filter.mpr ⟨haA, ha_gt⟩
  have hrange := Finset.range_orderEmbOfFin A_gt rfl
  have ha_in_range : a ∈ Set.range (A_gt.orderEmbOfFin rfl) := by rw [hrange]; exact ha_mem
  obtain ⟨idx, hidx⟩ := ha_in_range
  apply hp_not_cone
  refine ⟨Fin.natAdd K idx, ?_⟩
  have he'_right : e' (Fin.natAdd K idx) = a := by
    dsimp only [e', multiConeAppendChainRays]
    rw [Fin.append_right e _ idx]
    exact hidx
  rw [he'_right]
  exact ⟨ha1, j, hj1, le_trans hjM (le_max_right N M), heq⟩

/-- 보조정리 128.1e3: 임계치 `T := ⌊exp G_chain⌋₊`에서 `|A_{>T}| * L_tot ≤ G_chain`. -/
lemma chainCoverGt_card_mul_log_le_G (A : Finset ℕ) (N' R : ℕ) :
    let E_ch : ℝ := chainCoverEntropy A
    let L_tot : ℝ := log2R ((R : ℝ) + 2) + Real.log ((N' : ℝ) + 2)
    let G_ch : ℝ := Real.sqrt (E_ch * L_tot)
    let T : ℕ := ⌊Real.exp G_ch⌋₊
    1 ≤ T ∧ (T : ℝ) ≤ Real.exp G_ch ∧
      ((A.filter (T < ·)).card : ℝ) * L_tot ≤ G_ch := by
  intro E_ch L_tot G_ch T
  have hE_nn : 0 ≤ E_ch := chainCoverEntropy_nonneg A
  have hL_gt1 : 1 < L_tot := by
    have h1 := log2R_gt_one_m128 ((R : ℝ) + 2)
    have h2 : 0 ≤ Real.log ((N' : ℝ) + 2) := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
    dsimp only [L_tot]; linarith only [h1, h2]
  have hG_nn : 0 ≤ G_ch := Real.sqrt_nonneg _
  have hT_ge1 : 1 ≤ T := Nat.le_floor (by simpa using Real.one_le_exp hG_nn)
  have hT_le : (T : ℝ) ≤ Real.exp G_ch := Nat.floor_le (Real.exp_pos G_ch).le
  refine ⟨hT_ge1, hT_le, ?_⟩
  by_cases hE0 : E_ch = 0
  · have hA2_empty : A.filter (2 ≤ ·) = ∅ := by
      by_contra hne
      obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have ha2 : 2 ≤ a := (Finset.mem_filter.mp ha).2
      have hlog_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
      have hle : Real.log (a : ℝ) ≤ E_ch := by
        unfold E_ch chainCoverEntropy
        exact Finset.single_le_sum (fun u hu => Real.log_nonneg
          (by exact_mod_cast (by have := (Finset.mem_filter.mp hu).2; omega : 1 ≤ u))) ha
      linarith only [hE0, hlog_pos, hle]
    have hAgt_empty : A.filter (T < ·) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro haA hTlt
      have h2 : 2 ≤ a := by omega
      have hmem : a ∈ A.filter (2 ≤ ·) := Finset.mem_filter.mpr ⟨haA, h2⟩
      rw [hA2_empty] at hmem
      exact Finset.notMem_empty a hmem
    rw [hAgt_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact hG_nn
  · have hE_pos : 0 < E_ch := lt_of_le_of_ne hE_nn (Ne.symm hE0)
    have hG_pos : 0 < G_ch := Real.sqrt_pos.mpr (mul_pos hE_pos (by linarith only [hL_gt1]))
    have hsum_ge : ((A.filter (T < ·)).card : ℝ) * G_ch ≤ E_ch := by
      calc ((A.filter (T < ·)).card : ℝ) * G_ch
          = ∑ _a ∈ A.filter (T < ·), G_ch := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ A.filter (T < ·), Real.log (a : ℝ) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha_gt : T < a := (Finset.mem_filter.mp ha).2
            have ha_real : Real.exp G_ch < (a : ℝ) := by
              have hlt : Real.exp G_ch < (T : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp G_ch)
              have ha_ge : (T : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (by omega : T + 1 ≤ a)
              linarith only [hlt, ha_ge]
            have hlog := Real.log_lt_log (Real.exp_pos G_ch) ha_real
            rw [Real.log_exp] at hlog
            exact hlog.le
        _ ≤ E_ch := by
            unfold E_ch chainCoverEntropy
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a ha _ => ?_
            · obtain ⟨haA, hTlt⟩ := Finset.mem_filter.mp ha
              exact Finset.mem_filter.mpr ⟨haA, by omega⟩
            · exact Real.log_nonneg (by exact_mod_cast (by have := (Finset.mem_filter.mp ha).2; omega : 1 ≤ a))
    have hmul : ((A.filter (T < ·)).card : ℝ) * L_tot * G_ch ≤ G_ch * G_ch := by
      have hsq : G_ch * G_ch = E_ch * L_tot :=
        Real.mul_self_sqrt (mul_nonneg hE_nn (by linarith only [hL_gt1]))
      rw [hsq]
      have h := mul_le_mul_of_nonneg_right hsum_ge (by linarith only [hL_gt1] : 0 ≤ L_tot)
      linarith only [h]
    exact le_of_mul_le_mul_right hmul hG_pos

attribute [local irreducible] multiConeWeight

/-- **주정리 128.1b (`unconditional_composite_sheared_chain_cover_unbounded_third_term_abc`)**:
    **모듈 126–127 합성-전단 비유계 제3항 `abc`의 나눗셈-사슬 덮개 붕괴!**
    임의의 `(1, M)`-사슬 덮개 `A` (`IsChainCover S_small 1 N e (x * y) A M`)에 대해,
    모듈 126의 지수 부치-엔트로피 항 `exp(520 * G_N)`이 완전히 소멸(`= 1`)하고
    `W_chain := multiConeWeight (K + |A|) (max N M) R_xy`로 대체된다 (제3항 `z`는 완전 비유계 `exp(C_M * E_M)`). -/
theorem unconditional_composite_sheared_chain_cover_unbounded_third_term_abc :
    ∃ C₀ C_M : ℝ, 0 < C₀ ∧ 0 < C_M ∧
      ∀ {K N x y z T_z M : ℕ} (e : Fin K → ℕ) (S_small A : Finset ℕ),
        1 ≤ x → 1 ≤ y → 1 ≤ z →
        x.Coprime y → x.Coprime z → y.Coprime z →
        (x + y = z ∨ y + z = x) → 1 ≤ T_z →
        IsChainCover S_small 1 N e (x * y) A M →
        let N' : ℕ := max N M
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
        let W_chain : ℝ := multiConeWeight (K + A.card) N' R_xy
        let E_M : ℝ := Real.log ((M_z : ℝ) + 2) *
          ((log3R ((M_z : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_z : ℝ) + 2))
        let U_poly : ℝ := Real.log (W_chain + 2) + Real.log (L_sm + L1R + 2) +
          Real.log ((T_z : ℝ) + 2) + Real.log ((N' : ℝ) + 2) + 2
        Real.log (c_max : ℝ) ≤
          C₀ * Real.exp (C_M * E_M) * W_chain *
            ((T_z : ℝ) + 1) * ((N' : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) *
            (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) := by
  obtain ⟨C₁, C_M, hC₁_pos, hCM_pos, h126⟩ :=
    unconditional_composite_sheared_multiCone_valEntropy_unbounded_third_term_abc
  refine ⟨32 * C₁, C_M, by positivity, hCM_pos, ?_⟩
  intro K N x y z T_z M e S_small A hx hy hz hxy hxz hyz hrel hTz hcov
    N' R R_xy R_rem M_sm M_z c_max L1R L1R_xy L_sm L_rem W_chain E_M U_poly
  set S_small_1 := multiConeSmallExpand S_small 1 N e (x * y) 1
  set e' := multiConeAppendChainRays e A
  have hbound := h126 (K := K + A.card) (N := N') (x := x) (y := y) (z := z) (T_z := T_z)
    e' S_small_1 hx hy hz hxy hxz hyz hrel hTz
  dsimp only at hbound
  have hrem_empty : multiConeRemPrimes S_small_1 1 N' e' (x * y) = ∅ :=
    multiConeRemPrimes_empty_of_chainCover hcov
  have hEval0 : multiConeValEntropy S_small_1 1 N' e' (x * y) = 0 := by
    unfold multiConeValEntropy; rw [hrem_empty, Finset.sum_empty]
  have hRrem1 : multiConeRemRad S_small_1 1 N' e' (x * y) = 1 :=
    multiConeRemRad_eq_one_of_chainCover hcov
  rw [hEval0, hRrem1] at hbound
  simp only [zero_mul, Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one] at hbound
  set L_sm' : ℝ := Real.log ((coneSmallPart S_small_1 (x * y) : ℝ) + 2)
  have hW_ge2 : 2 ≤ W_chain := multiConeWeight_ge_two (K + A.card) N' R_xy
  have hMsm_pos : 1 ≤ M_sm := coneSmallPart_pos S_small (x * y)
  have hLsm_ge_log3 : Real.log 3 ≤ L_sm :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2))
  have hLsm_ge1 : 1 ≤ L_sm := le_trans log_three_ge_one_m128 hLsm_ge_log3
  have hLrem_nn : 0 ≤ L_rem := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
  have hLsm'_nn : 0 ≤ L_sm' := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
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
  have hL1R_nn : 0 ≤ L1R := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
  have hlog_Lsm' : Real.log (L_sm' + L1R + 2) ≤ 1 + Real.log (L_sm + L1R + 2) := by
    have h1 : L_sm' + L1R + 2 ≤ 2 * (L_sm + L1R + 2) := by
      linarith only [hLsm'_le, hLrem_le_L1R, hLsm_ge1, hL1R_nn]
    have hlog := Real.log_le_log (by linarith only [hLsm'_nn, hL1R_nn]) h1
    rw [Real.log_mul (by norm_num) (by linarith only [hLsm_ge1, hL1R_nn])] at hlog
    linarith only [hlog, log_two_le_07_m128]
  set U' : ℝ := Real.log (W_chain + 2) + Real.log (L_sm' + L1R + 2) +
    Real.log ((T_z : ℝ) + 2) + Real.log ((N' : ℝ) + 2) + 2
  have hU_ge2 : 2 ≤ U_poly := by
    have a1 : 0 ≤ Real.log (W_chain + 2) := Real.log_nonneg (by linarith only [hW_ge2])
    have a2 : 0 ≤ Real.log (L_sm + L1R + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hL1R_nn])
    have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
    have a4 : 0 ≤ Real.log ((N' : ℝ) + 2) := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
    dsimp only [U_poly]; linarith only [a1, a2, a3, a4]
  have hU'_nn : 0 ≤ U' := by
    have a1 : 0 ≤ Real.log (W_chain + 2) := Real.log_nonneg (by linarith only [hW_ge2])
    have a2 : 0 ≤ Real.log (L_sm' + L1R + 2) := Real.log_nonneg (by linarith only [hLsm'_nn, hL1R_nn])
    have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
    have a4 : 0 ≤ Real.log ((N' : ℝ) + 2) := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
    dsimp only [U']; linarith only [a1, a2, a3, a4]
  have hU'_le : U' ≤ 2 * U_poly := by
    dsimp only [U', U_poly] at hU_ge2 ⊢
    linarith only [hlog_Lsm', hU_ge2]
  have hcube_U' : U' ^ (3 : ℕ) ≤ 8 * U_poly ^ (3 : ℕ) := by
    have h1 := pow_le_pow_left₀ hU'_nn hU'_le 3
    rw [mul_pow] at h1; norm_num at h1; exact h1
  set P_pre : ℝ := C₁ * Real.exp (C_M * E_M) * W_chain * ((T_z : ℝ) + 1) * ((N' : ℝ) + 1) *
    L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ)
  have hPpre_nn : 0 ≤ P_pre := by
    have hLxy_nn : 0 ≤ L1R_xy := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
    have hW_nn : 0 ≤ W_chain := by linarith only [hW_ge2]
    have hexp_nn : 0 ≤ Real.exp (C_M * E_M) := (Real.exp_pos _).le
    positivity
  have hm1 := mul_le_mul_of_nonneg_left hsq_Lsum hPpre_nn
  have hm2 := mul_le_mul hm1 hcube_U' (pow_nonneg hU'_nn 3)
    (mul_nonneg hPpre_nn (mul_nonneg (by norm_num) (sq_nonneg _)))
  refine le_trans hbound (le_trans hm2 ?_)
  have heq : P_pre * (4 * (L_sm + L_rem) ^ (2 : ℕ)) * (8 * U_poly ^ (3 : ℕ)) =
      32 * C₁ * Real.exp (C_M * E_M) * W_chain * ((T_z : ℝ) + 1) * ((N' : ℝ) + 1) *
        L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) := by
    dsimp only [P_pre]; ring
  linarith only [heq]

/-- **따름정리 128.1d (`unconditional_composite_sheared_dyadic_core_chain_collapse_abc`)**:
    정준 2진-핵 덮개 `A_dy`를 합성-전단 비유계 제3항 `abc`에 직접 적용한다
    (`|A_dy| ≤ ν_rem`, `E_chain(A_dy) ≤ E_dist`). -/
theorem unconditional_composite_sheared_dyadic_core_chain_collapse_abc :
    ∃ C₀ C_M : ℝ, 0 < C₀ ∧ 0 < C_M ∧
      ∀ {K N x y z T_z M : ℕ} (e : Fin K → ℕ) (S_small : Finset ℕ),
        1 ≤ x → 1 ≤ y → 1 ≤ z →
        x.Coprime y → x.Coprime z → y.Coprime z →
        (x + y = z ∨ y + z = x) → 1 ≤ T_z →
        (∀ v ∈ multiConeDistinctVals S_small 1 N e (x * y), 2 ^ (v.factorization 2) ≤ M) →
        let A := dyadicChainAnchors S_small 1 N e (x * y)
        let N' : ℕ := max N M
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
        let W_chain : ℝ := multiConeWeight (K + A.card) N' R_xy
        let E_M : ℝ := Real.log ((M_z : ℝ) + 2) *
          ((log3R ((M_z : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_z : ℝ) + 2))
        let U_poly : ℝ := Real.log (W_chain + 2) + Real.log (L_sm + L1R + 2) +
          Real.log ((T_z : ℝ) + 2) + Real.log ((N' : ℝ) + 2) + 2
        A.card ≤ (multiConeDistinctVals S_small 1 N e (x * y)).card ∧
        chainCoverEntropy A ≤ multiConeDistinctValEntropy S_small 1 N e (x * y) ∧
        Real.log (c_max : ℝ) ≤
          C₀ * Real.exp (C_M * E_M) * W_chain *
            ((T_z : ℝ) + 1) * ((N' : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) *
            (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) := by
  obtain ⟨C₀, C_M, hC₀, hCM, hmain⟩ :=
    unconditional_composite_sheared_chain_cover_unbounded_third_term_abc
  refine ⟨C₀, C_M, hC₀, hCM, ?_⟩
  intro K N x y z T_z M e S_small hx hy hz hxy hxz hyz hrel hTz h2
  obtain ⟨hcov, hcard⟩ := dyadicChainAnchors_isChainCover (M := M) le_rfl h2
  exact ⟨hcard, chainCoverEntropy_dyadic_le_distinctValEntropy S_small N e (x * y),
    hmain e S_small (dyadicChainAnchors S_small 1 N e (x * y)) hx hy hz hxy hxz hyz hrel hTz hcov⟩

/-- **주정리 128.1e (`unconditional_composite_sheared_chain_entropy_unbounded_third_term_abc`)**:
    **임계치 분할 사슬-엔트로피 `E_chain(A)` 합성-전단 비유계 제3항 `abc`!**
    임의의 `(1, M)`-사슬 덮개 `A` (`1 ≤ M`, `|A|`에 대한 상한 가정 불필요!)에 대해,
    정리 127.3의 고유-부치 엔트로피 `E_dist`를 사슬 엔트로피 `E_chain(A) = ∑_{a ∈ A, a ≥ 2} log a`로
    직접 대체한다 (`exp(705 * G_chain)`). -/
theorem unconditional_composite_sheared_chain_entropy_unbounded_third_term_abc :
    ∃ C₀ C_M : ℝ, 0 < C₀ ∧ 0 < C_M ∧
      ∀ {K N x y z T_z M : ℕ} (e : Fin K → ℕ) (S_small A : Finset ℕ),
        1 ≤ x → 1 ≤ y → 1 ≤ z →
        x.Coprime y → x.Coprime z → y.Coprime z →
        (x + y = z ∨ y + z = x) → 1 ≤ T_z → 1 ≤ M →
        IsChainCover S_small 1 N e (x * y) A M →
        let N' : ℕ := max N M
        let R : ℕ := rad (x * y * z)
        let R_xy : ℕ := rad (x * y)
        let R_rem : ℕ := multiConeRemRad S_small 1 N e (x * y)
        let E_ch : ℝ := chainCoverEntropy A
        let M_sm : ℕ := coneSmallPart S_small (x * y)
        let M_z : ℕ := ∏ p ∈ largeValPrimes z T_z, p
        let c_max : ℕ := max x (max y z)
        let L1R : ℝ := Real.log ((R : ℝ) + 2)
        let L1R_xy : ℝ := Real.log ((R_xy : ℝ) + 2)
        let L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
        let L_rem : ℝ := Real.log ((R_rem : ℝ) + 2)
        let G_ch : ℝ := Real.sqrt (E_ch * (log2R ((R_xy : ℝ) + 2) + Real.log ((N' : ℝ) + 2)))
        let W_mc : ℝ := multiConeWeight K N' R_xy
        let E_M : ℝ := Real.log ((M_z : ℝ) + 2) *
          ((log3R ((M_z : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_z : ℝ) + 2))
        let U_poly : ℝ := Real.log (W_mc + 2) + Real.log (L_sm + L1R + 2) +
          Real.log ((T_z : ℝ) + 2) + Real.log ((N' : ℝ) + 2) + 2
        Real.log (c_max : ℝ) ≤
          C₀ * Real.exp (C_M * E_M) * Real.exp (705 * G_ch) * W_mc ^ (2 : ℕ) *
            ((T_z : ℝ) + 1) * ((N' : ℝ) + 1) ^ (3 : ℕ) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) *
            (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) := by
  obtain ⟨C₁, C_M, hC₁_pos, hCM_pos, h126⟩ :=
    unconditional_composite_sheared_multiCone_valEntropy_unbounded_third_term_abc
  obtain ⟨C₀, hC₀_eq⟩ : ∃ C₀ : ℝ, C₀ = C₁ * 4 * (705 : ℝ) ^ (3 : ℕ) := ⟨_, rfl⟩
  have hC₀_pos : 0 < C₀ := by rw [hC₀_eq]; positivity
  refine ⟨C₀, C_M, hC₀_pos, hCM_pos, ?_⟩
  intro K N x y z T_z M e S_small A hx hy hz hxy hxz hyz hrel hTz hM hcov
    N' R R_xy R_rem E_ch M_sm M_z c_max L1R L1R_xy L_sm L_rem G_ch W_mc E_M U_poly
  obtain ⟨A_min, _hsub, hcov_min, hcard_min, hE_min_le⟩ := exists_minimal_chainCover hcov
  set L_tot : ℝ := log2R ((R_xy : ℝ) + 2) + Real.log ((N' : ℝ) + 2)
  set G_min : ℝ := Real.sqrt (chainCoverEntropy A_min * L_tot)
  have hLtot_pos : 0 < L_tot := by
    have h1 := log2R_gt_one_m128 ((R_xy : ℝ) + 2)
    have h2 : 0 ≤ Real.log ((N' : ℝ) + 2) := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
    linarith only [h1, h2]
  have hGmin_nn : 0 ≤ G_min := Real.sqrt_nonneg _
  have hG_nn : 0 ≤ G_ch := Real.sqrt_nonneg _
  have hGmin_le : G_min ≤ G_ch :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hE_min_le hLtot_pos.le)
  set T : ℕ := ⌊Real.exp G_min⌋₊
  have hT_props := chainCoverGt_card_mul_log_le_G A_min N' R_xy
  have hT_ge1 : 1 ≤ T := hT_props.1
  have hT_le_exp : (T : ℝ) ≤ Real.exp G_min := hT_props.2.1
  set A_gt := A_min.filter (T < ·)
  set ν := A_gt.card
  set S_small_MT := multiConeSmallExpand S_small 1 N e (x * y) (M * T)
  set e' := multiConeAppendChainRays e A_gt
  have hbound := h126 (K := K + ν) (N := N') (x := x) (y := y) (z := z) (T_z := T_z)
    e' S_small_MT hx hy hz hxy hxz hyz hrel hTz
  dsimp only at hbound
  have hrem_empty : multiConeRemPrimes S_small_MT 1 N' e' (x * y) = ∅ :=
    multiConeRemPrimes_empty_of_chainCover_threshold le_rfl hM hT_ge1 hcov_min
  have hEval0 : multiConeValEntropy S_small_MT 1 N' e' (x * y) = 0 := by
    unfold multiConeValEntropy; rw [hrem_empty, Finset.sum_empty]
  have hRrem1 : multiConeRemRad S_small_MT 1 N' e' (x * y) = 1 := by
    unfold multiConeRemRad; rw [hrem_empty, Finset.prod_empty]
  rw [hEval0, hRrem1] at hbound
  simp only [zero_mul, Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one] at hbound
  -- Weight bound `W' ≤ W_mc^2 * exp(700 * G_ch)`
  set W' : ℝ := multiConeWeight (K + ν) N' R_xy
  have hν_le_2log : (ν : ℝ) ≤ 2 * Real.log ((R_xy : ℝ) + 2) := by
    have h1 : ν ≤ (multiConeRemPrimes S_small 1 N e (x * y)).card :=
      le_trans (Finset.card_filter_le _ _) hcard_min
    have h2 := multiConeRemPrimes_card_le_two_log_remRad S_small 1 N e (x * y)
    have h3 : multiConeRemRad S_small 1 N e (x * y) ≤ R_xy :=
      multiConeRemRad_le_rad S_small 1 N e (x * y)
    have hlog_le : Real.log ((multiConeRemRad S_small 1 N e (x * y) : ℝ) + 2) ≤
        Real.log ((R_xy : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : multiConeRemRad S_small 1 N e (x * y) + 2 ≤ R_xy + 2))
    have h1r : (ν : ℝ) ≤ ((multiConeRemPrimes S_small 1 N e (x * y)).card : ℝ) := by exact_mod_cast h1
    linarith only [h1r, h2, hlog_le]
  have hW'_le : W' ≤ W_mc ^ (2 : ℕ) * Real.exp (700 * G_ch) := by
    have hsp := multiConeWeight_add_nu_split K N' R_xy ν hν_le_2log
    refine le_trans hsp (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _))
    have hG := hT_props.2.2
    linarith only [hG, hGmin_le]
  set L_sm' : ℝ := Real.log ((coneSmallPart S_small_MT (x * y) : ℝ) + 2)
  have hW_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N' R_xy
  have hW'_ge2 : 2 ≤ W' := multiConeWeight_ge_two (K + ν) N' R_xy
  have hMsm_pos : 1 ≤ M_sm := coneSmallPart_pos S_small (x * y)
  have hLsm_ge_log3 : Real.log 3 ≤ L_sm :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2))
  have hLsm_ge1 : 1 ≤ L_sm := le_trans log_three_ge_one_m128 hLsm_ge_log3
  have hLrem_nn : 0 ≤ L_rem := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
  have hLsm'_nn : 0 ≤ L_sm' := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
  have hexp_ge1 : 1 ≤ Real.exp G_ch := Real.one_le_exp hG_nn
  have hM_le_N' : (M : ℝ) ≤ (N' : ℝ) + 1 := by
    have : M ≤ N' := le_max_right N M
    have : (M : ℝ) ≤ (N' : ℝ) := by exact_mod_cast this
    linarith only [this]
  have hN'1_ge1 : (1 : ℝ) ≤ (N' : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) N']
  have hMT_le : ((M * T : ℕ) : ℝ) ≤ ((N' : ℝ) + 1) * Real.exp G_ch := by
    rw [Nat.cast_mul]
    have hT_le_ch : (T : ℝ) ≤ Real.exp G_ch := le_trans hT_le_exp (Real.exp_le_exp.mpr hGmin_le)
    exact mul_le_mul hM_le_N' hT_le_ch (Nat.cast_nonneg _) (by positivity)
  have hLsm'_le : L_sm' ≤ ((N' : ℝ) + 1) * Real.exp G_ch * (L_sm + L_rem) := by
    have h1 := log_coneSmallPart_multiConeSmallExpand_le (S_small := S_small) (D := 1) (N := N) (e := e) (x * y) (M * T)
    have hprod_ge1 : 1 ≤ ((N' : ℝ) + 1) * Real.exp G_ch := by nlinarith only [hN'1_ge1, hexp_ge1]
    dsimp only [L_sm', L_sm, L_rem, M_sm, R_rem] at h1 ⊢
    nlinarith only [h1, hMT_le, hLsm_ge1, hLrem_nn, hprod_ge1]
  have hLsum_le : L_sm' + Real.log (((1 : ℕ) : ℝ) + 2) ≤
      2 * ((N' : ℝ) + 1) * Real.exp G_ch * (L_sm + L_rem) := by
    have hlog12 : Real.log (((1 : ℕ) : ℝ) + 2) = Real.log 3 := by norm_num
    rw [hlog12]
    have hprod_ge1 : 1 ≤ ((N' : ℝ) + 1) * Real.exp G_ch := by nlinarith only [hN'1_ge1, hexp_ge1]
    nlinarith only [hLsm'_le, hLsm_ge_log3, hLsm_ge1, hLrem_nn, hprod_ge1]
  have hsq_Lsum : (L_sm' + Real.log (((1 : ℕ) : ℝ) + 2)) ^ (2 : ℕ) ≤
      4 * ((N' : ℝ) + 1) ^ (2 : ℕ) * Real.exp (2 * G_ch) * (L_sm + L_rem) ^ (2 : ℕ) := by
    have hnn : 0 ≤ L_sm' + Real.log (((1 : ℕ) : ℝ) + 2) := by
      have : 0 ≤ Real.log (((1 : ℕ) : ℝ) + 2) := Real.log_nonneg (by norm_num)
      linarith only [hLsm'_nn, this]
    have h1 := pow_le_pow_left₀ hnn hLsum_le 2
    rw [mul_pow, mul_pow, mul_pow, ← Real.exp_natCast_mul] at h1
    rw [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num, show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num] at h1
    exact h1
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
  have hL1R_nn : 0 ≤ L1R := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
  have hlog_W' : Real.log (W' + 2) ≤ 1 + 2 * Real.log (W_mc + 2) + 700 * G_ch := by
    have h1 : W' + 2 ≤ 2 * ((W_mc + 2) ^ (2 : ℕ) * Real.exp (700 * G_ch)) := by
      have hexp700 : 1 ≤ Real.exp (700 * G_ch) := Real.one_le_exp (by positivity)
      have hsq : W_mc ^ (2 : ℕ) ≤ (W_mc + 2) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by linarith only [hW_ge2]) (by linarith) 2
      have hW2_ge4 : 4 ≤ (W_mc + 2) ^ (2 : ℕ) := by nlinarith only [hW_ge2]
      nlinarith only [hW'_le, hsq, hexp700, hW2_ge4]
    have hlog := Real.log_le_log (by linarith only [hW'_ge2]) h1
    rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp] at hlog
    push_cast at hlog; linarith only [hlog, log_two_le_07_m128]
  have hlog_Lsm' : Real.log (L_sm' + L1R + 2) ≤
      Real.log ((N' : ℝ) + 2) + G_ch + 1 + Real.log (L_sm + L1R + 2) := by
    have hprod_ge1 : 1 ≤ ((N' : ℝ) + 1) * Real.exp G_ch := by nlinarith only [hN'1_ge1, hexp_ge1]
    have h1 : L_sm' + L1R + 2 ≤ 2 * (((N' : ℝ) + 2) * Real.exp G_ch) * (L_sm + L1R + 2) := by
      have hsum_le : L_sm + L_rem + L1R + 2 ≤ 2 * (L_sm + L1R + 2) := by
        linarith only [hLrem_le_L1R, hLsm_ge1, hL1R_nn]
      have hN_le : ((N' : ℝ) + 1) * Real.exp G_ch ≤ ((N' : ℝ) + 2) * Real.exp G_ch := by
        nlinarith only [hexp_ge1]
      set F_scale : ℝ := ((N' : ℝ) + 1) * Real.exp G_ch
      have hF1 : 1 ≤ F_scale := hprod_ge1
      have hstep1 : L_sm' + L1R + 2 ≤ F_scale * (L_sm + L_rem + L1R + 2) := by
        have : L1R + 2 ≤ F_scale * (L1R + 2) := by nlinarith only [hF1, hL1R_nn]
        linarith only [hLsm'_le, this]
      have hstep2 : F_scale * (L_sm + L_rem + L1R + 2) ≤ F_scale * (2 * (L_sm + L1R + 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (by linarith only [hF1])
      have hstep3 : F_scale * (2 * (L_sm + L1R + 2)) ≤
          (((N' : ℝ) + 2) * Real.exp G_ch) * (2 * (L_sm + L1R + 2)) :=
        mul_le_mul_of_nonneg_right hN_le (by linarith only [hLsm_ge1, hL1R_nn])
      linarith only [hstep1, hstep2, hstep3]
    have hlog := Real.log_le_log (by linarith only [hLsm'_nn, hL1R_nn]) h1
    rw [Real.log_mul (by positivity) (by linarith only [hLsm_ge1, hL1R_nn]),
        Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
    linarith only [hlog, log_two_le_07_m128]
  set U' : ℝ := Real.log (W' + 2) + Real.log (L_sm' + L1R + 2) +
    Real.log ((T_z : ℝ) + 2) + Real.log ((N' : ℝ) + 2) + 2
  have hU_ge2 : 2 ≤ U_poly := by
    have a1 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hW_ge2])
    have a2 : 0 ≤ Real.log (L_sm + L1R + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hL1R_nn])
    have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
    have a4 : 0 ≤ Real.log ((N' : ℝ) + 2) := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
    dsimp only [U_poly]; linarith only [a1, a2, a3, a4]
  have hU'_nn : 0 ≤ U' := by
    have a1 : 0 ≤ Real.log (W' + 2) := Real.log_nonneg (by linarith only [hW'_ge2])
    have a2 : 0 ≤ Real.log (L_sm' + L1R + 2) := Real.log_nonneg (by linarith only [hLsm'_nn, hL1R_nn])
    have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
    have a4 : 0 ≤ Real.log ((N' : ℝ) + 2) := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
    dsimp only [U']; linarith only [a1, a2, a3, a4]
  have hU'_le : U' ≤ 705 * Real.exp G_ch * U_poly := by
    have hsum : U' ≤ 2 * U_poly + 701 * G_ch := by
      have a1 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hW_ge2])
      have a2 : 0 ≤ Real.log (L_sm + L1R + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hL1R_nn])
      have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
      have a4 : 0 ≤ Real.log ((N' : ℝ) + 2) := log_add_two_nonneg_m128 (Nat.cast_nonneg _)
      dsimp only [U', U_poly]
      linarith only [hlog_W', hlog_Lsm', a1, a2, a3, a4]
    have hexp_ge : 1 + G_ch ≤ Real.exp G_ch := by linarith only [Real.add_one_le_exp G_ch]
    nlinarith only [hsum, hexp_ge, hU_ge2, hG_nn]
  have hcube_U' : U' ^ (3 : ℕ) ≤ (705 : ℝ) ^ (3 : ℕ) * Real.exp (3 * G_ch) * U_poly ^ (3 : ℕ) := by
    have h1 := pow_le_pow_left₀ hU'_nn hU'_le 3
    rw [mul_pow, mul_pow, ← Real.exp_natCast_mul] at h1
    push_cast at h1; exact h1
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
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.exp_pos _).le) (sq_nonneg _)))
  refine le_trans hbd_re (le_trans hm3 ?_)
  have hexp_comb : Real.exp (700 * G_ch) * Real.exp (2 * G_ch) * Real.exp (3 * G_ch) =
      Real.exp (705 * G_ch) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hfin :
      K_fix * P_fix * (W_mc ^ (2 : ℕ) * Real.exp (700 * G_ch)) *
          (4 * ((N' : ℝ) + 1) ^ (2 : ℕ) * Real.exp (2 * G_ch) * (L_sm + L_rem) ^ (2 : ℕ)) *
          ((705 : ℝ) ^ (3 : ℕ) * Real.exp (3 * G_ch) * U_poly ^ (3 : ℕ)) =
        C₀ * Real.exp (C_M * E_M) * Real.exp (705 * G_ch) * W_mc ^ (2 : ℕ) *
          ((T_z : ℝ) + 1) * ((N' : ℝ) + 1) ^ (3 : ℕ) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) *
          (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) := by
    rw [hC₀_eq]; dsimp only [K_fix, P_fix]
    calc C₁ * Real.exp (C_M * E_M) *
            (((T_z : ℝ) + 1) * ((N' : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ)) *
            (W_mc ^ (2 : ℕ) * Real.exp (700 * G_ch)) *
            (4 * ((N' : ℝ) + 1) ^ (2 : ℕ) * Real.exp (2 * G_ch) * (L_sm + L_rem) ^ (2 : ℕ)) *
            ((705 : ℝ) ^ (3 : ℕ) * Real.exp (3 * G_ch) * U_poly ^ (3 : ℕ))
        = C₁ * 4 * (705 : ℝ) ^ (3 : ℕ) * Real.exp (C_M * E_M) *
            (Real.exp (700 * G_ch) * Real.exp (2 * G_ch) * Real.exp (3 * G_ch)) *
            W_mc ^ (2 : ℕ) * ((T_z : ℝ) + 1) * ((N' : ℝ) + 1) ^ (3 : ℕ) *
            L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) := by ring
      _ = _ := by rw [hexp_comb]
  linarith only [hfin]

end ChainCollapseCompositeSheared

/-! ## Section 4 (Part 3): 초특이 나쁜-`d` Coleman 수렴, 1차 강직성 및 Chabauty 배제 -/

section SuperspecialBadD

/-- 보조정리 128.3a (Coleman 항의 결손 부치 하계): `q ∤ j + 1`, `1 ≤ v_q(d t^p)`이고
    `k ≥ 1`에서 결손 `v_q(p k + j + 1) - v_q(C(2k, k)) ≤ k - 1`이면
    $$v_q(T_k) \;\ge\; (j + 1) v_q(t) + v_q(d t^p).$$ -/
theorem colemanTerm_padicVal_ge_of_defect {p d j q k : ℕ} [hq : Fact q.Prime]
    (hd : 1 ≤ d) {t : ℚ} (ht : t ≠ 0)
    (hα : 1 ≤ padicValRat q ((d : ℚ) * t ^ p)) (hk : 1 ≤ k)
    (hdef : (multiplicity q (p * k + j + 1) : ℤ) -
      (multiplicity q (Nat.choose (2 * k) k) : ℤ) ≤ (k : ℤ) - 1) :
    ((j + 1 : ℕ) : ℤ) * padicValRat q t + padicValRat q ((d : ℚ) * t ^ p) ≤
      padicValRat q (colemanTerm p d j k t) := by
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hα_eq : padicValRat q ((d : ℚ) * t ^ p) =
      padicValRat q (d : ℚ) + (p : ℤ) * padicValRat q t := by
    rw [padicValRat.mul hd_ne (pow_ne_zero _ ht), padicValRat.pow t]
  set n : ℕ := p * k + j + 1 with hn_def
  have hn_pos : 0 < n := by omega
  have hcb_ne : (Nat.centralBinom k : ℚ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos k).ne'
  have hdk_ne : ((d : ℚ) ^ k) ≠ 0 := pow_ne_zero k hd_ne
  have htn_ne : t ^ n ≠ 0 := pow_ne_zero n ht
  have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hcbv : padicValRat q (Nat.centralBinom k : ℚ) = (multiplicity q (Nat.choose (2 * k) k) : ℤ) := by
    rw [padicValRat.of_nat, Nat.centralBinom_eq_two_mul_choose]
  have hnv : padicValRat q (n : ℚ) = (multiplicity q n : ℤ) := padicValRat.of_nat
  have hval_eq : padicValRat q (colemanTerm p d j k t) =
      (multiplicity q (Nat.choose (2 * k) k) : ℤ) + (k : ℤ) * padicValRat q (d : ℚ) +
      (n : ℤ) * padicValRat q t - (multiplicity q n : ℤ) := by
    unfold colemanTerm
    rw [padicValRat.div (mul_ne_zero (mul_ne_zero hcb_ne hdk_ne) htn_ne) hn_ne,
      padicValRat.mul (mul_ne_zero hcb_ne hdk_ne) htn_ne, padicValRat.mul hcb_ne hdk_ne,
      padicValRat.pow t, padicValRat.pow (d : ℚ), hcbv, hnv]
  have hn_cast : (n : ℤ) = (p : ℤ) * (k : ℤ) + ((j + 1 : ℕ) : ℤ) := by
    rw [hn_def]; push_cast; ring
  rw [hval_eq, hn_cast]
  have hk1' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hk1 : (0 : ℤ) ≤ (k : ℤ) - 1 := by linarith
  have hαz : (1 : ℤ) ≤ padicValRat q (d : ℚ) + (p : ℤ) * padicValRat q t := by
    rw [← hα_eq]; exact hα
  rw [hα_eq]
  nlinarith [mul_le_mul_of_nonneg_left hαz hk1]

/-- 보조정리 128.3b: `p ≥ 5` 홀수, `p ∣ q + 1`인 소수 `q`는 `p < q`를 만족한다. -/
lemma superspecial_prime_gt {p q : ℕ} (hq : q.Prime) (hp5 : 5 ≤ p) (hp_odd : p % 2 = 1)
    (hpq : p ∣ q + 1) : p < q := by
  obtain ⟨c, hc⟩ := hpq
  rcases Nat.lt_or_ge c 2 with hc2 | hc2
  · interval_cases c
    · omega
    · -- `q = p - 1` is even and `≥ 4`
      have hq_even : 2 ∣ q := ⟨(p - 1) / 2, by omega⟩
      have := (Nat.Prime.eq_one_or_self_of_dvd hq 2 hq_even)
      omega
  · nlinarith

/-- 보조정리 128.3c (초특이 결손 한계): `p ≥ 5` 홀수, `2 j + 3 ≤ p`, `p ∣ q + 1`, `k ≥ 1`이면
    정리 127.5에 의해 `v_q(p k + j + 1) - v_q(C(2k, k)) ≤ k - 1`. -/
theorem superspecial_coleman_defect_le {p j q k : ℕ} [hq : Fact q.Prime]
    (hp5 : 5 ≤ p) (hp_odd : p % 2 = 1) (hj : 2 * j + 3 ≤ p) (hpq : p ∣ q + 1) (hk : 1 ≤ k) :
    (multiplicity q (p * k + j + 1) : ℤ) -
      (multiplicity q (Nat.choose (2 * k) k) : ℤ) ≤ (k : ℤ) - 1 := by
  have hhalf := cmTwist_superspecial_coleman_half_valuation_law (k := k) (by omega) hj hpq
  set s := multiplicity q (p * k + j + 1) with hs
  set v := multiplicity q (Nat.choose (2 * k) k)
  have hpq_lt : p < q := superspecial_prime_gt hq.out hp5 hp_odd hpq
  have hsk : s ≤ 1 ∨ s ≤ k := by
    by_cases hs1 : s ≤ 1
    · exact Or.inl hs1
    · right
      have hdvd : q ^ s ∣ p * k + j + 1 := pow_multiplicity_dvd q (p * k + j + 1)
      have hle : q ^ s ≤ p * k + j + 1 := Nat.le_of_dvd (by omega) hdvd
      have hq3 : 3 ≤ q := by omega
      have h3 : 3 ^ (s - 1) ≤ q ^ (s - 1) := Nat.pow_le_pow_left hq3 _
      have hqs : q ^ s = q * q ^ (s - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hlt : p * 3 ^ (s - 1) < p * (k + 1) := by
        calc p * 3 ^ (s - 1) < q * 3 ^ (s - 1) :=
              Nat.mul_lt_mul_of_pos_right hpq_lt (pow_pos (by norm_num) _)
          _ ≤ q * q ^ (s - 1) := Nat.mul_le_mul_left _ h3
          _ = q ^ s := hqs.symm
          _ ≤ p * k + j + 1 := hle
          _ < p * (k + 1) := by rw [mul_add, mul_one]; omega
      have hk3 : 3 ^ (s - 1) < k + 1 := Nat.lt_of_mul_lt_mul_left hlt
      have hsl : s - 1 < 3 ^ (s - 1) := Nat.lt_pow_self (by norm_num)
      omega
  have : s ≤ v + (k - 1) := by omega
  have hz : (s : ℤ) ≤ (v : ℤ) + ((k : ℤ) - 1) := by
    have h1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by rw [Nat.cast_sub hk]; simp
    rw [← h1]; exact_mod_cast this
  linarith

/-- 보조정리 128.3d: 모든 `s ≥ 3`에 대해 `5 * (s / 2) + 2 < 2 ^ s`. -/
lemma five_mul_half_add_two_lt_two_pow {s : ℕ} (hs : 3 ≤ s) : 5 * (s / 2) + 2 < 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h8 : 8 ≤ 2 ^ n := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    rw [pow_succ]
    omega

/-- 보조정리 128.3e (비활성 결손 한계, `C_{5,d}`): `(q % 5 = 2 ∧ j = 0) ∨ (q % 5 = 3 ∧ j = 1)`,
    `k ≥ 1`이면 정리 127.6에 의해 `v_q(5 k + j + 1) - v_q(C(2k, k)) ≤ k - 1`. -/
theorem inert_quintic_coleman_defect_le {q j k : ℕ} [hq : Fact q.Prime]
    (hcase : (q % 5 = 2 ∧ j = 0) ∨ (q % 5 = 3 ∧ j = 1)) (hk : 1 ≤ k) :
    (multiplicity q (5 * k + j + 1) : ℤ) -
      (multiplicity q (Nat.choose (2 * k) k) : ℤ) ≤ (k : ℤ) - 1 := by
  obtain ⟨hhalf, htwo, _⟩ := cmQuintic_inert_halfChannel_cubic_integrality (k := k) hcase
  set s := multiplicity q (5 * k + j + 1)
  set v := multiplicity q (Nat.choose (2 * k) k)
  have hj1 : j ≤ 1 := by rcases hcase with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have key : s ≤ v + (k - 1) := by
    by_cases hs2 : s ≤ 2
    · interval_cases s
      · omega
      · omega
      · have := htwo rfl; omega
    · push Not at hs2
      have hdvd : q ^ s ∣ 5 * k + j + 1 := pow_multiplicity_dvd q (5 * k + j + 1)
      have hle : q ^ s ≤ 5 * k + j + 1 := Nat.le_of_dvd (by omega) hdvd
      have h2 : 2 ^ s ≤ q ^ s := Nat.pow_le_pow_left hq.out.two_le s
      have hlt := five_mul_half_add_two_lt_two_pow (s := s) (by omega)
      have hk_ge : s / 2 + 1 ≤ k := by
        by_contra hcon
        push Not at hcon
        have : 5 * k + j + 1 ≤ 5 * (s / 2) + 2 := by omega
        omega
      omega
  have hz : (s : ℤ) ≤ (v : ℤ) + ((k : ℤ) - 1) := by
    have h1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by rw [Nat.cast_sub hk]; simp
    rw [← h1]; exact_mod_cast key
  linarith

/-- 보조정리 128.3f: `colemanTrunc p d j t 0 = t^(j+1) / (j+1)`. -/
lemma colemanTrunc_zero_eq (p d j : ℕ) (t : ℚ) :
    colemanTrunc p d j t 0 = t ^ (j + 1) / ((j + 1 : ℕ) : ℚ) := by
  unfold colemanTrunc colemanTerm
  simp [Nat.centralBinom]

/-- **일반 정리 128.3g (결손 한계로부터의 Coleman 절단 적분 정확 부치 & 1차 강직성)**:
    `q ∤ j + 1`, `1 ≤ v_q(d t^p)`이고 모든 `k ≥ 1`에서 결손 한계가 성립하면, 모든 `N`에 대해
    1. `colemanTrunc p d j t N ≠ 0`,
    2. `v_q(colemanTrunc p d j t N) = (j + 1) v_q(t)`,
    3. `colemanTrunc p d j t N - t^{j+1}/(j+1) = 0` 이거나 그 부치가 `≥ (j + 1) v_q(t) + v_q(d t^p)`. -/
theorem colemanTrunc_exact_of_defect {p d j q : ℕ} [hq : Fact q.Prime]
    (hd : 1 ≤ d) (hqj : ¬ q ∣ j + 1) {t : ℚ} (ht : t ≠ 0)
    (hα : 1 ≤ padicValRat q ((d : ℚ) * t ^ p))
    (hdef : ∀ k, 1 ≤ k → (multiplicity q (p * k + j + 1) : ℤ) -
      (multiplicity q (Nat.choose (2 * k) k) : ℤ) ≤ (k : ℤ) - 1) (N : ℕ) :
    colemanTrunc p d j t N ≠ 0 ∧
      padicValRat q (colemanTrunc p d j t N) = ((j + 1 : ℕ) : ℤ) * padicValRat q t ∧
      (colemanTrunc p d j t N - t ^ (j + 1) / ((j + 1 : ℕ) : ℚ) = 0 ∨
        ((j + 1 : ℕ) : ℤ) * padicValRat q t + padicValRat q ((d : ℚ) * t ^ p) ≤
          padicValRat q (colemanTrunc p d j t N - t ^ (j + 1) / ((j + 1 : ℕ) : ℚ))) := by
  set T0 : ℚ := t ^ (j + 1) / ((j + 1 : ℕ) : ℚ) with hT0
  set B : ℤ := ((j + 1 : ℕ) : ℤ) * padicValRat q t + padicValRat q ((d : ℚ) * t ^ p) with hB
  have hj1_ne : ((j + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hT0_ne : T0 ≠ 0 := div_ne_zero (pow_ne_zero _ ht) hj1_ne
  have hT0_val : padicValRat q T0 = ((j + 1 : ℕ) : ℤ) * padicValRat q t := by
    rw [hT0, padicValRat.div (pow_ne_zero _ ht) hj1_ne, padicValRat.pow t, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd hqj]
    simp
  have hB_gt : padicValRat q T0 < B := by rw [hT0_val, hB]; linarith
  have hterm_ne : ∀ k, colemanTerm p d j k t ≠ 0 := by
    intro k
    unfold colemanTerm
    have hcb_ne : (Nat.centralBinom k : ℚ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos _).ne'
    have hd_ne : ((d : ℚ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : d ≠ 0))
    have hden_ne : ((p * k + j + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p * k + j + 1 ≠ 0)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hcb_ne hd_ne) (pow_ne_zero _ ht)) hden_ne
  -- Part 3 (first-order rigidity) by induction
  have hrig : ∀ N, colemanTrunc p d j t N - T0 = 0 ∨ B ≤ padicValRat q (colemanTrunc p d j t N - T0) := by
    intro N
    induction N with
    | zero => left; rw [colemanTrunc_zero_eq]; ring
    | succ N ih =>
      have hstep : colemanTrunc p d j t (N + 1) - T0 =
          (colemanTrunc p d j t N - T0) + colemanTerm p d j (N + 1) t := by
        unfold colemanTrunc; rw [Finset.sum_range_succ]; ring
      have hTk : B ≤ padicValRat q (colemanTerm p d j (N + 1) t) :=
        colemanTerm_padicVal_ge_of_defect hd ht hα (by omega) (hdef (N + 1) (by omega))
      rw [hstep]
      by_cases hsum : (colemanTrunc p d j t N - T0) + colemanTerm p d j (N + 1) t = 0
      · exact Or.inl hsum
      · right
        rcases ih with h0 | hge
        · rw [h0, zero_add]; exact hTk
        · exact le_trans (le_min hge hTk) (padicValRat.min_le_padicValRat_add hsum)
  -- Parts 1–2
  have hexact : colemanTrunc p d j t N ≠ 0 ∧
      padicValRat q (colemanTrunc p d j t N) = ((j + 1 : ℕ) : ℤ) * padicValRat q t := by
    have hsplit : colemanTrunc p d j t N = T0 + (colemanTrunc p d j t N - T0) := by ring
    set R := colemanTrunc p d j t N - T0 with hR
    by_cases hR_ne' : R = 0
    · rw [hsplit, hR_ne', add_zero]; exact ⟨hT0_ne, hT0_val⟩
    · have hR_ne : R ≠ 0 := hR_ne'
      have hge : B ≤ padicValRat q R := (hrig N).resolve_left hR_ne
      have hlt : padicValRat q T0 < padicValRat q R := lt_of_lt_of_le hB_gt hge
      have hsum_ne : T0 + R ≠ 0 := by
        intro h0
        have heq : T0 = -R := eq_neg_of_add_eq_zero_left h0
        have hv := congrArg (padicValRat q) heq
        rw [padicValRat.neg] at hv
        exact hlt.ne hv
      rw [hsplit]
      refine ⟨hsum_ne, ?_⟩
      rw [padicValRat.add_eq_min hsum_ne hT0_ne hR_ne hlt.ne, min_eq_left hlt.le, hT0_val]
  exact ⟨hexact.1, hexact.2, hrig N⟩

/-- **정리 128.3 (`superspecial_colemanTrunc_exact_of_dtp_val_ge_one`)**:
    **모듈 81의 `1 ≤ v_q(t)` 가정을 `1 ≤ v_q(d t^p)`로 상향!**
    모든 홀수 `p ≥ 5`, `2 j + 3 ≤ p`, 초특이 소수 `q ≡ -1 (mod p)` (`p ∣ q + 1`),
    `d ≥ 1`, `t ≠ 0` (`v_q(t) = 0, v_q(d) = 1` 또는 `v_q(t) < 0`도 허용!)에 대해 모든 `N`에서:
    1. `colemanTrunc p d j t N ≠ 0`,
    2. `v_q(colemanTrunc p d j t N) = (j + 1) v_q(t)`,
    3. 날카로운 1차 강직성: `I_{j,N}(t) - t^{j+1}/(j+1) = 0` 이거나
       `v_q(I_{j,N}(t) - t^{j+1}/(j+1)) ≥ (j + 1) v_q(t) + v_q(d t^p)`. -/
theorem superspecial_colemanTrunc_exact_of_dtp_val_ge_one {p d j q : ℕ} [hq : Fact q.Prime]
    (hp5 : 5 ≤ p) (hp_odd : p % 2 = 1) (hj : 2 * j + 3 ≤ p) (hpq : p ∣ q + 1)
    (hd : 1 ≤ d) {t : ℚ} (ht : t ≠ 0)
    (hα : 1 ≤ padicValRat q ((d : ℚ) * t ^ p)) (N : ℕ) :
    colemanTrunc p d j t N ≠ 0 ∧
      padicValRat q (colemanTrunc p d j t N) = ((j + 1 : ℕ) : ℤ) * padicValRat q t ∧
      (colemanTrunc p d j t N - t ^ (j + 1) / ((j + 1 : ℕ) : ℚ) = 0 ∨
        ((j + 1 : ℕ) : ℤ) * padicValRat q t + padicValRat q ((d : ℚ) * t ^ p) ≤
          padicValRat q (colemanTrunc p d j t N - t ^ (j + 1) / ((j + 1 : ℕ) : ℚ))) := by
  have hpq_lt : p < q := superspecial_prime_gt hq.out hp5 hp_odd hpq
  have hqj : ¬ q ∣ j + 1 := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (by omega)
  exact colemanTrunc_exact_of_defect hd hqj ht hα
    (fun k hk => superspecial_coleman_defect_le hp5 hp_odd hj hpq hk) N

/-- **정리 128.3' (`inert_quintic_colemanTrunc_exact_of_dtp_val_ge_one`)**:
    `C_{5,d}` 위의 비활성 반-채널 `(q % 5 = 2 ∧ j = 0) ∨ (q % 5 = 3 ∧ j = 1)` (`q = 2, 3` 포함!)에서도
    `1 ≤ v_q(d t^5)`만으로 정리 128.3의 세 결론이 모두 성립한다. -/
theorem inert_quintic_colemanTrunc_exact_of_dtp_val_ge_one {d j q : ℕ} [hq : Fact q.Prime]
    (hcase : (q % 5 = 2 ∧ j = 0) ∨ (q % 5 = 3 ∧ j = 1))
    (hd : 1 ≤ d) {t : ℚ} (ht : t ≠ 0)
    (hα : 1 ≤ padicValRat q ((d : ℚ) * t ^ 5)) (N : ℕ) :
    colemanTrunc 5 d j t N ≠ 0 ∧
      padicValRat q (colemanTrunc 5 d j t N) = ((j + 1 : ℕ) : ℤ) * padicValRat q t ∧
      (colemanTrunc 5 d j t N - t ^ (j + 1) / ((j + 1 : ℕ) : ℚ) = 0 ∨
        ((j + 1 : ℕ) : ℤ) * padicValRat q t + padicValRat q ((d : ℚ) * t ^ 5) ≤
          padicValRat q (colemanTrunc 5 d j t N - t ^ (j + 1) / ((j + 1 : ℕ) : ℚ))) := by
  have hqj : ¬ q ∣ j + 1 := by
    rcases hcase with ⟨h5, rfl⟩ | ⟨h5, rfl⟩
    · exact fun h => hq.out.one_lt.ne' (Nat.eq_one_of_dvd_one h)
    · intro h
      have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) h
      have := hq.out.two_le
      have hq2 : q = 2 := by omega
      rw [hq2] at h5; norm_num at h5
  exact colemanTrunc_exact_of_defect hd hqj ht hα
    (fun k hk => inert_quintic_coleman_defect_le hcase hk) N

end SuperspecialBadD


/-! ## Section 5 (Part 3b): 초특이 나쁜-`d` Chabauty–Coleman `abc` 배제 (Theorem 128.4) -/

section SuperspecialChabautyBadD

/-- `ℚ_[q]` 원소 `x`의 "영이거나 부치 `≥ B`" 술어 (`‖x‖ ≤ q^{-B}`와 동치). -/
def PadicValGe {q : ℕ} [Fact q.Prime] (x : ℚ_[q]) (B : ℤ) : Prop :=
  x = 0 ∨ B ≤ x.valuation

lemma padic_valuation_neg {q : ℕ} [Fact q.Prime] (x : ℚ_[q]) : (-x).valuation = x.valuation := by
  by_cases hx : x = 0
  · rw [hx, neg_zero]
  · have hm1 : ((-1 : ℤ) : ℚ_[q]) ≠ 0 := by push_cast; exact neg_ne_zero.mpr one_ne_zero
    have h1 : (((-1 : ℤ) : ℚ_[q])).valuation = 0 := by
      rw [Padic.valuation_intCast]; simp
      exact Or.inr (fun h => (Fact.out : q.Prime).one_lt.ne'
        (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h))
    have : -x = ((-1 : ℤ) : ℚ_[q]) * x := by push_cast; ring
    rw [this, Padic.valuation_mul hm1 hx, h1, zero_add]

lemma PadicValGe.mono {q : ℕ} [Fact q.Prime] {x : ℚ_[q]} {B B' : ℤ} (h : PadicValGe x B)
    (hB : B' ≤ B) : PadicValGe x B' :=
  h.imp id (fun h => le_trans hB h)

lemma PadicValGe.add {q : ℕ} [Fact q.Prime] {x y : ℚ_[q]} {B : ℤ} (hx : PadicValGe x B)
    (hy : PadicValGe y B) : PadicValGe (x + y) B := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · rcases hx with hx0 | hx
    · rw [hx0, zero_add]; exact hy
    · rcases hy with hy0 | hy
      · rw [hy0, add_zero]; exact Or.inr hx
      · exact Or.inr (le_trans (le_min hx hy) (Padic.le_valuation_add hxy))

lemma PadicValGe.neg {q : ℕ} [Fact q.Prime] {x : ℚ_[q]} {B : ℤ} (hx : PadicValGe x B) :
    PadicValGe (-x) B := by
  rcases hx with h0 | h
  · left; rw [h0, neg_zero]
  · right; rw [padic_valuation_neg]; exact h

lemma PadicValGe.sub {q : ℕ} [Fact q.Prime] {x y : ℚ_[q]} {B : ℤ} (hx : PadicValGe x B)
    (hy : PadicValGe y B) : PadicValGe (x - y) B := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma PadicValGe.int_mul {q : ℕ} [Fact q.Prime] {x : ℚ_[q]} {B : ℤ} (c : ℤ_[q])
    (hx : PadicValGe x B) : PadicValGe ((c : ℚ_[q]) * x) B := by
  by_cases hc : (c : ℚ_[q]) = 0
  · left; rw [hc, zero_mul]
  · rcases hx with h0 | h
    · left; rw [h0, mul_zero]
    · by_cases hx0 : x = 0
      · left; rw [hx0, mul_zero]
      right
      have hc_nn : 0 ≤ (c : ℚ_[q]).valuation :=
        (Padic.norm_le_one_iff_val_nonneg _).mp (PadicInt.norm_le_one c)
      rw [Padic.valuation_mul hc hx0]
      linarith

lemma PadicValGe.sum {q : ℕ} [Fact q.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ_[q]) {B : ℤ}
    (hf : ∀ i ∈ s, PadicValGe (f i) B) : PadicValGe (∑ i ∈ s, f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma PadicValGe.ratCast {q : ℕ} [Fact q.Prime] {r : ℚ} {B : ℤ}
    (h : r = 0 ∨ B ≤ padicValRat q r) : PadicValGe (r : ℚ_[q]) B := by
  rcases h with h0 | h
  · left; rw [h0, Rat.cast_zero]
  · right; rw [Padic.valuation_ratCast]; exact h

/-- 보조정리 128.4a: `d = kummerCore p a b c`, `t = cmTwistT p a b c`이고 `q ∤ c`이면
    $$v_q(d \cdot t^p) \;=\; v_q(a b).$$ -/
lemma kummerCore_mul_cmTwistT_pow_padicVal {p a b c q : ℕ} [hq : Fact q.Prime]
    (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) (hnd_c : ¬ q ∣ c) :
    padicValRat q ((kummerCore p a b c : ℚ) * cmTwistT p a b c ^ p) =
      ((a * b).factorization q : ℤ) := by
  have hc : 1 ≤ c := by omega
  have hkey := kummerCore_mul_pow_eq p ha hb hc
  have hc_ne : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have heq : (kummerCore p a b c : ℚ) * cmTwistT p a b c ^ p =
      ((a * b * c ^ (p - 2) : ℕ) : ℚ) / ((c ^ p : ℕ) : ℚ) := by
    unfold cmTwistT
    rw [← hkey, div_pow]
    push_cast
    ring
  have hM_ne : a * b * c ^ (p - 2) ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (pow_ne_zero _ (by omega))
  have hcp_ne : c ^ p ≠ 0 := pow_ne_zero _ (by omega)
  rw [heq, padicValRat.div (by exact_mod_cast hM_ne) (by exact_mod_cast hcp_ne),
    padicValRat.of_nat, padicValRat.of_nat,
    Nat.multiplicity_eq_factorization hq.out, Nat.multiplicity_eq_factorization hq.out,
    Nat.factorization_mul (Nat.mul_ne_zero (by omega) (by omega)) (pow_ne_zero _ (by omega)),
    Nat.factorization_pow, Nat.factorization_pow]
  simp [Nat.factorization_eq_zero_of_not_dvd hnd_c]

/-- **주정리 128.4 (`superspecial_chabauty_bad_d_abc_exclusion`)**:
    **초특이 소수 `q ≡ -1 (mod p)`에서의 나쁜-`d` 랭크-0/랭크-1 Chabauty–Coleman `abc` 배제!**
    서로소 `a + b = c` (`a, b ≥ 1`), 홀수 `p ≥ 5`, `p ∣ q + 1`, `q ∤ c`, 그리고 단지
    **`q ∣ a b`** (`v_q(a b) ≥ 1`, 무제곱 `q ∣ a b` 및 `v_q(t) = 0, v_q(d) = 1` 포함!)이면,
    `d = kummerCore p a b c`, `t = cmTwistT p a b c` 위에서:
    1. **(랭크-0 배제)** 어떤 절단 `I_{j,N}(t)`로 `v_q(I - I_{j,N}(t)) ≥ (j+1) v_q(t) + v_q(ab)` 근사되는
       모든 `I ∈ ℚ_[q]`는 `I ≠ 0`, `v_q(I) = (j+1) v_q(t)`이고
       `v_q(I - t^{j+1}/(j+1)) ≥ (j+1) v_q(t) + v_q(ab)` — 따라서 이 근사 가정 하에 소멸 `I = 0`은 불가능하다!
    2. **(일반 소멸 미분형식 상한)** `∑ α_j I_j = 0` (`α ∈ ℤ_q^g`, `2 g + 1 ≤ p`)이면
       `F_α(t) := ∑ α_j t^{j+1}/(j+1)`은 `0`이거나 `v_q(F_α(t)) ≥ v_q(t) + v_q(ab)`,
       즉 `v_q(a b) ≤ v_q(F_α(t)) - v_q(t)`로 `abc` 소수지수가 직접 상계된다! -/
theorem superspecial_chabauty_bad_d_abc_exclusion {p a b c q : ℕ} [hq : Fact q.Prime]
    (hp5 : 5 ≤ p) (hp_odd : p % 2 = 1) (hpq : p ∣ q + 1)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hnd_c : ¬ q ∣ c) (hq_ab : q ∣ a * b) :
    (∀ (j N : ℕ) (I : ℚ_[q]), 2 * j + 3 ≤ p →
      PadicValGe (I - (colemanTrunc p (kummerCore p a b c) j (cmTwistT p a b c) N : ℚ_[q]))
        (((j + 1 : ℕ) : ℤ) * padicValRat q (cmTwistT p a b c) + ((a * b).factorization q : ℤ)) →
      I ≠ 0 ∧ I.valuation = ((j + 1 : ℕ) : ℤ) * padicValRat q (cmTwistT p a b c) ∧
      PadicValGe (I - ((cmTwistT p a b c ^ (j + 1) / ((j + 1 : ℕ) : ℚ) : ℚ) : ℚ_[q]))
        (((j + 1 : ℕ) : ℤ) * padicValRat q (cmTwistT p a b c) + ((a * b).factorization q : ℤ))) ∧
    (∀ (g : ℕ) (I : Fin g → ℚ_[q]) (α : Fin g → ℤ_[q]) (N : Fin g → ℕ), 2 * g + 1 ≤ p →
      (∀ i : Fin g, PadicValGe
        (I i - (colemanTrunc p (kummerCore p a b c) i.val (cmTwistT p a b c) (N i) : ℚ_[q]))
        (((i.val + 1 : ℕ) : ℤ) * padicValRat q (cmTwistT p a b c) + ((a * b).factorization q : ℤ))) →
      ∑ i, (α i : ℚ_[q]) * I i = 0 →
      PadicValGe (∑ i, (α i : ℚ_[q]) *
          ((cmTwistT p a b c ^ (i.val + 1) / ((i.val + 1 : ℕ) : ℚ) : ℚ) : ℚ_[q]))
        (padicValRat q (cmTwistT p a b c) + ((a * b).factorization q : ℤ))) := by
  set d := kummerCore p a b c with hd_def
  set t := cmTwistT p a b c with ht_def
  set F := (a * b).factorization q with hF
  have hc : 1 ≤ c := by omega
  have hd : 1 ≤ d := kummerCore_pos p a b c
  have ht : t ≠ 0 := by
    rw [ht_def]; unfold cmTwistT
    exact div_ne_zero (by exact_mod_cast (kummerRoot_pos p a b c).ne')
      (by exact_mod_cast (by omega : c ≠ 0))
  have hval_dt : padicValRat q ((d : ℚ) * t ^ p) = (F : ℤ) :=
    kummerCore_mul_cmTwistT_pow_padicVal ha hb habc hnd_c
  have hF1 : 1 ≤ F := Nat.Prime.factorization_pos_of_dvd hq.out
    (Nat.mul_ne_zero (by omega) (by omega)) hq_ab
  have hα : 1 ≤ padicValRat q ((d : ℚ) * t ^ p) := by rw [hval_dt]; exact_mod_cast hF1
  have ht_nn : 0 ≤ padicValRat q t := by
    rw [ht_def, cmTwistT_padicVal_eq_div_p (by omega) ha hb hcop habc hnd_c]
    exact Int.natCast_nonneg _
  -- single-differential statement
  have hsingle : ∀ (j N : ℕ) (I : ℚ_[q]), 2 * j + 3 ≤ p →
      PadicValGe (I - (colemanTrunc p d j t N : ℚ_[q]))
        (((j + 1 : ℕ) : ℤ) * padicValRat q t + (F : ℤ)) →
      I ≠ 0 ∧ I.valuation = ((j + 1 : ℕ) : ℤ) * padicValRat q t ∧
      PadicValGe (I - ((t ^ (j + 1) / ((j + 1 : ℕ) : ℚ) : ℚ) : ℚ_[q]))
        (((j + 1 : ℕ) : ℤ) * padicValRat q t + (F : ℤ)) := by
    intro j N I hj hI
    obtain ⟨hne, hval, hrig⟩ :=
      superspecial_colemanTrunc_exact_of_dtp_val_ge_one (j := j) hp5 hp_odd hj hpq hd ht hα N
    rw [hval_dt] at hrig
    set Tr := colemanTrunc p d j t N
    set B : ℤ := ((j + 1 : ℕ) : ℤ) * padicValRat q t + (F : ℤ)
    have hTr_ne : (Tr : ℚ_[q]) ≠ 0 := by exact_mod_cast hne
    have hTr_val : (Tr : ℚ_[q]).valuation = ((j + 1 : ℕ) : ℤ) * padicValRat q t := by
      rw [Padic.valuation_ratCast]; exact hval
    have hB_gt : (Tr : ℚ_[q]).valuation < B := by
      rw [hTr_val]; have : (1 : ℤ) ≤ (F : ℤ) := by exact_mod_cast hF1
      linarith
    have hIsplit : I = (Tr : ℚ_[q]) + (I - (Tr : ℚ_[q])) := by ring
    have hexact : I ≠ 0 ∧ I.valuation = ((j + 1 : ℕ) : ℤ) * padicValRat q t := by
      set R := I - (Tr : ℚ_[q]) with hR
      by_cases hR0 : R = 0
      · rw [hIsplit, hR0, add_zero]; exact ⟨hTr_ne, hTr_val⟩
      · have hge : B ≤ R.valuation := hI.resolve_left hR0
        have hlt : (Tr : ℚ_[q]).valuation < R.valuation := lt_of_lt_of_le hB_gt hge
        have hsum_ne : (Tr : ℚ_[q]) + R ≠ 0 := by
          intro h0
          have heq : (Tr : ℚ_[q]) = -R := eq_neg_of_add_eq_zero_left h0
          have hv := congrArg Padic.valuation heq
          rw [padic_valuation_neg] at hv
          exact hlt.ne hv
        have hle1 : (Tr : ℚ_[q]).valuation ≤ ((Tr : ℚ_[q]) + R).valuation := by
          have := Padic.le_valuation_add hsum_ne
          rwa [min_eq_left hlt.le] at this
        have hle2 : ((Tr : ℚ_[q]) + R).valuation ≤ (Tr : ℚ_[q]).valuation := by
          by_contra hcon
          push Not at hcon
          have hTr_eq : ((Tr : ℚ_[q]) + R) + (-R) = (Tr : ℚ_[q]) := by ring
          have h3 := Padic.le_valuation_add (x := (Tr : ℚ_[q]) + R) (y := -R)
            (by rw [hTr_eq]; exact hTr_ne)
          rw [hTr_eq, padic_valuation_neg] at h3
          exact absurd h3 (not_le.mpr (lt_min hcon hlt))
        rw [hIsplit]
        refine ⟨hsum_ne, ?_⟩
        rw [le_antisymm hle2 hle1, hTr_val]
    refine ⟨hexact.1, hexact.2, ?_⟩
    have h3 := hI.add (PadicValGe.ratCast (q := q) hrig)
    have heq : I - ((t ^ (j + 1) / ((j + 1 : ℕ) : ℚ) : ℚ) : ℚ_[q]) =
        (I - (Tr : ℚ_[q])) + ((Tr - t ^ (j + 1) / ((j + 1 : ℕ) : ℚ) : ℚ) : ℚ_[q]) := by
      push_cast; ring
    rw [heq]; exact h3
  refine ⟨hsingle, ?_⟩
  intro g I α N hg hI hsum0
  have hdiff : ∀ i : Fin g, PadicValGe
      (I i - ((t ^ (i.val + 1) / ((i.val + 1 : ℕ) : ℚ) : ℚ) : ℚ_[q]))
      (padicValRat q t + (F : ℤ)) := by
    intro i
    have hj : 2 * i.val + 3 ≤ p := by have := i.isLt; omega
    have h := (hsingle i.val (N i) (I i) hj (hI i)).2.2
    refine h.mono ?_
    have h1 : (1 : ℤ) ≤ ((i.val + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos _
    have : padicValRat q t ≤ ((i.val + 1 : ℕ) : ℤ) * padicValRat q t := by nlinarith
    linarith
  have heq : ∑ i, (α i : ℚ_[q]) * ((t ^ (i.val + 1) / ((i.val + 1 : ℕ) : ℚ) : ℚ) : ℚ_[q]) =
      ∑ i, (α i : ℚ_[q]) * ((t ^ (i.val + 1) / ((i.val + 1 : ℕ) : ℚ) : ℚ) : ℚ_[q]) -
        ∑ i, (α i : ℚ_[q]) * I i := by rw [hsum0, sub_zero]
  rw [heq, ← Finset.sum_sub_distrib]
  refine PadicValGe.sum _ _ fun i _ => ?_
  have hrw : (α i : ℚ_[q]) * ((t ^ (i.val + 1) / ((i.val + 1 : ℕ) : ℚ) : ℚ) : ℚ_[q]) -
      (α i : ℚ_[q]) * I i =
      (α i : ℚ_[q]) * (-(I i - ((t ^ (i.val + 1) / ((i.val + 1 : ℕ) : ℚ) : ℚ) : ℚ_[q]))) := by ring
  rw [hrw]
  exact (hdiff i).neg.int_mul (α i)

end SuperspecialChabautyBadD

end AbcResearch
