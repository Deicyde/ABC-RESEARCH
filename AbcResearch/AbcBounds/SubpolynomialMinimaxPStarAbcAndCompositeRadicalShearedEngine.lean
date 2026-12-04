import AbcResearch.AbcBounds.SharpSubpolynomialAbc
import AbcResearch.AbcBounds.SymmetricMaxPrimeMinimaxAbcAndHeckeCongruenceDivisibility

/-!
# 모듈 109: 합성 근기 동시 전단 행렬식 및 $P^*_{>T}$ 선형 장벽의 부다항식 붕괴 정리
# (`SubpolynomialMinimaxPStarAbcAndCompositeRadicalShearedEngine`)

본 모듈은 본 프로젝트의 세 핵심 엔진 —
- **엔진 I**: 일반 차원 $r$ 전단 행렬식 및 다중 스케일 계단식 루카스 영점 정리
  (`MultiDimShearedEngine`, `SubexponentialAbc`, `SharpSubpolynomialAbc`),
- **엔진 II**: 대칭 최대 고지수 소인수 미니맥스 값매김 스펙트럼
  (`MinimaxValuationSpectrumAbc`, `SymmetricMaxPrimeMinimaxAbc`),
- **엔진 III**: 전 종수 CM 비틀림 곡선 $C_{p, d} : u^2 + 4 d t^p = 1$의 유효 Mordell 환원
  (`ExactCMTwistBijection`, `CommutingHeckeAlgebraBlowupAndGenusTwoReduction`)

— 을 **교차 융합**하여 기존 문헌 및 기존 모듈 1–108 어디에도 없던 네 가지 무조건적 돌파구를
`sorry`, `admit`, 커스텀 `axiom` 0개로 형식 증명한다:

1. **정리 109.1 (`det_rect_sheared_r_composite_radical_val_ge` & `composite_radical_det_num_dvd` &
   `exists_dyadic_valuation_bucket_composite_weight`)**:
   - `rectShearedRMatrix r D₀ D₁ α β i T`가 소수 $p$에 완전히 무관하다는 구조적 대칭성을 활용하여,
     임의의 유한 소수 집합 $S$와 균일 부치 하계 $m$에 대해 $\beta_t \equiv 1 \pmod{\prod_{p \in S} p}$이면
     **단 하나의 행렬식 $\det M$이 $S$의 모든 소수에서 동시에 $p^{|\Delta_{D_1}^r| \cdot m}$으로 나누어지고**,
     합성 무제곱 근기 $M_S = \prod_{p \in S} p$에 대해
     $$M_S^{|\Delta_{D_1}^r| \cdot m} \;\Big|\; (\det M).\mathrm{num}.\mathrm{natAbs}$$
     및 대역 곱공식 하계 $|\Delta_{D_1}^r| \cdot m \cdot \log M_S \le \log|\det M|_\infty + \log(\det M).\mathrm{den}$이
     성립함을 증명한다 (아르키메데스 이항 비용을 전체 소수 묶음 $S$에 대해 단 1회만 지불!).
   - 또한 임의의 자연수 $a \ge 2$의 제곱충만 소인수를 이진 지수 버킷 $S_j = \{p \mid a : 2^j \le v_p(a) < 2^{j+1}\}$로
     분할하여 $2^j \log M_j \ge \frac{1}{2 B} \sum_{p \mid a,\, v_p(a) \ge 2} v_p(a) \log p$인 버킷의 존재를 증명한다.

2. **정리 109.2 (`bundled_multiscale_sheared_prime_kill`)**:
   임의의 쌍별 서로소 $x, y, z$ ($x - y = z$ 또는 $x + y = z$)에서 $x y$의 $T$-제곱인수-자유 부분 $a_0, b_0 \le R^T$를
   ($\omega(a_0 b_0) \to \infty$ 무제한!) 단일 유리수 $a_0 / b_0$로 묶고, 고지수 소인수 $S_{>T}(x y)$ (크기 $\le k$)에만
   다중 스케일 계단식 전단 행렬식을 적용하여, 단일 소수 $p \mid z$ ($\log p \ge \frac{\varepsilon}{2}\log P$,
   $\gamma_p \ge \frac{5}{8 k}$)의 선형 비용 $p$를 **$P^{2\varepsilon}$로 지수적으로 붕괴**시킨다.

3. **정리 109.3 (`unconditional_subpolynomial_Pstar_minimax_abc` — 모듈 95의 선형 $P^*_{>T}$ 장벽 완전 붕괴!!)**:
   절대 상수 $C_1, C_2 > 0$가 존재하여, **모든** 서로소 $a + b = c$ ($1 \le a, b$)와 **모든** 임계치 $T \ge 1$에 대해
   $R = \operatorname{rad}(a b c)$, $k = |S_{>T}(a b c)|$, $P^* = P^*_{>T}(a, b, c)$라 두면:
   $$\log c \;\le\;
     \exp\!\left(C_1 \cdot \frac{\log P^* \cdot \bigl(\log(k + 3) + \log_3 P^*\bigr)^3}{\log_2 P^*}\right)
     \cdot T^2 (\log(T + 2) + 2)^6
     \cdot \exp\!\Bigl(C_2 (k + 1)\bigl(\log(k + 2) + \log(\log R + 2)\bigr)\Bigr)!$$
   - **따름정리 109.3b (`unconditional_polylog_abc_of_superpolylog_Pstar`)**:
     $k \ge 3$ (모듈 96의 2-소수 상한 돌파!)이면서 $P^*_{>T}$가 $\log R$의 임의 다항식을 초과하는
     초-다항로그 크기 $P^*_{>T} \le \exp\bigl(\frac{(\log_2 R)^2}{(\log(k+3)+\log_3 R)^3}\bigr)$까지 커지더라도
     **순수 다항-로그 `abc` 상계** $\log c \le (\log R)^{C_{k, T}}$가 무조건 성립한다!

4. **정리 109.4 (`unconditional_uniform_genus_cmTwist_subpoly_largestPrime`)**:
   전 종수 CM 비틀림 곡선 $C_{p, d} : u^2 + 4 d t^p = 1$ ($p \ge 1$, 임의의 $d \ge 1$, $\omega(d) \to \infty$ 무제한!)의
   모든 $S_0$-단위 유리점 $(u, t)$에서 모듈 95의 선형 인자 $P^+(S_0)$를 부다항식 $(P^+(S_0))^{o(1)}$로 지수 압축한다!
-/

namespace AbcResearch

open Nat Finset Matrix Real

section SubpolynomialMinimaxPStarAbc

/-! ## 제1부: 합성 근기 동시 전단 행렬식 및 이진 지수 버킷 추출 (정리 109.1) -/

/-- **정리 109.1a (`det_rect_sheared_r_composite_radical_val_ge`)**:
`rectShearedRMatrix r D₀ D₁ α β i T`는 소수 $p$에 무관하므로, 유한 소수 집합 $S$의 모든 $p \in S$에서
동시에 `QValGe p m (α - 1)`과 `QValGe p 1 (β t - 1)`이 성립하면, **단 하나의 행렬식** `det M`이
모든 $p \in S$에서 동시에 `QValGe p ((simplexR r D₁).card * m)`을 만족한다! -/
theorem det_rect_sheared_r_composite_radical_val_ge
    {r D₀ D₁ m : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hD₀ : m + D₁ ≤ D₀)
    {α : ℚ} {β : Fin r → ℚ} (hαne0 : α ≠ 0)
    (hα0 : ∀ p ∈ S, QValGe p 0 α)
    (hαinv0 : ∀ p ∈ S, QValGe p 0 α⁻¹)
    (hαm : ∀ p ∈ S, QValGe p m (α - 1))
    (hβ : ∀ p ∈ S, ∀ t : Fin r, QValGe p 1 (β t - 1))
    (i : (Fin r → ℕ) → ℤ) (T : RowR r D₀ D₁ → (Fin r → ℕ)) :
    ∀ p ∈ S, QValGe p ((simplexR r D₁).card * m)
      (rectShearedRMatrix r D₀ D₁ α β i T).det := fun p hp =>
  det_rect_sheared_r_padic_val_ge (hS p hp) hD₀ hαne0 (hα0 p hp) (hαinv0 p hp) (hαm p hp) (hβ p hp) i T

/-- 보조정리: `QValGe p e q`이면 `p ^ e ∣ q.num.natAbs` (`q ≠ 0`일 때 `p`가 `q.den`을 나누지 않으므로). -/
private lemma pow_dvd_num_natAbs_of_QValGe {p e : ℕ} {q : ℚ}
    (hp : Nat.Prime p) (hq : QValGe p e q) : p ^ e ∣ q.num.natAbs := by
  rcases hq with ⟨a, b, hndvd, hb_pos, hq_eq⟩
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hmul_q : (q.num : ℚ) * (b : ℚ) = ((p : ℚ) ^ e * (a : ℚ)) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (p : ℚ) ^ e * (a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den, hq_eq]
    field_simp [hb_ne, hden_ne] at h1
    linarith only [h1]
  have hmul_z : q.num * (b : ℤ) = ((p ^ e : ℕ) : ℤ) * a * (q.den : ℤ) := by exact_mod_cast hmul_q
  have hmul_n : q.num.natAbs * b = p ^ e * a.natAbs * q.den := by
    have h1 := congrArg Int.natAbs hmul_z
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h1
  have hpe_dvd : p ^ e ∣ q.num.natAbs * b := ⟨a.natAbs * q.den, by linarith only [hmul_n]⟩
  have hcop : Nat.Coprime (p ^ e) b := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
  exact hcop.dvd_of_dvd_mul_right hpe_dvd

/-- **정리 109.1b (`composite_radical_det_num_dvd` — 합성 근기 동시 가분성 & 대역 곱공식 하계)**:
정리 109.1a의 조건 하에서, 합성 무제곱 근기 $M_S := \prod_{p \in S} p$에 대해:
1. $M_S^{|\Delta_{D_1}^r| \cdot m} \mid (\det M).\mathrm{num}.\mathrm{natAbs}$,
2. $\det M \ne 0$이면 대역 곱공식 하계
   $$|\Delta_{D_1}^r| \cdot m \cdot \log M_S \;\le\; \log |(\det M : \mathbb{R})| + \log ((\det M).\mathrm{den} : \mathbb{R})$$
   가 성립한다! -/
theorem composite_radical_det_num_dvd
    {r D₀ D₁ m : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hD₀ : m + D₁ ≤ D₀)
    {α : ℚ} {β : Fin r → ℚ} (hαne0 : α ≠ 0)
    (hα0 : ∀ p ∈ S, QValGe p 0 α)
    (hαinv0 : ∀ p ∈ S, QValGe p 0 α⁻¹)
    (hαm : ∀ p ∈ S, QValGe p m (α - 1))
    (hβ : ∀ p ∈ S, ∀ t : Fin r, QValGe p 1 (β t - 1))
    (i : (Fin r → ℕ) → ℤ) (T : RowR r D₀ D₁ → (Fin r → ℕ)) :
    let d := (rectShearedRMatrix r D₀ D₁ α β i T).det
    let M_S := ∏ p ∈ S, p
    let E := (simplexR r D₁).card * m
    M_S ^ E ∣ d.num.natAbs ∧
    (d ≠ 0 → (E : ℝ) * Real.log (M_S : ℝ) ≤ Real.log |(d : ℝ)| + Real.log (d.den : ℝ)) := by
  intro d M_S E
  have hval := det_rect_sheared_r_composite_radical_val_ge S hS hD₀ hαne0 hα0 hαinv0 hαm hβ i T
  have hdvd : M_S ^ E ∣ d.num.natAbs := by
    dsimp only [M_S]
    rw [← Finset.prod_pow]
    have hall : ∀ T' : Finset ℕ, T' ⊆ S → (∏ p ∈ T', p ^ E) ∣ d.num.natAbs := by
      intro T'
      induction T' using Finset.induction_on with
      | empty => intro _; simp
      | @insert q s hq ih =>
        intro hsub
        rw [Finset.prod_insert hq]
        have hqS : q ∈ S := hsub (Finset.mem_insert_self q s)
        have hsS : s ⊆ S := Finset.Subset.trans (Finset.subset_insert q s) hsub
        have hcop : Nat.Coprime (q ^ E) (∏ p ∈ s, p ^ E) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          have hne : q ≠ p := fun h => hq (h ▸ hp)
          exact ((Nat.coprime_primes (hS q hqS) (hS p (hsS hp))).mpr hne).pow E E
        exact hcop.mul_dvd_of_dvd_of_dvd
          (pow_dvd_num_natAbs_of_QValGe (hS q hqS) (hval q hqS)) (ih hsS)
    exact hall S (Finset.Subset.refl S)
  refine ⟨hdvd, fun hd_ne => ?_⟩
  have hnum_pos : 0 < d.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hd_ne)
  have hMS_pos : 0 < M_S := Finset.prod_pos fun p hp => (hS p hp).pos
  have hle_nat : M_S ^ E ≤ d.num.natAbs := Nat.le_of_dvd hnum_pos hdvd
  have hle_r : (M_S : ℝ) ^ E ≤ (d.num.natAbs : ℝ) := by exact_mod_cast hle_nat
  have hlog_le := Real.log_le_log (pow_pos (by exact_mod_cast hMS_pos) E) hle_r
  rw [Real.log_pow] at hlog_le
  have hnum_eq : (d.num.natAbs : ℝ) = |(d : ℝ)| * (d.den : ℝ) := by
    have hq : (d : ℝ) = (d.num : ℝ) / (d.den : ℝ) := by
      have := congrArg (Rat.cast (K := ℝ)) d.num_div_den
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using this.symm
    have hden_pos : (0 : ℝ) < (d.den : ℝ) := by exact_mod_cast d.den_pos
    rw [hq, abs_div, abs_of_pos hden_pos, div_mul_cancel₀ _ hden_pos.ne']
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hd_r_ne : |(d : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hd_ne)
  rw [hnum_eq, Real.log_mul hd_r_ne (by exact_mod_cast d.den_pos.ne')] at hlog_le
  exact hlog_le

/-- **정리 109.1c (`exists_dyadic_valuation_bucket_composite_weight` — 이진 지수 버킷 추출)**:
임의의 자연수 $a \ge 2$와 상한 $B \ge 1$ ($\forall p \mid a,\ v_p(a) < 2^{B + 1}$)에 대해,
이진 버킷 $S_j := \{p \mid a : 2^j \le v_p(a) < 2^{j + 1}\}$ ($1 \le j \le B$) 중 적어도 하나는
합성 근기 $M_j := \prod_{p \in S_j} p$가
$$2^j \cdot \log M_j \;\ge\; \frac{1}{2 B} \sum_{p \in \mathrm{squarefullPrimes}(a)} v_p(a) \log p$$
를 만족한다! -/
theorem exists_dyadic_valuation_bucket_composite_weight {a B : ℕ} (ha : 2 ≤ a) (hB : 1 ≤ B)
    (hvp_lt : ∀ p ∈ a.primeFactors, a.factorization p < 2 ^ (B + 1)) :
    ∃ j ∈ Finset.Icc 1 B,
      let S_j := a.primeFactors.filter (fun p => 2 ^ j ≤ a.factorization p ∧ a.factorization p < 2 ^ (j + 1))
      (∑ p ∈ squarefullPrimes a, (a.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        (2 * (B : ℝ)) * ((2 ^ j : ℕ) : ℝ) * Real.log ((∏ p ∈ S_j, p : ℕ) : ℝ) := by
  let S_fn : ℕ → Finset ℕ := fun j =>
    a.primeFactors.filter (fun p => 2 ^ j ≤ a.factorization p ∧ a.factorization p < 2 ^ (j + 1))
  let W_fn : ℕ → ℝ := fun j =>
    ∑ p ∈ S_fn j, (a.factorization p : ℝ) * Real.log (p : ℝ)
  have hcov : squarefullPrimes a ⊆ (Finset.Icc 1 B).biUnion S_fn := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_pf, hp_gt1⟩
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
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjB⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hp_pf, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) v⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 B) : Set ℕ) S_fn := by
    intro j₁ _ j₂ _ hne
    change Disjoint (S_fn j₁) (S_fn j₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hsum_le : (∑ p ∈ squarefullPrimes a, (a.factorization p : ℝ) * Real.log (p : ℝ)) ≤
      ∑ j ∈ Finset.Icc 1 B, W_fn j := by
    calc (∑ p ∈ squarefullPrimes a, (a.factorization p : ℝ) * Real.log (p : ℝ))
        ≤ ∑ p ∈ (Finset.Icc 1 B).biUnion S_fn, (a.factorization p : ℝ) * Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun p hp _ => by
            rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpj⟩
            exact mul_nonneg (Nat.cast_nonneg _)
              (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpj).1).one_lt.le))
      _ = ∑ j ∈ Finset.Icc 1 B, W_fn j := Finset.sum_biUnion hdisj
  have hne : (Finset.Icc 1 B).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hB⟩⟩
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image (Finset.Icc 1 B) W_fn hne
  refine ⟨j₀, hj₀_mem, ?_⟩
  have hcard : (Finset.Icc 1 B).card = B := by rw [Nat.card_Icc]; omega
  have h1 : (∑ j ∈ Finset.Icc 1 B, W_fn j) ≤ (B : ℝ) * W_fn j₀ := by
    calc (∑ j ∈ Finset.Icc 1 B, W_fn j) ≤ ∑ _j ∈ Finset.Icc 1 B, W_fn j₀ := Finset.sum_le_sum hj₀_max
      _ = (B : ℝ) * W_fn j₀ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hW_le : W_fn j₀ ≤ 2 * ((2 ^ j₀ : ℕ) : ℝ) * Real.log ((∏ p ∈ S_fn j₀, p : ℕ) : ℝ) := by
    have hlog_eq : Real.log ((∏ p ∈ S_fn j₀, p : ℕ) : ℝ) = ∑ p ∈ S_fn j₀, Real.log (p : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod fun p hp => by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero]
    rw [hlog_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hvp : a.factorization p < 2 ^ (j₀ + 1) := (Finset.mem_filter.mp hp).2.2
    have hvp_r : (a.factorization p : ℝ) ≤ 2 * ((2 ^ j₀ : ℕ) : ℝ) := by
      have hle : a.factorization p ≤ 2 * 2 ^ j₀ := by rw [_root_.pow_succ'] at hvp; omega
      exact_mod_cast hle
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le)
    exact mul_le_mul_of_nonneg_right hvp_r hlogp_nn
  have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  calc (∑ p ∈ squarefullPrimes a, (a.factorization p : ℝ) * Real.log (p : ℝ))
      ≤ ∑ j ∈ Finset.Icc 1 B, W_fn j := hsum_le
    _ ≤ (B : ℝ) * W_fn j₀ := h1
    _ ≤ (B : ℝ) * (2 * ((2 ^ j₀ : ℕ) : ℝ) * Real.log ((∏ p ∈ S_fn j₀, p : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hW_le hB_nn
    _ = (2 * (B : ℝ)) * ((2 ^ j₀ : ℕ) : ℝ) * Real.log ((∏ p ∈ S_fn j₀, p : ℕ) : ℝ) := by ring

/-! ## 제2부: 단일 소수 묶음 $p$-진 Baker 상계 (`bundled_padic_single_prime_bound`) -/

private lemma fin_prod_get_eq_list_map_prod {α β : Type*} [CommMonoid β] (L : List α) (f : α → β) :
    (∏ i : Fin L.length, f (L.get i)) = (L.map f).prod := by
  rw [← List.prod_ofFn]
  congr 1
  apply List.ext_get (by simp)
  intro i h1 h2
  simp

private lemma toList_map_prod_eq_finset_prod {α β : Type*} [CommMonoid β] (s : Finset α) (f : α → β) :
    (s.toList.map f).prod = ∏ x ∈ s, f x := by
  have h1 : ((s.toList.map f : List β) : Multiset β) = s.val.map f := by
    rw [← Multiset.map_coe, Finset.coe_toList]
  rw [Finset.prod_eq_multiset_prod, ← h1, Multiset.prod_coe]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2000 in
/-- **보조정리 109.2 (`bundled_padic_single_prime_bound` — 선택된 단일 소수 $p_0 \mid x$에 선형인 $p$-진 Baker 상계)**:
모듈 95의 `minimax_padic_highVal_term_bound`에서 최대 소인수 $P^+_{>T}(x)$ 대신 **임의로 선택한 단일 소수** $p_0 \mid x$
($p_0 \nmid y z$, $V = v_{p_0}(x)$)에 대한 직접 상계를 추출한다.
$p_0 \le (P^*)^{\varepsilon / 2}$인 분기(Subcase 3a)에서 선형 인자 $P^*$를 즉시 $(P^*)^{\varepsilon / 2}$로 붕괴시킨다! -/
theorem bundled_padic_single_prime_bound
    {x y z T p₀ : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (hrel : (z : ℤ) - (y : ℤ) = (x : ℤ) ∨ (z : ℤ) + (y : ℤ) = (x : ℤ))
    (hT : 1 ≤ T)
    (hp₀_pr : p₀.Prime) (hp₀_dvd_x : p₀ ∣ x) :
    let R : ℕ := rad (x * y * z)
    let k : ℕ := (largeValPrimes (y * z) T).card
    (x.factorization p₀ : ℝ) * Real.log (p₀ : ℝ) ≤
      (p₀ : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
        Real.exp (1150 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) *
        (Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
  classical
  intro R k
  set V : ℕ := x.factorization p₀
  have hp₀V_dvd_x : ((p₀ : ℤ) ^ V) ∣ (x : ℤ) := by exact_mod_cast Nat.ordProj_dvd x p₀
  have hR_ge2 : 2 ≤ R := by
    have hp_R : p₀ ∣ R := Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨hp₀_pr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp₀_dvd_x y) z, by positivity⟩)
    exact le_trans hp₀_pr.two_le (Nat.le_of_dvd (rad_pos _) hp_R)
  have hp₀_le_R : p₀ ≤ R := Nat.le_of_dvd (rad_pos _)
    (Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨hp₀_pr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp₀_dvd_x y) z, by positivity⟩))
  set L1 : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := Real.log (L1 + 2)
  set M : ℝ := ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + L2)
  have hL1_pos : (1 / 2 : ℝ) < L1 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hR_ge2 : (2 : ℝ) ≤ (R : ℝ))
    linarith [Real.log_two_gt_d9]
  have hL2_gt : (1 / 2 : ℝ) < L2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith only [hL1_pos] : (2 : ℝ) ≤ L1 + 2)
    linarith [Real.log_two_gt_d9]
  have hlk_gt : (1 / 2 : ℝ) < Real.log ((k : ℝ) + 2) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (2 : ℝ) ≤ (k : ℝ) + 2)
    linarith [Real.log_two_gt_d9]
  have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hM_ge1 : (1 : ℝ) ≤ M := by dsimp only [M]; nlinarith only [hk1_ge1, hlk_gt, hL2_gt]
  have hT_r1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hLT3_ge1 : (1 : ℝ) ≤ (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by
    have h0 : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith only [hT_r1])
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith only [h0] : 2 ≤ Real.log ((T : ℝ) + 2) + 2) 3
    norm_num at this; linarith
  have hLM3_ge1 : (1 : ℝ) ≤ (Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
    have hm1 : (1 : ℝ) ≤ max (y : ℝ) (z : ℝ) := le_trans (by exact_mod_cast hy) (le_max_left _ _)
    have h0 : 0 ≤ Real.log (max (y : ℝ) (z : ℝ)) := Real.log_nonneg hm1
    have h1 : 0 ≤ Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) := Real.log_nonneg (by linarith)
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith only [h1] : 2 ≤ Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2) 3
    norm_num at this; linarith
  -- Split `y, z` at threshold `T`:
  set S : Finset ℕ := largeValPrimes (y * z) T
  set Y_small : ℕ := ∏ p ∈ y.primeFactors \ S, p ^ (y.factorization p)
  set Z_small : ℕ := ∏ p ∈ z.primeFactors \ S, p ^ (z.factorization p)
  have hsplit := valuation_threshold_split_unconditional (T := T) hy hz hyz
  rcases hsplit with ⟨hY_pos, hY_le_rad, hY_dvd_y, hZ_pos, hZ_le_rad, hZ_dvd_z, hYZ_cop, hcop_S, hy_eq, hz_eq, _⟩
  change 1 ≤ Y_small at hY_pos
  change Y_small ≤ rad y ^ T at hY_le_rad
  change Y_small ∣ y at hY_dvd_y
  change 1 ≤ Z_small at hZ_pos
  change Z_small ≤ rad z ^ T at hZ_le_rad
  change Z_small ∣ z at hZ_dvd_z
  change Y_small.Coprime Z_small at hYZ_cop
  change ∀ p ∈ S, Y_small.Coprime p ∧ Z_small.Coprime p at hcop_S
  change y = Y_small * ∏ p ∈ S, p ^ (y.factorization p) at hy_eq
  change z = Z_small * ∏ p ∈ S, p ^ (z.factorization p) at hz_eq
  have hY_le : (Y_small : ℝ) ≤ (R : ℝ) ^ T := by
    have hry : rad y ≤ R := Nat.le_of_dvd (rad_pos _)
      (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (by exact ⟨x * z, by ring⟩) (by positivity)))
    exact_mod_cast le_trans hY_le_rad (Nat.pow_le_pow_left hry T)
  have hZ_le : (Z_small : ℝ) ≤ (R : ℝ) ^ T := by
    have hrz : rad z ≤ R := Nat.le_of_dvd (rad_pos _)
      (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (dvd_mul_left z (x * y)) (by positivity)))
    exact_mod_cast le_trans hZ_le_rad (Nat.pow_le_pow_left hrz T)
  let Z_list : List (ℕ × ℕ × ℕ) := if 2 ≤ Z_small then [(Z_small, 1, 0)] else []
  let Y_list : List (ℕ × ℕ × ℕ) := if 2 ≤ Y_small then [(Y_small, 0, 1)] else []
  let S_list : List (ℕ × ℕ × ℕ) := S.toList.map fun p => (p, z.factorization p, y.factorization p)
  let L_all : List (ℕ × ℕ × ℕ) := Z_list ++ Y_list ++ S_list
  let n : ℕ := L_all.length
  let q : Fin n → ℕ := fun i => (L_all.get i).1
  let u : Fin n → ℕ := fun i => (L_all.get i).2.1
  let v : Fin n → ℕ := fun i => (L_all.get i).2.2
  have hprod_z : ∏ i : Fin n, (q i : ℤ) ^ (u i) = (z : ℤ) := by
    have hlist : (L_all.map fun t => (t.1 : ℤ) ^ t.2.1).prod = (z : ℤ) := by
      dsimp only [L_all]
      rw [List.map_append, List.map_append, List.prod_append, List.prod_append]
      have hZ_prod : (Z_list.map fun t => (t.1 : ℤ) ^ t.2.1).prod = (Z_small : ℤ) := by
        dsimp only [Z_list]; split_ifs with h
        · simp
        · have : Z_small = 1 := by omega
          simp [this]
      have hY_prod : (Y_list.map fun t => (t.1 : ℤ) ^ t.2.1).prod = 1 := by
        dsimp only [Y_list]; split_ifs <;> simp
      have hS_prod : (S_list.map fun t => (t.1 : ℤ) ^ t.2.1).prod =
          ∏ p ∈ S, (p : ℤ) ^ (z.factorization p) := by
        dsimp only [S_list]; rw [List.map_map]
        exact toList_map_prod_eq_finset_prod S (fun p => (p : ℤ) ^ (z.factorization p))
      rw [hZ_prod, hY_prod, mul_one, hS_prod]
      exact_mod_cast hz_eq.symm
    have hfin : ∏ i : Fin n, (q i : ℤ) ^ (u i) = (L_all.map fun t => (t.1 : ℤ) ^ t.2.1).prod :=
      fin_prod_get_eq_list_map_prod L_all (fun t => (t.1 : ℤ) ^ t.2.1)
    rw [hfin, hlist]
  have hprod_y : ∏ i : Fin n, (q i : ℤ) ^ (v i) = (y : ℤ) := by
    have hlist : (L_all.map fun t => (t.1 : ℤ) ^ t.2.2).prod = (y : ℤ) := by
      dsimp only [L_all]
      rw [List.map_append, List.map_append, List.prod_append, List.prod_append]
      have hZ_prod : (Z_list.map fun t => (t.1 : ℤ) ^ t.2.2).prod = 1 := by
        dsimp only [Z_list]; split_ifs <;> simp
      have hY_prod : (Y_list.map fun t => (t.1 : ℤ) ^ t.2.2).prod = (Y_small : ℤ) := by
        dsimp only [Y_list]; split_ifs with h
        · simp
        · have : Y_small = 1 := by omega
          simp [this]
      have hS_prod : (S_list.map fun t => (t.1 : ℤ) ^ t.2.2).prod =
          ∏ p ∈ S, (p : ℤ) ^ (y.factorization p) := by
        dsimp only [S_list]; rw [List.map_map]
        exact toList_map_prod_eq_finset_prod S (fun p => (p : ℤ) ^ (y.factorization p))
      rw [hZ_prod, one_mul, hY_prod, hS_prod]
      exact_mod_cast hy_eq.symm
    have hfin : ∏ i : Fin n, (q i : ℤ) ^ (v i) = (L_all.map fun t => (t.1 : ℤ) ^ t.2.2).prod :=
      fin_prod_get_eq_list_map_prod L_all (fun t => (t.1 : ℤ) ^ t.2.2)
    rw [hfin, hlist]
  -- Check `n ≥ 1`: if `n = 0`, then `z = 1` and `y = 1`, so `x = 0` or `x = 2`!
  by_cases hn0 : n = 0
  · have hz1 : z = 1 := by
      have : (z : ℤ) = 1 := by rw [← hprod_z]; simp [hn0]
      exact_mod_cast this
    have hy1 : y = 1 := by
      have : (y : ℤ) = 1 := by rw [← hprod_y]; simp [hn0]
      exact_mod_cast this
    have hx2 : x = 2 := by rcases hrel with h | h <;> omega
    subst hx2
    have hp2 : p₀ = 2 := (Nat.prime_dvd_prime_iff_eq hp₀_pr Nat.prime_two).mp hp₀_dvd_x
    subst hp2
    dsimp only [V]
    rw [Nat.Prime.factorization_self Nat.prime_two, Nat.cast_one, one_mul]
    have hlog2 : Real.log (2 : ℝ) ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have h1 : (2 : ℝ) ≤ (2 : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
        Real.exp (1150 * M) * (Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
      have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := one_le_pow₀ hT_r1
      have hexp : (1 : ℝ) ≤ Real.exp (1150 * M) := Real.one_le_exp (by linarith only [hM_ge1])
      have ha : (2 : ℝ) ≤ (2 : ℝ) * (T : ℝ) ^ (2 : ℕ) := by linarith only [hT2]
      have hb : (2 : ℝ) ≤ (2 : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by
        nlinarith only [ha, hLT3_ge1]
      have hc : (2 : ℝ) ≤ (2 : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * Real.exp (1150 * M) := by
        nlinarith only [hb, hexp]
      nlinarith only [hc, hLM3_ge1]
    have hlog2' : Real.log ((2 : ℕ) : ℝ) ≤ (2 : ℝ) := by simpa using hlog2
    have h1' : (2 : ℝ) ≤ ((2 : ℕ) : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
        Real.exp (1150 * M) * (Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2) ^ (3 : ℕ) := by simpa using h1
    linarith only [hlog2', h1']
  have hn1 : 1 ≤ n := by omega
  have hq2 : ∀ i : Fin n, 2 ≤ q i := by
    intro i
    have hmem := List.get_mem L_all i
    dsimp only [L_all] at hmem
    rcases List.mem_append.mp hmem with hZY | hS
    · rcases List.mem_append.mp hZY with hZ | hY
      · dsimp only [Z_list] at hZ; split_ifs at hZ with h
        · simp only [List.mem_singleton] at hZ; change 2 ≤ (L_all.get i).1; rw [hZ]; exact h
        · simp at hZ
      · dsimp only [Y_list] at hY; split_ifs at hY with h
        · simp only [List.mem_singleton] at hY; change 2 ≤ (L_all.get i).1; rw [hY]; exact h
        · simp at hY
    · dsimp only [S_list] at hS
      rcases List.mem_map.mp hS with ⟨p, hp, hpeq⟩
      change 2 ≤ (L_all.get i).1; rw [← hpeq]
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1).two_le
  have hq_cop : ∀ i j : Fin n, i ≠ j → (q i).Coprime (q j) := by
    have hSmap : S_list.map Prod.fst = S.toList := by
      dsimp only [S_list]; rw [List.map_map]; exact List.map_id' S.toList
    have hpw : (L_all.map Prod.fst).Pairwise Nat.Coprime := by
      dsimp only [L_all]
      rw [List.map_append, List.map_append, List.pairwise_append, List.pairwise_append]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · dsimp only [Z_list]; split_ifs <;> simp
      · dsimp only [Y_list]; split_ifs <;> simp
      · intro a ha b hb
        dsimp only [Z_list] at ha; dsimp only [Y_list] at hb
        split_ifs at ha <;> split_ifs at hb <;> simp at ha hb
        subst ha; subst hb; exact hYZ_cop.symm
      · rw [hSmap]
        exact S.nodup_toList.imp_of_mem fun {p₁ p₂} hp₁ hp₂ hne =>
          (Nat.coprime_primes
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp₁)).1)
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp₂)).1)).mpr hne
      · intro a ha b hb
        rw [hSmap] at hb
        have hbS : b ∈ S := Finset.mem_toList.mp hb
        rcases List.mem_append.mp ha with hZ | hY
        · dsimp only [Z_list] at hZ; split_ifs at hZ <;> simp at hZ; subst hZ; exact (hcop_S b hbS).2
        · dsimp only [Y_list] at hY; split_ifs at hY <;> simp at hY; subst hY; exact (hcop_S b hbS).1
    intro i j hij
    have hpw_get := List.pairwise_iff_get.mp hpw
    have hi : i.val < (L_all.map Prod.fst).length := by simp [n]
    have hj : j.val < (L_all.map Prod.fst).length := by simp [n]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · simpa [q] using hpw_get ⟨i.val, hi⟩ ⟨j.val, hj⟩ hlt
    · simpa [q] using (hpw_get ⟨j.val, hj⟩ ⟨i.val, hi⟩ hgt).symm
  have hq_not_p₀ : ∀ i : Fin n, ¬ p₀ ∣ q i := by
    intro i hdvd
    have hq_dvd_yz : q i ∣ y * z := by
      have hmem := List.get_mem L_all i
      dsimp only [L_all] at hmem
      rcases List.mem_append.mp hmem with hZY | hS
      · rcases List.mem_append.mp hZY with hZ | hY
        · dsimp only [Z_list] at hZ; split_ifs at hZ
          · simp only [List.mem_singleton] at hZ; change (L_all.get i).1 ∣ _; rw [hZ]
            exact dvd_mul_of_dvd_right hZ_dvd_z y
          · simp at hZ
        · dsimp only [Y_list] at hY; split_ifs at hY
          · simp only [List.mem_singleton] at hY; change (L_all.get i).1 ∣ _; rw [hY]
            exact dvd_mul_of_dvd_left hY_dvd_y z
          · simp at hY
      · dsimp only [S_list] at hS; rcases List.mem_map.mp hS with ⟨p, hp, hpeq⟩
        change (L_all.get i).1 ∣ _; rw [← hpeq]
        exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
    exact hp₀_pr.not_dvd_one ((hxy.mul_right hxz) ▸ Nat.dvd_gcd hp₀_dvd_x (dvd_trans hdvd hq_dvd_yz))
  -- Apply `sharpened_padic_n_log_baker` / `sharpened_padic_n_log_baker_sum` at `p₀`:
  set Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
  set B_nat : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
  set W : ℝ := Real.log ((p₀ : ℝ) * Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2
  have hVp₀_le : (V : ℝ) * Real.log (p₀ : ℝ) ≤
      (2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        (p₀ : ℝ) * Ω * W ^ (3 : ℕ) := by
    have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ =>
      Real.log_nonneg (by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i))
    have hW_nn : 0 ≤ W := by
      dsimp only [W]
      have hprod_nn : 0 ≤ (p₀ : ℝ) * Ω * (B_nat : ℝ) := by positivity
      have : 0 ≤ Real.log ((p₀ : ℝ) * Ω * (B_nat : ℝ) + 2) := Real.log_nonneg (by linarith only [hprod_nn])
      linarith only [this, Nat.cast_nonneg (α := ℝ) n]
    have hLn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hrest_nn : 0 ≤ (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p₀ : ℝ) * Ω * W ^ (3 : ℕ) := by
      positivity
    rcases hrel with hsub | hadd
    · have huv : u ≠ v := fun heq => by
        have hzy : (z : ℤ) = (y : ℤ) := by rw [← hprod_z, ← hprod_y, heq]
        omega
      have hdvd : ((p₀ : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        rw [hprod_z, hprod_y, hsub]; exact hp₀V_dvd_x
      have h1 := sharpened_padic_n_log_baker hn1 hp₀_pr hq2 hq_cop hq_not_p₀ huv hdvd
      have h2pow : (2 : ℝ) ^ (250 * n + 90) ≤ (2 : ℝ) ^ (420 * n + 120) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc (V : ℝ) * Real.log (p₀ : ℝ)
          ≤ (2 : ℝ) ^ (250 * n + 90) * ((n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
              (p₀ : ℝ) * Ω * W ^ (3 : ℕ)) := by linarith only [h1]
        _ ≤ (2 : ℝ) ^ (420 * n + 120) * ((n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
              (p₀ : ℝ) * Ω * W ^ (3 : ℕ)) := mul_le_mul_of_nonneg_right h2pow hrest_nn
        _ = _ := by ring
    · have hdvd : ((p₀ : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) + ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        rw [hprod_z, hprod_y, hadd]; exact hp₀V_dvd_x
      have h1 := sharpened_padic_n_log_baker_sum hn1 hp₀_pr hq2 hq_cop hq_not_p₀ hdvd
      have h2pow : (2 : ℝ) ^ (250 * n + 100) ≤ (2 : ℝ) ^ (420 * n + 120) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc (V : ℝ) * Real.log (p₀ : ℝ)
          ≤ (2 : ℝ) ^ (250 * n + 100) * ((n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
              (p₀ : ℝ) * Ω * W ^ (3 : ℕ)) := by linarith only [h1]
        _ ≤ (2 : ℝ) ^ (420 * n + 120) * ((n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
              (p₀ : ℝ) * Ω * W ^ (3 : ℕ)) := mul_le_mul_of_nonneg_right h2pow hrest_nn
        _ = _ := by ring
  -- Bound `n ≤ k + 2`, `Ω ≤ (T * L1 + 1)^2 * (L1 + 1)^k`, `B_nat ≤ 2 * log(max y z) + 2`, and `W`!
  have hnk : n ≤ k + 2 := by
    have hZ_len : Z_list.length ≤ 1 := by dsimp only [Z_list]; split_ifs <;> simp
    have hY_len : Y_list.length ≤ 1 := by dsimp only [Y_list]; split_ifs <;> simp
    have hS_len : S_list.length = k := by simp [S_list, k, S]
    have hn_eq : n = Z_list.length + Y_list.length + S_list.length := by
      simp [n, L_all, List.length_append]
    omega
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ =>
    Real.log_pos (by have := hq2 i; exact_mod_cast (by omega : 1 < q i))
  have hΩ_le : Ω ≤ ((T : ℝ) * L1 + 1) ^ (2 : ℕ) * (L1 + 1) ^ k := by
    have hprod_list : Ω = (L_all.map fun t => Real.log (t.1 : ℝ)).prod :=
      fin_prod_get_eq_list_map_prod L_all (fun t => Real.log (t.1 : ℝ))
    rw [hprod_list]; dsimp only [L_all]
    rw [List.map_append, List.map_append, List.prod_append, List.prod_append]
    have hZp : (Z_list.map fun t => Real.log (t.1 : ℝ)).prod ≤ (T : ℝ) * L1 + 1 := by
      dsimp only [Z_list]; split_ifs with h
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have h1 : Real.log (Z_small : ℝ) ≤ (T : ℝ) * L1 := by
          have := Real.log_le_log (by exact_mod_cast hZ_pos) hZ_le
          rwa [Real.log_pow] at this
        linarith
      · simp; positivity
    have hYp : (Y_list.map fun t => Real.log (t.1 : ℝ)).prod ≤ (T : ℝ) * L1 + 1 := by
      dsimp only [Y_list]; split_ifs with h
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have h1 : Real.log (Y_small : ℝ) ≤ (T : ℝ) * L1 := by
          have := Real.log_le_log (by exact_mod_cast hY_pos) hY_le
          rwa [Real.log_pow] at this
        linarith
      · simp; positivity
    have hSp : (S_list.map fun t => Real.log (t.1 : ℝ)).prod ≤ (L1 + 1) ^ k := by
      have hSmap : (S_list.map fun t => Real.log (t.1 : ℝ)).prod = ∏ p ∈ S, Real.log (p : ℝ) := by
        dsimp only [S_list]; rw [List.map_map]
        exact toList_map_prod_eq_finset_prod S (fun p => Real.log (p : ℝ))
      rw [hSmap]
      have hle : ∏ p ∈ S, Real.log (p : ℝ) ≤ ∏ _p ∈ S, (L1 + 1) := by
        have hstep : ∀ T' : Finset ℕ, T' ⊆ S → ∏ p ∈ T', Real.log (p : ℝ) ≤ ∏ _p ∈ T', (L1 + 1) := by
          intro T'
          induction T' using Finset.induction_on with
          | empty => intro _; simp
          | @insert q s hq ih =>
            intro hsub
            rw [Finset.prod_insert hq, Finset.prod_insert hq]
            have hqS : q ∈ S := hsub (Finset.mem_insert_self q s)
            have hsS : s ⊆ S := Finset.Subset.trans (Finset.subset_insert q s) hsub
            have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS).1
            have hq_R : q ≤ R := Nat.le_of_dvd (rad_pos _)
              (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq_pr, by
                rw [mul_assoc]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hqS).1) x, by positivity⟩))
            have hq_le : Real.log (q : ℝ) ≤ L1 + 1 := by
              have := Real.log_le_log (by exact_mod_cast hq_pr.pos) (by exact_mod_cast hq_R : (q : ℝ) ≤ (R : ℝ))
              linarith
            have hprod_nn : 0 ≤ ∏ p ∈ s, Real.log (p : ℝ) := Finset.prod_nonneg fun p hp =>
              Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hsS hp)).1).one_lt.le)
            exact mul_le_mul hq_le (ih hsS) hprod_nn (by linarith only [hL1_pos])
        exact hstep S (Finset.Subset.refl S)
      rw [Finset.prod_const] at hle; exact hle
    have hZnn : 0 ≤ (Z_list.map fun t => Real.log (t.1 : ℝ)).prod := by
      dsimp only [Z_list]; split_ifs with h
      · simp; exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Z_small))
      · simp
    have hYnn : 0 ≤ (Y_list.map fun t => Real.log (t.1 : ℝ)).prod := by
      dsimp only [Y_list]; split_ifs with h
      · simp; exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y_small))
      · simp
    have hSnn : 0 ≤ (S_list.map fun t => Real.log (t.1 : ℝ)).prod := by
      have hSmap : (S_list.map fun t => Real.log (t.1 : ℝ)).prod = ∏ p ∈ S, Real.log (p : ℝ) := by
        dsimp only [S_list]; rw [List.map_map]
        exact toList_map_prod_eq_finset_prod S (fun p => Real.log (p : ℝ))
      rw [hSmap]
      exact Finset.prod_nonneg fun p hp => Real.log_nonneg (by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le)
    have hZY := mul_le_mul hZp hYp hYnn (by positivity)
    rw [← sq] at hZY
    exact mul_le_mul hZY hSp hSnn (by positivity)
  have hB_le : (B_nat : ℝ) ≤ 2 * Real.log (max (y : ℝ) (z : ℝ)) + 2 := by
    have hlogM_nn : 0 ≤ Real.log (max (y : ℝ) (z : ℝ)) :=
      Real.log_nonneg (le_trans (by exact_mod_cast hy) (le_max_left _ _))
    have hsup : ∀ i : Fin n, (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ 2 * Real.log (max (y : ℝ) (z : ℝ)) + 2 := by
      intro i
      have hpow_u : 2 ^ (u i) ≤ z := by
        have h1 : (q i) ^ (u i) ∣ z := by
          have hz_eq' : (∏ j : Fin n, (q j) ^ (u j)) = z := by exact_mod_cast hprod_z
          rw [← hz_eq']; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        exact le_trans (Nat.pow_le_pow_left (hq2 i) (u i)) (Nat.le_of_dvd hz h1)
      have hpow_v : 2 ^ (v i) ≤ y := by
        have h1 : (q i) ^ (v i) ∣ y := by
          have hy_eq' : (∏ j : Fin n, (q j) ^ (v j)) = y := by exact_mod_cast hprod_y
          rw [← hy_eq']; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        exact le_trans (Nat.pow_le_pow_left (hq2 i) (v i)) (Nat.le_of_dvd hy h1)
      have hu_le : (u i : ℝ) ≤ 2 * Real.log (max (y : ℝ) (z : ℝ)) := by
        have h1 : (2 : ℝ) ^ (u i) ≤ max (y : ℝ) (z : ℝ) :=
          le_trans (by exact_mod_cast hpow_u) (le_max_right _ _)
        have h2 := Real.log_le_log (pow_pos (by norm_num) (u i)) h1
        rw [Real.log_pow] at h2
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith only [h2, hlog2, Nat.cast_nonneg (α := ℝ) (u i)]
      have hv_le : (v i : ℝ) ≤ 2 * Real.log (max (y : ℝ) (z : ℝ)) := by
        have h1 : (2 : ℝ) ^ (v i) ≤ max (y : ℝ) (z : ℝ) :=
          le_trans (by exact_mod_cast hpow_v) (le_max_left _ _)
        have h2 := Real.log_le_log (pow_pos (by norm_num) (v i)) h1
        rw [Real.log_pow] at h2
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith only [h2, hlog2, Nat.cast_nonneg (α := ℝ) (v i)]
      have hnat : ((u i : ℤ) - (v i : ℤ)).natAbs ≤ max (u i) (v i) := by omega
      have hr : (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ max (u i : ℝ) (v i : ℝ) := by
        have hcast : ((max (u i) (v i) : ℕ) : ℝ) = max (u i : ℝ) (v i : ℝ) := by push_cast; rfl
        rw [← hcast]; exact_mod_cast hnat
      linarith only [hr, max_le hu_le hv_le]
    have hsup_nat : ((Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs : ℕ) : ℝ) ≤
        2 * Real.log (max (y : ℝ) (z : ℝ)) + 2 := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn1⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
      rw [hi₀]; exact hsup i₀
    dsimp only [B_nat]; rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith only [hlogM_nn]) hsup_nat
  -- Bound `W` cleanly:
  set Lmax : ℝ := Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2
  set LT : ℝ := Real.log ((T : ℝ) + 2) + 2
  have hlog_Ω : Real.log Ω ≤ 2 * (Real.log ((T : ℝ) + 2) + L2) + (k : ℝ) * L2 := by
    have h1 := Real.log_le_log hΩ_pos hΩ_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    have hTL : Real.log ((T : ℝ) * L1 + 1) ≤ Real.log ((T : ℝ) + 2) + L2 := by
      have hle : (T : ℝ) * L1 + 1 ≤ ((T : ℝ) + 2) * (L1 + 2) := by nlinarith only [hT_r1, hL1_pos]
      have h := Real.log_le_log (by positivity) hle
      rwa [Real.log_mul (by positivity) (by linarith only [hL1_pos])] at h
    have hL1 : Real.log (L1 + 1) ≤ L2 := Real.log_le_log (by linarith only [hL1_pos]) (by linarith)
    nlinarith only [h1, hTL, hL1, Nat.cast_nonneg (α := ℝ) k]
  have hW_le : W ≤ 4 * ((k : ℝ) + 1) * (L1 + 2) * LT * Lmax := by
    have hlog_p0 : Real.log (p₀ : ℝ) ≤ L1 :=
      Real.log_le_log (by exact_mod_cast hp₀_pr.pos) (by exact_mod_cast hp₀_le_R)
    have hB_ge1_nat : 1 ≤ B_nat := le_max_left 1 _
    have hB_ge1 : (1 : ℝ) ≤ (B_nat : ℝ) := by exact_mod_cast hB_ge1_nat
    have hB_rpos : (0 : ℝ) < (B_nat : ℝ) := by linarith only [hB_ge1]
    have hlog_B : Real.log (B_nat : ℝ) ≤ Lmax := by
      have hle : (B_nat : ℝ) ≤ 2 * (Real.log (max (y : ℝ) (z : ℝ)) + 2) := by linarith only [hB_le]
      have h := Real.log_le_log hB_rpos hle
      rw [Real.log_mul (by norm_num) (by
        have := Real.log_nonneg (le_trans (by exact_mod_cast hy) (le_max_left (y : ℝ) (z : ℝ)))
        linarith)] at h
      have hlog2 : Real.log 2 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      dsimp only [Lmax]; linarith only [h, hlog2]
    have hp0_ge2 : (2 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp₀_pr.two_le
    have hprod_le : (p₀ : ℝ) * Ω * (B_nat : ℝ) + 2 ≤ 3 * (p₀ : ℝ) * max 1 Ω * (B_nat : ℝ) := by
      have h1 : (1 : ℝ) ≤ max 1 Ω := le_max_left _ _
      have h2 : (p₀ : ℝ) * Ω * (B_nat : ℝ) ≤ (p₀ : ℝ) * max 1 Ω * (B_nat : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hB_rpos.le
      have h3 : (2 : ℝ) ≤ (p₀ : ℝ) * max 1 Ω * (B_nat : ℝ) := by
        have hpm : (2 : ℝ) ≤ (p₀ : ℝ) * max 1 Ω := by nlinarith only [hp0_ge2, h1]
        nlinarith only [hpm, hB_ge1]
      linarith only [h2, h3]
    have hlog_sum : Real.log ((p₀ : ℝ) * Ω * (B_nat : ℝ) + 2) ≤
        2 + L1 + max 0 (Real.log Ω) + Lmax := by
      have h1 := Real.log_le_log (by positivity) hprod_le
      have hmax_pos : 0 < max 1 Ω := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [Real.log_mul (by positivity) (by linarith only [hB_ge1]),
          Real.log_mul (by positivity) hmax_pos.ne',
          Real.log_mul (by norm_num) (by linarith only [hp0_ge2])] at h1
      have hlog3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
      have hlog_max : Real.log (max 1 Ω) = max 0 (Real.log Ω) := by
        rcases le_total 1 Ω with h | h
        · rw [max_eq_right h, max_eq_right (Real.log_nonneg h)]
        · rw [max_eq_left h, Real.log_one, max_eq_left (Real.log_nonpos hΩ_pos.le h)]
      rw [hlog_max] at h1
      linarith only [h1, hlog3, hlog_p0, hlog_B]
    have hmax_logΩ : max 0 (Real.log Ω) ≤ 2 * (Real.log ((T : ℝ) + 2) + L2) + (k : ℝ) * L2 :=
      max_le (by
        have hT0 : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith only [hT_r1])
        nlinarith only [hT0, hL2_gt, Nat.cast_nonneg (α := ℝ) k]) hlog_Ω
    have hL2_le_L1 : L2 ≤ L1 + 2 := by
      dsimp only [L2]; have := Real.log_le_sub_one_of_pos (by linarith only [hL1_pos] : 0 < L1 + 2); linarith
    have hn_r : (n : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hnk
    have hLT_ge2 : (2 : ℝ) ≤ LT := by
      dsimp only [LT]; have := Real.log_nonneg (by linarith only [hT_r1] : (1 : ℝ) ≤ (T : ℝ) + 2); linarith
    have hLmax_ge2 : (2 : ℝ) ≤ Lmax := by
      dsimp only [Lmax]
      have h0 := Real.log_nonneg (le_trans (by exact_mod_cast hy) (le_max_left (y : ℝ) (z : ℝ)))
      have h1 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log (max (y : ℝ) (z : ℝ)) + 2)
      linarith
    have hTlog_le_LT : Real.log ((T : ℝ) + 2) ≤ LT := by dsimp only [LT]; linarith
    have hW_raw : W ≤ (L1 + 2) + 2 * LT + ((k : ℝ) + 2) * (L1 + 2) + Lmax + ((k : ℝ) + 4) := by
      dsimp only [W]
      have h1 : (k : ℝ) * L2 ≤ (k : ℝ) * (L1 + 2) := mul_le_mul_of_nonneg_left hL2_le_L1 (Nat.cast_nonneg k)
      linarith only [hlog_sum, hmax_logΩ, hL2_le_L1, h1, hn_r, hTlog_le_LT]
    have hA : (L1 + 2) + ((k : ℝ) + 2) * (L1 + 2) + ((k : ℝ) + 4) ≤ 2 * ((k : ℝ) + 1) * (L1 + 2) * LT * Lmax := by
      have h4 : (4 : ℝ) ≤ LT * Lmax := by nlinarith only [hLT_ge2, hLmax_ge2]
      have hL12 : (5 / 2 : ℝ) ≤ L1 + 2 := by linarith only [hL1_pos]
      have hterm1 : (L1 + 2) + ((k : ℝ) + 2) * (L1 + 2) + ((k : ℝ) + 4) ≤ 5 * ((k : ℝ) + 1) * (L1 + 2) := by
        nlinarith only [hL12, hk1_ge1]
      nlinarith only [hterm1, h4, hk1_ge1, hL12]
    have hB' : 2 * LT + Lmax ≤ 2 * ((k : ℝ) + 1) * (L1 + 2) * LT * Lmax := by
      have hL12 : (2 : ℝ) ≤ L1 + 2 := by linarith only [hL1_pos]
      have h1 : 2 * LT + Lmax ≤ 2 * LT * Lmax := by nlinarith only [hLT_ge2, hLmax_ge2]
      have h2 : (1 : ℝ) ≤ ((k : ℝ) + 1) * (L1 + 2) := by nlinarith only [hk1_ge1, hL12]
      nlinarith only [h1, h2, hLT_ge2, hLmax_ge2]
    linarith only [hW_raw, hA, hB']
  -- Combine all factors cleanly inside `exp(1150 * M)`!
  have hlog_pref : Real.log ((2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n)) ≤
      1100 * M := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hLn_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hn_r : (n : ℝ) ≤ 3 * ((k : ℝ) + 1) := by
      have : (n : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hnk
      linarith only [this, hk1_ge1]
    have hlogn : Real.log (n : ℝ) ≤ 2 * Real.log ((k : ℝ) + 2) := by
      have h1 : (n : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by
        have hnk_r : (n : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hnk
        have hk2 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith only [hk1_ge1]
        nlinarith only [hnk_r, hk2]
      have h2 := Real.log_le_log hn_pos h1
      rwa [Real.log_pow] at h2
    have hlogLn : Real.log (Real.log ((n : ℝ) + 2)) ≤ 2 * Real.log ((k : ℝ) + 2) := by
      have h1 : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (n : ℝ) + 2); linarith
      have h2 : (n : ℝ) + 2 ≤ ((k : ℝ) + 2) ^ 2 := by
        have hnk_r : (n : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hnk
        have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith only [hk1_ge1]
        nlinarith only [hnk_r, hk2]
      have h3 := Real.log_le_log hLn_pos (le_trans h1 h2)
      rwa [Real.log_pow] at h3
    have h1 : ((420 * n + 120 : ℕ) : ℝ) * Real.log 2 ≤ 1000 * M := by
      push_cast
      have h1' : 420 * (n : ℝ) + 120 ≤ 1380 * ((k : ℝ) + 1) := by linarith only [hn_r, hk1_ge1]
      have hM_ge : ((k : ℝ) + 1) ≤ M := by dsimp only [M]; nlinarith only [hk1_ge1, hlk_gt, hL2_gt]
      -- Use tighter `Real.log 2 ≤ 7/10`:
      have hlog2' : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
      have hnn : 0 ≤ 420 * (n : ℝ) + 120 := by positivity
      nlinarith only [h1', hM_ge, hlog2', hnn]
    have h2 : (n : ℝ) * Real.log (n : ℝ) ≤ 6 * M := by
      have hM_ge : ((k : ℝ) + 1) * Real.log ((k : ℝ) + 2) ≤ M := by
        dsimp only [M]; nlinarith only [hk1_ge1, hL2_gt]
      nlinarith only [hn_r, hlogn, hM_ge, hlk_gt]
    have h3 : ((4 * n : ℕ) : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) ≤ 24 * M := by
      push_cast
      have hM_ge : ((k : ℝ) + 1) * Real.log ((k : ℝ) + 2) ≤ M := by
        dsimp only [M]; nlinarith only [hk1_ge1, hL2_gt]
      nlinarith only [hn_r, hlogLn, hM_ge, hlk_gt]
    linarith only [h1, h2, h3, hM_ge1]
  -- Bound `Ω * (4 * (k + 1) * (L1 + 2))^3 ≤ T^2 * exp(50 * M)`:
  have hrest_le : Ω * (4 * ((k : ℝ) + 1) * (L1 + 2)) ^ (3 : ℕ) ≤ (T : ℝ) ^ (2 : ℕ) * Real.exp (50 * M) := by
    have hTL1 : ((T : ℝ) * L1 + 1) ^ (2 : ℕ) ≤ (T : ℝ) ^ (2 : ℕ) * (L1 + 2) ^ (2 : ℕ) := by
      have h1 : (T : ℝ) * L1 + 1 ≤ (T : ℝ) * (L1 + 2) := by nlinarith only [hT_r1, hL1_pos]
      have := pow_le_pow_left₀ (by positivity) h1 2
      rwa [mul_pow] at this
    have hL1k : (L1 + 1) ^ k ≤ (L1 + 2) ^ k := pow_le_pow_left₀ (by linarith only [hL1_pos]) (by linarith) k
    have hΩ' : Ω ≤ (T : ℝ) ^ (2 : ℕ) * (L1 + 2) ^ (k + 2) := by
      calc Ω ≤ ((T : ℝ) * L1 + 1) ^ (2 : ℕ) * (L1 + 1) ^ k := hΩ_le
        _ ≤ ((T : ℝ) ^ (2 : ℕ) * (L1 + 2) ^ (2 : ℕ)) * (L1 + 2) ^ k :=
            mul_le_mul hTL1 hL1k (by positivity) (by positivity)
        _ = (T : ℝ) ^ (2 : ℕ) * (L1 + 2) ^ (k + 2) := by rw [pow_add]; ring
    have hL12_pos : 0 < L1 + 2 := by linarith only [hL1_pos]
    have h4k_pos : 0 < 4 * ((k : ℝ) + 1) := by linarith only [hk1_ge1]
    have hpow_exp : (L1 + 2) ^ (k + 5) * (4 * ((k : ℝ) + 1)) ^ (3 : ℕ) ≤ Real.exp (50 * M) := by
      have hlhs_pos : 0 < (L1 + 2) ^ (k + 5) * (4 * ((k : ℝ) + 1)) ^ (3 : ℕ) :=
        mul_pos (pow_pos hL12_pos _) (pow_pos h4k_pos _)
      rw [← Real.log_le_iff_le_exp hlhs_pos,
          Real.log_mul (pow_pos hL12_pos _).ne' (pow_pos h4k_pos _).ne',
          Real.log_pow, Real.log_pow]
      have hlog_4k : Real.log (4 * ((k : ℝ) + 1)) ≤ 4 * Real.log ((k : ℝ) + 2) := by
        have h1 : 4 * ((k : ℝ) + 1) ≤ ((k : ℝ) + 2) ^ 4 := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith only [hk1_ge1]
          have hsq : 4 ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith only [hk2]
          have hcube : 4 * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 3 := by nlinarith only [hsq, hk2]
          nlinarith only [hcube, hk2]
        have h2 := Real.log_le_log h4k_pos h1
        rwa [Real.log_pow] at h2
      have hM_L2 : ((k : ℝ) + 1) * L2 ≤ M := by dsimp only [M]; nlinarith only [hk1_ge1, hlk_gt]
      have hM_lk : ((k : ℝ) + 1) * Real.log ((k : ℝ) + 2) ≤ M := by dsimp only [M]; nlinarith only [hk1_ge1, hL2_gt]
      have h5 : ((k : ℝ) + 5) * L2 ≤ 6 * ((k : ℝ) + 1) * L2 := by nlinarith only [hk1_ge1, hL2_gt]
      have h6M : 6 * ((k : ℝ) + 1) * L2 ≤ 6 * M := by nlinarith only [hM_L2]
      have h12 : (3 : ℝ) * Real.log (4 * ((k : ℝ) + 1)) ≤ 12 * Real.log ((k : ℝ) + 2) := by linarith only [hlog_4k]
      have h12' : 12 * Real.log ((k : ℝ) + 2) ≤ 12 * M := by nlinarith only [hM_lk, hk1_ge1, hlk_gt]
      dsimp only [L2] at h5 h6M ⊢
      push_cast
      linarith only [h5, h6M, h12, h12', hM_ge1]
    have h4L12_nn : 0 ≤ (4 * ((k : ℝ) + 1) * (L1 + 2)) ^ (3 : ℕ) :=
      pow_nonneg (mul_nonneg h4k_pos.le hL12_pos.le) 3
    calc Ω * (4 * ((k : ℝ) + 1) * (L1 + 2)) ^ (3 : ℕ)
        ≤ ((T : ℝ) ^ (2 : ℕ) * (L1 + 2) ^ (k + 2)) * (4 * ((k : ℝ) + 1) * (L1 + 2)) ^ (3 : ℕ) :=
          mul_le_mul_of_nonneg_right hΩ' h4L12_nn
      _ = (T : ℝ) ^ (2 : ℕ) * ((L1 + 2) ^ (k + 5) * (4 * ((k : ℝ) + 1)) ^ (3 : ℕ)) := by
          rw [mul_pow, show k + 5 = (k + 2) + 3 by omega, pow_add]; ring
      _ ≤ (T : ℝ) ^ (2 : ℕ) * Real.exp (50 * M) :=
          mul_le_mul_of_nonneg_left hpow_exp (pow_nonneg (Nat.cast_nonneg T) 2)
  have hpref_exp : (2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤
      Real.exp (1100 * M) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hLn_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
    have hpos : 0 < (2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
      mul_pos (mul_pos (pow_pos (by norm_num) _) (pow_pos hn_pos _)) (pow_pos hLn_pos _)
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hlog_pref
  have hW_nn : 0 ≤ W := by
    dsimp only [W]
    have hprod_nn : 0 ≤ (p₀ : ℝ) * Ω * (B_nat : ℝ) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg p₀) hΩ_pos.le) (Nat.cast_nonneg B_nat)
    have : 0 ≤ Real.log ((p₀ : ℝ) * Ω * (B_nat : ℝ) + 2) := Real.log_nonneg (by linarith only [hprod_nn])
    linarith only [this, Nat.cast_nonneg (α := ℝ) n]
  have hW3 : W ^ (3 : ℕ) ≤ (4 * ((k : ℝ) + 1) * (L1 + 2)) ^ (3 : ℕ) * LT ^ (3 : ℕ) * Lmax ^ (3 : ℕ) := by
    have h := pow_le_pow_left₀ hW_nn hW_le 3
    rw [mul_pow, mul_pow] at h; exact h
  have hLT3_nn : 0 ≤ LT ^ (3 : ℕ) := by linarith only [hLT3_ge1]
  have hLM3_nn : 0 ≤ Lmax ^ (3 : ℕ) := by linarith only [hLM3_ge1]
  have hW3_nn : 0 ≤ W ^ (3 : ℕ) := pow_nonneg hW_nn 3
  have hexp_nn : 0 ≤ Real.exp (1100 * M) := (Real.exp_pos _).le
  calc (V : ℝ) * Real.log (p₀ : ℝ)
      ≤ ((2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n)) *
          (p₀ : ℝ) * Ω * W ^ (3 : ℕ) := hVp₀_le
    _ ≤ Real.exp (1100 * M) * (p₀ : ℝ) * Ω *
          ((4 * ((k : ℝ) + 1) * (L1 + 2)) ^ (3 : ℕ) * LT ^ (3 : ℕ) * Lmax ^ (3 : ℕ)) := by
        refine mul_le_mul ?_ hW3 hW3_nn (mul_nonneg (mul_nonneg hexp_nn (Nat.cast_nonneg p₀)) hΩ_pos.le)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpref_exp (Nat.cast_nonneg p₀)) hΩ_pos.le
    _ = (p₀ : ℝ) * Real.exp (1100 * M) * (Ω * (4 * ((k : ℝ) + 1) * (L1 + 2)) ^ (3 : ℕ)) *
          LT ^ (3 : ℕ) * Lmax ^ (3 : ℕ) := by ring
    _ ≤ (p₀ : ℝ) * Real.exp (1100 * M) * ((T : ℝ) ^ (2 : ℕ) * Real.exp (50 * M)) *
          LT ^ (3 : ℕ) * Lmax ^ (3 : ℕ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hLT3_nn) hLM3_nn
        exact mul_le_mul_of_nonneg_left hrest_le (mul_nonneg (Nat.cast_nonneg p₀) hexp_nn)
    _ = (p₀ : ℝ) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * (Real.exp (1100 * M) * Real.exp (50 * M)) * Lmax ^ (3 : ℕ) := by ring
    _ = (p₀ : ℝ) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * Real.exp (1150 * M) * Lmax ^ (3 : ℕ) := by
        rw [← Real.exp_add, show 1100 * M + 50 * M = 1150 * M by ring]

/-! ## 제3부: 묶음 다중-스케일 전단 행렬식 소수 소멸 엔진 (`bundled_multiscale_sheared_prime_kill`) -/

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
/-- **정리 109.2 (`bundled_multiscale_sheared_prime_kill` — 묶음 $T$-분할 다중-스케일 전단 엔진)**:
모듈 60(`exists_collision_fiber_subexp`, `exists_prime_hit_all_buckets`, `sheared_r_dim_contradiction_given_tuple`)과
모듈 62(`multiscale_cascading_lucas_zero_free`)를 $R$-기반 매끄러운 분할이 아닌 **$T$-지수 분할**
$x = a_0 \prod_{q \in S_{>T}(x)} q^{v_q(x)}$, $y = b_0 \prod_{q \in S_{>T}(y)} q^{v_q(y)}$에 직접 결합하여,
큰 소수 $p \mid z$ ($P^{\varepsilon/2} < p \le P$, $\gamma_p = v_p(z) \log p / H \ge 5/(8 k_{\mathrm{tot}})$)에서
모순(`False`)을 도출한다! -/
theorem bundled_multiscale_sheared_prime_kill
    {x y z T P p k_tot : ℕ} {ε H : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hrel : x + y = z ∨ y + z = x)
    (hT : 1 ≤ T) (hk_tot : 1 ≤ k_tot) (hP : 2 ≤ P)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hH_pos : 0 < H) (hH_le_R : H ≤ (rad (x * y * z) : ℝ))
    (hx_le_H : Real.log (x : ℝ) ≤ H) (hy_le_H : Real.log (y : ℝ) ≤ H)
    (hxy_sum : (7 / 4 : ℝ) * H ≤ Real.log (x : ℝ) + Real.log (y : ℝ))
    (hgap_xy : |Real.log (x : ℝ) - Real.log (y : ℝ)| ≤ H / 400)
    (hp_mem : p ∈ z.primeFactors) (hp_le_P : p ≤ P) (hp_big : (P : ℝ) ^ (ε / 2) < (p : ℝ))
    (hs_le : (largeValPrimes (x * y) T).card ≤ k_tot)
    (hγ_ge : 5 / (8 * (k_tot : ℝ)) ≤ ((z.factorization p : ℝ) * Real.log (p : ℝ)) / H)
    (hγ_le1 : ((z.factorization p : ℝ) * Real.log (p : ℝ)) / H ≤ 1)
    (hP_eps2 : (8 : ℝ) ≤ (P : ℝ) ^ (ε ^ 2 / 2))
    (hC_NK_logP :
      let R : ℕ := rad (x * y * z)
      let m : ℕ := z.factorization p
      let γ : ℝ := (m : ℝ) * Real.log (p : ℝ) / H
      let δ : ℝ := (ε / 5) * γ
      let η : ℝ := ε / 80
      let k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / δ⌉₊ + 1))
      let K_step : ℕ := ⌈40 * (k_sc : ℝ) / ε⌉₊
      let m_blk : ℕ := 128 * K_step
      let r : ℕ := k_sc * m_blk
      let C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
      C_NK * 4 / (ε * Real.log (P : ℝ)) ≤ ε / 200)
    (hH_big1 :
      let R : ℕ := rad (x * y * z)
      let m : ℕ := z.factorization p
      let γ : ℝ := (m : ℝ) * Real.log (p : ℝ) / H
      let δ : ℝ := (ε / 5) * γ
      let M_bud : ℝ := (ε * γ) / 200
      let η : ℝ := ε / 80
      let k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / δ⌉₊ + 1))
      let K_step : ℕ := ⌈40 * (k_sc : ℝ) / ε⌉₊
      let m_blk : ℕ := 128 * K_step
      let r : ℕ := k_sc * m_blk
      let C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
      (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) ≤ M_bud * H)
    (hH_big2 :
      let m : ℕ := z.factorization p
      let γ : ℝ := (m : ℝ) * Real.log (p : ℝ) / H
      let δ : ℝ := (ε / 5) * γ
      let η : ℝ := ε / 80
      let k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / δ⌉₊ + 1))
      let K_step : ℕ := ⌈40 * (k_sc : ℝ) / ε⌉₊
      let m_blk : ℕ := 128 * K_step
      let r : ℕ := k_sc * m_blk
      10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η * Real.log (P : ℝ) / γ ≤ H)
    (hH_big3 :
      let R : ℕ := rad (x * y * z)
      let m : ℕ := z.factorization p
      let γ : ℝ := (m : ℝ) * Real.log (p : ℝ) / H
      let δ : ℝ := (ε / 5) * γ
      let M_bud : ℝ := (ε * γ) / 200
      let k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / δ⌉₊ + 1))
      let K_step : ℕ := ⌈40 * (k_sc : ℝ) / ε⌉₊
      let m_blk : ℕ := 128 * K_step
      let N_buck : ℕ := 2 ^ k_sc * m_blk
      let M_fejer : ℕ := 32 * N_buck ^ 2
      let C_eX : ℝ := 8 * (K_step : ℝ) * Real.log (P : ℝ) / γ
      let B_const : ℕ := ⌈1600 * Real.log (R : ℝ) / (ε ^ 2 * Real.log (P : ℝ))⌉₊ + 2
      let A_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 4 * C_eX) * (3 * Real.log (R : ℝ))
      let W_fejer : ℝ := 10 + ε * Real.log (P : ℝ) + (k_tot : ℝ) * Real.log (B_const : ℝ)
      let N_fib : ℕ := ⌈16 * (A_fejer * W_fejer) ^ 2⌉₊ + 100
      let U_cnt : ℕ := ⌈32 * (N_fib : ℝ) * (P : ℝ) ^ ε * (B_const : ℝ) ^ k_tot⌉₊ + 2
      max (8 * (T : ℝ) * Real.log (R : ℝ))
          ((2 * (M_fejer : ℝ) + 4 / δ + 1) * (U_cnt : ℝ) * (k_tot : ℝ) * Real.log (R : ℝ)) +
        ((U_cnt : ℝ) * (8 * (k_tot : ℝ) * (T : ℝ) * (Real.log (R : ℝ)) ^ 2 / (ε * Real.log (P : ℝ))) +
          4 * (T : ℝ) * Real.log (R : ℝ)) / M_bud < H) : False := by
  classical
  set R : ℕ := rad (x * y * z)
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hP_r2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith only [hP_r2]
  have hR_ge2 : 2 ≤ R := by
    have hp_R : p ∣ R := Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp_mem) (x * y), by positivity⟩)
    exact le_trans hp.two_le (Nat.le_of_dvd (rad_pos _) hp_R)
  have hR_r2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r2]
  have hlogP_pos : (1 / 2 : ℝ) < Real.log (P : ℝ) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hP_r2
    linarith [Real.log_two_gt_d9]
  have hlogR_pos : (1 / 2 : ℝ) < Real.log (R : ℝ) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hR_r2
    linarith [Real.log_two_gt_d9]
  have hlogp_pos : (1 / 2 : ℝ) < Real.log (p : ℝ) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hp.two_le : (2 : ℝ) ≤ (p : ℝ))
    linarith [Real.log_two_gt_d9]
  have hlogp_le_P : Real.log (p : ℝ) ≤ Real.log (P : ℝ) :=
    Real.log_le_log hp_rpos (by exact_mod_cast hp_le_P)
  have hlogp_ge_P : (ε / 2) * Real.log (P : ℝ) ≤ Real.log (p : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hP_pos _) hp_big
    rw [Real.log_rpow hP_pos] at h1; exact h1.le
  set m : ℕ := z.factorization p
  have hm_pos : 1 ≤ m := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)
  set γ : ℝ := (m : ℝ) * Real.log (p : ℝ) / H
  have hγ_pos : 0 < γ := by
    have hkt_pos : (0 : ℝ) < (k_tot : ℝ) := by exact_mod_cast hk_tot
    have : 0 < 5 / (8 * (k_tot : ℝ)) := by positivity
    linarith only [hγ_ge, this]
  set δ : ℝ := (ε / 5) * γ
  set M_bud : ℝ := (ε * γ) / 200
  set η : ℝ := ε / 80
  set k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / δ⌉₊ + 1))
  set K_step : ℕ := ⌈40 * (k_sc : ℝ) / ε⌉₊
  set m_blk : ℕ := 128 * K_step
  set r : ℕ := k_sc * m_blk
  set N_buck : ℕ := 2 ^ k_sc * m_blk
  set M_fejer : ℕ := 32 * N_buck ^ 2
  set C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
  set C_eX : ℝ := 8 * (K_step : ℝ) * Real.log (P : ℝ) / γ
  set B_const : ℕ := ⌈1600 * Real.log (R : ℝ) / (ε ^ 2 * Real.log (P : ℝ))⌉₊ + 2
  set A_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 4 * C_eX) * (3 * Real.log (R : ℝ))
  set W_fejer : ℝ := 10 + ε * Real.log (P : ℝ) + (k_tot : ℝ) * Real.log (B_const : ℝ)
  set N_fib : ℕ := ⌈16 * (A_fejer * W_fejer) ^ 2⌉₊ + 100
  set U_cnt : ℕ := ⌈32 * (N_fib : ℝ) * (P : ℝ) ^ ε * (B_const : ℝ) ^ k_tot⌉₊ + 2
  change C_NK * 4 / (ε * Real.log (P : ℝ)) ≤ ε / 200 at hC_NK_logP
  change (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) ≤ M_bud * H at hH_big1
  change 10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η * Real.log (P : ℝ) / γ ≤ H at hH_big2
  change max (8 * (T : ℝ) * Real.log (R : ℝ))
      ((2 * (M_fejer : ℝ) + 4 / δ + 1) * (U_cnt : ℝ) * (k_tot : ℝ) * Real.log (R : ℝ)) +
    ((U_cnt : ℝ) * (8 * (k_tot : ℝ) * (T : ℝ) * (Real.log (R : ℝ)) ^ 2 / (ε * Real.log (P : ℝ))) +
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
  have hm_ge_raw : γ * H / Real.log (P : ℝ) ≤ (m : ℝ) := by
    have h1 : γ * H = (m : ℝ) * Real.log (p : ℝ) := by dsimp only [γ]; field_simp [hH_pos.ne']
    rw [div_le_iff₀ (by linarith only [hlogP_pos])]
    exact le_trans h1.le (mul_le_mul_of_nonneg_left hlogp_le_P (Nat.cast_nonneg m))
  have hm_le_raw : (m : ℝ) ≤ (2 * γ / (ε * Real.log (P : ℝ))) * H := by
    have h1 : (m : ℝ) * ((ε / 2) * Real.log (P : ℝ)) ≤ γ * H := by
      have hmp : (m : ℝ) * Real.log (p : ℝ) = γ * H := by dsimp only [γ]; field_simp [hH_pos.ne']
      exact le_trans (mul_le_mul_of_nonneg_left hlogp_ge_P (Nat.cast_nonneg m)) hmp.le
    have hden_pos : 0 < (ε / 2) * Real.log (P : ℝ) := by positivity
    have h2 : (m : ℝ) ≤ (γ * H) / ((ε / 2) * Real.log (P : ℝ)) := (le_div_iff₀ hden_pos).mpr h1
    have h3 : (γ * H) / ((ε / 2) * Real.log (P : ℝ)) = (2 * γ / (ε * Real.log (P : ℝ))) * H := by
      field_simp [hε_pos.ne', (by linarith only [hlogP_pos] : Real.log (P : ℝ) ≠ 0)]
    linarith only [h2, h3]
  have hm_big : 10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η ≤ (m : ℝ) := by
    have hlogP_p : 0 < Real.log (P : ℝ) := by linarith only [hlogP_pos]
    have h1 : (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η) * Real.log (P : ℝ) ≤ γ * H := by
      have hmul := mul_le_mul_of_nonneg_left hH_big2 hγ_pos.le
      have hsimp : γ * (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η * Real.log (P : ℝ) / γ) =
          (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η) * Real.log (P : ℝ) := by field_simp [hγ_pos.ne']
      linarith only [hmul, hsimp]
    exact le_trans ((le_div_iff₀ hlogP_p).mpr h1) hm_ge_raw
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
  have hp_ndvd_x : ¬ p ∣ x := fun hd => hp.not_dvd_one (hcop_xz ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp_mem))
  have hp_ndvd_y : ¬ p ∣ y := fun hd => hp.not_dvd_one (hcop_yz ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp_mem))
  have hp_ndvd_a0 : ¬ p ∣ a₀ := fun hd => hp_ndvd_x (dvd_trans hd ⟨_, hx_fact.symm⟩)
  have hp_ndvd_b0 : ¬ p ∣ b₀ := fun hd => hp_ndvd_y (dvd_trans hd ⟨_, hy_fact.symm⟩)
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
    have hpos_tail : 0 ≤ ((U_cnt : ℝ) * (8 * (k_tot : ℝ) * (T : ℝ) * (Real.log (R : ℝ)) ^ 2 / (ε * Real.log (P : ℝ))) +
        4 * (T : ℝ) * Real.log (R : ℝ)) / M_bud := by
      have hlogP_nn : 0 ≤ Real.log (P : ℝ) := by linarith only [hlogP_pos]
      have hlogR_nn : 0 ≤ Real.log (R : ℝ) := by linarith only [hlogR_pos]
      positivity
    have hmax := le_max_left (8 * (T : ℝ) * Real.log (R : ℝ))
      ((2 * (M_fejer : ℝ) + 4 / δ + 1) * (U_cnt : ℝ) * (k_tot : ℝ) * Real.log (R : ℝ))
    linarith only [hH_big3, hmax, hpos_tail]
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
    linarith only [hlog_xy, hxy_sum, hlog_a0b0_le, h8TR_lt_H, hH_pos]
  have hPxy_ne : Pxy.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hPxy_sum_big; linarith only [hPxy_sum_big, hH_pos]
  obtain ⟨q₀, hq₀_mem, hq₀_max⟩ :=
    Finset.exists_max_image Pxy (fun q => ((x * y).factorization q : ℝ) * Real.log (q : ℝ)) hPxy_ne
  set s : ℕ := Pxy.card
  have hs_pos : 1 ≤ s := Finset.card_pos.mpr hPxy_ne
  have hs_le_ktot : s ≤ k_tot := by rw [← hPxy_eq] at hs_le; exact hs_le
  have hq₀_big : H / (k_tot : ℝ) ≤ ((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ) := by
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
    have hmul : H ≤ (k_tot : ℝ) * (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ)) :=
      le_trans hPxy_sum_big (le_trans hsum_le (mul_le_mul_of_nonneg_right hs_r hq0_nn))
    exact (div_le_iff₀ (by exact_mod_cast hk_tot : (0 : ℝ) < (k_tot : ℝ))).mpr (by linarith only [hmul])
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
  have he0_big : H / ((k_tot : ℝ) * Real.log (R : ℝ)) ≤ (e₀ : ℝ) := by
    have he0_eq : e₀ = (x * y).factorization q₀ := by dsimp only [e₀, e_fn]; rw [hq0_eq]
    have hlogR_p : 0 < Real.log (R : ℝ) := by linarith only [hlogR_pos]
    have hkt_p : (0 : ℝ) < (k_tot : ℝ) := by exact_mod_cast hk_tot
    rw [he0_eq, div_le_iff₀ (mul_pos hkt_p hlogR_p)]
    have h1 := (div_le_iff₀ hkt_p).mp hq₀_big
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
  have hX_ge_div2K : (γ / (2 * (K_step : ℝ) * Real.log (P : ℝ))) * H ≤ (X : ℝ) := by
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
    have h1 : γ * H / Real.log (P : ℝ) ≤ 2 * (K_step : ℝ) * (X : ℝ) :=
      le_trans hm_ge_raw (le_trans hm_le_D hD_le_2KX)
    have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (K_step : ℝ))
    have hK_ne : (K_step : ℝ) ≠ 0 := by linarith only [hK_ge400]
    have hlogP_ne : Real.log (P : ℝ) ≠ 0 := by linarith only [hlogP_pos]
    have hsimp1 : (2 * (K_step : ℝ) * (X : ℝ)) / (2 * (K_step : ℝ)) = (X : ℝ) := by field_simp [hK_ne]
    have hsimp2 : (γ * H / Real.log (P : ℝ)) / (2 * (K_step : ℝ)) =
        (γ / (2 * (K_step : ℝ) * Real.log (P : ℝ))) * H := by field_simp [hK_ne, hlogP_ne]
    linarith only [h2, hsimp1, hsimp2]
  have he0_le_CeX : (e₀ : ℝ) ≤ C_eX * (X : ℝ) := by
    have hC_nn : 0 ≤ C_eX := by
      have hlogP_nn : 0 ≤ Real.log (P : ℝ) := by linarith only [hlogP_pos]
      dsimp only [C_eX]; positivity
    have h1 := mul_le_mul_of_nonneg_left hX_ge_div2K hC_nn
    have hK_ne : (K_step : ℝ) ≠ 0 := by linarith only [hK_ge400]
    have hlogP_ne : Real.log (P : ℝ) ≠ 0 := by linarith only [hlogP_pos]
    have hsimp : C_eX * ((γ / (2 * (K_step : ℝ) * Real.log (P : ℝ))) * H) = 4 * H := by
      dsimp only [C_eX]; field_simp [hK_ne, hlogP_ne, hγ_pos.ne']; ring
    linarith only [he0_le, h1, hsimp]
  -- Set `Q = ⌊p^(1 - ε)⌋₊` and run collision fiber:
  set Q : ℕ := ⌊(p : ℝ) ^ (1 - ε)⌋₊
  have hp_pow_eps : (8 : ℝ) ≤ (p : ℝ) ^ ε := by
    have h1 : (P : ℝ) ^ (ε ^ 2 / 2) = ((P : ℝ) ^ (ε / 2)) ^ ε := by
      rw [← Real.rpow_mul hP_pos.le]; congr 1; ring
    have h2 : ((P : ℝ) ^ (ε / 2)) ^ ε ≤ (p : ℝ) ^ ε :=
      Real.rpow_le_rpow (by positivity) hp_big.le hε_pos.le
    linarith only [hP_eps2, h1, h2]
  have hp_pow_main : (8 : ℝ) ≤ (p : ℝ) ^ (1 - ε) := by
    have h1 : (p : ℝ) ^ ε ≤ (p : ℝ) ^ (1 - ε) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by linarith only [hε_le])
    exact le_trans hp_pow_eps h1
  have hQ_ge7 : 7 ≤ Q := by
    have h1 : (7 : ℝ) ≤ (p : ℝ) ^ (1 - ε) - 1 := by linarith only [hp_pow_main]
    have h2 : (p : ℝ) ^ (1 - ε) - 1 < (Q : ℝ) := by
      have := Nat.lt_floor_add_one ((p : ℝ) ^ (1 - ε)); linarith only [this]
    exact_mod_cast (lt_of_le_of_lt h1 h2).le
  have hQ_ge2 : 2 ≤ Q := by omega
  have hQ_le_rpow : (Q : ℝ) ≤ (p : ℝ) ^ (1 - ε) := Nat.floor_le (by positivity)
  have hQ_lt_p : Q < p := by
    have hprod : (p : ℝ) ^ (1 - ε) * (p : ℝ) ^ ε = (p : ℝ) := by rw [← Real.rpow_add hp_rpos]; simp
    exact_mod_cast (by nlinarith only [hQ_le_rpow, hprod, hp_pow_eps, hp_pow_main] : (Q : ℝ) < (p : ℝ))
  have hlogQ_le : Real.log (Q : ℝ) ≤ (1 - ε) * Real.log (p : ℝ) := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) hQ_le_rpow
    rwa [Real.log_rpow hp_rpos] at h1
  have hpigeon : N_fib * ((p - 1) * B_const ^ (s - 1)) < U_cnt * ((Q - Q / 2 + 1) / 2) := by
    have hQ4 : (p : ℝ) ^ (1 - ε) ≤ 8 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
      have hnat : Q ≤ 4 * ((Q - Q / 2 + 1) / 2) := by omega
      have hr1 : (Q : ℝ) ≤ 4 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hQ_gt : (p : ℝ) ^ (1 - ε) / 2 ≤ (Q : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((p : ℝ) ^ (1 - ε)); linarith only [hlt, hp_pow_main]
      linarith only [hQ_gt, hr1]
    have hp_eps_le_P : (p : ℝ) ^ ε ≤ (P : ℝ) ^ ε :=
      Real.rpow_le_rpow hp_rpos.le (by exact_mod_cast hp_le_P) hε_pos.le
    have hp_le : (p : ℝ) ≤ 8 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) * (P : ℝ) ^ ε := by
      have hprod : (p : ℝ) = (p : ℝ) ^ (1 - ε) * (p : ℝ) ^ ε := by rw [← Real.rpow_add hp_rpos]; simp
      rw [hprod]; exact mul_le_mul hQ4 hp_eps_le_P (by positivity) (by positivity)
    have hB_mono : (B_const : ℝ) ^ (s - 1) ≤ (B_const : ℝ) ^ k_tot :=
      pow_le_pow_right₀ (by exact_mod_cast hB_pos) (by omega)
    have hU_gt : 32 * (N_fib : ℝ) * (P : ℝ) ^ ε * (B_const : ℝ) ^ k_tot < (U_cnt : ℝ) := by
      dsimp only [U_cnt]; push_cast
      have := Nat.le_ceil (32 * (N_fib : ℝ) * (P : ℝ) ^ ε * (B_const : ℝ) ^ k_tot)
      linarith only [this]
    have hQdiv_pos : (0 : ℝ) < (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
      have : 1 ≤ (Q - Q / 2 + 1) / 2 := by omega
      exact_mod_cast this
    have hr_lt : ((N_fib * ((p - 1) * B_const ^ (s - 1)) : ℕ) : ℝ) < ((U_cnt * ((Q - Q / 2 + 1) / 2) : ℕ) : ℝ) := by
      push_cast
      have hpm1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      calc (N_fib : ℝ) * (((p - 1 : ℕ) : ℝ) * (B_const : ℝ) ^ (s - 1))
          ≤ (N_fib : ℝ) * ((p : ℝ) * (B_const : ℝ) ^ k_tot) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hpm1 hB_mono (by positivity) (by positivity)) (Nat.cast_nonneg _)
        _ ≤ (N_fib : ℝ) * ((8 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) * (P : ℝ) ^ ε) * (B_const : ℝ) ^ k_tot) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp_le (by positivity)) (Nat.cast_nonneg _)
        _ = (8 * (N_fib : ℝ) * (P : ℝ) ^ ε * (B_const : ℝ) ^ k_tot) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by ring
        _ ≤ (32 * (N_fib : ℝ) * (P : ℝ) ^ ε * (B_const : ℝ) ^ k_tot) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
            have hnn : 0 ≤ (N_fib : ℝ) * (P : ℝ) ^ ε * (B_const : ℝ) ^ k_tot * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by positivity
            linarith only [hnn]
        _ < (U_cnt : ℝ) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := mul_lt_mul_of_pos_right hU_gt hQdiv_pos
    exact_mod_cast hr_lt
  obtain ⟨H_fib, d₀, v_fib, d_fib, hHfib_ne, hHfib_card, hHfib_sub, hd0_lo, hd0_hi, hd_Icc_fib,
      _hv_k0_fib, hbuck_fib, hβ_fib⟩ :=
    exists_collision_fiber_subexp hs_pos hp hq_prime hq_inj hq_ne_p hσ_fn he_pos
      hB_pos hQ_ge2 hQ_lt_p hNfib_pos hpigeon
  -- Verify `hMU_lt` and `hξ_max_le_δhalf` from `hH_big3`:
  have hmain_U_lt : (2 * (M_fejer : ℝ) + 4 / δ + 1) * (U_cnt : ℝ) * (k_tot : ℝ) * Real.log (R : ℝ) < H := by
    have hpos_tail : 0 ≤ ((U_cnt : ℝ) * (8 * (k_tot : ℝ) * (T : ℝ) * (Real.log (R : ℝ)) ^ 2 / (ε * Real.log (P : ℝ))) +
        4 * (T : ℝ) * Real.log (R : ℝ)) / M_bud := by
      have hlogP_nn : 0 ≤ Real.log (P : ℝ) := by linarith only [hlogP_pos]
      have hlogR_nn : 0 ≤ Real.log (R : ℝ) := by linarith only [hlogR_pos]
      positivity
    have hmax := le_max_right (8 * (T : ℝ) * Real.log (R : ℝ))
      ((2 * (M_fejer : ℝ) + 4 / δ + 1) * (U_cnt : ℝ) * (k_tot : ℝ) * Real.log (R : ℝ))
    linarith only [hH_big3, hmax, hpos_tail]
  have hMU_lt : 2 * M_fejer * U_cnt < e₀ := by
    have hkt_p : (0 : ℝ) < (k_tot : ℝ) := by exact_mod_cast hk_tot
    have hlogR_p : 0 < Real.log (R : ℝ) := by linarith only [hlogR_pos]
    have h1 : (2 * (M_fejer : ℝ)) * (U_cnt : ℝ) * ((k_tot : ℝ) * Real.log (R : ℝ)) < H := by
      have hnn : 0 ≤ (4 / δ + 1) * (U_cnt : ℝ) * (k_tot : ℝ) * Real.log (R : ℝ) := by positivity
      linarith only [hmain_U_lt, hnn]
    have h2 : (2 * (M_fejer : ℝ)) * (U_cnt : ℝ) < H / ((k_tot : ℝ) * Real.log (R : ℝ)) :=
      (lt_div_iff₀ (mul_pos hkt_p hlogR_p)).mpr h1
    have h3 : ((2 * M_fejer * U_cnt : ℕ) : ℝ) < (e₀ : ℝ) := by
      push_cast; exact lt_of_lt_of_le h2 he0_big
    exact_mod_cast h3
  have hξ_max_le_δhalf : (U_cnt : ℝ) / (e₀ : ℝ) ≤ δ / 2 := by
    have hkt_p : (0 : ℝ) < (k_tot : ℝ) := by exact_mod_cast hk_tot
    have hlogR_p : 0 < Real.log (R : ℝ) := by linarith only [hlogR_pos]
    have he0_rpos : (0 : ℝ) < (e₀ : ℝ) := by exact_mod_cast he0_pos
    have h1 : (4 / δ) * (U_cnt : ℝ) * ((k_tot : ℝ) * Real.log (R : ℝ)) < H := by
      have hnn : 0 ≤ (2 * (M_fejer : ℝ) + 1) * (U_cnt : ℝ) * (k_tot : ℝ) * Real.log (R : ℝ) := by positivity
      linarith only [hmain_U_lt, hnn]
    have h2 : (4 / δ) * (U_cnt : ℝ) < (e₀ : ℝ) :=
      lt_of_lt_of_le ((lt_div_iff₀ (mul_pos hkt_p hlogR_p)).mpr h1) he0_big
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
        have hlogP_nn : 0 ≤ Real.log (P : ℝ) := by linarith only [hlogP_pos]
        dsimp only [C_eX]; positivity
      dsimp only [A_fejer]
      have h3R : (1 : ℝ) ≤ 3 * Real.log (R : ℝ) := by linarith only [hlogR_pos]
      have h14 : (1 : ℝ) ≤ 1 + 4 * C_eX := by linarith only [hC_nn]
      have hsq : (1024 : ℝ) ≤ (M_fejer : ℝ) ^ 2 := by nlinarith only [hM_ge32]
      have hmid : (1024 : ℝ) ≤ (M_fejer : ℝ) ^ 2 * (1 + 4 * C_eX) := by nlinarith only [hsq, h14]
      nlinarith only [hmid, h3R]
    have hW_ge10 : (10 : ℝ) ≤ W_fejer := by
      have hlogB_nn : 0 ≤ Real.log (B_const : ℝ) := Real.log_nonneg (by exact_mod_cast hB_pos)
      have hlogP_nn : 0 ≤ Real.log (P : ℝ) := by linarith only [hlogP_pos]
      dsimp only [W_fejer]
      have h1 : 0 ≤ ε * Real.log (P : ℝ) := mul_nonneg hε_pos.le hlogP_nn
      have h2 : 0 ≤ (k_tot : ℝ) * Real.log (B_const : ℝ) := mul_nonneg (Nat.cast_nonneg _) hlogB_nn
      linarith only [h1, h2]
    have hAW_ge10 : (10 : ℝ) ≤ A_fejer * W_fejer := by nlinarith only [hA_ge1, hW_ge10]
    have hAW_pos : 0 < A_fejer * W_fejer := by linarith only [hAW_ge10]
    have hNfib_le : (N_fib : ℝ) ≤ 32 * (A_fejer * W_fejer) ^ 2 := by
      dsimp only [N_fib]; push_cast
      have hceil : (⌈16 * (A_fejer * W_fejer) ^ 2⌉₊ : ℝ) ≤ 16 * (A_fejer * W_fejer) ^ 2 + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hsq : (100 : ℝ) ≤ (A_fejer * W_fejer) ^ 2 := by nlinarith only [hAW_ge10]
      linarith only [hceil, hsq]
    have hU_le_prod : (U_cnt : ℝ) ≤ 2048 * (A_fejer * W_fejer) ^ 2 * (P : ℝ) ^ ε * (B_const : ℝ) ^ k_tot := by
      have hU_ceil : (U_cnt : ℝ) ≤ 32 * (N_fib : ℝ) * (P : ℝ) ^ ε * (B_const : ℝ) ^ k_tot + 3 := by
        dsimp only [U_cnt]; push_cast
        have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 32 * (N_fib : ℝ) * (P : ℝ) ^ ε * (B_const : ℝ) ^ k_tot by positivity)).le
        linarith only [this]
      have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) ^ ε := Real.one_le_rpow (by linarith only [hP_r2]) hε_pos.le
      have hB_ge1 : (1 : ℝ) ≤ (B_const : ℝ) ^ k_tot := one_le_pow₀ (by exact_mod_cast hB_pos)
      have hN_ge100 : (100 : ℝ) ≤ (N_fib : ℝ) := by exact_mod_cast hNfib_ge100
      have hPB_ge1 : (1 : ℝ) ≤ (P : ℝ) ^ ε * (B_const : ℝ) ^ k_tot := by nlinarith only [hP_ge1, hB_ge1]
      have h3_le : (3 : ℝ) ≤ 32 * (N_fib : ℝ) * (P : ℝ) ^ ε * (B_const : ℝ) ^ k_tot := by nlinarith only [hN_ge100, hPB_ge1]
      have hU_64 : (U_cnt : ℝ) ≤ 64 * (N_fib : ℝ) * (P : ℝ) ^ ε * (B_const : ℝ) ^ k_tot := by linarith only [hU_ceil, h3_le]
      calc (U_cnt : ℝ) ≤ 64 * (N_fib : ℝ) * (P : ℝ) ^ ε * (B_const : ℝ) ^ k_tot := hU_64
        _ ≤ 64 * (32 * (A_fejer * W_fejer) ^ 2) * (P : ℝ) ^ ε * (B_const : ℝ) ^ k_tot := by
            have hnn : 0 ≤ (P : ℝ) ^ ε * (B_const : ℝ) ^ k_tot := by positivity
            nlinarith only [hNfib_le, hnn]
        _ = 2048 * (A_fejer * W_fejer) ^ 2 * (P : ℝ) ^ ε * (B_const : ℝ) ^ k_tot := by ring
    have hH_le_U : H_fib.card ≤ U_cnt := by
      have hsub : H_fib ⊆ Finset.Icc 1 U_cnt := fun h hh => Finset.mem_Icc.mpr (hHfib_sub h hh)
      calc H_fib.card ≤ (Finset.Icc 1 U_cnt).card := Finset.card_le_card hsub
        _ = U_cnt := by rw [Nat.card_Icc]; omega
    have h2logH_le : 2 + Real.log (H_fib.card : ℝ) ≤ 3 * (A_fejer * W_fejer) := by
      have hH_pos_r : (0 : ℝ) < (H_fib.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hHfib_ne
      have hlogH_le_U : Real.log (H_fib.card : ℝ) ≤ Real.log (2048 * (A_fejer * W_fejer) ^ 2 * (P : ℝ) ^ ε * (B_const : ℝ) ^ k_tot) :=
        Real.log_le_log hH_pos_r (le_trans (by exact_mod_cast hH_le_U) hU_le_prod)
      have hB_rpos : (0 : ℝ) < (B_const : ℝ) := by exact_mod_cast hB_pos
      rw [Real.log_mul (by positivity) (pow_pos hB_rpos _).ne',
          Real.log_mul (by positivity) (Real.rpow_pos_of_pos hP_pos _).ne',
          Real.log_mul (by norm_num) (pow_pos hAW_pos 2).ne',
          Real.log_pow, Real.log_rpow hP_pos, Real.log_pow] at hlogH_le_U
      have hlog2048 : Real.log (2048 : ℝ) ≤ 8 := by
        have h211 : (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) := by norm_num
        rw [h211, Real.log_pow]; push_cast
        have := Real.log_two_lt_d9; linarith
      have hlogAW : Real.log (A_fejer * W_fejer) ≤ A_fejer * W_fejer - 1 :=
        Real.log_le_sub_one_of_pos hAW_pos
      have hW_le_AW : W_fejer ≤ A_fejer * W_fejer := by nlinarith only [hA_ge1, hW_ge10]
      dsimp only [W_fejer] at hW_le_AW
      push_cast at hlogH_le_U
      linarith only [hlogH_le_U, hlog2048, hlogAW, hW_le_AW]
    have hlogX_le : Real.log (X : ℝ) ≤ 3 * Real.log (R : ℝ) := by
      have hX_le_D : (X : ℝ) ≤ (D_tot : ℝ) := by exact_mod_cast Nat.div_le_self D_tot K_step
      have hD_le_2m : (D_tot : ℝ) ≤ 2 * (m : ℝ) := by
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith only [hDtot_le, hη_le, hm_nn]
      have hm_le_2H : (m : ℝ) ≤ 2 * H := by
        have h1 : (m : ℝ) * Real.log (p : ℝ) ≤ H := (div_le_one hH_pos).mp hγ_le1
        nlinarith only [h1, hlogp_pos, Nat.cast_nonneg (α := ℝ) m]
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
        nlinarith only [hW_ge10, hsq]
      linarith only [h1, h2]
    calc 64 * (M_fejer : ℝ) ^ 2 * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ))) * Real.log (X : ℝ)
        ≤ 64 * (M_fejer : ℝ) ^ 2 * ((1 + 4 * C_eX) * (2 + Real.log (H_fib.card : ℝ)) * (X : ℝ)) * (3 * Real.log (R : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hinner (by positivity)) hlogX_le hlogX_nn ?_
          have hC_nn : 0 ≤ C_eX := by
            have hlogP_nn : 0 ≤ Real.log (P : ℝ) := by linarith only [hlogP_pos]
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
  -- Assemble the `ℚ`-ratio `α` and its `p`-adic congruence `QValGe p m (α - 1)`:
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
  -- Feed into `sheared_r_dim_contradiction_given_tuple` and close the balance sheet!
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
  have hL_le_H : (L : ℝ) ≤ (4 * γ / (ε * Real.log (P : ℝ))) * H := by
    have h1 := le_trans hL_le_2m (mul_le_mul_of_nonneg_left hm_le_raw (by norm_num))
    have h2 : 2 * (2 * γ / (ε * Real.log (P : ℝ)) * H) = (4 * γ / (ε * Real.log (P : ℝ))) * H := by ring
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
    have hLlogQ_le : (L : ℝ) * Real.log (Q : ℝ) ≤ (1 + ε / 20) * (1 - ε) * (γ * H) := by
      calc (L : ℝ) * Real.log (Q : ℝ)
          ≤ ((1 + ε / 20) * (m : ℝ)) * ((1 - ε) * Real.log (p : ℝ)) :=
            mul_le_mul hL_le_sharp hlogQ_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))) (by positivity)
        _ = (1 + ε / 20) * (1 - ε) * ((m : ℝ) * Real.log (p : ℝ)) := by ring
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
        have hm_le_2R : (m : ℝ) ≤ 2 * (R : ℝ) := by
          have h1 : (m : ℝ) * Real.log (p : ℝ) ≤ H := (div_le_one hH_pos).mp hγ_le1
          nlinarith only [h1, hlogp_pos, hH_le_R, Nat.cast_nonneg (α := ℝ) m]
        have hN_r : (N : ℝ) ≤ 2 * (2 * (m : ℝ)) ^ r := by exact_mod_cast (by dsimp only [N]; omega : N ≤ 2 * (2 * m) ^ r)
        have h2m_le : 2 * (m : ℝ) ≤ (R : ℝ) ^ 2 := by
          have h4R : 4 * (R : ℝ) ≤ (R : ℝ) ^ 2 * 2 := by nlinarith only [hR_r2]
          -- Wait: if R = 2, 4 * 2 = 8 > 4; use `R^3` or `2 * m ≤ R^2`? Check: `2 * m ≤ 4 * R`!
          -- Better: `2 * (2 * m)^r ≤ R * (4 * R)^r ≤ R * (R^3)^r`? Let's bound by `R^(3*r + 1)`? No, `2*r+2` uses `m ≤ R`!
          -- Wait: `m * log p ≤ H ≤ R` and `p > P^(ε/2)` with `P^(ε^2/2) ≥ 8` so `p ≥ 8`, `log p > 2`!!
          have hp_ge8 : (8 : ℝ) ≤ (p : ℝ) := le_trans hp_pow_eps
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by linarith only [hε_le] : ε ≤ 1) |>.trans (by rw [Real.rpow_one]))
          have hlogp_ge2 : (2 : ℝ) ≤ Real.log (p : ℝ) := by
            have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 8) hp_ge8
            have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
            rw [h8, Real.log_pow] at h1; push_cast at h1
            have := Real.log_two_gt_d9; linarith
          have hm_le_R : (m : ℝ) ≤ (R : ℝ) := by
            have h1 : (m : ℝ) * Real.log (p : ℝ) ≤ H := (div_le_one hH_pos).mp hγ_le1
            nlinarith only [h1, hlogp_ge2, hH_le_R, Nat.cast_nonneg (α := ℝ) m]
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
        ≤ C_NK * ((4 * γ / (ε * Real.log (P : ℝ))) * H) * 1 := by
          refine mul_le_mul ?_ hlog2_le1 (Real.log_nonneg (by norm_num)) (by positivity)
          exact mul_le_mul hNK1_le hL_le_H (Nat.cast_nonneg L) (by linarith only [hCNK_ge1])
      _ = (C_NK * 4 / (ε * Real.log (P : ℝ))) * (γ * H) := by ring
      _ ≤ (ε / 200) * (γ * H) := mul_le_mul_of_nonneg_right hC_NK_logP (by positivity)
      _ = M_bud * H := by dsimp only [M_bud]; ring
  have herr3 : (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ M_bud * H := by
    have hlog_a0b0_nn : 0 ≤ Real.log ((a₀ : ℝ) * (b₀ : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by nlinarith only [ha0_pos, hb0_pos] : 1 ≤ a₀ * b₀))
    have hL_div_e0 : (L : ℝ) / (e₀ : ℝ) ≤ 4 * (k_tot : ℝ) * Real.log (R : ℝ) / (ε * Real.log (P : ℝ)) := by
      have he0_rpos : (0 : ℝ) < (e₀ : ℝ) := by exact_mod_cast he0_pos
      have hkt_p : (0 : ℝ) < (k_tot : ℝ) := by exact_mod_cast hk_tot
      have hlogR_p : 0 < Real.log (R : ℝ) := by linarith only [hlogR_pos]
      have hlogP_p : 0 < Real.log (P : ℝ) := by linarith only [hlogP_pos]
      rw [div_le_iff₀ he0_rpos]
      have h1 : (L : ℝ) ≤ (4 / (ε * Real.log (P : ℝ))) * H := by
        have hγ1 : 4 * γ / (ε * Real.log (P : ℝ)) ≤ 4 / (ε * Real.log (P : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith only [hγ_le1]) (by positivity)
        exact le_trans hL_le_H (mul_le_mul_of_nonneg_right hγ1 hH_pos.le)
      have h2 := mul_le_mul_of_nonneg_left he0_big
        (show (0 : ℝ) ≤ 4 * (k_tot : ℝ) * Real.log (R : ℝ) / (ε * Real.log (P : ℝ)) by positivity)
      have hsimp : (4 * (k_tot : ℝ) * Real.log (R : ℝ) / (ε * Real.log (P : ℝ))) *
          (H / ((k_tot : ℝ) * Real.log (R : ℝ))) = (4 / (ε * Real.log (P : ℝ))) * H := by
        field_simp [hkt_p.ne', hlogR_p.ne', hε_pos.ne', hlogP_p.ne']
      linarith only [h1, h2, hsimp]
    have hcoeff_le : ((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + (1 + δ) ≤
        (U_cnt : ℝ) * (4 * (k_tot : ℝ) * Real.log (R : ℝ) / (ε * Real.log (P : ℝ))) + 2 := by
      have h1 : ((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) = (U_cnt : ℝ) * ((L : ℝ) / (e₀ : ℝ)) := by ring
      have h2 := mul_le_mul_of_nonneg_left hL_div_e0 (Nat.cast_nonneg (α := ℝ) U_cnt)
      linarith only [h1, h2, hδ_lt1]
    have htail_lt : ((U_cnt : ℝ) * (8 * (k_tot : ℝ) * (T : ℝ) * (Real.log (R : ℝ)) ^ 2 / (ε * Real.log (P : ℝ))) +
        4 * (T : ℝ) * Real.log (R : ℝ)) / M_bud < H := by
      have hmax_nn : 0 ≤ max (8 * (T : ℝ) * Real.log (R : ℝ))
          ((2 * (M_fejer : ℝ) + 4 / δ + 1) * (U_cnt : ℝ) * (k_tot : ℝ) * Real.log (R : ℝ)) :=
        le_trans (by
          have hlogR_nn : 0 ≤ Real.log (R : ℝ) := by linarith only [hlogR_pos]
          positivity) (le_max_left _ _)
      linarith only [hH_big3, hmax_nn]
    have htail_mul := (div_lt_iff₀ hMbud_pos).mp htail_lt
    calc (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ))
        = (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + (1 + δ)) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by ring
      _ ≤ ((U_cnt : ℝ) * (4 * (k_tot : ℝ) * Real.log (R : ℝ) / (ε * Real.log (P : ℝ))) + 2) *
          (2 * (T : ℝ) * Real.log (R : ℝ)) :=
          mul_le_mul hcoeff_le hlog_a0b0_le hlog_a0b0_nn (by
            have hlogR_nn : 0 ≤ Real.log (R : ℝ) := by linarith only [hlogR_pos]
            have hlogP_nn : 0 ≤ Real.log (P : ℝ) := by linarith only [hlogP_pos]
            positivity)
      _ = (U_cnt : ℝ) * (8 * (k_tot : ℝ) * (T : ℝ) * (Real.log (R : ℝ)) ^ 2 / (ε * Real.log (P : ℝ))) +
          4 * (T : ℝ) * Real.log (R : ℝ) := by ring
      _ ≤ M_bud * H := by linarith only [htail_mul]
  have herr4 : δ * |Real.log ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))))| ≤ M_bud * H := by
    have hα_r_eq : (a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))) = (x : ℝ) / (y : ℝ) := by
      have hq_cast := congrArg (Rat.cast : ℚ → ℝ) hα_val_eq
      push_cast at hq_cast
      have hs_ne : (s_α : ℝ) ≠ 0 := by rcases hs_α with h | h <;> rw [h] <;> norm_num
      have h1 : (s_α : ℝ) * ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ)))) =
          (s_α : ℝ) * ((x : ℝ) / (y : ℝ)) := by linear_combination hq_cast
      exact mul_left_cancel₀ hs_ne h1
    rw [hα_r_eq, Real.log_div (by exact_mod_cast (by omega : x ≠ 0)) (by exact_mod_cast (by omega : y ≠ 0))]
    calc δ * |Real.log (x : ℝ) - Real.log (y : ℝ)|
        ≤ δ * (H / 400) := mul_le_mul_of_nonneg_left hgap_xy hδ_pos.le
      _ = (ε * γ / 2000) * H := by dsimp only [δ]; ring
      _ ≤ M_bud * H := by
          dsimp only [M_bud]
          have hεγ : 0 ≤ ε * γ := mul_nonneg hε_pos.le hγ_pos.le
          nlinarith only [hεγ, hH_pos]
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
    have hB_big : 1600 * Real.log (R : ℝ) / (ε ^ 2 * Real.log (P : ℝ)) ≤ (B_const : ℝ) := by
      dsimp only [B_const]; push_cast
      have := Nat.le_ceil (1600 * Real.log (R : ℝ) / (ε ^ 2 * Real.log (P : ℝ)))
      linarith only [this]
    have hterm1 : (2 * (L : ℝ) / (B_const : ℝ)) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) ≤ M_bud * H := by
      have hB_rpos : (0 : ℝ) < (B_const : ℝ) := by exact_mod_cast hB_pos
      have hlogP_p : 0 < Real.log (P : ℝ) := by linarith only [hlogP_pos]
      have hlogR_p : 0 < Real.log (R : ℝ) := by linarith only [hlogR_pos]
      calc (2 * (L : ℝ) / (B_const : ℝ)) * (∑ k : Fin s, Real.log (q_fn k : ℝ))
          ≤ (2 * ((4 * γ / (ε * Real.log (P : ℝ))) * H) / (B_const : ℝ)) * Real.log (R : ℝ) :=
            mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le_H (by norm_num)) hB_rpos.le)
              hWall_le hWall_nn (by positivity)
        _ = (8 * Real.log (R : ℝ) / (ε * Real.log (P : ℝ) * (B_const : ℝ))) * (γ * H) := by ring
        _ ≤ (ε / 200) * (γ * H) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ (by positivity)]
            have h1 := (div_le_iff₀ (by positivity : 0 < ε ^ 2 * Real.log (P : ℝ))).mp hB_big
            have hrew : (ε / 200) * (ε * Real.log (P : ℝ) * (B_const : ℝ)) =
                ((B_const : ℝ) * (ε ^ 2 * Real.log (P : ℝ))) / 200 := by ring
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

end SubpolynomialMinimaxPStarAbc

end AbcResearch
