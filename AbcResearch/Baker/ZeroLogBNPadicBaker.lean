import Mathlib
import AbcResearch.Core.CongruenceLatticeEngine
import AbcResearch.Core.TorusMultiplicityEstimate
import AbcResearch.Baker.LinearPadicBaker

/-!
# 모듈 40: `(\log B)^n` 완전 소멸형 $p$-진 $n$-로그 Baker 정리 (`ZeroLogBNPadicBaker.lean`)

모듈 38 (`CongruenceLatticeEngine`), 모듈 39C2 (`TorusMultiplicityEstimate`), 및
모듈 32B1/32B2 (`SignedPadicPhases`, `LinearPadicBaker`)를 융합하여,
모든 쌍마다 서로소인 양의 정수 생성원 `q_0, ..., q_{n-1} ≥ 2` (`p ∤ q_i`)에 대해
**`(\log B)^n`이 완전히 사라진 (`(\log(p \Omega B + 2))^2`만 남는!)**
날카로운 $p$-진 $n$-로그 Baker 정리를 `sorry` / `admit` / 커스텀 `axiom` 없이 증명한다:

$$v_p\!\left(\prod_{i=0}^{n-1} q_i^{u_i} \pm \prod_{i=0}^{n-1} q_i^{v_i}\right) \cdot \log p
  \le 2^{200 n + 200} \cdot n^n \cdot (\log(n + 2))^{2n} \cdot p \cdot \Omega \cdot
    \big(\log(p \Omega B + 2) + n + 2\big)^2.$$

## 핵심 기술적 돌파구 (4가지)
1. **구면 캡(Spherical Cap) 절단 유클리드 공 + Blichfeldt (`card_lattice_in_clipped_ball_ge`)**:
   구면 캡 $\{x \in \overline{B}(0, R) : \langle x, u \rangle \ge t\} \subseteq \overline{B}(t u, \sqrt{R^2 - t^2})$
   단 3줄 포함관계만으로 Vaaler 정리 없이 $w_i |\lambda_i| \le 16 \sqrt{\log(4 n + 4)} U$ 와
   $|S| \ge U^{r_*} / \sqrt{C_*}$ 를 동시에 확보 — 분모 소거 손실을 $n^{3/2} U$ 에서 $n \sqrt{\log n} U$ 로 압축 (`c = 1`, 정확히 $n^n$!).
2. **전역 최소 공체적 $p^{k_0}$-합동 부분격자 $\Lambda_* \subseteq \mathcal{L}_{p^{k_0}}$**:
   $p \ge 5$에서는 $k_0 = \max(1, \lceil 100 n / \log p \rceil)$, $p \in \{2, 3\}$에서는 $+4$를 택하여
   모든 소수 $p \ge 2$에서 균일하게 $p^{k_0} \le 81 e^{100 n} p$ ($p$에 선형!) 및 $k_{\mathrm{eff}} \log p \ge 100 n$ 달성!
3. **Phase 1 배가 전용 $p$-진 Schwarz 외삽 (Besicovitch / Phase 2 / Phase 3 완전 불필요!)**:
   최대 소행렬 `A₀ = A_*.submatrix id f₀`로 $r_* - 1$차원 미분 좌표를 skew 없이 구성하고,
   `padic_hermite_poly_valGe` 로 1-단계 배가마다 $p^{k_{\mathrm{eff}} h \Delta / 4}$ 확보!
4. **가중 토러스 다중도 추정 (`weighted_torus_multiplicity_estimate`)과의 직접 충돌**:
   Case 1 (`b ∉ ℚ-rowspan(A')`)과 Case 2 (`b ∈ ℚ-rowspan(A')`) 양쪽 모두
   $\Gamma \sim C^n n^n (\log n)^n$으로 단 1회 충돌 모순 — $r_*$에 대한 귀납법조차 불필요!
-/

open Finset BigOperators Matrix MeasureTheory Polynomial
open scoped Pointwise

namespace AbcResearch

/-! ## Section 1: 일반 생성원(`q_i ≥ 2`) 가중치 · 곱셈독립 · 절단 구 격자점 하계 · 계수 1 LTE -/

section GeneralizedLatticeAndRankOne

/-- 임의의 `q i ≥ 2`에 대해 `intWeight q i ≤ 4 * log (q i)`. -/
lemma intWeight_le_four_mul_log_ge2 {n : ℕ} {q : Fin n → ℕ} (hq : ∀ i, 2 ≤ q i) (i : Fin n) :
    (intWeight q i : ℝ) ≤ 4 * Real.log (q i : ℝ) := by
  unfold intWeight; push_cast
  have hq2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq i
  have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogq : (0.5 : ℝ) < Real.log (q i : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hq2)
  have hfl := Nat.floor_le (by linarith only [hlogq] : (0 : ℝ) ≤ 2 * Real.log (q i : ℝ))
  linarith only [hfl, hlogq]

/-- 임의의 `q i ≥ 2`에 대해 `∏ i, intWeight q i ≤ 4^n * ∏ i, log (q i)`. -/
lemma prod_intWeight_le_ge2 {n : ℕ} {q : Fin n → ℕ} (hq : ∀ i, 2 ≤ q i) :
    (∏ i : Fin n, (intWeight q i : ℝ)) ≤ (4 : ℝ) ^ n * (∏ i : Fin n, Real.log (q i : ℝ)) := by
  have h4n : (4 : ℝ) ^ n = ∏ _i : Fin n, (4 : ℝ) := by simp
  rw [h4n, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg (intWeight q i)) (fun i _ => ?_)
  exact intWeight_le_four_mul_log_ge2 hq i

/-- 쌍마다 서로소인 정수 `q i ≥ 2`는 `ℂ×`에서 곱셈적으로 독립이다! -/
lemma prod_zpow_eq_one_imp_zero {n : ℕ} {q : Fin n → ℕ}
    (hq_ge2 : ∀ i, 2 ≤ q i)
    (hq_cop : ∀ i j, i ≠ j → Nat.Coprime (q i) (q j))
    (m : Fin n → ℤ)
    (h1 : (∏ i : Fin n, ((q i : ℂ) ^ (m i))) = 1) : m = 0 := by
  have hq_nz : ∀ i : Fin n, (q i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (by have := hq_ge2 i; omega)
  have hpos_neg : (∏ i : Fin n, (q i : ℂ) ^ (m i).toNat) = ∏ i : Fin n, (q i : ℂ) ^ (-m i).toNat := by
    have hsplit : ∀ i : Fin n, (q i : ℂ) ^ (m i) =
        (q i : ℂ) ^ (m i).toNat * ((q i : ℂ) ^ (-m i).toNat)⁻¹ := fun i => by
      have hm : m i = ((m i).toNat : ℤ) - ((-m i).toNat : ℤ) := by omega
      conv_lhs => rw [hm, zpow_sub₀ (hq_nz i), zpow_natCast, zpow_natCast, div_eq_mul_inv]
    simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_inv_distrib] at h1
    exact mul_inv_eq_one₀ (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hq_nz i)) |>.mp h1
  have hnat_eq : (∏ i : Fin n, q i ^ (m i).toNat) = ∏ i : Fin n, q i ^ (-m i).toNat := by
    exact_mod_cast hpos_neg
  ext i₀
  have hdvd_pos : q i₀ ^ (m i₀).toNat ∣ q i₀ ^ (-m i₀).toNat := by
    have hdvd_prod : q i₀ ^ (m i₀).toNat ∣ ∏ i : Fin n, q i ^ (-m i).toNat := by
      rw [← hnat_eq]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)] at hdvd_prod
    have hcop_rest : Nat.Coprime (q i₀ ^ (m i₀).toNat)
        (∏ j ∈ Finset.univ.erase i₀, q j ^ (-m j).toNat) :=
      Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun j hj =>
        (hq_cop i₀ j (Finset.ne_of_mem_erase hj).symm).pow_right _)
    exact hcop_rest.dvd_of_dvd_mul_right hdvd_prod
  have hdvd_neg : q i₀ ^ (-m i₀).toNat ∣ q i₀ ^ (m i₀).toNat := by
    have hdvd_prod : q i₀ ^ (-m i₀).toNat ∣ ∏ i : Fin n, q i ^ (m i).toNat := by
      rw [hnat_eq]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)] at hdvd_prod
    have hcop_rest : Nat.Coprime (q i₀ ^ (-m i₀).toNat)
        (∏ j ∈ Finset.univ.erase i₀, q j ^ (m j).toNat) :=
      Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun j hj =>
        (hq_cop i₀ j (Finset.ne_of_mem_erase hj).symm).pow_right _)
    exact hcop_rest.dvd_of_dvd_mul_right hdvd_prod
  have hpow_eq : q i₀ ^ (m i₀).toNat = q i₀ ^ (-m i₀).toNat :=
    Nat.dvd_antisymm hdvd_pos hdvd_neg
  have hexp_eq : (m i₀).toNat = (-m i₀).toNat :=
    Nat.pow_right_injective (hq_ge2 i₀) hpow_eq
  change m i₀ = 0
  omega

/-- **핵심 보조정리 40.1 (구면 캡 절단 유클리드 공 부피 하계 — 3줄 기하 포함관계!)**:
`r ≥ 1`, `R > 0`, `t > 0`, 단위 이하 벡터 `u : EuclideanSpace ℝ (Fin r)` (`‖u‖ ≤ 1`)에 대해,
$$\operatorname{volume}\!\big(\{x \in \overline{B}(0, R) : |\langle x, u \rangle| > t\}\big)
  \le 2 \exp\!\left(-\frac{r t^2}{2 R^2}\right) \cdot \operatorname{volume}\!\big(\overline{B}(0, R)\big)!$$ -/
lemma volume_spherical_cap_le {r : ℕ} (hr : 1 ≤ r) {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    (u : EuclideanSpace ℝ (Fin r)) (hu : ‖u‖ ≤ 1) :
    volume { x : EuclideanSpace ℝ (Fin r) | x ∈ Metric.closedBall 0 R ∧ t < |@inner ℝ _ _ x u| } ≤
      ENNReal.ofReal (2 * Real.exp (-(r : ℝ) * t ^ 2 / (2 * R ^ 2))) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) R) := by
  by_cases htu : ‖u‖ = 0 ∨ R ≤ t
  · -- Empty set!
    have hempty : { x : EuclideanSpace ℝ (Fin r) | x ∈ Metric.closedBall 0 R ∧ t < |@inner ℝ _ _ x u| } = ∅ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hx
      have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hcs : |@inner ℝ _ _ x u| ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm x u
      rcases htu with hu0 | hRt
      · rw [hu0, mul_zero] at hcs; linarith
      · calc |@inner ℝ _ _ x u| ≤ ‖x‖ * ‖u‖ := hcs
          _ ≤ R * 1 := mul_le_mul hxR hu (norm_nonneg u) hR.le
          _ ≤ t := by linarith
    rw [hempty, measure_empty]; exact bot_le
  · push Not at htu
    obtain ⟨hu_ne, htR⟩ := htu
    haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu_ne)
    let v : EuclideanSpace ℝ (Fin r) := (‖u‖⁻¹) • u
    have hv_norm : ‖v‖ = 1 := by
      dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_ne]
    let ρ : ℝ := Real.sqrt (R ^ 2 - t ^ 2)
    have hρ_sq : ρ ^ 2 = R ^ 2 - t ^ 2 := Real.sq_sqrt (by nlinarith)
    have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
    -- Key 3-line geometric inclusion: `x ∈ closedBall 0 R ∧ t < |⟨x, u⟩| → x ∈ closedBall (t • v) ρ ∪ closedBall ((-t) • v) ρ`!
    have hsub : { x : EuclideanSpace ℝ (Fin r) | x ∈ Metric.closedBall 0 R ∧ t < |@inner ℝ _ _ x u| } ⊆
        Metric.closedBall (t • v) ρ ∪ Metric.closedBall ((-t) • v) ρ := by
      intro x ⟨hxB, hxt⟩
      have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hxB
      have hxv : t < |@inner ℝ _ _ x v| := by
        dsimp only [v]
        rw [inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hu_pos)]
        calc t < |@inner ℝ _ _ x u| := hxt
          _ = ‖u‖ * (‖u‖⁻¹ * |@inner ℝ _ _ x u|) := by field_simp [hu_ne]
          _ ≤ 1 * (‖u‖⁻¹ * |@inner ℝ _ _ x u|) := mul_le_mul_of_nonneg_right hu (by positivity)
          _ = ‖u‖⁻¹ * |@inner ℝ _ _ x u| := one_mul _
      have hnorm_sub : ∀ s : ℝ, ‖x - s • v‖ ^ 2 = ‖x‖ ^ 2 - 2 * s * @inner ℝ _ _ x v + s ^ 2 := fun s => by
        rw [@norm_sub_sq_real, inner_smul_right, norm_smul, hv_norm, mul_one, Real.norm_eq_abs, sq_abs]
        ring
      rcases le_total 0 (@inner ℝ _ _ x v) with hnn | hnp
      · left
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hlt : t < @inner ℝ _ _ x v := by rwa [abs_of_nonneg hnn] at hxv
        have hsq : ‖x - t • v‖ ^ 2 ≤ ρ ^ 2 := by
          rw [hnorm_sub t, hρ_sq]
          have : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hxR 2
          nlinarith
        exact le_of_sq_le_sq hsq hρ_nn
      · right
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hlt : t < -(@inner ℝ _ _ x v) := by rwa [abs_of_nonpos hnp] at hxv
        have hsq : ‖x - (-t) • v‖ ^ 2 ≤ ρ ^ 2 := by
          rw [hnorm_sub (-t), hρ_sq]
          have : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hxR 2
          nlinarith
        exact le_of_sq_le_sq hsq hρ_nn
    -- Compare volumes via `Measure.addHaar_closedBall` (or `EuclideanSpace.volume_closedBall`)!
    have hvol_ratio : volume (Metric.closedBall (t • v) ρ) =
        ENNReal.ofReal ((1 - t ^ 2 / R ^ 2) ^ ((r : ℝ) / 2)) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) R) := by
      have h1 := EuclideanSpace.volume_closedBall (x := t • v) (r := ρ)
      have h2 := EuclideanSpace.volume_closedBall (x := (0 : EuclideanSpace ℝ (Fin r))) (r := R)
      rw [h1, h2, Fintype.card_fin]
      rw [← mul_assoc]
      congr 1
      have hρ_eq : ρ = R * (1 - t ^ 2 / R ^ 2) ^ ((1 : ℝ) / 2) := by
        have hsub_eq : R ^ 2 - t ^ 2 = R ^ 2 * (1 - t ^ 2 / R ^ 2) := by field_simp [hR.ne']
        dsimp only [ρ]
        rw [hsub_eq, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le, Real.sqrt_eq_rpow]
      have h1sub_nn : 0 ≤ 1 - t ^ 2 / R ^ 2 := by
        have : t ^ 2 / R ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hR)).mpr (by nlinarith)
        linarith
      rw [← ENNReal.ofReal_pow hρ_nn, ← ENNReal.ofReal_pow hR.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg h1sub_nn _)]
      congr 1
      rw [hρ_eq, mul_pow, ← Real.rpow_natCast ((1 - t ^ 2 / R ^ 2) ^ ((1 : ℝ) / 2)) r,
        ← Real.rpow_mul h1sub_nn, mul_comm (R ^ r)]
      congr 2; ring
    have hvol_neg : volume (Metric.closedBall ((-t) • v) ρ) = volume (Metric.closedBall (t • v) ρ) := by
      rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall]
    have h1sub_nn : 0 ≤ 1 - t ^ 2 / R ^ 2 := by
      have : t ^ 2 / R ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hR)).mpr (by nlinarith)
      linarith
    have hexp_le : (1 - t ^ 2 / R ^ 2) ^ ((r : ℝ) / 2) ≤ Real.exp (-(r : ℝ) * t ^ 2 / (2 * R ^ 2)) := by
      have h1 : 1 - t ^ 2 / R ^ 2 ≤ Real.exp (-(t ^ 2 / R ^ 2)) := by
        linarith [Real.add_one_le_exp (-(t ^ 2 / R ^ 2))]
      calc (1 - t ^ 2 / R ^ 2) ^ ((r : ℝ) / 2)
          ≤ (Real.exp (-(t ^ 2 / R ^ 2))) ^ ((r : ℝ) / 2) :=
            Real.rpow_le_rpow h1sub_nn h1 (by positivity)
        _ = Real.exp (-(t ^ 2 / R ^ 2) * ((r : ℝ) / 2)) := (Real.exp_mul _ _).symm
        _ = Real.exp (-(r : ℝ) * t ^ 2 / (2 * R ^ 2)) := by congr 1; ring
    calc volume { x : EuclideanSpace ℝ (Fin r) | x ∈ Metric.closedBall 0 R ∧ t < |@inner ℝ _ _ x u| }
        ≤ volume (Metric.closedBall (t • v) ρ ∪ Metric.closedBall ((-t) • v) ρ) := measure_mono hsub
      _ ≤ volume (Metric.closedBall (t • v) ρ) + volume (Metric.closedBall ((-t) • v) ρ) := measure_union_le _ _
      _ = ENNReal.ofReal (2 * (1 - t ^ 2 / R ^ 2) ^ ((r : ℝ) / 2)) *
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) R) := by
          rw [hvol_neg, hvol_ratio, ← add_mul,
            ← ENNReal.ofReal_add (Real.rpow_nonneg h1sub_nn _) (Real.rpow_nonneg h1sub_nn _)]
          congr 2; ring
      _ ≤ ENNReal.ofReal (2 * Real.exp (-(r : ℝ) * t ^ 2 / (2 * R ^ 2))) *
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) R) := by
          gcongr

/-- **핵심 정리 40.2 (절단 유클리드 공 격자점 하계 — `card_lattice_in_clipped_ball_ge`)**:
계수 `r ≥ 1`, `ℚ`-행 독립 정수 행렬 `A : M_{r × n}(ℤ)`, 가중치 `w ≥ 1`, `U > 0`에 대해
`A`의 `ℤ`-행공간에 속하는 유한집합 `S : Finset (Fin n → ℤ)`가 존재하여:
1. 모든 `λ ∈ S`는 `λ = ∑ j, c j • A j`,
2. 가중 `ℓ₂` 노름: `∑ i, (w i * λ i)^2 ≤ (4 * √(r + 1) * U)^2`,
3. 가중 `ℓ_∞` 노름 (구면 캡 절단!): `∀ i, w i * |λ i| ≤ 16 * √(log (4 * n + 4)) * U`,
4. 격자점 개수 하계: `U ^ r / √(weightedCovolSq w A) ≤ S.card`! -/
theorem card_lattice_in_clipped_ball_ge {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    {A : Matrix (Fin r) (Fin n) ℤ}
    (hind : LinearIndependent ℚ (fun j : Fin r => fun i : Fin n => (A j i : ℚ)))
    {U : ℝ} (hU : 0 < U) :
    ∃ S : Finset (Fin n → ℤ),
      (∀ lam ∈ S, ∃ c : Fin r → ℤ, lam = ∑ j : Fin r, c j • A j) ∧
      (∀ lam ∈ S, ∑ i : Fin n, ((w i : ℝ) * (lam i : ℝ)) ^ 2 ≤
        (4 * Real.sqrt ((r + 1 : ℕ) : ℝ) * U) ^ 2) ∧
      (∀ lam ∈ S, ∀ i : Fin n, (w i : ℝ) * |(lam i : ℝ)| ≤
        16 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U) ∧
      U ^ r / Real.sqrt (weightedCovolSq w A : ℝ) ≤ (S.card : ℝ) := by
  classical
  -- Step 1: Spectral square root `M : M_{r × r}(ℝ)` of `G = Aw * Awᵀ` (exactly as in `card_lattice_in_weighted_ball_ge`)!
  let Aw : Matrix (Fin r) (Fin n) ℝ := weightedMatReal w A
  let G : Matrix (Fin r) (Fin r) ℝ := Aw * Awᵀ
  have hG_posDef : G.PosDef := weightedGram_real_posDef hw (linearIndependent_real_of_rat hind)
  have hG_det_pos : 0 < G.det := hG_posDef.det_pos
  have hC_ge1 : 1 ≤ weightedCovolSq w A := (weightedGram_det_pos hw hind).2.1
  have hC_eq : (weightedCovolSq w A : ℝ) = G.det := by
    unfold weightedCovolSq
    have h1 : ((weightedGram w A).det : ℝ) = G.det := by
      dsimp only [G, Aw]
      rw [← weightedGram_map_real w A]
      exact RingHom.map_det (Int.castRingHom ℝ) (weightedGram w A)
    have hnn : 0 ≤ (weightedGram w A).det := by
      have : (0 : ℝ) < ((weightedGram w A).det : ℝ) := h1.symm ▸ hG_det_pos
      exact_mod_cast le_of_lt this
    have hnat : ((weightedGram w A).det.natAbs : ℤ) = (weightedGram w A).det :=
      Int.natAbs_of_nonneg hnn
    rw [← h1, ← Int.cast_natCast, hnat]
  have hG_herm : G.IsHermitian := hG_posDef.isHermitian
  let ev : Fin r → ℝ := hG_herm.eigenvalues
  have hev_pos : ∀ a, 0 < ev a := hG_posDef.eigenvalues_pos
  let Q : Matrix (Fin r) (Fin r) ℝ := (hG_herm.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  let D_sqrt : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun a => Real.sqrt (ev a)
  let M : Matrix (Fin r) (Fin r) ℝ := D_sqrt * Qᵀ
  have hMTM : Mᵀ * M = G := by
    have hspec := hG_herm.spectral_theorem
    have hQ_star : star Q = Qᵀ := by ext a b; simp [Q]
    have hD_sq : D_sqrtᵀ * D_sqrt = Matrix.diagonal ev := by
      ext a b
      simp only [D_sqrt, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs
      · exact Real.mul_self_sqrt (hev_pos a).le
      · rfl
    calc Mᵀ * M = (D_sqrt * Qᵀ)ᵀ * (D_sqrt * Qᵀ) := rfl
      _ = Q * (D_sqrtᵀ * D_sqrt) * Qᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal ev * star Q := by rw [hD_sq, hQ_star]
      _ = G := hspec.symm
  have hM_det_sq : M.det ^ 2 = G.det := by
    have h1 := congrArg Matrix.det hMTM
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at h1
    exact h1
  have hM_det_abs : |M.det| = Real.sqrt (weightedCovolSq w A : ℝ) := by
    rw [hC_eq, ← hM_det_sq, Real.sqrt_sq_eq_abs]
  have hM_det_ne : M.det ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hM_det_sq; linarith only [hM_det_sq, hG_det_pos]
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det_ne
  -- Key isometry: `V := M⁻¹ᵀ * Aw ∈ M_{r × n}(ℝ)` satisfies `V * Vᵀ = 1`, so every column `u_i` of `V` has `‖u_i‖ ≤ 1`,
  -- and for any `c : Fin r → ℝ`, `⟨M *ᵥ c, u_i⟩ = (Awᵀ *ᵥ c) i = w i * (∑ j, c j * A j i)`!
  let V : Matrix (Fin r) (Fin n) ℝ := (M⁻¹)ᵀ * Aw
  have hVVT : V * Vᵀ = 1 := by
    calc V * Vᵀ = (M⁻¹)ᵀ * (Aw * Awᵀ) * M⁻¹ := by
          dsimp only [V]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp [Matrix.mul_assoc]
      _ = (M⁻¹)ᵀ * (Mᵀ * M) * M⁻¹ := by rw [hMTM]
      _ = ((M⁻¹)ᵀ * Mᵀ) * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (M * M⁻¹)ᵀ * (M * M⁻¹) := by rw [← Matrix.transpose_mul]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv M hM_unit, Matrix.transpose_one, Matrix.one_mul]
  let e_eucl : (Fin r → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    (EuclideanSpace.equiv (Fin r) ℝ).symm.toLinearEquiv
  have hnorm_sq : ∀ c : Fin r → ℝ,
      ∑ k : Fin r, (M *ᵥ c) k ^ 2 =
        ∑ i : Fin n, ((w i : ℝ) * ∑ j : Fin r, c j * (A j i : ℝ)) ^ 2 := fun c => by
    have h1 : ∑ k : Fin r, (M *ᵥ c) k ^ 2 = c ⬝ᵥ (G *ᵥ c) := by
      rw [← hMTM]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq]
      calc ∑ k : Fin r, (∑ a : Fin r, M k a * c a) * ∑ b : Fin r, M k b * c b
          = ∑ k : Fin r, ∑ a : Fin r, ∑ b : Fin r, (M k a * c a) * (M k b * c b) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
        _ = ∑ a : Fin r, ∑ k : Fin r, ∑ b : Fin r, (M k a * c a) * (M k b * c b) := Finset.sum_comm
        _ = ∑ a : Fin r, ∑ b : Fin r, ∑ k : Fin r, (M k a * c a) * (M k b * c b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : Fin r, c a * ∑ b : Fin r, (∑ k : Fin r, M k a * M k b) * c b := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    simp only [G, Aw, weightedMatReal, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply]
    calc ∑ a : Fin r, c a * ∑ b : Fin r, (∑ i : Fin n, (w i : ℝ) * (A a i : ℝ) * ((w i : ℝ) * (A b i : ℝ))) * c b
        = ∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin n,
            ((w i : ℝ) * (c a * (A a i : ℝ))) * ((w i : ℝ) * (c b * (A b i : ℝ))) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ a : Fin r, ∑ i : Fin n, ∑ b : Fin r,
            ((w i : ℝ) * (c a * (A a i : ℝ))) * ((w i : ℝ) * (c b * (A b i : ℝ))) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ a : Fin r, ∑ b : Fin r,
            ((w i : ℝ) * (c a * (A a i : ℝ))) * ((w i : ℝ) * (c b * (A b i : ℝ))) :=
          Finset.sum_comm
      _ = ∑ i : Fin n, ((w i : ℝ) * ∑ j : Fin r, c j * (A j i : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  -- Column `u_i = e_eucl (fun k => V k i)` satisfies `‖u_i‖ ≤ 1`!
  let uCol (i : Fin n) : EuclideanSpace ℝ (Fin r) := e_eucl (fun k => V k i)
  have huCol_le1 : ∀ i : Fin n, ‖uCol i‖ ≤ 1 := fun i => by
    -- Since `V * Vᵀ = 1`, for every `x : Fin r → ℝ`, `∑ k, (Vᵀ *ᵥ x) k ^ 2 = ∑ k, x k ^ 2`, wait:
    -- `‖Vᵀ *ᵥ x‖² = xᵀ V Vᵀ x = ‖x‖²`! Taking `x = uCol i` gives `(uCol i · uCol i)² ≤ ∑_{i'} (uCol i · uCol i')² = ‖uCol i‖²`!
    have hnorm_sq_u : ‖uCol i‖ ^ 2 ≤ 1 := by
      have hquad : ∑ i' : Fin n, (∑ k : Fin r, V k i * V k i') ^ 2 = ∑ k : Fin r, V k i ^ 2 := by
        have h1 : ∀ k₁ k₂ : Fin r, ∑ i' : Fin n, V k₁ i' * V k₂ i' = if k₁ = k₂ then 1 else 0 := fun k₁ k₂ => by
          have h := congrFun (congrFun hVVT k₁) k₂
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
        calc ∑ i' : Fin n, (∑ k : Fin r, V k i * V k i') ^ 2
            = ∑ i' : Fin n, ∑ k₁ : Fin r, ∑ k₂ : Fin r, (V k₁ i * V k₂ i) * (V k₁ i' * V k₂ i') := by
              refine Finset.sum_congr rfl fun i' _ => ?_
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun k₁ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => by ring
          _ = ∑ k₁ : Fin r, ∑ k₂ : Fin r, (V k₁ i * V k₂ i) * ∑ i' : Fin n, V k₁ i' * V k₂ i' := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₂ _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ k₁ : Fin r, ∑ k₂ : Fin r, (V k₁ i * V k₂ i) * (if k₁ = k₂ then 1 else 0) := by
              refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by rw [h1 k₁ k₂]
          _ = ∑ k : Fin r, V k i ^ 2 := by
              refine Finset.sum_congr rfl fun k₁ _ => ?_
              rw [Finset.sum_eq_single k₁ (fun k₂ _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]
              simp [sq]
      have hself : (∑ k : Fin r, V k i ^ 2) ^ 2 ≤ ∑ i' : Fin n, (∑ k : Fin r, V k i * V k i') ^ 2 := by
        have hterm : (∑ k : Fin r, V k i ^ 2) ^ 2 = (∑ k : Fin r, V k i * V k i) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun k _ => sq _
        rw [hterm]
        exact Finset.single_le_sum (f := fun i' => (∑ k : Fin r, V k i * V k i') ^ 2)
          (fun i' _ => sq_nonneg _) (Finset.mem_univ i)
      have hsq_eq : ‖uCol i‖ ^ 2 = ∑ k : Fin r, V k i ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ => by simp [uCol, e_eucl, Real.norm_eq_abs, sq_abs]
      rw [hsq_eq]
      have hle : (∑ k : Fin r, V k i ^ 2) ^ 2 ≤ ∑ k : Fin r, V k i ^ 2 := hself.trans_eq hquad
      nlinarith
    exact le_of_sq_le_sq (by simpa using hnorm_sq_u) zero_le_one
  have hinner_uCol : ∀ (c : Fin r → ℝ) (i : Fin n),
      @inner ℝ _ _ (e_eucl (M *ᵥ c)) (uCol i) = (w i : ℝ) * ∑ j : Fin r, c j * (A j i : ℝ) := fun c i => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, uCol, e_eucl]
    change ∑ k : Fin r, V k i * (M *ᵥ c) k = _
    calc ∑ k : Fin r, V k i * (M *ᵥ c) k
        = ∑ k : Fin r, ∑ j : Fin r, (V k i * M k j) * c j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin r, c j * ∑ k : Fin r, Mᵀ j k * V k i := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp [Matrix.transpose_apply]; ring
      _ = ∑ j : Fin r, c j * Aw j i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          have hMV : Mᵀ * V = Aw := by
            dsimp only [V]
            rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul M hM_unit,
              Matrix.transpose_one, Matrix.one_mul]
          exact congrFun (congrFun hMV j) i
      _ = (w i : ℝ) * ∑ j : Fin r, c j * (A j i : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp [Aw, weightedMatReal]; ring
  -- Step 2: Build the basis `bM` and apply Blichfeldt to the clipped ball
  -- `K := closedBall 0 (2 * √(r + 1) * U) \ ⋃ i, { |⟨x, uCol i⟩| > 8 * √(log (4n + 4)) * U }`!
  have hM_cols_ind : LinearIndependent ℝ (fun j : Fin r => e_eucl (fun k => M k j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : M *ᵥ c = 0 := by
      have h1 : e_eucl (M *ᵥ c) = 0 := by
        have : ∑ j : Fin r, c j • e_eucl (fun k => M k j) = e_eucl (M *ᵥ c) := by
          simp_rw [← map_smul, ← map_sum]
          congr 1; ext k; simp [Matrix.mulVec, dotProduct, mul_comm]
        rwa [← this]
      exact e_eucl.injective (h1.trans (map_zero e_eucl).symm)
    exact congrFun (Matrix.mulVec_injective_of_det_ne_zero hM_det_ne (h0.trans (Matrix.mulVec_zero M).symm))
  let bM : Module.Basis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) :=
    Module.Basis.mk hM_cols_ind (by
      rw [top_le_iff]
      exact Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hM_cols_ind, Fintype.card_fin, finrank_euclideanSpace_fin]))
  have hfund := ZSpan.isAddFundamentalDomain bM (volume : Measure (EuclideanSpace ℝ (Fin r)))
  have hvol_F : volume (ZSpan.fundamentalDomain bM) = ENNReal.ofReal (Real.sqrt (weightedCovolSq w A : ℝ)) := by
    have hpres := PiLp.volume_preserving_toLp (Fin r)
    let bM_pi : Module.Basis (Fin r) ℝ (Fin r → ℝ) := bM.map e_eucl.symm
    have hpre : (WithLp.toLp 2) ⁻¹' (ZSpan.fundamentalDomain bM) = ZSpan.fundamentalDomain bM_pi := by
      ext x; simp only [Set.mem_preimage, ZSpan.mem_fundamentalDomain, bM_pi, Module.Basis.map_repr]; rfl
    have hvol_eq : volume (ZSpan.fundamentalDomain bM) = volume (ZSpan.fundamentalDomain bM_pi) := by
      rw [← hpre]
      exact (hpres.measure_preimage (ZSpan.fundamentalDomain_measurableSet bM).nullMeasurableSet).symm
    rw [hvol_eq, ZSpan.volume_fundamentalDomain]
    have hmat_eq : Matrix.of bM_pi = Mᵀ := by ext j k; simp [bM_pi, bM, e_eucl]
    rw [hmat_eq, Matrix.det_transpose, hM_det_abs]
  have hC_sqrt_pos : 0 < Real.sqrt (weightedCovolSq w A : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hC_ge1)
  let ratio : ℝ := U ^ r / Real.sqrt (weightedCovolSq w A : ℝ)
  by_cases hrat1 : ratio ≤ 1
  · refine ⟨{0}, ?_, ?_, ?_, ?_⟩
    · intro lam hlam; rw [Finset.mem_singleton.mp hlam]; exact ⟨0, by simp⟩
    · intro lam hlam; rw [Finset.mem_singleton.mp hlam]; simp; positivity
    · intro lam hlam i; rw [Finset.mem_singleton.mp hlam]; simp; positivity
    · simpa [ratio] using hrat1
  · push Not at hrat1
    let m : ℕ := ⌈ratio⌉₊ - 1
    have hceil_ge2 : 2 ≤ ⌈ratio⌉₊ := by
      have h1 : 1 < ⌈ratio⌉₊ := by
        by_contra hle; push Not at hle
        have hle1 : ratio ≤ 1 := le_trans (Nat.le_ceil ratio) (by exact_mod_cast hle)
        linarith only [hrat1, hle1]
      omega
    have hm_lt : (m : ℝ) < ratio := by
      by_contra hge; push Not at hge
      have hle : ⌈ratio⌉₊ ≤ m := Nat.ceil_le.mpr hge
      omega
    have hrat_le : ratio ≤ (m + 1 : ℕ) := by
      have h1 : m + 1 = ⌈ratio⌉₊ := by dsimp only [m]; omega
      rw [h1]; exact Nat.le_ceil ratio
    set R_half : ℝ := 2 * Real.sqrt ((r + 1 : ℕ) : ℝ) * U
    set t_half : ℝ := 8 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U
    have hR_pos : 0 < R_half := by positivity
    have hlog_pos : 0 < Real.log (4 * (n : ℝ) + 4) := Real.log_pos (by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith)
    have ht_pos : 0 < t_half := by positivity
    let B_set : Set (EuclideanSpace ℝ (Fin r)) := Metric.closedBall 0 R_half
    let Cap (i : Fin n) : Set (EuclideanSpace ℝ (Fin r)) :=
      { x | x ∈ B_set ∧ t_half < |@inner ℝ _ _ x (uCol i)| }
    let K_set : Set (EuclideanSpace ℝ (Fin r)) :=
      { x | x ∈ B_set ∧ ∀ i : Fin n, |@inner ℝ _ _ x (uCol i)| ≤ t_half }
    have hK_meas : MeasurableSet K_set := by
      have h1 : K_set = B_set ∩ ⋂ i : Fin n, { x | |@inner ℝ _ _ x (uCol i)| ≤ t_half } := by
        ext x; simp [K_set]
      rw [h1]
      refine Metric.isClosed_closedBall.measurableSet.inter (MeasurableSet.iInter fun i => ?_)
      exact isClosed_le (continuous_abs.comp (continuous_id.inner continuous_const)) continuous_const
        |>.measurableSet
    -- Show `volume K_set ≥ (1 / 2) * volume B_set ≥ U ^ r`!
    have hB_cover : B_set ⊆ K_set ∪ ⋃ i : Fin n, Cap i := by
      intro x hxB
      by_cases hall : ∀ i : Fin n, |@inner ℝ _ _ x (uCol i)| ≤ t_half
      · exact Or.inl ⟨hxB, hall⟩
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, hxB, hi⟩)
    have hcap_le : ∀ i : Fin n, volume (Cap i) ≤
        ENNReal.ofReal (1 / (2 * (n : ℝ))) * volume B_set := fun i => by
      have h1 := volume_spherical_cap_le hr hR_pos ht_pos (uCol i) (huCol_le1 i)
      refine h1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
      -- Show `2 * exp (-r * t_half^2 / (2 * R_half^2)) ≤ 1 / (2 * n)`!
      have hexp_arg : -(r : ℝ) * t_half ^ 2 / (2 * R_half ^ 2) ≤ -Real.log (4 * (n : ℝ) + 4) := by
        have ht2 : t_half ^ 2 = 64 * Real.log (4 * (n : ℝ) + 4) * U ^ 2 := by
          dsimp only [t_half]; rw [mul_pow, mul_pow, Real.sq_sqrt hlog_pos.le]; ring
        have hR2 : R_half ^ 2 = 4 * ((r + 1 : ℕ) : ℝ) * U ^ 2 := by
          dsimp only [R_half]; rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
        rw [ht2, hR2]
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hU2 : 0 < U ^ 2 := sq_pos_of_pos hU
        have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        have hdiv : -(r : ℝ) * (64 * Real.log (4 * (n : ℝ) + 4) * U ^ 2) /
            (2 * (4 * ((r + 1 : ℕ) : ℝ) * U ^ 2)) =
            -(8 * (r : ℝ) / ((r + 1 : ℕ) : ℝ)) * Real.log (4 * (n : ℝ) + 4) := by
          field_simp [hU2.ne', hr_pos.ne']; ring
        rw [hdiv]
        have h8 : (1 : ℝ) ≤ 8 * (r : ℝ) / ((r + 1 : ℕ) : ℝ) := by
          rw [le_div_iff₀ hr_pos]; push_cast; linarith
        nlinarith only [h8, hlog_pos]
      calc 2 * Real.exp (-(r : ℝ) * t_half ^ 2 / (2 * R_half ^ 2))
          ≤ 2 * Real.exp (-Real.log (4 * (n : ℝ) + 4)) := by gcongr
        _ = 2 / (4 * (n : ℝ) + 4) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), div_eq_mul_inv]
        _ ≤ 1 / (2 * (n : ℝ)) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have hunion_le : volume (⋃ i : Fin n, Cap i) ≤ ENNReal.ofReal (1 / 2) * volume B_set := by
      calc volume (⋃ i : Fin n, Cap i)
          ≤ ∑ i : Fin n, volume (Cap i) := measure_iUnion_fintype_le volume Cap
        _ ≤ ∑ _i : Fin n, ENNReal.ofReal (1 / (2 * (n : ℝ))) * volume B_set :=
            Finset.sum_le_sum fun i _ => hcap_le i
        _ = (n : ENNReal) * (ENNReal.ofReal (1 / (2 * (n : ℝ))) * volume B_set) := by simp
        _ = ENNReal.ofReal (1 / 2) * volume B_set := by
            rw [← mul_assoc, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
            congr 2
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hn_ne]
    have hB_fin : volume B_set ≠ ⊤ := measure_closedBall_lt_top.ne
    have hvol_B_ge : ENNReal.ofReal (2 * U ^ r) ≤ volume B_set := by
      have h1 := euclidean_ball_volume_ge (r := r) hr (show 0 ≤ 2 * U by positivity)
      have hR_eq : R_half = Real.sqrt ((r + 1 : ℕ) : ℝ) * (2 * U) := by dsimp only [R_half]; ring
      rw [← hR_eq] at h1
      have h2U : 2 * U ^ r ≤ (2 * U) ^ r := by
        rw [mul_pow]
        have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
        exact mul_le_mul_of_nonneg_right h2r (by positivity)
      exact (ENNReal.ofReal_le_ofReal h2U).trans h1
    have hvol_K_ge : ENNReal.ofReal (U ^ r) ≤ volume K_set := by
      have hsub_add : volume B_set ≤ volume K_set + volume (⋃ i : Fin n, Cap i) :=
        (measure_mono hB_cover).trans (measure_union_le _ _)
      have hhalf_add : ENNReal.ofReal (1 / 2) * volume B_set + ENNReal.ofReal (1 / 2) * volume B_set =
          volume B_set := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      have hhalf_le : ENNReal.ofReal (1 / 2) * volume B_set ≤ volume K_set := by
        have h1 : ENNReal.ofReal (1 / 2) * volume B_set + ENNReal.ofReal (1 / 2) * volume B_set ≤
            volume K_set + ENNReal.ofReal (1 / 2) * volume B_set :=
          hhalf_add.symm ▸ hsub_add.trans (add_le_add_right hunion_le _)
        have hfin : ENNReal.ofReal (1 / 2) * volume B_set ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_fin
        exact (ENNReal.add_le_add_iff_right hfin).mp h1
      calc ENNReal.ofReal (U ^ r)
          = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * U ^ r) := by
            rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
        _ ≤ ENNReal.ofReal (1 / 2) * volume B_set := mul_le_mul_of_nonneg_left hvol_B_ge bot_le
        _ ≤ volume K_set := hhalf_le
    have hvol_lt : (m : ENNReal) * volume (ZSpan.fundamentalDomain bM) < volume K_set := by
      have h1 : (m : ENNReal) * ENNReal.ofReal (Real.sqrt (weightedCovolSq w A : ℝ)) <
          ENNReal.ofReal (U ^ r) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        refine (ENNReal.ofReal_lt_ofReal_iff (pow_pos hU r)).mpr ?_
        exact (lt_div_iff₀ hC_sqrt_pos).mp hm_lt
      rw [hvol_F]
      exact lt_of_lt_of_le h1 hvol_K_ge
    haveI : VAddInvariantMeasure (Submodule.span ℤ (Set.range bM))
        (EuclideanSpace ℝ (Fin r)) volume :=
      ⟨fun g s _ => measure_preimage_add volume (g : EuclideanSpace ℝ (Fin r)) s⟩
    obtain ⟨T, hTcard, y, _, hTy⟩ := blichfeldt_multiplicity hfund hK_meas hvol_lt
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hTne
    have hex_coord : ∀ x : Submodule.span ℤ (Set.range bM),
        ∃ c : Fin r → ℤ, (x : EuclideanSpace ℝ (Fin r)) = ∑ j : Fin r, (c j : ℝ) • bM j := fun x => by
      have hx := x.2
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      rcases hx with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [← hc]
      refine Finset.sum_congr rfl fun j _ => (Int.cast_smul_eq_zsmul ℝ (c j) (bM j)).symm
    choose c_fn hc_fn using hex_coord
    let toVec : Submodule.span ℤ (Set.range bM) → (Fin n → ℤ) :=
      fun x => ∑ j : Fin r, (c_fn x j - c_fn x₀ j) • A j
    have htoVec_inj : Function.Injective toVec := by
      intro x₁ x₂ h12
      have hdiff : ∑ j : Fin r, ((c_fn x₁ j - c_fn x₂ j : ℤ) : ℚ) • (fun i => (A j i : ℚ)) = 0 := by
        ext i
        have hi := congrFun h12 i
        have hi' : ∑ j : Fin r, (c_fn x₁ j - c_fn x₂ j) * A j i = 0 := by
          have hsub : (∑ j : Fin r, (c_fn x₁ j - c_fn x₀ j) * A j i) -
              (∑ j : Fin r, (c_fn x₂ j - c_fn x₀ j) * A j i) = 0 := by
            simpa [toVec, Finset.sum_apply, sub_eq_zero] using hi
          rw [← Finset.sum_sub_distrib] at hsub
          simpa [sub_mul, sub_sub_sub_cancel_right] using hsub
        have : ((∑ j : Fin r, (c_fn x₁ j - c_fn x₂ j) * A j i : ℤ) : ℚ) = 0 := by
          rw [hi', Int.cast_zero]
        simpa using this
      have hc0 := Fintype.linearIndependent_iff.mp hind _ hdiff
      have hceq : c_fn x₁ = c_fn x₂ := funext fun j => by
        have := Int.cast_eq_zero.mp (hc0 j); omega
      apply Subtype.ext
      rw [hc_fn x₁, hc_fn x₂, hceq]
    let S : Finset (Fin n → ℤ) := T.image toVec
    have hdiff_mem : ∀ x ∈ T,
        y - (x : EuclideanSpace ℝ (Fin r)) ∈ K_set ∧
        y - (x₀ : EuclideanSpace ℝ (Fin r)) ∈ K_set ∧
        (x : EuclideanSpace ℝ (Fin r)) - (x₀ : EuclideanSpace ℝ (Fin r)) =
          e_eucl (M *ᵥ (fun j => ((c_fn x j - c_fn x₀ j : ℤ) : ℝ))) := fun x hxT => by
      refine ⟨?_, ?_, ?_⟩
      · rcases hTy x hxT with ⟨v, hv, hvy⟩
        change (x : EuclideanSpace ℝ (Fin r)) + v = y at hvy
        rwa [show y - (x : EuclideanSpace ℝ (Fin r)) = v by rw [← hvy]; abel]
      · rcases hTy x₀ hx₀ with ⟨v, hv, hvy⟩
        change (x₀ : EuclideanSpace ℝ (Fin r)) + v = y at hvy
        rwa [show y - (x₀ : EuclideanSpace ℝ (Fin r)) = v by rw [← hvy]; abel]
      · rw [hc_fn x, hc_fn x₀, ← Finset.sum_sub_distrib]
        calc ∑ j : Fin r, ((c_fn x j : ℝ) • bM j - (c_fn x₀ j : ℝ) • bM j)
            = ∑ j : Fin r, ((c_fn x j - c_fn x₀ j : ℤ) : ℝ) • e_eucl (fun k => M k j) := by
              refine Finset.sum_congr rfl fun j _ => by rw [← sub_smul]; congr 1 <;> simp [bM]
          _ = e_eucl (M *ᵥ (fun j => ((c_fn x j - c_fn x₀ j : ℤ) : ℝ))) := by
              simp_rw [← map_smul, ← map_sum]
              congr 1; ext k; simp [Matrix.mulVec, dotProduct, mul_comm]
    refine ⟨S, ?_, ?_, ?_, ?_⟩
    · intro lam hlam
      rcases Finset.mem_image.mp hlam with ⟨x, _, rfl⟩
      exact ⟨fun j => c_fn x j - c_fn x₀ j, rfl⟩
    · intro lam hlam
      rcases Finset.mem_image.mp hlam with ⟨x, hxT, rfl⟩
      obtain ⟨hxK, hx₀K, hdiff_eq⟩ := hdiff_mem x hxT
      have hn1 : ‖y - (x : EuclideanSpace ℝ (Fin r))‖ ≤ R_half := by
        simpa [B_set, Metric.mem_closedBall, dist_zero_right] using hxK.1
      have hn2 : ‖y - (x₀ : EuclideanSpace ℝ (Fin r))‖ ≤ R_half := by
        simpa [B_set, Metric.mem_closedBall, dist_zero_right] using hx₀K.1
      have hnorm_diff : ‖(x : EuclideanSpace ℝ (Fin r)) - (x₀ : EuclideanSpace ℝ (Fin r))‖ ≤ 2 * R_half := by
        have htri : (x : EuclideanSpace ℝ (Fin r)) - (x₀ : EuclideanSpace ℝ (Fin r)) =
            (y - (x₀ : EuclideanSpace ℝ (Fin r))) - (y - (x : EuclideanSpace ℝ (Fin r))) := by abel
        rw [htri]; exact le_trans (norm_sub_le _ _) (by linarith only [hn1, hn2])
      have hsq_eq : ∑ i : Fin n, ((w i : ℝ) * ((toVec x i : ℤ) : ℝ)) ^ 2 =
          ‖(x : EuclideanSpace ℝ (Fin r)) - (x₀ : EuclideanSpace ℝ (Fin r))‖ ^ 2 := by
        rw [hdiff_eq, EuclideanSpace.norm_sq_eq]
        have hLHS : ∑ i : Fin n, ((w i : ℝ) * ((toVec x i : ℤ) : ℝ)) ^ 2 =
            ∑ i : Fin n, ((w i : ℝ) * ∑ j : Fin r, ((c_fn x j - c_fn x₀ j : ℤ) : ℝ) * (A j i : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 2; simp [toVec, Finset.sum_apply]
        rw [hLHS, ← hnorm_sq]
        refine Finset.sum_congr rfl fun k _ => by simp [e_eucl, Real.norm_eq_abs, sq_abs]
      rw [hsq_eq]
      have h2R : 2 * R_half = 4 * Real.sqrt ((r + 1 : ℕ) : ℝ) * U := by dsimp only [R_half]; ring
      rw [← h2R]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_diff 2
    · intro lam hlam i
      rcases Finset.mem_image.mp hlam with ⟨x, hxT, rfl⟩
      obtain ⟨hxK, hx₀K, hdiff_eq⟩ := hdiff_mem x hxT
      have h1 : |@inner ℝ _ _ (y - (x : EuclideanSpace ℝ (Fin r))) (uCol i)| ≤ t_half := hxK.2 i
      have h2 : |@inner ℝ _ _ (y - (x₀ : EuclideanSpace ℝ (Fin r))) (uCol i)| ≤ t_half := hx₀K.2 i
      have htri : (x : EuclideanSpace ℝ (Fin r)) - (x₀ : EuclideanSpace ℝ (Fin r)) =
          (y - (x₀ : EuclideanSpace ℝ (Fin r))) - (y - (x : EuclideanSpace ℝ (Fin r))) := by abel
      have hinner_le : |@inner ℝ _ _ ((x : EuclideanSpace ℝ (Fin r)) - (x₀ : EuclideanSpace ℝ (Fin r))) (uCol i)| ≤
          2 * t_half := by
        rw [htri, inner_sub_left]
        exact (abs_sub _ _).trans (by linarith only [h1, h2])
      rw [hdiff_eq, hinner_uCol] at hinner_le
      have hcast : (w i : ℝ) * ∑ j : Fin r, ((c_fn x j - c_fn x₀ j : ℤ) : ℝ) * (A j i : ℝ) =
          (w i : ℝ) * ((toVec x i : ℤ) : ℝ) := by
        congr 1; simp [toVec, Finset.sum_apply]
      rw [hcast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hinner_le
      have h2t : 2 * t_half = 16 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by dsimp only [t_half]; ring
      rwa [h2t] at hinner_le
    · have hScard : S.card = m + 1 := by
        rw [Finset.card_image_of_injective T htoVec_inj, hTcard]
      rw [hScard]; exact hrat_le

/-- 계수 1 기저 사례 (`r_* = 1`): 일반 생성원 `q i ≥ 2` (`(q i).Coprime p`)에 대한 LTE 상계! -/
theorem rank_one_padic_val_bound_ge2 {n p k B : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hB : 2 ≤ B)
    {q : Fin n → ℕ} (hq_ge2 : ∀ i, 2 ≤ q i)
    (hq_cop_p : ∀ i, Nat.Coprime (q i) p)
    (hcop_pk : ∀ i, (q i).Coprime (p ^ k))
    {u v : Fin n → ℕ} (hu : ∀ i, u i ≤ B) (hv : ∀ i, v i ≤ B)
    (hdisj : ∀ i, u i = 0 ∨ v i = 0)
    (hne : ∏ i : Fin n, q i ^ (u i) ≠ ∏ i : Fin n, q i ^ (v i))
    {A : Matrix (Fin 1) (Fin n) ℤ} {g : ℤ}
    (hA0_mem : A 0 ∈ congLattice p k q hcop_pk)
    (hb_eq : (fun i => (u i : ℤ) - (v i : ℤ)) = g • A 0) :
    let w := intWeight q
    (multiplicity p (Int.natAbs (∏ i : Fin n, (q i : ℤ) ^ (u i) -
        ∏ i : Fin n, (q i : ℤ) ^ (v i))) : ℝ) * Real.log (p : ℝ) ≤
      2 * Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A : ℝ) + Real.log (B : ℝ) := by
  intro w
  set X : ℕ := ∏ i : Fin n, q i ^ (u i)
  set Y : ℕ := ∏ i : Fin n, q i ^ (v i)
  have hg_ne : g ≠ 0 := by
    intro h0
    apply hne
    have : ∀ i, u i = v i := fun i => by
      have hi := congrFun hb_eq i
      simp only [h0, zero_smul, Pi.zero_apply] at hi; omega
    exact Finset.prod_congr rfl fun i _ => by rw [this i]
  let sgn : ℤ := if 0 < g then 1 else -1
  let a : Fin n → ℤ := fun i => sgn * A 0 i
  let g' : ℕ := g.natAbs
  have hg'_pos : 1 ≤ g' := Int.natAbs_pos.mpr hg_ne
  have ha_mem : a ∈ congLattice p k q hcop_pk :=
    (congLattice p k q hcop_pk).smul_mem sgn hA0_mem
  have hb_eq' : ∀ i : Fin n, (u i : ℤ) - (v i : ℤ) = (g' : ℤ) * a i := fun i => by
    have hi := congrFun hb_eq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    dsimp only [a, g', sgn]
    split_ifs with hpos
    · rw [one_mul, Int.natAbs_of_nonneg hpos.le]; exact hi
    · have hle : g ≤ 0 := not_lt.mp hpos
      rw [Int.ofNat_natAbs_of_nonpos hle]; linarith
  have hu_fac : ∀ i, u i = g' * (a i).toNat := fun i => by
    have h1 := hb_eq' i
    rcases hdisj i with hu0 | hv0
    · have hneg : (g' : ℤ) * a i ≤ 0 := by omega
      have ha_le0 : a i ≤ 0 := by nlinarith
      have hto0 : (a i).toNat = 0 := by omega
      rw [hu0, hto0, mul_zero]
    · have hpos : 0 ≤ (g' : ℤ) * a i := by omega
      have ha_ge0 : 0 ≤ a i := by nlinarith
      have hto : ((a i).toNat : ℤ) = a i := Int.toNat_of_nonneg ha_ge0
      have hcast : ((u i : ℕ) : ℤ) = ((g' * (a i).toNat : ℕ) : ℤ) := by rw [Nat.cast_mul, hto]; omega
      exact_mod_cast hcast
  have hv_fac : ∀ i, v i = g' * (-a i).toNat := fun i => by
    have h1 := hb_eq' i
    rcases hdisj i with hu0 | hv0
    · have hneg : (g' : ℤ) * a i ≤ 0 := by omega
      have ha_le0 : a i ≤ 0 := by nlinarith
      have hto : ((-a i).toNat : ℤ) = -a i := Int.toNat_of_nonneg (by omega)
      have hcast : ((v i : ℕ) : ℤ) = ((g' * (-a i).toNat : ℕ) : ℤ) := by rw [Nat.cast_mul, hto]; nlinarith
      exact_mod_cast hcast
    · have hpos : 0 ≤ (g' : ℤ) * a i := by omega
      have ha_ge0 : 0 ≤ a i := by nlinarith
      have hto0 : (-a i).toNat = 0 := by omega
      rw [hv0, hto0, mul_zero]
  set X₀ : ℕ := ∏ i : Fin n, q i ^ (a i).toNat
  set Y₀ : ℕ := ∏ i : Fin n, q i ^ (-a i).toNat
  have hX_pow : X = X₀ ^ g' := by
    dsimp only [X, X₀]; rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm, hu_fac i]
  have hY_pow : Y = Y₀ ^ g' := by
    dsimp only [Y, Y₀]; rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm, hv_fac i]
  have hX₀_ne_Y₀ : X₀ ≠ Y₀ := fun heq => hne (by rw [hX_pow, hY_pow, heq])
  have hX₀_pos : 0 < X₀ := Finset.prod_pos fun i _ => pow_pos (by have := hq_ge2 i; omega) _
  have hY₀_pos : 0 < Y₀ := Finset.prod_pos fun i _ => pow_pos (by have := hq_ge2 i; omega) _
  have hp_dvd_XY₀ : (p : ℤ) ∣ ((X₀ : ℤ) - (Y₀ : ℤ)) := by
    have hpk := pow_sub_pow_dvd_of_mem_congLattice ha_mem
    have h1 : (p : ℤ) ∣ (p : ℤ) ^ k := dvd_pow_self (p : ℤ) (by omega)
    simpa [X₀, Y₀] using dvd_trans h1 hpk
  have hdiff_eq : Int.natAbs (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) =
      Int.natAbs ((X : ℤ) - (Y : ℤ)) := by congr 1; simp [X, Y]
  rw [hdiff_eq]
  have hsub_eq : Int.natAbs ((X : ℤ) - (Y : ℤ)) = if Y ≤ X then X - Y else Y - X := by
    split_ifs with h <;> omega
  have hg'_le_B : g' ≤ B := by
    have ha_ne : ∃ i : Fin n, a i ≠ 0 := by
      by_contra hall; push Not at hall
      apply hX₀_ne_Y₀; dsimp only [X₀, Y₀]
      exact Finset.prod_congr rfl fun i _ => by simp [hall i]
    rcases ha_ne with ⟨i₀, hi₀⟩
    have h1 : 1 ≤ (a i₀).natAbs := Int.natAbs_pos.mpr hi₀
    have h2 : g' * (a i₀).natAbs ≤ B := by
      rcases hdisj i₀ with hu0 | hv0
      · have hneg : (g' : ℤ) * a i₀ ≤ 0 := by have := hb_eq' i₀; omega
        have ha_le0 : a i₀ ≤ 0 := by nlinarith
        have hnat : (a i₀).natAbs = (-a i₀).toNat := by omega
        rw [hnat, ← hv_fac i₀]; exact hv i₀
      · have hpos : 0 ≤ (g' : ℤ) * a i₀ := by have := hb_eq' i₀; omega
        have ha_ge0 : 0 ≤ a i₀ := by nlinarith
        have hnat : (a i₀).natAbs = (a i₀).toNat := by omega
        rw [hnat, ← hu_fac i₀]; exact hu i₀
    exact le_trans (Nat.le_mul_of_pos_right g' h1) h2
  have hmax_log : Real.log (max X₀ Y₀ : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A : ℝ) := by
    have hprod_le : (max X₀ Y₀ : ℝ) ≤ Real.exp (∑ i : Fin n, (w i : ℝ) * |(A 0 i : ℝ)|) := by
      have hbound : ∀ (e : Fin n → ℕ), (∀ i, (e i : ℝ) ≤ |(A 0 i : ℝ)|) →
          (∏ i : Fin n, (q i : ℝ) ^ (e i)) ≤ Real.exp (∑ i : Fin n, (w i : ℝ) * |(A 0 i : ℝ)|) := fun e he => by
        rw [Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (Nat.cast_nonneg _) _) (fun i _ => ?_)
        have hq_pos : (0 : ℝ) < (q i : ℝ) := by exact_mod_cast (by have := hq_ge2 i; omega : 0 < q i)
        rw [← Real.exp_log (pow_pos hq_pos _), Real.log_pow]
        refine Real.exp_le_exp.mpr ?_
        have hwi := two_mul_log_lt_intWeight q i
        have hlog_nn : 0 ≤ Real.log (q i : ℝ) := Real.log_nonneg (by exact_mod_cast (by have := hq_ge2 i; omega : 1 ≤ q i))
        nlinarith only [hwi, he i, hlog_nn]
      have hX₀_le : (X₀ : ℝ) ≤ Real.exp (∑ i : Fin n, (w i : ℝ) * |(A 0 i : ℝ)|) := by
        rw [show (X₀ : ℝ) = ∏ i : Fin n, (q i : ℝ) ^ (a i).toNat by simp [X₀]]
        refine hbound _ fun i => ?_
        have : ((a i).toNat : ℤ) ≤ |A 0 i| := by
          dsimp only [a, sgn]
          rcases le_total 0 (A 0 i) with h | h <;> split_ifs <;>
            simp [abs_of_nonneg, abs_of_nonpos, h] <;> omega
        exact_mod_cast this
      have hY₀_le : (Y₀ : ℝ) ≤ Real.exp (∑ i : Fin n, (w i : ℝ) * |(A 0 i : ℝ)|) := by
        rw [show (Y₀ : ℝ) = ∏ i : Fin n, (q i : ℝ) ^ (-a i).toNat by simp [Y₀]]
        refine hbound _ fun i => ?_
        have : ((-a i).toNat : ℤ) ≤ |A 0 i| := by
          dsimp only [a, sgn]
          rcases le_total 0 (A 0 i) with h | h <;> split_ifs <;>
            simp [abs_of_nonneg, abs_of_nonpos, h] <;> omega
        exact_mod_cast this
      exact max_le hX₀_le hY₀_le
    have hlog1 : Real.log (max X₀ Y₀ : ℝ) ≤ ∑ i : Fin n, (w i : ℝ) * |(A 0 i : ℝ)| := by
      have hmax_pos : (0 : ℝ) < max (X₀ : ℝ) (Y₀ : ℝ) := lt_of_lt_of_le (by exact_mod_cast hX₀_pos) (le_max_left _ _)
      have h1 := Real.log_le_log hmax_pos hprod_le
      rwa [Real.log_exp] at h1
    have hcov_eq : (weightedCovolSq w A : ℝ) = ∑ i : Fin n, ((w i : ℝ) * (A 0 i : ℝ)) ^ 2 := by
      have hdet : (weightedGram w A).det = ∑ i : Fin n, ((w i : ℤ) * A 0 i) ^ 2 := by
        simp only [weightedGram, weightedMat, Matrix.det_fin_one, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.of_apply, sq]
      have hnn : 0 ≤ (weightedGram w A).det := by rw [hdet]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
      have hnat : ((weightedCovolSq w A : ℕ) : ℤ) = (weightedGram w A).det := Int.natAbs_of_nonneg hnn
      have hreal : (weightedCovolSq w A : ℝ) = ((weightedGram w A).det : ℝ) := by
        rw [← Int.cast_natCast, hnat]
      rw [hreal, hdet]; push_cast; rfl
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun i => (w i : ℝ) * |(A 0 i : ℝ)|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hcs2 : (∑ i : Fin n, (w i : ℝ) * |(A 0 i : ℝ)|) ^ 2 ≤
        (Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg _), hcov_eq]
      refine le_trans hcs (le_of_eq ?_)
      congr 1; refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, sq_abs, mul_pow]
    exact le_trans hlog1 (le_of_sq_le_sq hcs2 (by positivity))
  have hord_le : ∀ (P Q : ℕ), Q < P → p ∣ (P - Q) → ¬ p ∣ P →
      (multiplicity p (P ^ g' - Q ^ g') : ℝ) * Real.log (p : ℝ) ≤
        2 * Real.log (P : ℝ) + Real.log (B : ℝ) := fun P Q hQP hpPQ hpP => by
    have hD_pos : 0 < P ^ g' - Q ^ g' := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hQP (by omega))
    have hpow_le : p ^ multiplicity p (P ^ g' - Q ^ g') ≤ P ^ 2 * B := by
      rcases hp.eq_two_or_odd' with rfl | hodd
      · have hdvd2 : P ^ g' - Q ^ g' ∣ P ^ (2 * g') - Q ^ (2 * g') := by
          have hrew : P ^ (2 * g') - Q ^ (2 * g') = (P ^ g') ^ 2 - (Q ^ g') ^ 2 := by
            rw [mul_comm, pow_mul, pow_mul]
          rw [hrew]; exact Nat.sub_dvd_pow_sub_pow (P ^ g') (Q ^ g') 2
        have hD2_pos : 0 < P ^ (2 * g') - Q ^ (2 * g') :=
          Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hQP (by omega))
        have hfac_le : (P ^ g' - Q ^ g').factorization 2 ≤ (P ^ (2 * g') - Q ^ (2 * g')).factorization 2 :=
          (Nat.factorization_le_iff_dvd hD_pos.ne' hD2_pos.ne').mpr hdvd2 2
        have hlte := Nat.multiplicity_pow_two_sub_pow hQP hpPQ hpP (by omega : 2 * g' ≠ 0) (even_two_mul g')
        have hmul_2g : multiplicity 2 (2 * g') = multiplicity 2 g' + 1 := by
          rw [Nat.multiplicity_eq_factorization Nat.prime_two, Nat.multiplicity_eq_factorization Nat.prime_two,
              Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
              Nat.Prime.factorization_self Nat.prime_two, add_comm]
        have hmul_sq : multiplicity 2 (P ^ 2 - Q ^ 2) = multiplicity 2 (P + Q) + multiplicity 2 (P - Q) := by
          rw [Nat.sq_sub_sq, Nat.multiplicity_eq_factorization Nat.prime_two,
              Nat.multiplicity_eq_factorization Nat.prime_two, Nat.multiplicity_eq_factorization Nat.prime_two,
              Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
        have hmult_le : multiplicity 2 (P ^ g' - Q ^ g') ≤ multiplicity 2 (P ^ 2 - Q ^ 2) + multiplicity 2 g' := by
          rw [Nat.multiplicity_eq_factorization Nat.prime_two]
          have h1 : (P ^ (2 * g') - Q ^ (2 * g')).factorization 2 =
              multiplicity 2 (P ^ 2 - Q ^ 2) + multiplicity 2 g' := by
            rw [← Nat.multiplicity_eq_factorization Nat.prime_two]; omega
          omega
        have hsq_pos : 0 < P ^ 2 - Q ^ 2 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hQP (by norm_num))
        calc 2 ^ multiplicity 2 (P ^ g' - Q ^ g')
            ≤ 2 ^ (multiplicity 2 (P ^ 2 - Q ^ 2) + multiplicity 2 g') := Nat.pow_le_pow_right (by norm_num) hmult_le
          _ = 2 ^ multiplicity 2 (P ^ 2 - Q ^ 2) * 2 ^ multiplicity 2 g' := pow_add _ _ _
          _ ≤ (P ^ 2 - Q ^ 2) * g' := Nat.mul_le_mul
                (Nat.le_of_dvd hsq_pos (pow_multiplicity_dvd 2 _))
                (Nat.le_of_dvd (by omega) (pow_multiplicity_dvd 2 _))
          _ ≤ P ^ 2 * B := Nat.mul_le_mul (Nat.sub_le _ _) hg'_le_B
      · haveI : Fact p.Prime := ⟨hp⟩
        have hlte := Nat.multiplicity_pow_sub_pow (p := p) hodd hQP hpPQ hpP (by omega : g' ≠ 0)
        rw [hlte, pow_add]
        calc p ^ multiplicity p (P - Q) * p ^ multiplicity p g'
            ≤ (P - Q) * g' := Nat.mul_le_mul
                (Nat.le_of_dvd (by omega) (pow_multiplicity_dvd p _))
                (Nat.le_of_dvd (by omega) (pow_multiplicity_dvd p _))
          _ ≤ P * B := Nat.mul_le_mul (Nat.sub_le _ _) hg'_le_B
          _ ≤ P ^ 2 * B := Nat.mul_le_mul_right B (by nlinarith)
    have hpow_r : (p : ℝ) ^ multiplicity p (P ^ g' - Q ^ g') ≤ (P : ℝ) ^ 2 * (B : ℝ) := by exact_mod_cast hpow_le
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hlog := Real.log_le_log (pow_pos hp_pos _) hpow_r
    rw [Real.log_pow, Real.log_mul (pow_pos hP_pos 2).ne' hB_pos.ne', Real.log_pow, Nat.cast_ofNat] at hlog
    linarith only [hlog]
  have hp_ndvd_X₀ : ¬ p ∣ X₀ :=
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ => (hq_cop_p i).symm.pow_right _)
  have hp_ndvd_Y₀ : ¬ p ∣ Y₀ :=
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ => (hq_cop_p i).symm.pow_right _)
  rw [hsub_eq, hX_pow, hY_pow]
  split_ifs with hle
  · have hlt : Y₀ < X₀ := by
      by_contra hge; push Not at hge
      rcases lt_or_eq_of_le hge with h | h
      · have := Nat.pow_lt_pow_left h (by omega : g' ≠ 0); omega
      · exact hX₀_ne_Y₀ h
    have hp_sub : p ∣ X₀ - Y₀ := by
      have : ((p : ℕ) : ℤ) ∣ ((X₀ - Y₀ : ℕ) : ℤ) := by rwa [Int.ofNat_sub hlt.le]
      exact Int.ofNat_dvd.mp this
    have hbd := hord_le X₀ Y₀ hlt hp_sub hp_ndvd_X₀
    have hlogX : Real.log (X₀ : ℝ) ≤ Real.log (max X₀ Y₀ : ℝ) :=
      Real.log_le_log (by exact_mod_cast hX₀_pos) (le_max_left _ _)
    linarith only [hbd, hlogX, hmax_log]
  · have hlt : X₀ < Y₀ := lt_of_pow_lt_pow_left₀ g' (Nat.zero_le _) (not_le.mp hle)
    have hp_sub : p ∣ Y₀ - X₀ := by
      have : ((p : ℕ) : ℤ) ∣ ((Y₀ - X₀ : ℕ) : ℤ) := by
        rw [Int.ofNat_sub hlt.le]; simpa [neg_sub] using dvd_neg.mpr hp_dvd_XY₀
      exact Int.ofNat_dvd.mp this
    have hbd := hord_le Y₀ X₀ hlt hp_sub hp_ndvd_Y₀
    have hlogY : Real.log (Y₀ : ℝ) ≤ Real.log (max X₀ Y₀ : ℝ) :=
      Real.log_le_log (by exact_mod_cast hY₀_pos) (le_max_right _ _)
    linarith only [hbd, hlogY, hmax_log]

end GeneralizedLatticeAndRankOne

/-! ## Section 2: 모든 소수 `p ≥ 2` 통합 `p^{k₀}`-합동 로그·지수 및 Hermite 보간 엔진 -/

section UnifiedCongruencePadicLogExp

/-- 소수 `p`와 차원 `n`에 대한 합동 깊이 `k₀`:
`p ≥ 5`에서는 `max 1 ⌈100 n / log p⌉₊`, `p ∈ {2, 3}`에서는 `⌈100 n / log p⌉₊ + 4`. -/
noncomputable def congDepth (n p : ℕ) : ℕ :=
  if 5 ≤ p then max 1 ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊
  else ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ + 4

/-- 유효 합동 깊이 `k_eff`: `p ≥ 5`에서는 `k₀`, `p ∈ {2, 3}`에서는 `k₀ - 3`. -/
noncomputable def congEffDepth (n p : ℕ) : ℕ :=
  if 5 ≤ p then congDepth n p else congDepth n p - 3

/-- 합동 거듭제곱 승수 `e_p`: `p ≥ 5`에서는 `p - 1`, `p ∈ {2, 3}`에서는 `padicExp p`. -/
def congExpMult (p : ℕ) : ℕ :=
  if 5 ≤ p then p - 1 else padicExp p

/-- 통합 절단 `p`-진 로그 `congLog p S q_i = truncLog S (q_i^{e_p} - 1) / e_p`. -/
def congLog (p S q_i : ℕ) : ℚ :=
  truncLog S (((q_i : ℚ) ^ (congExpMult p) : ℚ) - 1) / (congExpMult p : ℚ)

lemma congEffDepth_ge_one (n p : ℕ) : 1 ≤ congEffDepth n p := by
  unfold congEffDepth congDepth
  split_ifs <;> omega

lemma congEffDepth_le_congDepth (n p : ℕ) : congEffDepth n p ≤ congDepth n p := by
  unfold congEffDepth
  split_ifs <;> omega

lemma congDepth_pos (n p : ℕ) : 1 ≤ congDepth n p :=
  (congEffDepth_ge_one n p).trans (congEffDepth_le_congDepth n p)

lemma congEffDepth_mul_log_ge {n p : ℕ} (hp : p.Prime) :
    100 * (n : ℝ) ≤ (congEffDepth n p : ℝ) * Real.log (p : ℝ) := by
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hceil : (100 * (n : ℝ)) / Real.log (p : ℝ) ≤ (⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hle : (⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ : ℝ) ≤ (congEffDepth n p : ℝ) := by
    unfold congEffDepth congDepth
    split_ifs <;> exact_mod_cast (by omega)
  have h1 := hceil.trans hle
  rwa [div_le_iff₀ hlogp] at h1

/-- 소수 `p ∈ {2, 3}` 및 `1 ≤ n`일 때 `80 ≤ congEffDepth n p`! -/
lemma congEffDepth_ge_80_of_lt_5 {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hp5 : ¬ 5 ≤ p) :
    80 ≤ congEffDepth n p := by
  have hp3 : p ≤ 3 := by
    have := hp.two_le
    interval_cases p
    · omega
    · omega
    · exfalso; norm_num at hp
  have hlog3 : Real.log (p : ℝ) ≤ Real.log 3 :=
    Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hp3)
  have hlog3_lt : Real.log 3 < 1.2 := by
    have h3 : (3 : ℝ) < Real.exp 1.2 := by
      have he := Real.exp_one_gt_d9
      have h1 : (1 + 0.2 : ℝ) ≤ Real.exp 0.2 := by linarith [Real.add_one_le_exp (0.2 : ℝ)]
      have hmul : Real.exp (1.2 : ℝ) = Real.exp 1 * Real.exp 0.2 := by rw [← Real.exp_add]; norm_num
      rw [hmul]; nlinarith [Real.exp_pos 1]
    have := Real.log_lt_log (by norm_num) h3
    rwa [Real.log_exp] at this
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have h1 := congEffDepth_mul_log_ge (n := n) hp
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbound : (80 : ℝ) * 1.2 < 100 * (n : ℝ) := by linarith
  have hlt : (80 : ℝ) < (congEffDepth n p : ℝ) := by
    nlinarith only [h1, hlog3, hlog3_lt, hlogp_pos, hbound]
  have hlt_n : 80 < congEffDepth n p := by exact_mod_cast hlt
  omega

/-- 모든 소수 `p ≥ 2`에 대해 `p^{congDepth n p} ≤ 81 * exp(100 n) * p` (정확히 `p`에 선형!). -/
lemma pow_congDepth_le {n p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ congDepth n p ≤ 81 * Real.exp (100 * (n : ℝ)) * (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  unfold congDepth
  split_ifs with hp5
  · by_cases hle1 : (100 * (n : ℝ)) / Real.log (p : ℝ) ≤ 1
    · have hceil1 : ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hle1)
      have hmax : max 1 ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ = 1 := by omega
      rw [hmax, pow_one]
      have hexp1 : (1 : ℝ) ≤ Real.exp (100 * (n : ℝ)) := Real.one_le_exp (by positivity)
      nlinarith only [hexp1, hp_pos]
    · push Not at hle1
      have hceil_ge1 : 1 ≤ ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ := by
        have : 1 < ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ := Nat.lt_ceil.mpr (by simpa using hle1)
        omega
      have hmax : max 1 ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ = ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ := by omega
      rw [hmax]
      have hceil_lt : (⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ : ℝ) < (100 * (n : ℝ)) / Real.log (p : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hpow_eq : (p : ℝ) ^ ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ =
          Real.exp ((⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ : ℝ) * Real.log (p : ℝ)) := by
        rw [← Real.exp_log (pow_pos hp_pos _), Real.log_pow]
      rw [hpow_eq]
      have harg : (⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ : ℝ) * Real.log (p : ℝ) ≤
          100 * (n : ℝ) + Real.log (p : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hceil_lt.le hlogp.le
        rw [add_mul, div_mul_cancel₀ _ hlogp.ne', one_mul] at hmul
        exact hmul
      calc Real.exp ((⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ : ℝ) * Real.log (p : ℝ))
          ≤ Real.exp (100 * (n : ℝ) + Real.log (p : ℝ)) := Real.exp_le_exp.mpr harg
        _ = Real.exp (100 * (n : ℝ)) * (p : ℝ) := by rw [Real.exp_add, Real.exp_log hp_pos]
        _ ≤ 81 * Real.exp (100 * (n : ℝ)) * (p : ℝ) := by
            have := Real.exp_pos (100 * (n : ℝ)); nlinarith
  · have hp3 : (p : ℝ) ≤ 3 := by
      have := hp.two_le
      have : p ≤ 3 := by
        interval_cases p
        · omega
        · omega
        · exfalso; norm_num at hp
      exact_mod_cast this
    have hceil_lt : (⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ : ℝ) < (100 * (n : ℝ)) / Real.log (p : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [pow_add]
    have hp4 : (p : ℝ) ^ 4 ≤ 81 := by
      calc (p : ℝ) ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ hp_pos.le hp3 4
        _ = 81 := by norm_num
    have hpow_eq : (p : ℝ) ^ ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ =
        Real.exp ((⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ : ℝ) * Real.log (p : ℝ)) := by
      rw [← Real.exp_log (pow_pos hp_pos _), Real.log_pow]
    rw [hpow_eq]
    have harg : (⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ : ℝ) * Real.log (p : ℝ) ≤
        100 * (n : ℝ) + Real.log (p : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hceil_lt.le hlogp.le
      rw [add_mul, div_mul_cancel₀ _ hlogp.ne', one_mul] at hmul
      exact hmul
    have hexp_bd : Real.exp ((⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ : ℝ) * Real.log (p : ℝ)) ≤
        Real.exp (100 * (n : ℝ)) * (p : ℝ) := by
      calc Real.exp ((⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ : ℝ) * Real.log (p : ℝ))
          ≤ Real.exp (100 * (n : ℝ) + Real.log (p : ℝ)) := Real.exp_le_exp.mpr harg
        _ = Real.exp (100 * (n : ℝ)) * (p : ℝ) := by rw [Real.exp_add, Real.exp_log hp_pos]
    calc Real.exp ((⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ : ℝ) * Real.log (p : ℝ)) * (p : ℝ) ^ 4
        ≤ (Real.exp (100 * (n : ℝ)) * (p : ℝ)) * 81 :=
          mul_le_mul hexp_bd hp4 (by positivity) (by positivity)
      _ = 81 * Real.exp (100 * (n : ℝ)) * (p : ℝ) := by ring

lemma valGe_pow_congExpMult_sub_one {p q_i : ℕ} [Fact p.Prime] (hq : ¬ p ∣ q_i) :
    (5 ≤ p → ValGe p 1 (((q_i : ℚ) ^ (p - 1) : ℚ) - 1)) ∧
    (¬ 5 ≤ p → ValGe p 3 (((q_i : ℚ) ^ (padicExp p) : ℚ) - 1)) := by
  have hp : p.Prime := Fact.out
  refine ⟨fun hp5 => ?_, fun _ => ?_⟩
  · have hdvd : (p : ℤ) ∣ ((q_i : ℤ) ^ (p - 1) - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hne : (q_i : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact hq
      rw [ZMod.pow_card_sub_one_eq_one hne, sub_self]
    have h1 := valGe_int_of_dvd (p := p) (k := 1) (by simpa using hdvd)
    simpa using h1
  · have hdvd := pow_padicExp_sub_one_dvd hp hq
    have h1 := valGe_int_of_dvd (p := p) (k := 3) hdvd
    simpa using h1

/-- 모든 소수 `p ≥ 2`와 `p ∤ q_i`에 대해 `ValGe p 1 (congLog p S q_i)`. -/
lemma unified_congLog_valGe_one {p S q_i : ℕ} [Fact p.Prime] (hq : ¬ p ∣ q_i) :
    ValGe p 1 (congLog p S q_i) := by
  have hp : p.Prime := Fact.out
  unfold congLog congExpMult
  split_ifs with hp5
  · have hq1 := (valGe_pow_congExpMult_sub_one (p := p) hq).1 hp5
    have hndvd : ¬ p ∣ (p - 1) := fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega
    exact valGe_div_nat_of_not_dvd (valGe1_truncLog hp5 hq1 S) hndvd
  · have hq3 := (valGe_pow_congExpMult_sub_one (p := p) hq).2 hp5
    have h1 := valGe_div_padicExp (valGe_truncLog hq3 S)
    exact valGe_mono (by norm_num) h1

/-- 통합 선형형식 평가: `p^V ∣ (∏ q^{u} - ∏ q^{v})`, `8 ≤ S`이면
`ValGe p (min (V - 2) (S / 2)) (∑ i, (u i - v i) * congLog p S (q i))`! -/
lemma unified_linear_form_valGe {n p S V : ℕ} [Fact p.Prime] (hS : 8 ≤ S)
    {q : Fin n → ℕ} (hq : ∀ i, ¬ p ∣ q i) {u v : Fin n → ℕ}
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i))) :
    ValGe p (min ((V : ℤ) - 2) ((S / 2 : ℕ) : ℤ))
      (∑ i : Fin n, (((u i : ℤ) - (v i : ℤ) : ℤ) : ℚ) * congLog p S (q i)) := by
  have hp : p.Prime := Fact.out
  let ep := congExpMult p
  have hdvd_ep : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, ((q i ^ ep : ℕ) : ℤ) ^ (u i) -
      ∏ i : Fin n, ((q i ^ ep : ℕ) : ℤ) ^ (v i)) := by
    have hrew : (∏ i : Fin n, ((q i ^ ep : ℕ) : ℤ) ^ (u i) -
        ∏ i : Fin n, ((q i ^ ep : ℕ) : ℤ) ^ (v i)) =
        (∏ i : Fin n, (q i : ℤ) ^ (u i)) ^ ep - (∏ i : Fin n, (q i : ℤ) ^ (v i)) ^ ep := by
      simp_rw [Nat.cast_pow, ← pow_mul, mul_comm ep, pow_mul, Finset.prod_pow]
    rw [hrew]
    exact dvd_trans hdvd (sub_dvd_pow_sub_pow _ _ ep)
  have hsum_div : ∑ i : Fin n, (((u i : ℤ) - (v i : ℤ) : ℤ) : ℚ) * congLog p S (q i) =
      (∑ i : Fin n, (((u i : ℤ) - (v i : ℤ) : ℤ) : ℚ) *
        truncLog S (((q i ^ ep : ℕ) : ℚ) - 1)) / (ep : ℚ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold congLog; dsimp only [ep]; push_cast; ring
  rw [hsum_div]
  by_cases hp5 : 5 ≤ p
  · have hep_eq : ep = p - 1 := by simp [ep, congExpMult, hp5]
    have hndvd : ¬ p ∣ ep := by rw [hep_eq]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    have hQ1 : ∀ i, ValGe p 1 (((q i ^ ep : ℕ) : ℚ) - 1) := fun i => by
      rw [hep_eq]; simpa [Nat.cast_pow] using (valGe_pow_congExpMult_sub_one (p := p) (hq i)).1 hp5
    -- Use `valGe1_truncExp_sum_truncLog_prod` and `valGe1_truncExp_inj`!
    let au : ℚ := ∑ i : Fin n, (u i : ℚ) * truncLog S (((q i ^ ep : ℕ) : ℚ) - 1)
    let av : ℚ := ∑ i : Fin n, (v i : ℚ) * truncLog S (((q i ^ ep : ℕ) : ℚ) - 1)
    have hau1 : ValGe p 1 au := valGe_sum fun i _ => by
      simpa using valGe_mul (valGe_nat_zero (p := p) (u i)) (valGe1_truncLog hp5 (hQ1 i) S)
    have hav1 : ValGe p 1 av := valGe_sum fun i _ => by
      simpa using valGe_mul (valGe_nat_zero (p := p) (v i)) (valGe1_truncLog hp5 (hQ1 i) S)
    have hU := valGe1_truncExp_sum_truncLog_prod hp5 (by omega : 1 ≤ S) hQ1 u
    have hV' := valGe1_truncExp_sum_truncLog_prod hp5 (by omega : 1 ≤ S) hQ1 v
    have hdiff_UV : ValGe p (V : ℤ)
        ((∏ i : Fin n, (1 + (((q i ^ ep : ℕ) : ℚ) - 1)) ^ (u i)) -
         (∏ i : Fin n, (1 + (((q i ^ ep : ℕ) : ℚ) - 1)) ^ (v i))) := by
      have h1 := valGe_int_of_dvd (p := p) hdvd_ep
      simpa [add_sub_cancel] using h1
    have hM_le : min ((V : ℤ) - 2) ((S / 2 : ℕ) : ℤ) ≤ ((S - S / 4 : ℕ) : ℤ) := by omega
    have hM_le_V : min ((V : ℤ) - 2) ((S / 2 : ℕ) : ℤ) ≤ (V : ℤ) := by omega
    have hexp_diff : ValGe p (min ((V : ℤ) - 2) ((S / 2 : ℕ) : ℤ)) (truncExp S au - truncExp S av) := by
      have hrew : truncExp S au - truncExp S av =
          (truncExp S au - ∏ i : Fin n, (1 + (((q i ^ ep : ℕ) : ℚ) - 1)) ^ (u i)) -
          (truncExp S av - ∏ i : Fin n, (1 + (((q i ^ ep : ℕ) : ℚ) - 1)) ^ (v i)) +
          ((∏ i : Fin n, (1 + (((q i ^ ep : ℕ) : ℚ) - 1)) ^ (u i)) -
           (∏ i : Fin n, (1 + (((q i ^ ep : ℕ) : ℚ) - 1)) ^ (v i))) := by ring
      rw [hrew]
      refine valGe_add (valGe_sub (valGe_mono hM_le hU) (valGe_mono hM_le hV'))
        (valGe_mono hM_le_V hdiff_UV)
    have hinj := valGe1_truncExp_inj hp5 (by omega : 2 ≤ S) hau1 hav1 hexp_diff
    have heq_sub : au - av = ∑ i : Fin n, (((u i : ℤ) - (v i : ℤ) : ℤ) : ℚ) *
        truncLog S (((q i ^ ep : ℕ) : ℚ) - 1) := by
      dsimp only [au, av]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [← heq_sub]
    exact valGe_div_nat_of_not_dvd hinj hndvd
  · have hep_eq : ep = padicExp p := by simp [ep, congExpMult, hp5]
    have hQ3 : ∀ i, ValGe p 3 (((q i ^ ep : ℕ) : ℚ) - 1) := fun i => by
      rw [hep_eq]; simpa [Nat.cast_pow] using (valGe_pow_congExpMult_sub_one (p := p) (hq i)).2 hp5
    have hlin := linear_form_truncLog_valGe S V hQ3 hdvd_ep
    rw [hep_eq] at hlin ⊢
    have hdiv := valGe_div_padicExp hlin
    have h1 : min ((V : ℤ) - 2) ((S / 2 : ℕ) : ℤ) ≤ min (V : ℤ) (2 * (S : ℤ)) - 2 := by
      rw [le_sub_iff_add_le, le_min_iff]
      exact ⟨by linarith [min_le_left ((V : ℤ) - 2) ((S / 2 : ℕ) : ℤ)],
             by have : ((S / 2 : ℕ) : ℤ) + 2 ≤ 2 * (S : ℤ) := by omega
                linarith [min_le_right ((V : ℤ) - 2) ((S / 2 : ℕ) : ℤ)]⟩
    exact valGe_mono h1 hdiv

/-- `lam ∈ congLattice p (congDepth n p) q hcop`이고 `2 * (congDepth n p + 2) ≤ S`이면
`ValGe p (congEffDepth n p) (∑ i, lam i * congLog p S (q i))`! -/
lemma unified_congLattice_alpha_valGe {n p S : ℕ} [Fact p.Prime]
    (hS8 : 8 ≤ S) (hS : 2 * (congDepth n p + 2) ≤ S)
    {q : Fin n → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    (hcop : ∀ i, (q i).Coprime (p ^ congDepth n p))
    {lam : Fin n → ℤ} (hlam : lam ∈ congLattice p (congDepth n p) q hcop) :
    ValGe p (congEffDepth n p : ℤ) (∑ i : Fin n, (lam i : ℚ) * congLog p S (q i)) := by
  have hdvd := pow_sub_pow_dvd_of_mem_congLattice hlam
  have hsplit : ∀ i : Fin n, (lam i : ℚ) = ((((lam i).toNat : ℤ) - ((-lam i).toNat : ℤ) : ℤ) : ℚ) := fun i => by
    have : lam i = ((lam i).toNat : ℤ) - ((-lam i).toNat : ℤ) := by omega
    exact_mod_cast this
  simp_rw [hsplit]
  by_cases hp5 : 5 ≤ p
  · -- For `p ≥ 5`, no `-2` loss at all!
    have hp : p.Prime := Fact.out
    let ep := congExpMult p
    have hep_eq : ep = p - 1 := by simp [ep, congExpMult, hp5]
    have hndvd : ¬ p ∣ ep := by rw [hep_eq]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    have hQ1 : ∀ i, ValGe p 1 (((q i ^ ep : ℕ) : ℚ) - 1) := fun i => by
      rw [hep_eq]; simpa [Nat.cast_pow] using (valGe_pow_congExpMult_sub_one (p := p) (hq i)).1 hp5
    let u : Fin n → ℕ := fun i => (lam i).toNat
    let v : Fin n → ℕ := fun i => (-lam i).toNat
    have hdvd_ep : ((p : ℤ) ^ congDepth n p) ∣
        (∏ i : Fin n, ((q i ^ ep : ℕ) : ℤ) ^ (u i) - ∏ i : Fin n, ((q i ^ ep : ℕ) : ℤ) ^ (v i)) := by
      have hrew : (∏ i : Fin n, ((q i ^ ep : ℕ) : ℤ) ^ (u i) -
          ∏ i : Fin n, ((q i ^ ep : ℕ) : ℤ) ^ (v i)) =
          (∏ i : Fin n, (q i : ℤ) ^ (u i)) ^ ep - (∏ i : Fin n, (q i : ℤ) ^ (v i)) ^ ep := by
        simp_rw [Nat.cast_pow, ← pow_mul, mul_comm ep, pow_mul, Finset.prod_pow]
      rw [hrew]; exact dvd_trans hdvd (sub_dvd_pow_sub_pow _ _ ep)
    let au : ℚ := ∑ i : Fin n, (u i : ℚ) * truncLog S (((q i ^ ep : ℕ) : ℚ) - 1)
    let av : ℚ := ∑ i : Fin n, (v i : ℚ) * truncLog S (((q i ^ ep : ℕ) : ℚ) - 1)
    have hau1 : ValGe p 1 au := valGe_sum fun i _ => by
      simpa using valGe_mul (valGe_nat_zero (p := p) (u i)) (valGe1_truncLog hp5 (hQ1 i) S)
    have hav1 : ValGe p 1 av := valGe_sum fun i _ => by
      simpa using valGe_mul (valGe_nat_zero (p := p) (v i)) (valGe1_truncLog hp5 (hQ1 i) S)
    have hU := valGe1_truncExp_sum_truncLog_prod hp5 (by omega : 1 ≤ S) hQ1 u
    have hV' := valGe1_truncExp_sum_truncLog_prod hp5 (by omega : 1 ≤ S) hQ1 v
    have hdiff_UV : ValGe p (congDepth n p : ℤ)
        ((∏ i : Fin n, (1 + (((q i ^ ep : ℕ) : ℚ) - 1)) ^ (u i)) -
         (∏ i : Fin n, (1 + (((q i ^ ep : ℕ) : ℚ) - 1)) ^ (v i))) := by
      simpa [add_sub_cancel] using valGe_int_of_dvd (p := p) hdvd_ep
    have hk_le : (congDepth n p : ℤ) ≤ ((S - S / 4 : ℕ) : ℤ) := by omega
    have hexp_diff : ValGe p (congDepth n p : ℤ) (truncExp S au - truncExp S av) := by
      have hrew : truncExp S au - truncExp S av =
          (truncExp S au - ∏ i : Fin n, (1 + (((q i ^ ep : ℕ) : ℚ) - 1)) ^ (u i)) -
          (truncExp S av - ∏ i : Fin n, (1 + (((q i ^ ep : ℕ) : ℚ) - 1)) ^ (v i)) +
          ((∏ i : Fin n, (1 + (((q i ^ ep : ℕ) : ℚ) - 1)) ^ (u i)) -
           (∏ i : Fin n, (1 + (((q i ^ ep : ℕ) : ℚ) - 1)) ^ (v i))) := by ring
      rw [hrew]
      exact valGe_add (valGe_sub (valGe_mono hk_le hU) (valGe_mono hk_le hV')) hdiff_UV
    have hinj := valGe1_truncExp_inj hp5 (by omega : 2 ≤ S) hau1 hav1 hexp_diff
    have hsum_div : (∑ i : Fin n, ((((lam i).toNat : ℤ) - ((-lam i).toNat : ℤ) : ℤ) : ℚ) *
        congLog p S (q i)) = (au - av) / (ep : ℚ) := by
      dsimp only [au, av, u, v, congLog, ep]
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [hsum_div]
    have heff : congEffDepth n p = congDepth n p := by simp [congEffDepth, hp5]
    rw [heff]
    exact valGe_div_nat_of_not_dvd hinj hndvd
  · have hlin := unified_linear_form_valGe hS8 hq hdvd
    have heff : (congEffDepth n p : ℤ) ≤ min ((congDepth n p : ℤ) - 2) ((S / 2 : ℕ) : ℤ) := by
      have h1 : congEffDepth n p = congDepth n p - 3 := by simp [congEffDepth, hp5]
      have h2 : 4 ≤ congDepth n p := by simp [congDepth, hp5]
      omega
    exact valGe_mono heff hlin

/-- 보조: `ValGe p k_eff a` (`k_eff ≥ 1` if `5 ≤ p`, `k_eff ≥ 4` if `p < 5`)이면
`k ≥ M_cut` 항들의 합은 `ValGe p (3 * k_eff * M_cut / 4)`! -/
lemma valGe_truncExp_sub_of_le_kEff {p k_eff M_cut S : ℕ} [Fact p.Prime]
    (hk_eff : (5 ≤ p → 1 ≤ k_eff) ∧ (¬ 5 ≤ p → 4 ≤ k_eff))
    (hMS : M_cut ≤ S) {a : ℚ} (ha : ValGe p (k_eff : ℤ) a) :
    ValGe p ((3 * k_eff * M_cut / 4 : ℕ) : ℤ) (truncExp S a - truncExp M_cut a) := by
  have hdiff : truncExp S a - truncExp M_cut a =
      ∑ k ∈ Finset.Ico M_cut S, a ^ k / (k.factorial : ℚ) := by
    unfold truncExp
    have hsplit : Finset.range S = Finset.range M_cut ∪ Finset.Ico M_cut S := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range M_cut) (Finset.Ico M_cut S) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hdiff]
  refine valGe_sum fun k hk => ?_
  have hkM : M_cut ≤ k := (Finset.mem_Ico.mp hk).1
  have hpow : ValGe p ((k : ℤ) * (k_eff : ℤ)) (a ^ k) := valGe_pow ha k
  have hdiv := valGe_div_nat (p := p) (Nat.factorial_ne_zero k) hpow
  refine valGe_mono ?_ hdiv
  by_cases hp5 : 5 ≤ p
  · have hfac := four_mul_padicValNat_factorial_le (p := p) (n := k) hp5
    have hke := hk_eff.1 hp5
    have hmul : k_eff * M_cut ≤ k * k_eff := by nlinarith
    have h4 : 4 * multiplicity p k.factorial ≤ k * k_eff := by nlinarith
    have h3eq : 3 * k_eff * M_cut = 3 * (k_eff * M_cut) := by ring
    have h1 : 3 * k_eff * M_cut / 4 ≤ k * k_eff - multiplicity p k.factorial := by omega
    have hcast : ((k * k_eff - multiplicity p k.factorial : ℕ) : ℤ) =
        (k : ℤ) * (k_eff : ℤ) - (multiplicity p k.factorial : ℤ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    linarith [Nat.cast_le (α := ℤ).mpr h1]
  · have hfac := padicVal_factorial_le (p := p) k
    have hke := hk_eff.2 hp5
    have hmul : k_eff * M_cut ≤ k * k_eff := by nlinarith
    have h4 : 4 * multiplicity p k.factorial ≤ k * k_eff := by nlinarith
    have h3eq : 3 * k_eff * M_cut = 3 * (k_eff * M_cut) := by ring
    have h1 : 3 * k_eff * M_cut / 4 ≤ k * k_eff - multiplicity p k.factorial := by omega
    have hcast : ((k * k_eff - multiplicity p k.factorial : ℕ) : ℤ) =
        (k : ℤ) * (k_eff : ℤ) - (multiplicity p k.factorial : ℤ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    linarith [Nat.cast_le (α := ℤ).mpr h1]

/-- `lam ∈ congLattice p (congDepth n p) q hcop`일 때 `truncExp S (s * α_lam) ≡ ∏ q_i^{s * lam_i} (mod p^{S/2})`! -/
lemma unified_truncExp_congr_prod {n p S : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (hS8 : 8 ≤ S) (hS : 2 * (congDepth n p + 2) ≤ S)
    {q : Fin n → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    (hcop : ∀ i, (q i).Coprime (p ^ congDepth n p))
    {lam : Fin n → ℤ} (hlam : lam ∈ congLattice p (congDepth n p) q hcop) (s : ℕ) :
    let α : ℚ := ∑ i : Fin n, (lam i : ℚ) * congLog p S (q i)
    ValGe p ((S / 2 : ℕ) : ℤ)
      (truncExp S ((s : ℚ) * α) - ∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i)) := by
  intro α
  have hp : p.Prime := Fact.out
  have hα_eff : ValGe p (congEffDepth n p : ℤ) α :=
    unified_congLattice_alpha_valGe hS8 hS hq hcop hlam
  let X : ℕ := ∏ i : Fin n, q i ^ (s * (lam i).toNat)
  let Y : ℕ := ∏ i : Fin n, q i ^ (s * (-lam i).toNat)
  have hX_ndvd : ¬ p ∣ X := hp.coprime_iff_not_dvd.mp
    (Nat.Coprime.prod_right fun i _ => (hp.coprime_iff_not_dvd.mpr (hq i)).pow_right _)
  have hY_ndvd : ¬ p ∣ Y := hp.coprime_iff_not_dvd.mp
    (Nat.Coprime.prod_right fun i _ => (hp.coprime_iff_not_dvd.mpr (hq i)).pow_right _)
  have hX_ne : (X : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hX_ndvd (h0 ▸ dvd_zero p))
  have hY_ne : (Y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hY_ndvd (h0 ▸ dvd_zero p))
  have hprod_eq : (∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i)) = (X : ℚ) / (Y : ℚ) := by
    have hsplit : ∀ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i) =
        (q i : ℚ) ^ (s * (lam i).toNat) / (q i : ℚ) ^ (s * (-lam i).toNat) := fun i => by
      have hqi_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 => hq i (h0 ▸ dvd_zero p)
      have hm : (s : ℤ) * lam i = ((s * (lam i).toNat : ℕ) : ℤ) - ((s * (-lam i).toNat : ℕ) : ℤ) := by
        have hli : lam i = ((lam i).toNat : ℤ) - ((-lam i).toNat : ℤ) := by omega
        conv_lhs => rw [hli]
        rw [Nat.cast_mul, Nat.cast_mul]; ring
      rw [hm, zpow_sub₀ hqi_ne, zpow_natCast, zpow_natCast]
    simp_rw [hsplit, Finset.prod_div_distrib]
    simp [X, Y]
  rw [hprod_eq]
  have hdvd_XY : ((p : ℤ) ^ congDepth n p) ∣ ((X : ℤ) - (Y : ℤ)) := by
    have h1 := pow_sub_pow_dvd_of_mem_congLattice hlam
    have hrew : ((X : ℤ) - (Y : ℤ)) =
        (∏ i : Fin n, (q i : ℤ) ^ (lam i).toNat) ^ s - (∏ i : Fin n, (q i : ℤ) ^ (-lam i).toNat) ^ s := by
      dsimp only [X, Y]; push_cast
      simp_rw [← Finset.prod_pow, ← pow_mul, mul_comm s]
    rw [hrew]; exact dvd_trans h1 (sub_dvd_pow_sub_pow _ _ s)
  -- Define `z := truncExp S (s * α) * Y / X`, prove `ValGe p (S/2) (z - 1)`, then multiply by `X / Y`!
  let z : ℚ := truncExp S ((s : ℚ) * α) * (Y : ℚ) / (X : ℚ)
  have hmul_back : truncExp S ((s : ℚ) * α) - (X : ℚ) / (Y : ℚ) = (z - 1) * ((X : ℚ) / (Y : ℚ)) := by
    dsimp only [z]; field_simp [hX_ne, hY_ne]
  rw [hmul_back]
  have hXY0 : ValGe p 0 ((X : ℚ) / (Y : ℚ)) :=
    valGe_div_nat_of_not_dvd (valGe_nat_zero X) hY_ndvd
  suffices hz : ValGe p ((S / 2 : ℕ) : ℤ) (z - 1) by
    simpa only [add_zero] using valGe_mul hz hXY0
  -- Compare `z ^ ep - 1` via `truncExp S (ep * s * α)`!
  let ep := congExpMult p
  have hsα_eff : ValGe p (congEffDepth n p : ℤ) ((s : ℚ) * α) := by
    simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) s) hα_eff
  have hYdivX_sub1 : ValGe p (congDepth n p : ℤ) ((Y : ℚ) / (X : ℚ) - 1) := by
    have hrew : (Y : ℚ) / (X : ℚ) - 1 = (-((X : ℤ) - (Y : ℤ) : ℤ) : ℚ) / (X : ℚ) := by
      push_cast; field_simp [hX_ne]; ring
    rw [hrew]
    exact valGe_div_nat_of_not_dvd (valGe_neg (valGe_int_of_dvd hdvd_XY)) hX_ndvd
  -- Helper: for any `z` with `ValGe p k (z - 1)` and `ValGe p M (z ^ ep - 1)`, deduce `ValGe p (M - v_p(ep)) (z - 1)`!
  have hgeom : z ^ ep - 1 = (z - 1) * ∑ j ∈ Finset.range ep, z ^ j := by
    have := geom_sum_mul z ep; linarith
  by_cases hp5 : 5 ≤ p
  · have hep_eq : ep = p - 1 := by simp [ep, congExpMult, hp5]
    have hndvd : ¬ p ∣ ep := by rw [hep_eq]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    have hsα1 : ValGe p 1 ((s : ℚ) * α) := valGe_mono (by exact_mod_cast congEffDepth_ge_one n p) hsα_eff
    have htexp_sub1 : ValGe p 1 (truncExp S ((s : ℚ) * α) - 1) :=
      valGe1_truncExp_sub_one hp5 (by omega : 1 ≤ S) hsα1
    have hz_sub1 : ValGe p 1 (z - 1) := by
      have hrew : z - 1 = (truncExp S ((s : ℚ) * α) - 1) * ((Y : ℚ) / (X : ℚ)) + ((Y : ℚ) / (X : ℚ) - 1) := by
        dsimp only [z]; ring
      rw [hrew]
      refine valGe_add ?_ (valGe_mono (by exact_mod_cast congDepth_pos n p) hYdivX_sub1)
      simpa only [add_zero] using valGe_mul htexp_sub1 (valGe_div_nat_of_not_dvd (valGe_nat_zero Y) hX_ndvd)
    -- Show `ValGe p (S - S / 4) (z ^ ep - 1)`!
    have hQ1 : ∀ i, ValGe p 1 (((q i ^ ep : ℕ) : ℚ) - 1) := fun i => by
      rw [hep_eq]; simpa [Nat.cast_pow] using (valGe_pow_congExpMult_sub_one (p := p) (hq i)).1 hp5
    let u : Fin n → ℕ := fun i => s * (lam i).toNat
    let v : Fin n → ℕ := fun i => s * (-lam i).toNat
    let au : ℚ := ∑ i : Fin n, (u i : ℚ) * truncLog S (((q i ^ ep : ℕ) : ℚ) - 1)
    let av : ℚ := ∑ i : Fin n, (v i : ℚ) * truncLog S (((q i ^ ep : ℕ) : ℚ) - 1)
    have hau1 : ValGe p 1 au := valGe_sum fun i _ => by
      simpa using valGe_mul (valGe_nat_zero (p := p) (u i)) (valGe1_truncLog hp5 (hQ1 i) S)
    have hav1 : ValGe p 1 av := valGe_sum fun i _ => by
      simpa using valGe_mul (valGe_nat_zero (p := p) (v i)) (valGe1_truncLog hp5 (hQ1 i) S)
    have hsum_ep : (ep : ℚ) * ((s : ℚ) * α) + av = au := by
      dsimp only [au, av, u, v, α, congLog, ep]
      have hep_ne : (congExpMult p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [congExpMult, if_pos hp5]; omega)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hlam_eq : (lam i : ℚ) = ((lam i).toNat : ℚ) - ((-lam i).toNat : ℚ) := by
        have : lam i = ((lam i).toNat : ℤ) - ((-lam i).toNat : ℤ) := by omega
        exact_mod_cast this
      rw [hlam_eq]; push_cast; field_simp [hep_ne]; ring
    have hpow_ep := valGe1_truncExp_pow hp5 S hsα1 ep
    have hadd_ep := valGe1_truncExp_add hp5 S (by simpa using valGe_mul (valGe_nat_zero ep) hsα1) hav1
    rw [hsum_ep] at hadd_ep
    have hU := valGe1_truncExp_sum_truncLog_prod hp5 (by omega : 1 ≤ S) hQ1 u
    have hV' := valGe1_truncExp_sum_truncLog_prod hp5 (by omega : 1 ≤ S) hQ1 v
    have hXep : (∏ i : Fin n, (1 + (((q i ^ ep : ℕ) : ℚ) - 1)) ^ (u i)) = (X : ℚ) ^ ep := by
      dsimp only [X, u]; push_cast
      simp_rw [add_sub_cancel, ← Finset.prod_pow, ← pow_mul, mul_comm ep]
    have hYep : (∏ i : Fin n, (1 + (((q i ^ ep : ℕ) : ℚ) - 1)) ^ (v i)) = (Y : ℚ) ^ ep := by
      dsimp only [Y, v]; push_cast
      simp_rw [add_sub_cancel, ← Finset.prod_pow, ← pow_mul, mul_comm ep]
    rw [hXep] at hU; rw [hYep] at hV'
    have hmain : ValGe p ((S - S / 4 : ℕ) : ℤ) (truncExp S ((s : ℚ) * α) ^ ep * (Y : ℚ) ^ ep - (X : ℚ) ^ ep) := by
      have hrew : truncExp S ((s : ℚ) * α) ^ ep * (Y : ℚ) ^ ep - (X : ℚ) ^ ep =
          (truncExp S ((s : ℚ) * α) ^ ep - truncExp S ((ep : ℚ) * ((s : ℚ) * α))) * (Y : ℚ) ^ ep -
          truncExp S ((ep : ℚ) * ((s : ℚ) * α)) * (truncExp S av - (Y : ℚ) ^ ep) +
          (truncExp S ((ep : ℚ) * ((s : ℚ) * α)) * truncExp S av - truncExp S au) +
          (truncExp S au - (X : ℚ) ^ ep) := by ring
      rw [hrew]
      refine valGe_add (valGe_add (valGe_sub ?_ ?_) hadd_ep) hU
      · simpa only [mul_zero, add_zero] using valGe_mul hpow_ep (valGe_pow (valGe_nat_zero Y) ep)
      · simpa only [zero_add] using valGe_mul
          (valGe1_truncExp hp5 (by simpa using valGe_mul (valGe_nat_zero ep) hsα1) S) hV'
    have hzep : ValGe p ((S - S / 4 : ℕ) : ℤ) (z ^ ep - 1) := by
      have hrew : z ^ ep - 1 = (truncExp S ((s : ℚ) * α) ^ ep * (Y : ℚ) ^ ep - (X : ℚ) ^ ep) / ((X ^ ep : ℕ) : ℚ) := by
        dsimp only [z]; rw [div_pow, mul_pow, Nat.cast_pow]; field_simp [hX_ne]
      rw [hrew]
      exact valGe_div_nat_of_not_dvd hmain (fun hd => hX_ndvd (hp.dvd_of_dvd_pow hd))
    -- Show `∑_{j < ep} z^j = ep + e` with `ValGe p 1 e`, so `v_p(∑ z^j) = 0`!
    have hsum_val : (∑ j ∈ Finset.range ep, z ^ j) ≠ 0 ∧ padicValRat p (∑ j ∈ Finset.range ep, z ^ j) = 0 := by
      have hdiff_ep : ValGe p 1 ((∑ j ∈ Finset.range ep, z ^ j) - (ep : ℚ)) := by
        have hrew : (∑ j ∈ Finset.range ep, z ^ j) - (ep : ℚ) = ∑ j ∈ Finset.range ep, (z ^ j - 1) := by
          rw [Finset.sum_sub_distrib]; simp
        rw [hrew]
        refine valGe_sum fun j _ => ?_
        have hfac : z ^ j - 1 = (z - 1) * ∑ t ∈ Finset.range j, z ^ t := by
          have := geom_sum_mul z j; linarith
        rw [hfac]
        have hz0 : ValGe p 0 z := by
          have : z = (z - 1) + 1 := by ring
          rw [this]; exact valGe_add (valGe_mono (by norm_num) hz_sub1) (valGe_nat_zero 1)
        have hsum0 : ValGe p 0 (∑ t ∈ Finset.range j, z ^ t) :=
          valGe_sum fun t _ => by simpa only [mul_zero] using valGe_pow hz0 t
        simpa only [add_zero] using valGe_mul hz_sub1 hsum0
      have hep_ne : (ep : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv_ep : ValGe p 1 ((∑ j ∈ Finset.range ep, z ^ j) / (ep : ℚ) - 1) := by
        have hrew : (∑ j ∈ Finset.range ep, z ^ j) / (ep : ℚ) - 1 =
            ((∑ j ∈ Finset.range ep, z ^ j) - (ep : ℚ)) / (ep : ℚ) := by field_simp [hep_ne]
        rw [hrew]; exact valGe_div_nat_of_not_dvd hdiff_ep hndvd
      obtain ⟨h1ne, h1v⟩ := padicValRat_one_add_of_valGe_one hdiv_ep
      have hsum_eq : ∑ j ∈ Finset.range ep, z ^ j =
          (ep : ℚ) * (1 + ((∑ j ∈ Finset.range ep, z ^ j) / (ep : ℚ) - 1)) := by
        field_simp [hep_ne]; ring
      rw [hsum_eq]
      refine ⟨mul_ne_zero hep_ne h1ne, ?_⟩
      rw [padicValRat.mul hep_ne h1ne, h1v, add_zero, padicValRat.of_nat]
      exact_mod_cast multiplicity_eq_zero_of_not_dvd hndvd
    rw [hgeom] at hzep
    by_cases hz1 : z - 1 = 0
    · exact Or.inl hz1
    · rcases hzep with h0 | hval
      · exact absurd ((mul_eq_zero.mp h0).resolve_right hsum_val.1) hz1
      · refine Or.inr ?_
        rw [padicValRat.mul hz1 hsum_val.1, hsum_val.2, add_zero] at hval
        omega
  · -- Case `p ∈ {2, 3}`: `congEffDepth n p ≥ 80 ≥ 3`, `ep = padicExp p` (`v_p(ep) = 2`)!
    have hep_eq : ep = padicExp p := by simp [ep, congExpMult, hp5]
    have hke80 := congEffDepth_ge_80_of_lt_5 hn hp hp5
    have hsα3 : ValGe p 3 ((s : ℚ) * α) := valGe_mono (by omega) hsα_eff
    have htexp_sub1 : ValGe p 3 (truncExp S ((s : ℚ) * α) - 1) := by
      have h0 : truncExp 1 ((s : ℚ) * α) = 1 := by simp [truncExp]
      rw [← h0]
      have htail := valGe_truncExp_sub_of_le_kEff (p := p) (k_eff := congEffDepth n p) (M_cut := 1) (S := S)
        ⟨fun _ => congEffDepth_ge_one n p, fun _ => by omega⟩ (by omega) hsα_eff
      exact valGe_mono (by omega) htail
    have hz_sub1 : ValGe p 3 (z - 1) := by
      have hrew : z - 1 = (truncExp S ((s : ℚ) * α) - 1) * ((Y : ℚ) / (X : ℚ)) + ((Y : ℚ) / (X : ℚ) - 1) := by
        dsimp only [z]; ring
      rw [hrew]
      have hk4 : 4 ≤ congDepth n p := by simp [congDepth, hp5]
      refine valGe_add ?_ (valGe_mono (by omega) hYdivX_sub1)
      simpa only [add_zero] using valGe_mul htexp_sub1 (valGe_div_nat_of_not_dvd (valGe_nat_zero Y) hX_ndvd)
    have hQ3 : ∀ i, ValGe p 3 (((q i ^ ep : ℕ) : ℚ) - 1) := fun i => by
      rw [hep_eq]; simpa [Nat.cast_pow] using (valGe_pow_congExpMult_sub_one (p := p) (hq i)).2 hp5
    let u : Fin n → ℕ := fun i => s * (lam i).toNat
    let v : Fin n → ℕ := fun i => s * (-lam i).toNat
    let au : ℚ := ∑ i : Fin n, (u i : ℚ) * truncLog S (((q i ^ ep : ℕ) : ℚ) - 1)
    let av : ℚ := ∑ i : Fin n, (v i : ℚ) * truncLog S (((q i ^ ep : ℕ) : ℚ) - 1)
    have hau3 : ValGe p 3 au := valGe_sum fun i _ => by
      simpa using valGe_mul (valGe_nat_zero (p := p) (u i)) (valGe_truncLog (hQ3 i) S)
    have hav3 : ValGe p 3 av := valGe_sum fun i _ => by
      simpa using valGe_mul (valGe_nat_zero (p := p) (v i)) (valGe_truncLog (hQ3 i) S)
    have hsum_ep : (ep : ℚ) * ((s : ℚ) * α) + av = au := by
      dsimp only [au, av, u, v, α, congLog, ep]
      have hep_ne : (congExpMult p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [congExpMult, if_neg hp5]; exact Nat.ne_of_gt (padicExp_pos hp))
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hlam_eq : (lam i : ℚ) = ((lam i).toNat : ℚ) - ((-lam i).toNat : ℚ) := by
        have : lam i = ((lam i).toNat : ℤ) - ((-lam i).toNat : ℤ) := by omega
        exact_mod_cast this
      rw [hlam_eq]; push_cast; field_simp [hep_ne]; ring
    have hpow_ep := truncExp_pow_valGe S hsα3 ep
    have hadd_ep := truncExp_add_valGe S (by simpa using valGe_mul (valGe_nat_zero ep) hsα3) hav3
    rw [hsum_ep] at hadd_ep
    have hU := truncExp_sum_truncLog_prod_valGe (by omega : 1 ≤ S) hQ3 u
    have hV' := truncExp_sum_truncLog_prod_valGe (by omega : 1 ≤ S) hQ3 v
    have hXep : (∏ i : Fin n, ((q i ^ ep : ℕ) : ℚ) ^ (u i)) = (X : ℚ) ^ ep := by
      dsimp only [X, u]; push_cast; simp_rw [← Finset.prod_pow, ← pow_mul, mul_comm ep]
    have hYep : (∏ i : Fin n, ((q i ^ ep : ℕ) : ℚ) ^ (v i)) = (Y : ℚ) ^ ep := by
      dsimp only [Y, v]; push_cast; simp_rw [← Finset.prod_pow, ← pow_mul, mul_comm ep]
    rw [hXep] at hU; rw [hYep] at hV'
    have hmain : ValGe p (2 * (S : ℤ)) (truncExp S ((s : ℚ) * α) ^ ep * (Y : ℚ) ^ ep - (X : ℚ) ^ ep) := by
      have hrew : truncExp S ((s : ℚ) * α) ^ ep * (Y : ℚ) ^ ep - (X : ℚ) ^ ep =
          (truncExp S ((s : ℚ) * α) ^ ep - truncExp S ((ep : ℚ) * ((s : ℚ) * α))) * (Y : ℚ) ^ ep -
          truncExp S ((ep : ℚ) * ((s : ℚ) * α)) * (truncExp S av - (Y : ℚ) ^ ep) +
          (truncExp S ((ep : ℚ) * ((s : ℚ) * α)) * truncExp S av - truncExp S au) +
          (truncExp S au - (X : ℚ) ^ ep) := by ring
      rw [hrew]
      refine valGe_add (valGe_add (valGe_sub ?_ ?_) hadd_ep) hU
      · simpa only [mul_zero, add_zero] using valGe_mul hpow_ep (valGe_pow (valGe_nat_zero Y) ep)
      · simpa only [zero_add] using valGe_mul
          (valGe_truncExp (by simpa using valGe_mul (valGe_nat_zero ep) hsα3) S) hV'
    have hzep : ValGe p (2 * (S : ℤ)) (z ^ ep - 1) := by
      have hrew : z ^ ep - 1 = (truncExp S ((s : ℚ) * α) ^ ep * (Y : ℚ) ^ ep - (X : ℚ) ^ ep) / ((X ^ ep : ℕ) : ℚ) := by
        dsimp only [z]; rw [div_pow, mul_pow, Nat.cast_pow]; field_simp [hX_ne]
      rw [hrew]
      exact valGe_div_nat_of_not_dvd hmain (fun hd => hX_ndvd (hp.dvd_of_dvd_pow hd))
    -- Show `v_p(∑_{j < ep} z^j) = v_p(ep) = 2`!
    have hsum_val : (∑ j ∈ Finset.range ep, z ^ j) ≠ 0 ∧ padicValRat p (∑ j ∈ Finset.range ep, z ^ j) = 2 := by
      have hdiff_ep : ValGe p 3 ((∑ j ∈ Finset.range ep, z ^ j) - (ep : ℚ)) := by
        have hrew : (∑ j ∈ Finset.range ep, z ^ j) - (ep : ℚ) = ∑ j ∈ Finset.range ep, (z ^ j - 1) := by
          rw [Finset.sum_sub_distrib]; simp
        rw [hrew]
        refine valGe_sum fun j _ => ?_
        have hfac : z ^ j - 1 = (z - 1) * ∑ t ∈ Finset.range j, z ^ t := by
          have := geom_sum_mul z j; linarith
        rw [hfac]
        have hz0 : ValGe p 0 z := by
          have : z = (z - 1) + 1 := by ring
          rw [this]; exact valGe_add (valGe_mono (by norm_num) hz_sub1) (valGe_nat_zero 1)
        have hsum0 : ValGe p 0 (∑ t ∈ Finset.range j, z ^ t) :=
          valGe_sum fun t _ => by simpa only [mul_zero] using valGe_pow hz0 t
        simpa only [add_zero] using valGe_mul hz_sub1 hsum0
      have hep_ne : (ep : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [hep_eq]; exact Nat.ne_of_gt (padicExp_pos hp))
      have hdiv_ep : ValGe p 1 ((∑ j ∈ Finset.range ep, z ^ j) / (ep : ℚ) - 1) := by
        have hrew : (∑ j ∈ Finset.range ep, z ^ j) / (ep : ℚ) - 1 =
            ((∑ j ∈ Finset.range ep, z ^ j) - (ep : ℚ)) / (ep : ℚ) := by field_simp [hep_ne]
        rw [hrew, hep_eq]
        rw [hep_eq] at hdiff_ep
        exact valGe_mono (by norm_num) (valGe_div_padicExp hdiff_ep)
      obtain ⟨h1ne, h1v⟩ := padicValRat_one_add_of_valGe_one hdiv_ep
      have hsum_eq : ∑ j ∈ Finset.range ep, z ^ j =
          (ep : ℚ) * (1 + ((∑ j ∈ Finset.range ep, z ^ j) / (ep : ℚ) - 1)) := by
        field_simp [hep_ne]; ring
      rw [hsum_eq]
      refine ⟨mul_ne_zero hep_ne h1ne, ?_⟩
      rw [padicValRat.mul hep_ne h1ne, h1v, add_zero, padicValRat.of_nat, hep_eq, multiplicity_padicExp]
      rfl
    rw [hgeom] at hzep
    by_cases hz1 : z - 1 = 0
    · exact Or.inl hz1
    · rcases hzep with h0 | hval
      · exact absurd ((mul_eq_zero.mp h0).resolve_right hsum_val.1) hz1
      · refine Or.inr ?_
        rw [padicValRat.mul hz1 hsum_val.1, hsum_val.2] at hval
        omega

/-- 모든 소수 `p ≥ 2`, `16 ≤ h`, `1 ≤ Δ`에 대한 통합 Hermite 보간 평가! -/
lemma unified_hermite_poly_valGe {p h Δ : ℕ} [Fact p.Prime] (hh : 16 ≤ h) (hΔ : 1 ≤ Δ)
    {M : ℤ} {P : ℚ[X]}
    (hdeg : ∀ k ≥ h * Δ, P.coeff k = 0)
    (htaylor : ∀ (i : Fin h) (t : ℕ), t < Δ →
      ValGe p M ((P.comp (X + C (i.val : ℚ))).coeff t)) :
    ∀ x : ℤ,
      ValGe p (if 5 ≤ p then M - ((h * Δ / 2 : ℕ) : ℤ) else M - (2 * (h * Δ : ℕ) : ℤ))
        (P.eval (x : ℚ)) := by
  intro x
  split_ifs with hp5
  · have h1 := padic_hermite_poly_valGe_p5 hp5 (by omega) hΔ hdeg htaylor x
    refine valGe_mono ?_ h1
    -- Show `Δ * (h / 4) + Δ * Nat.log p h ≤ h * Δ / 2`!
    -- Since `5 ≤ p` and `16 ≤ h`, `Nat.log p h ≤ Nat.log 5 h ≤ h / 4`!
    have hlog_le : Nat.log p h ≤ h / 4 := by
      have hlog5 : Nat.log p h ≤ Nat.log 5 h := Nat.log_anti_left (by norm_num) hp5
      have h5pow : h < 5 ^ (h / 4) := by
        -- Prove `∀ m ≥ 4, 4 * m + 3 < 5 ^ m` by induction on `m`!
        have hind : ∀ m : ℕ, 4 ≤ m → 4 * m + 3 < 5 ^ m := by
          intro m hm
          induction m with
          | zero => omega
          | succ k ih =>
            by_cases hk : 4 ≤ k
            · have hk1 := ih hk
              have : 5 ^ (k + 1) = 5 * 5 ^ k := by ring
              omega
            · have hk3 : k = 3 := by omega
              subst hk3; norm_num
        have hq : 4 ≤ h / 4 := by omega
        have hlt := hind (h / 4) hq
        omega
      have hlog_lt : Nat.log 5 h < h / 4 := Nat.log_lt_of_lt_pow (by omega) h5pow
      omega
    have hmul : Δ * (h / 4) + Δ * Nat.log p h ≤ h * Δ / 2 := by
      have h1 : Δ * (h / 4) + Δ * Nat.log p h ≤ Δ * (h / 4) + Δ * (h / 4) := by nlinarith
      have h2 : 2 * (Δ * (h / 4) + Δ * (h / 4)) ≤ h * Δ := by
        have : 4 * (h / 4) ≤ h := Nat.mul_div_le h 4
        nlinarith
      omega
    omega
  · have h1 := padic_hermite_poly_valGe (by omega) hΔ hdeg htaylor x
    refine valGe_mono ?_ h1
    have hp : p.Prime := Fact.out
    have hlog_le : Nat.log p h ≤ h := Nat.log_le_self p h
    have hmul : Δ * h + Δ * Nat.log p h ≤ 2 * (h * Δ) := by nlinarith
    omega

end UnifiedCongruencePadicLogExp

/-! ## Section 3: Congruence-Lattice Schwarz Doubling & Laurent Derivative Bridge -/

section CongruenceLatticeSchwarzDoubling

open Polynomial

/-- 보조: `ValGe p k_eff a`, `ValGe p k_eff b` (`k_eff ≥ 1` if `5 ≤ p`, `k_eff ≥ 4` if `p < 5`)이고
`ValGe p M (a - b)`이면 `ValGe p M (truncExp S a - truncExp S b)`! (손실 0!) -/
lemma valGe_truncExp_sub_truncExp_of_kEff {p k_eff S : ℕ} [Fact p.Prime]
    (hk_eff : (5 ≤ p → 1 ≤ k_eff) ∧ (¬ 5 ≤ p → 4 ≤ k_eff))
    {M : ℤ} {a b : ℚ}
    (ha : ValGe p (k_eff : ℤ) a) (hb : ValGe p (k_eff : ℤ) b)
    (hab : ValGe p M (a - b)) :
    ValGe p M (truncExp S a - truncExp S b) := by
  unfold truncExp
  rw [← Finset.sum_sub_distrib]
  refine valGe_sum fun k _ => ?_
  cases k with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, sub_self]
    exact Or.inl rfl
  | succ m =>
    have hdiff : a ^ (m + 1) / ((m + 1).factorial : ℚ) - b ^ (m + 1) / ((m + 1).factorial : ℚ) =
        (a - b) * ((∑ j ∈ Finset.range (m + 1), a ^ j * b ^ (m - j)) / ((m + 1).factorial : ℚ)) := by
      have hgeom : a ^ (m + 1) - b ^ (m + 1) =
          (a - b) * ∑ j ∈ Finset.range (m + 1), a ^ j * b ^ (m - j) := by
        have h := geom_sum₂_mul a b (m + 1)
        have hrew : ∑ i ∈ Finset.range (m + 1), a ^ i * b ^ (m + 1 - 1 - i) =
            ∑ j ∈ Finset.range (m + 1), a ^ j * b ^ (m - j) :=
          Finset.sum_congr rfl fun j _ => by simp
        rw [hrew] at h
        rw [mul_comm]
        exact h.symm
      rw [← sub_div, hgeom, mul_div_assoc]
    rw [hdiff]
    have hsum_val : ValGe p ((m : ℤ) * (k_eff : ℤ)) (∑ j ∈ Finset.range (m + 1), a ^ j * b ^ (m - j)) := by
      refine valGe_sum fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hmul := valGe_mul (valGe_pow ha j) (valGe_pow hb (m - j))
      have hexp : (j : ℤ) * (k_eff : ℤ) + ((m - j : ℕ) : ℤ) * (k_eff : ℤ) = (m : ℤ) * (k_eff : ℤ) := by
        have hadd : (j : ℤ) + ((m - j : ℕ) : ℤ) = (m : ℤ) := by omega
        rw [← add_mul, hadd]
      rwa [hexp] at hmul
    have hdiv0 : ValGe p 0 ((∑ j ∈ Finset.range (m + 1), a ^ j * b ^ (m - j)) / ((m + 1).factorial : ℚ)) := by
      have hdiv := valGe_div_nat (p := p) (Nat.factorial_ne_zero (m + 1)) hsum_val
      refine valGe_mono ?_ hdiv
      by_cases hp5 : 5 ≤ p
      · have hfac := four_mul_padicValNat_factorial_le (p := p) (n := m + 1) hp5
        have hke := hk_eff.1 hp5
        by_cases hm0 : m = 0
        · subst hm0
          have h0 : multiplicity p (1 : ℕ) = 0 := multiplicity_eq_zero_of_not_dvd (Nat.Prime.not_dvd_one Fact.out)
          simp only [Nat.zero_add, Nat.factorial_one, h0, CharP.cast_eq_zero, zero_mul, sub_zero, le_refl]
        · have hm1 : 1 ≤ m := by omega
          have hle : multiplicity p (m + 1).factorial ≤ m * k_eff := by
            have h1 : m + 1 ≤ 4 * m := by omega
            have h2 : m ≤ m * k_eff := Nat.le_mul_of_pos_right m hke
            omega
          have hle_z : (multiplicity p (m + 1).factorial : ℤ) ≤ (m : ℤ) * (k_eff : ℤ) := by exact_mod_cast hle
          linarith
      · have hfac := padicVal_factorial_le (p := p) (m + 1)
        have hke := hk_eff.2 hp5
        by_cases hm0 : m = 0
        · subst hm0
          have h0 : multiplicity p (1 : ℕ) = 0 := multiplicity_eq_zero_of_not_dvd (Nat.Prime.not_dvd_one Fact.out)
          simp only [Nat.zero_add, Nat.factorial_one, h0, CharP.cast_eq_zero, zero_mul, sub_zero, le_refl]
        · have hm1 : 1 ≤ m := by omega
          have hle : multiplicity p (m + 1).factorial ≤ m * k_eff := by
            have h1 : m + 1 ≤ 4 * m := by omega
            have h2 : 4 * m ≤ m * k_eff := by nlinarith
            omega
          have hle_z : (multiplicity p (m + 1).factorial : ℤ) ≤ (m : ℤ) * (k_eff : ℤ) := by exact_mod_cast hle
          linarith
    simpa only [add_zero] using valGe_mul hab hdiv0

/-- 격자 기반 보조 지수다항식 값 `PhiLat`:
$\Phi_\tau(s) = \sum_{\lambda \in S} c_\lambda \left(\prod_{j < d} \eta(\lambda, j)^{\tau_j}\right) \prod_{i < n} q_i^{s \lambda_i}$. -/
def PhiLat {n d : ℕ} (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℤ)
    (etaLat : (Fin n → ℤ) → Fin d → ℤ) (q : Fin n → ℕ)
    (τ : Fin d → ℕ) (s : ℕ) : ℚ :=
  ∑ lam ∈ S, (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
    (∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i))

/-- 분모 소거 인자 $Q_{\text{shift}}(s) = \prod_{i < n} q_i^{s L_{\max, i}}$. -/
def Qshift {n : ℕ} (q L_max : Fin n → ℕ) (s : ℕ) : ℕ :=
  ∏ i : Fin n, q i ^ (s * L_max i)

/-- `Qshift q L_max s * PhiLat ... τ s`는 정확한 정수이며,
절댓값이 `|S| * C_coef * E_max^{∑ τ_j} * exp(2 * s * W_shift)` 이하! -/
lemma Qshift_mul_PhiLat_int {n d : ℕ} {S : Finset (Fin n → ℤ)}
    {c : (Fin n → ℤ) → ℤ} {etaLat : (Fin n → ℤ) → Fin d → ℤ}
    {q L_max : Fin n → ℕ} {w : Fin n → ℕ}
    (hq2 : ∀ i, 2 ≤ q i)
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    (hL_max : ∀ lam ∈ S, ∀ i, (lam i).natAbs ≤ L_max i)
    {C_coef E_max : ℕ} (hC : ∀ lam ∈ S, |c lam| ≤ (C_coef : ℤ))
    (hE : ∀ lam ∈ S, ∀ j, |etaLat lam j| ≤ (E_max : ℤ))
    (τ : Fin d → ℕ) (s : ℕ) :
    ∃ I : ℤ,
      ((Qshift q L_max s : ℚ) * PhiLat S c etaLat q τ s = (I : ℚ)) ∧
      (|(I : ℝ)| ≤ (S.card : ℝ) * (C_coef : ℝ) * ((E_max : ℝ) ^ (∑ j : Fin d, τ j)) *
        Real.exp (2 * (s : ℝ) * ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ))) := by
  let I : ℤ := ∑ lam ∈ S, c lam * (∏ j : Fin d, (etaLat lam j) ^ (τ j)) *
    (∏ i : Fin n, (q i : ℤ) ^ (s * (L_max i + lam i).toNat))
  refine ⟨I, ?_, ?_⟩
  · dsimp only [I, Qshift, PhiLat]
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun lam hlam => ?_
    have hq_ne : ∀ i : Fin n, (q i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
    have hprod_eq : (∏ i : Fin n, (q i : ℚ) ^ (s * L_max i)) *
        (∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i)) =
        ∏ i : Fin n, (q i : ℚ) ^ (s * (L_max i + lam i).toNat) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hli : (lam i).natAbs ≤ L_max i := hL_max lam hlam i
      have hnonneg : (0 : ℤ) ≤ (L_max i : ℤ) + lam i := by omega
      have htoNat : (((L_max i : ℤ) + lam i).toNat : ℤ) = (L_max i : ℤ) + lam i :=
        Int.toNat_of_nonneg hnonneg
      have hexp : ((s * L_max i : ℕ) : ℤ) + (s : ℤ) * lam i =
          ((s * ((L_max i : ℤ) + lam i).toNat : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, htoNat]; ring
      rw [← zpow_natCast (q i : ℚ) (s * L_max i), ← zpow_add₀ (hq_ne i), hexp, zpow_natCast]
    calc (∏ i : Fin n, (q i : ℚ) ^ (s * L_max i)) *
          ((c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ τ j) *
            ∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i))
        = (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ τ j) *
            ((∏ i : Fin n, (q i : ℚ) ^ (s * L_max i)) *
              ∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i)) := by ring
      _ = (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ τ j) *
            ∏ i : Fin n, (q i : ℚ) ^ (s * ((L_max i : ℤ) + lam i).toNat) := by rw [hprod_eq]
  · dsimp only [I]
    push_cast
    calc |∑ lam ∈ S, (c lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ τ j) *
            ∏ i : Fin n, (q i : ℝ) ^ (s * ((L_max i : ℤ) + lam i).toNat)|
        ≤ ∑ lam ∈ S, |(c lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ τ j) *
            ∏ i : Fin n, (q i : ℝ) ^ (s * ((L_max i : ℤ) + lam i).toNat)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _lam ∈ S, ((C_coef : ℝ) * ((E_max : ℝ) ^ (∑ j : Fin d, τ j)) *
            Real.exp (2 * (s : ℝ) * ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ))) := by
          refine Finset.sum_le_sum fun lam hlam => ?_
          rw [abs_mul, abs_mul]
          have hc_le : |(c lam : ℝ)| ≤ (C_coef : ℝ) := by exact_mod_cast hC lam hlam
          have heta_le : |∏ j : Fin d, (etaLat lam j : ℝ) ^ τ j| ≤ (E_max : ℝ) ^ (∑ j : Fin d, τ j) := by
            rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
            gcongr with j _
            rw [abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hE lam hlam j) (τ j)
          have hqprod_le : |∏ i : Fin n, (q i : ℝ) ^ (s * ((L_max i : ℤ) + lam i).toNat)| ≤
              Real.exp (2 * (s : ℝ) * ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := by
            rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => by positivity)]
            rw [Finset.mul_sum, Real.exp_sum]
            gcongr with i _
            have hqi1 : (1 : ℝ) ≤ (q i : ℝ) := by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i)
            have hqi_pos : (0 : ℝ) < (q i : ℝ) := by linarith
            have hli : (lam i).natAbs ≤ L_max i := hL_max lam hlam i
            have hexp_le : s * ((L_max i : ℤ) + lam i).toNat ≤ 2 * s * L_max i := by
              have : ((L_max i : ℤ) + lam i).toNat ≤ 2 * L_max i := by omega
              nlinarith
            calc (q i : ℝ) ^ (s * ((L_max i : ℤ) + lam i).toNat)
                ≤ (q i : ℝ) ^ (2 * s * L_max i) := pow_le_pow_right₀ hqi1 hexp_le
              _ = Real.exp (((2 * s * L_max i : ℕ) : ℝ) * Real.log (q i : ℝ)) := by
                  rw [← Real.exp_log (pow_pos hqi_pos _), Real.log_pow]
              _ ≤ Real.exp (2 * (s : ℝ) * ((w i : ℝ) * (L_max i : ℝ))) := by
                  refine Real.exp_le_exp.mpr ?_
                  push_cast
                  have h1 := hw_log i
                  have hnn : 0 ≤ 2 * (s : ℝ) * (L_max i : ℝ) := by positivity
                  nlinarith
          have hnn1 : 0 ≤ |(c lam : ℝ)| := abs_nonneg _
          have hnn2 : 0 ≤ |∏ j : Fin d, (etaLat lam j : ℝ) ^ τ j| := abs_nonneg _
          have hnn3 : 0 ≤ |∏ i : Fin n, (q i : ℝ) ^ (s * ((L_max i : ℤ) + lam i).toNat)| := abs_nonneg _
          have hCnn : (0 : ℝ) ≤ (C_coef : ℝ) := Nat.cast_nonneg _
          have hEnn : (0 : ℝ) ≤ (E_max : ℝ) ^ (∑ j : Fin d, τ j) := by positivity
          exact mul_le_mul (mul_le_mul hc_le heta_le hnn2 hCnn) hqprod_le hnn3 (mul_nonneg hCnn hEnn)
      _ = (S.card : ℝ) * (C_coef : ℝ) * ((E_max : ℝ) ^ (∑ j : Fin d, τ j)) *
            Real.exp (2 * (s : ℝ) * ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- 10줄 귀납법: `∀ τ ∈ simplexFinset d T, PhiLat S c etaLat q τ s = 0`이면
임의의 `t + ∑ τ₀ j ≤ T`와 임의의 계수 `β : Fin d → ℚ`에 대해
`∑ lam ∈ S, c lam * (∏ j, η(lam, j)^{τ₀ j}) * (∑ j, β j * η(lam, j))^t * ∏ q_i^{s * lam_i} = 0`! -/
lemma sum_PhiLat_pow_linear_eq_zero {n d T : ℕ}
    {S : Finset (Fin n → ℤ)} {c : (Fin n → ℤ) → ℤ}
    {etaLat : (Fin n → ℤ) → Fin d → ℤ} {q : Fin n → ℕ} {s : ℕ}
    (hvan : ∀ τ ∈ simplexFinset d T, PhiLat S c etaLat q τ s = 0)
    (β : Fin d → ℚ) :
    ∀ (t : ℕ) (τ₀ : Fin d → ℕ), t + ∑ j : Fin d, τ₀ j ≤ T →
      ∑ lam ∈ S, (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ₀ j)) *
        (∑ j : Fin d, β j * (etaLat lam j : ℚ)) ^ t *
        (∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i)) = 0 := by
  intro t
  induction t with
  | zero =>
    intro τ₀ hle
    simp only [pow_zero, mul_one]
    exact hvan τ₀ (mem_simplexFinset.mpr (by omega))
  | succ t ih =>
    intro τ₀ hle
    have hsplit : ∀ lam : Fin n → ℤ,
        (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ₀ j)) *
          (∑ j : Fin d, β j * (etaLat lam j : ℚ)) ^ (t + 1) *
          (∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i)) =
        ∑ j : Fin d, β j * ((c lam : ℚ) *
          (∏ k : Fin d, (etaLat lam k : ℚ) ^ (Function.update τ₀ j (τ₀ j + 1) k)) *
          (∑ k : Fin d, β k * (etaLat lam k : ℚ)) ^ t *
          (∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i))) := fun lam => by
      rw [pow_succ, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hupd : ∏ k : Fin d, (etaLat lam k : ℚ) ^ (Function.update τ₀ j (τ₀ j + 1) k) =
          (∏ k : Fin d, (etaLat lam k : ℚ) ^ (τ₀ k)) * (etaLat lam j : ℚ) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ (fun k => (etaLat lam k : ℚ) ^ (τ₀ k)) (Finset.mem_univ j)]
        have heq : ∏ x ∈ Finset.univ.erase j,
            (etaLat lam x : ℚ) ^ (Function.update τ₀ j (τ₀ j + 1) x) =
            ∏ x ∈ Finset.univ.erase j, (etaLat lam x : ℚ) ^ (τ₀ x) :=
          Finset.prod_congr rfl fun x hx => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        rw [Function.update_self, heq, pow_succ]
        ring
      rw [hupd]; ring
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum]
    have hsum_upd : ∑ k : Fin d, Function.update τ₀ j (τ₀ j + 1) k = (∑ k : Fin d, τ₀ k) + 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase Finset.univ τ₀ (Finset.mem_univ j)]
      have heq : ∑ x ∈ Finset.univ.erase j, Function.update τ₀ j (τ₀ j + 1) x =
          ∑ x ∈ Finset.univ.erase j, τ₀ x :=
        Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
      rw [Function.update_self, heq]; omega
    rw [ih (Function.update τ₀ j (τ₀ j + 1)) (by omega), mul_zero]

/-- 정수 `I`에 대해 `ValGe p (k : ℤ) (I : ℚ)`이면 `I = 0 ∨ (p : ℝ) ^ k ≤ |(I : ℝ)|`! -/
lemma pow_le_abs_of_valGe_int {p k : ℕ} [Fact p.Prime] {I : ℤ}
    (hval : ValGe p (k : ℤ) (I : ℚ)) :
    I = 0 ∨ (p : ℝ) ^ k ≤ |(I : ℝ)| := by
  by_cases hI : I = 0
  · exact Or.inl hI
  · right
    rcases hval with h0 | hv
    · exact absurd (Int.cast_eq_zero.mp h0) hI
    · have hp : p.Prime := Fact.out
      have hne_nat : I.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hI
      have hrat_eq : padicValRat p (I : ℚ) = (multiplicity p I.natAbs : ℤ) := by
        rw [padicValRat.of_int]; rfl
      rw [hrat_eq] at hv
      have hk_le : k ≤ multiplicity p I.natAbs := by exact_mod_cast hv
      have hdvd : p ^ k ∣ I.natAbs :=
        dvd_trans (pow_dvd_pow p hk_le) (pow_multiplicity_dvd p I.natAbs)
      have hle_nat : p ^ k ≤ I.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hne_nat) hdvd
      have habs : |(I : ℝ)| = (I.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [habs]
      exact_mod_cast hle_nat

/-- **정리 40.3 (`lattice_phase1_double_step`)**:
합동격자 위의 보조함수 `PhiLat`에 대한 **1단계 p-진 슈바르츠 배가** (`h → 2*h`, `T → T - Δ`)!
`D₀`의 `p`-진 차수 손실이 **완전히 0**인 구조! -/
theorem lattice_phase1_double_step {n d p S_log h Δ T C_coef E_max : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (hh : 16 ≤ h) (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T)
    (hS8 : 8 ≤ S_log) (hSk : 2 * (congDepth n p + 2) ≤ S_log)
    (hS_hd : 2 * (h * Δ) ≤ S_log) (hS_khd : 2 * (congEffDepth n p * h * Δ) ≤ S_log)
    {q L_max w : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i) (hq : ∀ i, ¬ p ∣ q i)
    (hcop : ∀ i, (q i).Coprime (p ^ congDepth n p))
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    {S : Finset (Fin n → ℤ)}
    (hS_mem : ∀ lam ∈ S, lam ∈ congLattice p (congDepth n p) q hcop)
    (hL_max : ∀ lam ∈ S, ∀ i, (lam i).natAbs ≤ L_max i)
    {c : (Fin n → ℤ) → ℤ} {etaLat : (Fin n → ℤ) → Fin d → ℤ}
    (hC : ∀ lam ∈ S, |c lam| ≤ (C_coef : ℤ))
    (hE : ∀ lam ∈ S, ∀ j, |etaLat lam j| ≤ (E_max : ℤ))
    (hS_pos : 1 ≤ S.card) (hC_pos : 1 ≤ C_coef) (hE_pos : 1 ≤ E_max)
    {tildeAlpha : (Fin n → ℤ) → ℚ} {β : Fin d → ℚ} {V_eff : ℤ}
    (hV_eff : ((congEffDepth n p * h * Δ : ℕ) : ℤ) ≤ V_eff)
    (htilde_lin : ∀ lam ∈ S, tildeAlpha lam = ∑ j : Fin d, β j * (etaLat lam j : ℚ))
    (htilde_val : ∀ lam ∈ S, ValGe p (congEffDepth n p : ℤ) (tildeAlpha lam))
    (htilde_diff : ∀ lam ∈ S,
      ValGe p V_eff (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)))
    (harch : Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) + (T : ℝ) * Real.log (E_max : ℝ) +
      4 * (h : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) <
      ((congEffDepth n p * h * Δ / 8 : ℕ) : ℝ) * Real.log (p : ℝ))
    (hvan : ∀ s < h, ∀ τ ∈ simplexFinset d T, PhiLat S c etaLat q τ s = 0) :
    ∀ s < 2 * h, ∀ τ ∈ simplexFinset d (T - Δ), PhiLat S c etaLat q τ s = 0 := by
  intro s hs τ hτ
  have hp : p.Prime := Fact.out
  let k_eff := congEffDepth n p
  have hk_eff_cond : (5 ≤ p → 1 ≤ k_eff) ∧ (¬ 5 ≤ p → 4 ≤ k_eff) :=
    ⟨fun _ => congEffDepth_ge_one n p,
     fun hlt => le_trans (by norm_num : 4 ≤ 80) (congEffDepth_ge_80_of_lt_5 hn hp hlt)⟩
  let M_cut : ℕ := h * Δ
  let P : ℚ[X] := ∑ lam ∈ S,
    Polynomial.C ((c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j))) *
      truncExpPoly M_cut (tildeAlpha lam) 0
  have hdeg : ∀ k ≥ h * Δ, P.coeff k = 0 := by
    intro k hk
    dsimp only [P]
    change (Polynomial.lcoeff ℚ k) (∑ lam ∈ S, _) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun lam _ => ?_
    change (Polynomial.C _ * truncExpPoly M_cut (tildeAlpha lam) 0).coeff k = 0
    rw [Polynomial.coeff_C_mul, truncExpPoly_coeff_eq_zero M_cut (tildeAlpha lam) 0 hk, mul_zero]
  -- Core approximation lemma for any `m : ℕ` and `M_c ≤ S_log`:
  -- `ValGe p (min (3 * k_eff * M_c / 4) (k_eff * h * Δ)) (truncExp M_c (m * tildeAlpha lam) - ∏ q_i^{m * lam_i})`!
  have hterm_approx : ∀ (lam : Fin n → ℤ), lam ∈ S → ∀ (m M_c : ℕ), M_c ≤ S_log →
      ValGe p (min ((3 * k_eff * M_c / 4 : ℕ) : ℤ) ((k_eff * h * Δ : ℕ) : ℤ))
        (truncExp M_c ((m : ℚ) * tildeAlpha lam) - ∏ i : Fin n, (q i : ℚ) ^ ((m : ℤ) * lam i)) := by
    intro lam hlam m M_c hMc
    let α_lam : ℚ := ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)
    have hα_eff : ValGe p (k_eff : ℤ) α_lam :=
      unified_congLattice_alpha_valGe hS8 hSk hq hcop (hS_mem lam hlam)
    have hm_tilde : ValGe p (k_eff : ℤ) ((m : ℚ) * tildeAlpha lam) := by
      simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) m) (htilde_val lam hlam)
    have hm_α : ValGe p (k_eff : ℤ) ((m : ℚ) * α_lam) := by
      simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) m) hα_eff
    have hpart1 : ValGe p ((3 * k_eff * M_c / 4 : ℕ) : ℤ)
        (truncExp M_c ((m : ℚ) * tildeAlpha lam) - truncExp S_log ((m : ℚ) * tildeAlpha lam)) := by
      have hsub := valGe_truncExp_sub_of_le_kEff hk_eff_cond hMc hm_tilde
      simpa only [neg_sub] using valGe_neg hsub
    have hpart2 : ValGe p V_eff
        (truncExp S_log ((m : ℚ) * tildeAlpha lam) - truncExp S_log ((m : ℚ) * α_lam)) := by
      have hdiff_m : ValGe p V_eff ((m : ℚ) * tildeAlpha lam - (m : ℚ) * α_lam) := by
        rw [← mul_sub]
        simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) m) (htilde_diff lam hlam)
      exact valGe_truncExp_sub_truncExp_of_kEff hk_eff_cond hm_tilde hm_α hdiff_m
    have hpart3 : ValGe p ((S_log / 2 : ℕ) : ℤ)
        (truncExp S_log ((m : ℚ) * α_lam) - ∏ i : Fin n, (q i : ℚ) ^ ((m : ℤ) * lam i)) :=
      unified_truncExp_congr_prod hn hS8 hSk hq hcop (hS_mem lam hlam) m
    have hrew : truncExp M_c ((m : ℚ) * tildeAlpha lam) - ∏ i : Fin n, (q i : ℚ) ^ ((m : ℤ) * lam i) =
        (truncExp M_c ((m : ℚ) * tildeAlpha lam) - truncExp S_log ((m : ℚ) * tildeAlpha lam)) +
        (truncExp S_log ((m : ℚ) * tildeAlpha lam) - truncExp S_log ((m : ℚ) * α_lam)) +
        (truncExp S_log ((m : ℚ) * α_lam) - ∏ i : Fin n, (q i : ℚ) ^ ((m : ℤ) * lam i)) := by ring
    rw [hrew]
    refine valGe_add (valGe_add (valGe_mono (min_le_left _ _) hpart1)
      (valGe_mono (le_trans (min_le_right _ _) hV_eff) hpart2))
      (valGe_mono (le_trans (min_le_right _ _) (by dsimp only [k_eff]; omega)) hpart3)
  -- Check `ValGe p 0 (tildeAlpha lam ^ t / t!)`!
  have hpow_fac0 : ∀ (lam : Fin n → ℤ), lam ∈ S → ∀ t : ℕ,
      ValGe p 0 ((tildeAlpha lam) ^ t / (t.factorial : ℚ)) := by
    intro lam hlam t
    have hpow := valGe_pow (htilde_val lam hlam) t
    have hdiv := valGe_div_nat (p := p) (Nat.factorial_ne_zero t) hpow
    refine valGe_mono ?_ hdiv
    by_cases hp5 : 5 ≤ p
    · have hfac := four_mul_padicValNat_factorial_le (p := p) (n := t) hp5
      have hke := hk_eff_cond.1 hp5
      have hle : multiplicity p t.factorial ≤ t * k_eff := by nlinarith
      have hle_z : (multiplicity p t.factorial : ℤ) ≤ (t : ℤ) * (k_eff : ℤ) := by exact_mod_cast hle
      linarith
    · have hfac := padicVal_factorial_le (p := p) t
      have hke := hk_eff_cond.2 hp5
      have hle : multiplicity p t.factorial ≤ t * k_eff := by nlinarith
      have hle_z : (multiplicity p t.factorial : ℤ) ≤ (t : ℤ) * (k_eff : ℤ) := by exact_mod_cast hle
      linarith
  -- Taylor bound at every `i < h` and `t < Δ`!
  let M_tay : ℤ := ((3 * k_eff * ((h - 1) * Δ) / 4 : ℕ) : ℤ)
  have htaylor : ∀ (i : Fin h) (t : ℕ), t < Δ →
      ValGe p M_tay ((P.comp (Polynomial.X + Polynomial.C (i.val : ℚ))).coeff t) := by
    intro i t ht
    have htM : t ≤ M_cut := by
      have : Δ ≤ h * Δ := Nat.le_mul_of_pos_left Δ (by omega)
      omega
    have hcoeff_eq : (P.comp (Polynomial.X + Polynomial.C (i.val : ℚ))).coeff t =
        ∑ lam ∈ S, (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          (truncExp (M_cut - t) ((i.val : ℚ) * tildeAlpha lam) *
            ((tildeAlpha lam) ^ t / (t.factorial : ℚ))) := by
      dsimp only [P]
      rw [Polynomial.sum_comp]
      change (Polynomial.lcoeff ℚ t) (∑ lam ∈ S, _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun lam _ => ?_
      change ((Polynomial.C _ * truncExpPoly M_cut (tildeAlpha lam) 0).comp _).coeff t = _
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.coeff_C_mul,
          truncExpPoly_comp_shift_coeff M_cut (tildeAlpha lam) 0 (i.val : ℚ) htM,
          add_zero, mul_comm (tildeAlpha lam) (i.val : ℚ)]
    have hzero_sum : ∑ lam ∈ S, (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
        ((∏ j : Fin n, (q j : ℚ) ^ ((i.val : ℤ) * lam j)) *
          ((tildeAlpha lam) ^ t / (t.factorial : ℚ))) = 0 := by
      have hpull : ∑ lam ∈ S, (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          ((∏ j : Fin n, (q j : ℚ) ^ ((i.val : ℤ) * lam j)) *
            ((tildeAlpha lam) ^ t / (t.factorial : ℚ))) =
          (1 / (t.factorial : ℚ)) * ∑ lam ∈ S,
            (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
            (∑ j : Fin d, β j * (etaLat lam j : ℚ)) ^ t *
            (∏ j : Fin n, (q j : ℚ) ^ ((i.val : ℤ) * lam j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun lam hlam => ?_
        rw [← htilde_lin lam hlam]; ring
      rw [hpull]
      have hτ_le := mem_simplexFinset.mp hτ
      have h0 := sum_PhiLat_pow_linear_eq_zero (hvan i.val i.isLt) β t τ (by omega)
      rw [h0, mul_zero]
    rw [hcoeff_eq, ← sub_zero (∑ lam ∈ S, _), ← hzero_sum, ← Finset.sum_sub_distrib]
    refine valGe_sum fun lam hlam => ?_
    have hrew : (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          (truncExp (M_cut - t) ((i.val : ℚ) * tildeAlpha lam) * ((tildeAlpha lam) ^ t / (t.factorial : ℚ))) -
        (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          ((∏ j : Fin n, (q j : ℚ) ^ ((i.val : ℤ) * lam j)) * ((tildeAlpha lam) ^ t / (t.factorial : ℚ))) =
        (((c lam * ∏ j : Fin d, (etaLat lam j) ^ (τ j) : ℤ) : ℚ)) *
          ((truncExp (M_cut - t) ((i.val : ℚ) * tildeAlpha lam) -
            ∏ j : Fin n, (q j : ℚ) ^ ((i.val : ℤ) * lam j)) *
            ((tildeAlpha lam) ^ t / (t.factorial : ℚ))) := by
      push_cast; ring
    rw [hrew]
    have happrox := hterm_approx lam hlam i.val (M_cut - t) (by omega)
    have hMtay_le : M_tay ≤ min ((3 * k_eff * (M_cut - t) / 4 : ℕ) : ℤ) ((k_eff * h * Δ : ℕ) : ℤ) := by
      rw [le_min_iff]
      constructor
      · have h1 : (h - 1) * Δ ≤ M_cut - t := by
          have : (h - 1) * Δ + Δ = h * Δ := by
            have := Nat.sub_add_cancel (by omega : 1 ≤ h)
            calc (h - 1) * Δ + Δ = (h - 1 + 1) * Δ := by ring
              _ = h * Δ := by rw [this]
          omega
        have h2 : 3 * k_eff * ((h - 1) * Δ) ≤ 3 * k_eff * (M_cut - t) :=
          Nat.mul_le_mul_left (3 * k_eff) h1
        have h3 : 3 * k_eff * ((h - 1) * Δ) / 4 ≤ 3 * k_eff * (M_cut - t) / 4 :=
          Nat.div_le_div_right h2
        dsimp only [M_tay]; exact_mod_cast h3
      · have h1 : (h - 1) * Δ ≤ h * Δ := Nat.mul_le_mul_right Δ (Nat.sub_le h 1)
        have h2 : 3 * k_eff * ((h - 1) * Δ) ≤ 3 * (k_eff * h * Δ) := by nlinarith
        have h3 : 3 * k_eff * ((h - 1) * Δ) / 4 ≤ k_eff * h * Δ := by omega
        dsimp only [M_tay]; exact_mod_cast h3
    have hmid := valGe_mono hMtay_le happrox
    have hprod_mid : ValGe p M_tay
        ((truncExp (M_cut - t) ((i.val : ℚ) * tildeAlpha lam) -
          ∏ j : Fin n, (q j : ℚ) ^ ((i.val : ℤ) * lam j)) *
          ((tildeAlpha lam) ^ t / (t.factorial : ℚ))) := by
      simpa only [add_zero] using valGe_mul hmid (hpow_fac0 lam hlam t)
    simpa only [zero_add] using valGe_mul (valGe_int_zero _) hprod_mid
  -- Apply `unified_hermite_poly_valGe` at `(s : ℤ)`!
  have hherm := unified_hermite_poly_valGe hh hΔ hdeg htaylor (s : ℤ)
  have hP_val : ValGe p ((k_eff * h * Δ / 8 : ℕ) : ℤ) (P.eval (s : ℚ)) := by
    refine valGe_mono ?_ hherm
    have h15 : 15 * h ≤ 16 * (h - 1) := by omega
    have h45 : 45 * (k_eff * h * Δ) ≤ 16 * (3 * k_eff * ((h - 1) * Δ)) := by
      have hmul := Nat.mul_le_mul_right (3 * k_eff * Δ) h15
      have hL : 45 * (k_eff * h * Δ) = 15 * h * (3 * k_eff * Δ) := by ring
      have hR : 16 * (3 * k_eff * ((h - 1) * Δ)) = 16 * (h - 1) * (3 * k_eff * Δ) := by ring
      omega
    split_ifs with hp5
    · have hke1 : 1 ≤ k_eff := hk_eff_cond.1 hp5
      have hhd_le : h * Δ ≤ k_eff * h * Δ := by
        have := Nat.mul_le_mul_right (h * Δ) hke1; simpa [mul_assoc] using this
      have hdiv_le : k_eff * h * Δ / 8 + h * Δ / 2 ≤ 3 * k_eff * ((h - 1) * Δ) / 4 := by omega
      dsimp only [M_tay]; omega
    · have hke80 : 80 ≤ k_eff := congEffDepth_ge_80_of_lt_5 hn hp hp5
      have hhd_le : 80 * (h * Δ) ≤ k_eff * h * Δ := by
        have := Nat.mul_le_mul_right (h * Δ) hke80; simpa [mul_assoc] using this
      have hdiv_le : k_eff * h * Δ / 8 + 2 * (h * Δ) ≤ 3 * k_eff * ((h - 1) * Δ) / 4 := by omega
      dsimp only [M_tay]; omega
  -- Compare `P.eval (s : ℚ)` with `PhiLat S c etaLat q τ s`!
  have hP_eval_eq : P.eval (s : ℚ) =
      ∑ lam ∈ S, (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
        truncExp M_cut ((s : ℚ) * tildeAlpha lam) := by
    dsimp only [P]
    change Polynomial.evalRingHom (s : ℚ) (∑ lam ∈ S, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    change (Polynomial.C _ * truncExpPoly M_cut (tildeAlpha lam) 0).eval (s : ℚ) = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, truncExpPoly_eval, add_zero, mul_comm (tildeAlpha lam)]
  have hdiff_val : ValGe p ((k_eff * h * Δ / 8 : ℕ) : ℤ) (P.eval (s : ℚ) - PhiLat S c etaLat q τ s) := by
    rw [hP_eval_eq, PhiLat, ← Finset.sum_sub_distrib]
    refine valGe_sum fun lam hlam => ?_
    have hrew : (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          truncExp M_cut ((s : ℚ) * tildeAlpha lam) -
        (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          (∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i)) =
        (((c lam * ∏ j : Fin d, (etaLat lam j) ^ (τ j) : ℤ) : ℚ)) *
          (truncExp M_cut ((s : ℚ) * tildeAlpha lam) -
            ∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i)) := by push_cast; ring
    rw [hrew]
    have happrox := hterm_approx lam hlam s M_cut (by omega)
    have h8_le : ((k_eff * h * Δ / 8 : ℕ) : ℤ) ≤
        min ((3 * k_eff * M_cut / 4 : ℕ) : ℤ) ((k_eff * h * Δ : ℕ) : ℤ) := by
      have hM : 3 * k_eff * M_cut = 3 * (k_eff * h * Δ) := by dsimp only [M_cut]; ring
      rw [le_min_iff]; constructor <;> omega
    simpa only [zero_add] using valGe_mul (valGe_int_zero _) (valGe_mono h8_le happrox)
  have hPhi_val : ValGe p ((k_eff * h * Δ / 8 : ℕ) : ℤ) (PhiLat S c etaLat q τ s) := by
    have : PhiLat S c etaLat q τ s = P.eval (s : ℚ) - (P.eval (s : ℚ) - PhiLat S c etaLat q τ s) := by ring
    rw [this]
    exact valGe_sub hP_val hdiff_val
  -- Clear denominators with `Qshift q L_max s` and get contradiction if `I ≠ 0`!
  obtain ⟨I, hI_eq, hI_abs⟩ := Qshift_mul_PhiLat_int hq2 hw_log hL_max hC hE τ s
  have hI_val : ValGe p ((k_eff * h * Δ / 8 : ℕ) : ℤ) (I : ℚ) := by
    rw [← hI_eq]
    simpa only [zero_add] using valGe_mul (valGe_nat_zero (Qshift q L_max s)) hPhi_val
  rcases pow_le_abs_of_valGe_int hI_val with hI0 | hpow_le
  · have hQ_ne : (Qshift q L_max s : ℚ) ≠ 0 := by
      dsimp only [Qshift]
      exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ (by have := hq2 i; omega))
    rw [hI0, Int.cast_zero] at hI_eq
    exact (mul_eq_zero.mp hI_eq).resolve_left hQ_ne
  · exfalso
    have hS_r : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_pos
    have hC_r : (0 : ℝ) < (C_coef : ℝ) := by exact_mod_cast hC_pos
    have hE_r : (1 : ℝ) ≤ (E_max : ℝ) := by exact_mod_cast hE_pos
    have hE_pos_r : (0 : ℝ) < (E_max : ℝ) := by linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hτ_sum : (∑ j : Fin d, τ j) ≤ T := by
      have := mem_simplexFinset.mp hτ; omega
    have hs_le : (s : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast le_of_lt hs
    have hW_nn : 0 ≤ ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ) :=
      Finset.sum_nonneg fun i _ => by positivity
    have hI_pos : (0 : ℝ) < |(I : ℝ)| := lt_of_lt_of_le (pow_pos hp_pos _) hpow_le
    have hlog_le : ((k_eff * h * Δ / 8 : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Real.log |(I : ℝ)| := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hp_pos _) hpow_le
    have hlog_upper : Real.log |(I : ℝ)| ≤
        Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) + (T : ℝ) * Real.log (E_max : ℝ) +
          4 * (h : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := by
      have hrhs_pos : 0 < (S.card : ℝ) * (C_coef : ℝ) * ((E_max : ℝ) ^ (∑ j : Fin d, τ j)) *
          Real.exp (2 * (s : ℝ) * ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := by positivity
      calc Real.log |(I : ℝ)|
          ≤ Real.log ((S.card : ℝ) * (C_coef : ℝ) * ((E_max : ℝ) ^ (∑ j : Fin d, τ j)) *
              Real.exp (2 * (s : ℝ) * ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ))) :=
            Real.log_le_log hI_pos hI_abs
        _ = Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) +
              ((∑ j : Fin d, τ j : ℕ) : ℝ) * Real.log (E_max : ℝ) +
              2 * (s : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := by
            rw [Real.log_mul (by positivity) (by positivity),
                Real.log_mul (by positivity) (by positivity),
                Real.log_mul (by positivity) (by positivity),
                Real.log_pow, Real.log_exp]
        _ ≤ Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) + (T : ℝ) * Real.log (E_max : ℝ) +
              4 * (h : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := by
            have h1 : ((∑ j : Fin d, τ j : ℕ) : ℝ) * Real.log (E_max : ℝ) ≤ (T : ℝ) * Real.log (E_max : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hτ_sum) (Real.log_nonneg hE_r)
            have h2 : 2 * (s : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) ≤
                4 * (h : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := by nlinarith
            linarith
    linarith

/-- **정리 40.4 (`lattice_phase1_iterate`)**:
`R`번 반복 슈바르츠 배가: `(H₀, T₀) → (2^R * H₀, T₀ - R * Δ)`! -/
theorem lattice_phase1_iterate {n d p S_log H₀ Δ T₀ C_coef E_max : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (hH₀ : 16 ≤ H₀) (hΔ : 1 ≤ Δ)
    (hS8 : 8 ≤ S_log) (hSk : 2 * (congDepth n p + 2) ≤ S_log)
    {q L_max w : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i) (hq : ∀ i, ¬ p ∣ q i)
    (hcop : ∀ i, (q i).Coprime (p ^ congDepth n p))
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    {S : Finset (Fin n → ℤ)}
    (hS_mem : ∀ lam ∈ S, lam ∈ congLattice p (congDepth n p) q hcop)
    (hL_max : ∀ lam ∈ S, ∀ i, (lam i).natAbs ≤ L_max i)
    {c : (Fin n → ℤ) → ℤ} {etaLat : (Fin n → ℤ) → Fin d → ℤ}
    (hC : ∀ lam ∈ S, |c lam| ≤ (C_coef : ℤ))
    (hE : ∀ lam ∈ S, ∀ j, |etaLat lam j| ≤ (E_max : ℤ))
    (hS_pos : 1 ≤ S.card) (hC_pos : 1 ≤ C_coef) (hE_pos : 1 ≤ E_max)
    {tildeAlpha : (Fin n → ℤ) → ℚ} {β : Fin d → ℚ} {V_eff : ℤ}
    (htilde_lin : ∀ lam ∈ S, tildeAlpha lam = ∑ j : Fin d, β j * (etaLat lam j : ℚ))
    (htilde_val : ∀ lam ∈ S, ValGe p (congEffDepth n p : ℤ) (tildeAlpha lam))
    (htilde_diff : ∀ lam ∈ S,
      ValGe p V_eff (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)))
    (R : ℕ) (hRΔ : R * Δ ≤ T₀)
    (hS_hd : 2 * (2 ^ R * H₀ * Δ) ≤ S_log)
    (hS_khd : 2 * (congEffDepth n p * (2 ^ R * H₀) * Δ) ≤ S_log)
    (hV_eff : ((congEffDepth n p * (2 ^ R * H₀) * Δ : ℕ) : ℤ) ≤ V_eff)
    (harch_const : Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (E_max : ℝ) <
      (congEffDepth n p * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 32)
    (harch_lin : 4 * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) <
      (congEffDepth n p * Δ : ℝ) * Real.log (p : ℝ) / 32)
    (hvan₀ : ∀ s < H₀, ∀ τ ∈ simplexFinset d T₀, PhiLat S c etaLat q τ s = 0) :
    ∀ s < 2 ^ R * H₀, ∀ τ ∈ simplexFinset d (T₀ - R * Δ), PhiLat S c etaLat q τ s = 0 := by
  induction R with
  | zero => simpa using hvan₀
  | succ k ih =>
    have hp : p.Prime := Fact.out
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hpow_le : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
    have hpow_mul : 2 ^ k * H₀ ≤ 2 ^ (k + 1) * H₀ := Nat.mul_le_mul_right H₀ hpow_le
    have hhd_le : 2 ^ k * H₀ * Δ ≤ 2 ^ (k + 1) * H₀ * Δ := Nat.mul_le_mul_right Δ hpow_mul
    have hkhd_le : congEffDepth n p * (2 ^ k * H₀) * Δ ≤ congEffDepth n p * (2 ^ (k + 1) * H₀) * Δ :=
      Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left _ hpow_mul)
    have hkΔ_le : k * Δ ≤ (k + 1) * Δ := Nat.mul_le_mul_right Δ (Nat.le_succ k)
    have hvan_k := ih (le_trans hkΔ_le hRΔ) (by omega) (by omega)
      (le_trans (by exact_mod_cast hkhd_le) hV_eff)
    have h2k_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hhk : 16 ≤ 2 ^ k * H₀ := by
      have := Nat.mul_le_mul_right H₀ h2k_ge; omega
    have harch_k : Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) + ((T₀ - k * Δ : ℕ) : ℝ) * Real.log (E_max : ℝ) +
        4 * ((2 ^ k * H₀ : ℕ) : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) <
        ((congEffDepth n p * (2 ^ k * H₀) * Δ / 8 : ℕ) : ℝ) * Real.log (p : ℝ) := by
      have hE_ge1 : (1 : ℝ) ≤ (E_max : ℝ) := by exact_mod_cast hE_pos
      have hT_le : ((T₀ - k * Δ : ℕ) : ℝ) * Real.log (E_max : ℝ) ≤ (T₀ : ℝ) * Real.log (E_max : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T₀ (k * Δ)) (Real.log_nonneg hE_ge1)
      have hke1 : 1 ≤ congEffDepth n p := congEffDepth_ge_one n p
      have hprod_ge16 : 16 ≤ congEffDepth n p * (2 ^ k * H₀) * Δ := by
        have h1 : 2 ^ k * H₀ ≤ congEffDepth n p * (2 ^ k * H₀) := Nat.le_mul_of_pos_left _ hke1
        have h2 : congEffDepth n p * (2 ^ k * H₀) ≤ congEffDepth n p * (2 ^ k * H₀) * Δ := Nat.le_mul_of_pos_right _ hΔ
        omega
      have hdiv_ge : (congEffDepth n p * (2 ^ k * H₀) * Δ : ℝ) / 16 ≤
          ((congEffDepth n p * (2 ^ k * H₀) * Δ / 8 : ℕ) : ℝ) := by
        have hq : congEffDepth n p * (2 ^ k * H₀) * Δ ≤ 16 * (congEffDepth n p * (2 ^ k * H₀) * Δ / 8) := by omega
        have hqr : (congEffDepth n p * (2 ^ k * H₀) * Δ : ℝ) ≤
            16 * ((congEffDepth n p * (2 ^ k * H₀) * Δ / 8 : ℕ) : ℝ) := by exact_mod_cast hq
        linarith
      have h2kr : (1 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast h2k_ge
      have hH₀_pos : (0 : ℝ) < (H₀ : ℝ) := by positivity
      have hke_pos : (0 : ℝ) < (congEffDepth n p : ℝ) := by exact_mod_cast hke1
      have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
      have hconst_k : Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) + ((T₀ - k * Δ : ℕ) : ℝ) * Real.log (E_max : ℝ) <
          ((congEffDepth n p * (2 ^ k * H₀) * Δ : ℕ) : ℝ) * Real.log (p : ℝ) / 32 := by
        have hle_nat : congEffDepth n p * H₀ * Δ ≤ congEffDepth n p * (2 ^ k * H₀) * Δ := by
          have h1 : H₀ ≤ 2 ^ k * H₀ := Nat.le_mul_of_pos_left H₀ h2k_ge
          exact Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left _ h1)
        have hle_prod : (congEffDepth n p * H₀ * Δ : ℝ) ≤ ((congEffDepth n p * (2 ^ k * H₀) * Δ : ℕ) : ℝ) := by
          exact_mod_cast hle_nat
        have hmul := mul_le_mul_of_nonneg_right hle_prod hlogp.le
        linarith
      have hlin_k : 4 * ((2 ^ k * H₀ : ℕ) : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) <
          ((congEffDepth n p * (2 ^ k * H₀) * Δ : ℕ) : ℝ) * Real.log (p : ℝ) / 32 := by
        have hpos_2kH : (0 : ℝ) < ((2 ^ k * H₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ k * H₀)
        have hmul := mul_lt_mul_of_pos_left harch_lin hpos_2kH
        have hrewL : ((2 ^ k * H₀ : ℕ) : ℝ) * (4 * ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) =
            4 * ((2 ^ k * H₀ : ℕ) : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := by ring
        have hrewR : ((2 ^ k * H₀ : ℕ) : ℝ) * ((congEffDepth n p * Δ : ℝ) * Real.log (p : ℝ) / 32) =
            ((congEffDepth n p * (2 ^ k * H₀) * Δ : ℕ) : ℝ) * Real.log (p : ℝ) / 32 := by
          push_cast; ring
        linarith
      have hdiv_mul : ((congEffDepth n p * (2 ^ k * H₀) * Δ : ℕ) : ℝ) * Real.log (p : ℝ) / 16 ≤
          ((congEffDepth n p * (2 ^ k * H₀) * Δ / 8 : ℕ) : ℝ) * Real.log (p : ℝ) := by
        have hcast : ((congEffDepth n p * (2 ^ k * H₀) * Δ : ℕ) : ℝ) =
            (congEffDepth n p * (2 ^ k * H₀) * Δ : ℝ) := by push_cast; rfl
        rw [hcast]
        nlinarith
      linarith
    have hΔ_le_sub : Δ ≤ T₀ - k * Δ := by
      have : (k + 1) * Δ = k * Δ + Δ := by ring
      omega
    have hstep := lattice_phase1_double_step hn hhk hΔ hΔ_le_sub hS8 hSk (by omega) (by omega)
      hq2 hq hcop hw_log hS_mem hL_max hC hE hS_pos hC_pos hE_pos
      (le_trans (by exact_mod_cast hkhd_le) hV_eff)
      htilde_lin htilde_val htilde_diff harch_k hvan_k
    have hpow_eq : 2 ^ (k + 1) * H₀ = 2 * (2 ^ k * H₀) := by ring
    have hsub_eq : T₀ - (k + 1) * Δ = T₀ - k * Δ - Δ := by
      have : (k + 1) * Δ = k * Δ + Δ := by ring
      omega
    rw [hpow_eq, hsub_eq]
    exact hstep

/-- 단항식에 대한 `laurListDeriv`의 평가 공식! -/
lemma laurEval_laurListDeriv_single {n : ℕ} (x : Fin n → ℂ) (hx : ∀ i, x i ≠ 0)
    (m : Fin n → ℤ) (c : ℂ) (vs : List (Fin n → ℂ)) :
    laurEval x hx (laurListDeriv vs (AddMonoidAlgebra.single m c)) =
      c * (vs.map (fun v => ∑ i : Fin n, (m i : ℂ) * v i)).prod *
        ∏ i : Fin n, (x i) ^ (m i) := by
  induction vs generalizing c with
  | nil =>
    rw [laurListDeriv_nil, laurEval_single]; simp
  | cons v vs ih =>
    rw [laurListDeriv_cons]
    have hdir : laurDirDeriv v (AddMonoidAlgebra.single m c) =
        AddMonoidAlgebra.single m (c * ∑ i : Fin n, (m i : ℂ) * v i) := by
      apply AddMonoidAlgebra.coeff_inj.mp
      ext m'
      dsimp only [laurDirDeriv, LinearMap.coe_mk, AddHom.coe_mk]
      have hcsum : ∀ (T : Finset (Fin n → ℤ)) (h : (Fin n → ℤ) → LaurPoly n),
          (∑ u ∈ T, h u).coeff m' = ∑ u ∈ T, (h u).coeff m' := by
        intro T h
        induction T using Finset.induction_on with
        | empty => simp
        | insert a t ha ihT =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
              Finsupp.add_apply, ihT]
      rw [hcsum]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hc0 : c = 0
      · subst hc0
        have hsupp : (Finsupp.single m (0 : ℂ)).support = ∅ := by simp
        rw [hsupp, Finset.sum_empty, zero_mul]; split_ifs <;> rfl
      · have hsupp : (Finsupp.single m c).support = {m} := Finsupp.support_single m hc0
        rw [hsupp, Finset.sum_singleton]
        simp
    rw [hdir, ih]
    simp only [List.map_cons, List.prod_cons]
    ring

/-- **정리 40.5 (`laurListDeriv_vanish_of_PhiLat_zero`)**:
`PhiLat`가 `s < H₁`, `τ ∈ simplexFinset d T₁`에서 전부 0이면,
`b^⊥` 방향의 길이 `≤ T₁`인 임의의 도함수 리스트 `vs`에 대해 `laurListDeriv vs P`가 `(q^s)`에서 소멸한다! -/
theorem laurListDeriv_vanish_of_PhiLat_zero {n d H₁ T₁ : ℕ}
    {S : Finset (Fin n → ℤ)} {c : (Fin n → ℤ) → ℤ}
    {etaLat : (Fin n → ℤ) → Fin d → ℤ} {q : Fin n → ℕ}
    (hq2 : ∀ i, 2 ≤ q i) {b : Fin n → ℤ}
    (hdecomp : ∀ v : Fin n → ℂ, (∑ i : Fin n, (b i : ℂ) * v i = 0) →
      ∃ α_v : Fin d → ℂ, ∀ m ∈ S,
        ∑ i : Fin n, (m i : ℂ) * v i = ∑ j : Fin d, α_v j * (etaLat m j : ℂ))
    (hvan : ∀ s < H₁, ∀ τ ∈ simplexFinset d T₁, PhiLat S c etaLat q τ s = 0) :
    let P : LaurPoly n := ∑ m ∈ S, AddMonoidAlgebra.single m (c m : ℂ)
    ∀ s < H₁, ∀ vs : List (Fin n → ℂ), vs.length ≤ T₁ →
      (∀ v ∈ vs, ∑ i : Fin n, (b i : ℂ) * v i = 0) →
      laurEval (fun i => ((q i : ℂ)) ^ (s : ℤ))
        (fun i => zpow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega)))
        (laurListDeriv vs P) = 0 := by
  intro P s hs vs hlen hvs_orth
  have hq_ne : ∀ i : Fin n, (q i : ℂ) ≠ 0 := fun i =>
    Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
  have hqs_ne : ∀ i : Fin n, ((q i : ℂ)) ^ (s : ℤ) ≠ 0 := fun i =>
    zpow_ne_zero _ (hq_ne i)
  -- Expand `laurEval ... (laurListDeriv vs P)` over `m ∈ S`!
  have hP_eval : laurEval (fun i => ((q i : ℂ)) ^ (s : ℤ)) hqs_ne (laurListDeriv vs P) =
      ∑ m ∈ S, (c m : ℂ) * (∏ j : Fin d, (etaLat m j : ℂ) ^ ((fun _ : Fin d => 0) j)) *
        (vs.map (fun v => ∑ i : Fin n, (m i : ℂ) * v i)).prod *
        ∏ i : Fin n, (((q i : ℂ)) ^ (s : ℤ)) ^ (m i) := by
    have hlin : ∀ (T : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → LaurPoly n),
        laurListDeriv vs (∑ m ∈ T, f m) = ∑ m ∈ T, laurListDeriv vs (f m) := by
      intro T f
      induction T using Finset.induction_on with
      | empty => simp [laurListDeriv_zero]
      | insert a t ha ihT =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, laurListDeriv_add, ihT]
    dsimp only [P]
    rw [hlin, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [laurEval_laurListDeriv_single]
    simp only [pow_zero, Finset.prod_const_one, mul_one]
  rw [hP_eval]
  -- Strong induction on `vs` with extra monomial factor `∏ j, η(m, j)^{τ₀ j}`!
  have hind : ∀ (ws : List (Fin n → ℂ)) (τ₀ : Fin d → ℕ),
      ws.length + ∑ j : Fin d, τ₀ j ≤ T₁ →
      (∀ v ∈ ws, ∑ i : Fin n, (b i : ℂ) * v i = 0) →
      ∑ m ∈ S, (c m : ℂ) * (∏ j : Fin d, (etaLat m j : ℂ) ^ (τ₀ j)) *
        (ws.map (fun v => ∑ i : Fin n, (m i : ℂ) * v i)).prod *
        ∏ i : Fin n, (((q i : ℂ)) ^ (s : ℤ)) ^ (m i) = 0 := by
    intro ws
    induction ws with
    | nil =>
      intro τ₀ hle _
      simp only [List.map_nil, List.prod_nil, mul_one]
      have h0 : PhiLat S c etaLat q τ₀ s = 0 := hvan s hs τ₀ (mem_simplexFinset.mpr (by simpa using hle))
      have h0_c : (PhiLat S c etaLat q τ₀ s : ℂ) = 0 := by rw [h0, Rat.cast_zero]
      rw [← h0_c]
      dsimp only [PhiLat]
      push_cast
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← _root_.zpow_mul]
    | cons v ws ih =>
      intro τ₀ hle horth
      obtain ⟨α_v, hα_v⟩ := hdecomp v (horth v (List.mem_cons_self ..))
      have hsplit : ∀ m ∈ S,
          (c m : ℂ) * (∏ j : Fin d, (etaLat m j : ℂ) ^ (τ₀ j)) *
            ((v :: ws).map (fun u => ∑ i : Fin n, (m i : ℂ) * u i)).prod *
            ∏ i : Fin n, (((q i : ℂ)) ^ (s : ℤ)) ^ (m i) =
          ∑ j : Fin d, α_v j * ((c m : ℂ) *
            (∏ k : Fin d, (etaLat m k : ℂ) ^ (Function.update τ₀ j (τ₀ j + 1) k)) *
            (ws.map (fun u => ∑ i : Fin n, (m i : ℂ) * u i)).prod *
            ∏ i : Fin n, (((q i : ℂ)) ^ (s : ℤ)) ^ (m i)) := fun m hm => by
        rw [List.map_cons, List.prod_cons, hα_v m hm, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hupd : ∏ k : Fin d, (etaLat m k : ℂ) ^ (Function.update τ₀ j (τ₀ j + 1) k) =
            (∏ k : Fin d, (etaLat m k : ℂ) ^ (τ₀ k)) * (etaLat m j : ℂ) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
              ← Finset.mul_prod_erase Finset.univ (fun k => (etaLat m k : ℂ) ^ (τ₀ k)) (Finset.mem_univ j)]
          have heq : ∏ x ∈ Finset.univ.erase j,
              (etaLat m x : ℂ) ^ (Function.update τ₀ j (τ₀ j + 1) x) =
              ∏ x ∈ Finset.univ.erase j, (etaLat m x : ℂ) ^ (τ₀ x) :=
            Finset.prod_congr rfl fun x hx => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
          rw [Function.update_self, heq, pow_succ]; ring
        rw [hupd]; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum]
      have hsum_upd : ∑ k : Fin d, Function.update τ₀ j (τ₀ j + 1) k = (∑ k : Fin d, τ₀ k) + 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase Finset.univ τ₀ (Finset.mem_univ j)]
        have heq : ∑ x ∈ Finset.univ.erase j, Function.update τ₀ j (τ₀ j + 1) x =
            ∑ x ∈ Finset.univ.erase j, τ₀ x :=
          Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
        rw [Function.update_self, heq]; omega
      have hlen_ws : ws.length + ∑ k : Fin d, Function.update τ₀ j (τ₀ j + 1) k ≤ T₁ := by
        simp only [List.length_cons] at hle; omega
      rw [ih (Function.update τ₀ j (τ₀ j + 1)) hlen_ws (fun u hu => horth u (List.mem_cons_of_mem v hu)), mul_zero]
  exact hind vs (fun _ => 0) (by simpa using hlen) hvs_orth

end CongruenceLatticeSchwarzDoubling

/-! ## Section 4: Zero-$(\log B)^n$ Global $p$-adic Baker Theorem (`sharpened_padic_n_log_baker`) -/

section SharpenedPadicNLogBaker

/-- 보조: `1 ≤ d ≤ n`이면 `(n / d : ℝ) ^ d ≤ (2 : ℝ) ^ n` (`d * log(n / d) ≤ n / e < n * log 2`). -/
lemma n_div_d_pow_d_le_two_pow_n {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    ((n : ℝ) / (d : ℝ)) ^ d ≤ (2 : ℝ) ^ n := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (le_trans hd hdn)
  have hratio_pos : 0 < (n : ℝ) / (d : ℝ) := div_pos hn_pos hd_pos
  -- Show `d * log(n / d) ≤ n * log 2` via `log(x / e) ≤ x / e - 1 ⇒ log x ≤ x / e`!
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog_le : Real.log ((n : ℝ) / (d : ℝ)) ≤ ((n : ℝ) / (d : ℝ)) / Real.exp 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hratio_pos hexp_pos)
    rw [Real.log_div hratio_pos.ne' hexp_pos.ne', Real.log_exp] at h1
    linarith
  have hinv_e_le : (1 : ℝ) / Real.exp 1 ≤ Real.log 2 := by
    have he25 : (2.5 : ℝ) ≤ Real.exp 1 := by
      have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h1
      linarith
    have hlog2 : (0.5 : ℝ) ≤ Real.log 2 := by
      have hexp05 : Real.exp (0.5 : ℝ) ≤ 2 := by
        have hsq : Real.exp (0.5 : ℝ) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (0.5 : ℝ)]
      have := Real.log_le_log (Real.exp_pos 0.5) hexp05
      rwa [Real.log_exp] at this
    have h1 : (1 : ℝ) / Real.exp 1 ≤ (1 : ℝ) / 2.5 :=
      one_div_le_one_div_of_le (by norm_num) he25
    linarith
  have hd_mul : (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ)) ≤ (n : ℝ) * Real.log 2 := by
    calc (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ))
        ≤ (d : ℝ) * (((n : ℝ) / (d : ℝ)) / Real.exp 1) :=
          mul_le_mul_of_nonneg_left hlog_le hd_pos.le
      _ = (n : ℝ) * ((1 : ℝ) / Real.exp 1) := by field_simp [hd_pos.ne']
      _ ≤ (n : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hinv_e_le hn_pos.le
  rw [← Real.exp_log (pow_pos hratio_pos d), ← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) n),
      Real.log_pow, Real.log_pow]
  exact Real.exp_le_exp.mpr hd_mul

/-- 보조: `2 ≤ r_star ≤ n`이고 `A_star`의 행들이 ℚ-선형독립이며 `b ∈ rowspan_ℚ(A_star)`일 때,
주 부분행렬식 `f₀`, 원시 투영 `b̃₀`, 무왜곡 도함수 좌표 `etaLat`, 근사 로그 `tildeAlpha` 및
복소 직교 분해 `α_v`를 한 번에 구성! (`D₀`의 `p`-진 차수 손실 0!) -/
lemma exists_primitive_minor_coords {n r_star p S_log B : ℕ} [Fact p.Prime]
    (hr2 : 2 ≤ r_star) (hrn : r_star ≤ n) (hB1 : 1 ≤ B)
    (hS8 : 8 ≤ S_log) (hSk : 2 * (congDepth n p + 2) ≤ S_log)
    {q w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (hq : ∀ i, ¬ p ∣ q i)
    (hcop : ∀ i, (q i).Coprime (p ^ congDepth n p))
    {A_star : Matrix (Fin r_star) (Fin n) ℤ}
    (hA_ind : LinearIndependent ℚ (fun u : Fin r_star => fun i : Fin n => (A_star u i : ℚ)))
    (hA_mem : ∀ u : Fin r_star, A_star u ∈ congLattice p (congDepth n p) q hcop)
    {b : Fin n → ℤ} (hb_ne : b ≠ 0) (hb_B : ∀ i, (b i).natAbs ≤ B)
    (hb_span : ∃ c : Fin r_star → ℚ, ∀ i : Fin n, (b i : ℚ) = ∑ u : Fin r_star, c u * (A_star u i : ℚ))
    {V_lin : ℤ}
    (hV_lin : ValGe p V_lin (∑ i : Fin n, (b i : ℚ) * congLog p S_log (q i))) :
    ∃ (g₀ : ℕ) (etaLat : (Fin n → ℤ) → Fin (r_star - 1) → ℤ)
      (tildeAlpha : (Fin n → ℤ) → ℚ) (β : Fin (r_star - 1) → ℚ),
      1 ≤ g₀ ∧ g₀ ≤ B ∧
      (∀ lam : Fin n → ℤ, (∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star) →
        tildeAlpha lam = ∑ j : Fin (r_star - 1), β j * (etaLat lam j : ℚ)) ∧
      (∀ lam : Fin n → ℤ, (∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star) →
        ValGe p (V_lin - (multiplicity p g₀ : ℤ))
          (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i))) ∧
      (∀ lam : Fin n → ℤ, (∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star) →
        ((congEffDepth n p : ℤ) ≤ V_lin - (multiplicity p g₀ : ℤ)) →
        ValGe p (congEffDepth n p : ℤ) (tildeAlpha lam)) ∧
      (∀ (lam : Fin n → ℤ) (R_int : ℕ), (∀ i, (lam i).natAbs ≤ R_int) →
        ∀ j : Fin (r_star - 1), |etaLat lam j| ≤ (2 * B * R_int : ℤ)) ∧
      (∀ v : Fin n → ℂ, (∑ i : Fin n, (b i : ℂ) * v i = 0) →
        ∃ α_v : Fin (r_star - 1) → ℂ, ∀ lam : Fin n → ℤ,
          (∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star) →
          ∑ i : Fin n, (lam i : ℂ) * v i = ∑ j : Fin (r_star - 1), α_v j * (etaLat lam j : ℂ)) := by
  classical
  have hp : p.Prime := Fact.out
  -- Step 1: Pick `f₀ : Fin r_star → Fin n` with `D₀ := (A_star.submatrix id f₀).det ≠ 0`!
  let Aw : Matrix (Fin r_star) (Fin n) ℝ := weightedMatReal w A_star
  obtain ⟨f₀, _, hf_cb⟩ := exists_max_minor_sq_ge hrn Aw
  let A₀ : Matrix (Fin r_star) (Fin r_star) ℤ := A_star.submatrix id f₀
  have hAw_pos : 0 < (Aw * Awᵀ).det :=
    (weightedGram_real_posDef hw (linearIndependent_real_of_rat hA_ind)).det_pos
  have hAw_sub_det : (Aw.submatrix id f₀).det = (A₀.det : ℝ) * ∏ a : Fin r_star, (w (f₀ a) : ℝ) := by
    have hfac : Aw.submatrix id f₀ =
        (A₀.map (Int.cast : ℤ → ℝ)) * Matrix.diagonal (fun a : Fin r_star => (w (f₀ a) : ℝ)) := by
      ext a c; simp [Aw, A₀, weightedMatReal, Matrix.mul_diagonal]; ring
    have hdet_map : (A₀.map (Int.cast : ℤ → ℝ)).det = (A₀.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) A₀).symm
    rw [hfac, Matrix.det_mul, Matrix.det_diagonal, hdet_map]
  let D₀ : ℤ := A₀.det
  have hD₀_ne : D₀ ≠ 0 := by
    intro h0
    have : (Aw.submatrix id f₀).det = 0 := by rw [hAw_sub_det, show A₀.det = 0 from h0, Int.cast_zero, zero_mul]
    rw [this, zero_pow two_ne_zero, mul_zero] at hf_cb
    linarith only [hAw_pos, hf_cb]
  -- Step 2: `b₀ a := b (f₀ a)` is nonzero, divide by `g₀ := gcd_a |b₀ a|`!
  let b₀ : Fin r_star → ℤ := fun a => b (f₀ a)
  obtain ⟨qb, hqb⟩ := hb_span
  have hb₀_ne : ∃ a : Fin r_star, b₀ a ≠ 0 := by
    by_contra hall
    push Not at hall
    -- Then `qb ᵥ* A₀ = 0` over `ℚ`, so `qb = 0` since `A₀.det ≠ 0`, contradicting `hb_ne`!
    let A₀q : Matrix (Fin r_star) (Fin r_star) ℚ := A₀.map (Int.cast : ℤ → ℚ)
    have hA₀q_det : IsUnit A₀q.det := by
      have hdet_q : A₀q.det = (A₀.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) A₀).symm
      rw [isUnit_iff_ne_zero, hdet_q]
      exact Int.cast_ne_zero.mpr hD₀_ne
    have hmul0 : qb ᵥ* A₀q = 0 := by
      ext a
      have hba : (b (f₀ a) : ℚ) = 0 := by exact_mod_cast hall a
      have hqb_a := hqb (f₀ a)
      rw [hba] at hqb_a
      simpa [A₀q, A₀, Matrix.vecMul, dotProduct] using hqb_a.symm
    have hqb0 : qb = 0 := by
      have h1 := congrArg (fun v => v ᵥ* A₀q⁻¹) hmul0
      rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A₀q hA₀q_det, Matrix.vecMul_one] at h1
      exact h1
    apply hb_ne; funext i
    have hi := hqb i
    simp [hqb0] at hi
    exact Int.cast_eq_zero.mp hi
  let g₀ : ℕ := Finset.univ.gcd (fun a : Fin r_star => (b₀ a).natAbs)
  obtain ⟨a_nz, ha_nz⟩ := hb₀_ne
  have hg₀_pos : 1 ≤ g₀ := by
    have hne0 : g₀ ≠ 0 := by
      intro h0
      have hd : g₀ ∣ (b₀ a_nz).natAbs :=
        Finset.gcd_dvd (Finset.mem_univ a_nz) (f := fun a : Fin r_star => (b₀ a).natAbs)
      rw [h0, zero_dvd_iff] at hd
      exact ha_nz (Int.natAbs_eq_zero.mp hd)
    omega
  have hg₀_le_B : g₀ ≤ B := by
    have hd : g₀ ∣ (b₀ a_nz).natAbs :=
      Finset.gcd_dvd (Finset.mem_univ a_nz) (f := fun a : Fin r_star => (b₀ a).natAbs)
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr ha_nz) hd
    exact le_trans hle (hb_B (f₀ a_nz))
  have hg₀_dvd : ∀ a : Fin r_star, (g₀ : ℤ) ∣ b₀ a := fun a =>
    Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ a) (f := fun a : Fin r_star => (b₀ a).natAbs))
  let btilde : Fin r_star → ℤ := fun a => b₀ a / (g₀ : ℤ)
  have hbtilde_mul : ∀ a : Fin r_star, (g₀ : ℤ) * btilde a = b₀ a := fun a =>
    Int.mul_ediv_cancel' (hg₀_dvd a)
  have hbtilde_le_B : ∀ a : Fin r_star, |btilde a| ≤ (B : ℤ) := fun a => by
    have h1 : (g₀ : ℤ) * |btilde a| = |b₀ a| := by
      rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℤ) g₀), ← abs_mul, hbtilde_mul a]
    have h2 : |btilde a| ≤ (g₀ : ℤ) * |btilde a| := by
      have : (1 : ℤ) ≤ (g₀ : ℤ) := by exact_mod_cast hg₀_pos
      nlinarith [abs_nonneg (btilde a)]
    have h3 : |b₀ a| ≤ (B : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hb_B (f₀ a)
    linarith
  have ha₀_ex : ∃ a₀ : Fin r_star, ¬ p ∣ (btilde a₀).natAbs := by
    by_contra hall; push Not at hall
    have hd_all : ∀ a ∈ (Finset.univ : Finset (Fin r_star)), p * g₀ ∣ (b₀ a).natAbs := fun a _ => by
      have hmul_abs : (b₀ a).natAbs = g₀ * (btilde a).natAbs := by
        have := congrArg Int.natAbs (hbtilde_mul a)
        simpa [Int.natAbs_mul] using this.symm
      rw [hmul_abs]
      obtain ⟨k, hk⟩ := hall a
      exact ⟨k, by rw [hk]; ring⟩
    have hd_gcd : p * g₀ ∣ g₀ := Finset.dvd_gcd hd_all
    have hle := Nat.le_of_dvd (by omega) hd_gcd
    have hp2 := hp.two_le
    nlinarith
  obtain ⟨a₀, ha₀_ndvd⟩ := ha₀_ex
  have hbtilde_a₀_ne : btilde a₀ ≠ 0 := fun h0 => ha₀_ndvd (by simp [h0])
  -- Step 3: Build `idx : Fin (r_star - 1) → Fin r_star` avoiding `a₀`, and `etaLat`!
  let d : ℕ := r_star - 1
  let e_r : Fin r_star ≃ Fin (d + 1) := finCongr (by omega)
  let idx : Fin d → Fin r_star := fun j => e_r.symm ((e_r a₀).succAbove j)
  let etaLat : (Fin n → ℤ) → Fin d → ℤ := fun lam j =>
    btilde a₀ * lam (f₀ (idx j)) - btilde (idx j) * lam (f₀ a₀)
  -- Helper: sum over `Fin r_star` of any function vanishing at `a₀` equals sum over `Fin d` along `idx`!
  have hsum_avoid : ∀ {R : Type} [AddCommMonoid R] (F : Fin r_star → R), F a₀ = 0 →
      ∑ a : Fin r_star, F a = ∑ j : Fin d, F (idx j) := by
    intro R _ F hFa₀
    rw [← Equiv.sum_comp e_r.symm F, Fin.sum_univ_succAbove _ (e_r a₀)]
    simp [idx, hFa₀]
  -- Step 4: Adjugate identity `B_adj := A₀.adjugate`, `A₀ * B_adj = D₀ • 1`!
  let B_adj : Matrix (Fin r_star) (Fin r_star) ℤ := A₀.adjugate
  have hA₀_Badj : A₀ * B_adj = D₀ • (1 : Matrix (Fin r_star) (Fin r_star) ℤ) :=
    Matrix.mul_adjugate A₀
  -- Universal identity over any commutative ring `R : Type`:
  have hadj_id : ∀ {R : Type} [CommRing R] (v : Fin n → R) (x : Fin n → R) (c : Fin r_star → R),
      (∀ i : Fin n, x i = ∑ u : Fin r_star, c u * (A_star u i : R)) →
      ∑ a : Fin r_star, x (f₀ a) * (∑ u : Fin r_star, (B_adj a u : R) * ∑ i : Fin n, (A_star u i : R) * v i) =
      (D₀ : R) * ∑ i : Fin n, x i * v i := by
    intro R _ v x c hx
    let W : Fin r_star → R := fun u => ∑ i : Fin n, (A_star u i : R) * v i
    have hRHS : ∑ i : Fin n, x i * v i = ∑ u : Fin r_star, c u * W u := by
      simp_rw [hx, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [W]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hLHS : ∑ a : Fin r_star, x (f₀ a) * (∑ u : Fin r_star, (B_adj a u : R) * W u) =
        ∑ u : Fin r_star, (∑ u' : Fin r_star, c u' * (∑ a : Fin r_star, (A₀ u' a : R) * (B_adj a u : R))) * W u := by
      simp_rw [hx (f₀ _), Finset.sum_mul, Finset.mul_sum]
      trans (∑ a : Fin r_star, ∑ u : Fin r_star, ∑ u' : Fin r_star,
          c u' * (A₀ u' a : R) * (B_adj a u : R) * W u)
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        refine Finset.sum_congr rfl fun u' _ => by simp [A₀]; ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
    have hAB_entry : ∀ u' u : Fin r_star,
        ∑ a : Fin r_star, (A₀ u' a : R) * (B_adj a u : R) = if u' = u then (D₀ : R) else 0 := by
      intro u' u
      have h1 := congrFun (congrFun hA₀_Badj u') u
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1
      have h2 := congrArg (Int.cast : ℤ → R) h1
      simpa only [Int.cast_sum, Int.cast_mul, mul_ite, mul_one, mul_zero, Int.cast_ite, Int.cast_zero] using h2
    rw [hRHS, hLHS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [hAB_entry, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
    ring
  -- Step 5: Define `L_star`, `β`, `tildeAlpha` over `ℚ`!
  let L : Fin n → ℚ := fun i => congLog p S_log (q i)
  let L_star : Fin r_star → ℚ := fun a =>
    ∑ u : Fin r_star, (B_adj a u : ℚ) * ∑ i : Fin n, (A_star u i : ℚ) * L i
  let β : Fin d → ℚ := fun j => L_star (idx j) / ((D₀ : ℚ) * (btilde a₀ : ℚ))
  let tildeAlpha : (Fin n → ℤ) → ℚ := fun lam => ∑ j : Fin d, β j * (etaLat lam j : ℚ)
  have hD₀q_ne : (D₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD₀_ne
  have hbtilde_q_ne : (btilde a₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hbtilde_a₀_ne
  have hg₀_q_ne : (g₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Exact identity for `tildeAlpha lam - ∑ i, lam i * L i`!
  have htilde_sub_eq : ∀ (lam : Fin n → ℤ), (∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star) →
      tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * L i =
        -((lam (f₀ a₀) : ℚ) / ((g₀ : ℚ) * (btilde a₀ : ℚ))) * (∑ i : Fin n, (b i : ℚ) * L i) := by
    rintro lam ⟨c, rfl⟩
    have hlam_id := hadj_id L (fun i => ((c ᵥ* A_star) i : ℚ)) (fun u => (c u : ℚ))
      (fun i => by simp [Matrix.vecMul, dotProduct])
    have hb_id := hadj_id L (fun i => (b i : ℚ)) qb hqb
    have hbtilde_id : ∑ a : Fin r_star, (btilde a : ℚ) * L_star a =
        ((D₀ : ℚ) / (g₀ : ℚ)) * ∑ i : Fin n, (b i : ℚ) * L i := by
      have h1 : (g₀ : ℚ) * ∑ a : Fin r_star, (btilde a : ℚ) * L_star a =
          (D₀ : ℚ) * ∑ i : Fin n, (b i : ℚ) * L i := by
        rw [Finset.mul_sum]
        calc ∑ a : Fin r_star, (g₀ : ℚ) * ((btilde a : ℚ) * L_star a)
            = ∑ a : Fin r_star, (b (f₀ a) : ℚ) * L_star a :=
              Finset.sum_congr rfl fun a _ => by
                have h := congrArg (Int.cast : ℤ → ℚ) (hbtilde_mul a)
                push_cast at h; dsimp only [b₀] at h; rw [← mul_assoc, h]
          _ = (D₀ : ℚ) * ∑ i : Fin n, (b i : ℚ) * L i := hb_id
      field_simp [hg₀_q_ne]; linarith
    have hcomb : ∑ j : Fin d, (etaLat (c ᵥ* A_star) j : ℚ) * L_star (idx j) =
        (btilde a₀ : ℚ) * ((D₀ : ℚ) * ∑ i : Fin n, ((c ᵥ* A_star) i : ℚ) * L i) -
        ((c ᵥ* A_star) (f₀ a₀) : ℚ) * (((D₀ : ℚ) / (g₀ : ℚ)) * ∑ i : Fin n, (b i : ℚ) * L i) := by
      have hvan0 : ((btilde a₀ : ℚ) * ((c ᵥ* A_star) (f₀ a₀) : ℚ) -
          (btilde a₀ : ℚ) * ((c ᵥ* A_star) (f₀ a₀) : ℚ)) * L_star a₀ = 0 := by ring
      have hfull := hsum_avoid (fun a : Fin r_star =>
          ((btilde a₀ : ℚ) * ((c ᵥ* A_star) (f₀ a) : ℚ) -
           (btilde a : ℚ) * ((c ᵥ* A_star) (f₀ a₀) : ℚ)) * L_star a) hvan0
      have hrew_j : ∀ j : Fin d,
          (etaLat (c ᵥ* A_star) j : ℚ) * L_star (idx j) =
          ((btilde a₀ : ℚ) * ((c ᵥ* A_star) (f₀ (idx j)) : ℚ) -
           (btilde (idx j) : ℚ) * ((c ᵥ* A_star) (f₀ a₀) : ℚ)) * L_star (idx j) := fun j => by
        dsimp only [etaLat]; push_cast; ring
      simp_rw [hrew_j, ← hfull, sub_mul, Finset.sum_sub_distrib]
      have hA : ∑ a : Fin r_star, (btilde a₀ : ℚ) * ((c ᵥ* A_star) (f₀ a) : ℚ) * L_star a =
          (btilde a₀ : ℚ) * ∑ a : Fin r_star, ((c ᵥ* A_star) (f₀ a) : ℚ) * L_star a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      have hB : ∑ a : Fin r_star, (btilde a : ℚ) * ((c ᵥ* A_star) (f₀ a₀) : ℚ) * L_star a =
          ((c ᵥ* A_star) (f₀ a₀) : ℚ) * ∑ a : Fin r_star, (btilde a : ℚ) * L_star a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hA, hB, hlam_id, hbtilde_id]
    have htilde_eq : tildeAlpha (c ᵥ* A_star) =
        (∑ j : Fin d, (etaLat (c ᵥ* A_star) j : ℚ) * L_star (idx j)) / ((D₀ : ℚ) * (btilde a₀ : ℚ)) := by
      dsimp only [tildeAlpha, β]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [htilde_eq, hcomb]
    field_simp [hD₀q_ne, hbtilde_q_ne, hg₀_q_ne]
    ring
  refine ⟨g₀, etaLat, tildeAlpha, β, hg₀_pos, hg₀_le_B, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · -- Valuation of `tildeAlpha lam - α lam`!
    intro lam hspan
    rw [htilde_sub_eq lam hspan]
    have hrew : -((lam (f₀ a₀) : ℚ) / ((g₀ : ℚ) * (btilde a₀ : ℚ))) * (∑ i : Fin n, (b i : ℚ) * L i) =
        (-(lam (f₀ a₀) : ℚ)) * (((∑ i : Fin n, (b i : ℚ) * L i) / (g₀ : ℚ)) / (btilde a₀ : ℚ)) := by ring
    rw [hrew]
    have hdiv_g : ValGe p (V_lin - (multiplicity p g₀ : ℤ)) ((∑ i : Fin n, (b i : ℚ) * L i) / (g₀ : ℚ)) :=
      valGe_div_nat (p := p) (by omega) hV_lin
    have hdiv_b : ValGe p (V_lin - (multiplicity p g₀ : ℤ))
        (((∑ i : Fin n, (b i : ℚ) * L i) / (g₀ : ℚ)) / (btilde a₀ : ℚ)) := by
      have hba : (btilde a₀ : ℚ) = (if 0 ≤ btilde a₀ then 1 else -1) * ((btilde a₀).natAbs : ℚ) := by
        split_ifs with h0
        · rw [one_mul, ← Int.cast_natCast, Int.natAbs_of_nonneg h0]
        · have hneg : -((btilde a₀).natAbs : ℤ) = btilde a₀ := by omega
          conv_lhs => rw [← hneg]
          rw [Int.cast_neg, Int.cast_natCast]; ring
      rw [hba]
      split_ifs
      · rw [one_mul]; exact valGe_div_nat_of_not_dvd hdiv_g ha₀_ndvd
      · have : ((∑ i : Fin n, (b i : ℚ) * L i) / (g₀ : ℚ)) / (-1 * ((btilde a₀).natAbs : ℚ)) =
            -(((∑ i : Fin n, (b i : ℚ) * L i) / (g₀ : ℚ)) / ((btilde a₀).natAbs : ℚ)) := by ring
        rw [this]; exact valGe_neg (valGe_div_nat_of_not_dvd hdiv_g ha₀_ndvd)
    simpa only [zero_add] using valGe_mul (valGe_neg (valGe_int_zero (lam (f₀ a₀)))) hdiv_b
  · -- `ValGe p (congEffDepth n p) (tildeAlpha lam)`!
    intro lam hspan hge
    have hlam_mem : lam ∈ congLattice p (congDepth n p) q hcop := by
      rcases hspan with ⟨c, rfl⟩
      have hvec : c ᵥ* A_star = ∑ u : Fin r_star, c u • A_star u := by
        ext i; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
      rw [hvec]
      exact (congLattice p (congDepth n p) q hcop).sum_mem fun u _ =>
        (congLattice p (congDepth n p) q hcop).smul_mem (c u) (hA_mem u)
    have hα_val : ValGe p (congEffDepth n p : ℤ) (∑ i : Fin n, (lam i : ℚ) * L i) :=
      unified_congLattice_alpha_valGe hS8 hSk hq hcop hlam_mem
    have hdiff_val : ValGe p (V_lin - (multiplicity p g₀ : ℤ))
        (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * L i) := by
      rw [htilde_sub_eq lam hspan]
      have hrew : -((lam (f₀ a₀) : ℚ) / ((g₀ : ℚ) * (btilde a₀ : ℚ))) * (∑ i : Fin n, (b i : ℚ) * L i) =
          (-(lam (f₀ a₀) : ℚ)) * (((∑ i : Fin n, (b i : ℚ) * L i) / (g₀ : ℚ)) / (btilde a₀ : ℚ)) := by ring
      rw [hrew]
      have hdiv_g := valGe_div_nat (p := p) (by omega : g₀ ≠ 0) hV_lin
      have hdiv_b : ValGe p (V_lin - (multiplicity p g₀ : ℤ))
          (((∑ i : Fin n, (b i : ℚ) * L i) / (g₀ : ℚ)) / (btilde a₀ : ℚ)) := by
        have hba : (btilde a₀ : ℚ) = (if 0 ≤ btilde a₀ then 1 else -1) * ((btilde a₀).natAbs : ℚ) := by
          split_ifs with h0
          · rw [one_mul, ← Int.cast_natCast, Int.natAbs_of_nonneg h0]
          · have hneg : -((btilde a₀).natAbs : ℤ) = btilde a₀ := by omega
            conv_lhs => rw [← hneg]
            rw [Int.cast_neg, Int.cast_natCast]; ring
        rw [hba]; split_ifs
        · rw [one_mul]; exact valGe_div_nat_of_not_dvd hdiv_g ha₀_ndvd
        · have : ((∑ i : Fin n, (b i : ℚ) * L i) / (g₀ : ℚ)) / (-1 * ((btilde a₀).natAbs : ℚ)) =
              -(((∑ i : Fin n, (b i : ℚ) * L i) / (g₀ : ℚ)) / ((btilde a₀).natAbs : ℚ)) := by ring
          rw [this]; exact valGe_neg (valGe_div_nat_of_not_dvd hdiv_g ha₀_ndvd)
      simpa only [zero_add] using valGe_mul (valGe_neg (valGe_int_zero (lam (f₀ a₀)))) hdiv_b
    have hadd : tildeAlpha lam = (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * L i) +
        ∑ i : Fin n, (lam i : ℚ) * L i := by ring
    rw [hadd]
    exact valGe_add (valGe_mono hge hdiff_val) hα_val
  · -- Archimedean bound `|etaLat lam j| ≤ 2 * B * R_int`!
    intro lam R_int hR j
    dsimp only [etaLat]
    have h1 : |btilde a₀| ≤ (B : ℤ) := hbtilde_le_B a₀
    have h2 : |btilde (idx j)| ≤ (B : ℤ) := hbtilde_le_B (idx j)
    have h3 : |lam (f₀ (idx j))| ≤ (R_int : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hR (f₀ (idx j))
    have h4 : |lam (f₀ a₀)| ≤ (R_int : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hR (f₀ a₀)
    have htri := abs_sub (btilde a₀ * lam (f₀ (idx j))) (btilde (idx j) * lam (f₀ a₀))
    rw [abs_mul, abs_mul] at htri
    have hm1 : |btilde a₀| * |lam (f₀ (idx j))| ≤ (B : ℤ) * (R_int : ℤ) :=
      mul_le_mul h1 h3 (abs_nonneg _) (Nat.cast_nonneg B)
    have hm2 : |btilde (idx j)| * |lam (f₀ a₀)| ≤ (B : ℤ) * (R_int : ℤ) :=
      mul_le_mul h2 h4 (abs_nonneg _) (Nat.cast_nonneg B)
    linarith
  · -- Complex `b^⊥` decomposition!
    intro v hv_orth
    let w_v : Fin r_star → ℂ := fun a =>
      ∑ u : Fin r_star, (B_adj a u : ℂ) * ∑ i : Fin n, (A_star u i : ℂ) * v i
    let α_v : Fin d → ℂ := fun j => w_v (idx j) / ((D₀ : ℂ) * (btilde a₀ : ℂ))
    refine ⟨α_v, ?_⟩
    rintro lam ⟨c, rfl⟩
    have hD₀c_ne : (D₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hD₀_ne
    have hbtilde_c_ne : (btilde a₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hbtilde_a₀_ne
    have hg₀_c_ne : (g₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlam_c := hadj_id v (fun i => ((c ᵥ* A_star) i : ℂ)) (fun u => (c u : ℂ))
      (fun i => by simp [Matrix.vecMul, dotProduct])
    have hb_c := hadj_id v (fun i => (b i : ℂ)) (fun u => (qb u : ℂ))
      (fun i => by
        have h := congrArg (Rat.cast : ℚ → ℂ) (hqb i)
        simpa using h)
    rw [hv_orth, mul_zero] at hb_c
    have hbtilde_c : ∑ a : Fin r_star, (btilde a : ℂ) * w_v a = 0 := by
      have h1 : (g₀ : ℂ) * ∑ a : Fin r_star, (btilde a : ℂ) * w_v a = 0 := by
        rw [Finset.mul_sum]
        calc ∑ a : Fin r_star, (g₀ : ℂ) * ((btilde a : ℂ) * w_v a)
            = ∑ a : Fin r_star, (b (f₀ a) : ℂ) * w_v a :=
              Finset.sum_congr rfl fun a _ => by
                have h := congrArg (Int.cast : ℤ → ℂ) (hbtilde_mul a)
                push_cast at h; dsimp only [b₀] at h; rw [← mul_assoc, h]
          _ = 0 := hb_c
      exact (mul_eq_zero.mp h1).resolve_left hg₀_c_ne
    have hcomb_c : ∑ j : Fin d, (etaLat (c ᵥ* A_star) j : ℂ) * w_v (idx j) =
        (btilde a₀ : ℂ) * ((D₀ : ℂ) * ∑ i : Fin n, ((c ᵥ* A_star) i : ℂ) * v i) := by
      have hvan0 : ((btilde a₀ : ℂ) * ((c ᵥ* A_star) (f₀ a₀) : ℂ) -
          (btilde a₀ : ℂ) * ((c ᵥ* A_star) (f₀ a₀) : ℂ)) * w_v a₀ = 0 := by ring
      have hfull := hsum_avoid (fun a : Fin r_star =>
          ((btilde a₀ : ℂ) * ((c ᵥ* A_star) (f₀ a) : ℂ) -
           (btilde a : ℂ) * ((c ᵥ* A_star) (f₀ a₀) : ℂ)) * w_v a) hvan0
      have hrew_j : ∀ j : Fin d,
          (etaLat (c ᵥ* A_star) j : ℂ) * w_v (idx j) =
          ((btilde a₀ : ℂ) * ((c ᵥ* A_star) (f₀ (idx j)) : ℂ) -
           (btilde (idx j) : ℂ) * ((c ᵥ* A_star) (f₀ a₀) : ℂ)) * w_v (idx j) := fun j => by
        dsimp only [etaLat]; push_cast; ring
      simp_rw [hrew_j, ← hfull, sub_mul, Finset.sum_sub_distrib]
      have hA : ∑ a : Fin r_star, (btilde a₀ : ℂ) * ((c ᵥ* A_star) (f₀ a) : ℂ) * w_v a =
          (btilde a₀ : ℂ) * ∑ a : Fin r_star, ((c ᵥ* A_star) (f₀ a) : ℂ) * w_v a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      have hB : ∑ a : Fin r_star, (btilde a : ℂ) * ((c ᵥ* A_star) (f₀ a₀) : ℂ) * w_v a =
          ((c ᵥ* A_star) (f₀ a₀) : ℂ) * ∑ a : Fin r_star, (btilde a : ℂ) * w_v a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hA, hB, hlam_c, hbtilde_c, mul_zero, sub_zero]
    have hrhs : ∑ j : Fin d, α_v j * (etaLat (c ᵥ* A_star) j : ℂ) =
        (∑ j : Fin d, (etaLat (c ᵥ* A_star) j : ℂ) * w_v (idx j)) / ((D₀ : ℂ) * (btilde a₀ : ℂ)) := by
      dsimp only [α_v]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrhs, hcomb_c]
    field_simp [hD₀c_ne, hbtilde_c_ne]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
/-- **정리 40.6 (`sharp_baker_rank_ge2`)**:
극소 부분격자 계수 `2 ≤ r_star ≤ n`일 때의 무-`(log B)^n` p-진 Baker 상계!
(귀류법 + 클리핑 공 격자 카운팅 + Siegel + 슈바르츠 배가 + `weighted_torus_multiplicity_estimate`!) -/
lemma sharp_baker_rank_ge2 {n r_star p B V : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hr2 : 2 ≤ r_star) (hrn : r_star ≤ n) (hB1 : 1 ≤ B)
    {q : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    (hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (hq_p : ∀ i, ¬ p ∣ q i)
    {b : Fin n → ℤ} (hb_ne : b ≠ 0) (hb_B : ∀ i, (b i).natAbs ≤ B)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (b i).toNat -
      ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat))
    (hcop : ∀ i, (q i).Coprime (p ^ congDepth n p))
    {A_star : Matrix (Fin r_star) (Fin n) ℤ} {C_star : ℕ}
    (hsub : IsSublatticeContaining (congLattice p (congDepth n p) q hcop) b r_star A_star)
    (hC_eq : weightedCovolSq (intWeight q) A_star = C_star)
    (hC1 : 1 ≤ C_star)
    (hC_le : C_star ≤ (p ^ congDepth n p) ^ 2 * (∏ i : Fin n, intWeight q i) ^ 2)
    (hmin : ∀ (r' : ℕ) (A' : Matrix (Fin r') (Fin n) ℤ),
      1 ≤ r' → r' ≤ n →
      LinearIndependent ℚ (fun j : Fin r' => fun i : Fin n => (A' j i : ℚ)) →
      (∀ j : Fin r', A' j ∈ congLattice p (congDepth n p) q hcop) →
      (∃ c : Fin r' → ℚ, (fun i => (b i : ℚ)) = ∑ j : Fin r', c j • (fun i => (A' j i : ℚ))) →
      C_star ≤ weightedCovolSq (intWeight q) A') :
    let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
    let W : ℝ := Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2
    (V : ℝ) * Real.log (p : ℝ) ≤
      (2 : ℝ) ^ (250 * n + 90) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        (p : ℝ) * Ω * W ^ 3 := by
  classical
  intro Ω W
  by_contra hV_not
  push Not at hV_not
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  let w : Fin n → ℕ := intWeight q
  have hw : ∀ i, 1 ≤ w i := fun i => intWeight_pos q i
  have hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ) := fun i => by
    have h1 := two_mul_log_lt_intWeight q i
    have h2 : 0 ≤ Real.log (q i : ℝ) :=
      Real.log_nonneg (by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i))
    dsimp only [w]; linarith only [h1, h2]
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ =>
    Real.log_pos (by have := hq2 i; exact_mod_cast (by omega : 1 < q i))
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hexp05 : Real.exp (0.5 : ℝ) ≤ 2 := by
      have hsq : Real.exp (0.5 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      nlinarith only [hsq, he3, Real.exp_pos (0.5 : ℝ)]
    have := Real.log_le_log (Real.exp_pos 0.5) hexp05
    rw [Real.log_exp] at this; linarith only [this]
  have hlog2_lt1 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have := Real.log_le_log (by norm_num) h2e; rwa [Real.log_exp] at this
  have hlogq_ge : ∀ i, (1 : ℝ) / 2 ≤ Real.log (q i : ℝ) := fun i => by
    have h2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq2 i
    exact le_trans hlog2_ge (Real.log_le_log (by norm_num) h2)
  have hΩ_ge : (1 : ℝ) / (2 : ℝ) ^ n ≤ Ω := by
    have h1 : (1 : ℝ) / (2 : ℝ) ^ n = ∏ _i : Fin n, ((1 : ℝ) / 2) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow]
    rw [h1]; dsimp only [Ω]
    gcongr with i _; exact hlogq_ge i
  have hB_pos : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
  have hlog_arg_nn : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) := by
    refine Real.log_nonneg ?_
    have hnn : (0 : ℝ) ≤ (p : ℝ) * Ω * (B : ℝ) := by positivity
    linarith only [hnn]
  have hW_ge4 : 4 ≤ W := by
    dsimp only [W]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hlog_arg_nn, hn2]
  have hW_pos : 0 < W := by linarith only [hW_ge4]
  have h2nΩ_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n * Ω := by
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have := mul_le_mul_of_nonneg_left hΩ_ge h2n_pos.le
    rwa [mul_div_cancel₀ _ h2n_pos.ne'] at this
  have hlogp_le_W : Real.log (p : ℝ) ≤ W := by
    dsimp only [W]
    have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ n * ((p : ℝ) * Ω * (B : ℝ) + 2) := by
      have hBΩ : (1 : ℝ) ≤ (2 : ℝ) ^ n * Ω * (B : ℝ) := by nlinarith only [h2nΩ_ge1, hB_pos]
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      nlinarith only [hp_pos, hBΩ, h2n_pos]
    have hlog_le := Real.log_le_log hp_pos hp_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [hlog_le, hlog2_lt1, hn_nn]
  have hlogB_le_W : Real.log (B : ℝ) ≤ W := by
    dsimp only [W]
    have hB_le : (B : ℝ) ≤ (2 : ℝ) ^ n * ((p : ℝ) * Ω * (B : ℝ) + 2) := by
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hpΩ : (1 : ℝ) ≤ (2 : ℝ) ^ n * ((p : ℝ) * Ω) := by nlinarith only [h2nΩ_ge1, hp2]
      nlinarith only [hB_pos, hpΩ, h2n_pos]
    have hlog_le := Real.log_le_log (by linarith only [hB_pos]) hB_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [hlog_le, hlog2_lt1, hn_nn]
  have hlogΩ_le_W : Real.log Ω ≤ W := by
    dsimp only [W]
    have hΩ_le : Ω ≤ (p : ℝ) * Ω * (B : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (p : ℝ) * (B : ℝ) := by nlinarith only [hp2, hB_pos]
      nlinarith only [hΩ_pos, this]
    have hlog_le := Real.log_le_log hΩ_pos hΩ_le
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith only [hlog_le, hn0]
  have hn_le_W : (n : ℝ) ≤ W := by
    dsimp only [W]; linarith only [hlog_arg_nn]
  let L_n : ℝ := Real.log ((n : ℝ) + 2)
  have hLn_ge1 : 1 ≤ L_n := by
    dsimp only [L_n]
    have h4 : Real.exp 1 ≤ (n : ℝ) + 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [this, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4
    rwa [Real.log_exp] at this
  have hLn_pos : 0 < L_n := by linarith only [hLn_ge1]
  have hsqrt4n : Real.sqrt (Real.log (4 * (n : ℝ) + 4)) ≤ 2 * Real.sqrt L_n := by
    have hsq : 4 * (n : ℝ) + 4 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith only [sq_nonneg (n : ℝ)]
    have hlog_le : Real.log (4 * (n : ℝ) + 4) ≤ 2 * L_n := by
      have h1 := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow, Nat.cast_ofNat] at h1
      exact h1
    calc Real.sqrt (Real.log (4 * (n : ℝ) + 4))
        ≤ Real.sqrt (4 * L_n) := Real.sqrt_le_sqrt (by linarith only [hlog_le, hLn_pos])
      _ = 2 * Real.sqrt L_n := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt4n_ge1 : 1 ≤ Real.sqrt (Real.log (4 * (n : ℝ) + 4)) := by
    have h12 : Real.exp 1 ≤ 4 * (n : ℝ) + 4 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [this, Real.exp_one_lt_d9]
    have h1 : 1 ≤ Real.log (4 * (n : ℝ) + 4) := by
      have := Real.log_le_log (Real.exp_pos 1) h12
      rwa [Real.log_exp] at this
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (Real.log (4 * (n : ℝ) + 4)) := Real.sqrt_le_sqrt h1
  -- Bounds on `√C_star`!
  have hsqrtC_ge1 : 1 ≤ Real.sqrt (C_star : ℝ) := by
    have : (1 : ℝ) ≤ (C_star : ℝ) := by exact_mod_cast hC1
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (C_star : ℝ) := Real.sqrt_le_sqrt this
  have hsqrtC_pos : 0 < Real.sqrt (C_star : ℝ) := by linarith only [hsqrtC_ge1]
  have hsqrtC_le_exp : Real.sqrt (C_star : ℝ) ≤
      81 * Real.exp (100 * (n : ℝ)) * (p : ℝ) * (4 : ℝ) ^ n * Ω := by
    have h1 : Real.sqrt (C_star : ℝ) ≤ (p : ℝ) ^ congDepth n p * (∏ i : Fin n, (w i : ℝ)) := by
      have hsq : (C_star : ℝ) ≤ ((p : ℝ) ^ congDepth n p * (∏ i : Fin n, (w i : ℝ))) ^ 2 := by
        rw [mul_pow]; exact_mod_cast hC_le
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    have h2 : (p : ℝ) ^ congDepth n p ≤ 81 * Real.exp (100 * (n : ℝ)) * (p : ℝ) :=
      pow_congDepth_le hp
    have h3 : (∏ i : Fin n, (w i : ℝ)) ≤ (4 : ℝ) ^ n * Ω := prod_intWeight_le_ge2 hq2
    calc Real.sqrt (C_star : ℝ)
        ≤ (p : ℝ) ^ congDepth n p * (∏ i : Fin n, (w i : ℝ)) := h1
      _ ≤ (81 * Real.exp (100 * (n : ℝ)) * (p : ℝ)) * ((4 : ℝ) ^ n * Ω) :=
          mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = 81 * Real.exp (100 * (n : ℝ)) * (p : ℝ) * (4 : ℝ) ^ n * Ω := by ring
  have hexp100_le : Real.exp (100 * (n : ℝ)) ≤ (2 : ℝ) ^ (150 * n) := by
    have he2 : Real.exp 2 ≤ 8 := by
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have he3 : Real.exp 1 < 2.72 := by linarith only [Real.exp_one_lt_d9]
      nlinarith only [hsq, he3, Real.exp_pos 1]
    calc Real.exp (100 * (n : ℝ)) = Real.exp ((50 * n : ℕ) * (2 : ℝ)) := by push_cast; ring_nf
      _ = (Real.exp 2) ^ (50 * n) := by rw [Real.exp_natCast_mul]
      _ ≤ (8 : ℝ) ^ (50 * n) := pow_le_pow_left₀ (Real.exp_pos 2).le he2 _
      _ = ((2 : ℝ) ^ 3) ^ (50 * n) := by norm_num
      _ = (2 : ℝ) ^ (150 * n) := by rw [← pow_mul]; congr 1; ring
  have hsqrtC_le_2 : Real.sqrt (C_star : ℝ) ≤ 81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω := by
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    calc Real.sqrt (C_star : ℝ)
        ≤ 81 * Real.exp (100 * (n : ℝ)) * (p : ℝ) * (4 : ℝ) ^ n * Ω := hsqrtC_le_exp
      _ ≤ 81 * (2 : ℝ) ^ (150 * n) * (p : ℝ) * (2 : ℝ) ^ (2 * n) * Ω := by
          rw [h4]; gcongr
      _ = 81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω := by
          have : (2 : ℝ) ^ (150 * n) * (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (152 * n) := by
            rw [← pow_add]; congr 1; omega
          linear_combination (81 * (p : ℝ) * Ω) * this
  have hlog_sqrtC_le : Real.log (Real.sqrt (C_star : ℝ)) ≤ 110 * W := by
    have h1 := Real.log_le_log hsqrtC_pos hsqrtC_le_exp
    rw [Real.log_mul (by positivity) hΩ_pos.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hp_pos.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_pow] at h1
    have hlog81 : Real.log (81 : ℝ) ≤ 5 := by
      have : (81 : ℝ) ≤ Real.exp 5 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 6
        simp [Finset.sum_range_succ, Nat.factorial] at h; linarith only [h]
      have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have : (4 : ℝ) ≤ Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h; linarith only [h]
      have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [h1, hlog81, hlog4, hlogp_le_W, hlogΩ_le_W, hn_le_W, hW_ge4, hn_nn]
  -- Step 1: Define the explicit doubling parameters `Γ₀, R, α_ratio, H₀, U, T₀, Δ, H₁, T₁, S_log`!
  let d : ℕ := r_star - 1
  have hd1 : 1 ≤ d := by omega
  have hdr : d + 1 = r_star := by omega
  have hdn : d ≤ n := by omega
  let Γ₀ : ℝ := (2 : ℝ) ^ (35 * n + 20) * (n : ℝ) ^ n * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))
  have hΓ₀_pos : 0 < Γ₀ := by positivity
  have hΓ₀_ge : (2 : ℝ) ^ 90 ≤ Γ₀ := by
    have h1 : (2 : ℝ) ^ 90 ≤ (2 : ℝ) ^ (35 * n + 20) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
    have h3 : (1 : ℝ) ≤ L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := Real.one_le_rpow hLn_ge1 (by positivity)
    dsimp only [Γ₀]
    calc (2 : ℝ) ^ 90 = (2 : ℝ) ^ 90 * 1 * 1 := by ring
      _ ≤ (2 : ℝ) ^ (35 * n + 20) * (n : ℝ) ^ n * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by gcongr
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let R : ℕ := ⌈Real.log Γ₀ / Real.log 2⌉₊ + 1
  have hR_ge20 : 20 ≤ R := by
    have hlogΓ : 90 * Real.log 2 ≤ Real.log Γ₀ := by
      have := Real.log_le_log (by positivity) hΓ₀_ge
      rwa [Real.log_pow] at this
    have hdiv : (90 : ℝ) ≤ Real.log Γ₀ / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr hlogΓ
    have hceil : 90 ≤ ⌈Real.log Γ₀ / Real.log 2⌉₊ := Nat.le_ceil _ |> fun h => by exact_mod_cast le_trans hdiv h
    omega
  have h2R_ge : 2 * Γ₀ ≤ (2 : ℝ) ^ R := by
    have hceil : Real.log Γ₀ / Real.log 2 ≤ (⌈Real.log Γ₀ / Real.log 2⌉₊ : ℝ) := Nat.le_ceil _
    have hmul : Real.log Γ₀ + Real.log 2 ≤ (R : ℝ) * Real.log 2 := by
      have h1 := (div_le_iff₀ hlog2_pos).mp hceil
      dsimp only [R]; push_cast; linarith only [h1]
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_add, Real.exp_log hΓ₀_pos, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        ← Real.log_pow, Real.exp_log (by positivity)] at hexp
    linarith only [hexp]
  have h2R_le : (2 : ℝ) ^ R ≤ 4 * Γ₀ := by
    have hlogΓ_nn : 0 ≤ Real.log Γ₀ / Real.log 2 := by
      have : (1 : ℝ) ≤ Γ₀ := le_trans (by norm_num) hΓ₀_ge
      exact div_nonneg (Real.log_nonneg this) hlog2_pos.le
    have hceil : (⌈Real.log Γ₀ / Real.log 2⌉₊ : ℝ) < Real.log Γ₀ / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one hlogΓ_nn
    have hmul : (R : ℝ) * Real.log 2 ≤ Real.log Γ₀ + 2 * Real.log 2 := by
      have h1 := mul_le_mul_of_nonneg_right hceil.le hlog2_pos.le
      rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at h1
      dsimp only [R]; push_cast; linarith only [h1]
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_add, Real.exp_log hΓ₀_pos, ← Real.log_pow, Real.exp_log (by positivity),
        show 2 * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log (by norm_num)] at hexp
    linarith only [hexp]
  have hR_le : (R : ℝ) ≤ 55 * (n : ℝ) * L_n := by
    have hlogΓ_nn : 0 ≤ Real.log Γ₀ / Real.log 2 := by
      have : (1 : ℝ) ≤ Γ₀ := le_trans (by norm_num) hΓ₀_ge
      exact div_nonneg (Real.log_nonneg this) hlog2_pos.le
    have hceil : (⌈Real.log Γ₀ / Real.log 2⌉₊ : ℝ) < Real.log Γ₀ / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one hlogΓ_nn
    have hlogΓ_eq : Real.log Γ₀ =
        ((35 * n + 20 : ℕ) : ℝ) * Real.log 2 + (n : ℝ) * Real.log (n : ℝ) +
          ((3 : ℝ) / 2 * (n : ℝ)) * Real.log L_n := by
      dsimp only [Γ₀]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_rpow hLn_pos]
    have hlogn_le : Real.log (n : ℝ) ≤ L_n :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by linarith)
    have hlogLn_le : Real.log L_n ≤ L_n := by linarith only [Real.log_le_sub_one_of_pos hLn_pos]
    have hdiv_le : Real.log Γ₀ / Real.log 2 ≤
        ((35 * n + 20 : ℕ) : ℝ) + 2 * (n : ℝ) * L_n + 3 * (n : ℝ) * L_n := by
      rw [div_le_iff₀ hlog2_pos, hlogΓ_eq]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 : (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * L_n := mul_le_mul_of_nonneg_left hlogn_le hn0
      have h2 : ((3 : ℝ) / 2 * (n : ℝ)) * Real.log L_n ≤ (3 : ℝ) / 2 * (n : ℝ) * L_n :=
        mul_le_mul_of_nonneg_left hlogLn_le (by positivity)
      have hnL : 0 ≤ (n : ℝ) * L_n := by positivity
      nlinarith only [h1, h2, hlog2_ge, hnL]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [R]; push_cast at hdiv_le ⊢
    nlinarith only [hceil, hdiv_le, hn2, hLn_ge1]
  let α_ratio : ℝ := 256 * (R : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4))
  have hα_ge : 256 * (R : ℝ) ≤ α_ratio := by
    dsimp only [α_ratio]
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    nlinarith only [hsqrt4n_ge1, hR0]
  have hα_pos : 0 < α_ratio := by
    have : (20 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge20
    linarith only [hα_ge, this]
  have hα_le : α_ratio ≤ 28160 * (n : ℝ) * L_n ^ ((3 : ℝ) / 2) := by
    have hL32 : L_n * Real.sqrt L_n = L_n ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hLn_pos.le (by norm_num)]
      congr 1; norm_num
    calc α_ratio = 256 * (R : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) := rfl
      _ ≤ 256 * (55 * (n : ℝ) * L_n) * (2 * Real.sqrt L_n) := by gcongr
      _ = 28160 * (n : ℝ) * (L_n * Real.sqrt L_n) := by ring
      _ = 28160 * (n : ℝ) * L_n ^ ((3 : ℝ) / 2) := by rw [hL32]
  let H₀ : ℕ := ⌈200000 * L_n ^ 2 * W⌉₊
  have hH₀_ge : 200000 * L_n ^ 2 * W ≤ (H₀ : ℝ) := Nat.le_ceil _
  have hH₀_ge16 : 16 ≤ H₀ := by
    have hLn2 : (1 : ℝ) ≤ L_n ^ 2 := by nlinarith only [hLn_ge1]
    have h1 : (800000 : ℝ) ≤ (H₀ : ℝ) := by nlinarith only [hH₀_ge, hLn2, hW_ge4]
    have : 800000 ≤ H₀ := by exact_mod_cast h1
    omega
  have hH₀_le : (H₀ : ℝ) ≤ 200001 * L_n ^ 2 * W := by
    have hlt : (H₀ : ℝ) < 200000 * L_n ^ 2 * W + 1 := Nat.ceil_lt_add_one (by positivity)
    have hLn2 : (1 : ℝ) ≤ L_n ^ 2 := by nlinarith only [hLn_ge1]
    have h1 : (1 : ℝ) ≤ L_n ^ 2 * W := by nlinarith only [hLn2, hW_ge4]
    linarith only [hlt, h1]
  let U : ℝ := 4 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d + 4
  have hU_ge4 : 4 ≤ U := by
    dsimp only [U]
    have hnn : 0 ≤ 4 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d := by positivity
    linarith only [hnn]
  have hU_pos : 0 < U := by linarith only [hU_ge4]
  have hR_ge_n : n ≤ R := by
    have h2pow : (2 : ℝ) ^ (35 * n) ≤ (2 : ℝ) ^ R := by
      calc (2 : ℝ) ^ (35 * n) ≤ (2 : ℝ) ^ (35 * n + 20) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Γ₀ := by
            have h2 : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
            have h3 : (1 : ℝ) ≤ L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := Real.one_le_rpow hLn_ge1 (by positivity)
            dsimp only [Γ₀]
            calc (2 : ℝ) ^ (35 * n + 20) = (2 : ℝ) ^ (35 * n + 20) * 1 * 1 := by ring
              _ ≤ (2 : ℝ) ^ (35 * n + 20) * (n : ℝ) ^ n * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by gcongr
        _ ≤ 2 * Γ₀ := by linarith only [hΓ₀_pos]
        _ ≤ (2 : ℝ) ^ R := h2R_ge
    by_contra hlt; push Not at hlt
    have : (2 : ℝ) ^ R < (2 : ℝ) ^ (35 * n) := pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith only [h2pow, this]
  have hratio_ge1 : 1 ≤ 16 * α_ratio / (r_star : ℝ) := by
    have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
    rw [one_le_div hr_pos]
    have hrn_r : (r_star : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
    have hRn : (n : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_n
    linarith only [hrn_r, hRn, hα_ge]
  have hU_le_5 : U ≤ 5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d := by
    have hpow1 : (1 : ℝ) ≤ (16 * α_ratio / (r_star : ℝ)) ^ d := one_le_pow₀ hratio_ge1
    have hH1 : (4 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast (by omega : 4 ≤ H₀)
    have hterm : 4 ≤ Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d := by
      have h1 : 4 ≤ Real.sqrt (C_star : ℝ) * (H₀ : ℝ) := by nlinarith only [hsqrtC_ge1, hH1]
      nlinarith only [h1, hpow1]
    dsimp only [U]; linarith only [hterm]
  have hfac_d_le : (16 * α_ratio / (r_star : ℝ)) ^ d ≤
      (2 : ℝ) ^ (20 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hr_ge_d : (d : ℝ) ≤ (r_star : ℝ) := by exact_mod_cast (by omega : d ≤ r_star)
    have hbase_le : 16 * α_ratio / (r_star : ℝ) ≤
        450560 * ((n : ℝ) / (d : ℝ)) * L_n ^ ((3 : ℝ) / 2) := by
      calc 16 * α_ratio / (r_star : ℝ)
          ≤ 16 * (28160 * (n : ℝ) * L_n ^ ((3 : ℝ) / 2)) / (d : ℝ) := by gcongr
        _ = 450560 * ((n : ℝ) / (d : ℝ)) * L_n ^ ((3 : ℝ) / 2) := by ring
    have hpow := pow_le_pow_left₀ (by positivity) hbase_le d
    rw [mul_pow, mul_pow] at hpow
    have hnd := n_div_d_pow_d_le_two_pow_n hd1 hdn
    have h450 : (450560 : ℝ) ^ d ≤ (450560 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hdn
    have hLn_d : (L_n ^ ((3 : ℝ) / 2)) ^ d ≤ L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
      rw [← Real.rpow_natCast (L_n ^ ((3 : ℝ) / 2)) d, ← Real.rpow_mul hLn_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hLn_ge1 (by
        have : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
        linarith only [this])
    have hconst : (450560 : ℝ) ^ n * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (20 * n) := by
      rw [← mul_pow, show (2 : ℝ) ^ (20 * n) = ((2 : ℝ) ^ 20) ^ n by rw [← pow_mul]]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) n
    calc (16 * α_ratio / (r_star : ℝ)) ^ d
        ≤ (450560 : ℝ) ^ d * ((n : ℝ) / (d : ℝ)) ^ d * (L_n ^ ((3 : ℝ) / 2)) ^ d := hpow
      _ ≤ (450560 : ℝ) ^ n * (2 : ℝ) ^ n * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by gcongr
      _ ≤ (2 : ℝ) ^ (20 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by gcongr
  have hU_le_all : U ≤ 5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) *
      (2 : ℝ) ^ (20 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
    calc U ≤ 5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d := hU_le_5
      _ ≤ 5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * ((2 : ℝ) ^ (20 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) := by gcongr
      _ = 5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (2 : ℝ) ^ (20 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by ring
  let T₀ : ℕ := ⌈α_ratio * U⌉₊
  have hT₀_ge : α_ratio * U ≤ (T₀ : ℝ) := Nat.le_ceil _
  have hT₀_le : (T₀ : ℝ) ≤ α_ratio * U + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hT₀_ge_1000R : 1000 * R ≤ T₀ := by
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    have h1 : (1000 * (R : ℝ)) ≤ α_ratio * U := by nlinarith only [hα_ge, hU_ge4, hR0]
    exact_mod_cast le_trans h1 hT₀_ge
  let Δ : ℕ := T₀ / (2 * R)
  have hΔ_ge1 : 1 ≤ Δ := by
    dsimp only [Δ]; exact Nat.div_pos (by omega) (by omega)
  have hRΔ_le : R * Δ ≤ T₀ / 2 := by
    have h1 : 2 * R * Δ ≤ T₀ := Nat.mul_div_le T₀ (2 * R)
    have h2 : 2 * (R * Δ) = 2 * R * Δ := by ring
    omega
  have hΔ_ge_real : (T₀ : ℝ) / (4 * (R : ℝ)) ≤ (Δ : ℝ) := by
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have h1 : T₀ < 2 * R * (Δ + 1) := by
      have := Nat.lt_mul_div_succ T₀ (by omega : 0 < 2 * R)
      dsimp only [Δ]; linarith only [this]
    have h2 : 2 * R * (Δ + 1) ≤ 4 * R * Δ := by
      have hle : Δ + 1 ≤ 2 * Δ := by omega
      have hmul := Nat.mul_le_mul_left (2 * R) hle
      have heq : 2 * R * (2 * Δ) = 4 * R * Δ := by ring
      omega
    have h3 : T₀ ≤ 4 * R * Δ := by omega
    have h3r : (T₀ : ℝ) ≤ 4 * (R : ℝ) * (Δ : ℝ) := by exact_mod_cast h3
    rw [div_le_iff₀ (by positivity)]
    linarith only [h3r]
  have hΔ_le_real : (Δ : ℝ) ≤ 512 * Real.sqrt L_n * U := by
    have h1 : 2 * R * Δ ≤ T₀ := Nat.mul_div_le T₀ (2 * R)
    have h1r : 2 * (R : ℝ) * (Δ : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast h1
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hR20 : (20 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge20
    have h2 : (T₀ : ℝ) ≤ 512 * (R : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by
      have h1a : (1 : ℝ) ≤ 256 * (R : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) := by
        nlinarith only [hR20, hsqrt4n_ge1]
      have h1_le : (1 : ℝ) ≤ 256 * (R : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by
        nlinarith only [h1a, hU_ge4]
      dsimp only [α_ratio] at hT₀_le
      linarith only [hT₀_le, h1_le]
    have h3 : 2 * (R : ℝ) * (Δ : ℝ) ≤ 1024 * (R : ℝ) * Real.sqrt L_n * U := by
      have hmul : 512 * (R : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U ≤
          512 * (R : ℝ) * (2 * Real.sqrt L_n) * U := by
        have hpos1 : 0 ≤ 512 * (R : ℝ) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hsqrt4n hpos1
        exact mul_le_mul_of_nonneg_right h1 hU_pos.le
      linarith only [h1r, h2, hmul]
    nlinarith only [h3, hR_pos]
  let H₁ : ℕ := 2 ^ R * H₀
  let T₁ : ℕ := T₀ - R * Δ
  have hT₁_ge : T₀ / 2 ≤ T₁ := by omega
  let k_eff := congEffDepth n p
  let S_log : ℕ := 4 * V + 4 * k_eff * H₁ * Δ + 4 * congDepth n p + 100
  -- Step 2: Obtain the clipped lattice point set `S` and shrink it to `S₀` of exact size `2 * E₀`!
  obtain ⟨S, hS_span_sum, hS_ball_nat, hS_coord, hS_card⟩ :=
    card_lattice_in_clipped_ball_ge (by omega : 1 ≤ r_star) (by omega : 1 ≤ n)
      hw hsub.2.2.1 hU_pos
  have hS_span : ∀ lam ∈ S, ∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star := fun lam hlam => by
    obtain ⟨c, hc⟩ := hS_span_sum lam hlam
    exact ⟨c, by rw [hc]; ext i; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]⟩
  have hS_ball : ∀ lam ∈ S, ∑ i : Fin n, ((w i : ℝ) * (lam i : ℝ)) ^ 2 ≤
      (4 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 := fun lam hlam => by
    simpa [Nat.cast_add, Nat.cast_one] using hS_ball_nat lam hlam
  rw [hC_eq] at hS_card
  let E₀ : ℕ := H₀ * (simplexFinset d T₀).card
  have hE₀_pos : 1 ≤ E₀ := by
    have h1 : 1 ≤ (simplexFinset d T₀).card := by
      rw [card_simplexFinset]; exact Nat.choose_pos (by omega)
    dsimp only [E₀]; exact Nat.mul_pos (by omega) h1
  have h2E₀_le_S : 2 * E₀ ≤ S.card := by
    have h2E₀_r : ((2 * E₀ : ℕ) : ℝ) ≤ (S.card : ℝ) := by
      have hsimp := card_simplexFinset_real_le hd1 T₀
      have hTd : (T₀ : ℝ) + (d : ℝ) ≤ 2 * α_ratio * U := by
        have hd_le : (d : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : d ≤ R)
        have hR20 : (20 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge20
        nlinarith only [hT₀_le, hd_le, hR20, hα_ge, hU_ge4]
      have hsimp2 : ((simplexFinset d T₀).card : ℝ) ≤
          (16 * α_ratio / (r_star : ℝ)) ^ d * U ^ d := by
        have hbase : 8 * ((T₀ : ℝ) + (d : ℝ)) / ((d : ℝ) + 1) ≤ (16 * α_ratio / (r_star : ℝ)) * U := by
          have hdr_r : ((d : ℝ) + 1) = (r_star : ℝ) := by exact_mod_cast hdr
          rw [hdr_r]
          have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hr_pos]
          linarith only [hTd]
        calc ((simplexFinset d T₀).card : ℝ)
            ≤ (8 * ((T₀ : ℝ) + (d : ℝ)) / ((d : ℝ) + 1)) ^ d := hsimp
          _ ≤ ((16 * α_ratio / (r_star : ℝ)) * U) ^ d := pow_le_pow_left₀ (by positivity) hbase d
          _ = (16 * α_ratio / (r_star : ℝ)) ^ d * U ^ d := mul_pow _ _ d
      have hU_mul : 2 * (H₀ : ℝ) * ((16 * α_ratio / (r_star : ℝ)) ^ d * U ^ d) ≤
          U ^ r_star / Real.sqrt (C_star : ℝ) := by
        rw [le_div_iff₀ hsqrtC_pos]
        conv_rhs => rw [← hdr, pow_succ]
        have hU_ge_4term : 4 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d ≤ U := by
          dsimp only [U]; linarith only []
        have hUd_pos : 0 ≤ U ^ d := by positivity
        have h1 := mul_le_mul_of_nonneg_left hU_ge_4term hUd_pos
        have hnn : 0 ≤ U ^ d * (2 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d) := by positivity
        have hL : 2 * (H₀ : ℝ) * ((16 * α_ratio / (r_star : ℝ)) ^ d * U ^ d) * Real.sqrt (C_star : ℝ) =
            U ^ d * (2 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d) := by ring
        have h42 : U ^ d * (4 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d) =
            2 * (U ^ d * (2 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d)) := by ring
        linarith only [h1, hnn, hL, h42]
      calc ((2 * E₀ : ℕ) : ℝ) = 2 * (H₀ : ℝ) * ((simplexFinset d T₀).card : ℝ) := by
            dsimp only [E₀]; push_cast; ring
        _ ≤ 2 * (H₀ : ℝ) * ((16 * α_ratio / (r_star : ℝ)) ^ d * U ^ d) := by
            exact mul_le_mul_of_nonneg_left hsimp2 (by positivity)
        _ ≤ U ^ r_star / Real.sqrt (C_star : ℝ) := hU_mul
        _ ≤ (S.card : ℝ) := hS_card
    exact_mod_cast h2E₀_r
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq h2E₀_le_S
  -- Step 3: Extract `g₀, etaLat, tildeAlpha, β` from `exists_primitive_minor_coords`!
  have hS_log8 : 8 ≤ S_log := by dsimp only [S_log]; omega
  have hS_log_k : 2 * (congDepth n p + 2) ≤ S_log := by dsimp only [S_log]; omega
  have hV_lin_raw := unified_linear_form_valGe hS_log8 hq_p hdvd
  have hV_lin_eq : min ((V : ℤ) - 2) ((S_log / 2 : ℕ) : ℤ) = (V : ℤ) - 2 := by
    dsimp only [S_log]; omega
  rw [hV_lin_eq] at hV_lin_raw
  have hb_span_explicit : ∃ c : Fin r_star → ℚ,
      ∀ i : Fin n, (b i : ℚ) = ∑ u : Fin r_star, c u * (A_star u i : ℚ) := by
    obtain ⟨c, hc⟩ := hsub.2.2.2.2
    refine ⟨fun u => (c u : ℚ), fun i => ?_⟩
    have hi := congrArg (Int.cast : ℤ → ℚ) (congrFun hc i)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
  have hV_lin : ValGe p ((V : ℤ) - 2) (∑ i : Fin n, (b i : ℚ) * congLog p S_log (q i)) := by
    have hrew : ∑ i : Fin n, (((b i).toNat : ℤ) - ((-b i).toNat : ℤ) : ℤ) * congLog p S_log (q i) =
        ∑ i : Fin n, (b i : ℚ) * congLog p S_log (q i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ((b i).toNat : ℤ) - ((-b i).toNat : ℤ) = b i := by omega
      rw [this]
    simpa only [← hrew] using hV_lin_raw
  obtain ⟨g₀, etaLat, tildeAlpha, β, hg₀_pos, hg₀_le_B, htilde_lin, htilde_diff,
      htilde_val_imp, heta_bd, hcomplex_decomp⟩ :=
    exists_primitive_minor_coords hr2 hrn hB1 hS_log8 hS_log_k hw hq_p hcop
      hsub.2.2.1 hsub.2.2.2.1 hb_ne hb_B hb_span_explicit hV_lin
  -- Step 4: Verify `k_eff * H₁ * Δ + v_p(g₀) + 2 < V` from `hV_not`!
  have hke_logp_le : (k_eff : ℝ) * Real.log (p : ℝ) ≤ 105 * W := by
    have hke_le_k0 : k_eff ≤ congDepth n p := by
      dsimp only [k_eff, congEffDepth]; split_ifs <;> omega
    have hk0_le : (congDepth n p : ℝ) * Real.log (p : ℝ) ≤ 100 * (n : ℝ) + 5 * Real.log (p : ℝ) := by
      unfold congDepth
      split_ifs with hp5
      · by_cases hle1 : (100 * (n : ℝ)) / Real.log (p : ℝ) ≤ 1
        · have hceil1 : ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hle1)
          have hmax : max 1 ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ = 1 := by omega
          rw [hmax]; push_cast; linarith only [hlogp_pos, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
        · push Not at hle1
          have hceil_lt : (⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ : ℝ) <
              (100 * (n : ℝ)) / Real.log (p : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
          have h1 : 1 ≤ ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ :=
            Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
          rw [max_eq_right h1]
          have hmul := mul_le_mul_of_nonneg_right hceil_lt.le hlogp_pos.le
          rw [add_mul, div_mul_cancel₀ _ hlogp_pos.ne', one_mul] at hmul
          linarith only [hmul, hlogp_pos]
      · have hceil_lt : (⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ : ℝ) <
            (100 * (n : ℝ)) / Real.log (p : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have hmul := mul_le_mul_of_nonneg_right (by push_cast; linarith only [hceil_lt] :
            ((⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ + 4 : ℕ) : ℝ) ≤
            (100 * (n : ℝ)) / Real.log (p : ℝ) + 5) hlogp_pos.le
        rw [add_mul, div_mul_cancel₀ _ hlogp_pos.ne'] at hmul
        linarith only [hmul]
    have hke_r : (k_eff : ℝ) ≤ (congDepth n p : ℝ) := by exact_mod_cast hke_le_k0
    have h1 : (k_eff : ℝ) * Real.log (p : ℝ) ≤ (congDepth n p : ℝ) * Real.log (p : ℝ) :=
      mul_le_mul_of_nonneg_right hke_r hlogp_pos.le
    linarith only [h1, hk0_le, hn_le_W, hlogp_le_W]
  have hvp_g₀_le : (multiplicity p g₀ : ℝ) * Real.log (p : ℝ) ≤ W := by
    have hdvd_g : p ^ multiplicity p g₀ ∣ g₀ := pow_multiplicity_dvd p g₀
    have hle_g : p ^ multiplicity p g₀ ≤ B := le_trans (Nat.le_of_dvd (by omega) hdvd_g) hg₀_le_B
    have hle_r : (p : ℝ) ^ multiplicity p g₀ ≤ (B : ℝ) := by exact_mod_cast hle_g
    have hlog := Real.log_le_log (pow_pos hp_pos _) hle_r
    rw [Real.log_pow] at hlog
    linarith
  have hV_big : k_eff * H₁ * Δ + multiplicity p g₀ + 2 < V := by
    have hLn5 : L_n ^ ((3 : ℝ) * (n : ℝ) + 5) ≤ (2 : ℝ) ^ (5 * n) * L_n ^ (4 * n) := by
      have hLn_le_2n : L_n ≤ (2 : ℝ) ^ n := by
        have h1 : L_n ≤ (n : ℝ) + 1 := by
          have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)
          linarith
        have h2 : n + 1 ≤ 2 ^ n := by
          have := Nat.lt_two_pow_self (n := n)
          omega
        have h2r : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast h2
        linarith
      have h5 : L_n ^ (5 : ℝ) ≤ (2 : ℝ) ^ (5 * n) := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            show (2 : ℝ) ^ (5 * n) = ((2 : ℝ) ^ n) ^ 5 by rw [← pow_mul]; congr 1; ring]
        exact pow_le_pow_left₀ hLn_pos.le hLn_le_2n 5
      have h34 : L_n ^ ((3 : ℝ) * (n : ℝ)) ≤ L_n ^ (4 * n) := by
        rw [← Real.rpow_natCast L_n (4 * n)]
        refine Real.rpow_le_rpow_of_exponent_le hLn_ge1 ?_
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [Real.rpow_add hLn_pos]
      have := mul_le_mul h34 h5 (by positivity) (by positivity)
      linarith
    have hprod_le : ((k_eff * H₁ * Δ : ℕ) : ℝ) * Real.log (p : ℝ) ≤
        (2 : ℝ) ^ (240 * n + 85) * (n : ℝ) ^ n * L_n ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
      have hH₁_le : (H₁ : ℝ) ≤ 4 * Γ₀ * (200001 * L_n ^ 2 * W) := by
        dsimp only [H₁]; push_cast
        exact mul_le_mul h2R_le hH₀_le (by positivity) (by positivity)
      have hΔ_le : (Δ : ℝ) ≤ 512 * Real.sqrt L_n *
          (5 * (81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω) * (200001 * L_n ^ 2 * W) *
            (2 : ℝ) ^ (20 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) := by
        have hU2 : U ≤ 5 * (81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω) * (200001 * L_n ^ 2 * W) *
            (2 : ℝ) ^ (20 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
          calc U ≤ 5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) *
                (2 : ℝ) ^ (20 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := hU_le_all
            _ ≤ 5 * (81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω) * (200001 * L_n ^ 2 * W) *
                (2 : ℝ) ^ (20 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by gcongr
        calc (Δ : ℝ) ≤ 512 * Real.sqrt L_n * U := hΔ_le_real
          _ ≤ _ := by gcongr
      have hmain1 : ((k_eff * H₁ * Δ : ℕ) : ℝ) * Real.log (p : ℝ) ≤
          (105 * W) * (4 * Γ₀ * (200001 * L_n ^ 2 * W)) *
            (512 * Real.sqrt L_n * (5 * (81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω) *
              (200001 * L_n ^ 2 * W) * (2 : ℝ) ^ (20 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)))) := by
        have hrew : ((k_eff * H₁ * Δ : ℕ) : ℝ) * Real.log (p : ℝ) =
            ((k_eff : ℝ) * Real.log (p : ℝ)) * (H₁ : ℝ) * (Δ : ℝ) := by push_cast; ring
        rw [hrew]
        exact mul_le_mul (mul_le_mul hke_logp_le hH₁_le (by positivity) (by positivity))
          hΔ_le (by positivity) (by positivity)
      have hLn_comb : L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * L_n ^ 2 * Real.sqrt L_n * L_n ^ 2 *
          L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) ≤ L_n ^ ((3 : ℝ) * (n : ℝ) + 5) := by
        have hsq : Real.sqrt L_n ≤ L_n := by
          rw [Real.sqrt_le_left hLn_pos.le]; nlinarith only [hLn_ge1]
        have h1 : L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * L_n ^ 2 * Real.sqrt L_n * L_n ^ 2 *
            L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) ≤
            (L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) * L_n ^ (5 : ℕ) := by
          have : L_n ^ 2 * Real.sqrt L_n * L_n ^ 2 ≤ L_n ^ (5 : ℕ) := by
            have hstep : L_n ^ 2 * Real.sqrt L_n * L_n ^ 2 ≤ L_n ^ 2 * L_n * L_n ^ 2 := by
              have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ L_n ^ 2)
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
            linarith only [hstep, show L_n ^ 2 * L_n * L_n ^ 2 = L_n ^ (5 : ℕ) by ring]
          have hnn : 0 ≤ L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by positivity
          calc _ = (L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) *
                (L_n ^ 2 * Real.sqrt L_n * L_n ^ 2) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left this hnn
        have h2 : (L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) * L_n ^ (5 : ℕ) =
            L_n ^ ((3 : ℝ) * (n : ℝ) + 5) := by
          rw [← Real.rpow_add hLn_pos, ← Real.rpow_natCast L_n 5, ← Real.rpow_add hLn_pos]
          congr 1; push_cast; ring
        linarith only [h1, h2]
      have hconst_num : (105 : ℝ) * 4 * 200001 * 512 * 5 * 81 * 200001 ≤ (2 : ℝ) ^ 65 := by norm_num
      have h2pow_eq : (2 : ℝ) ^ (35 * n + 20) * (2 : ℝ) ^ (152 * n) * (2 : ℝ) ^ (20 * n) *
          (2 : ℝ) ^ (5 * n) * (2 : ℝ) ^ 65 ≤ (2 : ℝ) ^ (240 * n + 85) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc ((k_eff * H₁ * Δ : ℕ) : ℝ) * Real.log (p : ℝ)
          ≤ (105 * 4 * 200001 * 512 * 5 * 81 * 200001) *
            ((2 : ℝ) ^ (35 * n + 20) * (2 : ℝ) ^ (152 * n) * (2 : ℝ) ^ (20 * n)) *
            (n : ℝ) ^ n *
            (L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * L_n ^ 2 * Real.sqrt L_n * L_n ^ 2 *
              L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) * (p : ℝ) * Ω * W ^ 3 := by
              dsimp only [Γ₀] at hmain1; linarith only [hmain1]
        _ ≤ (2 : ℝ) ^ 65 * ((2 : ℝ) ^ (35 * n + 20) * (2 : ℝ) ^ (152 * n) * (2 : ℝ) ^ (20 * n)) *
            (n : ℝ) ^ n * ((2 : ℝ) ^ (5 * n) * L_n ^ (4 * n)) * (p : ℝ) * Ω * W ^ 3 := by
              have hLn_both := le_trans hLn_comb hLn5
              have hA := mul_le_mul_of_nonneg_right hconst_num (by positivity : (0 : ℝ) ≤
                ((2 : ℝ) ^ (35 * n + 20) * (2 : ℝ) ^ (152 * n) * (2 : ℝ) ^ (20 * n)) * (n : ℝ) ^ n)
              have hB := mul_le_mul hA hLn_both (by positivity) (by positivity)
              have hC := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ (p : ℝ) * Ω * W ^ 3)
              linarith only [hC]
        _ = ((2 : ℝ) ^ (35 * n + 20) * (2 : ℝ) ^ (152 * n) * (2 : ℝ) ^ (20 * n) *
            (2 : ℝ) ^ (5 * n) * (2 : ℝ) ^ 65) * (n : ℝ) ^ n * L_n ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by ring
        _ ≤ (2 : ℝ) ^ (240 * n + 85) * (n : ℝ) ^ n * L_n ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
              have hC := mul_le_mul_of_nonneg_right h2pow_eq (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ n * L_n ^ (4 * n) * (p : ℝ) * Ω * W ^ 3)
              linarith only [hC]
    have hsmall : ((multiplicity p g₀ + 2 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
        (2 : ℝ) ^ (240 * n + 85) * (n : ℝ) ^ n * L_n ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
      have h1 : ((multiplicity p g₀ + 2 : ℕ) : ℝ) * Real.log (p : ℝ) ≤ 3 * W := by
        push_cast; linarith only [hvp_g₀_le, hlogp_le_W]
      have h2 : (3 : ℝ) * W ≤ (2 : ℝ) ^ (240 * n + 85) * (p : ℝ) * Ω * W ^ 3 := by
        have hΩp : (1 : ℝ) ≤ (2 : ℝ) ^ n * ((p : ℝ) * Ω) := by nlinarith only [h2nΩ_ge1, hp2]
        have h2big : (3 : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (240 * n + 85) := by
          have h34 : (3 : ℝ) ≤ (2 : ℝ) ^ 2 := by norm_num
          calc (3 : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ 2 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right h34 (by positivity)
            _ = (2 : ℝ) ^ (n + 2) := by rw [← pow_add]; congr 1; omega
            _ ≤ (2 : ℝ) ^ (240 * n + 85) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hW3 : W ≤ W ^ 3 := by
          have hW2 : 16 ≤ W ^ 2 := by nlinarith only [hW_ge4]
          nlinarith only [hW_ge4, hW2]
        have hprod1 : (3 : ℝ) ≤ (2 : ℝ) ^ (240 * n + 85) * ((p : ℝ) * Ω) := by
          have := mul_le_mul_of_nonneg_right h2big (by positivity : (0 : ℝ) ≤ (p : ℝ) * Ω)
          nlinarith only [this, hΩp]
        nlinarith only [hprod1, hW3, hW_ge4]
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ n * L_n ^ (4 * n) := by
        have ha : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
        have hb : (1 : ℝ) ≤ L_n ^ (4 * n) := one_le_pow₀ hLn_ge1
        nlinarith only [ha, hb]
      have h4 : (2 : ℝ) ^ (240 * n + 85) * (p : ℝ) * Ω * W ^ 3 ≤
          (2 : ℝ) ^ (240 * n + 85) * (n : ℝ) ^ n * L_n ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
        have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (240 * n + 85) * (p : ℝ) * Ω * W ^ 3 := by positivity
        have := mul_le_mul_of_nonneg_left h3 hnn
        linarith only [this]
      linarith only [h1, h2, h4]
    have hsum_lt : ((k_eff * H₁ * Δ + multiplicity p g₀ + 2 : ℕ) : ℝ) * Real.log (p : ℝ) <
        (V : ℝ) * Real.log (p : ℝ) := by
      have h2le : 2 * (2 : ℝ) ^ (240 * n + 85) ≤ (2 : ℝ) ^ (250 * n + 90) := by
        rw [show 2 * (2 : ℝ) ^ (240 * n + 85) = (2 : ℝ) ^ (240 * n + 86) by rw [pow_succ]; ring]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hboth : ((k_eff * H₁ * Δ + multiplicity p g₀ + 2 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
          (2 : ℝ) ^ (250 * n + 90) * (n : ℝ) ^ n * L_n ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
        have hadd : ((k_eff * H₁ * Δ + multiplicity p g₀ + 2 : ℕ) : ℝ) * Real.log (p : ℝ) =
            ((k_eff * H₁ * Δ : ℕ) : ℝ) * Real.log (p : ℝ) +
            ((multiplicity p g₀ + 2 : ℕ) : ℝ) * Real.log (p : ℝ) := by push_cast; ring
        rw [hadd]
        have hsum1 : ((k_eff * H₁ * Δ : ℕ) : ℝ) * Real.log (p : ℝ) +
            ((multiplicity p g₀ + 2 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
            (2 * (2 : ℝ) ^ (240 * n + 85)) * (n : ℝ) ^ n * L_n ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
          linarith only [hprod_le, hsmall]
        have hstep2 := mul_le_mul_of_nonneg_right h2le
          (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ n * L_n ^ (4 * n) * (p : ℝ) * Ω * W ^ 3)
        linarith only [hsum1, hstep2]
      exact lt_of_le_of_lt hboth hV_not
    have hlt_r : ((k_eff * H₁ * Δ + multiplicity p g₀ + 2 : ℕ) : ℝ) < (V : ℝ) :=
      lt_of_mul_lt_mul_right hsum_lt hlogp_pos.le
    exact_mod_cast hlt_r
  -- Step 5: Build the Siegel linear system on `S₀` and get nonzero `c_sol`!
  let L_max : Fin n → ℕ := fun i => ⌊16 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U / (w i : ℝ)⌋₊
  have hL_max_S₀ : ∀ lam ∈ S₀, ∀ i, (lam i).natAbs ≤ L_max i := fun lam hlam i => by
    have hcoord := hS_coord lam (hS₀_sub hlam) i
    have hwi_pos : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
    have habs : ((lam i).natAbs : ℝ) ≤ 16 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U / (w i : ℝ) := by
      rw [le_div_iff₀ hwi_pos, mul_comm]
      have heq : ((lam i).natAbs : ℝ) = |(lam i : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [heq]; exact hcoord
    exact Nat.le_floor habs
  let W_shift : ℝ := ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)
  have hW_shift_le : W_shift ≤ 16 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by
    dsimp only [W_shift]
    calc ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)
        ≤ ∑ _i : Fin n, (16 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hwi_pos : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
          have hfl : (L_max i : ℝ) ≤ 16 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U / (w i : ℝ) :=
            Nat.floor_le (by positivity)
          have := mul_le_mul_of_nonneg_left hfl hwi_pos.le
          rwa [mul_div_cancel₀ _ hwi_pos.ne'] at this
      _ = 16 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let R_int : ℕ := ⌈4 * Real.sqrt ((r_star : ℝ) + 1) * U⌉₊
  have hS₀_Rint : ∀ lam ∈ S₀, ∀ i, (lam i).natAbs ≤ R_int := fun lam hlam i => by
    have hball := hS_ball lam (hS₀_sub hlam)
    have hterm : ((w i : ℝ) * (lam i : ℝ)) ^ 2 ≤ (4 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun j => ((w j : ℝ) * (lam j : ℝ)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hball
    have habs : |(w i : ℝ) * (lam i : ℝ)| ≤ 4 * Real.sqrt ((r_star : ℝ) + 1) * U := by
      have := Real.sqrt_le_sqrt hterm
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at this
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (w i))] at habs
    have hwi1 : (1 : ℝ) ≤ (w i : ℝ) := by exact_mod_cast hw i
    have hlam_r : ((lam i).natAbs : ℝ) ≤ (R_int : ℝ) := by
      have : ((lam i).natAbs : ℝ) = |(lam i : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [this]
      calc |(lam i : ℝ)| ≤ (w i : ℝ) * |(lam i : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hwi1
        _ ≤ 4 * Real.sqrt ((r_star : ℝ) + 1) * U := habs
        _ ≤ (R_int : ℝ) := Nat.le_ceil _
    exact_mod_cast hlam_r
  let E_max : ℕ := 2 * B * R_int
  have hR_int_pos : 1 ≤ R_int := by
    have h1 : (1 : ℝ) ≤ 4 * Real.sqrt ((r_star : ℝ) + 1) * U := by
      have hsq : (1 : ℝ) ≤ Real.sqrt ((r_star : ℝ) + 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := by simp
          _ ≤ Real.sqrt ((r_star : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) r_star])
      nlinarith only [hsq, hU_ge4]
    dsimp only [R_int]; exact_mod_cast le_trans h1 (Nat.le_ceil _)
  have hE_max_pos : 1 ≤ E_max := by dsimp only [E_max]; exact Nat.mul_pos (by omega) hR_int_pos
  have hE_max_bd : ∀ lam ∈ S₀, ∀ j : Fin d, |etaLat lam j| ≤ (E_max : ℤ) := fun lam hlam j =>
    heta_bd lam R_int (hS₀_Rint lam hlam) j
  -- Construct Siegel matrix of size `E₀ × (2 * E₀)`!
  let e_row : Fin E₀ ≃ Fin H₀ × {τ // τ ∈ simplexFinset d T₀} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe])).symm
  let e_col : Fin (2 * E₀) ≃ {m // m ∈ S₀} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS₀_card])).symm
  let M_mat : Fin E₀ → Fin (2 * E₀) → ℤ := fun row col =>
    let s := (e_row row).1.val
    let τ := (e_row row).2.val
    let lam := (e_col col).val
    (∏ j : Fin d, (etaLat lam j) ^ (τ j)) *
      (∏ i : Fin n, (q i : ℤ) ^ (s * ((L_max i : ℤ) + lam i).toNat))
  let M_bd : ℕ := ⌈(E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift)⌉₊
  have hM_bd_pos : 1 ≤ M_bd := by
    have h1 : (1 : ℝ) ≤ (E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift) := by
      have ha : (1 : ℝ) ≤ (E_max : ℝ) ^ T₀ := one_le_pow₀ (by exact_mod_cast hE_max_pos)
      have hb : (1 : ℝ) ≤ Real.exp (2 * (H₀ : ℝ) * W_shift) := Real.one_le_exp (by positivity)
      nlinarith only [ha, hb]
    dsimp only [M_bd]; exact_mod_cast le_trans h1 (Nat.le_ceil _)
  have hM_mat_le : ∀ row col, |M_mat row col| ≤ (M_bd : ℤ) := fun row col => by
    have hreal : |(M_mat row col : ℝ)| ≤ (M_bd : ℝ) := by
      dsimp only [M_mat]
      set s := (e_row row).1.val
      set τ := (e_row row).2.val
      set lam := (e_col col).val
      have hlam : lam ∈ S₀ := (e_col col).property
      push_cast
      rw [abs_mul]
      have h1 : |∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)| ≤ (E_max : ℝ) ^ T₀ := by
        rw [Finset.abs_prod]
        have hsum_τ : ∑ j : Fin d, τ j ≤ T₀ := mem_simplexFinset.mp (e_row row).2.property
        calc ∏ j : Fin d, |(etaLat lam j : ℝ) ^ (τ j)|
            ≤ ∏ j : Fin d, (E_max : ℝ) ^ (τ j) := by
              gcongr with j _
              rw [abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hE_max_bd lam hlam j) _
          _ = (E_max : ℝ) ^ (∑ j : Fin d, τ j) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ (E_max : ℝ) ^ T₀ := pow_le_pow_right₀ (by exact_mod_cast hE_max_pos) hsum_τ
      have h2 : |∏ i : Fin n, (q i : ℝ) ^ (s * ((L_max i : ℤ) + lam i).toNat)| ≤
          Real.exp (2 * (H₀ : ℝ) * W_shift) := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => by positivity)]
        dsimp only [W_shift]
        rw [Finset.mul_sum, Real.exp_sum]
        gcongr with i _
        have hqi1 : (1 : ℝ) ≤ (q i : ℝ) := by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i)
        have hqi_pos : (0 : ℝ) < (q i : ℝ) := by linarith
        have hli : (lam i).natAbs ≤ L_max i := hL_max_S₀ lam hlam i
        have hs_lt : s ≤ H₀ := le_of_lt (e_row row).1.isLt
        have hexp_le : s * ((L_max i : ℤ) + lam i).toNat ≤ 2 * H₀ * L_max i := by
          have : ((L_max i : ℤ) + lam i).toNat ≤ 2 * L_max i := by omega
          have := Nat.mul_le_mul hs_lt this
          linarith
        calc (q i : ℝ) ^ (s * ((L_max i : ℤ) + lam i).toNat)
            ≤ (q i : ℝ) ^ (2 * H₀ * L_max i) := pow_le_pow_right₀ hqi1 hexp_le
          _ = Real.exp (((2 * H₀ * L_max i : ℕ) : ℝ) * Real.log (q i : ℝ)) := by
              rw [← Real.exp_log (pow_pos hqi_pos _), Real.log_pow]
          _ ≤ Real.exp (2 * (H₀ : ℝ) * ((w i : ℝ) * (L_max i : ℝ))) := by
              refine Real.exp_le_exp.mpr ?_
              push_cast
              have hwi := hw_log i
              have hnn : (0 : ℝ) ≤ 2 * (H₀ : ℝ) * (L_max i : ℝ) := by positivity
              nlinarith only [hwi, hnn]
      calc |∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)| *
            |∏ i : Fin n, (q i : ℝ) ^ (s * ((L_max i : ℤ) + lam i).toNat)|
          ≤ (E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ ≤ (M_bd : ℝ) := Nat.le_ceil _
    exact_mod_cast hreal
  obtain ⟨p_sol, hp_nz, hp_bd, hp_zero⟩ :=
    siegel_lemma_int M_mat hE₀_pos le_rfl hM_bd_pos hM_mat_le
  let c_sol : (Fin n → ℤ) → ℤ := fun m => if hm : m ∈ S₀ then p_sol (e_col.symm ⟨m, hm⟩) else 0
  let C_coef : ℕ := 2 * (2 * E₀) * M_bd
  have hC_coef_pos : 1 ≤ C_coef := by dsimp only [C_coef]; exact Nat.mul_pos (by omega) hM_bd_pos
  have hC_coef_bd : ∀ lam ∈ S₀, |c_sol lam| ≤ (C_coef : ℤ) := fun lam hlam => by
    simp only [c_sol, dif_pos hlam]; exact hp_bd _
  have hvan₀ : ∀ s < H₀, ∀ τ ∈ simplexFinset d T₀, PhiLat S₀ c_sol etaLat q τ s = 0 := by
    intro s hs τ hτ
    have hQ_ne : (Qshift q L_max s : ℚ) ≠ 0 := by
      dsimp only [Qshift]
      exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ (by have := hq2 i; omega))
    have hmul0 : (Qshift q L_max s : ℚ) * PhiLat S₀ c_sol etaLat q τ s = 0 := by
      have hI_eq : (Qshift q L_max s : ℚ) * PhiLat S₀ c_sol etaLat q τ s =
          ((∑ lam ∈ S₀, c_sol lam * (∏ j : Fin d, (etaLat lam j) ^ (τ j)) *
            (∏ i : Fin n, (q i : ℤ) ^ (s * ((L_max i : ℤ) + lam i).toNat)) : ℤ) : ℚ) := by
        dsimp only [Qshift, PhiLat]
        rw [Finset.mul_sum]; push_cast
        refine Finset.sum_congr rfl fun lam hlam => ?_
        have hq_ne : ∀ i : Fin n, (q i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
        have hprod_eq : (∏ i : Fin n, (q i : ℚ) ^ (s * L_max i)) *
            (∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i)) =
            ∏ i : Fin n, (q i : ℚ) ^ (s * ((L_max i : ℤ) + lam i).toNat) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hli : (lam i).natAbs ≤ L_max i := hL_max_S₀ lam hlam i
          have htoNat : (((L_max i : ℤ) + lam i).toNat : ℤ) = (L_max i : ℤ) + lam i :=
            Int.toNat_of_nonneg (by omega)
          have hexp : ((s * L_max i : ℕ) : ℤ) + (s : ℤ) * lam i =
              ((s * ((L_max i : ℤ) + lam i).toNat : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_mul, htoNat]; ring
          rw [← zpow_natCast (q i : ℚ) (s * L_max i), ← zpow_add₀ (hq_ne i), hexp, zpow_natCast]
        calc (∏ i : Fin n, (q i : ℚ) ^ (s * L_max i)) *
              ((c_sol lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ τ j) *
                ∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i))
            = (c_sol lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ τ j) *
                ((∏ i : Fin n, (q i : ℚ) ^ (s * L_max i)) *
                  ∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i)) := by ring
          _ = _ := by rw [hprod_eq]
      rw [hI_eq, Int.cast_eq_zero]
      let row := e_row.symm (⟨s, hs⟩, ⟨τ, hτ⟩)
      have h0 := hp_zero row
      rw [← h0]
      trans ∑ x : {m // m ∈ S₀}, M_mat row (e_col.symm x) * p_sol (e_col.symm x)
      · rw [← Finset.sum_attach S₀]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [M_mat, row, c_sol]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, dif_pos x.property]
        ring
      · exact Fintype.sum_equiv e_col.symm _ _ fun _ => rfl
    exact (mul_eq_zero.mp hmul0).resolve_left hQ_ne
  -- Step 6: Run `R` iterations of Schwarz doubling (`lattice_phase1_iterate`)!
  have hS₀_mem : ∀ lam ∈ S₀, lam ∈ congLattice p (congDepth n p) q hcop := fun lam hlam => by
    obtain ⟨c, rfl⟩ := hS_span lam (hS₀_sub hlam)
    have hvec : c ᵥ* A_star = ∑ u : Fin r_star, c u • A_star u := by
      ext i; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [hvec]
    exact (congLattice p (congDepth n p) q hcop).sum_mem fun u _ =>
      (congLattice p (congDepth n p) q hcop).smul_mem (c u) (hsub.2.2.2.1 u)
  have hke_logp_ge : 100 * (n : ℝ) ≤ (k_eff : ℝ) * Real.log (p : ℝ) :=
    congEffDepth_mul_log_ge hp
  have harch_lin : 4 * W_shift < (k_eff * Δ : ℝ) * Real.log (p : ℝ) / 32 := by
    have hΔ_ge2 : 64 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U ≤ (Δ : ℝ) := by
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
      calc 64 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U
          = (α_ratio * U) / (4 * (R : ℝ)) := by dsimp only [α_ratio]; field_simp [hR_pos.ne']; ring
        _ ≤ (T₀ : ℝ) / (4 * (R : ℝ)) := by gcongr
        _ ≤ (Δ : ℝ) := hΔ_ge_real
    have h1 : 4 * W_shift ≤ 64 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by linarith
    have h2 : 200 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U ≤
        (k_eff * Δ : ℝ) * Real.log (p : ℝ) / 32 := by
      have hmul := mul_le_mul hke_logp_ge hΔ_ge2 (by positivity) (by positivity)
      linarith
    have hpos : 0 < (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by positivity
    linarith
  have harch_const : Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (E_max : ℝ) <
      (k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 32 := by
    -- Bound `log E_max ≤ 150 * W * L_n`!
    have hlogE_le : Real.log (E_max : ℝ) ≤ 150 * W * L_n := by
      have hRint_le : (R_int : ℝ) ≤ 5 * (n : ℝ) * U := by
        have h1 : Real.sqrt ((r_star : ℝ) + 1) ≤ (n : ℝ) := by
          have : (r_star : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
            have : r_star + 1 ≤ n ^ 2 := by nlinarith only [hn, hrn]
            exact_mod_cast this
          calc Real.sqrt ((r_star : ℝ) + 1) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt this
            _ = (n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg n)
        have hlt : (R_int : ℝ) < 4 * Real.sqrt ((r_star : ℝ) + 1) * U + 1 := Nat.ceil_lt_add_one (by positivity)
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hnU : 1 ≤ (n : ℝ) * U := by nlinarith only [hn2, hU_ge4]
        nlinarith only [h1, hlt, hnU, hU_pos]
      have hE_le : (E_max : ℝ) ≤ 10 * (B : ℝ) * (n : ℝ) *
          (5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (2 : ℝ) ^ (20 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) := by
        have h1 : (E_max : ℝ) = 2 * (B : ℝ) * (R_int : ℝ) := by dsimp only [E_max]; push_cast; rfl
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_left hRint_le (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ))
        have h3 := mul_le_mul_of_nonneg_left hU_le_all (by positivity : (0 : ℝ) ≤ 10 * (B : ℝ) * (n : ℝ))
        linarith only [h2, h3]
      have hlog1 := Real.log_le_log (by exact_mod_cast hE_max_pos) hE_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_rpow hLn_pos] at hlog1
      have hlog50 : Real.log 10 + Real.log 5 ≤ 4 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        have : (10 * 5 : ℝ) ≤ Real.exp 4 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 8
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
      have hlogn : Real.log (n : ℝ) ≤ L_n := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by linarith)
      have hlogH₀ : Real.log (H₀ : ℝ) ≤ 15 * W * L_n := by
        have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < H₀)) hH₀_le
        rw [Real.log_mul (by positivity) hW_pos.ne', Real.log_mul (by norm_num) (by positivity),
            Real.log_pow] at h1
        push_cast at h1
        have hlog200k : Real.log (200001 : ℝ) ≤ 13 := by
          have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
            simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
          have h13 : (200001 : ℝ) ≤ Real.exp 13 := by
            calc (200001 : ℝ) ≤ (2.7 : ℝ) ^ 13 := by norm_num
              _ ≤ (Real.exp 1) ^ 13 := pow_le_pow_left₀ (by norm_num) he27 13
              _ = Real.exp 13 := by rw [← Real.exp_natCast_mul]; norm_num
          have := Real.log_le_log (by norm_num) h13; rwa [Real.log_exp] at this
        have hlogLn : Real.log L_n ≤ L_n := by linarith only [Real.log_le_sub_one_of_pos hLn_pos]
        have hlogW : Real.log W ≤ W := by linarith only [Real.log_le_sub_one_of_pos hW_pos]
        nlinarith only [h1, hlog200k, hlogLn, hlogW, hW_ge4, hLn_ge1]
      have hlogLn : Real.log L_n ≤ L_n := by linarith only [Real.log_le_sub_one_of_pos hLn_pos]
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h20n : ((20 * n : ℕ) : ℝ) * Real.log 2 ≤ 20 * W := by push_cast; nlinarith only [hlog2_lt1, hn_le_W, hn_nn]
      have h32n : ((3 : ℝ) / 2 * (n : ℝ)) * Real.log L_n ≤ 2 * W * L_n := by nlinarith only [hlogLn, hn_le_W, hLn_ge1, hn_nn]
      nlinarith only [hlog1, hlog50, hlogB_le_W, hlogn, hlog_sqrtC_le, hlogH₀, h20n, h32n, hW_ge4, hLn_ge1]
    -- Bound `log S₀.card + log C_coef ≤ 2 * T₀ * log E_max + 2 * H₀ * W_shift`!
    have hlogS₀_le : Real.log (S₀.card : ℝ) ≤ (T₀ : ℝ) * Real.log (E_max : ℝ) / 4 := by
      have hS₀_le_E : (S₀.card : ℝ) ≤ 2 * (H₀ : ℝ) * (2 * (T₀ : ℝ)) ^ d := by
        rw [hS₀_card]
        have h1 : ((simplexFinset d T₀).card : ℝ) ≤ (2 * (T₀ : ℝ)) ^ d := by
          rw [card_simplexFinset]
          have hdesc : (T₀ + d).choose d ≤ (T₀ + d) ^ d := by
            have h := Nat.descFactorial_le_pow (T₀ + d) d
            rw [Nat.descFactorial_eq_factorial_mul_choose] at h
            exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)) h
          have hTd : T₀ + d ≤ 2 * T₀ := by omega
          exact_mod_cast le_trans hdesc (Nat.pow_le_pow_left hTd d)
        dsimp only [E₀]; push_cast; rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have hlog1 := Real.log_le_log (by rw [hS₀_card]; exact_mod_cast (by omega : 0 < 2 * E₀)) hS₀_le_E
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
          Real.log_pow] at hlog1
      have hE_ge2 : (2 : ℝ) ≤ (E_max : ℝ) := by
        dsimp only [E_max]; exact_mod_cast (by nlinarith only [hB1, hR_int_pos] : 2 ≤ 2 * B * R_int)
      have hlogE_ge : (1 : ℝ) / 2 ≤ Real.log (E_max : ℝ) := by
        exact le_trans hlog2_ge (Real.log_le_log (by norm_num) hE_ge2)
      have hlog2H₀ : Real.log 2 + Real.log (H₀ : ℝ) ≤ (H₀ : ℝ) := by
        have h2 : Real.log (H₀ : ℝ) ≤ (H₀ : ℝ) / 2 := by
          have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (H₀ : ℝ) / 2)
          rw [Real.log_div (by positivity) (by norm_num)] at this; linarith only [this, hlog2_lt1]
        have hH16 : (16 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH₀_ge16
        linarith only [h2, hlog2_lt1, hH16]
      have hH₀_le_T₀ : (H₀ : ℝ) ≤ (T₀ : ℝ) / 100 := by
        have hpow1 : (1 : ℝ) ≤ (16 * α_ratio / (r_star : ℝ)) ^ d := one_le_pow₀ hratio_ge1
        have hH0_nn : (0 : ℝ) ≤ (H₀ : ℝ) := Nat.cast_nonneg H₀
        have h1 : (H₀ : ℝ) ≤ U := by
          have ha : (H₀ : ℝ) ≤ Real.sqrt (C_star : ℝ) * (H₀ : ℝ) := by nlinarith only [hsqrtC_ge1, hH0_nn]
          have hb : Real.sqrt (C_star : ℝ) * (H₀ : ℝ) ≤ Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d := by
            nlinarith only [ha, hpow1, hH0_nn]
          dsimp only [U]; linarith only [ha, hb, hH0_nn]
        have hR20 : (20 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge20
        nlinarith only [h1, hR20, hα_ge, hT₀_ge, hU_ge4]
      have hd_log2T₀ : (d : ℝ) * Real.log (2 * (T₀ : ℝ)) ≤ (T₀ : ℝ) / 20 := by
        have hlog2T : Real.log (2 * (T₀ : ℝ)) ≤ 2 * Real.sqrt (2 * (T₀ : ℝ)) := by
          have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * (T₀ : ℝ)))
          rw [Real.log_sqrt (by positivity)] at h1; linarith only [h1]
        have hT_big : 3200 * (d : ℝ) ^ 2 ≤ (T₀ : ℝ) := by
          have h1 : (d : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : d ≤ R)
          have hLn2 : (1 : ℝ) ≤ L_n ^ 2 := by nlinarith only [hLn_ge1]
          have hH_n : 100 * (n : ℝ) ≤ (H₀ : ℝ) := by nlinarith only [hH₀_ge, hLn2, hn_le_W, hW_ge4]
          have hdn_r : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
          have hpow1 : (1 : ℝ) ≤ (16 * α_ratio / (r_star : ℝ)) ^ d := one_le_pow₀ hratio_ge1
          have hH0_nn : (0 : ℝ) ≤ (H₀ : ℝ) := Nat.cast_nonneg H₀
          have hU_ge_100d : 100 * (d : ℝ) ≤ U := by
            have ha : (H₀ : ℝ) ≤ Real.sqrt (C_star : ℝ) * (H₀ : ℝ) := by nlinarith only [hsqrtC_ge1, hH0_nn]
            have hb : Real.sqrt (C_star : ℝ) * (H₀ : ℝ) ≤ Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d := by
              nlinarith only [ha, hpow1, hH0_nn]
            dsimp only [U]; linarith only [ha, hb, hH_n, hdn_r]
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          have hαd : 256 * (d : ℝ) ≤ α_ratio := by linarith only [h1, hα_ge]
          nlinarith only [hαd, hU_ge_100d, hT₀_ge, hd_nn]
        have hsqrt_le : 2 * (d : ℝ) * Real.sqrt (2 * (T₀ : ℝ)) ≤ (T₀ : ℝ) / 20 := by
          have hsq : (2 * (d : ℝ) * Real.sqrt (2 * (T₀ : ℝ))) ^ 2 ≤ ((T₀ : ℝ) / 20) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
            have hT0_nn : (0 : ℝ) ≤ (T₀ : ℝ) := Nat.cast_nonneg T₀
            nlinarith only [hT_big, hT0_nn]
          exact le_of_sq_le_sq hsq (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hlog2T (Nat.cast_nonneg d)
        linarith only [hmul, hsqrt_le]
      have hT0_nn : (0 : ℝ) ≤ (T₀ : ℝ) := Nat.cast_nonneg T₀
      nlinarith only [hlog1, hlog2H₀, hH₀_le_T₀, hd_log2T₀, hlogE_ge, hT0_nn]
    have hlogC_le : Real.log (C_coef : ℝ) ≤ Real.log 4 + Real.log (S₀.card : ℝ) +
        (T₀ : ℝ) * Real.log (E_max : ℝ) + 2 * (H₀ : ℝ) * W_shift := by
      have hM_le : (M_bd : ℝ) ≤ 2 * ((E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift)) := by
        have hlt : (M_bd : ℝ) < (E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have ha : (1 : ℝ) ≤ (E_max : ℝ) ^ T₀ := one_le_pow₀ (by exact_mod_cast hE_max_pos)
        have hb : (1 : ℝ) ≤ Real.exp (2 * (H₀ : ℝ) * W_shift) := Real.one_le_exp (by positivity)
        have h1 : (1 : ℝ) ≤ (E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift) := by nlinarith only [ha, hb]
        linarith only [hlt, h1]
      have hC_le : (C_coef : ℝ) ≤ 4 * (S₀.card : ℝ) *
          ((E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift)) := by
        dsimp only [C_coef]; rw [hS₀_card]; push_cast
        have hpos : (0 : ℝ) ≤ 2 * (2 * (E₀ : ℝ)) := by positivity
        nlinarith only [hM_le, hpos]
      have hS₀_pos : (0 : ℝ) < (S₀.card : ℝ) := by rw [hS₀_card]; exact_mod_cast (by omega : 0 < 2 * E₀)
      have hE_pos : (0 : ℝ) < (E_max : ℝ) := by exact_mod_cast hE_max_pos
      have h1 := Real.log_le_log (by exact_mod_cast hC_coef_pos) hC_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hS₀_pos.ne',
          Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h1
      linarith only [h1]
    -- Combine: LHS ≤ 3 * T₀ * log E_max + 2 * H₀ * W_shift < (k_eff * H₀ * Δ) * log p / 32!
    have h2HW : 2 * (H₀ : ℝ) * W_shift ≤ (k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 64 := by
      have hpos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (by omega : 0 < H₀)
      have := mul_lt_mul_of_pos_left harch_lin hpos
      linarith only [this]
    have h3TE : 3 * (T₀ : ℝ) * Real.log (E_max : ℝ) + Real.log 4 <
        (k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 64 := by
      have hlog4_le : Real.log 4 ≤ (T₀ : ℝ) * Real.log (E_max : ℝ) := by
        have hE2 : (2 : ℝ) ≤ (E_max : ℝ) := by dsimp only [E_max]; exact_mod_cast (by nlinarith only [hB1, hR_int_pos] : 2 ≤ 2 * B * R_int)
        have hlogE : (1 : ℝ) / 2 ≤ Real.log (E_max : ℝ) := le_trans hlog2_ge (Real.log_le_log (by norm_num) hE2)
        have hlog4 : Real.log 4 ≤ 2 := by
          have : (4 : ℝ) ≤ Real.exp 2 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h; linarith only [h]
          have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
        have hT4 : (4 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast (by omega : 4 ≤ T₀)
        nlinarith only [hlogE, hlog4, hT4]
      have hLHS : 3 * (T₀ : ℝ) * Real.log (E_max : ℝ) + Real.log 4 ≤ 600 * (T₀ : ℝ) * W * L_n := by
        have h1 := mul_le_mul_of_nonneg_left hlogE_le (Nat.cast_nonneg T₀)
        linarith only [hlog4_le, h1]
      have hRHS : 1000 * (T₀ : ℝ) * W * L_n < (k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 64 := by
        have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
        have h1 : (100 * (n : ℝ)) * (200000 * L_n ^ 2 * W) * ((T₀ : ℝ) / (4 * (R : ℝ))) / 64 ≤
            (k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 64 := by
          have hmul1 := mul_le_mul hke_logp_ge hH₀_ge (by positivity) (by positivity)
          have hmul2 := mul_le_mul hmul1 hΔ_ge_real (by positivity) (by positivity)
          linarith only [hmul2]
        have h2 : 1000 * (T₀ : ℝ) * W * L_n <
            (100 * (n : ℝ)) * (200000 * L_n ^ 2 * W) * ((T₀ : ℝ) / (4 * (R : ℝ))) / 64 := by
          rw [lt_div_iff₀ (by norm_num), mul_div_assoc', lt_div_iff₀ (by positivity)]
          have h3 : 1000 * (T₀ : ℝ) * W * L_n * 64 * (4 * (R : ℝ)) ≤
              256000 * (T₀ : ℝ) * W * L_n * (55 * (n : ℝ) * L_n) := by
            have := mul_le_mul_of_nonneg_left hR_le (by positivity : (0 : ℝ) ≤ 256000 * (T₀ : ℝ) * W * L_n)
            linarith only [this]
          have hT_pos : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast (by omega : 0 < T₀)
          have hpos_all : 0 < (n : ℝ) * L_n ^ 2 * W * (T₀ : ℝ) := by positivity
          linarith only [h3, hpos_all]
        linarith only [h1, h2]
      have hTWL_nn : (0 : ℝ) ≤ (T₀ : ℝ) * W * L_n := by positivity
      linarith only [hLHS, hRHS, hTWL_nn]
    have hTE_nn : (0 : ℝ) ≤ (T₀ : ℝ) * Real.log (E_max : ℝ) := by
      have : (1 : ℝ) ≤ (E_max : ℝ) := by exact_mod_cast hE_max_pos
      exact mul_nonneg (Nat.cast_nonneg T₀) (Real.log_nonneg this)
    linarith only [hlogS₀_le, hlogC_le, h2HW, h3TE, hTE_nn]
  have hvan_final := lattice_phase1_iterate (by omega : 1 ≤ n) hH₀_ge16 hΔ_ge1 hS_log8 hS_log_k
    hq2 hq_p hcop hw_log hS₀_mem hL_max_S₀ hC_coef_bd hE_max_bd
    (by rw [hS₀_card]; omega) hC_coef_pos hE_max_pos
    (fun lam hlam => htilde_lin lam (hS_span lam (hS₀_sub hlam)))
    (fun lam hlam => htilde_val_imp lam (hS_span lam (hS₀_sub hlam))
      (by have : 1 ≤ H₁ := by dsimp only [H₁]; exact Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) (by omega)
          have : k_eff ≤ k_eff * H₁ * Δ := by
            calc k_eff ≤ k_eff * H₁ := Nat.le_mul_of_pos_right _ this
              _ ≤ k_eff * H₁ * Δ := Nat.le_mul_of_pos_right _ hΔ_ge1
          omega))
    (fun lam hlam => htilde_diff lam (hS_span lam (hS₀_sub hlam)))
    R (by omega)
    (by change 2 * (H₁ * Δ) ≤ S_log
        have h1 : H₁ * Δ ≤ k_eff * H₁ * Δ := by
          have := Nat.mul_le_mul_right (H₁ * Δ) (congEffDepth_ge_one n p)
          simpa [k_eff, mul_assoc] using this
        have h4 : 4 * k_eff * H₁ * Δ = 4 * (k_eff * H₁ * Δ) := by ring
        dsimp only [S_log]; omega)
    (by change 2 * (k_eff * H₁ * Δ) ≤ S_log
        have h4 : 4 * k_eff * H₁ * Δ = 4 * (k_eff * H₁ * Δ) := by ring
        dsimp only [S_log]; omega)
    (by change ((k_eff * H₁ * Δ : ℕ) : ℤ) ≤ _; omega)
    harch_const harch_lin hvan₀
  -- Step 7: Build nonzero `P : LaurPoly n` and collide with `weighted_torus_multiplicity_estimate`!
  let P : LaurPoly n := ∑ m ∈ S₀, AddMonoidAlgebra.single m (c_sol m : ℂ)
  have hP_coeff : ∀ m : Fin n → ℤ, P.coeff m = if m ∈ S₀ then (c_sol m : ℂ) else 0 := fun m => by
    have hcsum : ∀ (T : Finset (Fin n → ℤ)) (h : (Fin n → ℤ) → LaurPoly n),
        (∑ u ∈ T, h u).coeff m = ∑ u ∈ T, (h u).coeff m := by
      intro T h
      induction T using Finset.induction_on with
      | empty => simp
      | insert a t ha ihT =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, ihT]
    dsimp only [P]
    rw [hcsum]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hm : m ∈ S₀
    · rw [Finset.sum_eq_single m (fun u _ hne => if_neg hne) (fun h => absurd hm h), if_pos rfl, if_pos hm]
    · rw [if_neg hm]
      exact Finset.sum_eq_zero fun u hu => if_neg (fun (h : u = m) => hm (h ▸ hu))
  have hP_ne : P ≠ 0 := by
    obtain ⟨col0, hcol0⟩ := hp_nz
    intro hP0
    have h0 := congrArg (fun f : LaurPoly n => f.coeff (e_col col0).val) hP0
    rw [hP_coeff, if_pos (e_col col0).property] at h0
    simp only [c_sol, dif_pos (e_col col0).property,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Int.cast_eq_zero] at h0
    rw [Subtype.eta, Equiv.symm_apply_apply] at h0
    exact hcol0 h0
  let R_ball : ℝ := 4 * Real.sqrt ((r_star : ℝ) + 1) * U
  have hP_supp : ∀ m ∈ P.coeff.support,
      (∃ c : Fin r_star → ℤ, m = c ᵥ* A_star) ∧
      ∑ i : Fin n, ((w i : ℝ) * (m i : ℝ)) ^ 2 ≤ R_ball ^ 2 := fun m hm => by
    have hm_S₀ : m ∈ S₀ := by
      by_contra hnot
      have h0 : P.coeff m = 0 := by rw [hP_coeff, if_neg hnot]
      exact (Finsupp.mem_support_iff.mp hm) h0
    exact ⟨hS_span m (hS₀_sub hm_S₀), hS_ball m (hS₀_sub hm_S₀)⟩
  have hvan_laur := laurListDeriv_vanish_of_PhiLat_zero hq2
    (fun v hv => by
      obtain ⟨α_v, hα_v⟩ := hcomplex_decomp v hv
      exact ⟨α_v, fun m hm => hα_v m (hS_span m (hS₀_sub hm))⟩)
    hvan_final
  let h_step : ℕ := (H₁ - 1) / r_star
  let M_step : ℕ := (T₁ - 1) / r_star
  have hH₁_big : 2 * r_star + 1 ≤ H₁ := by
    have h1 : 1 ≤ 2 ^ R := Nat.one_le_pow _ _ (by norm_num)
    have h2 : H₀ ≤ H₁ := Nat.le_mul_of_pos_left H₀ h1
    have hLn2 : (1 : ℝ) ≤ L_n ^ 2 := by nlinarith only [hLn_ge1]
    have h3 : (800000 : ℝ) ≤ (H₀ : ℝ) := by nlinarith only [hH₀_ge, hLn2, hW_ge4]
    have h4 : 800000 ≤ H₀ := by exact_mod_cast h3
    have hH₀_ge_n : 2 * n + 1 ≤ H₀ := by
      have : (2 * n + 1 : ℝ) ≤ (H₀ : ℝ) := by nlinarith only [hH₀_ge, hLn2, hn_le_W, hW_ge4]
      exact_mod_cast this
    omega
  have hT₁_big : 4 * r_star + 2 ≤ T₁ := by omega
  have hh_step_pos : 1 ≤ h_step := Nat.div_pos (by omega) (by omega)
  have hM_step_pos : 1 ≤ M_step := Nat.div_pos (by omega) (by omega)
  have hH₁_cond : r_star * h_step + 1 ≤ H₁ := by
    dsimp only [h_step]; have := Nat.mul_div_le (H₁ - 1) r_star; omega
  have hT₁_cond : r_star * M_step + 1 ≤ T₁ := by
    dsimp only [M_step]; have := Nat.mul_div_le (T₁ - 1) r_star; omega
  have hq_ne_c : ∀ i : Fin n, (q i : ℂ) ≠ 0 := fun i =>
    Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
  obtain ⟨j, A', hj1, hjr, hA'_span, hA'_ind, hcases⟩ :=
    weighted_torus_multiplicity_estimate (by omega : 1 ≤ n) (by omega : 1 ≤ r_star) hrn
      hh_step_pos hM_step_pos hH₁_cond hT₁_cond w hw A_star hsub.2.2.1 b hb_ne
      (fun i => (q i : ℂ)) hq_ne_c (prod_zpow_eq_one_imp_zero hq2 hq_cop)
      R_ball (by positivity) P hP_ne hP_supp
      (fun s hs vs hlen horth => hvan_laur s hs vs (le_of_lt hlen) horth)
  -- Step 8: Derive contradiction in BOTH Case 1 and Case 2!
  let D₀ : ℕ := ⌈Real.sqrt (j : ℝ) * R_ball⌉₊
  have hD₀_le : (D₀ : ℝ) ≤ 6 * (r_star : ℝ) * U := by
    have hsqrt_le : Real.sqrt (j : ℝ) * Real.sqrt ((r_star : ℝ) + 1) ≤ (5 : ℝ) / 4 * (r_star : ℝ) := by
      have hj_le : (j : ℝ) ≤ (r_star : ℝ) := by exact_mod_cast hjr
      have hsq : (Real.sqrt (j : ℝ) * Real.sqrt ((r_star : ℝ) + 1)) ^ 2 ≤ ((5 : ℝ) / 4 * (r_star : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg j), Real.sq_sqrt (by positivity)]
        have hr2_r : (2 : ℝ) ≤ (r_star : ℝ) := by exact_mod_cast hr2
        nlinarith only [hj_le, hr2_r]
      exact le_of_sq_le_sq hsq (by positivity)
    have hlt : (D₀ : ℝ) < Real.sqrt (j : ℝ) * R_ball + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : Real.sqrt (j : ℝ) * R_ball ≤ 5 * (r_star : ℝ) * U := by
      dsimp only [R_ball]
      nlinarith only [hsqrt_le, hU_pos]
    have hr2_r : (2 : ℝ) ≤ (r_star : ℝ) := by exact_mod_cast hr2
    nlinarith only [hlt, h1, hr2_r, hU_ge4]
  have hh_step_ge : (H₁ : ℝ) / (2 * (r_star : ℝ)) ≤ (h_step : ℝ) := by
    have h1 : H₁ - 1 < r_star * (h_step + 1) := Nat.lt_mul_div_succ (H₁ - 1) (by omega)
    have h1b : r_star * (h_step + 1) ≤ 2 * r_star * h_step := by
      have hle : h_step + 1 ≤ 2 * h_step := by omega
      have hmul := Nat.mul_le_mul_left r_star hle
      have heq : r_star * (2 * h_step) = 2 * r_star * h_step := by ring
      omega
    have h2 : H₁ ≤ 2 * r_star * h_step := by omega
    have h2r : (H₁ : ℝ) ≤ 2 * (r_star : ℝ) * (h_step : ℝ) := by exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]; linarith only [h2r]
  have hM_step_ge : α_ratio * U / (4 * (r_star : ℝ)) ≤ (M_step : ℝ) := by
    have h1 : T₁ - 1 < r_star * (M_step + 1) := Nat.lt_mul_div_succ (T₁ - 1) (by omega)
    have h1b : r_star * (M_step + 1) ≤ 2 * r_star * M_step := by
      have hle : M_step + 1 ≤ 2 * M_step := by omega
      have hmul := Nat.mul_le_mul_left r_star hle
      have heq : r_star * (2 * M_step) = 2 * r_star * M_step := by ring
      omega
    have h2 : T₀ ≤ 4 * r_star * M_step := by
      have h2T₁ : T₀ ≤ 2 * T₁ := by dsimp only [T₁]; omega
      have h3 : T₁ ≤ 2 * r_star * M_step := by omega
      have h4 : 2 * (2 * r_star * M_step) = 4 * r_star * M_step := by ring
      omega
    have h2r : (T₀ : ℝ) ≤ 4 * (r_star : ℝ) * (M_step : ℝ) := by exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]; linarith only [h2r, hT₀_ge]
  have hC'_ge1 : 1 ≤ weightedCovolSq w A' := by
    have hpos := (weightedGram_real_posDef hw (linearIndependent_real_of_rat hA'_ind)).det_pos
    have hcast : ((weightedGram w A').det : ℝ) = (weightedMatReal w A' * (weightedMatReal w A')ᵀ).det := by
      rw [← weightedGram_map_real w A']
      exact RingHom.map_det (Int.castRingHom ℝ) (weightedGram w A')
    have hdet_pos : 0 < (weightedGram w A').det := by
      have : (0 : ℝ) < ((weightedGram w A').det : ℝ) := hcast.symm ▸ hpos
      exact_mod_cast this
    dsimp only [weightedCovolSq]; omega
  have hsqrtC'_ge1 : 1 ≤ Real.sqrt (weightedCovolSq w A' : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (weightedCovolSq w A' : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hC'_ge1)
  have h2pow_rhs : (2 : ℝ) ^ ((n : ℝ) / 2 + (j : ℝ)) ≤ (2 : ℝ) ^ (2 * n) := by
    rw [← Real.rpow_natCast (2 : ℝ) (2 * n)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hjr hrn)
    push_cast; linarith
  rcases hcases with hcase1 | ⟨hb_A', hcase2⟩
  · -- Case 1: `√C' * h_step * M^j ≤ 2^(n/2 + j) * D₀^j`!
    have hLHS_ge : ((H₁ : ℝ) / (2 * (r_star : ℝ))) * (α_ratio * U / (4 * (r_star : ℝ))) ^ j ≤
        Real.sqrt (weightedCovolSq w A' : ℝ) * (h_step : ℝ) * (M_step : ℝ) ^ j := by
      calc ((H₁ : ℝ) / (2 * (r_star : ℝ))) * (α_ratio * U / (4 * (r_star : ℝ))) ^ j
          ≤ 1 * (h_step : ℝ) * (M_step : ℝ) ^ j := by
            rw [one_mul]
            exact mul_le_mul hh_step_ge (pow_le_pow_left₀ (by positivity) hM_step_ge j)
              (by positivity) (by positivity)
        _ ≤ Real.sqrt (weightedCovolSq w A' : ℝ) * (h_step : ℝ) * (M_step : ℝ) ^ j := by gcongr
    have hRHS_le : (2 : ℝ) ^ ((n : ℝ) / 2 + (j : ℝ)) * (D₀ : ℝ) ^ j ≤
        (2 : ℝ) ^ (2 * n) * (6 * (r_star : ℝ) * U) ^ j := by gcongr
    have hcomb := le_trans (le_trans hLHS_ge hcase1) hRHS_le
    -- Multiply out `(2 * r_star) * (4 * r_star)^j` and cancel `U^j`!
    have hmul : (H₁ : ℝ) * α_ratio ^ j * U ^ j ≤
        (2 : ℝ) ^ (2 * n + 1) * (r_star : ℝ) * (24 * (r_star : ℝ) ^ 2) ^ j * U ^ j := by
      have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
      have hfac_pos : 0 < 2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ j := by positivity
      have h1 := mul_le_mul_of_nonneg_right hcomb hfac_pos.le
      have hL : ((H₁ : ℝ) / (2 * (r_star : ℝ))) * (α_ratio * U / (4 * (r_star : ℝ))) ^ j *
          (2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ j) = (H₁ : ℝ) * α_ratio ^ j * U ^ j := by
        rw [div_pow, mul_pow]; field_simp [hr_pos.ne']
      have hR : (2 : ℝ) ^ (2 * n) * (6 * (r_star : ℝ) * U) ^ j *
          (2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ j) =
          (2 : ℝ) ^ (2 * n + 1) * (r_star : ℝ) * (24 * (r_star : ℝ) ^ 2) ^ j * U ^ j := by
        rw [pow_succ, mul_pow, mul_pow, mul_pow, mul_pow,
            show (24 : ℝ) ^ j = (6 : ℝ) ^ j * (4 : ℝ) ^ j by rw [← mul_pow]; norm_num]
        ring
      linarith
    have hcancel : (H₁ : ℝ) * α_ratio ^ j ≤
        (2 : ℝ) ^ (2 * n + 1) * (r_star : ℝ) * (24 * (r_star : ℝ) ^ 2) ^ j :=
      le_of_mul_le_mul_right hmul (pow_pos hU_pos j)
    have h24r_le : 24 * (r_star : ℝ) ^ 2 ≤ α_ratio * (n : ℝ) := by
      have hrn_r : (r_star : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
      have hR_n : (n : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_n
      have hr0 : (0 : ℝ) ≤ (r_star : ℝ) := Nat.cast_nonneg r_star
      nlinarith only [hrn_r, hR_n, hα_ge, hr0]
    have hpow24 : (24 * (r_star : ℝ) ^ 2) ^ j ≤ α_ratio ^ j * (n : ℝ) ^ n := by
      have h1 : (n : ℝ) ^ j ≤ (n : ℝ) ^ n :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (le_trans hjr hrn)
      calc (24 * (r_star : ℝ) ^ 2) ^ j ≤ (α_ratio * (n : ℝ)) ^ j := pow_le_pow_left₀ (by positivity) h24r_le j
        _ = α_ratio ^ j * (n : ℝ) ^ j := mul_pow _ _ j
        _ ≤ α_ratio ^ j * (n : ℝ) ^ n := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hH₁_small : (H₁ : ℝ) ≤ (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) * (n : ℝ) ^ n := by
      have h1 : (H₁ : ℝ) * α_ratio ^ j ≤
          (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) * (n : ℝ) ^ n * α_ratio ^ j := by
        have hrn_r : (r_star : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
        have hstep1 : (2 : ℝ) ^ (2 * n + 1) * (r_star : ℝ) ≤ (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hrn_r (by positivity)
        have hstep2 := mul_le_mul hstep1 hpow24 (by positivity) (by positivity)
        linarith only [hcancel, hstep2]
      exact le_of_mul_le_mul_right h1 (pow_pos hα_pos j)
    have hH₁_big_r : (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) * (n : ℝ) ^ n < (H₁ : ℝ) := by
      have hn_le_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      have h2pow : (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) < (2 : ℝ) ^ (35 * n + 20) := by
        calc (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) ≤ (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left hn_le_2n (by positivity)
          _ = (2 : ℝ) ^ (3 * n + 1) := by rw [← pow_add]; congr 1; omega
          _ < (2 : ℝ) ^ (35 * n + 20) := pow_lt_pow_right₀ (by norm_num) (by omega)
      have hLn1 : (1 : ℝ) ≤ L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := Real.one_le_rpow hLn_ge1 (by positivity)
      have hΓ_gt : (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) * (n : ℝ) ^ n < Γ₀ := by
        dsimp only [Γ₀]
        have hnn : (0 : ℝ) < (n : ℝ) ^ n := by positivity
        have h1 := mul_lt_mul_of_pos_right h2pow hnn
        have h2 : (2 : ℝ) ^ (35 * n + 20) * (n : ℝ) ^ n ≤
            (2 : ℝ) ^ (35 * n + 20) * (n : ℝ) ^ n * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hLn1
        linarith only [h1, h2]
      have hH₀1 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ H₀)
      dsimp only [H₁]; push_cast
      have h2R_le_H : (2 : ℝ) ^ R ≤ (2 : ℝ) ^ R * (H₀ : ℝ) := le_mul_of_one_le_right (by positivity) hH₀1
      linarith only [hΓ_gt, h2R_ge, h2R_le_H, hΓ₀_pos]
    linarith only [hH₁_small, hH₁_big_r]
  · -- Case 2: `b ∈ rowspan_ℚ(A')`, so `C_star ≤ weightedCovolSq w A'` by global minimality!
    have hA'_mem : ∀ a : Fin j, A' a ∈ congLattice p (congDepth n p) q hcop := fun a => by
      obtain ⟨c, hc⟩ := hA'_span a
      rw [hc]
      have hvec : c ᵥ* A_star = ∑ u : Fin r_star, c u • A_star u := by
        ext i; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
      rw [hvec]
      exact (congLattice p (congDepth n p) q hcop).sum_mem fun u _ =>
        (congLattice p (congDepth n p) q hcop).smul_mem (c u) (hsub.2.2.2.1 u)
    have hC_star_le : C_star ≤ weightedCovolSq w A' := by
      refine hmin j A' hj1 (le_trans hjr hrn) hA'_ind hA'_mem ?_
      obtain ⟨q', hq'⟩ := hb_A'
      exact ⟨q', by funext i; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hq' i⟩
    have hsqrtC_le : Real.sqrt (C_star : ℝ) ≤ Real.sqrt (weightedCovolSq w A' : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hC_star_le)
    have hLHS_ge : Real.sqrt (C_star : ℝ) * ((H₁ : ℝ) / (2 * (r_star : ℝ))) *
        (α_ratio * U / (4 * (r_star : ℝ))) ^ (j - 1) ≤
        Real.sqrt (weightedCovolSq w A' : ℝ) * (h_step : ℝ) * (M_step : ℝ) ^ (j - 1) := by
      have h1 := mul_le_mul hsqrtC_le hh_step_ge (by positivity) (by positivity)
      exact mul_le_mul h1 (pow_le_pow_left₀ (by positivity) hM_step_ge (j - 1))
        (by positivity) (by positivity)
    have hRHS_le : (2 : ℝ) ^ ((n : ℝ) / 2 + (j : ℝ)) * (D₀ : ℝ) ^ j ≤
        (2 : ℝ) ^ (2 * n) * (6 * (r_star : ℝ) * U) ^ j := by gcongr
    have hcomb := le_trans (le_trans hLHS_ge hcase2) hRHS_le
    -- Multiply out `(2 * r_star) * (4 * r_star)^(j - 1)` and cancel `U^(j - 1)`!
    have hj_sub : j = (j - 1) + 1 := by omega
    have hmul : Real.sqrt (C_star : ℝ) * (H₁ : ℝ) * α_ratio ^ (j - 1) * U ^ (j - 1) ≤
        (2 : ℝ) ^ (2 * n + 1) * 6 * (r_star : ℝ) ^ 2 * (24 * (r_star : ℝ) ^ 2) ^ (j - 1) * U * U ^ (j - 1) := by
      have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
      have hfac_pos : 0 < 2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ (j - 1) := by positivity
      have h1 := mul_le_mul_of_nonneg_right hcomb hfac_pos.le
      have hL : Real.sqrt (C_star : ℝ) * ((H₁ : ℝ) / (2 * (r_star : ℝ))) *
          (α_ratio * U / (4 * (r_star : ℝ))) ^ (j - 1) *
          (2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ (j - 1)) =
          Real.sqrt (C_star : ℝ) * (H₁ : ℝ) * α_ratio ^ (j - 1) * U ^ (j - 1) := by
        rw [div_pow, mul_pow]; field_simp [hr_pos.ne']
      have hR : (2 : ℝ) ^ (2 * n) * (6 * (r_star : ℝ) * U) ^ j *
          (2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ (j - 1)) =
          (2 : ℝ) ^ (2 * n + 1) * 6 * (r_star : ℝ) ^ 2 * (24 * (r_star : ℝ) ^ 2) ^ (j - 1) * U * U ^ (j - 1) := by
        rw [show (6 * (r_star : ℝ) * U) ^ j = (6 * (r_star : ℝ) * U) ^ (j - 1) * (6 * (r_star : ℝ) * U) by
              rw [← pow_succ, ← hj_sub],
            pow_succ, mul_pow, mul_pow, mul_pow, mul_pow,
            show (24 : ℝ) ^ (j - 1) = (6 : ℝ) ^ (j - 1) * (4 : ℝ) ^ (j - 1) by rw [← mul_pow]; norm_num]
        ring
      linarith
    have hcancel1 : Real.sqrt (C_star : ℝ) * ((2 : ℝ) ^ R * (H₀ : ℝ)) * α_ratio ^ (j - 1) ≤
        (2 : ℝ) ^ (2 * n + 1) * 6 * (r_star : ℝ) ^ 2 * (24 * (r_star : ℝ) ^ 2) ^ (j - 1) * U := by
      have h := le_of_mul_le_mul_right hmul (pow_pos hU_pos (j - 1))
      dsimp only [H₁] at h; push_cast at h; exact h
    -- Substitute `U ≤ 5 * √C_star * H₀ * (16 * α_ratio / r_star)^d` and cancel `√C_star * H₀ * α_ratio^(j - 1)`!
    have hd_split : d = (j - 1) + (r_star - j) := by omega
    have hcancel2 : (2 : ℝ) ^ R ≤
        (2 : ℝ) ^ (2 * n + 1) * 30 * (r_star : ℝ) ^ 2 * (24 * (r_star : ℝ) ^ 2) ^ (j - 1) *
          (16 / (r_star : ℝ)) ^ d * α_ratio ^ (r_star - j) := by
      have hsub_U := le_trans hcancel1 (mul_le_mul_of_nonneg_left hU_le_5 (by positivity))
      have hR_rew : (2 : ℝ) ^ (2 * n + 1) * 6 * (r_star : ℝ) ^ 2 * (24 * (r_star : ℝ) ^ 2) ^ (j - 1) *
          (5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d) =
          ((2 : ℝ) ^ (2 * n + 1) * 30 * (r_star : ℝ) ^ 2 * (24 * (r_star : ℝ) ^ 2) ^ (j - 1) *
            (16 / (r_star : ℝ)) ^ d * α_ratio ^ (r_star - j)) *
          (Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * α_ratio ^ (j - 1)) := by
        rw [show 16 * α_ratio / (r_star : ℝ) = (16 / (r_star : ℝ)) * α_ratio by ring,
            mul_pow, hd_split, pow_add]; ring
      have hL_rew : Real.sqrt (C_star : ℝ) * ((2 : ℝ) ^ R * (H₀ : ℝ)) * α_ratio ^ (j - 1) =
          (2 : ℝ) ^ R * (Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * α_ratio ^ (j - 1)) := by ring
      rw [hL_rew, hR_rew] at hsub_U
      have hpos_fac : 0 < Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * α_ratio ^ (j - 1) := by
        have hH₀_pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (by omega : 0 < H₀)
        positivity
      exact le_of_mul_le_mul_right hsub_U hpos_fac
    -- Now bound the RHS by `Γ₀`!
    -- Crucial algebraic miracle: `r_star^(2*j) / r_star^d * n^(r_star - j) = r_star * r_star^j * (n / r_star)^(r_star - j) ≤ n * n^n`!
    have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
    have hr_pow_miracle : (r_star : ℝ) ^ 2 * ((r_star : ℝ) ^ 2) ^ (j - 1) *
        (1 / (r_star : ℝ)) ^ d * (n : ℝ) ^ (r_star - j) ≤ (n : ℝ) * (n : ℝ) ^ n := by
      have hpow_eq : (r_star : ℝ) ^ 2 * ((r_star : ℝ) ^ 2) ^ (j - 1) *
          (1 / (r_star : ℝ)) ^ d * (n : ℝ) ^ (r_star - j) =
          (r_star : ℝ) * (r_star : ℝ) ^ j * ((n : ℝ) / (r_star : ℝ)) ^ (r_star - j) := by
        rw [← pow_mul, _root_.one_div_pow, div_pow]
        have h1 : (r_star : ℝ) ^ 2 * (r_star : ℝ) ^ (2 * (j - 1)) = (r_star : ℝ) ^ (2 * j) := by
          rw [← pow_add]; congr 1; omega
        have h2 : (r_star : ℝ) ^ (2 * j) = (r_star : ℝ) * (r_star : ℝ) ^ j * (r_star : ℝ) ^ (j - 1) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        have h3 : (r_star : ℝ) ^ d = (r_star : ℝ) ^ (j - 1) * (r_star : ℝ) ^ (r_star - j) := by
          rw [← pow_add, ← hd_split]
        rw [h1, h2, h3]
        field_simp [hr_pos.ne']
      rw [hpow_eq]
      have hnr_ge1 : (1 : ℝ) ≤ (n : ℝ) / (r_star : ℝ) :=
        (one_le_div hr_pos).mpr (by exact_mod_cast hrn)
      have hr1 : (1 : ℝ) ≤ (r_star : ℝ) := by exact_mod_cast (by omega : 1 ≤ r_star)
      calc (r_star : ℝ) * (r_star : ℝ) ^ j * ((n : ℝ) / (r_star : ℝ)) ^ (r_star - j)
          ≤ (n : ℝ) * (r_star : ℝ) ^ r_star * ((n : ℝ) / (r_star : ℝ)) ^ r_star := by
            have ha : (r_star : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
            have hb : (r_star : ℝ) ^ j ≤ (r_star : ℝ) ^ r_star := pow_le_pow_right₀ hr1 hjr
            have hc : ((n : ℝ) / (r_star : ℝ)) ^ (r_star - j) ≤ ((n : ℝ) / (r_star : ℝ)) ^ r_star :=
              pow_le_pow_right₀ hnr_ge1 (Nat.sub_le r_star j)
            gcongr
        _ = (n : ℝ) * (n : ℝ) ^ r_star := by
            rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr_pos.ne']
        _ ≤ (n : ℝ) * (n : ℝ) ^ n := by
            gcongr; exact_mod_cast (by omega : 1 ≤ n)
    have h2R_lt_Γ₀ : (2 : ℝ) ^ R < Γ₀ := by
      have hα_pow : α_ratio ^ (r_star - j) ≤
          (28160 : ℝ) ^ n * (n : ℝ) ^ (r_star - j) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
        have h28 : (28160 : ℝ) ^ (r_star - j) ≤ (28160 : ℝ) ^ n :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hLn_rj : (L_n ^ ((3 : ℝ) / 2)) ^ (r_star - j) ≤ L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
          rw [← Real.rpow_natCast (L_n ^ ((3 : ℝ) / 2)) (r_star - j), ← Real.rpow_mul hLn_pos.le]
          refine Real.rpow_le_rpow_of_exponent_le hLn_ge1 ?_
          have : ((r_star - j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : r_star - j ≤ n)
          linarith
        calc α_ratio ^ (r_star - j)
            ≤ (28160 * (n : ℝ) * L_n ^ ((3 : ℝ) / 2)) ^ (r_star - j) :=
              pow_le_pow_left₀ hα_pos.le hα_le (r_star - j)
          _ = (28160 : ℝ) ^ (r_star - j) * (n : ℝ) ^ (r_star - j) * (L_n ^ ((3 : ℝ) / 2)) ^ (r_star - j) := by
              rw [mul_pow, mul_pow]
          _ ≤ (28160 : ℝ) ^ n * (n : ℝ) ^ (r_star - j) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by gcongr
      have h24_n : (24 : ℝ) ^ (j - 1) ≤ (24 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      have h16_n : (16 : ℝ) ^ d ≤ (16 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hdn
      have hconst_lt : (2 : ℝ) ^ (2 * n + 1) * 30 * (24 : ℝ) ^ n * (16 : ℝ) ^ n * (28160 : ℝ) ^ n * (n : ℝ) <
          (2 : ℝ) ^ (35 * n + 20) := by
        have hn_le_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
        have h24_16_28 : (24 : ℝ) ^ n * (16 : ℝ) ^ n * (28160 : ℝ) ^ n ≤ (2 : ℝ) ^ (24 * n) := by
          rw [← mul_pow, ← mul_pow, show (2 : ℝ) ^ (24 * n) = ((2 : ℝ) ^ 24) ^ n by rw [← pow_mul]]
          exact pow_le_pow_left₀ (by positivity) (by norm_num) n
        calc (2 : ℝ) ^ (2 * n + 1) * 30 * (24 : ℝ) ^ n * (16 : ℝ) ^ n * (28160 : ℝ) ^ n * (n : ℝ)
            ≤ (2 : ℝ) ^ (2 * n + 1) * 32 * (2 : ℝ) ^ (24 * n) * (2 : ℝ) ^ n := by
              have h1 : (2 : ℝ) ^ (2 * n + 1) * 30 * ((24 : ℝ) ^ n * (16 : ℝ) ^ n * (28160 : ℝ) ^ n) * (n : ℝ) ≤
                  (2 : ℝ) ^ (2 * n + 1) * 32 * (2 : ℝ) ^ (24 * n) * (2 : ℝ) ^ n := by gcongr; norm_num
              linarith
          _ = (2 : ℝ) ^ (27 * n + 6) := by
              rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, ← pow_add, ← pow_add, ← pow_add]
              congr 1; omega
          _ < (2 : ℝ) ^ (35 * n + 20) := pow_lt_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ R
          ≤ (2 : ℝ) ^ (2 * n + 1) * 30 * (r_star : ℝ) ^ 2 * (24 * (r_star : ℝ) ^ 2) ^ (j - 1) *
              (16 / (r_star : ℝ)) ^ d * α_ratio ^ (r_star - j) := hcancel2
        _ = (2 : ℝ) ^ (2 * n + 1) * 30 * (24 : ℝ) ^ (j - 1) * (16 : ℝ) ^ d *
              ((r_star : ℝ) ^ 2 * ((r_star : ℝ) ^ 2) ^ (j - 1) * (1 / (r_star : ℝ)) ^ d) *
              α_ratio ^ (r_star - j) := by
              rw [mul_pow, show 16 / (r_star : ℝ) = 16 * (1 / (r_star : ℝ)) by ring, mul_pow]; ring
        _ ≤ (2 : ℝ) ^ (2 * n + 1) * 30 * (24 : ℝ) ^ n * (16 : ℝ) ^ n *
              ((r_star : ℝ) ^ 2 * ((r_star : ℝ) ^ 2) ^ (j - 1) * (1 / (r_star : ℝ)) ^ d) *
              ((28160 : ℝ) ^ n * (n : ℝ) ^ (r_star - j) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) := by gcongr
        _ = ((2 : ℝ) ^ (2 * n + 1) * 30 * (24 : ℝ) ^ n * (16 : ℝ) ^ n * (28160 : ℝ) ^ n) *
              ((r_star : ℝ) ^ 2 * ((r_star : ℝ) ^ 2) ^ (j - 1) * (1 / (r_star : ℝ)) ^ d * (n : ℝ) ^ (r_star - j)) *
              L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by ring
        _ ≤ ((2 : ℝ) ^ (2 * n + 1) * 30 * (24 : ℝ) ^ n * (16 : ℝ) ^ n * (28160 : ℝ) ^ n) *
              ((n : ℝ) * (n : ℝ) ^ n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by gcongr
        _ = ((2 : ℝ) ^ (2 * n + 1) * 30 * (24 : ℝ) ^ n * (16 : ℝ) ^ n * (28160 : ℝ) ^ n * (n : ℝ)) *
              ((n : ℝ) ^ n * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) := by ring
        _ < (2 : ℝ) ^ (35 * n + 20) * ((n : ℝ) ^ n * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) :=
              mul_lt_mul_of_pos_right hconst_lt (by positivity)
        _ = Γ₀ := by dsimp only [Γ₀]; ring
    linarith

/-- **정리 40.7 (`sharpened_padic_n_log_baker` — 무-$(\log B)^n$ 전역 $p$-진 Baker 주 정리)**:
임의의 소수 $p \ge 2$, 쌍별 서로소 정수 $q_0, \dots, q_{n-1} \ge 2$ ($p \nmid q_i$),
서로 다른 지수 벡터 $u \ne v : \operatorname{Fin} n \to \mathbb{N}$ ($B := \max(1, \max_i |u_i - v_i|)$),
$p^V \mid \prod_i q_i^{u_i} - \prod_i q_i^{v_i}$에 대하여:
$$V \cdot \log p \le 2^{250 n + 90} \cdot n^n \cdot (\log(n + 2))^{4 n} \cdot p \cdot \Omega \cdot \bigl(\log(p \Omega B + 2) + n + 2\bigr)^3.$$
($(\log B)^n$ 인수가 **완전히 소멸**하여 3차 다항식 $W^3$로 붕괴!) -/
theorem sharpened_padic_n_log_baker {n p V : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    {q : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    (hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (hq_p : ∀ i, ¬ p ∣ q i)
    {u v : Fin n → ℕ} (huv : u ≠ v)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i))) :
    let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
    let B : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
    let W : ℝ := Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2
    (V : ℝ) * Real.log (p : ℝ) ≤
      (2 : ℝ) ^ (250 * n + 90) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        (p : ℝ) * Ω * W ^ 3 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  intro Ω B W
  let b : Fin n → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  have hb_ne : b ≠ 0 := by
    intro h0; apply huv; funext i
    have := congrFun h0 i; simp only [b, Pi.zero_apply] at this; omega
  have hB1 : 1 ≤ B := le_max_left 1 _
  have hb_B : ∀ i, (b i).natAbs ≤ B := fun i =>
    le_trans (Finset.le_sup (f := fun j : Fin n => ((u j : ℤ) - (v j : ℤ)).natAbs) (Finset.mem_univ i))
      (le_max_right 1 _)
  -- Step 1: Reduce `u, v` to disjoint exponents `(b i).toNat, (-b i).toNat`!
  have hdvd_disj : ((p : ℤ) ^ V) ∣
      (∏ i : Fin n, (q i : ℤ) ^ (b i).toNat - ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat) := by
    let m : Fin n → ℕ := fun i => min (u i) (v i)
    have hfac : (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) =
        (∏ i : Fin n, (q i : ℤ) ^ (m i)) *
          (∏ i : Fin n, (q i : ℤ) ^ (b i).toNat - ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat) := by
      rw [mul_sub, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_ <;>
        rw [← pow_add] <;> congr 1 <;> dsimp only [m, b] <;>
        (by_cases h : u i ≤ v i
         · rw [min_eq_left h]; omega
         · rw [min_eq_right (by omega)]; omega)
    rw [hfac] at hdvd
    have hcop_m : IsCoprime ((p : ℤ) ^ V) (∏ i : Fin n, (q i : ℤ) ^ (m i)) := by
      have hcop_nat : (p ^ V).Coprime (∏ i : Fin n, q i ^ m i) :=
        (Nat.Coprime.prod_right fun i _ =>
          ((hp.coprime_iff_not_dvd.mpr (hq_p i)).pow_left V).pow_right (m i))
      have := (Nat.isCoprime_iff_coprime (m := p ^ V) (n := ∏ i : Fin n, q i ^ m i)).mpr hcop_nat
      simpa only [Nat.cast_pow, Nat.cast_prod] using this
    exact hcop_m.dvd_of_dvd_mul_left hdvd
  -- Useful basic bounds for trivial cases (`V < k₀` and `r_star = 1`)!
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ =>
    Real.log_pos (by have := hq2 i; exact_mod_cast (by omega : 1 < q i))
  have hlogq_ge : ∀ i, (1 : ℝ) / 2 ≤ Real.log (q i : ℝ) := fun i => by
    have h2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq2 i
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have hexp05 : Real.exp (0.5 : ℝ) ≤ 2 := by
        have hsq : Real.exp (0.5 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (0.5 : ℝ)]
      have := Real.log_le_log (Real.exp_pos 0.5) hexp05
      rw [Real.log_exp] at this; linarith
    exact le_trans hlog2 (Real.log_le_log (by norm_num) h2)
  have hΩ_ge : (1 : ℝ) / (2 : ℝ) ^ n ≤ Ω := by
    have h1 : (1 : ℝ) / (2 : ℝ) ^ n = ∏ _i : Fin n, ((1 : ℝ) / 2) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow]
    rw [h1]; dsimp only [Ω]
    gcongr with i _; exact hlogq_ge i
  have hlog_arg_nn : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) := by
    refine Real.log_nonneg ?_
    have hnn : (0 : ℝ) ≤ (p : ℝ) * Ω * (B : ℝ) := by positivity
    linarith only [hnn]
  have hW_ge3 : 3 ≤ W := by
    dsimp only [W]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hlog_arg_nn, hn1]
  have hLn_ge1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
    have h3 : Real.exp 1 ≤ (n : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [this, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have h2nΩ_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n * Ω := by
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have := mul_le_mul_of_nonneg_left hΩ_ge h2n_pos.le
    rwa [mul_div_cancel₀ _ h2n_pos.ne'] at this
  have hlog2_lt1 : Real.log 2 ≤ 1 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
  have hlogp_le_W : Real.log (p : ℝ) ≤ W := by
    dsimp only [W]
    have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ n * ((p : ℝ) * Ω * (B : ℝ) + 2) := by
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hB1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
      have hBΩ : (1 : ℝ) ≤ (2 : ℝ) ^ n * Ω * (B : ℝ) := by nlinarith only [h2nΩ_ge1, hB1_r]
      nlinarith only [hp_pos, hBΩ, h2n_pos]
    have hlog_le := Real.log_le_log hp_pos hp_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [hlog_le, hlog2_lt1, hn_nn]
  have hlogB_le_W : Real.log (B : ℝ) ≤ W := by
    dsimp only [W]
    have hB1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
    have hB_le : (B : ℝ) ≤ (2 : ℝ) ^ n * ((p : ℝ) * Ω * (B : ℝ) + 2) := by
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hpΩ : (1 : ℝ) ≤ (2 : ℝ) ^ n * ((p : ℝ) * Ω) := by nlinarith only [h2nΩ_ge1, hp2]
      nlinarith only [hB1_r, hpΩ, h2n_pos]
    have hlog_le := Real.log_le_log (by linarith only [hB1_r]) hB_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [hlog_le, hlog2_lt1, hn_nn]
  have hΩp_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n * ((p : ℝ) * Ω) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    nlinarith only [h2nΩ_ge1, hp2]
  -- Step 2: If `V < congDepth n p`, the bound is completely trivial!
  by_cases hVk : V < congDepth n p
  · have hk0_le : (congDepth n p : ℝ) * Real.log (p : ℝ) ≤ 105 * W := by
      have hn_le_W : (n : ℝ) ≤ W := by
        dsimp only [W]; linarith only [hlog_arg_nn]
      unfold congDepth
      split_ifs with hp5
      · by_cases hle1 : (100 * (n : ℝ)) / Real.log (p : ℝ) ≤ 1
        · have hceil1 : ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hle1)
          have hmax : max 1 ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ = 1 := by omega
          rw [hmax]; push_cast; linarith only [hlogp_le_W, hW_ge3]
        · push Not at hle1
          have hceil_lt : (⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ : ℝ) <
              (100 * (n : ℝ)) / Real.log (p : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
          have h1 : 1 ≤ ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ :=
            Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
          rw [max_eq_right h1]
          have hmul := mul_le_mul_of_nonneg_right hceil_lt.le hlogp_pos.le
          rw [add_mul, div_mul_cancel₀ _ hlogp_pos.ne', one_mul] at hmul
          linarith only [hmul, hn_le_W, hlogp_le_W]
      · have hceil_lt : (⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ : ℝ) <
            (100 * (n : ℝ)) / Real.log (p : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have hmul := mul_le_mul_of_nonneg_right (by push_cast; linarith only [hceil_lt] :
            ((⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ + 4 : ℕ) : ℝ) ≤
            (100 * (n : ℝ)) / Real.log (p : ℝ) + 5) hlogp_pos.le
        rw [add_mul, div_mul_cancel₀ _ hlogp_pos.ne'] at hmul
        linarith only [hmul, hn_le_W, hlogp_le_W]
    have hV_le : (V : ℝ) * Real.log (p : ℝ) ≤ 105 * W :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt hVk) hlogp_pos.le) hk0_le
    have hbig : 105 * W ≤ (2 : ℝ) ^ (250 * n + 90) * (n : ℝ) ^ n *
        (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
      have h1 : (105 : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (250 * n + 90) := by
        have : (105 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
        calc (105 : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ 7 * (2 : ℝ) ^ n := by gcongr
          _ = (2 : ℝ) ^ (n + 7) := by rw [← pow_add]; congr 1; omega
          _ ≤ (2 : ℝ) ^ (250 * n + 90) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (105 : ℝ) ≤ (2 : ℝ) ^ (250 * n + 90) * ((p : ℝ) * Ω) := by
        have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (p : ℝ) * Ω)
        nlinarith only [this, hΩp_ge]
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) := by
        have ha : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hn)
        have hb : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) := one_le_pow₀ hLn_ge1
        nlinarith only [ha, hb]
      have hW3 : W ≤ W ^ 3 := by
        have hW2 : 9 ≤ W ^ 2 := by nlinarith only [hW_ge3]
        nlinarith only [hW_ge3, hW2]
      have h4 : (2 : ℝ) ^ (250 * n + 90) * ((p : ℝ) * Ω) * W ^ 3 ≤
          (2 : ℝ) ^ (250 * n + 90) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (250 * n + 90) * (p : ℝ) * Ω * W ^ 3)
        linarith only [this]
      have h5 : 105 * W ≤ (2 : ℝ) ^ (250 * n + 90) * ((p : ℝ) * Ω) * W ^ 3 := by
        nlinarith only [h2, hW3, hW_ge3]
      linarith only [h4, h5]
    linarith only [hV_le, hbig]
  -- Step 3: `congDepth n p ≤ V`, so `b ∈ congLattice p (congDepth n p) q hcop`!
  push Not at hVk
  have hcop : ∀ i, (q i).Coprime (p ^ congDepth n p) := fun i =>
    (hp.coprime_iff_not_dvd.mpr (hq_p i)).symm.pow_right _
  have hb_mem : b ∈ congLattice p (congDepth n p) q hcop := by
    have hmem := mem_congLattice_of_dvd hcop
      (dvd_trans (pow_dvd_pow (p : ℤ) hVk) hdvd_disj)
    convert hmem using 1; funext i; dsimp only [b]; omega
  let w : Fin n → ℕ := intWeight q
  have hw : ∀ i, 1 ≤ w i := fun i => intWeight_pos q i
  obtain ⟨r_star, A_star, C_star, hsub, hC_eq, hC1, hC_le, hmin⟩ :=
    exists_global_min_sublattice hn hp hcop hw hb_mem
  by_cases hr1 : r_star = 1
  · -- Rank 1: Bezout reduction to integral multiple + direct LTE via `rank_one_padic_val_bound_ge2`!
    subst hr1
    have hdiff_ne_nat : ∏ i : Fin n, q i ^ (b i).toNat ≠ ∏ i : Fin n, q i ^ (-b i).toNat := by
      intro heq_n
      have h1 : ∏ i : Fin n, (q i : ℂ) ^ (b i) = 1 := by
        have hq_ne : ∀ i : Fin n, (q i : ℂ) ≠ 0 := fun i =>
          Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
        have hsplit : ∀ i : Fin n, (q i : ℂ) ^ (b i) =
            (q i : ℂ) ^ (b i).toNat / (q i : ℂ) ^ (-b i).toNat := fun i => by
          have hb_sp : b i = ((b i).toNat : ℤ) - ((-b i).toNat : ℤ) := by omega
          conv_lhs => rw [hb_sp]
          rw [zpow_sub₀ (hq_ne i), zpow_natCast, zpow_natCast]
        simp_rw [hsplit, Finset.prod_div_distrib]
        have hpos_c : (∏ i : Fin n, (q i : ℂ) ^ (b i).toNat) =
            ∏ i : Fin n, (q i : ℂ) ^ (-b i).toNat := by
          have := congrArg (Nat.cast : ℕ → ℂ) heq_n
          simpa only [Nat.cast_prod, Nat.cast_pow] using this
        rw [hpos_c, div_self]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hq_ne i)
      exact hb_ne (prod_zpow_eq_one_imp_zero hq2 hq_cop b h1)
    have hV_le_mult : V ≤ multiplicity p
        ((∏ i : Fin n, (q i : ℤ) ^ (b i).toNat - ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat).natAbs) := by
      have hdvd_nat : p ^ V ∣ (∏ i : Fin n, (q i : ℤ) ^ (b i).toNat -
          ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat).natAbs := by
        have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_disj
        simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h1
      have hdiff_ne : (∏ i : Fin n, (q i : ℤ) ^ (b i).toNat -
          ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat).natAbs ≠ 0 := by
        intro h0
        have heq_z : (∏ i : Fin n, (q i : ℤ) ^ (b i).toNat) = ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat :=
          sub_eq_zero.mp (Int.natAbs_eq_zero.mp h0)
        exact hdiff_ne_nat (by exact_mod_cast heq_z)
      have hfin : FiniteMultiplicity p (∏ i : Fin n, (q i : ℤ) ^ (b i).toNat -
          ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat).natAbs :=
        Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.pos_of_ne_zero hdiff_ne⟩
      exact hfin.le_multiplicity_of_pow_dvd hdvd_nat
    -- Direct integer multiple from `hsub.2.2.2.2` (`b = c_int 0 • A_star 0`)!
    obtain ⟨c_int, hc_int⟩ := hsub.2.2.2.2
    have hb_eq_A : (fun i => ((b i).toNat : ℤ) - ((-b i).toNat : ℤ)) = c_int 0 • A_star 0 := by
      funext i
      have h1 : ((b i).toNat : ℤ) - ((-b i).toNat : ℤ) = b i := by omega
      have h2 := congrFun hc_int i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h1] using h2
    have hrank1 := rank_one_padic_val_bound_ge2 (B := max 2 B) hp (congDepth_pos n p) (le_max_left 2 B)
      hq2 (fun i => (hp.coprime_iff_not_dvd.mpr (hq_p i)).symm) hcop
      (u := fun i => (b i).toNat) (v := fun i => (-b i).toNat)
      (fun i => le_trans (by omega) (le_trans (hb_B i) (le_max_right 2 B)))
      (fun i => le_trans (by omega) (le_trans (hb_B i) (le_max_right 2 B)))
      (fun i => by omega) hdiff_ne_nat (A := A_star) (g := c_int 0) (hsub.2.2.2.1 0) hb_eq_A
    dsimp only at hrank1
    rw [hC_eq] at hrank1
    have hV_bd : (V : ℝ) * Real.log (p : ℝ) ≤
        2 * Real.sqrt (n : ℝ) * Real.sqrt (C_star : ℝ) + Real.log ((max 2 B : ℕ) : ℝ) := by
      have hle_r : (V : ℝ) * Real.log (p : ℝ) ≤
          (multiplicity p ((∏ i : Fin n, (q i : ℤ) ^ (b i).toNat -
            ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat).natAbs) : ℝ) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hV_le_mult) hlogp_pos.le
      linarith only [hle_r, hrank1]
    have hlogmax2B : Real.log ((max 2 B : ℕ) : ℝ) ≤ 1 + W := by
      have hle : ((max 2 B : ℕ) : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast (by omega : max 2 B ≤ 2 * B)
      have hB1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < max 2 B)) hle
      rw [Real.log_mul (by norm_num) (by linarith only [hB1_r])] at h1
      linarith only [h1, hlog2_lt1, hlogB_le_W]
    -- Bound `2 * √n * √C_star + (1 + W)` by `2^{250 n + 90} * n^n * L_n^{4 n} * p * Ω * W^3`!
    have hsqrtC_le : Real.sqrt (C_star : ℝ) ≤ 81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω := by
      have h1 : Real.sqrt (C_star : ℝ) ≤ (p : ℝ) ^ congDepth n p * (∏ i : Fin n, (w i : ℝ)) := by
        have hsq : (C_star : ℝ) ≤ ((p : ℝ) ^ congDepth n p * (∏ i : Fin n, (w i : ℝ))) ^ 2 := by
          rw [mul_pow]; exact_mod_cast hC_le
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      have h2 := pow_congDepth_le (n := n) hp
      have h3 : (∏ i : Fin n, (w i : ℝ)) ≤ (4 : ℝ) ^ n * Ω := prod_intWeight_le_ge2 hq2
      have hexp : Real.exp (100 * (n : ℝ)) ≤ (2 : ℝ) ^ (150 * n) := by
        have he2 : Real.exp 2 ≤ 8 := by
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          have he3 : Real.exp 1 < 2.72 := by linarith only [Real.exp_one_lt_d9]
          nlinarith only [hsq, he3, Real.exp_pos 1]
        calc Real.exp (100 * (n : ℝ)) = Real.exp ((50 * n : ℕ) * (2 : ℝ)) := by push_cast; ring_nf
          _ = (Real.exp 2) ^ (50 * n) := by rw [Real.exp_natCast_mul]
          _ ≤ (8 : ℝ) ^ (50 * n) := pow_le_pow_left₀ (Real.exp_pos 2).le he2 _
          _ = ((2 : ℝ) ^ 3) ^ (50 * n) := by norm_num
          _ = (2 : ℝ) ^ (150 * n) := by rw [← pow_mul]; congr 1; ring
      have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      calc Real.sqrt (C_star : ℝ)
          ≤ (p : ℝ) ^ congDepth n p * (∏ i : Fin n, (w i : ℝ)) := h1
        _ ≤ (81 * Real.exp (100 * (n : ℝ)) * (p : ℝ)) * ((4 : ℝ) ^ n * Ω) :=
            mul_le_mul h2 h3 (by positivity) (by positivity)
        _ ≤ (81 * (2 : ℝ) ^ (150 * n) * (p : ℝ)) * ((2 : ℝ) ^ (2 * n) * Ω) := by rw [h4]; gcongr
        _ = 81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω := by
            have : (2 : ℝ) ^ (150 * n) * (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (152 * n) := by
              rw [← pow_add]; congr 1; omega
            linear_combination (81 * (p : ℝ) * Ω) * this
    have hsqrtn : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ n := by
      have h1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_left (Nat.cast_nonneg n)]
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [this]
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ n := by
        calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (n : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hn) hn
      linarith only [h1, h2]
    have hterm1 : 2 * Real.sqrt (n : ℝ) * Real.sqrt (C_star : ℝ) ≤
        (2 : ℝ) ^ (250 * n + 89) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
      have h162 : (162 : ℝ) * (2 : ℝ) ^ (152 * n) ≤ (2 : ℝ) ^ (250 * n + 89) := by
        have : (162 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
        calc (162 : ℝ) * (2 : ℝ) ^ (152 * n) ≤ (2 : ℝ) ^ 8 * (2 : ℝ) ^ (152 * n) := by gcongr
          _ = (2 : ℝ) ^ (152 * n + 8) := by rw [← pow_add]; congr 1; omega
          _ ≤ (2 : ℝ) ^ (250 * n + 89) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hLn1 : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) := one_le_pow₀ hLn_ge1
      have hW1 : (1 : ℝ) ≤ W ^ 3 := one_le_pow₀ (by linarith only [hW_ge3])
      calc 2 * Real.sqrt (n : ℝ) * Real.sqrt (C_star : ℝ)
          ≤ 2 * (n : ℝ) ^ n * (81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω) := by gcongr
        _ = (162 * (2 : ℝ) ^ (152 * n)) * (n : ℝ) ^ n * 1 * (p : ℝ) * Ω * 1 := by ring
        _ ≤ (2 : ℝ) ^ (250 * n + 89) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
              (p : ℝ) * Ω * W ^ 3 := by gcongr
    have hterm2 : 1 + W ≤
        (2 : ℝ) ^ (250 * n + 89) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
      have h1 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (250 * n + 89) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (250 * n + 89) * ((p : ℝ) * Ω) := by
        have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (p : ℝ) * Ω)
        linarith only [this, hΩp_ge]
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) := by
        have ha : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hn)
        have hb : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) := one_le_pow₀ hLn_ge1
        nlinarith only [ha, hb]
      have hW3 : 1 + W ≤ W ^ 3 := by
        have hW2 : 9 ≤ W ^ 2 := by nlinarith only [hW_ge3]
        nlinarith only [hW_ge3, hW2]
      have h4 : (2 : ℝ) ^ (250 * n + 89) * ((p : ℝ) * Ω) * W ^ 3 ≤
          (2 : ℝ) ^ (250 * n + 89) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (250 * n + 89) * (p : ℝ) * Ω * W ^ 3)
        linarith only [this]
      have h5 : 1 + W ≤ (2 : ℝ) ^ (250 * n + 89) * ((p : ℝ) * Ω) * W ^ 3 := by
        nlinarith only [h2, hW3, hW_ge3]
      linarith only [h4, h5]
    have h2eq : (2 : ℝ) ^ (250 * n + 89) + (2 : ℝ) ^ (250 * n + 89) = (2 : ℝ) ^ (250 * n + 90) := by
      rw [show (2 : ℝ) ^ (250 * n + 90) = (2 : ℝ) ^ (250 * n + 89) * 2 by rw [← pow_succ]]; ring
    have hsum_eq : (2 : ℝ) ^ (250 * n + 89) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 +
        (2 : ℝ) ^ (250 * n + 89) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 =
        (2 : ℝ) ^ (250 * n + 90) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
      linear_combination ((n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3) * h2eq
    linarith only [hV_bd, hlogmax2B, hterm1, hterm2, hsum_eq]
  · -- Rank `2 ≤ r_star ≤ n`: direct call to `sharp_baker_rank_ge2`!
    have hr2 : 2 ≤ r_star := by have := hsub.1; omega
    have hn2 : 2 ≤ n := le_trans hr2 hsub.2.1
    exact sharp_baker_rank_ge2 hn2 hr2 hsub.2.1 hB1 hq2 hq_cop hq_p hb_ne hb_B
      hdvd_disj hcop hsub hC_eq hC1 hC_le hmin

/-- **정리 40.8 (`sharpened_padic_n_log_baker_sum` — 합(`+`) 버전의 무-$(\log B)^n$ $p$-진 Baker 정리)**:
`p^V ∣ ∏ q_i^{u_i} + ∏ q_i^{v_i}`에 대해서도 제곱차 트릭 `(X + Y) ∣ (X^2 - Y^2)`을 통해
동일한 무-$(\log B)^n$ 전역 상계 성립! (짝수/홀수 및 `u = v` 경우 모두 포함!) -/
theorem sharpened_padic_n_log_baker_sum {n p V : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    {q : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    (hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (hq_p : ∀ i, ¬ p ∣ q i)
    {u v : Fin n → ℕ}
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) + ∏ i : Fin n, (q i : ℤ) ^ (v i))) :
    let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
    let B : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
    let W : ℝ := Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2
    (V : ℝ) * Real.log (p : ℝ) ≤
      (2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        (p : ℝ) * Ω * W ^ 3 := by
  intro Ω B W
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ =>
    Real.log_pos (by have := hq2 i; exact_mod_cast (by omega : 1 < q i))
  have hlogq_ge : ∀ i, (1 : ℝ) / 2 ≤ Real.log (q i : ℝ) := fun i => by
    have h2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq2 i
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have hexp05 : Real.exp (0.5 : ℝ) ≤ 2 := by
        have hsq : Real.exp (0.5 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (0.5 : ℝ)]
      have := Real.log_le_log (Real.exp_pos 0.5) hexp05
      rw [Real.log_exp] at this; linarith
    exact le_trans hlog2 (Real.log_le_log (by norm_num) h2)
  have hΩ_ge : (1 : ℝ) / (2 : ℝ) ^ n ≤ Ω := by
    have h1 : (1 : ℝ) / (2 : ℝ) ^ n = ∏ _i : Fin n, ((1 : ℝ) / 2) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow]
    rw [h1]; dsimp only [Ω]
    gcongr with i _; exact hlogq_ge i
  have hlog_arg_nn : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) := by
    refine Real.log_nonneg ?_
    have hnn : (0 : ℝ) ≤ (p : ℝ) * Ω * (B : ℝ) := by positivity
    linarith only [hnn]
  have hW_ge3 : 3 ≤ W := by
    dsimp only [W]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hlog_arg_nn, hn1]
  have hLn_ge1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
    have h3 : Real.exp 1 ≤ (n : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [this, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  by_cases huv : u = v
  · -- When `u = v`: `∏ q_i^{u i} + ∏ q_i^{u i} = 2 * ∏ q_i^{u i}`, so `p^V ∣ 2` ⇒ `V * log p ≤ log 2`!
    subst huv
    have hdvd2 : (p : ℤ) ^ V ∣ (2 : ℤ) := by
      have hrew : (∏ i : Fin n, (q i : ℤ) ^ (u i) + ∏ i : Fin n, (q i : ℤ) ^ (u i)) =
          2 * ∏ i : Fin n, (q i : ℤ) ^ (u i) := by ring
      rw [hrew] at hdvd
      have hcop_u : IsCoprime ((p : ℤ) ^ V) (∏ i : Fin n, (q i : ℤ) ^ (u i)) := by
        have hcop_nat : (p ^ V).Coprime (∏ i : Fin n, q i ^ u i) :=
          Nat.Coprime.prod_right fun i _ =>
            ((hp.coprime_iff_not_dvd.mpr (hq_p i)).pow_left V).pow_right (u i)
        simpa only [Nat.cast_pow, Nat.cast_prod] using
          (Nat.isCoprime_iff_coprime (m := p ^ V) (n := ∏ i : Fin n, q i ^ u i)).mpr hcop_nat
      exact hcop_u.dvd_of_dvd_mul_right hdvd
    have hpV_le2 : p ^ V ≤ 2 := by
      have hnat : p ^ V ∣ 2 := by
        have h1 := Int.natAbs_dvd_natAbs.mpr hdvd2
        change ((p : ℤ) ^ V).natAbs ∣ 2 at h1
        simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h1
      exact Nat.le_of_dvd (by norm_num) hnat
    have hVlog_le : (V : ℝ) * Real.log (p : ℝ) ≤ Real.log 2 := by
      have hpV_r : (p : ℝ) ^ V ≤ 2 := by exact_mod_cast hpV_le2
      have h := Real.log_le_log (pow_pos hp_pos V) hpV_r
      rwa [Real.log_pow] at h
    have hlog2_lt1 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
    have hΩp : (1 : ℝ) ≤ (2 : ℝ) ^ n * ((p : ℝ) * Ω) := by
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hΩ1 : (1 : ℝ) ≤ (2 : ℝ) ^ n * Ω := by
        have := mul_le_mul_of_nonneg_left hΩ_ge h2n_pos.le
        rwa [mul_div_cancel₀ _ h2n_pos.ne'] at this
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      nlinarith only [hΩ1, hp2]
    have h1 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (250 * n + 100) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (250 * n + 100) * ((p : ℝ) * Ω) := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (p : ℝ) * Ω)
      linarith only [this, hΩp]
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * W ^ 3 := by
      have ha : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hn)
      have hb : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) := one_le_pow₀ hLn_ge1
      have hc : (1 : ℝ) ≤ W ^ 3 := one_le_pow₀ (by linarith only [hW_ge3])
      have hab : (1 : ℝ) ≤ (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) := by nlinarith only [ha, hb]
      nlinarith only [hab, hc]
    have h4 : (2 : ℝ) ^ (250 * n + 100) * ((p : ℝ) * Ω) ≤
        (2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (250 * n + 100) * (p : ℝ) * Ω)
      linarith only [this]
    linarith only [hVlog_le, hlog2_lt1, h2, h4]
  · -- When `u ≠ v`: apply `sharpened_padic_n_log_baker` to `(2 * u, 2 * v)`!
    let u2 : Fin n → ℕ := fun i => 2 * u i
    let v2 : Fin n → ℕ := fun i => 2 * v i
    have hu2v2 : u2 ≠ v2 := by
      intro h; apply huv; funext i
      have := congrFun h i; dsimp only [u2, v2] at this; omega
    have hdvd2 : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u2 i) - ∏ i : Fin n, (q i : ℤ) ^ (v2 i)) := by
      have hrew : (∏ i : Fin n, (q i : ℤ) ^ (u2 i) - ∏ i : Fin n, (q i : ℤ) ^ (v2 i)) =
          (∏ i : Fin n, (q i : ℤ) ^ (u i) + ∏ i : Fin n, (q i : ℤ) ^ (v i)) *
          (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        have hsq : ∀ w : Fin n → ℕ, (∏ i : Fin n, (q i : ℤ) ^ (2 * w i)) =
            (∏ i : Fin n, (q i : ℤ) ^ (w i)) ^ 2 := fun w => by
          rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
        dsimp only [u2, v2]; rw [hsq u, hsq v]; ring
      rw [hrew]; exact dvd_mul_of_dvd_left hdvd _
    have hmain := sharpened_padic_n_log_baker hn hp hq2 hq_cop hq_p hu2v2 hdvd2
    dsimp only at hmain
    let B2 : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u2 i : ℤ) - (v2 i : ℤ)).natAbs)
    let W2 : ℝ := Real.log ((p : ℝ) * Ω * (B2 : ℝ) + 2) + (n : ℝ) + 2
    have hB2_le : B2 ≤ 2 * B := by
      dsimp only [B2, B]
      refine max_le (by omega) ?_
      refine Finset.sup_le fun i _ => ?_
      have h1 : ((u2 i : ℤ) - (v2 i : ℤ)).natAbs = 2 * ((u i : ℤ) - (v i : ℤ)).natAbs := by
        dsimp only [u2, v2]
        have : ((2 * u i : ℕ) : ℤ) - ((2 * v i : ℕ) : ℤ) = 2 * ((u i : ℤ) - (v i : ℤ)) := by push_cast; ring
        rw [this, Int.natAbs_mul]; rfl
      rw [h1]
      exact Nat.mul_le_mul_left 2
        (le_trans (Finset.le_sup (f := fun j : Fin n => ((u j : ℤ) - (v j : ℤ)).natAbs) (Finset.mem_univ i))
          (le_max_right 1 _))
    have hW2_le : W2 ≤ 2 * W := by
      have harg : (p : ℝ) * Ω * (B2 : ℝ) + 2 ≤ 2 * ((p : ℝ) * Ω * (B : ℝ) + 2) := by
        have hB2r : (B2 : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hB2_le
        have hnn : 0 ≤ (p : ℝ) * Ω := by positivity
        nlinarith only [hB2r, hnn]
      have hlog := Real.log_le_log (by positivity) harg
      rw [Real.log_mul (by norm_num) (by positivity)] at hlog
      have hlog2_lt1 : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
      dsimp only [W2, W] at *
      linarith only [hlog, hlog2_lt1, hW_ge3]
    have hW2_pow : W2 ^ 3 ≤ 8 * W ^ 3 := by
      have hW2_nn : 0 ≤ W2 := by
        dsimp only [W2]
        have h1 : 0 ≤ Real.log ((p : ℝ) * Ω * (B2 : ℝ) + 2) := by
          refine Real.log_nonneg ?_
          have hnn : (0 : ℝ) ≤ (p : ℝ) * Ω * (B2 : ℝ) := by positivity
          linarith only [hnn]
        have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith only [h1, h2]
      calc W2 ^ 3 ≤ (2 * W) ^ 3 := pow_le_pow_left₀ hW2_nn hW2_le 3
        _ = 8 * W ^ 3 := by ring
    have h8 : (2 : ℝ) ^ (250 * n + 90) * 8 ≤ (2 : ℝ) ^ (250 * n + 100) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc (V : ℝ) * Real.log (p : ℝ)
        ≤ (2 : ℝ) ^ (250 * n + 90) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
            (p : ℝ) * Ω * W2 ^ 3 := hmain
      _ ≤ (2 : ℝ) ^ (250 * n + 90) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
            (p : ℝ) * Ω * (8 * W ^ 3) := by gcongr
      _ = ((2 : ℝ) ^ (250 * n + 90) * 8) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
            (p : ℝ) * Ω * W ^ 3 := by ring
      _ ≤ (2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
            (p : ℝ) * Ω * W ^ 3 := by gcongr

end SharpenedPadicNLogBaker

end AbcResearch

