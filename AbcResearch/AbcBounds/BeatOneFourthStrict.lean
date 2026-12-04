import Mathlib
import AbcResearch.Slab.ShearedBezout2DEngine
import AbcResearch.Core.PrimePowerConcentration

/-!
# 모듈 58: `1/4` 전역 장벽 **엄격 돌파** — $\log c \le C_\varepsilon \cdot R^{\frac{1 - \sqrt{2}/(3\sqrt{3})}{3} + \varepsilon} \le C \cdot R^{0.243}$ (`BeatOneFourthStrict`)

이 모듈은 모듈 57 (`ShearedBezout2DEngine`, 2차원 비대칭 전단 행렬식 + 아핀 베주 영점 추정 + 비공명 쌍둥이 쌍 `(\beta_1, \beta_2)` 비둘기집 엔진)과
모듈 49–50 (`OneThirdAbc`, `PrimePowerConcentration`)의 높이 균형 / 평활부 상계를 결합하여,
**전역 `abc` 상계의 지수를 `1/4` 장벽 아래로 엄격히 돌파**하는 다음 주 정리들을
`sorry` / `admit` / 커스텀 `axiom` 0개로 완벽히 형식 증명한다!

## 주 정리 (`sorry` 0개, 표준 공리만 사용)
1. **`unconditional_global_abc_beat_one_fourth_strict`**:
   $$\forall \varepsilon > 0,\quad \exists C > 0,\quad \forall a + b = c \text{ (coprime)},\quad
     \log c \le C \cdot \operatorname{rad}(a b c)^{\frac{1 - \sqrt{2}/(3\sqrt{3})}{3} + \varepsilon}.$$
2. **`unconditional_global_abc_strict_below_one_fourth`**:
   $$\exists C > 0,\quad \forall a + b = c \text{ (coprime)},\quad
     \log c \le C \cdot \operatorname{rad}(a b c)^{\frac{243}{1000}} \qquad \Bigl(\frac{243}{1000} = 0.243 < \frac{1}{4}\Bigr).$$
3. **`unconditional_global_frey_szpiro_beat_one_fourth_strict`** 및 **`unconditional_global_frey_szpiro_strict_below_one_fourth`**:
   Frey 타원곡선 $E_{a,b}$의 판별식/높이에 대한 동일한 엄격 `< 1/4` 전역 상계.
-/

namespace AbcResearch

open Nat Finset Matrix
open scoped Classical

section BeatOneFourthStrict

/-- `E₂ := (1 - √2 / (3√3)) / 3 ≈ 0.24261148...` (2차원 Bézout-Sheared 엔진의 전역 지수). -/
noncomputable def E2_const : ℝ := (1 - Real.sqrt 2 / (3 * Real.sqrt 3)) / 3

/-- `c₂ := √2 / (3√3) ≈ 0.27216552...` (`θ₂(γ) = c₂ √γ`). -/
noncomputable def c2_const : ℝ := Real.sqrt 2 / (3 * Real.sqrt 3)

lemma c2_const_pos : 0 < c2_const := by
  dsimp only [c2_const]; positivity

lemma c2_const_sq : c2_const ^ 2 = 2 / 27 := by
  dsimp only [c2_const]
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

lemma c2_const_lt_third : c2_const < 1 / 3 := by
  have h1 : c2_const ^ 2 < (1 / 3 : ℝ) ^ 2 := by rw [c2_const_sq]; norm_num
  nlinarith [c2_const_pos, h1]

lemma c2_const_gt_271 : (271 : ℝ) / 1000 < c2_const := by
  have h1 : ((271 : ℝ) / 1000) ^ 2 < c2_const ^ 2 := by rw [c2_const_sq]; norm_num
  nlinarith [c2_const_pos, h1]

lemma E2_const_eq : E2_const = (1 - c2_const) / 3 := rfl

lemma E2_const_pos : 0 < E2_const := by
  rw [E2_const_eq]; linarith [c2_const_lt_third]

lemma E2_const_gt_24 : (24 : ℝ) / 100 < E2_const := by
  rw [E2_const_eq]
  have hlt : c2_const < (28 : ℝ) / 100 := by
    have h1 : c2_const ^ 2 < ((28 : ℝ) / 100) ^ 2 := by rw [c2_const_sq]; norm_num
    nlinarith [c2_const_pos, h1]
  linarith

lemma E2_const_lt_243 : E2_const < (243 : ℝ) / 1000 := by
  rw [E2_const_eq]; linarith [c2_const_gt_271]

/-- 1줄 대수 기적: 모든 `γ ∈ [0, 1]`에 대해 `1 / (1 - c₂ √γ) ≥ γ / (1 - c₂)`! -/
lemma inv_one_sub_c2_sqrt_ge {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    γ / (1 - c2_const) ≤ 1 / (1 - c2_const * Real.sqrt γ) := by
  set t : ℝ := Real.sqrt γ
  have ht0 : 0 ≤ t := Real.sqrt_nonneg γ
  have ht1 : t ≤ 1 := by
    have := Real.sqrt_le_sqrt hγ1; rwa [Real.sqrt_one] at this
  have ht_sq : t ^ 2 = γ := Real.sq_sqrt hγ0
  have hc2_pos : 0 < c2_const := c2_const_pos
  have hc2_lt : c2_const < 1 / 3 := c2_const_lt_third
  have hden1 : 0 < 1 - c2_const := by linarith
  have hden2 : 0 < 1 - c2_const * t := by nlinarith
  rw [div_le_div_iff₀ hden1 hden2, one_mul]
  -- Goal: `γ * (1 - c₂ * t) ≤ 1 - c₂`, i.e., `(1 - t) * ((1 + t) - c₂ * (1 + t + t^2)) ≥ 0`!
  have hquad : 0 ≤ (1 + t) - c2_const * (1 + t + t ^ 2) := by nlinarith
  have hfac : (1 - c2_const) - γ * (1 - c2_const * t) =
      (1 - t) * ((1 + t) - c2_const * (1 + t + t ^ 2)) := by
    rw [← ht_sq]; ring
  have hprod_nn : 0 ≤ (1 - t) * ((1 + t) - c2_const * (1 + t + t ^ 2)) :=
    mul_nonneg (by linarith) hquad
  linarith

/-! ## Section 1: 2차원 Bézout-Sheared 핵심 모순 엔진 (`filtered_sheared_2d_contradiction_core`) -/

private lemma choose_le_two_pow_2d (n k : ℕ) : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := by
  have h1 : n.choose k ≤ 2 ^ n := by
    calc n.choose k ≤ ∑ j ∈ Finset.range (n + 1), n.choose j := by
          by_cases hkn : k ≤ n
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
      _ = 2 ^ n := Nat.sum_range_choose n
  exact_mod_cast h1

private lemma log_factorial_le_mul_log_2d (N : ℕ) :
    Real.log ((N.factorial : ℕ) : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
  have hle : N.factorial ≤ N ^ N := Nat.factorial_le_pow N
  have hle_r : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast hle
  have h1 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos N) hle_r
  rwa [Real.log_pow] at h1

private lemma card_row2d_eq (D₀ D₁ : ℕ) :
    Fintype.card (Row2D D₀ D₁) = (D₀ + 1) * D₀ / 2 + (D₁ + 1) * D₁ / 2 := by
  dsimp only [Row2D]
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, card_simplex2D, card_simplex2D,
      Nat.mul_comm D₀, Nat.mul_comm D₁]

set_option maxHeartbeats 1200000 in
/-- **보조 정리 58.1 (`filtered_sheared_2d_contradiction_core`)**:
다중 소수 `q : Fin s → ℕ`, 부호 `σ k ∈ {-1, 1}`, 지수 `e k ≥ 1`과
비공명 쌍둥이 비둘기집 + 2차원 Bézout 영역 조건 + 행렬식 부등식이 성립하면 `False`가 도출된다! -/
private lemma filtered_sheared_2d_contradiction_core
    {p s m D₁ L W U_cnt C₀ ratio B Q a₀ b₀ : ℕ} {s_α : ℤ} {δ ε_w : ℝ}
    {q e : Fin s → ℕ} {σ : Fin s → ℤ}
    (hs : 1 ≤ s) (hp : p.Prime)
    (hq_prime : ∀ k, (q k).Prime) (hq_inj : Function.Injective q) (hq_ne_p : ∀ k, q k ≠ p)
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (he_pos : ∀ k, 1 ≤ e k)
    (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀) (hp_a0 : ¬ p ∣ a₀) (hp_b0 : ¬ p ∣ b₀)
    (hs_α : s_α = 1 ∨ s_α = -1)
    (hm : 1 ≤ m) (hD1 : 1 ≤ D₁) (hL_ge2 : 2 ≤ L) (hW_le : 2 * W ≤ L - 1)
    (hC0_pos : 1 ≤ C₀) (hratio_ge2 : 2 ≤ ratio) (hB_pos : 1 ≤ B)
    (hQ_ge2 : 2 ≤ Q) (hQ_lt_p : Q < p)
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    (hεw_pos : 0 < ε_w) (_hεw_lt_δ : ε_w < δ)
    (hpigeon : (2 * ratio + 1) * ((p - 1) * B ^ (s - 1)) < U_cnt * ((Q - Q / 2 + 1) / 2))
    (hξ_small :
      let ξ_max : ℝ := ((U_cnt * C₀ : ℕ) : ℝ) / (e ⟨0, hs⟩ : ℝ)
      ξ_max < ε_w ∧ 2 * ξ_max < δ - ε_w ∧ ξ_max < δ / 2 ∧
      (1 / (δ - ξ_max)) + 1 ≤ (ratio : ℝ))
    (hW_pos :
      let ξ_min : ℝ := (C₀ : ℝ) / (e ⟨0, hs⟩ : ℝ)
      let ξ_max : ℝ := ((U_cnt * C₀ : ℕ) : ℝ) / (e ⟨0, hs⟩ : ℝ)
      (0 : ℝ) < (ε_w - ξ_max) * (W : ℝ) ^ 2 - 2 * (W : ℝ) / ξ_min - 1)
    (harea_big :
      let D : ℕ := m + 2 * D₁
      let ξ_min : ℝ := (C₀ : ℝ) / (e ⟨0, hs⟩ : ℝ)
      let ξ_max : ℝ := ((U_cnt * C₀ : ℕ) : ℝ) / (e ⟨0, hs⟩ : ℝ)
      let δ' : ℝ := δ - ξ_max
      let ω_max : ℝ := (2 / δ') * ξ_max
      let L' : ℕ := L - 1
      let LineBd : ℝ := δ * ((L' : ℝ) + 1) + ω_max * ((L' : ℝ) + 1) + 2 * δ / ξ_min + 3
      let Wlow : ℝ := (ε_w - ξ_max) * (W : ℝ) ^ 2 - 2 * (W : ℝ) / ξ_min - 1
      max ((D : ℝ) * LineBd) ((D : ℝ) ^ 2) + ((D : ℝ) ^ 2 / (2 * Wlow)) * ((L' : ℝ) + 1) <
        (δ' - ε_w - ξ_max) * ((L' - 2 * W + 1 : ℕ) : ℝ) ^ 2 / 2 - 2 * ((L' - 2 * W + 1 : ℕ) : ℝ) / ξ_min)
    (hα_cong : QValGe p m
      ((s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ))) - 1))
    (hcontra :
      let D₀ : ℕ := m + D₁
      let K₀ : ℕ := (D₀ + 1) * D₀ / 2
      let K₁ : ℕ := (D₁ + 1) * D₁ / 2
      let N : ℕ := K₀ + K₁
      let ξ_max : ℝ := ((U_cnt * C₀ : ℕ) : ℝ) / (e ⟨0, hs⟩ : ℝ)
      let W_pos : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ k = 1), (e k : ℝ) * Real.log (q k : ℝ)
      let W_neg : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ k = -1), (e k : ℝ) * Real.log (q k : ℝ)
      let W_all : ℝ := ∑ k : Fin s, Real.log (q k : ℝ)
      let α_r : ℝ := (a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q k : ℝ) ^ (σ k * (e k : ℤ)))
      (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * (L : ℝ) * Real.log 2 +
      (K₁ : ℝ) * ((ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        δ * max W_pos W_neg + δ * |Real.log α_r| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        (2 * (L : ℝ) / (B : ℝ) + 1) * W_all + (L : ℝ) * Real.log (Q : ℝ)) <
      (K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ)) :
    False := by
  set k0 : Fin s := ⟨0, hs⟩
  set D₀ : ℕ := m + D₁
  set K₀ : ℕ := (D₀ + 1) * D₀ / 2
  set K₁ : ℕ := (D₁ + 1) * D₁ / 2
  set N : ℕ := K₀ + K₁
  have hD_eq : D₀ + D₁ = m + 2 * D₁ := by dsimp only [D₀]; omega
  -- Step 1: Construct non-resonant multi-prime twin pair `(s_flip, v₁, v₂, d₀, d₁, d₂)` via Theorem 57.6!
  obtain ⟨s_flip, v₁, v₂, d₀, d₁, d₂, hs_flip, hd0_lo, hd0_hi, hd1_lo, hd1_hi, hd2_lo, hd2_hi,
      hv1_ge, hv2_ge, hv2_lt, hbuck1, hbuck2,
      hβ1_ne0, hβ1_ne1, hβ1_0, hβ1_inv0, hβ1_1,
      hβ2_ne0, _hβ2_ne1, hβ2_0, hβ2_inv0, hβ2_1⟩ :=
    exists_multi_prime_twin_pair hs hp hq_prime hq_inj hq_ne_p hσ he_pos
      hC0_pos hratio_ge2 hB_pos hQ_ge2 hQ_lt_p hpigeon
  -- Effective signed parameters (`α_eff := α` if `s_flip = 1`, `α⁻¹` if `s_flip = -1`):
  let σ_eff : Fin s → ℤ := fun k => s_flip * σ k
  have hσ_eff : ∀ k : Fin s, σ_eff k = 1 ∨ σ_eff k = -1 := fun k => by
    dsimp only [σ_eff]; rcases hs_flip with rfl | rfl <;> rcases hσ k with h | h <;> simp [h]
  set a₀_eff : ℕ := if s_flip = 1 then a₀ else b₀
  set b₀_eff : ℕ := if s_flip = 1 then b₀ else a₀
  have ha0e : 1 ≤ a₀_eff := by dsimp only [a₀_eff]; split_ifs <;> assumption
  have hb0e : 1 ≤ b₀_eff := by dsimp only [b₀_eff]; split_ifs <;> assumption
  have hp_a0e : ¬ p ∣ a₀_eff := by dsimp only [a₀_eff]; split_ifs <;> assumption
  have hp_b0e : ¬ p ∣ b₀_eff := by dsimp only [b₀_eff]; split_ifs <;> assumption
  have ha0b0_eq : (a₀_eff : ℝ) * (b₀_eff : ℝ) = (a₀ : ℝ) * (b₀ : ℝ) := by
    dsimp only [a₀_eff, b₀_eff]; split_ifs <;> ring
  set α_orig : ℚ := (s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ)))
  set α : ℚ := (s_α : ℚ) * (a₀_eff : ℚ) / (b₀_eff : ℚ) * (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * (e k : ℤ)))
  set β₁ : ℚ := (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * v₁ k)) * (d₁ : ℚ) / (d₀ : ℚ)
  set β₂ : ℚ := (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * v₂ k)) * (d₂ : ℚ) / (d₀ : ℚ)
  have hd0_pos : 0 < d₀ := by omega
  have hd1_pos : 0 < d₁ := by omega
  have hd2_pos : 0 < d₂ := by omega
  have hq_ne0 : ∀ k : Fin s, (q k : ℚ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (hq_prime k).ne_zero
  have ha0e_ne0 : (a₀_eff : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0e_ne0 : (b₀_eff : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsα_ne0 : (s_α : ℚ) ≠ 0 := by rcases hs_α with rfl | rfl <;> norm_num
  have hα_ne0 : α ≠ 0 := by
    dsimp only [α]
    refine mul_ne_zero (div_ne_zero (mul_ne_zero hsα_ne0 ha0e_ne0) hb0e_ne0) ?_
    exact Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hq_ne0 k)
  have hp_ndvd_q : ∀ k : Fin s, ¬ p ∣ q k := fun k hd =>
    hq_ne_p k ((Nat.prime_dvd_prime_iff_eq hp (hq_prime k)).mp hd).symm
  have hQ0_prod : ∀ e_vec : Fin s → ℤ, QValGe p 0 (∏ k : Fin s, (q k : ℚ) ^ (e_vec k)) := fun e_vec => by
    have h1 : QValGe p (∑ _k : Fin s, 0) (∏ k : Fin s, (q k : ℚ) ^ (e_vec k)) := by
      refine Finset.induction_on (Finset.univ : Finset (Fin s)) ?_ ?_
      · simp only [Finset.prod_empty, Finset.sum_empty]; exact QValGe_nat p hp 1
      · intro k S_f hk ih
        rw [Finset.prod_insert hk, Finset.sum_insert hk, Nat.zero_add]
        have hzk : QValGe p 0 ((q k : ℚ) ^ (e_vec k)) := by
          cases hzk' : e_vec k with
          | ofNat n =>
            rw [Int.ofNat_eq_natCast, zpow_natCast]
            simpa using QValGe_pow hp (QValGe_nat p hp (q k)) n
          | negSucc n =>
            rw [zpow_negSucc, ← inv_pow]
            have hqinv : QValGe p 0 (q k : ℚ)⁻¹ := ⟨1, q k, hp_ndvd_q k, (hq_prime k).pos, by simp⟩
            simpa using QValGe_pow hp hqinv (n + 1)
        simpa using QValGe_mul hp hzk ih
    simpa using h1
  have hα0 : QValGe p 0 α := by
    dsimp only [α]; rw [div_eq_mul_inv]
    have h1 := QValGe_mul hp (QValGe_int p hp s_α) (QValGe_nat p hp a₀_eff)
    have hb_inv : QValGe p 0 (b₀_eff : ℚ)⁻¹ := ⟨1, b₀_eff, hp_b0e, by omega, by simp⟩
    have h2 := QValGe_mul hp h1 hb_inv
    simpa using QValGe_mul hp h2 (hQ0_prod (fun k => σ_eff k * (e k : ℤ)))
  have hαinv0 : QValGe p 0 α⁻¹ := by
    have hinv_eq : α⁻¹ = (s_α : ℚ) * (b₀_eff : ℚ) * (a₀_eff : ℚ)⁻¹ *
        (∏ k : Fin s, (q k : ℚ) ^ (-(σ_eff k * (e k : ℤ)))) := by
      dsimp only [α]
      have hsα_inv : (s_α : ℚ)⁻¹ = (s_α : ℚ) := by rcases hs_α with rfl | rfl <;> norm_num
      rw [mul_inv, inv_div, div_eq_mul_inv, mul_inv, hsα_inv, ← Finset.prod_inv_distrib]
      have hneg : ∏ k : Fin s, ((q k : ℚ) ^ (σ_eff k * (e k : ℤ)))⁻¹ =
          ∏ k : Fin s, (q k : ℚ) ^ (-(σ_eff k * (e k : ℤ))) :=
        Finset.prod_congr rfl fun k _ => (_root_.zpow_neg _ _).symm
      rw [hneg]; ring
    rw [hinv_eq]
    have h1 := QValGe_mul hp (QValGe_int p hp s_α) (QValGe_nat p hp b₀_eff)
    have ha_inv : QValGe p 0 (a₀_eff : ℚ)⁻¹ := ⟨1, a₀_eff, hp_a0e, by omega, by simp⟩
    have h2 := QValGe_mul hp h1 ha_inv
    simpa using QValGe_mul hp h2 (hQ0_prod (fun k => -(σ_eff k * (e k : ℤ))))
  have hα_eff_cong : QValGe p m (α - 1) := by
    rcases hs_flip with hsf | hsf
    · have heq : α = α_orig := by
        dsimp only [α, α_orig, a₀_eff, b₀_eff, σ_eff]; simp [hsf]
      rw [heq]; exact hα_cong
    · have heq : α = α_orig⁻¹ := by
        dsimp only [α, α_orig, a₀_eff, b₀_eff, σ_eff]
        have hne : (-1 : ℤ) ≠ 1 := by norm_num
        simp only [hsf, hne, ↓reduceIte, neg_one_mul]
        have hsα_inv : (s_α : ℚ)⁻¹ = (s_α : ℚ) := by rcases hs_α with rfl | rfl <;> norm_num
        rw [mul_inv, inv_div, div_eq_mul_inv (b₀ : ℚ), mul_inv, hsα_inv, ← Finset.prod_inv_distrib]
        have hneg : ∏ k : Fin s, ((q k : ℚ) ^ (σ k * (e k : ℤ)))⁻¹ =
            ∏ k : Fin s, (q k : ℚ) ^ (-(σ k) * (e k : ℤ)) :=
          Finset.prod_congr rfl fun k _ => by rw [← _root_.zpow_neg, neg_mul]
        rw [hneg]; ring
      have hα_orig_ne0 : α_orig ≠ 0 := fun h0 => hα_ne0 (by rw [heq, h0, _root_.inv_zero])
      have hsub : α - 1 = -(α * (α_orig - 1)) := by
        rw [heq]; field_simp [hα_orig_ne0]; ring
      rw [hsub]
      have h1 := QValGe_mul hp hα0 hα_cong
      rw [Nat.zero_add] at h1
      exact QValGe_neg h1
  -- Step 2: Slopes `ξ₁, ξ₂`, shear `i pt := -⌊ξ₁ pt.1 + ξ₂ pt.2⌋`, and filtered triangle `S`, `S'`!
  set ξ₁ : ℝ := (v₁ k0 : ℝ) / (e k0 : ℝ)
  set ξ₂ : ℝ := (v₂ k0 : ℝ) / (e k0 : ℝ)
  set ξ_min : ℝ := (C₀ : ℝ) / (e k0 : ℝ)
  set ξ_max : ℝ := ((U_cnt * C₀ : ℕ) : ℝ) / (e k0 : ℝ)
  have he0_rpos : (0 : ℝ) < (e k0 : ℝ) := by exact_mod_cast (he_pos k0)
  have hξ_min_pos : 0 < ξ_min := div_pos (by exact_mod_cast hC0_pos) he0_rpos
  have hξ1_ge_min : ξ_min ≤ ξ₁ :=
    div_le_div_of_nonneg_right (by exact_mod_cast hv1_ge) he0_rpos.le
  have hξ1_pos : 0 < ξ₁ := lt_of_lt_of_le hξ_min_pos hξ1_ge_min
  have hξ2_ge_ratio : (ratio : ℝ) * ξ₁ ≤ ξ₂ := by
    have hr : ((ratio : ℤ) * v₁ k0 : ℝ) ≤ (v₂ k0 : ℝ) := by exact_mod_cast hv2_ge
    push_cast at hr
    dsimp only [ξ₁, ξ₂]
    rw [mul_div_assoc', div_le_div_iff_of_pos_right he0_rpos]; exact hr
  have hξ1_le_ξ2 : ξ₁ ≤ ξ₂ := by
    have hr2 : (2 : ℝ) ≤ (ratio : ℝ) := by exact_mod_cast hratio_ge2
    nlinarith only [hξ2_ge_ratio, hr2, hξ1_pos]
  have hξ2_pos : 0 < ξ₂ := lt_of_lt_of_le hξ1_pos hξ1_le_ξ2
  have hξ2_lt_max : ξ₂ < ξ_max :=
    div_lt_div_of_pos_right (by exact_mod_cast hv2_lt) he0_rpos
  have hξ2_le_max : ξ₂ ≤ ξ_max := hξ2_lt_max.le
  rcases hξ_small with ⟨hξmax_lt_εw, hξmax_lt_gap, hξmax_lt_half, hratio_big⟩
  let i : ℕ × ℕ → ℤ := fun pt => -⌊ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)⌋
  set S : Finset (ℕ × ℕ) :=
    (simplex2D (L + 1)).filter (fun pt => Int.fract (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) ≤ δ)
  set L' : ℕ := L - 1
  set δ_in : ℝ := δ - ξ₁
  set S' : Finset (ℕ × ℕ) :=
    (simplex2D (L' + 1)).filter (fun pt => Int.fract (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) ≤ δ_in)
  have hL'_eq : L' + 1 = L := by dsimp only [L']; omega
  have hδ_in_pos : 0 < δ_in := by dsimp only [δ_in]; linarith only [hξ1_le_ξ2, hξ2_lt_max, hξmax_lt_half, hδ_pos]
  have hδ_in_lt1 : δ_in < 1 := by dsimp only [δ_in]; linarith only [hδ_lt1, hξ1_pos]
  have hS'_sub : ∀ pt ∈ S', pt ∈ S := fun pt hpt => by
    rcases Finset.mem_filter.mp hpt with ⟨hsim, hfr⟩
    rw [mem_simplex2D] at hsim
    refine Finset.mem_filter.mpr ⟨mem_simplex2D.mpr (by omega), ?_⟩
    dsimp only [δ_in] at hfr; linarith only [hfr, hξ1_pos]
  have hS'_const_and_succ : ∀ pt ∈ S', i (pt.1 + 1, pt.2) = i pt ∧ (pt.1 + 1, pt.2) ∈ S := fun pt hpt => by
    rcases Finset.mem_filter.mp hpt with ⟨hsim, hfr⟩
    rw [mem_simplex2D] at hsim
    have hfl_eq : ⌊ξ₁ * ((pt.1 + 1 : ℕ) : ℝ) + ξ₂ * (pt.2 : ℝ)⌋ =
        ⌊ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)⌋ := by
      rw [Int.floor_eq_iff]
      have h1 : (⌊ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)⌋ : ℝ) ≤ ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) := Int.floor_le _
      have hfr_eq : Int.fract (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) =
          (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) - (⌊ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)⌋ : ℝ) := rfl
      have hcast : ξ₁ * ((pt.1 + 1 : ℕ) : ℝ) + ξ₂ * (pt.2 : ℝ) =
          (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) + ξ₁ := by push_cast; ring
      rw [hcast]
      dsimp only [δ_in] at hfr
      exact ⟨by linarith only [h1, hξ1_pos], by linarith only [hfr, hfr_eq, hδ_lt1]⟩
    refine ⟨by dsimp only [i]; rw [hfl_eq], Finset.mem_filter.mpr ⟨mem_simplex2D.mpr (by omega), ?_⟩⟩
    change (ξ₁ * ((pt.1 + 1 : ℕ) : ℝ) + ξ₂ * (pt.2 : ℝ)) -
        (⌊ξ₁ * ((pt.1 + 1 : ℕ) : ℝ) + ξ₂ * (pt.2 : ℝ)⌋ : ℝ) ≤ δ
    rw [hfl_eq]
    have hcast : ξ₁ * ((pt.1 + 1 : ℕ) : ℝ) + ξ₂ * (pt.2 : ℝ) =
        (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) + ξ₁ := by push_cast; ring
    rw [hcast]
    have hfr_eq : Int.fract (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) =
        (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) - (⌊ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)⌋ : ℝ) := rfl
    dsimp only [δ_in] at hfr
    linarith only [hfr, hfr_eq]
  -- Step 3: Verify 2D polynomial zero estimate on `S'` via Theorem 57.4 (`sheared_2d_poly_zero_estimate`)!
  have hpoly_zero : ∀ R : MvPolynomial (Fin 2) ℚ, R ≠ 0 → R.totalDegree < D₀ + D₁ →
      (∀ pt ∈ S', eval2Q (pt.1, pt.2) R = 0) → False := by
    intro R hR_ne hR_deg hR_zero
    set δ' : ℝ := δ - ξ_max
    have hδ'_le : δ' ≤ δ_in := by dsimp only [δ', δ_in]; linarith only [hξ1_le_ξ2, hξ2_le_max]
    have hδ'_pos : 0 < δ' := by dsimp only [δ']; linarith only [hξmax_lt_half, hδ_pos]
    set ω_max : ℝ := (2 / δ') * ξ_max
    have hω_max_nn : 0 ≤ ω_max := by positivity
    have hnonres : ∀ p_i q_i : ℤ, (p_i ≠ 0 ∨ q_i ≠ 0) → (max (|p_i| : ℝ) (|q_i| : ℝ) ≤ 1 / δ_in) →
        ξ_min ≤ |(q_i : ℝ) * ξ₁ - (p_i : ℝ) * ξ₂| ∧ |(q_i : ℝ) * ξ₁ - (p_i : ℝ) * ξ₂| ≤ ω_max := by
      intro p_i q_i hne hmax
      have hp_le : |(p_i : ℝ)| ≤ 1 / δ' := by
        have h1 : |(p_i : ℝ)| ≤ 1 / δ_in := le_trans (le_max_left _ _) hmax
        exact le_trans h1 (one_div_le_one_div_of_le hδ'_pos hδ'_le)
      have hq_le : |(q_i : ℝ)| ≤ 1 / δ' := by
        have h1 : |(q_i : ℝ)| ≤ 1 / δ_in := le_trans (le_max_right _ _) hmax
        exact le_trans h1 (one_div_le_one_div_of_le hδ'_pos hδ'_le)
      constructor
      · by_cases hp0 : p_i = 0
        · have hq0 : q_i ≠ 0 := hne.resolve_left (not_not.mpr hp0)
          have hq1 : (1 : ℝ) ≤ |(q_i : ℝ)| := by
            have : (1 : ℤ) ≤ |q_i| := Int.one_le_abs hq0
            exact_mod_cast this
          rw [hp0, Int.cast_zero, zero_mul, sub_zero, abs_mul, abs_of_pos hξ1_pos]
          nlinarith only [hq1, hξ1_ge_min, hξ_min_pos]
        · have hp1 : (1 : ℝ) ≤ |(p_i : ℝ)| := by
            have : (1 : ℤ) ≤ |p_i| := Int.one_le_abs hp0
            exact_mod_cast this
          have hrev : |(p_i : ℝ)| * ξ₂ - |(q_i : ℝ)| * ξ₁ ≤ |(q_i : ℝ) * ξ₁ - (p_i : ℝ) * ξ₂| := by
            have htri := abs_sub_abs_le_abs_sub ((p_i : ℝ) * ξ₂) ((q_i : ℝ) * ξ₁)
            rw [abs_mul, abs_mul, abs_of_pos hξ2_pos, abs_of_pos hξ1_pos, abs_sub_comm] at htri
            exact htri
          have h1 : (1 : ℝ) * ξ₂ ≤ |(p_i : ℝ)| * ξ₂ := mul_le_mul_of_nonneg_right hp1 hξ2_pos.le
          have h2 : |(q_i : ℝ)| * ξ₁ ≤ (1 / δ') * ξ₁ := mul_le_mul_of_nonneg_right hq_le hξ1_pos.le
          have h3 : (1 / δ' + 1) * ξ₁ ≤ (ratio : ℝ) * ξ₁ := mul_le_mul_of_nonneg_right hratio_big hξ1_pos.le
          linarith only [hrev, h1, h2, h3, hξ2_ge_ratio, hξ1_ge_min]
      · have htri : |(q_i : ℝ) * ξ₁ - (p_i : ℝ) * ξ₂| ≤ |(q_i : ℝ)| * ξ₁ + |(p_i : ℝ)| * ξ₂ := by
          have h1 := abs_sub ((q_i : ℝ) * ξ₁) ((p_i : ℝ) * ξ₂)
          rw [abs_mul, abs_mul, abs_of_pos hξ1_pos, abs_of_pos hξ2_pos] at h1
          exact h1
        have h1 : |(q_i : ℝ)| * ξ₁ ≤ (1 / δ') * ξ_max := by
          calc |(q_i : ℝ)| * ξ₁ ≤ (1 / δ') * ξ₁ := mul_le_mul_of_nonneg_right hq_le hξ1_pos.le
            _ ≤ (1 / δ') * ξ_max := mul_le_mul_of_nonneg_left (le_trans hξ1_le_ξ2 hξ2_le_max) (by positivity)
        have h2 : |(p_i : ℝ)| * ξ₂ ≤ (1 / δ') * ξ_max := by
          calc |(p_i : ℝ)| * ξ₂ ≤ (1 / δ') * ξ₂ := mul_le_mul_of_nonneg_right hp_le hξ2_pos.le
            _ ≤ (1 / δ') * ξ_max := mul_le_mul_of_nonneg_left hξ2_le_max (by positivity)
        dsimp only [ω_max]
        linarith only [htri, h1, h2, show (2 / δ') * ξ_max = (1 / δ') * ξ_max + (1 / δ') * ξ_max by ring]
    have hW_pos_actual : (0 : ℝ) < (ε_w - ξ₂) * (W : ℝ) ^ 2 - 2 * (W : ℝ) / ξ₂ - 1 := by
      have h1 : (ε_w - ξ_max) * (W : ℝ) ^ 2 ≤ (ε_w - ξ₂) * (W : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hξ2_le_max]) (by positivity)
      have h2 : 2 * (W : ℝ) / ξ₂ ≤ 2 * (W : ℝ) / ξ_min :=
        div_le_div_of_nonneg_left (by positivity) hξ_min_pos (le_trans hξ1_ge_min hξ1_le_ξ2)
      linarith only [hW_pos, h1, h2]
    have harea_actual :
        let LineBd := δ_in * ((L' : ℝ) + 1) + ω_max * ((L' : ℝ) + 1) + 2 * δ_in / ξ_min + 3
        let Wlow := (ε_w - ξ₂) * (W : ℝ) ^ 2 - 2 * (W : ℝ) / ξ₂ - 1
        max (((D₀ + D₁ : ℕ) : ℝ) * LineBd) (((D₀ + D₁ : ℕ) : ℝ) ^ 2) +
            (((D₀ + D₁ : ℕ) : ℝ) ^ 2 / (2 * Wlow)) * ((L' : ℝ) + 1) <
          (δ_in - ε_w - ξ₂) * ((L' - 2 * W + 1 : ℕ) : ℝ) ^ 2 / 2 - 2 * ((L' - 2 * W + 1 : ℕ) : ℝ) / ξ₂ := by
      dsimp only
      set Wlow_lo : ℝ := (ε_w - ξ_max) * (W : ℝ) ^ 2 - 2 * (W : ℝ) / ξ_min - 1
      set Wlow_ac : ℝ := (ε_w - ξ₂) * (W : ℝ) ^ 2 - 2 * (W : ℝ) / ξ₂ - 1
      have hWlow_le : Wlow_lo ≤ Wlow_ac := by
        have h1 : (ε_w - ξ_max) * (W : ℝ) ^ 2 ≤ (ε_w - ξ₂) * (W : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hξ2_le_max]) (by positivity)
        have h2 : 2 * (W : ℝ) / ξ₂ ≤ 2 * (W : ℝ) / ξ_min :=
          div_le_div_of_nonneg_left (by positivity) hξ_min_pos (le_trans hξ1_ge_min hξ1_le_ξ2)
        dsimp only [Wlow_lo, Wlow_ac]; linarith only [h1, h2]
      have hLine_le : δ_in * ((L' : ℝ) + 1) + ω_max * ((L' : ℝ) + 1) + 2 * δ_in / ξ_min + 3 ≤
          δ * ((L' : ℝ) + 1) + ω_max * ((L' : ℝ) + 1) + 2 * δ / ξ_min + 3 := by
        have h1 : δ_in * ((L' : ℝ) + 1) ≤ δ * ((L' : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by dsimp only [δ_in]; linarith only [hξ1_pos]) (by positivity)
        have h2 : 2 * δ_in / ξ_min ≤ 2 * δ / ξ_min :=
          div_le_div_of_nonneg_right (by dsimp only [δ_in]; linarith only [hξ1_pos]) hξ_min_pos.le
        linarith only [h1, h2]
      have hmax_le :
          max (((D₀ + D₁ : ℕ) : ℝ) * (δ_in * ((L' : ℝ) + 1) + ω_max * ((L' : ℝ) + 1) + 2 * δ_in / ξ_min + 3))
              (((D₀ + D₁ : ℕ) : ℝ) ^ 2) ≤
          max (((m + 2 * D₁ : ℕ) : ℝ) * (δ * ((L' : ℝ) + 1) + ω_max * ((L' : ℝ) + 1) + 2 * δ / ξ_min + 3))
              (((m + 2 * D₁ : ℕ) : ℝ) ^ 2) := by
        rw [hD_eq]
        exact max_le_max (mul_le_mul_of_nonneg_left hLine_le (Nat.cast_nonneg _)) (le_refl _)
      have hdiv_le :
          (((D₀ + D₁ : ℕ) : ℝ) ^ 2 / (2 * Wlow_ac)) * ((L' : ℝ) + 1) ≤
          (((m + 2 * D₁ : ℕ) : ℝ) ^ 2 / (2 * Wlow_lo)) * ((L' : ℝ) + 1) := by
        rw [hD_eq]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (by linarith only [hW_pos]) (by linarith only [hWlow_le])
      have hrhs_ge :
          (δ' - ε_w - ξ_max) * ((L' - 2 * W + 1 : ℕ) : ℝ) ^ 2 / 2 - 2 * ((L' - 2 * W + 1 : ℕ) : ℝ) / ξ_min ≤
          (δ_in - ε_w - ξ₂) * ((L' - 2 * W + 1 : ℕ) : ℝ) ^ 2 / 2 - 2 * ((L' - 2 * W + 1 : ℕ) : ℝ) / ξ₂ := by
        have h1 : (δ' - ε_w - ξ_max) * ((L' - 2 * W + 1 : ℕ) : ℝ) ^ 2 / 2 ≤
            (δ_in - ε_w - ξ₂) * ((L' - 2 * W + 1 : ℕ) : ℝ) ^ 2 / 2 := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by norm_num)
          linarith only [hδ'_le, hξ2_le_max]
        have h2 : 2 * ((L' - 2 * W + 1 : ℕ) : ℝ) / ξ₂ ≤ 2 * ((L' - 2 * W + 1 : ℕ) : ℝ) / ξ_min :=
          div_le_div_of_nonneg_left (by positivity) hξ_min_pos (le_trans hξ1_ge_min hξ1_le_ξ2)
        linarith only [h1, h2]
      exact lt_of_le_of_lt (add_le_add hmax_le hdiv_le) (lt_of_lt_of_le harea_big hrhs_ge)
    exact sheared_2d_poly_zero_estimate (by omega) hW_le hδ_in_pos hδ_in_lt1
      hεw_pos (by dsimp only [δ_in]; linarith only [hξ1_le_ξ2, hξ2_lt_max, hξmax_lt_gap, hξ1_pos])
      hξ2_pos (lt_of_lt_of_le hξ2_lt_max hξmax_lt_εw.le)
      (by dsimp only [δ_in]; linarith only [hξ1_le_ξ2, hξ2_lt_max, hξmax_lt_gap])
      hξ_min_pos hω_max_nn hnonres hW_pos_actual harea_actual hR_ne hR_deg hR_zero
  -- Step 4: Extract nonzero `N × N` minor `T : Row2D D₀ D₁ → ℕ × ℕ` with `range T ⊆ S`!
  obtain ⟨T, _hT_inj, hT_mem, hM_det_ne⟩ :=
    exists_nonzero_minor_2d_sheared hα_ne0 hβ1_ne0 hβ1_ne1 hβ2_ne0 hS'_sub
      (fun pt hpt => (hS'_const_and_succ pt hpt).2)
      (fun pt hpt => (hS'_const_and_succ pt hpt).1) hpoly_zero
  set M := rectSheared2DMatrix D₀ D₁ α β₁ β₂ i T
  -- Step 5: Exact lossless `p`-adic valuation lower bound: `QValGe p (K₁ * m) M.det`!
  have hM_qval : QValGe p (K₁ * m) M.det := by
    have h := det_rect_sheared_2d_padic_val_ge hp (le_refl D₀)
      hα_ne0 hα0 hαinv0 hα_eff_cong hβ1_1 hβ2_1 i T
    rw [card_simplex2D, Nat.mul_comm D₁] at h
    exact h
  -- Step 6: Clear all `K₁` bottom rows simultaneously with a single positive integer `D_bot`!
  set posS : Finset (Fin s) := Finset.univ.filter (fun k : Fin s => σ_eff k = 1)
  set negS : Finset (Fin s) := Finset.univ.filter (fun k : Fin s => σ_eff k = -1)
  have hdisj_pn : Disjoint posS negS := by
    rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
  have hunion_pn : posS ∪ negS = Finset.univ := by
    ext k; simp only [posS, negS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hσ_eff k
  set E_a0 : ℕ := ⌈ξ_max * (L : ℝ)⌉₊
  set E_pos : ℕ := ⌈(L : ℝ) / (B : ℝ)⌉₊
  let E_neg : Fin s → ℕ := fun k => ⌈δ * (e k : ℝ) + (L : ℝ) / (B : ℝ)⌉₊
  set D_bot : ℕ := a₀_eff ^ E_a0 * (∏ k ∈ posS, (q k) ^ E_pos) * (∏ k ∈ negS, (q k) ^ (E_neg k)) * d₀ ^ L
  have hD_pos : 0 < D_bot :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos ha0e _)
      (Finset.prod_pos fun k _ => pow_pos (hq_prime k).pos _))
      (Finset.prod_pos fun k _ => pow_pos (hq_prime k).pos _)) (pow_pos hd0_pos _)
  have hD_entry_int : ∀ pt ∈ S, ∃ z : ℤ,
      (z : ℚ) = (D_bot : ℚ) * α ^ i pt * β₁ ^ pt.1 * β₂ ^ pt.2 := fun pt hpt => by
    rcases Finset.mem_filter.mp hpt with ⟨hsim, hfrac⟩
    rw [mem_simplex2D] at hsim
    have hsum_le_L : pt.1 + pt.2 ≤ L := by omega
    have hlin_nn : 0 ≤ ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) := by positivity
    have hfl_nn : 0 ≤ ⌊ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)⌋ := Int.floor_nonneg.mpr hlin_nn
    set n_i : ℕ := ⌊ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)⌋.toNat
    have hi_eq : i pt = -(n_i : ℤ) := by
      dsimp only [i, n_i]; rw [Int.toNat_of_nonneg hfl_nn]
    have hni_le_Ea0 : n_i ≤ E_a0 := by
      have h1 : (n_i : ℝ) ≤ ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) := by
        have hfl_eq : (n_i : ℤ) = ⌊ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)⌋ := Int.toNat_of_nonneg hfl_nn
        have hfl_le : (⌊ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)⌋ : ℝ) ≤ ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) := Int.floor_le _
        exact_mod_cast (by rw [hfl_eq]; exact hfl_le : ((n_i : ℤ) : ℝ) ≤ _)
      have h2 : ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) ≤ ξ_max * (L : ℝ) := by
        have hsum_r : (pt.1 : ℝ) + (pt.2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hsum_le_L
        have hp1 : (0 : ℝ) ≤ (pt.1 : ℝ) := Nat.cast_nonneg pt.1
        have hp2 : (0 : ℝ) ≤ (pt.2 : ℝ) := Nat.cast_nonneg pt.2
        nlinarith only [hξ1_le_ξ2, hξ2_le_max, hsum_r, hp1, hp2, hξ2_pos]
      have h3 : (n_i : ℝ) ≤ (E_a0 : ℝ) := le_trans (le_trans h1 h2) (Nat.le_ceil _)
      exact_mod_cast h3
    have hx_nn : 0 ≤ ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) + (i pt : ℝ) := by
      dsimp only [i]; push_cast; linarith only [Int.floor_le (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ))]
    have hx_le_δ : ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) + (i pt : ℝ) ≤ δ := by
      dsimp only [i]; push_cast
      have hfr_eq : Int.fract (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) =
          (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) - (⌊ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)⌋ : ℝ) := rfl
      linarith only [hfrac, hfr_eq]
    have hB_rpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
    have herr_abs : ∀ k : Fin s,
        |((v₁ k : ℝ) - ξ₁ * (e k : ℝ)) * (pt.1 : ℝ) + ((v₂ k : ℝ) - ξ₂ * (e k : ℝ)) * (pt.2 : ℝ)| ≤
          (L : ℝ) / (B : ℝ) := fun k => by
      have h1 : |(v₁ k : ℝ) - ξ₁ * (e k : ℝ)| ≤ 1 / (B : ℝ) := hbuck1 k
      have h2 : |(v₂ k : ℝ) - ξ₂ * (e k : ℝ)| ≤ 1 / (B : ℝ) := hbuck2 k
      have htri := abs_add_le (((v₁ k : ℝ) - ξ₁ * (e k : ℝ)) * (pt.1 : ℝ))
          (((v₂ k : ℝ) - ξ₂ * (e k : ℝ)) * (pt.2 : ℝ))
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg pt.1 : (0 : ℝ) ≤ _),
          abs_of_nonneg (Nat.cast_nonneg pt.2 : (0 : ℝ) ≤ _)] at htri
      have hm1 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg pt.1)
      have hm2 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg pt.2)
      have hsum_r : (pt.1 : ℝ) + (pt.2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hsum_le_L
      have hdiv_le : ((pt.1 : ℝ) + (pt.2 : ℝ)) / (B : ℝ) ≤ (L : ℝ) / (B : ℝ) :=
        div_le_div_of_nonneg_right hsum_r hB_rpos.le
      linarith only [htri, hm1, hm2, hdiv_le,
        show (1 / (B : ℝ)) * (pt.1 : ℝ) + (1 / (B : ℝ)) * (pt.2 : ℝ) = ((pt.1 : ℝ) + (pt.2 : ℝ)) / (B : ℝ) by ring]
    have hexp_pos : ∀ k ∈ posS,
        0 ≤ (E_pos : ℤ) + (e k : ℤ) * i pt + v₁ k * (pt.1 : ℤ) + v₂ k * (pt.2 : ℤ) := fun k _ => by
      have hLB_le : (L : ℝ) / (B : ℝ) ≤ (E_pos : ℝ) := Nat.le_ceil _
      have herr_lo : -((L : ℝ) / (B : ℝ)) ≤
          ((v₁ k : ℝ) - ξ₁ * (e k : ℝ)) * (pt.1 : ℝ) + ((v₂ k : ℝ) - ξ₂ * (e k : ℝ)) * (pt.2 : ℝ) :=
        (abs_le.mp (herr_abs k)).1
      have hterm1 : 0 ≤ (e k : ℝ) * (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) + (i pt : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg _) hx_nn
      have hdecomp : (e k : ℝ) * (i pt : ℝ) + (v₁ k : ℝ) * (pt.1 : ℝ) + (v₂ k : ℝ) * (pt.2 : ℝ) =
          (e k : ℝ) * (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) + (i pt : ℝ)) +
          (((v₁ k : ℝ) - ξ₁ * (e k : ℝ)) * (pt.1 : ℝ) + ((v₂ k : ℝ) - ξ₂ * (e k : ℝ)) * (pt.2 : ℝ)) := by ring
      have hreal : (0 : ℝ) ≤ (E_pos : ℝ) + (e k : ℝ) * (i pt : ℝ) + (v₁ k : ℝ) * (pt.1 : ℝ) + (v₂ k : ℝ) * (pt.2 : ℝ) := by
        linarith only [hdecomp, hterm1, herr_lo, hLB_le]
      exact_mod_cast hreal
    have hexp_neg : ∀ k ∈ negS,
        0 ≤ (E_neg k : ℤ) - (e k : ℤ) * i pt - v₁ k * (pt.1 : ℤ) - v₂ k * (pt.2 : ℤ) := fun k _ => by
      have hEneg_ge : δ * (e k : ℝ) + (L : ℝ) / (B : ℝ) ≤ (E_neg k : ℝ) := Nat.le_ceil _
      have herr_hi : ((v₁ k : ℝ) - ξ₁ * (e k : ℝ)) * (pt.1 : ℝ) + ((v₂ k : ℝ) - ξ₂ * (e k : ℝ)) * (pt.2 : ℝ) ≤
          (L : ℝ) / (B : ℝ) := (abs_le.mp (herr_abs k)).2
      have hterm1 : (e k : ℝ) * (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) + (i pt : ℝ)) ≤ δ * (e k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hx_le_δ (Nat.cast_nonneg (e k))
        linarith only [this]
      have hdecomp : -(e k : ℝ) * (i pt : ℝ) - (v₁ k : ℝ) * (pt.1 : ℝ) - (v₂ k : ℝ) * (pt.2 : ℝ) =
          -((e k : ℝ) * (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) + (i pt : ℝ)) +
            (((v₁ k : ℝ) - ξ₁ * (e k : ℝ)) * (pt.1 : ℝ) + ((v₂ k : ℝ) - ξ₂ * (e k : ℝ)) * (pt.2 : ℝ))) := by ring
      have hreal : (0 : ℝ) ≤ (E_neg k : ℝ) - (e k : ℝ) * (i pt : ℝ) - (v₁ k : ℝ) * (pt.1 : ℝ) - (v₂ k : ℝ) * (pt.2 : ℝ) := by
        linarith only [hdecomp, hterm1, herr_hi, hEneg_ge]
      exact_mod_cast hreal
    let z : ℤ :=
      s_α ^ n_i * (a₀_eff : ℤ) ^ (E_a0 - n_i) * (b₀_eff : ℤ) ^ n_i *
      (∏ k ∈ posS, (q k : ℤ) ^ ((E_pos : ℤ) + (e k : ℤ) * i pt + v₁ k * (pt.1 : ℤ) + v₂ k * (pt.2 : ℤ)).toNat) *
      (∏ k ∈ negS, (q k : ℤ) ^ ((E_neg k : ℤ) - (e k : ℤ) * i pt - v₁ k * (pt.1 : ℤ) - v₂ k * (pt.2 : ℤ)).toNat) *
      (d₁ : ℤ) ^ pt.1 * (d₂ : ℤ) ^ pt.2 * (d₀ : ℤ) ^ (L - pt.1 - pt.2)
    refine ⟨z, ?_⟩
    dsimp only [z, D_bot, α, β₁, β₂]
    have hsα_zpow : (s_α : ℚ) ^ i pt = ((s_α : ℚ) ^ n_i) := by
      rw [hi_eq, _root_.zpow_neg, zpow_natCast]
      rcases hs_α with rfl | rfl
      · simp
      · rw [← inv_pow]; norm_num
    have ha0_eq : (a₀_eff : ℚ) ^ E_a0 * (a₀_eff : ℚ) ^ i pt = (a₀_eff : ℚ) ^ (E_a0 - n_i) := by
      rw [hi_eq, ← zpow_natCast (a₀_eff : ℚ) E_a0, ← zpow_add₀ ha0e_ne0, ← zpow_natCast]
      congr 1; omega
    have hb0_eq : ((b₀_eff : ℚ) ^ i pt)⁻¹ = (b₀_eff : ℚ) ^ n_i := by
      rw [hi_eq, _root_.zpow_neg, inv_inv, zpow_natCast]
    have hd0_eq : (d₀ : ℚ) ^ L * ((d₁ : ℚ) / (d₀ : ℚ)) ^ pt.1 * ((d₂ : ℚ) / (d₀ : ℚ)) ^ pt.2 =
        (d₁ : ℚ) ^ pt.1 * (d₂ : ℚ) ^ pt.2 * (d₀ : ℚ) ^ (L - pt.1 - pt.2) := by
      have hd0_ne0 : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0_pos.ne'
      rw [div_pow, div_pow, show (d₀ : ℚ) ^ L = (d₀ : ℚ) ^ pt.1 * (d₀ : ℚ) ^ pt.2 * (d₀ : ℚ) ^ (L - pt.1 - pt.2) by
        rw [← pow_add, ← pow_add, show pt.1 + pt.2 + (L - pt.1 - pt.2) = L by omega]]
      field_simp [hd0_ne0]
    have hprod_eq :
        (∏ k ∈ posS, (q k : ℚ) ^ E_pos) * (∏ k ∈ negS, (q k : ℚ) ^ (E_neg k)) *
        ((∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * (e k : ℤ))) ^ i pt *
         (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * v₁ k)) ^ pt.1 *
         (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * v₂ k)) ^ pt.2) =
        (∏ k ∈ posS, (q k : ℚ) ^ ((E_pos : ℤ) + (e k : ℤ) * i pt + v₁ k * (pt.1 : ℤ) + v₂ k * (pt.2 : ℤ)).toNat) *
        (∏ k ∈ negS, (q k : ℚ) ^ ((E_neg k : ℤ) - (e k : ℤ) * i pt - v₁ k * (pt.1 : ℤ) - v₂ k * (pt.2 : ℤ)).toNat) := by
      have hp1 : (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * (e k : ℤ))) ^ i pt =
          ∏ k : Fin s, ((q k : ℚ) ^ (σ_eff k * (e k : ℤ))) ^ i pt := by
        rw [hi_eq, _root_.zpow_neg, zpow_natCast, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun k _ => by rw [_root_.zpow_neg, zpow_natCast]
      have hp2 : (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * v₁ k)) ^ pt.1 =
          ∏ k : Fin s, ((q k : ℚ) ^ (σ_eff k * v₁ k)) ^ pt.1 := (Finset.prod_pow _ _ _).symm
      have hp3 : (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * v₂ k)) ^ pt.2 =
          ∏ k : Fin s, ((q k : ℚ) ^ (σ_eff k * v₂ k)) ^ pt.2 := (Finset.prod_pow _ _ _).symm
      rw [hp1, hp2, hp3, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      have hsplit_univ : ∀ f_q : Fin s → ℚ, (∏ k : Fin s, f_q k) =
          (∏ k ∈ posS, f_q k) * (∏ k ∈ negS, f_q k) := fun f_q => by
        rw [← Finset.prod_union hdisj_pn, hunion_pn]
      rw [hsplit_univ]
      have hpos_m : (∏ k ∈ posS, (q k : ℚ) ^ E_pos) *
          (∏ k ∈ posS, ((q k : ℚ) ^ (σ_eff k * (e k : ℤ))) ^ i pt *
            ((q k : ℚ) ^ (σ_eff k * v₁ k)) ^ pt.1 * ((q k : ℚ) ^ (σ_eff k * v₂ k)) ^ pt.2) =
          ∏ k ∈ posS, (q k : ℚ) ^ ((E_pos : ℤ) + (e k : ℤ) * i pt + v₁ k * (pt.1 : ℤ) + v₂ k * (pt.2 : ℤ)).toNat := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hσk : σ_eff k = 1 := (Finset.mem_filter.mp hk).2
        rw [hσk, one_mul, one_mul, one_mul, ← zpow_natCast (q k : ℚ) E_pos, ← _root_.zpow_mul,
            ← zpow_natCast ((q k : ℚ) ^ v₁ k) pt.1, ← _root_.zpow_mul,
            ← zpow_natCast ((q k : ℚ) ^ v₂ k) pt.2, ← _root_.zpow_mul,
            ← zpow_add₀ (hq_ne0 k), ← zpow_add₀ (hq_ne0 k), ← zpow_add₀ (hq_ne0 k), ← zpow_natCast]
        congr 1; have hnn := hexp_pos k hk; omega
      have hneg_m : (∏ k ∈ negS, (q k : ℚ) ^ (E_neg k)) *
          (∏ k ∈ negS, ((q k : ℚ) ^ (σ_eff k * (e k : ℤ))) ^ i pt *
            ((q k : ℚ) ^ (σ_eff k * v₁ k)) ^ pt.1 * ((q k : ℚ) ^ (σ_eff k * v₂ k)) ^ pt.2) =
          ∏ k ∈ negS, (q k : ℚ) ^ ((E_neg k : ℤ) - (e k : ℤ) * i pt - v₁ k * (pt.1 : ℤ) - v₂ k * (pt.2 : ℤ)).toNat := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hσk : σ_eff k = -1 := (Finset.mem_filter.mp hk).2
        rw [hσk, neg_one_mul, neg_one_mul, neg_one_mul, ← zpow_natCast (q k : ℚ) (E_neg k), ← _root_.zpow_mul,
            ← zpow_natCast ((q k : ℚ) ^ (-v₁ k)) pt.1, ← _root_.zpow_mul,
            ← zpow_natCast ((q k : ℚ) ^ (-v₂ k)) pt.2, ← _root_.zpow_mul,
            ← zpow_add₀ (hq_ne0 k), ← zpow_add₀ (hq_ne0 k), ← zpow_add₀ (hq_ne0 k), ← zpow_natCast]
        congr 1; have hnn := hexp_neg k hk; simp only [neg_mul]; omega
      calc _ = ((∏ k ∈ posS, (q k : ℚ) ^ E_pos) *
                (∏ k ∈ posS, ((q k : ℚ) ^ (σ_eff k * (e k : ℤ))) ^ i pt *
                  ((q k : ℚ) ^ (σ_eff k * v₁ k)) ^ pt.1 * ((q k : ℚ) ^ (σ_eff k * v₂ k)) ^ pt.2)) *
               ((∏ k ∈ negS, (q k : ℚ) ^ (E_neg k)) *
                (∏ k ∈ negS, ((q k : ℚ) ^ (σ_eff k * (e k : ℤ))) ^ i pt *
                  ((q k : ℚ) ^ (σ_eff k * v₁ k)) ^ pt.1 * ((q k : ℚ) ^ (σ_eff k * v₂ k)) ^ pt.2)) := by ring
        _ = _ := by rw [hpos_m, hneg_m]
    push_cast
    rw [mul_zpow, div_zpow, mul_zpow,
        mul_div_assoc (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * v₁ k)), mul_pow,
        mul_div_assoc (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * v₂ k)), mul_pow]
    calc _ = (s_α : ℚ) ^ n_i * (a₀_eff : ℚ) ^ (E_a0 - n_i) * (b₀_eff : ℚ) ^ n_i *
              ((∏ k ∈ posS, (q k : ℚ) ^ ((E_pos : ℤ) + (e k : ℤ) * i pt + v₁ k * (pt.1 : ℤ) + v₂ k * (pt.2 : ℤ)).toNat) *
               (∏ k ∈ negS, (q k : ℚ) ^ ((E_neg k : ℤ) - (e k : ℤ) * i pt - v₁ k * (pt.1 : ℤ) - v₂ k * (pt.2 : ℤ)).toNat)) *
              ((d₁ : ℚ) ^ pt.1 * (d₂ : ℚ) ^ pt.2 * (d₀ : ℚ) ^ (L - pt.1 - pt.2)) := by ring
      _ = ((s_α : ℚ) ^ i pt) * ((a₀_eff : ℚ) ^ E_a0 * (a₀_eff : ℚ) ^ i pt) * ((b₀_eff : ℚ) ^ i pt)⁻¹ *
              ((∏ k ∈ posS, (q k : ℚ) ^ E_pos) * (∏ k ∈ negS, (q k : ℚ) ^ (E_neg k)) *
                ((∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * (e k : ℤ))) ^ i pt *
                 (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * v₁ k)) ^ pt.1 *
                 (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * v₂ k)) ^ pt.2)) *
              ((d₀ : ℚ) ^ L * ((d₁ : ℚ) / (d₀ : ℚ)) ^ pt.1 * ((d₂ : ℚ) / (d₀ : ℚ)) ^ pt.2) := by
          rw [hsα_zpow, ha0_eq, hb0_eq, hprod_eq, hd0_eq]
      _ = _ := by rw [div_eq_mul_inv ((s_α : ℚ) ^ i pt * (a₀_eff : ℚ) ^ i pt)]; ring
  -- Build integer matrix `M_int` obtained by multiplying each of the `K₁` bottom rows of `M` by `D_bot`!
  let entryInt : Row2D D₀ D₁ → ℤ := fun c => Classical.choose (hD_entry_int (T c) (hT_mem c))
  have hentryInt_eq : ∀ c : Row2D D₀ D₁,
      (entryInt c : ℚ) = (D_bot : ℚ) * α ^ i (T c) * β₁ ^ (T c).1 * β₂ ^ (T c).2 := fun c =>
    Classical.choose_spec (hD_entry_int (T c) (hT_mem c))
  let M_int : Matrix (Row2D D₀ D₁) (Row2D D₀ D₁) ℤ := fun r c =>
    match r with
    | Sum.inl k => ((T c).1.choose k.1.1 : ℤ) * ((T c).2.choose k.1.2 : ℤ)
    | Sum.inr k => ((T c).1.choose k.1.1 : ℤ) * ((T c).2.choose k.1.2 : ℤ) * entryInt c
  have hMint_det : (M_int.det : ℚ) = (D_bot : ℚ) ^ K₁ * M.det := by
    let scale : Row2D D₀ D₁ → ℚ := fun r => match r with | Sum.inl _ => 1 | Sum.inr _ => (D_bot : ℚ)
    have hM_eq : (Int.castRingHom ℚ).mapMatrix M_int = Matrix.of (fun r c => scale r * M r c) := by
      ext r c
      change ((M_int r c : ℤ) : ℚ) = scale r * M r c
      cases r with
      | inl k => simp [M_int, scale, M, rectSheared2DMatrix]
      | inr k =>
        simp only [M_int, scale, M, rectSheared2DMatrix, Int.cast_mul, Int.cast_natCast, hentryInt_eq]
        ring
    have hdet_scale : (M_int.det : ℚ) = (∏ r : Row2D D₀ D₁, scale r) * M.det := by
      change (Int.castRingHom ℚ) M_int.det = _
      rw [RingHom.map_det (Int.castRingHom ℚ) M_int, hM_eq, ← Matrix.det_transpose]
      have hT : (Matrix.of (fun r c => scale r * M r c))ᵀ = Matrix.of (fun c r => scale r * Mᵀ c r) := rfl
      rw [hT, Matrix.det_mul_row, Matrix.det_transpose]
    have hprod_scale : ∏ r : Row2D D₀ D₁, scale r = (D_bot : ℚ) ^ K₁ := by
      rw [Fintype.prod_sum_type]
      simp [scale, card_simplex2D, K₁, Nat.mul_comm D₁]
    rw [hdet_scale, hprod_scale]
  -- Step 7: `p^(K₁ * m) ∣ M_int.det` and `M_int.det ≠ 0`, so `K₁ * m * log p ≤ log |M_int.det|`!
  have hMint_ne0 : M_int.det ≠ 0 := by
    intro h0
    have hD_ne0 : (D_bot : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hq0 : (D_bot : ℚ) ^ K₁ * M.det = 0 := by rw [← hMint_det, h0]; simp
    exact hM_det_ne ((mul_eq_zero.mp hq0).resolve_left (pow_ne_zero _ hD_ne0))
  have hp_dvd_det : (p : ℤ) ^ (K₁ * m) ∣ M_int.det := by
    have hq_det : QValGe p (K₁ * m) (M_int.det : ℚ) := by
      rw [hMint_det]
      have hD_q0 : QValGe p 0 ((D_bot : ℚ) ^ K₁) := by simpa using QValGe_pow hp (QValGe_nat p hp D_bot) K₁
      simpa using QValGe_mul hp hD_q0 hM_qval
    exact int_dvd_of_QValGe hp hq_det
  have hlow_log : (K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ) ≤ Real.log |(M_int.det : ℝ)| := by
    have hnat_dvd : p ^ (K₁ * m) ∣ M_int.det.natAbs := by
      have h1 : ((p ^ (K₁ * m) : ℕ) : ℤ) ∣ M_int.det := by simpa using hp_dvd_det
      exact Int.natCast_dvd.mp h1
    have hle : p ^ (K₁ * m) ≤ M_int.det.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hMint_ne0) hnat_dvd
    have hle_r : ((p : ℝ) ^ (K₁ * m)) ≤ |(M_int.det : ℝ)| := by
      have hna : ((M_int.det.natAbs : ℕ) : ℝ) = |(M_int.det : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [← hna]; exact_mod_cast hle
    have h1 := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) hle_r
    rw [Real.log_pow, Nat.cast_mul] at h1; exact h1
  -- Step 8: Archimedean upper bound on `log |M_int.det|`!
  set W_B_eff : ℝ := ∑ k ∈ negS, (e k : ℝ) * Real.log (q k : ℝ)
  set W_pos_orig : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ k = 1), (e k : ℝ) * Real.log (q k : ℝ)
  set W_neg_orig : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ k = -1), (e k : ℝ) * Real.log (q k : ℝ)
  have hWB_eff_le : W_B_eff ≤ max W_pos_orig W_neg_orig := by
    rcases hs_flip with hsf | hsf
    · have heq : negS = Finset.univ.filter (fun k : Fin s => σ k = -1) := by
        ext k; simp [negS, σ_eff, hsf]
      dsimp only [W_B_eff]; rw [heq]; exact le_max_right _ _
    · have heq : negS = Finset.univ.filter (fun k : Fin s => σ k = 1) := by
        ext k; simp [negS, σ_eff, hsf]
      dsimp only [W_B_eff]; rw [heq]; exact le_max_left _ _
  set W_all : ℝ := ∑ k : Fin s, Real.log (q k : ℝ)
  set α_r_orig : ℝ := (a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q k : ℝ) ^ (σ k * (e k : ℤ)))
  set α_r : ℝ := (a₀_eff : ℝ) / (b₀_eff : ℝ) * (∏ k : Fin s, (q k : ℝ) ^ (σ_eff k * (e k : ℤ)))
  have hα_r_pos : 0 < α_r :=
    mul_pos (div_pos (by exact_mod_cast ha0e) (by exact_mod_cast hb0e))
      (Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast (hq_prime k).pos) _)
  have habs_log_α : |Real.log α_r| = |Real.log α_r_orig| := by
    rcases hs_flip with hsf | hsf
    · have heq : α_r = α_r_orig := by
        dsimp only [α_r, α_r_orig, a₀_eff, b₀_eff, σ_eff]; simp [hsf]
      rw [heq]
    · have heq : α_r = α_r_orig⁻¹ := by
        dsimp only [α_r, α_r_orig, a₀_eff, b₀_eff, σ_eff]
        have hne : (-1 : ℤ) ≠ 1 := by norm_num
        simp only [hsf, hne, ↓reduceIte, neg_one_mul]
        rw [mul_inv, inv_div, ← Finset.prod_inv_distrib]
        have hneg : ∏ k : Fin s, ((q k : ℝ) ^ (σ k * (e k : ℤ)))⁻¹ =
            ∏ k : Fin s, (q k : ℝ) ^ (-(σ k) * (e k : ℤ)) :=
          Finset.prod_congr rfl fun k _ => by rw [← _root_.zpow_neg, neg_mul]
        rw [hneg]
      rw [heq, Real.log_inv, abs_neg]
  set B_bot : ℝ := (ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      δ * max W_pos_orig W_neg_orig + δ * |Real.log α_r_orig| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      (2 * (L : ℝ) / (B : ℝ) + 1) * W_all + (L : ℝ) * Real.log (Q : ℝ)
  have hentry_bd : ∀ c : Row2D D₀ D₁, |(entryInt c : ℝ)| ≤ Real.exp B_bot := fun c => by
    set pt : ℕ × ℕ := T c
    have hpt_mem : pt ∈ S := hT_mem c
    rcases Finset.mem_filter.mp hpt_mem with ⟨hsim, hfrac⟩
    rw [mem_simplex2D] at hsim
    have hsum_le_L : pt.1 + pt.2 ≤ L := by omega
    have hprod_q_e_pos : 0 < ∏ k : Fin s, (q k : ℝ) ^ (σ_eff k * (e k : ℤ)) :=
      Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast (hq_prime k).pos) _
    have hprod_q_v1_pos : 0 < ∏ k : Fin s, (q k : ℝ) ^ (σ_eff k * v₁ k) :=
      Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast (hq_prime k).pos) _
    have hprod_q_v2_pos : 0 < ∏ k : Fin s, (q k : ℝ) ^ (σ_eff k * v₂ k) :=
      Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast (hq_prime k).pos) _
    have hβ1_rpos : 0 < (∏ k : Fin s, (q k : ℝ) ^ (σ_eff k * v₁ k)) * (d₁ : ℝ) / (d₀ : ℝ) :=
      div_pos (mul_pos hprod_q_v1_pos (by exact_mod_cast hd1_pos)) (by exact_mod_cast hd0_pos)
    have hβ2_rpos : 0 < (∏ k : Fin s, (q k : ℝ) ^ (σ_eff k * v₂ k)) * (d₂ : ℝ) / (d₀ : ℝ) :=
      div_pos (mul_pos hprod_q_v2_pos (by exact_mod_cast hd2_pos)) (by exact_mod_cast hd0_pos)
    have heq_r : |(entryInt c : ℝ)| =
        (D_bot : ℝ) * α_r ^ i pt *
        ((∏ k : Fin s, (q k : ℝ) ^ (σ_eff k * v₁ k)) * (d₁ : ℝ) / (d₀ : ℝ)) ^ pt.1 *
        ((∏ k : Fin s, (q k : ℝ) ^ (σ_eff k * v₂ k)) * (d₂ : ℝ) / (d₀ : ℝ)) ^ pt.2 := by
      have hq_cast : ((entryInt c : ℚ) : ℝ) = ((D_bot : ℚ) * α ^ i pt * β₁ ^ pt.1 * β₂ ^ pt.2 : ℚ) :=
        congrArg (Rat.cast : ℚ → ℝ) (hentryInt_eq c)
      have hα_abs : |(α : ℝ)| = α_r := by
        dsimp only [α, α_r]; push_cast
        rw [abs_mul, abs_div, abs_mul, abs_of_pos (by exact_mod_cast ha0e : (0 : ℝ) < (a₀_eff : ℝ)),
            abs_of_pos (by exact_mod_cast hb0e : (0 : ℝ) < (b₀_eff : ℝ)),
            abs_of_pos hprod_q_e_pos]
        have hsα_abs : |(s_α : ℝ)| = 1 := by rcases hs_α with rfl | rfl <;> norm_num
        rw [hsα_abs, one_mul]
      have hβ1_abs : |(β₁ : ℝ)| = (∏ k : Fin s, (q k : ℝ) ^ (σ_eff k * v₁ k)) * (d₁ : ℝ) / (d₀ : ℝ) := by
        dsimp only [β₁]; push_cast; exact abs_of_pos hβ1_rpos
      have hβ2_abs : |(β₂ : ℝ)| = (∏ k : Fin s, (q k : ℝ) ^ (σ_eff k * v₂ k)) * (d₂ : ℝ) / (d₀ : ℝ) := by
        dsimp only [β₂]; push_cast; exact abs_of_pos hβ2_rpos
      have hlhs : ((entryInt c : ℚ) : ℝ) = (entryInt c : ℝ) := by simp
      rw [hlhs] at hq_cast
      rw [hq_cast]; push_cast
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by exact_mod_cast hD_pos : (0 : ℝ) < (D_bot : ℝ)),
          abs_zpow, abs_pow, abs_pow, hα_abs, hβ1_abs, hβ2_abs]
    have hentry_pos : 0 < |(entryInt c : ℝ)| := by
      rw [heq_r]
      exact mul_pos (mul_pos (mul_pos (by exact_mod_cast hD_pos) (zpow_pos hα_r_pos _))
        (pow_pos hβ1_rpos _)) (pow_pos hβ2_rpos _)
    rw [← Real.log_le_iff_le_exp hentry_pos]
    have hlog_eq : Real.log |(entryInt c : ℝ)| =
        ((E_a0 : ℝ) + (i pt : ℝ)) * Real.log (a₀_eff : ℝ) + (-(i pt : ℝ)) * Real.log (b₀_eff : ℝ) +
        (∑ k ∈ posS, (E_pos : ℝ) * Real.log (q k : ℝ)) +
        (∑ k ∈ negS, (E_neg k : ℝ) * Real.log (q k : ℝ)) +
        (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) + (i pt : ℝ)) *
          (∑ k : Fin s, (σ_eff k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ)) +
        (∑ k : Fin s, (σ_eff k : ℝ) *
          (((v₁ k : ℝ) - ξ₁ * (e k : ℝ)) * (pt.1 : ℝ) + ((v₂ k : ℝ) - ξ₂ * (e k : ℝ)) * (pt.2 : ℝ)) *
          Real.log (q k : ℝ)) +
        ((pt.1 : ℝ) * Real.log (d₁ : ℝ) + (pt.2 : ℝ) * Real.log (d₂ : ℝ) +
          ((L : ℝ) - (pt.1 : ℝ) - (pt.2 : ℝ)) * Real.log (d₀ : ℝ)) := by
      rw [heq_r]
      have hD_rpos : (0 : ℝ) < (D_bot : ℝ) := by exact_mod_cast hD_pos
      rw [Real.log_mul (mul_pos (mul_pos hD_rpos (zpow_pos hα_r_pos _)) (pow_pos hβ1_rpos _)).ne'
            (pow_pos hβ2_rpos _).ne',
          Real.log_mul (mul_pos hD_rpos (zpow_pos hα_r_pos _)).ne' (pow_pos hβ1_rpos _).ne',
          Real.log_mul hD_rpos.ne' (zpow_pos hα_r_pos _).ne',
          Real.log_zpow, Real.log_pow, Real.log_pow]
      have hlogD : Real.log (D_bot : ℝ) =
          (E_a0 : ℝ) * Real.log (a₀_eff : ℝ) +
          (∑ k ∈ posS, (E_pos : ℝ) * Real.log (q k : ℝ)) +
          (∑ k ∈ negS, (E_neg k : ℝ) * Real.log (q k : ℝ)) +
          (L : ℝ) * Real.log (d₀ : ℝ) := by
        dsimp only [D_bot]; push_cast
        have h1 : (0 : ℝ) < (a₀_eff : ℝ) ^ E_a0 := pow_pos (by exact_mod_cast ha0e) _
        have h2 : (0 : ℝ) < ∏ k ∈ posS, (q k : ℝ) ^ E_pos := Finset.prod_pos fun k _ => pow_pos (by exact_mod_cast (hq_prime k).pos) _
        have h3 : (0 : ℝ) < ∏ k ∈ negS, (q k : ℝ) ^ E_neg k := Finset.prod_pos fun k _ => pow_pos (by exact_mod_cast (hq_prime k).pos) _
        have h4 : (0 : ℝ) < (d₀ : ℝ) ^ L := pow_pos (by exact_mod_cast hd0_pos) _
        rw [Real.log_mul (mul_pos (mul_pos h1 h2) h3).ne' h4.ne',
            Real.log_mul (mul_pos h1 h2).ne' h3.ne',
            Real.log_mul h1.ne' h2.ne', Real.log_pow, Real.log_pow,
            Real.log_prod (fun k _ => (pow_pos (by exact_mod_cast (hq_prime k).pos) _).ne'),
            Real.log_prod (fun k _ => (pow_pos (by exact_mod_cast (hq_prime k).pos) _).ne')]
        simp only [Real.log_pow]
      have hlogα : Real.log α_r =
          Real.log (a₀_eff : ℝ) - Real.log (b₀_eff : ℝ) +
          ∑ k : Fin s, (σ_eff k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ) := by
        dsimp only [α_r]
        rw [Real.log_mul (div_pos (by exact_mod_cast ha0e) (by exact_mod_cast hb0e)).ne' hprod_q_e_pos.ne',
            Real.log_div (by exact_mod_cast (by omega : a₀_eff ≠ 0)) (by exact_mod_cast (by omega : b₀_eff ≠ 0)),
            Real.log_prod (fun k _ => (zpow_pos (by exact_mod_cast (hq_prime k).pos) _).ne')]
        congr 1; refine Finset.sum_congr rfl fun k _ => by rw [Real.log_zpow]; push_cast; ring
      have hlogβ1 : Real.log ((∏ k : Fin s, (q k : ℝ) ^ (σ_eff k * v₁ k)) * (d₁ : ℝ) / (d₀ : ℝ)) =
          (∑ k : Fin s, (σ_eff k : ℝ) * (v₁ k : ℝ) * Real.log (q k : ℝ)) +
          Real.log (d₁ : ℝ) - Real.log (d₀ : ℝ) := by
        rw [Real.log_div (mul_pos hprod_q_v1_pos (by exact_mod_cast hd1_pos)).ne' (by exact_mod_cast hd0_pos.ne'),
            Real.log_mul hprod_q_v1_pos.ne' (by exact_mod_cast hd1_pos.ne'),
            Real.log_prod (fun k _ => (zpow_pos (by exact_mod_cast (hq_prime k).pos) _).ne')]
        have hsum_eq : ∑ k : Fin s, Real.log ((q k : ℝ) ^ (σ_eff k * v₁ k)) =
            ∑ k : Fin s, (σ_eff k : ℝ) * (v₁ k : ℝ) * Real.log (q k : ℝ) :=
          Finset.sum_congr rfl fun k _ => by rw [Real.log_zpow]; push_cast; ring
        rw [hsum_eq]
      have hlogβ2 : Real.log ((∏ k : Fin s, (q k : ℝ) ^ (σ_eff k * v₂ k)) * (d₂ : ℝ) / (d₀ : ℝ)) =
          (∑ k : Fin s, (σ_eff k : ℝ) * (v₂ k : ℝ) * Real.log (q k : ℝ)) +
          Real.log (d₂ : ℝ) - Real.log (d₀ : ℝ) := by
        rw [Real.log_div (mul_pos hprod_q_v2_pos (by exact_mod_cast hd2_pos)).ne' (by exact_mod_cast hd0_pos.ne'),
            Real.log_mul hprod_q_v2_pos.ne' (by exact_mod_cast hd2_pos.ne'),
            Real.log_prod (fun k _ => (zpow_pos (by exact_mod_cast (hq_prime k).pos) _).ne')]
        have hsum_eq : ∑ k : Fin s, Real.log ((q k : ℝ) ^ (σ_eff k * v₂ k)) =
            ∑ k : Fin s, (σ_eff k : ℝ) * (v₂ k : ℝ) * Real.log (q k : ℝ) :=
          Finset.sum_congr rfl fun k _ => by rw [Real.log_zpow]; push_cast; ring
        rw [hsum_eq]
      rw [hlogD, hlogα, hlogβ1, hlogβ2]
      have hsum_split :
          (i pt : ℝ) * (∑ k : Fin s, (σ_eff k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ)) +
          (pt.1 : ℝ) * (∑ k : Fin s, (σ_eff k : ℝ) * (v₁ k : ℝ) * Real.log (q k : ℝ)) +
          (pt.2 : ℝ) * (∑ k : Fin s, (σ_eff k : ℝ) * (v₂ k : ℝ) * Real.log (q k : ℝ)) =
          (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) + (i pt : ℝ)) *
            (∑ k : Fin s, (σ_eff k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ)) +
          (∑ k : Fin s, (σ_eff k : ℝ) *
            (((v₁ k : ℝ) - ξ₁ * (e k : ℝ)) * (pt.1 : ℝ) + ((v₂ k : ℝ) - ξ₂ * (e k : ℝ)) * (pt.2 : ℝ)) *
            Real.log (q k : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      linarith only [hsum_split]
    rw [hlog_eq]
    -- Bound each of the 5 groups!
    have hlog_a0e_nn : 0 ≤ Real.log (a₀_eff : ℝ) := Real.log_nonneg (by exact_mod_cast ha0e)
    have hlog_b0e_nn : 0 ≤ Real.log (b₀_eff : ℝ) := Real.log_nonneg (by exact_mod_cast hb0e)
    have hlog_q_nn : ∀ k : Fin s, 0 ≤ Real.log (q k : ℝ) := fun k =>
      Real.log_nonneg (by exact_mod_cast (hq_prime k).one_lt.le)
    have hfl_nn : (0 : ℝ) ≤ (⌊ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)⌋ : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (by positivity)
    have hfl_le_Ea0 : (⌊ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)⌋ : ℝ) ≤ (E_a0 : ℝ) := by
      have hsum_r : (pt.1 : ℝ) + (pt.2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hsum_le_L
      have h1 : (⌊ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)⌋ : ℝ) ≤ ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) := Int.floor_le _
      have h2 : ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) ≤ ξ_max * (L : ℝ) := by
        have hp1 : (0 : ℝ) ≤ (pt.1 : ℝ) := Nat.cast_nonneg pt.1
        have hp2 : (0 : ℝ) ≤ (pt.2 : ℝ) := Nat.cast_nonneg pt.2
        nlinarith only [hξ1_le_ξ2, hξ2_le_max, hsum_r, hp1, hp2, hξ2_pos]
      exact le_trans (le_trans h1 h2) (Nat.le_ceil _)
    have hEa0_le : (E_a0 : ℝ) ≤ ξ_max * (L : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hlog_a0b0 : Real.log (a₀_eff : ℝ) + Real.log (b₀_eff : ℝ) = Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
      rw [← Real.log_mul (by exact_mod_cast (by omega : a₀_eff ≠ 0)) (by exact_mod_cast (by omega : b₀_eff ≠ 0)),
          ha0b0_eq]
    have hgrp1 : ((E_a0 : ℝ) + (i pt : ℝ)) * Real.log (a₀_eff : ℝ) + (-(i pt : ℝ)) * Real.log (b₀_eff : ℝ) ≤
        (ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
      have hi_neg : -(i pt : ℝ) = (⌊ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)⌋ : ℝ) := by dsimp only [i]; push_cast; ring
      rw [hi_neg]
      have h1 : ((E_a0 : ℝ) + (i pt : ℝ)) * Real.log (a₀_eff : ℝ) ≤ (E_a0 : ℝ) * Real.log (a₀_eff : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hi_neg, hfl_nn]) hlog_a0e_nn
      have h2 : (⌊ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)⌋ : ℝ) * Real.log (b₀_eff : ℝ) ≤
          (E_a0 : ℝ) * Real.log (b₀_eff : ℝ) :=
        mul_le_mul_of_nonneg_right hfl_le_Ea0 hlog_b0e_nn
      have h3 : (E_a0 : ℝ) * (Real.log (a₀_eff : ℝ) + Real.log (b₀_eff : ℝ)) ≤
          (ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
        rw [hlog_a0b0]; exact mul_le_mul_of_nonneg_right hEa0_le (by linarith only [hlog_a0e_nn, hlog_b0e_nn, hlog_a0b0])
      linarith only [h1, h2, h3]
    have hgrp2 : (∑ k ∈ posS, (E_pos : ℝ) * Real.log (q k : ℝ)) +
        (∑ k ∈ negS, (E_neg k : ℝ) * Real.log (q k : ℝ)) ≤
        δ * max W_pos_orig W_neg_orig + ((L : ℝ) / (B : ℝ) + 1) * W_all := by
      have hEpos_le : (E_pos : ℝ) ≤ (L : ℝ) / (B : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hEneg_le : ∀ k : Fin s, (E_neg k : ℝ) ≤ δ * (e k : ℝ) + (L : ℝ) / (B : ℝ) + 1 := fun k => by
        have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ δ * (e k : ℝ) + (L : ℝ) / (B : ℝ) by positivity)).le
        linarith only [this]
      have hpos_bd : ∑ k ∈ posS, (E_pos : ℝ) * Real.log (q k : ℝ) ≤
          ((L : ℝ) / (B : ℝ) + 1) * ∑ k ∈ posS, Real.log (q k : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right hEpos_le (hlog_q_nn k)
      have hneg_bd : ∑ k ∈ negS, (E_neg k : ℝ) * Real.log (q k : ℝ) ≤
          δ * W_B_eff + ((L : ℝ) / (B : ℝ) + 1) * ∑ k ∈ negS, Real.log (q k : ℝ) := by
        calc ∑ k ∈ negS, (E_neg k : ℝ) * Real.log (q k : ℝ)
            ≤ ∑ k ∈ negS, (δ * (e k : ℝ) + ((L : ℝ) / (B : ℝ) + 1)) * Real.log (q k : ℝ) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (by linarith only [hEneg_le k]) (hlog_q_nn k)
          _ = (∑ k ∈ negS, δ * ((e k : ℝ) * Real.log (q k : ℝ))) +
              (∑ k ∈ negS, ((L : ℝ) / (B : ℝ) + 1) * Real.log (q k : ℝ)) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = δ * W_B_eff + ((L : ℝ) / (B : ℝ) + 1) * ∑ k ∈ negS, Real.log (q k : ℝ) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hWall_split : (∑ k ∈ posS, Real.log (q k : ℝ)) + (∑ k ∈ negS, Real.log (q k : ℝ)) = W_all := by
        rw [← Finset.sum_union hdisj_pn, hunion_pn]
      have hdist_W : ((L : ℝ) / (B : ℝ) + 1) * (∑ k ∈ posS, Real.log (q k : ℝ)) +
          ((L : ℝ) / (B : ℝ) + 1) * (∑ k ∈ negS, Real.log (q k : ℝ)) = ((L : ℝ) / (B : ℝ) + 1) * W_all := by
        rw [← mul_add, hWall_split]
      have hδW : δ * W_B_eff ≤ δ * max W_pos_orig W_neg_orig :=
        mul_le_mul_of_nonneg_left hWB_eff_le hδ_pos.le
      linarith only [hpos_bd, hneg_bd, hdist_W, hδW]
    have hgrp3 : (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) + (i pt : ℝ)) *
        (∑ k : Fin s, (σ_eff k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ)) ≤
        δ * |Real.log α_r_orig| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
      have hx_nn : 0 ≤ ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) + (i pt : ℝ) := by
        dsimp only [i]; push_cast; linarith only [Int.floor_le (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ))]
      have hx_le : ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) + (i pt : ℝ) ≤ δ := by
        dsimp only [i]; push_cast
        have hfr_eq : Int.fract (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) =
            (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) - (⌊ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)⌋ : ℝ) := rfl
        linarith only [hfrac, hfr_eq]
      have hsum_eq : ∑ k : Fin s, (σ_eff k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ) =
          Real.log α_r - (Real.log (a₀_eff : ℝ) - Real.log (b₀_eff : ℝ)) := by
        have hlogα : Real.log α_r =
            Real.log (a₀_eff : ℝ) - Real.log (b₀_eff : ℝ) +
            ∑ k : Fin s, (σ_eff k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ) := by
          dsimp only [α_r]
          rw [Real.log_mul (div_pos (by exact_mod_cast ha0e) (by exact_mod_cast hb0e)).ne' hprod_q_e_pos.ne',
              Real.log_div (by exact_mod_cast (by omega : a₀_eff ≠ 0)) (by exact_mod_cast (by omega : b₀_eff ≠ 0)),
              Real.log_prod (fun k _ => (zpow_pos (by exact_mod_cast (hq_prime k).pos) _).ne')]
          congr 1; refine Finset.sum_congr rfl fun k _ => by rw [Real.log_zpow]; push_cast; ring
        linarith only [hlogα]
      have hsum_le : ∑ k : Fin s, (σ_eff k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ) ≤
          |Real.log α_r_orig| + Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
        rw [hsum_eq, ← habs_log_α]
        have h1 : Real.log α_r ≤ |Real.log α_r| := le_abs_self _
        linarith only [h1, hlog_a0e_nn, hlog_b0e_nn, hlog_a0b0]
      have hrhs_nn : 0 ≤ |Real.log α_r_orig| + Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
        linarith only [abs_nonneg (Real.log α_r_orig), hlog_a0e_nn, hlog_b0e_nn, hlog_a0b0]
      calc (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) + (i pt : ℝ)) *
            (∑ k : Fin s, (σ_eff k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ))
          ≤ (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ) + (i pt : ℝ)) *
            (|Real.log α_r_orig| + Real.log ((a₀ : ℝ) * (b₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_le hx_nn
        _ ≤ δ * (|Real.log α_r_orig| + Real.log ((a₀ : ℝ) * (b₀ : ℝ))) :=
            mul_le_mul_of_nonneg_right hx_le hrhs_nn
        _ = δ * |Real.log α_r_orig| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by ring
    have hgrp4 :
        (∑ k : Fin s, (σ_eff k : ℝ) *
          (((v₁ k : ℝ) - ξ₁ * (e k : ℝ)) * (pt.1 : ℝ) + ((v₂ k : ℝ) - ξ₂ * (e k : ℝ)) * (pt.2 : ℝ)) *
          Real.log (q k : ℝ)) ≤
        ((L : ℝ) / (B : ℝ)) * W_all := by
      have hB_rpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
      have hsum_r : (pt.1 : ℝ) + (pt.2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hsum_le_L
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hσ_abs : |(σ_eff k : ℝ)| = 1 := by rcases hσ_eff k with h | h <;> simp [h]
      have herr_k : |((v₁ k : ℝ) - ξ₁ * (e k : ℝ)) * (pt.1 : ℝ) + ((v₂ k : ℝ) - ξ₂ * (e k : ℝ)) * (pt.2 : ℝ)| ≤
          (L : ℝ) / (B : ℝ) := by
        have htri := abs_add_le (((v₁ k : ℝ) - ξ₁ * (e k : ℝ)) * (pt.1 : ℝ))
            (((v₂ k : ℝ) - ξ₂ * (e k : ℝ)) * (pt.2 : ℝ))
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg pt.1 : (0 : ℝ) ≤ _),
            abs_of_nonneg (Nat.cast_nonneg pt.2 : (0 : ℝ) ≤ _)] at htri
        have hm1 := mul_le_mul_of_nonneg_right (hbuck1 k) (Nat.cast_nonneg pt.1)
        have hm2 := mul_le_mul_of_nonneg_right (hbuck2 k) (Nat.cast_nonneg pt.2)
        have hdiv_le : ((pt.1 : ℝ) + (pt.2 : ℝ)) / (B : ℝ) ≤ (L : ℝ) / (B : ℝ) :=
          div_le_div_of_nonneg_right hsum_r hB_rpos.le
        linarith only [htri, hm1, hm2, hdiv_le,
          show (1 / (B : ℝ)) * (pt.1 : ℝ) + (1 / (B : ℝ)) * (pt.2 : ℝ) = ((pt.1 : ℝ) + (pt.2 : ℝ)) / (B : ℝ) by ring]
      have hterm_le : (σ_eff k : ℝ) *
          (((v₁ k : ℝ) - ξ₁ * (e k : ℝ)) * (pt.1 : ℝ) + ((v₂ k : ℝ) - ξ₂ * (e k : ℝ)) * (pt.2 : ℝ)) ≤
          (L : ℝ) / (B : ℝ) := by
        calc _ ≤ |(σ_eff k : ℝ) *
              (((v₁ k : ℝ) - ξ₁ * (e k : ℝ)) * (pt.1 : ℝ) + ((v₂ k : ℝ) - ξ₂ * (e k : ℝ)) * (pt.2 : ℝ))| := le_abs_self _
          _ = |(σ_eff k : ℝ)| * |((v₁ k : ℝ) - ξ₁ * (e k : ℝ)) * (pt.1 : ℝ) +
              ((v₂ k : ℝ) - ξ₂ * (e k : ℝ)) * (pt.2 : ℝ)| := abs_mul _ _
          _ ≤ (L : ℝ) / (B : ℝ) := by rw [hσ_abs, one_mul]; exact herr_k
      exact mul_le_mul_of_nonneg_right hterm_le (hlog_q_nn k)
    have hgrp5 : (pt.1 : ℝ) * Real.log (d₁ : ℝ) + (pt.2 : ℝ) * Real.log (d₂ : ℝ) +
        ((L : ℝ) - (pt.1 : ℝ) - (pt.2 : ℝ)) * Real.log (d₀ : ℝ) ≤ (L : ℝ) * Real.log (Q : ℝ) := by
      have hd1_le : Real.log (d₁ : ℝ) ≤ Real.log (Q : ℝ) :=
        Real.log_le_log (by exact_mod_cast hd1_pos) (by exact_mod_cast hd1_hi)
      have hd2_le : Real.log (d₂ : ℝ) ≤ Real.log (Q : ℝ) :=
        Real.log_le_log (by exact_mod_cast hd2_pos) (by exact_mod_cast hd2_hi)
      have hd0_le : Real.log (d₀ : ℝ) ≤ Real.log (Q : ℝ) :=
        Real.log_le_log (by exact_mod_cast hd0_pos) (by exact_mod_cast hd0_hi)
      have hrem_nn : 0 ≤ (L : ℝ) - (pt.1 : ℝ) - (pt.2 : ℝ) := by
        have : (pt.1 : ℝ) + (pt.2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hsum_le_L
        linarith only [this]
      have h1 := mul_le_mul_of_nonneg_left hd1_le (Nat.cast_nonneg pt.1)
      have h2 := mul_le_mul_of_nonneg_left hd2_le (Nat.cast_nonneg pt.2)
      have h3 := mul_le_mul_of_nonneg_left hd0_le hrem_nn
      linarith only [h1, h2, h3]
    dsimp only [B_bot]
    have hW_comb : ((L : ℝ) / (B : ℝ) + 1) * W_all + ((L : ℝ) / (B : ℝ)) * W_all =
        (2 * (L : ℝ) / (B : ℝ) + 1) * W_all := by ring
    linarith only [hgrp1, hgrp2, hgrp3, hgrp4, hgrp5, hW_comb]
  -- Leibniz expansion bound on `|(M_int.det : ℝ)|`:
  let rowBd : Row2D D₀ D₁ → ℝ := fun r =>
    match r with
    | Sum.inl _ => (2 : ℝ) ^ L
    | Sum.inr _ => (2 : ℝ) ^ L * Real.exp B_bot
  have hrow_le : ∀ r c : Row2D D₀ D₁, |(M_int r c : ℝ)| ≤ rowBd r := fun r c => by
    have hpt_mem : T c ∈ S := hT_mem c
    have hsum_le_L : (T c).1 + (T c).2 ≤ L := by
      have := mem_simplex2D.mp (Finset.mem_filter.mp hpt_mem).1; omega
    have hch_prod : ((T c).1.choose (match r with | Sum.inl k => k.1.1 | Sum.inr k => k.1.1) : ℝ) *
        ((T c).2.choose (match r with | Sum.inl k => k.1.2 | Sum.inr k => k.1.2) : ℝ) ≤ (2 : ℝ) ^ L := by
      calc _ ≤ (2 : ℝ) ^ (T c).1 * (2 : ℝ) ^ (T c).2 :=
            mul_le_mul (choose_le_two_pow_2d _ _) (choose_le_two_pow_2d _ _) (Nat.cast_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ ((T c).1 + (T c).2) := (pow_add (2 : ℝ) _ _).symm
        _ ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hsum_le_L
    cases r with
    | inl k =>
      dsimp only [M_int, rowBd]; push_cast
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      exact hch_prod
    | inr k =>
      dsimp only [M_int, rowBd]; push_cast
      rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      exact mul_le_mul hch_prod (hentry_bd c) (abs_nonneg _) (by positivity)
  have hdet_upper : |(M_int.det : ℝ)| ≤ (N.factorial : ℝ) * ((2 : ℝ) ^ L) ^ N * Real.exp ((K₁ : ℝ) * B_bot) := by
    have hcard_row : Fintype.card (Row2D D₀ D₁) = N := card_row2d_eq D₀ D₁
    have hdet_r : (M_int.det : ℝ) = ((Int.castRingHom ℝ).mapMatrix M_int).det :=
      RingHom.map_det (Int.castRingHom ℝ) M_int
    rw [hdet_r, Matrix.det_apply]
    calc |∑ σp : Equiv.Perm (Row2D D₀ D₁),
            Equiv.Perm.sign σp • ∏ r : Row2D D₀ D₁, ((Int.castRingHom ℝ).mapMatrix M_int) (σp r) r|
        ≤ ∑ σp : Equiv.Perm (Row2D D₀ D₁),
            |Equiv.Perm.sign σp • ∏ r : Row2D D₀ D₁, ((Int.castRingHom ℝ).mapMatrix M_int) (σp r) r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σp : Equiv.Perm (Row2D D₀ D₁), ∏ r : Row2D D₀ D₁, rowBd r := by
          refine Finset.sum_le_sum fun σp _ => ?_
          rw [Units.smul_def, zsmul_eq_mul, abs_mul]
          have hsign : |(↑(Equiv.Perm.sign σp) : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σp) with h | h <;> simp [h]
          rw [hsign, one_mul, Finset.abs_prod]
          have hbij : ∏ r : Row2D D₀ D₁, |(((Int.castRingHom ℝ).mapMatrix M_int) (σp r) r)| =
              ∏ r : Row2D D₀ D₁, |(((Int.castRingHom ℝ).mapMatrix M_int) r (σp.symm r))| :=
            Fintype.prod_equiv σp _ _ (fun r => by simp)
          rw [hbij]
          exact Finset.prod_le_prod₀ (fun r _ => abs_nonneg _) (fun r _ => hrow_le r (σp.symm r))
      _ = (N.factorial : ℝ) * ∏ r : Row2D D₀ D₁, rowBd r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, hcard_row, nsmul_eq_mul]
      _ = (N.factorial : ℝ) * ((2 : ℝ) ^ L) ^ N * Real.exp ((K₁ : ℝ) * B_bot) := by
          have hprod_row : ∏ r : Row2D D₀ D₁, rowBd r = ((2 : ℝ) ^ L) ^ N * Real.exp ((K₁ : ℝ) * B_bot) := by
            rw [Fintype.prod_sum_type]
            have h1 : ∏ _r : {k // k ∈ simplex2D D₀}, (2 : ℝ) ^ L = ((2 : ℝ) ^ L) ^ K₀ := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, card_simplex2D, Nat.mul_comm D₀]
            have h2 : ∏ _r : {k // k ∈ simplex2D D₁}, ((2 : ℝ) ^ L * Real.exp B_bot) =
                ((2 : ℝ) ^ L) ^ K₁ * (Real.exp B_bot) ^ K₁ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
                  Finset.card_univ, Fintype.card_coe, card_simplex2D, Nat.mul_comm D₁]
            rw [h1, h2, ← Real.exp_natCast_mul]
            dsimp only [N]
            rw [pow_add]; ring
          rw [hprod_row]; ring
  have hhigh_log : Real.log |(M_int.det : ℝ)| ≤
      (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * (L : ℝ) * Real.log 2 + (K₁ : ℝ) * B_bot := by
    have hdet_pos : 0 < |(M_int.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hMint_ne0)
    have h1 := Real.log_le_log hdet_pos hdet_upper
    rw [Real.log_mul (mul_pos (by exact_mod_cast Nat.factorial_pos N) (pow_pos (pow_pos (by norm_num) L) N)).ne'
          (Real.exp_pos _).ne',
        Real.log_mul (by exact_mod_cast (Nat.factorial_pos N).ne') (pow_pos (pow_pos (by norm_num) L) N).ne',
        Real.log_exp, Real.log_pow, Real.log_pow] at h1
    have hfac := log_factorial_le_mul_log_2d N
    linarith only [h1, hfac]
  linarith only [hlow_log, hhigh_log, hcontra]

/-! ## Section 2: 좋은 소수 `p ∈ P_dom`에서의 2차원 모순 유도 (`beat_one_fourth_strict_kill_at_prime`) -/

/-- 큰 소수 개수 상계: `∏ q ∈ S, q ≤ R`이고 모든 `q ∈ S`가 `R^α < q`이면 `α * S.card ≤ 1`! -/
private lemma card_large_primes_le_2d {S : Finset ℕ} {R : ℕ} {α : ℝ}
    (hR : (2 : ℝ) ≤ (R : ℝ)) (_hα : 0 < α)
    (hprod : ∏ q ∈ S, q ≤ R) (hbig : ∀ q ∈ S, (R : ℝ) ^ α < (q : ℝ)) :
    α * (S.card : ℝ) ≤ 1 := by
  by_cases hS : S.card = 0
  · rw [hS, Nat.cast_zero, mul_zero]; norm_num
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR])
  have hpow_le : ((R : ℝ) ^ α) ^ S.card ≤ (R : ℝ) := by
    calc ((R : ℝ) ^ α) ^ S.card = ∏ _q ∈ S, (R : ℝ) ^ α := (Finset.prod_const _).symm
      _ ≤ ∏ q ∈ S, (q : ℝ) := Finset.prod_le_prod₀ (fun _ _ => (Real.rpow_pos_of_pos hR_pos α).le)
            (fun q hq => (hbig q hq).le)
      _ = ((∏ q ∈ S, q : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
      _ ≤ (R : ℝ) := by exact_mod_cast hprod
  have h1 := Real.log_le_log (pow_pos (Real.rpow_pos_of_pos hR_pos α) S.card) hpow_le
  rw [Real.log_pow, Real.log_rpow hR_pos] at h1
  have h2 : (α * (S.card : ℝ)) * Real.log (R : ℝ) ≤ 1 * Real.log (R : ℝ) := by linarith only [h1]
  exact le_of_mul_le_mul_right h2 hlogR_pos

/-- 핵심 제곱근 항등식: `√(6 / γ) * c₂ * √γ = 2 / 3` (`γ > 0`)! -/
private lemma sqrt_six_div_mul_c2_sqrt {γ : ℝ} (hγ : 0 < γ) :
    Real.sqrt (6 / γ) * (c2_const * Real.sqrt γ) = 2 / 3 := by
  have h1 : Real.sqrt (6 / γ) * Real.sqrt γ = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hγ.ne']
  have h2 : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    have h12 : (6 : ℝ) * 2 = 2 ^ 2 * 3 := by norm_num
    rw [h12, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  calc Real.sqrt (6 / γ) * (c2_const * Real.sqrt γ)
      = (Real.sqrt (6 / γ) * Real.sqrt γ) * c2_const := by ring
    _ = Real.sqrt 6 * (Real.sqrt 2 / (3 * Real.sqrt 3)) := by rw [h1]; rfl
    _ = (Real.sqrt 6 * Real.sqrt 2) / (3 * Real.sqrt 3) := by ring
    _ = (2 * Real.sqrt 3) / (3 * Real.sqrt 3) := by rw [h2]
    _ = 2 / 3 := by
        have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [h3]

/-- 보조 58.2a: 2차원 Bézout 영점 추정의 면적 조건(`hW_pos` & `harea_big`) 검증. -/
private lemma kill_at_prime_area_cond
    {ε δ ε_w ξ_min ξ_max : ℝ} {m D L W : ℕ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hδ_pos : 0 < δ) (hδ_le_third : δ ≤ 1 / 3) (hδ_ge : ε ^ 2 / 3000 ≤ δ)
    (hεw_eq : ε_w = (ε / 200) * δ)
    (hξmin_pos : 0 < ξ_min) (hξmax_nn : 0 ≤ ξ_max)
    (hξmax_tiny : ξ_max ≤ (ε / 100000) * ε_w)
    (hξmax_lt_half : ξ_max < δ / 2)
    (hm_pos : 1 ≤ m) (hD_ge_m : (m : ℝ) ≤ (D : ℝ)) (hm_huge : (10 ^ 13 : ℝ) / ε ^ 8 ≤ (m : ℝ))
    (hL_ge2 : 2 ≤ L) (hL_ge : (1 + ε / 50) * Real.sqrt (2 / δ) * (D : ℝ) ≤ (L : ℝ))
    (hL_ge_2m : 2 * (m : ℝ) ≤ (L : ℝ))
    (hL_le_D : (L : ℝ) ≤ (1 + ε / 40) * Real.sqrt (2 / δ) * (D : ℝ))
    (hL_le_200m : (L : ℝ) ≤ (200 / ε) * (m : ℝ))
    (hW_le_r : (W : ℝ) ≤ (ε / 400) * (L : ℝ))
    (hW_ge_r : (ε / 800) * (L : ℝ) ≤ (W : ℝ))
    (hW_le_Lm1 : 2 * W ≤ L - 1)
    (hL_ξmin_huge : (5 * 10 ^ 12 : ℝ) / ε ^ 8 ≤ (L : ℝ) * ξ_min) :
    let Wlow : ℝ := (ε_w - ξ_max) * (W : ℝ) ^ 2 - 2 * (W : ℝ) / ξ_min - 1
    let δ' : ℝ := δ - ξ_max
    let ω_max : ℝ := (2 / δ') * ξ_max
    let L' : ℕ := L - 1
    let LineBd : ℝ := δ * ((L' : ℝ) + 1) + ω_max * ((L' : ℝ) + 1) + 2 * δ / ξ_min + 3
    (0 : ℝ) < Wlow ∧
    max ((D : ℝ) * LineBd) ((D : ℝ) ^ 2) + ((D : ℝ) ^ 2 / (2 * Wlow)) * ((L' : ℝ) + 1) <
      (δ' - ε_w - ξ_max) * ((L' - 2 * W + 1 : ℕ) : ℝ) ^ 2 / 2 - 2 * ((L' - 2 * W + 1 : ℕ) : ℝ) / ξ_min := by
  dsimp only
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hD_pos : 0 < D := by
    have : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le hm_rpos hD_ge_m
    exact_mod_cast this
  have hεw_pos : 0 < ε_w := by rw [hεw_eq]; positivity
  set Wlow : ℝ := (ε_w - ξ_max) * (W : ℝ) ^ 2 - 2 * (W : ℝ) / ξ_min - 1
  have hWlow_ge : (1 / 2 : ℝ) * ε_w * (W : ℝ) ^ 2 ≤ Wlow := by
    have hW_ξmin : (6 * 10 ^ 9 : ℝ) / ε ^ 7 ≤ (W : ℝ) * ξ_min := by
      have h1 := mul_le_mul_of_nonneg_right hW_ge_r hξmin_pos.le
      have h2 : (ε / 800) * ((5 * 10 ^ 12 : ℝ) / ε ^ 8) = (625 * 10 ^ 7 : ℝ) / ε ^ 7 := by
        field_simp [hε_pos.ne']; ring
      have h3 : (6 * 10 ^ 9 : ℝ) / ε ^ 7 ≤ (625 * 10 ^ 7 : ℝ) / ε ^ 7 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      calc (6 * 10 ^ 9 : ℝ) / ε ^ 7 ≤ (ε / 800) * ((5 * 10 ^ 12 : ℝ) / ε ^ 8) := by rw [h2]; exact h3
        _ ≤ (ε / 800) * ((L : ℝ) * ξ_min) := mul_le_mul_of_nonneg_left hL_ξmin_huge (by positivity)
        _ = (ε / 800) * (L : ℝ) * ξ_min := by ring
        _ ≤ (W : ℝ) * ξ_min := h1
    have hεw_ge : ε ^ 3 / 600000 ≤ ε_w := by rw [hεw_eq]; nlinarith only [hδ_ge, hε_pos]
    have hterm_2W : 2 * (W : ℝ) / ξ_min ≤ (1 / 4 : ℝ) * ε_w * (W : ℝ) ^ 2 := by
      rw [div_le_iff₀ hξmin_pos]
      have h1 : (2 : ℝ) ≤ (1 / 4 : ℝ) * ε_w * ((W : ℝ) * ξ_min) := by
        have h2 : (1 / 4 : ℝ) * (ε ^ 3 / 600000) * ((6 * 10 ^ 9 : ℝ) / ε ^ 7) = 2500 / ε ^ 4 := by
          field_simp [hε_pos.ne']; ring
        have h3 : (2 : ℝ) ≤ 2500 / ε ^ 4 := by
          rw [le_div_iff₀ (by positivity)]
          have : ε ^ 4 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
        calc (2 : ℝ) ≤ (1 / 4 : ℝ) * (ε ^ 3 / 600000) * ((6 * 10 ^ 9 : ℝ) / ε ^ 7) := by rw [h2]; exact h3
          _ ≤ (1 / 4 : ℝ) * ε_w * ((W : ℝ) * ξ_min) := by gcongr
      have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg W : (0 : ℝ) ≤ _)
      linarith only [hmul]
    have hterm_1 : (1 : ℝ) ≤ (1 / 8 : ℝ) * ε_w * (W : ℝ) ^ 2 := by
      have hW_big : (10 ^ 10 : ℝ) / ε ^ 7 ≤ (W : ℝ) := by
        have hL_huge : (10 ^ 13 : ℝ) / ε ^ 8 ≤ (L : ℝ) := le_trans hm_huge (by linarith only [hL_ge_2m, hm_rpos])
        have h1 : (ε / 800) * ((10 ^ 13 : ℝ) / ε ^ 8) = (125 * 10 ^ 8 : ℝ) / ε ^ 7 := by
          field_simp [hε_pos.ne']; ring
        have h2 : (10 ^ 10 : ℝ) / ε ^ 7 ≤ (125 * 10 ^ 8 : ℝ) / ε ^ 7 :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
        exact le_trans h2 (by rw [← h1]; exact le_trans (mul_le_mul_of_nonneg_left hL_huge (by positivity)) hW_ge_r)
      have hW_ge1 : (1 : ℝ) ≤ (W : ℝ) := le_trans (by
        rw [one_le_div (by positivity)]
        have : ε ^ 7 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]) hW_big
      have h1 : (1 : ℝ) ≤ (1 / 8 : ℝ) * (ε ^ 3 / 600000) * ((10 ^ 10 : ℝ) / ε ^ 7) := by
        have h2 : (1 / 8 : ℝ) * (ε ^ 3 / 600000) * ((10 ^ 10 : ℝ) / ε ^ 7) = 100000 / (48 * ε ^ 4) := by
          field_simp [hε_pos.ne']; ring
        rw [h2, one_le_div (by positivity)]
        have : ε ^ 4 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
      have hsq : (W : ℝ) ≤ (W : ℝ) ^ 2 := by nlinarith only [hW_ge1]
      calc (1 : ℝ) ≤ (1 / 8 : ℝ) * (ε ^ 3 / 600000) * ((10 ^ 10 : ℝ) / ε ^ 7) := h1
        _ ≤ (1 / 8 : ℝ) * ε_w * (W : ℝ) := by gcongr
        _ ≤ (1 / 8 : ℝ) * ε_w * (W : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    have hξ_term : ξ_max * (W : ℝ) ^ 2 ≤ (1 / 8 : ℝ) * ε_w * (W : ℝ) ^ 2 := by
      have h1 : ξ_max ≤ (1 / 8 : ℝ) * ε_w := le_trans hξmax_tiny (by nlinarith only [hε_le, hεw_pos])
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    dsimp only [Wlow]; linarith only [hterm_2W, hterm_1, hξ_term]
  have hW_pos_cond : 0 < Wlow := by
    have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hW_pos : (0 : ℝ) < (W : ℝ) := lt_of_lt_of_le (by positivity) hW_ge_r
    have : 0 < (1 / 2 : ℝ) * ε_w * (W : ℝ) ^ 2 := by positivity
    linarith only [hWlow_ge, this]
  refine ⟨hW_pos_cond, ?_⟩
  set δ' : ℝ := δ - ξ_max
  set ω_max : ℝ := (2 / δ') * ξ_max
  set L' : ℕ := L - 1
  have hL'1_eq : (L' : ℝ) + 1 = (L : ℝ) := by
    dsimp only [L']; rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]; ring
  rw [hL'1_eq]
  have hLine_le : δ * (L : ℝ) + ω_max * (L : ℝ) + 2 * δ / ξ_min + 3 ≤ (101 / 100 : ℝ) * δ * (L : ℝ) := by
    have hω_le : ω_max ≤ (1 / 1000 : ℝ) * δ := by
      have hδ'_ge : δ / 2 ≤ δ' := by dsimp only [δ']; linarith only [hξmax_lt_half]
      have h1 : 2 / δ' ≤ 4 / δ := by rw [div_le_div_iff₀ (by linarith only [hδ'_ge, hδ_pos]) hδ_pos]; linarith only [hδ'_ge]
      have h2 : ξ_max ≤ (1 / 4000 : ℝ) * δ ^ 2 := by
        have h3 : (ε / 100000) * ε_w ≤ (1 / 4000 : ℝ) * δ ^ 2 := by
          have hε2 : ε ^ 2 ≤ 3000 * δ := by linarith only [hδ_ge]
          rw [hεw_eq]; nlinarith only [hε_pos, hε2, hδ_pos]
        exact le_trans hξmax_tiny h3
      calc ω_max = (2 / δ') * ξ_max := rfl
        _ ≤ (4 / δ) * ((1 / 4000 : ℝ) * δ ^ 2) := mul_le_mul h1 h2 hξmax_nn (by positivity)
        _ = (1 / 1000 : ℝ) * δ := by field_simp [hδ_pos.ne']; ring
    have h2δ_le : 2 * δ / ξ_min ≤ (1 / 1000 : ℝ) * δ * (L : ℝ) := by
      rw [div_le_iff₀ hξmin_pos]
      have h1 : (2 : ℝ) ≤ (1 / 1000 : ℝ) * ((L : ℝ) * ξ_min) := by
        have h2 : (1 / 1000 : ℝ) * ((5 * 10 ^ 12 : ℝ) / ε ^ 8) = (5 * 10 ^ 9 : ℝ) / ε ^ 8 := by ring
        have h3 : (2 : ℝ) ≤ (5 * 10 ^ 9 : ℝ) / ε ^ 8 := by
          rw [le_div_iff₀ (by positivity)]
          have : ε ^ 8 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
        exact le_trans h3 (by rw [← h2]; exact mul_le_mul_of_nonneg_left hL_ξmin_huge (by positivity))
      have hmul := mul_le_mul_of_nonneg_left h1 hδ_pos.le
      linarith only [hmul]
    have h3_le : (3 : ℝ) ≤ (1 / 1000 : ℝ) * δ * (L : ℝ) := by
      have hL_huge : (10 ^ 13 : ℝ) / ε ^ 8 ≤ (L : ℝ) := le_trans hm_huge (by linarith only [hL_ge_2m, hm_rpos])
      have h1 : (1 / 1000 : ℝ) * (ε ^ 2 / 3000) * ((10 ^ 13 : ℝ) / ε ^ 8) = (10 ^ 7 : ℝ) / (3 * ε ^ 6) := by
        field_simp [hε_pos.ne']; ring
      have h2 : (3 : ℝ) ≤ (10 ^ 7 : ℝ) / (3 * ε ^ 6) := by
        rw [le_div_iff₀ (by positivity)]
        have : ε ^ 6 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
      calc (3 : ℝ) ≤ (1 / 1000 : ℝ) * (ε ^ 2 / 3000) * ((10 ^ 13 : ℝ) / ε ^ 8) := by rw [h1]; exact h2
        _ ≤ (1 / 1000 : ℝ) * δ * (L : ℝ) := by gcongr
    have hωL : ω_max * (L : ℝ) ≤ (1 / 1000 : ℝ) * δ * (L : ℝ) := by
      have := mul_le_mul_of_nonneg_right hω_le (Nat.cast_nonneg L : (0 : ℝ) ≤ _)
      linarith only [this]
    linarith only [hωL, h2δ_le, h3_le, (show (0 : ℝ) ≤ δ * (L : ℝ) by positivity)]
  have hDLine_le : (D : ℝ) * (δ * (L : ℝ) + ω_max * (L : ℝ) + 2 * δ / ξ_min + 3) ≤ (D : ℝ) ^ 2 := by
    have h1 : δ * Real.sqrt (2 / δ) = Real.sqrt (2 * δ) := by
      have hsq : (δ * Real.sqrt (2 / δ)) ^ 2 = (Real.sqrt (2 * δ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hδ_pos.ne']
      have hl : 0 ≤ δ * Real.sqrt (2 / δ) := by positivity
      have hr : 0 ≤ Real.sqrt (2 * δ) := Real.sqrt_nonneg _
      nlinarith only [hsq, hl, hr]
    have hsqrt_le : Real.sqrt (2 * δ) ≤ 9 / 10 := by
      have hsq : 2 * δ ≤ (9 / 10 : ℝ) ^ 2 := by linarith only [hδ_le_third]
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)] at this
    have hL101 : (L : ℝ) ≤ (101 / 100 : ℝ) * Real.sqrt (2 / δ) * (D : ℝ) := by
      have hcoef : 1 + ε / 40 ≤ 101 / 100 := by linarith only [hε_le]
      exact le_trans hL_le_D (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity))
    calc (D : ℝ) * (δ * (L : ℝ) + ω_max * (L : ℝ) + 2 * δ / ξ_min + 3)
        ≤ (D : ℝ) * ((101 / 100 : ℝ) * δ * (L : ℝ)) := mul_le_mul_of_nonneg_left hLine_le (by positivity)
      _ ≤ (D : ℝ) * ((101 / 100 : ℝ) * δ * ((101 / 100 : ℝ) * Real.sqrt (2 / δ) * (D : ℝ))) := by gcongr
      _ = (101 / 100 : ℝ) * (101 / 100 : ℝ) * (δ * Real.sqrt (2 / δ)) * (D : ℝ) ^ 2 := by ring
      _ = (101 / 100 : ℝ) * (101 / 100 : ℝ) * Real.sqrt (2 * δ) * (D : ℝ) ^ 2 := by rw [h1]
      _ ≤ (101 / 100 : ℝ) * (101 / 100 : ℝ) * (9 / 10 : ℝ) * (D : ℝ) ^ 2 := by gcongr
      _ ≤ (D : ℝ) ^ 2 := by nlinarith only [(show (0 : ℝ) ≤ (D : ℝ) ^ 2 by positivity)]
  rw [max_eq_right hDLine_le]
  have hWterm_le : ((D : ℝ) ^ 2 / (2 * Wlow)) * (L : ℝ) ≤ (ε / 1000) * (D : ℝ) ^ 2 := by
    have h2Wlow_ge : ε_w * (W : ℝ) ^ 2 ≤ 2 * Wlow := by linarith only [hWlow_ge]
    have hεw_W2_ge : (ε ^ 5 / (4 * 10 ^ 11 : ℝ)) * (L : ℝ) ^ 2 ≤ ε_w * (W : ℝ) ^ 2 := by
      have hεw_ge : ε ^ 3 / 600000 ≤ ε_w := by rw [hεw_eq]; nlinarith only [hδ_ge, hε_pos]
      have hW2_ge : (ε ^ 2 / 640000) * (L : ℝ) ^ 2 ≤ (W : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hW_ge_r 2
        linarith only [h1, show ((ε / 800) * (L : ℝ)) ^ 2 = (ε ^ 2 / 640000) * (L : ℝ) ^ 2 by ring]
      have hcoef : ε ^ 5 / (4 * 10 ^ 11 : ℝ) ≤ (ε ^ 3 / 600000) * (ε ^ 2 / 640000) := by
        have : (ε ^ 3 / 600000) * (ε ^ 2 / 640000) = ε ^ 5 / (384 * 10 ^ 9 : ℝ) := by ring
        rw [this]; exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
      calc (ε ^ 5 / (4 * 10 ^ 11 : ℝ)) * (L : ℝ) ^ 2
          ≤ ((ε ^ 3 / 600000) * (ε ^ 2 / 640000)) * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (ε ^ 3 / 600000) * ((ε ^ 2 / 640000) * (L : ℝ) ^ 2) := by ring
        _ ≤ ε_w * (W : ℝ) ^ 2 := mul_le_mul hεw_ge hW2_ge (by positivity) (by positivity)
    have hL_huge : (10 ^ 13 : ℝ) / ε ^ 8 ≤ (L : ℝ) := le_trans hm_huge (by linarith only [hL_ge_2m, hm_rpos])
    have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hden_ge : (1000 / ε) * (L : ℝ) ≤ 2 * Wlow := by
      have h1 : (1000 / ε) ≤ (ε ^ 5 / (4 * 10 ^ 11 : ℝ)) * (L : ℝ) := by
        have h2 : (ε ^ 5 / (4 * 10 ^ 11 : ℝ)) * ((10 ^ 13 : ℝ) / ε ^ 8) = 25 / ε ^ 3 := by
          field_simp [hε_pos.ne']; ring
        have h3 : 1000 / ε ≤ 25 / ε ^ 3 := by
          rw [div_le_div_iff₀ hε_pos (by positivity)]
          have : ε ^ 2 ≤ 1 / 100 := by nlinarith only [hε_pos, hε_le]
          nlinarith only [this, hε_pos]
        exact le_trans h3 (by rw [← h2]; exact mul_le_mul_of_nonneg_left hL_huge (by positivity))
      have h2 := mul_le_mul_of_nonneg_right h1 hL_rpos.le
      have hsq : (ε ^ 5 / (4 * 10 ^ 11 : ℝ)) * (L : ℝ) * (L : ℝ) = (ε ^ 5 / (4 * 10 ^ 11 : ℝ)) * (L : ℝ) ^ 2 := by ring
      linarith only [h2, hsq, hεw_W2_ge, h2Wlow_ge]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hW_pos_cond])]
    have h1 := mul_le_mul_of_nonneg_left hden_ge (show (0 : ℝ) ≤ (ε / 1000) * (D : ℝ) ^ 2 by positivity)
    have hcancel : (ε / 1000) * (D : ℝ) ^ 2 * ((1000 / ε) * (L : ℝ)) = (D : ℝ) ^ 2 * (L : ℝ) := by
      field_simp [hε_pos.ne']
    linarith only [h1, hcancel]
  have hrem_le : 2 * ((L' - 2 * W + 1 : ℕ) : ℝ) / ξ_min ≤ (ε / 1000) * (D : ℝ) ^ 2 := by
    have hsub_le_L : ((L' - 2 * W + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (by dsimp only [L']; omega : L' - 2 * W + 1 ≤ L)
    have h1 : 2 * ((L' - 2 * W + 1 : ℕ) : ℝ) / ξ_min ≤ 2 * (L : ℝ) ^ 2 / ((L : ℝ) * ξ_min) := by
      have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      rw [show 2 * (L : ℝ) ^ 2 / ((L : ℝ) * ξ_min) = 2 * (L : ℝ) / ξ_min by field_simp [hL_rpos.ne', hξmin_pos.ne']]
      exact div_le_div_of_nonneg_right (by linarith only [hsub_le_L]) hξmin_pos.le
    have hL2_le : (L : ℝ) ^ 2 ≤ (40000 / ε ^ 2) * (D : ℝ) ^ 2 := by
      have hL_200D : (L : ℝ) ≤ (200 / ε) * (D : ℝ) :=
        le_trans hL_le_200m (mul_le_mul_of_nonneg_left hD_ge_m (by positivity))
      have hsq := pow_le_pow_left₀ (by positivity) hL_200D 2
      linarith only [hsq, show ((200 / ε) * (D : ℝ)) ^ 2 = (40000 / ε ^ 2) * (D : ℝ) ^ 2 by ring]
    have hcoef : 2 * (40000 / ε ^ 2) / ((5 * 10 ^ 12 : ℝ) / ε ^ 8) ≤ ε / 1000 := by
      have heq : 2 * (40000 / ε ^ 2) / ((5 * 10 ^ 12 : ℝ) / ε ^ 8) = (80000 / (5 * 10 ^ 12 : ℝ)) * ε ^ 6 := by
        field_simp [hε_pos.ne']; ring
      rw [heq]
      have : ε ^ 5 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le])
      nlinarith only [this, hε_pos]
    calc 2 * ((L' - 2 * W + 1 : ℕ) : ℝ) / ξ_min
        ≤ 2 * (L : ℝ) ^ 2 / ((L : ℝ) * ξ_min) := h1
      _ ≤ 2 * ((40000 / ε ^ 2) * (D : ℝ) ^ 2) / ((5 * 10 ^ 12 : ℝ) / ε ^ 8) :=
          div_le_div₀ (by positivity) (by linarith only [hL2_le]) (by positivity) hL_ξmin_huge
      _ = (2 * (40000 / ε ^ 2) / ((5 * 10 ^ 12 : ℝ) / ε ^ 8)) * (D : ℝ) ^ 2 := by ring
      _ ≤ (ε / 1000) * (D : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hcoef (by positivity)
  have hmain_ge : (1 + ε / 100) * (D : ℝ) ^ 2 ≤
      (δ' - ε_w - ξ_max) * ((L' - 2 * W + 1 : ℕ) : ℝ) ^ 2 / 2 := by
    have hδ_eff : (1 - ε / 100) * δ ≤ δ' - ε_w - ξ_max := by
      have hξ_le : ξ_max ≤ (ε / 1000) * δ := by
        have h1 : (ε / 100000) * (ε / 200) ≤ ε / 1000 := by nlinarith only [hε_pos, hε_le]
        have h2 := mul_le_mul_of_nonneg_right h1 hδ_pos.le
        have h3 : (ε / 100000) * ε_w ≤ (ε / 1000) * δ := by rw [hεw_eq]; linarith only [h2]
        exact le_trans hξmax_tiny h3
      dsimp only [δ']; rw [hεw_eq]; nlinarith only [hξ_le, hε_pos, hδ_pos]
    have hM_ge : (1 - ε / 200) * (L : ℝ) ≤ ((L' - 2 * W + 1 : ℕ) : ℝ) := by
      have hnat : L' - 2 * W + 1 = L - 2 * W := by dsimp only [L']; omega
      rw [hnat, Nat.cast_sub (by omega : 2 * W ≤ L)]
      push_cast; linarith only [hW_le_r]
    have hM_ge_D : (1 - ε / 200) * (1 + ε / 50) * Real.sqrt (2 / δ) * (D : ℝ) ≤
        ((L' - 2 * W + 1 : ℕ) : ℝ) := by
      calc (1 - ε / 200) * (1 + ε / 50) * Real.sqrt (2 / δ) * (D : ℝ)
          = (1 - ε / 200) * ((1 + ε / 50) * Real.sqrt (2 / δ) * (D : ℝ)) := by ring
        _ ≤ (1 - ε / 200) * (L : ℝ) := mul_le_mul_of_nonneg_left hL_ge (by linarith only [hε_le])
        _ ≤ ((L' - 2 * W + 1 : ℕ) : ℝ) := hM_ge
    have hM2_ge : ((1 - ε / 200) * (1 + ε / 50)) ^ 2 * (2 / δ) * (D : ℝ) ^ 2 ≤
        ((L' - 2 * W + 1 : ℕ) : ℝ) ^ 2 := by
      have hnn : 0 ≤ (1 - ε / 200) * (1 + ε / 50) * Real.sqrt (2 / δ) * (D : ℝ) := by
        have : 0 ≤ 1 - ε / 200 := by linarith only [hε_le]
        positivity
      have h1 := pow_le_pow_left₀ hnn hM_ge_D 2
      have hsq : ((1 - ε / 200) * (1 + ε / 50) * Real.sqrt (2 / δ) * (D : ℝ)) ^ 2 =
          ((1 - ε / 200) * (1 + ε / 50)) ^ 2 * (2 / δ) * (D : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      linarith only [h1, hsq]
    have hpoly_ge : 1 + ε / 100 ≤ (1 - ε / 100) * ((1 - ε / 200) * (1 + ε / 50)) ^ 2 := by
      have hsq : (1 - ε / 200) * (1 + ε / 50) ≥ 1 + 14 * ε / 1000 := by nlinarith only [hε_pos, hε_le]
      have hsq2 : ((1 - ε / 200) * (1 + ε / 50)) ^ 2 ≥ (1 + 14 * ε / 1000) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hε_pos]) hsq 2
      have h3 : (1 - ε / 100) * (1 + 14 * ε / 1000) ^ 2 ≥ 1 + ε / 100 := by
        have : (1 + 14 * ε / 1000) ^ 2 ≥ 1 + 28 * ε / 1000 := by nlinarith only [hε_pos]
        nlinarith only [this, hε_pos, hε_le]
      have h4 := mul_le_mul_of_nonneg_left hsq2 (by linarith only [hε_le] : 0 ≤ 1 - ε / 100)
      linarith only [h3, h4]
    calc (1 + ε / 100) * (D : ℝ) ^ 2
        ≤ ((1 - ε / 100) * ((1 - ε / 200) * (1 + ε / 50)) ^ 2) * (D : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hpoly_ge (by positivity)
      _ = ((1 - ε / 100) * δ) * (((1 - ε / 200) * (1 + ε / 50)) ^ 2 * (2 / δ) * (D : ℝ) ^ 2) / 2 := by
          field_simp [hδ_pos.ne']
      _ ≤ (δ' - ε_w - ξ_max) * ((L' - 2 * W + 1 : ℕ) : ℝ) ^ 2 / 2 := by
          refine div_le_div_of_nonneg_right (mul_le_mul hδ_eff hM2_ge (by positivity) (by nlinarith only [hδ_eff, hε_le, hδ_pos])) (by norm_num)
  have hD2_pos : (0 : ℝ) < (D : ℝ) ^ 2 := pow_pos (by exact_mod_cast hD_pos) 2
  nlinarith only [hWterm_le, hrem_le, hmain_ge, hε_pos, hD2_pos]

/-- 보조 58.2b: 2차원 행렬식 대수적 모순 부등식(`hcontra`) 검증. -/
private lemma kill_at_prime_contra_ineq
    {m D₁ L B Q p R a₀ b₀ : ℕ} {ε H K_hb K_s γ δ ξ_max W_pos W_neg W_all α_r : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10) (hH_pos : 0 < H) (hK_hb : 1 ≤ K_hb) (hK_s : 1 ≤ K_s)
    (hR_ge2 : (2 : ℝ) ≤ (R : ℝ)) (hR_log_big : (10 ^ 14 : ℝ) / ε ^ 6 ≤ Real.log (R : ℝ))
    (hR_eps_1 : (K_hb + K_s) * ((10 ^ 12 : ℝ) / ε ^ 8) ≤ (R : ℝ) ^ (ε / 24))
    (hH_big : (R : ℝ) ^ (E2_const + ε) < H)
    (ha0_pos : 1 ≤ a₀) (hb0_pos : 1 ≤ b₀)
    (hm_pos : 1 ≤ m) (hm_huge : (10 ^ 13 : ℝ) / ε ^ 8 ≤ (m : ℝ))
    (hD1_le : (D₁ : ℝ) ≤ (ε / 200) * (m : ℝ)) (hD1_ge : (ε / 400) * (m : ℝ) ≤ (D₁ : ℝ))
    (hL_ge2 : 2 ≤ L) (hL_ge_2m : 2 * (m : ℝ) ≤ (L : ℝ))
    (hL_le_m : (L : ℝ) ≤ (1 + ε / 25) * Real.sqrt (2 / δ) * (m : ℝ))
    (hL_le_200m : (L : ℝ) ≤ (200 / ε) * (m : ℝ))
    (hB_ge : (10000000 : ℝ) / ε ^ 3 ≤ (B : ℝ))
    (hlogp_ge : (ε / 8) * Real.log (R : ℝ) ≤ Real.log (p : ℝ))
    (hγ_eq : γ = ((m : ℝ) * Real.log (p : ℝ)) / H)
    (hγ_ge : ε ^ 2 / 1000 ≤ γ) (hδ_eq : δ = γ / 3)
    (hξmax_nn : 0 ≤ ξ_max) (hξmax_le : ξ_max ≤ (8 / ε) * (R : ℝ) ^ (-(7 * ε / 24)))
    (hlog_a0b0_le : Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ K_s * (R : ℝ) ^ (ε / 4))
    (hWpos_le : W_pos ≤ H) (hWneg_le : W_neg ≤ H)
    (hWall_nn : 0 ≤ W_all) (hWall_le : W_all ≤ Real.log (R : ℝ))
    (habs_logα : |Real.log α_r| ≤ K_hb * (R : ℝ) ^ (ε / 16))
    (hlogQ_lt : Real.log (Q : ℝ) < (c2_const * Real.sqrt γ / (1 + ε / 10)) * Real.log (p : ℝ)) :
    let D₀ : ℕ := m + D₁
    let K₀ : ℕ := (D₀ + 1) * D₀ / 2
    let K₁ : ℕ := (D₁ + 1) * D₁ / 2
    let N : ℕ := K₀ + K₁
    (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * (L : ℝ) * Real.log 2 +
    (K₁ : ℝ) * ((ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      δ * max W_pos W_neg + δ * |Real.log α_r| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      (2 * (L : ℝ) / (B : ℝ) + 1) * W_all + (L : ℝ) * Real.log (Q : ℝ)) <
    (K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ) := by
  dsimp only
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_ge2]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR_ge2])
  have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by positivity) hlogp_ge
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_ge
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  set D₀ : ℕ := m + D₁
  set K₀ : ℕ := (D₀ + 1) * D₀ / 2
  set K₁ : ℕ := (D₁ + 1) * D₁ / 2
  set N : ℕ := K₀ + K₁
  have hK1_ge : (ε ^ 2 / 320000) * (m : ℝ) ^ 2 ≤ (K₁ : ℝ) := by
    have hnat : D₁ * D₁ ≤ 2 * K₁ := by
      dsimp only [K₁]
      have heven : 2 ∣ (D₁ + 1) * D₁ := Even.two_dvd (by simpa using Nat.even_mul_pred_self (D₁ + 1))
      have h2 := Nat.mul_div_cancel' heven
      nlinarith only [h2]
    have h1 : (D₁ : ℝ) ^ 2 / 2 ≤ (K₁ : ℝ) := by
      have hr : ((D₁ * D₁ : ℕ) : ℝ) ≤ ((2 * K₁ : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hr; nlinarith only [hr]
    have h2 : (ε ^ 2 / 160000) * (m : ℝ) ^ 2 ≤ (D₁ : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hD1_ge 2
      linarith only [hsq, show ((ε / 400) * (m : ℝ)) ^ 2 = (ε ^ 2 / 160000) * (m : ℝ) ^ 2 by ring]
    linarith only [h1, h2]
  have hK1_rpos : (0 : ℝ) < (K₁ : ℝ) := lt_of_lt_of_le (by positivity) hK1_ge
  have hN_le : (N : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by
    have hD0_le : (D₀ : ℝ) ≤ 2 * (m : ℝ) := by
      have : (D₀ : ℝ) = (m : ℝ) + (D₁ : ℝ) := by dsimp only [D₀]; push_cast; ring
      nlinarith only [this, hD1_le, hε_le, hm_rpos]
    have hK0_le : (K₀ : ℝ) ≤ 3 * (m : ℝ) ^ 2 := by
      have hnat : 2 * K₀ ≤ (D₀ + 1) * D₀ := Nat.mul_div_le _ 2
      have hr : (2 : ℝ) * (K₀ : ℝ) ≤ ((D₀ : ℝ) + 1) * (D₀ : ℝ) := by exact_mod_cast hnat
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      nlinarith only [hr, hD0_le, hm1]
    have hK1_le : (K₁ : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hnat : 2 * K₁ ≤ (D₁ + 1) * D₁ := Nat.mul_div_le _ 2
      have hr : (2 : ℝ) * (K₁ : ℝ) ≤ ((D₁ : ℝ) + 1) * (D₁ : ℝ) := by exact_mod_cast hnat
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hD1m : (D₁ : ℝ) ≤ (m : ℝ) := by nlinarith only [hD1_le, hε_le, hm_rpos]
      nlinarith only [hr, hD1m, hm1]
    have hN_cast : (N : ℝ) = (K₀ : ℝ) + (K₁ : ℝ) := by dsimp only [N]; push_cast; ring
    linarith only [hN_cast, hK0_le, hK1_le]
  have hTermB : (N : ℝ) * (L : ℝ) * Real.log 2 ≤ (ε / 1000) * ((K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ)) := by
    have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith only [this]
      have h2 := Real.log_le_log (by norm_num) h1; rwa [Real.log_exp] at h2
    have h1 : (N : ℝ) * (L : ℝ) * Real.log 2 ≤ (800 / ε) * (m : ℝ) ^ 3 := by
      calc (N : ℝ) * (L : ℝ) * Real.log 2
          ≤ (4 * (m : ℝ) ^ 2) * ((200 / ε) * (m : ℝ)) * 1 := by gcongr
        _ = (800 / ε) * (m : ℝ) ^ 3 := by ring
    have hlogp_huge : (10 ^ 14 : ℝ) / (8 * ε ^ 5) ≤ Real.log (p : ℝ) := by
      have h3 := le_trans (mul_le_mul_of_nonneg_left hR_log_big (by positivity)) hlogp_ge
      have h4 : (ε / 8) * ((10 ^ 14 : ℝ) / ε ^ 6) = (10 ^ 14 : ℝ) / (8 * ε ^ 5) := by
        field_simp [hε_pos.ne']
      linarith only [h3, h4]
    have hcoef : 800 / ε ≤ (ε / 1000) * (ε ^ 2 / 320000) * ((10 ^ 14 : ℝ) / (8 * ε ^ 5)) := by
      have h3 : (ε / 1000) * (ε ^ 2 / 320000) * ((10 ^ 14 : ℝ) / (8 * ε ^ 5)) = (10 ^ 8 : ℝ) / (2560 * ε ^ 2) := by
        field_simp [hε_pos.ne']; ring
      rw [h3, div_le_div_iff₀ hε_pos (by positivity)]
      nlinarith only [hε_pos, hε_le]
    calc (N : ℝ) * (L : ℝ) * Real.log 2 ≤ (800 / ε) * (m : ℝ) ^ 3 := h1
      _ ≤ ((ε / 1000) * (ε ^ 2 / 320000) * ((10 ^ 14 : ℝ) / (8 * ε ^ 5))) * (m : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (ε / 1000) * (((ε ^ 2 / 320000) * (m : ℝ) ^ 2) * (m : ℝ) * ((10 ^ 14 : ℝ) / (8 * ε ^ 5))) := by ring
      _ ≤ (ε / 1000) * ((K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ)) := by gcongr
  have hTermA : (N : ℝ) * Real.log (N : ℝ) ≤ (ε / 1000) * ((K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ)) := by
    have hlogN_le : Real.log (N : ℝ) ≤ (L : ℝ) * Real.log 2 := by
      have hlogN_le_m : Real.log (N : ℝ) ≤ (m : ℝ) := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := by
          have hN_c : (N : ℝ) = (K₀ : ℝ) + (K₁ : ℝ) := by dsimp only [N]; push_cast; ring
          have hK0_nn : (0 : ℝ) ≤ (K₀ : ℝ) := Nat.cast_nonneg K₀
          linarith only [hN_c, hK0_nn, hK1_rpos]
        have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
          have h1 : (4 : ℝ) ≤ Real.exp 2 := by
            have he2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith only [this]
            calc (4 : ℝ) = 2 ^ 2 := by norm_num
              _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he2 2
              _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
          have h2 := Real.log_le_log (by norm_num) h1; rwa [Real.log_exp] at h2
        have hlogm : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hm_rpos)
          have h2 : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
            rw [Real.log_sqrt hm_rpos.le]; ring
          linarith only [h1, h2]
        have hlogN_4m2 : Real.log (N : ℝ) ≤ 2 + 4 * Real.sqrt (m : ℝ) := by
          have h1 := Real.log_le_log hN_pos hN_le
          rw [Real.log_mul (by norm_num) (pow_pos hm_rpos 2).ne', Real.log_pow] at h1
          push_cast at h1; linarith only [h1, hlog4, hlogm]
        have hm100 : (100 : ℝ) ≤ (m : ℝ) := le_trans (by
          rw [le_div_iff₀ (by positivity)]
          have : ε ^ 8 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]) hm_huge
        have hsqrt10 : 10 ≤ Real.sqrt (m : ℝ) := by
          have := Real.sqrt_le_sqrt hm100; rwa [show Real.sqrt 100 = 10 by norm_num] at this
        have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_rpos.le
        nlinarith only [hlogN_4m2, hsqrt10, hsq]
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log (2 : ℝ) := by
        have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
          have he1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
          nlinarith only [Real.exp_pos (1 / 2 : ℝ), hsq, he1]
        have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
      nlinarith only [hlogN_le_m, hL_ge_2m, hlog2_ge, hm_rpos]
    exact le_trans (mul_le_mul_of_nonneg_left hlogN_le (Nat.cast_nonneg N)) (by linarith only [hTermB])
  have hTermC1 : (ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤
      (ε / 1000) * ((m : ℝ) * Real.log (p : ℝ)) := by
    have h1 : ξ_max * (L : ℝ) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤
        (ε / 2000) * ((m : ℝ) * Real.log (p : ℝ)) := by
      have hpow_sub : (R : ℝ) ^ (-(7 * ε / 24)) * (R : ℝ) ^ (ε / 4) = (R : ℝ) ^ (-(ε / 24)) := by
        rw [← Real.rpow_add hR_pos]; congr 1; ring
      have hKs_le : K_s * (R : ℝ) ^ (-(ε / 24)) ≤ ε ^ 8 / (10 ^ 12 : ℝ) := by
        rw [Real.rpow_neg hR_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hR_pos _)]
        have hKs1 : K_s ≤ (K_hb + K_s) := by linarith only [hK_hb]
        have hmul := mul_le_mul_of_nonneg_left hR_eps_1 (show (0 : ℝ) ≤ ε ^ 8 / (10 ^ 12 : ℝ) by positivity)
        have hcancel : (ε ^ 8 / (10 ^ 12 : ℝ)) * ((K_hb + K_s) * ((10 ^ 12 : ℝ) / ε ^ 8)) = K_hb + K_s := by
          field_simp [hε_pos.ne']
        linarith only [hKs1, hmul, hcancel]
      have hcoef : (8 / ε) * (200 / ε) * (ε ^ 8 / (10 ^ 12 : ℝ)) ≤ (ε / 2000) * Real.log (p : ℝ) := by
        have hlogp1 : (1 : ℝ) ≤ Real.log (p : ℝ) := by
          have h2 : (ε / 8) * ((10 ^ 14 : ℝ) / ε ^ 6) = (10 ^ 14 : ℝ) / (8 * ε ^ 5) := by
            field_simp [hε_pos.ne']
          have h3 : (1 : ℝ) ≤ (10 ^ 14 : ℝ) / (8 * ε ^ 5) := by
            rw [one_le_div (by positivity)]
            have : ε ^ 5 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
          exact le_trans h3 (by rw [← h2]; exact le_trans (mul_le_mul_of_nonneg_left hR_log_big (by positivity)) hlogp_ge)
        have h4 : (8 / ε) * (200 / ε) * (ε ^ 8 / (10 ^ 12 : ℝ)) = (1600 / (10 ^ 12 : ℝ)) * ε ^ 6 := by
          field_simp [hε_pos.ne']; ring
        rw [h4]
        have : ε ^ 5 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le])
        nlinarith only [this, hε_pos, hlogp1]
      have hlog_ab_nn : 0 ≤ Real.log ((a₀ : ℝ) * (b₀ : ℝ)) :=
        Real.log_nonneg (by exact_mod_cast Nat.mul_pos ha0_pos hb0_pos)
      calc ξ_max * (L : ℝ) * Real.log ((a₀ : ℝ) * (b₀ : ℝ))
          ≤ ((8 / ε) * (R : ℝ) ^ (-(7 * ε / 24))) * ((200 / ε) * (m : ℝ)) * (K_s * (R : ℝ) ^ (ε / 4)) := by gcongr
        _ = (8 / ε) * (200 / ε) * (K_s * ((R : ℝ) ^ (-(7 * ε / 24)) * (R : ℝ) ^ (ε / 4))) * (m : ℝ) := by ring
        _ = (8 / ε) * (200 / ε) * (K_s * (R : ℝ) ^ (-(ε / 24))) * (m : ℝ) := by rw [hpow_sub]
        _ ≤ ((8 / ε) * (200 / ε) * (ε ^ 8 / (10 ^ 12 : ℝ))) * (m : ℝ) := by gcongr
        _ ≤ ((ε / 2000) * Real.log (p : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_right hcoef hm_rpos.le
        _ = (ε / 2000) * ((m : ℝ) * Real.log (p : ℝ)) := by ring
    have h2 : Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ (ε / 2000) * ((m : ℝ) * Real.log (p : ℝ)) := by
      have hmp_ge : (ε ^ 2 / 1000) * (R : ℝ) ^ (E2_const + ε) ≤ (m : ℝ) * Real.log (p : ℝ) := by
        have h3 := mul_le_mul_of_nonneg_right hγ_ge hH_pos.le
        rw [hγ_eq, div_mul_cancel₀ _ hH_pos.ne'] at h3
        exact le_trans (mul_le_mul_of_nonneg_left hH_big.le (by positivity)) h3
      have hKs_bound : K_s ≤ (ε / 2000) * (ε ^ 2 / 1000) * (R : ℝ) ^ (ε / 24) := by
        have h3 : K_s ≤ (ε ^ 3 / 2000000) * ((K_hb + K_s) * ((10 ^ 12 : ℝ) / ε ^ 8)) := by
          have h4 : (ε ^ 3 / 2000000) * ((10 ^ 12 : ℝ) / ε ^ 8) = 500000 / ε ^ 5 := by
            field_simp [hε_pos.ne']; ring
          have h5 : (1 : ℝ) ≤ 500000 / ε ^ 5 := by
            rw [one_le_div (by positivity)]
            have : ε ^ 5 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
          have h6 : K_s ≤ K_hb + K_s := by linarith only [hK_hb]
          calc K_s ≤ 1 * (K_hb + K_s) := by linarith only [h6]
            _ ≤ (500000 / ε ^ 5) * (K_hb + K_s) := mul_le_mul_of_nonneg_right h5 (by positivity)
            _ = (ε ^ 3 / 2000000) * ((K_hb + K_s) * ((10 ^ 12 : ℝ) / ε ^ 8)) := by rw [← h4]; ring
        have h4 := mul_le_mul_of_nonneg_left hR_eps_1 (show (0 : ℝ) ≤ ε ^ 3 / 2000000 by positivity)
        linarith only [h3, h4, show (ε / 2000) * (ε ^ 2 / 1000) = ε ^ 3 / 2000000 by ring]
      have hadd : (R : ℝ) ^ (ε / 24) * (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ (E2_const + ε) := by
        rw [← Real.rpow_add hR_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [E2_const_pos, hε_pos])
      calc Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ K_s * (R : ℝ) ^ (ε / 4) := hlog_a0b0_le
        _ ≤ ((ε / 2000) * (ε ^ 2 / 1000) * (R : ℝ) ^ (ε / 24)) * (R : ℝ) ^ (ε / 4) :=
            mul_le_mul_of_nonneg_right hKs_bound (by positivity)
        _ = (ε / 2000) * ((ε ^ 2 / 1000) * ((R : ℝ) ^ (ε / 24) * (R : ℝ) ^ (ε / 4))) := by ring
        _ ≤ (ε / 2000) * ((ε ^ 2 / 1000) * (R : ℝ) ^ (E2_const + ε)) := by gcongr
        _ ≤ (ε / 2000) * ((m : ℝ) * Real.log (p : ℝ)) := mul_le_mul_of_nonneg_left hmp_ge (by positivity)
    linarith only [h1, h2]
  have hδH : δ * H = (1 / 3 : ℝ) * ((m : ℝ) * Real.log (p : ℝ)) := by
    rw [hδ_eq, hγ_eq]; field_simp [hH_pos.ne']
  have hTermC2 : δ * max W_pos W_neg ≤ (1 / 3 : ℝ) * ((m : ℝ) * Real.log (p : ℝ)) := by
    have hmax_le : max W_pos W_neg ≤ H := max_le hWpos_le hWneg_le
    linarith only [mul_le_mul_of_nonneg_left hmax_le hδ_pos.le, hδH]
  have hTermC3 : δ * |Real.log α_r| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤
      (ε / 1000) * ((m : ℝ) * Real.log (p : ℝ)) := by
    have hsum_le : |Real.log α_r| + Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ (K_hb + K_s) * (R : ℝ) ^ (ε / 4) := by
      have h1 : (R : ℝ) ^ (ε / 16) ≤ (R : ℝ) ^ (ε / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      nlinarith only [habs_logα, hlog_a0b0_le, h1, hK_hb]
    have h1 : (K_hb + K_s) * (R : ℝ) ^ (ε / 4) ≤ (ε / 1000) * H := by
      have h2 : K_hb + K_s ≤ (ε / 1000) * ((K_hb + K_s) * ((10 ^ 12 : ℝ) / ε ^ 8)) := by
        have h3 : (ε / 1000) * ((10 ^ 12 : ℝ) / ε ^ 8) = (10 ^ 9 : ℝ) / ε ^ 7 := by field_simp [hε_pos.ne']; ring
        have h4 : (1 : ℝ) ≤ (10 ^ 9 : ℝ) / ε ^ 7 := by
          rw [one_le_div (by positivity)]
          have : ε ^ 7 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
        calc K_hb + K_s = 1 * (K_hb + K_s) := by ring
          _ ≤ ((10 ^ 9 : ℝ) / ε ^ 7) * (K_hb + K_s) := mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = (ε / 1000) * ((K_hb + K_s) * ((10 ^ 12 : ℝ) / ε ^ 8)) := by rw [← h3]; ring
      have hadd : (R : ℝ) ^ (ε / 24) * (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ (E2_const + ε) := by
        rw [← Real.rpow_add hR_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [E2_const_pos, hε_pos])
      calc (K_hb + K_s) * (R : ℝ) ^ (ε / 4)
          ≤ ((ε / 1000) * (R : ℝ) ^ (ε / 24)) * (R : ℝ) ^ (ε / 4) :=
            mul_le_mul_of_nonneg_right (le_trans h2 (mul_le_mul_of_nonneg_left hR_eps_1 (by positivity))) (by positivity)
        _ = (ε / 1000) * ((R : ℝ) ^ (ε / 24) * (R : ℝ) ^ (ε / 4)) := by ring
        _ ≤ (ε / 1000) * (R : ℝ) ^ (E2_const + ε) := by gcongr
        _ ≤ (ε / 1000) * H := by gcongr
    have hmul := mul_le_mul_of_nonneg_left (le_trans hsum_le h1) hδ_pos.le
    have hrearr : δ * ((ε / 1000) * H) = (ε / 1000) * (δ * H) := by ring
    rw [mul_add, hrearr, hδH] at hmul
    have hmp_pos : 0 < (m : ℝ) * Real.log (p : ℝ) := mul_pos hm_rpos hlogp_pos
    nlinarith only [hmul, hε_pos, hmp_pos]
  have hTermC4 : (2 * (L : ℝ) / (B : ℝ) + 1) * W_all ≤ (ε / 1000) * ((m : ℝ) * Real.log (p : ℝ)) := by
    have hlogR_le : Real.log (R : ℝ) ≤ (8 / ε) * Real.log (p : ℝ) := by
      have h3 := mul_le_mul_of_nonneg_left hlogp_ge (show (0 : ℝ) ≤ 8 / ε by positivity)
      have h4 : (8 / ε) * ((ε / 8) * Real.log (R : ℝ)) = Real.log (R : ℝ) := by field_simp [hε_pos.ne']
      linarith only [h3, h4]
    have h1 : (2 * (L : ℝ) / (B : ℝ)) * W_all ≤ (ε / 2000) * ((m : ℝ) * Real.log (p : ℝ)) := by
      have hLB : 2 * (L : ℝ) / (B : ℝ) ≤ (400 / 10000000 : ℝ) * ε ^ 2 * (m : ℝ) := by
        calc 2 * (L : ℝ) / (B : ℝ)
            ≤ 2 * ((200 / ε) * (m : ℝ)) / ((10000000 : ℝ) / ε ^ 3) :=
              div_le_div₀ (by positivity) (by linarith only [hL_le_200m]) (by positivity) hB_ge
          _ = (400 / 10000000 : ℝ) * ε ^ 2 * (m : ℝ) := by field_simp [hε_pos.ne']; ring
      calc (2 * (L : ℝ) / (B : ℝ)) * W_all
          ≤ ((400 / 10000000 : ℝ) * ε ^ 2 * (m : ℝ)) * ((8 / ε) * Real.log (p : ℝ)) :=
            mul_le_mul hLB (le_trans hWall_le hlogR_le) hWall_nn (by positivity)
        _ = (3200 / 10000000 : ℝ) * ε * ((m : ℝ) * Real.log (p : ℝ)) := by field_simp [hε_pos.ne']; ring
        _ ≤ (ε / 2000) * ((m : ℝ) * Real.log (p : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity); linarith only [hε_pos]
    have h2 : W_all ≤ (ε / 2000) * ((m : ℝ) * Real.log (p : ℝ)) := by
      have h8_le : 8 / ε ≤ (ε / 2000) * (m : ℝ) := by
        have h3 : (ε / 2000) * ((10 ^ 13 : ℝ) / ε ^ 8) = (5 * 10 ^ 9 : ℝ) / ε ^ 7 := by
          field_simp [hε_pos.ne']; ring
        have h4 : 8 / ε ≤ (5 * 10 ^ 9 : ℝ) / ε ^ 7 := by
          rw [div_le_div_iff₀ hε_pos (by positivity)]
          have : ε ^ 6 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); nlinarith only [this, hε_pos]
        exact le_trans h4 (by rw [← h3]; exact mul_le_mul_of_nonneg_left hm_huge (by positivity))
      calc W_all ≤ Real.log (R : ℝ) := hWall_le
        _ ≤ (8 / ε) * Real.log (p : ℝ) := hlogR_le
        _ ≤ ((ε / 2000) * (m : ℝ)) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right h8_le hlogp_pos.le
        _ = (ε / 2000) * ((m : ℝ) * Real.log (p : ℝ)) := by ring
    linarith only [h1, h2]
  have hTermC5 : (L : ℝ) * Real.log (Q : ℝ) < (2 / 3 - ε / 30) * ((m : ℝ) * Real.log (p : ℝ)) := by
    have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have h1 : (L : ℝ) * Real.log (Q : ℝ) < (L : ℝ) * ((c2_const * Real.sqrt γ / (1 + ε / 10)) * Real.log (p : ℝ)) :=
      mul_lt_mul_of_pos_left hlogQ_lt hL_rpos
    have h2 : (L : ℝ) * ((c2_const * Real.sqrt γ / (1 + ε / 10)) * Real.log (p : ℝ)) ≤
        ((2 / 3 : ℝ) * ((1 + ε / 25) / (1 + ε / 10))) * ((m : ℝ) * Real.log (p : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hL_le_m
        (show (0 : ℝ) ≤ (c2_const * Real.sqrt γ / (1 + ε / 10)) * Real.log (p : ℝ) by
          have := c2_const_pos; positivity)
      have hsqrt_id : Real.sqrt (2 / δ) * (c2_const * Real.sqrt γ) = 2 / 3 := by
        have h2δ : 2 / δ = 6 / γ := by rw [hδ_eq]; field_simp [hγ_pos.ne']; ring
        rw [h2δ]; exact sqrt_six_div_mul_c2_sqrt hγ_pos
      have heq : ((1 + ε / 25) * Real.sqrt (2 / δ) * (m : ℝ)) *
          ((c2_const * Real.sqrt γ / (1 + ε / 10)) * Real.log (p : ℝ)) =
          ((2 / 3 : ℝ) * ((1 + ε / 25) / (1 + ε / 10))) * ((m : ℝ) * Real.log (p : ℝ)) := by
        calc _ = ((1 + ε / 25) / (1 + ε / 10)) * (Real.sqrt (2 / δ) * (c2_const * Real.sqrt γ)) *
                ((m : ℝ) * Real.log (p : ℝ)) := by ring
          _ = ((2 / 3 : ℝ) * ((1 + ε / 25) / (1 + ε / 10))) * ((m : ℝ) * Real.log (p : ℝ)) := by
              rw [hsqrt_id]; ring
      rwa [heq] at hmul
    have h3 : (2 / 3 : ℝ) * ((1 + ε / 25) / (1 + ε / 10)) ≤ 2 / 3 - ε / 30 := by
      rw [_root_.div_mul_div_comm, div_le_iff₀ (by positivity)]
      nlinarith only [hε_pos, hε_le]
    exact lt_of_lt_of_le h1 (le_trans h2 (mul_le_mul_of_nonneg_right h3 (by positivity)))
  have hsum_bot : (ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      δ * max W_pos W_neg + δ * |Real.log α_r| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      (2 * (L : ℝ) / (B : ℝ) + 1) * W_all + (L : ℝ) * Real.log (Q : ℝ) <
      (1 - ε / 50) * ((m : ℝ) * Real.log (p : ℝ)) := by
    have hgap : (ε / 1000 + 1 / 3 + ε / 1000 + ε / 1000 + (2 / 3 - ε / 30)) * ((m : ℝ) * Real.log (p : ℝ)) ≤
        (1 - ε / 50) * ((m : ℝ) * Real.log (p : ℝ)) := by
      have hmp_pos : 0 < (m : ℝ) * Real.log (p : ℝ) := mul_pos hm_rpos hlogp_pos
      nlinarith only [hε_pos, hmp_pos]
    linarith only [hTermC1, hTermC2, hTermC3, hTermC4, hTermC5, hgap]
  have hK1_mul := mul_lt_mul_of_pos_left hsum_bot hK1_rpos
  have hfinal_gap : (ε / 1000 + ε / 1000 + (1 - ε / 50)) * ((K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ)) <
      (K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ) := by
    have hpos : 0 < (K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ) := mul_pos (mul_pos hK1_rpos hm_rpos) hlogp_pos
    nlinarith only [hε_pos, hpos]
  linarith only [hTermA, hTermB, hK1_mul, hfinal_gap]

set_option maxHeartbeats 800000 in
/-- **보조 정리 58.2 (`beat_one_fourth_strict_kill_at_prime`)**:
서로소 양의 정수 `x, y, z`가 `x + y = z` 또는 `y + z = x`를 만족하고,
`p ∣ z`가 `(1 - c₂ √γ / (1 + ε/10)) * (log p / log R) < E₂ + ε/2`를 만족하면,
충분히 큰 `R`에서 `H > R^(E₂ + ε)`는 모순이다! -/
private lemma beat_one_fourth_strict_kill_at_prime
    {x y z R p : ℕ} {ε H K_hb K_s : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hrel : x + y = z ∨ y + z = x)
    (hR_eq : R = rad (x * y * z))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hH_pos : 0 < H) (hK_hb : 1 ≤ K_hb) (hK_s : 1 ≤ K_s)
    (hx_le_H : Real.log (x : ℝ) ≤ H) (hy_le_H : Real.log (y : ℝ) ≤ H) (hz_le_H : Real.log (z : ℝ) ≤ H)
    (hgap_x : H - Real.log (x : ℝ) ≤ K_hb * (R : ℝ) ^ (ε / 16))
    (hgap_y : H - Real.log (y : ℝ) ≤ K_hb * (R : ℝ) ^ (ε / 16))
    (hsmooth : ∑ q ∈ (x * y * z).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)),
        ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) ≤ K_s * (R : ℝ) ^ (ε / 4))
    (hp_mem : p ∈ z.primeFactors)
    (hp_big : (R : ℝ) ^ (ε / 8) < (p : ℝ))
    (hγ_ge : ε ^ 2 / 1000 ≤ ((z.factorization p : ℝ) * Real.log (p : ℝ)) / H)
    (hp_good : (1 - c2_const * Real.sqrt (((z.factorization p : ℝ) * Real.log (p : ℝ)) / H) / (1 + ε / 10)) *
        (Real.log (p : ℝ) / Real.log (R : ℝ)) < E2_const + ε / 2)
    (hH_big : (R : ℝ) ^ (E2_const + ε) < H)
    -- Large-`R` threshold conditions (depending only on `ε, K_hb, K_s`):
    (hR_ge2 : (2 : ℝ) ≤ (R : ℝ))
    (hR_log_big : (10 ^ 14 : ℝ) / ε ^ 6 ≤ Real.log (R : ℝ))
    (hR_eps_1 : (K_hb + K_s) * ((10 ^ 12 : ℝ) / ε ^ 8) ≤ (R : ℝ) ^ (ε / 24))
    (hR_eps_2 : (10 ^ 8 : ℝ) / ε ^ 2 * ((20000000 : ℝ) / ε ^ 3) ^ (8 / ε) ≤ (R : ℝ) ^ (ε / 24))
    (hR_eps_3 : Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 24))
    (hR_eps_4 : ((10 ^ 16 : ℝ) / ε ^ 10) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 100))
    (hR_H_le : H ≤ (R : ℝ)) :
    False := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_ge2]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR_ge2])
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogp_ge : (ε / 8) * Real.log (R : ℝ) ≤ Real.log (p : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos _) hp_big
    rw [Real.log_rpow hR_pos] at h1; exact h1.le
  have hlogp_le : Real.log (p : ℝ) ≤ Real.log (R : ℝ) := by
    have hp_dvd_R : p ∣ R := by
      rw [hR_eq]
      exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr
        ⟨hp, dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp_mem) (x * y), by positivity⟩)
    exact Real.log_le_log hp_rpos (by exact_mod_cast Nat.le_of_dvd (by rw [hR_eq]; exact rad_pos _) hp_dvd_R)
  have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by positivity) hlogp_ge
  set m : ℕ := z.factorization p
  have hm_pos : 1 ≤ m := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)
  set γ : ℝ := ((m : ℝ) * Real.log (p : ℝ)) / H
  have hγ_le1 : γ ≤ 1 := by
    dsimp only [γ]; rw [div_le_one hH_pos]
    have hpm_le_z : p ^ m ≤ z := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd z p)
    have hpm_le_zr : (p : ℝ) ^ m ≤ (z : ℝ) := by exact_mod_cast hpm_le_z
    have h1 := Real.log_le_log (pow_pos hp_rpos m) hpm_le_zr
    rw [Real.log_pow] at h1; exact le_trans h1 hz_le_H
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_ge
  -- Split `x` and `y` into smooth part (`≤ R^(ε/8)`) and big primes (`> R^(ε/8)`):
  set Px : Finset ℕ := x.primeFactors.filter (fun q : ℕ => (R : ℝ) ^ (ε / 8) < (q : ℝ))
  set Py : Finset ℕ := y.primeFactors.filter (fun q : ℕ => (R : ℝ) ^ (ε / 8) < (q : ℝ))
  have hdisj_xy : Disjoint x.primeFactors y.primeFactors := by
    rw [Finset.disjoint_left]; intro q hqx hqy
    exact (Nat.prime_of_mem_primeFactors hqx).not_dvd_one
      (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqx) (Nat.dvd_of_mem_primeFactors hqy))
  have hdisj_Pxy : Disjoint Px Py := hdisj_xy.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  set Pxy : Finset ℕ := Px ∪ Py
  set a₀ : ℕ := ∏ q ∈ x.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)), q ^ x.factorization q
  set b₀ : ℕ := ∏ q ∈ y.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)), q ^ y.factorization q
  have ha0_pos : 1 ≤ a₀ := Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _).ne'
  have hb0_pos : 1 ≤ b₀ := Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _).ne'
  have hx_fact : a₀ * (∏ q ∈ Px, q ^ x.factorization q) = x := by
    dsimp only [a₀, Px]
    have hnot : x.primeFactors.filter (fun q : ℕ => (R : ℝ) ^ (ε / 8) < (q : ℝ)) =
        x.primeFactors.filter (fun q : ℕ => ¬ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)) := by
      ext q; simp only [Finset.mem_filter, not_le]
    rw [hnot, Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt (by omega : 0 < x))
  have hy_fact : b₀ * (∏ q ∈ Py, q ^ y.factorization q) = y := by
    dsimp only [b₀, Py]
    have hnot : y.primeFactors.filter (fun q : ℕ => (R : ℝ) ^ (ε / 8) < (q : ℝ)) =
        y.primeFactors.filter (fun q : ℕ => ¬ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)) := by
      ext q; simp only [Finset.mem_filter, not_le]
    rw [hnot, Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt (by omega : 0 < y))
  have hp_ndvd_x : ¬ p ∣ x := fun hd => hp.not_dvd_one (hcop_xz ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp_mem))
  have hp_ndvd_y : ¬ p ∣ y := fun hd => hp.not_dvd_one (hcop_yz ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp_mem))
  have hp_ndvd_a0 : ¬ p ∣ a₀ := fun hd => hp_ndvd_x (dvd_trans hd ⟨_, hx_fact.symm⟩)
  have hp_ndvd_b0 : ¬ p ∣ b₀ := fun hd => hp_ndvd_y (dvd_trans hd ⟨_, hy_fact.symm⟩)
  have hlog_a0b0_le : Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ K_s * (R : ℝ) ^ (ε / 4) := by
    set Sx := x.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8))
    set Sy := y.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8))
    set Sabc := (x * y * z).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8))
    have hloga0 : Real.log (a₀ : ℝ) = ∑ q ∈ Sx, (x.factorization q : ℝ) * Real.log (q : ℝ) := by
      dsimp only [a₀]; push_cast
      rw [Real.log_prod (fun q hq => (pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne')]
      refine Finset.sum_congr rfl fun q _ => Real.log_pow _ _
    have hlogb0 : Real.log (b₀ : ℝ) = ∑ q ∈ Sy, (y.factorization q : ℝ) * Real.log (q : ℝ) := by
      dsimp only [b₀]; push_cast
      rw [Real.log_prod (fun q hq => (pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne')]
      refine Finset.sum_congr rfl fun q _ => Real.log_pow _ _
    rw [Real.log_mul (by exact_mod_cast (by omega : a₀ ≠ 0)) (by exact_mod_cast (by omega : b₀ ≠ 0)), hloga0, hlogb0]
    have hSx_sub : Sx ⊆ Sabc := fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hqx, hqle⟩
      exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono ⟨y * z, by ring⟩ (by positivity) hqx, hqle⟩
    have hSy_sub : Sy ⊆ Sabc := fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hqy, hqle⟩
      exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono ⟨x * z, by ring⟩ (by positivity) hqy, hqle⟩
    have hdisj_Sxy : Disjoint Sx Sy := hdisj_xy.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_le : (∑ q ∈ Sx, (x.factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ Sy, (y.factorization q : ℝ) * Real.log (q : ℝ)) ≤
        ∑ q ∈ Sabc, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) := by
      have h1 : ∑ q ∈ Sx, (x.factorization q : ℝ) * Real.log (q : ℝ) ≤
          ∑ q ∈ Sx, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) :=
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr ⟨y * z, by ring⟩ q)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt.le))
      have h2 : ∑ q ∈ Sy, (y.factorization q : ℝ) * Real.log (q : ℝ) ≤
          ∑ q ∈ Sy, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) :=
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr ⟨x * z, by ring⟩ q)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt.le))
      calc _ ≤ (∑ q ∈ Sx, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ)) +
              (∑ q ∈ Sy, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ)) := by linarith only [h1, h2]
        _ = ∑ q ∈ Sx ∪ Sy, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) := (Finset.sum_union hdisj_Sxy).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hSx_sub hSy_sub) fun q hq _ =>
            mul_nonneg (Nat.cast_nonneg _)
              (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt.le))
    exact le_trans hsum_le hsmooth
  have hPxy_prod_le : ∏ q ∈ Pxy, q ≤ R := by
    rw [hR_eq]
    have hsub : Pxy ⊆ (x * y * z).primeFactors := Finset.union_subset
      (fun q hq => Nat.primeFactors_mono ⟨y * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1)
      (fun q hq => Nat.primeFactors_mono ⟨x * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1)
    exact Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id hsub)
  have hPxy_card_le : (Pxy.card : ℝ) ≤ 8 / ε := by
    have h1 := card_large_primes_le_2d hR_ge2 (by positivity : (0 : ℝ) < ε / 8) hPxy_prod_le
      (fun q hq => by rcases Finset.mem_union.mp hq with h | h <;> exact (Finset.mem_filter.mp h).2)
    rw [le_div_iff₀ hε_pos]; linarith only [h1]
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
    have herr_le : 2 * K_hb * (R : ℝ) ^ (ε / 16) + K_s * (R : ℝ) ^ (ε / 4) ≤ H := by
      have h1 : (R : ℝ) ^ (ε / 16) ≤ (R : ℝ) ^ (ε / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      have h2 : 2 * K_hb + K_s ≤ (K_hb + K_s) * ((10 ^ 12 : ℝ) / ε ^ 8) := by
        have h3 : (2 : ℝ) ≤ (10 ^ 12 : ℝ) / ε ^ 8 := by
          rw [le_div_iff₀ (by positivity)]
          have : ε ^ 8 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
        nlinarith only [h3, hK_hb, hK_s]
      have h3 : (R : ℝ) ^ (ε / 24) * (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ (E2_const + ε) := by
        rw [← Real.rpow_add hR_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [E2_const_pos, hε_pos])
      calc 2 * K_hb * (R : ℝ) ^ (ε / 16) + K_s * (R : ℝ) ^ (ε / 4)
          ≤ (2 * K_hb + K_s) * (R : ℝ) ^ (ε / 4) := by nlinarith only [h1, hK_hb]
        _ ≤ (R : ℝ) ^ (ε / 24) * (R : ℝ) ^ (ε / 4) := mul_le_mul_of_nonneg_right (le_trans h2 hR_eps_1) (by positivity)
        _ ≤ (R : ℝ) ^ (E2_const + ε) := h3
        _ ≤ H := hH_big.le
    linarith only [hlog_xy, hgap_x, hgap_y, hlog_a0b0_le, herr_le]
  have hPxy_ne : Pxy.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hPxy_sum_big; linarith only [hPxy_sum_big, hH_pos]
  obtain ⟨q₀, hq₀_mem, hq₀_max⟩ :=
    Finset.exists_max_image Pxy (fun q => ((x * y).factorization q : ℝ) * Real.log (q : ℝ)) hPxy_ne
  have hq₀_big : (ε / 8) * H ≤ ((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ) := by
    have hsum_le : ∑ q ∈ Pxy, ((x * y).factorization q : ℝ) * Real.log (q : ℝ) ≤
        (Pxy.card : ℝ) * (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ)) := by
      calc _ ≤ ∑ _q ∈ Pxy, (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ)) :=
            Finset.sum_le_sum fun q hq => hq₀_max q hq
        _ = (Pxy.card : ℝ) * (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hq₀_nn : 0 ≤ ((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ) := by
      refine mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
      have hq0_p : q₀.Prime := by
        rcases Finset.mem_union.mp hq₀_mem with h | h <;> exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
      exact_mod_cast hq0_p.one_lt.le
    have h1 := le_trans hPxy_sum_big (le_trans hsum_le (mul_le_mul_of_nonneg_right hPxy_card_le hq₀_nn))
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ ε / 8 by positivity)
    have hcancel : (ε / 8) * ((8 / ε) * (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ))) =
        ((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ) := by field_simp [hε_pos.ne']
    linarith only [h2, hcancel]
  -- Enumerate `Pxy` as `q_fn : Fin s → ℕ` with `q_fn 0 = q₀`:
  set Pxy_rest : Finset ℕ := Pxy.erase q₀
  set s : ℕ := Pxy.card
  have hs_pos : 1 ≤ s := Finset.card_pos.mpr hPxy_ne
  have hrest_card : Pxy_rest.card = s - 1 := Finset.card_erase_of_mem hq₀_mem
  let e_rest : Fin (s - 1) ≃ Pxy_rest := (Fintype.equivFinOfCardEq (by simp [hrest_card])).symm
  let q_fn : Fin s → ℕ := fun k => if hk : k.1 = 0 then q₀ else (e_rest ⟨k.1 - 1, by have := k.2; omega⟩).1
  have hq_mem : ∀ k : Fin s, q_fn k ∈ Pxy := fun k => by
    dsimp only [q_fn]; split_ifs with hk
    · exact hq₀_mem
    · exact Finset.mem_of_mem_erase (e_rest ⟨k.1 - 1, by have := k.2; omega⟩).2
  have hq_inj : Function.Injective q_fn := fun k₁ k₂ heq => by
    dsimp only [q_fn] at heq
    split_ifs at heq with h1 h2
    · exact Fin.ext (by omega)
    · exfalso; exact (Finset.mem_erase.mp (e_rest ⟨k₂.1 - 1, by have := k₂.2; omega⟩).2).1 heq.symm
    · exfalso; exact (Finset.mem_erase.mp (e_rest ⟨k₁.1 - 1, by have := k₁.2; omega⟩).2).1 heq
    · have hsub : e_rest ⟨k₁.1 - 1, by have := k₁.2; omega⟩ = e_rest ⟨k₂.1 - 1, by have := k₂.2; omega⟩ := Subtype.ext heq
      have hfin := e_rest.injective hsub
      have hval : k₁.1 - 1 = k₂.1 - 1 := congrArg Fin.val hfin
      exact Fin.ext (by omega)
  have hq_surj : ∀ q ∈ Pxy, ∃ k : Fin s, q_fn k = q := fun q hq => by
    by_cases hqq : q = q₀
    · exact ⟨⟨0, hs_pos⟩, by simp [q_fn, hqq]⟩
    · have hqr : q ∈ Pxy_rest := Finset.mem_erase.mpr ⟨hqq, hq⟩
      let j := e_rest.symm ⟨q, hqr⟩
      refine ⟨⟨j.1 + 1, by have := j.2; omega⟩, ?_⟩
      dsimp only [q_fn]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      have : e_rest ⟨j.1, by have := j.2; omega⟩ = ⟨q, hqr⟩ := by simpa [j] using e_rest.apply_symm_apply ⟨q, hqr⟩
      exact congrArg Subtype.val this
  have hq_prime : ∀ k : Fin s, (q_fn k).Prime := fun k => by
    rcases Finset.mem_union.mp (hq_mem k) with h | h <;> exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have hq_ne_p : ∀ k : Fin s, q_fn k ≠ p := fun k hqp => by
    rcases Finset.mem_union.mp (hq_mem k) with h | h
    · exact hp_ndvd_x (hqp ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
    · exact hp_ndvd_y (hqp ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
  let σ_fn : Fin s → ℤ := fun k => if q_fn k ∈ Px then 1 else -1
  let e_fn : Fin s → ℕ := fun k => (x * y).factorization (q_fn k)
  have hσ : ∀ k : Fin s, σ_fn k = 1 ∨ σ_fn k = -1 := fun k => by dsimp only [σ_fn]; split_ifs <;> simp
  have he_pos : ∀ k : Fin s, 1 ≤ e_fn k := fun k => by
    dsimp only [e_fn]
    have hdvd : q_fn k ∣ x * y := by
      rcases Finset.mem_union.mp (hq_mem k) with h | h
      · exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1) y
      · exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1) x
    exact Nat.Prime.factorization_pos_of_dvd (hq_prime k) (by positivity) hdvd
  set s_α : ℤ := if x + y = z then -1 else 1
  have hs_α : s_α = 1 ∨ s_α = -1 := by dsimp only [s_α]; split_ifs <;> simp
  -- Verify `α = s_α * (x / y)` and `QValGe p m (α - 1)`:
  have hα_eq_xy : (s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
      (s_α : ℚ) * (x : ℚ) / (y : ℚ) := by
    have hprod_split : (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
        (∏ q ∈ Px, (q : ℚ) ^ x.factorization q) / (∏ q ∈ Py, (q : ℚ) ^ y.factorization q) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin s => q_fn k ∈ Px)]
      have h1 : ∏ k ∈ Finset.univ.filter (fun k : Fin s => q_fn k ∈ Px), (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ)) =
          ∏ q ∈ Px, (q : ℚ) ^ x.factorization q := by
        refine Finset.prod_bij (fun k _ => q_fn k) ?_ ?_ ?_ ?_
        · intro k hk; exact (Finset.mem_filter.mp hk).2
        · intro k₁ _ k₂ _ heq; exact hq_inj heq
        · intro q hq
          obtain ⟨k, hk⟩ := hq_surj q (Finset.mem_union_left Py hq)
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk ▸ hq⟩, hk⟩
        · intro k hk
          have hkx : q_fn k ∈ Px := (Finset.mem_filter.mp hk).2
          have hσ1 : σ_fn k = 1 := if_pos hkx
          have hqy0 : y.factorization (q_fn k) = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hd =>
              (hq_prime k).not_dvd_one
                (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hkx).1) hd)
          have hek : e_fn k = x.factorization (q_fn k) := by
            dsimp only [e_fn]; rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqy0, add_zero]
          rw [hσ1, one_mul, zpow_natCast, hek]
      have h2 : ∏ k ∈ Finset.univ.filter (fun k : Fin s => ¬ q_fn k ∈ Px), (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ)) =
          (∏ q ∈ Py, (q : ℚ) ^ y.factorization q)⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_bij (fun k _ => q_fn k) ?_ ?_ ?_ ?_
        · intro k hk; exact (Finset.mem_union.mp (hq_mem k)).resolve_left (Finset.mem_filter.mp hk).2
        · intro k₁ _ k₂ _ heq; exact hq_inj heq
        · intro q hq
          obtain ⟨k, hk⟩ := hq_surj q (Finset.mem_union_right Px hq)
          have hnotx : q ∉ Px := fun hqx => Finset.disjoint_left.mp hdisj_Pxy hqx hq
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk ▸ hnotx⟩, hk⟩
        · intro k hk
          have hnotx : q_fn k ∉ Px := (Finset.mem_filter.mp hk).2
          have hky : q_fn k ∈ Py := (Finset.mem_union.mp (hq_mem k)).resolve_left hnotx
          have hσm1 : σ_fn k = -1 := if_neg hnotx
          have hqx0 : x.factorization (q_fn k) = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hd =>
              (hq_prime k).not_dvd_one
                (hcop_xy ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hky).1))
          have hek : e_fn k = y.factorization (q_fn k) := by
            dsimp only [e_fn]; rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqx0, zero_add]
          rw [hσm1, neg_one_mul, _root_.zpow_neg, zpow_natCast, hek]
      rw [h1, h2, div_eq_mul_inv]
    rw [hprod_split]
    have hx_q : (a₀ : ℚ) * (∏ q ∈ Px, (q : ℚ) ^ x.factorization q) = (x : ℚ) := by exact_mod_cast hx_fact
    have hy_q : (b₀ : ℚ) * (∏ q ∈ Py, (q : ℚ) ^ y.factorization q) = (y : ℚ) := by exact_mod_cast hy_fact
    have hb0_ne : (b₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hPy_ne : (∏ q ∈ Py, (q : ℚ) ^ y.factorization q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _
        (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero)
    rw [← hx_q, ← hy_q]; field_simp [hb0_ne, hPy_ne]
  have hα_cong : QValGe p m
      ((s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) - 1) := by
    rw [hα_eq_xy]
    obtain ⟨t, ht⟩ : p ^ m ∣ z := Nat.ordProj_dvd z p
    have hy_ne0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rcases hrel with hxyz | hyzx
    · have hs1 : s_α = -1 := if_pos hxyz
      refine ⟨-(t : ℤ), y, hp_ndvd_y, by omega, ?_⟩
      rw [hs1]; push_cast
      have hcast : (x : ℚ) + (y : ℚ) = (p : ℚ) ^ m * (t : ℚ) := by exact_mod_cast (hxyz.trans ht)
      field_simp [hy_ne0]; linarith only [hcast]
    · have hs1 : s_α = 1 := if_neg (by omega)
      refine ⟨(t : ℤ), y, hp_ndvd_y, by omega, ?_⟩
      rw [hs1]; push_cast
      have hcast : (y : ℚ) + (p : ℚ) ^ m * (t : ℚ) = (x : ℚ) := by exact_mod_cast (ht ▸ hyzx)
      field_simp [hy_ne0]; linarith only [hcast]
  -- Choose optimal 2D parameters: `δ := γ / 3`!
  set δ : ℝ := γ / 3
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith only [hγ_pos]
  have hδ_le_third : δ ≤ 1 / 3 := by dsimp only [δ]; linarith only [hγ_le1]
  have hδ_lt1 : δ < 1 := by linarith only [hδ_le_third]
  have hδ_ge : ε ^ 2 / 3000 ≤ δ := by dsimp only [δ]; linarith only [hγ_ge]
  set ε_w : ℝ := (ε / 200) * δ
  have hεw_pos : 0 < ε_w := by positivity
  have hεw_lt_δ : ε_w < δ := by dsimp only [ε_w]; nlinarith only [hε_le, hδ_pos]
  -- Lower bound `m ≥ 10^13 / ε^8`!
  have hm_r_ge : (ε ^ 2 / 1000) * (H / Real.log (R : ℝ)) ≤ (m : ℝ) := by
    have h1 : (ε ^ 2 / 1000) * H ≤ (m : ℝ) * Real.log (p : ℝ) := by
      have := mul_le_mul_of_nonneg_right hγ_ge hH_pos.le
      rw [div_mul_cancel₀ _ hH_pos.ne'] at this; exact this
    have h2 : (m : ℝ) * Real.log (p : ℝ) ≤ (m : ℝ) * Real.log (R : ℝ) :=
      mul_le_mul_of_nonneg_left hlogp_le (Nat.cast_nonneg m)
    rw [mul_div_assoc', div_le_iff₀ hlogR_pos]; linarith only [h1, h2]
  have hH_div_logR_ge : (10 ^ 16 : ℝ) / ε ^ 10 ≤ H / Real.log (R : ℝ) := by
    rw [le_div_iff₀ hlogR_pos]
    have hmono : (R : ℝ) ^ (ε / 100) ≤ (R : ℝ) ^ (E2_const + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [E2_const_pos, hε_pos])
    exact le_trans hR_eps_4 (le_trans hmono hH_big.le)
  have hm_huge : (10 ^ 13 : ℝ) / ε ^ 8 ≤ (m : ℝ) := by
    have h1 := le_trans (mul_le_mul_of_nonneg_left hH_div_logR_ge (by positivity)) hm_r_ge
    have h2 : (ε ^ 2 / 1000) * ((10 ^ 16 : ℝ) / ε ^ 10) = (10 ^ 13 : ℝ) / ε ^ 8 := by
      field_simp [hε_pos.ne']; ring
    linarith only [h1, h2]
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  -- Choose `D₁ := ⌊(ε / 200) * m⌋₊`!
  set D₁ : ℕ := ⌊(ε / 200) * (m : ℝ)⌋₊
  have hD1_le : (D₁ : ℝ) ≤ (ε / 200) * (m : ℝ) := Nat.floor_le (by positivity)
  have hD1_ge : (ε / 400) * (m : ℝ) ≤ (D₁ : ℝ) := by
    have h1 : (ε / 200) * (m : ℝ) - 1 < (D₁ : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (1 : ℝ) ≤ (ε / 400) * (m : ℝ) := by
      have h3 : (ε / 400) * ((10 ^ 13 : ℝ) / ε ^ 8) = (10 ^ 13 : ℝ) / (400 * ε ^ 7) := by
        field_simp [hε_pos.ne']
      have h4 : (1 : ℝ) ≤ (10 ^ 13 : ℝ) / (400 * ε ^ 7) := by
        rw [one_le_div (by positivity)]
        have : ε ^ 7 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
      exact le_trans h4 (by rw [← h3]; exact mul_le_mul_of_nonneg_left hm_huge (by positivity))
    linarith only [h1, h2]
  have hD1_pos : 1 ≤ D₁ := by
    have h1 : (1 : ℝ) ≤ (D₁ : ℝ) := by
      have h2 : (1 : ℝ) ≤ (ε / 400) * (m : ℝ) := by
        have h3 : (ε / 400) * ((10 ^ 13 : ℝ) / ε ^ 8) = (10 ^ 13 : ℝ) / (400 * ε ^ 7) := by
          field_simp [hε_pos.ne']
        have h4 : (1 : ℝ) ≤ (10 ^ 13 : ℝ) / (400 * ε ^ 7) := by
          rw [one_le_div (by positivity)]
          have : ε ^ 7 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
        exact le_trans h4 (by rw [← h3]; exact mul_le_mul_of_nonneg_left hm_huge (by positivity))
      linarith only [hD1_ge, h2]
    exact_mod_cast h1
  set D : ℕ := m + 2 * D₁
  have hD_ge_m : (m : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by dsimp only [D]; omega : m ≤ D)
  have hD_le : (D : ℝ) ≤ (1 + ε / 100) * (m : ℝ) := by
    have hD_cast : (D : ℝ) = (m : ℝ) + 2 * (D₁ : ℝ) := by dsimp only [D]; push_cast; ring
    linarith only [hD_cast, hD1_le]
  -- Choose `C₀ := ⌈R^(ε/100)⌉₊`, `ratio := ⌈2 / δ⌉₊ + 1`, `B := ⌈10^7 / ε^3⌉₊`, `U_cnt`, `Q`!
  set C₀ : ℕ := ⌈(R : ℝ) ^ (ε / 100)⌉₊
  have hC0_ge : (R : ℝ) ^ (ε / 100) ≤ (C₀ : ℝ) := Nat.le_ceil _
  have hRe100_ge2 : (2 : ℝ) ≤ (R : ℝ) ^ (ε / 100) := by
    have hlogR_ge1 : (1 : ℝ) ≤ Real.log (R : ℝ) := le_trans (by
      rw [one_le_div (by positivity)]
      have : ε ^ 6 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]) hR_log_big
    have hbig : (2 : ℝ) ≤ ((10 ^ 16 : ℝ) / ε ^ 10) * Real.log (R : ℝ) := by
      have h1 : (2 : ℝ) ≤ (10 ^ 16 : ℝ) / ε ^ 10 := by
        rw [le_div_iff₀ (by positivity)]
        have : ε ^ 10 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
      nlinarith only [h1, hlogR_ge1]
    exact le_trans hbig hR_eps_4
  have hC0_pos : 1 ≤ C₀ := by
    have h1 : (1 : ℝ) ≤ (C₀ : ℝ) := by linarith only [hRe100_ge2, hC0_ge]
    exact_mod_cast h1
  have hC0_le : (C₀ : ℝ) ≤ 2 * (R : ℝ) ^ (ε / 100) := by
    have h1 : (C₀ : ℝ) < (R : ℝ) ^ (ε / 100) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h1, hRe100_ge2]
  set ratio : ℕ := ⌈2 / δ⌉₊ + 1
  have hratio_ge2 : 2 ≤ ratio := by
    have h1 : (1 : ℝ) ≤ 2 / δ := by rw [one_le_div hδ_pos]; linarith only [hδ_lt1]
    have h2 : 1 ≤ ⌈2 / δ⌉₊ := by exact_mod_cast le_trans h1 (Nat.le_ceil _)
    dsimp only [ratio]; omega
  have hratio_ge : 2 / δ + 1 ≤ (ratio : ℝ) := by
    have h1 : 2 / δ ≤ (⌈2 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (ratio : ℝ) = (⌈2 / δ⌉₊ : ℝ) + 1 := by dsimp only [ratio]; push_cast; ring
    linarith only [h1, h2]
  have hratio_le : (ratio : ℝ) ≤ 7000 / ε ^ 2 := by
    have h1 : (⌈2 / δ⌉₊ : ℝ) < 2 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 2 / δ ≤ 6000 / ε ^ 2 := by
      rw [div_le_div_iff₀ hδ_pos (by positivity)]; linarith only [hδ_ge]
    have h3 : (2 : ℝ) ≤ 1000 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
    have h4 : (ratio : ℝ) = (⌈2 / δ⌉₊ : ℝ) + 1 := by dsimp only [ratio]; push_cast; ring
    have hsum : (6000 : ℝ) / ε ^ 2 + 1000 / ε ^ 2 = 7000 / ε ^ 2 := by ring
    linarith only [h1, h2, h3, h4, hsum]
  set B : ℕ := ⌈(10000000 : ℝ) / ε ^ 3⌉₊
  have hB_ge : (10000000 : ℝ) / ε ^ 3 ≤ (B : ℝ) := Nat.le_ceil _
  have hB_pos : 1 ≤ B := by
    have h1 : (1 : ℝ) ≤ (10000000 : ℝ) / ε ^ 3 := by
      rw [one_le_div (by positivity)]
      have : ε ^ 3 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
    exact_mod_cast le_trans h1 hB_ge
  have hB_le : (B : ℝ) ≤ (20000000 : ℝ) / ε ^ 3 := by
    have h1 : (B : ℝ) < (10000000 : ℝ) / ε ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (10000000 : ℝ) / ε ^ 3 := by
      rw [one_le_div (by positivity)]
      have : ε ^ 3 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
    have hsum : (10000000 : ℝ) / ε ^ 3 + (10000000 : ℝ) / ε ^ 3 = (20000000 : ℝ) / ε ^ 3 := by ring
    linarith only [h1, h2, hsum]
  -- `U_cnt := ⌊R^(E₂ + 2ε/3) / C₀⌋₊`!
  set U_raw : ℝ := (R : ℝ) ^ (E2_const + 2 * ε / 3) / (C₀ : ℝ)
  set U_cnt : ℕ := ⌊U_raw⌋₊
  have hUraw_ge : (1 / 2 : ℝ) * (R : ℝ) ^ (E2_const + 2 * ε / 3 - ε / 100) ≤ U_raw := by
    dsimp only [U_raw]
    rw [Real.rpow_sub hR_pos, show (1 / 2 : ℝ) * ((R : ℝ) ^ (E2_const + 2 * ε / 3) / (R : ℝ) ^ (ε / 100)) =
        (R : ℝ) ^ (E2_const + 2 * ε / 3) / (2 * (R : ℝ) ^ (ε / 100)) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hC0_pos) hC0_le
  have hUraw_ge4 : (4 : ℝ) ≤ U_raw := by
    have hmono : (R : ℝ) ^ (ε / 100) ≤ (R : ℝ) ^ (E2_const + 2 * ε / 3 - ε / 100) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [E2_const_pos, hε_pos])
    have hRe_ge8 : (8 : ℝ) ≤ (R : ℝ) ^ (ε / 100) := by
      have hlogR_ge1 : (1 : ℝ) ≤ Real.log (R : ℝ) := le_trans (by
        rw [one_le_div (by positivity)]
        have : ε ^ 6 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]) hR_log_big
      have h1 : (8 : ℝ) ≤ (10 ^ 16 : ℝ) / ε ^ 10 := by
        rw [le_div_iff₀ (by positivity)]
        have : ε ^ 10 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
      exact le_trans (by nlinarith only [h1, hlogR_ge1]) hR_eps_4
    linarith only [hUraw_ge, hmono, hRe_ge8]
  have hUcnt_ge_half : (1 / 2 : ℝ) * U_raw ≤ (U_cnt : ℝ) := by
    have h1 : U_raw - 1 < (U_cnt : ℝ) := Nat.sub_one_lt_floor _
    linarith only [h1, hUraw_ge4]
  have hUcnt_pos : 1 ≤ U_cnt := by
    have h1 : (1 : ℝ) ≤ (U_cnt : ℝ) := by linarith only [hUcnt_ge_half, hUraw_ge4]
    exact_mod_cast h1
  have hUcnt_C0_le : ((U_cnt * C₀ : ℕ) : ℝ) ≤ (R : ℝ) ^ (E2_const + 2 * ε / 3) := by
    have h1 : (U_cnt : ℝ) ≤ U_raw := Nat.floor_le (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg C₀ : (0 : ℝ) ≤ _)
    have hC0_ne : (C₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [U_raw] at h2
    rw [div_mul_cancel₀ _ hC0_ne] at h2
    push_cast; exact h2
  -- Bound `64 * (2 * ratio + 1) * B^(s - 1) * C₀ ≤ R^(ε / 12)`!
  have hconst_Bs_le : (64 : ℝ) * ((2 * ratio + 1 : ℕ) : ℝ) * (B : ℝ) ^ (s - 1) * (C₀ : ℝ) ≤ (R : ℝ) ^ (ε / 12) := by
    have hs1_le : ((s - 1 : ℕ) : ℝ) ≤ 8 / ε := by
      have : (s - 1 : ℕ) ≤ s := Nat.sub_le s 1
      exact le_trans (by exact_mod_cast this) hPxy_card_le
    have hB_pow : (B : ℝ) ^ (s - 1) ≤ ((20000000 : ℝ) / ε ^ 3) ^ (8 / ε) := by
      have h1 : (B : ℝ) ^ (s - 1) ≤ ((20000000 : ℝ) / ε ^ 3) ^ (s - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg B) hB_le (s - 1)
      rw [← Real.rpow_natCast ((20000000 : ℝ) / ε ^ 3)] at h1
      have hbase1 : (1 : ℝ) ≤ (20000000 : ℝ) / ε ^ 3 := by
        rw [one_le_div (by positivity)]
        have : ε ^ 3 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
      exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le hbase1 hs1_le)
    have hcoef_le : (64 : ℝ) * ((2 * ratio + 1 : ℕ) : ℝ) * 2 ≤ (10 ^ 8 : ℝ) / ε ^ 2 := by
      have h1 : ((2 * ratio + 1 : ℕ) : ℝ) = 2 * (ratio : ℝ) + 1 := by push_cast; ring
      have h1le : (1 : ℝ) ≤ 1000 / ε ^ 2 := by
        rw [one_le_div (by positivity)]
        have : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
      have h2le : (1920000 : ℝ) / ε ^ 2 ≤ (10 ^ 8 : ℝ) / ε ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have heq : (64 : ℝ) * (2 * (7000 / ε ^ 2) + 1000 / ε ^ 2) * 2 = (1920000 : ℝ) / ε ^ 2 := by ring
      rw [h1]; linarith only [hratio_le, h1le, h2le, heq]
    have hexp_add : (R : ℝ) ^ (ε / 24) * (R : ℝ) ^ (ε / 100) ≤ (R : ℝ) ^ (ε / 12) := by
      rw [← Real.rpow_add hR_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
    calc (64 : ℝ) * ((2 * ratio + 1 : ℕ) : ℝ) * (B : ℝ) ^ (s - 1) * (C₀ : ℝ)
        ≤ (64 : ℝ) * ((2 * ratio + 1 : ℕ) : ℝ) * (((20000000 : ℝ) / ε ^ 3) ^ (8 / ε)) * (2 * (R : ℝ) ^ (ε / 100)) := by
          gcongr
      _ = ((64 : ℝ) * ((2 * ratio + 1 : ℕ) : ℝ) * 2) * ((20000000 : ℝ) / ε ^ 3) ^ (8 / ε) * (R : ℝ) ^ (ε / 100) := by ring
      _ ≤ ((10 ^ 8 : ℝ) / ε ^ 2 * ((20000000 : ℝ) / ε ^ 3) ^ (8 / ε)) * (R : ℝ) ^ (ε / 100) := by gcongr
      _ ≤ (R : ℝ) ^ (ε / 24) * (R : ℝ) ^ (ε / 100) := mul_le_mul_of_nonneg_right hR_eps_2 (by positivity)
      _ ≤ (R : ℝ) ^ (ε / 12) := hexp_add
  -- Choose `Q := max 4 ⌈8 * (2 * ratio + 1) * p * B^(s - 1) / U_cnt⌉₊`!
  set Q_raw : ℝ := (8 : ℝ) * ((2 * ratio + 1 : ℕ) : ℝ) * (p : ℝ) * (B : ℝ) ^ (s - 1) / (U_cnt : ℝ)
  set Q : ℕ := max 4 ⌈Q_raw⌉₊
  have hQ_ge4 : 4 ≤ Q := le_max_left _ _
  have hQ_ge2 : 2 ≤ Q := by omega
  -- Bound `2 * Q_raw ≤ p * R^(-(E₂ + 7ε/12))`:
  have h2Qraw_le : 2 * Q_raw ≤ (p : ℝ) * (R : ℝ) ^ (-(E2_const + 7 * ε / 12)) := by
    have hU_rpos : (0 : ℝ) < (U_cnt : ℝ) := by exact_mod_cast hUcnt_pos
    have hC0_rpos : (0 : ℝ) < (C₀ : ℝ) := by exact_mod_cast hC0_pos
    have hUcnt_C0_ge : (1 / 2 : ℝ) * (R : ℝ) ^ (E2_const + 2 * ε / 3) ≤ (U_cnt : ℝ) * (C₀ : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hUcnt_ge_half hC0_rpos.le
      dsimp only [U_raw] at h1
      rw [mul_div_assoc', div_mul_cancel₀ _ hC0_rpos.ne'] at h1
      exact h1
    have hsub : (R : ℝ) ^ (ε / 12) / (R : ℝ) ^ (E2_const + 2 * ε / 3) = (R : ℝ) ^ (-(E2_const + 7 * ε / 12)) := by
      rw [← Real.rpow_sub hR_pos]; congr 1; ring
    have hdiv : (16 : ℝ) * ((2 * ratio + 1 : ℕ) : ℝ) * (B : ℝ) ^ (s - 1) / (U_cnt : ℝ) ≤
        (R : ℝ) ^ (ε / 12) / (R : ℝ) ^ (E2_const + 2 * ε / 3) := by
      rw [div_le_div_iff₀ hU_rpos (Real.rpow_pos_of_pos hR_pos _)]
      have hmul := mul_le_mul hconst_Bs_le hUcnt_C0_ge (by positivity) (by positivity)
      have hnn : (0 : ℝ) ≤ ((2 * ratio + 1 : ℕ) : ℝ) * (B : ℝ) ^ (s - 1) * (R : ℝ) ^ (E2_const + 2 * ε / 3) * (C₀ : ℝ) := by positivity
      have hcancel : (16 : ℝ) * ((2 * ratio + 1 : ℕ) : ℝ) * (B : ℝ) ^ (s - 1) * (R : ℝ) ^ (E2_const + 2 * ε / 3) * (C₀ : ℝ) ≤
          (R : ℝ) ^ (ε / 12) * (U_cnt : ℝ) * (C₀ : ℝ) := by
        linarith only [hmul, hnn]
      exact le_of_mul_le_mul_right hcancel hC0_rpos
    have h1 := mul_le_mul_of_nonneg_left hdiv hp_rpos.le
    rw [hsub] at h1
    dsimp only [Q_raw]
    linarith only [h1,
      show 2 * (8 * ((2 * ratio + 1 : ℕ) : ℝ) * (p : ℝ) * (B : ℝ) ^ (s - 1) / (U_cnt : ℝ)) =
        (p : ℝ) * (16 * ((2 * ratio + 1 : ℕ) : ℝ) * (B : ℝ) ^ (s - 1) / (U_cnt : ℝ)) by ring]
  have hQ_lt_p : Q < p := by
    have h4_lt_Re8 : (4 : ℝ) < (R : ℝ) ^ (ε / 8) := by
      have h3 : (R : ℝ) ^ (ε / 24) ≤ (R : ℝ) ^ (ε / 8) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      have h4 : (4 : ℝ) < (10 ^ 14 : ℝ) / ε ^ 6 := by
        rw [lt_div_iff₀ (by positivity)]
        have : ε ^ 6 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
      exact lt_of_lt_of_le h4 (le_trans hR_log_big (le_trans hR_eps_3 h3))
    have hp_gt4 : 4 < p := by exact_mod_cast lt_trans h4_lt_Re8 hp_big
    have hceil_lt : ⌈Q_raw⌉₊ < p := by
      have hpow_le1 : (R : ℝ) ^ (-(E2_const + 7 * ε / 12)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hR_ge2]) (by linarith only [E2_const_pos, hε_pos])
      have hQraw_le : Q_raw ≤ (1 / 2 : ℝ) * (p : ℝ) := by
        have := mul_le_mul_of_nonneg_left hpow_le1 hp_rpos.le
        linarith only [h2Qraw_le, this]
      have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ p)]; norm_num
      have hp_gt4_r : (4 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt4
      have hceil_le : ⌈Q_raw⌉₊ ≤ p - 1 := Nat.ceil_le.mpr (by linarith only [hQraw_le, hp_sub, hp_gt4_r])
      omega
    exact max_lt hp_gt4 hceil_lt
  have hpigeon : (2 * ratio + 1) * ((p - 1) * B ^ (s - 1)) < U_cnt * ((Q - Q / 2 + 1) / 2) := by
    have hQ4 : Q / 4 ≤ (Q - Q / 2 + 1) / 2 := by omega
    have hQ_r_ge : Q_raw ≤ (Q : ℝ) := le_trans (Nat.le_ceil Q_raw) (by exact_mod_cast le_max_right 4 ⌈Q_raw⌉₊)
    have hQ_div4_ge : (Q : ℝ) / 8 ≤ ((Q / 4 : ℕ) : ℝ) := by
      have hnat : Q ≤ 8 * (Q / 4) := by omega
      have hcast : (Q : ℝ) ≤ 8 * ((Q / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [hcast]
    have hU_rpos : (0 : ℝ) < (U_cnt : ℝ) := by exact_mod_cast hUcnt_pos
    have hmul_r : ((2 * ratio + 1 : ℕ) : ℝ) * (((p : ℝ) - 1) * (B : ℝ) ^ (s - 1)) <
        (U_cnt : ℝ) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
      have h1 : ((2 * ratio + 1 : ℕ) : ℝ) * ((p : ℝ) * (B : ℝ) ^ (s - 1)) ≤ (U_cnt : ℝ) * ((Q : ℝ) / 8) := by
        have h2 := mul_le_mul_of_nonneg_left hQ_r_ge hU_rpos.le
        have h3 : (U_cnt : ℝ) * Q_raw = 8 * ((2 * ratio + 1 : ℕ) : ℝ) * (p : ℝ) * (B : ℝ) ^ (s - 1) := by
          dsimp only [Q_raw]; field_simp [hU_rpos.ne']
        linarith only [h2, h3]
      have h2 : (U_cnt : ℝ) * ((Q : ℝ) / 8) ≤ (U_cnt : ℝ) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (le_trans hQ_div4_ge (by exact_mod_cast hQ4)) hU_rpos.le
      have hpos_drop : (0 : ℝ) < ((2 * ratio + 1 : ℕ) : ℝ) * (B : ℝ) ^ (s - 1) :=
        mul_pos (by exact_mod_cast (by omega : 0 < 2 * ratio + 1)) (pow_pos (by exact_mod_cast hB_pos) _)
      linarith only [h1, h2, hpos_drop]
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hcast_lhs : (((2 * ratio + 1) * ((p - 1) * B ^ (s - 1)) : ℕ) : ℝ) =
        ((2 * ratio + 1 : ℕ) : ℝ) * (((p : ℝ) - 1) * (B : ℝ) ^ (s - 1)) := by
      push_cast [Nat.cast_sub hp1]; ring
    rw [← hcast_lhs] at hmul_r
    exact_mod_cast hmul_r
  -- Bound `log Q < (c₂ √γ / (1 + ε / 10)) * log p`!
  have hlogQ_lt : Real.log (Q : ℝ) < (c2_const * Real.sqrt γ / (1 + ε / 10)) * Real.log (p : ℝ) := by
    have hsqrtγ_ge : ε / 40 ≤ Real.sqrt γ := by
      have hsq : (ε / 40) ^ 2 ≤ γ := by nlinarith only [hγ_ge, hε_pos]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / 40)]
      exact Real.sqrt_le_sqrt hsq
    have htarget_ge : (10 : ℝ) ≤ (c2_const * Real.sqrt γ / (1 + ε / 10)) * Real.log (p : ℝ) := by
      have h1 : (271 / 1000 : ℝ) * (ε / 40) ≤ c2_const * Real.sqrt γ :=
        mul_le_mul c2_const_gt_271.le hsqrtγ_ge (by positivity) c2_const_pos.le
      have h2 : ε / 200 ≤ c2_const * Real.sqrt γ / (1 + ε / 10) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith only [h1, hε_pos, hε_le]
      have h3 : (ε / 8) * ((10 ^ 14 : ℝ) / ε ^ 6) ≤ Real.log (p : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hR_log_big (by positivity)) hlogp_ge
      have h4 : (ε / 200) * ((ε / 8) * ((10 ^ 14 : ℝ) / ε ^ 6)) = (10 ^ 14 : ℝ) / (1600 * ε ^ 4) := by
        field_simp [hε_pos.ne']; ring
      have h5 : (10 : ℝ) ≤ (10 ^ 14 : ℝ) / (1600 * ε ^ 4) := by
        rw [le_div_iff₀ (by positivity)]
        have : ε ^ 4 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
      calc (10 : ℝ) ≤ (10 ^ 14 : ℝ) / (1600 * ε ^ 4) := h5
        _ = (ε / 200) * ((ε / 8) * ((10 ^ 14 : ℝ) / ε ^ 6)) := h4.symm
        _ ≤ (c2_const * Real.sqrt γ / (1 + ε / 10)) * Real.log (p : ℝ) :=
            mul_le_mul h2 h3 (by positivity) (by have := c2_const_pos; positivity)
    by_cases hQ4_eq : Q = 4
    · rw [hQ4_eq]
      have hlog4 : Real.log (4 : ℝ) < 10 := by
        have h1 : (4 : ℝ) ≤ Real.exp 4 := by have := Real.add_one_le_exp (4 : ℝ); linarith only [this]
        have h2 := Real.log_le_log (by norm_num) h1; rw [Real.log_exp] at h2; linarith only [h2]
      push_cast; linarith only [hlog4, htarget_ge]
    · have hQ_eq_ceil : Q = ⌈Q_raw⌉₊ := by dsimp only [Q] at hQ4_eq ⊢; exact max_eq_right (by omega)
      have hQraw_ge3 : 3 ≤ Q_raw := by
        have hgt4 : 4 < ⌈Q_raw⌉₊ := by dsimp only [Q] at hQ4_eq; omega
        by_contra hlt; push Not at hlt
        have hle3 : ⌈Q_raw⌉₊ ≤ 3 := Nat.ceil_le.mpr hlt.le; omega
      have hQ_le_2raw : (Q : ℝ) ≤ 2 * Q_raw := by
        rw [hQ_eq_ceil]
        have h1 : (⌈Q_raw⌉₊ : ℝ) < Q_raw + 1 := Nat.ceil_lt_add_one (by positivity)
        linarith only [h1, hQraw_ge3]
      have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log (p : ℝ) - (E2_const + 7 * ε / 12) * Real.log (R : ℝ) := by
        have hQ_rpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
        have h1 := Real.log_le_log hQ_rpos (le_trans hQ_le_2raw h2Qraw_le)
        rw [Real.log_mul hp_rpos.ne' (Real.rpow_pos_of_pos hR_pos _).ne', Real.log_rpow hR_pos] at h1
        linarith only [h1]
      have hp_good_mul : Real.log (p : ℝ) - (E2_const + ε / 2) * Real.log (R : ℝ) <
          (c2_const * Real.sqrt γ / (1 + ε / 10)) * Real.log (p : ℝ) := by
        have h1 := mul_lt_mul_of_pos_right hp_good hlogR_pos
        have hcancel : (1 - c2_const * Real.sqrt γ / (1 + ε / 10)) * (Real.log (p : ℝ) / Real.log (R : ℝ)) * Real.log (R : ℝ) =
            (1 - c2_const * Real.sqrt γ / (1 + ε / 10)) * Real.log (p : ℝ) := by field_simp [hlogR_pos.ne']
        rw [hcancel] at h1
        linarith only [h1]
      have hslack : (E2_const + ε / 2) * Real.log (R : ℝ) ≤ (E2_const + 7 * ε / 12) * Real.log (R : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hε_pos]) hlogR_pos.le
      linarith only [hlogQ_le, hp_good_mul, hslack]
  -- Bounds on `e₀`, `ξ_min`, `ξ_max`, `L`, `W`!
  set k0 : Fin s := ⟨0, hs_pos⟩
  have hqk0_eq : q_fn k0 = q₀ := by simp [q_fn, k0]
  have he0_big : (ε / 8) * (H / Real.log (R : ℝ)) ≤ (e_fn k0 : ℝ) := by
    have hlogq0_le : Real.log (q₀ : ℝ) ≤ Real.log (R : ℝ) := by
      have hq0_dvd : q₀ ∣ R := by
        rw [hR_eq]
        have hq0_pf : q₀ ∈ (x * y * z).primeFactors := by
          rcases Finset.mem_union.mp hq₀_mem with h | h
          · exact Nat.primeFactors_mono ⟨y * z, by ring⟩ (by positivity) (Finset.mem_filter.mp h).1
          · exact Nat.primeFactors_mono ⟨x * z, by ring⟩ (by positivity) (Finset.mem_filter.mp h).1
        exact Finset.dvd_prod_of_mem id hq0_pf
      have hq0_prime : q₀.Prime := hqk0_eq ▸ hq_prime k0
      exact Real.log_le_log (by exact_mod_cast hq0_prime.pos)
        (by exact_mod_cast Nat.le_of_dvd (by rw [hR_eq]; exact rad_pos _) hq0_dvd)
    have h1 : (ε / 8) * H ≤ (e_fn k0 : ℝ) * Real.log (q₀ : ℝ) := by dsimp only [e_fn]; rw [hqk0_eq]; exact hq₀_big
    have h2 : (e_fn k0 : ℝ) * Real.log (q₀ : ℝ) ≤ (e_fn k0 : ℝ) * Real.log (R : ℝ) :=
      mul_le_mul_of_nonneg_left hlogq0_le (Nat.cast_nonneg _)
    rw [mul_div_assoc', div_le_iff₀ hlogR_pos]; linarith only [h1, h2]
  have he0_le_2H : (e_fn k0 : ℝ) ≤ 4 * H := by
    have hq0_prime : q₀.Prime := hqk0_eq ▸ hq_prime k0
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log (2 : ℝ) := by
      have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_natCast_mul]; norm_num
        have he1 : Real.exp 1 ≤ 3 := by
          have := Real.exp_one_lt_d9; linarith only [this]
        nlinarith only [Real.exp_pos (1 / 2 : ℝ), hsq, he1]
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hlogq0_ge : (1 / 2 : ℝ) ≤ Real.log (q₀ : ℝ) :=
      le_trans hlog2_ge (Real.log_le_log (by norm_num) (by exact_mod_cast hq0_prime.two_le))
    have hpow_le : q₀ ^ (e_fn k0) ≤ x * y := by
      dsimp only [e_fn]; rw [hqk0_eq]; exact Nat.le_of_dvd (by positivity) (Nat.ordProj_dvd (x * y) q₀)
    have hpow_r : (q₀ : ℝ) ^ (e_fn k0) ≤ (x : ℝ) * (y : ℝ) := by exact_mod_cast hpow_le
    have hlog_pow := Real.log_le_log (pow_pos (by exact_mod_cast hq0_prime.pos) _) hpow_r
    rw [Real.log_pow, Real.log_mul (by exact_mod_cast (by omega : x ≠ 0)) (by exact_mod_cast (by omega : y ≠ 0))] at hlog_pow
    have hmul : (e_fn k0 : ℝ) * (1 / 2 : ℝ) ≤ (e_fn k0 : ℝ) * Real.log (q₀ : ℝ) :=
      mul_le_mul_of_nonneg_left hlogq0_ge (Nat.cast_nonneg _)
    linarith only [hmul, hlog_pow, hx_le_H, hy_le_H]
  set ξ_min : ℝ := (C₀ : ℝ) / (e_fn k0 : ℝ)
  set ξ_max : ℝ := ((U_cnt * C₀ : ℕ) : ℝ) / (e_fn k0 : ℝ)
  have hξmin_pos : 0 < ξ_min := div_pos (by exact_mod_cast hC0_pos) (by exact_mod_cast he_pos k0)
  have hξmax_le : ξ_max ≤ (8 / ε) * (R : ℝ) ^ (-(7 * ε / 24)) := by
    have he0_ge2 : (ε / 8) * ((R : ℝ) ^ (E2_const + ε) / Real.log (R : ℝ)) ≤ (e_fn k0 : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hH_big.le hlogR_pos.le) (by positivity)) he0_big
    have hden_pos : 0 < (ε / 8) * ((R : ℝ) ^ (E2_const + ε) / Real.log (R : ℝ)) := by positivity
    have h1 : ξ_max ≤ (8 / ε) * Real.log (R : ℝ) * (R : ℝ) ^ (-(ε / 3)) := by
      calc ξ_max = ((U_cnt * C₀ : ℕ) : ℝ) / (e_fn k0 : ℝ) := rfl
        _ ≤ (R : ℝ) ^ (E2_const + 2 * ε / 3) / ((ε / 8) * ((R : ℝ) ^ (E2_const + ε) / Real.log (R : ℝ))) :=
            div_le_div₀ (by positivity) hUcnt_C0_le hden_pos he0_ge2
        _ = (8 / ε) * Real.log (R : ℝ) * ((R : ℝ) ^ (E2_const + 2 * ε / 3) / (R : ℝ) ^ (E2_const + ε)) := by
            field_simp [hε_pos.ne', hlogR_pos.ne']
        _ = (8 / ε) * Real.log (R : ℝ) * (R : ℝ) ^ (-(ε / 3)) := by
            rw [← Real.rpow_sub hR_pos]; congr 2; ring
    have hadd : (R : ℝ) ^ (ε / 24) * (R : ℝ) ^ (-(ε / 3)) = (R : ℝ) ^ (-(7 * ε / 24)) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    calc ξ_max ≤ (8 / ε) * Real.log (R : ℝ) * (R : ℝ) ^ (-(ε / 3)) := h1
      _ ≤ (8 / ε) * (R : ℝ) ^ (ε / 24) * (R : ℝ) ^ (-(ε / 3)) := by gcongr
      _ = (8 / ε) * ((R : ℝ) ^ (ε / 24) * (R : ℝ) ^ (-(ε / 3))) := by ring
      _ = (8 / ε) * (R : ℝ) ^ (-(7 * ε / 24)) := by rw [hadd]
  have hξmax_tiny : ξ_max ≤ (ε / 100000) * ε_w := by
    have hRe7 : (10 ^ 12 : ℝ) / ε ^ 8 ≤ (R : ℝ) ^ (7 * ε / 24) := by
      have h1 : (10 ^ 12 : ℝ) / ε ^ 8 ≤ (K_hb + K_s) * ((10 ^ 12 : ℝ) / ε ^ 8) := by
        have h2 : (1 : ℝ) ≤ K_hb + K_s := by linarith only [hK_hb, hK_s]
        nlinarith only [h2, (show (0 : ℝ) ≤ (10 ^ 12 : ℝ) / ε ^ 8 by positivity)]
      have hmono : (R : ℝ) ^ (ε / 24) ≤ (R : ℝ) ^ (7 * ε / 24) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      exact le_trans h1 (le_trans hR_eps_1 hmono)
    have hεw_ge : ε ^ 3 / 600000 ≤ ε_w := by
      dsimp only [ε_w]; nlinarith only [hδ_ge, hε_pos]
    have h1 : (8 / ε) * (R : ℝ) ^ (-(7 * ε / 24)) ≤ (ε / 100000) * (ε ^ 3 / 600000) := by
      rw [Real.rpow_neg hR_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hR_pos _)]
      have hcoef : (8 / ε) ≤ ((ε / 100000) * (ε ^ 3 / 600000)) * ((10 ^ 12 : ℝ) / ε ^ 8) := by
        have heq : ((ε / 100000) * (ε ^ 3 / 600000)) * ((10 ^ 12 : ℝ) / ε ^ 8) = 100 / (6 * ε ^ 4) := by
          field_simp [hε_pos.ne']; ring
        rw [heq, div_le_div_iff₀ hε_pos (by positivity)]
        have : ε ^ 3 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le])
        nlinarith only [this, hε_pos]
      exact le_trans hcoef (mul_le_mul_of_nonneg_left hRe7 (by positivity))
    exact le_trans hξmax_le (le_trans h1 (mul_le_mul_of_nonneg_left hεw_ge (by positivity)))
  have hξ_small : ξ_max < ε_w ∧ 2 * ξ_max < δ - ε_w ∧ ξ_max < δ / 2 ∧
      (1 / (δ - ξ_max)) + 1 ≤ (ratio : ℝ) := by
    have h1 : ξ_max < ε_w := lt_of_le_of_lt hξmax_tiny (by nlinarith only [hε_pos, hε_le, hεw_pos])
    have h2 : ξ_max < δ / 2 := lt_trans h1 (by dsimp only [ε_w]; nlinarith only [hε_le, hδ_pos])
    have h3 : 2 * ξ_max < δ - ε_w := by
      dsimp only [ε_w] at h1 ⊢; nlinarith only [h1, hε_pos, hε_le, hδ_pos]
    have h4 : 1 / (δ - ξ_max) + 1 ≤ (ratio : ℝ) := by
      have hden : δ / 2 ≤ δ - ξ_max := by linarith only [h2]
      have hinv : 1 / (δ - ξ_max) ≤ 2 / δ := by
        rw [div_le_div_iff₀ (by linarith only [h2, hδ_pos]) hδ_pos]; linarith only [hden]
      linarith only [hinv, hratio_ge]
    exact ⟨h1, h3, h2, h4⟩
  -- Choose `L := ⌈(1 + ε / 50) * √(2 / δ) * D⌉₊` and `W := ⌊(ε / 400) * L⌋₊`!
  set L : ℕ := ⌈(1 + ε / 50) * Real.sqrt (2 / δ) * (D : ℝ)⌉₊
  have hL_ge : (1 + ε / 50) * Real.sqrt (2 / δ) * (D : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
  have hsqrt2δ_ge : (2 : ℝ) ≤ Real.sqrt (2 / δ) := by
    have h1 : (4 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ_pos]; linarith only [hδ_le_third]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [show Real.sqrt 4 = 2 by norm_num] at h2
  have hsqrt2δ_le : Real.sqrt (2 / δ) ≤ 80 / ε := by
    have h1 : 2 / δ ≤ (80 / ε) ^ 2 := by
      rw [div_le_iff₀ hδ_pos]
      have h2 : (80 / ε) ^ 2 * (ε ^ 2 / 3000) = 6400 / 3000 := by field_simp [hε_pos.ne']; ring
      have h3 := mul_le_mul_of_nonneg_left hδ_ge (by positivity : (0 : ℝ) ≤ (80 / ε) ^ 2)
      linarith only [h2, h3]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity : 0 ≤ 80 / ε)] at h2
  have hL_ge_2m : 2 * (m : ℝ) ≤ (L : ℝ) := by
    have h1 : 2 * (m : ℝ) ≤ (1 + ε / 50) * Real.sqrt (2 / δ) * (D : ℝ) := by
      have h2 : 2 * (m : ℝ) ≤ Real.sqrt (2 / δ) * (D : ℝ) :=
        mul_le_mul hsqrt2δ_ge hD_ge_m hm_rpos.le (by positivity)
      nlinarith only [h2, hε_pos, hm_rpos]
    exact le_trans h1 hL_ge
  have hL_ge2 : 2 ≤ L := by
    have h1 : (2 : ℝ) ≤ (L : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      linarith only [hL_ge_2m, this]
    exact_mod_cast h1
  have hL_le_D : (L : ℝ) ≤ (1 + ε / 40) * Real.sqrt (2 / δ) * (D : ℝ) := by
    have h1 : (L : ℝ) < (1 + ε / 50) * Real.sqrt (2 / δ) * (D : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (ε / 200) * Real.sqrt (2 / δ) * (D : ℝ) := by
      have hm1 : (10 ^ 13 : ℝ) / ε ^ 8 ≤ (D : ℝ) := le_trans hm_huge hD_ge_m
      have h3 : (ε / 200) * 2 * ((10 ^ 13 : ℝ) / ε ^ 8) = (10 ^ 13 : ℝ) / (100 * ε ^ 7) := by
        field_simp [hε_pos.ne']; ring
      have h4 : (1 : ℝ) ≤ (10 ^ 13 : ℝ) / (100 * ε ^ 7) := by
        rw [one_le_div (by positivity)]
        have : ε ^ 7 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
      calc (1 : ℝ) ≤ (ε / 200) * 2 * ((10 ^ 13 : ℝ) / ε ^ 8) := by rw [h3]; exact h4
        _ ≤ (ε / 200) * Real.sqrt (2 / δ) * (D : ℝ) := by gcongr
    linarith only [h1, h2]
  have hL_le_m : (L : ℝ) ≤ (1 + ε / 25) * Real.sqrt (2 / δ) * (m : ℝ) := by
    have h1 : (1 + ε / 40) * (1 + ε / 100) ≤ 1 + ε / 25 := by nlinarith only [hε_pos, hε_le]
    calc (L : ℝ) ≤ (1 + ε / 40) * Real.sqrt (2 / δ) * (D : ℝ) := hL_le_D
      _ ≤ (1 + ε / 40) * Real.sqrt (2 / δ) * ((1 + ε / 100) * (m : ℝ)) := by gcongr
      _ = ((1 + ε / 40) * (1 + ε / 100)) * (Real.sqrt (2 / δ) * (m : ℝ)) := by ring
      _ ≤ (1 + ε / 25) * (Real.sqrt (2 / δ) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 + ε / 25) * Real.sqrt (2 / δ) * (m : ℝ) := by ring
  have hL_le_200m : (L : ℝ) ≤ (200 / ε) * (m : ℝ) := by
    have h1 : (1 + ε / 25) * (80 / ε) ≤ 200 / ε := by
      have : (1 + ε / 25) ≤ 2 := by linarith only [hε_le]
      have h2 := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 80 / ε by positivity)
      have h3 : 2 * (80 / ε) = 160 / ε := by ring
      have h4 : (160 / ε : ℝ) ≤ 200 / ε := div_le_div_of_nonneg_right (by norm_num) hε_pos.le
      linarith only [h2, h3, h4]
    calc (L : ℝ) ≤ (1 + ε / 25) * Real.sqrt (2 / δ) * (m : ℝ) := hL_le_m
      _ ≤ (1 + ε / 25) * (80 / ε) * (m : ℝ) := by gcongr
      _ ≤ (200 / ε) * (m : ℝ) := mul_le_mul_of_nonneg_right h1 hm_rpos.le
  set W : ℕ := ⌊(ε / 400) * (L : ℝ)⌋₊
  have hW_le_r : (W : ℝ) ≤ (ε / 400) * (L : ℝ) := Nat.floor_le (by positivity)
  have hW_ge_r : (ε / 800) * (L : ℝ) ≤ (W : ℝ) := by
    have h1 : (ε / 400) * (L : ℝ) - 1 < (W : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (1 : ℝ) ≤ (ε / 800) * (L : ℝ) := by
      have hL_huge : (10 ^ 13 : ℝ) / ε ^ 8 ≤ (L : ℝ) := le_trans hm_huge (by linarith only [hL_ge_2m, hm_rpos])
      have h3 : (ε / 800) * ((10 ^ 13 : ℝ) / ε ^ 8) = (10 ^ 13 : ℝ) / (800 * ε ^ 7) := by
        field_simp [hε_pos.ne']
      have h4 : (1 : ℝ) ≤ (10 ^ 13 : ℝ) / (800 * ε ^ 7) := by
        rw [one_le_div (by positivity)]
        have : ε ^ 7 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
      exact le_trans h4 (by rw [← h3]; exact mul_le_mul_of_nonneg_left hL_huge (by positivity))
    linarith only [h1, h2]
  have hW_le_Lm1 : 2 * W ≤ L - 1 := by
    have h1 : (2 * W : ℝ) ≤ (ε / 200) * (L : ℝ) := by linarith only [hW_le_r]
    have h2 : (L : ℝ) - 1 ≥ (1 / 2 : ℝ) * (L : ℝ) := by
      have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge2
      linarith only [this]
    have h3 : ((2 * W : ℕ) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      push_cast; nlinarith only [h1, h2, hε_le, (show (0 : ℝ) ≤ (L : ℝ) by positivity)]
    exact_mod_cast h3
  -- Crucial product lower bound: `L * ξ_min ≥ 5 * 10^12 / ε^8`!
  have hL_ξmin_huge : (5 * 10 ^ 12 : ℝ) / ε ^ 8 ≤ (L : ℝ) * ξ_min := by
    have hξmin_ge : (R : ℝ) ^ (ε / 100) / (4 * H) ≤ ξ_min :=
      div_le_div₀ (by positivity) hC0_ge (by exact_mod_cast he_pos k0) he0_le_2H
    have hL_ge_H : (2 * ε ^ 2 / 1000) * (H / Real.log (R : ℝ)) ≤ (L : ℝ) := by
      linarith only [hL_ge_2m, hm_r_ge]
    have hprod : ((2 * ε ^ 2 / 1000) * (H / Real.log (R : ℝ))) * ((R : ℝ) ^ (ε / 100) / (4 * H)) =
        (ε ^ 2 / 2000) * ((R : ℝ) ^ (ε / 100) / Real.log (R : ℝ)) := by
      have hHne : H ≠ 0 := hH_pos.ne'
      have hLne : Real.log (R : ℝ) ≠ 0 := hlogR_pos.ne'
      field_simp [hHne, hLne]; ring
    have hdiv_Re : (10 ^ 16 : ℝ) / ε ^ 10 ≤ (R : ℝ) ^ (ε / 100) / Real.log (R : ℝ) := by
      rw [le_div_iff₀ hlogR_pos]; exact hR_eps_4
    have hcoef : (ε ^ 2 / 2000) * ((10 ^ 16 : ℝ) / ε ^ 10) = (5 * 10 ^ 12 : ℝ) / ε ^ 8 := by
      field_simp [hε_pos.ne']; ring
    calc (5 * 10 ^ 12 : ℝ) / ε ^ 8
        = (ε ^ 2 / 2000) * ((10 ^ 16 : ℝ) / ε ^ 10) := hcoef.symm
      _ ≤ (ε ^ 2 / 2000) * ((R : ℝ) ^ (ε / 100) / Real.log (R : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv_Re (by positivity)
      _ = ((2 * ε ^ 2 / 1000) * (H / Real.log (R : ℝ))) * ((R : ℝ) ^ (ε / 100) / (4 * H)) := hprod.symm
      _ ≤ (L : ℝ) * ξ_min := mul_le_mul hL_ge_H hξmin_ge (by positivity) (by positivity)
  -- Verify `hW_pos` and `harea_big` via `kill_at_prime_area_cond`!
  obtain ⟨hW_pos_cond, harea_big⟩ := kill_at_prime_area_cond hε_pos hε_le hδ_pos hδ_le_third hδ_ge rfl
    hξmin_pos (by positivity) hξmax_tiny hξ_small.2.2.1 hm_pos hD_ge_m hm_huge
    hL_ge2 hL_ge hL_ge_2m hL_le_D hL_le_200m hW_le_r hW_ge_r hW_le_Lm1 hL_ξmin_huge
  -- Apply `filtered_sheared_2d_contradiction_core`!
  refine filtered_sheared_2d_contradiction_core hs_pos hp hq_prime hq_inj hq_ne_p hσ he_pos
    ha0_pos hb0_pos hp_ndvd_a0 hp_ndvd_b0 hs_α hm_pos hD1_pos hL_ge2 hW_le_Lm1
    hC0_pos hratio_ge2 hB_pos hQ_ge2 hQ_lt_p hδ_pos hδ_lt1 hεw_pos hεw_lt_δ
    hpigeon hξ_small hW_pos_cond harea_big hα_cong ?_
  -- Verify `hcontra` via `kill_at_prime_contra_ineq`!
  dsimp only
  set W_pos : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)
  set W_neg : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)
  set W_all : ℝ := ∑ k : Fin s, Real.log (q_fn k : ℝ)
  set α_r : ℝ := (a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ)))
  have hWpos_le : W_pos ≤ H := by
    have hW_eq : W_pos = ∑ q ∈ Px, (x.factorization q : ℝ) * Real.log (q : ℝ) := by
      dsimp only [W_pos]
      refine Finset.sum_bij (fun k _ => q_fn k) ?_ ?_ ?_ ?_
      · intro k hk
        have hσ1 : σ_fn k = 1 := (Finset.mem_filter.mp hk).2
        by_contra hnotx; dsimp only [σ_fn] at hσ1; rw [if_neg hnotx] at hσ1; norm_num at hσ1
      · intro k₁ _ k₂ _ heq; exact hq_inj heq
      · intro q hq
        obtain ⟨k, hk⟩ := hq_surj q (Finset.mem_union_left Py hq)
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by dsimp only [σ_fn]; rw [if_pos (hk ▸ hq)]⟩, hk⟩
      · intro k hk
        have hkx : q_fn k ∈ Px := by
          have hσ1 : σ_fn k = 1 := (Finset.mem_filter.mp hk).2
          by_contra hnotx; dsimp only [σ_fn] at hσ1; rw [if_neg hnotx] at hσ1; norm_num at hσ1
        have hqy0 : y.factorization (q_fn k) = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            (hq_prime k).not_dvd_one
              (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hkx).1) hd)
        dsimp only [e_fn]; rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqy0, add_zero]
    rw [hW_eq]
    have hlogx_sum : Real.log (x : ℝ) = ∑ q ∈ x.primeFactors, (x.factorization q : ℝ) * Real.log (q : ℝ) :=
      log_eq_sum_factorization_mul_log hx
    have hsub : ∑ q ∈ Px, (x.factorization q : ℝ) * Real.log (q : ℝ) ≤
        ∑ q ∈ x.primeFactors, (x.factorization q : ℝ) * Real.log (q : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ =>
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le))
    linarith only [hsub, hlogx_sum, hx_le_H]
  have hWneg_le : W_neg ≤ H := by
    have hW_eq : W_neg = ∑ q ∈ Py, (y.factorization q : ℝ) * Real.log (q : ℝ) := by
      dsimp only [W_neg]
      refine Finset.sum_bij (fun k _ => q_fn k) ?_ ?_ ?_ ?_
      · intro k hk
        have hσm1 : σ_fn k = -1 := (Finset.mem_filter.mp hk).2
        have hnotx : q_fn k ∉ Px := fun hkx => by dsimp only [σ_fn] at hσm1; rw [if_pos hkx] at hσm1; norm_num at hσm1
        exact (Finset.mem_union.mp (hq_mem k)).resolve_left hnotx
      · intro k₁ _ k₂ _ heq; exact hq_inj heq
      · intro q hq
        obtain ⟨k, hk⟩ := hq_surj q (Finset.mem_union_right Px hq)
        have hnotx : q ∉ Px := fun hkx => Finset.disjoint_left.mp hdisj_Pxy hkx hq
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by dsimp only [σ_fn]; rw [if_neg (hk ▸ hnotx)]⟩, hk⟩
      · intro k hk
        have hσm1 : σ_fn k = -1 := (Finset.mem_filter.mp hk).2
        have hnotx : q_fn k ∉ Px := fun hkx => by dsimp only [σ_fn] at hσm1; rw [if_pos hkx] at hσm1; norm_num at hσm1
        have hky : q_fn k ∈ Py := (Finset.mem_union.mp (hq_mem k)).resolve_left hnotx
        have hqx0 : x.factorization (q_fn k) = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            (hq_prime k).not_dvd_one
              (hcop_xy ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hky).1))
        dsimp only [e_fn]; rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqx0, zero_add]
    rw [hW_eq]
    have hlogy_sum : Real.log (y : ℝ) = ∑ q ∈ y.primeFactors, (y.factorization q : ℝ) * Real.log (q : ℝ) :=
      log_eq_sum_factorization_mul_log hy
    have hsub : ∑ q ∈ Py, (y.factorization q : ℝ) * Real.log (q : ℝ) ≤
        ∑ q ∈ y.primeFactors, (y.factorization q : ℝ) * Real.log (q : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ =>
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le))
    linarith only [hsub, hlogy_sum, hy_le_H]
  have hWall_nn : 0 ≤ W_all :=
    Finset.sum_nonneg fun k _ => Real.log_nonneg (by exact_mod_cast (hq_prime k).one_lt.le)
  have hWall_le : W_all ≤ Real.log (R : ℝ) := by
    dsimp only [W_all]
    have hprod_pos : ∀ k : Fin s, (q_fn k : ℝ) ≠ 0 := fun k => (Nat.cast_pos.mpr (hq_prime k).pos).ne'
    rw [← Real.log_prod (fun k _ => hprod_pos k)]
    have hprod_le : ∏ k : Fin s, q_fn k ≤ R := by
      have heq : ∏ k : Fin s, q_fn k = ∏ q ∈ Pxy, q := by
        refine Finset.prod_bij (fun k _ => q_fn k) (fun k _ => hq_mem k)
          (fun k₁ _ k₂ _ heq => hq_inj heq) (fun q hq => by obtain ⟨k, hk⟩ := hq_surj q hq; exact ⟨k, Finset.mem_univ k, hk⟩)
          (fun _ _ => rfl)
      rw [heq]; exact hPxy_prod_le
    exact Real.log_le_log (Finset.prod_pos fun k _ => Nat.cast_pos.mpr (hq_prime k).pos)
      (by rw [← Nat.cast_prod]; exact_mod_cast hprod_le)
  have habs_logα : |Real.log α_r| ≤ K_hb * (R : ℝ) ^ (ε / 16) := by
    have hα_r_eq : α_r = (x : ℝ) / (y : ℝ) := by
      have hq_cast := congrArg (Rat.cast : ℚ → ℝ) hα_eq_xy
      push_cast at hq_cast
      have hsα_ne : (s_α : ℝ) ≠ 0 := by rcases hs_α with h | h <;> rw [h] <;> norm_num
      have h1 : (s_α : ℝ) * α_r = (s_α : ℝ) * ((x : ℝ) / (y : ℝ)) := by
        dsimp only [α_r]
        calc (s_α : ℝ) * ((a₀ : ℝ) / (b₀ : ℝ) * ∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ)))
            = (s_α : ℝ) * (a₀ : ℝ) / (b₀ : ℝ) * ∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ)) := by ring
          _ = (s_α : ℝ) * (x : ℝ) / (y : ℝ) := hq_cast
          _ = (s_α : ℝ) * ((x : ℝ) / (y : ℝ)) := by ring
      exact mul_left_cancel₀ hsα_ne h1
    rw [hα_r_eq, Real.log_div (by exact_mod_cast (by omega : x ≠ 0)) (by exact_mod_cast (by omega : y ≠ 0)), abs_le]
    constructor <;> linarith only [hx_le_H, hy_le_H, hgap_x, hgap_y]
  exact kill_at_prime_contra_ineq hε_pos hε_le hH_pos hK_hb hK_s hR_ge2 hR_log_big hR_eps_1 hH_big
    ha0_pos hb0_pos hm_pos hm_huge hD1_le hD1_ge hL_ge2 hL_ge_2m hL_le_m hL_le_200m hB_ge hlogp_ge
    rfl hγ_ge rfl (by positivity) hξmax_le hlog_a0b0_le hWpos_le hWneg_le hWall_nn hWall_le habs_logα hlogQ_lt

/-! ## Section 3: 주 정리 58.1–58.4 (`1/4` 전역 장벽 엄격 돌파!) -/

private lemma exists_thresh_log_rpow_le_2d (A α β : ℝ) (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → (Real.log R) ^ α * A ≤ R ^ β := by
  set δ : ℝ := β / (2 * α)
  have hδ : 0 < δ := by positivity
  set M : ℝ := max 1 (A / δ ^ α)
  set R₀ : ℝ := max 2 (M ^ (2 / β))
  refine ⟨R₀, le_max_left _ _, fun R hR => ?_⟩
  have hR2 : 2 ≤ R := le_trans (le_max_left _ _) hR
  have hR_pos : 0 < R := by linarith only [hR2]
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith only [hR2])
  have hlog_bd : Real.log R ≤ R ^ δ / δ := log_le_rpow_div_sub hδ hR_pos
  have hpow_bd : (Real.log R) ^ α ≤ R ^ (β / 2) / δ ^ α := by
    have h1 := Real.rpow_le_rpow hlogR_nn hlog_bd hα.le
    rw [Real.div_rpow (Real.rpow_nonneg hR_pos.le δ) hδ.le, ← Real.rpow_mul hR_pos.le] at h1
    have hda : δ * α = β / 2 := by dsimp only [δ]; field_simp [hα.ne']
    rwa [hda] at h1
  have hM_le : M ≤ R ^ (β / 2) := by
    have h1 : M ^ (2 / β) ≤ R := le_trans (le_max_right _ _) hR
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _) h1 (show (0 : ℝ) ≤ β / 2 by positivity)
    rw [← Real.rpow_mul hM_pos.le, show (2 / β) * (β / 2) = 1 by field_simp [hβ.ne'], Real.rpow_one] at h2
    exact h2
  have hA_le : A / δ ^ α ≤ R ^ (β / 2) := le_trans (le_max_right _ _) hM_le
  have hsplit : R ^ (β / 2) * R ^ (β / 2) = R ^ β := by rw [← Real.rpow_add hR_pos]; congr 1; ring
  calc (Real.log R) ^ α * A
      ≤ (R ^ (β / 2) / δ ^ α) * A := mul_le_mul_of_nonneg_right hpow_bd hA.le
    _ = R ^ (β / 2) * (A / δ ^ α) := by ring
    _ ≤ R ^ (β / 2) * R ^ (β / 2) := mul_le_mul_of_nonneg_left hA_le (by positivity)
    _ = R ^ β := hsplit

/-- **주 정리 58.1 (`unconditional_global_abc_beat_one_fourth_strict` — 전역 `1/4` 장벽 엄격 돌파!!)**:
임의의 $\varepsilon > 0$에 대해 상수 $C > 0$이 존재하여, 모든 서로소 양의 정수 $a + b = c$에 대해:
$$\log c \le C \cdot \operatorname{rad}(a b c)^{\frac{1 - \sqrt{2}/(3\sqrt{3})}{3} + \varepsilon}
  \qquad \Bigl(\frac{1 - \sqrt{2}/(3\sqrt{3})}{3} \approx 0.2426115 < \frac{1}{4}\Bigr).$$ -/
theorem unconditional_global_abc_beat_one_fourth_strict :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (c : ℝ) ≤ C * ((rad (a * b * c) : ℝ) ^ ((1 - Real.sqrt 2 / (3 * Real.sqrt 3)) / 3 + ε)) := by
  intro ε₀ hε₀
  set ε : ℝ := min ε₀ (1 / 10)
  have hε_pos : 0 < ε := lt_min hε₀ (by norm_num)
  have hε_le : ε ≤ 1 / 10 := min_le_right _ _
  have hε_le_0 : ε ≤ ε₀ := min_le_left _ _
  -- Collect shallow global tools:
  obtain ⟨K0, hK0_pos, hK0⟩ := unconditional_global_abc_exp_one_third (1 / 6) (by norm_num)
  obtain ⟨K_hb, hKhb1, hKhb_raw⟩ := unconditional_hyperbalanced_prime_power_reduction (ε := ε / 4) (by positivity)
  have hKhb : ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
      Real.log (c : ℝ) ≤ K_hb * (rad (a * b * c) : ℝ) ^ (ε / 4) ∨
      (Real.log (c : ℝ) - Real.log (a : ℝ) ≤ K_hb * (rad (a * b * c) : ℝ) ^ ((ε / 4) / 4) ∧
       Real.log (c : ℝ) - Real.log (b : ℝ) ≤ K_hb * (rad (a * b * c) : ℝ) ^ ((ε / 4) / 4)) := fun a b c ha hb hcop habc => by
    rcases hKhb_raw a b c ha hb hcop habc with h1 | ⟨h2, h3, _, _, _⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h2, h3⟩
  obtain ⟨K_s, hKs1, hKs⟩ := unconditional_smooth_part_abc_bound (ε := ε / 8) (by positivity)
  obtain ⟨T_eps3, _, hT3⟩ := exists_thresh_log_rpow_le_2d 1 1 (ε / 24) (by norm_num) (by norm_num) (by positivity)
  obtain ⟨T_eps4, _, hT4⟩ := exists_thresh_log_rpow_le_2d ((10 ^ 16 : ℝ) / ε ^ 10) 1 (ε / 100) (by positivity) (by norm_num) (by positivity)
  set C_eps2 : ℝ := (10 ^ 8 : ℝ) / ε ^ 2 * ((20000000 : ℝ) / ε ^ 3) ^ (8 / ε)
  set R0_real : ℝ :=
    max (max (max (K0 ^ 2 + 1) (Real.exp ((10 ^ 14 : ℝ) / ε ^ 6)))
             (((K_hb + K_s) * ((10 ^ 12 : ℝ) / ε ^ 8)) ^ (24 / ε)))
        (max (C_eps2 ^ (24 / ε)) (max T_eps3 T_eps4))
  set R0 : ℕ := max 2 (⌈R0_real⌉₊ + 1)
  set C_small : ℝ := K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2)
  set C_tot : ℝ := max C_small (max K_hb 1)
  have hC_ge1 : 1 ≤ C_tot := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C_tot, by linarith only [hC_ge1], ?_⟩
  intro a b c ha hb hcop habc
  set R : ℕ := rad (a * b * c)
  have hc1 : 1 ≤ c := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    exact le_trans hq0.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq0, dvd_mul_of_dvd_right hq0dvd (a * b), by positivity⟩)))
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR_r])
  change Real.log (c : ℝ) ≤ C_tot * ((R : ℝ) ^ (E2_const + ε₀))
  suffices hmain : Real.log (c : ℝ) ≤ C_tot * (R : ℝ) ^ (E2_const + ε) by
    have hmono : (R : ℝ) ^ (E2_const + ε) ≤ (R : ℝ) ^ (E2_const + ε₀) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hε_le_0])
    exact le_trans hmain (mul_le_mul_of_nonneg_left hmono (by linarith only [hC_ge1]))
  -- Case 0: Small radical `R ≤ R0`!
  by_cases hR_small : R ≤ R0
  · have h1 := hK0 a b c ha hb hcop habc
    have h13_eq : (1 : ℝ) / 3 + 1 / 6 = 1 / 2 := by norm_num
    rw [h13_eq] at h1
    have hRle2 : (R : ℝ) ^ ((1 : ℝ) / 2) ≤ (R0 : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow hR_pos.le (by exact_mod_cast hR_small) (by norm_num)
    have hRpow1 : (1 : ℝ) ≤ (R : ℝ) ^ (E2_const + ε) :=
      Real.one_le_rpow (by linarith only [hR_r]) (by linarith only [E2_const_pos, hε_pos])
    have hCsm : C_small ≤ C_tot := le_max_left _ _
    calc Real.log (c : ℝ) ≤ K0 * (R : ℝ) ^ ((1 : ℝ) / 2) := h1
      _ ≤ K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hRle2 hK0_pos.le
      _ = C_small * 1 := by dsimp only [C_small]; ring
      _ ≤ C_tot * (R : ℝ) ^ (E2_const + ε) := mul_le_mul hCsm hRpow1 (by norm_num) (by linarith only [hC_ge1])
  push Not at hR_small
  -- Extract all large-`R` threshold bounds!
  have hR_gt_real : R0_real < (R : ℝ) := by
    have h1 : (R0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_small
    have h2 : R0_real ≤ (⌈R0_real⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈R0_real⌉₊ : ℝ) + 1 ≤ (R0 : ℝ) := by exact_mod_cast le_max_right 2 (⌈R0_real⌉₊ + 1)
    linarith only [h1, h2, h3]
  have hR_log_big : (10 ^ 14 : ℝ) / ε ^ 6 ≤ Real.log (R : ℝ) := by
    have h1 : Real.exp ((10 ^ 14 : ℝ) / ε ^ 6) ≤ (R : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hR_gt_real.le
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hR_eps_1 : (K_hb + K_s) * ((10 ^ 12 : ℝ) / ε ^ 8) ≤ (R : ℝ) ^ (ε / 24) := by
    have h1 : ((K_hb + K_s) * ((10 ^ 12 : ℝ) / ε ^ 8)) ^ (24 / ε) ≤ (R : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR_gt_real.le
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ ε / 24 by positivity)
    rw [← Real.rpow_mul (by positivity), show (24 / ε) * (ε / 24) = 1 by field_simp [hε_pos.ne'], Real.rpow_one] at h2
    exact h2
  have hR_eps_2 : (10 ^ 8 : ℝ) / ε ^ 2 * ((20000000 : ℝ) / ε ^ 3) ^ (8 / ε) ≤ (R : ℝ) ^ (ε / 24) := by
    have h1 : C_eps2 ^ (24 / ε) ≤ (R : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR_gt_real.le
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ ε / 24 by positivity)
    rw [← Real.rpow_mul (by positivity), show (24 / ε) * (ε / 24) = 1 by field_simp [hε_pos.ne'], Real.rpow_one] at h2
    exact h2
  have hR_eps_3 : Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 24) := by
    have h1 := hT3 (R : ℝ) (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hR_gt_real.le)
    simpa only [Real.rpow_one, mul_one] using h1
  have hR_eps_4 : ((10 ^ 16 : ℝ) / ε ^ 10) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 100) := by
    have h1 := hT4 (R : ℝ) (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hR_gt_real.le)
    rw [Real.rpow_one, mul_comm] at h1; exact h1
  have hlogc_le_R : Real.log (c : ℝ) ≤ (R : ℝ) := by
    have h1 := hK0 a b c ha hb hcop habc
    have h13_eq : (1 : ℝ) / 3 + 1 / 6 = 1 / 2 := by norm_num
    rw [h13_eq] at h1
    have hK0_sq : K0 ^ 2 ≤ (R : ℝ) := by
      have hle : K0 ^ 2 + 1 ≤ R0_real := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
      linarith only [hle, hR_gt_real]
    have hK0_le : K0 ≤ (R : ℝ) ^ ((1 : ℝ) / 2) := by
      have hroot := Real.rpow_le_rpow (by positivity) hK0_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast K0 2, ← Real.rpow_mul hK0_pos.le] at hroot
      simpa only [show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] using hroot
    calc Real.log (c : ℝ) ≤ K0 * (R : ℝ) ^ ((1 : ℝ) / 2) := h1
      _ ≤ (R : ℝ) ^ ((1 : ℝ) / 2) * (R : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right hK0_le (by positivity)
      _ = (R : ℝ) := by rw [← Real.rpow_add hR_pos, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
  -- Case 1: Height-balance alternative!
  rcases hKhb a b c ha hb hcop habc with hhb_bd | ⟨hgap_a, hgap_b⟩
  · have hC : K_hb ≤ C_tot := le_trans (le_max_left _ _) (le_max_right _ _)
    have hr : (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ (E2_const + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [E2_const_pos, hε_pos])
    exact le_trans hhb_bd (mul_le_mul hC hr (by positivity) (by linarith only [hC_ge1]))
  by_contra hnot; push Not at hnot
  set H : ℝ := Real.log (c : ℝ)
  have hH_big : (R : ℝ) ^ (E2_const + ε) < H :=
    lt_of_le_of_lt (by
      have h1 := mul_le_mul_of_nonneg_right hC_ge1 (Real.rpow_nonneg hR_pos.le (E2_const + ε))
      linarith only [h1]) hnot
  have hH_pos : 0 < H := lt_trans (Real.rpow_pos_of_pos hR_pos _) hH_big
  have hgap_a' : H - Real.log (a : ℝ) ≤ K_hb * (R : ℝ) ^ (ε / 16) := by
    simpa only [show (ε / 4) / 4 = ε / 16 by ring] using hgap_a
  have hgap_b' : H - Real.log (b : ℝ) ≤ K_hb * (R : ℝ) ^ (ε / 16) := by
    simpa only [show (ε / 4) / 4 = ε / 16 by ring] using hgap_b
  have hgap_c' : H - Real.log (c : ℝ) ≤ K_hb * (R : ℝ) ^ (ε / 16) := by rw [sub_self]; positivity
  have hsmooth : ∑ q ∈ (a * b * c).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)),
      ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤ K_s * (R : ℝ) ^ (ε / 4) := by
    have h1 := hKs a b c ((R : ℝ) ^ (ε / 8)) ha hb hcop habc (by positivity)
    change ∑ q ∈ (a * b * c).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)),
        ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤
        K_s * (R : ℝ) ^ (ε / 8) * (R : ℝ) ^ (ε / 8) at h1
    have hadd : (R : ℝ) ^ (ε / 8) * (R : ℝ) ^ (ε / 8) = (R : ℝ) ^ (ε / 4) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    rw [mul_assoc K_s, hadd] at h1; exact h1
  set P_big : Finset ℕ := (a * b * c).primeFactors.filter (fun q : ℕ => (R : ℝ) ^ (ε / 8) < (q : ℝ))
  let γ_fn : ℕ → ℝ := fun q => (((a * b * c).factorization q : ℝ) * Real.log (q : ℝ)) / H
  set P_dom : Finset ℕ := P_big.filter (fun q => ε ^ 2 / 1000 ≤ γ_fn q)
  have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hPbig_card_le : (P_big.card : ℝ) ≤ 8 / ε := by
    have hprod : ∏ q ∈ P_big, q ≤ R :=
      Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
    have h1 := card_large_primes_le_2d hR_r (by positivity : (0 : ℝ) < ε / 8) hprod
      (fun q hq => (Finset.mem_filter.mp hq).2)
    rw [le_div_iff₀ hε_pos]; linarith only [h1]
  have hsum_Pbig_ge : 3 - ε / 100 ≤ ∑ q ∈ P_big, γ_fn q := by
    have hlog_abc : Real.log ((a * b * c : ℕ) : ℝ) = Real.log (a : ℝ) + Real.log (b : ℝ) + Real.log (c : ℝ) := by
      push_cast
      rw [Real.log_mul (mul_pos (by exact_mod_cast ha) (by exact_mod_cast hb)).ne' (by exact_mod_cast hc1 : (0 : ℝ) < (c : ℝ)).ne',
          Real.log_mul (by exact_mod_cast ha : (0 : ℝ) < (a : ℝ)).ne' (by exact_mod_cast hb : (0 : ℝ) < (b : ℝ)).ne']
    have hsum_all : Real.log ((a * b * c : ℕ) : ℝ) =
        (∑ q ∈ (a * b * c).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)),
          ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ P_big, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ)) := by
      rw [log_eq_sum_factorization_mul_log (Nat.mul_pos (Nat.mul_pos ha hb) hc1)]
      have hnot : P_big = (a * b * c).primeFactors.filter (fun q : ℕ => ¬ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)) := by
        ext q; simp only [P_big, Finset.mem_filter, not_le]
      rw [hnot, Finset.sum_filter_add_sum_filter_not]
    have hsum_Pbig_H : (3 - ε / 100) * H ≤ ∑ q ∈ P_big, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) := by
      have herr : 2 * K_hb * (R : ℝ) ^ (ε / 16) + K_s * (R : ℝ) ^ (ε / 4) ≤ (ε / 100) * H := by
        have h1 : (R : ℝ) ^ (ε / 16) ≤ (R : ℝ) ^ (ε / 4) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hε_pos])
        have h2 : 2 * K_hb + K_s ≤ (ε / 100) * ((K_hb + K_s) * ((10 ^ 12 : ℝ) / ε ^ 8)) := by
          have hsimp : (ε / 100) * ((K_hb + K_s) * ((10 ^ 12 : ℝ) / ε ^ 8)) = ((10 ^ 10 : ℝ) * (K_hb + K_s)) / ε ^ 7 := by
            field_simp [hε_pos.ne']; ring
          rw [hsimp, le_div_iff₀ (by positivity)]
          have : ε ^ 7 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le])
          nlinarith only [hKhb1, hKs1, this]
        have hadd : (R : ℝ) ^ (ε / 24) * (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ (E2_const + ε) := by
          rw [← Real.rpow_add hR_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [E2_const_pos, hε_pos])
        calc 2 * K_hb * (R : ℝ) ^ (ε / 16) + K_s * (R : ℝ) ^ (ε / 4)
            ≤ (2 * K_hb + K_s) * (R : ℝ) ^ (ε / 4) := by nlinarith only [h1, hKhb1]
          _ ≤ ((ε / 100) * (R : ℝ) ^ (ε / 24)) * (R : ℝ) ^ (ε / 4) :=
              mul_le_mul_of_nonneg_right (le_trans h2 (mul_le_mul_of_nonneg_left hR_eps_1 (by positivity))) (by positivity)
          _ = (ε / 100) * ((R : ℝ) ^ (ε / 24) * (R : ℝ) ^ (ε / 4)) := by ring
          _ ≤ (ε / 100) * (R : ℝ) ^ (E2_const + ε) := by gcongr
          _ ≤ (ε / 100) * H := by gcongr
      linarith only [hlog_abc, hsum_all, hgap_a', hgap_b', hsmooth, herr]
    have hdiv : ∑ q ∈ P_big, γ_fn q = (∑ q ∈ P_big, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ)) / H := by
      dsimp only [γ_fn]; rw [Finset.sum_div]
    rw [hdiv, le_div_iff₀ hH_pos]; exact hsum_Pbig_H
  have hsum_Pdom_ge : 3 - ε / 50 ≤ ∑ q ∈ P_dom, γ_fn q := by
    have hsplit : ∑ q ∈ P_big, γ_fn q =
        (∑ q ∈ P_dom, γ_fn q) + (∑ q ∈ P_big.filter (fun q => ¬ ε ^ 2 / 1000 ≤ γ_fn q), γ_fn q) :=
      (Finset.sum_filter_add_sum_filter_not P_big (fun q => ε ^ 2 / 1000 ≤ γ_fn q) γ_fn).symm
    have htail : ∑ q ∈ P_big.filter (fun q => ¬ ε ^ 2 / 1000 ≤ γ_fn q), γ_fn q ≤ ε / 100 := by
      calc _ ≤ ∑ _q ∈ P_big.filter (fun q => ¬ ε ^ 2 / 1000 ≤ γ_fn q), (ε ^ 2 / 1000) :=
            Finset.sum_le_sum fun q hq => le_of_lt (not_le.mp (Finset.mem_filter.mp hq).2)
        _ = ((P_big.filter (fun q => ¬ ε ^ 2 / 1000 ≤ γ_fn q)).card : ℝ) * (ε ^ 2 / 1000) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (P_big.card : ℝ) * (ε ^ 2 / 1000) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
        _ ≤ (8 / ε) * (ε ^ 2 / 1000) := mul_le_mul_of_nonneg_right hPbig_card_le (by positivity)
        _ = 8 * ε / 1000 := by field_simp [hε_pos.ne']
        _ ≤ ε / 100 := by linarith only [hε_pos]
    linarith only [hsum_Pbig_ge, hsplit, htail]
  -- Algebraic Pigeonhole using `inv_one_sub_c2_sqrt_ge`!
  have hexists_good : ∃ p ∈ P_dom,
      (1 - c2_const * Real.sqrt (γ_fn p) / (1 + ε / 10)) * (Real.log (p : ℝ) / Real.log (R : ℝ)) < E2_const + ε / 2 := by
    by_contra hnone; push Not at hnone
    have hsum_x_le : ∑ q ∈ P_dom, (Real.log (q : ℝ) / Real.log (R : ℝ)) ≤ 1 := by
      rw [← Finset.sum_div, div_le_one hlogR_pos]
      have hpos_q : ∀ q ∈ P_dom, (q : ℝ) ≠ 0 := fun q hq =>
        (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).pos).ne'
      rw [← Real.log_prod hpos_q]
      have hprod_le : ∏ q ∈ P_dom, q ≤ R :=
        Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
          (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      exact Real.log_le_log (Finset.prod_pos fun q hq =>
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).pos)
        (by rw [← Nat.cast_prod]; exact_mod_cast hprod_le)
    have hterm_ge : ∀ q ∈ P_dom,
        ((E2_const + ε / 2) / (1 + ε / 20)) * (γ_fn q / (1 - c2_const)) ≤ Real.log (q : ℝ) / Real.log (R : ℝ) := fun q hq => by
      have hq_pf : q ∈ (a * b * c).primeFactors := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
      have hγ_le1 : γ_fn q ≤ 1 := by
        dsimp only [γ_fn]; rw [div_le_one hH_pos]
        have hq_dvd : q ∣ a * b * c := Nat.dvd_of_mem_primeFactors hq_pf
        rcases hq_pr.dvd_mul.mp hq_dvd with hab_d | hc_d
        · rcases hq_pr.dvd_mul.mp hab_d with ha_d | hb_d
          · have hnb : ¬ q ∣ b := fun h => hq_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd ha_d h)
            have hnc : ¬ q ∣ c := fun h => hq_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd ha_d h)
            have heq : (a * b * c).factorization q = a.factorization q := by
              rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
              simp [Nat.factorization_eq_zero_of_not_dvd hnb, Nat.factorization_eq_zero_of_not_dvd hnc]
            rw [heq]
            have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hq_pr.pos) _)
              (by exact_mod_cast Nat.le_of_dvd ha (Nat.ordProj_dvd a q) : (q : ℝ) ^ a.factorization q ≤ (a : ℝ))
            rw [Real.log_pow] at h1
            exact le_trans h1 (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (by omega : a ≤ c)))
          · have hna : ¬ q ∣ a := fun h => hq_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd h hb_d)
            have hnc : ¬ q ∣ c := fun h => hq_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hb_d h)
            have heq : (a * b * c).factorization q = b.factorization q := by
              rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
              simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnc]
            rw [heq]
            have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hq_pr.pos) _)
              (by exact_mod_cast Nat.le_of_dvd hb (Nat.ordProj_dvd b q) : (q : ℝ) ^ b.factorization q ≤ (b : ℝ))
            rw [Real.log_pow] at h1
            exact le_trans h1 (Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c)))
        · have hna : ¬ q ∣ a := fun h => hq_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hc_d)
          have hnb : ¬ q ∣ b := fun h => hq_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hc_d)
          have heq : (a * b * c).factorization q = c.factorization q := by
            rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
            simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnb]
          rw [heq]
          have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hq_pr.pos) _)
            (by exact_mod_cast Nat.le_of_dvd hc1 (Nat.ordProj_dvd c q) : (q : ℝ) ^ c.factorization q ≤ (c : ℝ))
          rwa [Real.log_pow] at h1
      have hγ_nn : 0 ≤ γ_fn q := by
        dsimp only [γ_fn]; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast hq_pr.one_lt.le))) hH_pos.le
      set θ : ℝ := c2_const * Real.sqrt (γ_fn q)
      have hθ_nn : 0 ≤ θ := mul_nonneg c2_const_pos.le (Real.sqrt_nonneg _)
      have hθ_le : θ ≤ 1 / 3 := by
        have hs1 : Real.sqrt (γ_fn q) ≤ 1 := by
          have := Real.sqrt_le_sqrt hγ_le1; rwa [Real.sqrt_one] at this
        have hc := c2_const_lt_third
        nlinarith only [hs1, hc, c2_const_pos, Real.sqrt_nonneg (γ_fn q)]
      have hfactor_le : 1 - θ / (1 + ε / 10) ≤ (1 + ε / 20) * (1 - θ) := by
        have hden : 0 < 1 + ε / 10 := by linarith only [hε_pos]
        have h1 : θ - θ / (1 + ε / 10) = θ * (ε / 10) / (1 + ε / 10) := by field_simp [hden.ne']; ring
        have h2 : θ * (ε / 10) / (1 + ε / 10) ≤ (ε / 20) * (1 - θ) := by
          rw [div_le_iff₀ hden]
          have hmul_nn : 0 ≤ (1 - θ) * (ε * (ε / 10)) := mul_nonneg (by linarith only [hθ_le]) (by positivity)
          nlinarith only [hθ_nn, hθ_le, hε_pos, hε_le, hmul_nn]
        linarith only [h1, h2]
      have hpos1 : 0 < 1 - θ / (1 + ε / 10) := by
        have : θ / (1 + ε / 10) ≤ 1 / 3 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hθ_le, hε_pos]
        linarith only [this]
      have hxq_ge : (E2_const + ε / 2) / ((1 + ε / 20) * (1 - θ)) ≤ Real.log (q : ℝ) / Real.log (R : ℝ) := by
        have h1 : (E2_const + ε / 2) / (1 - θ / (1 + ε / 10)) ≤ Real.log (q : ℝ) / Real.log (R : ℝ) :=
          (div_le_iff₀' hpos1).mpr (hnone q hq)
        have h2 : (E2_const + ε / 2) / ((1 + ε / 20) * (1 - θ)) ≤ (E2_const + ε / 2) / (1 - θ / (1 + ε / 10)) :=
          div_le_div_of_nonneg_left (by linarith only [E2_const_pos, hε_pos]) hpos1 hfactor_le
        exact le_trans h2 h1
      have hmiracle := inv_one_sub_c2_sqrt_ge hγ_nn hγ_le1
      have hcomb : ((E2_const + ε / 2) / (1 + ε / 20)) * (γ_fn q / (1 - c2_const)) ≤
          (E2_const + ε / 2) / ((1 + ε / 20) * (1 - θ)) := by
        rw [show (E2_const + ε / 2) / ((1 + ε / 20) * (1 - θ)) =
            ((E2_const + ε / 2) / (1 + ε / 20)) * (1 / (1 - θ)) by
              field_simp [(by positivity : (1 + ε / 20 : ℝ) ≠ 0), (by linarith only [hθ_le] : (1 - θ : ℝ) ≠ 0)]]
        exact mul_le_mul_of_nonneg_left hmiracle (by have := E2_const_pos; positivity)
      exact le_trans hcomb hxq_ge
    have hsum_ge : ((E2_const + ε / 2) / (1 + ε / 20)) * ((3 - ε / 50) / (1 - c2_const)) ≤
        ∑ q ∈ P_dom, (Real.log (q : ℝ) / Real.log (R : ℝ)) := by
      have h1mc : 0 < 1 - c2_const := by linarith only [c2_const_lt_third]
      calc ((E2_const + ε / 2) / (1 + ε / 20)) * ((3 - ε / 50) / (1 - c2_const))
          ≤ ((E2_const + ε / 2) / (1 + ε / 20)) * ((∑ q ∈ P_dom, γ_fn q) / (1 - c2_const)) := by
            have := E2_const_pos; gcongr
        _ = ∑ q ∈ P_dom, ((E2_const + ε / 2) / (1 + ε / 20)) * (γ_fn q / (1 - c2_const)) := by
            rw [Finset.sum_div, Finset.mul_sum]
        _ ≤ ∑ q ∈ P_dom, (Real.log (q : ℝ) / Real.log (R : ℝ)) := Finset.sum_le_sum hterm_ge
    have hgt1 : 1 < ((E2_const + ε / 2) / (1 + ε / 20)) * ((3 - ε / 50) / (1 - c2_const)) := by
      have h3E : 1 - c2_const = 3 * E2_const := by rw [E2_const_eq]; ring
      rw [h3E, _root_.div_mul_div_comm, one_lt_div (by have := E2_const_pos; positivity)]
      have hE_lt : E2_const < 1 / 4 := lt_trans E2_const_lt_243 (by norm_num)
      nlinarith only [hε_pos, hε_le, E2_const_pos, hE_lt]
    linarith only [hgt1, hsum_ge, hsum_x_le]
  -- Dispatch the good prime `p ∈ P_dom` to whichever of `a, b, c` it divides!
  obtain ⟨p, hp_dom, hp_good⟩ := hexists_good
  rcases Finset.mem_filter.mp hp_dom with ⟨hp_big_mem, hγ_p_ge⟩
  rcases Finset.mem_filter.mp hp_big_mem with ⟨hp_abc_pf, hp_big⟩
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_abc_pf
  have hp_dvd : p ∣ a * b * c := Nat.dvd_of_mem_primeFactors hp_abc_pf
  have hloga_le : Real.log (a : ℝ) ≤ H := Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (by omega : a ≤ c))
  have hlogb_le : Real.log (b : ℝ) ≤ H := Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c))
  rcases hp_pr.dvd_mul.mp hp_dvd with hab_d | hc_d
  · rcases hp_pr.dvd_mul.mp hab_d with ha_d | hb_d
    · have hnb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd ha_d h)
      have hnc : ¬ p ∣ c := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd ha_d h)
      have hfac_eq : (a * b * c).factorization p = a.factorization p := by
        rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hnb, Nat.factorization_eq_zero_of_not_dvd hnc]
      have hγ_eq : γ_fn p = ((a.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_fn]; rw [hfac_eq]
      rw [hγ_eq] at hγ_p_ge hp_good
      have hmul_eq : c * b * a = a * b * c := by ring
      exact beat_one_fourth_strict_kill_at_prime hc1 hb ha hcop_bc.symm hcop_ac.symm hcop.symm
        (Or.inr (by omega)) (by rw [hmul_eq]) hε_pos hε_le hH_pos hKhb1 hKs1
        (le_refl _) hlogb_le hloga_le hgap_c' hgap_b' (by rwa [hmul_eq])
        (Nat.mem_primeFactors.mpr ⟨hp_pr, ha_d, by omega⟩) hp_big hγ_p_ge hp_good hH_big
        hR_r hR_log_big hR_eps_1 hR_eps_2 hR_eps_3 hR_eps_4 hlogc_le_R
    · have hna : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd h hb_d)
      have hnc : ¬ p ∣ c := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hb_d h)
      have hfac_eq : (a * b * c).factorization p = b.factorization p := by
        rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnc]
      have hγ_eq : γ_fn p = ((b.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_fn]; rw [hfac_eq]
      rw [hγ_eq] at hγ_p_ge hp_good
      have hmul_eq : c * a * b = a * b * c := by ring
      exact beat_one_fourth_strict_kill_at_prime hc1 ha hb hcop_ac.symm hcop_bc.symm hcop
        (Or.inr (by omega)) (by rw [hmul_eq]) hε_pos hε_le hH_pos hKhb1 hKs1
        (le_refl _) hloga_le hlogb_le hgap_c' hgap_a' (by rwa [hmul_eq])
        (Nat.mem_primeFactors.mpr ⟨hp_pr, hb_d, by omega⟩) hp_big hγ_p_ge hp_good hH_big
        hR_r hR_log_big hR_eps_1 hR_eps_2 hR_eps_3 hR_eps_4 hlogc_le_R
  · have hna : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hc_d)
    have hnb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hc_d)
    have hfac_eq : (a * b * c).factorization p = c.factorization p := by
      rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
      simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnb]
    have hγ_eq : γ_fn p = ((c.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_fn]; rw [hfac_eq]
    rw [hγ_eq] at hγ_p_ge hp_good
    exact beat_one_fourth_strict_kill_at_prime ha hb hc1 hcop hcop_ac hcop_bc
      (Or.inl habc) rfl hε_pos hε_le hH_pos hKhb1 hKs1
      hloga_le hlogb_le (le_refl _) hgap_a' hgap_b' hsmooth
      (Nat.mem_primeFactors.mpr ⟨hp_pr, hc_d, by omega⟩) hp_big hγ_p_ge hp_good hH_big
      hR_r hR_log_big hR_eps_1 hR_eps_2 hR_eps_3 hR_eps_4 hlogc_le_R

/-- **주 정리 58.2 (`unconditional_global_abc_strict_below_one_fourth` — 명시적 `< 1/4` 전역 `abc` 상계 `R^(243/1000)`)**:
$$\exists C > 0,\quad \forall a + b = c \text{ (coprime)},\quad
  \log c \le C \cdot \operatorname{rad}(a b c)^{\frac{243}{1000}} \qquad \Bigl(0.243 < \frac{1}{4}\Bigr).$$ -/
theorem unconditional_global_abc_strict_below_one_fourth :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (c : ℝ) ≤ C * ((rad (a * b * c) : ℝ) ^ ((243 : ℝ) / 1000)) := by
  have hε_pos : 0 < (243 : ℝ) / 1000 - E2_const := by linarith only [E2_const_lt_243]
  obtain ⟨C, hC_pos, hC⟩ := unconditional_global_abc_beat_one_fourth_strict ((243 : ℝ) / 1000 - E2_const) hε_pos
  refine ⟨C, hC_pos, fun a b c ha hb hcop habc => ?_⟩
  have h := hC a b c ha hb hcop habc
  have hexp : (1 - Real.sqrt 2 / (3 * Real.sqrt 3)) / 3 + ((243 : ℝ) / 1000 - E2_const) = (243 : ℝ) / 1000 := by
    dsimp only [E2_const]; ring
  rwa [hexp] at h

/-- **주 정리 58.3 (`unconditional_global_frey_szpiro_beat_one_fourth_strict` — Frey–Szpiro 전역 엄격 `< 1/4` 돌파!!)**: -/
theorem unconditional_global_frey_szpiro_beat_one_fourth_strict :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) ≤
          C * ((rad (freyCurve a b).Δ.natAbs : ℝ) ^ ((1 - Real.sqrt 2 / (3 * Real.sqrt 3)) / 3 + ε)) := by
  intro ε hε
  obtain ⟨C0, hC0_pos, hC0⟩ := unconditional_global_abc_beat_one_fourth_strict ε hε
  refine ⟨6 * C0 + 14, by positivity, ?_⟩
  intro a b c ha hb hcop habc
  have hmain := hC0 a b c ha hb hcop habc
  rw [freyCurve_rad_Δ_eq ha hb hcop habc]
  set R : ℕ := rad (a * b * c)
  have hc1 : 1 ≤ c := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    exact le_trans hq0.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq0, dvd_mul_of_dvd_right hq0dvd (a * b), by positivity⟩)))
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hΔ_le : ((freyCurve a b).Δ.natAbs : ℝ) ≤ 16 * (c : ℝ) ^ (6 : ℕ) := by
    have hΔ_eq : (freyCurve a b).Δ.natAbs = 16 * (a * b * c) ^ 2 := by
      rw [freyCurve_Δ habc]
      rw [show (16 * ((a : ℤ) * (b : ℤ) * (c : ℤ)) ^ 2) = ((16 * (a * b * c) ^ 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    rw [hΔ_eq]; push_cast
    have ha_le : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : a ≤ c)
    have hb_le : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : b ≤ c)
    have h1 : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ (c : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul ha_le hb_le (Nat.cast_nonneg b) (Nat.cast_nonneg c)) (Nat.cast_nonneg c)
      linarith only [this, show (c : ℝ) * (c : ℝ) * (c : ℝ) = (c : ℝ) ^ 3 by ring]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith only [h2, show ((c : ℝ) ^ 3) ^ 2 = (c : ℝ) ^ 6 by ring]
  have hc4_le : (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) ≤ 110592 * (c : ℝ) ^ (6 : ℕ) := by
    have hc4_eq : (freyCurve a b).c₄.natAbs = 16 * (a ^ 2 + a * b + b ^ 2) := by
      rw [freyCurve_c4]
      rw [show (16 * ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2)) = ((16 * (a ^ 2 + a * b + b ^ 2) : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    rw [hc4_eq]; push_cast
    have ha_le : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : a ≤ c)
    have hb_le : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : b ≤ c)
    have h1 : (a : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg a) ha_le 2
    have h2 : (b : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg b) hb_le 2
    have h3 : (a : ℝ) * (b : ℝ) ≤ (c : ℝ) ^ 2 := by
      have := mul_le_mul ha_le hb_le (Nat.cast_nonneg b) (Nat.cast_nonneg c)
      linarith only [this, show (c : ℝ) * (c : ℝ) = (c : ℝ) ^ 2 by ring]
    have hbase : 16 * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) ≤ 48 * (c : ℝ) ^ 2 := by linarith only [h1, h2, h3]
    have h4 := pow_le_pow_left₀ (by positivity) hbase 3
    linarith only [h4, show (48 * (c : ℝ) ^ 2) ^ 3 = 110592 * (c : ℝ) ^ 6 by ring]
  have hmax_le : max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) ≤
      110592 * (c : ℝ) ^ (6 : ℕ) := by
    refine max_le ?_ hc4_le
    have hnn : (0 : ℝ) ≤ (c : ℝ) ^ (6 : ℕ) := by positivity
    linarith only [hΔ_le, hnn]
  have hmax_pos : 0 < max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [freyCurve_Δ habc]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by positivity))
  have hlog_max := Real.log_le_log hmax_pos hmax_le
  rw [Real.log_mul (by norm_num) (pow_pos (by exact_mod_cast (by omega : 0 < c)) 6).ne',
      Real.log_pow, Nat.cast_ofNat] at hlog_max
  have hlog110k : Real.log (110592 : ℝ) ≤ 14 := by
    have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
    have h14 : (110592 : ℝ) ≤ Real.exp 14 := by
      calc (110592 : ℝ) ≤ (2.7 : ℝ) ^ 14 := by norm_num
        _ ≤ (Real.exp 1) ^ 14 := pow_le_pow_left₀ (by norm_num) he27 14
        _ = Real.exp 14 := by rw [← Real.exp_natCast_mul]; norm_num
    have := Real.log_le_log (by norm_num) h14; rwa [Real.log_exp] at this
  have hR1 : (1 : ℝ) ≤ (R : ℝ) ^ ((1 - Real.sqrt 2 / (3 * Real.sqrt 3)) / 3 + ε) :=
    Real.one_le_rpow (by linarith only [hR_r]) (by change 0 ≤ E2_const + ε; linarith only [E2_const_pos, hε])
  dsimp only [R] at hR1
  linarith only [hlog_max, hlog110k, hmain, hR1]

/-- **주 정리 58.4 (`unconditional_global_frey_szpiro_strict_below_one_fourth` — 명시적 `< 1/4` Frey–Szpiro 상계 `R^(243/1000)`)**: -/
theorem unconditional_global_frey_szpiro_strict_below_one_fourth :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) ≤
          C * ((rad (freyCurve a b).Δ.natAbs : ℝ) ^ ((243 : ℝ) / 1000)) := by
  have hε_pos : 0 < (243 : ℝ) / 1000 - E2_const := by linarith only [E2_const_lt_243]
  obtain ⟨C, hC_pos, hC⟩ := unconditional_global_frey_szpiro_beat_one_fourth_strict ((243 : ℝ) / 1000 - E2_const) hε_pos
  refine ⟨C, hC_pos, fun a b c ha hb hcop habc => ?_⟩
  have h := hC a b c ha hb hcop habc
  have hexp : (1 - Real.sqrt 2 / (3 * Real.sqrt 3)) / 3 + ((243 : ℝ) / 1000 - E2_const) = (243 : ℝ) / 1000 := by
    dsimp only [E2_const]; ring
  rwa [hexp] at h

end BeatOneFourthStrict

end AbcResearch
