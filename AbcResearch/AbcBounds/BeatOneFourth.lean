import Mathlib
import AbcResearch.AbcBounds.BeatOneThird
import AbcResearch.Slab.ShearedFilterEngine

/-!
# 모듈 56: `1/4 + ε` 전역 장벽 격파 — $\forall \varepsilon > 0,\ \log c \le C_\varepsilon \cdot R^{\frac{1}{4} + \varepsilon}$ (`BeatOneFourth`)

이 모듈은 모듈 55 (`ShearedFilterEngine`, 직사각 비대칭 필터 전단 행렬식 + 다중-소수 비둘기집 엔진)와
기존 높이 균형 / 평활부 상계(`abc_archimedean_height_balance`, `smooth_part_abc_bound`)를 결합하여,
**전역 `abc` 상계의 지수를 `1/3`에서 단숨에 `1/4 + ε`까지 끌어내리는** 다음 두 주 정리를
`sorry` / `admit` / 커스텀 `axiom` 0개로 완벽히 형식 증명한다!

## 주 정리 (`sorry` 0개, 표준 공리만 사용)
1. **`unconditional_global_abc_beat_one_fourth`**:
   $$\forall \varepsilon > 0,\quad \exists C > 0,\quad \forall a + b = c \text{ (coprime)},\quad
     \log c \le C \cdot \operatorname{rad}(a b c)^{\frac{1}{4} + \varepsilon}.$$
2. **`unconditional_global_frey_szpiro_beat_one_fourth`**:
   $$\forall \varepsilon > 0,\quad \exists C > 0,\quad \forall a + b = c \text{ (coprime)},\quad
     \log \max\!\bigl(|\Delta(E_{a,b})|,\, |c_4(E_{a,b})|^3\bigr)
       \le C \cdot \operatorname{rad}(\Delta(E_{a,b}))^{\frac{1}{4} + \varepsilon}.$$
-/

namespace AbcResearch

open Nat Finset Matrix
open scoped Classical

section BeatOneFourth

/-! ## Section 1: 직사각 필터 전단 행렬식 핵심 모순 엔진 (`filtered_sheared_contradiction_core`) -/

/-- 이항계수 초등 상계: `choose n k ≤ 2 ^ n`. -/
private lemma choose_le_two_pow' (n k : ℕ) : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := by
  have h1 : n.choose k ≤ 2 ^ n := by
    calc n.choose k ≤ ∑ j ∈ Finset.range (n + 1), n.choose j := by
          by_cases hkn : k ≤ n
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
      _ = 2 ^ n := Nat.sum_range_choose n
  exact_mod_cast h1

set_option maxHeartbeats 800000 in
/-- **보조 정리 56.1 (`filtered_sheared_contradiction_core`)**:
다중 소수 `q : Fin s → ℕ`, 부호 `σ k ∈ {-1, 1}`, 지수 `e k ≥ 1`과
비둘기집·필터 조건 및 행렬식 대수적 부등식이 성립하면 `False`가 도출된다! -/
private lemma filtered_sheared_contradiction_core
    {p s m K₁ L U_max B Q a₀ b₀ : ℕ} {s_α : ℤ} {δ : ℝ}
    {q e : Fin s → ℕ} {σ : Fin s → ℤ}
    (hs : 1 ≤ s) (hp : p.Prime)
    (hq_prime : ∀ k, (q k).Prime) (hq_inj : Function.Injective q) (hq_ne_p : ∀ k, q k ≠ p)
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (he_pos : ∀ k, 1 ≤ e k)
    (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀) (hp_a0 : ¬ p ∣ a₀) (hp_b0 : ¬ p ∣ b₀)
    (hs_α : s_α = 1 ∨ s_α = -1)
    (hm : 1 ≤ m) (hK1 : 1 ≤ K₁) (hL : 1 ≤ L)
    (hU_pos : 1 ≤ U_max) (hB_pos : 1 ≤ B) (hQ_ge2 : 2 ≤ Q) (hQ_lt_p : Q < p)
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    (hpigeon : (p - 1) * B ^ (s - 1) < U_max * ((Q - Q / 2 + 1) / 2))
    (hξ_small : 2 * ((U_max : ℝ) / (e ⟨0, hs⟩ : ℝ)) < δ)
    (hL_card : ((m + 2 * K₁ : ℕ) : ℝ) ≤ (δ - 2 * ((U_max : ℝ) / (e ⟨0, hs⟩ : ℝ))) * (L : ℝ) - 1)
    (hα_cong : QValGe p m
      ((s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ))) - 1))
    (hcontra :
      let N : ℕ := m + 2 * K₁
      let ξ_max : ℝ := (U_max : ℝ) / (e ⟨0, hs⟩ : ℝ)
      let W_B : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ k = -1), (e k : ℝ) * Real.log (q k : ℝ)
      let W_all : ℝ := ∑ k : Fin s, Real.log (q k : ℝ)
      let α_r : ℝ := (a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q k : ℝ) ^ (σ k * (e k : ℤ)))
      (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * (L : ℝ) * Real.log 2 +
      (K₁ : ℝ) * ((ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        δ * W_B + δ * |Real.log α_r| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        (2 * (L : ℝ) / (B : ℝ) + 1) * W_all + (L : ℝ) * Real.log (Q : ℝ)) <
      (K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ)) :
    False := by
  set k0 : Fin s := ⟨0, hs⟩
  set K₀ : ℕ := m + K₁
  set N : ℕ := K₀ + K₁
  have hN_eq : N = m + 2 * K₁ := by dsimp only [N, K₀]; omega
  -- Step 1: Construct multi-prime auxiliary `β` via Theorem 55.4!
  obtain ⟨v, d₁, d₂, hd1_lo, hd1_hi, hd2_lo, hd2_hi, hv0_ge1, hv0_lt, hbuck_bd,
      hβ_ne0, hβ_ne1, hβ0, hβinv0, hβ1⟩ :=
    exists_multi_prime_auxiliary_beta hs hp hq_prime hq_inj hq_ne_p hσ he_pos
      hU_pos hB_pos hQ_ge2 hQ_lt_p hpigeon
  set α : ℚ := (s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ)))
  set β : ℚ := (∏ k : Fin s, (q k : ℚ) ^ (σ k * v k)) * (d₁ : ℚ) / (d₂ : ℚ)
  have hd1_pos : 0 < d₁ := by omega
  have hd2_pos : 0 < d₂ := by omega
  have hq_ne0 : ∀ k : Fin s, (q k : ℚ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (hq_prime k).ne_zero
  have ha0_ne0 : (a₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0_ne0 : (b₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsα_ne0 : (s_α : ℚ) ≠ 0 := by rcases hs_α with rfl | rfl <;> norm_num
  have hα_ne0 : α ≠ 0 := by
    dsimp only [α]
    refine mul_ne_zero (div_ne_zero (mul_ne_zero hsα_ne0 ha0_ne0) hb0_ne0) ?_
    exact Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hq_ne0 k)
  -- `QValGe p 0 α` and `QValGe p 0 α⁻¹`:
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
    have h1 := QValGe_mul hp (QValGe_int p hp s_α) (QValGe_nat p hp a₀)
    have hb0_inv : QValGe p 0 (b₀ : ℚ)⁻¹ := ⟨1, b₀, hp_b0, by omega, by simp⟩
    have h2 := QValGe_mul hp h1 hb0_inv
    have h3 := QValGe_mul hp h2 (hQ0_prod (fun k => σ k * (e k : ℤ)))
    simpa using h3
  have hαinv0 : QValGe p 0 α⁻¹ := by
    have hinv_eq : α⁻¹ = (s_α : ℚ) * (b₀ : ℚ) * (a₀ : ℚ)⁻¹ * (∏ k : Fin s, (q k : ℚ) ^ (-(σ k * (e k : ℤ)))) := by
      dsimp only [α]
      have hsα_inv : (s_α : ℚ)⁻¹ = (s_α : ℚ) := by rcases hs_α with rfl | rfl <;> norm_num
      rw [mul_inv, inv_div, div_eq_mul_inv, mul_inv, hsα_inv, ← Finset.prod_inv_distrib]
      have hneg : ∏ k : Fin s, ((q k : ℚ) ^ (σ k * (e k : ℤ)))⁻¹ =
          ∏ k : Fin s, (q k : ℚ) ^ (-(σ k * (e k : ℤ))) :=
        Finset.prod_congr rfl fun k _ => (_root_.zpow_neg _ _).symm
      rw [hneg]; ring
    rw [hinv_eq]
    have h1 := QValGe_mul hp (QValGe_int p hp s_α) (QValGe_nat p hp b₀)
    have ha0_inv : QValGe p 0 (a₀ : ℚ)⁻¹ := ⟨1, a₀, hp_a0, by omega, by simp⟩
    have h2 := QValGe_mul hp h1 ha0_inv
    have h3 := QValGe_mul hp h2 (hQ0_prod (fun k => -(σ k * (e k : ℤ))))
    simpa using h3
  -- Step 2: Set slope `ξ := v 0 / e 0`, shear `i j := -⌊ξ * j⌋`, filter sets `S` and `S'`!
  set ξ : ℝ := (v k0 : ℝ) / (e k0 : ℝ)
  set ξ_max : ℝ := (U_max : ℝ) / (e k0 : ℝ)
  have he0_rpos : (0 : ℝ) < (e k0 : ℝ) := by exact_mod_cast (he_pos k0)
  have hv0_pos : (0 : ℤ) < v k0 := by dsimp only [k0]; omega
  have hξ_pos : 0 < ξ := div_pos (by exact_mod_cast hv0_pos) he0_rpos
  have hξ_le_max : ξ ≤ ξ_max :=
    div_le_div_of_nonneg_right (by exact_mod_cast hv0_lt.le) he0_rpos.le
  have h2ξ_lt_δ : 2 * ξ < δ := lt_of_le_of_lt (by linarith only [hξ_le_max]) hξ_small
  let i : ℕ → ℤ := fun j => -⌊ξ * (j : ℝ)⌋
  set S : Finset ℕ := (Finset.range (L + 1)).filter (fun j => ξ * (j : ℝ) - (⌊ξ * (j : ℝ)⌋ : ℝ) ≤ δ)
  set S' : Finset ℕ := (Finset.range L).filter (fun j => ξ * (j : ℝ) - (⌊ξ * (j : ℝ)⌋ : ℝ) < δ - ξ)
  have hS'_sub : ∀ j ∈ S', j ∈ S := fun j hj => by
    rcases Finset.mem_filter.mp hj with ⟨hjL, hfrac⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hjL; omega), by linarith only [hfrac, hξ_pos]⟩
  have hS'_const_and_succ : ∀ j ∈ S', i (j + 1) = i j ∧ j + 1 ∈ S := fun j hj => by
    rcases Finset.mem_filter.mp hj with ⟨hjL, hfrac⟩
    have hjL' : j < L := Finset.mem_range.mp hjL
    have hfl_eq : ⌊ξ * ((j + 1 : ℕ) : ℝ)⌋ = ⌊ξ * (j : ℝ)⌋ := by
      rw [Int.floor_eq_iff]
      have h1 : (⌊ξ * (j : ℝ)⌋ : ℝ) ≤ ξ * (j : ℝ) := Int.floor_le _
      have hcast : ξ * ((j + 1 : ℕ) : ℝ) = ξ * (j : ℝ) + ξ := by push_cast; ring
      rw [hcast]
      exact ⟨by linarith only [h1, hξ_pos], by linarith only [hfrac, hδ_lt1]⟩
    refine ⟨by dsimp only [i]; rw [hfl_eq], Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    rw [hfl_eq]
    have hcast : ξ * ((j + 1 : ℕ) : ℝ) = ξ * (j : ℝ) + ξ := by push_cast; ring
    rw [hcast]; linarith only [hfrac]
  have hS'_card : N ≤ S'.card := by
    have hcard_r := card_filtered_frac_ge hξ_pos (by linarith only [h2ξ_lt_δ] : ξ < δ - ξ)
      (by linarith only [hδ_lt1, hξ_pos] : δ - ξ < 1) L
    have hle : (N : ℝ) ≤ (S'.card : ℝ) := by
      have h1 : (δ - 2 * ξ_max) * (L : ℝ) - 1 ≤ (δ - ξ - ξ) * (L : ℝ) - 1 := by
        have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        have h2 : δ - 2 * ξ_max ≤ δ - ξ - ξ := by linarith only [hξ_le_max]
        linarith only [mul_le_mul_of_nonneg_right h2 hL_nn]
      rw [hN_eq]
      exact le_trans hL_card (le_trans h1 hcard_r)
    exact_mod_cast hle
  -- Step 3: Extract nonzero `N × N` minor `T : Fin N → ℕ` with `range T ⊆ S`!
  obtain ⟨T, _hT_inj, hT_mem, hM_det_ne⟩ :=
    exists_nonzero_minor_filtered_sheared hα_ne0 hβ_ne0 hβ_ne1 hS'_sub
      (fun j hj => (hS'_const_and_succ j hj).2)
      (fun j hj => (hS'_const_and_succ j hj).1) hS'_card
  -- Step 4: Exact `p`-adic valuation lower bound `v_p(det M_T) ≥ K₁ * m`!
  set M := rectShearedMatrix K₀ K₁ α β i T
  have hM_qval : QValGe p (K₁ * m) M.det :=
    det_rect_sheared_padic_val_ge hp (by dsimp only [K₀]; omega) hα_ne0 hα0 hαinv0 hα_cong hβ0 hβ1
  -- Step 5: Clear denominators of the bottom `K₁` rows by a SINGLE integer `D` with `p ∤ D`!
  set posS := Finset.univ.filter (fun k : Fin s => σ k = 1)
  set negS := Finset.univ.filter (fun k : Fin s => σ k = -1)
  have hdisj_pn : Disjoint posS negS := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_filter.mp hk2).2; omega
  have hunion_pn : posS ∪ negS = Finset.univ := by
    ext k; dsimp only [posS, negS]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hσ k
  set E_a0 : ℕ := ⌈ξ * (L : ℝ)⌉₊
  set E_pos : ℕ := ⌈(L : ℝ) / (B : ℝ)⌉₊
  let E_neg : Fin s → ℕ := fun k => ⌈δ * (e k : ℝ) + (L : ℝ) / (B : ℝ)⌉₊
  set D : ℕ := a₀ ^ E_a0 * (∏ k ∈ posS, (q k) ^ E_pos) * (∏ k ∈ negS, (q k) ^ (E_neg k)) * d₂ ^ L
  have hD_pos : 0 < D := by
    dsimp only [D]
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) ?_) ?_) (pow_pos hd2_pos _)
    · exact Finset.prod_pos fun k _ => pow_pos (hq_prime k).pos _
    · exact Finset.prod_pos fun k _ => pow_pos (hq_prime k).pos _
  have hp_ndvd_D : ¬ p ∣ D := by
    have hp_ndvd_d2 : ¬ p ∣ d₂ := Nat.not_dvd_of_pos_of_lt hd2_pos (lt_of_le_of_lt hd2_hi hQ_lt_p)
    have hnd_prod : ∀ (S_sub : Finset (Fin s)) (f_e : Fin s → ℕ),
        ¬ p ∣ ∏ k ∈ S_sub, (q k) ^ (f_e k) := fun S_sub f_e => by
      induction S_sub using Finset.induction_on with
      | empty => simpa using hp.not_dvd_one
      | insert k S' hk ih =>
        rw [Finset.prod_insert hk]
        intro hd
        exact (hp.dvd_mul.mp hd).elim (fun h1 => hp_ndvd_q k (hp.dvd_of_dvd_pow h1)) ih
    dsimp only [D]
    intro hd
    rcases hp.dvd_mul.mp hd with hd1 | hd2
    · rcases hp.dvd_mul.mp hd1 with hd11 | hd12
      · rcases hp.dvd_mul.mp hd11 with h1 | h2
        · exact hp_a0 (hp.dvd_of_dvd_pow h1)
        · exact hnd_prod posS (fun _ => E_pos) h2
      · exact hnd_prod negS E_neg hd12
    · exact hp_ndvd_d2 (hp.dvd_of_dvd_pow hd2)
  -- For every `j ∈ S`, show `D * α^(i j) * β^j` is an integer!
  have hD_entry_int : ∀ j ∈ S, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * α ^ i j * β ^ j := fun j hj => by
    rcases Finset.mem_filter.mp hj with ⟨hjL, hfrac⟩
    have hj_le_L : j ≤ L := by have := Finset.mem_range.mp hjL; omega
    have hfl_nn : 0 ≤ ⌊ξ * (j : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
    set n_i : ℕ := ⌊ξ * (j : ℝ)⌋.toNat
    have hi_eq : i j = -(n_i : ℤ) := by dsimp only [i, n_i]; omega
    have hni_le_Ea0 : n_i ≤ E_a0 := by
      have h1 : (n_i : ℝ) ≤ ξ * (j : ℝ) := by
        have hfl := Int.floor_le (ξ * (j : ℝ))
        have hcast : (n_i : ℤ) = ⌊ξ * (j : ℝ)⌋ := Int.toNat_of_nonneg hfl_nn
        rw [← hcast] at hfl; exact_mod_cast hfl
      have h2 : ξ * (j : ℝ) ≤ ξ * (L : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hj_le_L) hξ_pos.le
      have h3 : (n_i : ℝ) ≤ (E_a0 : ℝ) := le_trans (le_trans h1 h2) (Nat.le_ceil _)
      exact_mod_cast h3
    -- Prime exponent nonnegativity for every `k ∈ posS` and `k ∈ negS`:
    have hexp_pos : ∀ k ∈ posS, 0 ≤ (E_pos : ℤ) + (e k : ℤ) * i j + v k * (j : ℤ) := fun k _ => by
      have h1 : |(v k : ℝ) - ξ * (e k : ℝ)| ≤ 1 / (B : ℝ) := hbuck_bd k
      have h2 : -(1 / (B : ℝ)) ≤ (v k : ℝ) - ξ * (e k : ℝ) := (abs_le.mp h1).1
      have hx_nn : 0 ≤ ξ * (j : ℝ) + (i j : ℝ) := by
        dsimp only [i]; push_cast; linarith only [Int.floor_le (ξ * (j : ℝ))]
      have hB_rpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
      have hLB_le : (L : ℝ) / (B : ℝ) ≤ (E_pos : ℝ) := Nat.le_ceil _
      have hmul_j : -((L : ℝ) / (B : ℝ)) ≤ ((v k : ℝ) - ξ * (e k : ℝ)) * (j : ℝ) := by
        have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg j)
        have h4 : (-(1 / (B : ℝ))) * (j : ℝ) = -((j : ℝ) / (B : ℝ)) := by ring
        have h5 : (j : ℝ) / (B : ℝ) ≤ (L : ℝ) / (B : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hj_le_L) hB_rpos.le
        linarith only [h3, h4, h5]
      have hreal : (0 : ℝ) ≤ (E_pos : ℝ) + (e k : ℝ) * (i j : ℝ) + (v k : ℝ) * (j : ℝ) := by
        have hdecomp : (e k : ℝ) * (i j : ℝ) + (v k : ℝ) * (j : ℝ) =
            (e k : ℝ) * (ξ * (j : ℝ) + (i j : ℝ)) + ((v k : ℝ) - ξ * (e k : ℝ)) * (j : ℝ) := by ring
        have hterm1 : 0 ≤ (e k : ℝ) * (ξ * (j : ℝ) + (i j : ℝ)) := mul_nonneg (Nat.cast_nonneg _) hx_nn
        linarith only [hdecomp, hterm1, hmul_j, hLB_le]
      exact_mod_cast hreal
    have hexp_neg : ∀ k ∈ negS, 0 ≤ (E_neg k : ℤ) - (e k : ℤ) * i j - v k * (j : ℤ) := fun k _ => by
      have h1 : (v k : ℝ) - ξ * (e k : ℝ) ≤ 1 / (B : ℝ) := (abs_le.mp (hbuck_bd k)).2
      have hB_rpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
      have hEneg_ge : δ * (e k : ℝ) + (L : ℝ) / (B : ℝ) ≤ (E_neg k : ℝ) := Nat.le_ceil _
      have hmul_j : ((v k : ℝ) - ξ * (e k : ℝ)) * (j : ℝ) ≤ (L : ℝ) / (B : ℝ) := by
        have h3 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg j)
        have h4 : (1 / (B : ℝ)) * (j : ℝ) = (j : ℝ) / (B : ℝ) := by ring
        have h5 : (j : ℝ) / (B : ℝ) ≤ (L : ℝ) / (B : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hj_le_L) hB_rpos.le
        linarith only [h3, h4, h5]
      have hterm1 : (e k : ℝ) * (ξ * (j : ℝ) + (i j : ℝ)) ≤ δ * (e k : ℝ) := by
        have hx_le : ξ * (j : ℝ) + (i j : ℝ) ≤ δ := by dsimp only [i]; push_cast; linarith only [hfrac]
        have := mul_le_mul_of_nonneg_left hx_le (Nat.cast_nonneg (e k))
        linarith only [this]
      have hreal : (0 : ℝ) ≤ (E_neg k : ℝ) - (e k : ℝ) * (i j : ℝ) - (v k : ℝ) * (j : ℝ) := by
        have hdecomp : -(e k : ℝ) * (i j : ℝ) - (v k : ℝ) * (j : ℝ) =
            -((e k : ℝ) * (ξ * (j : ℝ) + (i j : ℝ)) + ((v k : ℝ) - ξ * (e k : ℝ)) * (j : ℝ)) := by ring
        linarith only [hdecomp, hterm1, hmul_j, hEneg_ge]
      exact_mod_cast hreal
    -- Construct the explicit integer `z`:
    let z : ℤ :=
      s_α ^ n_i * (a₀ : ℤ) ^ (E_a0 - n_i) * (b₀ : ℤ) ^ n_i *
      (∏ k ∈ posS, (q k : ℤ) ^ ((E_pos : ℤ) + (e k : ℤ) * i j + v k * (j : ℤ)).toNat) *
      (∏ k ∈ negS, (q k : ℤ) ^ ((E_neg k : ℤ) - (e k : ℤ) * i j - v k * (j : ℤ)).toNat) *
      (d₁ : ℤ) ^ j * (d₂ : ℤ) ^ (L - j)
    refine ⟨z, ?_⟩
    dsimp only [z, D, α, β]
    -- Rewrite powers cleanly in `ℚ`!
    have hsα_zpow : (s_α : ℚ) ^ i j = ((s_α : ℚ) ^ n_i) := by
      rw [hi_eq, _root_.zpow_neg, zpow_natCast]
      rcases hs_α with rfl | rfl
      · simp
      · rw [← inv_pow]; norm_num
    have ha0_eq : (a₀ : ℚ) ^ E_a0 * (a₀ : ℚ) ^ i j = (a₀ : ℚ) ^ (E_a0 - n_i) := by
      rw [hi_eq, ← zpow_natCast (a₀ : ℚ) E_a0, ← zpow_add₀ ha0_ne0, ← zpow_natCast]
      congr 1; omega
    have hb0_eq : ((b₀ : ℚ) ^ i j)⁻¹ = (b₀ : ℚ) ^ n_i := by
      rw [hi_eq, _root_.zpow_neg, inv_inv, zpow_natCast]
    have hd2_eq : (d₂ : ℚ) ^ L * ((d₁ : ℚ) / (d₂ : ℚ)) ^ j = (d₁ : ℚ) ^ j * (d₂ : ℚ) ^ (L - j) := by
      have hd2_ne0 : (d₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd2_pos.ne'
      rw [div_pow, show (d₂ : ℚ) ^ L = (d₂ : ℚ) ^ j * (d₂ : ℚ) ^ (L - j) by
        rw [← pow_add, Nat.add_sub_of_le hj_le_L]]
      field_simp [hd2_ne0]
    have hprod_eq :
        (∏ k ∈ posS, (q k : ℚ) ^ E_pos) * (∏ k ∈ negS, (q k : ℚ) ^ (E_neg k)) *
        ((∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ))) ^ i j *
         (∏ k : Fin s, (q k : ℚ) ^ (σ k * v k)) ^ j) =
        (∏ k ∈ posS, (q k : ℚ) ^ ((E_pos : ℤ) + (e k : ℤ) * i j + v k * (j : ℤ)).toNat) *
        (∏ k ∈ negS, (q k : ℚ) ^ ((E_neg k : ℤ) - (e k : ℤ) * i j - v k * (j : ℤ)).toNat) := by
      have hprod_zpow_ij : (∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ))) ^ i j =
          ∏ k : Fin s, ((q k : ℚ) ^ (σ k * (e k : ℤ))) ^ i j := by
        rw [hi_eq, _root_.zpow_neg, zpow_natCast, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun k _ => by rw [_root_.zpow_neg, zpow_natCast]
      have hprod_pow_j : (∏ k : Fin s, (q k : ℚ) ^ (σ k * v k)) ^ j =
          ∏ k : Fin s, ((q k : ℚ) ^ (σ k * v k)) ^ j := (Finset.prod_pow _ _ _).symm
      rw [hprod_zpow_ij, hprod_pow_j, ← Finset.prod_mul_distrib]
      have hsplit_univ : ∀ f_q : Fin s → ℚ, (∏ k : Fin s, f_q k) =
          (∏ k ∈ posS, f_q k) * (∏ k ∈ negS, f_q k) := fun f_q => by
        rw [← Finset.prod_union hdisj_pn, hunion_pn]
      rw [hsplit_univ]
      have hpos_m : (∏ k ∈ posS, (q k : ℚ) ^ E_pos) *
          (∏ k ∈ posS, ((q k : ℚ) ^ (σ k * (e k : ℤ))) ^ i j * ((q k : ℚ) ^ (σ k * v k)) ^ j) =
          ∏ k ∈ posS, (q k : ℚ) ^ ((E_pos : ℤ) + (e k : ℤ) * i j + v k * (j : ℤ)).toNat := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hσk : σ k = 1 := (Finset.mem_filter.mp hk).2
        rw [hσk, one_mul, one_mul, ← zpow_natCast (q k : ℚ) E_pos, ← _root_.zpow_mul,
            ← zpow_natCast ((q k : ℚ) ^ v k) j, ← _root_.zpow_mul,
            ← zpow_add₀ (hq_ne0 k), ← zpow_add₀ (hq_ne0 k), ← zpow_natCast]
        congr 1
        have hnn := hexp_pos k hk
        omega
      have hneg_m : (∏ k ∈ negS, (q k : ℚ) ^ (E_neg k)) *
          (∏ k ∈ negS, ((q k : ℚ) ^ (σ k * (e k : ℤ))) ^ i j * ((q k : ℚ) ^ (σ k * v k)) ^ j) =
          ∏ k ∈ negS, (q k : ℚ) ^ ((E_neg k : ℤ) - (e k : ℤ) * i j - v k * (j : ℤ)).toNat := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hσk : σ k = -1 := (Finset.mem_filter.mp hk).2
        rw [hσk, neg_one_mul, neg_one_mul, ← zpow_natCast (q k : ℚ) (E_neg k), ← _root_.zpow_mul,
            ← zpow_natCast ((q k : ℚ) ^ (-v k)) j, ← _root_.zpow_mul,
            ← zpow_add₀ (hq_ne0 k), ← zpow_add₀ (hq_ne0 k), ← zpow_natCast]
        congr 1
        have hnn := hexp_neg k hk
        simp only [neg_mul]
        omega
      calc _ = ((∏ k ∈ posS, (q k : ℚ) ^ E_pos) *
                (∏ k ∈ posS, ((q k : ℚ) ^ (σ k * (e k : ℤ))) ^ i j * ((q k : ℚ) ^ (σ k * v k)) ^ j)) *
               ((∏ k ∈ negS, (q k : ℚ) ^ (E_neg k)) *
                (∏ k ∈ negS, ((q k : ℚ) ^ (σ k * (e k : ℤ))) ^ i j * ((q k : ℚ) ^ (σ k * v k)) ^ j)) := by ring
        _ = _ := by rw [hpos_m, hneg_m]
    -- Combine all pieces!
    push_cast
    rw [mul_zpow, div_zpow, mul_zpow, mul_div_assoc ((∏ k : Fin s, (q k : ℚ) ^ (σ k * v k))), mul_pow]
    calc _ = (s_α : ℚ) ^ n_i * (a₀ : ℚ) ^ (E_a0 - n_i) * (b₀ : ℚ) ^ n_i *
              ((∏ k ∈ posS, (q k : ℚ) ^ ((E_pos : ℤ) + (e k : ℤ) * i j + v k * (j : ℤ)).toNat) *
               (∏ k ∈ negS, (q k : ℚ) ^ ((E_neg k : ℤ) - (e k : ℤ) * i j - v k * (j : ℤ)).toNat)) *
              ((d₁ : ℚ) ^ j * (d₂ : ℚ) ^ (L - j)) := by ring
      _ = ((s_α : ℚ) ^ i j) * ((a₀ : ℚ) ^ E_a0 * (a₀ : ℚ) ^ i j) * ((b₀ : ℚ) ^ i j)⁻¹ *
              ((∏ k ∈ posS, (q k : ℚ) ^ E_pos) * (∏ k ∈ negS, (q k : ℚ) ^ (E_neg k)) *
                ((∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ))) ^ i j *
                 (∏ k : Fin s, (q k : ℚ) ^ (σ k * v k)) ^ j)) *
              ((d₂ : ℚ) ^ L * ((d₁ : ℚ) / (d₂ : ℚ)) ^ j) := by
          rw [hsα_zpow, ha0_eq, hb0_eq, hprod_eq, hd2_eq]
      _ = _ := by rw [div_eq_mul_inv ((s_α : ℚ) ^ i j * (a₀ : ℚ) ^ i j)]; ring
  -- Build integer matrix `M_int` obtained by multiplying each of the `K₁` bottom rows of `M` by `D`!
  let entryInt : Fin N → ℤ := fun j => Classical.choose (hD_entry_int (T j) (hT_mem j))
  have hentryInt_eq : ∀ j : Fin N, (entryInt j : ℚ) = (D : ℚ) * α ^ i (T j) * β ^ (T j) := fun j =>
    Classical.choose_spec (hD_entry_int (T j) (hT_mem j))
  let M_int : Matrix (Fin N) (Fin N) ℤ := fun r j =>
    if r.1 < K₀ then ((T j).choose r.1 : ℤ)
    else ((T j).choose (r.1 - K₀) : ℤ) * entryInt j
  have hMint_det : (M_int.det : ℚ) = (D : ℚ) ^ K₁ * M.det := by
    let scale : Fin N → ℚ := fun r => if r.1 < K₀ then 1 else (D : ℚ)
    have hM_eq : (Int.castRingHom ℚ).mapMatrix M_int = Matrix.of (fun r j => scale r * M r j) := by
      ext r j
      change ((M_int r j : ℤ) : ℚ) = scale r * M r j
      dsimp only [M_int, scale, M, rectShearedMatrix]
      by_cases hr : r.1 < K₀
      · simp [hr]
      · simp only [hr, ↓reduceIte, Int.cast_mul, Int.cast_natCast, hentryInt_eq]; ring
    have hdet_scale : (M_int.det : ℚ) = (∏ r : Fin N, scale r) * M.det := by
      change (Int.castRingHom ℚ) M_int.det = _
      rw [RingHom.map_det (Int.castRingHom ℚ) M_int, hM_eq, ← Matrix.det_transpose]
      have hT : (Matrix.of (fun r j => scale r * M r j))ᵀ = Matrix.of (fun i j => scale j * Mᵀ i j) := rfl
      rw [hT, Matrix.det_mul_row, Matrix.det_transpose]
    have hprod_scale : ∏ r : Fin N, scale r = (D : ℚ) ^ K₁ := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin N => r.1 < K₀)]
      have htop : ∏ r ∈ Finset.univ.filter (fun r : Fin N => r.1 < K₀), scale r = 1 :=
        Finset.prod_eq_one fun r hr => by dsimp only [scale]; simp [(Finset.mem_filter.mp hr).2]
      have hbot : ∏ r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.1 < K₀), scale r =
          (D : ℚ) ^ (Finset.univ.filter (fun r : Fin N => ¬ r.1 < K₀)).card := by
        have h1 : ∏ r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.1 < K₀), scale r =
            ∏ _r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.1 < K₀), (D : ℚ) :=
          Finset.prod_congr rfl fun r hr => by dsimp only [scale]; simp [(Finset.mem_filter.mp hr).2]
        rw [h1, Finset.prod_const]
      have hcard_bot : (Finset.univ.filter (fun r : Fin N => ¬ r.1 < K₀)).card = K₁ := by
        have hbij : (Finset.univ.filter (fun r : Fin N => ¬ r.1 < K₀)).card =
            (Finset.univ : Finset (Fin K₁)).card := by
          refine Finset.card_bij (fun r hr => ⟨r.1 - K₀, by
            have := (Finset.mem_filter.mp hr).2; have := r.2; omega⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro r₁ hr₁ r₂ hr₂ h
            have h1 := (Finset.mem_filter.mp hr₁).2
            have h2 := (Finset.mem_filter.mp hr₂).2
            have hv : r₁.1 - K₀ = r₂.1 - K₀ := congrArg Fin.val h
            exact Fin.ext (by omega)
          · intro b _
            have hb := b.2
            exact ⟨⟨K₀ + b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp)⟩
        simpa using hbij
      rw [htop, hbot, hcard_bot, one_mul]
    rw [hdet_scale, hprod_scale]
  -- Step 6: `p^(K₁ * m) ∣ M_int.det` and `M_int.det ≠ 0`, so `K₁ * m * log p ≤ log |M_int.det|`!
  have hMint_ne0 : M_int.det ≠ 0 := by
    intro h0
    have hD_ne0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hq0 : (D : ℚ) ^ K₁ * M.det = 0 := by rw [← hMint_det, h0]; simp
    exact hM_det_ne ((mul_eq_zero.mp hq0).resolve_left (pow_ne_zero _ hD_ne0))
  have hp_dvd_det : (p : ℤ) ^ (K₁ * m) ∣ M_int.det := by
    have hq_det : QValGe p (K₁ * m) (M_int.det : ℚ) := by
      rw [hMint_det]
      have hD_q0 : QValGe p 0 ((D : ℚ) ^ K₁) := by simpa using QValGe_pow hp (QValGe_nat p hp D) K₁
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
  -- Step 7: Archimedean upper bound on `log |M_int.det|`!
  set W_B : ℝ := ∑ k ∈ negS, (e k : ℝ) * Real.log (q k : ℝ)
  set W_all : ℝ := ∑ k : Fin s, Real.log (q k : ℝ)
  set α_r : ℝ := (a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q k : ℝ) ^ (σ k * (e k : ℤ)))
  have hα_r_pos : 0 < α_r := by
    dsimp only [α_r]
    refine mul_pos (div_pos (by exact_mod_cast ha₀) (by exact_mod_cast hb₀)) ?_
    exact Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast (hq_prime k).pos) _
  set B_bot : ℝ := (ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      δ * W_B + δ * |Real.log α_r| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      (2 * (L : ℝ) / (B : ℝ) + 1) * W_all + (L : ℝ) * Real.log (Q : ℝ)
  -- Bound `|(entryInt j : ℝ)| ≤ Real.exp B_bot` for every `j : Fin N`:
  have hentry_bd : ∀ j : Fin N, |(entryInt j : ℝ)| ≤ Real.exp B_bot := fun j => by
    have hTj_mem : T j ∈ S := hT_mem j
    rcases Finset.mem_filter.mp hTj_mem with ⟨hTj_L, hTj_frac⟩
    have hTj_le_L : T j ≤ L := by have := Finset.mem_range.mp hTj_L; omega
    -- Compute `|(entryInt j : ℝ)|` from `hentryInt_eq`:
    have heq_r : |(entryInt j : ℝ)| =
        (D : ℝ) * α_r ^ i (T j) * ((∏ k : Fin s, (q k : ℝ) ^ (σ k * v k)) * (d₁ : ℝ) / (d₂ : ℝ)) ^ (T j) := by
      have hq_cast : ((entryInt j : ℚ) : ℝ) = ((D : ℚ) * α ^ i (T j) * β ^ (T j) : ℚ) :=
        congrArg (Rat.cast : ℚ → ℝ) (hentryInt_eq j)
      have hα_abs : |(α : ℝ)| = α_r := by
        dsimp only [α, α_r]; push_cast
        have hprod_pos_r : (0 : ℝ) < ∏ k : Fin s, (q k : ℝ) ^ (σ k * (e k : ℤ)) :=
          Finset.prod_pos fun k _ => zpow_pos (Nat.cast_pos.mpr (hq_prime k).pos) _
        rw [abs_mul, abs_div, abs_mul, abs_of_pos (by exact_mod_cast ha₀ : (0 : ℝ) < (a₀ : ℝ)),
            abs_of_pos (by exact_mod_cast hb₀ : (0 : ℝ) < (b₀ : ℝ)),
            abs_of_pos hprod_pos_r]
        have hsα_abs : |(s_α : ℝ)| = 1 := by rcases hs_α with rfl | rfl <;> norm_num
        rw [hsα_abs, one_mul]
      have hβ_pos_r : 0 < (∏ k : Fin s, (q k : ℝ) ^ (σ k * v k)) * (d₁ : ℝ) / (d₂ : ℝ) :=
        div_pos (mul_pos (Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast (hq_prime k).pos) _)
          (by exact_mod_cast hd1_pos)) (by exact_mod_cast hd2_pos)
      have hβ_abs : |(β : ℝ)| = (∏ k : Fin s, (q k : ℝ) ^ (σ k * v k)) * (d₁ : ℝ) / (d₂ : ℝ) := by
        dsimp only [β]; push_cast; exact abs_of_pos hβ_pos_r
      have hlhs : ((entryInt j : ℚ) : ℝ) = (entryInt j : ℝ) := by simp
      rw [hlhs] at hq_cast
      rw [hq_cast]; push_cast
      rw [abs_mul, abs_mul, abs_of_pos (by exact_mod_cast hD_pos : (0 : ℝ) < (D : ℝ)),
          abs_zpow, abs_pow, hα_abs, hβ_abs]
    have hentry_pos : 0 < |(entryInt j : ℝ)| := by
      rw [heq_r]
      refine mul_pos (mul_pos (by exact_mod_cast hD_pos) (zpow_pos hα_r_pos _)) (pow_pos ?_ _)
      exact div_pos (mul_pos (Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast (hq_prime k).pos) _)
        (by exact_mod_cast hd1_pos)) (by exact_mod_cast hd2_pos)
    rw [← Real.log_le_iff_le_exp hentry_pos]
    -- Compute `Real.log |(entryInt j : ℝ)|` explicitly!
    have hlog_eq : Real.log |(entryInt j : ℝ)| =
        ((E_a0 : ℝ) + (i (T j) : ℝ)) * Real.log (a₀ : ℝ) + (-(i (T j) : ℝ)) * Real.log (b₀ : ℝ) +
        (∑ k ∈ posS, (E_pos : ℝ) * Real.log (q k : ℝ)) +
        (∑ k ∈ negS, (E_neg k : ℝ) * Real.log (q k : ℝ)) +
        (ξ * (T j : ℝ) + (i (T j) : ℝ)) * (∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ)) +
        (T j : ℝ) * (∑ k : Fin s, (σ k : ℝ) * ((v k : ℝ) - ξ * (e k : ℝ)) * Real.log (q k : ℝ)) +
        ((T j : ℝ) * Real.log (d₁ : ℝ) + ((L : ℝ) - (T j : ℝ)) * Real.log (d₂ : ℝ)) := by
      rw [heq_r]
      have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
      have hprod_q_e_pos : 0 < ∏ k : Fin s, (q k : ℝ) ^ (σ k * (e k : ℤ)) :=
        Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast (hq_prime k).pos) _
      have hprod_q_v_pos : 0 < ∏ k : Fin s, (q k : ℝ) ^ (σ k * v k) :=
        Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast (hq_prime k).pos) _
      have hβ_rpos : 0 < (∏ k : Fin s, (q k : ℝ) ^ (σ k * v k)) * (d₁ : ℝ) / (d₂ : ℝ) :=
        div_pos (mul_pos hprod_q_v_pos (by exact_mod_cast hd1_pos)) (by exact_mod_cast hd2_pos)
      rw [Real.log_mul (mul_pos hD_rpos (zpow_pos hα_r_pos _)).ne' (pow_pos hβ_rpos _).ne',
          Real.log_mul hD_rpos.ne' (zpow_pos hα_r_pos _).ne', Real.log_zpow, Real.log_pow]
      -- Expand `log D`:
      have hlogD : Real.log (D : ℝ) =
          (E_a0 : ℝ) * Real.log (a₀ : ℝ) +
          (∑ k ∈ posS, (E_pos : ℝ) * Real.log (q k : ℝ)) +
          (∑ k ∈ negS, (E_neg k : ℝ) * Real.log (q k : ℝ)) +
          (L : ℝ) * Real.log (d₂ : ℝ) := by
        dsimp only [D]; push_cast
        have h1 : (0 : ℝ) < (a₀ : ℝ) ^ E_a0 := pow_pos (by exact_mod_cast ha₀) _
        have h2 : (0 : ℝ) < ∏ k ∈ posS, (q k : ℝ) ^ E_pos := Finset.prod_pos fun k _ => pow_pos (by exact_mod_cast (hq_prime k).pos) _
        have h3 : (0 : ℝ) < ∏ k ∈ negS, (q k : ℝ) ^ E_neg k := Finset.prod_pos fun k _ => pow_pos (by exact_mod_cast (hq_prime k).pos) _
        have h4 : (0 : ℝ) < (d₂ : ℝ) ^ L := pow_pos (by exact_mod_cast hd2_pos) _
        rw [Real.log_mul (mul_pos (mul_pos h1 h2) h3).ne' h4.ne',
            Real.log_mul (mul_pos h1 h2).ne' h3.ne',
            Real.log_mul h1.ne' h2.ne',
            Real.log_pow, Real.log_pow,
            Real.log_prod (fun k _ => (pow_pos (by exact_mod_cast (hq_prime k).pos) _).ne'),
            Real.log_prod (fun k _ => (pow_pos (by exact_mod_cast (hq_prime k).pos) _).ne')]
        simp only [Real.log_pow]
      have hlogα : Real.log α_r =
          Real.log (a₀ : ℝ) - Real.log (b₀ : ℝ) + ∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ) := by
        dsimp only [α_r]
        rw [Real.log_mul (div_pos (by exact_mod_cast ha₀) (by exact_mod_cast hb₀)).ne' hprod_q_e_pos.ne',
            Real.log_div (by exact_mod_cast (by omega : a₀ ≠ 0)) (by exact_mod_cast (by omega : b₀ ≠ 0)),
            Real.log_prod (fun k _ => (zpow_pos (by exact_mod_cast (hq_prime k).pos) _).ne')]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Real.log_zpow]; push_cast; ring
      have hlogβ : Real.log ((∏ k : Fin s, (q k : ℝ) ^ (σ k * v k)) * (d₁ : ℝ) / (d₂ : ℝ)) =
          (∑ k : Fin s, (σ k : ℝ) * (v k : ℝ) * Real.log (q k : ℝ)) +
          Real.log (d₁ : ℝ) - Real.log (d₂ : ℝ) := by
        rw [Real.log_div (mul_pos hprod_q_v_pos (by exact_mod_cast hd1_pos)).ne' (by exact_mod_cast hd2_pos.ne'),
            Real.log_mul hprod_q_v_pos.ne' (by exact_mod_cast hd1_pos.ne'),
            Real.log_prod (fun k _ => (zpow_pos (by exact_mod_cast (hq_prime k).pos) _).ne')]
        have hsum_eq : ∑ k : Fin s, Real.log ((q k : ℝ) ^ (σ k * v k)) =
            ∑ k : Fin s, (σ k : ℝ) * (v k : ℝ) * Real.log (q k : ℝ) :=
          Finset.sum_congr rfl fun k _ => by rw [Real.log_zpow]; push_cast; ring
        rw [hsum_eq]
      rw [hlogD, hlogα, hlogβ]
      have hsum_split :
          (i (T j) : ℝ) * (∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ)) +
          (T j : ℝ) * (∑ k : Fin s, (σ k : ℝ) * (v k : ℝ) * Real.log (q k : ℝ)) =
          (ξ * (T j : ℝ) + (i (T j) : ℝ)) * (∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ)) +
          (T j : ℝ) * (∑ k : Fin s, (σ k : ℝ) * ((v k : ℝ) - ξ * (e k : ℝ)) * Real.log (q k : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      linarith only [hsum_split]
    rw [hlog_eq]
    -- Bound each of the 5 groups!
    have hlog_a0_nn : 0 ≤ Real.log (a₀ : ℝ) := Real.log_nonneg (by exact_mod_cast ha₀)
    have hlog_b0_nn : 0 ≤ Real.log (b₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hb₀)
    have hlog_q_nn : ∀ k : Fin s, 0 ≤ Real.log (q k : ℝ) := fun k =>
      Real.log_nonneg (by exact_mod_cast (hq_prime k).one_lt.le)
    have hfl_nn : (0 : ℝ) ≤ (⌊ξ * (T j : ℝ)⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (by positivity)
    have hEa0_bd : (E_a0 : ℝ) ≤ ξ_max * (L : ℝ) + 1 := by
      have h1 : (E_a0 : ℝ) < ξ * (L : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : ξ * (L : ℝ) ≤ ξ_max * (L : ℝ) := mul_le_mul_of_nonneg_right hξ_le_max (Nat.cast_nonneg L)
      linarith only [h1, h2]
    have hneg_i_le : -(i (T j) : ℝ) ≤ ξ_max * (L : ℝ) + 1 := by
      dsimp only [i]; push_cast
      have h1 : (⌊ξ * (T j : ℝ)⌋ : ℝ) ≤ ξ * (T j : ℝ) := Int.floor_le _
      have h2 : ξ * (T j : ℝ) ≤ ξ_max * (L : ℝ) :=
        mul_le_mul hξ_le_max (by exact_mod_cast hTj_le_L) (Nat.cast_nonneg _) (by positivity)
      linarith only [h1, h2]
    have hgrp1 : ((E_a0 : ℝ) + (i (T j) : ℝ)) * Real.log (a₀ : ℝ) + (-(i (T j) : ℝ)) * Real.log (b₀ : ℝ) ≤
        (ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
      rw [Real.log_mul (by exact_mod_cast (by omega : a₀ ≠ 0)) (by exact_mod_cast (by omega : b₀ ≠ 0))]
      have h1 : ((E_a0 : ℝ) + (i (T j) : ℝ)) * Real.log (a₀ : ℝ) ≤ (ξ_max * (L : ℝ) + 1) * Real.log (a₀ : ℝ) :=
        mul_le_mul_of_nonneg_right (by dsimp only [i]; push_cast; linarith only [hEa0_bd, hfl_nn]) hlog_a0_nn
      have h2 : (-(i (T j) : ℝ)) * Real.log (b₀ : ℝ) ≤ (ξ_max * (L : ℝ) + 1) * Real.log (b₀ : ℝ) :=
        mul_le_mul_of_nonneg_right hneg_i_le hlog_b0_nn
      linarith only [h1, h2]
    have hgrp2 : (∑ k ∈ posS, (E_pos : ℝ) * Real.log (q k : ℝ)) +
        (∑ k ∈ negS, (E_neg k : ℝ) * Real.log (q k : ℝ)) ≤
        δ * W_B + ((L : ℝ) / (B : ℝ) + 1) * W_all := by
      have hpos_le : ∑ k ∈ posS, (E_pos : ℝ) * Real.log (q k : ℝ) ≤
          ∑ k ∈ posS, ((L : ℝ) / (B : ℝ) + 1) * Real.log (q k : ℝ) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (hlog_q_nn k)
      have hneg_le : ∑ k ∈ negS, (E_neg k : ℝ) * Real.log (q k : ℝ) ≤
          ∑ k ∈ negS, (δ * (e k : ℝ) + ((L : ℝ) / (B : ℝ) + 1)) * Real.log (q k : ℝ) :=
        Finset.sum_le_sum fun k _ => by
          have h1 : (E_neg k : ℝ) < δ * (e k : ℝ) + (L : ℝ) / (B : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [h1]) (hlog_q_nn k)
      have hneg_split : ∑ k ∈ negS, (δ * (e k : ℝ) + ((L : ℝ) / (B : ℝ) + 1)) * Real.log (q k : ℝ) =
          δ * W_B + ∑ k ∈ negS, ((L : ℝ) / (B : ℝ) + 1) * Real.log (q k : ℝ) := by
        dsimp only [W_B]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hunion_sum : (∑ k ∈ posS, ((L : ℝ) / (B : ℝ) + 1) * Real.log (q k : ℝ)) +
          (∑ k ∈ negS, ((L : ℝ) / (B : ℝ) + 1) * Real.log (q k : ℝ)) =
          ((L : ℝ) / (B : ℝ) + 1) * W_all := by
        rw [← Finset.sum_union hdisj_pn, hunion_pn, ← Finset.mul_sum]
      linarith only [hpos_le, hneg_le, hneg_split, hunion_sum]
    have hgrp3 : (ξ * (T j : ℝ) + (i (T j) : ℝ)) * (∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ)) ≤
        δ * |Real.log α_r| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
      have hsum_eq : ∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ) =
          Real.log α_r - Real.log (a₀ : ℝ) + Real.log (b₀ : ℝ) := by
        have hprod_q_e_pos : 0 < ∏ k : Fin s, (q k : ℝ) ^ (σ k * (e k : ℤ)) :=
          Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast (hq_prime k).pos) _
        have hlogα : Real.log α_r = Real.log (a₀ : ℝ) - Real.log (b₀ : ℝ) +
            ∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ) := by
          dsimp only [α_r]
          rw [Real.log_mul (div_pos (by exact_mod_cast ha₀) (by exact_mod_cast hb₀)).ne' hprod_q_e_pos.ne',
              Real.log_div (by exact_mod_cast (by omega : a₀ ≠ 0)) (by exact_mod_cast (by omega : b₀ ≠ 0)),
              Real.log_prod (fun k _ => (zpow_pos (by exact_mod_cast (hq_prime k).pos) _).ne')]
          congr 1; refine Finset.sum_congr rfl fun k _ => by rw [Real.log_zpow]; push_cast; ring
        linarith only [hlogα]
      have hsum_abs : |∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ)| ≤
          |Real.log α_r| + Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
        rw [hsum_eq, Real.log_mul (Nat.cast_ne_zero.mpr (by omega : a₀ ≠ 0)) (Nat.cast_ne_zero.mpr (by omega : b₀ ≠ 0))]
        rw [abs_le]
        have h1 := le_abs_self (Real.log α_r)
        have h2 := neg_le_abs (Real.log α_r)
        constructor <;> linarith only [h1, h2, hlog_a0_nn, hlog_b0_nn]
      have hx_nn : 0 ≤ ξ * (T j : ℝ) + (i (T j) : ℝ) := by
        dsimp only [i]; push_cast; linarith only [Int.floor_le (ξ * (T j : ℝ))]
      have hx_le : ξ * (T j : ℝ) + (i (T j) : ℝ) ≤ δ := by
        dsimp only [i]; push_cast; linarith only [hTj_frac]
      calc (ξ * (T j : ℝ) + (i (T j) : ℝ)) * (∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ))
          ≤ (ξ * (T j : ℝ) + (i (T j) : ℝ)) * |∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hx_nn
        _ ≤ δ * (|Real.log α_r| + Real.log ((a₀ : ℝ) * (b₀ : ℝ))) :=
            mul_le_mul hx_le hsum_abs (abs_nonneg _) hδ_pos.le
        _ = δ * |Real.log α_r| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by ring
    have hgrp4 : (T j : ℝ) * (∑ k : Fin s, (σ k : ℝ) * ((v k : ℝ) - ξ * (e k : ℝ)) * Real.log (q k : ℝ)) ≤
        ((L : ℝ) / (B : ℝ)) * W_all := by
      have hW_all_nn : 0 ≤ W_all := Finset.sum_nonneg fun k _ => hlog_q_nn k
      have hsum_le : ∑ k : Fin s, (σ k : ℝ) * ((v k : ℝ) - ξ * (e k : ℝ)) * Real.log (q k : ℝ) ≤
          (1 / (B : ℝ)) * W_all := by
        dsimp only [W_all]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : |(σ k : ℝ) * ((v k : ℝ) - ξ * (e k : ℝ))| ≤ 1 / (B : ℝ) := by
          rw [abs_mul]
          have hσ1 : |(σ k : ℝ)| = 1 := by rcases hσ k with h | h <;> rw [h] <;> norm_num
          rw [hσ1, one_mul]; exact hbuck_bd k
        exact mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) h1) (hlog_q_nn k)
      calc (T j : ℝ) * (∑ k : Fin s, (σ k : ℝ) * ((v k : ℝ) - ξ * (e k : ℝ)) * Real.log (q k : ℝ))
          ≤ (T j : ℝ) * ((1 / (B : ℝ)) * W_all) := mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
        _ ≤ (L : ℝ) * ((1 / (B : ℝ)) * W_all) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hTj_le_L) (mul_nonneg (by positivity) hW_all_nn)
        _ = ((L : ℝ) / (B : ℝ)) * W_all := by ring
    have hgrp5 : (T j : ℝ) * Real.log (d₁ : ℝ) + ((L : ℝ) - (T j : ℝ)) * Real.log (d₂ : ℝ) ≤
        (L : ℝ) * Real.log (Q : ℝ) := by
      have h1 : Real.log (d₁ : ℝ) ≤ Real.log (Q : ℝ) :=
        Real.log_le_log (by exact_mod_cast hd1_pos) (by exact_mod_cast hd1_hi)
      have h2 : Real.log (d₂ : ℝ) ≤ Real.log (Q : ℝ) :=
        Real.log_le_log (by exact_mod_cast hd2_pos) (by exact_mod_cast hd2_hi)
      have h3 : (T j : ℝ) * Real.log (d₁ : ℝ) ≤ (T j : ℝ) * Real.log (Q : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      have h4 : ((L : ℝ) - (T j : ℝ)) * Real.log (d₂ : ℝ) ≤ ((L : ℝ) - (T j : ℝ)) * Real.log (Q : ℝ) := by
        have htle : (T j : ℝ) ≤ (L : ℝ) := by exact_mod_cast hTj_le_L
        exact mul_le_mul_of_nonneg_left h2 (by linarith only [htle])
      linarith only [h3, h4]
    dsimp only [B_bot]
    have hWall_comb : ((L : ℝ) / (B : ℝ) + 1) * W_all + ((L : ℝ) / (B : ℝ)) * W_all =
        (2 * (L : ℝ) / (B : ℝ) + 1) * W_all := by ring
    linarith only [hgrp1, hgrp2, hgrp3, hgrp4, hgrp5, hWall_comb]
  -- Apply Leibniz determinant expansion to bound `|(M_int.det : ℝ)|`:
  have hdet_upper : |(M_int.det : ℝ)| ≤
      (N.factorial : ℝ) * ((2 : ℝ) ^ L) ^ N * (Real.exp B_bot) ^ K₁ := by
    have hdet_rw : (M_int.det : ℝ) =
        ∑ τ : Equiv.Perm (Fin N), ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ r : Fin N, (M_int (τ r) r : ℝ) := by
      rw [Matrix.det_apply]
      push_cast
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]; push_cast; rfl
    rw [hdet_rw]
    calc |∑ τ : Equiv.Perm (Fin N), ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ r : Fin N, (M_int (τ r) r : ℝ)|
        ≤ ∑ τ : Equiv.Perm (Fin N), |((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ r : Fin N, (M_int (τ r) r : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _τ : Equiv.Perm (Fin N), ((2 : ℝ) ^ L) ^ N * (Real.exp B_bot) ^ K₁ := by
          refine Finset.sum_le_sum fun τ _ => ?_
          rw [abs_mul]
          have hsign : |((Equiv.Perm.sign τ : ℤ) : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] <;> norm_num
          rw [hsign, one_mul, Finset.abs_prod]
          -- Reindex product over rows `r' = τ r` via `Equiv.prod_comp τ`!
          have hprod_reidx : ∏ r : Fin N, |(M_int (τ r) r : ℝ)| =
              ∏ r : Fin N, |(M_int r (τ⁻¹ r) : ℝ)| := by
            refine Fintype.prod_equiv τ _ _ fun r => by simp
          rw [hprod_reidx]
          let rowBd : Fin N → ℝ := fun r =>
            if r.1 < K₀ then (2 : ℝ) ^ L else (2 : ℝ) ^ L * Real.exp B_bot
          have hrow_le : ∀ r : Fin N, |(M_int r (τ⁻¹ r) : ℝ)| ≤ rowBd r := fun r => by
            dsimp only [M_int, rowBd]
            have hTj_le_L : T (τ⁻¹ r) ≤ L := by
              have := (Finset.mem_filter.mp (hT_mem (τ⁻¹ r))).1
              have := Finset.mem_range.mp this; omega
            have h2pow : (2 : ℝ) ^ (T (τ⁻¹ r)) ≤ (2 : ℝ) ^ L :=
              pow_le_pow_right₀ (by norm_num) hTj_le_L
            by_cases hr : r.1 < K₀
            · simp only [hr, ↓reduceIte, Int.cast_natCast]
              have hnn : (0 : ℝ) ≤ (((T (τ⁻¹ r)).choose r.1 : ℕ) : ℝ) := Nat.cast_nonneg _
              rw [abs_of_nonneg hnn]
              exact le_trans (choose_le_two_pow' _ _) h2pow
            · simp only [hr, ↓reduceIte, Int.cast_mul, Int.cast_natCast, abs_mul]
              have hnn : (0 : ℝ) ≤ (((T (τ⁻¹ r)).choose (r.1 - K₀) : ℕ) : ℝ) := Nat.cast_nonneg _
              rw [abs_of_nonneg hnn]
              exact mul_le_mul (le_trans (choose_le_two_pow' _ _) h2pow) (hentry_bd (τ⁻¹ r))
                (abs_nonneg _) (by positivity)
          calc ∏ r : Fin N, |(M_int r (τ⁻¹ r) : ℝ)|
              ≤ ∏ r : Fin N, rowBd r := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun r _ => hrow_le r)
            _ = ((2 : ℝ) ^ L) ^ N * (Real.exp B_bot) ^ K₁ := by
                rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin N => r.1 < K₀)]
                have htop : ∏ r ∈ Finset.univ.filter (fun r : Fin N => r.1 < K₀), rowBd r =
                    ((2 : ℝ) ^ L) ^ (Finset.univ.filter (fun r : Fin N => r.1 < K₀)).card := by
                  have h1 : ∏ r ∈ Finset.univ.filter (fun r : Fin N => r.1 < K₀), rowBd r =
                      ∏ _r ∈ Finset.univ.filter (fun r : Fin N => r.1 < K₀), (2 : ℝ) ^ L :=
                    Finset.prod_congr rfl fun r hr => by dsimp only [rowBd]; simp [(Finset.mem_filter.mp hr).2]
                  rw [h1, Finset.prod_const]
                have hbot : ∏ r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.1 < K₀), rowBd r =
                    ((2 : ℝ) ^ L * Real.exp B_bot) ^ (Finset.univ.filter (fun r : Fin N => ¬ r.1 < K₀)).card := by
                  have h1 : ∏ r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.1 < K₀), rowBd r =
                      ∏ _r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.1 < K₀), ((2 : ℝ) ^ L * Real.exp B_bot) :=
                    Finset.prod_congr rfl fun r hr => by dsimp only [rowBd]; simp [(Finset.mem_filter.mp hr).2]
                  rw [h1, Finset.prod_const]
                have hcard_bot : (Finset.univ.filter (fun r : Fin N => ¬ r.1 < K₀)).card = K₁ := by
                  have hbij : (Finset.univ.filter (fun r : Fin N => ¬ r.1 < K₀)).card =
                      (Finset.univ : Finset (Fin K₁)).card := by
                    refine Finset.card_bij (fun r hr => ⟨r.1 - K₀, by
                      have := (Finset.mem_filter.mp hr).2; have := r.2; omega⟩) ?_ ?_ ?_
                    · intro _ _; exact Finset.mem_univ _
                    · intro r₁ hr₁ r₂ hr₂ h
                      have h1 := (Finset.mem_filter.mp hr₁).2
                      have h2 := (Finset.mem_filter.mp hr₂).2
                      have hv : r₁.1 - K₀ = r₂.1 - K₀ := congrArg Fin.val h
                      exact Fin.ext (by omega)
                    · intro b _
                      have hb := b.2
                      exact ⟨⟨K₀ + b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp)⟩
                  simpa using hbij
                have hcard_top : (Finset.univ.filter (fun r : Fin N => r.1 < K₀)).card = K₀ := by
                  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) (fun r : Fin N => r.1 < K₀)
                  rw [Finset.card_univ, Fintype.card_fin, hcard_bot] at hsum; omega
                rw [htop, hbot, hcard_top, hcard_bot, mul_pow, ← mul_assoc, ← pow_add]
      _ = (N.factorial : ℝ) * ((2 : ℝ) ^ L) ^ N * (Real.exp B_bot) ^ K₁ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Take logs and contradict `hcontra`!
  have hMint_abs_pos : 0 < |(M_int.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hMint_ne0)
  have hlog_up : Real.log |(M_int.det : ℝ)| ≤
      (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * (L : ℝ) * Real.log 2 + (K₁ : ℝ) * B_bot := by
    have h1 := Real.log_le_log hMint_abs_pos hdet_upper
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    rw [Real.log_mul (mul_pos hfac_pos (pow_pos (pow_pos (by norm_num) L) N)).ne' (pow_pos (Real.exp_pos B_bot) K₁).ne',
        Real.log_mul hfac_pos.ne' (pow_pos (pow_pos (by norm_num) L) N).ne',
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp] at h1
    have hfac_le : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) :=
      log_factorial_le_mul_log N
    linarith only [h1, hfac_le]
  have hcontra' : (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * (L : ℝ) * Real.log 2 + (K₁ : ℝ) * B_bot <
      (K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ) := by
    simpa only [hN_eq] using hcontra
  linarith only [hlow_log, hlog_up, hcontra']

/-! ## Section 2: 3줄 가중치 비둘기집 + 다중-소수 `1/4 + ε` 모순 조립 -/

/-- 핵심 대수 부등식: 모든 `γ ∈ [0, 1]`에 대해 `4 / (4 - γ) ≥ (4 / 3) * γ`. -/
private lemma four_div_four_sub_ge {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    (4 : ℝ) / 3 * γ ≤ 1 / (1 - γ / 4) := by
  have hden : 0 < 1 - γ / 4 := by linarith only [h1]
  rw [le_div_iff₀ hden]
  have hsq : 0 ≤ (1 - γ) * (3 - γ) := mul_nonneg (by linarith only [h1]) (by linarith only [h1])
  nlinarith only [h0, h1, hsq]

/-- 임의의 `s`개 소수들의 곱이 `R` 이하이고 각각이 `R^α` 초과이면 `s ≤ 1 / α` (즉 `α * s ≤ 1`). -/
private lemma card_large_primes_le {S : Finset ℕ} {R : ℕ} {α : ℝ}
    (hR : (2 : ℝ) ≤ (R : ℝ)) (hα : 0 < α)
    (hprod : ∏ q ∈ S, q ≤ R)
    (hlarge : ∀ q ∈ S, (R : ℝ) ^ α < (q : ℝ)) :
    α * (S.card : ℝ) ≤ 1 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR])
  have hsum_le : ∑ q ∈ S, Real.log (q : ℝ) ≤ Real.log (R : ℝ) := by
    have hpos : ∀ q ∈ S, (q : ℝ) ≠ 0 := fun q hq =>
      (lt_trans (Real.rpow_pos_of_pos hR_pos α) (hlarge q hq)).ne'
    rw [← Real.log_prod hpos]
    have hprod_pos : 0 < ∏ q ∈ S, (q : ℝ) :=
      Finset.prod_pos fun q hq => lt_trans (Real.rpow_pos_of_pos hR_pos α) (hlarge q hq)
    exact Real.log_le_log hprod_pos (by rw [← Nat.cast_prod]; exact_mod_cast hprod)
  have hsum_ge : (S.card : ℝ) * (α * Real.log (R : ℝ)) ≤ ∑ q ∈ S, Real.log (q : ℝ) := by
    calc (S.card : ℝ) * (α * Real.log (R : ℝ))
        = ∑ _q ∈ S, (α * Real.log (R : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ S, Real.log (q : ℝ) := Finset.sum_le_sum fun q hq => by
          have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos α) (hlarge q hq)
          rw [Real.log_rpow hR_pos] at h1; exact h1.le
  have hmul : (α * (S.card : ℝ)) * Real.log (R : ℝ) ≤ 1 * Real.log (R : ℝ) := by
    linarith only [hsum_ge, hsum_le]
  exact le_of_mul_le_mul_right hmul hlogR_pos

set_option maxHeartbeats 1200000 in
/-- 세 수 `(x, y, z)` (`x + y = z` 또는 `x - y = z`) 중 `p ∣ z`인 지배 소수 `p`에 대해
`filtered_sheared_contradiction_core`를 호출하여 `False`를 도출하는 조립 보조정리! -/
private lemma beat_one_fourth_kill_at_prime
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
    (hp_good : (1 - (((z.factorization p : ℝ) * Real.log (p : ℝ)) / H) / (4 * (1 + ε / 10))) *
        (Real.log (p : ℝ) / Real.log (R : ℝ)) < 1 / 4 + ε / 2)
    (hH_big : (R : ℝ) ^ (1 / 4 + ε) < H)
    -- Large-`R` threshold conditions (depending only on `ε, K_hb, K_s`):
    (hR_ge2 : (2 : ℝ) ≤ (R : ℝ))
    (hR_log_big : 10000000000 / ε ^ 5 ≤ Real.log (R : ℝ))
    (hR_eps_1 : (K_hb + K_s) * (1000000000 / ε ^ 6) ≤ (R : ℝ) ^ (ε / 12))
    (hR_eps_2 : (Real.log (R : ℝ)) ^ (8 / ε + 4) * (1000000 / ε ^ 4) ^ (8 / ε + 1) ≤ (R : ℝ) ^ (ε / 12))
    (hR_eps_3 : Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 24))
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
  -- Split `x` and `y` into smooth part (`≤ R^(ε/8)`) and big primes (`> R^(ε/8)`)!
  set Px : Finset ℕ := x.primeFactors.filter (fun q : ℕ => (R : ℝ) ^ (ε / 8) < (q : ℝ))
  set Py : Finset ℕ := y.primeFactors.filter (fun q : ℕ => (R : ℝ) ^ (ε / 8) < (q : ℝ))
  have hdisj_xy : Disjoint x.primeFactors y.primeFactors := by
    rw [Finset.disjoint_left]; intro q hqx hqy
    exact (Nat.prime_of_mem_primeFactors hqx).not_dvd_one
      (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqx) (Nat.dvd_of_mem_primeFactors hqy))
  have hdisj_Pxy : Disjoint Px Py := hdisj_xy.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  set Pxy : Finset ℕ := Px ∪ Py
  -- Factor `x = a₀ * ∏ q ∈ Px, q^(x.factorization q)` and `y = b₀ * ∏ q ∈ Py, q^(y.factorization q)`!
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
  -- Bound `log (a₀ * b₀) ≤ K_s * R^(ε / 4)` from `hsmooth`!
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
  -- Bound `Pxy.card ≤ 8 / ε` and show `Pxy` is nonempty!
  have hPxy_prod_le : ∏ q ∈ Pxy, q ≤ R := by
    rw [hR_eq]
    have hsub : Pxy ⊆ (x * y * z).primeFactors := Finset.union_subset
      (fun q hq => Nat.primeFactors_mono ⟨y * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1)
      (fun q hq => Nat.primeFactors_mono ⟨x * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1)
    exact Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id hsub)
  have hPxy_card_le : (Pxy.card : ℝ) ≤ 8 / ε := by
    have h1 := card_large_primes_le hR_ge2 (by positivity : (0 : ℝ) < ε / 8) hPxy_prod_le
      (fun q hq => by
        rcases Finset.mem_union.mp hq with h | h
        · exact (Finset.mem_filter.mp h).2
        · exact (Finset.mem_filter.mp h).2)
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
    -- `2 * H - 2 * K_hb * R^(ε/16) - K_s * R^(ε/4) ≥ H` since `H > R^(1/4 + ε)`!
    have hR_small_vs_H : 2 * K_hb * (R : ℝ) ^ (ε / 16) + K_s * (R : ℝ) ^ (ε / 4) ≤ H := by
      have h1 : (R : ℝ) ^ (ε / 16) ≤ (R : ℝ) ^ (ε / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      have h2 : 2 * K_hb + K_s ≤ (R : ℝ) ^ (ε / 12) := by
        have h3 : 2 * K_hb + K_s ≤ (K_hb + K_s) * 2 := by linarith only [hK_hb, hK_s]
        have h4 : (2 : ℝ) ≤ 1000000000 / ε ^ 6 := by
          rw [le_div_iff₀ (by positivity)]
          have : ε ^ 6 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le])
          linarith only [this]
        exact le_trans h3 (le_trans (mul_le_mul_of_nonneg_left h4 (by positivity)) hR_eps_1)
      have h3 : (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ (1 / 4 + ε) := by
        rw [← Real.rpow_add hR_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      calc 2 * K_hb * (R : ℝ) ^ (ε / 16) + K_s * (R : ℝ) ^ (ε / 4)
          ≤ (2 * K_hb + K_s) * (R : ℝ) ^ (ε / 4) := by nlinarith only [h1, hK_hb]
        _ ≤ (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ (R : ℝ) ^ (1 / 4 + ε) := h3
        _ ≤ H := hH_big.le
    linarith only [hgap_x, hgap_y, hlog_a0b0_le, hlog_xy, hR_small_vs_H]
  have hPxy_ne : Pxy.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hPxy_sum_big
    linarith only [hH_pos, hPxy_sum_big]
  -- Pick `q₀ ∈ Pxy` maximizing `((x * y).factorization q : ℝ) * Real.log (q : ℝ)`!
  obtain ⟨q₀, hq₀_mem, hq₀_max⟩ :=
    Finset.exists_max_image Pxy (fun q => ((x * y).factorization q : ℝ) * Real.log (q : ℝ)) hPxy_ne
  have hq₀_big : (ε / 8) * H ≤ ((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ) := by
    have hsum_le : ∑ q ∈ Pxy, ((x * y).factorization q : ℝ) * Real.log (q : ℝ) ≤
        (Pxy.card : ℝ) * (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ)) := by
      calc _ ≤ ∑ _q ∈ Pxy, (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ)) :=
            Finset.sum_le_sum fun q hq => hq₀_max q hq
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h1 := le_trans hPxy_sum_big hsum_le
    have h2 : (Pxy.card : ℝ) * (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ)) ≤
        (8 / ε) * (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ)) :=
      mul_le_mul_of_nonneg_right hPxy_card_le (mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by
          rcases Finset.mem_union.mp hq₀_mem with h | h
          · exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).one_lt.le
          · exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).one_lt.le)))
    have h3 : H ≤ (8 / ε) * (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ)) := le_trans h1 h2
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ ε / 8 by positivity)
    have hcancel : (ε / 8) * (8 / ε) = 1 := by field_simp [hε_pos.ne']
    rw [← mul_assoc, hcancel, one_mul] at h4; exact h4
  -- Enumerate `Pxy` as `q : Fin s → ℕ` with `q ⟨0, hs⟩ = q₀`!
  set s : ℕ := Pxy.card
  have hs_pos : 1 ≤ s := Finset.Nonempty.card_pos hPxy_ne
  let e_rest : Fin (s - 1) ≃ ↑(Pxy.erase q₀) :=
    (Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem hq₀_mem]))
  let q_fn : Fin s → ℕ := fun k =>
    if hk : k.1 = 0 then q₀ else (e_rest ⟨k.1 - 1, by have := k.2; omega⟩ : ℕ)
  have hq_mem : ∀ k : Fin s, q_fn k ∈ Pxy := fun k => by
    dsimp only [q_fn]
    split_ifs with hk
    · exact hq₀_mem
    · exact Finset.mem_of_mem_erase (e_rest ⟨k.1 - 1, by have := k.2; omega⟩).2
  have hq_inj : Function.Injective q_fn := fun k₁ k₂ heq => by
    dsimp only [q_fn] at heq
    by_cases h1 : k₁.1 = 0 <;> by_cases h2 : k₂.1 = 0
    · exact Fin.ext (by omega)
    · simp only [h1, h2, ↓reduceDIte] at heq
      exact absurd heq.symm (Finset.mem_erase.mp (e_rest ⟨k₂.1 - 1, by have := k₂.2; omega⟩).2).1
    · simp only [h1, h2, ↓reduceDIte] at heq
      exact absurd heq (Finset.mem_erase.mp (e_rest ⟨k₁.1 - 1, by have := k₁.2; omega⟩).2).1
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hsub := e_rest.injective (Subtype.ext heq)
      have hv := congrArg Fin.val hsub
      exact Fin.ext (by simp at hv; omega)
  have hq_surj : ∀ q ∈ Pxy, ∃ k : Fin s, q_fn k = q := fun q hq => by
    by_cases hqq0 : q = q₀
    · exact ⟨⟨0, hs_pos⟩, by simp [q_fn, hqq0]⟩
    · let j := e_rest.symm ⟨q, Finset.mem_erase.mpr ⟨hqq0, hq⟩⟩
      refine ⟨⟨j.1 + 1, by have := j.2; omega⟩, ?_⟩
      dsimp only [q_fn]
      have hne0 : ¬ (j.1 + 1 = 0) := by omega
      simp only [hne0, ↓reduceDIte]
      have hidx : (⟨j.1 + 1 - 1, by have := j.2; omega⟩ : Fin (s - 1)) = j := Fin.ext (by simp)
      rw [hidx]; simp [j]
  have hq_prime : ∀ k : Fin s, (q_fn k).Prime := fun k => by
    rcases Finset.mem_union.mp (hq_mem k) with h | h
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have hq_ne_p : ∀ k : Fin s, q_fn k ≠ p := fun k heq => by
    rcases Finset.mem_union.mp (hq_mem k) with h | h
    · exact hp_ndvd_x (heq ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
    · exact hp_ndvd_y (heq ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
  let σ_fn : Fin s → ℤ := fun k => if q_fn k ∈ Px then 1 else -1
  have hσ_fn : ∀ k, σ_fn k = 1 ∨ σ_fn k = -1 := fun k => by
    dsimp only [σ_fn]; split_ifs <;> simp
  let e_fn : Fin s → ℕ := fun k => (x * y).factorization (q_fn k)
  have he_pos : ∀ k, 1 ≤ e_fn k := fun k => by
    have hmem : q_fn k ∈ (x * y).primeFactors := by
      rcases Finset.mem_union.mp (hq_mem k) with h | h
      · exact Nat.primeFactors_mono ⟨y, by ring⟩ (by positivity) (Finset.mem_filter.mp h).1
      · exact Nat.primeFactors_mono ⟨x, by ring⟩ (by positivity) (Finset.mem_filter.mp h).1
    exact Nat.Prime.factorization_pos_of_dvd (hq_prime k) (by positivity) (Nat.dvd_of_mem_primeFactors hmem)
  -- Verify `α = (s_α : ℚ) * (x : ℚ) / (y : ℚ)` matches the product form and `QValGe p m (α - 1)`!
  let s_α : ℤ := if x + y = z then -1 else 1
  have hs_α : s_α = 1 ∨ s_α = -1 := by dsimp only [s_α]; split_ifs <;> simp
  have hα_eq_xy : (s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
      (s_α : ℚ) * (x : ℚ) / (y : ℚ) := by
    have hprod_split : (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
        (∏ q ∈ Px, (q : ℚ) ^ x.factorization q) / (∏ q ∈ Py, (q : ℚ) ^ y.factorization q) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin s => q_fn k ∈ Px)]
      have h1 : ∏ k ∈ Finset.univ.filter (fun k : Fin s => q_fn k ∈ Px), (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ)) =
          ∏ q ∈ Px, (q : ℚ) ^ x.factorization q := by
        refine Finset.prod_bij (fun k _ => q_fn k) ?_ ?_ ?_ ?_
        · intro k hk; exact (Finset.mem_filter.mp hk).2
        · intro k₁ _ k₂ _ h; exact hq_inj h
        · intro q hq
          obtain ⟨k, rfl⟩ := hq_surj q (Finset.mem_union_left Py hq)
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hq⟩, rfl⟩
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
        · intro k hk
          have hnotx : q_fn k ∉ Px := (Finset.mem_filter.mp hk).2
          exact (Finset.mem_union.mp (hq_mem k)).resolve_left hnotx
        · intro k₁ _ k₂ _ h; exact hq_inj h
        · intro q hq
          obtain ⟨k, rfl⟩ := hq_surj q (Finset.mem_union_right Px hq)
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, Finset.disjoint_right.mp hdisj_Pxy hq⟩, rfl⟩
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
    have hx_q : (a₀ : ℚ) * (∏ q ∈ Px, (q : ℚ) ^ x.factorization q) = (x : ℚ) := by
      exact_mod_cast hx_fact
    have hy_q : (b₀ : ℚ) * (∏ q ∈ Py, (q : ℚ) ^ y.factorization q) = (y : ℚ) := by
      exact_mod_cast hy_fact
    have hb0_ne : (b₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hPy_ne : (∏ q ∈ Py, (q : ℚ) ^ y.factorization q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero)
    have hy_ne : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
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
  -- Now choose parameters `δ, K₁, U_max, B, Q, L`!
  set δ : ℝ := γ / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith only [hγ_pos]
  have hδ_lt1 : δ < 1 := by dsimp only [δ]; linarith only [hγ_le1]
  have hδ_ge : ε ^ 2 / 2000 ≤ δ := by dsimp only [δ]; linarith only [hγ_ge]
  -- Check `m ≥ 200 / ε` (in fact `m ≥ ε² R^(1/4 + ε) / (1000 log R)`):
  have hm_r_ge : (ε ^ 2 / 1000) * (H / Real.log (R : ℝ)) ≤ (m : ℝ) := by
    have h1 : (ε ^ 2 / 1000) * H ≤ (m : ℝ) * Real.log (p : ℝ) := by
      have := mul_le_mul_of_nonneg_right hγ_ge hH_pos.le
      rw [div_mul_cancel₀ _ hH_pos.ne'] at this; exact this
    have h2 : (m : ℝ) * Real.log (p : ℝ) ≤ (m : ℝ) * Real.log (R : ℝ) :=
      mul_le_mul_of_nonneg_left hlogp_le (Nat.cast_nonneg m)
    rw [mul_div_assoc', div_le_iff₀ hlogR_pos]; linarith only [h1, h2]
  have hR14_gt : 10000000000 / ε ^ 5 ≤ (R : ℝ) ^ (1 / 4 : ℝ) := by
    have hlog_le : Real.log (R : ℝ) ≤ 4 * (R : ℝ) ^ (1 / 4 : ℝ) := by
      have h := log_le_rpow_div_sub (by norm_num : (0 : ℝ) < 1 / 4) hR_pos
      linarith only [h, show (R : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) = 4 * (R : ℝ) ^ (1 / 4 : ℝ) by ring]
    -- Even stronger: `R^(ε/24) ≥ log R ≥ 10^10 / ε^5`, and `1/4 > ε/24`!
    have hmono : (R : ℝ) ^ (ε / 24) ≤ (R : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_le])
    exact le_trans hR_log_big (le_trans hR_eps_3 hmono)
  have hm_huge : 1000000 / ε ^ 3 ≤ (m : ℝ) := by
    have hH_div : (R : ℝ) ^ (1 / 4 + 23 * ε / 24) ≤ H / Real.log (R : ℝ) := by
      rw [le_div_iff₀ hlogR_pos]
      have hsplit : (R : ℝ) ^ (1 / 4 + 23 * ε / 24) * (R : ℝ) ^ (ε / 24) = (R : ℝ) ^ (1 / 4 + ε) := by
        rw [← Real.rpow_add hR_pos]; congr 1; ring
      calc (R : ℝ) ^ (1 / 4 + 23 * ε / 24) * Real.log (R : ℝ)
          ≤ (R : ℝ) ^ (1 / 4 + 23 * ε / 24) * (R : ℝ) ^ (ε / 24) := mul_le_mul_of_nonneg_left hR_eps_3 (by positivity)
        _ = (R : ℝ) ^ (1 / 4 + ε) := hsplit
        _ ≤ H := hH_big.le
    have hR14_le : (R : ℝ) ^ (1 / 4 : ℝ) ≤ (R : ℝ) ^ (1 / 4 + 23 * ε / 24) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
    have h1 := le_trans (mul_le_mul_of_nonneg_left (le_trans hR14_gt (le_trans hR14_le hH_div)) (by positivity)) hm_r_ge
    have h2 : 1000000 / ε ^ 3 ≤ (ε ^ 2 / 1000) * (10000000000 / ε ^ 5) := by
      have heq : (ε ^ 2 / 1000) * (10000000000 / ε ^ 5) = 10000000 / ε ^ 3 := by field_simp [hε_pos.ne']; ring
      rw [heq]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact le_trans h2 h1
  set K₁ : ℕ := ⌊(ε / 100) * (m : ℝ)⌋₊
  have hK1_ge : (ε / 200) * (m : ℝ) ≤ (K₁ : ℝ) := by
    have h1 : (ε / 100) * (m : ℝ) - 1 < (K₁ : ℝ) := Nat.sub_one_lt_floor _
    have h2 : 1 ≤ (ε / 200) * (m : ℝ) := by
      have h3 : (ε / 200) * (1000000 / ε ^ 3) = 5000 / ε ^ 2 := by field_simp [hε_pos.ne']; ring
      have h4 : (1 : ℝ) ≤ 5000 / ε ^ 2 := by
        rw [one_le_div (by positivity)]; have : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
      calc (1 : ℝ) ≤ 5000 / ε ^ 2 := h4
        _ = (ε / 200) * (1000000 / ε ^ 3) := h3.symm
        _ ≤ (ε / 200) * (m : ℝ) := mul_le_mul_of_nonneg_left hm_huge (by positivity)
    linarith only [h1, h2]
  have hK1_pos : 1 ≤ K₁ := by
    have h1 : (1 : ℝ) ≤ (K₁ : ℝ) := by
      have h2 : (1 : ℝ) ≤ (ε / 200) * (m : ℝ) := by
        have h3 : (ε / 200) * (1000000 / ε ^ 3) = 5000 / ε ^ 2 := by field_simp [hε_pos.ne']; ring
        have h4 : (1 : ℝ) ≤ 5000 / ε ^ 2 := by
          rw [one_le_div (by positivity)]; have : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
        exact le_trans h4 (by rw [← h3]; exact mul_le_mul_of_nonneg_left hm_huge (by positivity))
      linarith only [hK1_ge, h2]
    exact_mod_cast h1
  have hK1_le : (K₁ : ℝ) ≤ (ε / 100) * (m : ℝ) := Nat.floor_le (by positivity)
  set U_max : ℕ := ⌊(R : ℝ) ^ (1 / 4 + 2 * ε / 3)⌋₊
  have hU_ge_half : (1 / 2 : ℝ) * (R : ℝ) ^ (1 / 4 + 2 * ε / 3) ≤ (U_max : ℝ) := by
    have h1 : (R : ℝ) ^ (1 / 4 + 2 * ε / 3) - 1 < (U_max : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (2 : ℝ) ≤ (R : ℝ) ^ (1 / 4 + 2 * ε / 3) := by
      have h3 : (R : ℝ) ^ (1 / 4 : ℝ) ≤ (R : ℝ) ^ (1 / 4 + 2 * ε / 3) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      have h4 : (2 : ℝ) ≤ 10000000000 / ε ^ 5 := by
        rw [le_div_iff₀ (by positivity)]
        have : ε ^ 5 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
      exact le_trans h4 (le_trans hR14_gt h3)
    linarith only [h1, h2]
  have hU_pos : 1 ≤ U_max := by
    have h1 : (1 : ℝ) ≤ (U_max : ℝ) := by
      have h2 : (2 : ℝ) ≤ (R : ℝ) ^ (1 / 4 + 2 * ε / 3) := by
        have h3 : (R : ℝ) ^ (1 / 4 : ℝ) ≤ (R : ℝ) ^ (1 / 4 + 2 * ε / 3) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
        have h4 : (2 : ℝ) ≤ 10000000000 / ε ^ 5 := by
          rw [le_div_iff₀ (by positivity)]
          have : ε ^ 5 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
        exact le_trans h4 (le_trans hR14_gt h3)
      linarith only [hU_ge_half, h2]
    exact_mod_cast h1
  have hU_le : (U_max : ℝ) ≤ (R : ℝ) ^ (1 / 4 + 2 * ε / 3) := Nat.floor_le (by positivity)
  set B : ℕ := ⌈(500000 / ε ^ 4) * Real.log (R : ℝ)⌉₊
  have hB_ge : (500000 / ε ^ 4) * Real.log (R : ℝ) ≤ (B : ℝ) := Nat.le_ceil _
  have hlogR_ge2 : (2 : ℝ) ≤ Real.log (R : ℝ) := le_trans (by
    rw [le_div_iff₀ (by positivity)]
    have : ε ^ 5 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]) hR_log_big
  have h500k_ge1 : (1 : ℝ) ≤ 500000 / ε ^ 4 := by
    rw [one_le_div (by positivity)]
    have : ε ^ 4 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
  have hB_pos : 1 ≤ B := by
    have h1 : (1 : ℝ) ≤ (B : ℝ) := le_trans (by nlinarith only [hlogR_ge2, h500k_ge1]) hB_ge
    exact_mod_cast h1
  have hB_le : (B : ℝ) ≤ (1000000 / ε ^ 4) * Real.log (R : ℝ) := by
    have h1 : (B : ℝ) < (500000 / ε ^ 4) * Real.log (R : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (500000 / ε ^ 4) * Real.log (R : ℝ) := by nlinarith only [hlogR_ge2, h500k_ge1]
    have h3 : (500000 / ε ^ 4) * Real.log (R : ℝ) + (500000 / ε ^ 4) * Real.log (R : ℝ) =
        (1000000 / ε ^ 4) * Real.log (R : ℝ) := by ring
    linarith only [h1, h2, h3]
  -- Bound `16 * B^(s - 1) ≤ R^(ε / 12)`!
  have hBs_le : (16 : ℝ) * (B : ℝ) ^ (s - 1) ≤ (R : ℝ) ^ (ε / 12) := by
    have hs1_le : ((s - 1 : ℕ) : ℝ) ≤ 8 / ε := by
      have : (s - 1 : ℕ) ≤ s := Nat.sub_le s 1
      exact le_trans (by exact_mod_cast this) hPxy_card_le
    have h16_le : (16 : ℝ) ≤ (Real.log (R : ℝ)) ^ (4 : ℝ) := by
      have h1 : (2 : ℝ) ^ (4 : ℕ) ≤ (Real.log (R : ℝ)) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hlogR_ge2 4
      rw [← Real.rpow_natCast] at h1; norm_num at h1 ⊢; exact h1
    have hB_pow : (B : ℝ) ^ (s - 1) ≤
        (1000000 / ε ^ 4) ^ (8 / ε + 1) * (Real.log (R : ℝ)) ^ (8 / ε) := by
      have h1 : (B : ℝ) ^ (s - 1) ≤ ((1000000 / ε ^ 4) * Real.log (R : ℝ)) ^ (s - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg B) hB_le (s - 1)
      rw [mul_pow, ← Real.rpow_natCast (1000000 / ε ^ 4), ← Real.rpow_natCast (Real.log (R : ℝ))] at h1
      have h2 : (1000000 / ε ^ 4) ^ ((s - 1 : ℕ) : ℝ) ≤ (1000000 / ε ^ 4) ^ (8 / ε + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [h500k_ge1, show (1000000 / ε ^ 4) = 2 * (500000 / ε ^ 4) by ring])
          (by linarith only [hs1_le])
      have h3 : (Real.log (R : ℝ)) ^ ((s - 1 : ℕ) : ℝ) ≤ (Real.log (R : ℝ)) ^ (8 / ε) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogR_ge2]) hs1_le
      exact le_trans h1 (mul_le_mul h2 h3 (by positivity) (by positivity))
    have hadd : (Real.log (R : ℝ)) ^ (4 : ℝ) * (Real.log (R : ℝ)) ^ (8 / ε) =
        (Real.log (R : ℝ)) ^ (8 / ε + 4) := by
      rw [← Real.rpow_add hlogR_pos]; congr 1; ring
    calc (16 : ℝ) * (B : ℝ) ^ (s - 1)
        ≤ (Real.log (R : ℝ)) ^ (4 : ℝ) * ((1000000 / ε ^ 4) ^ (8 / ε + 1) * (Real.log (R : ℝ)) ^ (8 / ε)) :=
          mul_le_mul h16_le hB_pow (by positivity) (by positivity)
      _ = ((Real.log (R : ℝ)) ^ (4 : ℝ) * (Real.log (R : ℝ)) ^ (8 / ε)) * (1000000 / ε ^ 4) ^ (8 / ε + 1) := by ring
      _ = (Real.log (R : ℝ)) ^ (8 / ε + 4) * (1000000 / ε ^ 4) ^ (8 / ε + 1) := by rw [hadd]
      _ ≤ (R : ℝ) ^ (ε / 12) := hR_eps_2
  -- Choose `Q := max 4 ⌈8 * p * B^(s - 1) / U_max⌉₊`!
  set Q_raw : ℝ := (8 : ℝ) * (p : ℝ) * (B : ℝ) ^ (s - 1) / (U_max : ℝ)
  set Q : ℕ := max 4 ⌈Q_raw⌉₊
  have hQ_ge4 : 4 ≤ Q := le_max_left _ _
  have hQ_ge2 : 2 ≤ Q := by omega
  -- Check `Q < p`!
  have hQ_lt_p : Q < p := by
    have h4_lt_Re8 : (4 : ℝ) < (R : ℝ) ^ (ε / 8) := by
      have h3 : (R : ℝ) ^ (ε / 24) ≤ (R : ℝ) ^ (ε / 8) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      have h4 : (4 : ℝ) < 10000000000 / ε ^ 5 := by
        rw [lt_div_iff₀ (by positivity)]
        have : ε ^ 5 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
      exact lt_of_lt_of_le h4 (le_trans hR_log_big (le_trans hR_eps_3 h3))
    have hp_gt4 : 4 < p := by
      have h1 : (4 : ℝ) < (p : ℝ) := lt_trans h4_lt_Re8 hp_big
      exact_mod_cast h1
    have hceil_lt : ⌈Q_raw⌉₊ < p := by
      have hU_rpos : (0 : ℝ) < (U_max : ℝ) := by exact_mod_cast hU_pos
      have h1 : (8 : ℝ) * (B : ℝ) ^ (s - 1) / (U_max : ℝ) ≤ (R : ℝ) ^ (ε / 12) / (R : ℝ) ^ (1 / 4 + 2 * ε / 3) := by
        rw [div_le_div_iff₀ hU_rpos (Real.rpow_pos_of_pos hR_pos _)]
        have h2 := mul_le_mul hBs_le hU_ge_half (by positivity) (by positivity)
        linarith only [h2]
      have h2 : (R : ℝ) ^ (ε / 12) / (R : ℝ) ^ (1 / 4 + 2 * ε / 3) ≤ 1 / 2 := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hR_pos _)]
        have hmul : (R : ℝ) ^ (ε / 8) * (R : ℝ) ^ (ε / 12) = (R : ℝ) ^ (5 * ε / 24) := by
          rw [← Real.rpow_add hR_pos]; congr 1; ring
        have hle1 : (R : ℝ) ^ (5 * ε / 24) ≤ (R : ℝ) ^ (1 / 4 + 2 * ε / 3) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
        have h2le : (2 : ℝ) * (R : ℝ) ^ (ε / 12) ≤ (R : ℝ) ^ (ε / 8) * (R : ℝ) ^ (ε / 12) :=
          mul_le_mul_of_nonneg_right (by linarith only [h4_lt_Re8]) (by positivity)
        linarith only [h2le, hmul, hle1]
      have hQraw_eq : Q_raw = ((8 : ℝ) * (B : ℝ) ^ (s - 1) / (U_max : ℝ)) * (p : ℝ) := by dsimp only [Q_raw]; ring
      have hQ_le : Q_raw ≤ ((p - 1 : ℕ) : ℝ) := by
        have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ p)]; norm_num
        have hp_gt4_r : (4 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt4
        have hq1 : Q_raw ≤ (1 / 2 : ℝ) * (p : ℝ) := by
          rw [hQraw_eq]
          exact mul_le_mul_of_nonneg_right (le_trans h1 h2) (by positivity)
        linarith only [hq1, hp_sub, hp_gt4_r]
      have hceil_le : ⌈Q_raw⌉₊ ≤ p - 1 := Nat.ceil_le.mpr hQ_le
      omega
    exact max_lt hp_gt4 hceil_lt
  -- Check Pigeonhole: `(p - 1) * B^(s - 1) < U_max * ((Q - Q / 2 + 1) / 2)`!
  have hpigeon : (p - 1) * B ^ (s - 1) < U_max * ((Q - Q / 2 + 1) / 2) := by
    have hQ4 : Q / 4 ≤ (Q - Q / 2 + 1) / 2 := by omega
    have hQ_r_ge : Q_raw ≤ (Q : ℝ) := le_trans (Nat.le_ceil Q_raw) (by exact_mod_cast le_max_right 4 ⌈Q_raw⌉₊)
    have hQ4_r : (Q : ℝ) / 4 - 1 < ((Q / 4 : ℕ) : ℝ) := by
      have h1 : (Q : ℝ) < ((Q / 4 : ℕ) : ℝ) * 4 + 4 := by
        have hnat : Q < (Q / 4) * 4 + 4 := by omega
        exact_mod_cast hnat
      linarith only [h1]
    have hQ_div4_ge : (Q : ℝ) / 8 ≤ ((Q / 4 : ℕ) : ℝ) := by
      have hnat : Q ≤ 8 * (Q / 4) := by omega
      have hcast : (Q : ℝ) ≤ 8 * ((Q / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [hcast]
    have hU_rpos : (0 : ℝ) < (U_max : ℝ) := by exact_mod_cast hU_pos
    have hmul_r : ((p : ℝ) - 1) * (B : ℝ) ^ (s - 1) < (U_max : ℝ) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
      have h1 : (p : ℝ) * (B : ℝ) ^ (s - 1) ≤ (U_max : ℝ) * ((Q : ℝ) / 8) := by
        have h2 := mul_le_mul_of_nonneg_left hQ_r_ge hU_rpos.le
        have h3 : (U_max : ℝ) * Q_raw = 8 * (p : ℝ) * (B : ℝ) ^ (s - 1) := by
          dsimp only [Q_raw]; field_simp [hU_rpos.ne']
        linarith only [h2, h3]
      have h2 : (U_max : ℝ) * ((Q : ℝ) / 8) ≤ (U_max : ℝ) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (le_trans hQ_div4_ge (by exact_mod_cast hQ4)) hU_rpos.le
      have hB_pow_pos : (0 : ℝ) < (B : ℝ) ^ (s - 1) := pow_pos (by exact_mod_cast hB_pos) _
      linarith only [h1, h2, hB_pow_pos]
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hcast_lhs : (((p - 1) * B ^ (s - 1) : ℕ) : ℝ) = ((p : ℝ) - 1) * (B : ℝ) ^ (s - 1) := by
      push_cast [Nat.cast_sub hp1]; ring
    rw [← hcast_lhs] at hmul_r
    exact_mod_cast hmul_r
  -- Bound `log Q < (γ / (4 * (1 + ε / 10))) * log p`!
  have hlogQ_lt : Real.log (Q : ℝ) < (γ / (4 * (1 + ε / 10))) * Real.log (p : ℝ) := by
    have htarget_ge : (10 : ℝ) ≤ (γ / (4 * (1 + ε / 10))) * Real.log (p : ℝ) := by
      have h1 : ε ^ 2 / 1000 ≤ γ := hγ_ge
      have h2 : (4 * (1 + ε / 10)) ≤ 5 := by linarith only [hε_le]
      have h3 : (ε ^ 2 / 5000) ≤ γ / (4 * (1 + ε / 10)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith only [h1, h2]
      have h4 : (ε / 8) * (10000000000 / ε ^ 5) ≤ Real.log (p : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hR_log_big (by positivity)) hlogp_ge
      have h5 : (ε ^ 2 / 5000) * ((ε / 8) * (10000000000 / ε ^ 5)) = 250000 / ε ^ 2 := by
        field_simp [hε_pos.ne']; ring
      have h6 : (10 : ℝ) ≤ 250000 / ε ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; have : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
      calc (10 : ℝ) ≤ 250000 / ε ^ 2 := h6
        _ = (ε ^ 2 / 5000) * ((ε / 8) * (10000000000 / ε ^ 5)) := h5.symm
        _ ≤ (γ / (4 * (1 + ε / 10))) * Real.log (p : ℝ) := mul_le_mul h3 h4 (by positivity) (by positivity)
    by_cases hQ4_eq : Q = 4
    · rw [hQ4_eq]
      have hlog4 : Real.log (4 : ℝ) < 10 := by
        have h1 : (4 : ℝ) ≤ Real.exp 4 := by
          have := Real.add_one_le_exp (4 : ℝ); linarith only [this]
        have h2 := Real.log_le_log (by norm_num) h1; rw [Real.log_exp] at h2; linarith only [h2]
      push_cast; linarith only [hlog4, htarget_ge]
    · have hQ_eq_ceil : Q = ⌈Q_raw⌉₊ := by
        dsimp only [Q] at hQ4_eq ⊢; exact max_eq_right (by omega)
      have hQraw_ge3 : 3 ≤ Q_raw := by
        have hgt4 : 4 < ⌈Q_raw⌉₊ := by dsimp only [Q] at hQ4_eq; omega
        by_contra hlt; push Not at hlt
        have hle3 : ⌈Q_raw⌉₊ ≤ 3 := Nat.ceil_le.mpr hlt.le
        omega
      have hQ_le_2raw : (Q : ℝ) ≤ 2 * Q_raw := by
        rw [hQ_eq_ceil]
        have h1 : (⌈Q_raw⌉₊ : ℝ) < Q_raw + 1 := Nat.ceil_lt_add_one (by positivity)
        linarith only [h1, hQraw_ge3]
      -- `2 * Q_raw = 16 * p * B^(s-1) / U_max ≤ p * R^(ε/12) / (1/2 * R^(1/4 + 2ε/3)) = 2 * p * R^(-(1/4 + 7ε/12))`!
      have hQ_r_le : (Q : ℝ) ≤ 2 * (p : ℝ) * (R : ℝ) ^ (-(1 / 4 + 7 * ε / 12)) := by
        have hU_rpos : (0 : ℝ) < (U_max : ℝ) := by exact_mod_cast hU_pos
        have hsub : (R : ℝ) ^ (ε / 12) / (R : ℝ) ^ (1 / 4 + 2 * ε / 3) = (R : ℝ) ^ (-(1 / 4 + 7 * ε / 12)) := by
          rw [← Real.rpow_sub hR_pos]; congr 1; ring
        have h1 : 2 * Q_raw ≤ 2 * (p : ℝ) * ((R : ℝ) ^ (ε / 12) / (R : ℝ) ^ (1 / 4 + 2 * ε / 3)) := by
          dsimp only [Q_raw]
          have hdiv : (16 : ℝ) * (B : ℝ) ^ (s - 1) / (U_max : ℝ) ≤
              2 * ((R : ℝ) ^ (ε / 12) / (R : ℝ) ^ (1 / 4 + 2 * ε / 3)) := by
            rw [mul_div_assoc', div_le_div_iff₀ hU_rpos (Real.rpow_pos_of_pos hR_pos _)]
            have h2 := mul_le_mul hBs_le hU_ge_half (by positivity) (by positivity)
            linarith only [h2]
          have h3 := mul_le_mul_of_nonneg_left hdiv hp_rpos.le
          linarith only [h3, show (p : ℝ) * (16 * (B : ℝ) ^ (s - 1) / (U_max : ℝ)) = 2 * (8 * (p : ℝ) * (B : ℝ) ^ (s - 1) / (U_max : ℝ)) by ring,
            show (p : ℝ) * (2 * ((R : ℝ) ^ (ε / 12) / (R : ℝ) ^ (1 / 4 + 2 * ε / 3))) = 2 * (p : ℝ) * ((R : ℝ) ^ (ε / 12) / (R : ℝ) ^ (1 / 4 + 2 * ε / 3)) by ring]
        rw [hsub] at h1; exact le_trans hQ_le_2raw h1
      have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log 2 + Real.log (p : ℝ) - (1 / 4 + 7 * ε / 12) * Real.log (R : ℝ) := by
        have hQ_rpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
        have h1 := Real.log_le_log hQ_rpos hQ_r_le
        rw [Real.log_mul (mul_pos (by norm_num) hp_rpos).ne' (Real.rpow_pos_of_pos hR_pos _).ne',
            Real.log_mul (by norm_num) hp_rpos.ne', Real.log_rpow hR_pos] at h1
        linarith only [h1]
      have hlog2_le : Real.log (2 : ℝ) ≤ (ε / 12) * Real.log (R : ℝ) := by
        have h1 : Real.log (2 : ℝ) ≤ 1 := by
          have := Real.add_one_le_exp (1 : ℝ)
          have h2 := Real.log_le_log (by norm_num) (by linarith only [this] : (2 : ℝ) ≤ Real.exp 1)
          rwa [Real.log_exp] at h2
        have h2 : (1 : ℝ) ≤ (ε / 12) * (10000000000 / ε ^ 5) := by
          have heq : (ε / 12) * (10000000000 / ε ^ 5) = 10000000000 / (12 * ε ^ 4) := by field_simp [hε_pos.ne']
          rw [heq, one_le_div (by positivity)]
          have : ε ^ 4 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
        exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left hR_log_big (by positivity)))
      -- From `hp_good`: `log p - (1/4 + ε/2) * log R < (γ / (4 * (1 + ε / 10))) * log p`!
      have hp_good_mul : Real.log (p : ℝ) - (1 / 4 + ε / 2) * Real.log (R : ℝ) <
          (γ / (4 * (1 + ε / 10))) * Real.log (p : ℝ) := by
        have h1 := mul_lt_mul_of_pos_right hp_good hlogR_pos
        have hcancel : (1 - γ / (4 * (1 + ε / 10))) * (Real.log (p : ℝ) / Real.log (R : ℝ)) * Real.log (R : ℝ) =
            (1 - γ / (4 * (1 + ε / 10))) * Real.log (p : ℝ) := by field_simp [hlogR_pos.ne']
        rw [hcancel] at h1
        linarith only [h1]
      linarith only [hlogQ_le, hlog2_le, hp_good_mul]
  -- Bound `ξ_max := U_max / e_fn k0`!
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
    have h1 : (ε / 8) * H ≤ (e_fn k0 : ℝ) * Real.log (q₀ : ℝ) := by
      dsimp only [e_fn]; rw [hqk0_eq]; exact hq₀_big
    have h2 : (e_fn k0 : ℝ) * Real.log (q₀ : ℝ) ≤ (e_fn k0 : ℝ) * Real.log (R : ℝ) :=
      mul_le_mul_of_nonneg_left hlogq0_le (Nat.cast_nonneg _)
    rw [mul_div_assoc', div_le_iff₀ hlogR_pos]; linarith only [h1, h2]
  set ξ_max : ℝ := (U_max : ℝ) / (e_fn k0 : ℝ)
  have hξ_max_le : ξ_max ≤ (8 / ε) * Real.log (R : ℝ) * (R : ℝ) ^ (-(ε / 3)) := by
    have he0_rpos : (0 : ℝ) < (e_fn k0 : ℝ) := by exact_mod_cast he_pos k0
    have hH_ge : (R : ℝ) ^ (1 / 4 + ε) ≤ H := hH_big.le
    have he0_ge2 : (ε / 8) * ((R : ℝ) ^ (1 / 4 + ε) / Real.log (R : ℝ)) ≤ (e_fn k0 : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hH_ge hlogR_pos.le) (by positivity)) he0_big
    have hden_pos : 0 < (ε / 8) * ((R : ℝ) ^ (1 / 4 + ε) / Real.log (R : ℝ)) := by positivity
    calc ξ_max = (U_max : ℝ) / (e_fn k0 : ℝ) := rfl
      _ ≤ (R : ℝ) ^ (1 / 4 + 2 * ε / 3) / ((ε / 8) * ((R : ℝ) ^ (1 / 4 + ε) / Real.log (R : ℝ))) :=
          div_le_div₀ (by positivity) hU_le hden_pos he0_ge2
      _ = (8 / ε) * Real.log (R : ℝ) * ((R : ℝ) ^ (1 / 4 + 2 * ε / 3) / (R : ℝ) ^ (1 / 4 + ε)) := by
          field_simp [hε_pos.ne', hlogR_pos.ne']
      _ = (8 / ε) * Real.log (R : ℝ) * (R : ℝ) ^ (-(ε / 3)) := by
          rw [← Real.rpow_sub hR_pos]; congr 2; ring
  have hξ_tiny : ξ_max ≤ (ε / 1000) * δ := by
    -- `ξ_max ≤ (8/ε) * R^(ε/24) * R^(-ε/3) = (8/ε) * R^(-7ε/24) ≤ (ε/1000) * (ε²/2000) = ε³ / 2000000`!
    have h1 : ξ_max ≤ (8 / ε) * (R : ℝ) ^ (-(7 * ε / 24)) := by
      have hadd : (R : ℝ) ^ (ε / 24) * (R : ℝ) ^ (-(ε / 3)) = (R : ℝ) ^ (-(7 * ε / 24)) := by
        rw [← Real.rpow_add hR_pos]; congr 1; ring
      calc ξ_max ≤ (8 / ε) * Real.log (R : ℝ) * (R : ℝ) ^ (-(ε / 3)) := hξ_max_le
        _ ≤ (8 / ε) * (R : ℝ) ^ (ε / 24) * (R : ℝ) ^ (-(ε / 3)) := by gcongr
        _ = (8 / ε) * ((R : ℝ) ^ (ε / 24) * (R : ℝ) ^ (-(ε / 3))) := by ring
        _ = (8 / ε) * (R : ℝ) ^ (-(7 * ε / 24)) := by rw [hadd]
    have h2 : (8 / ε) * (R : ℝ) ^ (-(7 * ε / 24)) ≤ (ε / 1000) * (ε ^ 2 / 2000) := by
      rw [Real.rpow_neg hR_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hR_pos _)]
      have hdiv : 8 / ε / ((ε / 1000) * (ε ^ 2 / 2000)) = 16000000 / ε ^ 4 := by field_simp [hε_pos.ne']; ring
      have hR_big_7 : 16000000 / ε ^ 4 ≤ (R : ℝ) ^ (7 * ε / 24) := by
        -- `R^(7ε/24) = (R^(ε/12))^(7/2) ≥ R^(ε/12) * R^(ε/12)`!
        have hmono : (R : ℝ) ^ (ε / 12) ≤ (R : ℝ) ^ (7 * ε / 24) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
        have h16m : 16000000 / ε ^ 4 ≤ (K_hb + K_s) * (1000000000 / ε ^ 6) := by
          have hKs2 : (2 : ℝ) ≤ K_hb + K_s := by linarith only [hK_hb, hK_s]
          have hε2 : ε ^ 2 ≤ 1 / 100 := by nlinarith only [hε_pos, hε_le]
          have h100 : (16 : ℝ) ≤ 2000 / ε ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith only [hε2]
          calc 16000000 / ε ^ 4 = 16 * (1000000 / ε ^ 4) := by ring
            _ ≤ (2000 / ε ^ 2) * (1000000 / ε ^ 4) := mul_le_mul_of_nonneg_right h100 (by positivity)
            _ = 2 * (1000000000 / ε ^ 6) := by field_simp [hε_pos.ne']; ring
            _ ≤ (K_hb + K_s) * (1000000000 / ε ^ 6) := mul_le_mul_of_nonneg_right hKs2 (by positivity)
        exact le_trans h16m (le_trans hR_eps_1 hmono)
      have hmul := mul_le_mul_of_nonneg_left hR_big_7 (show (0 : ℝ) ≤ (ε / 1000) * (ε ^ 2 / 2000) by positivity)
      have hsimp : (ε / 1000) * (ε ^ 2 / 2000) * (16000000 / ε ^ 4) = 8 / ε := by field_simp [hε_pos.ne']; ring
      linarith only [hmul, hsimp]
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left hδ_ge (by positivity)))
  have hξ_small : 2 * ξ_max < δ := by
    have : 2 * ((ε / 1000) * δ) < δ := by nlinarith only [hε_pos, hε_le, hδ_pos]
    linarith only [hξ_tiny, this]
  -- Choose `L := ⌈((m + 2 * K₁ : ℕ) + 2 : ℝ) / (δ - 2 * ξ_max)⌉₊`!
  set N : ℕ := m + 2 * K₁
  set L : ℕ := ⌈((N : ℝ) + 2) / (δ - 2 * ξ_max)⌉₊
  have hL_ge : ((N : ℝ) + 2) / (δ - 2 * ξ_max) ≤ (L : ℝ) := Nat.le_ceil _
  have hL_pos : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ (L : ℝ) := by
      have h2 : (1 : ℝ) ≤ ((N : ℝ) + 2) / (δ - 2 * ξ_max) := by
        rw [one_le_div (by linarith only [hξ_small])]
        have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have : 0 ≤ ξ_max := by positivity
        linarith only [hδ_lt1, this]
      exact le_trans h2 hL_ge
    exact_mod_cast h1
  have hL_card : (N : ℝ) ≤ (δ - 2 * ξ_max) * (L : ℝ) - 1 := by
    have h1 := mul_le_mul_of_nonneg_left hL_ge (by linarith only [hξ_small] : 0 ≤ δ - 2 * ξ_max)
    rw [mul_div_cancel₀ _ (by linarith only [hξ_small] : δ - 2 * ξ_max ≠ 0)] at h1
    linarith only [h1]
  have hL_le : (L : ℝ) ≤ ((1 + ε / 25) / δ) * (m : ℝ) := by
    have hL_lt : (L : ℝ) < ((N : ℝ) + 2) / (δ - 2 * ξ_max) + 1 := Nat.ceil_lt_add_one (by
      exact div_nonneg (by positivity) (by linarith only [hξ_small]))
    have hN_le : (N : ℝ) + 2 ≤ (1 + 21 * ε / 1000) * (m : ℝ) := by
      have hN_cast : (N : ℝ) = (m : ℝ) + 2 * (K₁ : ℝ) := by dsimp only [N]; push_cast; ring
      have h2_le : (2 : ℝ) ≤ (ε / 1000) * (m : ℝ) := by
        have h1 : (ε / 1000) * (1000000 / ε ^ 3) = 1000 / ε ^ 2 := by field_simp [hε_pos.ne']; ring
        have h2 : (2 : ℝ) ≤ 1000 / ε ^ 2 := by
          rw [le_div_iff₀ (by positivity)]; have : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
        exact le_trans h2 (by rw [← h1]; exact mul_le_mul_of_nonneg_left hm_huge (by positivity))
      linarith only [hN_cast, hK1_le, h2_le]
    have hden_ge : (1 - ε / 500) * δ ≤ δ - 2 * ξ_max := by linarith only [hξ_tiny]
    have h1_le : (1 : ℝ) ≤ (ε / 1000) * (m : ℝ) / δ := by
      rw [le_div_iff₀ hδ_pos]
      have h2 : (1 : ℝ) ≤ (ε / 1000) * (m : ℝ) := by
        have h3 : (ε / 1000) * (1000000 / ε ^ 3) = 1000 / ε ^ 2 := by field_simp [hε_pos.ne']; ring
        have h4 : (1 : ℝ) ≤ 1000 / ε ^ 2 := by
          rw [one_le_div (by positivity)]; have : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
        exact le_trans h4 (by rw [← h3]; exact mul_le_mul_of_nonneg_left hm_huge (by positivity))
      linarith only [h2, hδ_lt1]
    have hdiv_le : ((N : ℝ) + 2) / (δ - 2 * ξ_max) ≤ ((1 + 21 * ε / 1000) / (1 - ε / 500)) * ((m : ℝ) / δ) := by
      rw [_root_.div_mul_div_comm]
      exact div_le_div₀ (by positivity) hN_le (by nlinarith only [hε_le, hδ_pos]) hden_ge
    have hfrac_le : (1 + 21 * ε / 1000) / (1 - ε / 500) + ε / 1000 ≤ 1 + ε / 25 := by
      have hden : 0 < 1 - ε / 500 := by linarith only [hε_le]
      have h1 : (1 + 21 * ε / 1000) / (1 - ε / 500) ≤ 1 + ε / 25 - ε / 1000 := by
        rw [div_le_iff₀ hden]; nlinarith only [hε_pos, hε_le]
      linarith only [h1]
    have hcomb : ((1 + 21 * ε / 1000) / (1 - ε / 500)) * ((m : ℝ) / δ) + (ε / 1000) * (m : ℝ) / δ ≤
        ((1 + ε / 25) / δ) * (m : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hfrac_le (div_nonneg (Nat.cast_nonneg m) hδ_pos.le)
      linarith only [h1, show ((1 + 21 * ε / 1000) / (1 - ε / 500) + ε / 1000) * ((m : ℝ) / δ) =
        ((1 + 21 * ε / 1000) / (1 - ε / 500)) * ((m : ℝ) / δ) + (ε / 1000) * (m : ℝ) / δ by ring,
        show (1 + ε / 25) * ((m : ℝ) / δ) = ((1 + ε / 25) / δ) * (m : ℝ) by ring]
    linarith only [hL_lt, hdiv_le, h1_le, hcomb]
  -- Now verify the final numeric contradiction `hcontra` of `filtered_sheared_contradiction_core`!
  refine filtered_sheared_contradiction_core (p := p) (s := s) (m := m) (K₁ := K₁) (L := L)
    (U_max := U_max) (B := B) (Q := Q) (a₀ := a₀) (b₀ := b₀) (s_α := s_α) (δ := δ)
    (q := q_fn) (e := e_fn) (σ := σ_fn)
    hs_pos hp hq_prime hq_inj hq_ne_p hσ_fn he_pos
    ha0_pos hb0_pos hp_ndvd_a0 hp_ndvd_b0 hs_α hm_pos hK1_pos hL_pos
    hU_pos hB_pos hQ_ge2 hQ_lt_p hδ_pos hδ_lt1 hpigeon hξ_small hL_card hα_cong ?_
  -- Goal: prove the `hcontra` inequality!
  dsimp only
  set W_B : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)
  set W_all : ℝ := ∑ k : Fin s, Real.log (q_fn k : ℝ)
  set α_r : ℝ := (a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ)))
  have hK1_rpos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK1_pos
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hN_le_2m : (N : ℝ) ≤ 2 * (m : ℝ) := by
    have h1 : (N : ℝ) = (m : ℝ) + 2 * (K₁ : ℝ) := by dsimp only [N]; push_cast; ring
    nlinarith only [h1, hK1_le, hε_le, hm_rpos]
  -- Useful upper bound `L ≤ (3000 / ε^2) * m`:
  have hL_crude : (L : ℝ) ≤ (3000 / ε ^ 2) * (m : ℝ) := by
    have h1 : (1 + ε / 25) / δ ≤ 3000 / ε ^ 2 := by
      rw [div_le_div_iff₀ hδ_pos (by positivity)]
      nlinarith only [hδ_ge, hε_pos, hε_le]
    exact le_trans hL_le (mul_le_mul_of_nonneg_right h1 hm_rpos.le)
  -- Term A: `N * log N ≤ (ε / 1000) * K₁ * m * log p`!
  have hTermA : (N : ℝ) * Real.log (N : ℝ) ≤ (ε / 1000) * ((K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ)) := by
    -- `log N ≤ log (2 m) ≤ log (2 R) ≤ 2 log R ≤ (16 / ε) * log p`!
    have hm_le_R : (m : ℝ) ≤ (R : ℝ) := by
      have h1 : (m : ℝ) * Real.log (p : ℝ) ≤ H := by
        have := mul_le_mul_of_nonneg_right hγ_le1 hH_pos.le
        dsimp only [γ] at this; rw [div_mul_cancel₀ _ hH_pos.ne', one_mul] at this; exact this
      have hlogp_ge1 : (1 : ℝ) ≤ Real.log (p : ℝ) := by
        have h2 : (1 : ℝ) ≤ (ε / 8) * (10000000000 / ε ^ 5) := by
          have heq : (ε / 8) * (10000000000 / ε ^ 5) = 1250000000 / ε ^ 4 := by field_simp [hε_pos.ne']; ring
          rw [heq, one_le_div (by positivity)]
          have : ε ^ 4 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
        exact le_trans h2 (le_trans (mul_le_mul_of_nonneg_left hR_log_big (by positivity)) hlogp_ge)
      nlinarith only [h1, hlogp_ge1, hR_H_le]
    have hlogN_le : Real.log (N : ℝ) ≤ (16 / ε) * Real.log (p : ℝ) := by
      have hN_rpos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
      have h1 : Real.log (N : ℝ) ≤ Real.log (2 * (R : ℝ)) :=
        Real.log_le_log hN_rpos (by linarith only [hN_le_2m, hm_le_R])
      rw [Real.log_mul (by norm_num) hR_pos.ne'] at h1
      have h2 : Real.log (2 : ℝ) ≤ Real.log (R : ℝ) := Real.log_le_log (by norm_num) hR_ge2
      have h3 : 2 * Real.log (R : ℝ) ≤ (16 / ε) * Real.log (p : ℝ) := by
        have h4 := mul_le_mul_of_nonneg_left hlogp_ge (show (0 : ℝ) ≤ 16 / ε by positivity)
        have h5 : (16 / ε) * ((ε / 8) * Real.log (R : ℝ)) = 2 * Real.log (R : ℝ) := by field_simp [hε_pos.ne']; ring
        linarith only [h4, h5]
      linarith only [h1, h2, h3]
    -- `N * (16 / ε) ≤ 32 / ε * m ≤ (ε / 1000) * (ε / 200 * m) * m = (ε² / 200000) * m^2` since `m ≥ 10^6 / ε^3`!
    have hcoeff : (N : ℝ) * (16 / ε) ≤ (ε / 1000) * ((K₁ : ℝ) * (m : ℝ)) := by
      have h1 : (N : ℝ) * (16 / ε) ≤ (32 / ε) * (m : ℝ) := by
        have := mul_le_mul_of_nonneg_right hN_le_2m (show (0 : ℝ) ≤ 16 / ε by positivity)
        linarith only [this, show (2 * (m : ℝ)) * (16 / ε) = (32 / ε) * (m : ℝ) by ring]
      have h2 : 32 / ε ≤ (ε / 1000) * ((ε / 200) * (m : ℝ)) := by
        have hm_10m : 10000000 / ε ^ 3 ≤ (m : ℝ) := by
          have hH_div : (R : ℝ) ^ (1 / 4 + 23 * ε / 24) ≤ H / Real.log (R : ℝ) := by
            rw [le_div_iff₀ hlogR_pos]
            have hsplit : (R : ℝ) ^ (1 / 4 + 23 * ε / 24) * (R : ℝ) ^ (ε / 24) = (R : ℝ) ^ (1 / 4 + ε) := by
              rw [← Real.rpow_add hR_pos]; congr 1; ring
            calc (R : ℝ) ^ (1 / 4 + 23 * ε / 24) * Real.log (R : ℝ)
                ≤ (R : ℝ) ^ (1 / 4 + 23 * ε / 24) * (R : ℝ) ^ (ε / 24) := mul_le_mul_of_nonneg_left hR_eps_3 (by positivity)
              _ = (R : ℝ) ^ (1 / 4 + ε) := hsplit
              _ ≤ H := hH_big.le
          have hR14_le : (R : ℝ) ^ (1 / 4 : ℝ) ≤ (R : ℝ) ^ (1 / 4 + 23 * ε / 24) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
          have h1 := le_trans (mul_le_mul_of_nonneg_left (le_trans hR14_gt (le_trans hR14_le hH_div)) (by positivity)) hm_r_ge
          have heq : (ε ^ 2 / 1000) * (10000000000 / ε ^ 5) = 10000000 / ε ^ 3 := by field_simp [hε_pos.ne']; ring
          rwa [heq] at h1
        have h3' : (ε / 1000) * ((ε / 200) * (10000000 / ε ^ 3)) = 50 / ε := by field_simp [hε_pos.ne']; ring
        have h4 : 32 / ε ≤ 50 / ε := div_le_div_of_nonneg_right (by norm_num) hε_pos.le
        calc 32 / ε ≤ 50 / ε := h4
          _ = (ε / 1000) * ((ε / 200) * (10000000 / ε ^ 3)) := h3'.symm
          _ ≤ (ε / 1000) * ((ε / 200) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_10m (by positivity)) (by positivity)
      calc (N : ℝ) * (16 / ε) ≤ (32 / ε) * (m : ℝ) := h1
        _ ≤ ((ε / 1000) * ((ε / 200) * (m : ℝ))) * (m : ℝ) := mul_le_mul_of_nonneg_right h2 hm_rpos.le
        _ ≤ ((ε / 1000) * (K₁ : ℝ)) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1_ge (by positivity)) hm_rpos.le
        _ = (ε / 1000) * ((K₁ : ℝ) * (m : ℝ)) := by ring
    calc (N : ℝ) * Real.log (N : ℝ)
        ≤ (N : ℝ) * ((16 / ε) * Real.log (p : ℝ)) := mul_le_mul_of_nonneg_left hlogN_le (Nat.cast_nonneg N)
      _ = ((N : ℝ) * (16 / ε)) * Real.log (p : ℝ) := by ring
      _ ≤ ((ε / 1000) * ((K₁ : ℝ) * (m : ℝ))) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hcoeff hlogp_pos.le
      _ = (ε / 1000) * ((K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ)) := by ring
  -- Term B: `N * L * log 2 ≤ (ε / 1000) * K₁ * m * log p`!
  have hTermB : (N : ℝ) * (L : ℝ) * Real.log 2 ≤ (ε / 1000) * ((K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ)) := by
    have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      have h1 := Real.log_le_log (by norm_num) (by linarith only [this] : (2 : ℝ) ≤ Real.exp 1)
      rwa [Real.log_exp] at h1
    have hNL : (N : ℝ) * (L : ℝ) ≤ (6000 / ε ^ 2) * (m : ℝ) ^ 2 := by
      calc (N : ℝ) * (L : ℝ) ≤ (2 * (m : ℝ)) * ((3000 / ε ^ 2) * (m : ℝ)) :=
            mul_le_mul hN_le_2m hL_crude (Nat.cast_nonneg L) (by positivity)
        _ = (6000 / ε ^ 2) * (m : ℝ) ^ 2 := by ring
    have hlogp_huge : (1200000000 / ε ^ 4) ≤ Real.log (p : ℝ) := by
      have h1 : (ε / 8) * (10000000000 / ε ^ 5) = 1250000000 / ε ^ 4 := by field_simp [hε_pos.ne']; ring
      have h2 : 1200000000 / ε ^ 4 ≤ 1250000000 / ε ^ 4 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact le_trans h2 (by rw [← h1]; exact le_trans (mul_le_mul_of_nonneg_left hR_log_big (by positivity)) hlogp_ge)
    calc (N : ℝ) * (L : ℝ) * Real.log 2
        ≤ (6000 / ε ^ 2) * (m : ℝ) ^ 2 * 1 := mul_le_mul hNL hlog2_le1 (Real.log_nonneg (by norm_num)) (by positivity)
      _ = (ε / 1000) * ((ε / 200) * (m : ℝ)) * (m : ℝ) * (1200000000 / ε ^ 4) := by field_simp [hε_pos.ne']; ring
      _ ≤ (ε / 1000) * (K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ) := by gcongr
      _ = (ε / 1000) * ((K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ)) := by ring
  -- Term C1: `(ξ_max * L + 1 + δ) * log (a₀ * b₀) ≤ (ε / 1000) * m * log p`!
  have hm_logp_eq : (m : ℝ) * Real.log (p : ℝ) = γ * H := by
    dsimp only [γ]; field_simp [hH_pos.ne']
  have hTermC1 : (ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤
      (ε / 1000) * ((m : ℝ) * Real.log (p : ℝ)) := by
    have hlog_ab_nn : 0 ≤ Real.log ((a₀ : ℝ) * (b₀ : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast Nat.mul_pos ha0_pos hb0_pos)
    have hpart1 : ξ_max * (L : ℝ) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ (ε / 2000) * ((m : ℝ) * Real.log (p : ℝ)) := by
      have hstep : ξ_max * (L : ℝ) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤
          ((24000 * K_s) / ε ^ 3) * (R : ℝ) ^ (-(ε / 12)) * Real.log (R : ℝ) * (m : ℝ) := by
        have hadd2 : (R : ℝ) ^ (-(ε / 3)) * (R : ℝ) ^ (ε / 4) = (R : ℝ) ^ (-(ε / 12)) := by
          rw [← Real.rpow_add hR_pos]; congr 1; ring
        calc ξ_max * (L : ℝ) * Real.log ((a₀ : ℝ) * (b₀ : ℝ))
            ≤ ((8 / ε) * Real.log (R : ℝ) * (R : ℝ) ^ (-(ε / 3))) * ((3000 / ε ^ 2) * (m : ℝ)) * (K_s * (R : ℝ) ^ (ε / 4)) := by gcongr
          _ = ((24000 * K_s) / ε ^ 3) * ((R : ℝ) ^ (-(ε / 3)) * (R : ℝ) ^ (ε / 4)) * Real.log (R : ℝ) * (m : ℝ) := by ring
          _ = ((24000 * K_s) / ε ^ 3) * (R : ℝ) ^ (-(ε / 12)) * Real.log (R : ℝ) * (m : ℝ) := by rw [hadd2]
      have hKs_bd : ((24000 * K_s) / ε ^ 3) * (R : ℝ) ^ (-(ε / 12)) ≤ ε ^ 2 / 16000 := by
        rw [Real.rpow_neg hR_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hR_pos _)]
        have h1 : (24000 * K_s) / ε ^ 3 ≤ (ε ^ 2 / 16000) * ((K_hb + K_s) * (1000000000 / ε ^ 6)) := by
          have hsimp : (ε ^ 2 / 16000) * ((K_hb + K_s) * (1000000000 / ε ^ 6)) = (62500 * (K_hb + K_s)) / ε ^ 4 := by
            field_simp [hε_pos.ne']; ring
          rw [hsimp]
          have h2 : 24000 * K_s * ε ≤ 62500 * (K_hb + K_s) := by nlinarith only [hK_hb, hK_s, hε_pos, hε_le]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [h2, show ε ^ 4 = ε * ε ^ 3 by ring, pow_pos hε_pos 3]
        exact le_trans h1 (mul_le_mul_of_nonneg_left hR_eps_1 (by positivity))
      calc ξ_max * (L : ℝ) * Real.log ((a₀ : ℝ) * (b₀ : ℝ))
          ≤ ((24000 * K_s) / ε ^ 3) * (R : ℝ) ^ (-(ε / 12)) * Real.log (R : ℝ) * (m : ℝ) := hstep
        _ ≤ (ε ^ 2 / 16000) * Real.log (R : ℝ) * (m : ℝ) := by gcongr
        _ = (ε / 2000) * ((m : ℝ) * ((ε / 8) * Real.log (R : ℝ))) := by ring
        _ ≤ (ε / 2000) * ((m : ℝ) * Real.log (p : ℝ)) := by gcongr
    have hpart2 : (1 + δ) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ (ε / 2000) * ((m : ℝ) * Real.log (p : ℝ)) := by
      rw [hm_logp_eq]
      have hR_add : (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ (1 / 4 + ε) := by
        rw [← Real.rpow_add hR_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      have h1 : 2 * K_s ≤ (ε / 2000) * (ε ^ 2 / 1000) * ((K_hb + K_s) * (1000000000 / ε ^ 6)) := by
        have hsimp : (ε / 2000) * (ε ^ 2 / 1000) * ((K_hb + K_s) * (1000000000 / ε ^ 6)) =
            (500 * (K_hb + K_s)) / ε ^ 3 := by field_simp [hε_pos.ne']; ring
        rw [hsimp, le_div_iff₀ (by positivity)]
        have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le])
        nlinarith only [hK_hb, hK_s, hε3]
      calc (1 + δ) * Real.log ((a₀ : ℝ) * (b₀ : ℝ))
          ≤ 2 * (K_s * (R : ℝ) ^ (ε / 4)) := mul_le_mul (by linarith only [hδ_lt1]) hlog_a0b0_le hlog_ab_nn (by norm_num)
        _ = (2 * K_s) * (R : ℝ) ^ (ε / 4) := by ring
        _ ≤ ((ε / 2000) * (ε ^ 2 / 1000) * (R : ℝ) ^ (ε / 12)) * (R : ℝ) ^ (ε / 4) :=
            mul_le_mul_of_nonneg_right (le_trans h1 (mul_le_mul_of_nonneg_left hR_eps_1 (by positivity))) (by positivity)
        _ = (ε / 2000) * (ε ^ 2 / 1000) * ((R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4)) := by ring
        _ ≤ (ε / 2000) * γ * (R : ℝ) ^ (1 / 4 + ε) := by gcongr
        _ ≤ (ε / 2000) * γ * H := by gcongr
        _ = (ε / 2000) * (γ * H) := by ring
    linarith only [hpart1, hpart2]
  -- Term C2: `δ * W_B ≤ (1 / 2) * m * log p`!
  have hTermC2 : δ * W_B ≤ (1 / 2 : ℝ) * ((m : ℝ) * Real.log (p : ℝ)) := by
    have hWB_le_H : W_B ≤ H := by
      have hWB_eq : W_B = ∑ q ∈ Py, (y.factorization q : ℝ) * Real.log (q : ℝ) := by
        dsimp only [W_B]
        refine Finset.sum_bij (fun k _ => q_fn k) ?_ ?_ ?_ ?_
        · intro k hk
          have hσm : σ_fn k = -1 := (Finset.mem_filter.mp hk).2
          have hnotx : q_fn k ∉ Px := fun hx' => by
            dsimp only [σ_fn] at hσm; rw [if_pos hx'] at hσm; omega
          exact (Finset.mem_union.mp (hq_mem k)).resolve_left hnotx
        · intro k₁ _ k₂ _ h; exact hq_inj h
        · intro q hq
          obtain ⟨k, rfl⟩ := hq_surj q (Finset.mem_union_right Px hq)
          have hnotx : q_fn k ∉ Px := Finset.disjoint_right.mp hdisj_Pxy hq
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by dsimp only [σ_fn]; exact if_neg hnotx⟩, rfl⟩
        · intro k hk
          have hσm : σ_fn k = -1 := (Finset.mem_filter.mp hk).2
          have hnotx : q_fn k ∉ Px := fun hx' => by
            dsimp only [σ_fn] at hσm; rw [if_pos hx'] at hσm; omega
          have hky : q_fn k ∈ Py := (Finset.mem_union.mp (hq_mem k)).resolve_left hnotx
          have hqx0 : x.factorization (q_fn k) = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hd =>
              (hq_prime k).not_dvd_one
                (hcop_xy ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hky).1))
          have hek : e_fn k = y.factorization (q_fn k) := by
            dsimp only [e_fn]; rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqx0, zero_add]
          rw [hek]
      have hlogy_ge : W_B ≤ Real.log (y : ℝ) := by
        rw [hWB_eq, log_eq_sum_factorization_mul_log (by omega)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ =>
          mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le))
      exact le_trans hlogy_ge hy_le_H
    rw [hm_logp_eq]; dsimp only [δ]
    have := mul_le_mul_of_nonneg_left hWB_le_H (show (0 : ℝ) ≤ γ / 2 by positivity)
    linarith only [this]
  -- Term C3: `δ * |log α_r| ≤ (ε / 1000) * m * log p`!
  have hTermC3 : δ * |Real.log α_r| ≤ (ε / 1000) * ((m : ℝ) * Real.log (p : ℝ)) := by
    have hα_r_eq : α_r = (x : ℝ) / (y : ℝ) := by
      have hcast := congrArg (fun u : ℚ => |(u : ℝ)|) hα_eq_xy
      have hs1 : |(s_α : ℝ)| = 1 := by rcases hs_α with h | h <;> rw [h] <;> norm_num
      have hlhs : |(((s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) : ℚ) : ℝ)| = α_r := by
        push_cast; dsimp only [α_r]
        rw [abs_mul, abs_div, abs_mul, hs1, one_mul,
            abs_of_pos (by exact_mod_cast ha0_pos : (0 : ℝ) < (a₀ : ℝ)),
            abs_of_pos (by exact_mod_cast hb0_pos : (0 : ℝ) < (b₀ : ℝ)),
            abs_of_pos (Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast (hq_prime k).pos) _)]
      have hrhs : |(((s_α : ℚ) * (x : ℚ) / (y : ℚ) : ℚ) : ℝ)| = (x : ℝ) / (y : ℝ) := by
        push_cast
        rw [abs_div, abs_mul, hs1, one_mul,
            abs_of_pos (by exact_mod_cast hx : (0 : ℝ) < (x : ℝ)),
            abs_of_pos (by exact_mod_cast hy : (0 : ℝ) < (y : ℝ))]
      rw [hlhs, hrhs] at hcast; exact hcast
    have habs_log_le : |Real.log α_r| ≤ K_hb * (R : ℝ) ^ (ε / 16) := by
      rw [hα_r_eq, Real.log_div (by exact_mod_cast (by omega : x ≠ 0)) (by exact_mod_cast (by omega : y ≠ 0)), abs_le]
      constructor <;> linarith only [hx_le_H, hy_le_H, hgap_x, hgap_y]
    have hKhb_le : K_hb * (R : ℝ) ^ (ε / 16) ≤ (ε / 500) * H := by
      have h1 : K_hb ≤ (ε / 500) * ((K_hb + K_s) * (1000000000 / ε ^ 6)) := by
        have hsimp : (ε / 500) * ((K_hb + K_s) * (1000000000 / ε ^ 6)) = (2000000 * (K_hb + K_s)) / ε ^ 5 := by
          field_simp [hε_pos.ne']; ring
        rw [hsimp, le_div_iff₀ (by positivity)]
        have : ε ^ 5 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le])
        nlinarith only [hK_hb, hK_s, this]
      have hadd : (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 16) ≤ (R : ℝ) ^ (1 / 4 + ε) := by
        rw [← Real.rpow_add hR_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      calc K_hb * (R : ℝ) ^ (ε / 16)
          ≤ ((ε / 500) * (R : ℝ) ^ (ε / 12)) * (R : ℝ) ^ (ε / 16) :=
            mul_le_mul_of_nonneg_right (le_trans h1 (mul_le_mul_of_nonneg_left hR_eps_1 (by positivity))) (by positivity)
        _ = (ε / 500) * ((R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 16)) := by ring
        _ ≤ (ε / 500) * (R : ℝ) ^ (1 / 4 + ε) := by gcongr
        _ ≤ (ε / 500) * H := by gcongr
    rw [hm_logp_eq]; dsimp only [δ]
    calc (γ / 2) * |Real.log α_r|
        ≤ (γ / 2) * (K_hb * (R : ℝ) ^ (ε / 16)) := mul_le_mul_of_nonneg_left habs_log_le (by positivity)
      _ ≤ (γ / 2) * ((ε / 500) * H) := mul_le_mul_of_nonneg_left hKhb_le (by positivity)
      _ = (ε / 1000) * (γ * H) := by ring
  -- Term C4: `(2 * L / B + 1) * W_all ≤ (ε / 1000) * m * log p`!
  have hTermC4 : (2 * (L : ℝ) / (B : ℝ) + 1) * W_all ≤ (ε / 1000) * ((m : ℝ) * Real.log (p : ℝ)) := by
    have hWall_le : W_all ≤ Real.log (R : ℝ) := by
      dsimp only [W_all]
      rw [← Real.log_prod (fun k _ => (Nat.cast_pos.mpr (hq_prime k).pos).ne')]
      have hprod_eq : (∏ k : Fin s, (q_fn k : ℝ)) = (∏ q ∈ Pxy, (q : ℝ)) := by
        refine Finset.prod_bij (fun k _ => q_fn k) (fun k _ => hq_mem k)
          (fun _ _ _ _ h => hq_inj h) (fun q hq => by obtain ⟨k, rfl⟩ := hq_surj q hq; exact ⟨k, Finset.mem_univ k, rfl⟩)
          (fun _ _ => rfl)
      rw [hprod_eq]
      refine Real.log_le_log (Finset.prod_pos fun q hq => by
        rcases Finset.mem_union.mp hq with h | h
        · exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos
        · exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos)
        (by rw [← Nat.cast_prod]; exact_mod_cast hPxy_prod_le)
    have hWall_nn : 0 ≤ W_all := Finset.sum_nonneg fun k _ => Real.log_nonneg (by exact_mod_cast (hq_prime k).one_lt.le)
    have h1 : (2 * (L : ℝ) / (B : ℝ)) * W_all ≤ (ε / 2000) * ((m : ℝ) * Real.log (p : ℝ)) := by
      have hB_rpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
      have h2L : 2 * (L : ℝ) ≤ (6000 / ε ^ 2) * (m : ℝ) := by
        linarith only [hL_crude, show 2 * ((3000 / ε ^ 2) * (m : ℝ)) = (6000 / ε ^ 2) * (m : ℝ) by ring]
      have hdiv : 2 * (L : ℝ) / (B : ℝ) ≤ (6000 / ε ^ 2) * (m : ℝ) / ((500000 / ε ^ 4) * Real.log (R : ℝ)) :=
        div_le_div₀ (by positivity) h2L (by positivity) hB_ge
      have h2 : (2 * (L : ℝ) / (B : ℝ)) * W_all ≤ (3 * ε ^ 2 / 250) * (m : ℝ) := by
        calc (2 * (L : ℝ) / (B : ℝ)) * W_all
            ≤ ((6000 / ε ^ 2) * (m : ℝ) / ((500000 / ε ^ 4) * Real.log (R : ℝ))) * Real.log (R : ℝ) :=
              mul_le_mul hdiv hWall_le hWall_nn (by positivity)
          _ = (3 * ε ^ 2 / 250) * (m : ℝ) := by field_simp [hε_pos.ne', hlogR_pos.ne']; ring
      have hlogp_ge100 : (100 : ℝ) ≤ Real.log (p : ℝ) := by
        have h3 : (100 : ℝ) ≤ (ε / 8) * (10000000000 / ε ^ 5) := by
          have heq : (ε / 8) * (10000000000 / ε ^ 5) = 1250000000 / ε ^ 4 := by field_simp [hε_pos.ne']; ring
          rw [heq, le_div_iff₀ (by positivity)]
          have : ε ^ 4 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
        exact le_trans h3 (le_trans (mul_le_mul_of_nonneg_left hR_log_big (by positivity)) hlogp_ge)
      have h3 : 3 * ε ^ 2 / 250 ≤ (ε / 2000) * 100 := by nlinarith only [hε_pos, hε_le]
      calc (2 * (L : ℝ) / (B : ℝ)) * W_all ≤ (3 * ε ^ 2 / 250) * (m : ℝ) := h2
        _ ≤ ((ε / 2000) * 100) * (m : ℝ) := mul_le_mul_of_nonneg_right h3 hm_rpos.le
        _ ≤ ((ε / 2000) * Real.log (p : ℝ)) * (m : ℝ) := by gcongr
        _ = (ε / 2000) * ((m : ℝ) * Real.log (p : ℝ)) := by ring
    have h2 : W_all ≤ (ε / 2000) * ((m : ℝ) * Real.log (p : ℝ)) := by
      have hlogR_le : Real.log (R : ℝ) ≤ (8 / ε) * Real.log (p : ℝ) := by
        have h3 := mul_le_mul_of_nonneg_left hlogp_ge (show (0 : ℝ) ≤ 8 / ε by positivity)
        have h4 : (8 / ε) * ((ε / 8) * Real.log (R : ℝ)) = Real.log (R : ℝ) := by field_simp [hε_pos.ne']
        linarith only [h3, h4]
      have h8_le : 8 / ε ≤ (ε / 2000) * (m : ℝ) := by
        have h3 : (ε / 2000) * (1000000 / ε ^ 3) = 500 / ε ^ 2 := by field_simp [hε_pos.ne']; ring
        have h4 : 8 / ε ≤ 500 / ε ^ 2 := by
          rw [div_le_div_iff₀ hε_pos (by positivity)]; nlinarith only [hε_pos, hε_le]
        exact le_trans h4 (by rw [← h3]; exact mul_le_mul_of_nonneg_left hm_huge (by positivity))
      calc W_all ≤ Real.log (R : ℝ) := hWall_le
        _ ≤ (8 / ε) * Real.log (p : ℝ) := hlogR_le
        _ ≤ ((ε / 2000) * (m : ℝ)) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right h8_le hlogp_pos.le
        _ = (ε / 2000) * ((m : ℝ) * Real.log (p : ℝ)) := by ring
    linarith only [h1, h2]
  -- Term C5: `L * log Q < (1 / 2 - ε / 40) * m * log p`!
  have hTermC5 : (L : ℝ) * Real.log (Q : ℝ) < (1 / 2 - ε / 40) * ((m : ℝ) * Real.log (p : ℝ)) := by
    have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))
    have h1 : (L : ℝ) * Real.log (Q : ℝ) < (L : ℝ) * ((γ / (4 * (1 + ε / 10))) * Real.log (p : ℝ)) :=
      mul_lt_mul_of_pos_left hlogQ_lt hL_rpos
    have h2 : (L : ℝ) * ((γ / (4 * (1 + ε / 10))) * Real.log (p : ℝ)) ≤
        ((1 + ε / 25) / (2 * (1 + ε / 10))) * ((m : ℝ) * Real.log (p : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hL_le (show (0 : ℝ) ≤ (γ / (4 * (1 + ε / 10))) * Real.log (p : ℝ) by positivity)
      have heq : ((1 + ε / 25) / δ) * (m : ℝ) * ((γ / (4 * (1 + ε / 10))) * Real.log (p : ℝ)) =
          ((1 + ε / 25) / (2 * (1 + ε / 10))) * ((m : ℝ) * Real.log (p : ℝ)) := by
        dsimp only [δ]; field_simp [hγ_pos.ne', (show (1 + ε / 10 : ℝ) ≠ 0 by positivity)]; ring
      rwa [heq] at hmul
    have h3 : (1 + ε / 25) / (2 * (1 + ε / 10)) ≤ 1 / 2 - ε / 40 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hε_pos, hε_le]
    have h4 : ((1 + ε / 25) / (2 * (1 + ε / 10))) * ((m : ℝ) * Real.log (p : ℝ)) ≤
        (1 / 2 - ε / 40) * ((m : ℝ) * Real.log (p : ℝ)) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    exact lt_of_lt_of_le h1 (le_trans h2 h4)
  -- Final assembly: `(1 - ε/50) * K₁ * m * log p < K₁ * m * log p`!
  have hsum_bot : (ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      δ * W_B + δ * |Real.log α_r| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      (2 * (L : ℝ) / (B : ℝ) + 1) * W_all + (L : ℝ) * Real.log (Q : ℝ) <
      (1 - ε / 50) * ((m : ℝ) * Real.log (p : ℝ)) := by
    have hgap : (ε / 1000 + 1 / 2 + ε / 1000 + ε / 1000 + (1 / 2 - ε / 40)) * ((m : ℝ) * Real.log (p : ℝ)) ≤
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

/-! ## Section 3: 주 정리 56.1 (`unconditional_global_abc_beat_one_fourth`) 및 주 정리 56.2 (`unconditional_global_frey_szpiro_beat_one_fourth`) -/

/-- 임의의 고정 상수 `A > 0`와 `α > 0`, `β > 0`에 대해 충분히 큰 `R`에서 `(log R)^α * A ≤ R^β`! -/
private lemma exists_thresh_log_rpow_le (A α β : ℝ) (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → (Real.log R) ^ α * A ≤ R ^ β := by
  set δ : ℝ := β / (2 * α)
  have hδ : 0 < δ := by positivity
  -- Since `log R ≤ R^δ / δ`, `(log R)^α ≤ R^(β/2) / δ^α`. Just make `(A / δ^α) ≤ R^(β/2)`!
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
  have hsplit : R ^ (β / 2) * R ^ (β / 2) = R ^ β := by
    rw [← Real.rpow_add hR_pos]; congr 1; ring
  calc (Real.log R) ^ α * A
      ≤ (R ^ (β / 2) / δ ^ α) * A := mul_le_mul_of_nonneg_right hpow_bd hA.le
    _ = R ^ (β / 2) * (A / δ ^ α) := by ring
    _ ≤ R ^ (β / 2) * R ^ (β / 2) := mul_le_mul_of_nonneg_left hA_le (by positivity)
    _ = R ^ β := hsplit

/-- **주 정리 56.1 (`unconditional_global_abc_beat_one_fourth` — 전역 `1/4 + ε` 장벽 격파!!)**:
임의의 $\varepsilon > 0$에 대해 상수 $C > 0$이 존재하여, 모든 서로소 양의 정수 $a + b = c$에 대해:
$$\log c \le C \cdot \operatorname{rad}(a b c)^{\frac{1}{4} + \varepsilon}.$$ -/
theorem unconditional_global_abc_beat_one_fourth :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (c : ℝ) ≤ C * ((rad (a * b * c) : ℝ) ^ ((1 : ℝ) / 4 + ε)) := by
  intro ε₀ hε₀
  -- WLOG shrink to `ε := min ε₀ (1 / 10)` so `0 < ε ≤ 1 / 10`!
  set ε : ℝ := min ε₀ (1 / 10)
  have hε_pos : 0 < ε := lt_min hε₀ (by norm_num)
  have hε_le : ε ≤ 1 / 10 := min_le_right _ _
  have hε_le_0 : ε ≤ ε₀ := min_le_left _ _
  -- Collect our already-verified global tools:
  -- 1. `unconditional_global_abc_beat_one_third` (for small `R` and `log c ≤ R`):
  obtain ⟨K0, hK0_pos, hK0⟩ := unconditional_global_abc_beat_one_third
  -- 2. `unconditional_hyperbalanced_prime_power_reduction` at exponent `ε / 4`:
  obtain ⟨K_hb, hKhb1, hKhb_raw⟩ := unconditional_hyperbalanced_prime_power_reduction (ε := ε / 4) (by positivity)
  have hKhb : ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
      Real.log (c : ℝ) ≤ K_hb * (rad (a * b * c) : ℝ) ^ (ε / 4) ∨
      (Real.log (c : ℝ) - Real.log (a : ℝ) ≤ K_hb * (rad (a * b * c) : ℝ) ^ ((ε / 4) / 4) ∧
       Real.log (c : ℝ) - Real.log (b : ℝ) ≤ K_hb * (rad (a * b * c) : ℝ) ^ ((ε / 4) / 4)) := fun a b c ha hb hcop habc => by
    rcases hKhb_raw a b c ha hb hcop habc with h1 | ⟨h2, h3, _, _, _⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h2, h3⟩
  -- 3. `unconditional_smooth_part_abc_bound` at exponent `ε / 8`:
  obtain ⟨K_s, hKs1, hKs⟩ := unconditional_smooth_part_abc_bound (ε := ε / 8) (by positivity)
  -- Compute explicit large-`R` threshold `R0 : ℕ` depending ONLY on `ε, K0, K_hb, K_s`!
  obtain ⟨T_eps2, hT2_ge2, hT2⟩ := exists_thresh_log_rpow_le
    ((1000000 / ε ^ 4) ^ (8 / ε + 1)) (8 / ε + 4) (ε / 12) (by positivity) (by positivity) (by positivity)
  obtain ⟨T_eps3, hT3_ge2, hT3⟩ := exists_thresh_log_rpow_le 1 1 (ε / 24) (by norm_num) (by norm_num) (by positivity)
  set R0_real : ℝ :=
    max (max (max (K0 ^ 2 + 1) (Real.exp (10000000000 / ε ^ 5)))
             (((K_hb + K_s) * (1000000000 / ε ^ 6)) ^ (12 / ε)))
        (max T_eps2 T_eps3)
  set R0 : ℕ := max 2 (⌈R0_real⌉₊ + 1)
  set C_small : ℝ := K0 * (R0 : ℝ) ^ ((1 : ℝ) / 3)
  set C_tot : ℝ := max C_small (max K_hb 1)
  have hC_ge1 : 1 ≤ C_tot := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C_tot, by linarith only [hC_ge1], ?_⟩
  intro a b c ha hb hcop habc
  set R : ℕ := rad (a * b * c)
  have hc1 : 1 ≤ c := by omega
  have hc2 : 2 ≤ c := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    exact le_trans hq0.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq0, dvd_mul_of_dvd_right hq0dvd (a * b), by positivity⟩)))
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR_r])
  -- It suffices to prove `log c ≤ C_tot * R^(1/4 + ε)` (since `ε ≤ ε₀`)!
  suffices hmain : Real.log (c : ℝ) ≤ C_tot * (R : ℝ) ^ ((1 : ℝ) / 4 + ε) by
    have hmono : (R : ℝ) ^ ((1 : ℝ) / 4 + ε) ≤ (R : ℝ) ^ ((1 : ℝ) / 4 + ε₀) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hε_le_0])
    exact le_trans hmain (mul_le_mul_of_nonneg_left hmono (by linarith only [hC_ge1]))
  -- Case 0: Small radical `R ≤ R0`!
  by_cases hR_small : R ≤ R0
  · have h1 := hK0 a b c ha hb hcop habc
    have hRle1 : (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) ≤ (R : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by norm_num)
    have hRle2 : (R : ℝ) ^ ((1 : ℝ) / 3) ≤ (R0 : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow hR_pos.le (by exact_mod_cast hR_small) (by norm_num)
    have hRpow1 : (1 : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 4 + ε) :=
      Real.one_le_rpow (by linarith only [hR_r]) (by positivity)
    have hCsm : C_small ≤ C_tot := le_max_left _ _
    calc Real.log (c : ℝ)
        ≤ K0 * (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) := h1
      _ ≤ K0 * (R0 : ℝ) ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_left (le_trans hRle1 hRle2) hK0_pos.le
      _ = C_small * 1 := by dsimp only [C_small]; ring
      _ ≤ C_tot * (R : ℝ) ^ ((1 : ℝ) / 4 + ε) := mul_le_mul hCsm hRpow1 (by norm_num) (by linarith only [hC_ge1])
  push Not at hR_small
  -- Extract all large-`R` threshold bounds from `R0 < R`!
  have hR_gt_real : R0_real < (R : ℝ) := by
    have h1 : (R0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_small
    have h2 : R0_real ≤ (⌈R0_real⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈R0_real⌉₊ : ℝ) + 1 ≤ (R0 : ℝ) := by exact_mod_cast le_max_right 2 (⌈R0_real⌉₊ + 1)
    linarith only [h1, h2, h3]
  have hR_log_big : 10000000000 / ε ^ 5 ≤ Real.log (R : ℝ) := by
    have h1 : Real.exp (10000000000 / ε ^ 5) ≤ (R : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hR_gt_real.le
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hR_eps_1 : (K_hb + K_s) * (1000000000 / ε ^ 6) ≤ (R : ℝ) ^ (ε / 12) := by
    have h1 : ((K_hb + K_s) * (1000000000 / ε ^ 6)) ^ (12 / ε) ≤ (R : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR_gt_real.le
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ ε / 12 by positivity)
    rw [← Real.rpow_mul (by positivity), show (12 / ε) * (ε / 12) = 1 by field_simp [hε_pos.ne'], Real.rpow_one] at h2
    exact h2
  have hR_eps_2 : (Real.log (R : ℝ)) ^ (8 / ε + 4) * (1000000 / ε ^ 4) ^ (8 / ε + 1) ≤ (R : ℝ) ^ (ε / 12) :=
    hT2 (R : ℝ) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR_gt_real.le)
  have hR_eps_3 : Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 24) := by
    have h1 := hT3 (R : ℝ) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR_gt_real.le)
    simpa only [Real.rpow_one, mul_one] using h1
  have hlogc_le_R : Real.log (c : ℝ) ≤ (R : ℝ) := by
    have h1 := hK0 a b c ha hb hcop habc
    have hR13_le : (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) ≤ (R : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by norm_num)
    have hK0_sq : K0 ^ 2 ≤ (R : ℝ) := by
      have hle : K0 ^ 2 + 1 ≤ R0_real := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
      linarith only [hle, hR_gt_real]
    have hK0_le : K0 ≤ (R : ℝ) ^ ((1 : ℝ) / 2) := by
      have hroot := Real.rpow_le_rpow (by positivity) hK0_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast K0 2, ← Real.rpow_mul hK0_pos.le] at hroot
      simpa only [show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] using hroot
    calc Real.log (c : ℝ) ≤ K0 * (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) := h1
      _ ≤ (R : ℝ) ^ ((1 : ℝ) / 2) * (R : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul hK0_le hR13_le (by positivity) (by positivity)
      _ = (R : ℝ) := by rw [← Real.rpow_add hR_pos, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
  -- Case 1: Height-balance alternative!
  rcases hKhb a b c ha hb hcop habc with hhb_bd | ⟨hgap_a, hgap_b⟩
  · have hC : K_hb ≤ C_tot := le_trans (le_max_left _ _) (le_max_right _ _)
    have hr : (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ ((1 : ℝ) / 4 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hε_pos])
    exact le_trans hhb_bd (mul_le_mul hC hr (by positivity) (by linarith only [hC_ge1]))
  -- Suppose for contradiction that `log c > C_tot * R^(1/4 + ε)` (hence `H := log c > R^(1/4 + ε)`)!
  by_contra hnot
  push Not at hnot
  set H : ℝ := Real.log (c : ℝ)
  have hH_big : (R : ℝ) ^ ((1 : ℝ) / 4 + ε) < H :=
    lt_of_le_of_lt (by
      have h1 := mul_le_mul_of_nonneg_right hC_ge1 (Real.rpow_nonneg hR_pos.le ((1 : ℝ) / 4 + ε))
      linarith only [h1]) hnot
  have hH_pos : 0 < H := lt_trans (Real.rpow_pos_of_pos hR_pos _) hH_big
  have hgap_a' : H - Real.log (a : ℝ) ≤ K_hb * (R : ℝ) ^ (ε / 16) := by
    simpa only [show (ε / 4) / 4 = ε / 16 by ring] using hgap_a
  have hgap_b' : H - Real.log (b : ℝ) ≤ K_hb * (R : ℝ) ^ (ε / 16) := by
    simpa only [show (ε / 4) / 4 = ε / 16 by ring] using hgap_b
  have hgap_c' : H - Real.log (c : ℝ) ≤ K_hb * (R : ℝ) ^ (ε / 16) := by rw [sub_self]; positivity
  -- Smooth part bound at `Y := R^(ε / 8)`:
  have hsmooth : ∑ q ∈ (a * b * c).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)),
      ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤ K_s * (R : ℝ) ^ (ε / 4) := by
    have h1 := hKs a b c ((R : ℝ) ^ (ε / 8)) ha hb hcop habc (by positivity)
    change ∑ q ∈ (a * b * c).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)),
        ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) ≤
        K_s * (R : ℝ) ^ (ε / 8) * (R : ℝ) ^ (ε / 8) at h1
    have hadd : (R : ℝ) ^ (ε / 8) * (R : ℝ) ^ (ε / 8) = (R : ℝ) ^ (ε / 4) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    rw [mul_assoc K_s, hadd] at h1; exact h1
  -- Define `P_big := {q ∈ (abc).primeFactors | R^(ε/8) < q}` and `P_dom := {q ∈ P_big | ε²/1000 ≤ γ_q}`!
  set P_big : Finset ℕ := (a * b * c).primeFactors.filter (fun q : ℕ => (R : ℝ) ^ (ε / 8) < (q : ℝ))
  let γ_fn : ℕ → ℝ := fun q => (((a * b * c).factorization q : ℝ) * Real.log (q : ℝ)) / H
  set P_dom : Finset ℕ := P_big.filter (fun q => ε ^ 2 / 1000 ≤ γ_fn q)
  have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  -- Prove `∑ q ∈ P_dom, γ_fn q ≥ 3 - ε / 50`!
  have hPbig_card_le : (P_big.card : ℝ) ≤ 8 / ε := by
    have hprod : ∏ q ∈ P_big, q ≤ R :=
      Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
    have h1 := card_large_primes_le hR_r (by positivity : (0 : ℝ) < ε / 8) hprod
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
        have h2 : 2 * K_hb + K_s ≤ (ε / 100) * ((K_hb + K_s) * (1000000000 / ε ^ 6)) := by
          have hsimp : (ε / 100) * ((K_hb + K_s) * (1000000000 / ε ^ 6)) = (10000000 * (K_hb + K_s)) / ε ^ 5 := by
            field_simp [hε_pos.ne']; ring
          rw [hsimp, le_div_iff₀ (by positivity)]
          have : ε ^ 5 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le])
          nlinarith only [hKhb1, hKs1, this]
        have hadd : (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ ((1 : ℝ) / 4 + ε) := by
          rw [← Real.rpow_add hR_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hε_pos])
        calc 2 * K_hb * (R : ℝ) ^ (ε / 16) + K_s * (R : ℝ) ^ (ε / 4)
            ≤ (2 * K_hb + K_s) * (R : ℝ) ^ (ε / 4) := by nlinarith only [h1, hKhb1]
          _ ≤ ((ε / 100) * (R : ℝ) ^ (ε / 12)) * (R : ℝ) ^ (ε / 4) :=
              mul_le_mul_of_nonneg_right (le_trans h2 (mul_le_mul_of_nonneg_left hR_eps_1 (by positivity))) (by positivity)
          _ = (ε / 100) * ((R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4)) := by ring
          _ ≤ (ε / 100) * (R : ℝ) ^ ((1 : ℝ) / 4 + ε) := by gcongr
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
  -- 3-Line Algebraic Pigeonhole: `∃ p ∈ P_dom` with `(1 - γ_p / (4 * (1 + ε/10))) * (log p / log R) < 1/4 + ε/2`!
  have hexists_good : ∃ p ∈ P_dom,
      (1 - γ_fn p / (4 * (1 + ε / 10))) * (Real.log (p : ℝ) / Real.log (R : ℝ)) < 1 / 4 + ε / 2 := by
    by_contra hnone
    push Not at hnone
    -- For every `q ∈ P_dom`, prove `γ_fn q ≤ 1` and `((1/4 + ε/2) / (1 + ε/20)) * (4/3 * γ_fn q) ≤ log q / log R`!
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
        ((1 / 4 + ε / 2) / (1 + ε / 20)) * ((4 : ℝ) / 3 * γ_fn q) ≤ Real.log (q : ℝ) / Real.log (R : ℝ) := fun q hq => by
      have hq_pf : q ∈ (a * b * c).primeFactors := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
      -- By pairwise coprimality, `q` divides exactly one of `a, b, c`, so `(a*b*c).factorization q * log q ≤ H`!
      have hγ_le1 : γ_fn q ≤ 1 := by
        dsimp only [γ_fn]; rw [div_le_one hH_pos]
        have hq_dvd : q ∣ a * b * c := Nat.dvd_of_mem_primeFactors hq_pf
        have hfac_le : (a * b * c).factorization q * Real.log (q : ℝ) ≤ H := by
          rcases hq_pr.dvd_mul.mp hq_dvd with hab_d | hc_d
          · rcases hq_pr.dvd_mul.mp hab_d with ha_d | hb_d
            · have hnb : ¬ q ∣ b := fun h => hq_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd ha_d h)
              have hnc : ¬ q ∣ c := fun h => hq_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd ha_d h)
              have heq : (a * b * c).factorization q = a.factorization q := by
                rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
                simp [Nat.factorization_eq_zero_of_not_dvd hnb, Nat.factorization_eq_zero_of_not_dvd hnc]
              rw [heq]
              have hle : q ^ a.factorization q ≤ a := Nat.le_of_dvd ha (Nat.ordProj_dvd a q)
              have hler : (q : ℝ) ^ a.factorization q ≤ (a : ℝ) := by exact_mod_cast hle
              have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hq_pr.pos) _) hler
              rw [Real.log_pow] at h1
              exact le_trans h1 (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (by omega : a ≤ c)))
            · have hna : ¬ q ∣ a := fun h => hq_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd h hb_d)
              have hnc : ¬ q ∣ c := fun h => hq_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hb_d h)
              have heq : (a * b * c).factorization q = b.factorization q := by
                rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
                simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnc]
              rw [heq]
              have hle : q ^ b.factorization q ≤ b := Nat.le_of_dvd hb (Nat.ordProj_dvd b q)
              have hler : (q : ℝ) ^ b.factorization q ≤ (b : ℝ) := by exact_mod_cast hle
              have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hq_pr.pos) _) hler
              rw [Real.log_pow] at h1
              exact le_trans h1 (Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c)))
          · have hna : ¬ q ∣ a := fun h => hq_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hc_d)
            have hnb : ¬ q ∣ b := fun h => hq_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hc_d)
            have heq : (a * b * c).factorization q = c.factorization q := by
              rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
              simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnb]
            rw [heq]
            have hle : q ^ c.factorization q ≤ c := Nat.le_of_dvd hc1 (Nat.ordProj_dvd c q)
            have hler : (q : ℝ) ^ c.factorization q ≤ (c : ℝ) := by exact_mod_cast hle
            have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hq_pr.pos) _) hler
            rwa [Real.log_pow] at h1
        exact hfac_le
      have hγ_nn : 0 ≤ γ_fn q := by
        dsimp only [γ_fn]; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast hq_pr.one_lt.le))) hH_pos.le
      have hfactor_le : 1 - γ_fn q / (4 * (1 + ε / 10)) ≤ (1 + ε / 20) * (1 - γ_fn q / 4) := by
        have hden : 0 < 1 + ε / 10 := by linarith only [hε_pos]
        have h1 : γ_fn q / 4 - γ_fn q / (4 * (1 + ε / 10)) = γ_fn q * (ε / 10) / (4 * (1 + ε / 10)) := by
          field_simp [hden.ne']; ring
        have h2 : γ_fn q * (ε / 10) / (4 * (1 + ε / 10)) ≤ (ε / 20) * (1 - γ_fn q / 4) := by
          rw [div_le_iff₀ (by positivity)]
          have hmul_nn : 0 ≤ (1 - γ_fn q / 4) * (ε * (ε / 10)) := mul_nonneg (by linarith only [hγ_le1]) (by positivity)
          nlinarith only [hγ_nn, hγ_le1, hε_pos, hε_le, hmul_nn]
        linarith only [h1, h2]
      have hpos1 : 0 < 1 - γ_fn q / (4 * (1 + ε / 10)) := by
        have : γ_fn q / (4 * (1 + ε / 10)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hγ_le1, hε_pos]
        linarith only [this]
      have hxq_ge : (1 / 4 + ε / 2) / ((1 + ε / 20) * (1 - γ_fn q / 4)) ≤ Real.log (q : ℝ) / Real.log (R : ℝ) := by
        have h1 : (1 / 4 + ε / 2) / (1 - γ_fn q / (4 * (1 + ε / 10))) ≤ Real.log (q : ℝ) / Real.log (R : ℝ) :=
          (div_le_iff₀' hpos1).mpr (hnone q hq)
        have h2 : (1 / 4 + ε / 2) / ((1 + ε / 20) * (1 - γ_fn q / 4)) ≤
            (1 / 4 + ε / 2) / (1 - γ_fn q / (4 * (1 + ε / 10))) :=
          div_le_div_of_nonneg_left (by positivity) hpos1 hfactor_le
        exact le_trans h2 h1
      have h43 := four_div_four_sub_ge hγ_nn hγ_le1
      have hcomb : ((1 / 4 + ε / 2) / (1 + ε / 20)) * ((4 : ℝ) / 3 * γ_fn q) ≤
          (1 / 4 + ε / 2) / ((1 + ε / 20) * (1 - γ_fn q / 4)) := by
        rw [show (1 / 4 + ε / 2) / ((1 + ε / 20) * (1 - γ_fn q / 4)) =
            ((1 / 4 + ε / 2) / (1 + ε / 20)) * (1 / (1 - γ_fn q / 4)) by
              field_simp [(by positivity : (1 + ε / 20 : ℝ) ≠ 0), (by linarith only [hγ_le1] : (1 - γ_fn q / 4 : ℝ) ≠ 0)]]
        exact mul_le_mul_of_nonneg_left h43 (by positivity)
      exact le_trans hcomb hxq_ge
    have hsum_ge : ((1 / 4 + ε / 2) / (1 + ε / 20)) * ((4 : ℝ) / 3 * (3 - ε / 50)) ≤
        ∑ q ∈ P_dom, (Real.log (q : ℝ) / Real.log (R : ℝ)) := by
      calc ((1 / 4 + ε / 2) / (1 + ε / 20)) * ((4 : ℝ) / 3 * (3 - ε / 50))
          ≤ ((1 / 4 + ε / 2) / (1 + ε / 20)) * ((4 : ℝ) / 3 * ∑ q ∈ P_dom, γ_fn q) := by gcongr
        _ = ∑ q ∈ P_dom, ((1 / 4 + ε / 2) / (1 + ε / 20)) * ((4 : ℝ) / 3 * γ_fn q) := by
            rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ ∑ q ∈ P_dom, (Real.log (q : ℝ) / Real.log (R : ℝ)) := Finset.sum_le_sum hterm_ge
    have hgt1 : 1 < ((1 / 4 + ε / 2) / (1 + ε / 20)) * ((4 : ℝ) / 3 * (3 - ε / 50)) := by
      rw [show ((1 / 4 + ε / 2) / (1 + ε / 20)) * ((4 : ℝ) / 3 * (3 - ε / 50)) =
          ((1 / 4 + ε / 2) * ((4 : ℝ) / 3 * (3 - ε / 50))) / (1 + ε / 20) by ring,
          one_lt_div (by positivity)]
      nlinarith only [hε_pos, hε_le]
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
    · -- `p ∣ a`: take `(x, y, z) = (c, b, a)` (`b + a = c`)!
      have hnb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd ha_d h)
      have hnc : ¬ p ∣ c := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd ha_d h)
      have hfac_eq : (a * b * c).factorization p = a.factorization p := by
        rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hnb, Nat.factorization_eq_zero_of_not_dvd hnc]
      have hγ_eq : γ_fn p = ((a.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_fn]; rw [hfac_eq]
      rw [hγ_eq] at hγ_p_ge hp_good
      have hmul_eq : c * b * a = a * b * c := by ring
      exact beat_one_fourth_kill_at_prime hc1 hb ha hcop_bc.symm hcop_ac.symm hcop.symm
        (Or.inr (by omega)) (by rw [hmul_eq]) hε_pos hε_le hH_pos hKhb1 hKs1
        (le_refl _) hlogb_le hloga_le hgap_c' hgap_b' (by rwa [hmul_eq])
        (Nat.mem_primeFactors.mpr ⟨hp_pr, ha_d, by omega⟩) hp_big hγ_p_ge hp_good hH_big
        hR_r hR_log_big hR_eps_1 hR_eps_2 hR_eps_3 hlogc_le_R
    · -- `p ∣ b`: take `(x, y, z) = (c, a, b)` (`a + b = c`)!
      have hna : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd h hb_d)
      have hnc : ¬ p ∣ c := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hb_d h)
      have hfac_eq : (a * b * c).factorization p = b.factorization p := by
        rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnc]
      have hγ_eq : γ_fn p = ((b.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_fn]; rw [hfac_eq]
      rw [hγ_eq] at hγ_p_ge hp_good
      have hmul_eq : c * a * b = a * b * c := by ring
      exact beat_one_fourth_kill_at_prime hc1 ha hb hcop_ac.symm hcop_bc.symm hcop
        (Or.inr (by omega)) (by rw [hmul_eq]) hε_pos hε_le hH_pos hKhb1 hKs1
        (le_refl _) hloga_le hlogb_le hgap_c' hgap_a' (by rwa [hmul_eq])
        (Nat.mem_primeFactors.mpr ⟨hp_pr, hb_d, by omega⟩) hp_big hγ_p_ge hp_good hH_big
        hR_r hR_log_big hR_eps_1 hR_eps_2 hR_eps_3 hlogc_le_R
  · -- `p ∣ c`: take `(x, y, z) = (a, b, c)` (`a + b = c`)!
    have hna : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hc_d)
    have hnb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hc_d)
    have hfac_eq : (a * b * c).factorization p = c.factorization p := by
      rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
      simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnb]
    have hγ_eq : γ_fn p = ((c.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_fn]; rw [hfac_eq]
    rw [hγ_eq] at hγ_p_ge hp_good
    exact beat_one_fourth_kill_at_prime ha hb hc1 hcop hcop_ac hcop_bc
      (Or.inl habc) rfl hε_pos hε_le hH_pos hKhb1 hKs1
      hloga_le hlogb_le (le_refl _) hgap_a' hgap_b' hsmooth
      (Nat.mem_primeFactors.mpr ⟨hp_pr, hc_d, by omega⟩) hp_big hγ_p_ge hp_good hH_big
      hR_r hR_log_big hR_eps_1 hR_eps_2 hR_eps_3 hlogc_le_R

/-- **주 정리 56.2 (`unconditional_global_frey_szpiro_beat_one_fourth` — Frey–Szpiro 전역 `1/4 + ε` 장벽 격파!!)**:
임의의 $\varepsilon > 0$에 대해 상수 $C > 0$이 존재하여, 모든 서로소 $a + b = c$의 Frey 타원곡선 $E_{a,b}$에 대해:
$$\log \max\!\bigl(|\Delta(E_{a,b})|,\, |c_4(E_{a,b})|^3\bigr)
  \le C \cdot \operatorname{rad}\bigl(\Delta(E_{a,b})\bigr)^{\frac{1}{4} + \varepsilon}.$$ -/
theorem unconditional_global_frey_szpiro_beat_one_fourth :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) ≤
          C * ((rad (freyCurve a b).Δ.natAbs : ℝ) ^ ((1 : ℝ) / 4 + ε)) := by
  intro ε hε
  obtain ⟨C0, hC0_pos, hC0⟩ := unconditional_global_abc_beat_one_fourth ε hε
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
  have hR1 : (1 : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 4 + ε) :=
    Real.one_le_rpow (by linarith only [hR_r]) (by positivity)
  dsimp only [R] at hR1
  linarith only [hlog_max, hlog110k, hmain, hR1]

end BeatOneFourth

end AbcResearch


