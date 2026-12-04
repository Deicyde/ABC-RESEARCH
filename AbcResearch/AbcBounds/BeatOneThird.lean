import Mathlib
import AbcResearch.AbcBounds.BeatStewartYu
import AbcResearch.Slab.ShearedDeterminantEngine

/-!
# 모듈 54: 25년 난제 `1/3` 지수 장벽 전역 격파 — $\log c \le C \cdot R^{\frac{1}{3} - \frac{1}{120000}}$ (`BeatOneThird`)

이 모듈은 모듈 53 (`ShearedDeterminantEngine`, 전단 $2K \times 2K$ 이항-지수 행렬식)과
모듈 50–52 (`PrimePowerConcentration`, `BeatStewartYu`)의 초균형 소수거듭제곱 환원을 결합하여,
**Stewart–Yu (2001) 이후 25년간 깨지지 않았던 `1/3` 지수 장벽 자체를 모든 서로소 양의 정수 삼중쌍에 대해
전역적으로 엄격히 격파**하는:
$$\exists C > 0,\quad \forall a + b = c \text{ (coprime)},\quad
  \log c \le C \cdot \operatorname{rad}(a b c)^{\frac{1}{3} - \frac{1}{120000}}$$
및 대응 Frey–Szpiro 정리를 `sorry` / `admit` / 커스텀 `axiom` 0개로 완벽히 형식 증명한다!

## 주 정리 (`sorry` 0개, 표준 공리만 사용)
1. **`unconditional_global_abc_beat_one_third`**:
   $$\exists C > 0,\quad \forall a + b = c \text{ (coprime)},\quad
     \log c \le C \cdot \operatorname{rad}(a b c)^{\frac{1}{3} - \frac{1}{120000}}.$$
2. **`unconditional_global_frey_szpiro_beat_one_third`**:
   $$\exists C > 0,\quad \forall a + b = c \text{ (coprime)},\quad
     \log \max\!\bigl(|\Delta(E_{a,b})|,\, |c_4(E_{a,b})|^3\bigr)
       \le C \cdot \operatorname{rad}(\Delta(E_{a,b}))^{\frac{1}{3} - \frac{1}{120000}}.$$
-/

namespace AbcResearch

open Nat Finset Matrix
open scoped Classical

section BeatOneThird

/-! ## Section 1: 전단 $2K \times 2K$ 행렬식 핵심 모순 엔진 (`sheared_det_contradiction_core`) -/

/-- `x ↦ ⌊-ξ * x + 1/2⌋`의 인접 차분은 `|ξ| ≤ 1/1000`일 때 `{0, sgn}` (`sgn ∈ {-1, 1}`)에만 놓인다. -/
private lemma sheared_index_step {ξ : ℝ} (hξ : |ξ| ≤ 1 / 1000) :
    ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧
      ∀ j : ℤ, ⌊-ξ * ((j + 1 : ℤ) : ℝ) + 1 / 2⌋ - ⌊-ξ * (j : ℝ) + 1 / 2⌋ = 0 ∨
               ⌊-ξ * ((j + 1 : ℤ) : ℝ) + 1 / 2⌋ - ⌊-ξ * (j : ℝ) + 1 / 2⌋ = sgn := by
  by_cases hξ_nn : 0 ≤ ξ
  · refine ⟨-1, Or.inr rfl, fun j => ?_⟩
    set x := -ξ * (j : ℝ) + 1 / 2
    have hx1 : -ξ * ((j + 1 : ℤ) : ℝ) + 1 / 2 = x - ξ := by push_cast; dsimp only [x]; ring
    rw [hx1]
    have hle : ⌊x - ξ⌋ ≤ ⌊x⌋ := Int.floor_mono (by linarith only [hξ_nn])
    have hge : ⌊x⌋ - 1 ≤ ⌊x - ξ⌋ := by
      have h1 := Int.floor_le x
      have hξ1 : ξ ≤ 1 := le_trans ((abs_le.mp hξ).2) (by norm_num)
      exact Int.le_floor.mpr (by push_cast; linarith only [h1, hξ1])
    omega
  · push Not at hξ_nn
    refine ⟨1, Or.inl rfl, fun j => ?_⟩
    set x := -ξ * (j : ℝ) + 1 / 2
    have hx1 : -ξ * ((j + 1 : ℤ) : ℝ) + 1 / 2 = x + (-ξ) := by push_cast; dsimp only [x]; ring
    rw [hx1]
    have hge : ⌊x⌋ ≤ ⌊x + (-ξ)⌋ := Int.floor_mono (by linarith only [hξ_nn])
    have hle : ⌊x + (-ξ)⌋ ≤ ⌊x⌋ + 1 := by
      have h1 := Int.lt_floor_add_one x
      have hξ1 : -ξ ≤ 1 := by have := (abs_le.mp hξ).1; linarith only [this]
      have hlt : x + (-ξ) < ((⌊x⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith only [h1, hξ1]
      have hlt_fl : ⌊x + (-ξ)⌋ < ⌊x⌋ + 2 := Int.floor_lt.mpr hlt
      omega
    omega

/-- 이항계수의 초등 상계: `choose n k ≤ 2 ^ n`. -/
private lemma choose_le_two_pow (n k : ℕ) : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := by
  have h1 : n.choose k ≤ 2 ^ n := by
    calc n.choose k ≤ ∑ j ∈ Finset.range (n + 1), n.choose j := by
          by_cases hkn : k ≤ n
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
      _ = 2 ^ n := Nat.sum_range_choose n
  exact_mod_cast h1

/-- **보조 정리 54.1 (`sheared_det_contradiction_core` — 전단 $2K \times 2K$ 행렬식 최종 모순 엔진)**:
초균형 소수거듭제곱 집중 조건 및 비둘기집 파라미터 조건이 만족되면,
$K = 8 m$ 전단 $2K \times 2K$ 행렬식의 $p$-진 부치 하계 $7.75 m^2 \ell$이
분모 소거 + 아르키메데스 상계 $7.62 m^2 \ell$을 엄격히 초과하여 모순(`False`)이 도출된다! -/
private lemma sheared_det_contradiction_core
    {p p_a p_b a₀ b₀ e_a e_b m U_max Q : ℕ} {s_α : ℤ} {H : ℝ}
    (hp : p.Prime) (hpa : p_a.Prime) (hpb : p_b.Prime)
    (hpa_p : p_a ≠ p) (hpb_p : p_b ≠ p) (hpa_pb : p_a ≠ p_b)
    (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀)
    (hpa_a0 : ¬ p_a ∣ a₀) (hpa_b0 : ¬ p_a ∣ b₀)
    (hp_a0 : ¬ p ∣ a₀) (hp_b0 : ¬ p ∣ b₀)
    (hs_α : s_α = 1 ∨ s_α = -1)
    (hea : 1 ≤ e_a) (heb : 1 ≤ e_b) (hm : 10000 ≤ m)
    (hU_pos : 1 ≤ U_max) (hU_lt : U_max < e_a)
    (hU_small : (U_max : ℝ) / (e_a : ℝ) ≤ 1 / 1000)
    (hQ_ge2 : 2 ≤ Q) (hQ_lt_p : Q < p) (hQ_lt_pa : Q < p_a) (hQ_lt_pb : Q < p_b)
    (hpigeon : (p - 1) * 1000000 < U_max * (Q - Q / 2 + 1))
    (hα_cong : QValGe p m ((s_α : ℚ) * (a₀ : ℚ) * (p_a : ℚ) ^ e_a / ((b₀ : ℚ) * (p_b : ℚ) ^ e_b) - 1))
    (hℓ_big : (100000 : ℝ) ≤ Real.log (p : ℝ))
    (hlogm_small : Real.log (16 * (m : ℝ)) ≤ (1 / 10000 : ℝ) * (m : ℝ) * Real.log (p : ℝ))
    (hQ_log : Real.log (Q : ℝ) ≤ (1 / 2000 : ℝ) * Real.log (p : ℝ))
    (hpb_log : Real.log (p_b : ℝ) ≤ (101 / 100 : ℝ) * Real.log (p : ℝ))
    (hH_le : H ≤ (1 + 1 / 10000 : ℝ) * (m : ℝ) * Real.log (p : ℝ))
    (hea_le_H : (e_a : ℝ) * Real.log (p_a : ℝ) ≤ H)
    (heb_le_H : (e_b : ℝ) * Real.log (p_b : ℝ) ≤ H)
    (hea_gap : H - (e_a : ℝ) * Real.log (p_a : ℝ) ≤ (1 / 10000 : ℝ) * (m : ℝ) * Real.log (p : ℝ))
    (heb_gap : H - (e_b : ℝ) * Real.log (p_b : ℝ) ≤ (1 / 10000 : ℝ) * (m : ℝ) * Real.log (p : ℝ))
    (hsmall_err : ((U_max : ℝ) / (e_a : ℝ)) *
      (Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        |Real.log (((a₀ : ℝ) * (p_a : ℝ) ^ e_a) / ((b₀ : ℝ) * (p_b : ℝ) ^ e_b))|) ≤
      (1 / 100000 : ℝ) * Real.log (p : ℝ)) :
    False := by
  set ℓ : ℝ := Real.log (p : ℝ)
  have hℓ_pos : 0 < ℓ := by linarith only [hℓ_big]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hea_pos : (0 : ℝ) < (e_a : ℝ) := by exact_mod_cast (by omega : 0 < e_a)
  have hpa_pos : (0 : ℝ) < (p_a : ℝ) := by exact_mod_cast hpa.pos
  have hpb_pos : (0 : ℝ) < (p_b : ℝ) := by exact_mod_cast hpb.pos
  have ha0_pos : (0 : ℝ) < (a₀ : ℝ) := by exact_mod_cast (by omega : 0 < a₀)
  have hb0_pos : (0 : ℝ) < (b₀ : ℝ) := by exact_mod_cast (by omega : 0 < b₀)
  have hlogpa_pos : 0 < Real.log (p_a : ℝ) := Real.log_pos (by exact_mod_cast hpa.one_lt)
  have hlogpb_pos : 0 < Real.log (p_b : ℝ) := Real.log_pos (by exact_mod_cast hpb.one_lt)
  have hH_pos : 0 < H := lt_of_lt_of_le (mul_pos hea_pos hlogpa_pos) hea_le_H
  -- Step 1: Construct auxiliary `β` via `exists_sheared_auxiliary_beta`!
  obtain ⟨u₁, u₂, d₁, d₂, hd1_lo, hd1_hi, hd2_lo, hd2_hi, hu1_lt, hδ₂_bd,
      hβ_ne0, hβ_ne1, hβ0, hβinv0, hβ1, hαβ_all⟩ :=
    exists_sheared_auxiliary_beta (e_b := e_b) hp hpa hpb hpa_p hpb_p hpa_pb hea hU_pos hU_lt
      (by norm_num : 1 ≤ 1000000) hQ_ge2 hQ_lt_p hQ_lt_pa hQ_lt_pb hpigeon
  set α : ℚ := (s_α : ℚ) * (a₀ : ℚ) * (p_a : ℚ) ^ e_a / ((b₀ : ℚ) * (p_b : ℚ) ^ e_b)
  set β : ℚ := (p_a : ℚ) ^ u₁ * (p_b : ℚ) ^ u₂ * (d₁ : ℚ) / (d₂ : ℚ)
  have hd1_pos : 0 < d₁ := by omega
  have hd2_pos : 0 < d₂ := by omega
  have hd1_rpos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd1_pos
  have hd2_rpos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast hd2_pos
  have hpa_ne_q : (p_a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpa.ne_zero
  have hpb_ne_q : (p_b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpb.ne_zero
  have ha0_ne_q : (a₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0_ne_q : (b₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne_q : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd1_pos.ne'
  have hd2_ne_q : (d₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd2_pos.ne'
  have hsα_ne_q : (s_α : ℚ) ≠ 0 := by rcases hs_α with rfl | rfl <;> norm_num
  have hα_ne0 : α ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hsα_ne_q ha0_ne_q) (pow_ne_zero _ hpa_ne_q))
      (mul_ne_zero hb0_ne_q (pow_ne_zero _ hpb_ne_q))
  have hp_ndvd_pa : ¬ p ∣ p_a := fun hd => hpa_p ((Nat.prime_dvd_prime_iff_eq hp hpa).mp hd).symm
  have hp_ndvd_pb : ¬ p ∣ p_b := fun hd => hpb_p ((Nat.prime_dvd_prime_iff_eq hp hpb).mp hd).symm
  have hp_ndvd_d1 : ¬ p ∣ d₁ := Nat.not_dvd_of_pos_of_lt hd1_pos (lt_of_le_of_lt hd1_hi hQ_lt_p)
  have hp_ndvd_d2 : ¬ p ∣ d₂ := Nat.not_dvd_of_pos_of_lt hd2_pos (lt_of_le_of_lt hd2_hi hQ_lt_p)
  have hα0 : QValGe p 0 α := by
    refine ⟨s_α * (a₀ : ℤ) * (p_a : ℤ) ^ e_a, b₀ * p_b ^ e_b,
      fun hd => (hp.dvd_mul.mp hd).elim hp_b0 (fun h => hp_ndvd_pb (hp.dvd_of_dvd_pow h)),
      Nat.mul_pos (by omega) (pow_pos hpb.pos _), ?_⟩
    dsimp only [α]; push_cast; ring
  have hαinv0 : QValGe p 0 α⁻¹ := by
    refine ⟨s_α * (b₀ : ℤ) * (p_b : ℤ) ^ e_b, a₀ * p_a ^ e_a,
      fun hd => (hp.dvd_mul.mp hd).elim hp_a0 (fun h => hp_ndvd_pa (hp.dvd_of_dvd_pow h)),
      Nat.mul_pos (by omega) (pow_pos hpa.pos _), ?_⟩
    dsimp only [α]; rw [inv_div]; push_cast
    rcases hs_α with rfl | rfl <;> (push_cast; field_simp [ha0_ne_q, hpa_ne_q])
  -- Step 2: Set `K := 8 * m`, `ξ := u₁ / e_a`, `i j := ⌊-ξ * j + 1/2⌋`, extract nonzero `2K × 2K` minor!
  set K : ℕ := 8 * m
  have hK1 : 1 ≤ K := by omega
  have hK_r : (K : ℝ) = 8 * (m : ℝ) := by dsimp only [K]; push_cast; ring
  set ξ : ℝ := (u₁ : ℝ) / (e_a : ℝ)
  have hξ_abs_le_U : |ξ| ≤ (U_max : ℝ) / (e_a : ℝ) := by
    dsimp only [ξ]
    rw [abs_div, abs_of_pos hea_pos]
    have hu1_r : |(u₁ : ℝ)| ≤ (U_max : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast hu1_lt.le
    exact div_le_div_of_nonneg_right hu1_r hea_pos.le
  have hξ_le : |ξ| ≤ 1 / 1000 := le_trans hξ_abs_le_U hU_small
  let i : ℤ → ℤ := fun j => ⌊-ξ * (j : ℝ) + 1 / 2⌋
  obtain ⟨sgn, hsgn, hstep⟩ := sheared_index_step hξ_le
  have hαβ_ne : α ^ sgn * β ≠ 1 := by
    have ⟨h1, h2⟩ := hαβ_all s_α a₀ b₀ hs_α ha₀ hb₀ hpa_a0 hpa_b0
    rcases hsgn with rfl | rfl
    · simpa only [zpow_one] using h1
    · simpa only [_root_.zpow_neg_one] using h2
  obtain ⟨T, hT_inj, hT_range, hdet_ne⟩ :=
    exists_nonzero_minor_sheared_2K hK1 hα_ne0 hβ_ne0 hβ_ne1 hαβ_ne i hstep
  obtain ⟨v, hv_quad, hdet_val⟩ :=
    det_sheared_2K_padic_val_ge hp hα_ne0 hβ_ne0 hα0 hαinv0 hα_cong hβ0 hβinv0 hβ1 i T hT_range
  -- Step 3: Clear denominators of `det M_T` with a `p`-adic unit `D_rat`!
  let Tset : Finset ℤ := Finset.univ.image T
  have hTset_card : Tset.card = 2 * K := by
    rw [Finset.card_image_of_injective _ hT_inj, Finset.card_univ, Fintype.card_fin]
  have hTset_sub : Tset ⊆ Finset.Ico (-2 * (K : ℤ)) (2 * (K : ℤ)) := fun j hj => by
    rcases Finset.mem_image.mp hj with ⟨c, _, rfl⟩
    exact Finset.mem_Ico.mpr (hT_range c)
  let Ksubs : Finset (Finset ℤ) := Tset.powersetCard K
  have hKsubs_ne : Ksubs.Nonempty := by
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (by rw [hTset_card]; omega : K ≤ Tset.card)
    exact ⟨A, Finset.mem_powersetCard.mpr ⟨hA_sub, hA_card⟩⟩
  let Ea : Finset ℤ → ℤ := fun A => ∑ j ∈ A, (i j * (e_a : ℤ) + j * u₁)
  let Eb : Finset ℤ → ℤ := fun A => ∑ j ∈ A, (-i j * (e_b : ℤ) + j * u₂)
  set Ea_min : ℤ := Ksubs.inf' hKsubs_ne Ea
  set Eb_min : ℤ := Ksubs.inf' hKsubs_ne Eb
  obtain ⟨B_bot, hB_bot_mem, hB_bot_eq⟩ := Finset.exists_mem_eq_inf' hKsubs_ne Ea
  obtain ⟨A_top, hA_top_mem, hA_top_eq⟩ := Finset.exists_mem_eq_inf' hKsubs_ne Eb
  let I_one : ℕ := Tset.sup fun j => (i j).natAbs
  let I_max : ℕ := K * I_one
  let J_max : ℕ := 2 * K * K
  let D_rat : ℚ := (p_a : ℚ) ^ (-Ea_min) * (p_b : ℚ) ^ (-Eb_min) *
      ((a₀ : ℚ) * (b₀ : ℚ)) ^ I_max * ((d₁ : ℚ) * (d₂ : ℚ)) ^ J_max
  have hD_pos : (0 : ℚ) < D_rat := by
    dsimp only [D_rat]
    have h1 : (0 : ℚ) < (p_a : ℚ) := Nat.cast_pos.mpr hpa.pos
    have h2 : (0 : ℚ) < (p_b : ℚ) := Nat.cast_pos.mpr hpb.pos
    have h3 : (0 : ℚ) < (a₀ : ℚ) := Nat.cast_pos.mpr (by omega)
    have h4 : (0 : ℚ) < (b₀ : ℚ) := Nat.cast_pos.mpr (by omega)
    have h5 : (0 : ℚ) < (d₁ : ℚ) := Nat.cast_pos.mpr hd1_pos
    have h6 : (0 : ℚ) < (d₂ : ℚ) := Nat.cast_pos.mpr hd2_pos
    positivity
  have hD_val : QValGe p 0 D_rat := by
    have hpa0 : QValGe p 0 (p_a : ℚ) := QValGe_nat p hp p_a
    have hpa_inv0 : QValGe p 0 (p_a : ℚ)⁻¹ := ⟨1, p_a, hp_ndvd_pa, hpa.pos, by simp⟩
    have hpb0 : QValGe p 0 (p_b : ℚ) := QValGe_nat p hp p_b
    have hpb_inv0 : QValGe p 0 (p_b : ℚ)⁻¹ := ⟨1, p_b, hp_ndvd_pb, hpb.pos, by simp⟩
    have h1 := QValGe_zpow_zero hp hpa0 hpa_inv0 (-Ea_min)
    have h2 := QValGe_zpow_zero hp hpb0 hpb_inv0 (-Eb_min)
    have h3 : QValGe p 0 (((a₀ : ℚ) * (b₀ : ℚ)) ^ I_max) := by
      have hm0 := QValGe_mul hp (QValGe_nat p hp a₀) (QValGe_nat p hp b₀)
      have hp0 := QValGe_pow hp hm0 I_max
      rw [Nat.zero_mul] at hp0; exact hp0
    have h4 : QValGe p 0 (((d₁ : ℚ) * (d₂ : ℚ)) ^ J_max) := by
      have hm0 := QValGe_mul hp (QValGe_nat p hp d₁) (QValGe_nat p hp d₂)
      have hp0 := QValGe_pow hp hm0 J_max
      rw [Nat.zero_mul] at hp0; exact hp0
    simpa only [add_zero] using QValGe_mul hp (QValGe_mul hp (QValGe_mul hp h1 h2) h3) h4
  -- Prove `D_rat * (shearedMatrix K α β i T).det` is an EXACT integer `Δ_int : ℤ`!
  have hΔ_is_int : ∃ Δ_int : ℤ, (Δ_int : ℚ) = D_rat * (shearedMatrix K α β i T).det := by
    rw [Matrix.det_apply, Finset.mul_sum]
    suffices hterm : ∀ σ : Equiv.Perm (Fin (2 * K)),
        ∃ N : ℤ, (N : ℚ) = D_rat * ((Equiv.Perm.sign σ : ℤ) • ∏ c : Fin (2 * K), shearedMatrix K α β i T (σ c) c) by
      choose N hN using hterm
      refine ⟨∑ σ : Equiv.Perm (Fin (2 * K)), N σ, ?_⟩
      rw [Int.cast_sum]
      exact Finset.sum_congr rfl fun σ _ => hN σ
    intro σ
    let Cbot : Finset (Fin (2 * K)) := Finset.univ.filter fun c => ¬ (σ c).val < K
    let A : Finset ℤ := Cbot.image T
    have hA_sub : A ⊆ Tset := Finset.image_subset_image (Finset.subset_univ Cbot)
    have hCbot_card : Cbot.card = K := by
      calc Cbot.card = (Finset.univ.filter (fun r : Fin (2 * K) => ¬ r.val < K)).card :=
            Finset.card_bij (fun c _ => σ c)
              (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
              (fun a _ b _ hab => σ.injective hab)
              (fun r hr => ⟨σ.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hr).2⟩, by simp⟩)
        _ = (Finset.univ : Finset (Fin K)).card :=
            Finset.card_bij (fun r _ => (⟨r.val - K, by omega⟩ : Fin K))
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb hab => by
                have ha' : ¬ a.val < K := (Finset.mem_filter.mp ha).2
                have hb' : ¬ b.val < K := (Finset.mem_filter.mp hb).2
                have hv : a.val - K = b.val - K := by have := congr_arg Fin.val hab; simpa using this
                exact Fin.ext (by omega))
              (fun k _ => ⟨⟨K + k.val, by have := k.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by simp)⟩)
        _ = K := by simp
    have hA_card : A.card = K := by
      rw [Finset.card_image_of_injective _ hT_inj, hCbot_card]
    have hA_mem : A ∈ Ksubs := Finset.mem_powersetCard.mpr ⟨hA_sub, hA_card⟩
    -- Factor out integer binomial product from `∏ c, shearedMatrix ... (σ c) c`!
    let binInt : ℤ := ∏ c : Fin (2 * K),
      if (σ c).val < K then ((T c + 2 * (K : ℤ)).toNat.choose (σ c).val : ℤ)
      else ((T c + 2 * (K : ℤ)).toNat.choose ((σ c).val - K) : ℤ)
    have hprod_split : (∏ c : Fin (2 * K), shearedMatrix K α β i T (σ c) c) =
        (binInt : ℚ) * ∏ j ∈ A, (α ^ (i j) * β ^ j) := by
      have h1 : (∏ c : Fin (2 * K), shearedMatrix K α β i T (σ c) c) =
          (∏ c : Fin (2 * K), (if (σ c).val < K then (((T c + 2 * (K : ℤ)).toNat.choose (σ c).val : ℕ) : ℚ)
            else (((T c + 2 * (K : ℤ)).toNat.choose ((σ c).val - K) : ℕ) : ℚ))) *
          (∏ c : Fin (2 * K), (if (σ c).val < K then (1 : ℚ) else α ^ (i (T c)) * β ^ (T c))) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun c _ => ?_
        dsimp only [shearedMatrix]
        by_cases h : (σ c).val < K
        · simp [h]
        · simp [h]; ring
      rw [h1]
      congr 1
      · dsimp only [binInt]; rw [Int.cast_prod]
        refine Finset.prod_congr rfl fun c _ => ?_
        by_cases h : (σ c).val < K <;> simp [h]
      · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c : Fin (2 * K) => (σ c).val < K)]
        have htop1 : (∏ c ∈ Finset.univ.filter (fun c : Fin (2 * K) => (σ c).val < K),
            if (σ c).val < K then (1 : ℚ) else α ^ (i (T c)) * β ^ (T c)) = 1 :=
          Finset.prod_eq_one fun c hc => by simp [(Finset.mem_filter.mp hc).2]
        rw [htop1, one_mul]
        have hbot_eq : (∏ c ∈ Cbot, if (σ c).val < K then (1 : ℚ) else α ^ (i (T c)) * β ^ (T c)) =
            ∏ c ∈ Cbot, (α ^ (i (T c)) * β ^ (T c)) :=
          Finset.prod_congr rfl fun c hc => by simp [(Finset.mem_filter.mp hc).2]
        rw [hbot_eq, Finset.prod_image (fun a _ b _ hab => hT_inj hab)]
    -- Rewrite `∏ j ∈ A, (α ^ (i j) * β ^ j)` by prime/integer exponents!
    have hγ_prod : (∏ j ∈ A, (α ^ (i j) * β ^ j)) =
        (s_α : ℚ) ^ (∑ j ∈ A, i j) *
        (p_a : ℚ) ^ (Ea A) * (p_b : ℚ) ^ (Eb A) *
        (a₀ : ℚ) ^ (∑ j ∈ A, i j) * (b₀ : ℚ) ^ (-(∑ j ∈ A, i j)) *
        (d₁ : ℚ) ^ (∑ j ∈ A, j) * (d₂ : ℚ) ^ (-(∑ j ∈ A, j)) := by
      have hsingle : ∀ j : ℤ, α ^ (i j) * β ^ j =
          (s_α : ℚ) ^ (i j) * (p_a : ℚ) ^ (i j * (e_a : ℤ) + j * u₁) *
          (p_b : ℚ) ^ (-i j * (e_b : ℤ) + j * u₂) *
          (a₀ : ℚ) ^ (i j) * (b₀ : ℚ) ^ (-i j) * (d₁ : ℚ) ^ j * (d₂ : ℚ) ^ (-j) := fun j => by
        dsimp only [α, β]
        rw [div_zpow, div_zpow, mul_zpow, mul_zpow, mul_zpow, mul_zpow, mul_zpow,
            ← zpow_natCast (p_a : ℚ) e_a, ← zpow_natCast (p_b : ℚ) e_b,
            ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_mul,
            div_eq_mul_inv, div_eq_mul_inv, mul_inv,
            ← _root_.zpow_neg, ← _root_.zpow_neg, ← _root_.zpow_neg]
        have hpa_comb : (p_a : ℚ) ^ ((e_a : ℤ) * i j) * (p_a : ℚ) ^ (u₁ * j) =
            (p_a : ℚ) ^ (i j * (e_a : ℤ) + j * u₁) := by
          rw [← zpow_add₀ hpa_ne_q]; congr 1; ring
        have hpb_comb : (p_b : ℚ) ^ (-((e_b : ℤ) * i j)) * (p_b : ℚ) ^ (u₂ * j) =
            (p_b : ℚ) ^ (-i j * (e_b : ℤ) + j * u₂) := by
          rw [← zpow_add₀ hpb_ne_q]; congr 1; ring
        calc (s_α : ℚ) ^ i j * (a₀ : ℚ) ^ i j * (p_a : ℚ) ^ ((e_a : ℤ) * i j) *
              ((b₀ : ℚ) ^ (-i j) * (p_b : ℚ) ^ (-((e_b : ℤ) * i j))) *
              ((p_a : ℚ) ^ (u₁ * j) * (p_b : ℚ) ^ (u₂ * j) * (d₁ : ℚ) ^ j * (d₂ : ℚ) ^ (-j))
            = (s_α : ℚ) ^ i j * ((p_a : ℚ) ^ ((e_a : ℤ) * i j) * (p_a : ℚ) ^ (u₁ * j)) *
              ((p_b : ℚ) ^ (-((e_b : ℤ) * i j)) * (p_b : ℚ) ^ (u₂ * j)) *
              (a₀ : ℚ) ^ i j * (b₀ : ℚ) ^ (-i j) * (d₁ : ℚ) ^ j * (d₂ : ℚ) ^ (-j) := by ring
          _ = _ := by rw [hpa_comb, hpb_comb]
      have hprod_zpow : ∀ (x : ℚ), x ≠ 0 → ∀ (g : ℤ → ℤ),
          (∏ j ∈ A, x ^ (g j)) = x ^ (∑ j ∈ A, g j) := fun x hx g => by
        induction A using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]
      simp_rw [hsingle]
      repeat rw [Finset.prod_mul_distrib]
      rw [hprod_zpow _ hsα_ne_q, hprod_zpow _ hpa_ne_q, hprod_zpow _ hpb_ne_q,
          hprod_zpow _ ha0_ne_q, hprod_zpow _ hb0_ne_q, hprod_zpow _ hd1_ne_q, hprod_zpow _ hd2_ne_q]
      rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    -- Check all 6 exponents after multiplying by `D_rat` are nonnegative integers!
    have hEa_ge : 0 ≤ Ea A - Ea_min := sub_nonneg.mpr (Finset.inf'_le Ea hA_mem)
    have hEb_ge : 0 ≤ Eb A - Eb_min := sub_nonneg.mpr (Finset.inf'_le Eb hA_mem)
    have hI_bd : (∑ j ∈ A, i j).natAbs ≤ I_max := by
      have h1 : (∑ j ∈ A, i j).natAbs ≤ ∑ j ∈ A, (i j).natAbs := by
        have := Finset.abs_sum_le_sum_abs (f := i) (s := A)
        zify; simpa only [Int.natCast_natAbs] using this
      have h2 : ∑ j ∈ A, (i j).natAbs ≤ A.card * I_one := by
        calc ∑ j ∈ A, (i j).natAbs ≤ ∑ _j ∈ A, I_one :=
              Finset.sum_le_sum fun j hj => Finset.le_sup (f := fun j => (i j).natAbs) (hA_sub hj)
          _ = A.card * I_one := by rw [Finset.sum_const, smul_eq_mul]
      rw [hA_card] at h2; exact le_trans h1 h2
    have hJ_bd : (∑ j ∈ A, j).natAbs ≤ J_max := by
      have h1 : (∑ j ∈ A, j).natAbs ≤ ∑ j ∈ A, j.natAbs := by
        have := Finset.abs_sum_le_sum_abs (f := fun j : ℤ => j) (s := A)
        zify; simpa only [Int.natCast_natAbs] using this
      have h2 : ∑ j ∈ A, j.natAbs ≤ A.card * (2 * K) := by
        calc ∑ j ∈ A, j.natAbs ≤ ∑ _j ∈ A, (2 * K) := Finset.sum_le_sum fun j hj => by
              have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (hTset_sub (hA_sub hj))
              omega
          _ = A.card * (2 * K) := by rw [Finset.sum_const, smul_eq_mul]
      rw [hA_card] at h2
      have hJeq : K * (2 * K) = J_max := by dsimp only [J_max]; ring
      omega
    have hI_add : 0 ≤ (I_max : ℤ) + ∑ j ∈ A, i j := by omega
    have hI_sub : 0 ≤ (I_max : ℤ) - ∑ j ∈ A, i j := by omega
    have hJ_add : 0 ≤ (J_max : ℤ) + ∑ j ∈ A, j := by omega
    have hJ_sub : 0 ≤ (J_max : ℤ) - ∑ j ∈ A, j := by omega
    have hsα_zpow : ∃ s_pow : ℤ, (s_pow : ℚ) = (s_α : ℚ) ^ (∑ j ∈ A, i j) := by
      rcases hs_α with rfl | rfl
      · exact ⟨1, by simp⟩
      · refine ⟨if Even (∑ j ∈ A, i j).natAbs then 1 else -1, ?_⟩
        rw [Int.cast_neg, Int.cast_one]
        have h1 : ((-1 : ℚ) ^ (∑ j ∈ A, i j)) = (-1 : ℚ) ^ (∑ j ∈ A, i j).natAbs := by
          cases hsum : ∑ j ∈ A, i j with
          | ofNat n => simp [Int.ofNat_eq_natCast]
          | negSucc n => simp [zpow_negSucc, ← inv_pow]
        rw [h1]
        by_cases he : Even (∑ j ∈ A, i j).natAbs
        · simp [he, he.neg_one_pow]
        · simp [he, (Nat.not_even_iff_odd.mp he).neg_one_pow]
    obtain ⟨s_pow, hs_pow⟩ := hsα_zpow
    refine ⟨(Equiv.Perm.sign σ : ℤ) * binInt * s_pow *
        (p_a : ℤ) ^ (Ea A - Ea_min).toNat * (p_b : ℤ) ^ (Eb A - Eb_min).toNat *
        (a₀ : ℤ) ^ ((I_max : ℤ) + ∑ j ∈ A, i j).toNat *
        (b₀ : ℤ) ^ ((I_max : ℤ) - ∑ j ∈ A, i j).toNat *
        (d₁ : ℤ) ^ ((J_max : ℤ) + ∑ j ∈ A, j).toNat *
        (d₂ : ℤ) ^ ((J_max : ℤ) - ∑ j ∈ A, j).toNat, ?_⟩
    rw [hprod_split, hγ_prod, zsmul_eq_mul]
    push_cast
    rw [hs_pow]
    have htoNat_zpow : ∀ (x : ℚ) (e : ℤ), 0 ≤ e → x ^ e.toNat = x ^ e := fun x e he => by
      rw [← zpow_natCast, Int.toNat_of_nonneg he]
    rw [htoNat_zpow _ _ hEa_ge, htoNat_zpow _ _ hEb_ge,
        htoNat_zpow _ _ hI_add, htoNat_zpow _ _ hI_sub,
        htoNat_zpow _ _ hJ_add, htoNat_zpow _ _ hJ_sub]
    dsimp only [D_rat]
    rw [mul_pow, mul_pow, ← zpow_natCast (a₀ : ℚ), ← zpow_natCast (b₀ : ℚ),
        ← zpow_natCast (d₁ : ℚ), ← zpow_natCast (d₂ : ℚ)]
    have hpa_m : (p_a : ℚ) ^ (-Ea_min) * (p_a : ℚ) ^ (Ea A) = (p_a : ℚ) ^ (Ea A - Ea_min) := by
      rw [← zpow_add₀ hpa_ne_q]; congr 1; ring
    have hpb_m : (p_b : ℚ) ^ (-Eb_min) * (p_b : ℚ) ^ (Eb A) = (p_b : ℚ) ^ (Eb A - Eb_min) := by
      rw [← zpow_add₀ hpb_ne_q]; congr 1; ring
    have ha0_m : (a₀ : ℚ) ^ (I_max : ℤ) * (a₀ : ℚ) ^ (∑ j ∈ A, i j) = (a₀ : ℚ) ^ ((I_max : ℤ) + ∑ j ∈ A, i j) :=
      (zpow_add₀ ha0_ne_q _ _).symm
    have hb0_m : (b₀ : ℚ) ^ (I_max : ℤ) * (b₀ : ℚ) ^ (-(∑ j ∈ A, i j)) = (b₀ : ℚ) ^ ((I_max : ℤ) - ∑ j ∈ A, i j) := by
      rw [sub_eq_add_neg]; exact (zpow_add₀ hb0_ne_q _ _).symm
    have hd1_m : (d₁ : ℚ) ^ (J_max : ℤ) * (d₁ : ℚ) ^ (∑ j ∈ A, j) = (d₁ : ℚ) ^ ((J_max : ℤ) + ∑ j ∈ A, j) :=
      (zpow_add₀ hd1_ne_q _ _).symm
    have hd2_m : (d₂ : ℚ) ^ (J_max : ℤ) * (d₂ : ℚ) ^ (-(∑ j ∈ A, j)) = (d₂ : ℚ) ^ ((J_max : ℤ) - ∑ j ∈ A, j) := by
      rw [sub_eq_add_neg]; exact (zpow_add₀ hd2_ne_q _ _).symm
    rw [← hpa_m, ← hpb_m, ← ha0_m, ← hb0_m, ← hd1_m, ← hd2_m]; ring
  obtain ⟨Δ_int, hΔ_int⟩ := hΔ_is_int
  have hΔ_ne0 : Δ_int ≠ 0 := fun h0 => by
    rw [h0, Int.cast_zero] at hΔ_int
    exact mul_ne_zero hD_pos.ne' hdet_ne hΔ_int.symm
  have hΔ_val : QValGe p v (Δ_int : ℚ) := by
    rw [hΔ_int]
    simpa only [zero_add] using QValGe_mul hp hD_val hdet_val
  have hpv_dvd : (p : ℤ) ^ v ∣ Δ_int := int_dvd_of_QValGe hp hΔ_val
  -- Lower bound `v * ℓ ≤ log |Δ_int| = log (D_rat : ℝ) + log |(det M_T : ℝ)|`!
  have hLHS_le_log : (v : ℝ) * ℓ ≤ Real.log (D_rat : ℝ) + Real.log |((shearedMatrix K α β i T).det : ℝ)| := by
    have hpv_le : (p : ℝ) ^ v ≤ (Δ_int.natAbs : ℝ) := by
      have hnat : p ^ v ∣ Δ_int.natAbs := by
        have h1 : ((p ^ v : ℕ) : ℤ) ∣ Δ_int := by exact_mod_cast hpv_dvd
        exact Int.natCast_dvd.mp h1
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ_ne0) hnat
    have hlog1 := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) v) hpv_le
    rw [Real.log_pow] at hlog1
    have hΔ_abs : (Δ_int.natAbs : ℝ) = (D_rat : ℝ) * |((shearedMatrix K α β i T).det : ℝ)| := by
      have hr : (Δ_int : ℝ) = (D_rat : ℝ) * ((shearedMatrix K α β i T).det : ℝ) := by exact_mod_cast hΔ_int
      have hD_rpos : (0 : ℝ) < (D_rat : ℝ) := by exact_mod_cast hD_pos
      rw [← Int.cast_natCast (R := ℝ), ← Int.abs_eq_natAbs, Int.cast_abs, hr, abs_mul, abs_of_pos hD_rpos]
    rw [hΔ_abs, Real.log_mul (by exact_mod_cast hD_pos.ne') (abs_ne_zero.mpr (by exact_mod_cast hdet_ne))] at hlog1
    exact hlog1
  -- Step 4: Bound `log (D_rat : ℝ)`!
  -- First bound `I_one * (log(a₀ * b₀) + |log |α||)`!
  set L_α : ℝ := Real.log (((a₀ : ℝ) * (p_a : ℝ) ^ e_a) / ((b₀ : ℝ) * (p_b : ℝ) ^ e_b))
  have hα_abs_eq : |(α : ℝ)| = ((a₀ : ℝ) * (p_a : ℝ) ^ e_a) / ((b₀ : ℝ) * (p_b : ℝ) ^ e_b) := by
    dsimp only [α]; push_cast
    rcases hs_α with rfl | rfl
    · simp only [Int.cast_one, one_mul]
      exact abs_of_pos (by positivity)
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_div, abs_neg]
      exact abs_of_pos (by positivity)
  have hlog_α_eq : Real.log |(α : ℝ)| = L_α := by rw [hα_abs_eq]
  have hI_one_err : (I_one : ℝ) * (Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + |L_α|) ≤
      (10 / 100000 : ℝ) * (K : ℝ) * ℓ := by
    have hnn_err : 0 ≤ Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + |L_α| := by
      have h1 : (1 : ℝ) ≤ (a₀ : ℝ) * (b₀ : ℝ) := by
        have h1' : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀
        have h2' : (1 : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast hb₀
        nlinarith only [h1', h2']
      have := Real.log_nonneg h1
      linarith only [this, abs_nonneg L_α]
    by_cases htiny : 2 * (K : ℝ) * |ξ| < 1 / 4
    · -- Every `j ∈ Tset` has `i j = 0`, so `I_one = 0`!
      have hI0 : I_one = 0 := by
        dsimp only [I_one]
        apply Nat.eq_zero_of_le_zero
        refine Finset.sup_le fun j hj => ?_
        have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (hTset_sub hj)
        have hj_abs : |(j : ℝ)| ≤ 2 * (K : ℝ) := by
          rw [abs_le]; constructor <;> exact_mod_cast (by omega)
        have hprod : |-ξ * (j : ℝ)| < 1 / 4 := by
          rw [abs_mul, abs_neg]
          calc |ξ| * |(j : ℝ)| ≤ |ξ| * (2 * (K : ℝ)) := mul_le_mul_of_nonneg_left hj_abs (abs_nonneg ξ)
            _ = 2 * (K : ℝ) * |ξ| := by ring
            _ < 1 / 4 := htiny
        have hfl0 : i j = 0 := by
          dsimp only [i]; rw [Int.floor_eq_iff]; push_cast
          have := abs_lt.mp hprod; constructor <;> linarith only [this.1, this.2]
        simp [hfl0]
      rw [hI0, Nat.cast_zero, zero_mul]; positivity
    · push Not at htiny
      have hI_le : (I_one : ℝ) ≤ 10 * (K : ℝ) * ((U_max : ℝ) / (e_a : ℝ)) := by
        have hsup : ∀ j ∈ Tset, ((i j).natAbs : ℝ) ≤ 10 * (K : ℝ) * |ξ| := fun j hj => by
          have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (hTset_sub hj)
          have hj_abs : |(j : ℝ)| ≤ 2 * (K : ℝ) := by
            rw [abs_le]; constructor <;> exact_mod_cast (by omega)
          have hi_abs : |(i j : ℝ)| ≤ 2 * (K : ℝ) * |ξ| + 1 := by
            have h1 := Int.floor_le (-ξ * (j : ℝ) + 1 / 2)
            have h2 := Int.lt_floor_add_one (-ξ * (j : ℝ) + 1 / 2)
            have hprod : |-ξ * (j : ℝ)| ≤ 2 * (K : ℝ) * |ξ| := by
              rw [abs_mul, abs_neg]
              calc |ξ| * |(j : ℝ)| ≤ |ξ| * (2 * (K : ℝ)) := mul_le_mul_of_nonneg_left hj_abs (abs_nonneg ξ)
                _ = 2 * (K : ℝ) * |ξ| := by ring
            have h3 := abs_le.mp hprod
            dsimp only [i]; rw [abs_le]; constructor <;> linarith only [h1, h2, h3.1, h3.2]
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hi_abs
          linarith only [hi_abs, htiny]
        have hI_le_ξ : (I_one : ℝ) ≤ 10 * (K : ℝ) * |ξ| := by
          dsimp only [I_one]
          by_cases hI0 : Tset.sup (fun j => (i j).natAbs) = 0
          · rw [hI0, Nat.cast_zero]; positivity
          · have hne : Tset.Nonempty := by
              by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hI0; simp at hI0
            obtain ⟨j0, hj0, hj0_eq⟩ := Finset.exists_mem_eq_sup Tset hne (fun j => (i j).natAbs)
            rw [hj0_eq]; exact hsup j0 hj0
        exact le_trans hI_le_ξ (mul_le_mul_of_nonneg_left hξ_abs_le_U (by positivity))
      calc (I_one : ℝ) * (Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + |L_α|)
          ≤ (10 * (K : ℝ) * ((U_max : ℝ) / (e_a : ℝ))) * (Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + |L_α|) :=
            mul_le_mul_of_nonneg_right hI_le hnn_err
        _ = 10 * (K : ℝ) * (((U_max : ℝ) / (e_a : ℝ)) * (Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + |L_α|)) := by ring
        _ ≤ 10 * (K : ℝ) * ((1 / 100000 : ℝ) * ℓ) := mul_le_mul_of_nonneg_left hsmall_err (by positivity)
        _ = (10 / 100000 : ℝ) * (K : ℝ) * ℓ := by ring
  -- Bound `abs (Real.log |(β : ℝ)|)`!
  have hβ_log_bd : abs (Real.log |(β : ℝ)|) ≤ (1 / 100000 : ℝ) * ℓ + (101 / 100000000 : ℝ) * ℓ + Real.log 3 := by
    have hβ_pos : (0 : ℝ) < (β : ℝ) := by
      dsimp only [β]; push_cast; positivity
    rw [abs_of_pos hβ_pos]
    have hlogβ : Real.log (β : ℝ) =
        (u₁ : ℝ) * Real.log (p_a : ℝ) + (u₂ : ℝ) * Real.log (p_b : ℝ) + Real.log ((d₁ : ℝ) / (d₂ : ℝ)) := by
      dsimp only [β]; push_cast
      rw [Real.log_div (by positivity) hd2_rpos.ne',
          Real.log_mul (by positivity) hd1_rpos.ne',
          Real.log_mul (by positivity) (by positivity),
          Real.log_zpow, Real.log_zpow,
          Real.log_div hd1_rpos.ne' hd2_rpos.ne']; ring
    have hLα_eq : L_α = Real.log (a₀ : ℝ) + (e_a : ℝ) * Real.log (p_a : ℝ) -
        Real.log (b₀ : ℝ) - (e_b : ℝ) * Real.log (p_b : ℝ) := by
      dsimp only [L_α]
      rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul ha0_pos.ne' (pow_pos hpa_pos _).ne',
          Real.log_mul hb0_pos.ne' (pow_pos hpb_pos _).ne',
          Real.log_pow, Real.log_pow]; ring
    have hrew : Real.log (β : ℝ) =
        ξ * (L_α - Real.log (a₀ : ℝ) + Real.log (b₀ : ℝ)) +
        ((u₂ : ℝ) + ξ * (e_b : ℝ)) * Real.log (p_b : ℝ) + Real.log ((d₁ : ℝ) / (d₂ : ℝ)) := by
      rw [hlogβ, hLα_eq]
      have hu1_eq : (u₁ : ℝ) = ξ * (e_a : ℝ) := by dsimp only [ξ]; field_simp [hea_pos.ne']
      rw [hu1_eq]; ring
    rw [hrew]
    have h1 : |ξ * (L_α - Real.log (a₀ : ℝ) + Real.log (b₀ : ℝ))| ≤ (1 / 100000 : ℝ) * ℓ := by
      rw [abs_mul]
      have htri : |L_α - Real.log (a₀ : ℝ) + Real.log (b₀ : ℝ)| ≤ Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + |L_α| := by
        rw [Real.log_mul ha0_pos.ne' hb0_pos.ne']
        have ha_nn : 0 ≤ Real.log (a₀ : ℝ) := Real.log_nonneg (by exact_mod_cast ha₀)
        have hb_nn : 0 ≤ Real.log (b₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hb₀)
        rw [abs_le]; constructor <;> linarith only [le_abs_self L_α, neg_le_abs L_α, ha_nn, hb_nn]
      calc |ξ| * |L_α - Real.log (a₀ : ℝ) + Real.log (b₀ : ℝ)|
          ≤ ((U_max : ℝ) / (e_a : ℝ)) * (Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + |L_α|) :=
            mul_le_mul hξ_abs_le_U htri (abs_nonneg _) (by positivity)
        _ ≤ (1 / 100000 : ℝ) * ℓ := hsmall_err
    have h2 : |((u₂ : ℝ) + ξ * (e_b : ℝ)) * Real.log (p_b : ℝ)| ≤ (101 / 100000000 : ℝ) * ℓ := by
      rw [abs_mul, abs_of_pos hlogpb_pos]
      have hδ : |(u₂ : ℝ) + ξ * (e_b : ℝ)| ≤ 1 / 1000000 := by
        simpa only [ξ, Nat.cast_ofNat] using hδ₂_bd
      calc |(u₂ : ℝ) + ξ * (e_b : ℝ)| * Real.log (p_b : ℝ)
          ≤ (1 / 1000000 : ℝ) * ((101 / 100 : ℝ) * ℓ) := mul_le_mul hδ hpb_log hlogpb_pos.le (by norm_num)
        _ = (101 / 100000000 : ℝ) * ℓ := by ring
    have h3 : |Real.log ((d₁ : ℝ) / (d₂ : ℝ))| ≤ Real.log 3 := by
      have hd12 : (d₁ : ℝ) / (d₂ : ℝ) ≤ 3 := by
        rw [div_le_iff₀ hd2_rpos]
        exact_mod_cast (by omega : d₁ ≤ 3 * d₂)
      have hd21 : (d₂ : ℝ) / (d₁ : ℝ) ≤ 3 := by
        rw [div_le_iff₀ hd1_rpos]
        exact_mod_cast (by omega : d₂ ≤ 3 * d₁)
      have hhi := Real.log_le_log (div_pos hd1_rpos hd2_rpos) hd12
      have hlo := Real.log_le_log (div_pos hd2_rpos hd1_rpos) hd21
      rw [Real.log_div hd1_rpos.ne' hd2_rpos.ne'] at hhi ⊢
      rw [Real.log_div hd2_rpos.ne' hd1_rpos.ne'] at hlo
      rw [abs_le]; constructor <;> linarith only [hhi, hlo]
    have htri := abs_add_le (ξ * (L_α - Real.log (a₀ : ℝ) + Real.log (b₀ : ℝ)) +
        ((u₂ : ℝ) + ξ * (e_b : ℝ)) * Real.log (p_b : ℝ)) (Real.log ((d₁ : ℝ) / (d₂ : ℝ)))
    have htri2 := abs_add_le (ξ * (L_α - Real.log (a₀ : ℝ) + Real.log (b₀ : ℝ)))
        (((u₂ : ℝ) + ξ * (e_b : ℝ)) * Real.log (p_b : ℝ))
    linarith only [htri, htri2, h1, h2, h3]
  -- Bound `log (D_rat : ℝ)`!
  have hlogD_le : Real.log (D_rat : ℝ) ≤ (7.610 : ℝ) * (m : ℝ) ^ 2 * ℓ := by
    have hlogD_eq : Real.log (D_rat : ℝ) =
        (-(Ea_min : ℝ)) * Real.log (p_a : ℝ) + (-(Eb_min : ℝ)) * Real.log (p_b : ℝ) +
        (I_max : ℝ) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        (J_max : ℝ) * (Real.log (d₁ : ℝ) + Real.log (d₂ : ℝ)) := by
      dsimp only [D_rat]; push_cast
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_zpow, Real.log_zpow, Real.log_pow, Real.log_pow,
          Real.log_mul hd1_rpos.ne' hd2_rpos.ne']
      simp only [Int.cast_neg]
    rw [hlogD_eq]
    -- Part 1: `(-Ea_min) * log p_a + (-Eb_min) * log p_b`!
    have hEa_eq : (Ea_min : ℝ) = (e_a : ℝ) * ∑ j ∈ B_bot, centeredFrac ξ j := by
      dsimp only [Ea_min]; rw [hB_bot_eq]; dsimp only [Ea]; push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [centeredFrac, i, ξ]
      field_simp [hea_pos.ne']
    have hEb_eq : (Eb_min : ℝ) = -(e_b : ℝ) * (∑ j ∈ A_top, centeredFrac ξ j) +
        ((u₂ : ℝ) + ξ * (e_b : ℝ)) * (∑ j ∈ A_top, (j : ℝ)) := by
      dsimp only [Eb_min]; rw [hA_top_eq]; dsimp only [Eb]; push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [centeredFrac, i]; ring
    have ⟨hA_sub, hA_card⟩ := Finset.mem_powersetCard.mp hA_top_mem
    have ⟨hB_sub, hB_card⟩ := Finset.mem_powersetCard.mp hB_bot_mem
    have hdiff_cf := sum_top_bot_frac_le hξ_le (Finset.Subset.trans hA_sub hTset_sub) hA_card
        (Finset.Subset.trans hB_sub hTset_sub) hB_card
    have hsumA_abs : |∑ j ∈ A_top, centeredFrac ξ j| ≤ (K : ℝ) / 2 := by
      calc |∑ j ∈ A_top, centeredFrac ξ j| ≤ ∑ j ∈ A_top, |centeredFrac ξ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ A_top, (1 / 2 : ℝ) := Finset.sum_le_sum fun j _ => by
            have ⟨h1, h2⟩ := centeredFrac_bounds ξ j
            rw [abs_le]; constructor <;> linarith only [h1, h2]
        _ = (K : ℝ) / 2 := by rw [Finset.sum_const, hA_card, nsmul_eq_mul]; ring
    have hsumB_abs : |∑ j ∈ B_bot, centeredFrac ξ j| ≤ (K : ℝ) / 2 := by
      calc |∑ j ∈ B_bot, centeredFrac ξ j| ≤ ∑ j ∈ B_bot, |centeredFrac ξ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ B_bot, (1 / 2 : ℝ) := Finset.sum_le_sum fun j _ => by
            have ⟨h1, h2⟩ := centeredFrac_bounds ξ j
            rw [abs_le]; constructor <;> linarith only [h1, h2]
        _ = (K : ℝ) / 2 := by rw [Finset.sum_const, hB_card, nsmul_eq_mul]; ring
    have hsumA_j_abs : |∑ j ∈ A_top, (j : ℝ)| ≤ 2 * (K : ℝ) ^ 2 := by
      calc |∑ j ∈ A_top, (j : ℝ)| ≤ ∑ j ∈ A_top, |(j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ A_top, (2 * (K : ℝ)) := Finset.sum_le_sum fun j hj => by
            have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (hTset_sub (hA_sub hj))
            rw [abs_le]; constructor <;> exact_mod_cast (by omega)
        _ = 2 * (K : ℝ) ^ 2 := by rw [Finset.sum_const, hA_card, nsmul_eq_mul]; ring
    have hE_comb : (-(Ea_min : ℝ)) * Real.log (p_a : ℝ) + (-(Eb_min : ℝ)) * Real.log (p_b : ℝ) ≤
        (7.4695 : ℝ) * (m : ℝ) ^ 2 * ℓ := by
      rw [hEa_eq, hEb_eq]
      set SA := ∑ j ∈ A_top, centeredFrac ξ j
      set SB := ∑ j ∈ B_bot, centeredFrac ξ j
      set Δa := H - (e_a : ℝ) * Real.log (p_a : ℝ)
      set Δb := H - (e_b : ℝ) * Real.log (p_b : ℝ)
      have hΔa_nn : 0 ≤ Δa := sub_nonneg.mpr hea_le_H
      have hΔb_nn : 0 ≤ Δb := sub_nonneg.mpr heb_le_H
      have halg : -((e_a : ℝ) * SB) * Real.log (p_a : ℝ) +
          -(-(e_b : ℝ) * SA + ((u₂ : ℝ) + ξ * (e_b : ℝ)) * (∑ j ∈ A_top, (j : ℝ))) * Real.log (p_b : ℝ) =
          (SA - SB) * H + Δa * SB - Δb * SA -
          ((u₂ : ℝ) + ξ * (e_b : ℝ)) * (∑ j ∈ A_top, (j : ℝ)) * Real.log (p_b : ℝ) := by
        dsimp only [Δa, Δb]; ring
      rw [halg]
      have hterm_H : (SA - SB) * H ≤ (7.4685 : ℝ) * (m : ℝ) ^ 2 * ℓ := by
        have h1 : SA - SB ≤ (112 / 15 : ℝ) * (m : ℝ) + 1 := by
          have : (14 / 15 : ℝ) * (K : ℝ) + 1 = (112 / 15 : ℝ) * (m : ℝ) + 1 := by rw [hK_r]; ring
          linarith only [hdiff_cf, this]
        have h2 : (112 / 15 : ℝ) * (m : ℝ) + 1 ≤ (7.467 : ℝ) * (m : ℝ) := by linarith only [hm_ge]
        have h3 : (SA - SB) * H ≤ ((7.467 : ℝ) * (m : ℝ)) * ((1 + 1 / 10000 : ℝ) * (m : ℝ) * ℓ) := by
          have h12 : SA - SB ≤ (7.467 : ℝ) * (m : ℝ) := le_trans h1 h2
          calc (SA - SB) * H ≤ ((7.467 : ℝ) * (m : ℝ)) * H := mul_le_mul_of_nonneg_right h12 hH_pos.le
            _ ≤ ((7.467 : ℝ) * (m : ℝ)) * ((1 + 1 / 10000 : ℝ) * (m : ℝ) * ℓ) :=
              mul_le_mul_of_nonneg_left hH_le (by positivity)
        have hm2ℓ : 0 < (m : ℝ) ^ 2 * ℓ := by positivity
        nlinarith only [h3, hm2ℓ]
      have hterm_Δa : Δa * SB ≤ (4 / 10000 : ℝ) * (m : ℝ) ^ 2 * ℓ := by
        have hSB_le : SB ≤ 4 * (m : ℝ) := by
          have := (abs_le.mp hsumB_abs).2; rw [hK_r] at this; linarith only [this]
        calc Δa * SB ≤ Δa * (4 * (m : ℝ)) := mul_le_mul_of_nonneg_left hSB_le hΔa_nn
          _ ≤ ((1 / 10000 : ℝ) * (m : ℝ) * ℓ) * (4 * (m : ℝ)) := mul_le_mul_of_nonneg_right hea_gap (by positivity)
          _ = (4 / 10000 : ℝ) * (m : ℝ) ^ 2 * ℓ := by ring
      have hterm_Δb : -(Δb * SA) ≤ (4 / 10000 : ℝ) * (m : ℝ) ^ 2 * ℓ := by
        have hSA_ge : -(4 * (m : ℝ)) ≤ SA := by
          have := (abs_le.mp hsumA_abs).1; rw [hK_r] at this; linarith only [this]
        have hneg : -SA ≤ 4 * (m : ℝ) := by linarith only [hSA_ge]
        calc -(Δb * SA) = Δb * (-SA) := by ring
          _ ≤ Δb * (4 * (m : ℝ)) := mul_le_mul_of_nonneg_left hneg hΔb_nn
          _ ≤ ((1 / 10000 : ℝ) * (m : ℝ) * ℓ) * (4 * (m : ℝ)) := mul_le_mul_of_nonneg_right heb_gap (by positivity)
          _ = (4 / 10000 : ℝ) * (m : ℝ) ^ 2 * ℓ := by ring
      have hterm_δ : -(((u₂ : ℝ) + ξ * (e_b : ℝ)) * (∑ j ∈ A_top, (j : ℝ)) * Real.log (p_b : ℝ)) ≤
          (0.0002 : ℝ) * (m : ℝ) ^ 2 * ℓ := by
        have hδ : |(u₂ : ℝ) + ξ * (e_b : ℝ)| ≤ 1 / 1000000 := by
          simpa only [ξ, Nat.cast_ofNat] using hδ₂_bd
        have habs : |((u₂ : ℝ) + ξ * (e_b : ℝ)) * (∑ j ∈ A_top, (j : ℝ)) * Real.log (p_b : ℝ)| ≤
            (1 / 1000000 : ℝ) * (2 * (K : ℝ) ^ 2) * ((101 / 100 : ℝ) * ℓ) := by
          rw [abs_mul, abs_mul, abs_of_pos hlogpb_pos]
          exact mul_le_mul (mul_le_mul hδ hsumA_j_abs (abs_nonneg _) (by norm_num)) hpb_log hlogpb_pos.le (by positivity)
        have hle := neg_le_abs (((u₂ : ℝ) + ξ * (e_b : ℝ)) * (∑ j ∈ A_top, (j : ℝ)) * Real.log (p_b : ℝ))
        have hrew : (1 / 1000000 : ℝ) * (2 * (K : ℝ) ^ 2) * ((101 / 100 : ℝ) * ℓ) =
            (12928 / 100000000 : ℝ) * (m : ℝ) ^ 2 * ℓ := by rw [hK_r]; ring
        have hm2ℓ : 0 < (m : ℝ) ^ 2 * ℓ := by positivity
        nlinarith only [hle, habs, hrew, hm2ℓ]
      have hm2ℓ : 0 < (m : ℝ) ^ 2 * ℓ := by positivity
      linarith only [hterm_H, hterm_Δa, hterm_Δb, hterm_δ, hm2ℓ]
    -- Part 2: `I_max * log (a₀ * b₀)`!
    have hI_term : (I_max : ℝ) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ (0.007 : ℝ) * (m : ℝ) ^ 2 * ℓ := by
      have h1 : (I_max : ℝ) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤
          (K : ℝ) * ((I_one : ℝ) * (Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + |L_α|)) := by
        dsimp only [I_max]; push_cast
        have : (I_one : ℝ) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤
            (I_one : ℝ) * (Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + |L_α|) :=
          mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg L_α]) (Nat.cast_nonneg _)
        calc (K : ℝ) * (I_one : ℝ) * Real.log ((a₀ : ℝ) * (b₀ : ℝ))
            = (K : ℝ) * ((I_one : ℝ) * Real.log ((a₀ : ℝ) * (b₀ : ℝ))) := by ring
          _ ≤ (K : ℝ) * ((I_one : ℝ) * (Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + |L_α|)) :=
            mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left hI_one_err (Nat.cast_nonneg (α := ℝ) K)
      have hrew : (K : ℝ) * ((10 / 100000 : ℝ) * (K : ℝ) * ℓ) = (640 / 100000 : ℝ) * (m : ℝ) ^ 2 * ℓ := by
        rw [hK_r]; ring
      have hm2ℓ : 0 < (m : ℝ) ^ 2 * ℓ := by positivity
      linarith only [h1, h2, hrew, hm2ℓ]
    -- Part 3: `J_max * (log d₁ + log d₂)`!
    have hJ_term : (J_max : ℝ) * (Real.log (d₁ : ℝ) + Real.log (d₂ : ℝ)) ≤ (0.128 : ℝ) * (m : ℝ) ^ 2 * ℓ := by
      have hd1_log : Real.log (d₁ : ℝ) ≤ (1 / 2000 : ℝ) * ℓ :=
        le_trans (Real.log_le_log hd1_rpos (by exact_mod_cast hd1_hi)) hQ_log
      have hd2_log : Real.log (d₂ : ℝ) ≤ (1 / 2000 : ℝ) * ℓ :=
        le_trans (Real.log_le_log hd2_rpos (by exact_mod_cast hd2_hi)) hQ_log
      have hJ_r : (J_max : ℝ) = 128 * (m : ℝ) ^ 2 := by dsimp only [J_max]; push_cast; rw [hK_r]; ring
      rw [hJ_r]
      have hsum : Real.log (d₁ : ℝ) + Real.log (d₂ : ℝ) ≤ (1 / 1000 : ℝ) * ℓ := by linarith only [hd1_log, hd2_log]
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 128 * (m : ℝ) ^ 2)
      linarith only [hmul]
    have hm2ℓ : 0 < (m : ℝ) ^ 2 * ℓ := by positivity
    linarith only [hE_comb, hI_term, hJ_term, hm2ℓ]
  -- Step 5: Bound `log |(det M_T : ℝ)|`!
  have hlogDet_le : Real.log |((shearedMatrix K α β i T).det : ℝ)| ≤ (0.030 : ℝ) * (m : ℝ) ^ 2 * ℓ := by
    -- By `Matrix.det_apply`, `|det M_T| ≤ (2*K)! * max_σ ∏ c, |M_T (σ c) c|`!
    -- Bound every single permutation term uniformly by `2^(8 * K^2) * exp (B_γ)`!
    set B_γ : ℝ := (10 / 100000 : ℝ) * (K : ℝ) ^ 2 * ℓ +
      2 * (K : ℝ) ^ 2 * ((1 / 100000 : ℝ) * ℓ + (101 / 100000000 : ℝ) * ℓ + Real.log 3)
    have hperm_bd : ∀ σ : Equiv.Perm (Fin (2 * K)),
        |(((Equiv.Perm.sign σ : ℤ) • ∏ c : Fin (2 * K), shearedMatrix K α β i T (σ c) c : ℚ) : ℝ)| ≤
        (2 : ℝ) ^ (8 * K * K) * Real.exp B_γ := fun σ => by
      rw [zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast, Rat.cast_prod, abs_mul]
      have hsgn_abs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsgn_abs, one_mul, Finset.abs_prod]
      have hsplit : (∏ c : Fin (2 * K), |(shearedMatrix K α β i T (σ c) c : ℝ)|) ≤
          (∏ c : Fin (2 * K), (2 : ℝ) ^ (4 * K)) *
          (∏ c ∈ Finset.univ.filter (fun c : Fin (2 * K) => ¬ (σ c).val < K),
            |(α : ℝ) ^ (i (T c)) * (β : ℝ) ^ (T c)|) := by
        have h1 : (∏ c : Fin (2 * K), |(shearedMatrix K α β i T (σ c) c : ℝ)|) =
            (∏ c : Fin (2 * K), (if (σ c).val < K then (((T c + 2 * (K : ℤ)).toNat.choose (σ c).val : ℕ) : ℝ)
              else (((T c + 2 * (K : ℤ)).toNat.choose ((σ c).val - K) : ℕ) : ℝ))) *
            (∏ c : Fin (2 * K), (if (σ c).val < K then (1 : ℝ) else |(α : ℝ) ^ (i (T c)) * (β : ℝ) ^ (T c)|)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun c _ => ?_
          dsimp only [shearedMatrix]
          by_cases h : (σ c).val < K
          · simp only [h, ↓reduceDIte, ↓reduceIte, Rat.cast_natCast, mul_one]
            exact abs_of_nonneg (Nat.cast_nonneg _)
          · simp only [h, ↓reduceDIte, ↓reduceIte, Rat.cast_mul, Rat.cast_zpow, Rat.cast_natCast, abs_mul]
            rw [abs_of_nonneg (Nat.cast_nonneg _)]; ring
        rw [h1]
        have hbin_le : (∏ c : Fin (2 * K), (if (σ c).val < K then (((T c + 2 * (K : ℤ)).toNat.choose (σ c).val : ℕ) : ℝ)
            else (((T c + 2 * (K : ℤ)).toNat.choose ((σ c).val - K) : ℕ) : ℝ))) ≤
            ∏ c : Fin (2 * K), (2 : ℝ) ^ (4 * K) := by
          gcongr with c _
          have hj_le : (T c + 2 * (K : ℤ)).toNat ≤ 4 * K := by have ⟨h1, h2⟩ := hT_range c; omega
          have hpow : (2 : ℝ) ^ (T c + 2 * (K : ℤ)).toNat ≤ (2 : ℝ) ^ (4 * K) :=
            pow_le_pow_right₀ (by norm_num) hj_le
          by_cases h : (σ c).val < K
          · simp only [h, ↓reduceIte]; exact le_trans (choose_le_two_pow _ _) hpow
          · simp only [h, ↓reduceIte]; exact le_trans (choose_le_two_pow _ _) hpow
        have hbot_eq : (∏ c : Fin (2 * K), (if (σ c).val < K then (1 : ℝ) else |(α : ℝ) ^ (i (T c)) * (β : ℝ) ^ (T c)|)) =
            ∏ c ∈ Finset.univ.filter (fun c : Fin (2 * K) => ¬ (σ c).val < K),
              |(α : ℝ) ^ (i (T c)) * (β : ℝ) ^ (T c)| := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c : Fin (2 * K) => (σ c).val < K)]
          have htop1 : (∏ c ∈ Finset.univ.filter (fun c : Fin (2 * K) => (σ c).val < K),
              if (σ c).val < K then (1 : ℝ) else |(α : ℝ) ^ (i (T c)) * (β : ℝ) ^ (T c)|) = 1 :=
            Finset.prod_eq_one fun c hc => by simp [(Finset.mem_filter.mp hc).2]
          rw [htop1, one_mul]
          exact Finset.prod_congr rfl fun c hc => by simp [(Finset.mem_filter.mp hc).2]
        rw [hbot_eq]
        exact mul_le_mul_of_nonneg_right hbin_le (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      have h2pow : (∏ _c : Fin (2 * K), (2 : ℝ) ^ (4 * K)) = (2 : ℝ) ^ (8 * K * K) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
        congr 1; ring
      -- Bound `∏_{c ∈ Cbot} |α^(i (T c)) * β^(T c)| ≤ exp B_γ`!
      set Cbot := Finset.univ.filter (fun c : Fin (2 * K) => ¬ (σ c).val < K)
      have hCbot_card : Cbot.card = K := by
        calc Cbot.card = (Finset.univ.filter (fun r : Fin (2 * K) => ¬ r.val < K)).card :=
              Finset.card_bij (fun c _ => σ c)
                (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
                (fun a _ b _ hab => σ.injective hab)
                (fun r hr => ⟨σ.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hr).2⟩, by simp⟩)
          _ = (Finset.univ : Finset (Fin K)).card :=
              Finset.card_bij (fun r _ => (⟨r.val - K, by omega⟩ : Fin K))
                (fun _ _ => Finset.mem_univ _)
                (fun a ha b hb hab => by
                  have ha' : ¬ a.val < K := (Finset.mem_filter.mp ha).2
                  have hb' : ¬ b.val < K := (Finset.mem_filter.mp hb).2
                  have hv : a.val - K = b.val - K := by have := congr_arg Fin.val hab; simpa using this
                  exact Fin.ext (by omega))
                (fun k _ => ⟨⟨K + k.val, by have := k.isLt; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by simp)⟩)
          _ = K := by simp
      have hprod_γ_le : (∏ c ∈ Cbot, |(α : ℝ) ^ (i (T c)) * (β : ℝ) ^ (T c)|) ≤ Real.exp B_γ := by
        have hpos_each : ∀ c ∈ Cbot, 0 < |(α : ℝ) ^ (i (T c)) * (β : ℝ) ^ (T c)| := fun c _ =>
          abs_pos.mpr (mul_ne_zero (zpow_ne_zero _ (by exact_mod_cast hα_ne0)) (zpow_ne_zero _ (by exact_mod_cast hβ_ne0)))
        have hlog_prod : Real.log (∏ c ∈ Cbot, |(α : ℝ) ^ (i (T c)) * (β : ℝ) ^ (T c)|) ≤ B_γ := by
          rw [Real.log_prod (fun c hc => (hpos_each c hc).ne')]
          have hterm_le : ∀ c ∈ Cbot,
              Real.log |(α : ℝ) ^ (i (T c)) * (β : ℝ) ^ (T c)| ≤
                (I_one : ℝ) * |L_α| + 2 * (K : ℝ) * ((1 / 100000 : ℝ) * ℓ + (101 / 100000000 : ℝ) * ℓ + Real.log 3) := fun c _ => by
            rw [abs_mul, abs_zpow, abs_zpow,
                Real.log_mul (zpow_pos (abs_pos.mpr (by exact_mod_cast hα_ne0)) _).ne'
                  (zpow_pos (abs_pos.mpr (by exact_mod_cast hβ_ne0)) _).ne',
                Real.log_zpow, Real.log_zpow, hlog_α_eq]
            have h1 : (i (T c) : ℝ) * L_α ≤ (I_one : ℝ) * |L_α| := by
              have hi_le : |(i (T c) : ℝ)| ≤ (I_one : ℝ) := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
                exact_mod_cast Finset.le_sup (f := fun j => (i j).natAbs) (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩)
              calc (i (T c) : ℝ) * L_α ≤ |(i (T c) : ℝ) * L_α| := le_abs_self _
                _ = |(i (T c) : ℝ)| * |L_α| := abs_mul _ _
                _ ≤ (I_one : ℝ) * |L_α| := mul_le_mul_of_nonneg_right hi_le (abs_nonneg _)
            have h2 : (T c : ℝ) * Real.log |(β : ℝ)| ≤
                2 * (K : ℝ) * ((1 / 100000 : ℝ) * ℓ + (101 / 100000000 : ℝ) * ℓ + Real.log 3) := by
              have hT_abs : |(T c : ℝ)| ≤ 2 * (K : ℝ) := by
                have ⟨hlo, hhi⟩ := hT_range c
                rw [abs_le]; constructor <;> exact_mod_cast (by omega)
              calc (T c : ℝ) * Real.log |(β : ℝ)| ≤ abs ((T c : ℝ) * Real.log |(β : ℝ)|) := le_abs_self _
                _ = |(T c : ℝ)| * abs (Real.log |(β : ℝ)|) := abs_mul _ _
                _ ≤ (2 * (K : ℝ)) * ((1 / 100000 : ℝ) * ℓ + (101 / 100000000 : ℝ) * ℓ + Real.log 3) :=
                  mul_le_mul hT_abs hβ_log_bd (abs_nonneg _) (by positivity)
            linarith only [h1, h2]
          calc ∑ c ∈ Cbot, Real.log |(α : ℝ) ^ (i (T c)) * (β : ℝ) ^ (T c)|
              ≤ ∑ _c ∈ Cbot, ((I_one : ℝ) * |L_α| + 2 * (K : ℝ) * ((1 / 100000 : ℝ) * ℓ + (101 / 100000000 : ℝ) * ℓ + Real.log 3)) :=
                Finset.sum_le_sum hterm_le
            _ = (K : ℝ) * ((I_one : ℝ) * |L_α|) +
                2 * (K : ℝ) ^ 2 * ((1 / 100000 : ℝ) * ℓ + (101 / 100000000 : ℝ) * ℓ + Real.log 3) := by
                rw [Finset.sum_const, hCbot_card, nsmul_eq_mul]; ring
            _ ≤ B_γ := by
                have hIa : (I_one : ℝ) * |L_α| ≤ (10 / 100000 : ℝ) * (K : ℝ) * ℓ := by
                  have hnn : 0 ≤ Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := Real.log_nonneg (by
                    have h1 : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀
                    have h2 : (1 : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast hb₀
                    nlinarith only [h1, h2])
                  have hle : (I_one : ℝ) * |L_α| ≤ (I_one : ℝ) * (Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + |L_α|) :=
                    mul_le_mul_of_nonneg_left (by linarith only [hnn]) (Nat.cast_nonneg _)
                  exact le_trans hle hI_one_err
                have hKmul := mul_le_mul_of_nonneg_left hIa (Nat.cast_nonneg (α := ℝ) K)
                dsimp only [B_γ]; nlinarith only [hKmul]
        have hpos_prod : 0 < ∏ c ∈ Cbot, |(α : ℝ) ^ (i (T c)) * (β : ℝ) ^ (T c)| := Finset.prod_pos hpos_each
        rw [← Real.exp_log hpos_prod]
        exact Real.exp_le_exp.mpr hlog_prod
      rw [h2pow] at hsplit
      exact le_trans hsplit (mul_le_mul_of_nonneg_left hprod_γ_le (by positivity))
    have hdet_abs_le : |((shearedMatrix K α β i T).det : ℝ)| ≤
        ((2 * K).factorial : ℝ) * ((2 : ℝ) ^ (8 * K * K) * Real.exp B_γ) := by
      rw [Matrix.det_apply, Rat.cast_sum]
      calc |∑ σ : Equiv.Perm (Fin (2 * K)), (((Equiv.Perm.sign σ : ℤ) • ∏ c : Fin (2 * K), shearedMatrix K α β i T (σ c) c : ℚ) : ℝ)|
          ≤ ∑ σ : Equiv.Perm (Fin (2 * K)), |(((Equiv.Perm.sign σ : ℤ) • ∏ c : Fin (2 * K), shearedMatrix K α β i T (σ c) c : ℚ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _σ : Equiv.Perm (Fin (2 * K)), ((2 : ℝ) ^ (8 * K * K) * Real.exp B_γ) := Finset.sum_le_sum fun σ _ => hperm_bd σ
        _ = ((2 * K).factorial : ℝ) * ((2 : ℝ) ^ (8 * K * K) * Real.exp B_γ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have hlog_det := Real.log_le_log (abs_pos.mpr (by exact_mod_cast hdet_ne)) hdet_abs_le
    rw [Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne' (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog_det
    have hfac_bd : Real.log ((2 * K).factorial : ℝ) ≤ (2 * (K : ℝ)) * Real.log (2 * (K : ℝ)) := by
      have hle : ((2 * K).factorial : ℝ) ≤ ((2 * K : ℕ) : ℝ) ^ (2 * K) := by
        exact_mod_cast Nat.factorial_le_pow (2 * K)
      have h1 := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos (2 * K))) hle
      rw [Real.log_pow] at h1; push_cast at h1; exact h1
    have h2K_eq : 2 * (K : ℝ) = 16 * (m : ℝ) := by rw [hK_r]; ring
    have hfac_le : Real.log ((2 * K).factorial : ℝ) ≤ (16 / 10000 : ℝ) * (m : ℝ) ^ 2 * ℓ := by
      rw [h2K_eq] at hfac_bd
      have h1 := mul_le_mul_of_nonneg_left hlogm_small (by positivity : 0 ≤ 16 * (m : ℝ))
      linarith only [hfac_bd, h1]
    have hlog2_le : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
    have hlog3_le : Real.log 3 ≤ 2 := by
      have h1 : Real.log (3 : ℝ) ≤ Real.log ((2 : ℝ) ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h1; push_cast at h1; linarith only [h1, hlog2_le]
    have hconst_le : ((8 * K * K : ℕ) : ℝ) * Real.log 2 + 2 * (K : ℝ) ^ 2 * Real.log 3 ≤
        (768 / 100000 : ℝ) * (m : ℝ) ^ 2 * ℓ := by
      have h1 : ((8 * K * K : ℕ) : ℝ) * Real.log 2 + 2 * (K : ℝ) ^ 2 * Real.log 3 ≤
          512 * (m : ℝ) ^ 2 * 1 + 128 * (m : ℝ) ^ 2 * 2 := by
        have hrew1 : ((8 * K * K : ℕ) : ℝ) = 512 * (m : ℝ) ^ 2 := by push_cast; rw [hK_r]; ring
        have hrew2 : 2 * (K : ℝ) ^ 2 = 128 * (m : ℝ) ^ 2 := by rw [hK_r]; ring
        rw [hrew1, hrew2]
        have ha := mul_le_mul_of_nonneg_left hlog2_le (by positivity : 0 ≤ 512 * (m : ℝ) ^ 2)
        have hb := mul_le_mul_of_nonneg_left hlog3_le (by positivity : 0 ≤ 128 * (m : ℝ) ^ 2)
        linarith only [ha, hb]
      have h3 : (1 : ℝ) ≤ ℓ / 100000 := by linarith only [hℓ_big]
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 768 * (m : ℝ) ^ 2)
      linarith only [h1, h4]
    have hB_clean : (10 / 100000 : ℝ) * (K : ℝ) ^ 2 * ℓ +
        2 * (K : ℝ) ^ 2 * ((1 / 100000 : ℝ) * ℓ + (101 / 100000000 : ℝ) * ℓ) ≤
        (0.008 : ℝ) * (m : ℝ) ^ 2 * ℓ := by
      have hrew : (10 / 100000 : ℝ) * (K : ℝ) ^ 2 * ℓ +
          2 * (K : ℝ) ^ 2 * ((1 / 100000 : ℝ) * ℓ + (101 / 100000000 : ℝ) * ℓ) =
          (780928 / 100000000 : ℝ) * (m : ℝ) ^ 2 * ℓ := by rw [hK_r]; ring
      rw [hrew]
      have hm2ℓ : 0 < (m : ℝ) ^ 2 * ℓ := by positivity
      nlinarith only [hm2ℓ]
    have hm2ℓ : 0 < (m : ℝ) ^ 2 * ℓ := by positivity
    dsimp only [B_γ] at hlog_det
    linarith only [hlog_det, hfac_le, hconst_le, hB_clean, hm2ℓ]
  -- Step 6: Final contradiction `7.75 m^2 ℓ ≤ v * ℓ ≤ 7.63 m^2 ℓ`!
  have hLHS_ge : (7.75 : ℝ) * (m : ℝ) ^ 2 * ℓ ≤ (v : ℝ) * ℓ := by
    have hv_r : (31 : ℝ) * (m : ℝ) ^ 2 ≤ 4 * (v : ℝ) := by
      have h1 : 4 * (8 * m) * m ≤ 4 * v + m * m := hv_quad
      have h2 : (32 : ℝ) * (m : ℝ) ^ 2 ≤ 4 * (v : ℝ) + (m : ℝ) ^ 2 := by
        have h1' : (4 * (8 * m) * m : ℝ) ≤ (4 * v + m * m : ℝ) := by exact_mod_cast h1
        linarith only [h1', show (4 * (8 * (m : ℝ)) * (m : ℝ)) = 32 * (m : ℝ) ^ 2 by ring,
            show (m : ℝ) * (m : ℝ) = (m : ℝ) ^ 2 by ring]
      linarith only [h2]
    nlinarith only [hv_r, hℓ_pos]
  have hm2ℓ : 0 < (m : ℝ) ^ 2 * ℓ := by positivity
  linarith only [hLHS_ge, hLHS_le_log, hlogD_le, hlogDet_le, hm2ℓ]

/-! ## Section 2: 초균형 세 소수거듭제곱 환원 $\to$ 전역 $\log c \le C \cdot R^{\frac{1}{3} - \frac{1}{120000}}$ -/

/-- 보조 54.2 (`nat_split_largest_prime`):
$n \ge 2$에 대해 $p = P^+(n)$, $e = v_p(n)$, $n_0 = n / p^e$로 분해하면:
$n = n_0 \cdot p^e$, $1 \le n_0$, $1 \le e$, $p \nmid n_0$, 그리고
$\log n_0 = \sum_{q \in n.\text{primeFactors.erase } p} v_q(n) \log q$. -/
private lemma nat_split_largest_prime {n : ℕ} (hn : 2 ≤ n) :
    let p := largestPrimeFactor n
    let e := n.factorization p
    let n₀ := n / p ^ e
    p.Prime ∧ 1 ≤ e ∧ 1 ≤ n₀ ∧ ¬ p ∣ n₀ ∧ n = n₀ * p ^ e ∧
    Real.log (n₀ : ℝ) = ∑ q ∈ n.primeFactors.erase p, (n.factorization q : ℝ) * Real.log (q : ℝ) := by
  set p := largestPrimeFactor n
  set e := n.factorization p
  set n₀ := n / p ^ e
  have hp_mem : p ∈ n.primeFactors := largestPrimeFactor_mem_primeFactors hn
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have he1 : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp_mem))
  have hdvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  have hmul : n = n₀ * p ^ e := (Nat.div_mul_cancel hdvd).symm
  have hn₀_pos : 1 ≤ n₀ := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hmul; omega
  have hp_ndvd : ¬ p ∣ n₀ := by
    intro hd
    have hpe1 : p ^ (e + 1) ∣ n := by
      rcases hd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hmul, hk, pow_succ]; ring
    have hle : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp hpe1
    omega
  have hlog : Real.log (n₀ : ℝ) = ∑ q ∈ n.primeFactors.erase p, (n.factorization q : ℝ) * Real.log (q : ℝ) := by
    have hlogn : Real.log (n : ℝ) = (e : ℝ) * Real.log (p : ℝ) +
        ∑ q ∈ n.primeFactors.erase p, (n.factorization q : ℝ) * Real.log (q : ℝ) := by
      rw [log_eq_sum_factorization_mul_log (by omega)]
      exact (Finset.add_sum_erase _ _ hp_mem).symm
    have hlog_mul : Real.log (n : ℝ) = Real.log (n₀ : ℝ) + (e : ℝ) * Real.log (p : ℝ) := by
      have hcast : (n : ℝ) = (n₀ : ℝ) * (p : ℝ) ^ e := by exact_mod_cast hmul
      rw [hcast, Real.log_mul (by exact_mod_cast (by omega : n₀ ≠ 0)) (pow_pos (by exact_mod_cast hp.pos) e).ne',
          Real.log_pow]
    linarith only [hlogn, hlog_mul]
  exact ⟨hp, he1, hn₀_pos, hp_ndvd, hmul, hlog⟩

/-- 보조 54.3 (`beat_one_third_from_triple_order`):
초균형 세 소수 집중 상태 ($M < R^{12\eta}$, $p > R^{1/3 - 4\eta}$, $H > R^{1/3 - \eta}$,
$R$이 충분히 큼)에서 정렬된 $(x, y, z)$ ($x \pm y = z$, $P^+(z) = p \le P^+(x), P^+(y)$)에 대해
`sheared_det_contradiction_core`를 적용해 즉시 모순을 도출한다! -/
private lemma beat_one_third_from_triple_order
    {x y z R M : ℕ} {H K_hb K_s : ℝ}
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) (hM : 1 ≤ M)
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hrel : (x : ℤ) + (y : ℤ) = (z : ℤ) ∨ (x : ℤ) - (y : ℤ) = (z : ℤ))
    (hR_factor : largestPrimeFactor x * largestPrimeFactor y * largestPrimeFactor z * M = R)
    (hp_le_pa : largestPrimeFactor z ≤ largestPrimeFactor x)
    (hp_le_pb : largestPrimeFactor z ≤ largestPrimeFactor y)
    (hKhb1 : 1 ≤ K_hb) (hKs1 : 1 ≤ K_s)
    (hR_exp : Real.exp 400000 ≤ (R : ℝ))
    (hR_thresh1 : (K_hb + K_s) * (10 : ℝ) ^ 8 ≤ (R : ℝ) ^ ((1 : ℝ) / 60000))
    (hR_thresh2 : (10 : ℝ) ^ 13 ≤ (R : ℝ) ^ ((1 : ℝ) / 120000))
    (hp_gt : (R : ℝ) ^ ((1 : ℝ) / 3 - 4 / 120000) < (largestPrimeFactor z : ℝ))
    (hH_gt : (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) < H)
    (hlogx_le : Real.log (x : ℝ) ≤ H) (hlogy_le : Real.log (y : ℝ) ≤ H) (hlogz_le : Real.log (z : ℝ) ≤ H)
    (hgap_x : H - Real.log (x : ℝ) ≤ K_hb * (R : ℝ) ^ ((1 : ℝ) / 120000))
    (hgap_y : H - Real.log (y : ℝ) ≤ K_hb * (R : ℝ) ^ ((1 : ℝ) / 120000))
    (hgap_z : H - Real.log (z : ℝ) ≤ K_hb * (R : ℝ) ^ ((1 : ℝ) / 120000))
    (hsmooth_all :
      (∑ q ∈ x.primeFactors.erase (largestPrimeFactor x), (x.factorization q : ℝ) * Real.log (q : ℝ)) +
      (∑ q ∈ y.primeFactors.erase (largestPrimeFactor y), (y.factorization q : ℝ) * Real.log (q : ℝ)) +
      (∑ q ∈ z.primeFactors.erase (largestPrimeFactor z), (z.factorization q : ℝ) * Real.log (q : ℝ)) ≤
      K_s * (R : ℝ) ^ ((13 : ℝ) / 120000)) :
    False := by
  set p := largestPrimeFactor z
  set p_a := largestPrimeFactor x
  set p_b := largestPrimeFactor y
  obtain ⟨hpa, hea1, ha0_pos, hpa_ndvd_a0, hx_eq, hlog_a0⟩ := nat_split_largest_prime hx
  obtain ⟨hpb, heb1, hb0_pos, hpb_ndvd_b0, hy_eq, hlog_b0⟩ := nat_split_largest_prime hy
  obtain ⟨hp, hm1, hc0_pos, hp_ndvd_c0, hz_eq, hlog_c0⟩ := nat_split_largest_prime hz
  set e_a := x.factorization p_a
  set e_b := y.factorization p_b
  set m := z.factorization p
  set a₀ := x / p_a ^ e_a
  set b₀ := y / p_b ^ e_b
  set c₀ := z / p ^ m
  have hR_pos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hR_exp
  have hR_ge2 : (2 : ℝ) ≤ (R : ℝ) := by
    have h1 : (2 : ℝ) ≤ Real.exp 400000 := by
      have h2 := Real.add_one_le_exp (400000 : ℝ); linarith only [h2]
    linarith only [h1, hR_exp]
  have hlogR_ge : (400000 : ℝ) ≤ Real.log (R : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hR_exp
    rwa [Real.log_exp] at h
  have hlogR_pos : 0 < Real.log (R : ℝ) := by linarith only [hlogR_ge]
  -- Pairwise distinct primes & coprimality of cofactors!
  have hpa_dvd_x : p_a ∣ x := Nat.dvd_of_mem_primeFactors (largestPrimeFactor_mem_primeFactors hx)
  have hpb_dvd_y : p_b ∣ y := Nat.dvd_of_mem_primeFactors (largestPrimeFactor_mem_primeFactors hy)
  have hp_dvd_z : p ∣ z := Nat.dvd_of_mem_primeFactors (largestPrimeFactor_mem_primeFactors hz)
  have hpa_p : p_a ≠ p := by intro h; rw [h] at hpa_dvd_x; exact hp.not_dvd_one (hcop_xz ▸ Nat.dvd_gcd hpa_dvd_x hp_dvd_z)
  have hpb_p : p_b ≠ p := by intro h; rw [h] at hpb_dvd_y; exact hp.not_dvd_one (hcop_yz ▸ Nat.dvd_gcd hpb_dvd_y hp_dvd_z)
  have hpa_pb : p_a ≠ p_b := by intro h; rw [h] at hpa_dvd_x; exact hpb.not_dvd_one (hcop_xy ▸ Nat.dvd_gcd hpa_dvd_x hpb_dvd_y)
  have hpa_ndvd_b0 : ¬ p_a ∣ b₀ := fun hd =>
    hpa.not_dvd_one (hcop_xy ▸ Nat.dvd_gcd hpa_dvd_x (dvd_trans hd ⟨p_b ^ e_b, hy_eq⟩))
  have hp_ndvd_a0 : ¬ p ∣ a₀ := fun hd =>
    hp.not_dvd_one (hcop_xz ▸ Nat.dvd_gcd (dvd_trans hd ⟨p_a ^ e_a, hx_eq⟩) hp_dvd_z)
  have hp_ndvd_b0 : ¬ p ∣ b₀ := fun hd =>
    hp.not_dvd_one (hcop_yz ▸ Nat.dvd_gcd (dvd_trans hd ⟨p_b ^ e_b, hy_eq⟩) hp_dvd_z)
  -- Basic bounds on `p, p_a, p_b, ℓ`!
  have hp_le_R13 : (p : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 3) := by
    have hcube : (p : ℝ) ^ 3 ≤ (R : ℝ) := by
      have hnat : p ^ 3 ≤ R := by
        rw [← hR_factor]
        have h1 : p * p * p ≤ p_a * p_b * p := Nat.mul_le_mul_right p (Nat.mul_le_mul hp_le_pa hp_le_pb)
        have h2 : p_a * p_b * p ≤ p_a * p_b * p * M := Nat.le_mul_of_pos_right _ hM
        calc p ^ 3 = p * p * p := by ring
          _ ≤ p_a * p_b * p * M := le_trans h1 h2
      exact_mod_cast hnat
    have hroot := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg p)] at hroot
    simpa only [show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] using hroot
  have hpa_le_R : (p_a : ℝ) ≤ (R : ℝ) := by
    have hnat : p_a ≤ R := by
      rw [← hR_factor]
      have : p_a * (p_b * p * M) = p_a * p_b * p * M := by ring
      rw [← this]; exact Nat.le_mul_of_pos_right p_a (Nat.mul_pos (Nat.mul_pos hpb.pos hp.pos) hM)
    exact_mod_cast hnat
  have hpb_le_R : (p_b : ℝ) ≤ (R : ℝ) := by
    have hnat : p_b ≤ R := by
      rw [← hR_factor]
      have : p_b * (p_a * p * M) = p_a * p_b * p * M := by ring
      rw [← this]; exact Nat.le_mul_of_pos_right p_b (Nat.mul_pos (Nat.mul_pos hpa.pos hp.pos) hM)
    exact_mod_cast hnat
  set ℓ : ℝ := Real.log (p : ℝ)
  have hℓ_ge_frac : ((1 : ℝ) / 3 - 4 / 120000) * Real.log (R : ℝ) ≤ ℓ := by
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos _) hp_gt
    rw [Real.log_rpow hR_pos] at h; exact h.le
  have hℓ_big : (100000 : ℝ) ≤ ℓ := by linarith only [hℓ_ge_frac, hlogR_ge]
  have hℓ_pos : 0 < ℓ := by linarith only [hℓ_big]
  have hpb_log : Real.log (p_b : ℝ) ≤ (101 / 100 : ℝ) * ℓ := by
    have hpb_lt : (p_b : ℝ) < (R : ℝ) ^ ((1 : ℝ) / 3 + 8 / 120000) := by
      have hp2 : (R : ℝ) ^ ((2 : ℝ) / 3 - 8 / 120000) < (p : ℝ) ^ 2 := by
        have hsq := pow_lt_pow_left₀ hp_gt (Real.rpow_nonneg hR_pos.le _) (by norm_num : 2 ≠ 0)
        rw [← Real.rpow_natCast ((R : ℝ) ^ _) 2, ← Real.rpow_mul hR_pos.le] at hsq
        simpa only [show ((1 : ℝ) / 3 - 4 / 120000) * ((2 : ℕ) : ℝ) = 2 / 3 - 8 / 120000 by norm_num] using hsq
      have hmul_le : (p_b : ℝ) * (p : ℝ) ^ 2 ≤ (R : ℝ) := by
        have hnat : p_b * p ^ 2 ≤ R := by
          rw [← hR_factor]
          have h1 : p_b * (p * p) ≤ p_b * (p_a * p) := Nat.mul_le_mul_left p_b (Nat.mul_le_mul_right p hp_le_pa)
          have h2 : p_b * (p_a * p) = p_a * p_b * p := by ring
          calc p_b * p ^ 2 = p_b * (p * p) := by ring
            _ ≤ p_a * p_b * p := by omega
            _ ≤ p_a * p_b * p * M := Nat.le_mul_of_pos_right _ hM
        exact_mod_cast hnat
      have hlt : (p_b : ℝ) * (R : ℝ) ^ ((2 : ℝ) / 3 - 8 / 120000) < (R : ℝ) :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_left hp2 (by exact_mod_cast hpb.pos)) hmul_le
      have hsplit : (R : ℝ) = (R : ℝ) ^ ((1 : ℝ) / 3 + 8 / 120000) * (R : ℝ) ^ ((2 : ℝ) / 3 - 8 / 120000) := by
        rw [← Real.rpow_add hR_pos, show ((1 : ℝ) / 3 + 8 / 120000) + ((2 : ℝ) / 3 - 8 / 120000) = 1 by norm_num, Real.rpow_one]
      conv_rhs at hlt => rw [hsplit]
      exact lt_of_mul_lt_mul_right hlt (Real.rpow_nonneg hR_pos.le _)
    have h1 := Real.log_lt_log (by exact_mod_cast hpb.pos) hpb_lt
    rw [Real.log_rpow hR_pos] at h1
    linarith only [h1, hℓ_ge_frac, hlogR_pos]
  -- Smooth cofactors bound: `log a₀, log b₀, log c₀ ≥ 0` and their sum `≤ K_s * R^(13/120000)`!
  have hloga0_nn : 0 ≤ Real.log (a₀ : ℝ) := Real.log_nonneg (by exact_mod_cast ha0_pos)
  have hlogb0_nn : 0 ≤ Real.log (b₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hb0_pos)
  have hlogc0_nn : 0 ≤ Real.log (c₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hc0_pos)
  have hsmooth_sum : Real.log (a₀ : ℝ) + Real.log (b₀ : ℝ) + Real.log (c₀ : ℝ) ≤ K_s * (R : ℝ) ^ ((13 : ℝ) / 120000) := by
    rw [hlog_a0, hlog_b0, hlog_c0]; exact hsmooth_all
  have hlogx_split : Real.log (x : ℝ) = Real.log (a₀ : ℝ) + (e_a : ℝ) * Real.log (p_a : ℝ) := by
    have hcast : (x : ℝ) = (a₀ : ℝ) * (p_a : ℝ) ^ e_a := by exact_mod_cast hx_eq
    rw [hcast, Real.log_mul (by exact_mod_cast (by omega : a₀ ≠ 0)) (pow_pos (by exact_mod_cast hpa.pos) e_a).ne', Real.log_pow]
  have hlogy_split : Real.log (y : ℝ) = Real.log (b₀ : ℝ) + (e_b : ℝ) * Real.log (p_b : ℝ) := by
    have hcast : (y : ℝ) = (b₀ : ℝ) * (p_b : ℝ) ^ e_b := by exact_mod_cast hy_eq
    rw [hcast, Real.log_mul (by exact_mod_cast (by omega : b₀ ≠ 0)) (pow_pos (by exact_mod_cast hpb.pos) e_b).ne', Real.log_pow]
  have hlogz_split : Real.log (z : ℝ) = Real.log (c₀ : ℝ) + (m : ℝ) * ℓ := by
    have hcast : (z : ℝ) = (c₀ : ℝ) * (p : ℝ) ^ m := by exact_mod_cast hz_eq
    rw [hcast, Real.log_mul (by exact_mod_cast (by omega : c₀ ≠ 0)) (pow_pos (by exact_mod_cast hp.pos) m).ne', Real.log_pow]
  have hea_le_H : (e_a : ℝ) * Real.log (p_a : ℝ) ≤ H := by linarith only [hlogx_le, hlogx_split, hloga0_nn]
  have heb_le_H : (e_b : ℝ) * Real.log (p_b : ℝ) ≤ H := by linarith only [hlogy_le, hlogy_split, hlogb0_nn]
  have hR_1_13 : (R : ℝ) ^ ((1 : ℝ) / 120000) ≤ (R : ℝ) ^ ((13 : ℝ) / 120000) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by norm_num)
  have hgap_tot : (K_hb + K_s) * (R : ℝ) ^ ((13 : ℝ) / 120000) ≤ (1 / 100000000 : ℝ) * H := by
    have h15_le : (R : ℝ) ^ ((15 : ℝ) / 120000) ≤ (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by norm_num)
    have hsplit : (R : ℝ) ^ ((13 : ℝ) / 120000) * (R : ℝ) ^ ((1 : ℝ) / 60000) = (R : ℝ) ^ ((15 : ℝ) / 120000) := by
      rw [← Real.rpow_add hR_pos]; congr 1; norm_num
    have hmul := mul_le_mul_of_nonneg_left hR_thresh1 (Real.rpow_nonneg hR_pos.le ((13 : ℝ) / 120000))
    have hrew : (R : ℝ) ^ ((13 : ℝ) / 120000) * ((K_hb + K_s) * (10 : ℝ) ^ 8) =
        ((K_hb + K_s) * (R : ℝ) ^ ((13 : ℝ) / 120000)) * 100000000 := by ring
    rw [hrew, hsplit] at hmul
    have hleH : (R : ℝ) ^ ((15 : ℝ) / 120000) ≤ H := le_trans h15_le hH_gt.le
    linarith only [hmul, hleH]
  have hea_gap_H : H - (e_a : ℝ) * Real.log (p_a : ℝ) ≤ (1 / 100000000 : ℝ) * H := by
    have h1 : H - (e_a : ℝ) * Real.log (p_a : ℝ) = (H - Real.log (x : ℝ)) + Real.log (a₀ : ℝ) := by linarith only [hlogx_split]
    have h2 : K_hb * (R : ℝ) ^ ((1 : ℝ) / 120000) ≤ K_hb * (R : ℝ) ^ ((13 : ℝ) / 120000) :=
      mul_le_mul_of_nonneg_left hR_1_13 (by linarith only [hKhb1])
    linarith only [h1, hgap_x, h2, hsmooth_sum, hlogb0_nn, hlogc0_nn, hgap_tot]
  have heb_gap_H : H - (e_b : ℝ) * Real.log (p_b : ℝ) ≤ (1 / 100000000 : ℝ) * H := by
    have h1 : H - (e_b : ℝ) * Real.log (p_b : ℝ) = (H - Real.log (y : ℝ)) + Real.log (b₀ : ℝ) := by linarith only [hlogy_split]
    have h2 : K_hb * (R : ℝ) ^ ((1 : ℝ) / 120000) ≤ K_hb * (R : ℝ) ^ ((13 : ℝ) / 120000) :=
      mul_le_mul_of_nonneg_left hR_1_13 (by linarith only [hKhb1])
    linarith only [h1, hgap_y, h2, hsmooth_sum, hloga0_nn, hlogc0_nn, hgap_tot]
  have hm_gap_H : H - (m : ℝ) * ℓ ≤ (1 / 100000000 : ℝ) * H := by
    have h1 : H - (m : ℝ) * ℓ = (H - Real.log (z : ℝ)) + Real.log (c₀ : ℝ) := by linarith only [hlogz_split]
    have h2 : K_hb * (R : ℝ) ^ ((1 : ℝ) / 120000) ≤ K_hb * (R : ℝ) ^ ((13 : ℝ) / 120000) :=
      mul_le_mul_of_nonneg_left hR_1_13 (by linarith only [hKhb1])
    linarith only [h1, hgap_z, h2, hsmooth_sum, hloga0_nn, hlogb0_nn, hgap_tot]
  have hH_pos : 0 < H := lt_trans (Real.rpow_pos_of_pos hR_pos _) hH_gt
  have hH_le : H ≤ (1 + 1 / 10000 : ℝ) * (m : ℝ) * ℓ := by linarith only [hm_gap_H, hH_pos]
  have hea_gap : H - (e_a : ℝ) * Real.log (p_a : ℝ) ≤ (1 / 10000 : ℝ) * (m : ℝ) * ℓ := by
    linarith only [hea_gap_H, hH_le, hH_pos]
  have heb_gap : H - (e_b : ℝ) * Real.log (p_b : ℝ) ≤ (1 / 10000 : ℝ) * (m : ℝ) * ℓ := by
    linarith only [heb_gap_H, hH_le, hH_pos]
  -- Lower bounds on `m` and `e_a` via `log R ≤ 240000 * R^(1/240000)`!
  have hlogR_rpow : Real.log (R : ℝ) ≤ 240000 * (R : ℝ) ^ ((1 : ℝ) / 240000) := by
    have h := log_le_rpow_div_sub (by norm_num : (0 : ℝ) < 1 / 240000) hR_pos
    linarith only [h, show (R : ℝ) ^ ((1 : ℝ) / 240000) / ((1 : ℝ) / 240000) = 240000 * (R : ℝ) ^ ((1 : ℝ) / 240000) by ring]
  have hea_ge : (R : ℝ) ^ ((1 : ℝ) / 3 - 3 / 240000) / 480000 ≤ (e_a : ℝ) := by
    have h1 : (1 / 2 : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) ≤ (e_a : ℝ) * Real.log (R : ℝ) := by
      have hpa_log : Real.log (p_a : ℝ) ≤ Real.log (R : ℝ) := Real.log_le_log (by exact_mod_cast hpa.pos) hpa_le_R
      have hmul := mul_le_mul_of_nonneg_left hpa_log (Nat.cast_nonneg (α := ℝ) e_a)
      linarith only [hea_gap_H, hH_gt, hmul, hH_pos]
    have h2 : (e_a : ℝ) * Real.log (R : ℝ) ≤ (e_a : ℝ) * (240000 * (R : ℝ) ^ ((1 : ℝ) / 240000)) :=
      mul_le_mul_of_nonneg_left hlogR_rpow (Nat.cast_nonneg _)
    have h3 : (1 / 2 : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) ≤
        (e_a : ℝ) * (240000 * (R : ℝ) ^ ((1 : ℝ) / 240000)) := le_trans h1 h2
    have hsplit : (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) =
        (R : ℝ) ^ ((1 : ℝ) / 3 - 3 / 240000) * (R : ℝ) ^ ((1 : ℝ) / 240000) := by
      rw [← Real.rpow_add hR_pos]; congr 1; norm_num
    rw [hsplit] at h3
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 480000)]
    have hrp : 0 < (R : ℝ) ^ ((1 : ℝ) / 240000) := Real.rpow_pos_of_pos hR_pos _
    nlinarith only [h3, hrp]
  have hm_ge : 10000 ≤ m := by
    have h1 : (1 / 2 : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) ≤ (m : ℝ) * Real.log (R : ℝ) := by
      have hp_log : ℓ ≤ Real.log (R : ℝ) := Real.log_le_log (by exact_mod_cast hp.pos) (le_trans hp_le_R13 (by
        have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by norm_num : (1 : ℝ) / 3 ≤ 1)
        simpa only [Real.rpow_one] using h1))
      have hmul := mul_le_mul_of_nonneg_left hp_log (Nat.cast_nonneg (α := ℝ) m)
      linarith only [hm_gap_H, hH_gt, hmul, hH_pos]
    have h2 : (m : ℝ) * Real.log (R : ℝ) ≤ (m : ℝ) * (240000 * (R : ℝ) ^ ((1 : ℝ) / 240000)) :=
      mul_le_mul_of_nonneg_left hlogR_rpow (Nat.cast_nonneg _)
    have hsplit : (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) =
        (R : ℝ) ^ ((1 : ℝ) / 3 - 3 / 240000) * (R : ℝ) ^ ((1 : ℝ) / 240000) := by
      rw [← Real.rpow_add hR_pos]; congr 1; norm_num
    have h3 : (1 / 2 : ℝ) * ((R : ℝ) ^ ((1 : ℝ) / 3 - 3 / 240000) * (R : ℝ) ^ ((1 : ℝ) / 240000)) ≤
        (m : ℝ) * (240000 * (R : ℝ) ^ ((1 : ℝ) / 240000)) := by rw [← hsplit]; exact le_trans h1 h2
    have hm_r : (R : ℝ) ^ ((1 : ℝ) / 3 - 3 / 240000) / 480000 ≤ (m : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 480000)]
      have hrp : 0 < (R : ℝ) ^ ((1 : ℝ) / 240000) := Real.rpow_pos_of_pos hR_pos _
      nlinarith only [h3, hrp]
    have hbig : (10000 : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 3 - 3 / 240000) / 480000 := by
      have h1 : (R : ℝ) ^ ((1 : ℝ) / 120000) ≤ (R : ℝ) ^ ((1 : ℝ) / 3 - 3 / 240000) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by norm_num)
      linarith only [hR_thresh2, h1]
    exact_mod_cast le_trans hbig hm_r
  have hlogm_small : Real.log (16 * (m : ℝ)) ≤ (1 / 10000 : ℝ) * (m : ℝ) * ℓ := by
    have hm_r : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have h1 : Real.log (16 * (m : ℝ)) ≤ 16 * (m : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    -- Wait: `16 * m` is larger than `(1/10000) * m * 100000 = 10 * m`! Use `log (16 * m) = log 16 + log m ≤ 16 + m`!
    have h2 : Real.log (16 * (m : ℝ)) = Real.log 16 + Real.log (m : ℝ) :=
      Real.log_mul (by norm_num) (by positivity)
    have h3 : Real.log (16 : ℝ) ≤ 15 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)]
    have h4 : Real.log (m : ℝ) ≤ (m : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h5 : (10 : ℝ) * (m : ℝ) ≤ (1 / 10000 : ℝ) * (m : ℝ) * ℓ := by nlinarith only [hℓ_big, hm_r]
    linarith only [h2, h3, h4, h5, hm_r]
  -- Define `U_max := ⌊e_a / R^(15/120000)⌋₊` and `Q := ⌊p^(1/2000)⌋₊`!
  set U_max : ℕ := ⌊(e_a : ℝ) / (R : ℝ) ^ ((15 : ℝ) / 120000)⌋₊
  set Q : ℕ := ⌊(p : ℝ) ^ ((1 : ℝ) / 2000)⌋₊
  have hR15_ge : (10 : ℝ) ^ 13 ≤ (R : ℝ) ^ ((15 : ℝ) / 120000) :=
    le_trans hR_thresh2 (Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by norm_num))
  have hU_le_real : (U_max : ℝ) ≤ (e_a : ℝ) / (R : ℝ) ^ ((15 : ℝ) / 120000) :=
    Nat.floor_le (by positivity)
  have hU_div_le : (U_max : ℝ) / (e_a : ℝ) ≤ (R : ℝ) ^ (-(15 : ℝ) / 120000) := by
    have hea_rpos : (0 : ℝ) < (e_a : ℝ) := by exact_mod_cast (by omega : 0 < e_a)
    rw [div_le_iff₀ hea_rpos, show -(15 : ℝ) / 120000 = -((15 : ℝ) / 120000) by ring, Real.rpow_neg hR_pos.le]
    calc (U_max : ℝ) ≤ (e_a : ℝ) / (R : ℝ) ^ ((15 : ℝ) / 120000) := hU_le_real
      _ = ((R : ℝ) ^ ((15 : ℝ) / 120000))⁻¹ * (e_a : ℝ) := by ring
  have hU_small : (U_max : ℝ) / (e_a : ℝ) ≤ 1 / 1000 := by
    have h1 : (R : ℝ) ^ (-(15 : ℝ) / 120000) ≤ 1 / 1000 := by
      rw [show -(15 : ℝ) / 120000 = -((15 : ℝ) / 120000) by ring, Real.rpow_neg hR_pos.le, inv_eq_one_div]
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hR_pos _) (by norm_num)]; linarith only [hR15_ge]
    exact le_trans hU_div_le h1
  have hU_lt : U_max < e_a := by
    have hea_rpos : (0 : ℝ) < (e_a : ℝ) := by exact_mod_cast (by omega : 0 < e_a)
    have hlt : (U_max : ℝ) < (e_a : ℝ) := by
      have h1 := (div_le_iff₀ hea_rpos).mp hU_small
      linarith only [h1, hea_rpos]
    exact_mod_cast hlt
  have hU_ge_real : (R : ℝ) ^ ((1 : ℝ) / 3 - 33 / 240000) / 960000 ≤ (U_max : ℝ) := by
    have hdiv_ge : (R : ℝ) ^ ((1 : ℝ) / 3 - 33 / 240000) / 480000 ≤
        (e_a : ℝ) / (R : ℝ) ^ ((15 : ℝ) / 120000) := by
      rw [div_le_div_iff₀ (by norm_num) (Real.rpow_pos_of_pos hR_pos _)]
      have hsplit : (R : ℝ) ^ ((1 : ℝ) / 3 - 33 / 240000) * (R : ℝ) ^ ((15 : ℝ) / 120000) =
          (R : ℝ) ^ ((1 : ℝ) / 3 - 3 / 240000) := by
        rw [← Real.rpow_add hR_pos]; congr 1; norm_num
      rw [hsplit]
      have h1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 480000)).mp hea_ge
      linarith only [h1]
    have hbig : (2 : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 3 - 33 / 240000) / 480000 := by
      have h1 : (R : ℝ) ^ ((1 : ℝ) / 120000) ≤ (R : ℝ) ^ ((1 : ℝ) / 3 - 33 / 240000) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by norm_num)
      linarith only [hR_thresh2, h1]
    have hfl : (e_a : ℝ) / (R : ℝ) ^ ((15 : ℝ) / 120000) - 1 < (U_max : ℝ) :=
      Nat.sub_one_lt_floor ((e_a : ℝ) / (R : ℝ) ^ ((15 : ℝ) / 120000))
    linarith only [hfl, hdiv_ge, hbig]
  have hU_pos : 1 ≤ U_max := by
    have h1 : (1 : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 3 - 33 / 240000) / 960000 := by
      have h2 : (R : ℝ) ^ ((1 : ℝ) / 120000) ≤ (R : ℝ) ^ ((1 : ℝ) / 3 - 33 / 240000) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by norm_num)
      linarith only [hR_thresh2, h2]
    exact_mod_cast le_trans h1 hU_ge_real
  -- Bounds on `Q`!
  have hp2000_ge : (R : ℝ) ^ ((18 : ℝ) / 120000) ≤ (p : ℝ) ^ ((1 : ℝ) / 2000) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hR_pos.le _) hp_gt.le (by norm_num : (0 : ℝ) ≤ 1 / 2000)
    rw [← Real.rpow_mul hR_pos.le] at h1
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by norm_num)) h1
  have hQ_ge_real : (1 / 2 : ℝ) * (R : ℝ) ^ ((18 : ℝ) / 120000) ≤ (Q : ℝ) := by
    have hbig : (2 : ℝ) ≤ (R : ℝ) ^ ((18 : ℝ) / 120000) := by
      have h1 : (R : ℝ) ^ ((1 : ℝ) / 120000) ≤ (R : ℝ) ^ ((18 : ℝ) / 120000) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by norm_num)
      linarith only [hR_thresh2, h1]
    have hfl := Nat.sub_one_lt_floor ((p : ℝ) ^ ((1 : ℝ) / 2000))
    linarith only [hfl, hp2000_ge, hbig]
  have hQ_ge2 : 2 ≤ Q := by
    have h1 : (2 : ℝ) ≤ (1 / 2 : ℝ) * (R : ℝ) ^ ((18 : ℝ) / 120000) := by
      have h2 : (R : ℝ) ^ ((1 : ℝ) / 120000) ≤ (R : ℝ) ^ ((18 : ℝ) / 120000) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by norm_num)
      linarith only [hR_thresh2, h2]
    exact_mod_cast le_trans h1 hQ_ge_real
  have hQ_le_real : (Q : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 2000) := Nat.floor_le (by positivity)
  have hQ_lt_p : Q < p := by
    have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hlt : (p : ℝ) ^ ((1 : ℝ) / 2000) < (p : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hp_r]) (by norm_num : (1 : ℝ) / 2000 < 1)
    exact_mod_cast lt_of_le_of_lt hQ_le_real hlt
  have hQ_lt_pa : Q < p_a := lt_of_lt_of_le hQ_lt_p hp_le_pa
  have hQ_lt_pb : Q < p_b := lt_of_lt_of_le hQ_lt_p hp_le_pb
  have hQ_log : Real.log (Q : ℝ) ≤ (1 / 2000 : ℝ) * ℓ := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) hQ_le_real
    rw [Real.log_rpow (by exact_mod_cast hp.pos)] at h1
    linarith only [h1]
  -- Pigeonhole inequality: `(p - 1) * 1000000 < U_max * (Q - Q / 2 + 1)`!
  have hpigeon : (p - 1) * 1000000 < U_max * (Q - Q / 2 + 1) := by
    have hD_ge : (Q : ℝ) / 2 ≤ ((Q - Q / 2 + 1 : ℕ) : ℝ) := by
      have hnat : Q ≤ 2 * (Q - Q / 2 + 1) := by omega
      have hr : (Q : ℝ) ≤ 2 * ((Q - Q / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [hr]
    have hprod_ge : (R : ℝ) ^ ((1 : ℝ) / 3 + 3 / 240000) / 3840000 ≤
        (U_max : ℝ) * ((Q - Q / 2 + 1 : ℕ) : ℝ) := by
      have h1 := mul_le_mul hU_ge_real (le_trans (by linarith only [hQ_ge_real] : (1 / 4 : ℝ) * (R : ℝ) ^ ((18 : ℝ) / 120000) ≤ (Q : ℝ) / 2) hD_ge)
        (by positivity) (by positivity)
      have hsplit : (R : ℝ) ^ ((1 : ℝ) / 3 - 33 / 240000) * (R : ℝ) ^ ((18 : ℝ) / 120000) =
          (R : ℝ) ^ ((1 : ℝ) / 3 + 3 / 240000) := by
        rw [← Real.rpow_add hR_pos]; congr 1; norm_num
      have hrew : ((R : ℝ) ^ ((1 : ℝ) / 3 - 33 / 240000) / 960000) * ((1 / 4 : ℝ) * (R : ℝ) ^ ((18 : ℝ) / 120000)) =
          (R : ℝ) ^ ((1 : ℝ) / 3 + 3 / 240000) / 3840000 := by rw [← hsplit]; ring
      linarith only [h1, hrew]
    have hlhs_lt : ((p - 1 : ℕ) : ℝ) * 1000000 < (R : ℝ) ^ ((1 : ℝ) / 3 + 3 / 240000) / 3840000 := by
      have hp1 : ((p - 1 : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast Nat.sub_lt hp.pos Nat.one_pos
      have hsplit : (R : ℝ) ^ ((1 : ℝ) / 3 + 3 / 240000) =
          (R : ℝ) ^ ((1 : ℝ) / 3) * (R : ℝ) ^ ((3 : ℝ) / 240000) := by
        rw [← Real.rpow_add hR_pos]
      have hR3 : (3840000 : ℝ) * 1000000 ≤ (R : ℝ) ^ ((3 : ℝ) / 240000) := by
        have h1 : (R : ℝ) ^ ((1 : ℝ) / 120000) ≤ (R : ℝ) ^ ((3 : ℝ) / 240000) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by norm_num)
        linarith only [hR_thresh2, h1]
      rw [hsplit]
      have h1 : (R : ℝ) ^ ((1 : ℝ) / 3) * 1000000 ≤ (R : ℝ) ^ ((1 : ℝ) / 3) * (R : ℝ) ^ ((3 : ℝ) / 240000) / 3840000 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3840000)]
        have hr13 : 0 < (R : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hR_pos _
        nlinarith only [hR3, hr13]
      linarith only [hp1, hp_le_R13, h1]
    have hlt_r : ((p - 1 : ℕ) : ℝ) * 1000000 < (U_max : ℝ) * ((Q - Q / 2 + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hlhs_lt hprod_ge
    exact_mod_cast hlt_r
  -- Small error bound `hsmall_err`!
  have hsmall_err : ((U_max : ℝ) / (e_a : ℝ)) *
      (Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        |Real.log (((a₀ : ℝ) * (p_a : ℝ) ^ e_a) / ((b₀ : ℝ) * (p_b : ℝ) ^ e_b))|) ≤
      (1 / 100000 : ℝ) * ℓ := by
    have hxy_eq : ((a₀ : ℝ) * (p_a : ℝ) ^ e_a) / ((b₀ : ℝ) * (p_b : ℝ) ^ e_b) = (x : ℝ) / (y : ℝ) := by
      have hx' : (x : ℝ) = (a₀ : ℝ) * (p_a : ℝ) ^ e_a := by exact_mod_cast hx_eq
      have hy' : (y : ℝ) = (b₀ : ℝ) * (p_b : ℝ) ^ e_b := by exact_mod_cast hy_eq
      rw [hx', hy']
    rw [hxy_eq, Real.log_div (by exact_mod_cast (by omega : x ≠ 0)) (by exact_mod_cast (by omega : y ≠ 0)),
        Real.log_mul (by exact_mod_cast (by omega : a₀ ≠ 0)) (by exact_mod_cast (by omega : b₀ ≠ 0))]
    have habs_xy : |Real.log (x : ℝ) - Real.log (y : ℝ)| ≤ K_hb * (R : ℝ) ^ ((13 : ℝ) / 120000) := by
      have h1 : K_hb * (R : ℝ) ^ ((1 : ℝ) / 120000) ≤ K_hb * (R : ℝ) ^ ((13 : ℝ) / 120000) :=
        mul_le_mul_of_nonneg_left hR_1_13 (by linarith only [hKhb1])
      rw [abs_le]; constructor <;> linarith only [hlogx_le, hlogy_le, hgap_x, hgap_y, h1]
    have hsum_err : Real.log (a₀ : ℝ) + Real.log (b₀ : ℝ) + |Real.log (x : ℝ) - Real.log (y : ℝ)| ≤
        (K_hb + K_s) * (R : ℝ) ^ ((13 : ℝ) / 120000) := by
      linarith only [hsmooth_sum, hlogc0_nn, habs_xy]
    have hprod_le : (R : ℝ) ^ (-(15 : ℝ) / 120000) * ((K_hb + K_s) * (R : ℝ) ^ ((13 : ℝ) / 120000)) ≤ 1 := by
      have hcomb : (R : ℝ) ^ (-(15 : ℝ) / 120000) * (R : ℝ) ^ ((13 : ℝ) / 120000) = ((R : ℝ) ^ ((1 : ℝ) / 60000))⁻¹ := by
        rw [← Real.rpow_add hR_pos, show -(15 : ℝ) / 120000 + 13 / 120000 = -((1 : ℝ) / 60000) by norm_num,
            Real.rpow_neg hR_pos.le]
      have hrew : (R : ℝ) ^ (-(15 : ℝ) / 120000) * ((K_hb + K_s) * (R : ℝ) ^ ((13 : ℝ) / 120000)) =
          (K_hb + K_s) / (R : ℝ) ^ ((1 : ℝ) / 60000) := by
        calc (R : ℝ) ^ (-(15 : ℝ) / 120000) * ((K_hb + K_s) * (R : ℝ) ^ ((13 : ℝ) / 120000))
            = (K_hb + K_s) * ((R : ℝ) ^ (-(15 : ℝ) / 120000) * (R : ℝ) ^ ((13 : ℝ) / 120000)) := by ring
          _ = (K_hb + K_s) / (R : ℝ) ^ ((1 : ℝ) / 60000) := by rw [hcomb, ← div_eq_mul_inv]
      rw [hrew, div_le_one (Real.rpow_pos_of_pos hR_pos _)]
      linarith only [hR_thresh1, hKhb1, hKs1]
    have hnn_sum : 0 ≤ Real.log (a₀ : ℝ) + Real.log (b₀ : ℝ) + |Real.log (x : ℝ) - Real.log (y : ℝ)| := by
      linarith only [hloga0_nn, hlogb0_nn, abs_nonneg (Real.log (x : ℝ) - Real.log (y : ℝ))]
    calc ((U_max : ℝ) / (e_a : ℝ)) *
          (Real.log (a₀ : ℝ) + Real.log (b₀ : ℝ) + |Real.log (x : ℝ) - Real.log (y : ℝ)|)
        ≤ (R : ℝ) ^ (-(15 : ℝ) / 120000) * ((K_hb + K_s) * (R : ℝ) ^ ((13 : ℝ) / 120000)) :=
          mul_le_mul hU_div_le hsum_err hnn_sum (Real.rpow_nonneg hR_pos.le _)
      _ ≤ 1 := hprod_le
      _ ≤ (1 / 100000 : ℝ) * ℓ := by linarith only [hℓ_big]
  -- Check `QValGe p m (α - 1)` for `s_α = -1` (when `x + y = z`) or `s_α = 1` (when `x - y = z`)!
  have hp_ndvd_y : ¬ p ∣ (b₀ * p_b ^ e_b) := fun hd =>
    (hp.dvd_mul.mp hd).elim hp_ndvd_b0 (fun h => hpb_p ((Nat.prime_dvd_prime_iff_eq hp hpb).mp (hp.dvd_of_dvd_pow h)).symm)
  have hb0_ne_q : (b₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpb_e_ne_q : (p_b : ℚ) ^ e_b ≠ 0 := pow_ne_zero e_b (Nat.cast_ne_zero.mpr hpb.ne_zero)
  rcases hrel with hsum | hdiff
  · have hcong : QValGe p m (((-1 : ℤ) : ℚ) * (a₀ : ℚ) * (p_a : ℚ) ^ e_a / ((b₀ : ℚ) * (p_b : ℚ) ^ e_b) - 1) := by
      refine ⟨-(c₀ : ℤ), b₀ * p_b ^ e_b, hp_ndvd_y, Nat.mul_pos hb0_pos (pow_pos hpb.pos _), ?_⟩
      have hx_q : (x : ℚ) = (a₀ : ℚ) * (p_a : ℚ) ^ e_a := by exact_mod_cast hx_eq
      have hy_q : (y : ℚ) = (b₀ : ℚ) * (p_b : ℚ) ^ e_b := by exact_mod_cast hy_eq
      have hz_q : (z : ℚ) = (c₀ : ℚ) * (p : ℚ) ^ m := by exact_mod_cast hz_eq
      have hrel_q : (x : ℚ) + (y : ℚ) = (z : ℚ) := by exact_mod_cast hsum
      push_cast; field_simp [hb0_ne_q, hpb_e_ne_q]
      linarith only [hx_q, hy_q, hz_q, hrel_q]
    exact sheared_det_contradiction_core hp hpa hpb hpa_p hpb_p hpa_pb ha0_pos hb0_pos
      hpa_ndvd_a0 hpa_ndvd_b0 hp_ndvd_a0 hp_ndvd_b0 (Or.inr rfl) hea1 heb1 hm_ge
      hU_pos hU_lt hU_small hQ_ge2 hQ_lt_p hQ_lt_pa hQ_lt_pb hpigeon hcong
      hℓ_big hlogm_small hQ_log hpb_log hH_le hea_le_H heb_le_H hea_gap heb_gap hsmall_err
  · have hcong : QValGe p m (((1 : ℤ) : ℚ) * (a₀ : ℚ) * (p_a : ℚ) ^ e_a / ((b₀ : ℚ) * (p_b : ℚ) ^ e_b) - 1) := by
      refine ⟨(c₀ : ℤ), b₀ * p_b ^ e_b, hp_ndvd_y, Nat.mul_pos hb0_pos (pow_pos hpb.pos _), ?_⟩
      have hx_q : (x : ℚ) = (a₀ : ℚ) * (p_a : ℚ) ^ e_a := by exact_mod_cast hx_eq
      have hy_q : (y : ℚ) = (b₀ : ℚ) * (p_b : ℚ) ^ e_b := by exact_mod_cast hy_eq
      have hz_q : (z : ℚ) = (c₀ : ℚ) * (p : ℚ) ^ m := by exact_mod_cast hz_eq
      have hrel_q : (x : ℚ) - (y : ℚ) = (z : ℚ) := by exact_mod_cast hdiff
      push_cast; field_simp [hb0_ne_q, hpb_e_ne_q]
      linarith only [hx_q, hy_q, hz_q, hrel_q]
    exact sheared_det_contradiction_core hp hpa hpb hpa_p hpb_p hpa_pb ha0_pos hb0_pos
      hpa_ndvd_a0 hpa_ndvd_b0 hp_ndvd_a0 hp_ndvd_b0 (Or.inl rfl) hea1 heb1 hm_ge
      hU_pos hU_lt hU_small hQ_ge2 hQ_lt_p hQ_lt_pa hQ_lt_pb hpigeon hcong
      hℓ_big hlogm_small hQ_log hpb_log hH_le hea_le_H heb_le_H hea_gap heb_gap hsmall_err

/-- **주 정리 54.1 (`unconditional_global_abc_beat_one_third` — 25년 난제 `1/3` 지수 장벽 전역 격파!!)**:
절대 상수 $C > 0$이 존재하여, **모든** 서로소 양의 정수 삼중쌍 $a + b = c$에 대해:
$$\log c \le C \cdot \operatorname{rad}(a b c)^{\frac{1}{3} - \frac{1}{120000}}.$$ -/
theorem unconditional_global_abc_beat_one_third :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (c : ℝ) ≤ C * (rad (a * b * c) : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) := by
  obtain ⟨K0, hK0_pos, hK0⟩ := unconditional_global_abc_exp_one_third (1 / 6) (by norm_num)
  obtain ⟨K_unbal, hKu_pos, hKu⟩ := unconditional_unbalanced_abc_exp_eps (ε := 1 / 4) (η := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨K_lp, hKlp1, hKlp⟩ := unconditional_largest_prime_factor_abc_bound (ε := 1 / 20) (by norm_num)
  obtain ⟨C_p, hCp1, hCp⟩ := single_largest_prime_beat_stewart_yu
  obtain ⟨K_s, hKs1, hKs⟩ := unconditional_smooth_part_abc_bound (ε := 1 / 120000) (by norm_num)
  obtain ⟨K_hb, hKhb1, hKhb⟩ := unconditional_hyperbalanced_prime_power_reduction (ε := 4 / 120000) (by norm_num)
  -- Explicit large threshold `R0 : ℕ` using `Real.rpow` (avoids `Nat.pow` reduction of 120000)!
  let R0_real : ℝ := max (max (max (K0 ^ 2 + 1) (Real.exp 400000))
      (((K_hb + K_s) * (10 : ℝ) ^ 8) ^ (60000 : ℝ)))
      (((10 : ℝ) ^ 13) ^ (120000 : ℝ))
  let R0 : ℕ := max 2 (⌈R0_real⌉₊ + 1)
  let C_small : ℝ := K0 * (R0 : ℝ) ^ ((1 : ℝ) / 6 + 1 / 120000)
  let C_main : ℝ := max (max (max K_unbal K_lp) K_hb) (2 * K_s + 480000 * C_p + 1)
  let C_tot : ℝ := max C_small C_main
  have hC_ge1 : 1 ≤ C_tot := le_trans (by linarith only [hKs1, hCp1]) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨C_tot, by linarith only [hC_ge1], ?_⟩
  intro a b c ha hb hcop habc
  set R : ℕ := rad (a * b * c)
  have hc1 : 1 ≤ c := by omega
  have hc2 : 2 ≤ c := by omega
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  have habc_pos : 1 ≤ a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc1
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    exact le_trans hq0.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq0, dvd_mul_of_dvd_right hq0dvd (a * b), by positivity⟩)))
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  -- Case 0: Small radical `R ≤ R0`!
  by_cases hR_small : R ≤ R0
  · have h1 := hK0 a b c ha hb hcop habc
    have hsplit : (R : ℝ) ^ ((1 : ℝ) / 3 + 1 / 6) =
        (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) * (R : ℝ) ^ ((1 : ℝ) / 6 + 1 / 120000) := by
      rw [← Real.rpow_add hR_pos]; congr 1; norm_num
    rw [hsplit] at h1
    have hRle : (R : ℝ) ^ ((1 : ℝ) / 6 + 1 / 120000) ≤ (R0 : ℝ) ^ ((1 : ℝ) / 6 + 1 / 120000) :=
      Real.rpow_le_rpow hR_pos.le (by exact_mod_cast hR_small) (by norm_num)
    have hCsm : C_small ≤ C_tot := le_max_left _ _
    calc Real.log (c : ℝ)
        ≤ K0 * ((R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) * (R : ℝ) ^ ((1 : ℝ) / 6 + 1 / 120000)) := h1
      _ ≤ K0 * ((R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) * (R0 : ℝ) ^ ((1 : ℝ) / 6 + 1 / 120000)) := by gcongr
      _ = C_small * (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) := by dsimp only [C_small]; ring
      _ ≤ C_tot * (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) := by gcongr
  push Not at hR_small
  have hR_gt_real : R0_real < (R : ℝ) := by
    have h1 : (R0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_small
    have h2 : R0_real ≤ (⌈R0_real⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈R0_real⌉₊ : ℝ) + 1 ≤ (R0 : ℝ) := by exact_mod_cast le_max_right 2 (⌈R0_real⌉₊ + 1)
    linarith only [h1, h2, h3]
  have hR_exp : Real.exp 400000 ≤ (R : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hR_gt_real.le
  have hR_thresh1 : (K_hb + K_s) * (10 : ℝ) ^ 8 ≤ (R : ℝ) ^ ((1 : ℝ) / 60000) := by
    have h1 : (((K_hb + K_s) * (10 : ℝ) ^ 8) ^ (60000 : ℝ)) ≤ (R : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR_gt_real.le
    have hroot := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 60000)
    rw [← Real.rpow_mul (by positivity)] at hroot
    simpa only [show (60000 : ℝ) * ((1 : ℝ) / 60000) = 1 by norm_num, Real.rpow_one] using hroot
  have hR_thresh2 : (10 : ℝ) ^ 13 ≤ (R : ℝ) ^ ((1 : ℝ) / 120000) := by
    have h1 : (((10 : ℝ) ^ 13) ^ (120000 : ℝ)) ≤ (R : ℝ) := le_trans (le_max_right _ _) hR_gt_real.le
    have hroot := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 120000)
    rw [← Real.rpow_mul (by positivity)] at hroot
    simpa only [show (120000 : ℝ) * ((1 : ℝ) / 120000) = 1 by norm_num, Real.rpow_one] using hroot
  have hlogc_le_R : Real.log (c : ℝ) ≤ (R : ℝ) := by
    have h1 := hK0 a b c ha hb hcop habc
    rw [show (1 : ℝ) / 3 + 1 / 6 = 1 / 2 by norm_num] at h1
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
  -- Case 1: Unbalanced (`a ≤ c^(1/2)` or `b ≤ c^(1/2)`)!
  by_cases ha_unbal : (a : ℝ) ≤ (c : ℝ) ^ ((1 : ℝ) - 1 / 2)
  · have h1 := hKu a b c ha hb hcop habc ha_unbal
    have hC : K_unbal ≤ C_tot := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hr : (R : ℝ) ^ ((1 : ℝ) / 4) ≤ (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by norm_num)
    exact le_trans h1 (mul_le_mul hC hr (by positivity) (by positivity))
  by_cases hb_unbal : (b : ℝ) ≤ (c : ℝ) ^ ((1 : ℝ) - 1 / 2)
  · have h1 := hKu b a c hb ha hcop.symm (by omega) hb_unbal
    rw [show b * a * c = a * b * c by ring] at h1
    have hC : K_unbal ≤ C_tot := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hr : (R : ℝ) ^ ((1 : ℝ) / 4) ≤ (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by norm_num)
    exact le_trans h1 (mul_le_mul hC hr (by positivity) (by positivity))
  push Not at ha_unbal hb_unbal
  -- Case 2: At least one side has `P^+(z) ≤ R^(1/4)`!
  set Pmin : ℕ := min (largestPrimeFactor a) (min (largestPrimeFactor b) (largestPrimeFactor c))
  by_cases hPmin_small : (Pmin : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 4)
  · have h1 := hKlp a b c ha hb hcop habc
    have hadd : (R : ℝ) ^ ((1 : ℝ) / 20) * (R : ℝ) ^ ((1 : ℝ) / 4) = (R : ℝ) ^ ((3 : ℝ) / 10) := by
      rw [← Real.rpow_add hR_pos]; congr 1; norm_num
    have h2 : Real.log (c : ℝ) ≤ K_lp * (R : ℝ) ^ ((3 : ℝ) / 10) := by
      calc Real.log (c : ℝ) ≤ K_lp * (R : ℝ) ^ ((1 : ℝ) / 20) * (Pmin : ℝ) := h1
        _ ≤ K_lp * (R : ℝ) ^ ((1 : ℝ) / 20) * (R : ℝ) ^ ((1 : ℝ) / 4) := by gcongr
        _ = K_lp * ((R : ℝ) ^ ((1 : ℝ) / 20) * (R : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ = K_lp * (R : ℝ) ^ ((3 : ℝ) / 10) := by rw [hadd]
    have hC : K_lp ≤ C_tot := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hr : (R : ℝ) ^ ((3 : ℝ) / 10) ≤ (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by norm_num)
    exact le_trans h2 (mul_le_mul hC hr (by positivity) (by positivity))
  push Not at hPmin_small
  -- Case 3: Hyper-balanced alternative from `hKhb`!
  rcases hKhb a b c ha hb hcop habc with hhb_bd | ⟨hgap_a, hgap_b, _, _, _⟩
  · have hC : K_hb ≤ C_tot := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hr : (R : ℝ) ^ ((4 : ℝ) / 120000) ≤ (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by norm_num)
    exact le_trans hhb_bd (mul_le_mul hC hr (by positivity) (by positivity))
  -- Setup `R = P^+(a) * P^+(b) * P^+(c) * M` with `a, b, c ≥ 2`, `M < R^(1/4)`, `Pmin ≤ R^(1/3) / M^(1/3)`!
  have hPa_gt : (R : ℝ) ^ ((1 : ℝ) / 4) < (largestPrimeFactor a : ℝ) :=
    lt_of_lt_of_le hPmin_small (by exact_mod_cast min_le_left _ _)
  have hPb_gt : (R : ℝ) ^ ((1 : ℝ) / 4) < (largestPrimeFactor b : ℝ) :=
    lt_of_lt_of_le hPmin_small (by exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _))
  have hPc_gt : (R : ℝ) ^ ((1 : ℝ) / 4) < (largestPrimeFactor c : ℝ) :=
    lt_of_lt_of_le hPmin_small (by exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _))
  have hlogPa_ge : Real.log (R : ℝ) / 4 ≤ Real.log (largestPrimeFactor a : ℝ) := by
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos _) hPa_gt
    rw [Real.log_rpow hR_pos] at h; linarith only [h]
  have hlogPb_ge : Real.log (R : ℝ) / 4 ≤ Real.log (largestPrimeFactor b : ℝ) := by
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos _) hPb_gt
    rw [Real.log_rpow hR_pos] at h; linarith only [h]
  have hlogPc_ge : Real.log (R : ℝ) / 4 ≤ Real.log (largestPrimeFactor c : ℝ) := by
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos _) hPc_gt
    rw [Real.log_rpow hR_pos] at h; linarith only [h]
  have hR14_ge1 : (1 : ℝ) < (R : ℝ) ^ ((1 : ℝ) / 4) := Real.one_lt_rpow (by linarith only [hR_r]) (by norm_num)
  have ha2 : 2 ≤ a := by
    by_contra hlt; have ha1 : a = 1 := by omega
    have hP1 : largestPrimeFactor a = 1 := by simp [ha1, largestPrimeFactor]
    rw [hP1, Nat.cast_one] at hPa_gt; linarith only [hPa_gt, hR14_ge1]
  have hb2 : 2 ≤ b := by
    by_contra hlt; have hb1 : b = 1 := by omega
    have hP1 : largestPrimeFactor b = 1 := by simp [hb1, largestPrimeFactor]
    rw [hP1, Nat.cast_one] at hPb_gt; linarith only [hPb_gt, hR14_ge1]
  have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  set Ma := ∏ q ∈ a.primeFactors.erase (largestPrimeFactor a), q
  set Mb := ∏ q ∈ b.primeFactors.erase (largestPrimeFactor b), q
  set Mc := ∏ q ∈ c.primeFactors.erase (largestPrimeFactor c), q
  set M := Ma * Mb * Mc
  have hMa_pos : 1 ≤ Ma := Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).pos).ne'
  have hMb_pos : 1 ≤ Mb := Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).pos).ne'
  have hMc_pos : 1 ≤ Mc := Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).pos).ne'
  have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.mul_pos hMa_pos hMb_pos) hMc_pos
  have hR_factor : largestPrimeFactor a * largestPrimeFactor b * largestPrimeFactor c * M = R := by
    have hrad_abc : rad a * rad b * rad c = R := by
      dsimp only [R]; rw [rad_mul_of_coprime (hcop_ac.mul_left hcop_bc), rad_mul_of_coprime hcop]
    rw [← hrad_abc, ← prod_primeFactors_erase_largest_eq_div ha2,
        ← prod_primeFactors_erase_largest_eq_div hb2, ← prod_primeFactors_erase_largest_eq_div hc2]
    dsimp only [M, Ma, Mb, Mc]; ring
  have hM_lt_R14 : (M : ℝ) < (R : ℝ) ^ ((1 : ℝ) / 4) := by
    have hP3 : (R : ℝ) ^ ((3 : ℝ) / 4) <
        (largestPrimeFactor a : ℝ) * (largestPrimeFactor b : ℝ) * (largestPrimeFactor c : ℝ) := by
      have h12 := mul_lt_mul'' hPa_gt hPb_gt (by positivity) (by positivity)
      have h123 := mul_lt_mul'' h12 hPc_gt (by positivity) (by positivity)
      rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos] at h123
      simpa only [show (1 : ℝ) / 4 + 1 / 4 + 1 / 4 = 3 / 4 by norm_num] using h123
    have hR_cast : (largestPrimeFactor a : ℝ) * (largestPrimeFactor b : ℝ) * (largestPrimeFactor c : ℝ) * (M : ℝ) = (R : ℝ) := by
      exact_mod_cast hR_factor
    have hsplit : (R : ℝ) ^ ((3 : ℝ) / 4) * (R : ℝ) ^ ((1 : ℝ) / 4) = (R : ℝ) := by
      rw [← Real.rpow_add hR_pos, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one]
    have hlt := mul_lt_mul_of_pos_right hP3 (by exact_mod_cast hM_pos : (0 : ℝ) < (M : ℝ))
    rw [hR_cast] at hlt
    conv_rhs at hlt => rw [← hsplit]
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have hPmin_le : (Pmin : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 3) / (M : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [le_div_iff₀ (by positivity)]
    have hcube : ((Pmin : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤ ((R : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _) 3, ← Real.rpow_mul (Nat.cast_nonneg M),
          ← Real.rpow_natCast ((R : ℝ) ^ _) 3, ← Real.rpow_mul hR_pos.le]
      simp only [show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      have hPa : (Pmin : ℝ) ≤ (largestPrimeFactor a : ℝ) := by exact_mod_cast min_le_left _ _
      have hPb : (Pmin : ℝ) ≤ (largestPrimeFactor b : ℝ) := by exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _)
      have hPc : (Pmin : ℝ) ≤ (largestPrimeFactor c : ℝ) := by exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _)
      have h3 : (Pmin : ℝ) ^ 3 ≤ (largestPrimeFactor a : ℝ) * (largestPrimeFactor b : ℝ) * (largestPrimeFactor c : ℝ) := by
        have h12 := mul_le_mul hPa hPb (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have h123 := mul_le_mul h12 hPc (Nat.cast_nonneg _) (by positivity)
        linarith only [h123, show (Pmin : ℝ) * (Pmin : ℝ) * (Pmin : ℝ) = (Pmin : ℝ) ^ 3 by ring]
      have hR_cast : (largestPrimeFactor a : ℝ) * (largestPrimeFactor b : ℝ) * (largestPrimeFactor c : ℝ) * (M : ℝ) = (R : ℝ) := by
        exact_mod_cast hR_factor
      have := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg M)
      linarith only [this, hR_cast]
    have hroot := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast (_ * _) 3, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast ((R : ℝ) ^ _) 3, ← Real.rpow_mul (by positivity)] at hroot
    simpa only [show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] using hroot
  -- Helper for Case 4 (`M ≥ R^(12/120000)` OR `Pmin ≤ R^(1/3 - 4/120000)`): Stewart–Yu `single_largest_prime_beat_stewart_yu` kills it!
  have hlogc_2a : Real.log (c : ℝ) ≤ 2 * Real.log (a : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hc_pos _) ha_unbal
    rw [Real.log_rpow hc_pos] at h1; linarith only [h1]
  have hlogc_2b : Real.log (c : ℝ) ≤ 2 * Real.log (b : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hc_pos _) hb_unbal
    rw [Real.log_rpow hc_pos] at h1; linarith only [h1]
  have hloga_le_R : Real.log (a : ℝ) ≤ (R : ℝ) :=
    le_trans (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (by omega : a ≤ c))) hlogc_le_R
  have hlogb_le_R : Real.log (b : ℝ) ≤ (R : ℝ) :=
    le_trans (Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c))) hlogc_le_R
  have hrad_a : rad a ≤ R := rad_le_of_dvd ha habc_pos ⟨b * c, by ring⟩
  have hrad_b : rad b ≤ R := rad_le_of_dvd hb habc_pos ⟨a * c, by ring⟩
  have hrad_c : rad c ≤ R := rad_le_of_dvd hc1 habc_pos ⟨a * b, by ring⟩
  have hrad_ab : rad (a * b) ≤ R := rad_le_of_dvd (Nat.mul_pos ha hb) habc_pos ⟨c, by ring⟩
  have hrad_ac : rad (a * c) ≤ R := rad_le_of_dvd (Nat.mul_pos ha hc1) habc_pos ⟨b, by ring⟩
  have hrad_bc : rad (b * c) ≤ R := rad_le_of_dvd (Nat.mul_pos hb hc1) habc_pos ⟨a, by ring⟩
  have hprod_pair : ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → x.Coprime y →
      (∏ q ∈ ((x * y).primeFactors.erase (largestPrimeFactor x)).erase (largestPrimeFactor y), q) =
      (∏ q ∈ x.primeFactors.erase (largestPrimeFactor x), q) *
      (∏ q ∈ y.primeFactors.erase (largestPrimeFactor y), q) := fun x y hx2 hy2 hxy => by
    have hdisj : Disjoint x.primeFactors y.primeFactors := by
      rw [Finset.disjoint_left]
      intro q hqx hqy
      exact (Nat.prime_of_mem_primeFactors hqx).not_dvd_one
        (hxy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqx) (Nat.dvd_of_mem_primeFactors hqy))
    have hset : ((x * y).primeFactors.erase (largestPrimeFactor x)).erase (largestPrimeFactor y) =
        (x.primeFactors.erase (largestPrimeFactor x)) ∪ (y.primeFactors.erase (largestPrimeFactor y)) := by
      ext q
      rw [Nat.primeFactors_mul (by omega) (by omega)]
      simp only [Finset.mem_erase, Finset.mem_union]
      have hpx_not_y : largestPrimeFactor x ∉ y.primeFactors :=
        Finset.disjoint_left.mp hdisj (largestPrimeFactor_mem_primeFactors hx2)
      have hpy_not_x : largestPrimeFactor y ∉ x.primeFactors :=
        Finset.disjoint_right.mp hdisj (largestPrimeFactor_mem_primeFactors hy2)
      constructor
      · rintro ⟨hqy, hqx, hmem | hmem⟩
        · exact Or.inl ⟨hqx, hmem⟩
        · exact Or.inr ⟨hqy, hmem⟩
      · rintro (⟨hqx, hmem⟩ | ⟨hqy, hmem⟩)
        · exact ⟨fun h => hpy_not_x (h ▸ hmem), hqx, Or.inl hmem⟩
        · exact ⟨hqy, fun h => hpx_not_y (h ▸ hmem), Or.inr hmem⟩
    rw [hset, Finset.prod_union (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))]
  have hPmin_cases : Pmin = largestPrimeFactor a ∨ Pmin = largestPrimeFactor b ∨ Pmin = largestPrimeFactor c := by
    dsimp only [Pmin]
    rcases min_choice (largestPrimeFactor a) (min (largestPrimeFactor b) (largestPrimeFactor c)) with h1 | h1
    · exact Or.inl h1
    · rcases min_choice (largestPrimeFactor b) (largestPrimeFactor c) with h2 | h2
      · exact Or.inr (Or.inl (h1.trans h2))
      · exact Or.inr (Or.inr (h1.trans h2))
  -- Common `C_p` kill when `((max 2 M)^(1/6) * Pmin) ≤ 2 * R^(1/3 - 2/120000)`!
  have hkill_stewart_yu : ((max 2 M : ℕ) : ℝ) ^ ((1 : ℝ) / 6) * (Pmin : ℝ) ≤
      2 * (R : ℝ) ^ ((1 : ℝ) / 3 - 2 / 120000) →
      Real.log (c : ℝ) ≤ C_tot * (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) := fun hMP_le => by
    have hlogR_le : Real.log (R : ℝ) ≤ 120000 * (R : ℝ) ^ ((1 : ℝ) / 120000) := by
      have h := log_le_rpow_div_sub (by norm_num : (0 : ℝ) < 1 / 120000) hR_pos
      linarith only [h, show (R : ℝ) ^ ((1 : ℝ) / 120000) / ((1 : ℝ) / 120000) = 120000 * (R : ℝ) ^ ((1 : ℝ) / 120000) by ring]
    have hsmooth_side : ∀ z : ℕ, 2 ≤ z → z ∣ a * b * c →
        (∏ q ∈ z.primeFactors.erase (largestPrimeFactor z), q) ≤ M →
        (∑ q ∈ z.primeFactors.erase (largestPrimeFactor z), (z.factorization q : ℝ) * Real.log (q : ℝ)) ≤
          K_s * (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) := fun z hz hzdvd hMz => by
      have hsub : z.primeFactors.erase (largestPrimeFactor z) ⊆
          (a * b * c).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 4)) := fun q hq => by
        have hqz : q ∈ z.primeFactors := Finset.mem_of_mem_erase hq
        have hq_le_M : q ≤ M := le_trans (Nat.le_of_dvd (Finset.prod_pos fun r hr =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).pos) (Finset.dvd_prod_of_mem id hq)) hMz
        exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hzdvd (by positivity) hqz, le_trans (by exact_mod_cast hq_le_M) hM_lt_R14.le⟩
      have hsum1 : (∑ q ∈ z.primeFactors.erase (largestPrimeFactor z), (z.factorization q : ℝ) * Real.log (q : ℝ)) ≤
          ∑ q ∈ (a * b * c).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 4)),
            ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) := by
        calc _ ≤ ∑ q ∈ z.primeFactors.erase (largestPrimeFactor z), ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hle : z.factorization q ≤ (a * b * c).factorization q :=
                (Nat.factorization_le_iff_dvd (by omega : z ≠ 0) (by positivity)).mpr hzdvd q
              have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).one_lt.le
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Real.log_nonneg hq1)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => by
              have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt.le
              exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hq1)
      have hks := hKs a b c ((R : ℝ) ^ ((1 : ℝ) / 4)) ha hb hcop habc (by positivity)
      have hadd : (R : ℝ) ^ ((1 : ℝ) / 120000) * (R : ℝ) ^ ((1 : ℝ) / 4) ≤ (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) := by
        rw [← Real.rpow_add hR_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by norm_num)
      calc _ ≤ K_s * (R : ℝ) ^ ((1 : ℝ) / 120000) * (R : ℝ) ^ ((1 : ℝ) / 4) := le_trans hsum1 hks
        _ = K_s * ((R : ℝ) ^ ((1 : ℝ) / 120000) * (R : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ ≤ K_s * (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) := mul_le_mul_of_nonneg_left hadd (by positivity)
    have hfinish : ∀ z : ℕ, 2 ≤ z → Real.log (c : ℝ) ≤ 2 * Real.log (z : ℝ) →
        Pmin = largestPrimeFactor z →
        (∑ q ∈ z.primeFactors.erase (largestPrimeFactor z), (z.factorization q : ℝ) * Real.log (q : ℝ)) ≤
          K_s * (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) →
        (z.factorization (largestPrimeFactor z) : ℝ) * Real.log (largestPrimeFactor z : ℝ) ≤
          C_p * ((max 2 M : ℕ) : ℝ) ^ ((1 : ℝ) / 6) * (largestPrimeFactor z : ℝ) * Real.log (R : ℝ) →
        Real.log (c : ℝ) ≤ C_tot * (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) := fun z hz hcz hPz hsm hp_bd => by
      have hlogz : Real.log (z : ℝ) =
          (z.factorization (largestPrimeFactor z) : ℝ) * Real.log (largestPrimeFactor z : ℝ) +
          (∑ q ∈ z.primeFactors.erase (largestPrimeFactor z), (z.factorization q : ℝ) * Real.log (q : ℝ)) := by
        rw [log_eq_sum_factorization_mul_log (by omega)]
        exact (Finset.add_sum_erase _ _ (largestPrimeFactor_mem_primeFactors hz)).symm
      have hp_bd2 : (z.factorization (largestPrimeFactor z) : ℝ) * Real.log (largestPrimeFactor z : ℝ) ≤
          (240000 * C_p) * (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) := by
        rw [← hPz] at hp_bd ⊢
        have hadd : (R : ℝ) ^ ((1 : ℝ) / 3 - 2 / 120000) * (R : ℝ) ^ ((1 : ℝ) / 120000) =
            (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) := by
          rw [← Real.rpow_add hR_pos]; congr 1; norm_num
        calc _ ≤ C_p * (((max 2 M : ℕ) : ℝ) ^ ((1 : ℝ) / 6) * (Pmin : ℝ)) * Real.log (R : ℝ) := by linarith only [hp_bd]
          _ ≤ C_p * (2 * (R : ℝ) ^ ((1 : ℝ) / 3 - 2 / 120000)) * (120000 * (R : ℝ) ^ ((1 : ℝ) / 120000)) := by gcongr
          _ = (240000 * C_p) * ((R : ℝ) ^ ((1 : ℝ) / 3 - 2 / 120000) * (R : ℝ) ^ ((1 : ℝ) / 120000)) := by ring
          _ = (240000 * C_p) * (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) := by rw [hadd]
      have hC : 2 * K_s + 480000 * C_p ≤ C_tot :=
        le_trans (by linarith only [hKs1, hCp1]) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hcomb : Real.log (c : ℝ) ≤ (2 * K_s + 480000 * C_p) * (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) := by
        linarith only [hcz, hlogz, hp_bd2, hsm]
      exact le_trans hcomb (mul_le_mul_of_nonneg_right hC (by positivity))
    rcases hPmin_cases with hPa | hPb | hPc
    · refine hfinish a ha2 hlogc_2a hPa
        (hsmooth_side a ha2 ⟨b * c, by ring⟩ (by dsimp only [M]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hMb_pos hMc_pos) |>.trans (by rw [mul_assoc])))
        (hCp b c a R M hb2 hc2 ha2 hR_ge2 hM_pos hcop_bc hcop.symm hcop_ac.symm hrad_bc hrad_a
          (by rw [hprod_pair b c hb2 hc2 hcop_bc]; dsimp only [M, Mb, Mc]; exact Nat.le_mul_of_pos_left _ hMa_pos |>.trans (by rw [mul_assoc]))
          (fun w hw => hw.elim (fun h => h ▸ hlogb_le_R) (fun h => h ▸ hlogc_le_R))
          hlogPa_ge (Or.inr (Or.inr (by omega))))
    · refine hfinish b hb2 hlogc_2b hPb
        (hsmooth_side b hb2 ⟨a * c, by ring⟩ (by dsimp only [M]; exact (Nat.le_mul_of_pos_left _ hMa_pos).trans (Nat.le_mul_of_pos_right _ hMc_pos)))
        (hCp a c b R M ha2 hc2 hb2 hR_ge2 hM_pos hcop_ac hcop hcop_bc.symm hrad_ac hrad_b
          (by rw [hprod_pair a c ha2 hc2 hcop_ac]; dsimp only [M, Ma, Mc]
              have : Ma * Mc * Mb = Ma * Mb * Mc := by ring
              rw [← this]; exact Nat.le_mul_of_pos_right _ hMb_pos)
          (fun w hw => hw.elim (fun h => h ▸ hloga_le_R) (fun h => h ▸ hlogc_le_R))
          hlogPb_ge (Or.inr (Or.inr (by omega))))
    · refine hfinish c hc2 (by linarith only [Real.log_nonneg (by exact_mod_cast hc1 : (1 : ℝ) ≤ (c : ℝ))]) hPc
        (hsmooth_side c hc2 ⟨a * b, by ring⟩ (by dsimp only [M]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hMa_pos hMb_pos)))
        (hCp a b c R M ha2 hb2 hc2 hR_ge2 hM_pos hcop hcop_ac hcop_bc hrad_ab hrad_c
          (by rw [hprod_pair a b ha2 hb2 hcop]; dsimp only [M, Ma, Mb]; exact Nat.le_mul_of_pos_right _ hMc_pos)
          (fun w hw => hw.elim (fun h => h ▸ hloga_le_R) (fun h => h ▸ hlogb_le_R))
          hlogPc_ge (Or.inl (by omega)))
  -- Bound `(max 2 M)^(1/6) ≤ 2 * M^(1/6)`!
  have hmax2M_16 : ((max 2 M : ℕ) : ℝ) ^ ((1 : ℝ) / 6) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 6) := by
    have hmax2 : ((max 2 M : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (max_le (by omega) (by omega) : max 2 M ≤ 2 * M)
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hmax2 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg M)] at h1
    have h216 : (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ 2 :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (le_of_eq (Real.rpow_one 2))
    exact le_trans h1 (mul_le_mul_of_nonneg_right h216 (by positivity))
  -- Case 4a: `M ≥ R^(12/120000)`!
  by_cases hM_big : (R : ℝ) ^ ((12 : ℝ) / 120000) ≤ (M : ℝ)
  · apply hkill_stewart_yu
    have hM_m16 : (M : ℝ) ^ ((1 : ℝ) / 6) / (M : ℝ) ^ ((1 : ℝ) / 3) ≤ (R : ℝ) ^ (-(2 : ℝ) / 120000) := by
      have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have hdiv_eq : (M : ℝ) ^ ((1 : ℝ) / 6) / (M : ℝ) ^ ((1 : ℝ) / 3) = ((M : ℝ) ^ ((1 : ℝ) / 6))⁻¹ := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hM_rpos.le, ← Real.rpow_add hM_rpos,
            show (1 : ℝ) / 6 + -(1 / 3) = -(1 / 6) by norm_num, Real.rpow_neg hM_rpos.le]
      rw [hdiv_eq, show -(2 : ℝ) / 120000 = -((2 : ℝ) / 120000) by ring, Real.rpow_neg hR_pos.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hR_pos _) ?_
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hR_pos.le _) hM_big (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_mul hR_pos.le] at h1
      simpa only [show ((12 : ℝ) / 120000) * ((1 : ℝ) / 6) = 2 / 120000 by norm_num] using h1
    have hadd : (R : ℝ) ^ ((1 : ℝ) / 3) * (R : ℝ) ^ (-(2 : ℝ) / 120000) = (R : ℝ) ^ ((1 : ℝ) / 3 - 2 / 120000) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    calc ((max 2 M : ℕ) : ℝ) ^ ((1 : ℝ) / 6) * (Pmin : ℝ)
        ≤ (2 * (M : ℝ) ^ ((1 : ℝ) / 6)) * ((R : ℝ) ^ ((1 : ℝ) / 3) / (M : ℝ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul hmax2M_16 hPmin_le (Nat.cast_nonneg Pmin) (by positivity)
      _ = 2 * (R : ℝ) ^ ((1 : ℝ) / 3) * ((M : ℝ) ^ ((1 : ℝ) / 6) / (M : ℝ) ^ ((1 : ℝ) / 3)) := by ring
      _ ≤ 2 * (R : ℝ) ^ ((1 : ℝ) / 3) * (R : ℝ) ^ (-(2 : ℝ) / 120000) :=
          mul_le_mul_of_nonneg_left hM_m16 (by positivity)
      _ = 2 * (R : ℝ) ^ ((1 : ℝ) / 3 - 2 / 120000) := by rw [mul_assoc, hadd]
  push Not at hM_big
  -- Case 4b: `M < R^(12/120000)` AND `Pmin ≤ R^(1/3 - 4/120000)`!
  by_cases hPmin_le_cut : (Pmin : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 3 - 4 / 120000)
  · apply hkill_stewart_yu
    have hM16_le : (M : ℝ) ^ ((1 : ℝ) / 6) ≤ (R : ℝ) ^ ((2 : ℝ) / 120000) := by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg M) hM_big.le (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_mul hR_pos.le] at h1
      simpa only [show ((12 : ℝ) / 120000) * ((1 : ℝ) / 6) = 2 / 120000 by norm_num] using h1
    have hadd : (R : ℝ) ^ ((2 : ℝ) / 120000) * (R : ℝ) ^ ((1 : ℝ) / 3 - 4 / 120000) =
        (R : ℝ) ^ ((1 : ℝ) / 3 - 2 / 120000) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    calc ((max 2 M : ℕ) : ℝ) ^ ((1 : ℝ) / 6) * (Pmin : ℝ)
        ≤ (2 * (M : ℝ) ^ ((1 : ℝ) / 6)) * (R : ℝ) ^ ((1 : ℝ) / 3 - 4 / 120000) :=
          mul_le_mul hmax2M_16 hPmin_le_cut (Nat.cast_nonneg Pmin) (by positivity)
      _ ≤ (2 * (R : ℝ) ^ ((2 : ℝ) / 120000)) * (R : ℝ) ^ ((1 : ℝ) / 3 - 4 / 120000) := by gcongr
      _ = 2 * ((R : ℝ) ^ ((2 : ℝ) / 120000) * (R : ℝ) ^ ((1 : ℝ) / 3 - 4 / 120000)) := by ring
      _ = 2 * (R : ℝ) ^ ((1 : ℝ) / 3 - 2 / 120000) := by rw [hadd]
  push Not at hPmin_le_cut
  -- Case 5 (FINAL CASE): `M < R^(12/120000)` AND `Pmin > R^(1/3 - 4/120000)`!
  -- Suppose for contradiction that `log c > C_tot * R^(1/3 - 1/120000)` (hence `> R^(1/3 - 1/120000)`)!
  by_contra hnot
  push Not at hnot
  have hH_gt : (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) < Real.log (c : ℝ) :=
    lt_of_le_of_lt (by
      have h1 := mul_le_mul_of_nonneg_right hC_ge1 (Real.rpow_nonneg hR_pos.le ((1 : ℝ) / 3 - 1 / 120000))
      linarith only [h1]) hnot
  -- Bound the combined smooth parts of `a, b, c` by `K_s * R^(13/120000)`!
  have hsmooth_all :
      (∑ q ∈ a.primeFactors.erase (largestPrimeFactor a), (a.factorization q : ℝ) * Real.log (q : ℝ)) +
      (∑ q ∈ b.primeFactors.erase (largestPrimeFactor b), (b.factorization q : ℝ) * Real.log (q : ℝ)) +
      (∑ q ∈ c.primeFactors.erase (largestPrimeFactor c), (c.factorization q : ℝ) * Real.log (q : ℝ)) ≤
      K_s * (R : ℝ) ^ ((13 : ℝ) / 120000) := by
    set S_abc := (a * b * c).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ ((12 : ℝ) / 120000))
    have hdisj_ab : Disjoint a.primeFactors b.primeFactors := by
      rw [Finset.disjoint_left]; intro q hqa hqb
      exact (Nat.prime_of_mem_primeFactors hqa).not_dvd_one (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqa) (Nat.dvd_of_mem_primeFactors hqb))
    have hdisj_ac : Disjoint a.primeFactors c.primeFactors := by
      rw [Finset.disjoint_left]; intro q hqa hqc
      exact (Nat.prime_of_mem_primeFactors hqa).not_dvd_one (hcop_ac ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqa) (Nat.dvd_of_mem_primeFactors hqc))
    have hdisj_bc : Disjoint b.primeFactors c.primeFactors := by
      rw [Finset.disjoint_left]; intro q hqb hqc
      exact (Nat.prime_of_mem_primeFactors hqb).not_dvd_one (hcop_bc ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqb) (Nat.dvd_of_mem_primeFactors hqc))
    have hsub_side : ∀ z : ℕ, 2 ≤ z → z ∣ a * b * c →
        (∏ q ∈ z.primeFactors.erase (largestPrimeFactor z), q) ≤ M →
        z.primeFactors.erase (largestPrimeFactor z) ⊆ S_abc := fun z _ hzdvd hMz q hq => by
      have hqz : q ∈ z.primeFactors := Finset.mem_of_mem_erase hq
      have hq_le_M : q ≤ M := le_trans (Nat.le_of_dvd (Finset.prod_pos fun r hr =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).pos) (Finset.dvd_prod_of_mem id hq)) hMz
      exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hzdvd (by positivity) hqz, le_trans (by exact_mod_cast hq_le_M) hM_big.le⟩
    have hsub_a := hsub_side a ha2 ⟨b * c, by ring⟩ (by dsimp only [M]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hMb_pos hMc_pos) |>.trans (by rw [mul_assoc]))
    have hsub_b := hsub_side b hb2 ⟨a * c, by ring⟩ (by dsimp only [M]; exact (Nat.le_mul_of_pos_left _ hMa_pos).trans (Nat.le_mul_of_pos_right _ hMc_pos))
    have hsub_c := hsub_side c hc2 ⟨a * b, by ring⟩ (by dsimp only [M]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hMa_pos hMb_pos))
    let Ea := a.primeFactors.erase (largestPrimeFactor a)
    let Eb := b.primeFactors.erase (largestPrimeFactor b)
    let Ec := c.primeFactors.erase (largestPrimeFactor c)
    have hdisj1 : Disjoint Ea Eb := hdisj_ab.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    have hdisj2 : Disjoint (Ea ∪ Eb) Ec := Finset.disjoint_union_left.mpr
      ⟨hdisj_ac.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _),
       hdisj_bc.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)⟩
    have hsum_le : (∑ q ∈ Ea, (a.factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ Eb, (b.factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ Ec, (c.factorization q : ℝ) * Real.log (q : ℝ)) ≤
        ∑ q ∈ S_abc, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) := by
      have h1 : (∑ q ∈ Ea, (a.factorization q : ℝ) * Real.log (q : ℝ)) ≤
          ∑ q ∈ Ea, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) := Finset.sum_le_sum fun q hq => by
        have hle : a.factorization q ≤ (a * b * c).factorization q :=
          (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr ⟨b * c, by ring⟩ q
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).one_lt.le))
      have h2 : (∑ q ∈ Eb, (b.factorization q : ℝ) * Real.log (q : ℝ)) ≤
          ∑ q ∈ Eb, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) := Finset.sum_le_sum fun q hq => by
        have hle : b.factorization q ≤ (a * b * c).factorization q :=
          (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr ⟨a * c, by ring⟩ q
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).one_lt.le))
      have h3 : (∑ q ∈ Ec, (c.factorization q : ℝ) * Real.log (q : ℝ)) ≤
          ∑ q ∈ Ec, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) := Finset.sum_le_sum fun q hq => by
        have hle : c.factorization q ≤ (a * b * c).factorization q :=
          (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr ⟨a * b, by ring⟩ q
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).one_lt.le))
      calc _ ≤ (∑ q ∈ Ea, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ)) +
            (∑ q ∈ Eb, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ)) +
            (∑ q ∈ Ec, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ)) := by linarith only [h1, h2, h3]
        _ = ∑ q ∈ (Ea ∪ Eb) ∪ Ec, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) := by
            rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
        _ ≤ ∑ q ∈ S_abc, ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset (Finset.union_subset hsub_a hsub_b) hsub_c)
              fun q hq _ => mul_nonneg (Nat.cast_nonneg _)
                (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt.le))
    have hks := hKs a b c ((R : ℝ) ^ ((12 : ℝ) / 120000)) ha hb hcop habc (by positivity)
    have hadd : (R : ℝ) ^ ((1 : ℝ) / 120000) * (R : ℝ) ^ ((12 : ℝ) / 120000) = (R : ℝ) ^ ((13 : ℝ) / 120000) := by
      rw [← Real.rpow_add hR_pos]; congr 1; norm_num
    calc _ ≤ K_s * (R : ℝ) ^ ((1 : ℝ) / 120000) * (R : ℝ) ^ ((12 : ℝ) / 120000) := le_trans hsum_le hks
      _ = K_s * ((R : ℝ) ^ ((1 : ℝ) / 120000) * (R : ℝ) ^ ((12 : ℝ) / 120000)) := by ring
      _ = K_s * (R : ℝ) ^ ((13 : ℝ) / 120000) := by rw [hadd]
  have hloga_le : Real.log (a : ℝ) ≤ Real.log (c : ℝ) := Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (by omega : a ≤ c))
  have hlogb_le : Real.log (b : ℝ) ≤ Real.log (c : ℝ) := Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c))
  have hgap_c : Real.log (c : ℝ) - Real.log (c : ℝ) ≤ K_hb * (R : ℝ) ^ ((1 : ℝ) / 120000) := by rw [sub_self]; positivity
  have hgap_a' : Real.log (c : ℝ) - Real.log (a : ℝ) ≤ K_hb * (R : ℝ) ^ ((1 : ℝ) / 120000) := by
    simpa only [show ((4 : ℝ) / 120000) / 4 = 1 / 120000 by norm_num] using hgap_a
  have hgap_b' : Real.log (c : ℝ) - Real.log (b : ℝ) ≤ K_hb * (R : ℝ) ^ ((1 : ℝ) / 120000) := by
    simpa only [show ((4 : ℝ) / 120000) / 4 = 1 / 120000 by norm_num] using hgap_b
  -- Dispatch to `beat_one_third_from_triple_order` for whichever side realizes `Pmin`!
  rcases hPmin_cases with hPa | hPb | hPc
  · -- `z = a`, `x = c`, `y = b` (`c - b = a`)!
    exact beat_one_third_from_triple_order hc2 hb2 ha2 hM_pos hcop_bc.symm hcop_ac.symm hcop.symm
      (Or.inr (by omega))
      (by rw [← hR_factor]; ring)
      (by rw [← hPa]; exact le_trans (min_le_right _ _) (min_le_right _ _))
      (by rw [← hPa]; exact le_trans (min_le_right _ _) (min_le_left _ _))
      hKhb1 hKs1 hR_exp hR_thresh1 hR_thresh2 (hPa ▸ hPmin_le_cut) hH_gt
      (le_refl _) hlogb_le hloga_le hgap_c hgap_b' hgap_a' (by linarith only [hsmooth_all])
  · -- `z = b`, `x = c`, `y = a` (`c - a = b`)!
    exact beat_one_third_from_triple_order hc2 ha2 hb2 hM_pos hcop_ac.symm hcop_bc.symm hcop
      (Or.inr (by omega))
      (by rw [← hR_factor]; ring)
      (by rw [← hPb]; exact le_trans (min_le_right _ _) (min_le_right _ _))
      (by rw [← hPb]; exact min_le_left _ _)
      hKhb1 hKs1 hR_exp hR_thresh1 hR_thresh2 (hPb ▸ hPmin_le_cut) hH_gt
      (le_refl _) hloga_le hlogb_le hgap_c hgap_a' hgap_b' (by linarith only [hsmooth_all])
  · -- `z = c`, `x = a`, `y = b` (`a + b = c`)!
    exact beat_one_third_from_triple_order ha2 hb2 hc2 hM_pos hcop hcop_ac hcop_bc
      (Or.inl (by omega))
      hR_factor
      (by rw [← hPc]; exact min_le_left _ _)
      (by rw [← hPc]; exact le_trans (min_le_right _ _) (min_le_left _ _))
      hKhb1 hKs1 hR_exp hR_thresh1 hR_thresh2 (hPc ▸ hPmin_le_cut) hH_gt
      hloga_le hlogb_le (le_refl _) hgap_a' hgap_b' hgap_c hsmooth_all

/-- **주 정리 54.2 (`unconditional_global_frey_szpiro_beat_one_third` — Frey–Szpiro `1/3` 지수 장벽 전역 격파!!)**:
절대 상수 $C > 0$이 존재하여, 모든 서로소 $a + b = c$의 Frey–Hellegouarch 타원곡선 $E_{a,b}$에 대해:
$$\log \max\!\bigl(|\Delta(E_{a,b})|,\, |c_4(E_{a,b})|^3\bigr)
  \le C \cdot \operatorname{rad}\bigl(\Delta(E_{a,b})\bigr)^{\frac{1}{3} - \frac{1}{120000}}.$$ -/
theorem unconditional_global_frey_szpiro_beat_one_third :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) ≤
          C * ((rad (freyCurve a b).Δ.natAbs : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000)) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := unconditional_global_abc_beat_one_third
  refine ⟨6 * C0 + 14, by positivity, ?_⟩
  intro a b c ha hb hcop habc
  have hmain := hC0 a b c ha hb hcop habc
  rw [freyCurve_rad_Δ_eq ha hb hcop habc]
  set R : ℕ := rad (a * b * c)
  have hc2 : 2 ≤ c := by omega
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
    have hc1 : 1 ≤ c := by omega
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
  have hR1 : (1 : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 3 - 1 / 120000) :=
    Real.one_le_rpow (by linarith only [hR_r]) (by norm_num)
  dsimp only [R] at hR1
  linarith only [hlog_max, hlog110k, hmain, hR1]

end BeatOneThird

end AbcResearch
