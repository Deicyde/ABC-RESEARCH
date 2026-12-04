import AbcResearch.Core.CarryLattice

/-!
# 모듈 1: abc 추측의 정성적 유한성 환원 (`Reductions.lean`)

Teamwork(LEMMA) 검증에서 확립된 4단계 환원을 `AbcResearch` 프로젝트에 통합한다.
임의의 실수 지수 `ε > 0`, 상수 `K > 0`, 대칭성 `(a, b) ↔ (b, a)`, 저비율 영역 `c ≤ (m+1) * rad(abc)`을
모두 무조건적으로 제거하고, `abc` 추측 전체를 단 하나의 정성적 유한성 명제 `HighRatioExceptions m`의
유한성(`Set.Finite`)으로 완전히 환원한다.

주요 정리 (모두 `sorry` 없이 증명):
1. `abc_linear_radical_discharge` : `(m + 1) ^ (m + 1) < c ≤ (m + 1) * rad(abc)` ⇒ `c < rad(abc)^(1 + 1/m)`
2. `abc_rational_exponent_threshold_lift` : `1 / m ≤ ε`이고 `c ≤ C₀ ∨ c < rad^(1 + 1/m)` ⇒ `c < (C₀ + 1) * rad^(1 + ε)`
3. `abc_finite_set_c_bound` : 유한 집합 `S ⊆ ℕ × ℕ × ℕ`에 대해 세 번째 좌표 `c`의 균일 상계 `C₁` 존재
4. `abc_conjecture_of_finite_exceptions` : `(∀ m > 0, (HighRatioExceptions m).Finite) → AbcConjecture`
-/

open Nat Finset

namespace AbcResearch

/-- Oesterlé–Masser abc 추측의 공식 진술. -/
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → a + b = c →
      (c : ℝ) < K * ((rad (a * b * c) : ℝ) ^ (1 + ε))

/-- 고비율 예외 집합 `E_m`:
`0 < a < b`, 서로소, `a + b = c`, `(m + 1) * rad(abc) < c`, `rad(abc)^(1 + 1/m) ≤ c`. -/
def HighRatioExceptions (m : ℕ) : Set (ℕ × ℕ × ℕ) :=
  { t | 0 < t.1 ∧ t.1 < t.2.1 ∧ t.1.Coprime t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧
        (m + 1) * rad (t.1 * t.2.1 * t.2.2) < t.2.2 ∧
        (rad (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + (1 : ℝ) / m) ≤ (t.2.2 : ℝ) }

/-- **정리 1.1 (저비율 영역 소거)**:
`(m + 1) ^ (m + 1) < c ≤ (m + 1) * rad(abc)`이면 자동으로 `c < rad(abc) ^ (1 + 1/m)`. -/
theorem abc_linear_radical_discharge {m a b c : ℕ} (hm : 0 < m)
    (hlin : c ≤ (m + 1) * rad (a * b * c)) (hpow : (m + 1) ^ (m + 1) < c) :
    (c : ℝ) < (rad (a * b * c) : ℝ) ^ (1 + (1 : ℝ) / m) := by
  set R := rad (a * b * c)
  have hRpos_nat : 0 < R := rad_pos (a * b * c)
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hRpos_nat
  have hm1_pos : 0 < m + 1 := Nat.succ_pos m
  have hRgt_nat : (m + 1) ^ m < R := by
    have hmul : (m + 1) * (m + 1) ^ m < (m + 1) * R := by
      calc
        (m + 1) * (m + 1) ^ m = (m + 1) ^ (m + 1) := by rw [pow_succ']
        _ < c := hpow
        _ ≤ (m + 1) * R := hlin
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hRgt : ((m + 1 : ℕ) : ℝ) ^ m < (R : ℝ) := by exact_mod_cast hRgt_nat
  have hm1_lt : ((m + 1 : ℕ) : ℝ) < (R : ℝ) ^ ((1 : ℝ) / m) := by
    by_contra hle
    push_neg at hle
    have hpow_le : ((R : ℝ) ^ ((1 : ℝ) / m)) ^ m ≤ ((m + 1 : ℕ) : ℝ) ^ m :=
      pow_le_pow_left₀ (Real.rpow_nonneg hRpos.le _) hle m
    have hrpow_m : ((R : ℝ) ^ ((1 : ℝ) / m)) ^ m = (R : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      rw [one_div_mul_cancel hm_ne, Real.rpow_one]
    rw [hrpow_m] at hpow_le
    linarith
  have hlinR : (c : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (R : ℝ) := by exact_mod_cast hlin
  calc
    (c : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (R : ℝ) := hlinR
    _ < (R : ℝ) ^ ((1 : ℝ) / m) * (R : ℝ) := mul_lt_mul_of_pos_right hm1_lt hRpos
    _ = (R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / m) := mul_comm _ _
    _ = (R : ℝ) ^ (1 + (1 : ℝ) / m) := by rw [Real.rpow_add hRpos, Real.rpow_one]

/-- **정리 1.2 (유리 지수 및 임계값 끌어올리기)**:
`1 / m ≤ ε`이고 `c ≤ C₀` 또는 `c < rad(abc) ^ (1 + 1/m)`이면 `c < (C₀ + 1) * rad(abc) ^ (1 + ε)`. -/
theorem abc_rational_exponent_threshold_lift {C₀ m : ℕ} {ε : ℝ} (hm : 0 < m)
    (hε : (1 : ℝ) / m ≤ ε) (a b c : ℕ)
    (h : c ≤ C₀ ∨ (c : ℝ) < (rad (a * b * c) : ℝ) ^ (1 + (1 : ℝ) / m)) :
    (c : ℝ) < ((C₀ : ℝ) + 1) * ((rad (a * b * c) : ℝ) ^ (1 + ε)) := by
  set R := rad (a * b * c)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hRpos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le zero_lt_one hR1
  have hε_pos : (0 : ℝ) < ε := lt_of_lt_of_le (by positivity) hε
  have hpow1 : (1 : ℝ) ≤ (R : ℝ) ^ (1 + ε) := Real.one_le_rpow hR1 (by linarith)
  have hpow_mono : (R : ℝ) ^ (1 + (1 : ℝ) / m) ≤ (R : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  rcases h with hle | hlt
  · have hleR : (c : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hle
    have hltK : (c : ℝ) < (C₀ : ℝ) + 1 := by linarith
    calc
      (c : ℝ) < ((C₀ : ℝ) + 1) * 1 := by linarith
      _ ≤ ((C₀ : ℝ) + 1) * ((R : ℝ) ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_left hpow1 (by positivity)
  · have hK1 : (1 : ℝ) ≤ (C₀ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) C₀]
    calc
      (c : ℝ) < (R : ℝ) ^ (1 + (1 : ℝ) / m) := hlt
      _ ≤ (R : ℝ) ^ (1 + ε) := hpow_mono
      _ = 1 * ((R : ℝ) ^ (1 + ε)) := (one_mul _).symm
      _ ≤ ((C₀ : ℝ) + 1) * ((R : ℝ) ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_right hK1 (by positivity)

/-- **정리 1.3 (유한 예외 집합의 `c` 균일 상계)**:
유한 집합 `S ⊆ ℕ × ℕ × ℕ`에 대해 모든 `(a, b, c) ∈ S`가 `c ≤ C₁`을 만족하는 `C₁`이 존재한다. -/
theorem abc_finite_set_c_bound {S : Set (ℕ × ℕ × ℕ)} (hS : S.Finite) :
    ∃ C₁ : ℕ, ∀ a b c : ℕ, (a, b, c) ∈ S → c ≤ C₁ := by
  have himg : ((fun t : ℕ × ℕ × ℕ => t.2.2) '' S).Finite := hS.image _
  rcases himg.bddAbove with ⟨C₁, hC₁⟩
  refine ⟨C₁, fun a b c hmem => ?_⟩
  exact hC₁ ⟨(a, b, c), hmem, rfl⟩

/-- **정리 1.4 (abc 추측 ⟺ 고비율 예외 집합 `E_m`의 유한성)**:
모든 `m > 0`에 대해 `HighRatioExceptions m`이 유한하면 `AbcConjecture`가 성립하고, 역도 성립한다. -/
theorem abc_conjecture_iff_finite_exceptions :
    AbcConjecture ↔ ∀ m : ℕ, 0 < m → (HighRatioExceptions m).Finite := by
  constructor
  · intro habc m hm
    have hε : (0 : ℝ) < (1 : ℝ) / (2 * (m : ℝ)) := by positivity
    rcases habc _ hε with ⟨K, hKpos, hK⟩
    -- (a, b, c) ∈ E_m ⇒ R^(1 + 1/m) ≤ c < K * R^(1 + 1/(2m)) ⇒ R^(1/(2m)) < K
    -- ⇒ R < K^(2m) ⇒ c < K^(2m+2)
    have hbound : ∃ B : ℕ, ∀ t ∈ HighRatioExceptions m, t.1 ≤ B ∧ t.2.1 ≤ B ∧ t.2.2 ≤ B := by
      rcases exists_nat_gt (K ^ (2 * m + 2)) with ⟨B, hB⟩
      refine ⟨B, fun ⟨a, b, c⟩ ht => ?_⟩
      rcases ht with ⟨ha, hab_lt, hcop, habc_eq, _, hrad_le⟩
      dsimp only at ha hab_lt hcop habc_eq hrad_le
      have hb : 0 < b := lt_trans ha hab_lt
      have hc : 0 < c := by omega
      have hlt := hK a b c ha hb hc hcop habc_eq
      set R := rad (a * b * c)
      have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast rad_pos (a * b * c)
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast rad_pos (a * b * c)
      have hK_gt1 : (1 : ℝ) < K := by
        have h1 : (R : ℝ) ^ (1 + (1 : ℝ) / (2 * (m : ℝ))) ≤ (R : ℝ) ^ (1 + (1 : ℝ) / m) := by
          apply Real.rpow_le_rpow_of_exponent_le hR1
          have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have : (1 : ℝ) / (2 * (m : ℝ)) ≤ (1 : ℝ) / (m : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hmR]
            linarith
          linarith
        have h2 : (R : ℝ) ^ (1 + (1 : ℝ) / (2 * (m : ℝ))) <
            K * (R : ℝ) ^ (1 + (1 : ℝ) / (2 * (m : ℝ))) :=
          lt_of_le_of_lt (le_trans h1 hrad_le) hlt
        have hrpos : (0 : ℝ) < (R : ℝ) ^ (1 + (1 : ℝ) / (2 * (m : ℝ))) :=
          Real.rpow_pos_of_pos hRpos _
        nlinarith
      have hRpow_lt : (R : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ))) < K := by
        have hcomb : (R : ℝ) ^ (1 + (1 : ℝ) / m) < K * (R : ℝ) ^ (1 + (1 : ℝ) / (2 * (m : ℝ))) :=
          lt_of_le_of_lt hrad_le hlt
        have hexp : (1 : ℝ) + (1 : ℝ) / m =
            (1 + (1 : ℝ) / (2 * (m : ℝ))) + (1 : ℝ) / (2 * (m : ℝ)) := by
          have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
          field_simp
          ring
        rw [hexp, Real.rpow_add hRpos] at hcomb
        have hrpos : (0 : ℝ) < (R : ℝ) ^ (1 + (1 : ℝ) / (2 * (m : ℝ))) :=
          Real.rpow_pos_of_pos hRpos _
        nlinarith
      have hR_lt : (R : ℝ) < K ^ (2 * m) := by
        have h1 : ((R : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ)))) ^ (2 * m) < K ^ (2 * m) :=
          pow_lt_pow_left₀ hRpow_lt (Real.rpow_nonneg hRpos.le _) (by omega)
        have h2 : ((R : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ)))) ^ (2 * m) = (R : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]
          have hm_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
          have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
          rw [hcast, one_div_mul_cancel hm_ne, Real.rpow_one]
        rwa [h2] at h1
      have hc_lt_R : (c : ℝ) < K ^ (2 * m + 2) := by
        have hR_le_K2m : (R : ℝ) ^ (1 + (1 : ℝ) / (2 * (m : ℝ))) ≤ K ^ (2 * m + 1) := by
          have h1 : (R : ℝ) ^ (1 + (1 : ℝ) / (2 * (m : ℝ))) =
              (R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ))) := by
            rw [Real.rpow_add hRpos, Real.rpow_one]
          rw [h1, _root_.pow_succ]
          exact mul_le_mul hR_lt.le hRpow_lt.le (Real.rpow_nonneg hRpos.le _) (by positivity)
        calc
          (c : ℝ) < K * (R : ℝ) ^ (1 + (1 : ℝ) / (2 * (m : ℝ))) := hlt
          _ ≤ K * K ^ (2 * m + 1) := mul_le_mul_of_nonneg_left hR_le_K2m hKpos.le
          _ = K ^ (2 * m + 2) := (_root_.pow_succ' K (2 * m + 1)).symm
      have hc_lt_B : c < B := by exact_mod_cast lt_trans hc_lt_R hB
      exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    rcases hbound with ⟨B, hB⟩
    have hsub : HighRatioExceptions m ⊆
        (Set.Iic B) ×ˢ ((Set.Iic B) ×ˢ (Set.Iic B)) := by
      intro t ht
      rcases hB t ht with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3⟩
    exact ((Set.finite_Iic B).prod ((Set.finite_Iic B).prod (Set.finite_Iic B))).subset hsub
  · intro hfin ε hε
    rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
    set m := n + 1
    have hm : 0 < m := Nat.succ_pos n
    have hε_le : (1 : ℝ) / m ≤ ε := by
      have : (1 : ℝ) / (n + 1 : ℕ) < ε := by simpa [Nat.cast_add, Nat.cast_one] using hn
      exact this.le
    rcases abc_finite_set_c_bound (hfin m hm) with ⟨C₁, hC₁⟩
    set C₀ := max ((m + 1) ^ (m + 1)) C₁
    refine ⟨(C₀ : ℝ) + 1, by positivity, fun a b c ha hb hc hcop habc => ?_⟩
    apply abc_rational_exponent_threshold_lift hm hε_le
    by_cases hsmall : c ≤ C₀
    · exact Or.inl hsmall
    · right
      push_neg at hsmall
      have hpow : (m + 1) ^ (m + 1) < c := lt_of_le_of_lt (le_max_left _ _) hsmall
      have hC₁_lt : C₁ < c := lt_of_le_of_lt (le_max_right _ _) hsmall
      by_cases hlin : c ≤ (m + 1) * rad (a * b * c)
      · exact abc_linear_radical_discharge hm hlin hpow
      · push_neg at hlin
        have hne : a ≠ b := by
          intro heq
          subst heq
          have ha1 : a = 1 := by simpa using hcop
          have hc2 : c = 2 := by omega
          have h4 : 4 ≤ (m + 1) ^ (m + 1) := by
            have hm2 : 2 ≤ m + 1 := by omega
            calc
              4 = 2 ^ 2 := by norm_num
              _ ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left hm2 2
              _ ≤ (m + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) hm2
          omega
        by_contra hge
        push_neg at hge
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmem : (a, b, c) ∈ HighRatioExceptions m :=
            ⟨ha, hlt, hcop, habc, hlin, hge⟩
          exact absurd (hC₁ a b c hmem) (not_le.mpr hC₁_lt)
        · have hcomm : b * a * c = a * b * c := by ring
          have hmem : (b, a, c) ∈ HighRatioExceptions m :=
            ⟨hb, hgt, hcop.symm, add_comm a b ▸ habc, by rwa [hcomm], by rwa [hcomm]⟩
          exact absurd (hC₁ b a c hmem) (not_le.mpr hC₁_lt)

end AbcResearch
