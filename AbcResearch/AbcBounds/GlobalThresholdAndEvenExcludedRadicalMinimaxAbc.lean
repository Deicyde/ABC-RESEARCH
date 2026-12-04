import AbcResearch.AbcBounds.GlobalSquarefullRadicalSharpSubpolynomialAbc
import AbcResearch.AbcBounds.SquarefreeBaseFermatCatalanAndSpectrumAbc

/-!
# 모듈 118: 전역 임계지수·짝수준위 제외 근기($R_{>T, \ne e_2}$) 미니맥스 `abc` 및 범용 부분집합 전단 엔진

모듈 116(`GlobalSquarefullRadicalSharpSubpolynomialAbc`)의 다중 스케일 루카스 전단 엔진을
임의의 소인수 부분집합 $P_{\mathrm{hi}} \subseteq \mathrm{primeFactors}(abc)$으로 **범용화**하고
(`kill_at_weighted_prime_subset`, `subset_sheared_abc_contradiction`),
모듈 117(`SquarefreeBaseFermatCatalanAndSpectrumAbc`)의 **지수 스펙트럼 묶기(Valuation-Spectrum Bundling)** 및
**2-진 무제곱 기저 Matveev 상계**와 융합하여 다음을 무조건 증명한다:

임의의 서로소 $a + b = c$ ($a, b \ge 1$)에서는 항상 $2 \mid abc$이므로 $e_2 := v_2(abc) \ge 1$이다.
임의의 임계치 $T \ge 1$에 대해 **임계지수·짝수준위 제외 근기**
$$R_{>T, \ne e_2}(abc) := \prod_{\substack{p \mid abc \\ v_p(abc) > T \,\wedge\, v_p(abc) \ne e_2}} p,
  \qquad R_{>T}(abc) := \prod_{\substack{p \mid abc \\ v_p(abc) > T}} p$$
을 정의한다.

## 핵심 주정리
1. **`unconditional_polylog_abc_of_bounded_threshold_evenExcluded_radical`**:
   임의의 $R_0 \ge 1$에 대해 $K(R_0) > 0$이 존재하여, **모든** $T \ge 1$과 $R_{>T, \ne e_2}(abc) \le R_0$인
   모든 서로소 $a + b = c$에서:
   $$\log c \le K(R_0) \cdot \exp(4200 \cdot T \log(T + 2)) \cdot (\log(R + 2))^{2 T + 5}.$$
2. **`kill_at_weighted_prime_subset` & `subset_sheared_abc_contradiction`**:
   임의의 소인수 부분집합 $P_{\mathrm{hi}} \subseteq (abc).\mathrm{primeFactors}$ ($R_{\mathrm{hi}} = \prod_{q \in P_{\mathrm{hi}}} q$)에
   적용되는 공개 범용 전단 모순 엔진!
3. **`unconditional_global_threshold_evenExcluded_sharp_subpoly_abc`**:
   절대 상수 $C > 0$가 존재하여, **모든** $T \ge 1$과 **모든** 서로소 $a + b = c$에서:
   $$\log c \le \exp\!\left(C \cdot \log(R_{>T, \ne e_2} + 2) \cdot
     \frac{(\log_3(R_{>T, \ne e_2} + 2))^3}{\log_2(R_{>T, \ne e_2} + 2)}\right) \cdot
     \exp(C \cdot T \log(T + 2)) \cdot (\log(R + 2))^{3 T + 6}.$$
4. **`unconditional_global_arbitrary_threshold_sharp_subpoly_abc`**:
   순수 임계 근기 $R_{>T}(abc)$에 대한 전역 균일 상계 (모든 $T \ge 1$에 대해 동시 성립!).
5. **`unconditional_global_polylog_abc_of_almost_bounded_valuation_and_even_level`**:
   임의의 $T \ge 1, A > 0$에 대해 $C_{T, A} > 0$이 존재하여,
   $R_{>T, \ne e_2}(abc) \le \exp\!\left(A \cdot \frac{\log_2(R + 2) \cdot \log_3(R + 2)}{(\log_4(R + 2))^3}\right)$이면
   순수 다항로그 상계 $\log c \le (\log(R + 2))^{C_{T, A}}$가 성립한다!
6. **`unconditional_global_threshold_evenExcluded_sharp_subpoly_frey_szpiro`**:
   Frey 타원곡선 $E_{a, b}$의 Szpiro 판별식/불변량 전역 상계!
-/

open scoped BigOperators

namespace AbcResearch

/-! ### 1절: 임계지수·짝수준위 제외 근기 및 스펙트럼 묶음 기저 -/

section ThresholdAndEvenBundling

/-- 임계치 `T` 초과이고 `e2`가 아닌 지수를 갖는 소인수 집합. -/
def highPrimesTE (T e2 m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => T < m.factorization p ∧ m.factorization p ≠ e2)

/-- 임계치 `T` 초과이고 `e2`가 아닌 소인수들의 곱 (`R_{>T, ≠ e2}`). -/
def highRadTE (T e2 m : ℕ) : ℕ :=
  ∏ p ∈ highPrimesTE T e2 m, p

/-- 임계치 `T` 초과 소인수 집합. -/
def highPrimesT (T m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => T < m.factorization p)

/-- 임계치 `T` 초과 소인수들의 곱 (`R_{>T}`). -/
def highRadT (T m : ℕ) : ℕ :=
  ∏ p ∈ highPrimesT T m, p

/-- 제외되는 지수 준위 집합: `{1, ..., T} ∪ {e2}` (`e2 ≥ 1`일 때). -/
def lowLevelsTE (T e2 : ℕ) : Finset ℕ :=
  (Finset.Icc 1 T) ∪ (if 1 ≤ e2 then {e2} else ∅)

/-- `m`의 저지수·짝수준위 무제곱 묶음들 `{specBundle m e | e ∈ lowLevelsTE T e2 ∩ valSpectrum m}`. -/
def lowBundlesTE (T e2 m : ℕ) : Finset ℕ :=
  ((lowLevelsTE T e2).filter (fun e => e ∈ valSpectrum m)).image (specBundle m)

/-- `x, y`에 대한 `(T, e2)`-묶음 무제곱 기저. -/
def bundledBasisTE (T e2 x y : ℕ) : Finset ℕ :=
  highPrimesTE T e2 (x * y) ∪ lowBundlesTE T e2 x ∪ lowBundlesTE T e2 y

lemma highRadTE_pos (T e2 m : ℕ) : 1 ≤ highRadTE T e2 m :=
  Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun _p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne'

lemma highRadT_pos (T m : ℕ) : 1 ≤ highRadT T m :=
  Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun _p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne'

lemma highPrimesTE_subset_highPrimesT (T e2 m : ℕ) :
    highPrimesTE T e2 m ⊆ highPrimesT T m := fun _p hp =>
  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩

lemma highPrimesT_subset_primeFactors (T m : ℕ) :
    highPrimesT T m ⊆ m.primeFactors :=
  Finset.filter_subset _ _

lemma highRadTE_dvd_highRadT (T e2 m : ℕ) : highRadTE T e2 m ∣ highRadT T m :=
  Finset.prod_dvd_prod_of_subset _ _ id (highPrimesTE_subset_highPrimesT T e2 m)

lemma highRadTE_le_highRadT (T e2 m : ℕ) : highRadTE T e2 m ≤ highRadT T m :=
  Nat.le_of_dvd (highRadT_pos T m) (highRadTE_dvd_highRadT T e2 m)

lemma highRadT_dvd_rad (T m : ℕ) : highRadT T m ∣ rad m :=
  Finset.prod_dvd_prod_of_subset _ _ id (highPrimesT_subset_primeFactors T m)

lemma highRadT_le_rad (T m : ℕ) : highRadT T m ≤ rad m :=
  Nat.le_of_dvd (rad_pos m) (highRadT_dvd_rad T m)

lemma highRadTE_dvd_rad (T e2 m : ℕ) : highRadTE T e2 m ∣ rad m :=
  dvd_trans (highRadTE_dvd_highRadT T e2 m) (highRadT_dvd_rad T m)

lemma highRadTE_le_rad (T e2 m : ℕ) : highRadTE T e2 m ≤ rad m :=
  Nat.le_of_dvd (rad_pos m) (highRadTE_dvd_rad T e2 m)

lemma highRadTE_primeFactors (T e2 m : ℕ) :
    (highRadTE T e2 m).primeFactors = highPrimesTE T e2 m :=
  primeFactors_prod_primes _ fun _p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

lemma rad_highRadTE (T e2 m : ℕ) : rad (highRadTE T e2 m) = highRadTE T e2 m := by
  dsimp only [rad]; rw [highRadTE_primeFactors]; rfl

lemma highPrimesTE_mul_of_coprime {T e2 u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hcop : u.Coprime v) :
    highPrimesTE T e2 (u * v) = highPrimesTE T e2 u ∪ highPrimesTE T e2 v := by
  ext p
  simp only [highPrimesTE, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hT, hne⟩
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ u * v := Nat.dvd_of_mem_primeFactors hp
    rcases hpr.dvd_mul.mp hdvd with hpu | hpv
    · have hnv : ¬ p ∣ v := fun h => hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd hpu h)
      have hfeq : (u * v).factorization p = u.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnv, add_zero]
      rw [hfeq] at hT hne
      exact Or.inl ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpu, by omega⟩, hT, hne⟩
    · have hnu : ¬ p ∣ u := fun h => hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd h hpv)
      have hfeq : (u * v).factorization p = v.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnu, zero_add]
      rw [hfeq] at hT hne
      exact Or.inr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpv, by omega⟩, hT, hne⟩
  · rintro (⟨hp, hT, hne⟩ | ⟨hp, hT, hne⟩)
    · have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpu : p ∣ u := Nat.dvd_of_mem_primeFactors hp
      have hnv : ¬ p ∣ v := fun h => hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd hpu h)
      have hfeq : (u * v).factorization p = u.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnv, add_zero]
      refine ⟨Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_of_dvd_left hpu v, (Nat.mul_pos hu hv).ne'⟩, ?_, ?_⟩
      · rwa [hfeq]
      · rwa [hfeq]
    · have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpv : p ∣ v := Nat.dvd_of_mem_primeFactors hp
      have hnu : ¬ p ∣ u := fun h => hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd h hpv)
      have hfeq : (u * v).factorization p = v.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnu, zero_add]
      refine ⟨Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_of_dvd_right hpv u, (Nat.mul_pos hu hv).ne'⟩, ?_, ?_⟩
      · rwa [hfeq]
      · rwa [hfeq]

lemma highRadTE_le_mul_of_coprime {T e2 u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hcop : u.Coprime v) :
    highRadTE T e2 u ≤ highRadTE T e2 (u * v) := by
  dsimp only [highRadTE]
  rw [highPrimesTE_mul_of_coprime hu hv hcop]
  exact Nat.le_of_dvd (by rw [← highPrimesTE_mul_of_coprime hu hv hcop]; exact highRadTE_pos T e2 (u * v))
    (Finset.prod_dvd_prod_of_subset _ _ id Finset.subset_union_left)

lemma lowLevelsTE_card_le (T e2 : ℕ) : (lowLevelsTE T e2).card ≤ T + 1 := by
  dsimp only [lowLevelsTE]
  have h1 : (Finset.Icc 1 T ∪ if 1 ≤ e2 then ({e2} : Finset ℕ) else ∅).card ≤
      (Finset.Icc 1 T).card + (if 1 ≤ e2 then ({e2} : Finset ℕ) else ∅).card :=
    Finset.card_union_le _ _
  have h2 : (Finset.Icc 1 T).card = T := by simp
  have h3 : (if 1 ≤ e2 then ({e2} : Finset ℕ) else ∅).card ≤ 1 := by split_ifs <;> simp
  omega

lemma lowBundlesTE_card_le (T e2 m : ℕ) : (lowBundlesTE T e2 m).card ≤ T + 1 :=
  le_trans Finset.card_image_le (le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (lowLevelsTE_card_le T e2))

lemma mem_lowLevelsTE_iff {T e2 e : ℕ} (he : 1 ≤ e) :
    e ∈ lowLevelsTE T e2 ↔ e ≤ T ∨ e = e2 := by
  dsimp only [lowLevelsTE]
  rw [Finset.mem_union, Finset.mem_Icc]
  split_ifs with h2
  · simp only [Finset.mem_singleton]; omega
  · simp only [Finset.notMem_empty, or_false]; omega

lemma lowBundlesTE_disjoint_highPrimesTE_self {T e2 m : ℕ} (hm : 1 ≤ m)
    {p q : ℕ} (hp : p ∈ highPrimesTE T e2 m) (hq : q ∈ lowBundlesTE T e2 m) :
    p.Coprime q := by
  rcases Finset.mem_image.mp hq with ⟨e, he_filt, rfl⟩
  rcases Finset.mem_filter.mp he_filt with ⟨he_low, he_spec⟩
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  rw [hpr.coprime_iff_not_dvd]
  intro hdvd
  have hp_mem : p ∈ (specBundle m e).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpr, hdvd, (by have := specBundle_ge_two he_spec; omega)⟩
  rw [specBundle_primeFactors] at hp_mem
  have hfe : m.factorization p = e := (Finset.mem_filter.mp hp_mem).2
  have hT := (Finset.mem_filter.mp hp).2.1
  have hne := (Finset.mem_filter.mp hp).2.2
  have he1 : 1 ≤ e := by
    have : 1 ≤ m.factorization p := Nat.Prime.factorization_pos_of_dvd hpr (by omega)
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    omega
  rcases (mem_lowLevelsTE_iff he1).mp he_low with hleT | rfl
  · omega
  · exact hne hfe

lemma bundledBasisTE_properties {T e2 x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    (∀ q ∈ bundledBasisTE T e2 x y, 2 ≤ q) ∧
    (∀ q ∈ bundledBasisTE T e2 x y, Squarefree q) ∧
    (∀ q ∈ bundledBasisTE T e2 x y, q ∣ x * y) ∧
    (∀ q₁ ∈ bundledBasisTE T e2 x y, ∀ q₂ ∈ bundledBasisTE T e2 x y, q₁ ≠ q₂ → q₁.Coprime q₂) ∧
    (bundledBasisTE T e2 x y).card ≤ (highPrimesTE T e2 (x * y)).card + 2 * (T + 1) := by
  have hmem_info : ∀ q ∈ bundledBasisTE T e2 x y,
      (q ∈ highPrimesTE T e2 x) ∨ (q ∈ highPrimesTE T e2 y) ∨
      (q ∈ lowBundlesTE T e2 x) ∨ (q ∈ lowBundlesTE T e2 y) := by
    intro q hq
    simp only [bundledBasisTE, Finset.mem_union] at hq
    rcases hq with (hhi | hlx) | hly
    · rw [highPrimesTE_mul_of_coprime hx hy hcop, Finset.mem_union] at hhi
      rcases hhi with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl hlx))
    · exact Or.inr (Or.inr (Or.inr hly))
  have hdvd_x_of_lx : ∀ q ∈ lowBundlesTE T e2 x, q ∣ x := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨e, _, rfl⟩
    exact specBundle_dvd_self hx
  have hdvd_y_of_ly : ∀ q ∈ lowBundlesTE T e2 y, q ∣ y := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨e, _, rfl⟩
    exact specBundle_dvd_self hy
  have hge2 : ∀ q ∈ bundledBasisTE T e2 x y, 2 ≤ q := by
    intro q hq
    rcases hmem_info q hq with h | h | h | h
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).two_le
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).two_le
    · rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩
      exact specBundle_ge_two (Finset.mem_filter.mp he).2
    · rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩
      exact specBundle_ge_two (Finset.mem_filter.mp he).2
  have hsqf : ∀ q ∈ bundledBasisTE T e2 x y, Squarefree q := by
    intro q hq
    rcases hmem_info q hq with h | h | h | h
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).squarefree
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).squarefree
    · rcases Finset.mem_image.mp h with ⟨e, _, rfl⟩
      exact specBundle_squarefree x e
    · rcases Finset.mem_image.mp h with ⟨e, _, rfl⟩
      exact specBundle_squarefree y e
  have hdvd : ∀ q ∈ bundledBasisTE T e2 x y, q ∣ x * y := by
    intro q hq
    rcases hmem_info q hq with h | h | h | h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1) y
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1) x
    · exact dvd_mul_of_dvd_left (hdvd_x_of_lx q h) y
    · exact dvd_mul_of_dvd_right (hdvd_y_of_ly q h) x
  have hcop_all : ∀ q₁ ∈ bundledBasisTE T e2 x y, ∀ q₂ ∈ bundledBasisTE T e2 x y, q₁ ≠ q₂ → q₁.Coprime q₂ := by
    intro q₁ hq₁ q₂ hq₂ hne
    rcases hmem_info q₁ hq₁ with h1 | h1 | h1 | h1 <;> rcases hmem_info q₂ hq₂ with h2 | h2 | h2 | h2
    · exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1)).mpr hne
    · exact hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
        |>.coprime_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h2).1)
    · exact lowBundlesTE_disjoint_highPrimesTE_self hx h1 h2
    · exact hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
        |>.coprime_dvd_right (hdvd_y_of_ly q₂ h2)
    · exact hcop.symm.coprime_dvd_left (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
        |>.coprime_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h2).1)
    · exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1)).mpr hne
    · exact hcop.symm.coprime_dvd_left (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
        |>.coprime_dvd_right (hdvd_x_of_lx q₂ h2)
    · exact lowBundlesTE_disjoint_highPrimesTE_self hy h1 h2
    · exact (lowBundlesTE_disjoint_highPrimesTE_self hx h2 h1).symm
    · exact hcop.coprime_dvd_left (hdvd_x_of_lx q₁ h1)
        |>.coprime_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h2).1)
    · rcases Finset.mem_image.mp h1 with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨e₂, _, rfl⟩
      exact specBundle_coprime_same (fun heq => hne (heq ▸ rfl))
    · exact hcop.coprime_dvd_left (hdvd_x_of_lx q₁ h1) |>.coprime_dvd_right (hdvd_y_of_ly q₂ h2)
    · exact hcop.symm.coprime_dvd_left (hdvd_y_of_ly q₁ h1)
        |>.coprime_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h2).1)
    · exact (lowBundlesTE_disjoint_highPrimesTE_self hy h2 h1).symm
    · exact hcop.symm.coprime_dvd_left (hdvd_y_of_ly q₁ h1) |>.coprime_dvd_right (hdvd_x_of_lx q₂ h2)
    · rcases Finset.mem_image.mp h1 with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨e₂, _, rfl⟩
      exact specBundle_coprime_same (fun heq => hne (heq ▸ rfl))
  have hcard : (bundledBasisTE T e2 x y).card ≤ (highPrimesTE T e2 (x * y)).card + 2 * (T + 1) := by
    dsimp only [bundledBasisTE]
    have h1 := Finset.card_union_le (highPrimesTE T e2 (x * y) ∪ lowBundlesTE T e2 x) (lowBundlesTE T e2 y)
    have h2 := Finset.card_union_le (highPrimesTE T e2 (x * y)) (lowBundlesTE T e2 x)
    have h3 := lowBundlesTE_card_le T e2 x
    have h4 := lowBundlesTE_card_le T e2 y
    omega
  exact ⟨hge2, hsqf, hdvd, hcop_all, hcard⟩

/-- 묶음 기저 위의 정규 지수 함수: `q.minFac`의 `x`-진 지수! -/
def bundledExpTE (x q : ℕ) : ℕ :=
  x.factorization q.minFac

private lemma bundledExpTE_on_specBundle {m e : ℕ} (he : e ∈ valSpectrum m) :
    bundledExpTE m (specBundle m e) = e := by
  dsimp only [bundledExpTE]
  have hge2 : 2 ≤ specBundle m e := specBundle_ge_two he
  have hmf_pr : (specBundle m e).minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_mem : (specBundle m e).minFac ∈ (specBundle m e).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hmf_pr, Nat.minFac_dvd _, by omega⟩
  rw [specBundle_primeFactors] at hmf_mem
  exact (Finset.mem_filter.mp hmf_mem).2

private lemma bundledExpTE_zero_of_coprime {x q : ℕ} (hq : 2 ≤ q) (hcop : x.Coprime q) :
    bundledExpTE x q = 0 := by
  dsimp only [bundledExpTE]
  have hmf_pr : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hndvd : ¬ q.minFac ∣ x := fun h =>
    hmf_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd h (Nat.minFac_dvd q))
  exact Nat.factorization_eq_zero_of_not_dvd hndvd

private lemma bundledBasisTE_prod_left {T e2 x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    ∏ q ∈ bundledBasisTE T e2 x y, q ^ bundledExpTE x q = x := by
  set Bx : Finset ℕ := highPrimesTE T e2 x ∪ lowBundlesTE T e2 x
  set By : Finset ℕ := highPrimesTE T e2 y ∪ lowBundlesTE T e2 y
  have hB_eq : bundledBasisTE T e2 x y = Bx ∪ By := by
    dsimp only [bundledBasisTE, Bx, By]
    rw [highPrimesTE_mul_of_coprime hx hy hcop]
    ext q; simp [or_left_comm]
  have hdisj_xy : Disjoint Bx By := by
    rw [Finset.disjoint_left]
    intro q hqx hqy
    have hdx : q ∣ x := by
      rcases Finset.mem_union.mp hqx with h | h
      · exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1
      · rcases Finset.mem_image.mp h with ⟨e, _, rfl⟩; exact specBundle_dvd_self hx
    have hdy : q ∣ y := by
      rcases Finset.mem_union.mp hqy with h | h
      · exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1
      · rcases Finset.mem_image.mp h with ⟨e, _, rfl⟩; exact specBundle_dvd_self hy
    have hq2 : 2 ≤ q := (bundledBasisTE_properties hx hy hcop).1 q (by rw [hB_eq]; exact Finset.mem_union_left _ hqx)
    have hd1 : q ∣ 1 := hcop ▸ Nat.dvd_gcd hdx hdy
    have := Nat.le_of_dvd (by omega) hd1; omega
  have hBy_one : ∏ q ∈ By, q ^ bundledExpTE x q = 1 := by
    refine Finset.prod_eq_one fun q hq => ?_
    have hdy : q ∣ y := by
      rcases Finset.mem_union.mp hq with h | h
      · exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1
      · rcases Finset.mem_image.mp h with ⟨e, _, rfl⟩; exact specBundle_dvd_self hy
    have hq2 : 2 ≤ q := (bundledBasisTE_properties hx hy hcop).1 q (by rw [hB_eq]; exact Finset.mem_union_right _ hq)
    rw [bundledExpTE_zero_of_coprime hq2 (hcop.coprime_dvd_right hdy), pow_zero]
  have hdisj_hi_lo : Disjoint (highPrimesTE T e2 x) (lowBundlesTE T e2 x) := by
    rw [Finset.disjoint_left]
    intro q hhi hlo
    have hcop_self := lowBundlesTE_disjoint_highPrimesTE_self hx hhi hlo
    have hq2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hhi).1).two_le
    have : q ∣ 1 := hcop_self ▸ Nat.dvd_gcd dvd_rfl dvd_rfl
    have := Nat.le_of_dvd (by omega) this; omega
  have hprod_hi : ∏ q ∈ highPrimesTE T e2 x, q ^ bundledExpTE x q =
      ∏ p ∈ highPrimesTE T e2 x, p ^ x.factorization p :=
    Finset.prod_congr rfl fun p hp => by
      dsimp only [bundledExpTE]
      rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).minFac_eq]
  have hprod_lo : ∏ q ∈ lowBundlesTE T e2 x, q ^ bundledExpTE x q =
      ∏ p ∈ x.primeFactors.filter (fun p => ¬ (T < x.factorization p ∧ x.factorization p ≠ e2)),
        p ^ x.factorization p := by
    set E_lo := (lowLevelsTE T e2).filter (fun e => e ∈ valSpectrum x)
    have hinj : Set.InjOn (specBundle x) (E_lo : Set ℕ) := fun e₁ h1 e₂ h2 heq =>
      specBundle_inj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 heq
    rw [lowBundlesTE, Finset.prod_image hinj]
    have hstep1 : ∏ e ∈ E_lo, (specBundle x e) ^ bundledExpTE x (specBundle x e) =
        ∏ e ∈ E_lo, ∏ p ∈ x.primeFactors.filter (fun p => x.factorization p = e), p ^ x.factorization p := by
      refine Finset.prod_congr rfl fun e he => ?_
      rw [bundledExpTE_on_specBundle (Finset.mem_filter.mp he).2, specBundle, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hstep1, ← Finset.prod_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, E_lo]
      constructor
      · rintro ⟨e, ⟨he_low, he_spec⟩, hpx, hfe⟩
        have he1 : 1 ≤ e := by
          have := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hpx) (by omega)
            (Nat.dvd_of_mem_primeFactors hpx)
          omega
        rcases (mem_lowLevelsTE_iff he1).mp he_low with hleT | rfl
        · exact ⟨hpx, by omega⟩
        · exact ⟨hpx, by omega⟩
      · rintro ⟨hpx, hnot⟩
        set e := x.factorization p
        have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hpx) (by omega)
          (Nat.dvd_of_mem_primeFactors hpx)
        have he_low : e ∈ lowLevelsTE T e2 := (mem_lowLevelsTE_iff he1).mpr (by omega)
        have he_spec : e ∈ valSpectrum x := Finset.mem_image.mpr ⟨p, hpx, rfl⟩
        exact ⟨e, ⟨he_low, he_spec⟩, hpx, rfl⟩
    · intro e₁ _ e₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
  rw [hB_eq, Finset.prod_union hdisj_xy, hBy_one, mul_one,
      Finset.prod_union hdisj_hi_lo, hprod_hi, hprod_lo, highPrimesTE,
      Finset.prod_filter_mul_prod_filter_not]
  exact Nat.prod_factorization_pow_eq_self (by omega)

lemma bundledBasisTE_prod_eq {T e2 x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    (∏ q ∈ bundledBasisTE T e2 x y, q ^ bundledExpTE x q = x) ∧
    (∏ q ∈ bundledBasisTE T e2 x y, q ^ bundledExpTE y q = y) := by
  refine ⟨bundledBasisTE_prod_left hx hy hcop, ?_⟩
  have hsym : bundledBasisTE T e2 x y = bundledBasisTE T e2 y x := by
    dsimp only [bundledBasisTE]
    rw [mul_comm x y]
    ext q; simp only [Finset.mem_union]; tauto
  rw [hsym]
  exact bundledBasisTE_prod_left hy hx hcop.symm

lemma bundledBasisTE_prod_log_le {T e2 x y R : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y)
    (hrad_le : rad (x * y) ≤ R) :
    (∏ q ∈ bundledBasisTE T e2 x y, Real.log (q : ℝ)) ≤
      (Real.log ((R : ℝ) + 2)) ^ (2 * (T + 1)) *
        (∏ p ∈ highPrimesTE T e2 (x * y), Real.log (p : ℝ)) := by
  set B_hi := highPrimesTE T e2 (x * y)
  set B_lo := lowBundlesTE T e2 x ∪ lowBundlesTE T e2 y
  have hB_eq : bundledBasisTE T e2 x y = B_hi ∪ B_lo := by
    dsimp only [bundledBasisTE, B_hi, B_lo]; rw [Finset.union_assoc]
  have hdisj : Disjoint B_hi B_lo := by
    rw [Finset.disjoint_left]
    intro q hhi hlo
    dsimp only [B_hi] at hhi
    rw [highPrimesTE_mul_of_coprime hx hy hcop, Finset.mem_union] at hhi
    rcases Finset.mem_union.mp hlo with hlx | hly
    · rcases hhi with hhx | hhy
      · have hc := lowBundlesTE_disjoint_highPrimesTE_self hx hhx hlx
        have hq2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hhx).1).two_le
        have := Nat.le_of_dvd (by omega) (hc ▸ Nat.dvd_gcd dvd_rfl dvd_rfl); omega
      · have hdx : q ∣ x := by rcases Finset.mem_image.mp hlx with ⟨e, _, rfl⟩; exact specBundle_dvd_self hx
        have hdy : q ∣ y := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hhy).1
        have hq2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hhy).1).two_le
        have := Nat.le_of_dvd (by omega) (hcop ▸ Nat.dvd_gcd hdx hdy); omega
    · rcases hhi with hhx | hhy
      · have hdy : q ∣ y := by rcases Finset.mem_image.mp hly with ⟨e, _, rfl⟩; exact specBundle_dvd_self hy
        have hdx : q ∣ x := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hhx).1
        have hq2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hhx).1).two_le
        have := Nat.le_of_dvd (by omega) (hcop ▸ Nat.dvd_gcd hdx hdy); omega
      · have hc := lowBundlesTE_disjoint_highPrimesTE_self hy hhy hly
        have hq2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hhy).1).two_le
        have := Nat.le_of_dvd (by omega) (hc ▸ Nat.dvd_gcd dvd_rfl dvd_rfl); omega
  have hLR_ge1 : 1 ≤ Real.log ((R : ℝ) + 2) := by
    have hR1 : 1 ≤ R := le_trans (rad_pos _) hrad_le
    have h3 : Real.exp 1 ≤ (R : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      linarith only [this, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hBlo_le : ∏ q ∈ B_lo, Real.log (q : ℝ) ≤ (Real.log ((R : ℝ) + 2)) ^ (2 * (T + 1)) := by
    have hterm : ∀ q ∈ B_lo, 0 ≤ Real.log (q : ℝ) ∧ Real.log (q : ℝ) ≤ Real.log ((R : ℝ) + 2) := by
      intro q hq
      have hq2 : 2 ≤ q := (bundledBasisTE_properties hx hy hcop).1 q (by rw [hB_eq]; exact Finset.mem_union_right _ hq)
      have hq_le_R : q ≤ R := by
        rcases Finset.mem_union.mp hq with hlx | hly
        · rcases Finset.mem_image.mp hlx with ⟨e, _, rfl⟩
          have hd1 : specBundle x e ∣ rad x := specBundle_dvd_rad x e
          have hd2 : rad x ∣ rad (x * y) := Finset.prod_dvd_prod_of_subset _ _ id
            (Nat.primeFactors_mono ⟨y, rfl⟩ (Nat.mul_pos hx hy).ne')
          exact le_trans (Nat.le_of_dvd (rad_pos _) (dvd_trans hd1 hd2)) hrad_le
        · rcases Finset.mem_image.mp hly with ⟨e, _, rfl⟩
          have hd1 : specBundle y e ∣ rad y := specBundle_dvd_rad y e
          have hd2 : rad y ∣ rad (x * y) := Finset.prod_dvd_prod_of_subset _ _ id
            (Nat.primeFactors_mono ⟨x, mul_comm x y⟩ (Nat.mul_pos hx hy).ne')
          exact le_trans (Nat.le_of_dvd (rad_pos _) (dvd_trans hd1 hd2)) hrad_le
      refine ⟨Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q)), ?_⟩
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast (by omega : q ≤ R + 2))
    have h1 : ∏ q ∈ B_lo, Real.log (q : ℝ) ≤ ∏ _q ∈ B_lo, Real.log ((R : ℝ) + 2) :=
      Finset.prod_le_prod₀ (fun q hq => (hterm q hq).1) (fun q hq => (hterm q hq).2)
    rw [Finset.prod_const] at h1
    have hcard : B_lo.card ≤ 2 * (T + 1) := by
      dsimp only [B_lo]
      have hc := Finset.card_union_le (lowBundlesTE T e2 x) (lowBundlesTE T e2 y)
      have h3 := lowBundlesTE_card_le T e2 x
      have h4 := lowBundlesTE_card_le T e2 y
      omega
    exact le_trans h1 (pow_le_pow_right₀ hLR_ge1 hcard)
  rw [hB_eq, Finset.prod_union hdisj, mul_comm]
  refine mul_le_mul_of_nonneg_right hBlo_le ?_
  exact Finset.prod_nonneg fun p hp =>
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le)

/-- 보조정리: `x ≥ 1`이면 `log(x + 2) ≤ 4 * x^(1/6)`. -/
private lemma log_le_four_rpow_sixth_m118 {x : ℝ} (hx : 1 ≤ x) :
    Real.log (x + 2) ≤ 4 * x ^ ((1 : ℝ) / 6) := by
  have hxpos : 0 < x := by linarith
  have h1 : x + 2 ≤ 3 * x := by linarith
  have h2 := Real.log_le_log (by linarith) h1
  rw [Real.log_mul (by norm_num) hxpos.ne'] at h2
  have hlog3 : Real.log 3 ≤ 1.2 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.2) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h
    have := Real.log_le_log (by norm_num) (by linarith only [h] : (3 : ℝ) ≤ Real.exp 1.2)
    rwa [Real.log_exp] at this
  have hu_pos : 0 < x ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hxpos _
  have hrpow_ge1 : 1 ≤ x ^ ((1 : ℝ) / 6) := Real.one_le_rpow hx (by norm_num)
  have hsub := Real.log_le_sub_one_of_pos (div_pos hu_pos (Real.exp_pos 1))
  rw [Real.log_div hu_pos.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_rpow hxpos] at hsub
  have he_ge : (2.7 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
  have hdiv_le : x ^ ((1 : ℝ) / 6) / Real.exp 1 ≤ x ^ ((1 : ℝ) / 6) / 2.7 :=
    div_le_div_of_nonneg_left hu_pos.le (by norm_num) he_ge
  have hlogx_le : Real.log x ≤ 2.5 * x ^ ((1 : ℝ) / 6) := by
    have hrew1 : Real.log x * ((1 : ℝ) / 6) = Real.log x / 6 := by ring
    have hrew2 : x ^ ((1 : ℝ) / 6) / (2.7 : ℝ) = (10 / 27 : ℝ) * x ^ ((1 : ℝ) / 6) := by norm_num; ring
    linarith only [hsub, hdiv_le, hrew1, hrew2, hrpow_ge1]
  linarith only [h2, hlog3, hlogx_le, hrpow_ge1]

private lemma log_cube_le_64_sqrt_m118 {x : ℝ} (hx : 1 ≤ x) :
    (Real.log (x + 2)) ^ (3 : ℕ) ≤ 64 * Real.sqrt x := by
  have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (log_le_four_rpow_sixth_m118 hx) 3
  rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 6)) 3, ← Real.rpow_mul (by linarith),
      show ((1 : ℝ) / 6) * ((3 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
  norm_num at h; exact h

private lemma log_sq_le_16_rpow_third_m118 {x : ℝ} (hx : 1 ≤ x) :
    (Real.log (x + 2)) ^ (2 : ℕ) ≤ 16 * x ^ ((1 : ℝ) / 3) := by
  have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (log_le_four_rpow_sixth_m118 hx) 2
  rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 6)) 2, ← Real.rpow_mul (by linarith),
      show ((1 : ℝ) / 6) * ((2 : ℕ) : ℝ) = 1 / 3 by norm_num] at h
  norm_num at h; exact h

private lemma card_primeFactors_le_four_log_div_log2_m118 {m R : ℕ}
    (hL3 : 3 ≤ Real.log (R : ℝ)) (hrad : rad m ≤ R) :
    (m.primeFactors.card : ℝ) ≤ 4 * Real.log (R : ℝ) / log2R (R : ℝ) := by
  set n := m.primeFactors.card
  set L := Real.log (R : ℝ)
  set L2 := log2R (R : ℝ)
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := by
    rw [hL2_eq]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) hL3)
    rwa [Real.log_exp] at this
  let S_hi := m.primeFactors.filter (fun p : ℕ => Real.sqrt L < (p : ℝ))
  let S_lo := m.primeFactors.filter (fun p : ℕ => ¬ Real.sqrt L < (p : ℝ))
  have hcard_split : n = S_lo.card + S_hi.card := by
    dsimp only [n, S_lo, S_hi]; rw [add_comm, Finset.card_filter_add_card_filter_not]
  have hlo_le : (S_lo.card : ℝ) ≤ Real.sqrt L := by
    have hsub : S_lo ⊆ Finset.Icc 1 ⌊Real.sqrt L⌋₊ := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpf, hle⟩
      push Not at hle
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpf).pos, Nat.le_floor hle⟩
    have hc : S_lo.card ≤ ⌊Real.sqrt L⌋₊ := le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Icc]; omega)
    exact le_trans (by exact_mod_cast hc) (Nat.floor_le (Real.sqrt_nonneg L))
  have hsqrt_le : Real.sqrt L ≤ 2 * L / L2 := by
    have h1 : L2 ≤ 2 * Real.sqrt L := by
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
      rw [Real.log_sqrt hL_pos.le, ← hL2_eq] at h2; linarith only [h2]
    rw [le_div_iff₀ (by linarith only [hL2_gt1])]
    calc Real.sqrt L * L2 ≤ Real.sqrt L * (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg L)
      _ = 2 * (Real.sqrt L * Real.sqrt L) := by ring
      _ = 2 * L := by rw [Real.mul_self_sqrt hL_pos.le]
  have hhi_le : (S_hi.card : ℝ) ≤ 2 * L / L2 := by
    have hprod_le : ∏ p ∈ S_hi, p ≤ R :=
      le_trans (Nat.le_of_dvd (rad_pos m) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))) hrad
    have hlog_sum : ∑ p ∈ S_hi, Real.log (p : ℝ) ≤ L := by
      rw [← Real.log_prod (fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne')]
      exact Real.log_le_log (Finset.prod_pos fun p hp =>
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
        (by rw [← Nat.cast_prod]; exact_mod_cast hprod_le)
    have hlow : (S_hi.card : ℝ) * (L2 / 2) ≤ ∑ p ∈ S_hi, Real.log (p : ℝ) := by
      calc (S_hi.card : ℝ) * (L2 / 2) = ∑ _p ∈ S_hi, (L2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ S_hi, Real.log (p : ℝ) := Finset.sum_le_sum fun p hp => by
            have h1 := Real.log_lt_log (Real.sqrt_pos.mpr hL_pos) (Finset.mem_filter.mp hp).2
            rw [Real.log_sqrt hL_pos.le, ← hL2_eq] at h1; exact h1.le
    rw [le_div_iff₀ (by linarith only [hL2_gt1])]
    linarith only [hlow, hlog_sum]
  have hcast : (n : ℝ) = (S_lo.card : ℝ) + (S_hi.card : ℝ) := by exact_mod_cast hcard_split
  linarith only [hcast, hlo_le, hsqrt_le, hhi_le,
    show 2 * L / L2 + 2 * L / L2 = 4 * L / L2 by ring]

private lemma log_three_ge_one_m118 : (1 : ℝ) ≤ Real.log 3 := by
  have h := Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
  rwa [Real.log_exp] at h

/-- `(T, e2)`-묶음 무제곱 기저의 Baker 전치인자 상계:
    `2^(450 n + 130) * (log(n+2))^(4n) * ∏_{q ∈ B} log q`
    `≤ exp(6000 * E_sub(R_rem)) * exp(4000 * T * log(T + 2)) * (log(R + 2))^(2*T + 2)`. -/
theorem c_exp_baker_prefactor_TE_subpoly {T e2 x y R_rem R : ℕ}
    (hT : 1 ≤ T) (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ))
    (hhi_le : highRadTE T e2 (x * y) ≤ R_rem) (hrad_le : rad (x * y) ≤ R) :
    let n := (bundledBasisTE T e2 x y).card
    (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
      (∏ q ∈ bundledBasisTE T e2 x y, Real.log (q : ℝ)) ≤
      Real.exp (6000 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        Real.exp (4000 * ((T : ℝ) * Real.log ((T : ℝ) + 2))) *
        (Real.log ((R : ℝ) + 2)) ^ (2 * T + 2) := by
  intro n
  set L : ℝ := Real.log (R_rem : ℝ)
  set L2 : ℝ := log2R (R_rem : ℝ)
  set L3 : ℝ := log3R (R_rem : ℝ)
  set E_sub : ℝ := L * L3 / L2
  set uT : ℝ := (T : ℝ) * Real.log ((T : ℝ) + 2)
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := by
    rw [hL2_eq]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) hL3)
    rwa [Real.log_exp] at this
  have hL3_gt1 : 1 < L3 := by
    dsimp only [L3, log3R]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) (le_max_left 3 L2))
    rwa [Real.log_exp] at this
  have hL_div_L2_ge1 : 1 ≤ L / L2 := by
    rw [one_le_div (by linarith only [hL2_gt1])]
    have h1 : L2 ≤ L / 2 := by
      rw [hL2_eq]
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h
      linarith only [h, Real.log_two_lt_d9]
    linarith only [h1, hL3]
  have hLdiv_le_E : L / L2 ≤ E_sub := by
    have h1 := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
    linarith only [h1, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  have hE_ge1 : 1 ≤ E_sub := le_trans hL_div_L2_ge1 hLdiv_le_E
  have hT_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlogT2_ge1 : 1 ≤ Real.log ((T : ℝ) + 2) :=
    le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by linarith only [hT_r]))
  have huT_ge1 : 1 ≤ uT := by dsimp only [uT]; nlinarith only [hT_r, hlogT2_ge1]
  have hT_le_uT : (T : ℝ) ≤ uT := by dsimp only [uT]; nlinarith only [hT_r, hlogT2_ge1]
  set m_hi := (highPrimesTE T e2 (x * y)).card
  have hm_hi_le : (m_hi : ℝ) ≤ 4 * (L / L2) := by
    have h1 := card_primeFactors_le_four_log_div_log2_m118 (m := highRadTE T e2 (x * y)) hL3
      (by rwa [rad_highRadTE])
    rw [highRadTE_primeFactors] at h1
    linarith only [h1, show 4 * L / L2 = 4 * (L / L2) by ring]
  have hn_le_nat : n ≤ m_hi + 2 * (T + 1) := (bundledBasisTE_properties hx hy hcop).2.2.2.2
  have hn_le_sum : (n : ℝ) ≤ 4 * (L / L2) + 2 * ((T : ℝ) + 1) := by
    have h1 : (n : ℝ) ≤ (m_hi : ℝ) + 2 * ((T : ℝ) + 1) := by exact_mod_cast hn_le_nat
    linarith only [h1, hm_hi_le]
  have hlogn_pos : 0 < Real.log ((n : ℝ) + 2) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  -- Bound 1+2: `2^(450 n + 130) * (log(n+2))^(4 n) ≤ exp(4000 * E_sub + 4000 * uT)`!
  have h12_le : (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤
      Real.exp (4000 * E_sub) * Real.exp (4000 * uT) := by
    rw [← Real.exp_add, ← Real.log_le_iff_le_exp (mul_pos (by positivity) (pow_pos hlogn_pos _)),
        Real.log_mul (by positivity) (pow_pos hlogn_pos _).ne', Real.log_pow, Real.log_pow]
    push_cast
    have hlog2_le : Real.log 2 ≤ 0.70 := by linarith only [Real.log_two_lt_d9]
    have h1_lin : (450 * (n : ℝ) + 130) * Real.log 2 ≤ 315 * (n : ℝ) + 91 := by
      have hnn : 0 ≤ 450 * (n : ℝ) + 130 := by positivity
      have := mul_le_mul_of_nonneg_left hlog2_le hnn
      linarith only [this]
    by_cases hcase : 2 * ((T : ℝ) + 1) ≤ 4 * (L / L2)
    · -- Case A: `n ≤ 8 * (L / L2)`
      have hn_le8 : (n : ℝ) ≤ 8 * (L / L2) := by linarith only [hn_le_sum, hcase]
      have hn2_le : (n : ℝ) + 2 ≤ L ^ (3 : ℕ) := by
        have hn8L : (n : ℝ) ≤ 8 * L :=
          le_trans hn_le8 (mul_le_mul_of_nonneg_left (div_le_self hL_pos.le hL2_gt1.le) (by norm_num))
        have hL2_ge9 : 9 ≤ L ^ (2 : ℕ) := by nlinarith only [hL3]
        nlinarith only [hn8L, hL2_ge9, hL3]
      have hlogn_le : Real.log ((n : ℝ) + 2) ≤ 3 * L2 := by
        have h1 := Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) n]) hn2_le
        rw [Real.log_pow, Nat.cast_ofNat, ← hL2_eq] at h1; exact h1
      have hll_le : Real.log (Real.log ((n : ℝ) + 2)) ≤ 2 * L3 := by
        have h1 := Real.log_le_log hlogn_pos hlogn_le
        rw [Real.log_mul (by norm_num) (by linarith only [hL2_gt1])] at h1
        have hlogL2 : Real.log L2 ≤ L3 := by
          dsimp only [L3, log3R]
          exact Real.log_le_log (by linarith only [hL2_gt1]) (le_max_right 3 L2)
        have hlog3_le : Real.log 3 ≤ L3 := by
          dsimp only [L3, log3R]
          exact Real.log_le_log (by norm_num) (le_max_left 3 L2)
        linarith only [h1, hlogL2, hlog3_le]
      have hterm2 : 4 * (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) ≤ 64 * E_sub := by
        by_cases hll : 0 ≤ Real.log (Real.log ((n : ℝ) + 2))
        · calc 4 * (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2))
              ≤ (32 * (L / L2)) * (2 * L3) := mul_le_mul (by linarith only [hn_le8]) hll_le hll (by positivity)
            _ = 64 * E_sub := by dsimp only [E_sub]; ring
        · push Not at hll
          exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hll.le) (by positivity)
      linarith only [h1_lin, hn_le8, hLdiv_le_E, hE_ge1, hterm2, huT_ge1]
    · -- Case B: `n ≤ 4 * (T + 1) ≤ 8 * T`
      push Not at hcase
      have hn_le8T : (n : ℝ) ≤ 8 * (T : ℝ) := by linarith only [hn_le_sum, hcase, hT_r]
      have hn2_le : (n : ℝ) + 2 ≤ ((T : ℝ) + 2) ^ (3 : ℕ) := by
        have hT2 : 0 ≤ (T : ℝ) ^ 2 := sq_nonneg _
        have hT3 : 0 ≤ (T : ℝ) ^ 3 := by positivity
        nlinarith only [hn_le8T, hT_r, hT2, hT3]
      have hlogn_le : Real.log ((n : ℝ) + 2) ≤ 3 * Real.log ((T : ℝ) + 2) := by
        have h1 := Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) n]) hn2_le
        rw [Real.log_pow, Nat.cast_ofNat] at h1; exact h1
      have hll_le : Real.log (Real.log ((n : ℝ) + 2)) ≤ 3 * Real.log ((T : ℝ) + 2) := by
        have h1 := Real.log_le_log hlogn_pos hlogn_le
        rw [Real.log_mul (by norm_num) (by linarith only [hlogT2_ge1])] at h1
        have hlog3 : Real.log 3 ≤ 1.2 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.2) 5
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h
          have := Real.log_le_log (by norm_num) (by linarith only [h] : (3 : ℝ) ≤ Real.exp 1.2)
          rwa [Real.log_exp] at this
        have hloglog : Real.log (Real.log ((T : ℝ) + 2)) ≤ Real.log ((T : ℝ) + 2) := by
          have := Real.log_le_sub_one_of_pos (by linarith only [hlogT2_ge1] : 0 < Real.log ((T : ℝ) + 2))
          linarith only [this]
        linarith only [h1, hlog3, hloglog, hlogT2_ge1]
      have hterm2 : 4 * (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) ≤ 96 * uT := by
        by_cases hll : 0 ≤ Real.log (Real.log ((n : ℝ) + 2))
        · calc 4 * (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2))
              ≤ (32 * (T : ℝ)) * (3 * Real.log ((T : ℝ) + 2)) :=
                mul_le_mul (by linarith only [hn_le8T]) hll_le hll (by positivity)
            _ = 96 * uT := by dsimp only [uT]; ring
        · push Not at hll
          exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hll.le) (by positivity)
      linarith only [h1_lin, hn_le8T, hT_le_uT, huT_ge1, hterm2, hE_ge1]
  -- Bound 3: `∏_{p ∈ highPrimesTE} log p ≤ exp(2000 * E_sub)` directly from `c_exp_baker_prefactor_subpoly`!
  have hprod_hi_le : (∏ p ∈ highPrimesTE T e2 (x * y), Real.log (p : ℝ)) ≤ Real.exp (2000 * E_sub) := by
    have hpre := c_exp_baker_prefactor_subpoly (m := highRadTE T e2 (x * y)) hL3 (by rwa [rad_highRadTE])
    dsimp only at hpre
    rw [highRadTE_primeFactors] at hpre
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * m_hi + 130) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (Real.log ((m_hi : ℝ) + 2)) ^ (4 * m_hi) := by
      by_cases hm0 : m_hi = 0
      · simp [hm0]
      · exact one_le_pow₀ (le_trans log_three_ge_one_m118
          (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ m_hi + 2))))
    have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * m_hi + 130) * (Real.log ((m_hi : ℝ) + 2)) ^ (4 * m_hi) := by
      nlinarith only [h1, h2]
    have hprod_nn : 0 ≤ ∏ p ∈ highPrimesTE T e2 (x * y), Real.log (p : ℝ) :=
      Finset.prod_nonneg fun p hp =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le)
    nlinarith only [hpre, h12, hprod_nn]
  have hprod_B := bundledBasisTE_prod_log_le (T := T) (e2 := e2) hx hy hcop hrad_le
  have hprod_B_nn : 0 ≤ ∏ q ∈ bundledBasisTE T e2 x y, Real.log (q : ℝ) :=
    Finset.prod_nonneg fun q hq =>
      Real.log_nonneg (by have := (bundledBasisTE_properties hx hy hcop).1 q hq; exact_mod_cast (by omega : 1 ≤ q))
  have hpow_eq : 2 * (T + 1) = 2 * T + 2 := by omega
  rw [hpow_eq] at hprod_B
  have hLR_pow_nn : 0 ≤ (Real.log ((R : ℝ) + 2)) ^ (2 * T + 2) := by
    have hR1 : 1 ≤ R := le_trans (rad_pos _) hrad_le
    have : 0 ≤ Real.log ((R : ℝ) + 2) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R + 2))
    positivity
  calc (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
          (∏ q ∈ bundledBasisTE T e2 x y, Real.log (q : ℝ))
      ≤ (Real.exp (4000 * E_sub) * Real.exp (4000 * uT)) *
          ((Real.log ((R : ℝ) + 2)) ^ (2 * T + 2) * Real.exp (2000 * E_sub)) :=
        mul_le_mul h12_le (le_trans hprod_B (mul_le_mul_of_nonneg_left hprod_hi_le hLR_pow_nn))
          hprod_B_nn (by positivity)
    _ = (Real.exp (4000 * E_sub) * Real.exp (2000 * E_sub)) * Real.exp (4000 * uT) *
          (Real.log ((R : ℝ) + 2)) ^ (2 * T + 2) := by ring
    _ = Real.exp (6000 * E_sub) * Real.exp (4000 * uT) * (Real.log ((R : ℝ) + 2)) ^ (2 * T + 2) := by
        rw [← Real.exp_add]; congr 3; ring

end ThresholdAndEvenBundling

/-! ### 2절: `(T, e2)`-아르키메데스 간격, $p$-진 소인수, 평활부 및 짝수준위 전체 상계 -/

section ThresholdAndEvenEngines

private lemma log_6010_cube_bound_m118 {E : ℝ} (hE : 1 ≤ E) :
    (64 * 128 : ℝ) * (6010 * E) ^ (3 : ℕ) ≤ Real.exp (120 * E) := by
  have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
  have hc_le : (64 * 128 : ℝ) * 6010 ^ (3 : ℕ) ≤ Real.exp 36 := by
    calc (64 * 128 : ℝ) * 6010 ^ (3 : ℕ) ≤ (2.7 : ℝ) ^ 36 := by norm_num
      _ ≤ (Real.exp 1) ^ 36 := pow_le_pow_left₀ (by norm_num) he27 36
      _ = Real.exp 36 := by rw [← Real.exp_natCast_mul]; norm_num
  have hE3 : E ^ (3 : ℕ) ≤ Real.exp (3 * E) := by
    have h1 : E ≤ Real.exp E := by linarith only [Real.add_one_le_exp E]
    calc E ^ (3 : ℕ) ≤ (Real.exp E) ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith) h1 3
      _ = Real.exp (3 * E) := by rw [← Real.exp_natCast_mul]; norm_num
  calc (64 * 128 : ℝ) * (6010 * E) ^ (3 : ℕ)
      = ((64 * 128 : ℝ) * 6010 ^ (3 : ℕ)) * E ^ (3 : ℕ) := by ring
    _ ≤ Real.exp 36 * Real.exp (3 * E) := mul_le_mul hc_le hE3 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (36 + 3 * E) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (120 * E) := Real.exp_le_exp.mpr (by linarith only [hE])

private lemma log_4010_cube_bound_m118 {u : ℝ} (hu : 1 ≤ u) :
    (4010 * u) ^ (3 : ℕ) ≤ Real.exp (100 * u) := by
  have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
  have hc_le : (4010 : ℝ) ^ (3 : ℕ) ≤ Real.exp 26 := by
    calc (4010 : ℝ) ^ (3 : ℕ) ≤ (2.7 : ℝ) ^ 26 := by norm_num
      _ ≤ (Real.exp 1) ^ 26 := pow_le_pow_left₀ (by norm_num) he27 26
      _ = Real.exp 26 := by rw [← Real.exp_natCast_mul]; norm_num
  have hu3 : u ^ (3 : ℕ) ≤ Real.exp (3 * u) := by
    have h1 : u ≤ Real.exp u := by linarith only [Real.add_one_le_exp u]
    calc u ^ (3 : ℕ) ≤ (Real.exp u) ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith) h1 3
      _ = Real.exp (3 * u) := by rw [← Real.exp_natCast_mul]; norm_num
  calc (4010 * u) ^ (3 : ℕ) = (4010 : ℝ) ^ (3 : ℕ) * u ^ (3 : ℕ) := by ring
    _ ≤ Real.exp 26 * Real.exp (3 * u) := mul_le_mul hc_le hu3 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (26 + 3 * u) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (100 * u) := Real.exp_le_exp.mpr (by linarith only [hu])

private lemma log_512k_sq_bound_m118 {E : ℝ} (hE : 1 ≤ E) :
    (4 * 512000 : ℝ) * (6010 * E) ^ (2 : ℕ) * Real.exp (2 * E) ≤ Real.exp (110 * E) := by
  have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
  have hc_le : (4 * 512000 : ℝ) * 6010 ^ (2 : ℕ) ≤ Real.exp 34 := by
    calc (4 * 512000 : ℝ) * 6010 ^ (2 : ℕ) ≤ (2.7 : ℝ) ^ 34 := by norm_num
      _ ≤ (Real.exp 1) ^ 34 := pow_le_pow_left₀ (by norm_num) he27 34
      _ = Real.exp 34 := by rw [← Real.exp_natCast_mul]; norm_num
  have hE2 : E ^ (2 : ℕ) ≤ Real.exp (2 * E) := by
    have h1 : E ≤ Real.exp E := by linarith only [Real.add_one_le_exp E]
    calc E ^ (2 : ℕ) ≤ (Real.exp E) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith) h1 2
      _ = Real.exp (2 * E) := by rw [← Real.exp_natCast_mul]; norm_num
  calc (4 * 512000 : ℝ) * (6010 * E) ^ (2 : ℕ) * Real.exp (2 * E)
      = ((4 * 512000 : ℝ) * 6010 ^ (2 : ℕ)) * E ^ (2 : ℕ) * Real.exp (2 * E) := by ring
    _ ≤ Real.exp 34 * Real.exp (2 * E) * Real.exp (2 * E) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hc_le hE2 (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (34 + 2 * E + 2 * E) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (110 * E) := Real.exp_le_exp.mpr (by linarith only [hE])

private lemma L_le_exp_E_sub_m118 {R_rem : ℕ} (hL3 : 3 ≤ Real.log (R_rem : ℝ)) :
    Real.log (R_rem : ℝ) ≤ Real.exp (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ)) := by
  set L := Real.log (R_rem : ℝ)
  set L2 := log2R (R_rem : ℝ)
  set L3 := log3R (R_rem : ℝ)
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := by
    rw [hL2_eq]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) hL3)
    rwa [Real.log_exp] at this
  have hL3_gt1 : 1 < L3 := by
    dsimp only [L3, log3R]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) (le_max_left 3 L2))
    rwa [Real.log_exp] at this
  rw [← Real.log_le_iff_le_exp hL_pos, ← hL2_eq]
  have hsq : L2 ≤ Real.sqrt L := by
    rw [hL2_eq]
    have h := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr hL_pos) (by norm_num : (0 : ℝ) < 2))
    rw [Real.log_div (Real.sqrt_pos.mpr hL_pos).ne' (by norm_num), Real.log_sqrt hL_pos.le] at h
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    linarith only [h, hlog2]
  have h1 : L2 * L2 ≤ L := by
    have h := mul_le_mul hsq hsq (by linarith only [hL2_gt1]) (Real.sqrt_nonneg L)
    rwa [Real.mul_self_sqrt hL_pos.le] at h
  have h2 : L2 ≤ L / L2 := (le_div_iff₀ (by linarith only [hL2_gt1])).mpr h1
  have h3 : L / L2 ≤ L * L3 / L2 := by
    have := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
    linarith only [this, show L / L2 * L3 = L * L3 / L2 by ring]
  exact le_trans h2 h3

/-- 공통 보조정리: `P_pref = exp(6000*E_sub) * exp(4000*uT) * L_R^(2*T+2)`와 `N_bd = 4*E_sub + 4*T`에 대한
    `log(P_pref * M + 2) + N_bd + 4 ≤ 4 * (6010 * E_sub) * (4010 * uT) * log(L_R + 2) * log(M + 2)`. -/
private lemma W_bound_TE_m118 {T : ℕ} {E_sub L_R M : ℝ}
    (hT : 1 ≤ T) (hE : 1 ≤ E_sub) (hLR : 1 ≤ L_R) (hM : 2 ≤ M) :
    let uT : ℝ := (T : ℝ) * Real.log ((T : ℝ) + 2)
    let P_pref : ℝ := Real.exp (6000 * E_sub) * Real.exp (4000 * uT) * L_R ^ (2 * T + 2)
    let N_bd : ℝ := 4 * E_sub + 4 * (T : ℝ)
    Real.log (P_pref * M + 2) + N_bd + 4 ≤
      4 * (6010 * E_sub) * (4010 * uT) * Real.log (L_R + 2) * Real.log (M + 2) := by
  intro uT P_pref N_bd
  have hT_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlogT2_ge1 : 1 ≤ Real.log ((T : ℝ) + 2) :=
    le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by linarith only [hT_r]))
  have huT_ge1 : 1 ≤ uT := by dsimp only [uT]; nlinarith only [hT_r, hlogT2_ge1]
  have hT_le_uT : (T : ℝ) ≤ uT := by dsimp only [uT]; nlinarith only [hT_r, hlogT2_ge1]
  have hlogLR_ge1 : 1 ≤ Real.log (L_R + 2) :=
    le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by linarith only [hLR]))
  have hlogM_ge1 : 1 ≤ Real.log (M + 2) :=
    le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by linarith only [hM]))
  have hP_ge2 : 2 ≤ P_pref := by
    dsimp only [P_pref]
    have h1 : (2 : ℝ) ≤ Real.exp (6000 * E_sub) := by linarith only [Real.add_one_le_exp (6000 * E_sub), hE]
    have h2 : (1 : ℝ) ≤ Real.exp (4000 * uT) := Real.one_le_exp (by linarith only [huT_ge1])
    have h3 : (1 : ℝ) ≤ L_R ^ (2 * T + 2) := one_le_pow₀ hLR
    have h12 : (2 : ℝ) ≤ Real.exp (6000 * E_sub) * Real.exp (4000 * uT) := by nlinarith only [h1, h2]
    nlinarith only [h12, h3]
  have hPM2 : P_pref * M + 2 ≤ 2 * P_pref * M := by nlinarith only [hP_ge2, hM]
  have hlog_PM2 : Real.log (P_pref * M + 2) ≤
      Real.log 2 + 6000 * E_sub + 4000 * uT + (2 * (T : ℝ) + 2) * Real.log (L_R + 2) + Real.log (M + 2) := by
    have h1 := Real.log_le_log (by positivity) hPM2
    rw [Real.log_mul (by positivity) (by linarith only [hM]),
        Real.log_mul (by norm_num) (by linarith only [hP_ge2])] at h1
    have hlogP : Real.log P_pref = 6000 * E_sub + 4000 * uT + (2 * (T : ℝ) + 2) * Real.log L_R := by
      dsimp only [P_pref]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
          Real.log_exp, Real.log_exp, Real.log_pow]
      push_cast; ring
    have hlogLR_mono : Real.log L_R ≤ Real.log (L_R + 2) := Real.log_le_log (by linarith only [hLR]) (by linarith)
    have hlogM_mono : Real.log M ≤ Real.log (M + 2) := Real.log_le_log (by linarith only [hM]) (by linarith)
    rw [hlogP] at h1
    have hmul := mul_le_mul_of_nonneg_left hlogLR_mono (show (0 : ℝ) ≤ 2 * (T : ℝ) + 2 by positivity)
    linarith only [h1, hmul, hlogM_mono]
  set x1 : ℝ := 6010 * E_sub
  set x2 : ℝ := 4010 * uT
  set x3 : ℝ := Real.log (L_R + 2)
  set x4 : ℝ := Real.log (M + 2)
  have hx1 : 1 ≤ x1 := by dsimp only [x1]; linarith only [hE]
  have hx2 : 1 ≤ x2 := by dsimp only [x2]; linarith only [huT_ge1]
  have hsum_le : Real.log (P_pref * M + 2) + N_bd + 4 ≤ x1 + x2 + x2 * x3 + x4 := by
    have hlog2_le : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have h2T2_le : (2 * (T : ℝ) + 2) * x3 ≤ x2 * x3 :=
      mul_le_mul_of_nonneg_right (by dsimp only [x2]; linarith only [hT_le_uT, hT_r, huT_ge1]) (by linarith only [hlogLR_ge1])
    dsimp only [N_bd, x1, x2, x4]
    linarith only [hlog_PM2, hlog2_le, h2T2_le, hE, hT_le_uT, huT_ge1]
  have hprod_ge : ∀ a b c d : ℝ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d →
      a + b + b * c + d ≤ 4 * a * b * c * d := by
    intro a b c d ha hb hc hd
    have hbc : 1 ≤ b * c := by nlinarith
    have hcd : 1 ≤ c * d := by nlinarith
    have hab : 1 ≤ a * b := by nlinarith
    have had : 1 ≤ a * d := by nlinarith
    have hbcd : 1 ≤ b * c * d := by nlinarith
    have h1 : a ≤ a * b * c * d := by nlinarith
    have h2 : b ≤ a * b * c * d := by nlinarith
    have h3 : b * c ≤ a * b * c * d := by nlinarith
    have h4 : d ≤ a * b * c * d := by nlinarith
    linarith
  exact le_trans hsum_le (hprod_ge x1 x2 x3 x4 hx1 hx2 hlogLR_ge1 hlogM_ge1)

/-- **`(T, e2)`-아르키메데스 간격 상계 (`c_exp_arch_gap_TE_subpoly`)**:
    `1 ≤ u ≤ v`, `u.Coprime v`, `u + v = c`, `highRadTE T e2 (v * c) ≤ R_rem`, `rad (v * c) ≤ R`이면:
    `log c - log u ≤ exp(6120 * E_sub(R_rem)) * exp(4100 * T * log(T + 2)) * (log(R + 2))^(2*T + 3) * (log(max 2 (log c) + 2))^3`. -/
theorem c_exp_arch_gap_TE_subpoly {T e2 u v c R_rem R : ℕ}
    (hT : 1 ≤ T) (hu : 1 ≤ u) (hv : 1 ≤ v) (huv : u ≤ v) (hcop : u.Coprime v) (huvc : u + v = c)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ))
    (hhi_le : highRadTE T e2 (v * c) ≤ R_rem) (hrad_le : rad (v * c) ≤ R) :
    Real.log (c : ℝ) - Real.log (u : ℝ) ≤
      Real.exp (6120 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        Real.exp (4100 * ((T : ℝ) * Real.log ((T : ℝ) + 2))) *
        (Real.log ((R : ℝ) + 2)) ^ (2 * T + 3) *
        (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by
  set L := Real.log (R_rem : ℝ)
  set L2 := log2R (R_rem : ℝ)
  set L3 := log3R (R_rem : ℝ)
  set E_sub := L * L3 / L2
  set uT := (T : ℝ) * Real.log ((T : ℝ) + 2)
  set L_R := Real.log ((R : ℝ) + 2)
  set M := max 2 (Real.log (c : ℝ))
  have hc_ge2 : 2 ≤ c := by omega
  have hcop_vc : v.Coprime c := by rw [← huvc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := by
    rw [hL2_eq]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) hL3)
    rwa [Real.log_exp] at this
  have hL3_gt1 : 1 < L3 := by
    dsimp only [L3, log3R]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) (le_max_left 3 L2))
    rwa [Real.log_exp] at this
  have hL_div_L2_ge1 : 1 ≤ L / L2 := by
    rw [one_le_div (by linarith only [hL2_gt1])]
    have h1 : L2 ≤ L / 2 := by
      rw [hL2_eq]
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h
      linarith only [h, Real.log_two_lt_d9]
    linarith only [h1, hL3]
  have hLdiv_le_E : L / L2 ≤ E_sub := by
    have h1 := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
    linarith only [h1, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  have hE_ge1 : 1 ≤ E_sub := le_trans hL_div_L2_ge1 hLdiv_le_E
  have hT_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlogT2_ge1 : 1 ≤ Real.log ((T : ℝ) + 2) :=
    le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by linarith only [hT_r]))
  have huT_ge1 : 1 ≤ uT := by dsimp only [uT]; nlinarith only [hT_r, hlogT2_ge1]
  have hR_pos : 1 ≤ R := le_trans (rad_pos _) hrad_le
  have hLR_ge1 : 1 ≤ L_R :=
    le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R + 2)))
  have hM_ge2 : 2 ≤ M := le_max_left 2 _
  set P_pref : ℝ := Real.exp (6000 * E_sub) * Real.exp (4000 * uT) * L_R ^ (2 * T + 2)
  set N_bd : ℝ := 4 * E_sub + 4 * (T : ℝ)
  have hP_ge2 : 2 ≤ P_pref := by
    dsimp only [P_pref]
    have h1 : (2 : ℝ) ≤ Real.exp (6000 * E_sub) := by linarith only [Real.add_one_le_exp (6000 * E_sub), hE_ge1]
    have h2 : (1 : ℝ) ≤ Real.exp (4000 * uT) := Real.one_le_exp (by linarith only [huT_ge1])
    have h3 : (1 : ℝ) ≤ L_R ^ (2 * T + 2) := one_le_pow₀ hLR_ge1
    have h12 : (2 : ℝ) ≤ Real.exp (6000 * E_sub) * Real.exp (4000 * uT) := by nlinarith only [h1, h2]
    nlinarith only [h12, h3]
  have hprops := bundledBasisTE_properties (T := T) (e2 := e2) hv (by omega : 1 ≤ c) hcop_vc
  have hprods := bundledBasisTE_prod_eq (T := T) (e2 := e2) hv (by omega : 1 ≤ c) hcop_vc
  have hpref := c_exp_baker_prefactor_TE_subpoly (T := T) (e2 := e2) hT hv (by omega : 1 ≤ c) hcop_vc hL3 hhi_le hrad_le
  have hcard_le : ((bundledBasisTE T e2 v c).card : ℝ) ≤ N_bd := by
    have h1 : ((bundledBasisTE T e2 v c).card : ℝ) ≤
        ((highPrimesTE T e2 (v * c)).card : ℝ) + 2 * ((T : ℝ) + 1) := by exact_mod_cast hprops.2.2.2.2
    have h2 := card_primeFactors_le_four_log_div_log2_m118 (m := highRadTE T e2 (v * c)) hL3
      (by rwa [rad_highRadTE])
    rw [highRadTE_primeFactors] at h2
    dsimp only [N_bd]
    linarith only [h1, h2, hLdiv_le_E, hT_r, show 4 * L / L2 = 4 * (L / L2) by ring]
  have harch := arch_gap_power_of_squarefree_basis
    (S := bundledBasisTE T e2 v c) (v := v) (w := c) (a := 1) (b := 1)
    (ev := bundledExpTE v) (ew := bundledExpTE c) (P_pref := P_pref) (N_bd := N_bd) (H_bd := M)
    hv (by omega) le_rfl le_rfl (by simpa using (by omega : v < c)) (by simpa using (by omega : c ≤ 2 * v))
    hprops.1 hprops.2.1 hprops.2.2.2.1 hprods.1 hprods.2 hP_ge2 hpref hcard_le (by dsimp only [N_bd]; positivity)
    hM_ge2 (by rw [pow_one]; exact le_max_right (2 : ℝ) (Real.log (c : ℝ)))
  simp only [pow_one, show c - v = u by omega] at harch
  have hW := W_bound_TE_m118 hT hE_ge1 hLR_ge1 hM_ge2
  have hW_nn : 0 ≤ Real.log (P_pref * M + 2) + N_bd + 4 := by
    have : 0 ≤ Real.log (P_pref * M + 2) := Real.log_nonneg (by nlinarith only [hP_ge2, hM_ge2])
    dsimp only [N_bd]; positivity
  have hW3 := pow_le_pow_left₀ hW_nn hW 3
  have hLR3 : (Real.log (L_R + 2)) ^ (3 : ℕ) ≤ 64 * L_R := by
    have h1 := log_cube_le_64_sqrt_m118 hLR_ge1
    have h2 : Real.sqrt L_R ≤ L_R := by
      have hsq : Real.sqrt L_R * Real.sqrt L_R = L_R := Real.mul_self_sqrt (by linarith only [hLR_ge1])
      have hge1 : 1 ≤ Real.sqrt L_R := by rw [Real.le_sqrt (by norm_num) (by linarith only [hLR_ge1])]; norm_num; exact hLR_ge1
      nlinarith only [hsq, hge1]
    linarith only [h1, h2]
  have hE_bd := log_6010_cube_bound_m118 hE_ge1
  have hu_bd := log_4010_cube_bound_m118 huT_ge1
  have hlogM_nn : 0 ≤ Real.log (M + 2) := Real.log_nonneg (by linarith only [hM_ge2])
  calc Real.log (c : ℝ) - Real.log (u : ℝ)
      ≤ 2 * P_pref * (Real.log (P_pref * M + 2) + N_bd + 4) ^ (3 : ℕ) := harch
    _ ≤ 2 * P_pref * (4 * (6010 * E_sub) * (4010 * uT) * Real.log (L_R + 2) * Real.log (M + 2)) ^ (3 : ℕ) :=
        mul_le_mul_of_nonneg_left hW3 (by positivity)
    _ = P_pref * (128 * (6010 * E_sub) ^ (3 : ℕ)) * (4010 * uT) ^ (3 : ℕ) *
          (Real.log (L_R + 2)) ^ (3 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by ring
    _ ≤ P_pref * (128 * (6010 * E_sub) ^ (3 : ℕ)) * (4010 * uT) ^ (3 : ℕ) *
          (64 * L_R) * (Real.log (M + 2)) ^ (3 : ℕ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLR3 (by positivity)) (by positivity)
    _ = P_pref * ((64 * 128 : ℝ) * (6010 * E_sub) ^ (3 : ℕ)) * (4010 * uT) ^ (3 : ℕ) *
          L_R * (Real.log (M + 2)) ^ (3 : ℕ) := by ring
    _ ≤ P_pref * Real.exp (120 * E_sub) * Real.exp (100 * uT) * L_R * (Real.log (M + 2)) ^ (3 : ℕ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith only [hLR_ge1])) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hE_bd (by positivity)) hu_bd (by positivity) (by positivity)
    _ = (Real.exp (6000 * E_sub) * Real.exp (120 * E_sub)) * (Real.exp (4000 * uT) * Real.exp (100 * uT)) *
          (L_R ^ (2 * T + 2) * L_R) * (Real.log (M + 2)) ^ (3 : ℕ) := by dsimp only [P_pref]; ring
    _ = Real.exp (6120 * E_sub) * Real.exp (4100 * uT) * L_R ^ (2 * T + 3) * (Real.log (M + 2)) ^ (3 : ℕ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← pow_succ]
        congr 4 <;> ring

/-- **`(T, e2)`-단일 소인수 $p$-진 상계 (`c_exp_padic_per_prime_TE_subpoly`)**:
    서로소 `x, y, z ≥ 1` (`x + y = z` 또는 `x = y + z` 또는 `y = x + z`),
    `highRadTE T e2 (x * y) ≤ R_rem`, `rad (x * y) ≤ R`, `p ∣ z`, `p ≤ R_rem`이면:
    `v_p(z) * log p ≤ exp(6110 * E_sub(R_rem)) * exp(4100 * T * log(T + 2)) * p * L_R^(2*T + 3) * (log(max 2 (log M_val) + 2))^2`. -/
theorem c_exp_padic_per_prime_TE_subpoly {T e2 x y z R_rem R M_val p : ℕ}
    (hT : 1 ≤ T) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ))
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hhi_le : highRadTE T e2 (x * y) ≤ R_rem) (hp_le_R : p ≤ R_rem) (hrad_le : rad (x * y) ≤ R)
    (hx_le : x ≤ M_val) (hy_le : y ≤ M_val)
    (hrel : x + y = z ∨ x = y + z ∨ y = x + z) (hp_mem : p ∈ z.primeFactors) :
    (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
      Real.exp (6110 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        Real.exp (4100 * ((T : ℝ) * Real.log ((T : ℝ) + 2))) * (p : ℝ) *
        (Real.log ((R : ℝ) + 2)) ^ (2 * T + 3) *
        (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ (2 : ℕ) := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd_z : p ∣ z := Nat.dvd_of_mem_primeFactors hp_mem
  set L := Real.log (R_rem : ℝ)
  set L2 := log2R (R_rem : ℝ)
  set L3 := log3R (R_rem : ℝ)
  set E_sub := L * L3 / L2
  set uT := (T : ℝ) * Real.log ((T : ℝ) + 2)
  set L_R := Real.log ((R : ℝ) + 2)
  set M := max 2 (Real.log (M_val : ℝ))
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := by
    rw [hL2_eq]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) hL3)
    rwa [Real.log_exp] at this
  have hL3_gt1 : 1 < L3 := by
    dsimp only [L3, log3R]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) (le_max_left 3 L2))
    rwa [Real.log_exp] at this
  have hL_div_L2_ge1 : 1 ≤ L / L2 := by
    rw [one_le_div (by linarith only [hL2_gt1])]
    have h1 : L2 ≤ L / 2 := by
      rw [hL2_eq]
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h
      linarith only [h, Real.log_two_lt_d9]
    linarith only [h1, hL3]
  have hLdiv_le_E : L / L2 ≤ E_sub := by
    have h1 := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
    linarith only [h1, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  have hE_ge1 : 1 ≤ E_sub := le_trans hL_div_L2_ge1 hLdiv_le_E
  have hT_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlogT2_ge1 : 1 ≤ Real.log ((T : ℝ) + 2) :=
    le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by linarith only [hT_r]))
  have huT_ge1 : 1 ≤ uT := by dsimp only [uT]; nlinarith only [hT_r, hlogT2_ge1]
  have hR_pos : 1 ≤ R := le_trans (rad_pos _) hrad_le
  have hLR_ge1 : 1 ≤ L_R :=
    le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R + 2)))
  have hM_ge2 : 2 ≤ M := le_max_left 2 _
  set P_pref : ℝ := Real.exp (6000 * E_sub) * Real.exp (4000 * uT) * L_R ^ (2 * T + 2)
  set N_bd : ℝ := 4 * E_sub + 4 * (T : ℝ)
  have hP_ge2 : 2 ≤ P_pref := by
    dsimp only [P_pref]
    have h1 : (2 : ℝ) ≤ Real.exp (6000 * E_sub) := by linarith only [Real.add_one_le_exp (6000 * E_sub), hE_ge1]
    have h2 : (1 : ℝ) ≤ Real.exp (4000 * uT) := Real.one_le_exp (by linarith only [huT_ge1])
    have h3 : (1 : ℝ) ≤ L_R ^ (2 * T + 2) := one_le_pow₀ hLR_ge1
    have h12 : (2 : ℝ) ≤ Real.exp (6000 * E_sub) * Real.exp (4000 * uT) := by nlinarith only [h1, h2]
    nlinarith only [h12, h3]
  have hprops := bundledBasisTE_properties (T := T) (e2 := e2) hx hy hcop_xy
  have hprods := bundledBasisTE_prod_eq (T := T) (e2 := e2) hx hy hcop_xy
  have hpref := c_exp_baker_prefactor_TE_subpoly (T := T) (e2 := e2) hT hx hy hcop_xy hL3 hhi_le hrad_le
  have hcard_le : ((bundledBasisTE T e2 x y).card : ℝ) ≤ N_bd := by
    have h1 : ((bundledBasisTE T e2 x y).card : ℝ) ≤
        ((highPrimesTE T e2 (x * y)).card : ℝ) + 2 * ((T : ℝ) + 1) := by exact_mod_cast hprops.2.2.2.2
    have h2 := card_primeFactors_le_four_log_div_log2_m118 (m := highRadTE T e2 (x * y)) hL3
      (by rwa [rad_highRadTE])
    rw [highRadTE_primeFactors] at h2
    dsimp only [N_bd]
    linarith only [h1, h2, hLdiv_le_E, hT_r, show 4 * L / L2 = 4 * (L / L2) by ring]
  have hS_nd : ∀ q ∈ bundledBasisTE T e2 x y, ¬ p ∣ q := fun q hq hdvd => by
    have hq_dvd_xy : q ∣ x * y := hprops.2.2.1 q hq
    have hp_dvd_xy : p ∣ x * y := dvd_trans hdvd hq_dvd_xy
    have hcop_xy_z : (x * y).Coprime z := Nat.Coprime.mul_left hcop_xz hcop_yz
    exact hp.not_dvd_one (hcop_xy_z ▸ Nat.dvd_gcd hp_dvd_xy hp_dvd_z)
  have hdvd_rel : ((((p : ℤ) ^ z.factorization p) ∣ ((x : ℤ) ^ 1 - (y : ℤ) ^ 1) ∧ x ^ 1 ≠ y ^ 1) ∨
      ((p : ℤ) ^ z.factorization p) ∣ ((x : ℤ) ^ 1 + (y : ℤ) ^ 1)) := by
    have hpow_dvd_z : (p : ℤ) ^ z.factorization p ∣ (z : ℤ) := by exact_mod_cast Nat.ordProj_dvd z p
    rcases hrel with hadd | hsub1 | hsub2
    · right; rw [pow_one, pow_one]; have hz' : (x : ℤ) + (y : ℤ) = (z : ℤ) := by exact_mod_cast hadd
      rw [hz']; exact hpow_dvd_z
    · left; refine ⟨?_, by simp; omega⟩
      rw [pow_one, pow_one]; have hz' : (x : ℤ) - (y : ℤ) = (z : ℤ) := by omega
      rw [hz']; exact hpow_dvd_z
    · left; refine ⟨?_, by simp; omega⟩
      rw [pow_one, pow_one]; have hz' : (x : ℤ) - (y : ℤ) = -(z : ℤ) := by omega
      rw [hz']; exact dvd_neg.mpr hpow_dvd_z
  have hpadic := padic_val_power_sum_diff_of_squarefree_basis
    (S := bundledBasisTE T e2 x y) (v := x) (w := y) (a := 1) (b := 1) (ℓ := p) (V := z.factorization p)
    (ev := bundledExpTE x) (ew := bundledExpTE y) (P_pref := P_pref) (N_bd := N_bd) (H_bd := M)
    hx hy hcop_xy le_rfl le_rfl hp hprops.1 hprops.2.1 hprops.2.2.2.1 hS_nd hprods.1 hprods.2
    hP_ge2 hpref hcard_le (by dsimp only [N_bd]; positivity) hM_ge2
    (by rw [pow_one]; exact le_trans (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hx_le)) (le_max_right 2 _))
    (by rw [pow_one]; exact le_trans (Real.log_le_log (by exact_mod_cast hy) (by exact_mod_cast hy_le)) (le_max_right 2 _))
    hdvd_rel
  -- Bound `log(p * P_pref * M + 2) + N_bd + 4 ≤ L * (4 * (6010 * E_sub) * (4010 * uT) * log(L_R+2) * log(M+2))`!
  have hlogp_le_L : Real.log (p : ℝ) ≤ L :=
    Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hp_le_R)
  have hlog_pPM : Real.log ((p : ℝ) * P_pref * M + 2) ≤ Real.log (p : ℝ) + Real.log (P_pref * M + 2) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have h1 : (p : ℝ) * P_pref * M + 2 ≤ (p : ℝ) * (P_pref * M + 2) := by nlinarith only [hp2]
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_mul (by positivity) (by positivity)] at h2
  have hW0 := W_bound_TE_m118 hT hE_ge1 hLR_ge1 hM_ge2
  set W_rhs : ℝ := 4 * (6010 * E_sub) * (4010 * uT) * Real.log (L_R + 2) * Real.log (M + 2)
  have hW_rhs_ge2 : 2 ≤ W_rhs := by
    dsimp only [W_rhs]
    have h1 : 1 ≤ Real.log (L_R + 2) := le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by linarith only [hLR_ge1]))
    have h2 : 1 ≤ Real.log (M + 2) := le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by linarith only [hM_ge2]))
    have h3 : 1 ≤ 6010 * E_sub := by linarith only [hE_ge1]
    have h4 : 1 ≤ 4010 * uT := by linarith only [huT_ge1]
    have h12 : 1 ≤ (6010 * E_sub) * (4010 * uT) := by nlinarith only [h3, h4]
    have h34 : 1 ≤ Real.log (L_R + 2) * Real.log (M + 2) := by nlinarith only [h1, h2]
    nlinarith only [h12, h34]
  have hsum_le_mul : Real.log ((p : ℝ) * P_pref * M + 2) + N_bd + 4 ≤ L * W_rhs := by
    have h1 : Real.log ((p : ℝ) * P_pref * M + 2) + N_bd + 4 ≤ L + W_rhs := by
      linarith only [hlog_pPM, hlogp_le_L, hW0]
    have h2 : L + W_rhs ≤ L * W_rhs := by nlinarith only [hL3, hW_rhs_ge2]
    exact le_trans h1 h2
  have hWp_nn : 0 ≤ Real.log ((p : ℝ) * P_pref * M + 2) + N_bd + 4 := by
    have hnn : 0 ≤ (p : ℝ) * P_pref * M := by positivity
    have : 0 ≤ Real.log ((p : ℝ) * P_pref * M + 2) := Real.log_nonneg (by linarith only [hnn])
    dsimp only [N_bd]; positivity
  have hWp2 := pow_le_pow_left₀ hWp_nn hsum_le_mul 2
  have hlogp_ge_half : (1 : ℝ) / 2 ≤ Real.log (p : ℝ) := by
    have h1 := Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le : (2 : ℝ) ≤ (p : ℝ))
    linarith only [h1, Real.log_two_gt_d9]
  have h1000_le : 1000 * ((p : ℝ) / Real.log (p : ℝ)) ≤ 2000 * (p : ℝ) := by
    have h1 : (p : ℝ) / Real.log (p : ℝ) ≤ (p : ℝ) / (1 / 2) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg p) (by norm_num) hlogp_ge_half
    linarith only [h1, show (p : ℝ) / (1 / 2) = 2 * (p : ℝ) by ring]
  have hL2_exp : L ^ (2 : ℕ) ≤ Real.exp (2 * E_sub) := by
    have h1 := L_le_exp_E_sub_m118 hL3
    calc L ^ (2 : ℕ) ≤ (Real.exp E_sub) ^ (2 : ℕ) := pow_le_pow_left₀ hL_pos.le h1 2
      _ = Real.exp (2 * E_sub) := by rw [← Real.exp_natCast_mul]; norm_num
  have hLR2 : (Real.log (L_R + 2)) ^ (2 : ℕ) ≤ 16 * L_R := by
    have h1 := log_sq_le_16_rpow_third_m118 hLR_ge1
    have h2 : L_R ^ ((1 : ℝ) / 3) ≤ L_R := by
      conv_rhs => rw [← Real.rpow_one L_R]
      exact Real.rpow_le_rpow_of_exponent_le hLR_ge1 (by norm_num)
    linarith only [h1, h2]
  have hE_bd := log_512k_sq_bound_m118 hE_ge1
  have hu_bd : (4010 * uT) ^ (2 : ℕ) ≤ Real.exp (100 * uT) := by
    have h1 := log_4010_cube_bound_m118 huT_ge1
    have hge1 : 1 ≤ 4010 * uT := by linarith only [huT_ge1]
    have hsq_le : (4010 * uT) ^ (2 : ℕ) ≤ (4010 * uT) ^ (3 : ℕ) := by nlinarith only [hge1]
    exact le_trans hsq_le h1
  have h4_le_4 : (2000 * 16 * 16 : ℝ) ≤ 4 * 512000 := by norm_num
  calc (z.factorization p : ℝ) * Real.log (p : ℝ)
      ≤ 1000 * ((p : ℝ) / Real.log (p : ℝ)) * P_pref * (Real.log ((p : ℝ) * P_pref * M + 2) + N_bd + 4) ^ (2 : ℕ) := hpadic
    _ ≤ (2000 * (p : ℝ)) * P_pref * (L * W_rhs) ^ (2 : ℕ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1000_le (by positivity)) hWp2 (by positivity) (by positivity)
    _ = (p : ℝ) * P_pref * ((2000 * 16 : ℝ) * (6010 * E_sub) ^ (2 : ℕ) * L ^ (2 : ℕ)) *
          (4010 * uT) ^ (2 : ℕ) * (Real.log (L_R + 2)) ^ (2 : ℕ) * (Real.log (M + 2)) ^ (2 : ℕ) := by dsimp only [W_rhs]; ring
    _ ≤ (p : ℝ) * P_pref * ((2000 * 16 : ℝ) * (6010 * E_sub) ^ (2 : ℕ) * Real.exp (2 * E_sub)) *
          (4010 * uT) ^ (2 : ℕ) * (16 * L_R) * (Real.log (M + 2)) ^ (2 : ℕ) := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        refine mul_le_mul ?_ hLR2 (sq_nonneg _) (by positivity)
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left hL2_exp (by positivity)
    _ = (p : ℝ) * P_pref * ((2000 * 16 * 16 : ℝ) * (6010 * E_sub) ^ (2 : ℕ) * Real.exp (2 * E_sub)) *
          (4010 * uT) ^ (2 : ℕ) * L_R * (Real.log (M + 2)) ^ (2 : ℕ) := by ring
    _ ≤ (p : ℝ) * P_pref * ((4 * 512000 : ℝ) * (6010 * E_sub) ^ (2 : ℕ) * Real.exp (2 * E_sub)) *
          (4010 * uT) ^ (2 : ℕ) * L_R * (Real.log (M + 2)) ^ (2 : ℕ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by linarith only [hLR_ge1])) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4_le_4 (sq_nonneg _)) (Real.exp_pos _).le) (by positivity)
    _ ≤ (p : ℝ) * P_pref * Real.exp (110 * E_sub) * Real.exp (100 * uT) * L_R * (Real.log (M + 2)) ^ (2 : ℕ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith only [hLR_ge1])) (sq_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hE_bd (by positivity)) hu_bd (sq_nonneg _) (by positivity)
    _ = (Real.exp (6000 * E_sub) * Real.exp (110 * E_sub)) * (Real.exp (4000 * uT) * Real.exp (100 * uT)) *
          (p : ℝ) * (L_R ^ (2 * T + 2) * L_R) * (Real.log (M + 2)) ^ (2 : ℕ) := by dsimp only [P_pref]; ring
    _ = Real.exp (6110 * E_sub) * Real.exp (4100 * uT) * (p : ℝ) * L_R ^ (2 * T + 3) * (Real.log (M + 2)) ^ (2 : ℕ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← pow_succ]
        congr 5 <;> ring

/-- **`(T, e2)`-평활 고지수 소인수 부분합 상계 (`c_exp_smooth_high_part_TE_subpoly`)**:
    `∑_{p ∈ highPrimesTE T e2 (abc), p ≤ Q} v_p(abc) log p`
    `≤ exp(6120 * E_sub(R_rem)) * exp(4100 * T * log(T + 2)) * Q * L_R^(2*T + 3) * (log(max 2 (log c) + 2))^3`. -/
theorem c_exp_smooth_high_part_TE_subpoly {T e2 a b c R_rem : ℕ} {Q : ℝ}
    (hT : 1 ≤ T) (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ)) (hhi_le : highRadTE T e2 (a * b * c) ≤ R_rem) (hQ : 0 ≤ Q) :
    (∑ p ∈ (highPrimesTE T e2 (a * b * c)).filter (fun p : ℕ => (p : ℝ) ≤ Q),
      ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) ≤
      Real.exp (6120 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        Real.exp (4100 * ((T : ℝ) * Real.log ((T : ℝ) + 2))) * Q *
        (Real.log ((rad (a * b * c) : ℝ) + 2)) ^ (2 * T + 3) *
        (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by
  set R := rad (a * b * c)
  set L := Real.log (R_rem : ℝ)
  set L2 := log2R (R_rem : ℝ)
  set L3 := log3R (R_rem : ℝ)
  set E_sub := L * L3 / L2
  set uT := (T : ℝ) * Real.log ((T : ℝ) + 2)
  set L_R := Real.log ((R : ℝ) + 2)
  set M := max 2 (Real.log (c : ℝ))
  have hc1 : 1 ≤ c := by omega
  have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := by
    rw [hL2_eq]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) hL3)
    rwa [Real.log_exp] at this
  have hL3_gt1 : 1 < L3 := by
    dsimp only [L3, log3R]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) (le_max_left 3 L2))
    rwa [Real.log_exp] at this
  have hL_div_L2_ge1 : 1 ≤ L / L2 := by
    rw [one_le_div (by linarith only [hL2_gt1])]
    have h1 : L2 ≤ L / 2 := by
      rw [hL2_eq]
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h
      linarith only [h, Real.log_two_lt_d9]
    linarith only [h1, hL3]
  have hE_ge1 : 1 ≤ E_sub := by
    have h1 := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
    linarith only [h1, hL_div_L2_ge1, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  have hlogM_ge1 : 1 ≤ Real.log (M + 2) :=
    le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))]))
  have hsq_le_cube : (Real.log (M + 2)) ^ (2 : ℕ) ≤ (Real.log (M + 2)) ^ (3 : ℕ) := by nlinarith only [hlogM_ge1]
  have hper : ∀ p ∈ highPrimesTE T e2 (a * b * c),
      ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
        Real.exp (6110 * E_sub) * Real.exp (4100 * uT) * (p : ℝ) * L_R ^ (2 * T + 3) * (Real.log (M + 2)) ^ (2 : ℕ) := fun p hp_hi => by
    have hp_mem : p ∈ (a * b * c).primeFactors := (Finset.mem_filter.mp hp_hi).1
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_le_R : p ≤ R_rem := le_trans (Nat.le_of_dvd (highRadTE_pos T e2 _) (Finset.dvd_prod_of_mem id hp_hi)) hhi_le
    have hpdvd : p ∣ a * b * c := Nat.dvd_of_mem_primeFactors hp_mem
    rcases hp.dvd_mul.mp hpdvd with hp_ab | hp_c
    · rcases hp.dvd_mul.mp hp_ab with hp_a | hp_b
      · have hp_nb : ¬ p ∣ b := fun h => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_a h)
        have hp_nc : ¬ p ∣ c := fun h => hp.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd hp_a h)
        have hfeq : (a * b * c).factorization p = a.factorization p := by
          rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
          simp [Nat.factorization_eq_zero_of_not_dvd hp_nb, Nat.factorization_eq_zero_of_not_dvd hp_nc]
        rw [hfeq]
        have hhi_cb : highRadTE T e2 (c * b) ≤ R_rem := by
          have h1 := highRadTE_le_mul_of_coprime (T := T) (e2 := e2) (Nat.mul_pos hc1 hb) ha
            (Nat.Coprime.mul_left hcop_ac.symm hcop.symm)
          rw [show (c * b) * a = a * b * c by ring] at h1; exact le_trans h1 hhi_le
        exact c_exp_padic_per_prime_TE_subpoly (T := T) (e2 := e2) (x := c) (y := b) (z := a) (R_rem := R_rem) (R := R) (M_val := c) (p := p)
          hT hc1 hb ha hL3 hcop_bc.symm hcop_ac.symm hcop.symm hhi_cb hp_le_R
          (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono ⟨a, by ring⟩ (by positivity))))
          le_rfl (by omega) (Or.inr (Or.inl (by omega))) (Nat.mem_primeFactors.mpr ⟨hp, hp_a, by omega⟩)
      · have hp_na : ¬ p ∣ a := fun h => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h hp_b)
        have hp_nc : ¬ p ∣ c := fun h => hp.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hp_b h)
        have hfeq : (a * b * c).factorization p = b.factorization p := by
          rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
          simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nc]
        rw [hfeq]
        have hhi_ca : highRadTE T e2 (c * a) ≤ R_rem := by
          have h1 := highRadTE_le_mul_of_coprime (T := T) (e2 := e2) (Nat.mul_pos hc1 ha) hb
            (Nat.Coprime.mul_left hcop_bc.symm hcop)
          rw [show (c * a) * b = a * b * c by ring] at h1; exact le_trans h1 hhi_le
        exact c_exp_padic_per_prime_TE_subpoly (T := T) (e2 := e2) (x := c) (y := a) (z := b) (R_rem := R_rem) (R := R) (M_val := c) (p := p)
          hT hc1 ha hb hL3 hcop_ac.symm hcop_bc.symm hcop hhi_ca hp_le_R
          (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono ⟨b, by ring⟩ (by positivity))))
          le_rfl (by omega) (Or.inr (Or.inl (by omega))) (Nat.mem_primeFactors.mpr ⟨hp, hp_b, by omega⟩)
    · have hp_na : ¬ p ∣ a := fun h => hp.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hp_c)
      have hp_nb : ¬ p ∣ b := fun h => hp.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hp_c)
      have hfeq : (a * b * c).factorization p = c.factorization p := by
        rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nb]
      rw [hfeq]
      have hhi_ab : highRadTE T e2 (a * b) ≤ R_rem :=
        le_trans (highRadTE_le_mul_of_coprime (T := T) (e2 := e2) (Nat.mul_pos ha hb) hc1 (Nat.Coprime.mul_left hcop_ac hcop_bc)) hhi_le
      exact c_exp_padic_per_prime_TE_subpoly (T := T) (e2 := e2) (x := a) (y := b) (z := c) (R_rem := R_rem) (R := R) (M_val := c) (p := p)
        hT ha hb hc1 hL3 hcop hcop_ac hcop_bc hhi_ab hp_le_R
        (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono ⟨c, by ring⟩ (by positivity))))
        (by omega) (by omega) (Or.inl habc) (Nat.mem_primeFactors.mpr ⟨hp, hp_c, by omega⟩)
  set S_sm := (highPrimesTE T e2 (a * b * c)).filter (fun p : ℕ => (p : ℝ) ≤ Q)
  have hcard_le : (S_sm.card : ℝ) ≤ 4 * E_sub := by
    have h1 : S_sm.card ≤ (highPrimesTE T e2 (a * b * c)).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 := card_primeFactors_le_four_log_div_log2_m118 (m := highRadTE T e2 (a * b * c)) hL3 (by rwa [rad_highRadTE])
    rw [highRadTE_primeFactors] at h2
    have h3 : 4 * L / L2 ≤ 4 * E_sub := by
      have := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ 4 * L / L2 by positivity)
      linarith only [this, show 4 * L / L2 * L3 = 4 * E_sub by dsimp only [E_sub]; ring]
    exact le_trans (by exact_mod_cast h1) (le_trans h2 h3)
  have h4E_le : 4 * E_sub ≤ Real.exp (10 * E_sub) := by
    have := Real.add_one_le_exp (10 * E_sub); linarith only [this, hE_ge1]
  have hLR_nn : 0 ≤ L_R := Real.log_nonneg (by exact_mod_cast (by have := rad_pos (a * b * c); omega : 1 ≤ R + 2))
  calc ∑ p ∈ S_sm, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)
      ≤ ∑ _p ∈ S_sm, (Real.exp (6110 * E_sub) * Real.exp (4100 * uT) * Q * L_R ^ (2 * T + 3) * (Real.log (M + 2)) ^ (3 : ℕ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have h1 := hper p (Finset.mem_filter.mp hp).1
        have hpQ : (p : ℝ) ≤ Q := (Finset.mem_filter.mp hp).2
        have h2a : Real.exp (6110 * E_sub) * Real.exp (4100 * uT) * (p : ℝ) ≤
            Real.exp (6110 * E_sub) * Real.exp (4100 * uT) * Q :=
          mul_le_mul_of_nonneg_left hpQ (by positivity)
        have h2b : Real.exp (6110 * E_sub) * Real.exp (4100 * uT) * (p : ℝ) * L_R ^ (2 * T + 3) ≤
            Real.exp (6110 * E_sub) * Real.exp (4100 * uT) * Q * L_R ^ (2 * T + 3) :=
          mul_le_mul_of_nonneg_right h2a (by positivity)
        have h2 := mul_le_mul h2b hsq_le_cube (sq_nonneg _) (by positivity)
        exact le_trans h1 h2
    _ = (S_sm.card : ℝ) * (Real.exp (6110 * E_sub) * Real.exp (4100 * uT) * Q * L_R ^ (2 * T + 3) * (Real.log (M + 2)) ^ (3 : ℕ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (10 * E_sub) * (Real.exp (6110 * E_sub) * Real.exp (4100 * uT) * Q * L_R ^ (2 * T + 3) * (Real.log (M + 2)) ^ (3 : ℕ)) :=
        mul_le_mul_of_nonneg_right (le_trans hcard_le h4E_le) (by positivity)
    _ = (Real.exp (10 * E_sub) * Real.exp (6110 * E_sub)) * Real.exp (4100 * uT) * Q * L_R ^ (2 * T + 3) * (Real.log (M + 2)) ^ (3 : ℕ) := by ring
    _ = Real.exp (6120 * E_sub) * Real.exp (4100 * uT) * Q * L_R ^ (2 * T + 3) * (Real.log (M + 2)) ^ (3 : ℕ) := by
        rw [← Real.exp_add]; congr 5; ring

/-- **`(T, e2)`-짝수준위 전체 합 상계 (`c_exp_even_level_sum_TE_subpoly`)**:
    서로소 `a + b = c`에서 `2 ∣ a * b * c`는 항등적으로 성립하며, `e2 := (a * b * c).factorization 2`라 할 때
    `v_p(abc) = e2`인 **모든** 소인수 전체의 기여 합이 2-진 Matveev 단 한 번으로 제압된다:
    `∑_{p ∈ primeFactors(abc), v_p = e2} v_p(abc) log p`
    `≤ exp(6120 * E_sub(R_rem)) * exp(4100 * T * log(T + 2)) * L_R^(2*T + 4) * (log(max 2 (log c) + 2))^3`! -/
theorem c_exp_even_level_sum_TE_subpoly {T a b c R_rem : ℕ}
    (hT : 1 ≤ T) (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ))
    (hhi_le : highRadTE T ((a * b * c).factorization 2) (a * b * c) ≤ R_rem) :
    let e2 := (a * b * c).factorization 2
    (∑ p ∈ (a * b * c).primeFactors.filter (fun p => (a * b * c).factorization p = e2),
      ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) ≤
      Real.exp (6120 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        Real.exp (4100 * ((T : ℝ) * Real.log ((T : ℝ) + 2))) *
        (Real.log ((rad (a * b * c) : ℝ) + 2)) ^ (2 * T + 4) *
        (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by
  intro e2
  set R := rad (a * b * c)
  set L := Real.log (R_rem : ℝ)
  set L2 := log2R (R_rem : ℝ)
  set L3 := log3R (R_rem : ℝ)
  set E_sub := L * L3 / L2
  set uT := (T : ℝ) * Real.log ((T : ℝ) + 2)
  set L_R := Real.log ((R : ℝ) + 2)
  set M := max 2 (Real.log (c : ℝ))
  have hc1 : 1 ≤ c := by omega
  have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have h2_dvd_abc : 2 ∣ a * b * c := by
    by_cases ha2 : 2 ∣ a
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha2 b) c
    · by_cases hb2 : 2 ∣ b
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb2 a) c
      · exact dvd_mul_of_dvd_right (by omega : 2 ∣ c) (a * b)
  have h2_le_R : 2 ≤ R_rem := by
    have hR_ge_e3 : Real.exp 3 ≤ (R_rem : ℝ) := by
      have hpos : (0 : ℝ) < (R_rem : ℝ) := by
        by_contra h0; push Not at h0
        have hzero : R_rem = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg R_rem)
        dsimp only [L] at hL3
        rw [hzero, Nat.cast_zero, Real.log_zero] at hL3; linarith
      calc Real.exp 3 ≤ Real.exp L := Real.exp_le_exp.mpr hL3
        _ = (R_rem : ℝ) := Real.exp_log hpos
    have he3 : (2 : ℝ) ≤ Real.exp 3 := by linarith only [Real.add_one_le_exp (3 : ℝ)]
    exact_mod_cast le_trans he3 hR_ge_e3
  -- Bound `e2 * log 2` via `c_exp_padic_per_prime_TE_subpoly` at `p = 2`!
  have he2_log2 : (e2 : ℝ) * Real.log (2 : ℝ) ≤
      Real.exp (6110 * E_sub) * Real.exp (4100 * uT) * (2 : ℝ) * L_R ^ (2 * T + 3) * (Real.log (M + 2)) ^ (2 : ℕ) := by
    have h2p : Nat.Prime 2 := Nat.prime_two
    rcases h2p.dvd_mul.mp h2_dvd_abc with h2_ab | h2_c
    · rcases h2p.dvd_mul.mp h2_ab with h2_a | h2_b
      · have hnb : ¬ 2 ∣ b := fun h => h2p.not_dvd_one (hcop ▸ Nat.dvd_gcd h2_a h)
        have hnc : ¬ 2 ∣ c := fun h => h2p.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h2_a h)
        have hfeq : e2 = a.factorization 2 := by
          dsimp only [e2]
          rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
          simp [Nat.factorization_eq_zero_of_not_dvd hnb, Nat.factorization_eq_zero_of_not_dvd hnc]
        rw [hfeq]
        have hhi_cb : highRadTE T e2 (c * b) ≤ R_rem := by
          have h1 := highRadTE_le_mul_of_coprime (T := T) (e2 := e2) (Nat.mul_pos hc1 hb) ha
            (Nat.Coprime.mul_left hcop_ac.symm hcop.symm)
          rw [show (c * b) * a = a * b * c by ring] at h1; exact le_trans h1 hhi_le
        exact c_exp_padic_per_prime_TE_subpoly (T := T) (e2 := e2) (x := c) (y := b) (z := a) (R_rem := R_rem) (R := R) (M_val := c) (p := 2)
          hT hc1 hb ha hL3 hcop_bc.symm hcop_ac.symm hcop.symm hhi_cb h2_le_R
          (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono ⟨a, by ring⟩ (by positivity))))
          le_rfl (by omega) (Or.inr (Or.inl (by omega))) (Nat.mem_primeFactors.mpr ⟨h2p, h2_a, by omega⟩)
      · have hna : ¬ 2 ∣ a := fun h => h2p.not_dvd_one (hcop ▸ Nat.dvd_gcd h h2_b)
        have hnc : ¬ 2 ∣ c := fun h => h2p.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h2_b h)
        have hfeq : e2 = b.factorization 2 := by
          dsimp only [e2]
          rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
          simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnc]
        rw [hfeq]
        have hhi_ca : highRadTE T e2 (c * a) ≤ R_rem := by
          have h1 := highRadTE_le_mul_of_coprime (T := T) (e2 := e2) (Nat.mul_pos hc1 ha) hb
            (Nat.Coprime.mul_left hcop_bc.symm hcop)
          rw [show (c * a) * b = a * b * c by ring] at h1; exact le_trans h1 hhi_le
        exact c_exp_padic_per_prime_TE_subpoly (T := T) (e2 := e2) (x := c) (y := a) (z := b) (R_rem := R_rem) (R := R) (M_val := c) (p := 2)
          hT hc1 ha hb hL3 hcop_ac.symm hcop_bc.symm hcop hhi_ca h2_le_R
          (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono ⟨b, by ring⟩ (by positivity))))
          le_rfl (by omega) (Or.inr (Or.inl (by omega))) (Nat.mem_primeFactors.mpr ⟨h2p, h2_b, by omega⟩)
    · have hna : ¬ 2 ∣ a := fun h => h2p.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h h2_c)
      have hnb : ¬ 2 ∣ b := fun h => h2p.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h h2_c)
      have hfeq : e2 = c.factorization 2 := by
        dsimp only [e2]
        rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnb]
      rw [hfeq]
      have hhi_ab : highRadTE T e2 (a * b) ≤ R_rem :=
        le_trans (highRadTE_le_mul_of_coprime (T := T) (e2 := e2) (Nat.mul_pos ha hb) hc1 (Nat.Coprime.mul_left hcop_ac hcop_bc)) hhi_le
      exact c_exp_padic_per_prime_TE_subpoly (T := T) (e2 := e2) (x := a) (y := b) (z := c) (R_rem := R_rem) (R := R) (M_val := c) (p := 2)
        hT ha hb hc1 hL3 hcop hcop_ac hcop_bc hhi_ab h2_le_R
        (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono ⟨c, by ring⟩ (by positivity))))
        (by omega) (by omega) (Or.inl habc) (Nat.mem_primeFactors.mpr ⟨h2p, h2_c, by omega⟩)
  -- Since `log 2 ≥ 1/2`, `e2 ≤ 4 * exp(6110*E_sub) * exp(4100*uT) * L_R^(2*T+3) * (log(M+2))^2`,
  -- and `∑_{v_p = e2} log p ≤ log R ≤ L_R`!
  have hE_ge1 : 1 ≤ E_sub := by
    have hL_pos : 0 < L := by linarith only [hL3]
    have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
    have hL2_gt1 : 1 < L2 := by
      rw [hL2_eq]
      have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) hL3)
      rwa [Real.log_exp] at this
    have hL3_gt1 : 1 < L3 := by
      dsimp only [L3, log3R]
      have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) (le_max_left 3 L2))
      rwa [Real.log_exp] at this
    have h1 : 1 ≤ L / L2 := by
      rw [one_le_div (by linarith only [hL2_gt1])]
      have h2 : L2 ≤ L / 2 := by
        rw [hL2_eq]
        have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 2))
        rw [Real.log_div hL_pos.ne' (by norm_num)] at h
        linarith only [h, Real.log_two_lt_d9]
      linarith only [h2, hL3]
    have h3 := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
    linarith only [h1, h3, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have he2_le : (e2 : ℝ) ≤ Real.exp (6120 * E_sub) * Real.exp (4100 * uT) * L_R ^ (2 * T + 3) * (Real.log (M + 2)) ^ (3 : ℕ) := by
    have h1 : (e2 : ℝ) * (1 / 2) ≤ (e2 : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg e2)
    have h4_le : (4 : ℝ) ≤ Real.exp (10 * E_sub) := by linarith only [Real.add_one_le_exp (10 * E_sub), hE_ge1]
    have hlogM_ge1 : 1 ≤ Real.log (M + 2) :=
      le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))]))
    have hsq_le_cube : (Real.log (M + 2)) ^ (2 : ℕ) ≤ (Real.log (M + 2)) ^ (3 : ℕ) := by nlinarith only [hlogM_ge1]
    have hLR_nn : 0 ≤ L_R := Real.log_nonneg (by exact_mod_cast (by have := rad_pos (a * b * c); omega : 1 ≤ R + 2))
    calc (e2 : ℝ) = 2 * ((e2 : ℝ) * (1 / 2)) := by ring
      _ ≤ 2 * (Real.exp (6110 * E_sub) * Real.exp (4100 * uT) * 2 * L_R ^ (2 * T + 3) * (Real.log (M + 2)) ^ (2 : ℕ)) := by
          linarith only [h1, he2_log2]
      _ = 4 * Real.exp (6110 * E_sub) * Real.exp (4100 * uT) * L_R ^ (2 * T + 3) * (Real.log (M + 2)) ^ (2 : ℕ) := by ring
      _ ≤ Real.exp (10 * E_sub) * Real.exp (6110 * E_sub) * Real.exp (4100 * uT) * L_R ^ (2 * T + 3) * (Real.log (M + 2)) ^ (3 : ℕ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4_le (Real.exp_pos _).le) (Real.exp_pos _).le) (by positivity))
            hsq_le_cube (sq_nonneg _) (by positivity)
      _ = Real.exp (6120 * E_sub) * Real.exp (4100 * uT) * L_R ^ (2 * T + 3) * (Real.log (M + 2)) ^ (3 : ℕ) := by
          rw [← Real.exp_add]; congr 4; ring
  set S_ev := (a * b * c).primeFactors.filter (fun p => (a * b * c).factorization p = e2)
  have hsum_log_le : ∑ p ∈ S_ev, Real.log (p : ℝ) ≤ L_R := by
    rw [← Real.log_prod (fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne')]
    have hprod_le : ∏ p ∈ S_ev, p ≤ R :=
      Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
    exact Real.log_le_log (Finset.prod_pos fun p hp =>
      Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
      (by rw [← Nat.cast_prod]; exact_mod_cast (by omega : ∏ p ∈ S_ev, p ≤ R + 2))
  have hsum_eq : ∑ p ∈ S_ev, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) =
      (e2 : ℝ) * ∑ p ∈ S_ev, Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  have hsum_nn : 0 ≤ ∑ p ∈ S_ev, Real.log (p : ℝ) :=
    Finset.sum_nonneg fun p hp =>
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le)
  have hLR_nn : 0 ≤ L_R := Real.log_nonneg (by exact_mod_cast (by have := rad_pos (a * b * c); omega : 1 ≤ R + 2))
  have hlogM_nn : 0 ≤ Real.log (M + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
  calc ∑ p ∈ S_ev, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)
      = (e2 : ℝ) * ∑ p ∈ S_ev, Real.log (p : ℝ) := hsum_eq
    _ ≤ (Real.exp (6120 * E_sub) * Real.exp (4100 * uT) * L_R ^ (2 * T + 3) * (Real.log (M + 2)) ^ (3 : ℕ)) * L_R :=
        mul_le_mul he2_le hsum_log_le hsum_nn (by positivity)
    _ = Real.exp (6120 * E_sub) * Real.exp (4100 * uT) * (L_R ^ (2 * T + 3) * L_R) * (Real.log (M + 2)) ^ (3 : ℕ) := by ring
    _ = Real.exp (6120 * E_sub) * Real.exp (4100 * uT) * L_R ^ (2 * T + 4) * (Real.log (M + 2)) ^ (3 : ℕ) := by
        rw [← pow_succ]

/-- **정리 118.1 (`unconditional_polylog_abc_of_bounded_threshold_evenExcluded_radical`)**:
    임의의 상수 $R_0 \ge 1$에 대해 양의 상수 $K(R_0) > 0$가 존재하여,
    **모든** $T \ge 1$과 $R_{>T, \ne e_2}(abc) \le R_0$인 **모든** 서로소 $a + b = c$에서:
    $$\log c \le K(R_0) \cdot \exp(4200 \cdot T \log(T + 2)) \cdot (\log(\operatorname{rad}(abc) + 2))^{2 T + 5}.$$ -/
theorem unconditional_polylog_abc_of_bounded_threshold_evenExcluded_radical (R0 : ℕ) :
    ∃ K0 : ℝ, 0 < K0 ∧
      ∀ (T a b c : ℕ), 1 ≤ T → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        highRadTE T ((a * b * c).factorization 2) (a * b * c) ≤ R0 →
        Real.log (c : ℝ) ≤
          K0 * Real.exp (4200 * ((T : ℝ) * Real.log ((T : ℝ) + 2))) *
            (Real.log ((rad (a * b * c) : ℝ) + 2)) ^ (2 * T + 5) := by
  set R_cap : ℕ := max 30 R0
  have hL3 : 3 ≤ Real.log (R_cap : ℝ) := by
    have he3 : Real.exp 3 ≤ (30 : ℝ) := by
      have h1 : Real.exp 1 ≤ 2.8 := by linarith only [Real.exp_one_lt_d9]
      calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ (2.8 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 3
        _ ≤ 30 := by norm_num
    have hle : Real.exp 3 ≤ (R_cap : ℝ) := le_trans he3 (by exact_mod_cast le_max_left 30 R0)
    have := Real.log_le_log (Real.exp_pos 3) hle; rwa [Real.log_exp] at this
  set E0 : ℝ := Real.log (R_cap : ℝ) * log3R (R_cap : ℝ) / log2R (R_cap : ℝ)
  set C0 : ℝ := 3 * Real.exp (6120 * E0) * (R_cap : ℝ)
  have hC0_ge2 : 2 ≤ C0 := by
    dsimp only [C0]
    have hE0_nn : 0 ≤ E0 := by
      dsimp only [E0]
      have hL2p : 0 < log2R (R_cap : ℝ) := by
        dsimp only [log2R]; exact Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left 3 _))
      have hL3p : 0 < log3R (R_cap : ℝ) := by
        dsimp only [log3R]; exact Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left 3 _))
      positivity
    have h1 : (1 : ℝ) ≤ Real.exp (6120 * E0) := Real.one_le_exp (by linarith)
    have h2 : (30 : ℝ) ≤ (R_cap : ℝ) := by exact_mod_cast le_max_left 30 R0
    nlinarith only [h1, h2]
  have hlog2C0_ge1 : 1 ≤ Real.log (2 * C0) :=
    le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by linarith only [hC0_ge2]))
  set K0 : ℝ := max 2 (8000 * 27 * 64 * C0 * (Real.log (2 * C0)) ^ (3 : ℕ))
  refine ⟨K0, lt_of_lt_of_le (by norm_num) (le_max_left 2 _), ?_⟩
  intro T a b c hT ha hb hcop habc hhi_R0
  set R := rad (a * b * c)
  set L_R := Real.log ((R : ℝ) + 2)
  set uT := (T : ℝ) * Real.log ((T : ℝ) + 2)
  set e2 := (a * b * c).factorization 2
  have hc1 : 1 ≤ c := by omega
  have hT_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlogT2_ge1 : 1 ≤ Real.log ((T : ℝ) + 2) :=
    le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by linarith only [hT_r]))
  have huT_ge1 : 1 ≤ uT := by dsimp only [uT]; nlinarith only [hT_r, hlogT2_ge1]
  have hT_le_uT : (T : ℝ) ≤ uT := by dsimp only [uT]; nlinarith only [hT_r, hlogT2_ge1]
  have hLR_ge1 : 1 ≤ L_R :=
    le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by exact_mod_cast (by have := rad_pos (a * b * c); omega : 3 ≤ R + 2)))
  have hhi_cap : highRadTE T e2 (a * b * c) ≤ R_cap := le_trans hhi_R0 (le_max_right 30 R0)
  by_cases hlogc2 : Real.log (c : ℝ) ≤ 2
  · have hK0_2 : (2 : ℝ) ≤ K0 := le_max_left 2 _
    have hexp1 : (1 : ℝ) ≤ Real.exp (4200 * uT) := Real.one_le_exp (by linarith only [huT_ge1])
    have hLRp1 : (1 : ℝ) ≤ L_R ^ (2 * T + 5) := one_le_pow₀ hLR_ge1
    have h12 : (2 : ℝ) ≤ K0 * Real.exp (4200 * uT) := by nlinarith only [hK0_2, hexp1]
    nlinarith only [hlogc2, h12, hLRp1]
  push Not at hlogc2
  set H : ℝ := Real.log (c : ℝ)
  have hmax_eq : max 2 H = H := max_eq_right hlogc2.le
  have hlogH_ge1 : 1 ≤ Real.log (H + 2) :=
    le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by linarith only [hlogc2]))
  -- Split `log(a*b*c)` into: (1) `v_p ≤ T`, (2) `v_p = e2`, (3) `highPrimesTE T e2 (abc)`!
  set S_lo := (a * b * c).primeFactors.filter (fun p => (a * b * c).factorization p ≤ T)
  set S_ev := (a * b * c).primeFactors.filter (fun p => (a * b * c).factorization p = e2)
  set S_hi := highPrimesTE T e2 (a * b * c)
  have hlog_abc_le : Real.log ((a * b * c : ℕ) : ℝ) ≤
      (∑ p ∈ S_lo, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ S_ev, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ S_hi, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) := by
    rw [log_eq_sum_factorization_mul_log (Nat.mul_pos (Nat.mul_pos ha hb) hc1)]
    set S_ev' := (a * b * c).primeFactors.filter (fun p => T < (a * b * c).factorization p ∧ (a * b * c).factorization p = e2)
    have hdisj1 : Disjoint S_lo S_ev' := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
    have hdisj2 : Disjoint (S_lo ∪ S_ev') S_hi := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_union.mp h1 with h | h
      · have := (Finset.mem_filter.mp h).2; have := (Finset.mem_filter.mp h2).2.1; omega
      · have := (Finset.mem_filter.mp h).2.2; have := (Finset.mem_filter.mp h2).2.2; exact this ‹_›
    have heq_u : (a * b * c).primeFactors = (S_lo ∪ S_ev') ∪ S_hi := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, S_lo, S_ev', S_hi, highPrimesTE]
      constructor
      · intro hp
        by_cases h1 : (a * b * c).factorization p ≤ T
        · exact Or.inl (Or.inl ⟨hp, h1⟩)
        · by_cases h2 : (a * b * c).factorization p = e2
          · exact Or.inl (Or.inr ⟨hp, by omega, h2⟩)
          · exact Or.inr ⟨hp, by omega, h2⟩
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    have hsub_ev : S_ev' ⊆ S_ev := fun p hp =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.2⟩
    have hsum_ev_le : ∑ p ∈ S_ev', ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
        ∑ p ∈ S_ev, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_ev fun p hp _ =>
        mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le))
    rw [heq_u, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    linarith only [hsum_ev_le]
  -- Bound (1): `S_lo ≤ T * L_R`
  have hSlo_le : ∑ p ∈ S_lo, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤ (T : ℝ) * L_R := by
    have h1 : ∑ p ∈ S_lo, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
        ∑ p ∈ S_lo, (T : ℝ) * Real.log (p : ℝ) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.mp hp).2)
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le))
    rw [← Finset.mul_sum] at h1
    have hsum_log : ∑ p ∈ S_lo, Real.log (p : ℝ) ≤ L_R := by
      rw [← Real.log_prod (fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne')]
      have hprod_le : ∏ p ∈ S_lo, p ≤ R :=
        Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
      exact Real.log_le_log (Finset.prod_pos fun p hp =>
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
        (by rw [← Nat.cast_prod]; exact_mod_cast (by omega : ∏ p ∈ S_lo, p ≤ R + 2))
    exact le_trans h1 (mul_le_mul_of_nonneg_left hsum_log (Nat.cast_nonneg T))
  -- Bound (2): `S_ev` via `c_exp_even_level_sum_TE_subpoly`
  have hSev_le := c_exp_even_level_sum_TE_subpoly hT ha hb hcop habc hL3 hhi_cap
  dsimp only at hSev_le; rw [hmax_eq] at hSev_le
  -- Bound (3): `S_hi` via `c_exp_smooth_high_part_TE_subpoly` with `Q = R_cap`
  have hShi_le := c_exp_smooth_high_part_TE_subpoly (Q := (R_cap : ℝ)) hT ha hb hcop habc hL3 hhi_cap (Nat.cast_nonneg R_cap)
  have hfilt : S_hi.filter (fun p : ℕ => (p : ℝ) ≤ (R_cap : ℝ)) = S_hi :=
    Finset.filter_true_of_mem fun p hp => by
      exact_mod_cast le_trans (Nat.le_of_dvd (highRadTE_pos T e2 _) (Finset.dvd_prod_of_mem id hp)) hhi_cap
  rw [hfilt, hmax_eq] at hShi_le
  -- Combine all 3 into `H ≤ A * (log(H + 2))^3` where `A := C0 * exp(4100 * uT) * L_R^(2*T + 4)`!
  set M_ev : ℝ := Real.exp (4100 * uT) * L_R ^ (2 * T + 4)
  set A : ℝ := C0 * M_ev
  have hMev_ge2 : 2 ≤ M_ev := by
    dsimp only [M_ev]
    have h1 : (2 : ℝ) ≤ Real.exp (4100 * uT) := by linarith only [Real.add_one_le_exp (4100 * uT), huT_ge1]
    have h2 : (1 : ℝ) ≤ L_R ^ (2 * T + 4) := one_le_pow₀ hLR_ge1
    nlinarith only [h1, h2]
  have hA_ge2 : 2 ≤ A := by dsimp only [A]; nlinarith only [hC0_ge2, hMev_ge2]
  have hH_le_abc : H ≤ Real.log ((a * b * c : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hc1) (by exact_mod_cast Nat.le_mul_of_pos_left c (Nat.mul_pos ha hb))
  have h1_term : (T : ℝ) * L_R ≤ Real.exp (6120 * E0) * (R_cap : ℝ) * M_ev * (Real.log (H + 2)) ^ (3 : ℕ) := by
    have hT_le_exp : (T : ℝ) ≤ Real.exp (4100 * uT) := by
      have := Real.add_one_le_exp (4100 * uT); linarith only [this, hT_le_uT, huT_ge1]
    have hLR_le_pow : L_R ≤ L_R ^ (2 * T + 4) := le_self_pow₀ hLR_ge1 (by omega)
    have hTL_le_Mev : (T : ℝ) * L_R ≤ M_ev := mul_le_mul hT_le_exp hLR_le_pow (by linarith only [hLR_ge1]) (Real.exp_pos _).le
    have hRcap1 : (1 : ℝ) ≤ Real.exp (6120 * E0) * (R_cap : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.exp (6120 * E0) := by
        dsimp only [E0]
        exact Real.one_le_exp (by
          have hL2p : 0 < log2R (R_cap : ℝ) := by dsimp only [log2R]; exact Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left 3 _))
          have hL3p : 0 < log3R (R_cap : ℝ) := by dsimp only [log3R]; exact Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left 3 _))
          positivity)
      have h2 : (1 : ℝ) ≤ (R_cap : ℝ) := by exact_mod_cast le_trans (by omega : 1 ≤ 30) (le_max_left 30 R0)
      nlinarith only [h1, h2]
    have hH3 : (1 : ℝ) ≤ (Real.log (H + 2)) ^ (3 : ℕ) := one_le_pow₀ hlogH_ge1
    have hstep1 : M_ev ≤ Real.exp (6120 * E0) * (R_cap : ℝ) * M_ev := le_mul_of_one_le_left (by linarith only [hMev_ge2]) hRcap1
    have hstep2 : Real.exp (6120 * E0) * (R_cap : ℝ) * M_ev ≤ Real.exp (6120 * E0) * (R_cap : ℝ) * M_ev * (Real.log (H + 2)) ^ (3 : ℕ) :=
      le_mul_of_one_le_right (by linarith only [hstep1, hMev_ge2]) hH3
    exact le_trans hTL_le_Mev (le_trans hstep1 hstep2)
  have h2_term : Real.exp (6120 * E0) * Real.exp (4100 * uT) * L_R ^ (2 * T + 4) * (Real.log (H + 2)) ^ (3 : ℕ) ≤
      Real.exp (6120 * E0) * (R_cap : ℝ) * M_ev * (Real.log (H + 2)) ^ (3 : ℕ) := by
    have hR1 : (1 : ℝ) ≤ (R_cap : ℝ) := by exact_mod_cast le_trans (by omega : 1 ≤ 30) (le_max_left 30 R0)
    have h1 : Real.exp (6120 * E0) ≤ Real.exp (6120 * E0) * (R_cap : ℝ) := le_mul_of_one_le_right (Real.exp_pos _).le hR1
    dsimp only [M_ev]
    calc Real.exp (6120 * E0) * Real.exp (4100 * uT) * L_R ^ (2 * T + 4) * (Real.log (H + 2)) ^ (3 : ℕ)
        = Real.exp (6120 * E0) * (Real.exp (4100 * uT) * L_R ^ (2 * T + 4) * (Real.log (H + 2)) ^ (3 : ℕ)) := by ring
      _ ≤ (Real.exp (6120 * E0) * (R_cap : ℝ)) * (Real.exp (4100 * uT) * L_R ^ (2 * T + 4) * (Real.log (H + 2)) ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Real.exp (6120 * E0) * (R_cap : ℝ) * (Real.exp (4100 * uT) * L_R ^ (2 * T + 4)) * (Real.log (H + 2)) ^ (3 : ℕ) := by ring
  have h3_term : Real.exp (6120 * E0) * Real.exp (4100 * uT) * (R_cap : ℝ) * L_R ^ (2 * T + 3) * (Real.log (H + 2)) ^ (3 : ℕ) ≤
      Real.exp (6120 * E0) * (R_cap : ℝ) * M_ev * (Real.log (H + 2)) ^ (3 : ℕ) := by
    have hpow_le : L_R ^ (2 * T + 3) ≤ L_R ^ (2 * T + 4) := pow_le_pow_right₀ hLR_ge1 (by omega)
    dsimp only [M_ev]
    calc _ = Real.exp (6120 * E0) * (R_cap : ℝ) * Real.exp (4100 * uT) * L_R ^ (2 * T + 3) * (Real.log (H + 2)) ^ (3 : ℕ) := by ring
      _ ≤ Real.exp (6120 * E0) * (R_cap : ℝ) * Real.exp (4100 * uT) * L_R ^ (2 * T + 4) * (Real.log (H + 2)) ^ (3 : ℕ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity)
      _ = Real.exp (6120 * E0) * (R_cap : ℝ) * (Real.exp (4100 * uT) * L_R ^ (2 * T + 4)) * (Real.log (H + 2)) ^ (3 : ℕ) := by ring
  have hH_rec : H ≤ A * (Real.log (H + 2)) ^ (3 : ℕ) := by
    have hsum3 : H ≤ 3 * (Real.exp (6120 * E0) * (R_cap : ℝ) * M_ev * (Real.log (H + 2)) ^ (3 : ℕ)) := by
      linarith only [hH_le_abc, hlog_abc_le, hSlo_le, hSev_le, hShi_le, h1_term, h2_term, h3_term]
    dsimp only [A, C0]; linarith only [hsum3]
  have hboot := bootstrap_log_cube_m117 (by linarith only [hlogc2] : 0 ≤ H) hA_ge2 hH_rec
  -- Bound `(log(A + 2))^3` cleanly!
  have hlogA_le : Real.log (A + 2) ≤ 3 * Real.log (2 * C0) * (4100 * uT) * Real.log (L_R + 2) := by
    have hA2 : A + 2 ≤ 2 * C0 * M_ev := by dsimp only [A]; nlinarith only [hC0_ge2, hMev_ge2]
    have h1 := Real.log_le_log (by positivity) hA2
    rw [Real.log_mul (by positivity) (by linarith only [hMev_ge2])] at h1
    have hlogMev : Real.log M_ev = 4100 * uT + (2 * (T : ℝ) + 4) * Real.log L_R := by
      dsimp only [M_ev]
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
      push_cast; ring
    rw [hlogMev] at h1
    have hlogLR_ge1 : 1 ≤ Real.log (L_R + 2) :=
      le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by linarith only [hLR_ge1]))
    have hlogLR_mono : Real.log L_R ≤ Real.log (L_R + 2) := Real.log_le_log (by linarith only [hLR_ge1]) (by linarith)
    have h2T4 : (2 * (T : ℝ) + 4) * Real.log L_R ≤ (4100 * uT) * Real.log (L_R + 2) :=
      mul_le_mul (by linarith only [hT_le_uT, huT_ge1]) hlogLR_mono (Real.log_nonneg hLR_ge1) (by linarith only [huT_ge1])
    have ha : 1 ≤ Real.log (2 * C0) := hlog2C0_ge1
    have hb : 1 ≤ 4100 * uT := by linarith only [huT_ge1]
    have hc : 1 ≤ Real.log (L_R + 2) := hlogLR_ge1
    have hp1 : Real.log (2 * C0) ≤ Real.log (2 * C0) * (4100 * uT) * Real.log (L_R + 2) := by
      have hbc : 1 ≤ (4100 * uT) * Real.log (L_R + 2) := by nlinarith only [hb, hc]
      nlinarith only [ha, hbc]
    have hp2 : 4100 * uT ≤ Real.log (2 * C0) * (4100 * uT) * Real.log (L_R + 2) := by
      have hac : 1 ≤ Real.log (2 * C0) * Real.log (L_R + 2) := by nlinarith only [ha, hc]
      nlinarith only [hb, hac]
    have hp3 : (4100 * uT) * Real.log (L_R + 2) ≤ Real.log (2 * C0) * (4100 * uT) * Real.log (L_R + 2) := by
      have hbc : 0 ≤ (4100 * uT) * Real.log (L_R + 2) := by nlinarith only [hb, hc]
      have h1' := le_mul_of_one_le_left hbc ha
      linarith only [h1', show Real.log (2 * C0) * ((4100 * uT) * Real.log (L_R + 2)) = Real.log (2 * C0) * (4100 * uT) * Real.log (L_R + 2) by ring]
    linarith only [h1, h2T4, hp1, hp2, hp3]
  have hlogA3 := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hA_ge2])) hlogA_le 3
  have h4100_bd : (4100 * uT) ^ (3 : ℕ) ≤ Real.exp (100 * uT) := by
    have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
    have hc_le : (4100 : ℝ) ^ (3 : ℕ) ≤ Real.exp 26 := by
      calc (4100 : ℝ) ^ (3 : ℕ) ≤ (2.7 : ℝ) ^ 26 := by norm_num
        _ ≤ (Real.exp 1) ^ 26 := pow_le_pow_left₀ (by norm_num) he27 26
        _ = Real.exp 26 := by rw [← Real.exp_natCast_mul]; norm_num
    have hu3 : uT ^ (3 : ℕ) ≤ Real.exp (3 * uT) := by
      have h1 : uT ≤ Real.exp uT := by linarith only [Real.add_one_le_exp uT]
      calc uT ^ (3 : ℕ) ≤ (Real.exp uT) ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith only [huT_ge1]) h1 3
        _ = Real.exp (3 * uT) := by rw [← Real.exp_natCast_mul]; norm_num
    calc (4100 * uT) ^ (3 : ℕ) = (4100 : ℝ) ^ (3 : ℕ) * uT ^ (3 : ℕ) := by ring
      _ ≤ Real.exp 26 * Real.exp (3 * uT) := mul_le_mul hc_le hu3 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (26 + 3 * uT) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (100 * uT) := Real.exp_le_exp.mpr (by linarith only [huT_ge1])
  have hLR3 : (Real.log (L_R + 2)) ^ (3 : ℕ) ≤ 64 * L_R := by
    have h1 := log_cube_le_64_sqrt_m118 hLR_ge1
    have h2 : Real.sqrt L_R ≤ L_R := by
      have hsq : Real.sqrt L_R * Real.sqrt L_R = L_R := Real.mul_self_sqrt (by linarith only [hLR_ge1])
      have hge1 : 1 ≤ Real.sqrt L_R := by rw [Real.le_sqrt (by norm_num) (by linarith only [hLR_ge1])]; norm_num; exact hLR_ge1
      nlinarith only [hsq, hge1]
    linarith only [h1, h2]
  have hK0_ge : 8000 * 27 * 64 * C0 * (Real.log (2 * C0)) ^ (3 : ℕ) ≤ K0 := le_max_right _ _
  have hlog2C0_nn : 0 ≤ Real.log (2 * C0) := by linarith only [hlog2C0_ge1]
  have hlogLR_nn : 0 ≤ Real.log (L_R + 2) := Real.log_nonneg (by linarith only [hLR_ge1])
  have huT_nn : 0 ≤ uT := by linarith only [huT_ge1]
  calc H ≤ 8000 * A * (Real.log (A + 2)) ^ (3 : ℕ) := hboot
    _ ≤ 8000 * A * (3 * Real.log (2 * C0) * (4100 * uT) * Real.log (L_R + 2)) ^ (3 : ℕ) :=
        mul_le_mul_of_nonneg_left hlogA3 (by positivity)
    _ = (8000 * 27 * C0 * (Real.log (2 * C0)) ^ (3 : ℕ)) * Real.exp (4100 * uT) *
          (4100 * uT) ^ (3 : ℕ) * L_R ^ (2 * T + 4) * (Real.log (L_R + 2)) ^ (3 : ℕ) := by dsimp only [A, M_ev]; ring
    _ ≤ (8000 * 27 * C0 * (Real.log (2 * C0)) ^ (3 : ℕ)) * Real.exp (4100 * uT) *
          Real.exp (100 * uT) * L_R ^ (2 * T + 4) * (64 * L_R) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4100_bd (by positivity)) (by positivity))
          hLR3 (by positivity) (by positivity)
    _ = (8000 * 27 * 64 * C0 * (Real.log (2 * C0)) ^ (3 : ℕ)) *
          (Real.exp (4100 * uT) * Real.exp (100 * uT)) * (L_R ^ (2 * T + 4) * L_R) := by ring
    _ ≤ K0 * (Real.exp (4100 * uT) * Real.exp (100 * uT)) * (L_R ^ (2 * T + 4) * L_R) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK0_ge (by positivity)) (by positivity)
    _ = K0 * Real.exp (4200 * uT) * L_R ^ (2 * T + 5) := by
        rw [← Real.exp_add, ← pow_succ, show 4100 * uT + 100 * uT = 4200 * uT by ring]

end ThresholdAndEvenEngines


/-! ### 3절: 공개 범용 소인수 부분집합 전단 엔진 (`kill_at_weighted_prime_subset` & `subset_sheared_abc_contradiction`) -/

section UniversalSubsetShearedEngine

private lemma one_lt_log_three_m118 : (1 : ℝ) < Real.log 3 := by
  have h : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 := Real.log_lt_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at h1

private lemma log_two_lt_one_m118 : Real.log 2 < (1 : ℝ) := by
  have h : (2 : ℝ) < Real.exp 1 := by linarith only [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have h1 := Real.log_lt_log (by norm_num) h
  rwa [Real.log_exp] at h1

private lemma log2R_gt_one_m118 (x : ℝ) : 1 < log2R x :=
  lt_of_lt_of_le one_lt_log_three_m118 (Real.log_le_log (by norm_num) (le_max_left 3 _))

private lemma log3R_gt_one_m118 (x : ℝ) : 1 < log3R x :=
  lt_of_lt_of_le one_lt_log_three_m118 (Real.log_le_log (by norm_num) (le_max_left 3 _))

private lemma log_le_half_self_m118 {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x / 2 by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at h1
  linarith only [h1, log_two_lt_one_m118]

private lemma log_le_sqrt_self_m118 {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := log_le_half_self_m118 hs_pos
  rw [Real.log_sqrt hx.le] at h1
  linarith only [h1]

private lemma log_le_four_rpow_quarter_m118 {u : ℝ} (hu : 0 < u) : Real.log u ≤ 4 * u ^ ((1 : ℝ) / 4) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu ((1 : ℝ) / 4))
  rw [Real.log_rpow hu] at h1
  linarith only [h1]

private lemma card_large_primes_le_m118 {S : Finset ℕ} {R : ℕ} {α : ℝ}
    (hR : (2 : ℝ) ≤ (R : ℝ)) (_hα : 0 < α)
    (hprod : ∏ q ∈ S, q ≤ R) (hbig : ∀ q ∈ S, (R : ℝ) ^ α < (q : ℝ)) :
    (S.card : ℝ) * α ≤ 1 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR])
  have h1 : ((R : ℝ) ^ α) ^ S.card ≤ (R : ℝ) := by
    calc ((R : ℝ) ^ α) ^ S.card
        = ∏ _q ∈ S, (R : ℝ) ^ α := by simp
      _ ≤ ∏ q ∈ S, (q : ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q hq => (hbig q hq).le
      _ = ((∏ q ∈ S, q : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (R : ℝ) := by exact_mod_cast hprod
  have h2 := Real.log_le_log (pow_pos (Real.rpow_pos_of_pos hR_pos α) S.card) h1
  rw [Real.log_pow, Real.log_rpow hR_pos] at h2
  nlinarith only [h2, hlogR_pos]


set_option maxHeartbeats 1600000 in
/-- **핵심 정리 118.2 (`kill_at_weighted_prime_subset`)**:
제곱포함 근기 $R_{\mathrm{sq}}$에 대한 가중 우세 소인수 $p \in \mathrm{sqfullPrimes}(z)$ ($p > R_{\mathrm{sq}}^{\varepsilon/8}$)에서
다중 스케일 계단식 루카스 전단 엔진으로 모순을 도출한다! -/
theorem kill_at_weighted_prime_subset
    {x y z R p : ℕ} {P_hi : Finset ℕ} {ε H L_R : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hrel : x + y = z ∨ y + z = x)
    (hP_hi_sub : P_hi ⊆ (x * y * z).primeFactors)
    (hR_eq : R = ∏ q ∈ P_hi, q)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hH_pos : 0 < H)
    (hLR_ge_Lsq : Real.log (R : ℝ) ≤ L_R)
    (hBR_sq_le : (Real.log (L_R + 2)) ^ (2 : ℕ) ≤ L_R ^ ((1 : ℝ) / 2))
    (hx_le_H : Real.log (x : ℝ) ≤ H) (hy_le_H : Real.log (y : ℝ) ≤ H) (hz_le_H : Real.log (z : ℝ) ≤ H)
    (hgap_x : H - Real.log (x : ℝ) ≤ (R : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2))
    (hgap_y : H - Real.log (y : ℝ) ≤ (R : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2))
    (hsmooth : ∑ q ∈ (x * y * z).primeFactors.filter (fun q : ℕ =>
          q ∉ P_hi ∨ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)),
        ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) ≤ (R : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2))
    (hp_hi : p ∈ P_hi) (hp_mem : p ∈ z.primeFactors)
    (hp_big : (R : ℝ) ^ (ε / 8) < (p : ℝ))
    (hp_weighted : Real.log (p : ℝ) / Real.log (R : ℝ) ≤ (2 / 5) * (((z.factorization p : ℝ) * Real.log (p : ℝ)) / H))
    (hH_big_full : (R : ℝ) ^ ε * L_R ^ (3 : ℕ) < H)
    (hR_ge2 : (2 : ℝ) ≤ (R : ℝ))
    (hR_thresh :
      let γ : ℝ := ((z.factorization p : ℝ) * Real.log (p : ℝ)) / H
      let τ : ℝ := min (1 / 2) (ε / (2 * γ))
      let δ : ℝ := (τ / 5) * γ
      let k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / ε⌉₊ + 1))
      let K_step : ℕ := ⌈40 * (k_sc : ℝ) / τ⌉₊
      let η : ℝ := τ / 80
      let M_bud : ℝ := (τ * γ) / 200
      let m_blk : ℕ := 128 * K_step
      let r : ℕ := k_sc * m_blk
      let N_buck : ℕ := 2 ^ k_sc * m_blk
      let M_fejer : ℕ := 32 * N_buck ^ 2
      let B_const : ℕ := max 1 (⌈64 / (ε * M_bud)⌉₊ + 1)
      let C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
      let C_eX : ℝ := 32 * (K_step : ℝ) / (ε * γ)
      let C_pig : ℝ := 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 10
      let C_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX)
      max (1000 / ε) (C_NK * 16 / (ε * M_bud)) ≤ Real.log (R : ℝ) ∧
      30 / M_bud ≤ (R : ℝ) ^ (ε / 12) ∧
      (16 / ε + 3) / M_bud ≤ (R : ℝ) ^ (ε / 4) ∧
      (12 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) / M_bud ≤ (R : ℝ) ^ ε ∧
      (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ)) * Real.log (R : ℝ) ≤ (R : ℝ) ^ ε ∧
      (8 : ℝ) ≤ (R : ℝ) ^ (ε ^ 2 / 16) ∧
      C_pig ≤ (R : ℝ) ^ (ε / 30) ∧
      (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) ∧
      44 * C_fejer * (Real.log (R : ℝ)) ^ 2 < (R : ℝ) ^ (ε / 10) ∧
      H ≤ (R : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ)) :
    False := by
  have hR_pos_nat : 1 ≤ R := by
    rw [hR_eq]
    exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
      (Nat.prime_of_mem_primeFactors (hP_hi_sub hq)).pos).ne'
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_ge2]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR_ge2])
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  set m : ℕ := z.factorization p
  have hm_pos : 1 ≤ m := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)
  set γ : ℝ := ((m : ℝ) * Real.log (p : ℝ)) / H
  have hlogp_ge : (ε / 8) * Real.log (R : ℝ) ≤ Real.log (p : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos _) hp_big
    rw [Real.log_rpow hR_pos] at h1; exact h1.le
  have hlogp_le : Real.log (p : ℝ) ≤ Real.log (R : ℝ) := by
    have hp_dvd_R : p ∣ R := by rw [hR_eq]; exact Finset.dvd_prod_of_mem id hp_hi
    exact Real.log_le_log hp_rpos (by exact_mod_cast Nat.le_of_dvd hR_pos_nat hp_dvd_R)
  have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by positivity) hlogp_ge
  have hγ_le1 : γ ≤ 1 := by
    dsimp only [γ]; rw [div_le_one hH_pos]
    have hpm_le_z : p ^ m ≤ z := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd z p)
    have h1 := Real.log_le_log (pow_pos hp_rpos m) (by exact_mod_cast hpm_le_z : (p : ℝ) ^ m ≤ (z : ℝ))
    rw [Real.log_pow] at h1; exact le_trans h1 hz_le_H
  have hγ_ge : (5 / 16) * ε ≤ γ := by
    have h1 : ε / 8 ≤ Real.log (p : ℝ) / Real.log (R : ℝ) := (le_div_iff₀ hlogR_pos).mpr hlogp_ge
    have h2 : ε / 8 ≤ (2 / 5) * γ := le_trans h1 hp_weighted
    linarith only [h2]
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_ge
  set τ : ℝ := min (1 / 2) (ε / (2 * γ))
  have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
  have hτ_le_frac : τ ≤ ε / (2 * γ) := min_le_right _ _
  have hτ_ge_eps2 : ε / 2 ≤ τ := by
    refine le_min (by linarith only [hε_le]) ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [hγ_le1, hε_pos]
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by positivity) hτ_ge_eps2
  set δ : ℝ := (τ / 5) * γ
  have hδ_ge_lin : ε / 32 ≤ δ := by
    dsimp only [δ]
    by_cases hcase : ε / (2 * γ) ≤ 1 / 2
    · rw [show τ = ε / (2 * γ) from min_eq_right hcase]
      have hrew : (ε / (2 * γ) / 5) * γ = ε / 10 := by field_simp [hγ_pos.ne']; ring
      linarith only [hrew, hε_pos]
    · push Not at hcase
      rw [show τ = 1 / 2 from min_eq_left hcase.le]
      linarith only [hγ_ge]
  set k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / ε⌉₊ + 1))
  set K_step : ℕ := ⌈40 * (k_sc : ℝ) / τ⌉₊
  set η : ℝ := τ / 80
  set M_bud : ℝ := (τ * γ) / 200
  set m_blk : ℕ := 128 * K_step
  set r : ℕ := k_sc * m_blk
  set N_buck : ℕ := 2 ^ k_sc * m_blk
  set M_fejer : ℕ := 32 * N_buck ^ 2
  set B_const : ℕ := max 1 (⌈64 / (ε * M_bud)⌉₊ + 1)
  set C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
  set C_eX : ℝ := 32 * (K_step : ℝ) / (ε * γ)
  set C_pig : ℝ := 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 10
  set C_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX)
  rcases hR_thresh with ⟨hR_log_big, hRt1, hRt2, hRt3, hRt4, hRt5, hRt6, hRt7, hRt8, hR_H_le⟩
  change max (1000 / ε) (C_NK * 16 / (ε * M_bud)) ≤ Real.log (R : ℝ) at hR_log_big
  change 30 / M_bud ≤ (R : ℝ) ^ (ε / 12) at hRt1
  change (16 / ε + 3) / M_bud ≤ (R : ℝ) ^ (ε / 4) at hRt2
  change (12 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) / M_bud ≤ (R : ℝ) ^ ε at hRt3
  change (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ)) * Real.log (R : ℝ) ≤ (R : ℝ) ^ ε at hRt4
  change C_pig ≤ (R : ℝ) ^ (ε / 30) at hRt6
  change (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) at hRt7
  change 44 * C_fejer * (Real.log (R : ℝ)) ^ 2 < (R : ℝ) ^ (ε / 10) at hRt8
  change H ≤ (R : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) at hR_H_le
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by dsimp only [δ]; nlinarith only [hτ_le_half, hτ_pos, hγ_le1, hγ_pos]
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 160 := by dsimp only [η]; linarith only [hτ_le_half]
  have hMbud_pos : 0 < M_bud := by positivity
  have hk_pos : 1 ≤ k_sc := le_max_left _ _
  have hK_ge_real : 40 * (k_sc : ℝ) / τ ≤ (K_step : ℝ) := Nat.le_ceil _
  have hK_ge80 : (80 : ℝ) ≤ (K_step : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k_sc : ℝ) := by exact_mod_cast hk_pos
    have h1 : (80 : ℝ) ≤ 40 * (k_sc : ℝ) / τ := by
      rw [le_div_iff₀ hτ_pos]; nlinarith only [hτ_le_half, hk1, hτ_pos]
    exact le_trans h1 hK_ge_real
  have hK_pos : 1 ≤ K_step := by
    have h1 : (1 : ℝ) ≤ (K_step : ℝ) := by linarith only [hK_ge80]
    exact_mod_cast h1
  have hmblk_pos : 1 ≤ m_blk := by dsimp only [m_blk]; omega
  have hr_ge2 : 2 ≤ r := by dsimp only [r, m_blk]; nlinarith only [hk_pos, hK_pos]
  have hr_ge1 : 1 ≤ r := by omega
  have hr_rpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_ge1
  have hNbuck_ge2 : 2 ≤ N_buck := by
    have h2k : 2 ≤ 2 ^ k_sc := Nat.le_self_pow (by omega) 2
    dsimp only [N_buck]; nlinarith only [h2k, hmblk_pos]
  have hB_pos : 1 ≤ B_const := le_max_left _ _
  have hCNK_ge1 : 1 ≤ C_NK := by dsimp only [C_NK]; linarith [pow_nonneg (show (0 : ℝ) ≤ 16 * (r : ℝ) / η by positivity) r]
  have hlogR_ge_1000 : 1000 / ε ≤ Real.log (R : ℝ) := le_trans (le_max_left _ _) hR_log_big
  have hlogR_ge1 : 1 ≤ Real.log (R : ℝ) := by
    have : (1 : ℝ) ≤ 1000 / ε := (one_le_div hε_pos).mpr (by linarith only [hε_le])
    linarith only [hlogR_ge_1000, this]
  have hLR_ge10 : (10 : ℝ) ≤ L_R := by
    have : (10000 : ℝ) ≤ 1000 / ε := by rw [le_div_iff₀ hε_pos]; linarith only [hε_le, hε_pos]
    linarith only [hlogR_ge_1000, hLR_ge_Lsq, this]
  have hLR_ge1 : (1 : ℝ) ≤ L_R := by linarith only [hLR_ge10]
  have hLR_pos : 0 < L_R := by linarith only [hLR_ge10]
  set B_R : ℝ := Real.log (L_R + 2)
  have hBR_ge1 : 1 ≤ B_R := by
    have h4 : Real.exp 1 ≤ L_R + 2 := by linarith only [hLR_ge10, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
  have hBR_le_LR : B_R ≤ L_R := by
    have h := Real.log_le_sub_one_of_pos (by linarith only [hLR_ge10] : 0 < L_R + 2)
    have h1 : B_R ≤ L_R + 1 := by dsimp only [B_R]; linarith only [h]
    have h2 : B_R ^ (2 : ℕ) ≤ L_R ^ ((1 : ℝ) / 2) := hBR_sq_le
    have h3 : B_R ≤ B_R ^ (2 : ℕ) := by nlinarith only [hBR_ge1]
    have h4 : L_R ^ ((1 : ℝ) / 2) ≤ L_R := by
      calc L_R ^ ((1 : ℝ) / 2) ≤ L_R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hLR_ge1 (by norm_num)
        _ = L_R := Real.rpow_one L_R
    linarith only [h2, h3, h4]
  have hH_big : (R : ℝ) ^ ε < H := by
    have h1 : (1 : ℝ) ≤ L_R ^ (3 : ℕ) := one_le_pow₀ hLR_ge1
    have h2 : (R : ℝ) ^ ε ≤ (R : ℝ) ^ ε * L_R ^ (3 : ℕ) := le_mul_of_one_le_right (by positivity) h1
    exact lt_of_le_of_lt h2 hH_big_full
  have hp_tau_le_R5 : (p : ℝ) ^ τ ≤ (R : ℝ) ^ (ε / 5) := by
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hp_rpos τ) (Real.rpow_pos_of_pos hR_pos _),
        Real.log_rpow hp_rpos, Real.log_rpow hR_pos]
    have hlogp_wt : Real.log (p : ℝ) ≤ (2 / 5) * γ * Real.log (R : ℝ) := (div_le_iff₀ hlogR_pos).mp hp_weighted
    calc τ * Real.log (p : ℝ)
        ≤ (ε / (2 * γ)) * ((2 / 5) * γ * Real.log (R : ℝ)) :=
          mul_le_mul hτ_le_frac hlogp_wt hlogp_pos.le (by positivity)
      _ = (ε / 5) * Real.log (R : ℝ) := by field_simp [hγ_pos.ne']
  have hm_ge_raw : γ * H / Real.log (R : ℝ) ≤ (m : ℝ) := by
    have h1 : γ * H = (m : ℝ) * Real.log (p : ℝ) := by dsimp only [γ]; field_simp [hH_pos.ne']
    rw [div_le_iff₀ hlogR_pos]
    exact le_trans h1.le (mul_le_mul_of_nonneg_left hlogp_le (Nat.cast_nonneg m))
  have hm_le_raw : (m : ℝ) ≤ (8 / ε) * (H / Real.log (R : ℝ)) := by
    have h1 : (m : ℝ) * ((ε / 8) * Real.log (R : ℝ)) ≤ H :=
      le_trans (mul_le_mul_of_nonneg_left hlogp_ge (Nat.cast_nonneg m)) ((div_le_one hH_pos).mp hγ_le1)
    have h3 : (m : ℝ) ≤ H / ((ε / 8) * Real.log (R : ℝ)) := (le_div_iff₀ (by positivity)).mpr h1
    have h4 : H / ((ε / 8) * Real.log (R : ℝ)) = (8 / ε) * (H / Real.log (R : ℝ)) := by
      field_simp [hε_pos.ne', hlogR_pos.ne']
    linarith only [h3, h4]
  have hm_big : 10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η ≤ (m : ℝ) := by
    have h1 : (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η) * Real.log (R : ℝ) =
        γ * ((10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ)) * Real.log (R : ℝ)) := by
      field_simp [hγ_pos.ne', hη_pos.ne']
    have h2 : (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η) * Real.log (R : ℝ) ≤ γ * H := by
      rw [h1]; exact mul_le_mul_of_nonneg_left (le_trans hRt4 hH_big.le) hγ_pos.le
    exact le_trans ((le_div_iff₀ hlogR_pos).mpr h2) hm_ge_raw
  -- Split `x`, `y` into (`q ∉ P_hi` OR `≤ R^(ε/8)`) vs (`q ∈ P_hi` AND `> R^(ε/8)`):
  set Px : Finset ℕ := x.primeFactors.filter (fun q : ℕ => q ∈ P_hi ∧ (R : ℝ) ^ (ε / 8) < (q : ℝ))
  set Py : Finset ℕ := y.primeFactors.filter (fun q : ℕ => q ∈ P_hi ∧ (R : ℝ) ^ (ε / 8) < (q : ℝ))
  have hdisj_xy : Disjoint x.primeFactors y.primeFactors := by
    rw [Finset.disjoint_left]; intro q hqx hqy
    exact (Nat.prime_of_mem_primeFactors hqx).not_dvd_one
      (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqx) (Nat.dvd_of_mem_primeFactors hqy))
  have hdisj_Pxy : Disjoint Px Py := hdisj_xy.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  set Pxy : Finset ℕ := Px ∪ Py
  set a₀ : ℕ := ∏ q ∈ x.primeFactors.filter (fun q : ℕ => q ∉ P_hi ∨ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)), q ^ x.factorization q
  set b₀ : ℕ := ∏ q ∈ y.primeFactors.filter (fun q : ℕ => q ∉ P_hi ∨ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)), q ^ y.factorization q
  have ha0_pos : 1 ≤ a₀ := Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _).ne'
  have hb0_pos : 1 ≤ b₀ := Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _).ne'
  have hx_fact : a₀ * (∏ q ∈ Px, q ^ x.factorization q) = x := by
    dsimp only [a₀, Px]
    have hnot : x.primeFactors.filter (fun q : ℕ => q ∈ P_hi ∧ (R : ℝ) ^ (ε / 8) < (q : ℝ)) =
        x.primeFactors.filter (fun q : ℕ => ¬ (q ∉ P_hi ∨ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8))) := by
      ext q; simp only [Finset.mem_filter, not_or, not_not, not_le]
    rw [hnot, Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt (by omega : 0 < x))
  have hy_fact : b₀ * (∏ q ∈ Py, q ^ y.factorization q) = y := by
    dsimp only [b₀, Py]
    have hnot : y.primeFactors.filter (fun q : ℕ => q ∈ P_hi ∧ (R : ℝ) ^ (ε / 8) < (q : ℝ)) =
        y.primeFactors.filter (fun q : ℕ => ¬ (q ∉ P_hi ∨ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8))) := by
      ext q; simp only [Finset.mem_filter, not_or, not_not, not_le]
    rw [hnot, Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt (by omega : 0 < y))
  have hp_ndvd_x : ¬ p ∣ x := fun hd => hp.not_dvd_one (hcop_xz ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp_mem))
  have hp_ndvd_y : ¬ p ∣ y := fun hd => hp.not_dvd_one (hcop_yz ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp_mem))
  have hp_ndvd_a0 : ¬ p ∣ a₀ := fun hd => hp_ndvd_x (dvd_trans hd ⟨_, hx_fact.symm⟩)
  have hp_ndvd_b0 : ¬ p ∣ b₀ := fun hd => hp_ndvd_y (dvd_trans hd ⟨_, hy_fact.symm⟩)
  have hlog_a0b0_le : Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ (R : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) := by
    set Sx := x.primeFactors.filter (fun q : ℕ => q ∉ P_hi ∨ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8))
    set Sy := y.primeFactors.filter (fun q : ℕ => q ∉ P_hi ∨ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8))
    set Sabc := (x * y * z).primeFactors.filter (fun q : ℕ => q ∉ P_hi ∨ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8))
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
      rcases Finset.mem_filter.mp hq with ⟨hqx, hcond⟩
      exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono ⟨y * z, by ring⟩ (Nat.mul_pos (Nat.mul_pos hx hy) hz).ne' hqx, hcond⟩
    have hSy_sub : Sy ⊆ Sabc := fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hqy, hcond⟩
      exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono ⟨x * z, by ring⟩ (Nat.mul_pos (Nat.mul_pos hx hy) hz).ne' hqy, hcond⟩
    have hdisj_Sxy : Disjoint Sx Sy := hdisj_xy.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_le : (∑ q ∈ Sx, (x.factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ Sy, (y.factorization q : ℝ) * Real.log (q : ℝ)) ≤
        ∑ q ∈ Sabc, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) := by
      have h1 : ∑ q ∈ Sx, (x.factorization q : ℝ) * Real.log (q : ℝ) ≤
          ∑ q ∈ Sx, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) :=
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.factorization_le_iff_dvd (by omega) (Nat.mul_pos (Nat.mul_pos hx hy) hz).ne').mpr ⟨y * z, by ring⟩ q)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt.le))
      have h2 : ∑ q ∈ Sy, (y.factorization q : ℝ) * Real.log (q : ℝ) ≤
          ∑ q ∈ Sy, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) :=
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.factorization_le_iff_dvd (by omega) (Nat.mul_pos (Nat.mul_pos hx hy) hz).ne').mpr ⟨x * z, by ring⟩ q)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt.le))
      calc _ ≤ (∑ q ∈ Sx, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ)) +
              (∑ q ∈ Sy, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ)) := by linarith only [h1, h2]
        _ = ∑ q ∈ Sx ∪ Sy, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) := (Finset.sum_union hdisj_Sxy).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hSx_sub hSy_sub) fun q hq _ =>
            mul_nonneg (Nat.cast_nonneg _)
              (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt.le))
    exact le_trans hsum_le hsmooth
  have hPxy_sub_sq : Pxy ⊆ P_hi :=
    Finset.union_subset (fun _ hq => (Finset.mem_filter.mp hq).2.1) (fun _ hq => (Finset.mem_filter.mp hq).2.1)
  have hPxy_prod_le : ∏ q ∈ Pxy, q ≤ R := by
    exact Nat.le_of_dvd hR_pos_nat (by rw [hR_eq]; exact Finset.prod_dvd_prod_of_subset _ _ id hPxy_sub_sq)
  have hPxy_card_le : (Pxy.card : ℝ) ≤ 8 / ε := by
    have h1 := card_large_primes_le_m118 hR_ge2 (by positivity : (0 : ℝ) < ε / 8) hPxy_prod_le
      (fun q hq => by rcases Finset.mem_union.mp hq with h | h <;> exact (Finset.mem_filter.mp h).2.2)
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
    have herr_le : 2 * ((R : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2)) + (R : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) ≤ H := by
      have h1 : (R : ℝ) ^ (ε / 16) ≤ (R : ℝ) ^ (ε / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      have hmb : M_bud ≤ 1 := by dsimp only [M_bud]; nlinarith only [hτ_le_half, hτ_pos, hγ_le1, hγ_pos]
      have h3le : (3 : ℝ) ≤ (R : ℝ) ^ (ε / 12) := le_trans (by
        have : (1 : ℝ) ≤ 10 / M_bud := (one_le_div hMbud_pos).mpr (by linarith only [hmb])
        linarith only [this, show 30 / M_bud = 3 * (10 / M_bud) by ring]) hRt1
      have h3 : (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ ε := by
        rw [← Real.rpow_add hR_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      have hLR52 : L_R ^ ((5 : ℝ) / 2) ≤ L_R ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast L_R 3]
        exact Real.rpow_le_rpow_of_exponent_le hLR_ge1 (by norm_num)
      calc 2 * ((R : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2)) + (R : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2)
          ≤ 3 * (R : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) := by nlinarith only [h1, Real.rpow_pos_of_pos hLR_pos ((5 : ℝ) / 2)]
        _ ≤ ((R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4)) * L_R ^ (3 : ℕ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h3le (by positivity)) hLR52 (by positivity) (by positivity)
        _ ≤ (R : ℝ) ^ ε * L_R ^ (3 : ℕ) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ ≤ H := hH_big_full.le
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
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul := le_trans hPxy_sum_big (le_trans hsum_le (mul_le_mul_of_nonneg_right hPxy_card_le
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
        have hq0p : q₀.Prime := by
          rcases Finset.mem_union.mp hq₀_mem with h | h <;> exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
        exact_mod_cast hq0p.one_lt.le)))))
    have h1 := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ ε / 8 by positivity)
    have h2 : (ε / 8) * ((8 / ε) * (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ))) =
        ((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ) := by field_simp [hε_pos.ne']
    linarith only [h1, h2]
  set s : ℕ := Pxy.card
  have hs_pos : 1 ≤ s := Finset.card_pos.mpr hPxy_ne
  have hs_le_ceil : s - 1 ≤ ⌈8 / ε⌉₊ := by
    have h1 : (s : ℝ) ≤ (⌈8 / ε⌉₊ : ℝ) := le_trans hPxy_card_le (Nat.le_ceil _)
    have h2 : s ≤ ⌈8 / ε⌉₊ := by exact_mod_cast h1
    omega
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
  have hq0_big_R : (R : ℝ) ^ (ε / 8) < (q₀ : ℝ) := by
    rcases Finset.mem_union.mp hq₀_mem with h | h <;> exact (Finset.mem_filter.mp h).2.2
  have hlog_q0_ge : (ε / 8) * Real.log (R : ℝ) ≤ Real.log (q₀ : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos _) hq0_big_R
    rw [Real.log_rpow hR_pos] at h1; exact h1.le
  have hlog_q0_le : Real.log (q₀ : ℝ) ≤ Real.log (R : ℝ) := by
    have hq0_dvd : q₀ ∣ R := by
      have h1 : q₀ ∣ ∏ q ∈ Pxy, q := Finset.dvd_prod_of_mem id hq₀_mem
      exact dvd_trans h1 (by rw [hR_eq]; exact Finset.prod_dvd_prod_of_subset _ _ id hPxy_sub_sq)
    have hq0p : q₀.Prime := hq0_eq ▸ hq_prime ⟨0, hs_pos⟩
    exact Real.log_le_log (by exact_mod_cast hq0p.pos) (by exact_mod_cast Nat.le_of_dvd hR_pos_nat hq0_dvd)
  set e₀ : ℕ := e_fn ⟨0, hs_pos⟩
  have he0_pos : 1 ≤ e₀ := he_pos ⟨0, hs_pos⟩
  have he0_big : (ε / 8) * H / Real.log (R : ℝ) ≤ (e₀ : ℝ) := by
    have he0_eq : e₀ = (x * y).factorization q₀ := by dsimp only [e₀, e_fn]; rw [hq0_eq]
    rw [he0_eq, div_le_iff₀ hlogR_pos]
    exact le_trans hq₀_big (mul_le_mul_of_nonneg_left hlog_q0_le (Nat.cast_nonneg _))
  have he0_le : (e₀ : ℝ) ≤ (16 / ε) * (H / Real.log (R : ℝ)) := by
    have he0_eq : e₀ = (x * y).factorization q₀ := by dsimp only [e₀, e_fn]; rw [hq0_eq]
    have hq0p : q₀.Prime := hq0_eq ▸ hq_prime ⟨0, hs_pos⟩
    have hpow_le : q₀ ^ e₀ ≤ x * y := by
      rw [he0_eq]; exact Nat.le_of_dvd (by positivity) (Nat.ordProj_dvd (x * y) q₀)
    have hlog_le : (e₀ : ℝ) * Real.log (q₀ : ℝ) ≤ 2 * H := by
      have h1 := Real.log_le_log (pow_pos (by exact_mod_cast hq0p.pos) e₀)
        (by exact_mod_cast hpow_le : (q₀ : ℝ) ^ e₀ ≤ ((x * y : ℕ) : ℝ))
      rw [Real.log_pow, Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : x ≠ 0)) (by exact_mod_cast (by omega : y ≠ 0))] at h1
      linarith only [h1, hx_le_H, hy_le_H]
    have h2 : (e₀ : ℝ) * ((ε / 8) * Real.log (R : ℝ)) ≤ 2 * H :=
      le_trans (mul_le_mul_of_nonneg_left hlog_q0_ge (Nat.cast_nonneg e₀)) hlog_le
    have h3 : (e₀ : ℝ) ≤ (2 * H) / ((ε / 8) * Real.log (R : ℝ)) := (le_div_iff₀ (by positivity)).mpr h2
    have h4 : (2 * H) / ((ε / 8) * Real.log (R : ℝ)) = (16 / ε) * (H / Real.log (R : ℝ)) := by
      field_simp [hε_pos.ne', hlogR_pos.ne']; ring
    linarith only [h3, h4]
  set D₁ : ℕ := max 1 ⌈η * (m : ℝ) / 4⌉₊
  have hD1_pos : 1 ≤ D₁ := le_max_left _ _
  set D₀ : ℕ := m + D₁
  set D_tot : ℕ := D₀ + D₁
  have hD1_ge_2r : 2 * (r : ℝ) ≤ (D₁ : ℝ) := by
    have h1 : η * (m : ℝ) / 4 ≤ (D₁ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 ⌈η * (m : ℝ) / 4⌉₊)
    have h2 : 250 * (r : ℝ) ≤ η * (m : ℝ) / 4 := by
      have hm1 := mul_le_mul_of_nonneg_left hm_big hη_pos.le
      have hsimp : η * (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η) = 10 ^ 7 * (K_step : ℝ) * (r : ℝ) := by field_simp [hη_pos.ne']
      nlinarith only [hm1, hsimp, hK_ge80, hr_rpos]
    linarith only [h1, h2, hr_rpos]
  have hD1_le : (D₁ : ℝ) ≤ η * (m : ℝ) / 2 := by
    have h2 : (1 : ℝ) ≤ η * (m : ℝ) / 4 := by
      have hm1 := mul_le_mul_of_nonneg_left hm_big hη_pos.le
      have hsimp : η * (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η) = 10 ^ 7 * (K_step : ℝ) * (r : ℝ) := by field_simp [hη_pos.ne']
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
      nlinarith only [hm1, hsimp, hK_ge80, hr1]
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
          rw [le_div_iff₀ hη_pos]; nlinarith only [hK_ge80, hr1, hη_pos, hη_le]
        exact le_trans hmul hm_big
      have hle : (m : ℝ) ≤ (D_tot : ℝ) := by
        dsimp only [D_tot, D₀]; push_cast
        have hD1_nn : (0 : ℝ) ≤ (D₁ : ℝ) := Nat.cast_nonneg D₁
        linarith only [hD1_nn]
      exact le_trans hm1 hle
    have hnat : 10 ^ 6 * K_step ≤ D_tot := by exact_mod_cast hDtot_ge
    exact (Nat.le_div_iff_mul_le (by omega : 0 < K_step)).mpr hnat
  have hX_ge_div2K : (γ / (2 * (K_step : ℝ))) * (H / Real.log (R : ℝ)) ≤ (X : ℝ) := by
    have hdiv_add : D_tot ≤ K_step * X + K_step := by
      have h1 := Nat.div_add_mod D_tot K_step
      have h2 := Nat.mod_lt D_tot (by omega : 0 < K_step)
      change K_step * X + D_tot % K_step = D_tot at h1
      omega
    have hr1 : (D_tot : ℝ) ≤ (K_step : ℝ) * (X : ℝ) + (K_step : ℝ) := by exact_mod_cast hdiv_add
    have hK_le : (K_step : ℝ) ≤ (K_step : ℝ) * (X : ℝ) := by
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
      nlinarith only [hK_ge80, hX1]
    have hD_le_2KX : (D_tot : ℝ) ≤ 2 * (K_step : ℝ) * (X : ℝ) := by linarith only [hr1, hK_le]
    have hm_le_D : (m : ℝ) ≤ (D_tot : ℝ) := by
      dsimp only [D_tot, D₀]; push_cast
      have hD1_nn : (0 : ℝ) ≤ (D₁ : ℝ) := Nat.cast_nonneg D₁
      linarith only [hD1_nn]
    have h1 : γ * (H / Real.log (R : ℝ)) ≤ 2 * (K_step : ℝ) * (X : ℝ) := by
      calc γ * (H / Real.log (R : ℝ)) = γ * H / Real.log (R : ℝ) := by ring
        _ ≤ (m : ℝ) := hm_ge_raw
        _ ≤ (D_tot : ℝ) := hm_le_D
        _ ≤ 2 * (K_step : ℝ) * (X : ℝ) := hD_le_2KX
    have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (K_step : ℝ))
    have hsimp : (2 * (K_step : ℝ) * (X : ℝ)) / (2 * (K_step : ℝ)) = (X : ℝ) := by
      have hK_ne : (K_step : ℝ) ≠ 0 := by linarith only [hK_ge80]
      field_simp [hK_ne]
    linarith only [h2, hsimp, show γ * (H / Real.log (R : ℝ)) / (2 * (K_step : ℝ)) =
      (γ / (2 * (K_step : ℝ))) * (H / Real.log (R : ℝ)) by ring]
  have he0_le_CeX : (e₀ : ℝ) ≤ C_eX * (X : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hX_ge_div2K (show (0 : ℝ) ≤ C_eX by positivity)
    have hsimp : C_eX * ((γ / (2 * (K_step : ℝ))) * (H / Real.log (R : ℝ))) = (16 / ε) * (H / Real.log (R : ℝ)) := by
      have hK_ne : (K_step : ℝ) ≠ 0 := by linarith only [hK_ge80]
      dsimp only [C_eX]; field_simp [hK_ne, hε_pos.ne', hγ_pos.ne']; ring
    linarith only [he0_le, h1, hsimp]
  set Q : ℕ := ⌊(p : ℝ) ^ (1 - τ)⌋₊
  have hp_pow_tau : (8 : ℝ) ≤ (p : ℝ) ^ τ := by
    have h1 : (R : ℝ) ^ (ε ^ 2 / 16) = ((R : ℝ) ^ (ε / 8)) ^ (ε / 2) := by
      rw [← Real.rpow_mul hR_pos.le]; congr 1; ring
    have h2 : ((R : ℝ) ^ (ε / 8)) ^ (ε / 2) ≤ (p : ℝ) ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) hp_big.le (by positivity)
    have h3 : (p : ℝ) ^ (ε / 2) ≤ (p : ℝ) ^ τ :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) hτ_ge_eps2
    linarith only [hRt5, h1, h2, h3]
  have hp_pow_main : (8 : ℝ) ≤ (p : ℝ) ^ (1 - τ) := by
    have h1 : (p : ℝ) ^ τ ≤ (p : ℝ) ^ (1 - τ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by linarith only [hτ_le_half])
    exact le_trans hp_pow_tau h1
  have hQ_ge7 : 7 ≤ Q := by
    have h1 : (7 : ℝ) ≤ (p : ℝ) ^ (1 - τ) - 1 := by linarith only [hp_pow_main]
    have h2 : (p : ℝ) ^ (1 - τ) - 1 < (Q : ℝ) := by
      have := Nat.lt_floor_add_one ((p : ℝ) ^ (1 - τ)); linarith only [this]
    exact_mod_cast (lt_of_le_of_lt h1 h2).le
  have hQ_ge2 : 2 ≤ Q := by omega
  have hQ_le_rpow : (Q : ℝ) ≤ (p : ℝ) ^ (1 - τ) := Nat.floor_le (by positivity)
  have hQ_lt_p : Q < p := by
    have hprod : (p : ℝ) ^ (1 - τ) * (p : ℝ) ^ τ = (p : ℝ) := by rw [← Real.rpow_add hp_rpos]; simp
    exact_mod_cast (by nlinarith only [hQ_le_rpow, hprod, hp_pow_tau, hp_pow_main] : (Q : ℝ) < (p : ℝ))
  have hlogQ_le : Real.log (Q : ℝ) ≤ (1 - τ) * Real.log (p : ℝ) := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) hQ_le_rpow
    rwa [Real.log_rpow hp_rpos] at h1
  set N_fib : ℕ := ⌈(R : ℝ) ^ (ε / 10) * B_R ^ (2 : ℕ)⌉₊
  have hBR2_ge1 : 1 ≤ B_R ^ (2 : ℕ) := one_le_pow₀ hBR_ge1
  have hNfib_pos : 1 ≤ N_fib := by
    have h1 : (1 : ℝ) ≤ (R : ℝ) ^ (ε / 10) := Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity)
    have h12 : (1 : ℝ) ≤ (R : ℝ) ^ (ε / 10) * B_R ^ (2 : ℕ) := by nlinarith only [h1, hBR2_ge1]
    exact_mod_cast le_trans h12 (Nat.le_ceil _)
  have hNfib_le : (N_fib : ℝ) ≤ 2 * (R : ℝ) ^ (ε / 10) * B_R ^ (2 : ℕ) := by
    have h1 : (N_fib : ℝ) ≤ (R : ℝ) ^ (ε / 10) * B_R ^ (2 : ℕ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (1 : ℝ) ≤ (R : ℝ) ^ (ε / 10) := Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity)
    nlinarith only [h1, h2, hBR2_ge1]
  set U_cnt : ℕ := ⌈32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)⌉₊ + 2
  have hU_le_R3 : (U_cnt : ℝ) ≤ (R : ℝ) ^ (ε / 3) * B_R ^ (2 : ℕ) := by
    have h1 : (U_cnt : ℝ) ≤ 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 3 := by
      dsimp only [U_cnt]; push_cast
      have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) by positivity)).le
      linarith only [this]
    have hpow_add : (R : ℝ) ^ (ε / 10) * (R : ℝ) ^ (ε / 5) = (R : ℝ) ^ (3 * ε / 10) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    have hpow_ge1 : (1 : ℝ) ≤ (R : ℝ) ^ (3 * ε / 10) * B_R ^ (2 : ℕ) := by
      have ha : (1 : ℝ) ≤ (R : ℝ) ^ (3 * ε / 10) := Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity)
      nlinarith only [ha, hBR2_ge1]
    have h2 : 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) ≤
        64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * ((R : ℝ) ^ (3 * ε / 10) * B_R ^ (2 : ℕ)) := by
      calc 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)
          ≤ 32 * (2 * (R : ℝ) ^ (ε / 10) * B_R ^ (2 : ℕ)) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) := by
            have hnn : 0 ≤ (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) := by positivity
            nlinarith only [hNfib_le, hnn]
        _ = 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * (((R : ℝ) ^ (ε / 10) * (R : ℝ) ^ (ε / 5)) * B_R ^ (2 : ℕ)) := by ring
        _ = 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * ((R : ℝ) ^ (3 * ε / 10) * B_R ^ (2 : ℕ)) := by rw [hpow_add]
    have h3 : (U_cnt : ℝ) ≤ C_pig * ((R : ℝ) ^ (3 * ε / 10) * B_R ^ (2 : ℕ)) := by
      dsimp only [C_pig]; nlinarith only [h1, h2, hpow_ge1]
    calc (U_cnt : ℝ) ≤ C_pig * ((R : ℝ) ^ (3 * ε / 10) * B_R ^ (2 : ℕ)) := h3
      _ ≤ (R : ℝ) ^ (ε / 30) * ((R : ℝ) ^ (3 * ε / 10) * B_R ^ (2 : ℕ)) := mul_le_mul_of_nonneg_right hRt6 (by positivity)
      _ = ((R : ℝ) ^ (ε / 30) * (R : ℝ) ^ (3 * ε / 10)) * B_R ^ (2 : ℕ) := by ring
      _ = (R : ℝ) ^ (ε / 3) * B_R ^ (2 : ℕ) := by rw [← Real.rpow_add hR_pos]; congr 2; ring
  have hpigeon : N_fib * ((p - 1) * B_const ^ (s - 1)) < U_cnt * ((Q - Q / 2 + 1) / 2) := by
    have hQ4 : (p : ℝ) ^ (1 - τ) ≤ 8 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
      have hnat : Q ≤ 4 * ((Q - Q / 2 + 1) / 2) := by omega
      have hr1 : (Q : ℝ) ≤ 4 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hQ_gt : (p : ℝ) ^ (1 - τ) / 2 ≤ (Q : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((p : ℝ) ^ (1 - τ)); linarith only [hlt, hp_pow_main]
      linarith only [hQ_gt, hr1]
    have hp_le : (p : ℝ) ≤ 8 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) * (R : ℝ) ^ (ε / 5) := by
      have hprod : (p : ℝ) = (p : ℝ) ^ (1 - τ) * (p : ℝ) ^ τ := by rw [← Real.rpow_add hp_rpos]; simp
      rw [hprod]; exact mul_le_mul hQ4 hp_tau_le_R5 (by positivity) (by positivity)
    have hB_mono : (B_const : ℝ) ^ (s - 1) ≤ (B_const : ℝ) ^ (⌈8 / ε⌉₊) :=
      pow_le_pow_right₀ (by exact_mod_cast hB_pos) hs_le_ceil
    have hU_gt : 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) < (U_cnt : ℝ) := by
      dsimp only [U_cnt]; push_cast
      have := Nat.le_ceil (32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊))
      linarith only [this]
    have hQdiv_pos : (0 : ℝ) < (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
      have : 1 ≤ (Q - Q / 2 + 1) / 2 := by omega
      exact_mod_cast this
    have hr_lt : ((N_fib * ((p - 1) * B_const ^ (s - 1)) : ℕ) : ℝ) < ((U_cnt * ((Q - Q / 2 + 1) / 2) : ℕ) : ℝ) := by
      push_cast
      have hpm1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      calc (N_fib : ℝ) * (((p - 1 : ℕ) : ℝ) * (B_const : ℝ) ^ (s - 1))
          ≤ (N_fib : ℝ) * ((p : ℝ) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hpm1 hB_mono (by positivity) (by positivity)) (Nat.cast_nonneg _)
        _ ≤ (N_fib : ℝ) * ((8 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) * (R : ℝ) ^ (ε / 5)) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp_le (by positivity)) (Nat.cast_nonneg _)
        _ = (8 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by ring
        _ ≤ (32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
            have hnn : 0 ≤ (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by positivity
            linarith only [hnn]
        _ < (U_cnt : ℝ) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := mul_lt_mul_of_pos_right hU_gt hQdiv_pos
    exact_mod_cast hr_lt
  obtain ⟨H_fib, d₀, v_fib, d_fib, hHfib_ne, hHfib_card, hHfib_sub, hd0_lo, hd0_hi, hd_Icc_fib,
      _hv_k0_fib, hbuck_fib, hβ_fib⟩ :=
    exists_collision_fiber_subexp hs_pos hp hq_prime hq_inj hq_ne_p hσ_fn he_pos
      hB_pos hQ_ge2 hQ_lt_p hNfib_pos hpigeon
  have hBR2_le_LR3 : B_R ^ (2 : ℕ) ≤ L_R ^ (3 : ℕ) := by
    have h1 : B_R ^ (2 : ℕ) ≤ L_R ^ ((1 : ℝ) / 2) := hBR_sq_le
    have h2 : L_R ^ ((1 : ℝ) / 2) ≤ L_R ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast L_R 3]
      exact Real.rpow_le_rpow_of_exponent_le hLR_ge1 (by norm_num)
    exact le_trans h1 h2
  have hMU_lt : 2 * M_fejer * U_cnt < e₀ := by
    have h1 : (2 * (M_fejer : ℝ)) * ((8 / ε) * Real.log (R : ℝ)) < (R : ℝ) ^ (ε / 6) := by
      have hpos : 0 < (16 / (ε * δ) + 1) * (8 / ε) * Real.log (R : ℝ) := by positivity
      linarith only [hRt7, hpos]
    have h2 : (R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3) ≤ (R : ℝ) ^ ε := by
      rw [← Real.rpow_add hR_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
    have h3 : (2 * (M_fejer : ℝ) * (U_cnt : ℝ)) * ((8 / ε) * Real.log (R : ℝ)) < H := by
      calc (2 * (M_fejer : ℝ) * (U_cnt : ℝ)) * ((8 / ε) * Real.log (R : ℝ))
          = ((2 * (M_fejer : ℝ)) * ((8 / ε) * Real.log (R : ℝ))) * (U_cnt : ℝ) := by ring
        _ < (R : ℝ) ^ (ε / 6) * ((R : ℝ) ^ (ε / 3) * B_R ^ (2 : ℕ)) := by
            have hU_pos : (0 : ℝ) < (U_cnt : ℝ) := by dsimp only [U_cnt]; positivity
            calc _ < (R : ℝ) ^ (ε / 6) * (U_cnt : ℝ) := mul_lt_mul_of_pos_right h1 hU_pos
              _ ≤ (R : ℝ) ^ (ε / 6) * ((R : ℝ) ^ (ε / 3) * B_R ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left hU_le_R3 (by positivity)
        _ = ((R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3)) * B_R ^ (2 : ℕ) := by ring
        _ ≤ (R : ℝ) ^ ε * L_R ^ (3 : ℕ) := mul_le_mul h2 hBR2_le_LR3 (by positivity) (by positivity)
        _ < H := hH_big_full
    have h4 : (2 * (M_fejer : ℝ) * (U_cnt : ℝ)) < (ε / 8) * H / Real.log (R : ℝ) := by
      rw [lt_div_iff₀ hlogR_pos]
      have hmul := mul_lt_mul_of_pos_left h3 (show (0 : ℝ) < ε / 8 by positivity)
      have hsimp : (ε / 8) * ((2 * (M_fejer : ℝ) * (U_cnt : ℝ)) * ((8 / ε) * Real.log (R : ℝ))) =
          (2 * (M_fejer : ℝ) * (U_cnt : ℝ)) * Real.log (R : ℝ) := by field_simp [hε_pos.ne']
      linarith only [hmul, hsimp]
    have h5 : ((2 * M_fejer * U_cnt : ℕ) : ℝ) < (e₀ : ℝ) := by push_cast; exact lt_of_lt_of_le h4 he0_big
    exact_mod_cast h5
  have hN_big_fejer :
      64 * (M_fejer : ℝ) ^ 2 * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ))) * Real.log (X : ℝ) <
      (H_fib.card : ℝ) * (X : ℝ) := by
    have hH_le_U : H_fib.card ≤ U_cnt := by
      have hsub : H_fib ⊆ Finset.Icc 1 U_cnt := fun h hh => Finset.mem_Icc.mpr (hHfib_sub h hh)
      calc H_fib.card ≤ (Finset.Icc 1 U_cnt).card := Finset.card_le_card hsub
        _ = U_cnt := by rw [Nat.card_Icc]; omega
    have hlogH_le : Real.log (H_fib.card : ℝ) ≤ Real.log (R : ℝ) + 2 * B_R := by
      have hle_R : (H_fib.card : ℝ) ≤ (R : ℝ) * B_R ^ (2 : ℕ) := by
        calc (H_fib.card : ℝ) ≤ (U_cnt : ℝ) := by exact_mod_cast hH_le_U
          _ ≤ (R : ℝ) ^ (ε / 3) * B_R ^ (2 : ℕ) := hU_le_R3
          _ ≤ (R : ℝ) ^ (1 : ℝ) * B_R ^ (2 : ℕ) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_le])) (by positivity)
          _ = (R : ℝ) * B_R ^ (2 : ℕ) := by rw [Real.rpow_one]
      have h1 := Real.log_le_log (by exact_mod_cast Finset.card_pos.mpr hHfib_ne) hle_R
      rw [Real.log_mul hR_pos.ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at h1
      have hlogBR : Real.log B_R ≤ B_R := le_trans (Real.log_le_sub_one_of_pos (by linarith only [hBR_ge1])) (by linarith)
      linarith only [h1, hlogBR]
    have hlogX_le : Real.log (X : ℝ) ≤ 11 * Real.log (R : ℝ) * B_R := by
      have hX_le_H : (X : ℝ) ≤ (R : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) := by
        have hX_le_D : (X : ℝ) ≤ (D_tot : ℝ) := by exact_mod_cast Nat.div_le_self D_tot K_step
        have hD_le_2m : (D_tot : ℝ) ≤ 2 * (m : ℝ) := by
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith only [hDtot_le, hη_le, hm_nn]
        have h16_le : 16 / ε ≤ Real.log (R : ℝ) := by
          have h16 : 16 / ε ≤ 1000 / ε := div_le_div_of_nonneg_right (by norm_num) hε_pos.le
          linarith only [hlogR_ge_1000, h16]
        have h2m_le : 2 * (m : ℝ) ≤ H := by
          calc 2 * (m : ℝ) ≤ 2 * ((8 / ε) * (H / Real.log (R : ℝ))) := mul_le_mul_of_nonneg_left hm_le_raw (by norm_num)
            _ = ((16 / ε) / Real.log (R : ℝ)) * H := by ring
            _ ≤ 1 * H := mul_le_mul_of_nonneg_right ((div_le_one hlogR_pos).mpr h16_le) hH_pos.le
            _ = H := one_mul _
        linarith only [hX_le_D, hD_le_2m, h2m_le, hR_H_le]
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) hX_le_H
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      have hlogLR : Real.log L_R ≤ B_R := Real.log_le_log hLR_pos (by linarith)
      have h7 : 7 * Real.log (R : ℝ) ≤ 7 * Real.log (R : ℝ) * B_R := by nlinarith only [hlogR_pos, hBR_ge1]
      have h4 : 4 * Real.log L_R ≤ 4 * Real.log (R : ℝ) * B_R := by nlinarith only [hlogLR, hlogR_ge1, hBR_ge1]
      linarith only [h1, h7, h4]
    have h2logH : 2 + Real.log (H_fib.card : ℝ) ≤ 12 * (Real.log (R : ℝ) * B_R) := by
      have h1 : 2 + Real.log (R : ℝ) + 2 * B_R ≤ 5 * (Real.log (R : ℝ) * B_R) := by nlinarith only [hlogR_ge1, hBR_ge1]
      linarith only [hlogH_le, h1, hlogR_ge1, hBR_ge1]
    have hX_rpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hinner : (X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ)) ≤
        4 * (1 + 12 * C_eX) * (Real.log (R : ℝ) * B_R) * (X : ℝ) := by
      have h1 : 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ)) ≤ 4 * (C_eX * (X : ℝ)) * (12 * (Real.log (R : ℝ) * B_R)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left he0_le_CeX (by norm_num)) h2logH
          (by have := Real.log_nonneg (show (1 : ℝ) ≤ (H_fib.card : ℝ) by exact_mod_cast Finset.card_pos.mpr hHfib_ne); linarith only [this])
          (by positivity)
      have h2 : (X : ℝ) ≤ 4 * (Real.log (R : ℝ) * B_R) * (X : ℝ) := by
        have hLB : 1 ≤ Real.log (R : ℝ) * B_R := by nlinarith only [hlogR_ge1, hBR_ge1]
        nlinarith only [hLB, hX_rpos]
      linarith only [h1, h2, show 4 * (C_eX * (X : ℝ)) * (12 * (Real.log (R : ℝ) * B_R)) =
        48 * C_eX * (Real.log (R : ℝ) * B_R) * (X : ℝ) by ring]
    have hH_ge_R10 : (R : ℝ) ^ (ε / 10) * B_R ^ (2 : ℕ) ≤ (H_fib.card : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hHfib_card)
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    calc 64 * (M_fejer : ℝ) ^ 2 * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ))) * Real.log (X : ℝ)
        ≤ 64 * (M_fejer : ℝ) ^ 2 * (4 * (1 + 12 * C_eX) * (Real.log (R : ℝ) * B_R) * (X : ℝ)) * (11 * Real.log (R : ℝ) * B_R) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinner (by positivity)) hlogX_le hlogX_nn (by positivity)
      _ = (44 * C_fejer * (Real.log (R : ℝ)) ^ 2) * (B_R ^ (2 : ℕ) * (X : ℝ)) := by dsimp only [C_fejer]; ring
      _ < (R : ℝ) ^ (ε / 10) * (B_R ^ (2 : ℕ) * (X : ℝ)) := mul_lt_mul_of_pos_right hRt8 (by positivity)
      _ = ((R : ℝ) ^ (ε / 10) * B_R ^ (2 : ℕ)) * (X : ℝ) := by ring
      _ ≤ (H_fib.card : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right hH_ge_R10 hX_rpos.le
  -- Hit all `N_buck = 2^k_sc * m_blk` uniform buckets via Fejér, then cherry-pick the `r = k_sc * m_blk` multi-scale slots!
  obtain ⟨q_aux, hqaux_mem, hqaux_hit⟩ :=
    exists_prime_hit_all_buckets hNbuck_ge2 he0_pos hX_ge_1e6 H_fib hHfib_ne hHfib_sub hMU_lt hN_big_fejer
  have hqaux_pr : q_aux.Prime := (Finset.mem_filter.mp hqaux_mem).2
  have hqaux_Icc : X / 16 + 1 ≤ q_aux ∧ q_aux ≤ X := Finset.mem_Icc.mp (Finset.mem_filter.mp hqaux_mem).1
  choose h_buck hh_buck_mem hh_buck_lo hh_buck_hi using hqaux_hit
  let pickBuck : Fin (k_sc * m_blk) → Fin N_buck := fun idx =>
    ⟨2 ^ (k_sc - idx.val / m_blk) * (idx.val % m_blk), by
      have hdiv : idx.val / m_blk < k_sc := (Nat.div_lt_iff_lt_mul (by omega : 0 < m_blk)).mpr (by simpa only [mul_comm] using idx.isLt)
      have hmod : idx.val % m_blk < m_blk := Nat.mod_lt idx.val (by omega)
      have hpow_le : 2 ^ (k_sc - idx.val / m_blk) ≤ 2 ^ k_sc := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      have hpow_pos : 0 < 2 ^ (k_sc - idx.val / m_blk) := Nat.pos_of_ne_zero (by positivity)
      calc 2 ^ (k_sc - idx.val / m_blk) * (idx.val % m_blk)
          < 2 ^ (k_sc - idx.val / m_blk) * m_blk := Nat.mul_lt_mul_of_pos_left hmod hpow_pos
        _ ≤ 2 ^ k_sc * m_blk := Nat.mul_le_mul_right m_blk hpow_le⟩
  let mkIdx : Fin k_sc → Fin m_blk → Fin (k_sc * m_blk) := fun i t =>
    ⟨i.val * m_blk + t.val, by
      have h1 : i.val + 1 ≤ k_sc := i.isLt
      have h2 : i.val * m_blk + m_blk = (i.val + 1) * m_blk := by ring
      have h3 : (i.val + 1) * m_blk ≤ k_sc * m_blk := Nat.mul_le_mul_right m_blk h1
      omega⟩
  have hpick_blk : ∀ (i : Fin k_sc) (t : Fin m_blk),
      (pickBuck (mkIdx i t)).val = 2 ^ (k_sc - i.val) * t.val := fun i t => by
    dsimp only [pickBuck, mkIdx]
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
  have hξ_max_le_R2 : (U_cnt : ℝ) / (e₀ : ℝ) ≤ (R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2) := by
    have h1 : (8 / ε) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) := by
      have hpos : 0 ≤ (2 * (M_fejer : ℝ) + 16 / (ε * δ)) * (8 / ε) * Real.log (R : ℝ) := by positivity
      linarith only [hRt7, hpos]
    have hpow : (R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3) = (R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ ε := by
      rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; ring
    have hLR_pow : L_R ^ (-(5 : ℝ) / 2) * L_R ^ (3 : ℕ) = L_R ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast L_R 3, ← Real.rpow_add hLR_pos]; congr 1; norm_num
    have he0_rpos : (0 : ℝ) < (e₀ : ℝ) := by exact_mod_cast he0_pos
    rw [div_le_iff₀ he0_rpos]
    have h2 : (U_cnt : ℝ) ≤ ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * ((ε / 8) * H / Real.log (R : ℝ)) := by
      rw [show ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * ((ε / 8) * H / Real.log (R : ℝ)) =
          (((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * H) / ((8 / ε) * Real.log (R : ℝ)) by field_simp [hε_pos.ne', hlogR_pos.ne'],
          le_div_iff₀ (by positivity)]
      calc (U_cnt : ℝ) * ((8 / ε) * Real.log (R : ℝ))
          ≤ ((R : ℝ) ^ (ε / 3) * B_R ^ (2 : ℕ)) * (R : ℝ) ^ (ε / 6) := mul_le_mul hU_le_R3 h1 (by positivity) (by positivity)
        _ = ((R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3)) * B_R ^ (2 : ℕ) := by ring
        _ ≤ ((R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ ε) * L_R ^ ((1 : ℝ) / 2) := by
            rw [hpow]; exact mul_le_mul_of_nonneg_left hBR_sq_le (by positivity)
        _ = ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * ((R : ℝ) ^ ε * L_R ^ (3 : ℕ)) := by
            rw [← hLR_pow]; ring
        _ ≤ ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * H := mul_le_mul_of_nonneg_left hH_big_full.le (by positivity)
    exact le_trans h2 (mul_le_mul_of_nonneg_left he0_big (by positivity))
  have hξ_max_le_δhalf : (U_cnt : ℝ) / (e₀ : ℝ) ≤ δ / 2 := by
    have h1 : (2 / δ) * ((8 / ε) * Real.log (R : ℝ)) ≤ (R : ℝ) ^ (ε / 6) := by
      have hpos : 0 ≤ (2 * (M_fejer : ℝ) + 1) * (8 / ε) * Real.log (R : ℝ) := by positivity
      have h2le : 2 / δ ≤ 16 / (ε * δ) := by
        rw [div_le_div_iff₀ hδ_pos (by positivity)]
        have : 2 * ε ≤ 16 := by linarith only [hε_le]
        nlinarith only [this, hδ_pos]
      have h3 : (2 / δ) * ((8 / ε) * Real.log (R : ℝ)) ≤ (16 / (ε * δ)) * ((8 / ε) * Real.log (R : ℝ)) :=
        mul_le_mul_of_nonneg_right h2le (by positivity)
      linarith only [hRt7, hpos, h3]
    have hpow : (R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3) ≤ (R : ℝ) ^ ε := by
      rw [← Real.rpow_add hR_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
    have he0_rpos : (0 : ℝ) < (e₀ : ℝ) := by exact_mod_cast he0_pos
    rw [div_le_iff₀ he0_rpos]
    have h2 : (U_cnt : ℝ) ≤ (δ / 2) * ((ε / 8) * H / Real.log (R : ℝ)) := by
      rw [show (δ / 2) * ((ε / 8) * H / Real.log (R : ℝ)) =
          H / ((2 / δ) * ((8 / ε) * Real.log (R : ℝ))) by field_simp [hδ_pos.ne', hε_pos.ne', hlogR_pos.ne'],
          le_div_iff₀ (by positivity)]
      calc (U_cnt : ℝ) * ((2 / δ) * ((8 / ε) * Real.log (R : ℝ)))
          ≤ ((R : ℝ) ^ (ε / 3) * B_R ^ (2 : ℕ)) * (R : ℝ) ^ (ε / 6) := mul_le_mul hU_le_R3 h1 (by positivity) (by positivity)
        _ = ((R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3)) * B_R ^ (2 : ℕ) := by ring
        _ ≤ (R : ℝ) ^ ε * L_R ^ (3 : ℕ) := mul_le_mul hpow hBR2_le_LR3 (by positivity) (by positivity)
        _ ≤ H := hH_big_full.le
    exact le_trans h2 (mul_le_mul_of_nonneg_left he0_big (by positivity))
  -- Apply Multi-Scale Cascading Unimodular Lucas Zero-Free Theorem!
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
      have hK_ne : (K_step : ℝ) ≠ 0 := by linarith only [hK_ge80]
      have h2_ne : (2 : ℝ) ^ i.val ≠ 0 := by positivity
      calc (((D_tot - 1) / q_aux + 1 : ℕ) : ℝ) * Δ i
          ≤ (16 * (K_step : ℝ)) * (2 / ((2 : ℝ) ^ i.val * (m_blk : ℝ))) :=
            mul_le_mul_of_nonneg_right hdiv_r (by dsimp only [Δ]; positivity)
        _ = 1 / (4 * (2 : ℝ) ^ i.val) := by
            dsimp only [m_blk]; push_cast; field_simp [hK_ne, h2_ne]; ring
    have h2k_gt : 256 / ε < (2 : ℝ) ^ k_sc := by
      have h1 : ⌈256 / ε⌉₊ + 1 ≤ 2 ^ Nat.clog 2 (⌈256 / ε⌉₊ + 1) := Nat.le_pow_clog (by norm_num) _
      have h2 : 2 ^ Nat.clog 2 (⌈256 / ε⌉₊ + 1) ≤ 2 ^ k_sc :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _)
      have h3 : (⌈256 / ε⌉₊ : ℝ) + 1 ≤ (2 : ℝ) ^ k_sc := by exact_mod_cast le_trans h1 h2
      have h4 : 256 / ε ≤ (⌈256 / ε⌉₊ : ℝ) := Nat.le_ceil _
      linarith only [h3, h4]
    have hstep_last : (((D_tot - 1) / q_aux + 1 : ℕ) : ℝ) * Δ ⟨k_sc - 1, by omega⟩ ≤ δ' / 2 := by
      have h1 := hstep_gen ⟨k_sc - 1, by omega⟩
      dsimp only at h1
      have hpow_eq : (2 : ℝ) ^ k_sc = 2 * (2 : ℝ) ^ (k_sc - 1) := by
        conv_lhs => rw [show k_sc = (k_sc - 1) + 1 by omega]
        rw [pow_succ]; ring
      have h2 : 1 / (4 * (2 : ℝ) ^ (k_sc - 1)) ≤ ε / 512 := by
        rw [show 4 * (2 : ℝ) ^ (k_sc - 1) = 2 * (2 : ℝ) ^ k_sc by linarith only [hpow_eq],
            div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_lt_iff₀ hε_pos).mp h2k_gt
        linarith only [this]
      linarith only [h1, h2, hδ_ge_lin, hδ'_ge, hε_pos]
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
    have hα_lo : ∀ i : Fin k_sc, Int.fract ((q_aux : ℝ) * ξ (mkIdx i ⟨0, hmblk_pos⟩)) ≤ Δ i := fun i => by
      rw [hqξ_eq]
      have hhi := hh_buck_hi (pickBuck (mkIdx i ⟨0, hmblk_pos⟩))
      rw [hpick_blk i ⟨0, hmblk_pos⟩] at hhi
      simp only [mul_zero, Nat.cast_zero, zero_add] at hhi
      have h2i_le : (2 : ℝ) ^ i.val ≤ (2 : ℝ) ^ k_sc :=
        pow_le_pow_right₀ (by norm_num) (by omega : i.val ≤ k_sc)
      have h1 : 1 / (N_buck : ℝ) ≤ 2 / ((2 : ℝ) ^ i.val * (m_blk : ℝ)) := by
        rw [hNbuck_cast, div_le_div_iff₀ (by positivity) (by positivity)]
        have hm_rpos : (0 : ℝ) < (m_blk : ℝ) := by exact_mod_cast hmblk_pos
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k_sc := by positivity
        nlinarith only [h2i_le, hm_rpos, h2k_pos]
      exact le_trans hhi.le h1
    have hα_mono : ∀ (i : Fin k_sc) (t : Fin m_blk) (ht : t.val + 1 < m_blk),
        Int.fract ((q_aux : ℝ) * ξ (mkIdx i t)) ≤ Int.fract ((q_aux : ℝ) * ξ (mkIdx i ⟨t.val + 1, ht⟩)) := fun i t ht => by
      rw [hqξ_eq, hqξ_eq]
      have hhi := hh_buck_hi (pickBuck (mkIdx i t))
      have hlo := hh_buck_lo (pickBuck (mkIdx i ⟨t.val + 1, ht⟩))
      rw [hpick_blk] at hhi hlo
      have hle_num : ((2 ^ (k_sc - i.val) * t.val : ℕ) : ℝ) + 1 ≤ ((2 ^ (k_sc - i.val) * (t.val + 1) : ℕ) : ℝ) := by
        have h1 : 1 ≤ 2 ^ (k_sc - i.val) := Nat.one_le_pow _ _ (by norm_num)
        have h2 : 2 ^ (k_sc - i.val) * t.val + 1 ≤ 2 ^ (k_sc - i.val) * (t.val + 1) := by
          rw [mul_add, mul_one]; omega
        exact_mod_cast h2
      have hdiv := div_le_div_of_nonneg_right hle_num (Nat.cast_nonneg N_buck)
      linarith only [hhi, hlo, hdiv]
    have hα_gap : ∀ (i : Fin k_sc) (t : Fin m_blk) (ht : t.val + 1 < m_blk),
        Int.fract ((q_aux : ℝ) * ξ (mkIdx i ⟨t.val + 1, ht⟩)) - Int.fract ((q_aux : ℝ) * ξ (mkIdx i t)) ≤ Δ i := fun i t ht => by
      rw [hqξ_eq, hqξ_eq]
      have hlo := hh_buck_lo (pickBuck (mkIdx i t))
      have hhi := hh_buck_hi (pickBuck (mkIdx i ⟨t.val + 1, ht⟩))
      rw [hpick_blk] at hlo hhi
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
    have hα_hi : ∀ i : Fin k_sc, ρ i - Δ i ≤ Int.fract ((q_aux : ℝ) * ξ (mkIdx i ⟨m_blk - 1, by omega⟩)) := fun i => by
      rw [hqξ_eq]
      have hlo := hh_buck_lo (pickBuck (mkIdx i ⟨m_blk - 1, by omega⟩))
      rw [hpick_blk] at hlo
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
    exact multiscale_cascading_lucas_zero_free hk_pos hmblk_pos (by dsimp only [D_tot, D₀]; omega : 1 ≤ D_tot) hqaux_pr
      ξ δ' hδ'_pos hδ'_lt1 ρ Δ (by dsimp only [ρ]; norm_num) (fun i => by dsimp only [Δ]; positivity)
      hstep_last hstep_link hα_lo hα_mono hα_gap hα_hi P hP0 hPdeg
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
  have hL_le_m118 : (L : ℝ) ≤ (1 + τ / 20) * (m : ℝ) := by
    have hq_le_DK : (q_aux : ℝ) ≤ (D_tot : ℝ) / (K_step : ℝ) := by
      have h1 : q_aux ≤ D_tot / K_step := hqaux_Icc.2
      have h2 : K_step * q_aux ≤ D_tot := le_trans (Nat.mul_le_mul_left K_step h1) (Nat.mul_div_le D_tot K_step)
      rw [le_div_iff₀ (by exact_mod_cast hK_pos : (0 : ℝ) < (K_step : ℝ))]
      have h3 : (K_step : ℝ) * (q_aux : ℝ) ≤ (D_tot : ℝ) := by exact_mod_cast h2
      linarith only [h3]
    have hkq_le_tau : (k_sc : ℝ) * (q_aux : ℝ) ≤ (τ / 40) * (D_tot : ℝ) := by
      have hk_rpos : (0 : ℝ) < (k_sc : ℝ) := by exact_mod_cast hk_pos
      calc (k_sc : ℝ) * (q_aux : ℝ)
          ≤ (k_sc : ℝ) * ((D_tot : ℝ) / (K_step : ℝ)) := mul_le_mul_of_nonneg_left hq_le_DK hk_rpos.le
        _ ≤ (k_sc : ℝ) * ((D_tot : ℝ) / (40 * (k_sc : ℝ) / τ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hK_ge_real) hk_rpos.le
        _ = (τ / 40) * (D_tot : ℝ) := by field_simp [hτ_pos.ne', hk_rpos.ne']
    have h1_le_m : (1 : ℝ) ≤ (τ / 100) * (m : ℝ) := by
      have hm1 : (100 / τ) ≤ (m : ℝ) := by
        have h100 : 100 / τ ≤ 10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η := by
          rw [div_le_div_iff₀ hτ_pos hη_pos]
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
          have hKr : (80 : ℝ) ≤ (K_step : ℝ) * (r : ℝ) := by nlinarith only [hK_ge80, hr1]
          dsimp only [η]; nlinarith only [hKr, hτ_pos]
        exact le_trans h100 hm_big
      have h2 := mul_le_mul_of_nonneg_left hm1 (show (0 : ℝ) ≤ τ / 100 by positivity)
      have h3 : (τ / 100) * (100 / τ) = 1 := by field_simp [hτ_pos.ne']
      linarith only [h2, h3]
    have hL_r : (L : ℝ) = (D_tot : ℝ) + (k_sc : ℝ) * (q_aux : ℝ) + 1 := by dsimp only [L]; push_cast; ring
    have hD_prod : (1 + τ / 40) * (1 + η) ≤ 1 + 4 * τ / 100 := by
      dsimp only [η]; nlinarith only [hτ_pos, hτ_le_half]
    calc (L : ℝ) = (D_tot : ℝ) + (k_sc : ℝ) * (q_aux : ℝ) + 1 := hL_r
      _ ≤ (1 + τ / 40) * (D_tot : ℝ) + (τ / 100) * (m : ℝ) := by linarith only [hkq_le_tau, h1_le_m]
      _ ≤ (1 + τ / 40) * ((1 + η) * (m : ℝ)) + (τ / 100) * (m : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left hDtot_le (show (0 : ℝ) ≤ 1 + τ / 40 by positivity)]
      _ ≤ (1 + 4 * τ / 100) * (m : ℝ) + (τ / 100) * (m : ℝ) := by
          linarith [mul_le_mul_of_nonneg_right hD_prod (Nat.cast_nonneg (α := ℝ) m)]
      _ = (1 + τ / 20) * (m : ℝ) := by ring
  have hL_le_2m : (L : ℝ) ≤ 2 * (m : ℝ) := by
    have : 1 + τ / 20 ≤ 2 := by linarith only [hτ_le_half]
    exact le_trans hL_le_m118 (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg m))
  have hNK1_le : (N : ℝ) / (K₁ : ℝ) ≤ C_NK := by
    have hD0_le : (D₀ : ℝ) ≤ 2 * (m : ℝ) := by
      dsimp only [D₀]; push_cast
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith only [hD1_le, hη_le, hm_nn]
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
    have hLlogQ_le : (L : ℝ) * Real.log (Q : ℝ) ≤ (1 + τ / 20) * (1 - τ) * (γ * H) := by
      calc (L : ℝ) * Real.log (Q : ℝ)
          ≤ ((1 + τ / 20) * (m : ℝ)) * ((1 - τ) * Real.log (p : ℝ)) :=
            mul_le_mul hL_le_m118 hlogQ_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))) (by positivity)
        _ = (1 + τ / 20) * (1 - τ) * ((m : ℝ) * Real.log (p : ℝ)) := by ring
        _ = (1 + τ / 20) * (1 - τ) * (γ * H) := by rw [hmp_eq]
    have hcoeff : 10 * M_bud ≤ (1 - τ / 5 - (1 + τ / 20) * (1 - τ)) * γ := by
      have h1 : (3 / 4) * τ ≤ 1 - τ / 5 - (1 + τ / 20) * (1 - τ) := by nlinarith only [hτ_pos]
      dsimp only [M_bud]; nlinarith only [h1, hτ_pos, hγ_pos]
    have h1 := mul_le_mul_of_nonneg_right hcoeff hH_pos.le
    dsimp only [δ]
    nlinarith only [h1, hLlogQ_le, hH_pos, hγ_pos]
  have herr1 : ((N : ℝ) / (K₁ : ℝ)) * Real.log (N : ℝ) ≤ M_bud * H := by
    have hlogN_le : Real.log (N : ℝ) ≤ (12 * (r : ℝ) + 2) * Real.log (R : ℝ) * B_R := by
      have hN_le2 : (N : ℝ) ≤ (R : ℝ) ^ (8 * r + 1) * L_R ^ (4 * r) := by
        have hD1m_r : (D₁ : ℝ) ≤ (m : ℝ) := by
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith only [hD1_le, hη_le, hm_nn]
        have hD1m : D₁ ≤ m := by exact_mod_cast hD1m_r
        have hK0_le : K₀ ≤ (2 * m) ^ r := le_trans (card_simplexR_le_pow r D₀) (Nat.pow_le_pow_left (by dsimp only [D₀]; omega) r)
        have hK1_le : K₁ ≤ (2 * m) ^ r := le_trans (card_simplexR_le_pow r D₁) (Nat.pow_le_pow_left (by omega) r)
        have hm_le_H : (m : ℝ) ≤ (R : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) := by
          have h1 : (m : ℝ) * Real.log (p : ℝ) ≤ H := (div_le_one hH_pos).mp hγ_le1
          have hlp1 : 1 ≤ Real.log (p : ℝ) := by
            have h1' := mul_le_mul_of_nonneg_left hlogR_ge_1000 (show (0 : ℝ) ≤ ε / 8 by positivity)
            have h2' : (ε / 8) * (1000 / ε) = 125 := by field_simp [hε_pos.ne']; norm_num
            linarith only [hlogp_ge, h1', h2']
          nlinarith only [h1, hlp1, hR_H_le]
        have h2m_le : 2 * (m : ℝ) ≤ (R : ℝ) ^ (8 : ℕ) * L_R ^ (4 : ℕ) := by
          have hR8 : 2 * (R : ℝ) ^ (7 : ℕ) ≤ (R : ℝ) ^ (8 : ℕ) := by
            have hp7 : (0 : ℝ) < (R : ℝ) ^ (7 : ℕ) := pow_pos hR_pos 7
            have hpow8 : (R : ℝ) ^ (8 : ℕ) = (R : ℝ) * (R : ℝ) ^ (7 : ℕ) := by ring
            nlinarith only [hR_ge2, hp7, hpow8]
          calc 2 * (m : ℝ) ≤ 2 * ((R : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ)) := by linarith only [hm_le_H]
            _ = (2 * (R : ℝ) ^ (7 : ℕ)) * L_R ^ (4 : ℕ) := by ring
            _ ≤ (R : ℝ) ^ (8 : ℕ) * L_R ^ (4 : ℕ) := mul_le_mul_of_nonneg_right hR8 (by positivity)
        have hN_r : (N : ℝ) ≤ 2 * (2 * (m : ℝ)) ^ r := by exact_mod_cast (by dsimp only [N]; omega : N ≤ 2 * (2 * m) ^ r)
        calc (N : ℝ) ≤ 2 * (2 * (m : ℝ)) ^ r := hN_r
          _ ≤ (R : ℝ) * ((R : ℝ) ^ (8 : ℕ) * L_R ^ (4 : ℕ)) ^ r :=
              mul_le_mul hR_ge2 (pow_le_pow_left₀ (by positivity) h2m_le r) (by positivity) hR_pos.le
          _ = (R : ℝ) ^ (8 * r + 1) * L_R ^ (4 * r) := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      have hN_pos : (0 : ℝ) < (N : ℝ) := by
        have : 1 ≤ N := by dsimp only [N]; have := card_simplexR_pos (r := r) hD1_pos; omega
        exact_mod_cast this
      have h1 := Real.log_le_log hN_pos hN_le2
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      have hlogLR : Real.log L_R ≤ B_R := Real.log_le_log hLR_pos (by linarith)
      have ha : (8 * (r : ℝ) + 1) * Real.log (R : ℝ) ≤ (8 * (r : ℝ) + 2) * Real.log (R : ℝ) * B_R := by
        have hnn : 0 ≤ (8 * (r : ℝ) + 1) * Real.log (R : ℝ) := by positivity
        nlinarith only [hnn, hBR_ge1, hlogR_pos]
      have hb : 4 * (r : ℝ) * Real.log L_R ≤ 4 * (r : ℝ) * Real.log (R : ℝ) * B_R := by
        have hnn : 0 ≤ 4 * (r : ℝ) := by positivity
        have h1' : Real.log L_R ≤ Real.log (R : ℝ) * B_R := by nlinarith only [hlogLR, hlogR_ge1, hBR_ge1]
        have h2' := mul_le_mul_of_nonneg_left h1' hnn
        linarith only [h2', show 4 * (r : ℝ) * (Real.log (R : ℝ) * B_R) = 4 * (r : ℝ) * Real.log (R : ℝ) * B_R by ring]
      linarith only [h1, ha, hb]
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ N := by dsimp only [N]; have := card_simplexR_pos (r := r) hD1_pos; omega
      exact_mod_cast this
    have hBR_le_LR3 : B_R ≤ L_R ^ (3 : ℕ) := by
      have hsq : L_R ≤ L_R ^ (2 : ℕ) := by nlinarith only [hLR_ge1]
      have h1 : L_R ≤ L_R ^ (3 : ℕ) := by nlinarith only [hLR_ge1, hsq]
      exact le_trans hBR_le_LR h1
    calc ((N : ℝ) / (K₁ : ℝ)) * Real.log (N : ℝ)
        ≤ C_NK * ((12 * (r : ℝ) + 2) * Real.log (R : ℝ) * B_R) :=
          mul_le_mul hNK1_le hlogN_le (Real.log_nonneg hN_ge1) (by linarith only [hCNK_ge1])
      _ = (C_NK * (12 * (r : ℝ) + 2)) * Real.log (R : ℝ) * B_R := by ring
      _ ≤ ((12 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ)) * L_R ^ (3 : ℕ) := by
          have : C_NK * (12 * (r : ℝ) + 2) ≤ 12 * C_NK * ((r : ℝ) + 2) + 2 := by nlinarith only [hCNK_ge1]
          exact mul_le_mul (mul_le_mul_of_nonneg_right this hlogR_pos.le) hBR_le_LR3 (by linarith only [hBR_ge1]) (by positivity)
      _ ≤ (M_bud * (R : ℝ) ^ ε) * L_R ^ (3 : ℕ) :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hMbud_pos).mp hRt3 |>.trans (by ring_nf; rfl)) (by positivity)
      _ = M_bud * ((R : ℝ) ^ ε * L_R ^ (3 : ℕ)) := by ring
      _ ≤ M_bud * H := mul_le_mul_of_nonneg_left hH_big_full.le hMbud_pos.le
  have herr2 : ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2 ≤ M_bud * H := by
    have hlog2_le1 : Real.log 2 ≤ 1 := log_two_lt_one_m118.le
    have hlogR_ge : C_NK * 16 / (ε * M_bud) ≤ Real.log (R : ℝ) := le_trans (le_max_right _ _) hR_log_big
    calc ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2
        ≤ C_NK * (2 * ((8 / ε) * (H / Real.log (R : ℝ)))) * 1 := by
          refine mul_le_mul ?_ hlog2_le1 (Real.log_nonneg (by norm_num)) (by positivity)
          exact mul_le_mul hNK1_le (le_trans hL_le_2m (mul_le_mul_of_nonneg_left hm_le_raw (by norm_num)))
            (Nat.cast_nonneg L) (by linarith only [hCNK_ge1])
      _ = (C_NK * 16 / (ε * Real.log (R : ℝ))) * H := by ring
      _ ≤ M_bud * H := by
          refine mul_le_mul_of_nonneg_right ?_ hH_pos.le
          rw [div_le_iff₀ (mul_pos hε_pos hlogR_pos)]
          have h1 := (div_le_iff₀ (mul_pos hε_pos hMbud_pos)).mp hlogR_ge
          linarith only [h1]
  have herr3 : (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ M_bud * H := by
    have hlog_a0b0_nn : 0 ≤ Real.log ((a₀ : ℝ) * (b₀ : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by nlinarith only [ha0_pos, hb0_pos] : 1 ≤ a₀ * b₀))
    have hL_H : (L : ℝ) ≤ (16 / ε) * H := by
      calc (L : ℝ) ≤ 2 * ((8 / ε) * (H / Real.log (R : ℝ))) :=
            le_trans hL_le_2m (mul_le_mul_of_nonneg_left hm_le_raw (by norm_num))
        _ = (16 / ε) * (H / Real.log (R : ℝ)) := by ring
        _ ≤ (16 / ε) * H := mul_le_mul_of_nonneg_left (div_le_self hH_pos.le hlogR_ge1) (by positivity)
    have hξL_le : ((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) ≤ (16 / ε) * ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * H := by
      calc ((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ)
          ≤ ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * ((16 / ε) * H) :=
            mul_le_mul hξ_max_le_R2 hL_H (Nat.cast_nonneg L) (by positivity)
        _ = (16 / ε) * ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * H := by ring
    have h1_le_H : 1 + δ ≤ 3 * ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * H := by
      have hpow : (R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ ε = (R : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_add hR_pos]; congr 1; ring
      have hLR_pow : L_R ^ (-(5 : ℝ) / 2) * L_R ^ (3 : ℕ) = L_R ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast L_R 3, ← Real.rpow_add hLR_pos]; congr 1; norm_num
      have hge1 : 1 ≤ (R : ℝ) ^ (ε / 2) * L_R ^ ((1 : ℝ) / 2) := by
        have ha : 1 ≤ (R : ℝ) ^ (ε / 2) := Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity)
        have hb : 1 ≤ L_R ^ ((1 : ℝ) / 2) := Real.one_le_rpow hLR_ge1 (by norm_num)
        nlinarith only [ha, hb]
      have hle : 1 ≤ ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * H := by
        calc (1 : ℝ) ≤ (R : ℝ) ^ (ε / 2) * L_R ^ ((1 : ℝ) / 2) := hge1
          _ = ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * ((R : ℝ) ^ ε * L_R ^ (3 : ℕ)) := by
              rw [← hpow, ← hLR_pow]; ring
          _ ≤ ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * H :=
              mul_le_mul_of_nonneg_left hH_big_full.le (by positivity)
      linarith only [hle, hδ_lt1]
    have hpow_comb : (R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ (ε / 4) = ((R : ℝ) ^ (ε / 4))⁻¹ := by
      rw [← Real.rpow_add hR_pos, ← Real.rpow_neg hR_pos.le]; congr 1; ring
    have hLR_cancel : L_R ^ (-(5 : ℝ) / 2) * L_R ^ ((5 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hLR_pos, show -(5 : ℝ) / 2 + (5 : ℝ) / 2 = 0 by norm_num, Real.rpow_zero]
    calc (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ))
        = (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + (1 + δ)) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by ring
      _ ≤ ((16 / ε + 3) * ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * H) * ((R : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2)) :=
          mul_le_mul (by linarith only [hξL_le, h1_le_H]) hlog_a0b0_le hlog_a0b0_nn (by positivity)
      _ = ((16 / ε + 3) * ((R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ (ε / 4)) * (L_R ^ (-(5 : ℝ) / 2) * L_R ^ ((5 : ℝ) / 2))) * H := by ring
      _ = ((16 / ε + 3) / (R : ℝ) ^ (ε / 4)) * H := by rw [hpow_comb, hLR_cancel, mul_one, div_eq_mul_inv (16 / ε + 3)]
      _ ≤ M_bud * H := by
          refine mul_le_mul_of_nonneg_right ?_ hH_pos.le
          rw [div_le_iff₀ (Real.rpow_pos_of_pos hR_pos _)]
          have h1 := (div_le_iff₀ hMbud_pos).mp hRt2; linarith only [h1]
  have herr4 : δ * |Real.log ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))))| ≤ M_bud * H := by
    have hα_r_eq : (a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))) = (x : ℝ) / (y : ℝ) := by
      have hq_cast := congrArg (Rat.cast : ℚ → ℝ) hα_val_eq
      push_cast at hq_cast
      have hs_ne : (s_α : ℝ) ≠ 0 := by rcases hs_α with h | h <;> rw [h] <;> norm_num
      have h1 : (s_α : ℝ) * ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ)))) =
          (s_α : ℝ) * ((x : ℝ) / (y : ℝ)) := by linear_combination hq_cast
      exact mul_left_cancel₀ hs_ne h1
    rw [hα_r_eq, Real.log_div (by exact_mod_cast (by omega : x ≠ 0)) (by exact_mod_cast (by omega : y ≠ 0))]
    have habs_le : |Real.log (x : ℝ) - Real.log (y : ℝ)| ≤ (R : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) := by
      rw [abs_le]; constructor <;> linarith only [hx_le_H, hy_le_H, hgap_x, hgap_y]
    have hpow_le : (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 16) ≤ (R : ℝ) ^ ε := by
      rw [← Real.rpow_add hR_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
    have hLR52 : L_R ^ ((5 : ℝ) / 2) ≤ L_R ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast L_R 3]
      exact Real.rpow_le_rpow_of_exponent_le hLR_ge1 (by norm_num)
    calc δ * |Real.log (x : ℝ) - Real.log (y : ℝ)|
        ≤ 1 * ((R : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2)) := mul_le_mul hδ_lt1.le habs_le (abs_nonneg _) (by norm_num)
      _ ≤ (M_bud * (R : ℝ) ^ (ε / 12)) * ((R : ℝ) ^ (ε / 16) * L_R ^ (3 : ℕ)) := by
          refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hLR52 (by positivity)) (by positivity) (by positivity)
          have h1 : 30 ≤ M_bud * (R : ℝ) ^ (ε / 12) := by
            have := (div_le_iff₀ hMbud_pos).mp hRt1; linarith only [this]
          linarith only [h1]
      _ = M_bud * (((R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 16)) * L_R ^ (3 : ℕ)) := by ring
      _ ≤ M_bud * ((R : ℝ) ^ ε * L_R ^ (3 : ℕ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (by positivity)) hMbud_pos.le
      _ ≤ M_bud * H := mul_le_mul_of_nonneg_left hH_big_full.le hMbud_pos.le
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
    have hB_big : 32 / (ε * M_bud) ≤ (B_const : ℝ) := by
      have h1 : 64 / (ε * M_bud) ≤ (B_const : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 1 (⌈64 / (ε * M_bud)⌉₊ + 1)))
      have h32 : 32 / (ε * M_bud) ≤ 64 / (ε * M_bud) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith only [h1, h32]
    have hterm1 : (2 * (L : ℝ) / (B_const : ℝ)) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) ≤ M_bud * H := by
      calc (2 * (L : ℝ) / (B_const : ℝ)) * (∑ k : Fin s, Real.log (q_fn k : ℝ))
          ≤ (2 * (2 * ((8 / ε) * (H / Real.log (R : ℝ)))) / (B_const : ℝ)) * Real.log (R : ℝ) := by
            refine mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (le_trans hL_le_2m (mul_le_mul_of_nonneg_left hm_le_raw (by norm_num))) (by norm_num)) (by positivity))
              hWall_le hWall_nn (by positivity)
        _ = (32 / (ε * (B_const : ℝ))) * H := by
            field_simp [hlogR_pos.ne', hε_pos.ne', (show (0 : ℝ) < (B_const : ℝ) by exact_mod_cast hB_pos).ne']; ring
        _ ≤ M_bud * H := by
            refine mul_le_mul_of_nonneg_right ?_ hH_pos.le
            have hB_rpos : (0 : ℝ) < (B_const : ℝ) := by exact_mod_cast hB_pos
            rw [div_le_iff₀ (mul_pos hε_pos hB_rpos)]
            have h1 := (div_le_iff₀ (mul_pos hε_pos hMbud_pos)).mp hB_big
            linarith only [h1]
    have hterm2 : Real.log (R : ℝ) ≤ M_bud * H := by
      have h1 : (12 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) ≤ M_bud * (R : ℝ) ^ ε := by
        have h1' := (div_le_iff₀ hMbud_pos).mp hRt3; linarith only [h1']
      have h2 : Real.log (R : ℝ) ≤ (12 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) := by
        have : 1 ≤ 12 * C_NK * ((r : ℝ) + 2) + 2 := by nlinarith only [hCNK_ge1, hr_rpos]
        nlinarith only [this, hlogR_pos]
      exact le_trans (le_trans h2 h1) (mul_le_mul_of_nonneg_left hH_big.le hMbud_pos.le)
    linarith only [hterm1, hterm2, hWall_le]
  have hδW_le : δ * max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
      (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤ δ * H :=
    mul_le_mul_of_nonneg_left hmaxW_le hδ_pos.le
  nlinarith only [hδW_le, hmargin, herr1, herr2, herr3, herr4, herr5, hMbud_pos, hH_pos]

set_option maxHeartbeats 3200000 in
/-- **공개 범용 부분집합 전단 모순 정리 (`subset_sheared_abc_contradiction`)**:
임의의 서로소 `a + b = c`와 임의의 소인수 부분집합 `P_hi ⊆ (a * b * c).primeFactors`
(`R_sq = ∏ q ∈ P_hi, q > exp(exp(10^40))`)에 대해, 동적 `ε = 4000000 * (L3^3 / L2)` 및
임의의 외부 스케일 `L_R ≥ max 1 (log R_sq)` (`(log(L_R + 2))^2 ≤ L_R^(1/2)`)에서
아르키메데스 간격, 여집합+평활부 합, 상계 `H ≤ R_sq^7 * L_R^4`, 및 하계 `R_sq^ε * L_R^3 < H`가
동시에 성립하면 모순(`False`)이다! -/
theorem subset_sheared_abc_contradiction
    {a b c_nat R_sq : ℕ} {P_hi : Finset ℕ} {ε L_R : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c_nat)
    (hP_hi_sub : P_hi ⊆ (a * b * c_nat).primeFactors)
    (hR_eq : R_sq = ∏ q ∈ P_hi, q)
    (hRsq_gt_real : Real.exp (Real.exp ((10 : ℝ) ^ 40)) < (R_sq : ℝ))
    (hε_eq : ε = 4000000 * ((log3R (R_sq : ℝ)) ^ (3 : ℕ) / log2R (R_sq : ℝ)))
    (hLR_ge1 : 1 ≤ L_R) (hLR_ge_L : Real.log (R_sq : ℝ) ≤ L_R)
    (hBR_sq_le : (Real.log (L_R + 2)) ^ (2 : ℕ) ≤ L_R ^ ((1 : ℝ) / 2))
    (hH_big_full : (R_sq : ℝ) ^ ε * L_R ^ (3 : ℕ) < Real.log (c_nat : ℝ))
    (hH_upper : Real.log (c_nat : ℝ) ≤ (R_sq : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ))
    (hgap_a' : Real.log (c_nat : ℝ) - Real.log (a : ℝ) ≤
      (R_sq : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2))
    (hgap_b' : Real.log (c_nat : ℝ) - Real.log (b : ℝ) ≤
      (R_sq : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2))
    (hsmooth : ∑ q ∈ (a * b * c_nat).primeFactors.filter (fun q : ℕ =>
          q ∉ P_hi ∨ (q : ℝ) ≤ (R_sq : ℝ) ^ (ε / 8)),
        ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ) ≤
      (R_sq : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2)) :
    False := by
  have hc1 : 1 ≤ c_nat := by omega
  have hcop_ac : a.Coprime c_nat := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c_nat := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hRsq_pos_nat : 1 ≤ R_sq := by
    rw [hR_eq]
    exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
      (Nat.prime_of_mem_primeFactors (hP_hi_sub hq)).pos).ne'
  have hRsq_ge2 : (2 : ℝ) ≤ (R_sq : ℝ) := by
    have h1 : (2 : ℝ) ≤ Real.exp (Real.exp ((10 : ℝ) ^ 40)) := by
      have ha1 := Real.add_one_le_exp ((10 : ℝ) ^ 40)
      have ha2 := Real.add_one_le_exp (Real.exp ((10 : ℝ) ^ 40))
      linarith only [ha1, ha2]
    linarith only [h1, hRsq_gt_real]
  have hRsq_pos : (0 : ℝ) < (R_sq : ℝ) := by linarith only [hRsq_ge2]
  set L : ℝ := Real.log (R_sq : ℝ)
  set L2 : ℝ := log2R (R_sq : ℝ)
  set L3 : ℝ := log3R (R_sq : ℝ)
  have hL_ge_exp40 : Real.exp ((10 : ℝ) ^ 40) ≤ L := by
    have h2 := Real.log_le_log (Real.exp_pos _) hRsq_gt_real.le; rwa [Real.log_exp] at h2
  have hL_ge3 : 3 ≤ L := le_trans (by have := Real.add_one_le_exp ((10 : ℝ) ^ 40); linarith only [this]) hL_ge_exp40
  have hL_pos : 0 < L := by linarith only [hL_ge3]
  have hL2_ge : (10 : ℝ) ^ 40 ≤ L2 := by
    have h3 := Real.log_le_log (Real.exp_pos _) hL_ge_exp40; rw [Real.log_exp] at h3
    dsimp only [L2, log2R]; rw [max_eq_right hL_ge3]; exact h3
  have hL2_gt1 : 1 < L2 := log2R_gt_one_m118 (R_sq : ℝ)
  have hL3_gt1 : 1 < L3 := log3R_gt_one_m118 (R_sq : ℝ)
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL_ge3]
  have hL3_eq : L3 = Real.log L2 := by
    dsimp only [L3, log3R]; rw [max_eq_right (by linarith only [hL2_ge] : 3 ≤ L2)]
  have hL3_ge2 : (2 : ℝ) ≤ L3 := by
    have he2 : Real.exp 2 ≤ (10 : ℝ) ^ 40 := by
      have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
      have h2 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      have h3 := pow_le_pow_left₀ (Real.exp_pos 1).le h2 2
      linarith only [h1, h3]
    have h4 := Real.log_le_log (Real.exp_pos 2) (le_trans he2 hL2_ge)
    rwa [Real.log_exp, ← hL3_eq] at h4
  have hL3_le_L2 : L3 ≤ L2 := by
    rw [hL3_eq]; exact le_trans (log_le_half_self_m118 (by linarith only [hL2_ge])) (by linarith only [hL2_ge])
  have hε_pos : 0 < ε := by rw [hε_eq]; positivity
  have hε_le : ε ≤ 1 / 10 := by
    have h1 : L3 ≤ 4 * L2 ^ ((1 : ℝ) / 4) := by rw [hL3_eq]; exact log_le_four_rpow_quarter_m118 (by linarith only [hL2_ge])
    have hcube : L3 ^ (3 : ℕ) ≤ 64 * L2 ^ ((3 : ℝ) / 4) := by
      have h := pow_le_pow_left₀ (by linarith only [hL3_gt1]) h1 3
      rw [mul_pow, ← Real.rpow_natCast (L2 ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul (by linarith only [hL2_ge])] at h
      norm_num at h; exact h
    have h14 : (10 : ℝ) ^ 10 ≤ L2 ^ ((1 : ℝ) / 4) := by
      have h := Real.rpow_le_rpow (by positivity) hL2_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h10 : ((10 : ℝ) ^ 40) ^ ((1 : ℝ) / 4) = (10 : ℝ) ^ 10 := by
        rw [← Real.rpow_natCast (10 : ℝ) 40, ← Real.rpow_mul (by norm_num),
            show ((40 : ℕ) : ℝ) * ((1 : ℝ) / 4) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith only [h, h10]
    have hpow : L2 ^ ((3 : ℝ) / 4) * L2 ^ ((1 : ℝ) / 4) = L2 := by
      rw [← Real.rpow_add (by linarith only [hL2_ge] : 0 < L2)]; norm_num
    have hrat : L3 ^ (3 : ℕ) / L2 ≤ 64 / (10 : ℝ) ^ 10 := by
      rw [div_le_div_iff₀ (by linarith only [hL2_ge]) (by positivity)]
      calc L3 ^ (3 : ℕ) * (10 : ℝ) ^ 10 ≤ (64 * L2 ^ ((3 : ℝ) / 4)) * L2 ^ ((1 : ℝ) / 4) :=
            mul_le_mul hcube h14 (by positivity) (by positivity)
        _ = 64 * (L2 ^ ((3 : ℝ) / 4) * L2 ^ ((1 : ℝ) / 4)) := by ring
        _ = 64 * L2 := by rw [hpow]
    rw [hε_eq]; linarith only [hrat]
  have hε_ge_4M : 4000000 / L2 ≤ ε := by
    have h1 : 1 ≤ L3 ^ (3 : ℕ) := one_le_pow₀ hL3_gt1.le
    rw [hε_eq]
    have h2 := div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ L2 by linarith only [hL2_ge])
    linarith only [h2, show 4000000 / L2 = 4000000 * (1 / L2) by ring]
  have hinv_eps_4M : 1 / ε ≤ L2 / 4000000 := by
    rw [div_le_div_iff₀ hε_pos (by norm_num)]
    have h1 := (div_le_iff₀ (by linarith only [hL2_ge] : 0 < L2)).mp hε_ge_4M
    linarith only [h1]
  have hinv_eps_le : 1 / ε ≤ L2 := by linarith only [hinv_eps_4M, hL2_ge]
  have hεL_ge : 1000 * L ^ ((3 : ℝ) / 4) ≤ ε * L := by
    have hL2_le : L2 ≤ 4 * L ^ ((1 : ℝ) / 4) := by rw [hL2_eq]; exact log_le_four_rpow_quarter_m118 hL_pos
    have hpow_split : L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) = L := by rw [← Real.rpow_add hL_pos]; norm_num
    have h1 : 1000000 * L ^ ((3 : ℝ) / 4) ≤ (4000000 / L2) * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hL2_ge] : 0 < L2)]
      calc 1000000 * L ^ ((3 : ℝ) / 4) * L2
          ≤ 1000000 * L ^ ((3 : ℝ) / 4) * (4 * L ^ ((1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hL2_le (by positivity)
        _ = 4000000 * (L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4)) := by ring
        _ = 4000000 * L := by rw [hpow_split]
    have h2 : (4000000 / L2) * L ≤ ε * L := mul_le_mul_of_nonneg_right hε_ge_4M hL_pos.le
    have hnn : 0 ≤ L ^ ((3 : ℝ) / 4) := by positivity
    linarith only [h1, h2, hnn]
  set H : ℝ := Real.log (c_nat : ℝ)
  have hH_big : (R_sq : ℝ) ^ ε < H := by
    have h1 : (1 : ℝ) ≤ L_R ^ (3 : ℕ) := one_le_pow₀ hLR_ge1
    exact lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) h1) hH_big_full
  have hH_pos : 0 < H := lt_trans (Real.rpow_pos_of_pos hRsq_pos _) hH_big
  have hgap_c' : H - Real.log (c_nat : ℝ) ≤ (R_sq : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) := by rw [sub_self]; positivity
  set P_big : Finset ℕ := P_hi.filter (fun q : ℕ => (R_sq : ℝ) ^ (ε / 8) < (q : ℝ))
  let γ_fn : ℕ → ℝ := fun q => (((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) / H
  have hsum_Pbig_ge : (5 : ℝ) / 2 ≤ ∑ q ∈ P_big, γ_fn q := by
    have hlog_abc : Real.log ((a * b * c_nat : ℕ) : ℝ) = Real.log (a : ℝ) + Real.log (b : ℝ) + Real.log (c_nat : ℝ) := by
      push_cast
      rw [Real.log_mul (mul_pos (by exact_mod_cast ha) (by exact_mod_cast hb)).ne' (by exact_mod_cast hc1 : (0 : ℝ) < (c_nat : ℝ)).ne',
          Real.log_mul (by exact_mod_cast ha : (0 : ℝ) < (a : ℝ)).ne' (by exact_mod_cast hb : (0 : ℝ) < (b : ℝ)).ne']
    have hsum_all : Real.log ((a * b * c_nat : ℕ) : ℝ) =
        (∑ q ∈ (a * b * c_nat).primeFactors.filter (fun q : ℕ =>
            q ∉ P_hi ∨ (q : ℝ) ≤ (R_sq : ℝ) ^ (ε / 8)),
          ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ P_big, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) := by
      rw [log_eq_sum_factorization_mul_log (Nat.mul_pos (Nat.mul_pos ha hb) hc1)]
      have hnot : P_big = (a * b * c_nat).primeFactors.filter (fun q : ℕ =>
          ¬ (q ∉ P_hi ∨ (q : ℝ) ≤ (R_sq : ℝ) ^ (ε / 8))) := by
        ext q; simp only [P_big, Finset.mem_filter, not_or, not_not, not_le]
        exact ⟨fun ⟨hhi, hgt⟩ => ⟨hP_hi_sub hhi, hhi, hgt⟩, fun ⟨_, hhi, hgt⟩ => ⟨hhi, hgt⟩⟩
      rw [hnot, Finset.sum_filter_add_sum_filter_not]
    have herr : 2 * ((R_sq : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2)) + (R_sq : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) ≤ (1 / 2) * H := by
      have h1 : (R_sq : ℝ) ^ (ε / 16) ≤ (R_sq : ℝ) ^ (ε / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hRsq_ge2]) (by linarith only [hε_pos])
      have h6_le : (6 : ℝ) ≤ (R_sq : ℝ) ^ (3 * ε / 4) := by
        rw [Real.rpow_def_of_pos hRsq_pos]
        have h34 : (6 : ℝ) ≤ (3 / 4) * (ε * L) := by
          have hL34 : (1 : ℝ) ≤ L ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith only [hL_ge3]) (by norm_num)
          linarith only [hεL_ge, hL34]
        exact le_trans (by linarith only [h34, show L * (3 * ε / 4) = (3 / 4) * (ε * L) by ring]) (Real.add_one_le_exp _)
      have hpow : (R_sq : ℝ) ^ (3 * ε / 4) * (R_sq : ℝ) ^ (ε / 4) = (R_sq : ℝ) ^ ε := by
        rw [← Real.rpow_add hRsq_pos]; congr 1; ring
      have hLR52 : L_R ^ ((5 : ℝ) / 2) ≤ L_R ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast L_R 3]
        exact Real.rpow_le_rpow_of_exponent_le hLR_ge1 (by norm_num)
      calc 2 * ((R_sq : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2)) + (R_sq : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2)
          ≤ (1 / 2) * (6 * (R_sq : ℝ) ^ (ε / 4)) * L_R ^ ((5 : ℝ) / 2) := by
              nlinarith only [h1, Real.rpow_pos_of_pos (by linarith only [hLR_ge1] : 0 < L_R) ((5 : ℝ) / 2)]
        _ ≤ (1 / 2) * ((R_sq : ℝ) ^ (3 * ε / 4) * (R_sq : ℝ) ^ (ε / 4)) * L_R ^ (3 : ℕ) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6_le (by positivity)) (by norm_num))
                hLR52 (by positivity) (by positivity)
        _ = (1 / 2) * ((R_sq : ℝ) ^ ε * L_R ^ (3 : ℕ)) := by rw [hpow]; ring
        _ ≤ (1 / 2) * H := by linarith only [hH_big_full]
    have hsum_H : ((5 : ℝ) / 2) * H ≤ ∑ q ∈ P_big, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ) := by
      linarith only [hlog_abc, hsum_all, hgap_a', hgap_b', hsmooth, herr]
    have hdiv : ∑ q ∈ P_big, γ_fn q = (∑ q ∈ P_big, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) / H := by
      dsimp only [γ_fn]; rw [Finset.sum_div]
    rw [hdiv, le_div_iff₀ hH_pos]; exact hsum_H
  have hex_weighted : ∃ p ∈ P_big, Real.log (p : ℝ) / L ≤ (2 / 5) * γ_fn p := by
    by_contra hnone; push Not at hnone
    have hsum_x_le : ∑ q ∈ P_big, (Real.log (q : ℝ) / L) ≤ 1 := by
      rw [← Finset.sum_div, div_le_one hL_pos]
      have hpos_q : ∀ q ∈ P_big, (q : ℝ) ≠ 0 := fun q hq =>
        (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (hP_hi_sub (Finset.mem_filter.mp hq).1)).pos).ne'
      have hlp := Real.log_prod (s := P_big) (f := fun q : ℕ => (q : ℝ)) hpos_q
      rw [← hlp]
      have hprod_le : ∏ q ∈ P_big, q ≤ R_sq :=
        Nat.le_of_dvd hRsq_pos_nat (by rw [hR_eq]; exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
      exact Real.log_le_log (Finset.prod_pos fun q hq =>
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (hP_hi_sub (Finset.mem_filter.mp hq).1)).pos)
        (by rw [← Nat.cast_prod]; exact_mod_cast hprod_le)
    have hPbig_ne : P_big.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum_Pbig_ge; linarith only [hsum_Pbig_ge]
    have hstrict : ∑ q ∈ P_big, ((2 / 5) * γ_fn q) < ∑ q ∈ P_big, (Real.log (q : ℝ) / L) :=
      Finset.sum_lt_sum_of_nonempty hPbig_ne hnone
    rw [← Finset.mul_sum] at hstrict
    linarith only [hsum_Pbig_ge, hstrict, hsum_x_le]
  obtain ⟨p, hp_big_mem, hp_wt⟩ := hex_weighted
  have hp_hi_abc : p ∈ P_hi := (Finset.mem_filter.mp hp_big_mem).1
  have hp_pf : p ∈ (a * b * c_nat).primeFactors := hP_hi_sub hp_hi_abc
  have hp_big : (R_sq : ℝ) ^ (ε / 8) < (p : ℝ) := (Finset.mem_filter.mp hp_big_mem).2
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  set γ_p : ℝ := γ_fn p
  have hγp_le1 : γ_p ≤ 1 := by
    dsimp only [γ_p, γ_fn]; rw [div_le_one hH_pos]
    have hpdvd : p ∣ a * b * c_nat := Nat.dvd_of_mem_primeFactors hp_pf
    rcases hp_pr.dvd_mul.mp hpdvd with hab_d | hc_d
    · rcases hp_pr.dvd_mul.mp hab_d with ha_d | hb_d
      · have hnb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd ha_d h)
        have hnc : ¬ p ∣ c_nat := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd ha_d h)
        have heq : (a * b * c_nat).factorization p = a.factorization p := by
          rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
          simp [Nat.factorization_eq_zero_of_not_dvd hnb, Nat.factorization_eq_zero_of_not_dvd hnc]
        rw [heq]
        have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp_pr.pos) _)
          (by exact_mod_cast Nat.le_of_dvd ha (Nat.ordProj_dvd a p) : (p : ℝ) ^ a.factorization p ≤ (a : ℝ))
        rw [Real.log_pow] at h1
        exact le_trans h1 (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (by omega : a ≤ c_nat)))
      · have hna : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd h hb_d)
        have hnc : ¬ p ∣ c_nat := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hb_d h)
        have heq : (a * b * c_nat).factorization p = b.factorization p := by
          rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
          simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnc]
        rw [heq]
        have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp_pr.pos) _)
          (by exact_mod_cast Nat.le_of_dvd hb (Nat.ordProj_dvd b p) : (p : ℝ) ^ b.factorization p ≤ (b : ℝ))
        rw [Real.log_pow] at h1
        exact le_trans h1 (Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c_nat)))
    · have hna : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hc_d)
      have hnb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hc_d)
      have heq : (a * b * c_nat).factorization p = c_nat.factorization p := by
        rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnb]
      rw [heq]
      have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp_pr.pos) _)
        (by exact_mod_cast Nat.le_of_dvd hc1 (Nat.ordProj_dvd c_nat p) : (p : ℝ) ^ c_nat.factorization p ≤ (c_nat : ℝ))
      rwa [Real.log_pow] at h1
  have hγp_ge : (5 / 16) * ε ≤ γ_p := by
    have hlogp_ge : (ε / 8) * L ≤ Real.log (p : ℝ) := by
      have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hRsq_pos _) hp_big
      rw [Real.log_rpow hRsq_pos] at h1; exact h1.le
    have h1 : ε / 8 ≤ Real.log (p : ℝ) / L := (le_div_iff₀ hL_pos).mpr hlogp_ge
    linarith only [le_trans h1 hp_wt]
  have hγp_pos : 0 < γ_p := lt_of_lt_of_le (by positivity) hγp_ge
  -- Verify the 10 threshold inequalities on `R_sq`!
  set τ : ℝ := min (1 / 2) (ε / (2 * γ_p))
  have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
  have hτ_ge_eps2 : ε / 2 ≤ τ := le_min (by linarith only [hε_le])
    (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith only [hγp_le1, hε_pos])
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by positivity) hτ_ge_eps2
  set δ : ℝ := (τ / 5) * γ_p
  set k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / ε⌉₊ + 1))
  set K_step : ℕ := ⌈40 * (k_sc : ℝ) / τ⌉₊
  set η : ℝ := τ / 80
  set M_bud : ℝ := (τ * γ_p) / 200
  set m_blk : ℕ := 128 * K_step
  set r : ℕ := k_sc * m_blk
  set N_buck : ℕ := 2 ^ k_sc * m_blk
  set M_fejer : ℕ := 32 * N_buck ^ 2
  set B_const : ℕ := max 1 (⌈64 / (ε * M_bud)⌉₊ + 1)
  set C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
  set C_eX : ℝ := 32 * (K_step : ℝ) / (ε * γ_p)
  set C_pig : ℝ := 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 10
  set C_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX)
  have hn_sc_gt1 : 1 < ⌈256 / ε⌉₊ + 1 := by
    have h1 : 1 ≤ ⌈256 / ε⌉₊ := by
      have : (1 : ℝ) ≤ 256 / ε := (one_le_div hε_pos).mpr (by linarith only [hε_le])
      exact_mod_cast le_trans this (Nat.le_ceil _)
    omega
  have hk_eq_clog : k_sc = Nat.clog 2 (⌈256 / ε⌉₊ + 1) :=
    max_eq_right (Nat.clog_pos (by norm_num) hn_sc_gt1)
  have hk_pos : 1 ≤ k_sc := le_max_left _ _
  have h2_pred_lt : (2 : ℝ) ^ (k_sc - 1) < L2 := by
    have hnat : 2 ^ (k_sc - 1) < ⌈256 / ε⌉₊ + 1 := by
      rw [hk_eq_clog]; exact Nat.pow_pred_clog_lt_self 2 hn_sc_gt1
    have hr1 : (2 : ℝ) ^ (k_sc - 1) < (⌈256 / ε⌉₊ : ℝ) + 1 := by exact_mod_cast hnat
    have hceil : (⌈256 / ε⌉₊ : ℝ) ≤ 256 / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h256 : 256 / ε + 2 ≤ L2 := by
      have h1 : 256 / ε = 256 * (1 / ε) := by ring
      linarith only [h1, hinv_eps_4M, hL2_ge]
    linarith only [hr1, hceil, h256]
  have hk_le_2L3 : (k_sc : ℝ) ≤ 2 * L3 := by
    have hlog := Real.log_lt_log (by positivity) h2_pred_lt
    rw [Real.log_pow, ← hL3_eq] at hlog
    have hlog2 : (69 : ℝ) / 100 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hsub : ((k_sc - 1 : ℕ) : ℝ) = (k_sc : ℝ) - 1 := by rw [Nat.cast_sub hk_pos, Nat.cast_one]
    rw [hsub] at hlog
    have h1k : (1 : ℝ) ≤ (k_sc : ℝ) := by exact_mod_cast hk_pos
    have h1 : ((k_sc : ℝ) - 1) * (69 / 100) ≤ L3 :=
      le_trans (mul_le_mul_of_nonneg_left hlog2 (by linarith only [h1k])) hlog.le
    linarith only [h1, hL3_ge2]
  have h2k_le_2L2 : (2 : ℝ) ^ k_sc ≤ 2 * L2 := by
    have hpow_eq : (2 : ℝ) ^ k_sc = 2 * (2 : ℝ) ^ (k_sc - 1) := by
      conv_lhs => rw [show k_sc = (k_sc - 1) + 1 by omega]
      rw [pow_succ]; ring
    linarith only [hpow_eq, h2_pred_lt]
  have hK_le : (K_step : ℝ) ≤ 82 * (k_sc : ℝ) / ε := by
    have h1 : (K_step : ℝ) ≤ 40 * (k_sc : ℝ) / τ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hk1 : (1 : ℝ) ≤ (k_sc : ℝ) := by exact_mod_cast hk_pos
    have h2 : (1 : ℝ) ≤ (k_sc : ℝ) / τ := (one_le_div hτ_pos).mpr (by linarith only [hτ_le_half, hk1])
    have h3 : 41 * (k_sc : ℝ) / τ ≤ 82 * (k_sc : ℝ) / ε := by
      rw [show 82 * (k_sc : ℝ) / ε = 41 * (k_sc : ℝ) / (ε / 2) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hτ_ge_eps2
    linarith only [h1, h2, h3, show 40 * (k_sc : ℝ) / τ + (k_sc : ℝ) / τ = 41 * (k_sc : ℝ) / τ by ring]
  have hmblk_le : (m_blk : ℝ) ≤ 11000 * (k_sc : ℝ) / ε := by
    dsimp only [m_blk]; push_cast
    have h1 := mul_le_mul_of_nonneg_left hK_le (by norm_num : (0 : ℝ) ≤ 128)
    have hnn : 0 ≤ (k_sc : ℝ) / ε := by positivity
    linarith only [h1, hnn, show 128 * (82 * (k_sc : ℝ) / ε) = 10496 * ((k_sc : ℝ) / ε) by ring,
      show 11000 * (k_sc : ℝ) / ε = 11000 * ((k_sc : ℝ) / ε) by ring]
  have hr_le : (r : ℝ) ≤ 44000 * L3 ^ (2 : ℕ) / ε := by
    have hr1 : (r : ℝ) ≤ (k_sc : ℝ) * (11000 * (k_sc : ℝ) / ε) := by
      dsimp only [r]; push_cast; exact mul_le_mul_of_nonneg_left hmblk_le (Nat.cast_nonneg _)
    have hksq : (k_sc : ℝ) ^ 2 ≤ 4 * L3 ^ (2 : ℕ) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_2L3 2
      linarith only [h, show (2 * L3) ^ 2 = 4 * L3 ^ (2 : ℕ) by ring]
    have hr2 : (k_sc : ℝ) * (11000 * (k_sc : ℝ) / ε) = 11000 * (k_sc : ℝ) ^ 2 / ε := by ring
    have hr3 : 11000 * (k_sc : ℝ) ^ 2 / ε ≤ 11000 * (4 * L3 ^ (2 : ℕ)) / ε :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hksq (by norm_num)) hε_pos.le
    linarith only [hr1, hr2, hr3, show 11000 * (4 * L3 ^ (2 : ℕ)) / ε = 44000 * L3 ^ (2 : ℕ) / ε by ring]
  have hCNK_le : C_NK ≤ 2 * L ^ ((1 : ℝ) / 10) := by
    have hbase_le : 16 * (r : ℝ) / η ≤ L2 ^ (4 : ℕ) := by
      have hη_ge : ε / 160 ≤ η := by dsimp only [η]; linarith only [hτ_ge_eps2]
      have h1 : 16 * (r : ℝ) / η ≤ 112640000 * L3 ^ (2 : ℕ) * (1 / ε) ^ 2 := by
        calc 16 * (r : ℝ) / η
            ≤ 16 * (44000 * L3 ^ (2 : ℕ) / ε) / (ε / 160) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hr_le (by norm_num)) (by positivity) hη_ge
          _ = 112640000 * L3 ^ (2 : ℕ) * (1 / ε) ^ 2 := by field_simp [hε_pos.ne']; ring
      have h2 : L3 ^ (2 : ℕ) ≤ L2 ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hL3_le_L2 2
      have h3 : (1 / ε) ^ 2 ≤ (L2 / 4000000) ^ 2 := pow_le_pow_left₀ (by positivity) hinv_eps_4M 2
      calc 16 * (r : ℝ) / η
          ≤ 112640000 * L3 ^ (2 : ℕ) * (1 / ε) ^ 2 := h1
        _ ≤ 112640000 * L2 ^ (2 : ℕ) * (L2 / 4000000) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h3 (by positivity) (by positivity)
        _ ≤ L2 ^ (4 : ℕ) := by
            have hnn : 0 ≤ L2 ^ (4 : ℕ) := by positivity
            linarith only [hnn, show 112640000 * L2 ^ (2 : ℕ) * (L2 / 4000000) ^ 2 = (112640000 / 16000000000000 : ℝ) * L2 ^ (4 : ℕ) by ring]
    have hbase_pos : 0 < 16 * (r : ℝ) / η := by
      have hr_p : (0 : ℝ) < (r : ℝ) := by
        have hK1 : 1 ≤ K_step := by
          have hk1 : (1 : ℝ) ≤ (k_sc : ℝ) := by exact_mod_cast hk_pos
          have h1 : (1 : ℝ) ≤ 40 * (k_sc : ℝ) / τ := by rw [le_div_iff₀ hτ_pos]; nlinarith only [hτ_le_half, hk1, hτ_pos]
          have h2 : (1 : ℝ) ≤ (K_step : ℝ) := le_trans h1 (Nat.le_ceil _)
          exact_mod_cast h2
        exact_mod_cast (by dsimp only [r, m_blk]; nlinarith only [hk_pos, hK1] : 1 ≤ r)
      dsimp only [η]; positivity
    have hlog_base : Real.log (16 * (r : ℝ) / η) ≤ 4 * L3 := by
      have h1 := Real.log_le_log hbase_pos hbase_le
      rw [Real.log_pow, Nat.cast_ofNat, ← hL3_eq] at h1; exact h1
    have hpow_le : (16 * (r : ℝ) / η) ^ r ≤ L ^ ((1 : ℝ) / 10) := by
      rw [← Real.log_le_log_iff (pow_pos hbase_pos r) (Real.rpow_pos_of_pos hL_pos _),
          Real.log_pow, Real.log_rpow hL_pos, ← hL2_eq]
      have hr_L2 : (r : ℝ) ≤ (11 / 1000) * (L2 / L3) := by
        calc (r : ℝ) ≤ 44000 * L3 ^ (2 : ℕ) / ε := hr_le
          _ = (11 / 1000) * (L2 / L3) := by
              rw [hε_eq]; field_simp [(by linarith only [hL2_ge] : L2 ≠ 0), (by linarith only [hL3_gt1] : L3 ≠ 0)]; ring
      calc (r : ℝ) * Real.log (16 * (r : ℝ) / η)
          ≤ ((11 / 1000) * (L2 / L3)) * (4 * L3) := by
            by_cases hln : 0 ≤ Real.log (16 * (r : ℝ) / η)
            · exact mul_le_mul hr_L2 hlog_base hln (by positivity)
            · push Not at hln
              exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) hln.le) (by positivity)
        _ = (44 / 1000) * L2 := by field_simp [(by linarith only [hL3_gt1] : L3 ≠ 0)]; ring
        _ ≤ (1 / 10) * L2 := by linarith only [hL2_ge]
    have hL10_ge1 : (1 : ℝ) ≤ L ^ ((1 : ℝ) / 10) := Real.one_le_rpow (by linarith only [hL_ge3]) (by norm_num)
    dsimp only [C_NK]; linarith only [hpow_le, hL10_ge1]
  have hL2_le_L10 : L2 ≤ L ^ ((1 : ℝ) / 10) := by
    have h2 : Real.log (L ^ ((1 : ℝ) / 20)) ≤ L ^ ((1 : ℝ) / 20) :=
      le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos _)) (by linarith)
    rw [Real.log_rpow hL_pos, ← hL2_eq] at h2
    have h20 : (20 : ℝ) ≤ L ^ ((1 : ℝ) / 20) := by
      have hL20 : (20 : ℝ) ^ 20 ≤ L := by
        have h3 : (20 : ℝ) ^ 20 ≤ Real.exp ((10 : ℝ) ^ 40) := by
          have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 40) 2
          simp [Finset.sum_range_succ, Nat.factorial] at hsum; norm_num at hsum ⊢; linarith only [hsum]
        exact le_trans h3 hL_ge_exp40
      have h4 := Real.rpow_le_rpow (by positivity) hL20 (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rw [← Real.rpow_natCast (20 : ℝ) 20, ← Real.rpow_mul (by norm_num),
          show ((20 : ℕ) : ℝ) * ((1 : ℝ) / 20) = 1 by norm_num, Real.rpow_one] at h4
      exact h4
    calc L2 ≤ 20 * L ^ ((1 : ℝ) / 20) := by linarith only [h2]
      _ ≤ L ^ ((1 : ℝ) / 20) * L ^ ((1 : ℝ) / 20) := mul_le_mul_of_nonneg_right h20 (by positivity)
      _ = L ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_add hL_pos]; norm_num
  have hMbud_ge : ε ^ 2 / 6400 ≤ M_bud := by dsimp only [M_bud]; nlinarith only [hτ_ge_eps2, hγp_ge, hε_pos]
  have hδ_ge : ε ^ 2 / 32 ≤ δ := by dsimp only [δ]; nlinarith only [hτ_ge_eps2, hγp_ge, hε_pos]
  have hL_pow_le_R : ∀ (c_exp : ℝ), 0 < c_exp → (1 : ℝ) / 100 ≤ c_exp →
      L ^ (30 : ℕ) ≤ (R_sq : ℝ) ^ (c_exp * ε) := fun c_exp _hc_pos hc_ge => by
    rw [← Real.log_le_log_iff (pow_pos hL_pos 30) (Real.rpow_pos_of_pos hRsq_pos _),
        Real.log_pow, Nat.cast_ofNat, ← hL2_eq, Real.log_rpow hRsq_pos]
    have hL34_ge : 30 * L2 ≤ (1 / 100) * (1000 * L ^ ((3 : ℝ) / 4)) := by
      have h1 : L2 ≤ L ^ ((1 : ℝ) / 10) := hL2_le_L10
      have h2 : L ^ ((1 : ℝ) / 10) * 3 ≤ L ^ ((3 : ℝ) / 4) := by
        have h3le : (3 : ℝ) ≤ L ^ ((13 : ℝ) / 20) := by
          have h10 : (3 : ℝ) ^ 2 ≤ L := by
            have hsum := Real.add_one_le_exp ((10 : ℝ) ^ 40)
            have hnum : (3 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 40 + 1 := by norm_num
            linarith only [hsum, hnum, hL_ge_exp40]
          have hroot := Real.rpow_le_rpow (by positivity) h10 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_natCast (3 : ℝ) 2, ← Real.rpow_mul (by norm_num),
              show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one] at hroot
          exact le_trans hroot (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num))
        have hmul := mul_le_mul_of_nonneg_left h3le (Real.rpow_nonneg hL_pos.le ((1 : ℝ) / 10))
        rw [← Real.rpow_add hL_pos, show (1 : ℝ) / 10 + 13 / 20 = 3 / 4 by norm_num] at hmul
        exact hmul
      linarith only [h1, h2]
    have h1 : (1 / 100) * (ε * L) ≤ c_exp * (ε * L) := mul_le_mul_of_nonneg_right hc_ge (by positivity)
    linarith only [hL34_ge, hεL_ge, h1, show L * (c_exp * ε) = c_exp * (ε * L) by ring]
  have h10_thresh :
      max (1000 / ε) (C_NK * 16 / (ε * M_bud)) ≤ L ∧
      30 / M_bud ≤ (R_sq : ℝ) ^ (ε / 12) ∧
      (16 / ε + 3) / M_bud ≤ (R_sq : ℝ) ^ (ε / 4) ∧
      (12 * C_NK * ((r : ℝ) + 2) + 2) * L / M_bud ≤ (R_sq : ℝ) ^ ε ∧
      (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ_p)) * L ≤ (R_sq : ℝ) ^ ε ∧
      (8 : ℝ) ≤ (R_sq : ℝ) ^ (ε ^ 2 / 16) ∧
      C_pig ≤ (R_sq : ℝ) ^ (ε / 30) ∧
      (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * L ≤ (R_sq : ℝ) ^ (ε / 6) ∧
      44 * C_fejer * L ^ 2 < (R_sq : ℝ) ^ (ε / 10) ∧
      H ≤ (R_sq : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) := by
    have h10_40_le_L10 : (10 : ℝ) ^ 40 ≤ L ^ ((1 : ℝ) / 10) := le_trans hL2_ge hL2_le_L10
    have hL_ge_L2 : L2 ≤ L := le_trans hL2_le_L10 (le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num : (1 : ℝ) / 10 ≤ 1)) (by rw [Real.rpow_one]))
    have hinv_eps_L10 : 1 / ε ≤ L ^ ((1 : ℝ) / 10) := le_trans hinv_eps_le hL2_le_L10
    have hinv_Mbud : 1 / M_bud ≤ L := by
      have h1 : 1 / M_bud ≤ 6400 * (1 / ε) ^ 2 := by
        rw [div_le_iff₀ (by dsimp only [M_bud]; positivity)]
        have h2 : 6400 * (1 / ε) ^ 2 * (ε ^ 2 / 6400) = 1 := by field_simp [hε_pos.ne']
        have h3 := mul_le_mul_of_nonneg_left hMbud_ge (show (0 : ℝ) ≤ 6400 * (1 / ε) ^ 2 by positivity)
        linarith only [h2, h3]
      calc 1 / M_bud ≤ 6400 * (1 / ε) ^ 2 := h1
        _ ≤ L ^ ((1 : ℝ) / 10) * (L ^ ((1 : ℝ) / 10)) ^ 2 :=
            mul_le_mul (by linarith only [h10_40_le_L10]) (pow_le_pow_left₀ (by positivity) hinv_eps_L10 2) (by positivity) (by positivity)
        _ = L ^ ((3 : ℝ) / 10) := by
            rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 2, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
        _ = L := Real.rpow_one L
    have hK_L : (K_step : ℝ) ≤ L := by
      calc (K_step : ℝ) ≤ 82 * (k_sc : ℝ) / ε := hK_le
        _ ≤ 164 * L3 * (1 / ε) := by
            have := mul_le_mul_of_nonneg_left hk_le_2L3 (by norm_num : (0 : ℝ) ≤ 82)
            have h2 := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 1 / ε by positivity)
            linarith only [h2, show 82 * (k_sc : ℝ) / ε = 82 * (k_sc : ℝ) * (1 / ε) by ring,
              show 82 * (2 * L3) * (1 / ε) = 164 * L3 * (1 / ε) by ring]
        _ ≤ L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) :=
            mul_le_mul (mul_le_mul (by linarith only [h10_40_le_L10]) (le_trans hL3_le_L2 hL2_le_L10) (by positivity) (by positivity))
              hinv_eps_L10 (by positivity) (by positivity)
        _ = L ^ ((3 : ℝ) / 10) := by rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
        _ = L := Real.rpow_one L
    have hr_L : (r : ℝ) ≤ L := by
      calc (r : ℝ) ≤ 44000 * L3 ^ (2 : ℕ) / ε := hr_le
        _ = 44000 * L3 ^ (2 : ℕ) * (1 / ε) := by ring
        _ ≤ L ^ ((1 : ℝ) / 10) * (L ^ ((1 : ℝ) / 10)) ^ 2 * L ^ ((1 : ℝ) / 10) :=
            mul_le_mul (mul_le_mul (by linarith only [h10_40_le_L10]) (pow_le_pow_left₀ (by positivity) (le_trans hL3_le_L2 hL2_le_L10) 2) (by positivity) (by positivity))
              hinv_eps_L10 (by positivity) (by positivity)
        _ = L ^ ((2 : ℝ) / 5) := by
            rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 2, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
        _ = L := Real.rpow_one L
    have hNbuck_L : (N_buck : ℝ) ≤ L := by
      have hm_le : (m_blk : ℝ) ≤ 22000 * L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) := by
        calc (m_blk : ℝ) ≤ 11000 * (k_sc : ℝ) / ε := hmblk_le
          _ ≤ 22000 * L3 * (1 / ε) := by
              have := mul_le_mul_of_nonneg_left hk_le_2L3 (by norm_num : (0 : ℝ) ≤ 11000)
              have h2 := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 1 / ε by positivity)
              linarith only [h2, show 11000 * (k_sc : ℝ) / ε = 11000 * (k_sc : ℝ) * (1 / ε) by ring,
                show 11000 * (2 * L3) * (1 / ε) = 22000 * L3 * (1 / ε) by ring]
          _ ≤ 22000 * L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (le_trans hL3_le_L2 hL2_le_L10) (by norm_num)) hinv_eps_L10 (by positivity) (by positivity)
      dsimp only [N_buck]; push_cast
      calc (2 : ℝ) ^ k_sc * (m_blk : ℝ)
          ≤ (2 * L2) * (22000 * L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10)) := mul_le_mul h2k_le_2L2 hm_le (Nat.cast_nonneg _) (by positivity)
        _ ≤ (2 * L ^ ((1 : ℝ) / 10)) * (22000 * L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2_le_L10 (by norm_num)) (by positivity)
        _ = 44000 * (L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10)) := by ring
        _ = 44000 * L ^ ((3 : ℝ) / 10) := by rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ ((1 : ℝ) / 10) * L ^ ((3 : ℝ) / 10) := mul_le_mul_of_nonneg_right (by linarith only [h10_40_le_L10]) (by positivity)
        _ = L ^ ((2 : ℝ) / 5) := by rw [← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
        _ = L := Real.rpow_one L
    have h1 : max (1000 / ε) (C_NK * 16 / (ε * M_bud)) ≤ L := by
      refine max_le ?_ ?_
      · calc 1000 / ε = 1000 * (1 / ε) := by ring
          _ ≤ L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) := mul_le_mul (by linarith only [h10_40_le_L10]) hinv_eps_L10 (by positivity) (by positivity)
          _ = L ^ ((1 : ℝ) / 5) := by rw [← Real.rpow_add hL_pos]; norm_num
          _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
          _ = L := Real.rpow_one L
      · have h1_M : 1 / M_bud ≤ 6400 * (L ^ ((1 : ℝ) / 10)) ^ 2 := by
          have h1' : 1 / M_bud ≤ 6400 * (1 / ε) ^ 2 := by
            rw [div_le_iff₀ (by dsimp only [M_bud]; positivity)]
            have h2' : 6400 * (1 / ε) ^ 2 * (ε ^ 2 / 6400) = 1 := by field_simp [hε_pos.ne']
            have h3' := mul_le_mul_of_nonneg_left hMbud_ge (show (0 : ℝ) ≤ 6400 * (1 / ε) ^ 2 by positivity)
            linarith only [h2', h3']
          exact le_trans h1' (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv_eps_L10 2) (by norm_num))
        calc C_NK * 16 / (ε * M_bud) = 16 * C_NK * (1 / ε) * (1 / M_bud) := by ring
          _ ≤ 16 * (2 * L ^ ((1 : ℝ) / 10)) * L ^ ((1 : ℝ) / 10) * (6400 * (L ^ ((1 : ℝ) / 10)) ^ 2) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hCNK_le (by norm_num)) hinv_eps_L10 (by positivity) (by positivity)) h1_M (by dsimp only [M_bud]; positivity) (by positivity)
          _ = 204800 * (L ^ ((1 : ℝ) / 10)) ^ 4 := by ring
          _ ≤ L ^ ((1 : ℝ) / 10) * (L ^ ((1 : ℝ) / 10)) ^ 4 := mul_le_mul_of_nonneg_right (by linarith only [h10_40_le_L10]) (by positivity)
          _ = L ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 4, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]; norm_num
          _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
          _ = L := Real.rpow_one L
    have hL_le_L30 : ∀ k : ℕ, k ≤ 30 → L ^ k ≤ L ^ (30 : ℕ) := fun k hk => pow_le_pow_right₀ (by linarith only [hL_ge3]) hk
    have h2 : 30 / M_bud ≤ (R_sq : ℝ) ^ (ε / 12) := by
      have hle : 30 / M_bud ≤ L ^ (30 : ℕ) := by
        calc 30 / M_bud = 30 * (1 / M_bud) := by ring
          _ ≤ L * L := mul_le_mul (by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]) hinv_Mbud (by dsimp only [M_bud]; positivity) hL_pos.le
          _ = L ^ 2 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 2 (by omega)
      exact le_trans hle (by simpa only [show (1 / 12 : ℝ) * ε = ε / 12 by ring] using hL_pow_le_R (1 / 12) (by norm_num) (by norm_num))
    have h3 : (16 / ε + 3) / M_bud ≤ (R_sq : ℝ) ^ (ε / 4) := by
      have hle : (16 / ε + 3) / M_bud ≤ L ^ (30 : ℕ) := by
        have h16 : 16 / ε + 3 ≤ L ^ 2 := by
          have : 16 * (1 / ε) + 3 ≤ 19 * L := by have := le_trans hinv_eps_le hL_ge_L2; linarith only [this, hL_ge3]
          have h19 : (19 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
          nlinarith only [this, h19, hL_pos, show 16 / ε = 16 * (1 / ε) by ring]
        calc (16 / ε + 3) / M_bud = (16 / ε + 3) * (1 / M_bud) := by ring
          _ ≤ L ^ 2 * L := mul_le_mul h16 hinv_Mbud (by dsimp only [M_bud]; positivity) (by positivity)
          _ = L ^ 3 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 3 (by omega)
      exact le_trans hle (by simpa only [show (1 / 4 : ℝ) * ε = ε / 4 by ring] using hL_pow_le_R (1 / 4) (by norm_num) (by norm_num))
    have h4 : (12 * C_NK * ((r : ℝ) + 2) + 2) * L / M_bud ≤ (R_sq : ℝ) ^ ε := by
      have hle : (12 * C_NK * ((r : ℝ) + 2) + 2) * L / M_bud ≤ L ^ (30 : ℕ) := by
        have hCNK_L : C_NK ≤ 2 * L := le_trans hCNK_le (mul_le_mul_of_nonneg_left (le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num : (1 : ℝ) / 10 ≤ 1)) (by rw [Real.rpow_one])) (by norm_num))
        have hfac : 12 * C_NK * ((r : ℝ) + 2) + 2 ≤ 60 * L ^ 2 := by
          have hr2 : (r : ℝ) + 2 ≤ 2 * L := by linarith only [hr_L, hL_ge3]
          nlinarith only [hCNK_L, hr2, hL_ge3]
        calc (12 * C_NK * ((r : ℝ) + 2) + 2) * L / M_bud
            = (12 * C_NK * ((r : ℝ) + 2) + 2) * L * (1 / M_bud) := by ring
          _ ≤ (60 * L ^ 2) * L * L := mul_le_mul (mul_le_mul_of_nonneg_right hfac hL_pos.le) hinv_Mbud (by dsimp only [M_bud]; positivity) (by positivity)
          _ ≤ L * L ^ 2 * L * L := by
              have h60L : (60 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
              nlinarith only [h60L, pow_pos hL_pos 4, show (60 * L ^ 2) * L * L = 60 * L ^ 4 by ring, show L * L ^ 2 * L * L = L * L ^ 4 by ring]
          _ = L ^ 5 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 5 (by omega)
      exact le_trans hle (by simpa only [one_mul] using hL_pow_le_R 1 (by norm_num) (by norm_num))
    have h5 : (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ_p)) * L ≤ (R_sq : ℝ) ^ ε := by
      have hle : (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ_p)) * L ≤ L ^ (30 : ℕ) := by
        have hinv_ηγ : 1 / (η * γ_p) ≤ 1000 * L ^ 2 := by
          have h1 : ε ^ 2 / 600 ≤ η * γ_p := by dsimp only [η]; nlinarith only [hτ_ge_eps2, hγp_ge, hε_pos]
          rw [div_le_iff₀ (by dsimp only [η]; positivity)]
          have h2 : 1000 * L ^ 2 * (ε ^ 2 / 600) ≥ 1 := by
            have hL_ge_inve : 1 / ε ≤ L := le_trans hinv_eps_le hL_ge_L2
            have hL2e2 : 1 ≤ L ^ 2 * ε ^ 2 := by
              have hsq := pow_le_pow_left₀ (by positivity) hL_ge_inve 2
              have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg ε)
              have hsimp : (1 / ε) ^ 2 * ε ^ 2 = 1 := by field_simp [hε_pos.ne']
              linarith only [hm, hsimp]
            nlinarith only [hL2e2]
          nlinarith only [h1, h2, pow_pos hL_pos 2]
        have h107 : (10 : ℝ) ^ 7 ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
        have h1000L : (1000 : ℝ) ≤ L := by linarith only [h107]
        calc (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ_p)) * L
            = 10 ^ 7 * (K_step : ℝ) * (r : ℝ) * (1 / (η * γ_p)) * L := by ring
          _ ≤ L * L * L * (L * L ^ 2) * L := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul h107 hK_L (Nat.cast_nonneg _) hL_pos.le)
                hr_L (Nat.cast_nonneg _) (by positivity)) (le_trans hinv_ηγ (mul_le_mul_of_nonneg_right h1000L (by positivity)))
                (by dsimp only [η]; positivity) (by positivity)) hL_pos.le
          _ = L ^ 7 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 7 (by omega)
      exact le_trans hle (by simpa only [one_mul] using hL_pow_le_R 1 (by norm_num) (by norm_num))
    have h6 : (8 : ℝ) ≤ (R_sq : ℝ) ^ (ε ^ 2 / 16) := by
      rw [Real.rpow_def_of_pos hRsq_pos]
      have hε2L : (8 : ℝ) ≤ L * (ε ^ 2 / 16) := by
        have h1 : 16 / L2 ^ (2 : ℕ) ≤ ε ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hε_ge_4M 2
          rw [div_pow] at hsq
          have h16 : (16 : ℝ) / L2 ^ (2 : ℕ) ≤ (4000000 : ℝ) ^ 2 / L2 ^ (2 : ℕ) :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          linarith only [hsq, h16]
        have hL2sq_le : L2 ^ (2 : ℕ) ≤ L ^ ((1 : ℝ) / 5) := by
          have hsq := pow_le_pow_left₀ (by positivity) hL2_le_L10 2
          rwa [← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 2, ← Real.rpow_mul hL_pos.le,
              show ((1 : ℝ) / 10) * ((2 : ℕ) : ℝ) = 1 / 5 by norm_num] at hsq
        have h2 : L ^ ((4 : ℝ) / 5) ≤ L / L2 ^ (2 : ℕ) := by
          rw [le_div_iff₀ (by positivity)]
          calc L ^ ((4 : ℝ) / 5) * L2 ^ (2 : ℕ)
              ≤ L ^ ((4 : ℝ) / 5) * L ^ ((1 : ℝ) / 5) := mul_le_mul_of_nonneg_left hL2sq_le (by positivity)
            _ = L := by rw [← Real.rpow_add hL_pos]; norm_num
        have h3 : (8 : ℝ) ≤ L ^ ((4 : ℝ) / 5) := by
          have hmono := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num : (1 : ℝ) / 10 ≤ 4 / 5)
          linarith only [hmono, h10_40_le_L10]
        have h4 : L * (16 / L2 ^ (2 : ℕ) / 16) ≤ L * (ε ^ 2 / 16) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by norm_num)) hL_pos.le
        linarith only [h2, h3, h4, show L * (16 / L2 ^ (2 : ℕ) / 16) = L / L2 ^ (2 : ℕ) by ring]
      exact le_trans hε2L (le_trans (by linarith) (Real.add_one_le_exp _))
    have h7 : C_pig ≤ (R_sq : ℝ) ^ (ε / 30) := by
      have hB_le : (B_const : ℝ) ≤ L ^ 2 := by
        have h64 : 64 / (ε * M_bud) + 2 ≤ L ^ 2 := by
          have h1 : 64 / (ε * M_bud) = 64 * (1 / ε) * (1 / M_bud) := by ring
          have h64_le : 64 * (1 / ε) ≤ L ^ ((1 : ℝ) / 5) := by
            calc 64 * (1 / ε) ≤ L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) :=
                  mul_le_mul (by linarith only [h10_40_le_L10]) hinv_eps_L10 (by positivity) (by positivity)
              _ = L ^ ((1 : ℝ) / 5) := by rw [← Real.rpow_add hL_pos]; norm_num
          have h2 : 64 * (1 / ε) * (1 / M_bud) ≤ (1 / 2) * L ^ 2 := by
            have hL15 : L ^ ((1 : ℝ) / 5) ≤ (1 / 2) * L := by
              have h3 : (2 : ℝ) ≤ L ^ ((4 : ℝ) / 5) := by
                have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num : (1 : ℝ) / 10 ≤ 4 / 5)
                linarith only [this, h10_40_le_L10]
              have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hL_pos.le ((1 : ℝ) / 5))
              rw [← Real.rpow_add hL_pos, show (1 : ℝ) / 5 + 4 / 5 = 1 by norm_num, Real.rpow_one] at h4
              linarith only [h4]
            calc 64 * (1 / ε) * (1 / M_bud) ≤ ((1 / 2) * L) * L := mul_le_mul (le_trans h64_le hL15) hinv_Mbud (by dsimp only [M_bud]; positivity) (by positivity)
              _ = (1 / 2) * L ^ 2 := by ring
          nlinarith only [h1, h2, hL_ge3]
        rcases max_choice 1 (⌈64 / (ε * M_bud)⌉₊ + 1) with h | h
        · rw [show B_const = 1 from h]; push_cast; nlinarith only [hL_ge3]
        · rw [show B_const = ⌈64 / (ε * M_bud)⌉₊ + 1 from h]; push_cast
          have hcl := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 64 / (ε * M_bud) by dsimp only [M_bud]; positivity)).le
          linarith only [hcl, h64]
      have hceil_le : ((⌈8 / ε⌉₊ : ℕ) : ℝ) ≤ 9 / ε := by
        have h1 := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 / ε by positivity)).le
        have h2 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε_pos).mpr (by linarith only [hε_le])
        linarith only [h1, h2, show 8 / ε + 1 / ε = 9 / ε by ring]
      have hlog_Cpig : Real.log C_pig ≤ (ε / 30) * L := by
        have hB1 : (1 : ℝ) ≤ (B_const : ℝ) ^ (⌈8 / ε⌉₊) := one_le_pow₀ (by exact_mod_cast le_max_left 1 _)
        have hC_le : C_pig ≤ 74 * (L ^ 2) ^ (⌈8 / ε⌉₊) := by
          dsimp only [C_pig]
          have hpow := pow_le_pow_left₀ (Nat.cast_nonneg B_const) hB_le (⌈8 / ε⌉₊)
          linarith only [hB1, hpow]
        have h1 := Real.log_le_log (by dsimp only [C_pig]; positivity) hC_le
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_ofNat, ← hL2_eq] at h1
        have hlog74 : Real.log 74 ≤ 5 := by
          have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
            simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
          have h5' : (74 : ℝ) ≤ Real.exp 5 := by
            calc (74 : ℝ) ≤ (2.7 : ℝ) ^ 5 := by norm_num
              _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he27 5
              _ = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
          have := Real.log_le_log (by norm_num) h5'; rwa [Real.log_exp] at this
        have hprod : (⌈8 / ε⌉₊ : ℝ) * (2 * L2) ≤ 18 * L2 ^ 2 := by
          calc (⌈8 / ε⌉₊ : ℝ) * (2 * L2) ≤ (9 / ε) * (2 * L2) := mul_le_mul_of_nonneg_right hceil_le (by positivity)
            _ = 18 * (1 / ε) * L2 := by ring
            _ ≤ 18 * L2 * L2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_eps_le (by norm_num)) (by positivity)
            _ = 18 * L2 ^ 2 := by ring
        have h18 : 5 + 18 * L2 ^ 2 ≤ (1 / 30) * (1000 * L ^ ((3 : ℝ) / 4)) := by
          have hL2sq : L2 ^ 2 ≤ L ^ ((1 : ℝ) / 5) := by
            have hsq := pow_le_pow_left₀ (by positivity) hL2_le_L10 2
            rwa [← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 2, ← Real.rpow_mul hL_pos.le,
                show ((1 : ℝ) / 10) * ((2 : ℕ) : ℝ) = 1 / 5 by norm_num] at hsq
          have hmono : L ^ ((1 : ℝ) / 5) ≤ L ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
          have hL34_ge1 : (1 : ℝ) ≤ L ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith only [hL_ge3]) (by norm_num)
          linarith only [hL2sq, hmono, hL34_ge1]
        linarith only [h1, hlog74, hprod, h18, hεL_ge]
      rw [Real.rpow_def_of_pos hRsq_pos]
      calc C_pig = Real.exp (Real.log C_pig) := (Real.exp_log (by dsimp only [C_pig]; positivity)).symm
        _ ≤ Real.exp (L * (ε / 30)) := Real.exp_le_exp.mpr (by linarith only [hlog_Cpig])
    have h8 : (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * L ≤ (R_sq : ℝ) ^ (ε / 6) := by
      have hle : (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * L ≤ L ^ (30 : ℕ) := by
        have hMf : (M_fejer : ℝ) ≤ 32 * L ^ 2 := by
          dsimp only [M_fejer]; push_cast
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hNbuck_L 2) (by norm_num)
        have h16δ : 16 / (ε * δ) ≤ L ^ 4 := by
          have h1 : 16 / (ε * δ) ≤ 512 * (1 / ε) ^ 3 := by
            rw [div_le_iff₀ (by dsimp only [δ]; positivity)]
            have h2 : 512 * (1 / ε) ^ 3 * (ε * (ε ^ 2 / 32)) = 16 := by field_simp [hε_pos.ne']; ring
            have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_ge hε_pos.le) (show (0 : ℝ) ≤ 512 * (1 / ε) ^ 3 by positivity)
            linarith only [h2, h3]
          calc 16 / (ε * δ) ≤ 512 * (1 / ε) ^ 3 := h1
            _ ≤ L * L ^ 3 := mul_le_mul (by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)])
                (pow_le_pow_left₀ (by positivity) (le_trans hinv_eps_le hL_ge_L2) 3) (by positivity) hL_pos.le
            _ = L ^ 4 := by ring
        have hbr : 2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1 ≤ L ^ 5 := by
          have hL4 : 64 * L ^ 2 + 1 ≤ L ^ 4 := by
            have h65 : (65 : ℝ) ≤ L ^ 2 := by
              have h1e := Real.add_one_le_exp ((10 : ℝ) ^ 40)
              nlinarith only [hL_ge_exp40, h1e, hL_ge3]
            nlinarith only [h65, pow_pos hL_pos 2, hL_ge3]
          have h2L4 : 2 * L ^ 4 ≤ L ^ 5 := by nlinarith only [hL_ge3, pow_pos hL_pos 4]
          linarith only [hMf, h16δ, hL4, h2L4]
        have h8e : 8 / ε ≤ L ^ 2 := by
          have : 8 / ε = 8 * (1 / ε) := by ring
          have h8L : (8 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
          rw [this]; calc 8 * (1 / ε) ≤ L * L := mul_le_mul h8L (le_trans hinv_eps_le hL_ge_L2) (by positivity) hL_pos.le
            _ = L ^ 2 := by ring
        calc (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * L
            ≤ L ^ 5 * L ^ 2 * L := mul_le_mul_of_nonneg_right (mul_le_mul hbr h8e (by positivity) (by positivity)) hL_pos.le
          _ = L ^ 8 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 8 (by omega)
      exact le_trans hle (by simpa only [show (1 / 6 : ℝ) * ε = ε / 6 by ring] using hL_pow_le_R (1 / 6) (by norm_num) (by norm_num))
    have h9 : 44 * C_fejer * L ^ 2 < (R_sq : ℝ) ^ (ε / 10) := by
      have hle : 44 * C_fejer * L ^ 2 < L ^ (30 : ℕ) := by
        have hMf : (M_fejer : ℝ) ≤ L ^ 3 := by
          dsimp only [M_fejer]; push_cast
          have h32L : (32 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
          calc 32 * (N_buck : ℝ) ^ 2 ≤ L * L ^ 2 := mul_le_mul h32L (pow_le_pow_left₀ (Nat.cast_nonneg _) hNbuck_L 2) (by positivity) hL_pos.le
            _ = L ^ 3 := by ring
        have hCeX : C_eX ≤ L ^ 4 := by
          have h1 : C_eX ≤ 110 * (K_step : ℝ) * (1 / ε) ^ 2 := by
            dsimp only [C_eX]
            rw [div_le_iff₀ (by positivity)]
            have h2 : 110 * (K_step : ℝ) * (1 / ε) ^ 2 * (ε * ((5 / 16) * ε)) = (550 / 16) * (K_step : ℝ) := by field_simp [hε_pos.ne']; ring
            have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγp_ge hε_pos.le) (show (0 : ℝ) ≤ 110 * (K_step : ℝ) * (1 / ε) ^ 2 by positivity)
            have hKnn : (0 : ℝ) ≤ (K_step : ℝ) := Nat.cast_nonneg K_step
            linarith only [h2, h3, hKnn]
          have h110L : (110 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
          calc C_eX ≤ 110 * (K_step : ℝ) * (1 / ε) ^ 2 := h1
            _ ≤ L * L * L ^ 2 := mul_le_mul (mul_le_mul h110L hK_L (Nat.cast_nonneg _) hL_pos.le)
                (pow_le_pow_left₀ (by positivity) (le_trans hinv_eps_le hL_ge_L2) 2) (by positivity) (by positivity)
            _ = L ^ 4 := by ring
        have h12 : 1 + 12 * C_eX ≤ L ^ 5 := by
          have h13 : (13 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
          have h1L : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith only [hL_ge3])
          have h13L : 13 * L ^ 4 ≤ L ^ 5 := by nlinarith only [h13, pow_pos hL_pos 4]
          linarith only [hCeX, h1L, h13L]
        have h2816L : (44 * 64 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
        have hCf_le : 44 * C_fejer * L ^ 2 ≤ L ^ 14 := by
          dsimp only [C_fejer]
          calc 44 * (64 * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX)) * L ^ 2
              = (44 * 64) * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX) * L ^ 2 := by ring
            _ ≤ L * (L ^ 3) ^ 2 * L ^ 5 * L ^ 2 := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul h2816L
                  (pow_le_pow_left₀ (Nat.cast_nonneg _) hMf 2) (by positivity) hL_pos.le) h12 (by dsimp only [C_eX]; positivity) (by positivity)) (by positivity)
            _ = L ^ 14 := by ring
        exact lt_of_le_of_lt hCf_le (pow_lt_pow_right₀ (by linarith only [hL_ge3]) (by omega))
      exact lt_of_lt_of_le hle (by simpa only [show (1 / 10 : ℝ) * ε = ε / 10 by ring] using hL_pow_le_R (1 / 10) (by norm_num) (by norm_num))
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hH_upper⟩
  -- Dispatch `p` to whichever of `a`, `b`, `c_nat` it divides and kill!
  have hlog_a_le : Real.log (a : ℝ) ≤ H := Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (by omega : a ≤ c_nat))
  have hlog_b_le : Real.log (b : ℝ) ≤ H := Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c_nat))
  have hp_dvd_abc : p ∣ a * b * c_nat := Nat.dvd_of_mem_primeFactors hp_pf
  rcases hp_pr.dvd_mul.mp hp_dvd_abc with hp_ab | hp_c
  · rcases hp_pr.dvd_mul.mp hp_ab with hp_a | hp_b
    · have hp_nb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_a h)
      have hp_nc : ¬ p ∣ c_nat := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd hp_a h)
      have hfact_eq : (a * b * c_nat).factorization p = a.factorization p := by
        rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hp_nb, Nat.factorization_eq_zero_of_not_dvd hp_nc]
      have hγ_eq : γ_p = ((a.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_p, γ_fn]; rw [hfact_eq]
      have hmul_eq : c_nat * b * a = a * b * c_nat := by ring
      have hp_mem_a : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp_a, by omega⟩
      exact kill_at_weighted_prime_subset (P_hi := P_hi) hc1 hb ha hcop_bc.symm hcop_ac.symm hcop.symm
        (Or.inr (by omega)) (by rw [hmul_eq]; exact hP_hi_sub) hR_eq hε_pos hε_le hH_pos hLR_ge_L hBR_sq_le
        le_rfl hlog_b_le hlog_a_le hgap_c' hgap_b' (by rw [hmul_eq]; exact hsmooth)
        hp_hi_abc hp_mem_a hp_big (by rw [← hγ_eq]; exact hp_wt) hH_big_full hRsq_ge2 (by rw [← hγ_eq]; exact h10_thresh)
    · have hp_na : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd h hp_b)
      have hp_nc : ¬ p ∣ c_nat := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hp_b h)
      have hfact_eq : (a * b * c_nat).factorization p = b.factorization p := by
        rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nc]
      have hγ_eq : γ_p = ((b.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_p, γ_fn]; rw [hfact_eq]
      have hmul_eq : c_nat * a * b = a * b * c_nat := by ring
      have hp_mem_b : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp_b, by omega⟩
      exact kill_at_weighted_prime_subset (P_hi := P_hi) hc1 ha hb hcop_ac.symm hcop_bc.symm hcop
        (Or.inr (by omega)) (by rw [hmul_eq]; exact hP_hi_sub) hR_eq hε_pos hε_le hH_pos hLR_ge_L hBR_sq_le
        le_rfl hlog_a_le hlog_b_le hgap_c' hgap_a' (by rw [hmul_eq]; exact hsmooth)
        hp_hi_abc hp_mem_b hp_big (by rw [← hγ_eq]; exact hp_wt) hH_big_full hRsq_ge2 (by rw [← hγ_eq]; exact h10_thresh)
  · have hp_na : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hp_c)
    have hp_nb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hp_c)
    have hfact_eq : (a * b * c_nat).factorization p = c_nat.factorization p := by
      rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
      simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nb]
    have hγ_eq : γ_p = ((c_nat.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_p, γ_fn]; rw [hfact_eq]
    have hp_mem_c : p ∈ c_nat.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp_c, by omega⟩
    exact kill_at_weighted_prime_subset (P_hi := P_hi) ha hb hc1 hcop hcop_ac hcop_bc
      (Or.inl habc) hP_hi_sub hR_eq hε_pos hε_le hH_pos hLR_ge_L hBR_sq_le
      hlog_a_le hlog_b_le le_rfl hgap_a' hgap_b' hsmooth
      hp_hi_abc hp_mem_c hp_big (by rw [← hγ_eq]; exact hp_wt) hH_big_full hRsq_ge2 (by rw [← hγ_eq]; exact h10_thresh)


end UniversalSubsetShearedEngine

/-! ### 4절: 전역 임계지수·짝수준위 제외 근기($R_{>T, \ne e_2}$) 미니맥스 `abc`, 순수 $R_{>T}$ `abc`, 거의-유계지수 다항로그 `abc`, 및 Frey–Szpiro 주 정리 -/

section GlobalThresholdEvenExcludedBreakthroughs

/-- 보조정리: `x ↦ log(x + 2) * ((log3R(x + 2))^3 / log2R(x + 2))`의 단조성 (`1 ≤ x ≤ y`). -/
private lemma sharp_subpoly_exp_mono_m118 {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    Real.log (x + 2) * ((log3R (x + 2)) ^ (3 : ℕ) / log2R (x + 2)) ≤
      Real.log (y + 2) * ((log3R (y + 2)) ^ (3 : ℕ) / log2R (y + 2)) := by
  set u := Real.log (x + 2)
  set v := Real.log (y + 2)
  have hu_ge1 : 1 ≤ u :=
    le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by linarith))
  have huv : u ≤ v := Real.log_le_log (by linarith) (by linarith)
  have hv_ge1 : 1 ≤ v := le_trans hu_ge1 huv
  have hL2x_gt1 : 1 < log2R (x + 2) := log2R_gt_one_m118 (x + 2)
  have hL2y_gt1 : 1 < log2R (y + 2) := log2R_gt_one_m118 (y + 2)
  have hL3x_gt1 : 1 < log3R (x + 2) := log3R_gt_one_m118 (x + 2)
  have hL3_mono : log3R (x + 2) ≤ log3R (y + 2) := by
    dsimp only [log3R, log2R]
    refine Real.log_le_log (by norm_num) (max_le (le_max_left 3 _) (le_trans ?_ (le_max_right 3 _)))
    exact Real.log_le_log (by norm_num) (max_le (le_max_left 3 _) (le_trans huv (le_max_right 3 _)))
  have hL3_cube_mono : (log3R (x + 2)) ^ (3 : ℕ) ≤ (log3R (y + 2)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by linarith only [hL3x_gt1]) hL3_mono 3
  -- Helper: `3 ≤ a ≤ b → a / log a ≤ b / log b`
  have hdiv_mono3 : ∀ a b : ℝ, 3 ≤ a → a ≤ b → a / Real.log a ≤ b / Real.log b := by
    intro a b ha3 hab
    have hloga_ge1 : 1 ≤ Real.log a := le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) ha3)
    have hlogb_ge1 : 1 ≤ Real.log b := le_trans hloga_ge1 (Real.log_le_log (by linarith) hab)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hsub := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < b) (by linarith : 0 < a))
    rw [Real.log_div (by linarith) (by linarith)] at hsub
    have hmul : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) :=
      mul_le_mul_of_nonneg_left hsub (by linarith)
    have hba : a * (b / a - 1) = b - a := by field_simp [(by linarith : a ≠ 0)]
    have hba_le : b - a ≤ (b - a) * Real.log a := le_mul_of_one_le_right (by linarith) hloga_ge1
    linarith only [hmul, hba, hba_le]
  have hfrac_mono : u / log2R (x + 2) ≤ v / log2R (y + 2) := by
    dsimp only [log2R]
    change u / Real.log (max 3 u) ≤ v / Real.log (max 3 v)
    by_cases hv3 : v ≤ 3
    · have hu3 : u ≤ 3 := le_trans huv hv3
      rw [max_eq_left hu3, max_eq_left hv3]
      exact div_le_div_of_nonneg_right huv (by linarith only [log_three_ge_one_m118])
    · push Not at hv3
      rw [max_eq_right hv3.le]
      by_cases hu3 : u ≤ 3
      · rw [max_eq_left hu3]
        exact le_trans (div_le_div_of_nonneg_right hu3 (by linarith only [log_three_ge_one_m118]))
          (hdiv_mono3 3 v le_rfl hv3.le)
      · push Not at hu3
        rw [max_eq_right hu3.le]
        exact hdiv_mono3 u v hu3.le huv
  have hrew_x : u * ((log3R (x + 2)) ^ (3 : ℕ) / log2R (x + 2)) = (u / log2R (x + 2)) * (log3R (x + 2)) ^ (3 : ℕ) := by ring
  have hrew_y : v * ((log3R (y + 2)) ^ (3 : ℕ) / log2R (y + 2)) = (v / log2R (y + 2)) * (log3R (y + 2)) ^ (3 : ℕ) := by ring
  rw [hrew_x, hrew_y]
  exact mul_le_mul hfrac_mono hL3_cube_mono (by positivity) (by positivity)

/-- **주 정리 118.3 (`unconditional_global_threshold_evenExcluded_sharp_subpoly_abc`)**:
절대 상수 $C > 0$가 존재하여, **모든** 임계치 $T \ge 1$과 **모든** 서로소 $a + b = c$ ($1 \le a, b$,
$\omega(a), \omega(b), \omega(c)$ 모두 완전 무제한!)에서
$R = \operatorname{rad}(a b c)$, $e_2 = v_2(a b c) \ge 1$,
$R_{>T, \ne e_2} = \prod_{p \mid abc,\, v_p > T,\, v_p \ne e_2} p$라 할 때:
$$\log c \le \exp\!\left(C \cdot \log(R_{>T, \ne e_2} + 2) \cdot
  \frac{(\log_3(R_{>T, \ne e_2} + 2))^3}{\log_2(R_{>T, \ne e_2} + 2)}\right) \cdot
  \exp\!\left(C \cdot T \log(T + 2)\right) \cdot (\log(R + 2))^{3 T + 6}$$
가 무조건적으로 성립한다! -/
theorem unconditional_global_threshold_evenExcluded_sharp_subpoly_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T a b c : ℕ), 1 ≤ T → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let R : ℕ := rad (a * b * c)
        let R_rem : ℕ := highRadTE T ((a * b * c).factorization 2) (a * b * c)
        Real.log (c : ℝ) ≤
          Real.exp (C * Real.log ((R_rem : ℝ) + 2) *
            ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
            Real.exp (C * ((T : ℝ) * Real.log ((T : ℝ) + 2))) *
            (Real.log ((R : ℝ) + 2)) ^ (3 * T + 6) := by
  set R0_real : ℝ := Real.exp (Real.exp ((10 : ℝ) ^ 40))
  set R0 : ℕ := max 30 (⌈R0_real⌉₊ + 1)
  obtain ⟨K0, hK0_pos, hK0⟩ := unconditional_polylog_abc_of_bounded_threshold_evenExcluded_radical R0
  set C_small : ℝ := Real.log (K0 + 2) * Real.log (max 3 (Real.log ((R0 : ℝ) + 2)))
  set C_tot : ℝ := max 8000000 (C_small + 1)
  have hC_ge8M : (8000000 : ℝ) ≤ C_tot := le_max_left _ _
  refine ⟨C_tot, by linarith only [hC_ge8M], ?_⟩
  intro T a b c_nat hT ha hb hcop habc
  dsimp only
  set R : ℕ := rad (a * b * c_nat)
  set e2 : ℕ := (a * b * c_nat).factorization 2
  set R_rem : ℕ := highRadTE T e2 (a * b * c_nat)
  set L_R : ℝ := Real.log ((R : ℝ) + 2)
  set uT : ℝ := (T : ℝ) * Real.log ((T : ℝ) + 2)
  have hc1 : 1 ≤ c_nat := by omega
  have hT_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlogT2_ge1 : 1 ≤ Real.log ((T : ℝ) + 2) :=
    le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by linarith only [hT_r]))
  have huT_ge1 : 1 ≤ uT := by dsimp only [uT]; nlinarith only [hT_r, hlogT2_ge1]
  have hT_le_uT : (T : ℝ) ≤ uT := by dsimp only [uT]; nlinarith only [hT_r, hlogT2_ge1]
  have hR_pos_nat : 1 ≤ R := rad_pos _
  have hRrem_pos_nat : 1 ≤ R_rem := highRadTE_pos T e2 _
  have hRrem_le_R : R_rem ≤ R := highRadTE_le_rad T e2 _
  have hLR_ge1 : 1 ≤ L_R :=
    le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R + 2)))
  have hLrem2_ge1 : 1 ≤ Real.log ((R_rem : ℝ) + 2) :=
    le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R_rem + 2)))
  have hL2p_gt1 : 1 < log2R ((R_rem : ℝ) + 2) := log2R_gt_one_m118 ((R_rem : ℝ) + 2)
  have hL3p_gt1 : 1 < log3R ((R_rem : ℝ) + 2) := log3R_gt_one_m118 ((R_rem : ℝ) + 2)
  -- Case 1: Bounded `R_rem ≤ R0` → immediate from Theorem 118.1 (`unconditional_polylog_abc_of_bounded_threshold_evenExcluded_radical`)!
  by_cases hRrem_small : R_rem ≤ R0
  · have h1 := hK0 T a b c_nat hT ha hb hcop habc hRrem_small
    have hL2p_le : log2R ((R_rem : ℝ) + 2) ≤ Real.log (max 3 (Real.log ((R0 : ℝ) + 2))) := by
      dsimp only [log2R]
      refine Real.log_le_log (by norm_num) (max_le (le_max_left _ _) ?_)
      exact le_trans (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hRrem_small 2)) (le_max_right _ _)
    have hcube_ge : 1 / log2R ((R_rem : ℝ) + 2) ≤ (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2) :=
      div_le_div_of_nonneg_right (one_le_pow₀ hL3p_gt1.le) (by linarith only [hL2p_gt1])
    have hexp_ge : Real.log (K0 + 2) ≤ C_tot * Real.log ((R_rem : ℝ) + 2) *
        ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by
      have hCsm : C_small ≤ C_tot := le_trans (by linarith) (le_max_right _ _)
      have hlogK_nn : 0 ≤ Real.log (K0 + 2) := Real.log_nonneg (by linarith only [hK0_pos])
      have hL2p_ne : log2R ((R_rem : ℝ) + 2) ≠ 0 := by linarith only [hL2p_gt1]
      calc Real.log (K0 + 2)
          ≤ Real.log (K0 + 2) * Real.log ((R_rem : ℝ) + 2) := le_mul_of_one_le_right hlogK_nn hLrem2_ge1
        _ = (Real.log (K0 + 2) * log2R ((R_rem : ℝ) + 2)) * (Real.log ((R_rem : ℝ) + 2) * (1 / log2R ((R_rem : ℝ) + 2))) := by
            field_simp [hL2p_ne]
        _ ≤ C_small * (Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hL2p_le hlogK_nn)
              (mul_le_mul_of_nonneg_left hcube_ge (by linarith only [hLrem2_ge1])) (by positivity)
              (mul_nonneg hlogK_nn (Real.log_nonneg (le_trans (by norm_num) (le_max_left 3 _))))
        _ ≤ C_tot * (Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_right hCsm (by positivity)
        _ = C_tot * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by ring
    have hK0_le_exp : K0 ≤ Real.exp (C_tot * Real.log ((R_rem : ℝ) + 2) *
        ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) := by
      calc K0 ≤ K0 + 2 := by linarith
        _ = Real.exp (Real.log (K0 + 2)) := (Real.exp_log (by linarith only [hK0_pos])).symm
        _ ≤ _ := Real.exp_le_exp.mpr hexp_ge
    have hexpT_le : Real.exp (4200 * uT) ≤ Real.exp (C_tot * uT) :=
      Real.exp_le_exp.mpr (by nlinarith only [hC_ge8M, huT_ge1])
    have hLR_pow_le : L_R ^ (2 * T + 5) ≤ L_R ^ (3 * T + 6) :=
      pow_le_pow_right₀ hLR_ge1 (by omega)
    exact le_trans h1 (mul_le_mul (mul_le_mul hK0_le_exp hexpT_le (Real.exp_pos _).le (Real.exp_pos _).le)
      hLR_pow_le (by positivity) (by positivity))
  -- Case 2: Large `R_rem > R0` (`L2 ≥ 10^40`) → invoke `subset_sheared_abc_contradiction`!
  push Not at hRrem_small
  have hRrem_gt_real : R0_real < (R_rem : ℝ) := by
    have h1 : (R0 : ℝ) < (R_rem : ℝ) := by exact_mod_cast hRrem_small
    have h2 : R0_real ≤ (⌈R0_real⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈R0_real⌉₊ : ℝ) + 1 ≤ (R0 : ℝ) := by exact_mod_cast le_max_right 30 (⌈R0_real⌉₊ + 1)
    linarith only [h1, h2, h3]
  have hRrem_ge2 : (2 : ℝ) ≤ (R_rem : ℝ) := by exact_mod_cast (by omega : 2 ≤ R_rem)
  have hRrem_pos : (0 : ℝ) < (R_rem : ℝ) := by linarith only [hRrem_ge2]
  set L : ℝ := Real.log (R_rem : ℝ)
  set L2 : ℝ := log2R (R_rem : ℝ)
  set L3 : ℝ := log3R (R_rem : ℝ)
  have hL_ge_exp40 : Real.exp ((10 : ℝ) ^ 40) ≤ L := by
    have h2 := Real.log_le_log (Real.exp_pos _) hRrem_gt_real.le; rwa [Real.log_exp] at h2
  have hL_ge3 : 3 ≤ L := le_trans (by have := Real.add_one_le_exp ((10 : ℝ) ^ 40); linarith only [this]) hL_ge_exp40
  have hL_pos : 0 < L := by linarith only [hL_ge3]
  have hL2_ge : (10 : ℝ) ^ 40 ≤ L2 := by
    have h3 := Real.log_le_log (Real.exp_pos _) hL_ge_exp40; rw [Real.log_exp] at h3
    dsimp only [L2, log2R]; rw [max_eq_right hL_ge3]; exact h3
  have hL2_gt1 : 1 < L2 := log2R_gt_one_m118 (R_rem : ℝ)
  have hL3_gt1 : 1 < L3 := log3R_gt_one_m118 (R_rem : ℝ)
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL_ge3]
  have hL3_eq : L3 = Real.log L2 := by
    dsimp only [L3, log3R]; rw [max_eq_right (by linarith only [hL2_ge] : 3 ≤ L2)]
  set ε : ℝ := 4000000 * (L3 ^ (3 : ℕ) / L2)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 10 := by
    have h1 : L3 ≤ 4 * L2 ^ ((1 : ℝ) / 4) := by rw [hL3_eq]; exact log_le_four_rpow_quarter_m118 (by linarith only [hL2_ge])
    have hcube : L3 ^ (3 : ℕ) ≤ 64 * L2 ^ ((3 : ℝ) / 4) := by
      have h := pow_le_pow_left₀ (by linarith only [hL3_gt1]) h1 3
      rw [mul_pow, ← Real.rpow_natCast (L2 ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul (by linarith only [hL2_ge])] at h
      norm_num at h; exact h
    have h14 : (10 : ℝ) ^ 10 ≤ L2 ^ ((1 : ℝ) / 4) := by
      have h := Real.rpow_le_rpow (by positivity) hL2_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h10 : ((10 : ℝ) ^ 40) ^ ((1 : ℝ) / 4) = (10 : ℝ) ^ 10 := by
        rw [← Real.rpow_natCast (10 : ℝ) 40, ← Real.rpow_mul (by norm_num),
            show ((40 : ℕ) : ℝ) * ((1 : ℝ) / 4) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith only [h, h10]
    have hpow : L2 ^ ((3 : ℝ) / 4) * L2 ^ ((1 : ℝ) / 4) = L2 := by
      rw [← Real.rpow_add (by linarith only [hL2_ge] : 0 < L2)]; norm_num
    have hrat : L3 ^ (3 : ℕ) / L2 ≤ 64 / (10 : ℝ) ^ 10 := by
      rw [div_le_div_iff₀ (by linarith only [hL2_ge]) (by positivity)]
      calc L3 ^ (3 : ℕ) * (10 : ℝ) ^ 10 ≤ (64 * L2 ^ ((3 : ℝ) / 4)) * L2 ^ ((1 : ℝ) / 4) :=
            mul_le_mul hcube h14 (by positivity) (by positivity)
        _ = 64 * (L2 ^ ((3 : ℝ) / 4) * L2 ^ ((1 : ℝ) / 4)) := by ring
        _ = 64 * L2 := by rw [hpow]
    dsimp only [ε]; linarith only [hrat]
  have hε_ge_4M : 4000000 / L2 ≤ ε := by
    have h1 : 1 ≤ L3 ^ (3 : ℕ) := one_le_pow₀ hL3_gt1.le
    dsimp only [ε]
    have h2 := div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ L2 by linarith only [hL2_ge])
    linarith only [h2, show 4000000 / L2 = 4000000 * (1 / L2) by ring]
  set E_sub : ℝ := L * L3 / L2
  have hE_pos : 0 < E_sub := by dsimp only [E_sub]; positivity
  have hE_le_eps : 6200 * E_sub ≤ (ε / 100) * L := by
    have h1 : L3 ≤ L3 ^ (3 : ℕ) := by
      have hsq : L3 ≤ L3 ^ (2 : ℕ) := by nlinarith only [hL3_gt1]
      nlinarith only [hL3_gt1, hsq]
    have h2 : 6200 * (L3 / L2) ≤ 40000 * (L3 ^ (3 : ℕ) / L2) := by
      have hdiv := div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ L2 by linarith only [hL2_ge])
      have hnn : 0 ≤ L3 ^ (3 : ℕ) / L2 := by positivity
      linarith only [hdiv, hnn]
    have h3 := mul_le_mul_of_nonneg_right h2 hL_pos.le
    dsimp only [E_sub, ε]
    linarith only [h3, show 6200 * (L * L3 / L2) = 6200 * (L3 / L2) * L by ring,
      show 4000000 * (L3 ^ (3 : ℕ) / L2) / 100 * L = 40000 * (L3 ^ (3 : ℕ) / L2) * L by ring]
  have hexp_le_R100 : Real.exp (6200 * E_sub) ≤ (R_rem : ℝ) ^ (ε / 100) := by
    rw [Real.rpow_def_of_pos hRrem_pos]
    exact Real.exp_le_exp.mpr (by linarith only [hE_le_eps])
  -- External scale `L_ext := exp(2100 * uT) * L_R^(T + 2)` (exact square root of `exp(4200*uT) * L_R^(2*T+4)`!)
  set L_ext : ℝ := Real.exp (2100 * uT) * L_R ^ (T + 2)
  have hLR_ge_L : L ≤ L_R := Real.log_le_log hRrem_pos (by exact_mod_cast (by omega : R_rem ≤ R + 2))
  have hLext_ge_LR : L_R ≤ L_ext := by
    dsimp only [L_ext]
    have h1 : (1 : ℝ) ≤ Real.exp (2100 * uT) := Real.one_le_exp (by linarith only [huT_ge1])
    have h2 : L_R ≤ L_R ^ (T + 2) := le_self_pow₀ hLR_ge1 (by omega)
    exact le_trans h2 (le_mul_of_one_le_left (by positivity) h1)
  have hLext_ge_L : L ≤ L_ext := le_trans hLR_ge_L hLext_ge_LR
  have hLext_ge1 : 1 ≤ L_ext := le_trans hLR_ge1 hLext_ge_LR
  have hLext_ge_exp40 : Real.exp ((10 : ℝ) ^ 40) ≤ L_ext := le_trans hL_ge_exp40 hLext_ge_L
  have hBR_sq_le : (Real.log (L_ext + 2)) ^ (2 : ℕ) ≤ L_ext ^ ((1 : ℝ) / 2) := by
    have h1 := log_sq_le_16_rpow_third_m118 hLext_ge1
    have h16_le : (16 : ℝ) ≤ L_ext ^ ((1 : ℝ) / 6) := by
      have h16_6 : (16 : ℝ) ^ (6 : ℕ) ≤ L_ext := by
        have hsum := Real.add_one_le_exp ((10 : ℝ) ^ 40)
        have hnum : (16 : ℝ) ^ (6 : ℕ) ≤ (10 : ℝ) ^ 40 + 1 := by norm_num
        linarith only [hsum, hnum, hLext_ge_exp40]
      have h := Real.rpow_le_rpow (by positivity) h16_6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_natCast (16 : ℝ) 6, ← Real.rpow_mul (by norm_num),
          show ((6 : ℕ) : ℝ) * ((1 : ℝ) / 6) = 1 by norm_num, Real.rpow_one] at h
      exact h
    have hpow : L_ext ^ ((1 : ℝ) / 6) * L_ext ^ ((1 : ℝ) / 3) = L_ext ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add (by linarith only [hLext_ge1])]; norm_num
    calc (Real.log (L_ext + 2)) ^ (2 : ℕ) ≤ 16 * L_ext ^ ((1 : ℝ) / 3) := h1
      _ ≤ L_ext ^ ((1 : ℝ) / 6) * L_ext ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right h16_le (by positivity)
      _ = L_ext ^ ((1 : ℝ) / 2) := hpow
  have hLext_sq : L_ext ^ (2 : ℕ) = Real.exp (4200 * uT) * L_R ^ (2 * T + 4) := by
    dsimp only [L_ext]
    rw [mul_pow, ← Real.exp_natCast_mul, ← pow_mul]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; omega
  have hLext_cube : L_ext ^ (3 : ℕ) = Real.exp (6300 * uT) * L_R ^ (3 * T + 6) := by
    dsimp only [L_ext]
    rw [mul_pow, ← Real.exp_natCast_mul, ← pow_mul]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; omega
  have hMev_le_sq : Real.exp (4100 * uT) * L_R ^ (2 * T + 4) ≤ L_ext ^ (2 : ℕ) := by
    rw [hLext_sq]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [huT_ge1])) (by positivity)
  have hM3_le_sq : Real.exp (4100 * uT) * L_R ^ (2 * T + 3) ≤ L_ext ^ (2 : ℕ) := by
    have h1 : L_R ^ (2 * T + 3) ≤ L_R ^ (2 * T + 4) := pow_le_pow_right₀ hLR_ge1 (by omega)
    exact le_trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) hMev_le_sq
  -- Contradiction if `log c > RHS`!
  by_contra hnot; push Not at hnot
  set H : ℝ := Real.log (c_nat : ℝ)
  have hH_big_full : (R_rem : ℝ) ^ ε * L_ext ^ (3 : ℕ) < H := by
    have hRε : (R_rem : ℝ) ^ ε ≤ Real.exp (C_tot * Real.log ((R_rem : ℝ) + 2) *
        ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) := by
      rw [Real.rpow_def_of_pos hRrem_pos]
      refine Real.exp_le_exp.mpr ?_
      have hL_le : L ≤ Real.log ((R_rem : ℝ) + 2) := Real.log_le_log hRrem_pos (by linarith)
      have hL2_le_2 : log2R ((R_rem : ℝ) + 2) ≤ 2 * L2 := by
        have hsq : (R_rem : ℝ) + 2 ≤ (R_rem : ℝ) ^ (2 : ℕ) := by nlinarith only [hRrem_ge2]
        have h1 := Real.log_le_log (by positivity) hsq
        rw [Real.log_pow, Nat.cast_ofNat] at h1
        have h2 : log2R ((R_rem : ℝ) + 2) ≤ Real.log (2 * L) := by
          dsimp only [log2R]
          exact Real.log_le_log (by norm_num) (max_le (by linarith only [hL_ge3]) h1)
        rw [Real.log_mul (by norm_num) hL_pos.ne', ← hL2_eq] at h2
        linarith only [h2, log_two_lt_one_m118, hL2_ge]
      have hL3_mono : L3 ≤ log3R ((R_rem : ℝ) + 2) := by
        dsimp only [L3, log3R]
        refine Real.log_le_log (by norm_num) (max_le (le_max_left 3 _) (le_trans ?_ (le_max_right 3 _)))
        dsimp only [log2R]
        exact Real.log_le_log (by norm_num) (max_le (le_max_left 3 _) (le_trans hL_le (le_max_right 3 _)))
      have hfrac : L3 ^ (3 : ℕ) / L2 ≤ 2 * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by
        have h1 : L3 ^ (3 : ℕ) ≤ (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith only [hL3_gt1]) hL3_mono 3
        have h2 : L3 ^ (3 : ℕ) / (2 * L2) ≤ (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2) :=
          div_le_div₀ (by positivity) h1 (by linarith only [hL2p_gt1]) hL2_le_2
        linarith only [h2, show L3 ^ (3 : ℕ) / (2 * L2) = (L3 ^ (3 : ℕ) / L2) / 2 by ring]
      have hprod : L * (L3 ^ (3 : ℕ) / L2) ≤ 2 * (Real.log ((R_rem : ℝ) + 2) *
          ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) := by
        calc L * (L3 ^ (3 : ℕ) / L2)
            ≤ Real.log ((R_rem : ℝ) + 2) * (2 * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) :=
              mul_le_mul hL_le hfrac (by positivity) (by linarith only [hLrem2_ge1])
          _ = 2 * (Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) := by ring
      dsimp only [ε]
      have hnn : 0 ≤ Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by positivity
      have h4M : L * (4000000 * (L3 ^ (3 : ℕ) / L2)) = 4000000 * (L * (L3 ^ (3 : ℕ) / L2)) := by ring
      nlinarith only [h4M, hprod, hC_ge8M, hnn]
    have hLext3_le : L_ext ^ (3 : ℕ) ≤ Real.exp (C_tot * uT) * L_R ^ (3 * T + 6) := by
      rw [hLext_cube]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith only [hC_ge8M, huT_ge1])) (by positivity)
    have hcomb : (R_rem : ℝ) ^ ε * L_ext ^ (3 : ℕ) ≤
        Real.exp (C_tot * Real.log ((R_rem : ℝ) + 2) *
          ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
          Real.exp (C_tot * uT) * L_R ^ (3 * T + 6) := by
      rw [mul_assoc]
      exact mul_le_mul hRε hLext3_le (by positivity) (Real.exp_pos _).le
    exact lt_of_le_of_lt hcomb hnot
  have hcop_ac : a.Coprime c_nat := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c_nat := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  -- Initial upper bound `H ≤ R_rem^7 * L_ext^4`!
  have hH_upper : H ≤ (R_rem : ℝ) ^ (7 : ℕ) * L_ext ^ (4 : ℕ) := by
    set M : ℝ := max 2 H
    have hM2 : 2 ≤ M := le_max_left 2 H
    have hlogM_ge1 : 1 ≤ Real.log (M + 2) :=
      le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by linarith only [hM2]))
    have h6120_le_L : 6120 * E_sub ≤ L := by
      have h1 : (ε / 100) * L ≤ L := mul_le_of_le_one_left hL_pos.le (by linarith only [hε_le])
      linarith only [hE_le_eps, h1, hE_pos]
    have hexp_le_Rrem : Real.exp (6120 * E_sub) ≤ (R_rem : ℝ) := by
      calc Real.exp (6120 * E_sub) ≤ Real.exp L := Real.exp_le_exp.mpr h6120_le_L
        _ = (R_rem : ℝ) := Real.exp_log hRrem_pos
    set S_lo := (a * b * c_nat).primeFactors.filter (fun p => (a * b * c_nat).factorization p ≤ T)
    set S_ev := (a * b * c_nat).primeFactors.filter (fun p => (a * b * c_nat).factorization p = e2)
    set S_hi := highPrimesTE T e2 (a * b * c_nat)
    have hlog_abc_le : Real.log ((a * b * c_nat : ℕ) : ℝ) ≤
        (∑ p ∈ S_lo, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ S_ev, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ S_hi, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ)) := by
      rw [log_eq_sum_factorization_mul_log (Nat.mul_pos (Nat.mul_pos ha hb) hc1)]
      set S_ev' := (a * b * c_nat).primeFactors.filter (fun p => T < (a * b * c_nat).factorization p ∧ (a * b * c_nat).factorization p = e2)
      have hdisj1 : Disjoint S_lo S_ev' := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
      have hdisj2 : Disjoint (S_lo ∪ S_ev') S_hi := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_union.mp h1 with h | h
        · have := (Finset.mem_filter.mp h).2; have := (Finset.mem_filter.mp h2).2.1; omega
        · have := (Finset.mem_filter.mp h).2.2; have := (Finset.mem_filter.mp h2).2.2; exact this ‹_›
      have heq_u : (a * b * c_nat).primeFactors = (S_lo ∪ S_ev') ∪ S_hi := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, S_lo, S_ev', S_hi, highPrimesTE]
        constructor
        · intro hp
          by_cases h1 : (a * b * c_nat).factorization p ≤ T
          · exact Or.inl (Or.inl ⟨hp, h1⟩)
          · by_cases h2 : (a * b * c_nat).factorization p = e2
            · exact Or.inl (Or.inr ⟨hp, by omega, h2⟩)
            · exact Or.inr ⟨hp, by omega, h2⟩
        · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
      have hsub_ev : S_ev' ⊆ S_ev := fun p hp =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.2⟩
      have hsum_ev_le : ∑ p ∈ S_ev', ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤
          ∑ p ∈ S_ev, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_ev fun p hp _ =>
          mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le))
      rw [heq_u, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      linarith only [hsum_ev_le]
    have hSlo_le : ∑ p ∈ S_lo, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤ L_ext ^ (2 : ℕ) := by
      have h1 : ∑ p ∈ S_lo, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤ (T : ℝ) * L_R := by
        have ha1 : ∑ p ∈ S_lo, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤
            ∑ p ∈ S_lo, (T : ℝ) * Real.log (p : ℝ) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.mp hp).2)
            (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le))
        rw [← Finset.mul_sum] at ha1
        have hsum_log : ∑ p ∈ S_lo, Real.log (p : ℝ) ≤ L_R := by
          rw [← Real.log_prod (fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne')]
          have hprod_le : ∏ p ∈ S_lo, p ≤ R :=
            Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
          exact Real.log_le_log (Finset.prod_pos fun p hp =>
            Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
            (by rw [← Nat.cast_prod]; exact_mod_cast (by omega : ∏ p ∈ S_lo, p ≤ R + 2))
        exact le_trans ha1 (mul_le_mul_of_nonneg_left hsum_log (Nat.cast_nonneg T))
      have hT_exp : (T : ℝ) ≤ Real.exp (4100 * uT) := by linarith only [Real.add_one_le_exp (4100 * uT), hT_le_uT, huT_ge1]
      have hLR_p : L_R ≤ L_R ^ (2 * T + 4) := le_self_pow₀ hLR_ge1 (by omega)
      exact le_trans h1 (le_trans (mul_le_mul hT_exp hLR_p (by linarith only [hLR_ge1]) (Real.exp_pos _).le) hMev_le_sq)
    have hSev_raw := c_exp_even_level_sum_TE_subpoly hT ha hb hcop habc hL_ge3 le_rfl
    dsimp only at hSev_raw
    have hSev_le : ∑ p ∈ S_ev, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤
        (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by
      have h1 : Real.exp (6120 * E_sub) * Real.exp (4100 * uT) * L_R ^ (2 * T + 4) ≤ (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) := by
        have hR1 : (R_rem : ℝ) ≤ (R_rem : ℝ) ^ (2 : ℕ) := by nlinarith only [hRrem_ge2]
        rw [mul_assoc]
        exact mul_le_mul (le_trans hexp_le_Rrem hR1) hMev_le_sq (by positivity) (by positivity)
      exact le_trans hSev_raw (mul_le_mul_of_nonneg_right h1 (by positivity))
    have hShi_raw := c_exp_smooth_high_part_TE_subpoly (Q := (R_rem : ℝ)) hT ha hb hcop habc hL_ge3 le_rfl (Nat.cast_nonneg R_rem)
    have hfilt : S_hi.filter (fun p : ℕ => (p : ℝ) ≤ (R_rem : ℝ)) = S_hi :=
      Finset.filter_true_of_mem fun p hp => by
        exact_mod_cast Nat.le_of_dvd (highRadTE_pos T e2 _) (Finset.dvd_prod_of_mem id hp)
    rw [hfilt] at hShi_raw
    have hShi_le : ∑ p ∈ S_hi, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤
        (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by
      have h1 : Real.exp (6120 * E_sub) * (R_rem : ℝ) ≤ (R_rem : ℝ) ^ (2 : ℕ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hexp_le_Rrem hRrem_pos.le
      have h2 : Real.exp (6120 * E_sub) * Real.exp (4100 * uT) * (R_rem : ℝ) * L_R ^ (2 * T + 3) ≤
          (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) := by
        calc _ = (Real.exp (6120 * E_sub) * (R_rem : ℝ)) * (Real.exp (4100 * uT) * L_R ^ (2 * T + 3)) := by ring
          _ ≤ (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) := mul_le_mul h1 hM3_le_sq (by positivity) (by positivity)
      exact le_trans hShi_raw (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hH_le_abc : H ≤ Real.log ((a * b * c_nat : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hc1) (by exact_mod_cast Nat.le_mul_of_pos_left c_nat (Nat.mul_pos ha hb))
    have hR2_ge1 : (1 : ℝ) ≤ (R_rem : ℝ) ^ (2 : ℕ) := one_le_pow₀ (by linarith only [hRrem_ge2])
    have hLext2_ge1 : (1 : ℝ) ≤ L_ext ^ (2 : ℕ) := one_le_pow₀ hLext_ge1
    have hM3_ge1 : (1 : ℝ) ≤ (Real.log (M + 2)) ^ (3 : ℕ) := one_le_pow₀ hlogM_ge1
    have hSlo_full : L_ext ^ (2 : ℕ) ≤ (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by
      have h1 : L_ext ^ (2 : ℕ) ≤ (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) := by nlinarith only [hR2_ge1, hLext2_ge1]
      nlinarith only [h1, hM3_ge1, hLext2_ge1]
    have hM_le_prod : M ≤ 3 * (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by
      dsimp only [M]
      refine max_le ?_ ?_
      · have h12 : (1 : ℝ) ≤ (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) := by nlinarith only [hR2_ge1, hLext2_ge1]
        nlinarith only [h12, hM3_ge1]
      · linarith only [hH_le_abc, hlog_abc_le, hSlo_le, hSev_le, hShi_le, hSlo_full]
    have h64 := log_cube_le_64_sqrt_m118 (by linarith only [hM2] : 1 ≤ M)
    have h1 : M ≤ (192 * (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ)) * Real.sqrt M := by
      calc M ≤ 3 * (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := hM_le_prod
        _ ≤ 3 * (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) * (64 * Real.sqrt M) := mul_le_mul_of_nonneg_left h64 (by positivity)
        _ = (192 * (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ)) * Real.sqrt M := by ring
    have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by linarith only [hM2])
    have hsq_M : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (by linarith only [hM2])
    have hsqrt_le : Real.sqrt M ≤ 192 * (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) := by nlinarith only [h1, hsq_M, hsqrt_pos]
    have hM_sq := pow_le_pow_left₀ hsqrt_pos.le hsqrt_le 2
    rw [Real.sq_sqrt (by linarith only [hM2])] at hM_sq
    have h36k_le : (36864 : ℝ) ≤ (R_rem : ℝ) ^ (3 : ℕ) := by
      have h1' : (36864 : ℝ) ≤ (R_rem : ℝ) := by
        have hsum := Real.sum_le_exp_of_nonneg (by linarith only [hL_ge3] : 0 ≤ L) 2
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        have h36k_L : (36864 : ℝ) ≤ L := by
          have h2 := Real.add_one_le_exp ((10 : ℝ) ^ 40)
          have hnum : (36864 : ℝ) ≤ (10 : ℝ) ^ 40 + 1 := by norm_num
          linarith only [h2, hnum, hL_ge_exp40]
        rw [Real.exp_log hRrem_pos] at hsum; linarith only [hsum, h36k_L]
      have hsq : (R_rem : ℝ) ≤ (R_rem : ℝ) ^ (2 : ℕ) := by nlinarith only [hRrem_ge2]
      nlinarith only [h1', hsq, hRrem_ge2]
    calc H ≤ M := le_max_right 2 H
      _ ≤ (192 * (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ)) ^ 2 := hM_sq
      _ = 36864 * (R_rem : ℝ) ^ (4 : ℕ) * L_ext ^ (4 : ℕ) := by ring
      _ ≤ (R_rem : ℝ) ^ (3 : ℕ) * (R_rem : ℝ) ^ (4 : ℕ) * L_ext ^ (4 : ℕ) := by gcongr
      _ = (R_rem : ℝ) ^ (7 : ℕ) * L_ext ^ (4 : ℕ) := by ring
  -- Bound `(log (max 2 H + 2))^3 ≤ exp(12 * E_sub) * L_ext^(1/2)`!
  have hlogM_cube_le : (Real.log (max 2 H + 2)) ^ (3 : ℕ) ≤ Real.exp (12 * E_sub) * L_ext ^ ((1 : ℝ) / 2) := by
    have hmax_le : max 2 H + 2 ≤ (R_rem : ℝ) ^ (8 : ℕ) * L_ext ^ (4 : ℕ) := by
      have hR7 : (2 : ℝ) ≤ (R_rem : ℝ) ^ (7 : ℕ) := le_trans hRrem_ge2 (le_self_pow₀ (by linarith only [hRrem_ge2]) (by omega))
      have hL4 : (1 : ℝ) ≤ L_ext ^ (4 : ℕ) := one_le_pow₀ hLext_ge1
      have h2_le : (2 : ℝ) ≤ (R_rem : ℝ) ^ (7 : ℕ) * L_ext ^ (4 : ℕ) := by nlinarith only [hR7, hL4]
      have h1 : max 2 H ≤ (R_rem : ℝ) ^ (7 : ℕ) * L_ext ^ (4 : ℕ) := max_le h2_le hH_upper
      have hR8 : 2 * (R_rem : ℝ) ^ (7 : ℕ) ≤ (R_rem : ℝ) ^ (8 : ℕ) := by
        have hp7 : (0 : ℝ) < (R_rem : ℝ) ^ (7 : ℕ) := pow_pos hRrem_pos 7
        have hpow8 : (R_rem : ℝ) ^ (8 : ℕ) = (R_rem : ℝ) * (R_rem : ℝ) ^ (7 : ℕ) := by ring
        nlinarith only [hRrem_ge2, hp7, hpow8]
      calc max 2 H + 2 ≤ 2 * ((R_rem : ℝ) ^ (7 : ℕ) * L_ext ^ (4 : ℕ)) := by linarith only [h1, h2_le]
        _ = (2 * (R_rem : ℝ) ^ (7 : ℕ)) * L_ext ^ (4 : ℕ) := by ring
        _ ≤ (R_rem : ℝ) ^ (8 : ℕ) * L_ext ^ (4 : ℕ) := mul_le_mul_of_nonneg_right hR8 (by positivity)
    have hlog_le : Real.log (max 2 H + 2) ≤ 24 * L * L_ext ^ ((1 : ℝ) / 6) := by
      have h2 : (2 : ℝ) ≤ max 2 H := le_max_left 2 H
      have h1 := Real.log_le_log (by linarith only [h2]) hmax_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      have hlogLext : Real.log L_ext ≤ 4 * L_ext ^ ((1 : ℝ) / 6) :=
        le_trans (Real.log_le_log (by linarith only [hLext_ge1]) (by linarith : L_ext ≤ L_ext + 2))
          (log_le_four_rpow_sixth_m118 hLext_ge1)
      have hLext6 : (1 : ℝ) ≤ L_ext ^ ((1 : ℝ) / 6) := Real.one_le_rpow hLext_ge1 (by norm_num)
      have h8L : 8 * L ≤ 8 * L * L_ext ^ ((1 : ℝ) / 6) := by nlinarith only [hL_pos, hLext6]
      have h16 : 4 * Real.log L_ext ≤ 16 * L * L_ext ^ ((1 : ℝ) / 6) := by
        have h1' : 4 * Real.log L_ext ≤ 16 * L_ext ^ ((1 : ℝ) / 6) := by linarith only [hlogLext]
        have hLext6_nn : 0 ≤ L_ext ^ ((1 : ℝ) / 6) := by positivity
        nlinarith only [h1', hL_ge3, hLext6_nn]
      linarith only [h1, h8L, h16]
    have hlog_nn : 0 ≤ Real.log (max 2 H + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) H])
    have hcube := pow_le_pow_left₀ hlog_nn hlog_le 3
    rw [mul_pow, ← Real.rpow_natCast (L_ext ^ ((1 : ℝ) / 6)) 3, ← Real.rpow_mul (by linarith only [hLext_ge1]),
        show ((1 : ℝ) / 6) * ((3 : ℕ) : ℝ) = 1 / 2 by norm_num] at hcube
    have h24L3 : (24 * L) ^ (3 : ℕ) ≤ Real.exp (12 * E_sub) := by
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Real.log_mul (by norm_num) hL_pos.ne']
      push_cast; rw [← hL2_eq]
      have hL2_le_E : L2 ≤ E_sub := by
        have hsq : L2 ≤ Real.sqrt L := by rw [hL2_eq]; exact log_le_sqrt_self_m118 hL_pos
        have h1 : L2 * L2 ≤ L := by
          have h := mul_le_mul hsq hsq (by linarith only [hL2_gt1]) (Real.sqrt_nonneg L)
          rwa [Real.mul_self_sqrt hL_pos.le] at h
        have h2 : L2 ≤ L / L2 := (le_div_iff₀ (by linarith only [hL2_gt1])).mpr h1
        have h3 : L / L2 ≤ E_sub := by
          have := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
          linarith only [this, show L / L2 * L3 = E_sub by dsimp only [E_sub]; ring]
        exact le_trans h2 h3
      have hlog24 : Real.log 24 ≤ 4 := by
        have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        have h4 : (24 : ℝ) ≤ Real.exp 4 := by
          calc (24 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he27 4
            _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
        have := Real.log_le_log (by norm_num) h4; rwa [Real.log_exp] at this
      linarith only [hlog24, hL2_le_E, hL2_ge]
    exact le_trans hcube (mul_le_mul_of_nonneg_right h24L3 (by positivity))
  -- Archimedean gap bounds for `a` and `b`!
  have hlogM_nn_g : 0 ≤ Real.log (max 2 H + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) H])
  have hLext_pow52 : L_ext ^ (2 : ℕ) * L_ext ^ ((1 : ℝ) / 2) = L_ext ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_natCast L_ext 2, ← Real.rpow_add (by linarith only [hLext_ge1])]; norm_num
  have hgap_ab : H - Real.log (a : ℝ) ≤ (R_rem : ℝ) ^ (ε / 16) * L_ext ^ ((5 : ℝ) / 2) ∧
      H - Real.log (b : ℝ) ≤ (R_rem : ℝ) ^ (ε / 16) * L_ext ^ ((5 : ℝ) / 2) := by
    have hR100_16 : (R_rem : ℝ) ^ (ε / 100) ≤ (R_rem : ℝ) ^ (ε / 16) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_pos])
    have hgap_of_le : ∀ {u v : ℕ}, 1 ≤ u → 1 ≤ v → u ≤ v → u.Coprime v → u + v = c_nat →
        highRadTE T e2 (v * c_nat) ≤ R_rem → rad (v * c_nat) ≤ R →
        H - Real.log (u : ℝ) ≤ (R_rem : ℝ) ^ (ε / 16) * L_ext ^ ((5 : ℝ) / 2) ∧
        H - Real.log (v : ℝ) ≤ (R_rem : ℝ) ^ (ε / 16) * L_ext ^ ((5 : ℝ) / 2) := by
      intro u v hu hv huv hcop_uv huvc hhi_vc hrad_vc
      have h1 := c_exp_arch_gap_TE_subpoly (T := T) (e2 := e2) hT hu hv huv hcop_uv huvc hL_ge3 hhi_vc hrad_vc
      have h2 : H - Real.log (u : ℝ) ≤ Real.exp (6132 * E_sub) * L_ext ^ ((5 : ℝ) / 2) := by
        calc H - Real.log (u : ℝ)
            ≤ Real.exp (6120 * E_sub) * Real.exp (4100 * uT) * L_R ^ (2 * T + 3) * (Real.log (max 2 H + 2)) ^ (3 : ℕ) := h1
          _ ≤ Real.exp (6120 * E_sub) * L_ext ^ (2 : ℕ) * (Real.exp (12 * E_sub) * L_ext ^ ((1 : ℝ) / 2)) := by
              rw [mul_assoc (Real.exp (6120 * E_sub))]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hM3_le_sq (Real.exp_pos _).le) hlogM_cube_le (by positivity) (by positivity)
          _ = (Real.exp (6120 * E_sub) * Real.exp (12 * E_sub)) * (L_ext ^ (2 : ℕ) * L_ext ^ ((1 : ℝ) / 2)) := by ring
          _ = Real.exp (6132 * E_sub) * L_ext ^ ((5 : ℝ) / 2) := by rw [← Real.exp_add, hLext_pow52]; congr 2; ring
      have h3 : Real.exp (6132 * E_sub) ≤ (R_rem : ℝ) ^ (ε / 16) :=
        le_trans (Real.exp_le_exp.mpr (by linarith only [hE_pos])) (le_trans hexp_le_R100 hR100_16)
      have h4 : H - Real.log (u : ℝ) ≤ (R_rem : ℝ) ^ (ε / 16) * L_ext ^ ((5 : ℝ) / 2) :=
        le_trans h2 (mul_le_mul_of_nonneg_right h3 (by positivity))
      have hu_le_v : Real.log (u : ℝ) ≤ Real.log (v : ℝ) := Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast huv)
      exact ⟨h4, by linarith only [h4, hu_le_v]⟩
    rcases le_total a b with hab | hba
    · have hhi_bc : highRadTE T e2 (b * c_nat) ≤ R_rem := by
        have h1 := highRadTE_le_mul_of_coprime (T := T) (e2 := e2) (Nat.mul_pos hb hc1) ha (Nat.Coprime.mul_left hcop.symm hcop_ac.symm)
        rwa [show b * c_nat * a = a * b * c_nat by ring] at h1
      exact hgap_of_le ha hb hab hcop habc hhi_bc
        (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
          (Nat.primeFactors_mono ⟨a, by ring⟩ (Nat.mul_pos (Nat.mul_pos ha hb) hc1).ne')))
    · have hhi_ac : highRadTE T e2 (a * c_nat) ≤ R_rem := by
        have h1 := highRadTE_le_mul_of_coprime (T := T) (e2 := e2) (Nat.mul_pos ha hc1) hb (Nat.Coprime.mul_left hcop hcop_bc.symm)
        rwa [show a * c_nat * b = a * b * c_nat by ring] at h1
      have h := hgap_of_le hb ha hba hcop.symm (by omega) hhi_ac
        (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
          (Nat.primeFactors_mono ⟨b, by ring⟩ (Nat.mul_pos (Nat.mul_pos ha hb) hc1).ne')))
      exact ⟨h.2, h.1⟩
  -- Excluded + smooth high part bound: `≤ R_rem^(ε/4) * L_ext^(5/2)`!
  have hεL_ge : 1000 * L ^ ((3 : ℝ) / 4) ≤ ε * L := by
    have hL2_le : L2 ≤ 4 * L ^ ((1 : ℝ) / 4) := by rw [hL2_eq]; exact log_le_four_rpow_quarter_m118 hL_pos
    have hpow_split : L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) = L := by rw [← Real.rpow_add hL_pos]; norm_num
    have h1 : 1000000 * L ^ ((3 : ℝ) / 4) ≤ (4000000 / L2) * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hL2_ge] : 0 < L2)]
      calc 1000000 * L ^ ((3 : ℝ) / 4) * L2
          ≤ 1000000 * L ^ ((3 : ℝ) / 4) * (4 * L ^ ((1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hL2_le (by positivity)
        _ = 4000000 * (L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4)) := by ring
        _ = 4000000 * L := by rw [hpow_split]
    have h2 : (4000000 / L2) * L ≤ ε * L := mul_le_mul_of_nonneg_right hε_ge_4M hL_pos.le
    have hnn : 0 ≤ L ^ ((3 : ℝ) / 4) := by positivity
    linarith only [h1, h2, hnn]
  have hsmooth : ∑ q ∈ (a * b * c_nat).primeFactors.filter (fun q : ℕ =>
        q ∉ highPrimesTE T e2 (a * b * c_nat) ∨ (q : ℝ) ≤ (R_rem : ℝ) ^ (ε / 8)),
      ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ) ≤ (R_rem : ℝ) ^ (ε / 4) * L_ext ^ ((5 : ℝ) / 2) := by
    set S_tot := (a * b * c_nat).primeFactors.filter (fun q : ℕ =>
      q ∉ highPrimesTE T e2 (a * b * c_nat) ∨ (q : ℝ) ≤ (R_rem : ℝ) ^ (ε / 8))
    set S_lo := (a * b * c_nat).primeFactors.filter (fun p => (a * b * c_nat).factorization p ≤ T)
    set S_ev' := (a * b * c_nat).primeFactors.filter (fun p => T < (a * b * c_nat).factorization p ∧ (a * b * c_nat).factorization p = e2)
    set S_ev := (a * b * c_nat).primeFactors.filter (fun p => (a * b * c_nat).factorization p = e2)
    set S_hi_sm := (highPrimesTE T e2 (a * b * c_nat)).filter (fun q : ℕ => (q : ℝ) ≤ (R_rem : ℝ) ^ (ε / 8))
    have hsub_u : S_tot ⊆ (S_lo ∪ S_ev') ∪ S_hi_sm := fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hqpf, hnot | hle⟩
      · by_cases h1 : (a * b * c_nat).factorization q ≤ T
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqpf, h1⟩))
        · by_cases h2 : (a * b * c_nat).factorization q = e2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqpf, by omega, h2⟩))
          · exfalso; exact hnot (Finset.mem_filter.mpr ⟨hqpf, by omega, h2⟩)
      · by_cases h1 : (a * b * c_nat).factorization q ≤ T
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqpf, h1⟩))
        · by_cases h2 : (a * b * c_nat).factorization q = e2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqpf, by omega, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqpf, by omega, h2⟩, hle⟩)
    have hdisj1 : Disjoint S_lo S_ev' := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
    have hdisj2 : Disjoint (S_lo ∪ S_ev') S_hi_sm := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have hhi := (Finset.mem_filter.mp h2).1
      rcases Finset.mem_union.mp h1 with h | h
      · have := (Finset.mem_filter.mp h).2; have := (Finset.mem_filter.mp hhi).2.1; omega
      · have := (Finset.mem_filter.mp h).2.2; have := (Finset.mem_filter.mp hhi).2.2; exact this ‹_›
    have hsum_u : ∑ q ∈ S_tot, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ) ≤
        (∑ q ∈ S_lo, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ S_ev', ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ S_hi_sm, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) := by
      rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2]
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun q hq _ => ?_
      have hqp : q.Prime := by
        rcases Finset.mem_union.mp hq with h | h
        · rcases Finset.mem_union.mp h with h1 | h1 <;> exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1
        · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hqp.one_lt.le))
    -- (1) `S_lo ≤ L_ext^2 ≤ L_ext^(5/2)`
    have hSlo_le : ∑ p ∈ S_lo, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤ L_ext ^ ((5 : ℝ) / 2) := by
      have ha1 : ∑ p ∈ S_lo, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤
          ∑ p ∈ S_lo, (T : ℝ) * Real.log (p : ℝ) :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.mp hp).2)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le))
      rw [← Finset.mul_sum] at ha1
      have hsum_log : ∑ p ∈ S_lo, Real.log (p : ℝ) ≤ L_R := by
        rw [← Real.log_prod (fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne')]
        have hprod_le : ∏ p ∈ S_lo, p ≤ R :=
          Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
        exact Real.log_le_log (Finset.prod_pos fun p hp =>
          Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
          (by rw [← Nat.cast_prod]; exact_mod_cast (by omega : ∏ p ∈ S_lo, p ≤ R + 2))
      have hT_exp : (T : ℝ) ≤ Real.exp (4100 * uT) := by linarith only [Real.add_one_le_exp (4100 * uT), hT_le_uT, huT_ge1]
      have hLR_p : L_R ≤ L_R ^ (2 * T + 4) := le_self_pow₀ hLR_ge1 (by omega)
      have h2_le_52 : L_ext ^ (2 : ℕ) ≤ L_ext ^ ((5 : ℝ) / 2) := by
        rw [← Real.rpow_natCast L_ext 2]; exact Real.rpow_le_rpow_of_exponent_le hLext_ge1 (by norm_num)
      exact le_trans ha1 (le_trans (mul_le_mul_of_nonneg_left hsum_log (Nat.cast_nonneg T))
        (le_trans (mul_le_mul hT_exp hLR_p (by linarith only [hLR_ge1]) (Real.exp_pos _).le) (le_trans hMev_le_sq h2_le_52)))
    -- (2) `S_ev' ≤ S_ev ≤ R_rem^(ε/100) * L_ext^(5/2)`
    have hSev_le : ∑ p ∈ S_ev', ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤
        (R_rem : ℝ) ^ (ε / 100) * L_ext ^ ((5 : ℝ) / 2) := by
      have hsub_ev : S_ev' ⊆ S_ev := fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.2⟩
      have h1 : ∑ p ∈ S_ev', ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤
          ∑ p ∈ S_ev, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_ev fun p hp _ =>
          mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le))
      have h2 := c_exp_even_level_sum_TE_subpoly hT ha hb hcop habc hL_ge3 le_rfl
      dsimp only at h2
      calc ∑ p ∈ S_ev', ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ)
          ≤ Real.exp (6120 * E_sub) * Real.exp (4100 * uT) * L_R ^ (2 * T + 4) * (Real.log (max 2 H + 2)) ^ (3 : ℕ) := le_trans h1 h2
        _ ≤ Real.exp (6120 * E_sub) * L_ext ^ (2 : ℕ) * (Real.exp (12 * E_sub) * L_ext ^ ((1 : ℝ) / 2)) := by
            rw [mul_assoc (Real.exp (6120 * E_sub))]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hMev_le_sq (Real.exp_pos _).le) hlogM_cube_le (by positivity) (by positivity)
        _ = (Real.exp (6120 * E_sub) * Real.exp (12 * E_sub)) * (L_ext ^ (2 : ℕ) * L_ext ^ ((1 : ℝ) / 2)) := by ring
        _ = Real.exp (6132 * E_sub) * L_ext ^ ((5 : ℝ) / 2) := by rw [← Real.exp_add, hLext_pow52]; congr 2; ring
        _ ≤ (R_rem : ℝ) ^ (ε / 100) * L_ext ^ ((5 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (le_trans (Real.exp_le_exp.mpr (by linarith only [hE_pos])) hexp_le_R100) (by positivity)
    -- (3) `S_hi_sm ≤ R_rem^(ε/100) * R_rem^(ε/8) * L_ext^(5/2)`
    have hShi_le : ∑ p ∈ S_hi_sm, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤
        (R_rem : ℝ) ^ (ε / 100) * (R_rem : ℝ) ^ (ε / 8) * L_ext ^ ((5 : ℝ) / 2) := by
      have h1 := c_exp_smooth_high_part_TE_subpoly (Q := (R_rem : ℝ) ^ (ε / 8)) hT ha hb hcop habc hL_ge3 le_rfl (by positivity)
      calc ∑ p ∈ S_hi_sm, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ)
          ≤ Real.exp (6120 * E_sub) * Real.exp (4100 * uT) * (R_rem : ℝ) ^ (ε / 8) * L_R ^ (2 * T + 3) * (Real.log (max 2 H + 2)) ^ (3 : ℕ) := h1
        _ = Real.exp (6120 * E_sub) * (R_rem : ℝ) ^ (ε / 8) * (Real.exp (4100 * uT) * L_R ^ (2 * T + 3)) * (Real.log (max 2 H + 2)) ^ (3 : ℕ) := by ring
        _ ≤ Real.exp (6120 * E_sub) * (R_rem : ℝ) ^ (ε / 8) * L_ext ^ (2 : ℕ) * (Real.exp (12 * E_sub) * L_ext ^ ((1 : ℝ) / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hM3_le_sq (by positivity)) hlogM_cube_le (by positivity) (by positivity)
        _ = (Real.exp (6120 * E_sub) * Real.exp (12 * E_sub)) * (R_rem : ℝ) ^ (ε / 8) * (L_ext ^ (2 : ℕ) * L_ext ^ ((1 : ℝ) / 2)) := by ring
        _ = Real.exp (6132 * E_sub) * (R_rem : ℝ) ^ (ε / 8) * L_ext ^ ((5 : ℝ) / 2) := by rw [← Real.exp_add, hLext_pow52]; congr 3; ring
        _ ≤ (R_rem : ℝ) ^ (ε / 100) * (R_rem : ℝ) ^ (ε / 8) * L_ext ^ ((5 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (le_trans (Real.exp_le_exp.mpr (by linarith only [hE_pos])) hexp_le_R100) (by positivity)) (by positivity)
    have h3_le_R : (3 : ℝ) ≤ (R_rem : ℝ) ^ (ε / 16) := by
      rw [Real.rpow_def_of_pos hRrem_pos]
      have h1 : (3 : ℝ) ≤ (1 / 16) * (ε * L) := by
        have hL34 : (1 : ℝ) ≤ L ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith only [hL_ge3]) (by norm_num)
        linarith only [hεL_ge, hL34]
      exact le_trans (by linarith only [h1, show L * (ε / 16) = (1 / 16) * (ε * L) by ring]) (Real.add_one_le_exp _)
    have hcomb : 1 + (R_rem : ℝ) ^ (ε / 100) + (R_rem : ℝ) ^ (ε / 100) * (R_rem : ℝ) ^ (ε / 8) ≤ (R_rem : ℝ) ^ (ε / 4) := by
      have h1 : (R_rem : ℝ) ^ (ε / 100) * (R_rem : ℝ) ^ (ε / 8) = (R_rem : ℝ) ^ (27 * ε / 200) := by
        rw [← Real.rpow_add hRrem_pos]; congr 1; ring
      have hge1 : (1 : ℝ) ≤ (R_rem : ℝ) ^ (27 * ε / 200) := Real.one_le_rpow (by linarith only [hRrem_ge2]) (by positivity)
      have h100_le : (R_rem : ℝ) ^ (ε / 100) ≤ (R_rem : ℝ) ^ (27 * ε / 200) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_pos])
      have h2 : (R_rem : ℝ) ^ (ε / 16) * (R_rem : ℝ) ^ (27 * ε / 200) ≤ (R_rem : ℝ) ^ (ε / 4) := by
        rw [← Real.rpow_add hRrem_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_pos])
      calc 1 + (R_rem : ℝ) ^ (ε / 100) + (R_rem : ℝ) ^ (ε / 100) * (R_rem : ℝ) ^ (ε / 8)
          = 1 + (R_rem : ℝ) ^ (ε / 100) + (R_rem : ℝ) ^ (27 * ε / 200) := by rw [h1]
        _ ≤ 3 * (R_rem : ℝ) ^ (27 * ε / 200) := by linarith only [hge1, h100_le]
        _ ≤ (R_rem : ℝ) ^ (ε / 16) * (R_rem : ℝ) ^ (27 * ε / 200) := mul_le_mul_of_nonneg_right h3_le_R (by positivity)
        _ ≤ (R_rem : ℝ) ^ (ε / 4) := h2
    calc ∑ q ∈ S_tot, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)
        ≤ (1 + (R_rem : ℝ) ^ (ε / 100) + (R_rem : ℝ) ^ (ε / 100) * (R_rem : ℝ) ^ (ε / 8)) * L_ext ^ ((5 : ℝ) / 2) := by
            linarith only [hsum_u, hSlo_le, hSev_le, hShi_le]
      _ ≤ (R_rem : ℝ) ^ (ε / 4) * L_ext ^ ((5 : ℝ) / 2) := mul_le_mul_of_nonneg_right hcomb (by positivity)
  exact subset_sheared_abc_contradiction ha hb hcop habc
    (Finset.filter_subset _ _) rfl hRrem_gt_real rfl hLext_ge1 hLext_ge_L hBR_sq_le
    hH_big_full hH_upper hgap_ab.1 hgap_ab.2 hsmooth

/-- **따름정리 118.4 (`unconditional_global_arbitrary_threshold_sharp_subpoly_abc`)**:
절대 상수 $C > 0$가 존재하여, **모든** 임계치 $T \ge 1$과 **모든** 서로소 $a + b = c$에서
순수 임계 근기 $R_{>T} = \prod_{p \mid abc,\, v_p(abc) > T} p$에 대해:
$$\log c \le \exp\!\left(C \cdot \log(R_{>T} + 2) \cdot
  \frac{(\log_3(R_{>T} + 2))^3}{\log_2(R_{>T} + 2)}\right) \cdot
  \exp\!\left(C \cdot T \log(T + 2)\right) \cdot (\log(R + 2))^{3 T + 6}$$
가 성립한다! -/
theorem unconditional_global_arbitrary_threshold_sharp_subpoly_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T a b c : ℕ), 1 ≤ T → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let R : ℕ := rad (a * b * c)
        let R_T : ℕ := highRadT T (a * b * c)
        Real.log (c : ℝ) ≤
          Real.exp (C * Real.log ((R_T : ℝ) + 2) *
            ((log3R ((R_T : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_T : ℝ) + 2))) *
            Real.exp (C * ((T : ℝ) * Real.log ((T : ℝ) + 2))) *
            (Real.log ((R : ℝ) + 2)) ^ (3 * T + 6) := by
  obtain ⟨C, hC_pos, hC⟩ := unconditional_global_threshold_evenExcluded_sharp_subpoly_abc
  refine ⟨C, hC_pos, ?_⟩
  intro T a b c hT ha hb hcop habc
  dsimp only
  have h1 := hC T a b c hT ha hb hcop habc
  dsimp only at h1
  have hmono := sharp_subpoly_exp_mono_m118
    (x := (highRadTE T ((a * b * c).factorization 2) (a * b * c) : ℝ))
    (y := (highRadT T (a * b * c) : ℝ))
    (by exact_mod_cast highRadTE_pos T _ _)
    (by exact_mod_cast highRadTE_le_highRadT T _ _)
  have hexp_le : Real.exp (C * Real.log ((highRadTE T ((a * b * c).factorization 2) (a * b * c) : ℝ) + 2) *
      ((log3R ((highRadTE T ((a * b * c).factorization 2) (a * b * c) : ℝ) + 2)) ^ (3 : ℕ) /
        log2R ((highRadTE T ((a * b * c).factorization 2) (a * b * c) : ℝ) + 2))) ≤
      Real.exp (C * Real.log ((highRadT T (a * b * c) : ℝ) + 2) *
      ((log3R ((highRadT T (a * b * c) : ℝ) + 2)) ^ (3 : ℕ) / log2R ((highRadT T (a * b * c) : ℝ) + 2))) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hmono hC_pos.le
    linarith only [hmul, show C * Real.log ((highRadTE T ((a * b * c).factorization 2) (a * b * c) : ℝ) + 2) *
        ((log3R ((highRadTE T ((a * b * c).factorization 2) (a * b * c) : ℝ) + 2)) ^ (3 : ℕ) /
          log2R ((highRadTE T ((a * b * c).factorization 2) (a * b * c) : ℝ) + 2)) =
      C * (Real.log ((highRadTE T ((a * b * c).factorization 2) (a * b * c) : ℝ) + 2) *
        ((log3R ((highRadTE T ((a * b * c).factorization 2) (a * b * c) : ℝ) + 2)) ^ (3 : ℕ) /
          log2R ((highRadTE T ((a * b * c).factorization 2) (a * b * c) : ℝ) + 2))) by ring,
      show C * Real.log ((highRadT T (a * b * c) : ℝ) + 2) *
        ((log3R ((highRadT T (a * b * c) : ℝ) + 2)) ^ (3 : ℕ) / log2R ((highRadT T (a * b * c) : ℝ) + 2)) =
      C * (Real.log ((highRadT T (a * b * c) : ℝ) + 2) *
        ((log3R ((highRadT T (a * b * c) : ℝ) + 2)) ^ (3 : ℕ) / log2R ((highRadT T (a * b * c) : ℝ) + 2))) by ring]
  have hLR_nn : 0 ≤ Real.log ((rad (a * b * c) : ℝ) + 2) :=
    Real.log_nonneg (by exact_mod_cast (by have := rad_pos (a * b * c); omega : 1 ≤ rad (a * b * c) + 2))
  exact le_trans h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le) (by positivity))

/-- **따름정리 118.5 (`unconditional_global_polylog_abc_of_almost_bounded_valuation_and_even_level`)**:
임의의 $T \ge 1$과 $A > 0$에 대해 상수 $C_{T, A} > 0$가 존재하여,
$$R_{>T, \ne e_2}(a b c) \le \exp\!\left(A \cdot \frac{\log_2(R + 2) \cdot \log_3(R + 2)}{(\log_4(R + 2))^3}\right)$$
을 만족하는 **모든** 서로소 $a + b = c$에서 순수 다항로그 상계
$$\log c \le (\log(\operatorname{rad}(a b c) + 2))^{C_{T, A}}$$
가 성립한다! -/
theorem unconditional_global_polylog_abc_of_almost_bounded_valuation_and_even_level
    (T : ℕ) (hT : 1 ≤ T) (A : ℝ) (hA : 0 < A) :
    ∃ C_TA : ℝ, 0 < C_TA ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let R : ℕ := rad (a * b * c)
        let R_rem : ℕ := highRadTE T ((a * b * c).factorization 2) (a * b * c)
        (R_rem : ℝ) ≤ Real.exp (A * (log2R ((R : ℝ) + 2) * log3R ((R : ℝ) + 2) / (log4R ((R : ℝ) + 2)) ^ (3 : ℕ))) →
        Real.log (c : ℝ) ≤ (Real.log ((R : ℝ) + 2)) ^ C_TA := by
  obtain ⟨C0, hC0_pos, hC0⟩ := unconditional_global_threshold_evenExcluded_sharp_subpoly_abc
  have hrat_ub : ∀ x : ℝ, (log3R x) ^ (3 : ℕ) / log2R x ≤ 64 := fun x => by
    have hL2_gt1 : 1 < log2R x := log2R_gt_one_m118 x
    have hL2_pos : 0 < log2R x := by linarith only [hL2_gt1]
    have hL3_le : log3R x ≤ 4 * (max 3 (log2R x)) ^ ((1 : ℝ) / 4) :=
      log_le_four_rpow_quarter_m118 (by linarith [le_max_left (3 : ℝ) (log2R x)])
    have hL3_pos : 0 < log3R x := by linarith only [log3R_gt_one_m118 x]
    by_cases h3 : log2R x ≤ 3
    · have heq : log3R x = Real.log 3 := by dsimp only [log3R]; rw [max_eq_left h3]
      have hlog3 : Real.log 3 ≤ 2 := by
        have h3e : (3 : ℝ) ≤ Real.exp 2 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        have := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at this
      have hcube : (log3R x) ^ (3 : ℕ) ≤ 8 := by
        rw [heq]; calc (Real.log 3) ^ (3 : ℕ) ≤ 2 ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith only [one_lt_log_three_m118]) hlog3 3
          _ = 8 := by norm_num
      rw [div_le_iff₀ hL2_pos]; linarith only [hcube, hL2_gt1]
    · push Not at h3
      rw [max_eq_right h3.le] at hL3_le
      have hcube : (log3R x) ^ (3 : ℕ) ≤ 64 * (log2R x) ^ ((3 : ℝ) / 4) := by
        have h := pow_le_pow_left₀ hL3_pos.le hL3_le 3
        rw [mul_pow, ← Real.rpow_natCast ((log2R x) ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul hL2_pos.le] at h
        norm_num at h; exact h
      have h34_le : (log2R x) ^ ((3 : ℝ) / 4) ≤ log2R x := by
        conv_rhs => rw [← Real.rpow_one (log2R x)]
        exact Real.rpow_le_rpow_of_exponent_le hL2_gt1.le (by norm_num)
      rw [div_le_iff₀ hL2_pos]; linarith only [hcube, h34_le]
  set uT : ℝ := (T : ℝ) * Real.log ((T : ℝ) + 2)
  have hT_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have huT_ge1 : 1 ≤ uT := by
    dsimp only [uT]
    have hlogT : 1 ≤ Real.log ((T : ℝ) + 2) :=
      le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by linarith only [hT_r]))
    nlinarith only [hT_r, hlogT]
  set K_big : ℝ := max 3 (A + 150)
  set C_A : ℝ := 1000 * C0 * (A + 200) ^ (4 : ℕ)
  set C_TA : ℝ := C_A + 4 * C0 * uT + ((3 * T + 6 : ℕ) : ℝ) + 10
  have hCTA_pos : 0 < C_TA := by dsimp only [C_TA, C_A]; positivity
  refine ⟨C_TA, hCTA_pos, ?_⟩
  intro a b c ha hb hcop habc
  dsimp only
  set R : ℕ := rad (a * b * c)
  set R_rem : ℕ := highRadTE T ((a * b * c).factorization 2) (a * b * c)
  intro hRrem_le
  have hmain := hC0 T a b c hT ha hb hcop habc
  dsimp only at hmain
  set L_R : ℝ := Real.log ((R : ℝ) + 2)
  set L2R : ℝ := log2R ((R : ℝ) + 2)
  set L3R : ℝ := log3R ((R : ℝ) + 2)
  set L4R : ℝ := log4R ((R : ℝ) + 2)
  have hR_ge1 : 1 ≤ R := rad_pos _
  have hLR_ge1 : 1 ≤ L_R :=
    le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R + 2)))
  have hL2R_gt1 : 1 < L2R := log2R_gt_one_m118 _
  have hL3R_gt1 : 1 < L3R := log3R_gt_one_m118 _
  have hL4R_gt1 : 1 < L4R := by
    dsimp only [L4R, log4R]
    exact lt_of_lt_of_le one_lt_log_three_m118 (Real.log_le_log (by norm_num) (le_max_left 3 _))
  have hc2 : 2 ≤ c := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    exact le_trans hq0.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq0, dvd_mul_of_dvd_right hq0dvd (a * b), (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)).ne'⟩)))
  have hlogLR_ge_quarter : (1 : ℝ) / 4 ≤ Real.log L_R := by
    have h4 : (4 : ℝ) ≤ (R : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ R + 2)
    have hLR_ge : (13 : ℝ) / 10 ≤ L_R := by
      have he13 : Real.exp (13 / 10 : ℝ) ≤ 4 := by
        have h2 := Real.log_two_gt_d9
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        have h13 : (13 : ℝ) / 10 ≤ Real.log 4 := by linarith only [h2, hlog4]
        have := Real.exp_le_exp.mpr h13; rwa [Real.exp_log (by norm_num)] at this
      have := Real.log_le_log (Real.exp_pos _) (le_trans he13 h4); rwa [Real.log_exp] at this
    have he025 : Real.exp (1 / 4 : ℝ) ≤ 13 / 10 := by
      have hsq : Real.exp (1 / 4 : ℝ) ^ (4 : ℕ) = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
      have he3 : Real.exp 1 < 2.8 := by linarith only [Real.exp_one_lt_d9]
      have h134 : (2.8 : ℝ) ≤ (13 / 10 : ℝ) ^ (4 : ℕ) := by norm_num
      by_contra hlt; push Not at hlt
      have hp := pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 13 / 10) (by norm_num : 4 ≠ 0)
      linarith only [hsq, he3, h134, hp]
    have := Real.log_le_log (Real.exp_pos _) (le_trans he025 hLR_ge); rwa [Real.log_exp] at this
  have hL2R_le_8 : L2R ≤ 8 * Real.log L_R := by
    dsimp only [L2R, log2R]
    by_cases h3 : L_R ≤ 3
    · rw [max_eq_left h3]
      have hlog3 : Real.log 3 ≤ 2 := by
        have h3e : (3 : ℝ) ≤ Real.exp 2 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        have := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at this
      linarith only [hlog3, hlogLR_ge_quarter]
    · push Not at h3; rw [max_eq_right h3.le]; linarith only [hlogLR_ge_quarter]
  have hexp_le : C0 * Real.log ((R_rem : ℝ) + 2) *
      ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) ≤ C_A * Real.log L_R := by
    by_cases hsmall : Real.log ((R_rem : ℝ) + 2) ≤ L2R
    · have h1 : Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) ≤ 64 * L2R := by
        have hrat := hrat_ub ((R_rem : ℝ) + 2)
        have hrat_nn : 0 ≤ (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2) :=
          div_nonneg (pow_nonneg (by linarith only [log3R_gt_one_m118 ((R_rem : ℝ) + 2)]) _) (by linarith only [log2R_gt_one_m118 ((R_rem : ℝ) + 2)])
        calc _ ≤ L2R * 64 := mul_le_mul hsmall hrat hrat_nn (by linarith only [hL2R_gt1])
          _ = 64 * L2R := by ring
      have h2 : C0 * (64 * L2R) ≤ C_A * Real.log L_R := by
        have h3 : C0 * (64 * L2R) ≤ (512 * C0) * Real.log L_R := by
          have := mul_le_mul_of_nonneg_left hL2R_le_8 (show (0 : ℝ) ≤ 64 * C0 by positivity)
          linarith only [this, show 64 * C0 * (8 * Real.log L_R) = 512 * C0 * Real.log L_R by ring,
            show 64 * C0 * L2R = C0 * (64 * L2R) by ring]
        have h4 : 512 * C0 ≤ C_A := by
          have h200 : (1 : ℝ) ≤ (A + 200) ^ (4 : ℕ) := one_le_pow₀ (by linarith only [hA])
          dsimp only [C_A]; nlinarith only [hC0_pos, h200]
        have h5 := mul_le_mul_of_nonneg_right h4 (by linarith only [hlogLR_ge_quarter] : 0 ≤ Real.log L_R)
        linarith only [h3, h5]
      calc C0 * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))
          = C0 * (Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) := by ring
        _ ≤ C0 * (64 * L2R) := mul_le_mul_of_nonneg_left h1 hC0_pos.le
        _ ≤ C_A * Real.log L_R := h2
    · push Not at hsmall
      have hLrem_ub : Real.log ((R_rem : ℝ) + 2) ≤ (A + 128) * (L2R * L3R / L4R ^ (3 : ℕ)) := by
        have hRrem2 : (R_rem : ℝ) + 2 ≤ 3 * (R_rem : ℝ) := by
          have h1 : (1 : ℝ) ≤ (R_rem : ℝ) := by exact_mod_cast highRadTE_pos T _ (a * b * c)
          linarith only [h1]
        have h1 : Real.log ((R_rem : ℝ) + 2) ≤ Real.log 3 + A * (L2R * L3R / L4R ^ (3 : ℕ)) := by
          have ha1 := Real.log_le_log (by positivity) hRrem2
          have hRrem_rpos : (0 : ℝ) < (R_rem : ℝ) := by
            have h1 : 1 ≤ R_rem := highRadTE_pos T ((a * b * c).factorization 2) (a * b * c)
            exact_mod_cast (by omega : 0 < R_rem)
          rw [Real.log_mul (by norm_num) hRrem_rpos.ne'] at ha1
          have ha2 := Real.log_le_log hRrem_rpos hRrem_le
          rw [Real.log_exp] at ha2
          linarith only [ha1, ha2]
        have hlog3_le : Real.log 3 ≤ 2 := by
          have h3e : (3 : ℝ) ≤ Real.exp 2 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
          have := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at this
        have hrat34 : L4R ^ (3 : ℕ) / L3R ≤ 64 := by
          have hL4_le : L4R ≤ 4 * (max 3 L3R) ^ ((1 : ℝ) / 4) :=
            log_le_four_rpow_quarter_m118 (by linarith [le_max_left (3 : ℝ) L3R])
          by_cases h3 : L3R ≤ 3
          · have heq : L4R = Real.log 3 := by dsimp only [L4R, log4R]; rw [max_eq_left h3]
            have hcube : L4R ^ (3 : ℕ) ≤ 8 := by
              rw [heq]; calc (Real.log 3) ^ (3 : ℕ) ≤ 2 ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith only [one_lt_log_three_m118]) hlog3_le 3
                _ = 8 := by norm_num
            rw [div_le_iff₀ (by linarith only [hL3R_gt1])]; linarith only [hcube, hL3R_gt1]
          · push Not at h3
            rw [max_eq_right h3.le] at hL4_le
            have hcube : L4R ^ (3 : ℕ) ≤ 64 * L3R ^ ((3 : ℝ) / 4) := by
              have h' := pow_le_pow_left₀ (by linarith only [hL4R_gt1]) hL4_le 3
              rw [mul_pow, ← Real.rpow_natCast (L3R ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul (by linarith only [hL3R_gt1])] at h'
              norm_num at h'; exact h'
            have h34_le : L3R ^ ((3 : ℝ) / 4) ≤ L3R := by
              conv_rhs => rw [← Real.rpow_one L3R]
              exact Real.rpow_le_rpow_of_exponent_le hL3R_gt1.le (by norm_num)
            rw [div_le_iff₀ (by linarith only [hL3R_gt1])]; linarith only [hcube, h34_le]
        have hfrac_ge : (1 : ℝ) / 64 ≤ L2R * L3R / L4R ^ (3 : ℕ) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have h1' := (div_le_iff₀ (by linarith only [hL3R_gt1])).mp hrat34
          nlinarith only [h1', hL2R_gt1, hL3R_gt1]
        linarith only [h1, hlog3_le, hfrac_ge]
      have hL2rem_ge : L3R ≤ log2R ((R_rem : ℝ) + 2) := by
        dsimp only [L3R, log3R, log2R]
        exact Real.log_le_log (by norm_num) (max_le (le_max_left 3 _) (le_trans hsmall.le (le_max_right 3 _)))
      have hL3rem_le : log3R ((R_rem : ℝ) + 2) ≤ (K_big + 10) * L4R := by
        have hL4_ge1 : 1 ≤ L4R ^ (3 : ℕ) := one_le_pow₀ hL4R_gt1.le
        have h1 : Real.log ((R_rem : ℝ) + 2) ≤ (A + 128) * (L2R * L3R) :=
          le_trans hLrem_ub (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hL4_ge1) (by positivity))
        have h2 : log2R ((R_rem : ℝ) + 2) ≤ Real.log (max 3 ((A + 128) * (L2R * L3R))) := by
          dsimp only [log2R]
          exact Real.log_le_log (by norm_num) (max_le (le_max_left 3 _) (le_trans h1 (le_max_right 3 _)))
        have hmax_le : max 3 ((A + 128) * (L2R * L3R)) ≤ (A + 132) * (max 3 L2R) ^ (2 : ℕ) := by
          have hL3_le : L3R ≤ max 3 L2R := by
            dsimp only [L3R, log3R]
            exact le_trans (log_le_half_self_m118 (by linarith [le_max_left (3 : ℝ) L2R])) (by linarith [le_max_left (3 : ℝ) L2R])
          have hm3 : (3 : ℝ) ≤ max 3 L2R := le_max_left 3 L2R
          have hm2 : (9 : ℝ) ≤ (max 3 L2R) ^ (2 : ℕ) := by nlinarith only [hm3]
          refine max_le (by nlinarith only [hA, hm2]) ?_
          have hprod : L2R * L3R ≤ (max 3 L2R) ^ (2 : ℕ) := by
            rw [sq]; exact mul_le_mul (le_max_right 3 L2R) hL3_le (by positivity) (by linarith only [hm3])
          exact mul_le_mul (by linarith) hprod (by positivity) (by positivity)
        have hlog_bd : log2R ((R_rem : ℝ) + 2) ≤ Real.log (A + 132) + 2 * L3R := by
          have h3 := Real.log_le_log (by positivity) hmax_le
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at h3
          exact le_trans h2 h3
        have hmax2 : max 3 (log2R ((R_rem : ℝ) + 2)) ≤ (A + 135) * max 3 L3R := by
          have hlogA4 : Real.log (A + 132) ≤ A + 132 := le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
          have hm3 : (3 : ℝ) ≤ max 3 L3R := le_max_left 3 L3R
          refine max_le (by nlinarith only [hA, hm3]) ?_
          have hL3m : L3R ≤ max 3 L3R := le_max_right 3 L3R
          nlinarith only [hlog_bd, hlogA4, hL3m, hm3, hA]
        dsimp only [log3R]
        have h4 := Real.log_le_log (by norm_num) hmax2
        rw [Real.log_mul (by positivity) (by linarith [le_max_left (3 : ℝ) L3R])] at h4
        have hlogA7 : Real.log (A + 135) ≤ A + 135 := le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
        have hKb : A + 150 ≤ K_big := le_max_right 3 (A + 150)
        change Real.log (max 3 (log2R ((R_rem : ℝ) + 2))) ≤ Real.log (A + 135) + L4R at h4
        nlinarith only [h4, hlogA7, hL4R_gt1, hKb, hA]
      have hcomb : Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) ≤
          (A + 128) * (K_big + 10) ^ (3 : ℕ) * L2R := by
        have hcube : (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) ≤ (K_big + 10) ^ (3 : ℕ) * L4R ^ (3 : ℕ) := by
          have h := pow_le_pow_left₀ (by linarith only [log3R_gt_one_m118 ((R_rem : ℝ) + 2)]) hL3rem_le 3
          rwa [mul_pow] at h
        have hfrac : (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2) ≤
            (K_big + 10) ^ (3 : ℕ) * L4R ^ (3 : ℕ) / L3R :=
          div_le_div₀ (by positivity) hcube (by linarith only [hL3R_gt1]) hL2rem_ge
        calc Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))
            ≤ ((A + 128) * (L2R * L3R / L4R ^ (3 : ℕ))) * ((K_big + 10) ^ (3 : ℕ) * L4R ^ (3 : ℕ) / L3R) :=
              mul_le_mul hLrem_ub hfrac (div_nonneg (pow_nonneg (by linarith only [log3R_gt_one_m118 ((R_rem : ℝ) + 2)]) _) (by linarith only [log2R_gt_one_m118 ((R_rem : ℝ) + 2)])) (by positivity)
          _ = (A + 128) * (K_big + 10) ^ (3 : ℕ) * L2R := by
              field_simp [(by linarith only [hL3R_gt1] : L3R ≠ 0), (by positivity : L4R ^ (3 : ℕ) ≠ 0)]
      have hK_le_200 : K_big + 10 ≤ A + 200 := by
        dsimp only [K_big]; rcases max_choice (3 : ℝ) (A + 150) with h | h <;> linarith only [h, hA]
      have hprod4 : (A + 128) * (K_big + 10) ^ (3 : ℕ) ≤ (A + 200) ^ (4 : ℕ) := by
        have h3 := pow_le_pow_left₀ (by dsimp only [K_big]; positivity) hK_le_200 3
        calc (A + 128) * (K_big + 10) ^ (3 : ℕ) ≤ (A + 200) * (A + 200) ^ (3 : ℕ) :=
              mul_le_mul (by linarith) h3 (by dsimp only [K_big]; positivity) (by linarith only [hA])
          _ = (A + 200) ^ (4 : ℕ) := by ring
      have hcoeff : 8 * C0 * ((A + 128) * (K_big + 10) ^ (3 : ℕ)) ≤ C_A := by
        have h1 := mul_le_mul_of_nonneg_left hprod4 (show (0 : ℝ) ≤ 8 * C0 by positivity)
        have h2 : (0 : ℝ) ≤ C0 * (A + 200) ^ (4 : ℕ) := by positivity
        dsimp only [C_A]; linarith only [h1, h2]
      calc C0 * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))
          = C0 * (Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) := by ring
        _ ≤ C0 * ((A + 128) * (K_big + 10) ^ (3 : ℕ) * L2R) := mul_le_mul_of_nonneg_left hcomb hC0_pos.le
        _ ≤ C0 * ((A + 128) * (K_big + 10) ^ (3 : ℕ) * (8 * Real.log L_R)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2R_le_8 (by dsimp only [K_big]; positivity)) hC0_pos.le
        _ = (8 * C0 * ((A + 128) * (K_big + 10) ^ (3 : ℕ))) * Real.log L_R := by ring
        _ ≤ C_A * Real.log L_R := mul_le_mul_of_nonneg_right hcoeff (by linarith only [hlogLR_ge_quarter])
  have hexpT_le : C0 * uT ≤ (4 * C0 * uT) * Real.log L_R := by
    have h1 := mul_le_mul_of_nonneg_left hlogLR_ge_quarter (show (0 : ℝ) ≤ 4 * C0 * uT by positivity)
    linarith only [h1, show 4 * C0 * uT * (1 / 4) = C0 * uT by ring]
  have hsum_exp : C0 * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) + C0 * uT ≤
      (C_TA - ((3 * T + 6 : ℕ) : ℝ)) * Real.log L_R := by
    have h1 : (C_A + 4 * C0 * uT) * Real.log L_R ≤ (C_TA - ((3 * T + 6 : ℕ) : ℝ)) * Real.log L_R :=
      mul_le_mul_of_nonneg_right (by dsimp only [C_TA]; linarith) (by linarith only [hlogLR_ge_quarter])
    linarith only [hexp_le, hexpT_le, h1]
  calc Real.log (c : ℝ)
      ≤ Real.exp (C0 * Real.log ((R_rem : ℝ) + 2) *
          ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
          Real.exp (C0 * uT) * L_R ^ (3 * T + 6) := hmain
    _ = Real.exp (C0 * Real.log ((R_rem : ℝ) + 2) *
          ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) + C0 * uT) * L_R ^ (3 * T + 6) := by
          rw [Real.exp_add]
    _ ≤ Real.exp ((C_TA - ((3 * T + 6 : ℕ) : ℝ)) * Real.log L_R) * L_R ^ (3 * T + 6) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum_exp) (by positivity)
    _ = L_R ^ (C_TA - ((3 * T + 6 : ℕ) : ℝ)) * L_R ^ (((3 * T + 6 : ℕ) : ℝ)) := by
        have h1 : Real.exp ((C_TA - ((3 * T + 6 : ℕ) : ℝ)) * Real.log L_R) = L_R ^ (C_TA - ((3 * T + 6 : ℕ) : ℝ)) := by
          rw [Real.rpow_def_of_pos (by linarith only [hLR_ge1] : 0 < L_R), mul_comm]
        rw [h1, Real.rpow_natCast]
    _ = L_R ^ C_TA := by rw [← Real.rpow_add (by linarith only [hLR_ge1])]; congr 1; ring

/-- **따름정리 118.6 (`unconditional_global_threshold_evenExcluded_sharp_subpoly_frey_szpiro`)**:
절대 상수 $C > 0$가 존재하여, **모든** $T \ge 1$과 모든 서로소 $a + b = c$의 Frey 타원곡선 $E_{a, b}$에서
$N = \operatorname{rad}(\Delta(E_{a,b}))$, $R_{>T, \ne e_2} = R_{>T, \ne e_2}(a b c)$라 할 때:
$$\log \max(|\Delta(E_{a,b})|, |c_4(E_{a,b})|^3) \le
  \exp\!\left(C \cdot \log(R_{>T, \ne e_2} + 2) \cdot \frac{(\log_3(R_{>T, \ne e_2} + 2))^3}{\log_2(R_{>T, \ne e_2} + 2)}\right) \cdot
  \exp\!\left(C \cdot T \log(T + 2)\right) \cdot (\log(N + 2))^{3 T + 6}.$$ -/
theorem unconditional_global_threshold_evenExcluded_sharp_subpoly_frey_szpiro :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T a b c : ℕ), 1 ≤ T → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let N : ℕ := rad (freyCurve a b).Δ.natAbs
        let R_rem : ℕ := highRadTE T ((a * b * c).factorization 2) (a * b * c)
        Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) ≤
          Real.exp (C * Real.log ((R_rem : ℝ) + 2) *
            ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
            Real.exp (C * ((T : ℝ) * Real.log ((T : ℝ) + 2))) *
            (Real.log ((N : ℝ) + 2)) ^ (3 * T + 6) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := unconditional_global_threshold_evenExcluded_sharp_subpoly_abc
  refine ⟨C0 + 20, by linarith only [hC0_pos], ?_⟩
  intro T a b c hT ha hb hcop habc
  dsimp only
  have hmain := hC0 T a b c hT ha hb hcop habc
  dsimp only at hmain
  have hN_eq : rad (freyCurve a b).Δ.natAbs = rad (a * b * c) := freyCurve_rad_Δ_eq ha hb hcop habc
  rw [hN_eq]
  set R : ℕ := rad (a * b * c)
  set R_rem : ℕ := highRadTE T ((a * b * c).factorization 2) (a * b * c)
  set uT : ℝ := (T : ℝ) * Real.log ((T : ℝ) + 2)
  have hc1 : 1 ≤ c := by omega
  have hT_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have huT_ge1 : 1 ≤ uT := by
    dsimp only [uT]
    have hlogT : 1 ≤ Real.log ((T : ℝ) + 2) :=
      le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by linarith only [hT_r]))
    nlinarith only [hT_r, hlogT]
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
  set X_R : ℝ := Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))
  have hXR_ge : (1 : ℝ) / 2 ≤ X_R := by
    set L := Real.log ((R_rem : ℝ) + 2)
    set L2 := log2R ((R_rem : ℝ) + 2)
    set L3 := log3R ((R_rem : ℝ) + 2)
    have hL_ge1 : (1 : ℝ) ≤ L := by
      have h1 : 1 ≤ R_rem := highRadTE_pos T ((a * b * c).factorization 2) (a * b * c)
      exact le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R_rem + 2)))
    have hL2_gt1 : 1 < L2 := log2R_gt_one_m118 _
    have hL3_gt1 : 1 < L3 := log3R_gt_one_m118 _
    have hL2_le_2L : L2 ≤ 2 * L := by
      dsimp only [L2, log2R]
      by_cases h : L ≤ 3
      · rw [max_eq_left h]
        have hlog3_le : Real.log 3 ≤ 2 := by
          have he : (3 : ℝ) ≤ Real.exp 2 := by
            have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h1; norm_num at h1; linarith only [h1]
          have := Real.log_le_log (by norm_num) he; rwa [Real.log_exp] at this
        linarith only [hlog3_le, hL_ge1]
      · push Not at h; rw [max_eq_right h.le]; exact le_trans (log_le_half_self_m118 (by linarith only [h])) (by linarith only [h])
    dsimp only [X_R]
    rw [← mul_div_assoc, le_div_iff₀ (by linarith only [hL2_gt1])]
    have h1 : (1 : ℝ) ≤ L3 ^ (3 : ℕ) := one_le_pow₀ hL3_gt1.le
    nlinarith only [hL2_le_2L, h1, hL_ge1]
  have h20_le : 20 ≤ Real.exp (20 * X_R) := by
    have h1 : (10 : ℝ) ≤ 20 * X_R := by linarith only [hXR_ge]
    have h2 : (20 : ℝ) ≤ Real.exp (10 : ℝ) := by
      have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h3; norm_num at h3; linarith only [h3]
    exact le_trans h2 (Real.exp_le_exp.mpr h1)
  have hLR_ge1 : (1 : ℝ) ≤ Real.log ((R : ℝ) + 2) :=
    le_trans log_three_ge_one_m118 (Real.log_le_log (by norm_num) (by exact_mod_cast (by have := rad_pos (a * b * c); omega : 3 ≤ R + 2)))
  have h1_le_exp : (1 : ℝ) ≤ Real.exp (C0 * X_R) * Real.exp (C0 * uT) * (Real.log ((R : ℝ) + 2)) ^ (3 * T + 6) := by
    have ha1 : (1 : ℝ) ≤ Real.exp (C0 * X_R) := Real.one_le_exp (by nlinarith only [hC0_pos, hXR_ge])
    have ha2 : (1 : ℝ) ≤ Real.exp (C0 * uT) := Real.one_le_exp (by nlinarith only [hC0_pos, huT_ge1])
    have hb1 : (1 : ℝ) ≤ (Real.log ((R : ℝ) + 2)) ^ (3 * T + 6) := one_le_pow₀ hLR_ge1
    have h12 : (1 : ℝ) ≤ Real.exp (C0 * X_R) * Real.exp (C0 * uT) := by nlinarith only [ha1, ha2]
    nlinarith only [h12, hb1]
  have hmain' : Real.log (c : ℝ) ≤ Real.exp (C0 * X_R) * Real.exp (C0 * uT) * (Real.log ((R : ℝ) + 2)) ^ (3 * T + 6) := by
    simpa only [X_R, uT, mul_assoc] using hmain
  have hexpT_le : Real.exp (C0 * uT) ≤ Real.exp ((C0 + 20) * uT) :=
    Real.exp_le_exp.mpr (by nlinarith only [huT_ge1])
  calc Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)))
      ≤ 14 + 6 * Real.log (c : ℝ) := by linarith only [hlog_max, hlog110k]
    _ ≤ 14 + 6 * (Real.exp (C0 * X_R) * Real.exp (C0 * uT) * (Real.log ((R : ℝ) + 2)) ^ (3 * T + 6)) := by linarith only [hmain']
    _ ≤ 20 * (Real.exp (C0 * X_R) * Real.exp (C0 * uT) * (Real.log ((R : ℝ) + 2)) ^ (3 * T + 6)) := by linarith only [h1_le_exp]
    _ ≤ Real.exp (20 * X_R) * (Real.exp (C0 * X_R) * Real.exp (C0 * uT) * (Real.log ((R : ℝ) + 2)) ^ (3 * T + 6)) :=
        mul_le_mul_of_nonneg_right h20_le (by positivity)
    _ = (Real.exp (20 * X_R) * Real.exp (C0 * X_R)) * Real.exp (C0 * uT) * (Real.log ((R : ℝ) + 2)) ^ (3 * T + 6) := by ring
    _ ≤ (Real.exp (20 * X_R) * Real.exp (C0 * X_R)) * Real.exp ((C0 + 20) * uT) * (Real.log ((R : ℝ) + 2)) ^ (3 * T + 6) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexpT_le (by positivity)) (by positivity)
    _ = Real.exp ((C0 + 20) * Real.log ((R_rem : ℝ) + 2) *
          ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
          Real.exp ((C0 + 20) * uT) * (Real.log ((R : ℝ) + 2)) ^ (3 * T + 6) := by
        rw [← Real.exp_add]; congr 3; dsimp only [X_R]; ring

end GlobalThresholdEvenExcludedBreakthroughs

end AbcResearch
