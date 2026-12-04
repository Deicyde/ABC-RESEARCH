import Mathlib

/-!
# 모듈 4: 무-올림수 기준점 — 다항식 abc 정리 (Mason–Stothers 정리)의 `CarryLattice` 기반 완전 증명

표수 0인 임의의 체 `K` 위의 다항식 환 `K[X]`에서:
* `polyDefect f := EuclideanDomain.gcd f (Polynomial.derivative f)`  (정수의 `D(n) = n / rad(n)` 대응물)
* `polyRad f    := f / polyDefect f`                                (정수의 `rad(n)` 대응물)

정수의 `CarryLattice`에서 `(x, y) = (a', b')`가 올림수 결함 `Δ = c' - a' - b' ≠ 0` 때문에
막혔던 것과 정반대로, 다항식 환에서는 `derivative (a + b) = derivative a + derivative b` (**올림수 0!**)이므로
`(a', b')`가 곧장 다항식 `CarryLattice`에 들어가 **Mason–Stothers 정리 (다항식 abc 정리)**가
`ε`도 상수 `K_ε`도 없이 한 번에 증명된다!

## 주요 정리 (모두 `sorry` 없이 증명)
1. `polyDefect_mul_polyRad`       : `polyDefect f * polyRad f = f`
2. `polyWronskian_ne_zero`        : 서로소 `a + b = c` 중 하나라도 비상수이면 `a * b' - a' * b ≠ 0`
3. `polyDefect_abc_dvd_wronskian` : `polyDefect a * polyDefect b * polyDefect c ∣ (a * b' - a' * b)`
4. `mason_stothers_deg_c`         : `c.natDegree + 1 ≤ (polyRad (a * b * c)).natDegree`
5. `mason_stothers`               : `max a.natDegree (max b.natDegree c.natDegree) + 1 ≤ (polyRad (a * b * c)).natDegree`
-/

open Polynomial EuclideanDomain

namespace AbcResearch

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

private lemma isCoprime_of_dvd_both {a b d₁ d₂ : K[X]} (hab : IsCoprime a b)
    (h₁ : d₁ ∣ a) (h₂ : d₂ ∣ b) : IsCoprime d₁ d₂ := by
  rcases hab with ⟨u, v, huv⟩
  rcases h₁ with ⟨q₁, rfl⟩
  rcases h₂ with ⟨q₂, rfl⟩
  exact ⟨u * q₁, v * q₂, by linear_combination huv⟩

private lemma deriv_eq_zero_of_natDegree_eq_zero {f : K[X]} (h : f.natDegree = 0) :
    Polynomial.derivative f = 0 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.derivative_C]

/-- 다항식의 멱영 결함 `D(f) = gcd(f, f')`. -/
noncomputable def polyDefect (f : K[X]) : K[X] :=
  EuclideanDomain.gcd f (Polynomial.derivative f)

/-- 다항식의 근기(제곱인수 없는 핵심) `rad(f) = f / gcd(f, f')`. -/
noncomputable def polyRad (f : K[X]) : K[X] :=
  f / polyDefect f

lemma polyDefect_dvd (f : K[X]) : polyDefect f ∣ f :=
  EuclideanDomain.gcd_dvd_left f (Polynomial.derivative f)

lemma polyDefect_dvd_derivative (f : K[X]) : polyDefect f ∣ Polynomial.derivative f :=
  EuclideanDomain.gcd_dvd_right f (Polynomial.derivative f)

/-- **정리 4.1**: `D(f) * rad(f) = f` (`defect_mul_rad`의 정확한 다항식 대응물). -/
theorem polyDefect_mul_polyRad (f : K[X]) : polyDefect f * polyRad f = f := by
  by_cases h0 : polyDefect f = 0
  · have hf0 : f = 0 := by
      have := polyDefect_dvd f
      rwa [h0, zero_dvd_iff] at this
    rw [h0, zero_mul, hf0]
  · exact EuclideanDomain.mul_div_cancel' h0 (polyDefect_dvd f)

lemma polyDefect_ne_zero {f : K[X]} (hf : f ≠ 0) : polyDefect f ≠ 0 := by
  intro h0
  have hmul := polyDefect_mul_polyRad f
  rw [h0, zero_mul] at hmul
  exact hf hmul.symm

lemma polyRad_ne_zero {f : K[X]} (hf : f ≠ 0) : polyRad f ≠ 0 := by
  intro h0
  have hmul := polyDefect_mul_polyRad f
  rw [h0, mul_zero] at hmul
  exact hf hmul.symm

lemma natDegree_polyDefect_add_polyRad {f : K[X]} (hf : f ≠ 0) :
    (polyDefect f).natDegree + (polyRad f).natDegree = f.natDegree := by
  rw [← Polynomial.natDegree_mul (polyDefect_ne_zero hf) (polyRad_ne_zero hf),
    polyDefect_mul_polyRad]

/-- 표수 0에서 `f ∣ f'`이면 `f`는 상수(`f.natDegree = 0`)이다. -/
lemma natDegree_eq_zero_of_dvd_derivative {f : K[X]} (hf : f ≠ 0)
    (hdvd : f ∣ Polynomial.derivative f) : f.natDegree = 0 := by
  by_cases hder : Polynomial.derivative f = 0
  · exact Polynomial.natDegree_eq_zero_of_derivative_eq_zero hder
  · exfalso
    have hle : f.natDegree ≤ (Polynomial.derivative f).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hder
    have hpos : 0 < f.natDegree := by
      by_contra h0
      exact hder (deriv_eq_zero_of_natDegree_eq_zero (by omega))
    have hsub := Polynomial.natDegree_derivative_le f
    omega

/-- **정리 4.2 (다항식 론스키안 비소멸)**:
서로소 `a + b = c` (`a, b, c ≠ 0`)에서 셋 중 하나라도 비상수이면
`W = a * b' - a' * b ≠ 0`이다. -/
theorem polyWronskian_ne_zero {a b c : K[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : IsCoprime a b) (habc : a + b = c)
    (hnc : 0 < a.natDegree ∨ 0 < b.natDegree ∨ 0 < c.natDegree) :
    a * Polynomial.derivative b - Polynomial.derivative a * b ≠ 0 := by
  intro hW
  have heq : a * Polynomial.derivative b = Polynomial.derivative a * b := sub_eq_zero.mp hW
  have hda : a ∣ Polynomial.derivative a := by
    have h1 : a ∣ Polynomial.derivative a * b := ⟨Polynomial.derivative b, heq.symm⟩
    exact hab.dvd_of_dvd_mul_right h1
  have hdb : b ∣ Polynomial.derivative b := by
    have h1 : b ∣ a * Polynomial.derivative b := ⟨Polynomial.derivative a, by rw [heq, mul_comm]⟩
    exact hab.symm.dvd_of_dvd_mul_left h1
  have ha0 : a.natDegree = 0 := natDegree_eq_zero_of_dvd_derivative ha hda
  have hb0 : b.natDegree = 0 := natDegree_eq_zero_of_dvd_derivative hb hdb
  have hc0 : c.natDegree = 0 := by
    rw [← habc]
    have hle := Polynomial.natDegree_add_le a b
    omega
  rcases hnc with h | h | h <;> omega

/-- **정리 4.3 (다항식 결함 완전 나누어떨어짐 — `defect_abc_dvd_wronskian`의 무-올림수 버전)**:
`a + b = c`이고 `IsCoprime a b`이면
`polyDefect a * polyDefect b * polyDefect c ∣ (a * b' - a' * b)`. -/
theorem polyDefect_abc_dvd_wronskian {a b c : K[X]}
    (hab : IsCoprime a b) (habc : a + b = c) :
    polyDefect a * polyDefect b * polyDefect c ∣
      (a * Polynomial.derivative b - Polynomial.derivative a * b) := by
  have hac : IsCoprime a c := by
    rw [← habc]
    rcases hab with ⟨u, v, huv⟩
    exact ⟨u - v, v, by linear_combination huv⟩
  have hbc : IsCoprime b c := by
    rw [← habc]
    rcases hab with ⟨u, v, huv⟩
    exact ⟨v - u, u, by linear_combination huv⟩
  have hd_a : polyDefect a ∣ a * Polynomial.derivative b - Polynomial.derivative a * b :=
    dvd_sub (dvd_mul_of_dvd_left (polyDefect_dvd a) _)
      (dvd_mul_of_dvd_left (polyDefect_dvd_derivative a) _)
  have hd_b : polyDefect b ∣ a * Polynomial.derivative b - Polynomial.derivative a * b :=
    dvd_sub (dvd_mul_of_dvd_right (polyDefect_dvd_derivative b) _)
      (dvd_mul_of_dvd_right (polyDefect_dvd b) _)
  have hd_c : polyDefect c ∣ a * Polynomial.derivative b - Polynomial.derivative a * b := by
    have hrew : a * Polynomial.derivative b - Polynomial.derivative a * b =
        a * Polynomial.derivative c - Polynomial.derivative a * c := by
      rw [← habc, map_add]
      ring
    rw [hrew]
    exact dvd_sub (dvd_mul_of_dvd_right (polyDefect_dvd_derivative c) _)
      (dvd_mul_of_dvd_right (polyDefect_dvd c) _)
  have hcop_ab : IsCoprime (polyDefect a) (polyDefect b) :=
    isCoprime_of_dvd_both hab (polyDefect_dvd a) (polyDefect_dvd b)
  have hcop_ac : IsCoprime (polyDefect a) (polyDefect c) :=
    isCoprime_of_dvd_both hac (polyDefect_dvd a) (polyDefect_dvd c)
  have hcop_bc : IsCoprime (polyDefect b) (polyDefect c) :=
    isCoprime_of_dvd_both hbc (polyDefect_dvd b) (polyDefect_dvd c)
  exact (hcop_ac.mul_left hcop_bc).mul_dvd (hcop_ab.mul_dvd hd_a hd_b) hd_c

lemma natDegree_polyDefect_mul_of_coprime {a b : K[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : IsCoprime a b) :
    (polyDefect (a * b)).natDegree = (polyDefect a).natDegree + (polyDefect b).natDegree := by
  have hdvd1 : polyDefect a * polyDefect b ∣ polyDefect (a * b) := by
    have hda : polyDefect a ∣ polyDefect (a * b) := by
      apply EuclideanDomain.dvd_gcd (dvd_mul_of_dvd_left (polyDefect_dvd a) b)
      rw [Polynomial.derivative_mul]
      exact dvd_add (dvd_mul_of_dvd_left (polyDefect_dvd_derivative a) b)
        (dvd_mul_of_dvd_left (polyDefect_dvd a) _)
    have hdb : polyDefect b ∣ polyDefect (a * b) := by
      apply EuclideanDomain.dvd_gcd (dvd_mul_of_dvd_right (polyDefect_dvd b) a)
      rw [Polynomial.derivative_mul]
      exact dvd_add (dvd_mul_of_dvd_right (polyDefect_dvd b) _)
        (dvd_mul_of_dvd_right (polyDefect_dvd_derivative b) a)
    exact (isCoprime_of_dvd_both hab (polyDefect_dvd a) (polyDefect_dvd b)).mul_dvd hda hdb
  have hdvd2 : polyDefect (a * b) ∣ polyDefect a * polyDefect b := by
    set g := polyDefect (a * b)
    have hg_ab : g ∣ a * b := polyDefect_dvd (a * b)
    have hg_der : g ∣ Polynomial.derivative a * b + a * Polynomial.derivative b := by
      simpa [Polynomial.derivative_mul] using polyDefect_dvd_derivative (a * b)
    set ga := EuclideanDomain.gcd g a
    set gb := EuclideanDomain.gcd g b
    have hga_a : ga ∣ a := EuclideanDomain.gcd_dvd_right g a
    have hgb_b : gb ∣ b := EuclideanDomain.gcd_dvd_right g b
    have hga_der : ga ∣ Polynomial.derivative a := by
      have h1 : ga ∣ Polynomial.derivative a * b + a * Polynomial.derivative b :=
        (EuclideanDomain.gcd_dvd_left g a).trans hg_der
      have h2 : ga ∣ a * Polynomial.derivative b := dvd_mul_of_dvd_left hga_a _
      have h3 : ga ∣ Polynomial.derivative a * b := (dvd_add_left h2).mp h1
      exact (isCoprime_of_dvd_both hab hga_a (dvd_refl b)).dvd_of_dvd_mul_right h3
    have hgb_der : gb ∣ Polynomial.derivative b := by
      have h1 : gb ∣ Polynomial.derivative a * b + a * Polynomial.derivative b :=
        (EuclideanDomain.gcd_dvd_left g b).trans hg_der
      have h2 : gb ∣ Polynomial.derivative a * b := dvd_mul_of_dvd_right hgb_b _
      have h3 : gb ∣ a * Polynomial.derivative b := (dvd_add_right h2).mp h1
      exact (isCoprime_of_dvd_both hab.symm hgb_b (dvd_refl a)).dvd_of_dvd_mul_left h3
    have hga_def : ga ∣ polyDefect a := EuclideanDomain.dvd_gcd hga_a hga_der
    have hgb_def : gb ∣ polyDefect b := EuclideanDomain.dvd_gcd hgb_b hgb_der
    have hg_gagb : g ∣ ga * gb := by
      rcases EuclideanDomain.gcd_dvd_left g a with ⟨g1, hg1⟩
      have hga_ne : ga ≠ 0 := by
        intro h0
        have := hga_a
        rw [h0, zero_dvd_iff] at this
        exact ha this
      have ha_eq : ga * (a / ga) = a := EuclideanDomain.mul_div_cancel' hga_ne hga_a
      have hcop_g1a : IsCoprime g1 (a / ga) := by
        have hbez := EuclideanDomain.gcd_eq_gcd_ab g a
        refine ⟨EuclideanDomain.gcdA g a, EuclideanDomain.gcdB g a, ?_⟩
        apply mul_left_cancel₀ hga_ne
        calc
          ga * (EuclideanDomain.gcdA g a * g1 + EuclideanDomain.gcdB g a * (a / ga))
              = (ga * g1) * EuclideanDomain.gcdA g a + (ga * (a / ga)) * EuclideanDomain.gcdB g a := by ring
          _ = g * EuclideanDomain.gcdA g a + a * EuclideanDomain.gcdB g a := by rw [← hg1, ha_eq]
          _ = ga := hbez.symm
          _ = ga * 1 := (mul_one ga).symm
      have hg1_dvd_b : g1 ∣ b := by
        have h1 : ga * g1 ∣ ga * ((a / ga) * b) := by
          rw [← hg1, ← mul_assoc, ha_eq]
          exact hg_ab
        have h2 : g1 ∣ (a / ga) * b := (mul_dvd_mul_iff_left hga_ne).mp h1
        exact hcop_g1a.dvd_of_dvd_mul_left h2
      have hg1_dvd_g : g1 ∣ g := ⟨ga, by rw [hg1, mul_comm]⟩
      have hg1_dvd_gb : g1 ∣ gb := EuclideanDomain.dvd_gcd hg1_dvd_g hg1_dvd_b
      rw [hg1]
      exact mul_dvd_mul_left ga hg1_dvd_gb
    exact hg_gagb.trans (mul_dvd_mul hga_def hgb_def)
  have h1 := Polynomial.natDegree_le_of_dvd hdvd1 (polyDefect_ne_zero (mul_ne_zero ha hb))
  have h2 := Polynomial.natDegree_le_of_dvd hdvd2
    (mul_ne_zero (polyDefect_ne_zero ha) (polyDefect_ne_zero hb))
  rw [Polynomial.natDegree_mul (polyDefect_ne_zero ha) (polyDefect_ne_zero hb)] at h1 h2
  omega

lemma natDegree_polyRad_mul_of_coprime {a b : K[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : IsCoprime a b) :
    (polyRad (a * b)).natDegree = (polyRad a).natDegree + (polyRad b).natDegree := by
  have h1 := natDegree_polyDefect_add_polyRad (mul_ne_zero ha hb)
  have h2 := natDegree_polyDefect_add_polyRad ha
  have h3 := natDegree_polyDefect_add_polyRad hb
  have h4 := natDegree_polyDefect_mul_of_coprime ha hb hab
  have h5 := Polynomial.natDegree_mul ha hb
  omega

/-- **정리 4.4 (Mason–Stothers 핵심 부등식 — `c` 차수 상계)**:
표수 0인 체 위의 서로소 비영 다항식 `a + b = c` 중 하나라도 비상수이면
`c.natDegree + 1 ≤ (polyRad (a * b * c)).natDegree`. -/
theorem mason_stothers_deg_c {a b c : K[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (habc : a + b = c)
    (hnc : 0 < a.natDegree ∨ 0 < b.natDegree ∨ 0 < c.natDegree) :
    c.natDegree + 1 ≤ (polyRad (a * b * c)).natDegree := by
  set W := a * Polynomial.derivative b - Polynomial.derivative a * b
  have hWne : W ≠ 0 := polyWronskian_ne_zero ha hb hab habc hnc
  have hdvd := polyDefect_abc_dvd_wronskian hab habc
  have hlow : (polyDefect a * polyDefect b * polyDefect c).natDegree ≤ W.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hWne
  rw [Polynomial.natDegree_mul (mul_ne_zero (polyDefect_ne_zero ha) (polyDefect_ne_zero hb))
        (polyDefect_ne_zero hc),
      Polynomial.natDegree_mul (polyDefect_ne_zero ha) (polyDefect_ne_zero hb)] at hlow
  have hW_deg : W.natDegree + 1 ≤ a.natDegree + b.natDegree := by
    have hsub_le := Polynomial.natDegree_sub_le (a * Polynomial.derivative b) (Polynomial.derivative a * b)
    have h1 : (a * Polynomial.derivative b).natDegree + 1 ≤ a.natDegree + b.natDegree ∨
        Polynomial.derivative b = 0 := by
      by_cases hdb : Polynomial.derivative b = 0
      · exact Or.inr hdb
      · left
        rw [Polynomial.natDegree_mul ha hdb]
        have hbpos : 0 < b.natDegree := by
          by_contra h0
          exact hdb (deriv_eq_zero_of_natDegree_eq_zero (by omega))
        have hle := Polynomial.natDegree_derivative_le b
        omega
    have h2 : (Polynomial.derivative a * b).natDegree + 1 ≤ a.natDegree + b.natDegree ∨
        Polynomial.derivative a = 0 := by
      by_cases hda : Polynomial.derivative a = 0
      · exact Or.inr hda
      · left
        rw [Polynomial.natDegree_mul hda hb]
        have hapos : 0 < a.natDegree := by
          by_contra h0
          exact hda (deriv_eq_zero_of_natDegree_eq_zero (by omega))
        have hle := Polynomial.natDegree_derivative_le a
        omega
    rcases h1 with h1 | hdb
    · rcases h2 with h2 | hda
      · have hmax : max (a * Polynomial.derivative b).natDegree (Polynomial.derivative a * b).natDegree + 1 ≤
            a.natDegree + b.natDegree := by
          rw [← max_add_add_right]
          exact max_le h1 h2
        have hW_le : W.natDegree ≤
            max (a * Polynomial.derivative b).natDegree (Polynomial.derivative a * b).natDegree :=
          hsub_le
        omega
      · have hW_eq : W = a * Polynomial.derivative b := by simp [W, hda]
        rw [hW_eq]
        exact h1
    · rcases h2 with h2 | hda
      · have hW_eq : W = -(Polynomial.derivative a * b) := by simp [W, hdb]
        rw [hW_eq, Polynomial.natDegree_neg]
        exact h2
      · exfalso
        exact hWne (by simp [W, hda, hdb])
  have hda := natDegree_polyDefect_add_polyRad ha
  have hdb := natDegree_polyDefect_add_polyRad hb
  have hdc := natDegree_polyDefect_add_polyRad hc
  have hac : IsCoprime a c := by
    rw [← habc]; rcases hab with ⟨u, v, huv⟩; exact ⟨u - v, v, by linear_combination huv⟩
  have hbc : IsCoprime b c := by
    rw [← habc]; rcases hab with ⟨u, v, huv⟩; exact ⟨v - u, u, by linear_combination huv⟩
  have hrad_abc : (polyRad (a * b * c)).natDegree =
      (polyRad a).natDegree + (polyRad b).natDegree + (polyRad c).natDegree := by
    rw [natDegree_polyRad_mul_of_coprime (mul_ne_zero ha hb) hc (hac.mul_left hbc),
        natDegree_polyRad_mul_of_coprime ha hb hab]
  omega

/-- **정리 4.5 (다항식 abc 정리 — 완전한 Mason–Stothers 정리)**:
표수 0인 체 위의 서로소 비영 다항식 `a + b = c` 중 하나라도 비상수이면
`max (deg a) (max (deg b) (deg c)) + 1 ≤ deg (polyRad (a * b * c))`. -/
theorem mason_stothers {a b c : K[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (habc : a + b = c)
    (hnc : 0 < a.natDegree ∨ 0 < b.natDegree ∨ 0 < c.natDegree) :
    max a.natDegree (max b.natDegree c.natDegree) + 1 ≤ (polyRad (a * b * c)).natDegree := by
  have hc_le : c.natDegree + 1 ≤ (polyRad (a * b * c)).natDegree :=
    mason_stothers_deg_c ha hb hc hab habc hnc
  have hac : IsCoprime a c := by
    rw [← habc]; rcases hab with ⟨u, v, huv⟩; exact ⟨u - v, v, by linear_combination huv⟩
  have hbc : IsCoprime b c := by
    rw [← habc]; rcases hab with ⟨u, v, huv⟩; exact ⟨v - u, u, by linear_combination huv⟩
  have hrad_neg : ∀ f : K[X], f ≠ 0 → (polyRad (-f)).natDegree = (polyRad f).natDegree := by
    intro f hf
    have h1 := natDegree_polyDefect_add_polyRad hf
    have h2 := natDegree_polyDefect_add_polyRad (neg_ne_zero.mpr hf)
    have hd_eq : (polyDefect (-f)).natDegree = (polyDefect f).natDegree := by
      have hd1 : polyDefect f ∣ polyDefect (-f) :=
        EuclideanDomain.dvd_gcd (dvd_neg.mpr (polyDefect_dvd f))
          (by rw [map_neg]; exact dvd_neg.mpr (polyDefect_dvd_derivative f))
      have hd2 : polyDefect (-f) ∣ polyDefect f :=
        EuclideanDomain.dvd_gcd (dvd_neg.mp (polyDefect_dvd (-f)))
          (by have := polyDefect_dvd_derivative (-f); rw [map_neg] at this; exact dvd_neg.mp this)
      have hle1 := Polynomial.natDegree_le_of_dvd hd1 (polyDefect_ne_zero (neg_ne_zero.mpr hf))
      have hle2 := Polynomial.natDegree_le_of_dvd hd2 (polyDefect_ne_zero hf)
      omega
    rw [Polynomial.natDegree_neg] at h2
    omega
  have ha_le : a.natDegree + 1 ≤ (polyRad (a * b * c)).natDegree := by
    have h1 := mason_stothers_deg_c hc (neg_ne_zero.mpr hb) ha hbc.symm.neg_right
      (by linear_combination -habc) (by
        rw [Polynomial.natDegree_neg]
        rcases hnc with h | h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h)
    have hrad1 : (polyRad (c * (-b) * a)).natDegree = (polyRad (a * b * c)).natDegree := by
      have hcop_cb : IsCoprime c (-b) := hbc.symm.neg_right
      have hcop_cba : IsCoprime (c * (-b)) a := hac.symm.mul_left hab.symm.neg_left
      rw [natDegree_polyRad_mul_of_coprime (mul_ne_zero hc (neg_ne_zero.mpr hb)) ha hcop_cba,
          natDegree_polyRad_mul_of_coprime hc (neg_ne_zero.mpr hb) hcop_cb,
          hrad_neg b hb,
          natDegree_polyRad_mul_of_coprime (mul_ne_zero ha hb) hc (hac.mul_left hbc),
          natDegree_polyRad_mul_of_coprime ha hb hab]
      omega
    omega
  have hb_le : b.natDegree + 1 ≤ (polyRad (a * b * c)).natDegree := by
    have h1 := mason_stothers_deg_c hc (neg_ne_zero.mpr ha) hb hac.symm.neg_right
      (by linear_combination -habc) (by
        rw [Polynomial.natDegree_neg]
        rcases hnc with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h)
    have hrad1 : (polyRad (c * (-a) * b)).natDegree = (polyRad (a * b * c)).natDegree := by
      have hcop_ca : IsCoprime c (-a) := hac.symm.neg_right
      have hcop_cab : IsCoprime (c * (-a)) b := hbc.symm.mul_left hab.neg_left
      rw [natDegree_polyRad_mul_of_coprime (mul_ne_zero hc (neg_ne_zero.mpr ha)) hb hcop_cab,
          natDegree_polyRad_mul_of_coprime hc (neg_ne_zero.mpr ha) hcop_ca,
          hrad_neg a ha,
          natDegree_polyRad_mul_of_coprime (mul_ne_zero ha hb) hc (hac.mul_left hbc),
          natDegree_polyRad_mul_of_coprime ha hb hab]
      omega
    omega
  omega

end AbcResearch
