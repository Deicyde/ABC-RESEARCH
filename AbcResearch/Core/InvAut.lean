/-
# 경로 1: 보이지 않는 자기동형(함수)의 개수와 abc 추측의 동치성

정수 `n ≥ 1`에 대해:
* `rad n`    : `n`의 서로 다른 소인수들의 곱 (`∏ p ∈ n.primeFactors, p`)
* `defect n` : 멱영/자기동형 결함 `n / rad n`
* `InvAut n` : `ZMod n`의 자기동형군 `(ZMod n)ˣ` 중,
               근기 몫환 `ZMod (rad n)` 위에서는 항등으로 작용하는 부분군
               `MonoidHom.ker (ZMod.unitsMap (rad_dvd n))`

주요 정리 (모두 `sorry` 없이 증명):
1. `totient_eq_defect_mul_totient_rad` : `φ n = defect n * φ (rad n)`
2. `card_invAut_eq_defect`             : `Nat.card (InvAut n) = defect n`
3. `rad_mul_of_coprime`                : `Coprime a b → rad (a * b) = rad a * rad b`
4. `defect_mul_of_coprime`             : `Coprime a b → defect (a * b) = defect a * defect b`
5. `abc_iff_invAut`                    : 양의 정수 `a, b, c`에 대해
     `c < K * (rad (a * b * c)) ^ (1 + ε)` ⟺
     `Nat.card (InvAut (a * b * c)) < K * a * b * (rad (a * b * c)) ^ ε`
6. `master_injection_bound`            : 임의의 0 아닌 정수 `W`에 대해
     `a * b * c ≤ W.natAbs * missedDefect (a * b * c) W * rad (a * b * c)`
-/
import Mathlib

open Nat Finset

namespace AbcResearch

/-- 양의 정수의 근기(radical): 서로 다른 소인수들의 곱. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- 멱영/자기동형 결함: `D(n) = n / rad(n)`. -/
def defect (n : ℕ) : ℕ := n / rad n

lemma rad_dvd (n : ℕ) : rad n ∣ n :=
  Nat.prod_primeFactors_dvd n

lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

lemma rad_ne_zero (n : ℕ) : rad n ≠ 0 :=
  (rad_pos n).ne'

lemma defect_mul_rad (n : ℕ) : defect n * rad n = n :=
  Nat.div_mul_cancel (rad_dvd n)

lemma defect_pos {n : ℕ} (hn : n ≠ 0) : 0 < defect n := by
  have h1 : rad n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (rad_dvd n)
  exact Nat.div_pos h1 (rad_pos n)

lemma defect_dvd (n : ℕ) : defect n ∣ n :=
  ⟨rad n, (defect_mul_rad n).symm⟩

lemma primeFactors_rad {n : ℕ} (hn : n ≠ 0) : (rad n).primeFactors = n.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, rad]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    exact ⟨hp, hdvd.trans (rad_dvd n), hn⟩
  · rintro ⟨hp, hdvd, _⟩
    refine ⟨hp, ?_, rad_ne_zero n⟩
    exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩)

lemma rad_idempotent {n : ℕ} (hn : n ≠ 0) : rad (rad n) = rad n := by
  rw [rad, primeFactors_rad hn]
  rfl

lemma rad_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    rad (a * b) = rad a * rad b := by
  by_cases ha : a = 0
  · subst ha
    have hb : b = 1 := by simpa using hab
    simp [rad, hb]
  by_cases hb : b = 0
  · subst hb
    have ha1 : a = 1 := by simpa using hab
    simp [rad, ha1]
  simp only [rad]
  rw [Nat.Coprime.primeFactors_mul hab, Finset.prod_union hab.disjoint_primeFactors]

lemma defect_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    defect (a * b) = defect a * defect b := by
  by_cases ha : a = 0
  · subst ha
    simp [defect]
  by_cases hb : b = 0
  · subst hb
    simp [defect]
  apply Nat.eq_of_mul_eq_mul_right (rad_pos (a * b))
  calc
    defect (a * b) * rad (a * b) = a * b := defect_mul_rad (a * b)
    _ = (defect a * rad a) * (defect b * rad b) := by rw [defect_mul_rad, defect_mul_rad]
    _ = (defect a * defect b) * (rad a * rad b) := by ring
    _ = (defect a * defect b) * rad (a * b) := by rw [rad_mul_of_coprime hab]

lemma coprime_rad {a b : ℕ} (hab : a.Coprime b) : (rad a).Coprime (rad b) :=
  (hab.coprime_dvd_left (rad_dvd a)).coprime_dvd_right (rad_dvd b)

lemma coprime_defect {a b : ℕ} (hab : a.Coprime b) : (defect a).Coprime (defect b) :=
  (hab.coprime_dvd_left (defect_dvd a)).coprime_dvd_right (defect_dvd b)

/-- 오일러 피 함수의 결함 분해: `φ(n) = D(n) * φ(rad(n))`. -/
theorem totient_eq_defect_mul_totient_rad {n : ℕ} (hn : n ≠ 0) :
    n.totient = defect n * (rad n).totient := by
  have h1 := Nat.totient_eq_div_primeFactors_mul n
  have h2 := Nat.totient_eq_div_primeFactors_mul (rad n)
  rw [primeFactors_rad hn] at h2
  have hdiv : rad n / ∏ p ∈ n.primeFactors, p = 1 :=
    Nat.div_self (rad_pos n)
  rw [hdiv, one_mul] at h2
  rw [h1, ← h2]
  rfl

/-- 보이지 않는 자기동형군: `ZMod n`의 자기동형(단원) 중 `ZMod (rad n)` 위에서 항등인 부분군. -/
def InvAut (n : ℕ) : Subgroup (ZMod n)ˣ :=
  MonoidHom.ker (ZMod.unitsMap (rad_dvd n))

/-- **정리 1 (함수-개수 항등식)**: `|InvAut(n)| = D(n) = n / rad(n)`. -/
theorem card_invAut_eq_defect (n : ℕ) [NeZero n] :
    Nat.card (InvAut n) = defect n := by
  have hn : n ≠ 0 := NeZero.ne n
  have : NeZero (rad n) := ⟨rad_ne_zero n⟩
  let f : (ZMod n)ˣ →* (ZMod (rad n))ˣ := ZMod.unitsMap (rad_dvd n)
  have hsurj : Function.Surjective f := ZMod.unitsMap_surjective (rad_dvd n)
  have hcard_q : Nat.card ((ZMod n)ˣ ⧸ f.ker) = Nat.card (ZMod (rad n))ˣ :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv
  have hlag : Nat.card (ZMod n)ˣ = Nat.card ((ZMod n)ˣ ⧸ f.ker) * Nat.card f.ker :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [hcard_q, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
    totient_eq_defect_mul_totient_rad hn] at hlag
  have hpos : 0 < (rad n).totient := Nat.totient_pos.mpr (rad_pos n)
  exact Nat.eq_of_mul_eq_mul_left hpos (by simpa [InvAut, f, mul_comm] using hlag.symm)

/-- **정리 2 (경로 1의 abc 동치)**:
양의 정수 `a, b, c`에 대해 `c < K * rad(abc)^(1+ε)` 는
`|InvAut(abc)| < K * a * b * rad(abc)^ε` 와 정확히 동치이다. -/
theorem abc_iff_invAut {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (K ε : ℝ) :
    (c : ℝ) < K * ((rad (a * b * c) : ℝ) ^ (1 + ε)) ↔
      ((Nat.card (InvAut (a * b * c)) : ℕ) : ℝ) <
        K * (a : ℝ) * (b : ℝ) * ((rad (a * b * c) : ℝ) ^ ε) := by
  have habc_ne : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hc.ne'
  have : NeZero (a * b * c) := ⟨habc_ne⟩
  rw [card_invAut_eq_defect (a * b * c)]
  have hRpos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hab_pos : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos (by exact_mod_cast ha) (by exact_mod_cast hb)
  have hdef : ((defect (a * b * c) : ℝ)) * (rad (a * b * c) : ℝ) =
      (a : ℝ) * (b : ℝ) * (c : ℝ) := by
    exact_mod_cast defect_mul_rad (a * b * c)
  have hrpow : (rad (a * b * c) : ℝ) ^ (1 + ε) =
      (rad (a * b * c) : ℝ) * ((rad (a * b * c) : ℝ) ^ ε) := by
    rw [Real.rpow_add hRpos, Real.rpow_one]
  rw [hrpow]
  constructor
  · intro h
    have h1 : (a : ℝ) * (b : ℝ) * (c : ℝ) <
        (a : ℝ) * (b : ℝ) * (K * ((rad (a * b * c) : ℝ) * (rad (a * b * c) : ℝ) ^ ε)) :=
      mul_lt_mul_of_pos_left h hab_pos
    rw [← hdef] at h1
    have h2 : (defect (a * b * c) : ℝ) * (rad (a * b * c) : ℝ) <
        (K * (a : ℝ) * (b : ℝ) * (rad (a * b * c) : ℝ) ^ ε) * (rad (a * b * c) : ℝ) := by
      linarith
    exact lt_of_mul_lt_mul_right h2 hRpos.le
  · intro h
    have h1 : (defect (a * b * c) : ℝ) * (rad (a * b * c) : ℝ) <
        (K * (a : ℝ) * (b : ℝ) * (rad (a * b * c) : ℝ) ^ ε) * (rad (a * b * c) : ℝ) :=
      mul_lt_mul_of_pos_right h hRpos
    rw [hdef] at h1
    have h2 : (a : ℝ) * (b : ℝ) * (c : ℝ) <
        (a : ℝ) * (b : ℝ) * (K * ((rad (a * b * c) : ℝ) * (rad (a * b * c) : ℝ) ^ ε)) := by
      linarith
    exact lt_of_mul_lt_mul_left h2 hab_pos.le

/-- 증인 `W`가 놓친 결함: `M(W) = D(n) / gcd(D(n), |W|)`. -/
def missedDefect (n : ℕ) (W : ℤ) : ℕ :=
  defect n / Nat.gcd (defect n) W.natAbs

/-- **정리 3 (마스터 단사 부등식)**:
임의의 0 아닌 정수 `W`에 대해 `a * b * c ≤ |W| * M(W) * rad(abc)`.
특히 `D(abc) ∣ W`이면 `M(W) = 1`이므로 `a * b * c ≤ |W| * rad(abc)`. -/
theorem master_injection_bound {a b c : ℕ} {W : ℤ} (hW : W ≠ 0) :
    a * b * c ≤ W.natAbs * missedDefect (a * b * c) W * rad (a * b * c) := by
  set n := a * b * c
  have hgcd_le : Nat.gcd (defect n) W.natAbs ≤ W.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hW) (Nat.gcd_dvd_right _ _)
  have hgcd_mul : Nat.gcd (defect n) W.natAbs * missedDefect n W = defect n :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  calc
    n = defect n * rad n := (defect_mul_rad n).symm
    _ = Nat.gcd (defect n) W.natAbs * missedDefect n W * rad n := by rw [hgcd_mul]
    _ ≤ W.natAbs * missedDefect n W * rad n := by gcongr

theorem master_injection_exact {a b c : ℕ} {W : ℤ} (hW : W ≠ 0)
    (hdvd : (defect (a * b * c) : ℤ) ∣ W) :
    a * b * c ≤ W.natAbs * rad (a * b * c) := by
  have hdvd_nat : defect (a * b * c) ∣ W.natAbs := Int.ofNat_dvd_left.mp hdvd
  have hle : defect (a * b * c) ≤ W.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hW) hdvd_nat
  calc
    a * b * c = defect (a * b * c) * rad (a * b * c) := (defect_mul_rad _).symm
    _ ≤ W.natAbs * rad (a * b * c) := by gcongr

end AbcResearch
