import AbcResearch.Core.CarryLattice

/-!
# 경로 1 + 경로 3의 3대 장애물 및 다리 정리 (Obstructions & Bridge Theorems)

왜 다항식에서는 `CarryLattice` 안에 짧은 벡터 `(a', b')`가 즉시 존재하는 반면,
정수 `ℤ`에서는 단순 선형·가법 연산자들이 막히는지를 Lean 4로 엄밀히 증명한다.

1. `additive_operator_wronskian_zero` :
   순수 가법 연산자 `T : ℕ → ℤ` (`T (x + y) = T x + T y`)는 반드시 `T n = n * T 1`이므로,
   론스키안 `a * T b - b * T a = 0`으로 항등적으로 퇴화한다.
   ⇒ 정수 `ℤ`에서 비퇴화 증인을 얻으려면 **가법 올림수 결함 `Δ(a,b) ≠ 0`이 필연적**이다.

2. `buium_wronskian_dvd` :
   홀수 소수 `p`에 대해 Buium `p`-미분 `δ_p(n) = (n - n^p) / p`의 론스키안
   `W_p(a, b) = a * δ_p(b) - b * δ_p(a)`는
   `p * W_p(a, b) = a * b * (a^(p-1) - b^(p-1))`을 만족하며,
   `a + b = c`일 때 **세 결함 `D(a), D(b), D(c)`를 모두 포함하여 `a * b * c ∣ p * W_p(a, b)`**이다!
   (즉, 나누어떨어짐은 완벽하지만 크기 `|W_p| ~ a*b*c^(p-1)/p`가 차수 `p-1`만큼 폭발한다.)

3. `arithDeriv_wronskian_carry_defect` :
   Lagarias 산술 미분 `n'`에 대해:
   * `D(n) ∣ n'` (모든 `n ≥ 1`),
   * 따라서 `W_arith(a, b) = a * b' - a' * b`는 항상 `D(a) * D(b) ∣ W_arith(a, b)`를 만족하지만,
   * `D(c)`에 대해서는 가법 올림수 결함 `Δ = c' - a' - b'`만큼 정확히 어긋난다:
     `D(c) ∣ (W_arith(a, b) + a * Δ)`.
   * 특히 `D(c) ∣ Δ`이고 `W_arith ≠ 0`인 특수 삼중쌍에서는 `(a', b') ∈ CarryLattice a b c`가
     성립하며, 즉시 `a * b * c ≤ |W_arith| * rad(abc)`가 강제된다!
-/

open Nat Finset

namespace AbcResearch

/-! ## 1. 가법 연산자 퇴화 정리 (No-Go Theorem) -/

/-- `ℕ → ℤ`의 순수 가법 연산자는 반드시 선형 `T n = n * T 1`이다. -/
lemma additive_eq_mul (T : ℕ → ℤ) (hadd : ∀ x y : ℕ, T (x + y) = T x + T y) (n : ℕ) :
    T n = (n : ℤ) * T 1 := by
  induction n with
  | zero =>
    have h0 : T 0 = T 0 + T 0 := by simpa using hadd 0 0
    simp only [Nat.cast_zero, zero_mul]
    linarith
  | succ k ih =>
    rw [hadd k 1, ih]
    push_cast
    ring

/-- **정리 6 (가법 연산자 퇴화 정리)**:
순수 가법 연산자 `T : ℕ → ℤ`는 어떤 `(a, b)`에서도 론스키안 `a * T b - b * T a = 0`을 만든다.
다항식 `k[t]`와 달리 `ℤ`는 덧셈 생성원이 `1` 하나뿐이므로, 비자명한 론스키안을 만들려면
반드시 덧셈 보존(무-올림수성)을 깨뜨려야 한다. -/
theorem additive_operator_wronskian_zero (T : ℕ → ℤ)
    (hadd : ∀ x y : ℕ, T (x + y) = T x + T y) (a b : ℕ) :
    (a : ℤ) * T b - (b : ℤ) * T a = 0 := by
  rw [additive_eq_mul T hadd a, additive_eq_mul T hadd b]
  ring

/-! ## 2. Buium `p`-미분 론스키안의 완전 나누어떨어짐 정리 -/

/-- Buium `p`-미분 (정수 버전): `δ_p(n) = (n - n^p) / p`. -/
def buiumDeriv (p : ℕ) (n : ℤ) : ℤ := (n - n ^ p) / (p : ℤ)

/-- 페르마 소정리에 의해 `p ∣ (n - n^p)`. -/
lemma prime_dvd_sub_pow {p : ℕ} (hp : p.Prime) (n : ℤ) : (p : ℤ) ∣ (n - n ^ p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

lemma mul_buiumDeriv {p : ℕ} (hp : p.Prime) (n : ℤ) :
    (p : ℤ) * buiumDeriv p n = n - n ^ p :=
  Int.mul_ediv_cancel' (prime_dvd_sub_pow hp n)

/-- Buium `p`-론스키안: `W_p(a, b) = a * δ_p(b) - b * δ_p(a)`. -/
def buiumWronskian (p : ℕ) (a b : ℤ) : ℤ :=
  a * buiumDeriv p b - b * buiumDeriv p a

/-- **정리 7A (Buium 론스키안 대수 항등식)**:
`p * W_p(a, b) = a * b * (a^(p-1) - b^(p-1))`. -/
theorem mul_buiumWronskian_eq {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    (p : ℤ) * buiumWronskian p a b = a * b * (a ^ (p - 1) - b ^ (p - 1)) := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  unfold buiumWronskian
  calc
    (p : ℤ) * (a * buiumDeriv p b - b * buiumDeriv p a)
        = a * ((p : ℤ) * buiumDeriv p b) - b * ((p : ℤ) * buiumDeriv p a) := by ring
    _ = a * (b - b ^ p) - b * (a - a ^ p) := by rw [mul_buiumDeriv hp, mul_buiumDeriv hp]
    _ = b * a ^ p - a * b ^ p := by ring
    _ = b * a ^ (p - 1 + 1) - a * b ^ (p - 1 + 1) := by rw [hp1]
    _ = a * b * (a ^ (p - 1) - b ^ (p - 1)) := by rw [pow_succ, pow_succ]; ring

/-- **정리 7B (Buium 론스키안의 완전 나누어떨어짐)**:
홀수 소수 `p`와 `a + b = c`에 대해 `a * b * c ∣ p * W_p(a, b)`이다.
즉, `p`-미분은 `D(a), D(b), D(c)` 세 결함을 **모두** 포착하지만,
`c^(p-1)`의 크기 비용을 치른다. -/
theorem buium_wronskian_dvd {p : ℕ} (hp : p.Prime) (hodd : Odd p) {a b c : ℤ}
    (habc : a + b = c) :
    a * b * c ∣ (p : ℤ) * buiumWronskian p a b := by
  rw [mul_buiumWronskian_eq hp a b]
  have heven : Even (p - 1) := by
    rcases hodd with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hc_dvd : c ∣ a ^ (p - 1) - b ^ (p - 1) := by
    rw [← habc]
    have h1 : a + b ∣ a ^ (p - 1) - (-b) ^ (p - 1) := by
      simpa [sub_neg_eq_add] using sub_dvd_pow_sub_pow a (-b) (p - 1)
    rw [heven.neg_pow] at h1
    exact h1
  rcases hc_dvd with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [hq]
  ring

/-! ## 3. Lagarias 산술 미분과 가법 올림수 결함 정리 -/

/-- Lagarias 산술 미분: `n' = ∑_{p ∈ n.primeFactors} v_p(n) * (n / p)`. -/
def arithDeriv (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- **정리 8A**: 모든 양의 정수 `n`에 대해 멱영 결함 `D(n)`은 산술 미분 `n'`을 나눈다. -/
theorem defect_dvd_arithDeriv (n : ℕ) : defect n ∣ arithDeriv n := by
  by_cases hn : n = 0
  · subst hn
    simp [arithDeriv, defect]
  unfold arithDeriv
  refine Finset.dvd_sum fun p hp => ?_
  have hp_dvd_rad : p ∣ rad n := Finset.dvd_prod_of_mem id hp
  have hdef_dvd_div : defect n ∣ n / p := by
    rcases hp_dvd_rad with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have hp_pos : 0 < p := Nat.pos_of_mem_primeFactors hp
    apply Nat.eq_of_mul_eq_mul_left hp_pos
    calc
      p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
      _ = defect n * rad n := (defect_mul_rad n).symm
      _ = defect n * (p * r) := by rw [hr]
      _ = p * (defect n * r) := by ring
  exact dvd_mul_of_dvd_right hdef_dvd_div _

/-- 산술 론스키안: `W_arith(a, b) = a * b' - a' * b`. -/
def arithWronskian (a b : ℕ) : ℤ :=
  (a : ℤ) * (arithDeriv b : ℤ) - (arithDeriv a : ℤ) * (b : ℤ)

/-- 산술 미분의 가법 올림수 결함: `Δ(a, b) = (a + b)' - a' - b'`. -/
def arithCarryDefect (a b : ℕ) : ℤ :=
  (arithDeriv (a + b) : ℤ) - (arithDeriv a : ℤ) - (arithDeriv b : ℤ)

/-- **정리 8B (산술 론스키안-올림수 결함 항등식)**:
`a + b = c`일 때:
1. `D(a) ∣ W_arith(a, b)` 이고 `D(b) ∣ W_arith(a, b)`
2. `D(c) ∣ W_arith(a, b) + a * Δ(a, b)`
즉, `W_arith`가 `D(c)`를 놓치는 양은 정확히 가법 올림수 결함 `Δ(a, b)`뿐이다! -/
theorem arithWronskian_carry_defect {a b c : ℕ} (habc : a + b = c) :
    (defect a : ℤ) ∣ arithWronskian a b ∧
    (defect b : ℤ) ∣ arithWronskian a b ∧
    (defect c : ℤ) ∣ (arithWronskian a b + (a : ℤ) * arithCarryDefect a b) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold arithWronskian
    exact dvd_sub
      (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (defect_dvd a)) _)
      (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (defect_dvd_arithDeriv a)) _)
  · unfold arithWronskian
    exact dvd_sub
      (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (defect_dvd_arithDeriv b)) _)
      (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (defect_dvd b)) _)
  · have hrew : arithWronskian a b + (a : ℤ) * arithCarryDefect a b =
        (a : ℤ) * (arithDeriv c : ℤ) - (arithDeriv a : ℤ) * (c : ℤ) := by
      unfold arithWronskian arithCarryDefect
      rw [habc]
      have hc : (a : ℤ) + (b : ℤ) = (c : ℤ) := by exact_mod_cast habc
      rw [← hc]
      ring
    rw [hrew]
    exact dvd_sub
      (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (defect_dvd_arithDeriv c)) _)
      (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (defect_dvd c)) _)

/-- **정리 8C (조건부 돌파구: 올림수 결함이 `D(c)`로 소거되는 경우)**:
만약 `D(c) ∣ Δ(a, b)`이면 `(a', b')`는 실제로 `CarryLattice a b c`에 들어가며,
`W_arith ≠ 0`일 때 즉시 `a * b * c ≤ |W_arith(a, b)| * rad(abc)`가 성립한다! -/
theorem arithDeriv_mem_carryLattice_of_dvd_defect {a b c : ℕ} (habc : a + b = c)
    (hΔ : (defect c : ℤ) ∣ arithCarryDefect a b) :
    ((arithDeriv a : ℤ), (arithDeriv b : ℤ)) ∈ CarryLattice a b c := by
  refine ⟨Int.ofNat_dvd.mpr (defect_dvd_arithDeriv a),
    Int.ofNat_dvd.mpr (defect_dvd_arithDeriv b), ?_⟩
  have hsum : (arithDeriv a : ℤ) + (arithDeriv b : ℤ) =
      (arithDeriv c : ℤ) - arithCarryDefect a b := by
    unfold arithCarryDefect
    rw [habc]
    ring
  rw [hsum]
  exact dvd_sub (Int.ofNat_dvd.mpr (defect_dvd_arithDeriv c)) hΔ

theorem abc_bound_of_dvd_carryDefect {a b c : ℕ} (hab : a.Coprime b) (habc : a + b = c)
    (hΔ : (defect c : ℤ) ∣ arithCarryDefect a b) (hWne : arithWronskian a b ≠ 0) :
    a * b * c ≤ (arithWronskian a b).natAbs * rad (a * b * c) := by
  have hmem := arithDeriv_mem_carryLattice_of_dvd_defect habc hΔ
  have hdvd := defect_abc_dvd_wronskian hab habc hmem
  exact master_injection_exact hWne (by simpa [arithWronskian, mul_comm] using hdvd)

end AbcResearch
