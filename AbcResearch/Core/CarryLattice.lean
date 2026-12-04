/-
# 경로 1 + 경로 3 융합: 올림수 함수 잠금 정리와 올림수-자기동형 격자 쌍대 정리

## 경로 3: `p`-진 올림수 함수 (Carry Function)
* `carry p a b k` : `a + b`를 `p`진법으로 더할 때 `k`번째 자리로 올라가는 올림수 (`∈ {0, 1}`).
* `carry_eq_zero_of_pow_dvd_left` / `right` : `p^e ∣ a` (또는 `b`)이면 `k ≤ e`에서 올림수 전부 0 (0-잠금).
* `carry_eq_one_of_pow_dvd_add` : 서로소 `a, b`와 소수 `p`에 대해 `p^e ∣ a + b`이면
  `1 ≤ k ≤ e`에서 올림수 전부 1 (1-잠금).
* `le_sum_carries_of_pow_dvd_add` : 따라서 총 올림수 합 ≥ `e`.

## 경로 1 + 3 융합: 올림수-자기동형 격자 (Carry-Lock Lattice)
`CarryLattice a b c = { (x, y) ∈ ℤ × ℤ | D(a) ∣ x ∧ D(b) ∣ y ∧ D(c) ∣ (x + y) }`

주요 정리:
1. `defect_abc_dvd_wronskian` : `(x, y) ∈ CarryLattice a b c` ⇒ `D(abc) ∣ (a * y - b * x)`.
2. `carryLattice_slope_lower_bound` : 비공선 `(x, y) ∈ CarryLattice a b c` ⇒
     `c / rad(abc) ≤ |y / b - x / a|`.
3. `exists_exact_carryLattice_witness` : 베주 항등식으로 `a * y₀ - b * x₀ = D(abc)` 인
     정확 증인 `(x₀, y₀) ∈ CarryLattice a b c` 존재 (등호 달성!).
4. `abc_iff_carryLattice_short_vector` : **abc 부등식 ⟺ CarryLattice 내 짧은 비공선 벡터 존재**.
-/
import AbcResearch.Core.InvAut

open Nat Finset

namespace AbcResearch

/-! ## 1. 경로 3: `p`-진 올림수 함수와 잠금 정리 -/

/-- `a + b`를 `p`진법으로 더할 때 `k`번째 자리로 넘어가는 올림수 `κ_p(a, b; k) ∈ {0, 1}`. -/
def carry (p a b k : ℕ) : ℕ :=
  (a % p ^ k + b % p ^ k) / p ^ k

lemma carry_le_one {p : ℕ} (hp : 0 < p) (a b k : ℕ) : carry p a b k ≤ 1 := by
  unfold carry
  have hpk : 0 < p ^ k := pow_pos hp k
  have ha : a % p ^ k < p ^ k := Nat.mod_lt a hpk
  have hb : b % p ^ k < p ^ k := Nat.mod_lt b hpk
  have hsum : a % p ^ k + b % p ^ k < 2 * p ^ k := by omega
  have hlt : (a % p ^ k + b % p ^ k) / p ^ k < 2 := (Nat.div_lt_iff_lt_mul hpk).mpr hsum
  omega

/-- 올림수 항등식: `(a % p^k) + (b % p^k) = ((a + b) % p^k) + p^k * carry p a b k`. -/
lemma carry_add_mod (p a b k : ℕ) :
    a % p ^ k + b % p ^ k = (a + b) % p ^ k + p ^ k * carry p a b k := by
  unfold carry
  have hmod : (a + b) % p ^ k = (a % p ^ k + b % p ^ k) % p ^ k := Nat.add_mod a b (p ^ k)
  rw [hmod]
  exact (Nat.mod_add_div (a % p ^ k + b % p ^ k) (p ^ k)).symm

/-- **0-올림수 잠금 (왼쪽)**: `p^e ∣ a`이면 `k ≤ e`인 모든 자리에서 올림수 = 0. -/
theorem carry_eq_zero_of_pow_dvd_left {p a b e k : ℕ} (hp : 0 < p)
    (hdvd : p ^ e ∣ a) (hk : k ≤ e) : carry p a b k = 0 := by
  unfold carry
  have hpk_dvd : p ^ k ∣ a := (Nat.pow_dvd_pow p hk).trans hdvd
  rw [Nat.mod_eq_zero_of_dvd hpk_dvd, zero_add]
  exact Nat.div_eq_of_lt (Nat.mod_lt b (pow_pos hp k))

/-- **0-올림수 잠금 (오른쪽)**: `p^e ∣ b`이면 `k ≤ e`인 모든 자리에서 올림수 = 0. -/
theorem carry_eq_zero_of_pow_dvd_right {p a b e k : ℕ} (hp : 0 < p)
    (hdvd : p ^ e ∣ b) (hk : k ≤ e) : carry p a b k = 0 := by
  rw [carry, add_comm]
  exact carry_eq_zero_of_pow_dvd_left hp hdvd hk

/-- **1-올림수 잠금 (`c = a + b`의 소인수)**:
서로소 `a, b`와 소수 `p`에 대해 `p^e ∣ a + b`이면, `1 ≤ k ≤ e`인 모든 자리에서
올림수 `carry p a b k = 1`이 강제된다. -/
theorem carry_eq_one_of_pow_dvd_add {p a b e k : ℕ} (hp : p.Prime)
    (hcop : a.Coprime b) (hdvd : p ^ e ∣ a + b) (hk1 : 1 ≤ k) (hke : k ≤ e) :
    carry p a b k = 1 := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hpk_dvd_sum : p ^ k ∣ a + b := (Nat.pow_dvd_pow p hke).trans hdvd
  have hmod_sum : (a + b) % p ^ k = 0 := Nat.mod_eq_zero_of_dvd hpk_dvd_sum
  have hnotdvd_a : ¬ p ^ k ∣ a := by
    intro hpa
    have hp_dvd_a : p ∣ a := (dvd_pow_self p (by omega : k ≠ 0)).trans hpa
    have hp_dvd_ab : p ∣ a + b := (dvd_pow_self p (by omega : k ≠ 0)).trans hpk_dvd_sum
    have hp_dvd_b : p ∣ b := (Nat.dvd_add_right hp_dvd_a).mp hp_dvd_ab
    have hp_dvd_1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_a hp_dvd_b
    exact hp.not_dvd_one hp_dvd_1
  have ha_pos : 0 < a % p ^ k := Nat.pos_of_ne_zero (fun h => hnotdvd_a (Nat.dvd_of_mod_eq_zero h))
  have hEq := carry_add_mod p a b k
  rw [hmod_sum, zero_add] at hEq
  have hle : carry p a b k ≤ 1 := carry_le_one hp.pos a b k
  have hne0 : carry p a b k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hEq
    have : a % p ^ k = 0 := (Nat.add_eq_zero.mp hEq).1
    omega
  omega

/-- **올림수 총합 하계**: `p^e ∣ a + b`이면 `e ≤ ∑_{k=1}^{e} carry p a b k`. -/
theorem le_sum_carries_of_pow_dvd_add {p a b e : ℕ} (hp : p.Prime)
    (hcop : a.Coprime b) (hdvd : p ^ e ∣ a + b) :
    e ≤ ∑ k ∈ Finset.Icc 1 e, carry p a b k := by
  have hconst : ∑ k ∈ Finset.Icc 1 e, carry p a b k = ∑ _k ∈ Finset.Icc 1 e, 1 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    exact carry_eq_one_of_pow_dvd_add hp hcop hdvd hk.1 hk.2
  rw [hconst, Finset.sum_const, Nat.card_Icc]
  simp

/-! ## 2. 경로 1 + 3 융합: 올림수-자기동형 격자 (Carry-Lock Lattice) -/

/-- 올림수-자기동형 격자: 세 결함 `D(a), D(b), D(c)`의 잠금 조건을 동시에 만족하는 정수 쌍들. -/
def CarryLattice (a b c : ℕ) : Set (ℤ × ℤ) :=
  { v | (defect a : ℤ) ∣ v.1 ∧ (defect b : ℤ) ∣ v.2 ∧ (defect c : ℤ) ∣ (v.1 + v.2) }

lemma mem_carryLattice_self {a b c : ℕ} (habc : a + b = c) :
    ((a : ℤ), (b : ℤ)) ∈ CarryLattice a b c := by
  refine ⟨Int.ofNat_dvd.mpr (defect_dvd a), Int.ofNat_dvd.mpr (defect_dvd b), ?_⟩
  have h : (a : ℤ) + (b : ℤ) = (c : ℤ) := by exact_mod_cast habc
  rw [h]
  exact Int.ofNat_dvd.mpr (defect_dvd c)

lemma coprime_triple_of_add {a b c : ℕ} (hab : a.Coprime b) (habc : a + b = c) :
    a.Coprime c ∧ b.Coprime c ∧ (a * b).Coprime c := by
  subst habc
  have hac : a.Coprime (a + b) := by simpa [Nat.coprime_self_add_right] using hab
  have hbc : b.Coprime (a + b) := by
    rw [add_comm]
    simpa [Nat.coprime_self_add_right] using hab.symm
  exact ⟨hac, hbc, hac.mul_left hbc⟩

/-- **핵심 나누어떨어짐 정리**: 격자 원소 `(x, y) ∈ CarryLattice a b c`의 론스키안 `a*y - b*x`는
반드시 전체 멱영 결함 `D(abc) = |InvAut(abc)|`로 나누어떨어진다 (놓치는 결함 0!). -/
theorem defect_abc_dvd_wronskian {a b c : ℕ} (hab : a.Coprime b) (habc : a + b = c)
    {x y : ℤ} (hxy : (x, y) ∈ CarryLattice a b c) :
    (defect (a * b * c) : ℤ) ∣ ((a : ℤ) * y - (b : ℤ) * x) := by
  rcases hxy with ⟨hxa, hyb, hxyc⟩
  rcases coprime_triple_of_add hab habc with ⟨hac, hbc, hab_c⟩
  have hDabc : defect (a * b * c) = defect a * defect b * defect c := by
    rw [defect_mul_of_coprime hab_c, defect_mul_of_coprime hab]
  rw [hDabc]
  push_cast
  have hd_a : (defect a : ℤ) ∣ ((a : ℤ) * y - (b : ℤ) * x) :=
    dvd_sub (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (defect_dvd a)) y)
      (dvd_mul_of_dvd_right hxa (b : ℤ))
  have hd_b : (defect b : ℤ) ∣ ((a : ℤ) * y - (b : ℤ) * x) :=
    dvd_sub (dvd_mul_of_dvd_right hyb (a : ℤ))
      (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (defect_dvd b)) x)
  have hd_c : (defect c : ℤ) ∣ ((a : ℤ) * y - (b : ℤ) * x) := by
    have hrew : (a : ℤ) * y - (b : ℤ) * x = (a : ℤ) * (x + y) - (c : ℤ) * x := by
      have hc : (a : ℤ) + (b : ℤ) = (c : ℤ) := by exact_mod_cast habc
      rw [← hc]
      ring
    rw [hrew]
    exact dvd_sub (dvd_mul_of_dvd_right hxyc (a : ℤ))
      (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (defect_dvd c)) x)
  have hcop_ab : IsCoprime (defect a : ℤ) (defect b : ℤ) :=
    (coprime_defect hab).isCoprime
  have hcop_abc : IsCoprime ((defect a : ℤ) * (defect b : ℤ)) (defect c : ℤ) := by
    exact ((coprime_defect hac).isCoprime).mul_left ((coprime_defect hbc).isCoprime)
  exact hcop_abc.mul_dvd (hcop_ab.mul_dvd hd_a hd_b) hd_c

/-- **격자 기울기-거리 하계**: 비공선 `(x, y) ∈ CarryLattice a b c`에 대해
`c / rad(abc) ≤ |y / b - x / a|`. -/
theorem carryLattice_slope_lower_bound {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (habc : a + b = c)
    {x y : ℤ} (hxy : (x, y) ∈ CarryLattice a b c) (hnc : (a : ℤ) * y ≠ (b : ℤ) * x) :
    (c : ℝ) / (rad (a * b * c) : ℝ) ≤ |(y : ℝ) / (b : ℝ) - (x : ℝ) / (a : ℝ)| := by
  have hWne : (a : ℤ) * y - (b : ℤ) * x ≠ 0 := sub_ne_zero.mpr hnc
  have hdvd := defect_abc_dvd_wronskian hab habc hxy
  have hbound : a * b * c ≤ ((a : ℤ) * y - (b : ℤ) * x).natAbs * rad (a * b * c) :=
    master_injection_exact hWne hdvd
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have habR : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos haR hbR
  have hRR : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hboundR : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤
      |(a : ℝ) * (y : ℝ) - (b : ℝ) * (x : ℝ)| * (rad (a * b * c) : ℝ) := by
    have h1 : ((a * b * c : ℕ) : ℝ) ≤
        ((((a : ℤ) * y - (b : ℤ) * x).natAbs * rad (a * b * c) : ℕ) : ℝ) := by
      exact_mod_cast hbound
    have h2 : ((((a : ℤ) * y - (b : ℤ) * x).natAbs : ℕ) : ℝ) =
        |(a : ℝ) * (y : ℝ) - (b : ℝ) * (x : ℝ)| := by
      have hcast : ((((a : ℤ) * y - (b : ℤ) * x).natAbs : ℤ) : ℝ) =
          |(((a : ℤ) * y - (b : ℤ) * x : ℤ) : ℝ)| := by
        rw [Int.natCast_natAbs, Int.cast_abs]
      simpa using hcast
    push_cast at h1
    rw [h2] at h1
    exact h1
  have hdiff : |(y : ℝ) / (b : ℝ) - (x : ℝ) / (a : ℝ)| =
      |(a : ℝ) * (y : ℝ) - (b : ℝ) * (x : ℝ)| / ((a : ℝ) * (b : ℝ)) := by
    have hsub : (y : ℝ) / (b : ℝ) - (x : ℝ) / (a : ℝ) =
        ((a : ℝ) * (y : ℝ) - (b : ℝ) * (x : ℝ)) / ((a : ℝ) * (b : ℝ)) := by
      field_simp
    rw [hsub, abs_div, abs_of_pos habR]
  rw [hdiff, div_le_div_iff₀ hRR habR]
  linarith

/-- **정확 증인 존재 정리 (등호 달성)**:
베주 항등식 `rad(a) * v - rad(b) * u = D(c)`로부터
`a * y₀ - b * x₀ = D(abc)`를 만족하는 격자 원소 `(x₀, y₀) ∈ CarryLattice a b c`를
명시적으로 구성할 수 있다. -/
theorem exists_exact_carryLattice_witness {a b c : ℕ} (hab : a.Coprime b) (habc : a + b = c) :
    ∃ x₀ y₀ : ℤ, (x₀, y₀) ∈ CarryLattice a b c ∧
      (a : ℤ) * y₀ - (b : ℤ) * x₀ = (defect (a * b * c) : ℤ) := by
  rcases coprime_triple_of_add hab habc with ⟨hac, hbc, hab_c⟩
  have hcop_r : IsCoprime (rad a : ℤ) (rad b : ℤ) := (coprime_rad hab).isCoprime
  rcases hcop_r with ⟨v1, u1, huv⟩
  -- rad a * v1 + rad b * u1 = 1  ⇒  rad a * (v1 * Dc) - rad b * (-u1 * Dc) = Dc
  set v : ℤ := v1 * (defect c : ℤ)
  set u : ℤ := -(u1 * (defect c : ℤ))
  have hbez : (rad a : ℤ) * v - (rad b : ℤ) * u = (defect c : ℤ) := by
    dsimp [v, u]
    calc
      (rad a : ℤ) * (v1 * (defect c : ℤ)) - (rad b : ℤ) * -(u1 * (defect c : ℤ))
          = (v1 * (rad a : ℤ) + u1 * (rad b : ℤ)) * (defect c : ℤ) := by ring
      _ = 1 * (defect c : ℤ) := by rw [huv]
      _ = (defect c : ℤ) := one_mul _
  set x₀ : ℤ := (defect a : ℤ) * u
  set y₀ : ℤ := (defect b : ℤ) * v
  have hDabc : (defect (a * b * c) : ℤ) = (defect a : ℤ) * (defect b : ℤ) * (defect c : ℤ) := by
    have h := defect_mul_of_coprime hab_c
    rw [defect_mul_of_coprime hab] at h
    exact_mod_cast h
  have hW : (a : ℤ) * y₀ - (b : ℤ) * x₀ = (defect (a * b * c) : ℤ) := by
    have ha_eq : (a : ℤ) = (defect a : ℤ) * (rad a : ℤ) := by
      exact_mod_cast (defect_mul_rad a).symm
    have hb_eq : (b : ℤ) = (defect b : ℤ) * (rad b : ℤ) := by
      exact_mod_cast (defect_mul_rad b).symm
    rw [hDabc, ha_eq, hb_eq]
    dsimp [x₀, y₀]
    calc
      (defect a : ℤ) * (rad a : ℤ) * ((defect b : ℤ) * v) -
          (defect b : ℤ) * (rad b : ℤ) * ((defect a : ℤ) * u)
          = (defect a : ℤ) * (defect b : ℤ) * ((rad a : ℤ) * v - (rad b : ℤ) * u) := by ring
      _ = (defect a : ℤ) * (defect b : ℤ) * (defect c : ℤ) := by rw [hbez]
  refine ⟨x₀, y₀, ⟨⟨u, rfl⟩, ⟨v, rfl⟩, ?_⟩, hW⟩
  -- 이제 D(c) ∣ (x₀ + y₀) 를 증명: a * (x₀ + y₀) = (a * y₀ - b * x₀) + c * x₀
  have hkey : (a : ℤ) * (x₀ + y₀) = (defect (a * b * c) : ℤ) + (c : ℤ) * x₀ := by
    have hc : (a : ℤ) + (b : ℤ) = (c : ℤ) := by exact_mod_cast habc
    rw [← hW, ← hc]
    ring
  have hdvd_prod : (defect c : ℤ) ∣ (a : ℤ) * (x₀ + y₀) := by
    rw [hkey]
    refine dvd_add ?_ (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (defect_dvd c)) x₀)
    rw [hDabc]
    exact dvd_mul_left (defect c : ℤ) ((defect a : ℤ) * (defect b : ℤ))
  have hcop_a_Dc : IsCoprime (defect c : ℤ) (a : ℤ) :=
    ((hac.coprime_dvd_right (defect_dvd c)).symm).isCoprime
  exact hcop_a_Dc.dvd_of_dvd_mul_left hdvd_prod

/-- **정리 5 (경로 1 + 3 핵심 동치 정리 — abc ⟺ 격자 내 짧은 비공선 벡터 존재)**:
서로소인 양의 정수 `a + b = c`에 대해
`c < K * rad(abc)^(1 + ε)` 는 정확히
`CarryLattice a b c` 안에 `|y / b - x / a| < K * rad(abc)^ε` 인 비공선 `(x, y)` 가
존재한다는 명제와 동치이다. -/
theorem abc_iff_carryLattice_short_vector {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b) (habc : a + b = c) (K ε : ℝ) :
    (c : ℝ) < K * ((rad (a * b * c) : ℝ) ^ (1 + ε)) ↔
      ∃ x y : ℤ, (x, y) ∈ CarryLattice a b c ∧ (a : ℤ) * y ≠ (b : ℤ) * x ∧
        |(y : ℝ) / (b : ℝ) - (x : ℝ) / (a : ℝ)| < K * ((rad (a * b * c) : ℝ) ^ ε) := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have habR : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos haR hbR
  have habc_ne : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hc.ne'
  have hRR : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hrpow : (rad (a * b * c) : ℝ) ^ (1 + ε) =
      (rad (a * b * c) : ℝ) * ((rad (a * b * c) : ℝ) ^ ε) := by
    rw [Real.rpow_add hRR, Real.rpow_one]
  constructor
  · intro h
    rcases exists_exact_carryLattice_witness hab habc with ⟨x₀, y₀, hmem, hW⟩
    have hDpos : 0 < defect (a * b * c) := defect_pos habc_ne
    have hnc : (a : ℤ) * y₀ ≠ (b : ℤ) * x₀ := by
      intro heq
      rw [heq, sub_self] at hW
      have : (defect (a * b * c) : ℤ) = 0 := hW.symm
      omega
    refine ⟨x₀, y₀, hmem, hnc, ?_⟩
    have hdiff : |(y₀ : ℝ) / (b : ℝ) - (x₀ : ℝ) / (a : ℝ)| =
        (c : ℝ) / (rad (a * b * c) : ℝ) := by
      have hsub : (y₀ : ℝ) / (b : ℝ) - (x₀ : ℝ) / (a : ℝ) =
          ((a : ℝ) * (y₀ : ℝ) - (b : ℝ) * (x₀ : ℝ)) / ((a : ℝ) * (b : ℝ)) := by
        field_simp
      have hWR : (a : ℝ) * (y₀ : ℝ) - (b : ℝ) * (x₀ : ℝ) = (defect (a * b * c) : ℝ) := by
        exact_mod_cast hW
      have hDposR : (0 : ℝ) < (defect (a * b * c) : ℝ) := by exact_mod_cast hDpos
      have hdefR : (defect (a * b * c) : ℝ) * (rad (a * b * c) : ℝ) =
          (a : ℝ) * (b : ℝ) * (c : ℝ) := by
        exact_mod_cast defect_mul_rad (a * b * c)
      rw [hsub, hWR, abs_of_pos (div_pos hDposR habR)]
      rw [div_eq_div_iff habR.ne' hRR.ne']
      linarith
    rw [hdiff, div_lt_iff₀ hRR]
    rw [hrpow] at h
    linarith
  · rintro ⟨x, y, hmem, hnc, hlt⟩
    have hlow := carryLattice_slope_lower_bound ha hb hab habc hmem hnc
    have hcomb : (c : ℝ) / (rad (a * b * c) : ℝ) < K * ((rad (a * b * c) : ℝ) ^ ε) :=
      lt_of_le_of_lt hlow hlt
    rw [div_lt_iff₀ hRR] at hcomb
    rw [hrpow]
    linarith

end AbcResearch
