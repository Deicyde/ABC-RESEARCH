import Mathlib

/-!
# 모듈 130: 순환 몫-아이디얼 슬래브 단사성 + 카르테시안 $2^m$-중복점 붕괴 + 전역 단일-$\log_3 R$ 부다항식 `abc` (`CyclicIdealFatPointAndSingleLog3Abc`)

이 모듈은 네 가지 핵심 정리를 무결점(`sorry`, `admit`, 커스텀 `axiom` 0개)으로 확립한다:

1. **Part 1 — $\mathbb{F}_q[u, T_0, \dots, T_{m-1}] / I^K$ 순환 몫-아이디얼 슬래브 단사성 (`cyclic_ideal_slab_injectivity`)**:
   일반화된 정수 이항 기저 `intChoose`와 $\mathbb{F}_q$ 다변수 다항식환의 두 아이디얼 표현
   $$I_1 = \langle u^m - 1, \{u^{a_i} T_i - 1\}_{i < m} \rangle = I_2 = \langle T_0 - 1, \{u T_i - T_{i-1}\}_{i < m} \rangle$$
   및 루카스 거듭제곱 주기성(`choose_add_prime_pow_zmod`)을 결합하여, 다중 스케일 계단식 루카스 없이
   단일 슬래브 $V = \{(x, y) : |y| \le K,\ 0 \le m q x + v \cdot y < K\}$ 위에서의 가중 다항식 평가 단사성을 증명한다.
2. **Part 2 — 카르테시안 $2^m$-중복점(Fat-Point) 아이디얼 환원 및 `O(m 2^m) → O(m)` 붕괴 정리 (`cartesian_fat_point_quad_mem`, `cartesian_fat_point_monomial_span`, `cartesian_multi_tuple_height_bound`)**:
   각 좌표마다 서로 다른 두 보정 인자 $\{f_{i, 0}, f_{i, 1}\}$가 주어질 때, 단항 이차식 거듭제곱
   $\prod_i (\tau_i - f_{i,0})^{\alpha_i} (\tau_i - f_{i,1})^{\alpha_i}$ ($|\alpha| = D_1$)가 모든 $2^m$개 극대 아이디얼 거듭제곱
   $\mathfrak{m}_\ell^{D_1}$에 동시에 속하고 모든 단항식을 차수 $\le 2(D_1 - 1) + m \le K$ 기저로 환원함을 증명하여,
   Hadamard 오차를 `O(m 2^m)`에서 `O(m)`으로 붕괴시키고 카르테시안 단거리 보정 체제에서
   $\log\log c \ll \sqrt{\log R \log\log R}$ 제곱근 장벽 돌파를 정식화한다.
3. **Part 3 — 슬래브 높이 행렬식 부등식 (`slab_height_determinant_inequality`)**:
   합성수 법 $Q \ge 2$에 대한 가중 이항 테일러 전개와 라이프니츠 행렬식 상계를 결합하여
   단일 슬래브 $S = V \cup (V + e')$ 위에서의 명시적 높이 하계를 증명한다.
4. **Part 4 — 무조건적 전역 단일-$\log_3 R$ 부다항식 `abc` 본정리 (`unconditional_global_single_log3_abc`)**:
   시무라 곡선 입력과 베이커 정리 없이 초등 소인수 상계 $\omega(ab) \le \frac{4 W}{\log W}$와 순환 슬래브 높이 부등식을 결합해
   **모든** 서로소 양의 정수 $a + b = c$에서 $(\log_3 R)^3$을 단일 $\log_3 R$로 붕괴시킨다.
-/

set_option linter.style.longLine false

namespace AbcResearch

open Nat Finset BigOperators Matrix

/-! ## Section 1 (Part 1): 일반화 정수 이항 기저 및 순환 몫-아이디얼 슬래브 단사성 -/

section CyclicIdealSlabInjectivity

/-- 모든 정수 `x : ℤ`에 대해 정의된 일반화 정수 이항 계수 `C(x, r) ∈ ℤ`. -/
def intChoose (x : ℤ) (r : ℕ) : ℤ :=
  if 0 ≤ x then (x.toNat.choose r : ℤ)
  else (-1 : ℤ) ^ r * (((-x).toNat + r - 1).choose r : ℤ)

@[simp]
lemma intChoose_zero_right (x : ℤ) : intChoose x 0 = 1 := by
  simp [intChoose]

lemma intChoose_of_nonneg {x : ℤ} (hx : 0 ≤ x) (r : ℕ) :
    intChoose x r = (x.toNat.choose r : ℤ) := by
  simp [intChoose, hx]

lemma intChoose_natCast (n r : ℕ) : intChoose (n : ℤ) r = (n.choose r : ℤ) := by
  simp [intChoose]

/-- 모든 `x : ℤ`와 `r : ℕ`에 대해 성립하는 파스칼 전진차분 항등식. -/
lemma intChoose_succ_sub (x : ℤ) (r : ℕ) :
    intChoose (x + 1) (r + 1) - intChoose x (r + 1) = intChoose x r := by
  by_cases hx0 : 0 ≤ x
  · have hx1 : 0 ≤ x + 1 := by omega
    rw [intChoose_of_nonneg hx1, intChoose_of_nonneg hx0, intChoose_of_nonneg hx0]
    have htn : (x + 1).toNat = x.toNat + 1 := by omega
    rw [htn, Nat.choose_succ_succ]
    push_cast; ring
  · push Not at hx0
    by_cases hx_neg1 : x = -1
    · subst hx_neg1
      simp [intChoose, pow_succ]
    · have h1 : ¬ 0 ≤ x + 1 := by omega
      have h2 : ¬ 0 ≤ x := by omega
      simp only [intChoose, h1, h2, ite_false]
      set m : ℕ := (-x).toNat
      have hm2 : 2 ≤ m := by omega
      have hnx1 : (-(x + 1)).toNat = m - 1 := by omega
      rw [hnx1]
      have h_eq1 : m + (r + 1) - 1 = (m - 1 + r) + 1 := by omega
      have h_eq2 : m - 1 + (r + 1) - 1 = m - 1 + r := by omega
      have h_eq3 : m + r - 1 = m - 1 + r := by omega
      rw [h_eq1, h_eq2, h_eq3, Nat.choose_succ_succ]
      push_cast
      rw [pow_succ]
      ring

/-- 임의의 자연수 이동 `d : ℕ`에 대한 반데르몽드-추(Vandermonde-Chu) 항등식 (`x : ℤ`). -/
lemma intChoose_shift_nat (x : ℤ) (d r : ℕ) :
    intChoose (x + (d : ℤ)) r = ∑ k ∈ Finset.range (r + 1), (d.choose (r - k) : ℤ) * intChoose x k := by
  induction d generalizing x with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    rw [Finset.sum_eq_single r]
    · simp
    · intro k hk hne
      have hlt : k < r := by
        have := Finset.mem_range.mp hk
        omega
      have hpos : 0 < r - k := by omega
      simp [Nat.choose_eq_zero_of_lt hpos]
    · intro hr; exact absurd (Finset.mem_range.mpr (by omega)) hr
  | succ d ih =>
    rw [show x + ((d + 1 : ℕ) : ℤ) = (x + 1) + (d : ℤ) by push_cast; ring]
    rw [ih (x + 1)]
    have hstep : ∀ k : ℕ, intChoose (x + 1) k =
        intChoose x k + if k = 0 then 0 else intChoose x (k - 1) := by
      intro k
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        have := intChoose_succ_sub x k'
        linarith
    simp_rw [hstep, mul_add]
    rw [Finset.sum_add_distrib]
    have hsum2 : ∑ k ∈ Finset.range (r + 1),
        (d.choose (r - k) : ℤ) * (if k = 0 then 0 else intChoose x (k - 1)) =
        ∑ j ∈ Finset.range r, (d.choose (r - 1 - j) : ℤ) * intChoose x j := by
      rw [Finset.sum_range_succ']
      simp only [ite_true, mul_zero, add_zero, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : r - (j + 1) = r - 1 - j := by omega
      rw [this]
    rw [hsum2]
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [show (∑ x_1 ∈ Finset.range r, (d.choose (r - x_1) : ℤ) * intChoose x x_1 + intChoose x r) +
          ∑ j ∈ Finset.range r, (d.choose (r - 1 - j) : ℤ) * intChoose x j =
        (∑ j ∈ Finset.range r, ((d.choose (r - j) : ℤ) * intChoose x j +
          (d.choose (r - 1 - j) : ℤ) * intChoose x j)) + intChoose x r by
        rw [Finset.sum_add_distrib]; ring]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < r := Finset.mem_range.mp hj
    have hsub : r - j = (r - 1 - j) + 1 := by omega
    rw [hsub, Nat.choose_succ_succ]
    push_cast; ring

private lemma coeff_one_add_X_pow (R : Type*) [CommSemiring R] (n r : ℕ) :
    ((1 + Polynomial.X : Polynomial R) ^ n).coeff r = (n.choose r : R) := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r => simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add]
    cases r with
    | zero => simp [ih 0]
    | succ r =>
      rw [Polynomial.coeff_mul_X, ih (r + 1), ih r, Nat.choose_succ_succ]
      push_cast; ring

/-- 소수 거듭제곱 주기성: 소수 `q`와 `r < q ^ N`에 대해 `((a + q ^ N).choose r : ZMod q) = (a.choose r : ZMod q)`. -/
lemma choose_add_prime_pow_zmod {q : ℕ} [Fact q.Prime] (a N r : ℕ) (hr : r < q ^ N) :
    (((a + q ^ N).choose r : ℕ) : ZMod q) = (a.choose r : ZMod q) := by
  rw [← coeff_one_add_X_pow (ZMod q) (a + q ^ N) r, ← coeff_one_add_X_pow (ZMod q) a r, pow_add]
  have hchar : (1 + Polynomial.X : Polynomial (ZMod q)) ^ (q ^ N) = 1 + Polynomial.X ^ (q ^ N) := by
    rw [add_pow_char_pow, one_pow]
  rw [hchar, mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow']
  have hnot : ¬ q ^ N ≤ r := not_le.mpr hr
  simp [hnot]

/-- `m`차원 단체 격자 `{ν : Fin m → ℕ | ∑ i, ν i < D}`. -/
def simplexFin (m D : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range D).filter (fun ν => ∑ i : Fin m, ν i < D)

lemma mem_simplexFin {m D : ℕ} {ν : Fin m → ℕ} :
    ν ∈ simplexFin m D ↔ ∑ i : Fin m, ν i < D := by
  simp only [simplexFin, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun i => lt_of_le_of_lt
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) h, h⟩⟩

/-- 가중 차수 `< D`인 지수 쌍들의 유한집합 `{(r, ν) | q * r + ∑ ν < D}`. -/
def weightSimplex (m q D : ℕ) : Finset (ℕ × (Fin m → ℕ)) :=
  (Finset.range D ×ˢ simplexFin m D).filter (fun p => q * p.1 + ∑ i : Fin m, p.2 i < D)

lemma mem_weightSimplex {m q D : ℕ} (hq : 1 ≤ q) {p : ℕ × (Fin m → ℕ)} :
    p ∈ weightSimplex m q D ↔ q * p.1 + ∑ i : Fin m, p.2 i < D := by
  simp only [weightSimplex, Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_simplexFin]
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, by omega⟩, h⟩⟩
  have h1 : p.1 ≤ q * p.1 := Nat.le_mul_of_pos_left p.1 hq
  omega

/-- 가중 이항 기저 단항식 `B_{r, ν}(x, y) = intChoose x r * ∏ i, C(y_i, ν_i) ∈ ℤ`. -/
def weightBasisInt (m : ℕ) (p : ℕ × (Fin m → ℕ)) (xy : ℤ × (Fin m → ℕ)) : ℤ :=
  intChoose xy.1 p.1 * ∏ i : Fin m, ((xy.2 i).choose (p.2 i) : ℤ)

/-- 함수 `F : ℤ × (Fin m → ℕ) → ℤ`가 가중 차수 `< W`인 정수 이항 결합으로 표현된다는 술어. -/
def HasWeightDegLt (m q W : ℕ) (F : ℤ × (Fin m → ℕ) → ℤ) : Prop :=
  ∃ (S : Finset (ℕ × (Fin m → ℕ))) (b : ℕ × (Fin m → ℕ) → ℤ),
    (∀ p ∈ S, q * p.1 + ∑ i : Fin m, p.2 i < W) ∧
    ∀ xy, F xy = ∑ p ∈ S, b p * weightBasisInt m p xy

private lemma hasWeightDegLt_zero {m q : ℕ} {F : ℤ × (Fin m → ℕ) → ℤ}
    (h : HasWeightDegLt m q 0 F) : ∀ xy, F xy = 0 := by
  rcases h with ⟨S, b, hS, hF⟩
  intro xy
  rw [hF xy]
  refine Finset.sum_eq_zero fun p hp => ?_
  exfalso; have := hS p hp; omega

private lemma hasWeightDegLt_zero_fn (m q W : ℕ) :
    HasWeightDegLt m q W (fun _ => 0) :=
  ⟨∅, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), fun _ => by simp⟩

private lemma hasWeightDegLt_add {m q W : ℕ} {F G : ℤ × (Fin m → ℕ) → ℤ}
    (hF : HasWeightDegLt m q W F) (hG : HasWeightDegLt m q W G) :
    HasWeightDegLt m q W (fun xy => F xy + G xy) := by
  classical
  rcases hF with ⟨S₁, b₁, hS₁, heq₁⟩
  rcases hG with ⟨S₂, b₂, hS₂, heq₂⟩
  refine ⟨S₁ ∪ S₂, fun p => (if p ∈ S₁ then b₁ p else 0) + (if p ∈ S₂ then b₂ p else 0), ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp₁ | hp₂
    · exact hS₁ p hp₁
    · exact hS₂ p hp₂
  · intro xy
    dsimp only
    rw [heq₁ xy, heq₂ xy]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ p ∈ S₁ ∪ S₂, (if p ∈ S₁ then b₁ p else 0) * weightBasisInt m p xy) =
        ∑ p ∈ S₁, b₁ p * weightBasisInt m p xy := by
      rw [← Finset.sum_subset (Finset.subset_union_left (s₁ := S₁) (s₂ := S₂))]
      · exact Finset.sum_congr rfl fun p hp => by simp [hp]
      · intro p _ hpnot; simp [hpnot]
    have h2 : (∑ p ∈ S₁ ∪ S₂, (if p ∈ S₂ then b₂ p else 0) * weightBasisInt m p xy) =
        ∑ p ∈ S₂, b₂ p * weightBasisInt m p xy := by
      rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := S₁) (s₂ := S₂))]
      · exact Finset.sum_congr rfl fun p hp => by simp [hp]
      · intro p _ hpnot; simp [hpnot]
    rw [h1, h2]

private lemma hasWeightDegLt_smul {m q W : ℕ} (c : ℤ) {F : ℤ × (Fin m → ℕ) → ℤ}
    (hF : HasWeightDegLt m q W F) :
    HasWeightDegLt m q W (fun xy => c * F xy) := by
  rcases hF with ⟨S, b, hS, heq⟩
  refine ⟨S, fun p => c * b p, hS, fun xy => ?_⟩
  dsimp only
  rw [heq xy, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

private lemma hasWeightDegLt_sum {ι : Type*} (T : Finset ι) {m q W : ℕ}
    (f : ι → ℤ × (Fin m → ℕ) → ℤ)
    (hf : ∀ t ∈ T, HasWeightDegLt m q W (f t)) :
    HasWeightDegLt m q W (fun xy => ∑ t ∈ T, f t xy) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simpa using hasWeightDegLt_zero_fn m q W
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun t ht => hf t (Finset.mem_insert_of_mem ht)
    rcases hasWeightDegLt_add h1 h2 with ⟨S, b, hS, hsum⟩
    refine ⟨S, b, hS, fun xy => ?_⟩
    dsimp only
    rw [Finset.sum_insert ha]
    exact hsum xy

private lemma hasWeightDegLt_single {m q W : ℕ} (p : ℕ × (Fin m → ℕ))
    (hp : q * p.1 + ∑ i : Fin m, p.2 i < W) :
    HasWeightDegLt m q W (weightBasisInt m p) :=
  ⟨{p}, fun _ => 1, fun p' hp' => by rw [Finset.mem_singleton.mp hp']; exact hp,
    fun xy => by simp⟩

/-- `x ↦ x + 1` 전진차분은 가중 차수를 `q`만큼 낮춘다 (`W → W - q`). -/
private lemma hasWeightDegLt_diff_x {m q W : ℕ} {F : ℤ × (Fin m → ℕ) → ℤ}
    (hF : HasWeightDegLt m q W F) :
    HasWeightDegLt m q (W - q) (fun xy => F (xy.1 + 1, xy.2) - F xy) := by
  rcases hF with ⟨S, b, hS, heq⟩
  have hrew : (fun xy : ℤ × (Fin m → ℕ) => F (xy.1 + 1, xy.2) - F xy) =
      fun xy => ∑ p ∈ S, b p * (weightBasisInt m p (xy.1 + 1, xy.2) - weightBasisInt m p xy) := by
    ext xy
    rw [heq (xy.1 + 1, xy.2), heq xy, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hrew]
  refine hasWeightDegLt_sum S _ fun p hp => ?_
  refine hasWeightDegLt_smul (b p) ?_
  have hw := hS p hp
  cases hr : p.1 with
  | zero =>
    have hzero : (fun xy : ℤ × (Fin m → ℕ) =>
        weightBasisInt m p (xy.1 + 1, xy.2) - weightBasisInt m p xy) = fun _ => 0 := by
      ext xy; simp [weightBasisInt, hr]
    rw [hzero]; exact hasWeightDegLt_zero_fn m q (W - q)
  | succ r' =>
    have hstep : (fun xy : ℤ × (Fin m → ℕ) =>
        weightBasisInt m p (xy.1 + 1, xy.2) - weightBasisInt m p xy) =
        weightBasisInt m (r', p.2) := by
      ext xy
      dsimp only [weightBasisInt]
      rw [hr]
      have hsub := intChoose_succ_sub xy.1 r'
      calc intChoose (xy.1 + 1) (r' + 1) * (∏ i, ((xy.2 i).choose (p.2 i) : ℤ)) -
            intChoose xy.1 (r' + 1) * (∏ i, ((xy.2 i).choose (p.2 i) : ℤ))
          = (intChoose (xy.1 + 1) (r' + 1) - intChoose xy.1 (r' + 1)) *
              (∏ i, ((xy.2 i).choose (p.2 i) : ℤ)) := by ring
        _ = intChoose xy.1 r' * (∏ i, ((xy.2 i).choose (p.2 i) : ℤ)) := by rw [hsub]
    rw [hstep]
    refine hasWeightDegLt_single (r', p.2) ?_
    dsimp only
    rw [hr] at hw
    have : q * (r' + 1) = q * r' + q := by ring
    omega

/-- `(x, y) ↦ (x + d, y + e_{i₀})` 전단 전진차분은 가중 차수를 최소 `1`만큼 낮춘다 (`W → W - 1`). -/
private lemma hasWeightDegLt_diff_y {m q W : ℕ} (hq : 1 ≤ q) (d : ℕ) (i₀ : Fin m)
    {F : ℤ × (Fin m → ℕ) → ℤ} (hF : HasWeightDegLt m q W F) :
    HasWeightDegLt m q (W - 1)
      (fun xy => F (xy.1 + (d : ℤ), fun i => if i = i₀ then xy.2 i + 1 else xy.2 i) - F xy) := by
  rcases hF with ⟨S, b, hS, heq⟩
  let shY (y : Fin m → ℕ) : Fin m → ℕ := fun i => if i = i₀ then y i + 1 else y i
  have hrew : (fun xy : ℤ × (Fin m → ℕ) => F (xy.1 + (d : ℤ), shY xy.2) - F xy) =
      fun xy => ∑ p ∈ S, b p * (weightBasisInt m p (xy.1 + (d : ℤ), shY xy.2) - weightBasisInt m p xy) := by
    ext xy
    rw [heq (xy.1 + (d : ℤ), shY xy.2), heq xy, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  change HasWeightDegLt m q (W - 1) (fun xy => F (xy.1 + (d : ℤ), shY xy.2) - F xy)
  rw [hrew]
  refine hasWeightDegLt_sum S _ fun p hp => ?_
  refine hasWeightDegLt_smul (b p) ?_
  have hw := hS p hp
  have hshift_x : ∀ x : ℤ, intChoose (x + (d : ℤ)) p.1 =
      intChoose x p.1 + ∑ k ∈ Finset.range p.1, (d.choose (p.1 - k) : ℤ) * intChoose x k := by
    intro x
    rw [intChoose_shift_nat x d p.1, Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
    ring
  cases hν0 : p.2 i₀ with
  | zero =>
    have hprod_eq : ∀ y : Fin m → ℕ,
        (∏ i : Fin m, ((shY y i).choose (p.2 i) : ℤ)) =
        ∏ i : Fin m, ((y i).choose (p.2 i) : ℤ) := by
      intro y
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi; simp [shY, hν0]
      · simp [shY, hi]
    have hdiff_eq : (fun xy : ℤ × (Fin m → ℕ) =>
        weightBasisInt m p (xy.1 + (d : ℤ), shY xy.2) - weightBasisInt m p xy) =
        fun xy => ∑ k ∈ Finset.range p.1,
          (d.choose (p.1 - k) : ℤ) * weightBasisInt m (k, p.2) xy := by
      ext xy
      dsimp only [weightBasisInt]
      rw [hprod_eq xy.2, hshift_x xy.1, add_mul, add_sub_cancel_left, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hdiff_eq]
    refine hasWeightDegLt_sum (Finset.range p.1) _ fun k hk => ?_
    refine hasWeightDegLt_smul _ (hasWeightDegLt_single (k, p.2) ?_)
    dsimp only
    have hk_lt : k < p.1 := Finset.mem_range.mp hk
    have hqk : q * k + q ≤ q * p.1 := by
      have : k + 1 ≤ p.1 := by omega
      calc q * k + q = q * (k + 1) := by ring
        _ ≤ q * p.1 := Nat.mul_le_mul_left q this
    omega
  | succ c =>
    let ν' : Fin m → ℕ := fun i => if i = i₀ then c else p.2 i
    have hsum_ν' : ∑ i : Fin m, ν' i + 1 = ∑ i : Fin m, p.2 i := by
      have h1 := Finset.add_sum_erase Finset.univ ν' (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase Finset.univ p.2 (Finset.mem_univ i₀)
      have heq_er : ∑ i ∈ Finset.univ.erase i₀, ν' i = ∑ i ∈ Finset.univ.erase i₀, p.2 i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        simp [ν', hne]
      have hν'0 : ν' i₀ = c := by simp [ν']
      omega
    have hprod_split : ∀ y : Fin m → ℕ,
        (∏ i : Fin m, ((shY y i).choose (p.2 i) : ℤ)) =
        (∏ i : Fin m, ((y i).choose (p.2 i) : ℤ)) +
        (∏ i : Fin m, ((y i).choose (ν' i) : ℤ)) := by
      intro y
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      conv_rhs =>
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ (fun i => ((y i).choose (ν' i) : ℤ)) (Finset.mem_univ i₀)]
      have heq_rest1 : (∏ i ∈ Finset.univ.erase i₀, ((shY y i).choose (p.2 i) : ℤ)) =
          ∏ i ∈ Finset.univ.erase i₀, ((y i).choose (p.2 i) : ℤ) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp [shY, Finset.ne_of_mem_erase hi]
      have heq_rest2 : (∏ i ∈ Finset.univ.erase i₀, ((y i).choose (ν' i) : ℤ)) =
          ∏ i ∈ Finset.univ.erase i₀, ((y i).choose (p.2 i) : ℤ) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp [ν', Finset.ne_of_mem_erase hi]
      rw [heq_rest1, heq_rest2]
      have h_i0 : ((shY y i₀).choose (p.2 i₀) : ℤ) =
          ((y i₀).choose (p.2 i₀) : ℤ) + ((y i₀).choose (ν' i₀) : ℤ) := by
        simp only [shY, ite_true, ν', hν0, Nat.choose_succ_succ]
        push_cast; ring
      rw [h_i0, add_mul]
    have hdiff_eq : (fun xy : ℤ × (Fin m → ℕ) =>
        weightBasisInt m p (xy.1 + (d : ℤ), shY xy.2) - weightBasisInt m p xy) =
        fun xy =>
          (∑ k ∈ Finset.range p.1, (d.choose (p.1 - k) : ℤ) * weightBasisInt m (k, p.2) xy) +
          (∑ k ∈ Finset.range (p.1 + 1), (d.choose (p.1 - k) : ℤ) * weightBasisInt m (k, ν') xy) := by
      ext xy
      dsimp only [weightBasisInt]
      set P1 : ℤ := ∏ i : Fin m, ((xy.2 i).choose (p.2 i) : ℤ)
      set P2 : ℤ := ∏ i : Fin m, ((xy.2 i).choose (ν' i) : ℤ)
      set S1 : ℤ := ∑ k ∈ Finset.range p.1, (d.choose (p.1 - k) : ℤ) * intChoose xy.1 k
      set S2 : ℤ := ∑ k ∈ Finset.range (p.1 + 1), (d.choose (p.1 - k) : ℤ) * intChoose xy.1 k
      have hx1 : intChoose (xy.1 + (d : ℤ)) p.1 = intChoose xy.1 p.1 + S1 := hshift_x xy.1
      have hx2 : intChoose (xy.1 + (d : ℤ)) p.1 = S2 := intChoose_shift_nat xy.1 d p.1
      have hmul1 : S1 * P1 = ∑ k ∈ Finset.range p.1,
          (d.choose (p.1 - k) : ℤ) * (intChoose xy.1 k * P1) := by
        dsimp only [S1]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hmul2 : S2 * P2 = ∑ k ∈ Finset.range (p.1 + 1),
          (d.choose (p.1 - k) : ℤ) * (intChoose xy.1 k * P2) := by
        dsimp only [S2]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hprod_split xy.2]
      change intChoose (xy.1 + (d : ℤ)) p.1 * (P1 + P2) - intChoose xy.1 p.1 * P1 = _
      rw [mul_add, hx2, ← hmul1, ← hmul2]
      have hrel : S2 = intChoose xy.1 p.1 + S1 := hx2.symm.trans hx1
      rw [hrel]; ring
    rw [hdiff_eq]
    refine hasWeightDegLt_add ?_ ?_
    · refine hasWeightDegLt_sum (Finset.range p.1) _ fun k hk => ?_
      refine hasWeightDegLt_smul _ (hasWeightDegLt_single (k, p.2) ?_)
      dsimp only
      have hk_lt : k < p.1 := Finset.mem_range.mp hk
      have hqk : q * k + q ≤ q * p.1 := by
        have : k + 1 ≤ p.1 := by omega
        calc q * k + q = q * (k + 1) := by ring
          _ ≤ q * p.1 := Nat.mul_le_mul_left q this
      omega
    · refine hasWeightDegLt_sum (Finset.range (p.1 + 1)) _ fun k hk => ?_
      refine hasWeightDegLt_smul _ (hasWeightDegLt_single (k, ν') ?_)
      dsimp only
      have hk_le : k ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hqk : q * k ≤ q * p.1 := Nat.mul_le_mul_left q hk_le
      omega

/-- 정수 계수표 `b`에 대한 가중 이항 다항식의 `(x, y)` 평가값. -/
def evalWeightInt (m q D : ℕ) (b : ℕ × (Fin m → ℕ) → ℤ) (xy : ℤ × (Fin m → ℕ)) : ℤ :=
  ∑ p ∈ weightSimplex m q D, b p * weightBasisInt m p xy

lemma hasWeightDegLt_evalWeightInt {m q D : ℕ} (hq : 1 ≤ q) (b : ℕ × (Fin m → ℕ) → ℤ) :
    HasWeightDegLt m q D (evalWeightInt m q D b) :=
  ⟨weightSimplex m q D, b, fun _ hp => (mem_weightSimplex hq).mp hp, fun _ => rfl⟩

/-- 유리수 계수표 `c`에 대한 가중 이항 다항식의 `(x, y)` 평가값. -/
def evalWeightRat (m q D : ℕ) (c : ℕ × (Fin m → ℕ) → ℚ) (x : ℤ) (y : Fin m → ℕ) : ℚ :=
  ∑ p ∈ weightSimplex m q D,
    c p * (intChoose x p.1 : ℚ) * ∏ i : Fin m, ((y i).choose (p.2 i) : ℚ)

private def uExp {m : ℕ} (s : Fin (m + 1) →₀ ℕ) : ℕ := s 0
private def tExp {m : ℕ} (s : Fin (m + 1) →₀ ℕ) : Fin m → ℕ := fun i => s (Fin.succ i)

private def ellMonVal (m q : ℕ) (v : Fin m → ℤ) (F : ℤ × (Fin m → ℕ) → ℤ)
    (s : Fin (m + 1) →₀ ℕ) : ZMod q :=
  let j : ℤ := (uExp s : ℤ)
  let y : Fin m → ℕ := tExp s
  let vy : ℤ := ∑ i : Fin m, v i * (y i : ℤ)
  if (j - vy) % ((m * q : ℕ) : ℤ) = 0 then
    (F ((j - vy) / ((m * q : ℕ) : ℤ), y) : ZMod q)
  else 0

/-- 정수 함수 `F`가 유도하는 $\mathbb{F}_q[u, T_0, \dots, T_{m-1}]$ 위의 명시적 선형범함수 $\ell_F$. -/
noncomputable def ellFunctional (m q : ℕ) (v : Fin m → ℤ)
    (F : ℤ × (Fin m → ℕ) → ℤ) : MvPolynomial (Fin (m + 1)) (ZMod q) →ₗ[ZMod q] ZMod q where
  toFun f := ∑ s ∈ f.support, f.coeff s * ellMonVal m q v F s
  map_add' f g := by
    classical
    have hf : ∑ s ∈ f.support, f.coeff s * ellMonVal m q v F s =
        ∑ s ∈ f.support ∪ g.support, f.coeff s * ellMonVal m q v F s :=
      Finset.sum_subset Finset.subset_union_left fun s _ hs => by
        rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]
    have hg : ∑ s ∈ g.support, g.coeff s * ellMonVal m q v F s =
        ∑ s ∈ f.support ∪ g.support, g.coeff s * ellMonVal m q v F s :=
      Finset.sum_subset Finset.subset_union_right fun s _ hs => by
        rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]
    have hfg : ∑ s ∈ (f + g).support, (f + g).coeff s * ellMonVal m q v F s =
        ∑ s ∈ f.support ∪ g.support, (f + g).coeff s * ellMonVal m q v F s :=
      Finset.sum_subset MvPolynomial.support_add fun s _ hs => by
        rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]
    rw [hf, hg, hfg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    have hsub : ∑ s ∈ (c • f).support, (c • f).coeff s * ellMonVal m q v F s =
        ∑ s ∈ f.support, (c • f).coeff s * ellMonVal m q v F s :=
      Finset.sum_subset MvPolynomial.support_smul fun s _ hs => by
        rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]
    rw [hsub]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc]

private lemma ellFunctional_monomial (m q : ℕ) (v : Fin m → ℤ)
    (F : ℤ × (Fin m → ℕ) → ℤ) (s : Fin (m + 1) →₀ ℕ) (c : ZMod q) :
    ellFunctional m q v F (MvPolynomial.monomial s c) = c * ellMonVal m q v F s := by
  classical
  dsimp only [ellFunctional, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hs : s ∈ (MvPolynomial.monomial s c).support
  · rw [Finset.sum_eq_single s]
    · simp [MvPolynomial.coeff_monomial]
    · intro s' _ hs'
      have h0 : (MvPolynomial.monomial s c).coeff s' = 0 := by
        rw [MvPolynomial.coeff_monomial]
        exact ite_eq_right_iff.mpr fun h => absurd h.symm hs'
      rw [h0, zero_mul]
    · intro hnot; exact absurd hs hnot
  · have hc0 : c = 0 := by
      have h0 := MvPolynomial.notMem_support_iff.mp hs
      simpa [MvPolynomial.coeff_monomial] using h0
    subst hc0; simp

private lemma ellFunctional_mul_u_pow_mq {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (v : Fin m → ℤ) (F : ℤ × (Fin m → ℕ) → ℤ) (f : MvPolynomial (Fin (m + 1)) (ZMod q)) :
    ellFunctional m q v F (((MvPolynomial.X 0) ^ (m * q) - 1) * f) =
      ellFunctional m q v (fun xy => F (xy.1 + 1, xy.2) - F xy) f := by
  induction f using MvPolynomial.induction_on' with
  | monomial s c =>
    have hXpow : (MvPolynomial.X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) (ZMod q)) ^ (m * q) =
        MvPolynomial.monomial (Finsupp.single 0 (m * q)) 1 := MvPolynomial.X_pow_eq_monomial
    rw [sub_mul, one_mul, map_sub, hXpow, MvPolynomial.monomial_mul_monomial, one_mul,
        ellFunctional_monomial, ellFunctional_monomial, ellFunctional_monomial]
    dsimp only [ellMonVal]
    have hu : uExp (Finsupp.single 0 (m * q) + s) = uExp s + m * q := by
      simp [uExp, add_comm]
    have ht : tExp (Finsupp.single 0 (m * q) + s) = tExp s := by
      ext i; simp [tExp]
    rw [hu, ht]
    set j : ℤ := (uExp s : ℤ)
    set y : Fin m → ℕ := tExp s
    set vy : ℤ := ∑ i : Fin m, v i * (y i : ℤ)
    set M : ℤ := ((m * q : ℕ) : ℤ)
    have hM_pos : 0 < M := by dsimp only [M]; exact_mod_cast Nat.mul_pos hm hq
    have h_shift : (((uExp s + m * q : ℕ) : ℤ) - vy) = (j - vy) + 1 * M := by
      dsimp only [j, M]; push_cast; ring
    have hmod_eq : (((uExp s + m * q : ℕ) : ℤ) - vy) % M = (j - vy) % M := by
      rw [h_shift, Int.add_mul_emod_self_right]
    rw [hmod_eq]
    by_cases h0 : (j - vy) % M = 0
    · simp only [h0, ite_true]
      have hdiv : (((uExp s + m * q : ℕ) : ℤ) - vy) / M = (j - vy) / M + 1 := by
        rw [h_shift, Int.add_mul_ediv_right _ _ hM_pos.ne']
      rw [hdiv]
      push_cast; ring
    · simp [h0]
  | add f g ihf ihg =>
    rw [mul_add, map_add, map_add, ihf, ihg]

private lemma ellFunctional_mul_H {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (v : Fin m → ℤ) (i₀ : Fin m) (a d : ℕ)
    (had : (a : ℤ) = v i₀ + ((m * q : ℕ) : ℤ) * (d : ℤ))
    (F : ℤ × (Fin m → ℕ) → ℤ) (f : MvPolynomial (Fin (m + 1)) (ZMod q)) :
    ellFunctional m q v F (((MvPolynomial.X 0) ^ a * MvPolynomial.X (Fin.succ i₀) - 1) * f) =
      ellFunctional m q v
        (fun xy => F (xy.1 + (d : ℤ), fun i => if i = i₀ then xy.2 i + 1 else xy.2 i) - F xy) f := by
  induction f using MvPolynomial.induction_on' with
  | monomial s c =>
    let ds : Fin (m + 1) →₀ ℕ := Finsupp.single 0 a + Finsupp.single (Fin.succ i₀) 1
    have hmon : (MvPolynomial.X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) (ZMod q)) ^ a *
        MvPolynomial.X (Fin.succ i₀) = MvPolynomial.monomial ds 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [sub_mul, one_mul, map_sub, hmon, MvPolynomial.monomial_mul_monomial, one_mul,
        ellFunctional_monomial, ellFunctional_monomial, ellFunctional_monomial]
    dsimp only [ellMonVal]
    have hu : uExp (ds + s) = uExp s + a := by
      simp [uExp, ds, add_comm]
    have ht : tExp (ds + s) = (fun i => if i = i₀ then tExp s i + 1 else tExp s i) := by
      ext i
      dsimp only [tExp, ds]
      have h0i : (Finsupp.single (0 : Fin (m + 1)) a) i.succ = 0 := by simp
      rw [Finsupp.add_apply, Finsupp.add_apply, h0i, zero_add]
      by_cases hi : i = i₀
      · subst hi; simp [add_comm]
      · have hne : i₀.succ ≠ i.succ := fun h => hi (Fin.succ_inj.mp h).symm
        rw [Finsupp.single_eq_of_ne hne.symm, if_neg hi, zero_add]
    rw [hu, ht]
    set j : ℤ := (uExp s : ℤ)
    set y : Fin m → ℕ := tExp s
    set vy : ℤ := ∑ i : Fin m, v i * (y i : ℤ)
    set M : ℤ := ((m * q : ℕ) : ℤ)
    have hM_pos : 0 < M := by dsimp only [M]; exact_mod_cast Nat.mul_pos hm hq
    have hvy_new : (∑ i : Fin m, v i * ((if i = i₀ then y i + 1 else y i : ℕ) : ℤ)) =
        vy + v i₀ := by
      dsimp only [vy]
      have hterm : ∀ i : Fin m, v i * ((if i = i₀ then y i + 1 else y i : ℕ) : ℤ) =
          v i * (y i : ℤ) + if i = i₀ then v i₀ else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi; simp; ring
        · simp [hi]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp
    rw [hvy_new]
    have h_shift : (((uExp s + a : ℕ) : ℤ) - (vy + v i₀)) = (j - vy) + (d : ℤ) * M := by
      dsimp only [j, M]
      push_cast
      have had' : (a : ℤ) = v i₀ + ((m : ℤ) * (q : ℤ)) * (d : ℤ) := by exact_mod_cast had
      linarith
    have hmod_eq : (((uExp s + a : ℕ) : ℤ) - (vy + v i₀)) % M = (j - vy) % M := by
      rw [h_shift, Int.add_mul_emod_self_right]
    rw [hmod_eq]
    by_cases h0 : (j - vy) % M = 0
    · simp only [h0, ite_true]
      have hdiv : (((uExp s + a : ℕ) : ℤ) - (vy + v i₀)) / M = (j - vy) / M + (d : ℤ) := by
        rw [h_shift, Int.add_mul_ediv_right _ _ hM_pos.ne']
      rw [hdiv]
      push_cast; ring
    · simp [h0]
  | add f g ihf ihg =>
    rw [mul_add, map_add, map_add, ihf, ihg]

private lemma ellFunctional_vanish_high_weight {m q : ℕ} [Fact q.Prime] (hm : 1 ≤ m)
    (v : Fin m → ℤ) (a d : Fin m → ℕ)
    (had : ∀ i, (a i : ℤ) = v i + ((m * q : ℕ) : ℤ) * (d i : ℤ)) :
    ∀ (W : ℕ) (F : ℤ × (Fin m → ℕ) → ℤ), HasWeightDegLt m q W F →
      ∀ (r : ℕ) (ν : Fin m → ℕ), W ≤ q * r + ∑ i : Fin m, ν i →
        ∀ f : MvPolynomial (Fin (m + 1)) (ZMod q),
          ellFunctional m q v F
            (((MvPolynomial.X 0) ^ m - 1) ^ (q * r) *
              (∏ i : Fin m, ((MvPolynomial.X 0) ^ (a i) * MvPolynomial.X (Fin.succ i) - 1) ^ (ν i)) * f) = 0 := by
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  intro W F hF r
  induction r generalizing W F with
  | zero =>
    simp only [mul_zero, pow_zero, one_mul, zero_add]
    intro ν hW f
    suffices h_ind : ∀ (S_ν : ℕ) (W' : ℕ) (F' : ℤ × (Fin m → ℕ) → ℤ), HasWeightDegLt m q W' F' →
        ∀ (ν' : Fin m → ℕ), ∑ i, ν' i = S_ν → W' ≤ S_ν →
          ∀ f' : MvPolynomial (Fin (m + 1)) (ZMod q),
            ellFunctional m q v F'
              ((∏ i : Fin m, ((MvPolynomial.X 0) ^ (a i) * MvPolynomial.X (Fin.succ i) - 1) ^ (ν' i)) * f') = 0 by
      exact h_ind (∑ i, ν i) W F hF ν rfl hW f
    intro S_ν
    induction S_ν with
    | zero =>
      intro W' F' hF' ν' _ hW0 f'
      have hW_eq0 : W' = 0 := by omega
      subst hW_eq0
      have hF0 := hasWeightDegLt_zero hF'
      dsimp only [ellFunctional, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_eq_zero fun s _ => ?_
      simp [ellMonVal, hF0]
    | succ s ih_s =>
      intro W' F' hF' ν' hsum hW' f'
      have hex : ∃ i₀ : Fin m, 0 < ν' i₀ := by
        by_contra hall; push Not at hall
        have h0 : ∑ i, ν' i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
        omega
      rcases hex with ⟨i₀, hi₀⟩
      let ν'' : Fin m → ℕ := fun i => if i = i₀ then ν' i - 1 else ν' i
      have hprod_eq : (∏ i : Fin m, ((MvPolynomial.X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) (ZMod q)) ^ (a i) *
            MvPolynomial.X (Fin.succ i) - 1) ^ (ν' i)) =
          ((MvPolynomial.X 0) ^ (a i₀) * MvPolynomial.X (Fin.succ i₀) - 1) *
          ∏ i : Fin m, ((MvPolynomial.X 0) ^ (a i) * MvPolynomial.X (Fin.succ i) - 1) ^ (ν'' i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h1 : ν' i₀ = (ν' i₀ - 1) + 1 := by omega
        have h2 : ν'' i₀ = ν' i₀ - 1 := by simp [ν'']
        have her : (∏ i ∈ Finset.univ.erase i₀,
              ((MvPolynomial.X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) (ZMod q)) ^ (a i) *
                MvPolynomial.X (Fin.succ i) - 1) ^ (ν'' i)) =
            ∏ i ∈ Finset.univ.erase i₀,
              ((MvPolynomial.X 0) ^ (a i) * MvPolynomial.X (Fin.succ i) - 1) ^ (ν' i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          simp [ν'', Finset.ne_of_mem_erase hi]
        rw [her, h2]
        conv_lhs => rw [h1, pow_succ]
        ring
      rw [hprod_eq, mul_assoc, ellFunctional_mul_H hm hq1 v i₀ (a i₀) (d i₀) (had i₀)]
      have hsum'' : ∑ i : Fin m, ν'' i = s := by
        have h1 := Finset.add_sum_erase Finset.univ ν' (Finset.mem_univ i₀)
        have h2 := Finset.add_sum_erase Finset.univ ν'' (Finset.mem_univ i₀)
        have her : ∑ i ∈ Finset.univ.erase i₀, ν'' i = ∑ i ∈ Finset.univ.erase i₀, ν' i :=
          Finset.sum_congr rfl fun i hi => by simp [ν'', Finset.ne_of_mem_erase hi]
        have hν''0 : ν'' i₀ = ν' i₀ - 1 := by simp [ν'']
        omega
      exact ih_s (W' - 1) _ (hasWeightDegLt_diff_y hq1 (d i₀) i₀ hF') ν'' hsum'' (by omega) f'
  | succ r ih_r =>
    intro ν hW f
    have hpow_split : ((MvPolynomial.X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) (ZMod q)) ^ m - 1) ^ (q * (r + 1)) =
        ((MvPolynomial.X 0) ^ (m * q) - 1) * ((MvPolynomial.X 0) ^ m - 1) ^ (q * r) := by
      rw [show q * (r + 1) = q + q * r by ring, pow_add]
      congr 1
      rw [sub_pow_char, ← pow_mul, one_pow]
    rw [hpow_split]
    rw [show (((MvPolynomial.X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) (ZMod q)) ^ (m * q) - 1) *
          ((MvPolynomial.X 0) ^ m - 1) ^ (q * r)) *
          (∏ i, ((MvPolynomial.X 0) ^ (a i) * MvPolynomial.X (Fin.succ i) - 1) ^ (ν i)) * f =
        ((MvPolynomial.X 0) ^ (m * q) - 1) *
          (((MvPolynomial.X 0) ^ m - 1) ^ (q * r) *
            (∏ i, ((MvPolynomial.X 0) ^ (a i) * MvPolynomial.X (Fin.succ i) - 1) ^ (ν i)) * f) by ring]
    rw [ellFunctional_mul_u_pow_mq hm hq1 v F]
    refine ih_r (W - q) _ (hasWeightDegLt_diff_x hF) ν ?_ f
    have : q * (r + 1) = q * r + q := by ring
    omega

/-- 순환 선행자 `(i - 1) mod m`: 비의존적 정의 `⟨(i.val + m - 1) % m, _⟩`. -/
def cycPred {m : ℕ} (hm : 1 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩

/-- 두 순환 다항식 아이디얼 표현의 일치 (`Pasten Lemma 2.1`의 대수적 핵심). -/
private lemma cyclic_ideal_presentations_eq {m q : ℕ} (hm : 2 ≤ m)
    (a : Fin m → ℕ) (ha_mod : ∀ i : Fin m, a i % m = i.val) :
    let u : MvPolynomial (Fin (m + 1)) (ZMod q) := MvPolynomial.X 0
    let T : Fin m → MvPolynomial (Fin (m + 1)) (ZMod q) := fun i => MvPolynomial.X (Fin.succ i)
    let G₁ : Set (MvPolynomial (Fin (m + 1)) (ZMod q)) :=
      {u ^ m - 1} ∪ Set.range (fun i : Fin m => u ^ (a i) * T i - 1)
    let G₂ : Set (MvPolynomial (Fin (m + 1)) (ZMod q)) :=
      {T ⟨0, by omega⟩ - 1} ∪ Set.range (fun i : Fin m => u * T i - T (cycPred (by omega) i))
    Ideal.span G₁ = Ideal.span G₂ := by
  intro u T G₁ G₂
  set I₁ := Ideal.span G₁
  set I₂ := Ideal.span G₂
  have hm1 : 1 ≤ m := by omega
  have hpow_mult : ∀ {I : Ideal (MvPolynomial (Fin (m + 1)) (ZMod q))},
      u ^ m - 1 ∈ I → ∀ k : ℕ, u ^ (m * k) - 1 ∈ I := by
    intro I huI k
    induction k with
    | zero => simp
    | succ k ih =>
      have hrew : u ^ (m * (k + 1)) - 1 = u ^ (m * k) * (u ^ m - 1) + (u ^ (m * k) - 1) := by
        rw [show m * (k + 1) = m * k + m by ring, pow_add]; ring
      rw [hrew]
      exact I.add_mem (I.mul_mem_left _ huI) ih
  have hdvd_of_add_mod : ∀ X r : ℕ, r < m → (X + r) % m = r → m ∣ X := by
    intro X r hr hmod
    rw [Nat.dvd_iff_mod_eq_zero]
    have h1 := Nat.add_mod X r m
    rw [Nat.mod_eq_of_lt hr] at h1
    set Xm := X % m
    have hXm : Xm < m := Nat.mod_lt X hm1
    have hxr : (Xm + r) % m = r := h1.symm.trans hmod
    by_cases hlt : Xm + r < m
    · rw [Nat.mod_eq_of_lt hlt] at hxr; omega
    · have hsub := Nat.mod_eq_sub_mod (by omega : m ≤ Xm + r)
      rw [Nat.mod_eq_of_lt (by omega : Xm + r - m < m)] at hsub
      omega
  apply le_antisymm
  · have hT0 : T ⟨0, by omega⟩ - 1 ∈ I₂ := Ideal.subset_span (Or.inl rfl)
    have hG2 : ∀ i : Fin m, u * T i - T (cycPred hm1 i) ∈ I₂ :=
      fun i => Ideal.subset_span (Or.inr ⟨i, rfl⟩)
    have hchain : ∀ s : ℕ, s ≤ m →
        T ⟨(m - s) % m, Nat.mod_lt _ hm1⟩ - u ^ s ∈ I₂ := by
      intro s
      induction s with
      | zero =>
        intro _
        simpa [Nat.mod_self] using hT0
      | succ s ih =>
        intro hs1
        have ih_s := ih (by omega)
        let idx_cur : Fin m := ⟨(m - s) % m, Nat.mod_lt _ hm1⟩
        have hpred_eq : cycPred hm1 idx_cur = ⟨(m - (s + 1)) % m, Nat.mod_lt _ hm1⟩ := by
          ext; dsimp only [cycPred, idx_cur]
          by_cases hs0 : s = 0
          · subst hs0
            simp [Nat.mod_self, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
          · have hms_lt : m - s < m := by omega
            rw [Nat.mod_eq_of_lt hms_lt]
            have hval : m - s + m - 1 = (m - (s + 1)) + m := by omega
            rw [hval, Nat.add_mod_right]
        have hid : T ⟨(m - (s + 1)) % m, Nat.mod_lt _ hm1⟩ - u ^ (s + 1) =
            u * (T idx_cur - u ^ s) - (u * T idx_cur - T (cycPred hm1 idx_cur)) := by
          rw [hpred_eq, pow_succ]; ring
        rw [hid]
        exact I₂.sub_mem (I₂.mul_mem_left u ih_s) (hG2 idx_cur)
    have hum_I2 : u ^ m - 1 ∈ I₂ := by
      have hm_step := hchain m le_rfl
      simp only [Nat.sub_self, Nat.zero_mod] at hm_step
      have hdiff : u ^ m - 1 = (T ⟨0, by omega⟩ - 1) - (T ⟨0, by omega⟩ - u ^ m) := by ring
      rw [hdiff]
      exact I₂.sub_mem hT0 hm_step
    rw [Ideal.span_le]
    rintro f (rfl | ⟨i, rfl⟩)
    · exact hum_I2
    · dsimp only
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq]
        have hdvd0 : m ∣ a ⟨0, by omega⟩ := by
          rw [Nat.dvd_iff_mod_eq_zero]; exact ha_mod ⟨0, by omega⟩
        rcases hdvd0 with ⟨k, ha0⟩
        rw [ha0]
        have hu_ak := hpow_mult hum_I2 k
        have hrew : u ^ (m * k) * T ⟨0, by omega⟩ - 1 =
            u ^ (m * k) * (T ⟨0, by omega⟩ - 1) + (u ^ (m * k) - 1) := by ring
        rw [hrew]
        exact I₂.add_mem (I₂.mul_mem_left _ hT0) hu_ak
      · set s : ℕ := m - i.val
        have hs_le : s ≤ m := by omega
        have hms : (m - s) % m = i.val := by
          rw [show m - s = i.val by omega, Nat.mod_eq_of_lt i.isLt]
        have hTi : T i - u ^ s ∈ I₂ := by
          have hc := hchain s hs_le
          have hfin : (⟨(m - s) % m, Nat.mod_lt _ hm1⟩ : Fin m) = i := Fin.ext hms
          rwa [hfin] at hc
        have hdvd_sum : m ∣ (a i + s) := by
          rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ha_mod i,
              Nat.mod_eq_of_lt (by omega : s < m), show i.val + s = m by omega, Nat.mod_self]
        rcases hdvd_sum with ⟨k, hak⟩
        have huk : u ^ (m * k) - 1 ∈ I₂ := hpow_mult hum_I2 k
        have hrew : u ^ (a i) * T i - 1 =
            u ^ (a i) * (T i - u ^ s) + (u ^ (m * k) - 1) := by
          rw [← hak, pow_add]; ring
        rw [hrew]
        exact I₂.add_mem (I₂.mul_mem_left _ hTi) huk
  · have hum_I1 : u ^ m - 1 ∈ I₁ := Ideal.subset_span (Or.inl rfl)
    have hH_I1 : ∀ i : Fin m, u ^ (a i) * T i - 1 ∈ I₁ :=
      fun i => Ideal.subset_span (Or.inr ⟨i, rfl⟩)
    have hcancel_um : ∀ (k : ℕ) (g : MvPolynomial (Fin (m + 1)) (ZMod q)),
        u ^ (m * k) * g ∈ I₁ → g ∈ I₁ := by
      intro k g hg
      have huk := hpow_mult hum_I1 k
      have hrew : g = u ^ (m * k) * g - (u ^ (m * k) - 1) * g := by ring
      rw [hrew]
      exact I₁.sub_mem hg (I₁.mul_mem_right g huk)
    rw [Ideal.span_le]
    rintro f (rfl | ⟨i, rfl⟩)
    · set i0 : Fin m := ⟨0, by omega⟩
      have hdvd0 : m ∣ a i0 := by rw [Nat.dvd_iff_mod_eq_zero]; exact ha_mod i0
      rcases hdvd0 with ⟨k, ha0⟩
      refine hcancel_um k (T i0 - 1) ?_
      have hrew : u ^ (m * k) * (T i0 - 1) =
          (u ^ (a i0) * T i0 - 1) - (u ^ (m * k) - 1) := by rw [ha0]; ring
      rw [hrew]
      exact I₁.sub_mem (hH_I1 i0) (hpow_mult hum_I1 k)
    · dsimp only
      let j := cycPred hm1 i
      have hmod_eq : (a j + 1) % m = a i % m := by
        rw [ha_mod i, Nat.add_mod, ha_mod j, Nat.mod_eq_of_lt (by omega : 1 < m)]
        dsimp only [j, cycPred]
        by_cases hi0 : i.val = 0
        · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
              show m - 1 + 1 = m by omega, Nat.mod_self]
        · have hval : i.val + m - 1 = (i.val - 1) + m := by omega
          rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < m),
              show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
      set K_E : ℕ := a i + a j + 1
      set E : ℕ := m * K_E
      have hai_le_E : a i ≤ E := by
        have h1 : 1 * K_E ≤ m * K_E := Nat.mul_le_mul_right K_E hm1
        dsimp only [E, K_E] at h1 ⊢; omega
      have haj_le_E : a j ≤ E := by
        have h1 : 1 * K_E ≤ m * K_E := Nat.mul_le_mul_right K_E hm1
        dsimp only [E, K_E] at h1 ⊢; omega
      refine hcancel_um K_E (u * T i - T j) ?_
      have hu_diff_mem : u ^ (E + 1 - a i) - u ^ (E - a j) ∈ I₁ := by
        rcases le_total (a i) (a j + 1) with hle2 | hle2
        · set Δ : ℕ := (a j + 1) - a i
          have hsum_Δ : (E - a j) + Δ = E + 1 - a i := by omega
          have hdvd_Δ : m ∣ Δ := by
            refine hdvd_of_add_mod Δ (a i % m) (Nat.mod_lt _ hm1) ?_
            have h2 : (Δ + a i % m) % m = (Δ + a i) % m := by
              conv_lhs => rw [Nat.add_mod]
              rw [Nat.mod_mod, ← Nat.add_mod]
            rw [h2, show Δ + a i = a j + 1 by omega, hmod_eq]
          rcases hdvd_Δ with ⟨kΔ, hkΔ⟩
          have hrew : u ^ (E + 1 - a i) - u ^ (E - a j) =
              u ^ (E - a j) * (u ^ (m * kΔ) - 1) := by
            rw [← hsum_Δ, hkΔ, pow_add]; ring
          rw [hrew]
          exact I₁.mul_mem_left _ (hpow_mult hum_I1 kΔ)
        · set Δ : ℕ := a i - (a j + 1)
          have hsum_Δ : (E + 1 - a i) + Δ = E - a j := by omega
          have hdvd_Δ : m ∣ Δ := by
            refine hdvd_of_add_mod Δ ((a j + 1) % m) (Nat.mod_lt _ hm1) ?_
            have h2 : (Δ + (a j + 1) % m) % m = (Δ + (a j + 1)) % m := by
              conv_lhs => rw [Nat.add_mod]
              rw [Nat.mod_mod, ← Nat.add_mod]
            rw [h2, show Δ + (a j + 1) = a i by omega, hmod_eq]
          rcases hdvd_Δ with ⟨kΔ, hkΔ⟩
          have hrew : u ^ (E + 1 - a i) - u ^ (E - a j) =
              -(u ^ (E + 1 - a i) * (u ^ (m * kΔ) - 1)) := by
            rw [← hsum_Δ, hkΔ, pow_add]; ring
          rw [hrew]
          exact I₁.neg_mem (I₁.mul_mem_left _ (hpow_mult hum_I1 kΔ))
      have hmain_id : u ^ E * (u * T i - T j) =
          u ^ (E + 1 - a i) * (u ^ (a i) * T i - 1) -
          u ^ (E - a j) * (u ^ (a j) * T j - 1) +
          (u ^ (E + 1 - a i) - u ^ (E - a j)) := by
        have h1 : u ^ (E + 1 - a i) * u ^ (a i) = u ^ E * u := by
          rw [← pow_add, show E + 1 - a i + a i = E + 1 by omega, pow_succ]
        have h2 : u ^ (E - a j) * u ^ (a j) = u ^ E := by
          rw [← pow_add, show E - a j + a j = E by omega]
        calc u ^ E * (u * T i - T j)
            = (u ^ E * u) * T i - u ^ E * T j := by ring
          _ = (u ^ (E + 1 - a i) * u ^ (a i)) * T i - (u ^ (E - a j) * u ^ (a j)) * T j := by rw [h1, h2]
          _ = u ^ (E + 1 - a i) * (u ^ (a i) * T i - 1) -
              u ^ (E - a j) * (u ^ (a j) * T j - 1) +
              (u ^ (E + 1 - a i) - u ^ (E - a j)) := by ring
      rw [hmain_id]
      exact I₁.add_mem
        (I₁.sub_mem (I₁.mul_mem_left _ (hH_I1 i)) (I₁.mul_mem_left _ (hH_I1 j)))
        hu_diff_mem

/-- `I₁ ^ (D + q)`는 가중 차수 `< D`인 모든 `F`에 대해 `ellFunctional`에 의해 소멸된다. -/
private lemma ellFunctional_vanish_I1_pow {m q D : ℕ} [Fact q.Prime] (hm : 1 ≤ m)
    (v : Fin m → ℤ) (a d : Fin m → ℕ)
    (had : ∀ i, (a i : ℤ) = v i + ((m * q : ℕ) : ℤ) * (d i : ℤ))
    (F : ℤ × (Fin m → ℕ) → ℤ) (hF : HasWeightDegLt m q D F) :
    let u : MvPolynomial (Fin (m + 1)) (ZMod q) := MvPolynomial.X 0
    let T : Fin m → MvPolynomial (Fin (m + 1)) (ZMod q) := fun i => MvPolynomial.X (Fin.succ i)
    let G₁ : Set (MvPolynomial (Fin (m + 1)) (ZMod q)) :=
      {u ^ m - 1} ∪ Set.range (fun i : Fin m => u ^ (a i) * T i - 1)
    ∀ g ∈ (Ideal.span G₁) ^ (D + q), ellFunctional m q v F g = 0 := by
  intro u T G₁
  have hq_pos : 0 < q := (Fact.out : q.Prime).pos
  set U := u ^ m - 1
  let H : Fin m → MvPolynomial (Fin (m + 1)) (ZMod q) := fun i => u ^ (a i) * T i - 1
  have hbase : ∀ (c : ℕ) (ν : Fin m → ℕ), D + q ≤ c + ∑ i : Fin m, ν i →
      ∀ f : MvPolynomial (Fin (m + 1)) (ZMod q),
        ellFunctional m q v F (U ^ c * (∏ i : Fin m, H i ^ (ν i)) * f) = 0 := by
    intro c ν hcν f
    have hdiv := Nat.div_add_mod c q
    have hmod : c % q < q := Nat.mod_lt c hq_pos
    have hD_le : D ≤ q * (c / q) + ∑ i : Fin m, ν i := by omega
    have hrew : U ^ c * (∏ i : Fin m, H i ^ (ν i)) * f =
        U ^ (q * (c / q)) * (∏ i : Fin m, H i ^ (ν i)) * (U ^ (c % q) * f) := by
      conv_lhs => rw [← hdiv, pow_add]
      ring
    rw [hrew]
    exact ellFunctional_vanish_high_weight hm v a d had D F hF (c / q) ν hD_le (U ^ (c % q) * f)
  -- Prove by induction on `t` that for all `g ∈ (span G₁)^t`, `c + ∑ ν + t ≥ D + q` implies `∀ h, ell(U^c H^ν (g * h)) = 0`!
  have hind : ∀ (t : ℕ) (g : MvPolynomial (Fin (m + 1)) (ZMod q)),
      g ∈ (Ideal.span G₁) ^ t →
        ∀ (c : ℕ) (ν : Fin m → ℕ), D + q ≤ c + (∑ i : Fin m, ν i) + t →
          ∀ h : MvPolynomial (Fin (m + 1)) (ZMod q),
            ellFunctional m q v F (U ^ c * (∏ i : Fin m, H i ^ (ν i)) * (g * h)) = 0 := by
    intro t
    induction t with
    | zero =>
      intro g _ c ν hcν h
      exact hbase c ν (by omega) (g * h)
    | succ t ih =>
      intro g hg
      rw [_root_.pow_succ'] at hg
      refine Submodule.mul_induction_on hg ?_ ?_
      · intro r hr s hs
        -- Induct on `hr : r ∈ Ideal.span G₁`!
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
        · rintro x (rfl | ⟨i₀, rfl⟩) c ν hcν h
          · have hrew : U ^ c * (∏ i : Fin m, H i ^ (ν i)) * (U * s * h) =
                U ^ (c + 1) * (∏ i : Fin m, H i ^ (ν i)) * (s * h) := by
              rw [pow_succ]; ring
            rw [hrew]
            exact ih s hs (c + 1) ν (by omega) h
          · let ν' : Fin m → ℕ := fun i => if i = i₀ then ν i + 1 else ν i
            have hsum_ν' : ∑ i : Fin m, ν' i = ∑ i : Fin m, ν i + 1 := by
              have h1 := Finset.add_sum_erase Finset.univ ν' (Finset.mem_univ i₀)
              have h2 := Finset.add_sum_erase Finset.univ ν (Finset.mem_univ i₀)
              have her : ∑ i ∈ Finset.univ.erase i₀, ν' i = ∑ i ∈ Finset.univ.erase i₀, ν i :=
                Finset.sum_congr rfl fun i hi => by simp [ν', Finset.ne_of_mem_erase hi]
              have h0 : ν' i₀ = ν i₀ + 1 := by simp [ν']
              omega
            have hprod_ν' : (∏ i : Fin m, H i ^ (ν i)) * H i₀ = ∏ i : Fin m, H i ^ (ν' i) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
              conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
              have her : (∏ i ∈ Finset.univ.erase i₀, H i ^ (ν' i)) =
                  ∏ i ∈ Finset.univ.erase i₀, H i ^ (ν i) :=
                Finset.prod_congr rfl fun i hi => by simp [ν', Finset.ne_of_mem_erase hi]
              rw [her, show ν' i₀ = ν i₀ + 1 by simp [ν'], pow_succ]
              ring
            have hrew : U ^ c * (∏ i : Fin m, H i ^ (ν i)) * ((u ^ (a i₀) * T i₀ - 1) * s * h) =
                U ^ c * (∏ i : Fin m, H i ^ (ν' i)) * (s * h) := by
              change U ^ c * (∏ i : Fin m, H i ^ (ν i)) * (H i₀ * s * h) = _
              rw [← hprod_ν']; ring
            rw [hrew]
            exact ih s hs c ν' (by omega) h
        · intro c ν _ h
          simp
        · intro x y _ _ ihx ihy c ν hcν h
          rw [add_mul, add_mul, mul_add, map_add, ihx c ν hcν h, ihy c ν hcν h, add_zero]
        · intro f x _ ihx c ν hcν h
          have hrew : U ^ c * (∏ i : Fin m, H i ^ (ν i)) * ((f • x) * s * h) =
              U ^ c * (∏ i : Fin m, H i ^ (ν i)) * (x * s * (f * h)) := by
            rw [smul_eq_mul]; ring
          rw [hrew]
          exact ihx c ν hcν (f * h)
      · intro x y ihx ihy c ν hcν h
        rw [add_mul, mul_add, map_add, ihx c ν hcν h, ihy c ν hcν h, add_zero]
  intro g hg
  have h1 := hind (D + q) g hg 0 (fun _ => 0) (by simp) 1
  simpa using h1

/-- `I₂ ^ t` 법으로 모든 다항식은 `uExp < t` 및 `∑ tExp ≤ t`인 단항식들의 선형결합으로 환원된다. -/
private noncomputable def lowDegSubmodule (m q t : ℕ) : Submodule (ZMod q) (MvPolynomial (Fin (m + 1)) (ZMod q)) :=
  Submodule.span (ZMod q)
    { f | ∃ s : Fin (m + 1) →₀ ℕ, uExp s < t ∧ (∑ i : Fin m, tExp s i ≤ t) ∧
        f = MvPolynomial.monomial s 1 }

private lemma lowDegSubmodule_mono {m q t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    lowDegSubmodule m q t₁ ≤ lowDegSubmodule m q t₂ := by
  refine Submodule.span_mono ?_
  rintro f ⟨s, hu, hT, rfl⟩
  exact ⟨s, lt_of_lt_of_le hu ht, le_trans hT ht, rfl⟩

private lemma mul_G2_mem_lowDegSubmodule {m q t : ℕ} (hm : 2 ≤ m)
    {g x : MvPolynomial (Fin (m + 1)) (ZMod q)}
    (hg : g ∈ lowDegSubmodule m q t)
    (hx : x ∈ ({MvPolynomial.X (Fin.succ ⟨0, by omega⟩) - 1} ∪
      Set.range (fun i : Fin m =>
        MvPolynomial.X 0 * MvPolynomial.X (Fin.succ i) -
          MvPolynomial.X (Fin.succ (cycPred (by omega) i))) :
        Set (MvPolynomial (Fin (m + 1)) (ZMod q)))) :
    g * x ∈ lowDegSubmodule m q (t + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨s, hu, hT, rfl⟩
    have hsum_add1 : ∀ i₀ : Fin m,
        ∑ i : Fin m, tExp (s + Finsupp.single (Fin.succ i₀) 1) i = (∑ i : Fin m, tExp s i) + 1 := by
      intro i₀
      have hterm : ∀ i : Fin m, tExp (s + Finsupp.single (Fin.succ i₀) 1) i =
          tExp s i + if i = i₀ then 1 else 0 := by
        intro i
        dsimp only [tExp]
        rw [Finsupp.add_apply]
        by_cases hi : i = i₀
        · subst hi; simp
        · have hne : i₀.succ ≠ i.succ := fun h => hi (Fin.succ_inj.mp h).symm
          have h0 : (Finsupp.single i₀.succ 1) i.succ = 0 := Finsupp.single_eq_of_ne hne.symm
          simp [h0, hi]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp
    rcases hx with rfl | ⟨i₀, rfl⟩
    · rw [mul_sub, mul_one, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      refine (lowDegSubmodule m q (t + 1)).sub_mem ?_ ?_
      · refine Submodule.subset_span ⟨s + Finsupp.single (Fin.succ ⟨0, by omega⟩) 1, ?_, ?_, rfl⟩
        · have h0 : (Finsupp.single (Fin.succ (⟨0, by omega⟩ : Fin m)) 1) 0 = 0 := by simp
          dsimp only [uExp] at hu ⊢
          rw [Finsupp.add_apply, h0]; omega
        · rw [hsum_add1]; omega
      · exact lowDegSubmodule_mono (by omega : t ≤ t + 1) (Submodule.subset_span ⟨s, hu, hT, rfl⟩)
    · rw [mul_sub, ← mul_assoc, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one,
          MvPolynomial.monomial_mul_monomial, mul_one]
      refine (lowDegSubmodule m q (t + 1)).sub_mem ?_ ?_
      · refine Submodule.subset_span ⟨s + Finsupp.single 0 1 + Finsupp.single (Fin.succ i₀) 1, ?_, ?_, rfl⟩
        · have h0 : (Finsupp.single (Fin.succ i₀) 1) 0 = 0 := by simp
          dsimp only [uExp] at hu ⊢
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same, h0]; omega
        · have h_eq : tExp (s + Finsupp.single 0 1 + Finsupp.single (Fin.succ i₀) 1) =
              tExp (s + Finsupp.single (Fin.succ i₀) 1) := by
            ext i; dsimp only [tExp]
            have h0 : (Finsupp.single (0 : Fin (m + 1)) 1) i.succ = 0 := by simp
            simp [h0]
          rw [h_eq, hsum_add1]; omega
      · refine Submodule.subset_span ⟨s + Finsupp.single (Fin.succ (cycPred (by omega) i₀)) 1, ?_, ?_, rfl⟩
        · have h0 : (Finsupp.single (Fin.succ (cycPred (by omega) i₀)) 1) 0 = 0 := by simp
          dsimp only [uExp] at hu ⊢
          rw [Finsupp.add_apply, h0]; omega
        · rw [hsum_add1]; omega
  · simp
  · intro a b _ _ iha ihb
    rw [add_mul]
    exact (lowDegSubmodule m q (t + 1)).add_mem iha ihb
  · intro c a _ iha
    rw [smul_mul_assoc]
    exact (lowDegSubmodule m q (t + 1)).smul_mem c iha

private lemma exists_lowDeg_mod_I2_pow {m q : ℕ} (hm : 2 ≤ m) :
    let u : MvPolynomial (Fin (m + 1)) (ZMod q) := MvPolynomial.X 0
    let T : Fin m → MvPolynomial (Fin (m + 1)) (ZMod q) := fun i => MvPolynomial.X (Fin.succ i)
    let G₂ : Set (MvPolynomial (Fin (m + 1)) (ZMod q)) :=
      {T ⟨0, by omega⟩ - 1} ∪ Set.range (fun i : Fin m => u * T i - T (cycPred (by omega) i))
    ∀ (t : ℕ), 1 ≤ t → ∀ f : MvPolynomial (Fin (m + 1)) (ZMod q),
      ∃ g ∈ lowDegSubmodule m q t, f - g ∈ (Ideal.span G₂) ^ t := by
  intro u T G₂
  set I₂ := Ideal.span G₂
  have hm1 : 1 ≤ m := by omega
  have hT0 : T ⟨0, by omega⟩ - 1 ∈ I₂ := Ideal.subset_span (Or.inl rfl)
  have hG2 : ∀ i : Fin m, u * T i - T (cycPred hm1 i) ∈ I₂ :=
    fun i => Ideal.subset_span (Or.inr ⟨i, rfl⟩)
  have hTi_mem_L1 : ∀ i : Fin m, T i ∈ lowDegSubmodule m q 1 := by
    intro i
    refine Submodule.subset_span ⟨Finsupp.single (Fin.succ i) 1, ?_, ?_, ?_⟩
    · simp [uExp]
    · have hterm : ∀ j : Fin m, tExp (Finsupp.single (Fin.succ i) 1) j = if j = i then 1 else 0 := by
        intro j; dsimp only [tExp]
        by_cases hj : j = i
        · subst hj; simp
        · have hne : i.succ ≠ j.succ := fun h => hj (Fin.succ_inj.mp h).symm
          have h0 : (Finsupp.single i.succ 1) j.succ = 0 := Finsupp.single_eq_of_ne hne.symm
          simp [h0, hj]
      simp_rw [hterm]; simp
    · rfl
  -- Chain `T ⟨(m - s) % m⟩ - u ^ s ∈ I₂`
  have hchain : ∀ s : ℕ, s ≤ m →
      T ⟨(m - s) % m, Nat.mod_lt _ hm1⟩ - u ^ s ∈ I₂ := by
    intro s
    induction s with
    | zero => intro _; simpa [Nat.mod_self] using hT0
    | succ s ih =>
      intro hs1
      have ih_s := ih (by omega)
      let idx_cur : Fin m := ⟨(m - s) % m, Nat.mod_lt _ hm1⟩
      have hpred_eq : cycPred hm1 idx_cur = ⟨(m - (s + 1)) % m, Nat.mod_lt _ hm1⟩ := by
        ext; dsimp only [cycPred, idx_cur]
        by_cases hs0 : s = 0
        · subst hs0; simp [Nat.mod_self, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
        · rw [Nat.mod_eq_of_lt (by omega : m - s < m),
              show m - s + m - 1 = (m - (s + 1)) + m by omega, Nat.add_mod_right]
      have hid : T ⟨(m - (s + 1)) % m, Nat.mod_lt _ hm1⟩ - u ^ (s + 1) =
          u * (T idx_cur - u ^ s) - (u * T idx_cur - T (cycPred hm1 idx_cur)) := by
        rw [hpred_eq, pow_succ]; ring
      rw [hid]
      exact I₂.sub_mem (I₂.mul_mem_left u ih_s) (hG2 idx_cur)
  -- Base `t = 1`: `∀ f, ∃ c : Fin m → ZMod q, f - ∑ i, C (c i) * T i ∈ I₂`
  have hbase_T : ∀ f : MvPolynomial (Fin (m + 1)) (ZMod q),
      ∃ c : Fin m → ZMod q, f - ∑ i : Fin m, MvPolynomial.C (c i) * T i ∈ I₂ := by
    -- Helper: multiplying `∑ i, C (c i) * T i` by `u ^ s` stays modulo `I₂` in `span {T_i}`
    have hmul_u_pow : ∀ (s : ℕ) (c : Fin m → ZMod q),
        ∃ c' : Fin m → ZMod q,
          u ^ s * (∑ i : Fin m, MvPolynomial.C (c i) * T i) -
            (∑ i : Fin m, MvPolynomial.C (c' i) * T i) ∈ I₂ := by
      intro s
      induction s with
      | zero =>
        intro c; exact ⟨c, by simp⟩
      | succ s ih =>
        intro c
        -- First multiply `∑ C(c i) * T i` by `u` once:
        have hone : ∃ c₁ : Fin m → ZMod q,
            u * (∑ i : Fin m, MvPolynomial.C (c i) * T i) -
              (∑ i : Fin m, MvPolynomial.C (c₁ i) * T i) ∈ I₂ := by
          -- Express each `T (cycPred i)` as `∑ j, (if j = cycPred i then c i else 0) * T j`
          let c₁ : Fin m → ZMod q := fun j => ∑ i : Fin m, if cycPred hm1 i = j then c i else 0
          refine ⟨c₁, ?_⟩
          have hsum_eq : ∑ j : Fin m, MvPolynomial.C (c₁ j) * T j =
              ∑ i : Fin m, MvPolynomial.C (c i) * T (cycPred hm1 i) := by
            dsimp only [c₁]
            simp_rw [map_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single (cycPred hm1 i)]
            · simp
            · intro j _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine I₂.sum_mem fun i _ => ?_
          have hrew : u * (MvPolynomial.C (c i) * T i) - MvPolynomial.C (c i) * T (cycPred hm1 i) =
              MvPolynomial.C (c i) * (u * T i - T (cycPred hm1 i)) := by ring
          rw [hrew]
          exact I₂.mul_mem_left _ (hG2 i)
        rcases hone with ⟨c₁, hc₁⟩
        rcases ih c₁ with ⟨c₂, hc₂⟩
        refine ⟨c₂, ?_⟩
        have hrew : u ^ (s + 1) * (∑ i, MvPolynomial.C (c i) * T i) -
              (∑ i, MvPolynomial.C (c₂ i) * T i) =
            u ^ s * (u * (∑ i, MvPolynomial.C (c i) * T i) - (∑ i, MvPolynomial.C (c₁ i) * T i)) +
            (u ^ s * (∑ i, MvPolynomial.C (c₁ i) * T i) - (∑ i, MvPolynomial.C (c₂ i) * T i)) := by
          rw [pow_succ]; ring
        rw [hrew]
        exact I₂.add_mem (I₂.mul_mem_left _ hc₁) hc₂
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      let i0 : Fin m := ⟨0, by omega⟩
      refine ⟨fun i => if i = i0 then a else 0, ?_⟩
      have hsum : (∑ i : Fin m, MvPolynomial.C (if i = i0 then a else 0) * T i) =
          MvPolynomial.C a * T i0 := by
        rw [Finset.sum_eq_single i0]
        · simp
        · intro i _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      have hrew : MvPolynomial.C a - MvPolynomial.C a * T i0 =
          -(MvPolynomial.C a * (T i0 - 1)) := by ring
      rw [hrew]
      exact I₂.neg_mem (I₂.mul_mem_left _ hT0)
    | add p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, hc₁⟩
      rcases ih₂ with ⟨c₂, hc₂⟩
      refine ⟨fun i => c₁ i + c₂ i, ?_⟩
      have hrew : (p₁ + p₂) - (∑ i, MvPolynomial.C (c₁ i + c₂ i) * T i) =
          (p₁ - ∑ i, MvPolynomial.C (c₁ i) * T i) + (p₂ - ∑ i, MvPolynomial.C (c₂ i) * T i) := by
        simp_rw [map_add, add_mul]
        rw [Finset.sum_add_distrib]; ring
      rw [hrew]
      exact I₂.add_mem hc₁ hc₂
    | mul_X p idx ih =>
      rcases ih with ⟨c, hc⟩
      refine Fin.cases ?_ ?_ idx
      · -- `idx = 0`: multiply by `u`!
        rcases hmul_u_pow 1 c with ⟨c', hc'⟩
        simp only [pow_one] at hc'
        refine ⟨c', ?_⟩
        have hrew : p * MvPolynomial.X 0 - (∑ i, MvPolynomial.C (c' i) * T i) =
            u * (p - ∑ i, MvPolynomial.C (c i) * T i) +
            (u * (∑ i, MvPolynomial.C (c i) * T i) - ∑ i, MvPolynomial.C (c' i) * T i) := by
          dsimp only [u]; ring
        rw [hrew]
        exact I₂.add_mem (I₂.mul_mem_left _ hc) hc'
      · intro j
        -- `idx = j.succ`: `X j.succ = T j ≡ u ^ s (mod I₂)`!
        by_cases hj0 : j.val = 0
        · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [show MvPolynomial.X j.succ = T ⟨0, by omega⟩ by rw [hj_eq]]
          refine ⟨c, ?_⟩
          have hrew : p * T ⟨0, by omega⟩ - (∑ i, MvPolynomial.C (c i) * T i) =
              p * (T ⟨0, by omega⟩ - 1) + (p - ∑ i, MvPolynomial.C (c i) * T i) := by ring
          rw [hrew]
          exact I₂.add_mem (I₂.mul_mem_left _ hT0) hc
        · set s : ℕ := m - j.val
          have hms : (m - s) % m = j.val := by
            rw [show m - s = j.val by omega, Nat.mod_eq_of_lt j.isLt]
          have hTj : T j - u ^ s ∈ I₂ := by
            have hc_s := hchain s (by omega)
            have hfin : (⟨(m - s) % m, Nat.mod_lt _ hm1⟩ : Fin m) = j := Fin.ext hms
            rwa [hfin] at hc_s
          rcases hmul_u_pow s c with ⟨c', hc'⟩
          refine ⟨c', ?_⟩
          have hrew : p * MvPolynomial.X j.succ - (∑ i, MvPolynomial.C (c' i) * T i) =
              p * (T j - u ^ s) + u ^ s * (p - ∑ i, MvPolynomial.C (c i) * T i) +
              (u ^ s * (∑ i, MvPolynomial.C (c i) * T i) - ∑ i, MvPolynomial.C (c' i) * T i) := by
            dsimp only [T]; ring
          rw [hrew]
          exact I₂.add_mem (I₂.add_mem (I₂.mul_mem_left _ hTj) (I₂.mul_mem_left _ hc)) hc'
  have hbase1 : ∀ f : MvPolynomial (Fin (m + 1)) (ZMod q),
      ∃ g ∈ lowDegSubmodule m q 1, f - g ∈ I₂ := by
    intro f
    rcases hbase_T f with ⟨c, hc⟩
    refine ⟨∑ i : Fin m, c i • T i, ?_, ?_⟩
    · exact (lowDegSubmodule m q 1).sum_mem fun i _ =>
        (lowDegSubmodule m q 1).smul_mem (c i) (hTi_mem_L1 i)
    · have heq : (∑ i : Fin m, c i • T i) = ∑ i : Fin m, MvPolynomial.C (c i) * T i := by
        refine Finset.sum_congr rfl fun i _ => by rw [MvPolynomial.smul_eq_C_mul]
      rwa [heq]
  -- Inductive step on powers of `I₂`: for `k ≥ 1`, `∀ x ∈ I₂ ^ k, ∃ g' ∈ lowDegSubmodule m q (k + 1), x - g' ∈ I₂ ^ (k + 1)`
  have hpow_step : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ I₂ ^ k,
      ∃ g' ∈ lowDegSubmodule m q (k + 1), x - g' ∈ I₂ ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _
      by_cases hk0 : k = 0
      · subst hk0
        simp only [zero_add, pow_one]
        intro x hx
        have hspan : ∀ h : MvPolynomial (Fin (m + 1)) (ZMod q),
            ∃ g' ∈ lowDegSubmodule m q 2, h * x - g' ∈ I₂ ^ 2 := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · intro gen hgen h
            rcases hbase1 h with ⟨g₁, hg₁, hr₁⟩
            refine ⟨g₁ * gen, mul_G2_mem_lowDegSubmodule hm hg₁ hgen, ?_⟩
            have hrew : h * gen - g₁ * gen = (h - g₁) * gen := by ring
            rw [hrew, sq]
            exact Ideal.mul_mem_mul hr₁ (Ideal.subset_span hgen)
          · intro h; exact ⟨0, (lowDegSubmodule m q 2).zero_mem, by simp⟩
          · intro y₁ y₂ _ _ ih₁ ih₂ h
            rcases ih₁ h with ⟨g₁, hg₁, hr₁⟩
            rcases ih₂ h with ⟨g₂, hg₂, hr₂⟩
            refine ⟨g₁ + g₂, (lowDegSubmodule m q 2).add_mem hg₁ hg₂, ?_⟩
            have hrew : h * (y₁ + y₂) - (g₁ + g₂) = (h * y₁ - g₁) + (h * y₂ - g₂) := by ring
            rw [hrew]
            exact (I₂ ^ 2).add_mem hr₁ hr₂
          · intro f y _ ihy h
            rcases ihy (h * f) with ⟨g', hg', hr'⟩
            refine ⟨g', hg', ?_⟩
            have hrew : h * (f • y) - g' = (h * f) * y - g' := by rw [smul_eq_mul]; ring
            rwa [hrew]
        rcases hspan 1 with ⟨g', hg', hr'⟩
        exact ⟨g', hg', by simpa using hr'⟩
      · have ih_k := ih (by omega)
        intro x hx
        rw [pow_succ] at hx
        refine Submodule.mul_induction_on hx ?_ ?_
        · intro a ha b hb
          have hb_ind : ∀ a' ∈ I₂ ^ k,
              ∃ g' ∈ lowDegSubmodule m q (k + 2), a' * b - g' ∈ I₂ ^ (k + 2) := by
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
            · intro gen hgen a' ha'
              rcases ih_k a' ha' with ⟨g₁, hg₁, hr₁⟩
              refine ⟨g₁ * gen, mul_G2_mem_lowDegSubmodule hm hg₁ hgen, ?_⟩
              have hrew : a' * gen - g₁ * gen = (a' - g₁) * gen := by ring
              rw [hrew, pow_succ _ (k + 1)]
              exact Ideal.mul_mem_mul hr₁ (Ideal.subset_span hgen)
            · intro a' _; exact ⟨0, (lowDegSubmodule m q (k + 2)).zero_mem, by simp⟩
            · intro y₁ y₂ _ _ ih₁ ih₂ a' ha'
              rcases ih₁ a' ha' with ⟨g₁, hg₁, hr₁⟩
              rcases ih₂ a' ha' with ⟨g₂, hg₂, hr₂⟩
              refine ⟨g₁ + g₂, (lowDegSubmodule m q (k + 2)).add_mem hg₁ hg₂, ?_⟩
              have hrew : a' * (y₁ + y₂) - (g₁ + g₂) = (a' * y₁ - g₁) + (a' * y₂ - g₂) := by ring
              rw [hrew]
              exact (I₂ ^ (k + 2)).add_mem hr₁ hr₂
            · intro f y _ ihy a' ha'
              have haf : a' * f ∈ I₂ ^ k := (I₂ ^ k).mul_mem_right f ha'
              rcases ihy (a' * f) haf with ⟨g', hg', hr'⟩
              refine ⟨g', hg', ?_⟩
              have hrew : a' * (f • y) - g' = (a' * f) * y - g' := by rw [smul_eq_mul]; ring
              rwa [hrew]
          exact hb_ind a ha
        · intro x₁ x₂ ⟨g₁, hg₁, hr₁⟩ ⟨g₂, hg₂, hr₂⟩
          refine ⟨g₁ + g₂, (lowDegSubmodule m q (k + 2)).add_mem hg₁ hg₂, ?_⟩
          have hrew : (x₁ + x₂) - (g₁ + g₂) = (x₁ - g₁) + (x₂ - g₂) := by ring
          rw [hrew]
          exact (I₂ ^ (k + 2)).add_mem hr₁ hr₂
  intro t
  induction t with
  | zero => intro ht; omega
  | succ t ih =>
    intro _ f
    by_cases ht0 : t = 0
    · subst ht0; simpa using hbase1 f
    · rcases ih (by omega) f with ⟨g_t, hg_t, hr_t⟩
      rcases hpow_step t (by omega) (f - g_t) hr_t with ⟨g', hg', hr'⟩
      refine ⟨g_t + g',
        (lowDegSubmodule m q (t + 1)).add_mem
          (lowDegSubmodule_mono (by omega : t ≤ t + 1) hg_t) hg', ?_⟩
      have hrew : f - (g_t + g') = (f - g_t) - g' := by ring
      rwa [hrew]

/-- 유한 유리수 계수표 `c ≠ 0`를 소수 `q`로 동시에 나누어떨어지지 않는 정수 계수표 `b`로 양수 스케일링한다. -/
private lemma exists_prim_mod_prime_of_rat {ι : Type*} [DecidableEq ι]
    (S : Finset ι) {q : ℕ} (hq : q.Prime)
    (c : ι → ℚ) (hc : ∃ p ∈ S, c p ≠ 0) :
    ∃ (b : ι → ℤ) (scale : ℚ), scale ≠ 0 ∧
      (∀ p ∈ S, (b p : ℚ) = scale * c p) ∧
      (∃ p ∈ S, (b p : ZMod q) ≠ 0) := by
  -- Clear denominators via `L = ∏ p ∈ S, (c p).den`
  let L : ℕ := ∏ p ∈ S, (c p).den
  have hL_pos : 0 < L := Finset.prod_pos fun p _ => (c p).pos
  have hInt : ∀ p ∈ S, ∃ z : ℤ, (z : ℚ) = (L : ℚ) * c p := by
    intro p hp
    have hdvd : (c p).den ∣ L := Finset.dvd_prod_of_mem _ hp
    rcases hdvd with ⟨k, hk⟩
    refine ⟨(c p).num * (k : ℤ), ?_⟩
    push_cast
    rw [hk]; push_cast
    have hden_ne : ((c p).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c p).pos.ne'
    have hnum_den : (c p).num / ((c p).den : ℚ) = c p := Rat.num_div_den (c p)
    calc ((c p).num : ℚ) * (k : ℚ)
        = (((c p).den : ℚ) * (k : ℚ)) * ((c p).num / ((c p).den : ℚ)) := by
          field_simp [hden_ne]
      _ = (((c p).den : ℚ) * (k : ℚ)) * c p := by rw [hnum_den]
  choose z0 hz0 using hInt
  let b0 : ι → ℤ := fun p => if hp : p ∈ S then z0 p hp else 0
  rcases hc with ⟨p_nz, hp_nz, hcp_nz⟩
  have hb0_nz : b0 p_nz ≠ 0 := by
    intro h0
    have hq0 : ((b0 p_nz : ℤ) : ℚ) = 0 := by rw [h0]; simp
    simp only [b0, dif_pos hp_nz, hz0 p_nz hp_nz] at hq0
    have hL_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
    exact hcp_nz ((mul_eq_zero.mp hq0).resolve_left hL_ne)
  -- Divide all `b0 p` (`p ∈ S`) by `G := S.gcd (fun p => (b0 p).natAbs)`!
  set G : ℕ := S.gcd (fun p => (b0 p).natAbs) with hG_def
  have hG_pos : 0 < G := by
    have hne0 : G ≠ 0 := by
      intro hG0
      have hdvd0 : (b0 p_nz).natAbs = 0 := by
        have h : G ∣ (b0 p_nz).natAbs := Finset.gcd_dvd hp_nz
        rw [hG0, zero_dvd_iff] at h
        exact h
      exact hb0_nz (Int.natAbs_eq_zero.mp hdvd0)
    omega
  have hGdvd : ∀ p ∈ S, (G : ℤ) ∣ b0 p := by
    intro p hp
    exact Int.ofNat_dvd_left.mpr (Finset.gcd_dvd hp)
  let b : ι → ℤ := fun p => b0 p / (G : ℤ)
  have hb_mul : ∀ p ∈ S, (G : ℤ) * b p = b0 p := fun p hp =>
    Int.mul_ediv_cancel' (hGdvd p hp)
  have hnot_all_q : ∃ p ∈ S, (b p : ZMod q) ≠ 0 := by
    by_contra hall; push Not at hall
    have hq_dvd_b : ∀ p ∈ S, q ∣ (b p).natAbs := by
      intro p hp
      have h0 : (b p : ZMod q) = 0 := hall p hp
      have hz_dvd : (q : ℤ) ∣ b p := (ZMod.intCast_zmod_eq_zero_iff_dvd (b p) q).mp h0
      exact Int.ofNat_dvd_left.mp hz_dvd
    have hqG_dvd : ∀ p ∈ S, q * G ∣ (b0 p).natAbs := by
      intro p hp
      rcases hq_dvd_b p hp with ⟨k, hk⟩
      have habs : (b0 p).natAbs = G * (b p).natAbs := by
        have h1 := congrArg Int.natAbs (hb_mul p hp)
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
        exact h1.symm
      rw [habs, hk]
      exact ⟨k, by ring⟩
    have hqG_le_G : q * G ≤ G := Nat.le_of_dvd hG_pos (Finset.dvd_gcd hqG_dvd)
    have hq2 : 2 ≤ q := hq.two_le
    nlinarith
  refine ⟨b, (L : ℚ) / (G : ℚ), ?_, ?_, hnot_all_q⟩
  · exact div_ne_zero (Nat.cast_ne_zero.mpr hL_pos.ne') (Nat.cast_ne_zero.mpr hG_pos.ne')
  · intro p hp
    have hG_ne : (G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hG_pos.ne'
    have hbm : (G : ℚ) * (b p : ℚ) = (L : ℚ) * c p := by
      have h1 : ((G : ℤ) * b p : ℚ) = (b0 p : ℚ) := by exact_mod_cast hb_mul p hp
      simp only [b0, dif_pos hp, hz0 p hp] at h1
      push_cast at h1
      exact h1
    field_simp [hG_ne]
    linarith

/-- **정리 130.1 (`cyclic_ideal_slab_injectivity` — 순환 몫-아이디얼 슬래브 평가 단사성)**:
    $m \ge 2$, 소수 $q$, $v_i \equiv i \pmod m$인 정수 벡터 $v : \mathrm{Fin}\ m \to \mathbb{Z}$,
    $D = (m + 1) q$, $K = D + q$에 대하여, 가중 차수 $< D$인 유리수 다항식 `evalWeightRat m q D c`가
    단일 슬래브 $V = \{(x, y) \in \mathbb{Z} \times \mathbb{N}^m : |y| \le K \land 0 \le m q x + v \cdot y < K\}$
    위에서 모두 $0$이면, `weightSimplex m q D` 위의 모든 계수 `c p`는 항등적으로 $0$이다. -/
theorem cyclic_ideal_slab_injectivity {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime)
    (v : Fin m → ℤ) (hv_mod : ∀ i : Fin m, v i % (m : ℤ) = (i.val : ℤ))
    (c : ℕ × (Fin m → ℕ) → ℚ)
    (hvan : ∀ (x : ℤ) (y : Fin m → ℕ),
      ∑ i : Fin m, y i ≤ (m + 1) * q + q →
      0 ≤ ((m * q : ℕ) : ℤ) * x + ∑ i : Fin m, v i * (y i : ℤ) →
      ((m * q : ℕ) : ℤ) * x + ∑ i : Fin m, v i * (y i : ℤ) < (((m + 1) * q + q : ℕ) : ℤ) →
      evalWeightRat m q ((m + 1) * q) c x y = 0) :
    ∀ p ∈ weightSimplex m q ((m + 1) * q), c p = 0 := by
  classical
  haveI : Fact q.Prime := ⟨hq⟩
  have hm1 : 1 ≤ m := by omega
  have hq1 : 1 ≤ q := hq.pos
  set D : ℕ := (m + 1) * q
  set K : ℕ := D + q
  by_contra hnot_zero; push Not at hnot_zero
  rcases exists_prim_mod_prime_of_rat (weightSimplex m q D) hq c hnot_zero with
    ⟨b, scale, hscale_ne, hb_scale, hb_nz_q⟩
  -- `evalWeightInt m q D b` vanishes on `V` over `ℤ`!
  have hb_van_V : ∀ (x : ℤ) (y : Fin m → ℕ),
      ∑ i : Fin m, y i ≤ K →
      0 ≤ ((m * q : ℕ) : ℤ) * x + ∑ i : Fin m, v i * (y i : ℤ) →
      ((m * q : ℕ) : ℤ) * x + ∑ i : Fin m, v i * (y i : ℤ) < (K : ℤ) →
      evalWeightInt m q D b (x, y) = 0 := by
    intro x y hyK hlo hhi
    have hrat0 := hvan x y hyK hlo hhi
    have hq_eq : (evalWeightInt m q D b (x, y) : ℚ) = scale * evalWeightRat m q D c x y := by
      dsimp only [evalWeightInt, evalWeightRat, weightBasisInt]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hb_scale p hp]; ring
    rw [hrat0, mul_zero] at hq_eq
    exact_mod_cast hq_eq
  -- Construct `d_i = |v_i|` and `a_i = (v_i + m*q*d_i).toNat`!
  let d : Fin m → ℕ := fun i => (v i).natAbs
  let a : Fin m → ℕ := fun i => (v i + ((m * q : ℕ) : ℤ) * (d i : ℤ)).toNat
  have had_nonneg : ∀ i : Fin m, 0 ≤ v i + ((m * q : ℕ) : ℤ) * (d i : ℤ) := by
    intro i
    have hmq1 : (1 : ℤ) ≤ ((m * q : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hm1 hq1
    have hd_ge : -v i ≤ (d i : ℤ) := by
      dsimp only [d]
      have := neg_le_abs (v i)
      rwa [Int.abs_eq_natAbs] at this
    have hmul : (1 : ℤ) * (d i : ℤ) ≤ ((m * q : ℕ) : ℤ) * (d i : ℤ) :=
      mul_le_mul_of_nonneg_right hmq1 (Nat.cast_nonneg _)
    linarith
  have had : ∀ i : Fin m, (a i : ℤ) = v i + ((m * q : ℕ) : ℤ) * (d i : ℤ) :=
    fun i => Int.toNat_of_nonneg (had_nonneg i)
  have ha_mod : ∀ i : Fin m, a i % m = i.val := by
    intro i
    have hcast_mod : ((a i % m : ℕ) : ℤ) = (a i : ℤ) % (m : ℤ) := by
      have hd := Nat.div_add_mod (a i) m
      have hlt : a i % m < m := Nat.mod_lt _ hm1
      have hd_z : (m : ℤ) * ((a i / m : ℕ) : ℤ) + ((a i % m : ℕ) : ℤ) = (a i : ℤ) := by
        exact_mod_cast hd
      have h1 : (a i : ℤ) = ((a i % m : ℕ) : ℤ) + ((a i / m : ℕ) : ℤ) * (m : ℤ) := by linarith
      rw [h1, Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt)]
    have hz : ((a i % m : ℕ) : ℤ) = (i.val : ℤ) := by
      rw [hcast_mod, had i,
          show v i + ((m * q : ℕ) : ℤ) * (d i : ℤ) = v i + ((q * d i : ℕ) : ℤ) * (m : ℤ) by
            push_cast; ring,
          Int.add_mul_emod_self_right, hv_mod i]
    exact_mod_cast hz
  -- Show `ellFunctional m q v (evalWeightInt m q D b)` vanishes on ALL of `MvPolynomial (Fin (m + 1)) (ZMod q)`!
  set F := evalWeightInt m q D b
  have hF_deg : HasWeightDegLt m q D F := hasWeightDegLt_evalWeightInt hq1 b
  have hell_I1 : ∀ g ∈ (Ideal.span
      ({(MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) (ZMod q)) ^ m - 1} ∪
        Set.range (fun i : Fin m =>
          (MvPolynomial.X 0) ^ (a i) * MvPolynomial.X (Fin.succ i) - 1))) ^ K,
      ellFunctional m q v F g = 0 :=
    ellFunctional_vanish_I1_pow hm1 v a d had F hF_deg
  have hI_eq := cyclic_ideal_presentations_eq (q := q) hm a ha_mod
  have hell_low : ∀ g ∈ lowDegSubmodule m q K, ellFunctional m q v F g = 0 := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨s, hu_lt, hT_le, rfl⟩
      rw [ellFunctional_monomial, one_mul]
      dsimp only [ellMonVal]
      set j : ℤ := (uExp s : ℤ)
      set y : Fin m → ℕ := tExp s
      set vy : ℤ := ∑ i : Fin m, v i * (y i : ℤ)
      set M : ℤ := ((m * q : ℕ) : ℤ)
      have hM_pos : 0 < M := by dsimp only [M]; exact_mod_cast Nat.mul_pos hm1 hq1
      by_cases hmod0 : (j - vy) % M = 0
      · simp only [hmod0, ite_true]
        set x : ℤ := (j - vy) / M
        have hj_eq : M * x + vy = j := by
          rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩
          dsimp only [x]
          rw [hk, Int.mul_ediv_cancel_left _ hM_pos.ne']
          linarith
        have hlo : 0 ≤ M * x + vy := by rw [hj_eq]; exact Nat.cast_nonneg _
        have hhi : M * x + vy < (K : ℤ) := by rw [hj_eq]; dsimp only [j]; exact_mod_cast hu_lt
        have hF0 : F (x, y) = 0 := hb_van_V x y hT_le hlo hhi
        rw [hF0, Int.cast_zero]
      · simp [hmod0]
    · simp
    · intro x y _ _ ihx ihy; rw [map_add, ihx, ihy, add_zero]
    · intro r x _ ihx; rw [map_smul, ihx, smul_zero]
  have hell_all : ∀ f : MvPolynomial (Fin (m + 1)) (ZMod q), ellFunctional m q v F f = 0 := by
    intro f
    have hK1 : 1 ≤ K := by dsimp only [K, D]; omega
    rcases exists_lowDeg_mod_I2_pow (q := q) hm K hK1 f with ⟨g, hg_low, hfg_I2⟩
    rw [← hI_eq] at hfg_I2
    have hsub0 : ellFunctional m q v F (f - g) = 0 := hell_I1 (f - g) hfg_I2
    have hg0 : ellFunctional m q v F g = 0 := hell_low g hg_low
    have hrew : f = (f - g) + g := by ring
    rw [hrew, map_add, hsub0, hg0, add_zero]
  -- Pick `p₀ = (r₀, ν₀)` in `{p ∈ weightSimplex m q D | (b p : ZMod q) ≠ 0}` minimizing `p.1 + ∑ p.2`!
  let S_nz := (weightSimplex m q D).filter (fun p => (b p : ZMod q) ≠ 0)
  have hSnz_ne : S_nz.Nonempty := by
    rcases hb_nz_q with ⟨p, hpS, hp_nz⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hpS, hp_nz⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    S_nz.exists_min_image (fun p : ℕ × (Fin m → ℕ) => p.1 + ∑ i : Fin m, p.2 i) hSnz_ne
  rcases Finset.mem_filter.mp hp₀_mem with ⟨hp₀_ws, hbp₀_nz⟩
  set r₀ : ℕ := p₀.1
  set ν₀ : Fin m → ℕ := p₀.2
  -- Choose `N` large enough that `D ≤ q ^ N` and `0 ≤ m * q * (r₀ + q ^ N) + v · ν₀`!
  set V_abs : ℕ := ∑ i : Fin m, (v i).natAbs * ν₀ i
  set N : ℕ := D + V_abs + 1
  have hqN_gt : N < q ^ N := by
    have h2 : N < 2 ^ N := Nat.lt_two_pow_self
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_left hq.two_le N)
  have hD_le_qN : D ≤ q ^ N := by omega
  set x₀_nat : ℕ := r₀ + q ^ N
  set vy₀ : ℤ := ∑ i : Fin m, v i * (ν₀ i : ℤ)
  have hvy₀_ge : -(V_abs : ℤ) ≤ vy₀ := by
    dsimp only [V_abs, vy₀]
    rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Nat.cast_mul]
    have h1 : -(((v i).natAbs : ℤ)) ≤ v i := by
      have h := neg_abs_le (v i)
      rwa [Int.abs_eq_natAbs] at h
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (ν₀ i))
    linarith
  have hj₀_nonneg : 0 ≤ ((m * q : ℕ) : ℤ) * (x₀_nat : ℤ) + vy₀ := by
    have hmq1 : (1 : ℤ) ≤ ((m * q : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hm1 hq1
    have hx_ge : (V_abs : ℤ) ≤ (x₀_nat : ℤ) := by
      have : V_abs ≤ q ^ N := by omega
      dsimp only [x₀_nat]; exact_mod_cast (by omega : V_abs ≤ r₀ + q ^ N)
    have hmul : (V_abs : ℤ) ≤ ((m * q : ℕ) : ℤ) * (x₀_nat : ℤ) := by nlinarith
    linarith
  set j₀ : ℕ := (((m * q : ℕ) : ℤ) * (x₀_nat : ℤ) + vy₀).toNat
  have hj₀_cast : (j₀ : ℤ) = ((m * q : ℕ) : ℤ) * (x₀_nat : ℤ) + vy₀ :=
    Int.toNat_of_nonneg hj₀_nonneg
  have hfs_sum : ∀ (f : Fin m → Fin (m + 1) →₀ ℕ) (a : Fin (m + 1)),
      (∑ i : Fin m, f i) a = ∑ i : Fin m, f i a := by
    intro f a
    have hrec : ∀ s : Finset (Fin m), (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Finsupp.add_apply, ih]
    exact hrec Finset.univ
  -- Construct monomial `s₀` with `uExp s₀ = j₀` and `tExp s₀ = ν₀`!
  let s₀ : Fin (m + 1) →₀ ℕ :=
    Finsupp.single 0 j₀ + ∑ i : Fin m, Finsupp.single (Fin.succ i) (ν₀ i)
  have hu_s0 : uExp s₀ = j₀ := by
    dsimp only [uExp, s₀]
    rw [Finsupp.add_apply, Finsupp.single_eq_same, hfs_sum]
    have h0 : ∑ i : Fin m, (Finsupp.single (Fin.succ i) (ν₀ i)) 0 = 0 :=
      Finset.sum_eq_zero fun i _ => by simp
    omega
  have ht_s0 : tExp s₀ = ν₀ := by
    ext i
    dsimp only [tExp, s₀]
    have h0 : (Finsupp.single (0 : Fin (m + 1)) j₀) i.succ = 0 := by simp
    rw [Finsupp.add_apply, h0, zero_add, hfs_sum, Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have hne : k.succ ≠ i.succ := fun h => hki (Fin.succ_inj.mp h)
      exact Finsupp.single_eq_of_ne hne.symm
    · intro h; exact absurd (Finset.mem_univ i) h
  -- Evaluate `ellFunctional` at `monomial s₀ 1`: it equals `0` AND `(b p₀ : ZMod q) ≠ 0`!
  have hval0 := hell_all (MvPolynomial.monomial s₀ 1)
  rw [ellFunctional_monomial, one_mul] at hval0
  dsimp only [ellMonVal] at hval0
  rw [hu_s0, ht_s0] at hval0
  change (if ((j₀ : ℤ) - vy₀) % ((m * q : ℕ) : ℤ) = 0 then
      (F (((j₀ : ℤ) - vy₀) / ((m * q : ℕ) : ℤ), ν₀) : ZMod q) else 0) = 0 at hval0
  have hsub_j0 : ((j₀ : ℤ) - vy₀) = (x₀_nat : ℤ) * ((m * q : ℕ) : ℤ) := by
    rw [hj₀_cast]; ring
  have hM_pos : (0 : ℤ) < ((m * q : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hm1 hq1
  rw [hsub_j0, Int.mul_emod_left, if_pos rfl, Int.mul_ediv_cancel _ hM_pos.ne'] at hval0
  -- Now reduce `(F (x₀_nat, ν₀) : ZMod q)` via Lucas periodicity `choose_add_prime_pow_zmod`!
  have hF_mod : (F ((x₀_nat : ℤ), ν₀) : ZMod q) = (b p₀ : ZMod q) := by
    dsimp only [F, evalWeightInt, weightBasisInt]
    push_cast
    rw [Finset.sum_eq_single p₀]
    · dsimp only [x₀_nat]
      rw [intChoose_natCast, Int.cast_natCast]
      have hr0_lt : p₀.1 < q ^ N := by
        have hw := (mem_weightSimplex hq1).mp hp₀_ws
        have : p₀.1 ≤ q * p₀.1 := Nat.le_mul_of_pos_left p₀.1 hq1
        omega
      change (b p₀ : ZMod q) * ((((r₀ + q ^ N).choose p₀.1 : ℕ) : ZMod q) *
          (∏ i : Fin m, (((ν₀ i).choose (p₀.2 i) : ℕ) : ZMod q))) = _
      have hp0_r : p₀.1 = r₀ := rfl
      have hp0_ν : p₀.2 = ν₀ := rfl
      rw [hp0_r, hp0_ν, choose_add_prime_pow_zmod r₀ N r₀ hr0_lt, Nat.choose_self]
      have hprod1 : (∏ i : Fin m, (((ν₀ i).choose (ν₀ i) : ℕ) : ZMod q)) = 1 :=
        Finset.prod_eq_one fun i _ => by simp
      rw [hprod1]; simp
    · intro p hp hne
      dsimp only [x₀_nat]
      rw [intChoose_natCast, Int.cast_natCast]
      have hr_lt : p.1 < q ^ N := by
        have hw := (mem_weightSimplex hq1).mp hp
        have : p.1 ≤ q * p.1 := Nat.le_mul_of_pos_left p.1 hq1
        omega
      rw [choose_add_prime_pow_zmod r₀ N p.1 hr_lt]
      by_cases hle_r : p.1 ≤ r₀
      · by_cases hle_ν : ∀ i : Fin m, p.2 i ≤ ν₀ i
        · have hlt_deg : p.1 + ∑ i : Fin m, p.2 i < r₀ + ∑ i : Fin m, ν₀ i := by
            by_cases heq_r : p.1 = r₀
            · have hex_i : ∃ i : Fin m, p.2 i < ν₀ i := by
                by_contra hall_eq; push Not at hall_eq
                have h2_eq : p.2 = ν₀ := funext fun i => le_antisymm (hle_ν i) (hall_eq i)
                exact hne (Prod.ext heq_r h2_eq)
              rcases hex_i with ⟨i₀, hi₀⟩
              have hlt_sum := Finset.sum_lt_sum (fun i _ => hle_ν i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
              omega
            · have hle_sum : ∑ i : Fin m, p.2 i ≤ ∑ i : Fin m, ν₀ i :=
                Finset.sum_le_sum fun i _ => hle_ν i
              omega
          have hbp0 : (b p : ZMod q) = 0 := by
            by_contra hbnz
            have hmem_Snz : p ∈ S_nz := Finset.mem_filter.mpr ⟨hp, hbnz⟩
            have hmin := hp₀_min p hmem_Snz
            omega
          simp [hbp0]
        · push Not at hle_ν
          rcases hle_ν with ⟨i₀, hi₀⟩
          have h0 : (∏ i : Fin m, (((ν₀ i).choose (p.2 i) : ℕ) : ZMod q)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀)
              (by rw [Nat.choose_eq_zero_of_lt hi₀, Nat.cast_zero])
          simp [h0]
      · push Not at hle_r
        simp [Nat.choose_eq_zero_of_lt hle_r]
    · intro h; exact absurd hp₀_ws h
  rw [hF_mod] at hval0
  exact hbp₀_nz hval0

end CyclicIdealSlabInjectivity

/-! ## Section 2 (Part 2): 카르테시안 $2^m$-중복점(Fat-Point) 아이디얼 환원 및 `O(m 2^m) → O(m)` 붕괴 -/

section CartesianFatPointCollapse

/-- 점 `f : Fin m → R`에서의 극대(이동) 아이디얼 `⟨X_0 - f_0, ..., X_{m-1} - f_{m-1}⟩`. -/
noncomputable def cyclicPointIdeal {R : Type*} [CommRing R] {m : ℕ} (f : Fin m → R) : Ideal (MvPolynomial (Fin m) R) :=
  Ideal.span (Set.range fun i : Fin m => MvPolynomial.X i - MvPolynomial.C (f i))

/-- **정리 130.2 (`cartesian_fat_point_quad_mem`)**:
    임의의 가환환 `R`, 두 벡터 `f₀, f₁ : Fin m → R`, 다중지수 `α : Fin m → ℕ` (`∑ α = D₁`),
    그리고 카르테시안 격자의 **모든** $2^m$개 선택 `ℓ : Fin m → Bool`에 대하여,
    단항 이차식 곱
    $$Q_\alpha(X) = \prod_{i=0}^{m-1} \bigl((X_i - f_{0,i})(X_i - f_{1,i})\bigr)^{\alpha_i}$$
    은 점 `f_ℓ`의 중복점 아이디얼 `(cyclicPointIdeal f_ℓ) ^ D₁`에 동시에 속한다! -/
theorem cartesian_fat_point_quad_mem {R : Type*} [CommRing R] {m D₁ : ℕ}
    (f₀ f₁ : Fin m → R) (α : Fin m → ℕ) (hα : ∑ i : Fin m, α i = D₁)
    (ℓ : Fin m → Bool) :
    let f_ℓ : Fin m → R := fun i => if ℓ i then f₁ i else f₀ i
    (∏ i : Fin m,
        ((MvPolynomial.X i - MvPolynomial.C (f₀ i)) *
          (MvPolynomial.X i - MvPolynomial.C (f₁ i))) ^ (α i)) ∈
      (cyclicPointIdeal f_ℓ) ^ D₁ := by
  intro f_ℓ
  set J := cyclicPointIdeal f_ℓ
  have hfac_mem : ∀ i : Fin m,
      (MvPolynomial.X i - MvPolynomial.C (f₀ i)) *
        (MvPolynomial.X i - MvPolynomial.C (f₁ i)) ∈ J := by
    intro i
    have hgen : MvPolynomial.X i - MvPolynomial.C (f_ℓ i) ∈ J :=
      Ideal.subset_span ⟨i, rfl⟩
    dsimp only [f_ℓ] at hgen
    cases hℓ : ℓ i
    · rw [hℓ] at hgen; simp only [Bool.false_eq_true, ite_false] at hgen
      exact J.mul_mem_right _ hgen
    · rw [hℓ] at hgen; simp only [ite_true] at hgen
      exact J.mul_mem_left _ hgen
  -- Induct over `s : Finset (Fin m)` to prove `∏ i ∈ s, q_i^(α_i) ∈ J^(∑ i ∈ s, α_i)`!
  have hprod_mem : ∀ s : Finset (Fin m),
      (∏ i ∈ s, ((MvPolynomial.X i - MvPolynomial.C (f₀ i)) *
          (MvPolynomial.X i - MvPolynomial.C (f₁ i))) ^ (α i)) ∈
        J ^ (∑ i ∈ s, α i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i₀ s hi₀ ih =>
      rw [Finset.prod_insert hi₀, Finset.sum_insert hi₀, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hfac_mem i₀) (α i₀)) ih
  rw [← hα]
  exact hprod_mem Finset.univ

/-- 카르테시안 중복점 교집합 아이디얼 $\bigcap_{\ell \in \{0,1\}^m} \mathfrak{m}_\ell^{D_1}$ 법으로
    축소 기저 `{2β + η : ∑ β < D₁, η_i ≤ 1}`의 최대 차수 상계:
    `D₁ ≥ 1`이고 `q ≥ m`이면 모든 기저 단항식 `2β + η`의 총차수는 `K = (m + 2) q` 이하이다. -/
theorem cartesian_fat_point_basis_degree_le {m q D₁ : ℕ}
    (hD₁ : 1 ≤ D₁) (hqm : m ≤ q) (h2D₁ : 2 * D₁ ≤ (m + 1) * q)
    (β η : Fin m → ℕ) (hβ : ∑ i : Fin m, β i < D₁) (hη : ∀ i : Fin m, η i ≤ 1) :
    ∑ i : Fin m, (2 * β i + η i) ≤ (m + 2) * q := by
  have hsum_eq : ∑ i : Fin m, (2 * β i + η i) =
      2 * (∑ i : Fin m, β i) + ∑ i : Fin m, η i := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hη_sum : ∑ i : Fin m, η i ≤ m := by
    calc ∑ i : Fin m, η i ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => hη i
      _ = m := by simp
  rw [hsum_eq]
  have hβ_le : ∑ i : Fin m, β i ≤ D₁ - 1 := by omega
  have h1 : 2 * (∑ i : Fin m, β i) + 2 ≤ 2 * D₁ := by omega
  have h2 : (m + 1) * q + q = (m + 2) * q := by ring
  omega

/-- **정리 130.3 (`cartesian_multi_tuple_hadamard_linear_bound`)**:
    Pasten의 이진 분할 상계 `N₀ ≤ (m + 1) * 2 ^ m * N₁` 위에서 $2^m$개의 카르테시안 지수 블록
    (`R_exp = 2 ^ m * N₁`개 행)을 적층하면, 총 행렬 크기 비율 `(N₀ + R_exp) / R_exp`에서
    지수 인자 $2^m$이 항등적으로 약분되어 Hadamard 오차가 `O(m 2^m)`에서 `C * (m + 2) = O(m)`으로 붕괴한다! -/
theorem cartesian_multi_tuple_hadamard_linear_bound
    {m : ℕ} {N₀ N₁ D logQ t h C : ℝ}
    (hN₁ : 0 < N₁) (hD : 0 < D) (hC : 0 ≤ C)
    (hN₀_bound : N₀ ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ m * N₁)
    (hineq : ((2 : ℝ) ^ m * N₁) * (D / 2) * (logQ - t) ≤
      ((2 : ℝ) ^ m * N₁) * (h + (D / ((m : ℝ) + 1)) * t) +
        C * (N₀ + (2 : ℝ) ^ m * N₁) * D) :
    (logQ - t) / 2 ≤ h / D + t / ((m : ℝ) + 1) + C * ((m : ℝ) + 2) := by
  set R_exp : ℝ := (2 : ℝ) ^ m * N₁
  have hR_pos : 0 < R_exp := by positivity
  have hRD_pos : 0 < R_exp * D := mul_pos hR_pos hD
  have hN_tot : N₀ + R_exp ≤ ((m : ℝ) + 2) * R_exp := by
    dsimp only [R_exp] at *
    linarith
  have hC_bound : C * (N₀ + R_exp) * D ≤ C * ((m : ℝ) + 2) * (R_exp * D) := by
    have h1 : C * (N₀ + R_exp) ≤ C * (((m : ℝ) + 2) * R_exp) :=
      mul_le_mul_of_nonneg_left hN_tot hC
    have h2 := mul_le_mul_of_nonneg_right h1 hD.le
    linarith
  have hkey : ((logQ - t) / 2) * (R_exp * D) ≤
      (h / D + t / ((m : ℝ) + 1) + C * ((m : ℝ) + 2)) * (R_exp * D) := by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlhs : R_exp * (D / 2) * (logQ - t) = ((logQ - t) / 2) * (R_exp * D) := by ring
    have hrhs : R_exp * (h + (D / ((m : ℝ) + 1)) * t) + C * ((m : ℝ) + 2) * (R_exp * D) =
        (h / D + t / ((m : ℝ) + 1) + C * ((m : ℝ) + 2)) * (R_exp * D) := by
      field_simp [hD.ne', hm1.ne']
    linarith
  exact le_of_mul_le_mul_right hkey hRD_pos

/-- **정리 130.4 (`cartesian_tuple_sqrt_log_abc_bound`)**:
    카르테시안 $2^m$-튜플 `O(m)` 높이 부등식 아래에서 $m \asymp \sqrt{W / \log W}$를 취하면,
    $\frac{W}{m} + C (m + 2) \ll \sqrt{W \log W}$로 압축되어 $\log\log c$ 상계가
    $\frac{W}{\log W}$에서 **제곱근 장벽 $\sqrt{W \log W}$**로 즉시 강하한다. -/
theorem cartesian_tuple_sqrt_log_abc_bound
    {G W logW m C₁ C₂ : ℝ}
    (hm_pos : 0 < m) (hlogW : 1 ≤ logW)
    (hC₂ : 0 ≤ C₂)
    (hG_bound : G / 2 ≤ C₁ * (W / m) + C₂ * m)
    (hm_lo : Real.sqrt (W / logW) / 2 ≤ m)
    (hm_hi : m ≤ Real.sqrt (W / logW))
    (hW_ge : logW ≤ W) :
    G ≤ (4 * |C₁| + 2 * C₂) * Real.sqrt (W * logW) := by
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one (le_trans hlogW hW_ge)
  have hlogW_pos : 0 < logW := lt_of_lt_of_le zero_lt_one hlogW
  have hsqrt_div_pos : 0 < Real.sqrt (W / logW) := Real.sqrt_pos.mpr (div_pos hW_pos hlogW_pos)
  -- `W / m ≤ 2 * W / sqrt(W / logW) = 2 * sqrt(W * logW)`!
  have hWm : W / m ≤ 2 * Real.sqrt (W * logW) := by
    have h1 : W / m ≤ W / (Real.sqrt (W / logW) / 2) :=
      div_le_div_of_nonneg_left hW_pos.le (half_pos hsqrt_div_pos) hm_lo
    have h2 : W / (Real.sqrt (W / logW) / 2) = 2 * Real.sqrt (W * logW) := by
      have hsq : Real.sqrt (W / logW) * Real.sqrt (W * logW) = W := by
        rw [← Real.sqrt_mul (div_nonneg hW_pos.le hlogW_pos.le)]
        have hmul_eq : W / logW * (W * logW) = W ^ 2 := by
          field_simp [hlogW_pos.ne']
        rw [hmul_eq, Real.sqrt_sq hW_pos.le]
      field_simp [hsqrt_div_pos.ne']
      linarith
    linarith
  -- `m ≤ sqrt(W / logW) ≤ sqrt(W * logW)` since `1 ≤ logW`!
  have hm_sqrt : m ≤ Real.sqrt (W * logW) := by
    have hle_prod : W / logW ≤ W * logW := by
      rw [div_le_iff₀ hlogW_pos]
      have hsq_ge : 1 ≤ logW * logW := by nlinarith
      nlinarith
    exact le_trans hm_hi (Real.sqrt_le_sqrt hle_prod)
  have hC1_le : C₁ * (W / m) ≤ |C₁| * (2 * Real.sqrt (W * logW)) := by
    calc C₁ * (W / m) ≤ |C₁| * (W / m) :=
          mul_le_mul_of_nonneg_right (le_abs_self C₁) (div_nonneg hW_pos.le hm_pos.le)
      _ ≤ |C₁| * (2 * Real.sqrt (W * logW)) :=
          mul_le_mul_of_nonneg_left hWm (abs_nonneg C₁)
  have hC2_le : C₂ * m ≤ C₂ * Real.sqrt (W * logW) :=
    mul_le_mul_of_nonneg_left hm_sqrt hC₂
  linarith

end CartesianFatPointCollapse

/-! ## Section 3 (Part 3): 슬래브 높이 행렬식 부등식 (`SlabHeightDeterminantInequality`) -/

section SlabHeightDeterminantInequality

/-- 등비수열 유한합 보조정리: `∑ k ∈ range D, 2 ^ k < 2 ^ D`. -/
private lemma sum_two_pow_lt (D : ℕ) : ∑ k ∈ Finset.range D, 2 ^ k < 2 ^ D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ]
    omega

/-- 유한 단체 `simplexFin m D`의 원소 개수에 대한 지수 상계:
    `(simplexFin m D).card ≤ 2 ^ (D + m)`. -/
private lemma card_simplexFin_le_two_pow :
    ∀ (m D : ℕ), (simplexFin m D).card ≤ 2 ^ (D + m) := by
  intro m
  induction m with
  | zero =>
    intro D
    have hcard : (simplexFin 0 D).card ≤ Fintype.card (Fin 0 → ℕ) := Finset.card_le_univ _
    have h1 : Fintype.card (Fin 0 → ℕ) = 1 := by simp
    have hpos : 1 ≤ 2 ^ (D + 0) := Nat.one_le_pow _ _ (by omega)
    omega
  | succ m ih =>
    intro D
    let T := (Finset.range D).sigma (fun a => simplexFin m (D - a))
    have hcard_le : (simplexFin (m + 1) D).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun ν => ⟨ν 0, Fin.tail ν⟩) ?_ ?_
      · intro ν hν
        simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_range, mem_simplexFin] at hν ⊢
        have hsum : ν 0 + ∑ i : Fin m, Fin.tail ν i = ∑ j : Fin (m + 1), ν j :=
          (Fin.sum_univ_succ ν).symm
        exact ⟨by omega, by omega⟩
      · intro ν₁ _ ν₂ _ heq
        have h0 : ν₁ 0 = ν₂ 0 := congrArg Sigma.fst heq
        have ht : Fin.tail ν₁ = Fin.tail ν₂ := congrArg Sigma.snd heq
        rw [← Fin.cons_self_tail ν₁, ← Fin.cons_self_tail ν₂, h0, ht]
    rw [Finset.card_sigma] at hcard_le
    have hsum_le : ∑ a ∈ Finset.range D, (simplexFin m (D - a)).card ≤
        ∑ k ∈ Finset.range D, 2 ^ (k + 1 + m) := by
      calc ∑ a ∈ Finset.range D, (simplexFin m (D - a)).card
          ≤ ∑ a ∈ Finset.range D, 2 ^ (D - a + m) :=
            Finset.sum_le_sum fun a _ => ih (D - a)
        _ = ∑ k ∈ Finset.range D, 2 ^ (k + 1 + m) := by
            -- Reverse index `a ↦ D - 1 - a`
            refine Finset.sum_bij (fun a _ => D - 1 - a) ?_ ?_ ?_ ?_
            · intro a ha; have := Finset.mem_range.mp ha; exact Finset.mem_range.mpr (by omega)
            · intro a₁ ha₁ a₂ ha₂ heq
              have := Finset.mem_range.mp ha₁
              have := Finset.mem_range.mp ha₂
              omega
            · intro b hb
              have := Finset.mem_range.mp hb
              exact ⟨D - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
            · intro a ha
              have := Finset.mem_range.mp ha
              congr 1; omega
    have hgeom : ∑ k ∈ Finset.range D, 2 ^ (k + 1 + m) < 2 ^ (D + (m + 1)) := by
      have hfac : ∑ k ∈ Finset.range D, 2 ^ (k + 1 + m) =
          2 ^ (m + 1) * ∑ k ∈ Finset.range D, 2 ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← pow_add]; congr 1; omega
      rw [hfac, show D + (m + 1) = (m + 1) + D by omega, _root_.pow_add 2 (m + 1) D]
      exact Nat.mul_lt_mul_of_pos_left (sum_two_pow_lt D) (Nat.two_pow_pos (m + 1))
    omega

/-- 이진 분할 상계 (`ν = 2 β + η`): `D = (m + 1) * q`, `D₁ = (D + 1) / 2`일 때
    `N₀ = (weightSimplex m q D).card ≤ (m + 1) * 2 ^ m * (simplexFin m D₁).card`. -/
lemma card_weightSimplex_le_mul_two_pow_halfSimplex {m q : ℕ} (hq : 1 ≤ q) :
    (weightSimplex m q ((m + 1) * q)).card ≤
      (m + 1) * 2 ^ m * (simplexFin m (((m + 1) * q + 1) / 2)).card := by
  set D := (m + 1) * q
  set D₁ := (D + 1) / 2
  let Target : Finset (Fin (m + 1) × ((Fin m → Bool) × (Fin m → ℕ))) :=
    Finset.univ ×ˢ (Finset.univ ×ˢ simplexFin m D₁)
  have hcard_T : Target.card = (m + 1) * 2 ^ m * (simplexFin m D₁).card := by
    simp only [Target, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_bool]
    ring
  rw [← hcard_T]
  let binMap : ℕ × (Fin m → ℕ) → Fin (m + 1) × ((Fin m → Bool) × (Fin m → ℕ)) :=
    fun p => (⟨p.1 % (m + 1), Nat.mod_lt _ (by omega)⟩,
      (fun i => decide (p.2 i % 2 = 1), fun i => p.2 i / 2))
  refine Finset.card_le_card_of_injOn binMap ?_ ?_
  · intro p hp
    have hw := (mem_weightSimplex hq).mp (Finset.mem_coe.mp hp)
    simp only [Finset.mem_coe, Target, Finset.mem_product, Finset.mem_univ, true_and, mem_simplexFin]
    have h2sum : 2 * (∑ i : Fin m, p.2 i / 2) ≤ ∑ i : Fin m, p.2 i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Nat.mul_div_le (p.2 i) 2
    dsimp only [binMap, D₁, D] at *; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have hw₁ := (mem_weightSimplex hq).mp (Finset.mem_coe.mp hp₁)
    have hw₂ := (mem_weightSimplex hq).mp (Finset.mem_coe.mp hp₂)
    have hr₁ : p₁.1 < m + 1 := by
      by_contra hge; push Not at hge
      have : (m + 1) * q ≤ q * p₁.1 := by rw [mul_comm q p₁.1]; exact Nat.mul_le_mul_right q hge
      dsimp only [D] at *; omega
    have hr₂ : p₂.1 < m + 1 := by
      by_contra hge; push Not at hge
      have : (m + 1) * q ≤ q * p₂.1 := by rw [mul_comm q p₂.1]; exact Nat.mul_le_mul_right q hge
      dsimp only [D] at *; omega
    have heq_r : p₁.1 = p₂.1 := by
      have hfst : p₁.1 % (m + 1) = p₂.1 % (m + 1) := congrArg (fun z => z.1.val) heq
      rwa [Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hfst
    have heq_b : (fun i => decide (p₁.2 i % 2 = 1)) = (fun i => decide (p₂.2 i % 2 = 1)) :=
      congrArg (fun z => z.2.1) heq
    have heq_d : (fun i => p₁.2 i / 2) = (fun i => p₂.2 i / 2) :=
      congrArg (fun z => z.2.2) heq
    refine Prod.ext heq_r (funext fun i => ?_)
    have hd_i : p₁.2 i / 2 = p₂.2 i / 2 := congrFun heq_d i
    have hb_i : decide (p₁.2 i % 2 = 1) = decide (p₂.2 i % 2 = 1) := congrFun heq_b i
    have hm_i : p₁.2 i % 2 = p₂.2 i % 2 := by
      have hlt1 : p₁.2 i % 2 < 2 := Nat.mod_lt _ (by omega)
      have hlt2 : p₂.2 i % 2 < 2 := Nat.mod_lt _ (by omega)
      by_cases h1 : p₁.2 i % 2 = 1
      · simp only [h1, decide_true, Bool.true_eq, decide_eq_true_eq] at hb_i
        omega
      · simp only [h1, decide_false, Bool.false_eq, decide_eq_false_iff_not] at hb_i
        omega
    have hdiv1 := Nat.div_add_mod (p₁.2 i) 2
    have hdiv2 := Nat.div_add_mod (p₂.2 i) 2
    omega

/-- 단일 슬래브 $S = V \cup (V + e')$의 명시적 유한집합 정의 (`K = (m + 2) * q`, `M = m * q`):
    `{(x, y) | -K ≤ x ≤ K, ∑ y ≤ K, 0 ≤ M * x + v · y < K + M}`. -/
def slabS (m q : ℕ) (v : Fin m → ℤ) : Finset (ℤ × (Fin m → ℕ)) :=
  let K : ℕ := (m + 1) * q + q
  let M : ℤ := ((m * q : ℕ) : ℤ)
  (Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ simplexFin m (K + 1)).filter fun xy =>
    0 ≤ M * xy.1 + ∑ i : Fin m, v i * (xy.2 i : ℤ) ∧
    M * xy.1 + ∑ i : Fin m, v i * (xy.2 i : ℤ) < (K : ℤ) + M

private lemma mem_slabS_of_bounds {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (v : Fin m → ℤ) (hv_bound : ∀ i : Fin m, 2 * (v i).natAbs ≤ m * q)
    (x : ℤ) (y : Fin m → ℕ)
    (hy : ∑ i : Fin m, y i ≤ (m + 1) * q + q)
    (hlo : 0 ≤ ((m * q : ℕ) : ℤ) * x + ∑ i : Fin m, v i * (y i : ℤ))
    (hhi : ((m * q : ℕ) : ℤ) * x + ∑ i : Fin m, v i * (y i : ℤ) <
      (((m + 1) * q + q : ℕ) : ℤ) + ((m * q : ℕ) : ℤ)) :
    (x, y) ∈ slabS m q v := by
  set K : ℕ := (m + 1) * q + q
  set M : ℤ := ((m * q : ℕ) : ℤ)
  have hM_ge4 : (4 : ℤ) ≤ M := by
    dsimp only [M]; exact_mod_cast Nat.mul_le_mul hm hq
  -- Bound `2 * |v · y| ≤ M * K`!
  have hvy_abs : 2 * |∑ i : Fin m, v i * (y i : ℤ)| ≤ M * (K : ℤ) := by
    have htri : |∑ i : Fin m, v i * (y i : ℤ)| ≤ ∑ i : Fin m, |v i * (y i : ℤ)| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : 2 * ∑ i : Fin m, |v i * (y i : ℤ)| ≤ M * ∑ i : Fin m, (y i : ℤ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, Int.abs_eq_natAbs (v i), abs_of_nonneg (Nat.cast_nonneg (y i))]
      have hvi : (2 : ℤ) * ((v i).natAbs : ℤ) ≤ M := by
        dsimp only [M]; exact_mod_cast hv_bound i
      have hy_nn : (0 : ℤ) ≤ (y i : ℤ) := Nat.cast_nonneg _
      nlinarith
    have hy_cast : ∑ i : Fin m, (y i : ℤ) ≤ (K : ℤ) := by exact_mod_cast hy
    nlinarith
  have hvy_lo : -(M * (K : ℤ)) ≤ 2 * (∑ i : Fin m, v i * (y i : ℤ)) := by
    have := neg_abs_le (∑ i : Fin m, v i * (y i : ℤ)); linarith
  have hvy_hi : 2 * (∑ i : Fin m, v i * (y i : ℤ)) ≤ M * (K : ℤ) := by
    have := le_abs_self (∑ i : Fin m, v i * (y i : ℤ)); linarith
  have hx_lo : -(K : ℤ) ≤ x := by
    have h1 : -M * (K : ℤ) ≤ 2 * M * x := by linarith
    have h2 : 2 * M * (-(K : ℤ) - 1) < -M * (K : ℤ) := by
      have hK_nn : (0 : ℤ) ≤ (K : ℤ) := Nat.cast_nonneg _
      nlinarith
    have h3 : 2 * M * (-(K : ℤ) - 1) < 2 * M * x := lt_of_lt_of_le h2 h1
    have hlt : -(K : ℤ) - 1 < x := by
      by_contra hle; push Not at hle
      have : 2 * M * x ≤ 2 * M * (-(K : ℤ) - 1) := by nlinarith
      linarith
    omega
  have hx_hi : x ≤ (K : ℤ) := by
    have hK_pos : (1 : ℤ) ≤ (K : ℤ) := by dsimp only [K]; omega
    have h1 : 2 * M * x < 2 * (K : ℤ) + 2 * M + M * (K : ℤ) := by linarith
    have h2 : 2 * (K : ℤ) + 2 * M + M * (K : ℤ) ≤ 2 * M * ((K : ℤ) + 1) := by
      -- Since `M ≥ 4` and `K ≥ 1`, `2 K ≤ (M - 2) K ≤ M K`!
      nlinarith
    have hlt : x < (K : ℤ) + 1 := by
      by_contra hge; push Not at hge
      have : 2 * M * ((K : ℤ) + 1) ≤ 2 * M * x := by nlinarith
      linarith
    omega
  simp only [slabS, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_simplexFin]
  exact ⟨⟨⟨hx_lo, hx_hi⟩, by omega⟩, hlo, hhi⟩

private lemma slabS_coord_bounds {m q : ℕ} {v : Fin m → ℤ} {s : ℤ × (Fin m → ℕ)}
    (hs : s ∈ slabS m q v) :
    let K := (m + 1) * q + q
    0 ≤ s.1 + (K : ℤ) ∧ (s.1 + (K : ℤ)).toNat ≤ 2 * K ∧ ∑ i : Fin m, s.2 i ≤ K := by
  intro K
  simp only [slabS, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_simplexFin] at hs
  rcases hs with ⟨⟨⟨hx1, hx2⟩, hy⟩, _⟩
  refine ⟨by omega, by omega, by omega⟩

/-- 슬래브 $S = V \cup (V + e')$ 위에서 가중 이항 블록 $A$와 지수-이항 블록 $C$의 결합 선형독립성! -/
private lemma slab_joint_linear_indep {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime)
    (v : Fin m → ℤ) (hv_mod : ∀ i : Fin m, v i % (m : ℤ) = (i.val : ℤ))
    (hv_bound : ∀ i : Fin m, 2 * (v i).natAbs ≤ m * q)
    (z : ℚ) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (f : Fin m → ℚ) (hf0 : ∀ i : Fin m, f i ≠ 0)
    (cA : ℕ × (Fin m → ℕ) → ℚ) (cC : (Fin m → ℕ) → ℚ)
    (hrel : ∀ s ∈ slabS m q v,
      (∑ p ∈ weightSimplex m q ((m + 1) * q),
        cA p * (intChoose (s.1 + (((m + 1) * q + q : ℕ) : ℤ)) p.1 : ℚ) *
          ∏ i : Fin m, ((s.2 i).choose (p.2 i) : ℚ)) +
      z ^ (s.1 + (((m + 1) * q + q : ℕ) : ℤ)).toNat * (∏ i : Fin m, (f i) ^ (s.2 i)) *
        (∑ β ∈ simplexFin m (((m + 1) * q + 1) / 2),
          cC β * ∏ i : Fin m, ((s.2 i).choose (β i) : ℚ)) = 0) :
    (∀ p ∈ weightSimplex m q ((m + 1) * q), cA p = 0) ∧
    (∀ β ∈ simplexFin m (((m + 1) * q + 1) / 2), cC β = 0) := by
  classical
  have hq2 : 2 ≤ q := hq.two_le
  have hq1 : 1 ≤ q := hq.pos
  set D : ℕ := (m + 1) * q
  set K : ℕ := D + q
  set D₁ : ℕ := (D + 1) / 2
  set W := weightSimplex m q D
  -- Step 1: Express shifted `P_shift(x, y)` as `evalWeightRat m q D cA_un x y` via `intChoose_shift_nat`!
  let cA_un : ℕ × (Fin m → ℕ) → ℚ := fun q_p =>
    ∑ p ∈ W, if p.2 = q_p.2 ∧ q_p.1 ≤ p.1 then cA p * (K.choose (p.1 - q_p.1) : ℚ) else 0
  have hP_eq : ∀ (x : ℤ) (y : Fin m → ℕ),
      (∑ p ∈ W, cA p * (intChoose (x + (K : ℤ)) p.1 : ℚ) *
        ∏ i : Fin m, ((y i).choose (p.2 i) : ℚ)) =
      evalWeightRat m q D cA_un x y := by
    intro x y
    dsimp only [evalWeightRat, cA_un]
    have hrhs_comm :
        (∑ q_p ∈ W, (∑ p ∈ W, if p.2 = q_p.2 ∧ q_p.1 ≤ p.1 then
            cA p * (K.choose (p.1 - q_p.1) : ℚ) else 0) *
          (intChoose x q_p.1 : ℚ) * ∏ i : Fin m, ((y i).choose (q_p.2 i) : ℚ)) =
        ∑ p ∈ W, ∑ q_p ∈ W,
          if p.2 = q_p.2 ∧ q_p.1 ≤ p.1 then
            cA p * (K.choose (p.1 - q_p.1) : ℚ) * (intChoose x q_p.1 : ℚ) *
              ∏ i : Fin m, ((y i).choose (q_p.2 i) : ℚ)
          else 0 := by
      conv_lhs =>
        arg 2; ext q_p
        rw [Finset.sum_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q_p _ => ?_
      split_ifs <;> ring
    rw [hrhs_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [intChoose_shift_nat x K p.1]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_filter_add_sum_filter_not W (fun q_p => p.2 = q_p.2 ∧ q_p.1 ≤ p.1)]
    have h0 : (∑ q_p ∈ W.filter (fun q_p => ¬ (p.2 = q_p.2 ∧ q_p.1 ≤ p.1)),
        if p.2 = q_p.2 ∧ q_p.1 ≤ p.1 then
          cA p * (K.choose (p.1 - q_p.1) : ℚ) * (intChoose x q_p.1 : ℚ) *
            ∏ i : Fin m, ((y i).choose (q_p.2 i) : ℚ)
        else 0) = 0 :=
      Finset.sum_eq_zero fun q_p hqp => by simp [(Finset.mem_filter.mp hqp).2]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun j _ => (j, p.2)) ?_ ?_ ?_ ?_
    · intro j hj
      have hj_le : j ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hw := (mem_weightSimplex hq1).mp hp
      have hqj : q * j ≤ q * p.1 := Nat.mul_le_mul_left q hj_le
      exact Finset.mem_filter.mpr ⟨(mem_weightSimplex hq1).mpr (by dsimp only; omega), ⟨rfl, hj_le⟩⟩
    · intro j₁ _ j₂ _ heq; exact (Prod.mk.inj heq).1
    · intro q_p hqp
      rcases (Finset.mem_filter.mp hqp).2 with ⟨h2, hle⟩
      exact ⟨q_p.1, Finset.mem_range.mpr (by omega), Prod.ext rfl h2⟩
    · intro j hj
      have hj_le : j ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [hj_le, and_self, ↓reduceIte]; ring
  -- Step 2: Twisted forward difference `evalWeightRat m q D cA_un (x + 1) y - z * evalWeightRat m q D cA_un x y = 0` on `V`!
  have htwist_van : ∀ (x : ℤ) (y : Fin m → ℕ),
      ∑ i : Fin m, y i ≤ K →
      0 ≤ ((m * q : ℕ) : ℤ) * x + ∑ i : Fin m, v i * (y i : ℤ) →
      ((m * q : ℕ) : ℤ) * x + ∑ i : Fin m, v i * (y i : ℤ) < (K : ℤ) →
      evalWeightRat m q D cA_un (x + 1) y - z * evalWeightRat m q D cA_un x y = 0 := by
    intro x y hyK hlo hhi
    have hM_pos : (0 : ℤ) < ((m * q : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos (by omega) hq1
    have hs0 : (x, y) ∈ slabS m q v :=
      mem_slabS_of_bounds hm hq2 v hv_bound x y hyK hlo (by linarith)
    have hs1 : (x + 1, y) ∈ slabS m q v :=
      mem_slabS_of_bounds hm hq2 v hv_bound (x + 1) y hyK
        (by linarith) (by linarith)
    have heq0 := hrel (x, y) hs0
    have heq1 := hrel (x + 1, y) hs1
    dsimp only at heq0 heq1
    change (∑ p ∈ W, cA p * (intChoose (x + (K : ℤ)) p.1 : ℚ) *
        ∏ i : Fin m, ((y i).choose (p.2 i) : ℚ)) +
      z ^ (x + (K : ℤ)).toNat * (∏ i : Fin m, (f i) ^ (y i)) *
        (∑ β ∈ simplexFin m D₁, cC β * ∏ i : Fin m, ((y i).choose (β i) : ℚ)) = 0 at heq0
    change (∑ p ∈ W, cA p * (intChoose (x + 1 + (K : ℤ)) p.1 : ℚ) *
        ∏ i : Fin m, ((y i).choose (p.2 i) : ℚ)) +
      z ^ (x + 1 + (K : ℤ)).toNat * (∏ i : Fin m, (f i) ^ (y i)) *
        (∑ β ∈ simplexFin m D₁, cC β * ∏ i : Fin m, ((y i).choose (β i) : ℚ)) = 0 at heq1
    rw [hP_eq x y] at heq0
    rw [hP_eq (x + 1) y] at heq1
    have hxK_nn : 0 ≤ x + (K : ℤ) := (slabS_coord_bounds hs0).1
    have htn : (x + 1 + (K : ℤ)).toNat = (x + (K : ℤ)).toNat + 1 := by omega
    rw [htn, _root_.pow_succ'] at heq1
    linear_combination heq1 - z * heq0
  -- Step 3: Express `evalWeightRat m q D cA_un (x + 1) y - z * evalWeightRat m q D cA_un x y` as `evalWeightRat m q D d_coeff x y`!
  let d_coeff : ℕ × (Fin m → ℕ) → ℚ := fun p =>
    (1 - z) * cA_un p + if (p.1 + 1, p.2) ∈ W then cA_un (p.1 + 1, p.2) else 0
  have hd_eq : ∀ (x : ℤ) (y : Fin m → ℕ),
      evalWeightRat m q D cA_un (x + 1) y - z * evalWeightRat m q D cA_un x y =
        evalWeightRat m q D d_coeff x y := by
    intro x y
    dsimp only [evalWeightRat, d_coeff]
    have hstep : ∀ r : ℕ, (intChoose (x + 1) r : ℚ) - z * (intChoose x r : ℚ) =
        (1 - z) * (intChoose x r : ℚ) +
          if r = 0 then 0 else (intChoose x (r - 1) : ℚ) := by
      intro r
      cases r with
      | zero => simp only [intChoose_zero_right, ↓reduceIte, Int.cast_one]; ring
      | succ r' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have h1 : (intChoose (x + 1) (r' + 1) : ℚ) =
            (intChoose x (r' + 1) : ℚ) + (intChoose x r' : ℚ) := by
          have := intChoose_succ_sub x r'
          exact_mod_cast (by omega : intChoose (x + 1) (r' + 1) = intChoose x (r' + 1) + intChoose x r')
        rw [h1]; ring
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hlhs : (∑ p ∈ W, (cA_un p * (intChoose (x + 1) p.1 : ℚ) *
          (∏ i : Fin m, ((y i).choose (p.2 i) : ℚ)) -
        z * (cA_un p * (intChoose x p.1 : ℚ) *
          (∏ i : Fin m, ((y i).choose (p.2 i) : ℚ))))) =
        (∑ p ∈ W, (1 - z) * cA_un p * (intChoose x p.1 : ℚ) *
          (∏ i : Fin m, ((y i).choose (p.2 i) : ℚ))) +
        (∑ p ∈ W, if p.1 = 0 then 0 else cA_un p * (intChoose x (p.1 - 1) : ℚ) *
          (∏ i : Fin m, ((y i).choose (p.2 i) : ℚ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hs := hstep p.1
      have hcomb : cA_un p * (intChoose (x + 1) p.1 : ℚ) * (∏ i : Fin m, ((y i).choose (p.2 i) : ℚ)) -
          z * (cA_un p * (intChoose x p.1 : ℚ) * (∏ i : Fin m, ((y i).choose (p.2 i) : ℚ))) =
          cA_un p * ((intChoose (x + 1) p.1 : ℚ) - z * (intChoose x p.1 : ℚ)) *
            (∏ i : Fin m, ((y i).choose (p.2 i) : ℚ)) := by ring
      rw [hcomb, hs]
      split_ifs <;> ring
    rw [hlhs]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    -- Bijection between `{p ∈ W | p.1 ≠ 0}` and `{q_p ∈ W | (q_p.1 + 1, q_p.2) ∈ W}` via `q_p ↦ (q_p.1 + 1, q_p.2)`!
    have hshift_sum :
        (∑ p ∈ W, if p.1 = 0 then 0 else cA_un p * (intChoose x (p.1 - 1) : ℚ) *
          (∏ i : Fin m, ((y i).choose (p.2 i) : ℚ))) =
        ∑ q_p ∈ W, (if (q_p.1 + 1, q_p.2) ∈ W then cA_un (q_p.1 + 1, q_p.2) else 0) *
          (intChoose x q_p.1 : ℚ) * (∏ i : Fin m, ((y i).choose (q_p.2 i) : ℚ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not W (fun p => p.1 = 0)]
      have h0_part : (∑ p ∈ W.filter (fun p => p.1 = 0),
          if p.1 = 0 then (0 : ℚ) else cA_un p * (intChoose x (p.1 - 1) : ℚ) *
            (∏ i : Fin m, ((y i).choose (p.2 i) : ℚ))) = 0 :=
        Finset.sum_eq_zero fun p hp => by simp [(Finset.mem_filter.mp hp).2]
      rw [h0_part, zero_add]
      rw [← Finset.sum_filter_add_sum_filter_not W (fun q_p => (q_p.1 + 1, q_p.2) ∈ W)]
      have hnot_part : (∑ q_p ∈ W.filter (fun q_p => ¬ (q_p.1 + 1, q_p.2) ∈ W),
          (if (q_p.1 + 1, q_p.2) ∈ W then cA_un (q_p.1 + 1, q_p.2) else 0) *
            (intChoose x q_p.1 : ℚ) * (∏ i : Fin m, ((y i).choose (q_p.2 i) : ℚ))) = 0 :=
        Finset.sum_eq_zero fun q_p hqp => by simp [(Finset.mem_filter.mp hqp).2]
      rw [hnot_part, add_zero]
      refine Finset.sum_bij (fun p _ => (p.1 - 1, p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpW, hp_ne0⟩
        have hw := (mem_weightSimplex hq1).mp hpW
        have hsub_le : q * (p.1 - 1) ≤ q * p.1 := Nat.mul_le_mul_left q (Nat.sub_le _ _)
        refine Finset.mem_filter.mpr ⟨(mem_weightSimplex hq1).mpr (by dsimp only; omega), ?_⟩
        have heq_p : (p.1 - 1 + 1, p.2) = p := Prod.ext (by omega) rfl
        rwa [heq_p]
      · intro p₁ hp₁ p₂ hp₂ heq
        have hne₁ := (Finset.mem_filter.mp hp₁).2
        have hne₂ := (Finset.mem_filter.mp hp₂).2
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Prod.ext (by omega) h2
      · intro q_p hqp
        rcases Finset.mem_filter.mp hqp with ⟨_, hsuccW⟩
        exact ⟨(q_p.1 + 1, q_p.2), Finset.mem_filter.mpr ⟨hsuccW, by simp⟩,
          Prod.ext (by omega) rfl⟩
      · intro p hp
        have hne := (Finset.mem_filter.mp hp).2
        have hpW := (Finset.mem_filter.mp hp).1
        have heq_p : (p.1 - 1 + 1, p.2) = p := Prod.ext (by omega) rfl
        simp [hne, heq_p, hpW]
    exact hshift_sum
  -- Apply Theorem 130.1 (`cyclic_ideal_slab_injectivity`) to `d_coeff`!
  have hd_zero : ∀ p ∈ W, d_coeff p = 0 := by
    refine cyclic_ideal_slab_injectivity hm hq v hv_mod d_coeff ?_
    intro x y hyK hlo hhi
    rw [← hd_eq x y]
    exact htwist_van x y hyK hlo hhi
  -- Deduce `cA_un = 0` on `W` by picking maximal `p.1`!
  have hcA_un_zero : ∀ p ∈ W, cA_un p = 0 := by
    by_contra hnot; push Not at hnot
    let S_nz := W.filter (fun p => cA_un p ≠ 0)
    have hne : S_nz.Nonempty := by
      rcases hnot with ⟨p, hpW, hnz⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨hpW, hnz⟩⟩
    obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := S_nz.exists_max_image Prod.fst hne
    rcases Finset.mem_filter.mp hp₀_mem with ⟨hp₀W, hp₀_nz⟩
    have hd0 := hd_zero p₀ hp₀W
    dsimp only [d_coeff] at hd0
    have hsucc0 : (if (p₀.1 + 1, p₀.2) ∈ W then cA_un (p₀.1 + 1, p₀.2) else 0) = 0 := by
      split_ifs with hmem
      · by_contra hnz
        have hmax := hp₀_max (p₀.1 + 1, p₀.2) (Finset.mem_filter.mpr ⟨hmem, hnz⟩)
        dsimp only at hmax; omega
      · rfl
    rw [hsucc0, add_zero] at hd0
    have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    exact hp₀_nz ((mul_eq_zero.mp hd0).resolve_left h1z_ne)
  -- Deduce `cA = 0` on `W` by picking maximal `p.1` in `{p ∈ W | cA p ≠ 0}`!
  have hcA_zero : ∀ p ∈ W, cA p = 0 := by
    by_contra hnot; push Not at hnot
    let S_nz := W.filter (fun p => cA p ≠ 0)
    have hne : S_nz.Nonempty := by
      rcases hnot with ⟨p, hpW, hnz⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨hpW, hnz⟩⟩
    obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := S_nz.exists_max_image Prod.fst hne
    rcases Finset.mem_filter.mp hp₀_mem with ⟨hp₀W, hp₀_nz⟩
    have hun0 := hcA_un_zero p₀ hp₀W
    dsimp only [cA_un] at hun0
    rw [Finset.sum_eq_single p₀] at hun0
    · simp only [le_refl, and_self, ↓reduceIte, Nat.sub_self,
        Nat.choose_zero_right, Nat.cast_one, mul_one] at hun0
      exact hp₀_nz hun0
    · intro p hpW hp_ne
      split_ifs with hcond
      · rcases hcond with ⟨h2, hle⟩
        have hne_1 : p.1 ≠ p₀.1 := fun h1 => hp_ne (Prod.ext h1 h2)
        have hlt : p₀.1 < p.1 := lt_of_le_of_ne hle hne_1.symm
        have hc0 : cA p = 0 := by
          by_contra hnz
          have hmax := hp₀_max p (Finset.mem_filter.mpr ⟨hpW, hnz⟩)
          omega
        rw [hc0, zero_mul]
      · rfl
    · intro hnot_mem; exact absurd hp₀W hnot_mem
  -- Step 4: Since `cA = 0` on `W`, `G(y) = 0` for every `y` with `∑ y ≤ K` (choosing `x = -((v · y) / M)`)!
  have hG_van : ∀ y : Fin m → ℕ, ∑ i : Fin m, y i ≤ K →
      (∑ β ∈ simplexFin m D₁, cC β * ∏ i : Fin m, ((y i).choose (β i) : ℚ)) = 0 := by
    intro y hyK
    set M : ℤ := ((m * q : ℕ) : ℤ)
    have hM_pos : 0 < M := by dsimp only [M]; exact_mod_cast Nat.mul_pos (by omega) hq1
    set vy : ℤ := ∑ i : Fin m, v i * (y i : ℤ)
    set x : ℤ := -(vy / M)
    have hMx_vy : M * x + vy = vy % M := by
      rw [Int.emod_def]; dsimp only [x]; ring
    have hlo : 0 ≤ M * x + vy := by
      rw [hMx_vy]; exact Int.emod_nonneg vy hM_pos.ne'
    have hhi_M : M * x + vy < M := by
      rw [hMx_vy]; exact Int.emod_lt_of_pos vy hM_pos
    have hM_lt_K : M < (K : ℤ) := by
      dsimp only [M, K, D]; exact_mod_cast (by nlinarith : m * q < (m + 1) * q + q)
    have hs : (x, y) ∈ slabS m q v :=
      mem_slabS_of_bounds hm hq2 v hv_bound x y hyK hlo (by linarith)
    have heq := hrel (x, y) hs
    have hA0 : (∑ p ∈ W, cA p * (intChoose (x + (K : ℤ)) p.1 : ℚ) *
        ∏ i : Fin m, ((y i).choose (p.2 i) : ℚ)) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [hcA_zero p hp, zero_mul, zero_mul]
    dsimp only at heq
    change (∑ p ∈ W, cA p * (intChoose (x + (K : ℤ)) p.1 : ℚ) *
        ∏ i : Fin m, ((y i).choose (p.2 i) : ℚ)) +
      z ^ (x + (K : ℤ)).toNat * (∏ i : Fin m, (f i) ^ (y i)) *
        (∑ β ∈ simplexFin m D₁, cC β * ∏ i : Fin m, ((y i).choose (β i) : ℚ)) = 0 at heq
    rw [hA0, zero_add] at heq
    have hfac_ne : z ^ (x + (K : ℤ)).toNat * (∏ i : Fin m, (f i) ^ (y i)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hz0) (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hf0 i))
    exact (mul_eq_zero.mp heq).resolve_left hfac_ne
  -- Triangular induction on `∑ β` gives `cC β = 0` for all `β ∈ simplexFin m D₁`!
  have hcC_zero : ∀ β ∈ simplexFin m D₁, cC β = 0 := by
    have hstrong : ∀ s_deg : ℕ, ∀ β ∈ simplexFin m D₁, ∑ i : Fin m, β i = s_deg → cC β = 0 := by
      intro s_deg
      induction s_deg using Nat.strong_induction_on with
      | ind s_deg ih =>
        intro β hβ hs_deg
        have hβ_lt : ∑ i : Fin m, β i < D₁ := mem_simplexFin.mp hβ
        have hβ_le_K : ∑ i : Fin m, β i ≤ K := by dsimp only [D₁, K, D] at *; omega
        have hev := hG_van β hβ_le_K
        rw [Finset.sum_eq_single β] at hev
        · have h1 : (∏ i : Fin m, ((β i).choose (β i) : ℚ)) = 1 :=
            Finset.prod_eq_one fun i _ => by simp
          rw [h1, mul_one] at hev; exact hev
        · intro β' hβ' hne
          by_cases hlt : ∑ i : Fin m, β' i < s_deg
          · rw [ih (∑ i : Fin m, β' i) hlt β' hβ' rfl, zero_mul]
          · have hex : ∃ i : Fin m, β i < β' i := by
              by_contra hle_all; push Not at hle_all
              have hle_sum : ∑ i : Fin m, β' i ≤ ∑ i : Fin m, β i :=
                Finset.sum_le_sum fun i _ => hle_all i
              have hex_lt : ∃ i : Fin m, β' i < β i := by
                by_contra heq_all; push Not at heq_all
                exact hne (funext fun i => le_antisymm (hle_all i) (heq_all i))
              rcases hex_lt with ⟨i₀, hi₀⟩
              have hlt_s := Finset.sum_lt_sum (fun i _ => hle_all i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
              omega
            rcases hex with ⟨i₀, hi₀⟩
            have h0 : (∏ i : Fin m, ((β i).choose (β' i) : ℚ)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
            rw [h0, mul_zero]
        · intro hnot; exact absurd hβ hnot
    intro β hβ; exact hstrong (∑ i : Fin m, β i) β hβ rfl
  exact ⟨hcA_zero, hcC_zero⟩

/-- 슬래브 행렬의 행 인덱스 타입 `RowSlab m q = weightSimplex ⊕ halfSimplex`. -/
abbrev RowSlab (m q : ℕ) : Type :=
  {p : ℕ × (Fin m → ℕ) // p ∈ weightSimplex m q ((m + 1) * q)} ⊕
  {β : Fin m → ℕ // β ∈ simplexFin m (((m + 1) * q + 1) / 2)}

/-- 유한집합 `S` 위의 정수 행 함수들이 $\mathbb{Q}$ 위에서 행 선형독립이면,
    비영 정사각 소행렬식 `det ≠ 0`을 주는 열 선택 `T : Row → α` (`∀ c, T c ∈ S`)가 존재한다. -/
private lemma exists_nonzero_minor_of_row_indep {Row α : Type*} [Fintype Row] [DecidableEq Row]
    [DecidableEq α] (S : Finset α) (matEntry : Row → α → ℤ)
    (hindep : ∀ c : Row → ℚ, (∀ s ∈ S, ∑ row : Row, c row * (matEntry row s : ℚ) = 0) →
      ∀ row : Row, c row = 0) :
    ∃ T : Row → α, (∀ col : Row, T col ∈ S) ∧
      (Matrix.of fun row col : Row => matEntry row (T col)).det ≠ 0 := by
  let colVec : α → (Row → ℚ) := fun s row => (matEntry row s : ℚ)
  have hspan : Submodule.span ℚ (colVec '' (S : Set α)) = ⊤ := by
    by_contra hne
    set W_sub := Submodule.span ℚ (colVec '' (S : Set α))
    obtain ⟨W', hcomp⟩ := Submodule.exists_isCompl W_sub
    have hW'_ne : W' ≠ ⊥ := by
      intro hbot
      have hsup : W_sub ⊔ W' = ⊤ := hcomp.sup_eq_top
      rw [hbot, sup_bot_eq] at hsup
      exact hne hsup
    obtain ⟨w, hwW', hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Row, w r₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw0 (funext hall)
    let proj : (Row → ℚ) →ₗ[ℚ] ℚ :=
      (LinearMap.proj r₀).comp (Submodule.subtype W' |>.comp (Submodule.projectionOnto W' W_sub hcomp.symm))
    have hproj_w : proj w ≠ 0 := by
      have h1 : Submodule.projectionOnto W' W_sub hcomp.symm w = ⟨w, hwW'⟩ :=
        Submodule.projectionOnto_apply_left hcomp.symm ⟨w, hwW'⟩
      dsimp only [proj, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_subtype]
      rw [h1]; exact hr₀
    have hproj_W : ∀ v ∈ W_sub, proj v = 0 := fun v hv => by
      have h1 : Submodule.projectionOnto W' W_sub hcomp.symm v = 0 :=
        Submodule.projectionOnto_apply_right hcomp.symm ⟨v, hv⟩
      dsimp only [proj, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_subtype]
      rw [h1]; rfl
    let c : Row → ℚ := fun row => proj (Pi.single row 1)
    have hc_vanish : ∀ s ∈ S, ∑ row : Row, c row * (matEntry row s : ℚ) = 0 := fun s hs => by
      have hmem : colVec s ∈ W_sub := Submodule.subset_span ⟨s, hs, rfl⟩
      have hvec : colVec s = ∑ row : Row, colVec s row • Pi.single row (1 : ℚ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have h0 : proj (colVec s) = 0 := hproj_W _ hmem
      rw [hvec, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun row _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hc0 := hindep c hc_vanish
    have hw_sum : w = ∑ row : Row, w row • Pi.single row (1 : ℚ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have h0 : proj w = 0 := by
      rw [hw_sum, map_sum]
      refine Finset.sum_eq_zero fun row _ => ?_
      rw [map_smul]; change w row • c row = 0; rw [hc0 row, smul_zero]
    exact hproj_w h0
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent ℚ (colVec '' (S : Set α))
  rw [hspan] at hI_span
  have hI_fin : I.Finite := (Set.Finite.image colVec S.finite_toSet).subset hI_sub
  let _ : Fintype I := hI_fin.fintype
  have hI_card : Fintype.card I = Fintype.card Row := by
    have hbasis : Module.Basis I ℚ (Row → ℚ) := Module.Basis.mk hI_li (by rw [Subtype.range_coe, hI_span])
    have h1 := Module.finrank_eq_card_basis hbasis
    rw [Module.finrank_pi] at h1
    simpa using h1.symm
  let e : Row ≃ I := Fintype.equivOfCardEq hI_card.symm
  have hchoose : ∀ col : Row, ∃ s ∈ S, colVec s = (e col : Row → ℚ) := fun col => hI_sub (e col).2
  choose T hT_mem hT_eq using hchoose
  refine ⟨T, hT_mem, ?_⟩
  let M_Q : Matrix Row Row ℚ := Matrix.of fun row col => (matEntry row (T col) : ℚ)
  have hM_Q_det : M_Q.det ≠ 0 := by
    have hcols_li : LinearIndependent ℚ (fun col : Row => M_Qᵀ col) := by
      have hfun : (fun col : Row => M_Qᵀ col) = (fun col : Row => (e col : Row → ℚ)) := by
        funext col row
        exact hT_eq col ▸ rfl
      rw [hfun]
      exact hI_li.comp e e.injective
    have hisUnit : IsUnit M_Qᵀ := Matrix.linearIndependent_row_iff_isUnit.mp hcols_li
    have hdetT : M_Qᵀ.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hisUnit).ne_zero
    rwa [Matrix.det_transpose] at hdetT
  intro hdet_int
  apply hM_Q_det
  have hcast : M_Q = (Int.castRingHom ℚ).mapMatrix (Matrix.of fun row col : Row => matEntry row (T col)) := by
    ext row col; rfl
  rw [hcast, ← RingHom.map_det, hdet_int, map_zero]

private lemma matrix_map_det {Row R S : Type*} [Fintype Row] [DecidableEq Row]
    [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix Row Row R) :
    (M.map f).det = f M.det := by
  change (f.mapMatrix M).det = f M.det
  exact (f.map_det M).symm

private lemma prod_sum_piFinset {m : ℕ} {R : Type*} [CommSemiring R]
    (L : ℕ) (g : Fin m → ℕ → R) :
    (∏ i : Fin m, ∑ t ∈ Finset.range L, g i t) =
      ∑ τ ∈ Fintype.piFinset (fun _ : Fin m => Finset.range L), ∏ i : Fin m, g i (τ i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, ih, Finset.sum_mul]
    conv_lhs =>
      arg 2; ext a
      rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun at_p _ => Fin.cons at_p.1 at_p.2) ?_ ?_ ?_ ?_
    · intro at_p hat
      rcases Finset.mem_product.mp hat with ⟨ha, hτ⟩
      rw [Fintype.mem_piFinset] at hτ ⊢
      intro j
      exact Fin.cases ha hτ j
    · intro p₁ _ p₂ _ heq
      have h0 : p₁.1 = p₂.1 := by simpa using congrFun heq 0
      have ht : p₁.2 = p₂.2 := funext fun i => by simpa using congrFun heq i.succ
      exact Prod.ext h0 ht
    · intro τ hτ
      rw [Fintype.mem_piFinset] at hτ
      exact ⟨(τ 0, Fin.tail τ),
        Finset.mem_product.mpr ⟨hτ 0, Fintype.mem_piFinset.mpr fun i => hτ i.succ⟩,
        Fin.cons_self_tail τ⟩
    · intro at_p _
      rw [Fin.prod_univ_succ]; simp

private lemma prod_inv_pow_eq {ι R : Type*} [CommGroupWithZero R]
    (s : Finset ι) (a : R) (g : ι → ℕ) :
    (∏ i ∈ s, (a ^ g i)⁻¹) = (a ^ (∑ i ∈ s, g i))⁻¹ := by
  rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]

private lemma sum_subtype_eq_sum {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : {x // x ∈ s} → M) (g : α → M)
    (hfg : ∀ x : {x // x ∈ s}, f x = g x.val) :
    (∑ x : {x // x ∈ s}, f x) = ∑ x ∈ s, g x := by
  have h1 : (∑ x : {x // x ∈ s}, f x) = ∑ x ∈ s.attach, g x.val := by
    change ∑ x ∈ Finset.univ, f x = _
    rw [Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun x _ => hfg x
  rw [h1, Finset.sum_attach]

/-- 일변수 절단 이항 테일러 항등식: 모든 `y ≤ K`, `β : ℕ`, `f : ℚ`에 대해
    `(y.choose β : ℚ) * f ^ (y - β) = ∑ t ∈ range (K + 1), (y.choose (β + t) : ℚ) * ((β + t).choose β : ℚ) * (f - 1) ^ t`. -/
private lemma choose_mul_pow_sub_taylor {K y β : ℕ} (hy : y ≤ K) (f : ℚ) :
    (y.choose β : ℚ) * f ^ (y - β) =
      ∑ t ∈ Finset.range (K + 1),
        (y.choose (β + t) : ℚ) * ((β + t).choose β : ℚ) * (f - 1) ^ t := by
  by_cases hle : β ≤ y
  · have hrew_f : f = (f - 1) + 1 := by ring
    conv_lhs => rw [hrew_f, add_pow]
    simp_rw [one_pow, mul_one, Finset.mul_sum]
    have hsub_le : y - β + 1 ≤ K + 1 := by omega
    rw [← Finset.sum_subset (Finset.range_mono hsub_le)]
    · refine Finset.sum_congr rfl fun t _ => ?_
      have hcm : y.choose (β + t) * (β + t).choose β = y.choose β * (y - β).choose t := by
        have h := Nat.choose_mul (n := y) (k := β + t) (s := β) (by omega)
        rwa [Nat.add_sub_cancel_left] at h
      have hcm_q : (y.choose (β + t) : ℚ) * ((β + t).choose β : ℚ) =
          (y.choose β : ℚ) * ((y - β).choose t : ℚ) := by exact_mod_cast hcm
      rw [hcm_q]; ring
    · intro t _ ht_not
      simp only [Finset.mem_range, not_lt] at ht_not
      have hgt : y < β + t := by omega
      rw [Nat.choose_eq_zero_of_lt hgt]; simp
  · push Not at hle
    rw [Nat.choose_eq_zero_of_lt hle, Nat.cast_zero, zero_mul]
    symm
    refine Finset.sum_eq_zero fun t _ => ?_
    have hgt : y < β + t := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]; simp

/-- 라이프니츠 공식에 의한 정사각 행렬식 절댓값 상계:
    각 행 `row`의 모든 성분이 `|M row col| ≤ B row` (`0 ≤ B row`)이면
    `|M.det| ≤ (Fintype.card Row)! * ∏ row, B row`. -/
private lemma abs_det_le_factorial_mul_prod_row {Row : Type*} [Fintype Row] [DecidableEq Row]
    (M : Matrix Row Row ℝ) (B : Row → ℝ)
    (hB_nn : ∀ row : Row, 0 ≤ B row)
    (hM_le : ∀ row col : Row, |M row col| ≤ B row) :
    |M.det| ≤ ((Fintype.card Row).factorial : ℝ) * ∏ row : Row, B row := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm Row, Equiv.Perm.sign σ • ∏ i : Row, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm Row, |Equiv.Perm.sign σ • ∏ i : Row, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm Row, ∏ row : Row, B row := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
        rw [hsign, one_mul, Finset.abs_prod]
        have h1 : (∏ i : Row, |M (σ i) i|) ≤ ∏ i : Row, B (σ i) :=
          Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hM_le (σ i) i)
        have h2 : (∏ i : Row, B (σ i)) = ∏ row : Row, B row :=
          Fintype.prod_equiv σ (fun i => B (σ i)) B (fun _ => rfl)
        linarith
    _ = ((Fintype.card Row).factorial : ℝ) * ∏ row : Row, B row := by
        simp [Fintype.card_perm]

/-- 아르키메데스 행렬식 상계와 $Q$-가분성 하계를 결합하여 높이 부등식을 도출하는 순수 대수 보조정리. -/
private lemma slab_height_archimedean_finish
    {m q Q N_tot N₀ N₁ E_exp : ℕ} {t B_max absΔ : ℝ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) (hQ : 2 ≤ Q)
    (ht_nn : 0 ≤ t) (ht_le : t ≤ Real.log (Q : ℝ)) (hB_ge1 : 1 ≤ B_max)
    (hN_eq : N_tot = N₀ + N₁) (hN₁_pos : 1 ≤ N₁)
    (hN₀_card : N₀ ≤ ((m + 1) * q) * 2 ^ ((m + 1) * q + m))
    (hN₁_card : N₁ ≤ 2 ^ (((m + 1) * q + 1) / 2 + m))
    (hN₀_bin : N₀ ≤ (m + 1) * 2 ^ m * N₁)
    (hE_ge : (N₁ : ℝ) * (((m + 1) * q : ℕ) : ℝ) / 2 ≤ (E_exp : ℝ))
    (hQ_le_absΔ : (Q : ℝ) ^ E_exp ≤ absΔ)
    (habsΔ_le : absΔ ≤ (N_tot.factorial : ℝ) *
      ((2 : ℝ) ^ (5 * ((m + 1) * q) * N₀) *
        ((2 : ℝ) ^ (((m + 1) * q + q) * N₁) * B_max ^ N₁ *
          Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t)))) :
    let D : ℕ := (m + 1) * q
    (Real.log (Q : ℝ) - t) / 2 ≤
      Real.log B_max / (D : ℝ) + t / ((m : ℝ) + 1) + 12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m := by
  intro D
  have hD_pos : 0 < D := Nat.mul_pos (by omega) (by omega)
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hm1_rpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  -- Bound `N_tot ≤ 2 ^ (4 * D)`!
  have hN_le_pow : N_tot ≤ 2 ^ (4 * D) := by
    have hD_le_pow : D ≤ 2 ^ D := Nat.lt_two_pow_self.le
    have hm_le_D : m ≤ D := by dsimp only [D]; nlinarith
    have hN0_pow : N₀ ≤ 2 ^ (3 * D) := by
      calc N₀ ≤ D * 2 ^ (D + m) := hN₀_card
        _ ≤ 2 ^ D * 2 ^ (D + m) := Nat.mul_le_mul_right _ hD_le_pow
        _ = 2 ^ (2 * D + m) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (3 * D) := Nat.pow_le_pow_right (by omega) (by omega)
    have hD1_le_D : (D + 1) / 2 ≤ D := by omega
    have hN1_pow : N₁ ≤ 2 ^ (2 * D) := by
      calc N₁ ≤ 2 ^ ((D + 1) / 2 + m) := hN₁_card
        _ ≤ 2 ^ (2 * D) := Nat.pow_le_pow_right (by omega) (by omega)
    calc N_tot = N₀ + N₁ := hN_eq
      _ ≤ 2 ^ (3 * D) + 2 ^ (3 * D) :=
          Nat.add_le_add hN0_pow (le_trans hN1_pow (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = 2 ^ (3 * D + 1) := by ring
      _ ≤ 2 ^ (4 * D) := Nat.pow_le_pow_right (by omega) (by omega)
  have hfact_le : (N_tot.factorial : ℝ) ≤ (2 : ℝ) ^ (4 * D * N_tot) := by
    have h1 : N_tot.factorial ≤ N_tot ^ N_tot := Nat.factorial_le_pow N_tot
    have h2 : N_tot ^ N_tot ≤ (2 ^ (4 * D)) ^ N_tot := Nat.pow_le_pow_left hN_le_pow N_tot
    rw [← pow_mul] at h2
    exact_mod_cast le_trans h1 h2
  have hpow_comb : (2 : ℝ) ^ (5 * D * N₀) * (2 : ℝ) ^ ((D + q) * N₁) ≤ (2 : ℝ) ^ (5 * D * N_tot) := by
    rw [← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have hK_le : D + q ≤ 5 * D := by dsimp only [D]; nlinarith
    have hKN1 : (D + q) * N₁ ≤ 5 * D * N₁ := Nat.mul_le_mul_right N₁ hK_le
    nlinarith [hN_eq]
  have hQ_comb : (Q : ℝ) ^ E_exp ≤
      (2 : ℝ) ^ (9 * D * N_tot) * B_max ^ N₁ *
        Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t) := by
    have hprod_le : (2 : ℝ) ^ (5 * D * N₀) *
        ((2 : ℝ) ^ ((D + q) * N₁) * B_max ^ N₁ *
          Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t)) ≤
        (2 : ℝ) ^ (5 * D * N_tot) * B_max ^ N₁ *
          Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t) := by
      calc (2 : ℝ) ^ (5 * D * N₀) *
            ((2 : ℝ) ^ ((D + q) * N₁) * B_max ^ N₁ *
              Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t))
          = ((2 : ℝ) ^ (5 * D * N₀) * (2 : ℝ) ^ ((D + q) * N₁)) *
              (B_max ^ N₁ * Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t)) := by ring
        _ ≤ (2 : ℝ) ^ (5 * D * N_tot) *
              (B_max ^ N₁ * Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t)) :=
            mul_le_mul_of_nonneg_right hpow_comb (by positivity)
        _ = _ := by ring
    calc (Q : ℝ) ^ E_exp ≤ absΔ := hQ_le_absΔ
      _ ≤ (N_tot.factorial : ℝ) *
            ((2 : ℝ) ^ (5 * D * N₀) *
              ((2 : ℝ) ^ ((D + q) * N₁) * B_max ^ N₁ *
                Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t))) := habsΔ_le
      _ ≤ (2 : ℝ) ^ (4 * D * N_tot) *
            ((2 : ℝ) ^ (5 * D * N_tot) * B_max ^ N₁ *
              Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t)) :=
          mul_le_mul hfact_le hprod_le (by positivity) (by positivity)
      _ = _ := by rw [← mul_assoc, ← mul_assoc, ← pow_add]; congr 3; ring
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hB_pos : 0 < B_max := lt_of_lt_of_le zero_lt_one hB_ge1
  have hlog_ineq := Real.log_le_log (pow_pos hQ_pos E_exp) hQ_comb
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (pow_ne_zero _ hB_pos.ne'),
      Real.log_pow, Real.log_pow, Real.log_exp] at hlog_ineq
  push_cast at hlog_ineq
  have hN_bound_N1 : (N_tot : ℝ) ≤ ((m : ℝ) + 2) * (2 : ℝ) ^ m * (N₁ : ℝ) := by
    have h1_le_2m : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
    have hnat : N_tot ≤ (m + 2) * 2 ^ m * N₁ := by
      calc N_tot = N₀ + N₁ := hN_eq
        _ ≤ (m + 1) * 2 ^ m * N₁ + 1 * N₁ := Nat.add_le_add hN₀_bin (by omega)
        _ ≤ (m + 1) * 2 ^ m * N₁ + 2 ^ m * N₁ :=
            Nat.add_le_add_left (Nat.mul_le_mul_right N₁ h1_le_2m) _
        _ = (m + 2) * 2 ^ m * N₁ := by ring
    exact_mod_cast hnat
  have hlog2_lt : Real.log 2 ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
  have herr_term : 9 * (D : ℝ) * (N_tot : ℝ) * Real.log 2 ≤
      12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m * ((N₁ : ℝ) * (D : ℝ)) := by
    have h1 : 9 * (D : ℝ) * (N_tot : ℝ) * Real.log 2 ≤ 9 * (D : ℝ) * (N_tot : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2_lt (by positivity)
    have h2 : 9 * (D : ℝ) * (N_tot : ℝ) ≤
        12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m * ((N₁ : ℝ) * (D : ℝ)) := by
      have hm2 : 0 ≤ ((m : ℝ) + 2) * (2 : ℝ) ^ m * ((N₁ : ℝ) * (D : ℝ)) := by positivity
      nlinarith [hN_bound_N1, hD_rpos]
    linarith
  have hsub_nn : 0 ≤ Real.log (Q : ℝ) - t := sub_nonneg.mpr ht_le
  have hN1_rpos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁_pos
  have hN1D_pos : 0 < (N₁ : ℝ) * (D : ℝ) := mul_pos hN1_rpos hD_rpos
  have hmain_mul : ((Real.log (Q : ℝ) - t) / 2) * ((N₁ : ℝ) * (D : ℝ)) ≤
      (Real.log B_max / (D : ℝ) + t / ((m : ℝ) + 1) +
        12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m) * ((N₁ : ℝ) * (D : ℝ)) := by
    have hlhs_le : ((Real.log (Q : ℝ) - t) / 2) * ((N₁ : ℝ) * (D : ℝ)) ≤
        (E_exp : ℝ) * (Real.log (Q : ℝ) - t) := by
      have h := mul_le_mul_of_nonneg_right hE_ge hsub_nn
      dsimp only [D] at *; linarith
    have hq_div_D : (q : ℝ) / (D : ℝ) = 1 / ((m : ℝ) + 1) := by
      have hD_cast : (D : ℝ) = ((m : ℝ) + 1) * (q : ℝ) := by dsimp only [D]; push_cast; ring
      rw [hD_cast]
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hq_ne, hm1_rpos.ne']
    have hrhs_eq :
        (Real.log B_max / (D : ℝ) + t / ((m : ℝ) + 1) +
          12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m) * ((N₁ : ℝ) * (D : ℝ)) =
        (N₁ : ℝ) * Real.log B_max + (N₁ : ℝ) * (q : ℝ) * t +
          12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m * ((N₁ : ℝ) * (D : ℝ)) := by
      have ht_term : (t / ((m : ℝ) + 1)) * ((N₁ : ℝ) * (D : ℝ)) = (N₁ : ℝ) * (q : ℝ) * t := by
        calc (t / ((m : ℝ) + 1)) * ((N₁ : ℝ) * (D : ℝ))
            = (N₁ : ℝ) * (D : ℝ) * (1 / ((m : ℝ) + 1)) * t := by ring
          _ = (N₁ : ℝ) * (D : ℝ) * ((q : ℝ) / (D : ℝ)) * t := by rw [← hq_div_D]
          _ = (N₁ : ℝ) * (q : ℝ) * t := by field_simp [hD_rpos.ne']
      have hB_term : (Real.log B_max / (D : ℝ)) * ((N₁ : ℝ) * (D : ℝ)) =
          (N₁ : ℝ) * Real.log B_max := by field_simp [hD_rpos.ne']
      linarith
    rw [hrhs_eq]
    linarith [hlhs_le, hlog_ineq, herr_term]
  exact le_of_mul_le_mul_right hmain_mul hN1D_pos

/-- **정리 130.5 (`slab_height_determinant_inequality` — 슬래브 높이 행렬식 부등식, Pasten 보조정리 3.1)**:
    합성수 법 $Q \ge 2$, 소수 $q$, $m \ge 2$, $|v_i| \le m q / 2$, $z \equiv 1 \pmod{Q^q}$,
    $\rho_i w_i \equiv \rho_* \pmod Q$ ($1 \le \rho_*, \rho_i \le e^t$, $\gcd(\rho_*, Q) = 1$) 및
    슬래브 $S = \mathrm{slabS}\ m\ q\ v$ 위의 정수화 좌표 $|b_s| \le B_{\max}$에 대하여,
    $$\frac{\log Q - t}{2} \;\le\; \frac{\log B_{\max}}{D} \;+\; \frac{t}{m + 1} \;+\; 12 \, (m + 2) \, 2^m$$
    ($D = (m + 1) q$)가 무조건적으로 성립한다! -/
theorem slab_height_determinant_inequality
    {m q Q : ℕ} (hm : 2 ≤ m) (hq : q.Prime) (hQ : 2 ≤ Q)
    (v : Fin m → ℤ) (hv_mod : ∀ i : Fin m, v i % (m : ℤ) = (i.val : ℤ))
    (hv_bound : ∀ i : Fin m, 2 * (v i).natAbs ≤ m * q)
    (z : ℚ) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (z_num : ℤ) (z_den : ℕ) (hz_den_pos : 1 ≤ z_den) (hz_cop : Nat.Coprime z_den Q)
    (hz_cong : z - 1 = (z_num : ℚ) * (Q : ℚ) ^ q / (z_den : ℚ))
    (w : Fin m → ℚ) (hw0 : ∀ i : Fin m, w i ≠ 0)
    (w_num : Fin m → ℤ) (w_den : Fin m → ℕ)
    (hw_den_pos : ∀ i : Fin m, 1 ≤ w_den i) (hw_cop : ∀ i : Fin m, Nat.Coprime (w_den i) Q)
    (hw_eq : ∀ i : Fin m, w i = (w_num i : ℚ) / (w_den i : ℚ))
    (ρ_star : ℕ) (ρ : Fin m → ℕ)
    (hρ_star_pos : 1 ≤ ρ_star) (hρ_pos : ∀ i : Fin m, 1 ≤ ρ i)
    (hρ_star_cop : Nat.Coprime ρ_star Q)
    (f_num : Fin m → ℤ)
    (hf_cong : ∀ i : Fin m,
      (ρ i : ℚ) * w i - (ρ_star : ℚ) = (f_num i : ℚ) * (Q : ℚ) / (w_den i : ℚ))
    (t B_max : ℝ) (ht_nn : 0 ≤ t) (hB_ge1 : 1 ≤ B_max)
    (hρ_star_le : (ρ_star : ℝ) ≤ Real.exp t)
    (hρ_le : ∀ i : Fin m, (ρ i : ℝ) ≤ Real.exp t)
    (b_val : ℤ × (Fin m → ℕ) → ℤ)
    (γ_num : ℤ) (γ_den : ℕ) (hγ_num : γ_num ≠ 0)
    (hγ_den_pos : 1 ≤ γ_den) (hγ_cop : Nat.Coprime γ_den Q)
    (hb_eq : ∀ s ∈ slabS m q v,
      (b_val s : ℚ) = ((γ_num : ℚ) / (γ_den : ℚ)) *
        z ^ (s.1 + (((m + 1) * q + q : ℕ) : ℤ)).toNat * ∏ i : Fin m, (w i) ^ (s.2 i))
    (hb_bound : ∀ s ∈ slabS m q v, |(b_val s : ℝ)| ≤ B_max) :
    let D : ℕ := (m + 1) * q
    (Real.log (Q : ℝ) - t) / 2 ≤
      Real.log B_max / (D : ℝ) + t / ((m : ℝ) + 1) + 12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m := by
  classical
  intro D
  have hq2 : 2 ≤ q := hq.two_le
  have hq1 : 1 ≤ q := hq.pos
  have hD_pos : 0 < D := Nat.mul_pos (by omega) hq1
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hm1_rpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  by_cases ht_le : t ≤ Real.log (Q : ℝ)
  swap
  · push Not at ht_le
    have hlhs : (Real.log (Q : ℝ) - t) / 2 ≤ 0 := by linarith
    have hlogB_nn : 0 ≤ Real.log B_max := Real.log_nonneg hB_ge1
    have hrhs : 0 ≤ Real.log B_max / (D : ℝ) + t / ((m : ℝ) + 1) +
        12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m := by positivity
    linarith
  set K : ℕ := D + q
  set D₁ : ℕ := (D + 1) / 2
  set γ : ℚ := (γ_num : ℚ) / (γ_den : ℚ)
  have hγ_ne : γ ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr hγ_num) (Nat.cast_ne_zero.mpr (by omega))
  let f : Fin m → ℚ := fun i => (ρ i : ℚ) * w i / (ρ_star : ℚ)
  have hρs_ne : (ρ_star : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρ_ne : ∀ i : Fin m, (ρ i : ℚ) ≠ 0 := fun i =>
    Nat.cast_ne_zero.mpr (by have := hρ_pos i; omega)
  have hf0 : ∀ i : Fin m, f i ≠ 0 := fun i =>
    div_ne_zero (mul_ne_zero (hρ_ne i) (hw0 i)) hρs_ne
  let matEntry : RowSlab m q → (ℤ × (Fin m → ℕ)) → ℤ := fun row s =>
    match row with
    | Sum.inl p =>
      intChoose (s.1 + (K : ℤ)) p.val.1 * ∏ i : Fin m, ((s.2 i).choose (p.val.2 i) : ℤ)
    | Sum.inr β =>
      b_val s * (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℤ)) *
        (ρ_star : ℤ) ^ (K - ∑ i : Fin m, s.2 i) *
        ∏ i : Fin m, (ρ i : ℤ) ^ (s.2 i - β.val i)
  let c_scale : (Fin m → ℕ) → ℚ := fun β =>
    γ * (ρ_star : ℚ) ^ K * ∏ i : Fin m, ((ρ i : ℚ) ^ (β i))⁻¹
  have hc_scale_ne : ∀ β, c_scale β ≠ 0 := fun β =>
    mul_ne_zero (mul_ne_zero hγ_ne (pow_ne_zero _ hρs_ne))
      (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (pow_ne_zero _ (hρ_ne i)))
  have hC_rat_eq : ∀ (β : {β // β ∈ simplexFin m D₁}) (s : ℤ × (Fin m → ℕ)),
      s ∈ slabS m q v →
      (matEntry (Sum.inr β) s : ℚ) =
        c_scale β.val * z ^ (s.1 + (K : ℤ)).toNat *
          (∏ i : Fin m, (f i) ^ (s.2 i)) *
          (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) := by
    intro β s hs
    have hyK : ∑ i : Fin m, s.2 i ≤ K := (slabS_coord_bounds hs).2.2
    dsimp only [matEntry, c_scale, f]
    push_cast
    rw [hb_eq s hs]
    change γ * z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, w i ^ s.2 i) *
        (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
        (ρ_star : ℚ) ^ (K - ∑ i : Fin m, s.2 i) *
        (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) = _
    by_cases hle : ∀ i : Fin m, β.val i ≤ s.2 i
    · have hρ_prod : (∏ i : Fin m, ((ρ i : ℚ) ^ (β.val i))⁻¹) *
          (∏ i : Fin m, ((ρ i : ℚ) * w i / (ρ_star : ℚ)) ^ (s.2 i)) =
          (∏ i : Fin m, w i ^ (s.2 i)) * (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) *
            ((ρ_star : ℚ) ^ (∑ i : Fin m, s.2 i))⁻¹ := by
        have h1 : (∏ i : Fin m, ((ρ i : ℚ) * w i / (ρ_star : ℚ)) ^ (s.2 i)) =
            (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i)) * (∏ i : Fin m, w i ^ (s.2 i)) *
              (∏ i : Fin m, ((ρ_star : ℚ) ^ (s.2 i))⁻¹) := by
          simp_rw [div_eq_mul_inv, mul_pow, inv_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        have h2 : (∏ i : Fin m, ((ρ i : ℚ) ^ (β.val i))⁻¹) * (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i)) =
            ∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hadd : β.val i + (s.2 i - β.val i) = s.2 i := Nat.add_sub_of_le (hle i)
          conv_lhs => rw [← hadd, pow_add]
          field_simp [pow_ne_zero (β.val i) (hρ_ne i)]
        have h3 : (∏ i : Fin m, ((ρ_star : ℚ) ^ (s.2 i))⁻¹) =
            ((ρ_star : ℚ) ^ (∑ i : Fin m, s.2 i))⁻¹ :=
          prod_inv_pow_eq Finset.univ (ρ_star : ℚ) s.2
        rw [h1]
        calc (∏ i : Fin m, ((ρ i : ℚ) ^ (β.val i))⁻¹) *
              ((∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i)) * (∏ i : Fin m, w i ^ (s.2 i)) *
                (∏ i : Fin m, ((ρ_star : ℚ) ^ (s.2 i))⁻¹))
            = ((∏ i : Fin m, ((ρ i : ℚ) ^ (β.val i))⁻¹) * (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i))) *
                (∏ i : Fin m, w i ^ (s.2 i)) * (∏ i : Fin m, ((ρ_star : ℚ) ^ (s.2 i))⁻¹) := by ring
          _ = (∏ i : Fin m, w i ^ (s.2 i)) * (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) *
                ((ρ_star : ℚ) ^ (∑ i : Fin m, s.2 i))⁻¹ := by rw [h2, h3]; ring
      have hρs_pow : (ρ_star : ℚ) ^ K * ((ρ_star : ℚ) ^ (∑ i : Fin m, s.2 i))⁻¹ =
          (ρ_star : ℚ) ^ (K - ∑ i : Fin m, s.2 i) := by
        have hadd : (∑ i : Fin m, s.2 i) + (K - ∑ i : Fin m, s.2 i) = K := Nat.add_sub_of_le hyK
        conv_lhs => rw [← hadd, pow_add]
        field_simp [pow_ne_zero (∑ i : Fin m, s.2 i) hρs_ne]
      calc γ * z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, w i ^ s.2 i) *
            (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
            (ρ_star : ℚ) ^ (K - ∑ i : Fin m, s.2 i) *
            (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i))
          = γ * z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
              ((ρ_star : ℚ) ^ K * ((ρ_star : ℚ) ^ (∑ i : Fin m, s.2 i))⁻¹) *
              ((∏ i : Fin m, w i ^ s.2 i) * (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i))) := by
            rw [hρs_pow]; ring
        _ = γ * (ρ_star : ℚ) ^ K * z ^ (s.1 + (K : ℤ)).toNat *
              (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
              ((∏ i : Fin m, w i ^ s.2 i) * (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) *
                ((ρ_star : ℚ) ^ (∑ i : Fin m, s.2 i))⁻¹) := by ring
        _ = γ * (ρ_star : ℚ) ^ K * (∏ i : Fin m, ((ρ i : ℚ) ^ (β.val i))⁻¹) *
              z ^ (s.1 + (K : ℤ)).toNat *
              (∏ i : Fin m, ((ρ i : ℚ) * w i / (ρ_star : ℚ)) ^ s.2 i) *
              (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) := by
            rw [← hρ_prod]; ring
    · push Not at hle
      rcases hle with ⟨i₀, hi₀⟩
      have h0 : (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
      rw [h0]; ring
  -- Step 1: Extract nonzero square minor `Δ = M_int.det ≠ 0`!
  have hrow_indep : ∀ c : RowSlab m q → ℚ,
      (∀ s ∈ slabS m q v, ∑ row : RowSlab m q, c row * (matEntry row s : ℚ) = 0) →
      ∀ row : RowSlab m q, c row = 0 := by
    intro c hvan
    let cA : ℕ × (Fin m → ℕ) → ℚ := fun p =>
      if hp : p ∈ weightSimplex m q D then c (Sum.inl ⟨p, hp⟩) else 0
    let cC : (Fin m → ℕ) → ℚ := fun β =>
      if hβ : β ∈ simplexFin m D₁ then c (Sum.inr ⟨β, hβ⟩) * c_scale β else 0
    have hrel : ∀ s ∈ slabS m q v,
        (∑ p ∈ weightSimplex m q D, cA p * (intChoose (s.1 + (K : ℤ)) p.1 : ℚ) *
          ∏ i : Fin m, ((s.2 i).choose (p.2 i) : ℚ)) +
        z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, (f i) ^ (s.2 i)) *
          (∑ β ∈ simplexFin m D₁, cC β * ∏ i : Fin m, ((s.2 i).choose (β i) : ℚ)) = 0 := by
      intro s hs
      have hv0 := hvan s hs
      rw [Fintype.sum_sum_type] at hv0
      have h1 : (∑ p : {p // p ∈ weightSimplex m q D}, c (Sum.inl p) * (matEntry (Sum.inl p) s : ℚ)) =
          ∑ p ∈ weightSimplex m q D, cA p * (intChoose (s.1 + (K : ℤ)) p.1 : ℚ) *
            ∏ i : Fin m, ((s.2 i).choose (p.2 i) : ℚ) := by
        refine sum_subtype_eq_sum (weightSimplex m q D) _ _ fun p => ?_
        dsimp only [cA, matEntry]
        rw [dif_pos p.property]; push_cast; ring
      have h2 : (∑ β : {β // β ∈ simplexFin m D₁}, c (Sum.inr β) * (matEntry (Sum.inr β) s : ℚ)) =
          z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, (f i) ^ (s.2 i)) *
            (∑ β ∈ simplexFin m D₁, cC β * ∏ i : Fin m, ((s.2 i).choose (β i) : ℚ)) := by
        rw [Finset.mul_sum]
        refine sum_subtype_eq_sum (simplexFin m D₁) _ _ fun β => ?_
        rw [hC_rat_eq β s hs]
        dsimp only [cC]
        rw [dif_pos β.property]; ring
      rw [← h1, ← h2]; exact hv0
    rcases slab_joint_linear_indep hm hq v hv_mod hv_bound z hz0 hz1 f hf0 cA cC hrel with
      ⟨hcA0, hcC0⟩
    intro row
    cases row with
    | inl p =>
      have h := hcA0 p.val p.property
      dsimp only [cA] at h; rwa [dif_pos p.property] at h
    | inr β =>
      have h := hcC0 β.val β.property
      dsimp only [cC] at h; rw [dif_pos β.property] at h
      exact (mul_eq_zero.mp h).resolve_right (hc_scale_ne β.val)
  obtain ⟨T, hT_mem, hΔ_ne⟩ := exists_nonzero_minor_of_row_indep (slabS m q v) matEntry hrow_indep
  set M_int : Matrix (RowSlab m q) (RowSlab m q) ℤ :=
    Matrix.of fun row col => matEntry row (T col)
  set Δ : ℤ := M_int.det
  -- Step 2: `Q`-adic Taylor expansion and `Q ^ (∑ β, (D - ∑ β)) ∣ Δ.natAbs`!
  let coeff_β : (Fin m → ℕ) → ℕ → (Fin m → ℕ) → ℚ := fun β r τ =>
    γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β i) * (∏ i : Fin m, (w i) ^ (β i)) *
      (∏ i : Fin m, ((β i + τ i).choose (β i) : ℚ)) * (z - 1) ^ r *
      (∏ i : Fin m, (f i - 1) ^ (τ i))
  let TauBox : Finset (Fin m → ℕ) := Fintype.piFinset fun _ : Fin m => Finset.range (K + 1)
  have hTaylor_row : ∀ (β : {β // β ∈ simplexFin m D₁}) (s : ℤ × (Fin m → ℕ)),
      s ∈ slabS m q v →
      (matEntry (Sum.inr β) s : ℚ) =
        ∑ r ∈ Finset.range (2 * K + 1), ∑ τ ∈ TauBox,
          coeff_β β.val r τ *
            ((intChoose (s.1 + (K : ℤ)) r : ℚ) *
              ∏ i : Fin m, ((s.2 i).choose (β.val i + τ i) : ℚ)) := by
    intro β s hs
    rcases slabS_coord_bounds hs with ⟨hxK_nn, hn_le, hyK⟩
    have hlhs_f : (matEntry (Sum.inr β) s : ℚ) =
        γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) * (∏ i : Fin m, (w i) ^ (β.val i)) *
          z ^ (s.1 + (K : ℤ)).toNat *
          ∏ i : Fin m, (((s.2 i).choose (β.val i) : ℚ) * (f i) ^ (s.2 i - β.val i)) := by
      dsimp only [matEntry, f]
      push_cast
      rw [hb_eq s hs]
      change γ * z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, w i ^ s.2 i) *
          (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
          (ρ_star : ℚ) ^ (K - ∑ i : Fin m, s.2 i) *
          (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) = _
      by_cases hle : ∀ i : Fin m, β.val i ≤ s.2 i
      · have hprod_f : ∏ i : Fin m, (((s.2 i).choose (β.val i) : ℚ) *
              ((ρ i : ℚ) * w i / (ρ_star : ℚ)) ^ (s.2 i - β.val i)) =
            (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
              (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) *
              (∏ i : Fin m, (w i) ^ (s.2 i - β.val i)) *
              ((ρ_star : ℚ) ^ (∑ i : Fin m, (s.2 i - β.val i)))⁻¹ := by
          simp_rw [div_eq_mul_inv, mul_pow, inv_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
              prod_inv_pow_eq Finset.univ (ρ_star : ℚ) (fun i => s.2 i - β.val i)]
          ring
        have hw_comb : (∏ i : Fin m, (w i) ^ (β.val i)) *
            (∏ i : Fin m, (w i) ^ (s.2 i - β.val i)) = ∏ i : Fin m, (w i) ^ (s.2 i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← pow_add, Nat.add_sub_of_le (hle i)]
        have hsum_sub : ∑ i : Fin m, (s.2 i - β.val i) = (∑ i : Fin m, s.2 i) - ∑ i : Fin m, β.val i := by
          have h1 : (∑ i : Fin m, β.val i) + ∑ i : Fin m, (s.2 i - β.val i) = ∑ i : Fin m, s.2 i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hle i)
          omega
        have hsum_le : ∑ i : Fin m, β.val i ≤ ∑ i : Fin m, s.2 i := Finset.sum_le_sum fun i _ => hle i
        have hρs_comb : (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) *
            ((ρ_star : ℚ) ^ (∑ i : Fin m, (s.2 i - β.val i)))⁻¹ =
            (ρ_star : ℚ) ^ (K - ∑ i : Fin m, s.2 i) := by
          rw [hsum_sub]
          have hadd : ((∑ i : Fin m, s.2 i) - ∑ i : Fin m, β.val i) + (K - ∑ i : Fin m, s.2 i) =
              K - ∑ i : Fin m, β.val i := by omega
          conv_lhs => rw [← hadd, pow_add]
          field_simp [pow_ne_zero _ hρs_ne]
        rw [hprod_f]
        calc γ * z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, w i ^ s.2 i) *
              (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
              (ρ_star : ℚ) ^ (K - ∑ i : Fin m, s.2 i) *
              (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i))
            = γ * ((ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) *
                ((ρ_star : ℚ) ^ (∑ i : Fin m, (s.2 i - β.val i)))⁻¹) *
              ((∏ i : Fin m, w i ^ β.val i) * (∏ i : Fin m, w i ^ (s.2 i - β.val i))) *
              z ^ (s.1 + (K : ℤ)).toNat *
              (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
              (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) := by
              rw [hρs_comb, hw_comb]; ring
          _ = _ := by ring
      · push Not at hle
        rcases hle with ⟨i₀, hi₀⟩
        have h0_l : (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
        have h0_r : (∏ i : Fin m, (((s.2 i).choose (β.val i) : ℚ) *
            ((ρ i : ℚ) * w i / (ρ_star : ℚ)) ^ (s.2 i - β.val i))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
        rw [h0_l, h0_r]; ring
    have hz_exp : z ^ (s.1 + (K : ℤ)).toNat =
        ∑ r ∈ Finset.range (2 * K + 1), (intChoose (s.1 + (K : ℤ)) r : ℚ) * (z - 1) ^ r := by
      have hz_rew : z = (z - 1) + 1 := by ring
      conv_lhs => rw [hz_rew, add_pow]
      simp_rw [one_pow, mul_one]
      have hsub_n : (s.1 + (K : ℤ)).toNat + 1 ≤ 2 * K + 1 := by omega
      rw [← Finset.sum_subset (Finset.range_mono hsub_n)]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [intChoose_of_nonneg hxK_nn, Int.cast_natCast, mul_comm]
      · intro r _ hr_not
        simp only [Finset.mem_range, not_lt] at hr_not
        have hgt : (s.1 + (K : ℤ)).toNat < r := by omega
        rw [intChoose_of_nonneg hxK_nn, Nat.choose_eq_zero_of_lt hgt]
        simp
    have hf_exp : (∏ i : Fin m, (((s.2 i).choose (β.val i) : ℚ) * (f i) ^ (s.2 i - β.val i))) =
        ∑ τ ∈ TauBox, (∏ i : Fin m, ((s.2 i).choose (β.val i + τ i) : ℚ)) *
          (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) *
          (∏ i : Fin m, (f i - 1) ^ (τ i)) := by
      have hy_i : ∀ i : Fin m, s.2 i ≤ K := fun i =>
        le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hyK
      have h1 : (∏ i : Fin m, (((s.2 i).choose (β.val i) : ℚ) * (f i) ^ (s.2 i - β.val i))) =
          ∏ i : Fin m, ∑ t ∈ Finset.range (K + 1),
            ((s.2 i).choose (β.val i + t) : ℚ) * ((β.val i + t).choose (β.val i) : ℚ) *
              (f i - 1) ^ t :=
        Finset.prod_congr rfl fun i _ => choose_mul_pow_sub_taylor (hy_i i) (f i)
      rw [h1, prod_sum_piFinset]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    rw [hlhs_f, hz_exp, hf_exp]
    have hmul_eq :
        γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) * (∏ i : Fin m, w i ^ β.val i) *
          (∑ r ∈ Finset.range (2 * K + 1), (intChoose (s.1 + (K : ℤ)) r : ℚ) * (z - 1) ^ r) *
          (∑ τ ∈ TauBox, (∏ i : Fin m, ((s.2 i).choose (β.val i + τ i) : ℚ)) *
            (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) *
            (∏ i : Fin m, (f i - 1) ^ τ i)) =
        ∑ r ∈ Finset.range (2 * K + 1),
          (γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) * (∏ i : Fin m, w i ^ β.val i) *
            ((intChoose (s.1 + (K : ℤ)) r : ℚ) * (z - 1) ^ r)) *
          (∑ τ ∈ TauBox, (∏ i : Fin m, ((s.2 i).choose (β.val i + τ i) : ℚ)) *
            (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) *
            (∏ i : Fin m, (f i - 1) ^ τ i)) := by
      have hleft : γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) * (∏ i : Fin m, w i ^ β.val i) *
          (∑ r ∈ Finset.range (2 * K + 1), (intChoose (s.1 + (K : ℤ)) r : ℚ) * (z - 1) ^ r) =
        ∑ r ∈ Finset.range (2 * K + 1),
          γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) * (∏ i : Fin m, w i ^ β.val i) *
            ((intChoose (s.1 + (K : ℤ)) r : ℚ) * (z - 1) ^ r) := Finset.mul_sum _ _ _
      rw [hleft, Finset.sum_mul]
    rw [hmul_eq]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    dsimp only [coeff_β]; ring
  let lowCoeff : {β // β ∈ simplexFin m D₁} → {p // p ∈ weightSimplex m q D} → ℚ :=
    fun β p =>
      if ∀ i : Fin m, β.val i ≤ p.val.2 i then
        coeff_β β.val p.val.1 (fun i => p.val.2 i - β.val i)
      else 0
  let highSum : {β // β ∈ simplexFin m D₁} → (ℤ × (Fin m → ℕ)) → ℚ :=
    fun β s =>
      ∑ r ∈ Finset.range (2 * K + 1), ∑ τ ∈ TauBox,
        if D ≤ q * r + ∑ i : Fin m, (β.val i + τ i) then
          coeff_β β.val r τ *
            ((intChoose (s.1 + (K : ℤ)) r : ℚ) *
              ∏ i : Fin m, ((s.2 i).choose (β.val i + τ i) : ℚ))
        else 0
  have hrow_split : ∀ (β : {β // β ∈ simplexFin m D₁}) (col : RowSlab m q),
      (matEntry (Sum.inr β) (T col) : ℚ) -
        (∑ p : {p // p ∈ weightSimplex m q D}, lowCoeff β p * (matEntry (Sum.inl p) (T col) : ℚ)) =
      highSum β (T col) := by
    intro β col
    have hs := hT_mem col
    rw [hTaylor_row β (T col) hs]
    have hlow_eq :
        (∑ p : {p // p ∈ weightSimplex m q D}, lowCoeff β p * (matEntry (Sum.inl p) (T col) : ℚ)) =
        ∑ r ∈ Finset.range (2 * K + 1), ∑ τ ∈ TauBox,
          if q * r + ∑ i : Fin m, (β.val i + τ i) < D then
            coeff_β β.val r τ *
              ((intChoose ((T col).1 + (K : ℤ)) r : ℚ) *
                ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℚ))
          else 0 := by
      rw [← Finset.sum_product']
      let LowPairs := (Finset.range (2 * K + 1) ×ˢ TauBox).filter
        (fun rt : ℕ × (Fin m → ℕ) => q * rt.1 + ∑ i : Fin m, (β.val i + rt.2 i) < D)
      have hrhs_f : (∑ rt ∈ Finset.range (2 * K + 1) ×ˢ TauBox,
            if q * rt.1 + ∑ i : Fin m, (β.val i + rt.2 i) < D then
              coeff_β β.val rt.1 rt.2 *
                ((intChoose ((T col).1 + (K : ℤ)) rt.1 : ℚ) *
                  ∏ i : Fin m, (((T col).2 i).choose (β.val i + rt.2 i) : ℚ))
            else 0) =
          ∑ rt ∈ LowPairs, coeff_β β.val rt.1 rt.2 *
            ((intChoose ((T col).1 + (K : ℤ)) rt.1 : ℚ) *
              ∏ i : Fin m, (((T col).2 i).choose (β.val i + rt.2 i) : ℚ)) := by
        rw [← Finset.sum_filter]
      rw [hrhs_f]
      let W_ge := (weightSimplex m q D).filter (fun p => ∀ i : Fin m, β.val i ≤ p.2 i)
      have hlhs_f : (∑ p : {p // p ∈ weightSimplex m q D},
            lowCoeff β p * (matEntry (Sum.inl p) (T col) : ℚ)) =
          ∑ p ∈ W_ge, coeff_β β.val p.1 (fun i => p.2 i - β.val i) *
            ((intChoose ((T col).1 + (K : ℤ)) p.1 : ℚ) *
              ∏ i : Fin m, (((T col).2 i).choose (p.2 i) : ℚ)) := by
        have hsub_sum : (∑ p : {p // p ∈ weightSimplex m q D},
              lowCoeff β p * (matEntry (Sum.inl p) (T col) : ℚ)) =
            ∑ p ∈ weightSimplex m q D,
              (if ∀ i : Fin m, β.val i ≤ p.2 i then
                coeff_β β.val p.1 (fun i => p.2 i - β.val i)
              else 0) * ((intChoose ((T col).1 + (K : ℤ)) p.1 : ℚ) *
                ∏ i : Fin m, (((T col).2 i).choose (p.2 i) : ℚ)) := by
          refine sum_subtype_eq_sum (weightSimplex m q D) _ _ fun p => ?_
          dsimp only [lowCoeff, matEntry]
          push_cast; rfl
        rw [hsub_sum, ← Finset.sum_filter_add_sum_filter_not (weightSimplex m q D)
          (fun p => ∀ i : Fin m, β.val i ≤ p.2 i)]
        have h0 : (∑ p ∈ (weightSimplex m q D).filter (fun p => ¬ ∀ i : Fin m, β.val i ≤ p.2 i),
            (if ∀ i : Fin m, β.val i ≤ p.2 i then coeff_β β.val p.1 (fun i => p.2 i - β.val i) else 0) *
              ((intChoose ((T col).1 + (K : ℤ)) p.1 : ℚ) *
                ∏ i : Fin m, (((T col).2 i).choose (p.2 i) : ℚ))) = 0 :=
          Finset.sum_eq_zero fun p hp => by simp [(Finset.mem_filter.mp hp).2]
        rw [h0, add_zero]
        exact Finset.sum_congr rfl fun p hp => by simp [(Finset.mem_filter.mp hp).2]
      rw [hlhs_f]
      refine Finset.sum_bij (fun p _ => (p.1, fun i => p.2 i - β.val i)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpW, hle⟩
        have hw := (mem_weightSimplex hq1).mp hpW
        have hr_lt : p.1 < 2 * K + 1 := by
          have : p.1 ≤ q * p.1 := Nat.le_mul_of_pos_left p.1 hq1
          dsimp only [K] at *; omega
        have hτ_mem : (fun i => p.2 i - β.val i) ∈ TauBox := by
          simp only [TauBox, Fintype.mem_piFinset, Finset.mem_range]
          intro i
          have hi : p.2 i ≤ ∑ j : Fin m, p.2 j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          dsimp only [K] at *; omega
        have hadd : (fun i => β.val i + (p.2 i - β.val i)) = p.2 :=
          funext fun i => Nat.add_sub_of_le (hle i)
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr_lt, hτ_mem⟩, ?_⟩
        dsimp only; rwa [hadd]
      · intro p₁ hp₁ p₂ hp₂ heq
        have hle₁ := (Finset.mem_filter.mp hp₁).2
        have hle₂ := (Finset.mem_filter.mp hp₂).2
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        refine Prod.ext h1 (funext fun i => ?_)
        have hi := congrFun h2 i
        have := hle₁ i; have := hle₂ i; omega
      · intro rt hrt
        rcases Finset.mem_filter.mp hrt with ⟨_, hlt_D⟩
        refine ⟨(rt.1, fun i => β.val i + rt.2 i), Finset.mem_filter.mpr
          ⟨(mem_weightSimplex hq1).mpr hlt_D, fun i => Nat.le_add_right _ _⟩, ?_⟩
        exact Prod.ext rfl (funext fun i => Nat.add_sub_cancel_left _ _)
      · intro p hp
        have hle := (Finset.mem_filter.mp hp).2
        have hadd : ∀ i : Fin m, β.val i + (p.2 i - β.val i) = p.2 i :=
          fun i => Nat.add_sub_of_le (hle i)
        simp_rw [hadd]
    rw [hlow_eq]
    dsimp only [highSum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hlt : q * r + ∑ i : Fin m, (β.val i + τ i) < D
    · have hnot : ¬ D ≤ q * r + ∑ i : Fin m, (β.val i + τ i) := not_le.mpr hlt
      simp [hlt, hnot]
    · have hge : D ≤ q * r + ∑ i : Fin m, (β.val i + τ i) := not_lt.mp hlt
      simp [hlt, hge]
  let lowMat : Matrix {β // β ∈ simplexFin m D₁} {p // p ∈ weightSimplex m q D} ℚ :=
    Matrix.of fun β p => -lowCoeff β p
  let E_red : Matrix (RowSlab m q) (RowSlab m q) ℚ :=
    Matrix.fromBlocks 1 0 lowMat 1
  have hE_det : E_red.det = 1 := by
    dsimp only [E_red]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  let M_rat : Matrix (RowSlab m q) (RowSlab m q) ℚ :=
    M_int.map (Int.castRingHom ℚ)
  let M_red : Matrix (RowSlab m q) (RowSlab m q) ℚ := E_red * M_rat
  have hM_red_det : M_red.det = (Δ : ℚ) := by
    dsimp only [M_red, M_rat, Δ]
    rw [Matrix.det_mul, hE_det, one_mul, matrix_map_det]; rfl
  have hM_red_inl : ∀ p col, M_red (Sum.inl p) col = (matEntry (Sum.inl p) (T col) : ℚ) := by
    intro p col
    dsimp only [M_red, M_rat, M_int]
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 : (∑ x : {p // p ∈ weightSimplex m q D},
          E_red (Sum.inl p) (Sum.inl x) *
            (matEntry (Sum.inl x) (T col) : ℚ)) = (matEntry (Sum.inl p) (T col) : ℚ) := by
      rw [Finset.sum_eq_single p]
      · simp [E_red, Matrix.one_apply]
      · intro x _ hne; simp [E_red, Matrix.one_apply, hne.symm]
      · intro h; exact absurd (Finset.mem_univ p) h
    have h2 : (∑ x : {β // β ∈ simplexFin m D₁},
          E_red (Sum.inl p) (Sum.inr x) *
            (matEntry (Sum.inr x) (T col) : ℚ)) = 0 :=
      Finset.sum_eq_zero fun _ _ => by simp [E_red]
    change (∑ x : {p // p ∈ weightSimplex m q D},
        E_red (Sum.inl p) (Sum.inl x) * (matEntry (Sum.inl x) (T col) : ℚ)) +
      (∑ x : {β // β ∈ simplexFin m D₁},
        E_red (Sum.inl p) (Sum.inr x) * (matEntry (Sum.inr x) (T col) : ℚ)) = _
    rw [h1, h2, add_zero]
  have hM_red_inr : ∀ β col, M_red (Sum.inr β) col = highSum β (T col) := by
    intro β col
    have hmul : M_red (Sum.inr β) col =
        (∑ p : {p // p ∈ weightSimplex m q D}, -lowCoeff β p * (matEntry (Sum.inl p) (T col) : ℚ)) +
          (matEntry (Sum.inr β) (T col) : ℚ) := by
      dsimp only [M_red, M_rat, M_int]
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h1 : (∑ p : {p // p ∈ weightSimplex m q D},
            E_red (Sum.inr β) (Sum.inl p) *
              (matEntry (Sum.inl p) (T col) : ℚ)) =
          ∑ p : {p // p ∈ weightSimplex m q D}, -lowCoeff β p * (matEntry (Sum.inl p) (T col) : ℚ) :=
        Finset.sum_congr rfl fun p _ => rfl
      have h2 : (∑ x : {β // β ∈ simplexFin m D₁},
            E_red (Sum.inr β) (Sum.inr x) *
              (matEntry (Sum.inr x) (T col) : ℚ)) = (matEntry (Sum.inr β) (T col) : ℚ) := by
        rw [Finset.sum_eq_single β]
        · simp [E_red, Matrix.one_apply]
        · intro x _ hne; simp [E_red, Matrix.one_apply, hne.symm]
        · intro h; exact absurd (Finset.mem_univ β) h
      change (∑ p : {p // p ∈ weightSimplex m q D},
          E_red (Sum.inr β) (Sum.inl p) * (matEntry (Sum.inl p) (T col) : ℚ)) +
        (∑ x : {β // β ∈ simplexFin m D₁},
          E_red (Sum.inr β) (Sum.inr x) * (matEntry (Sum.inr x) (T col) : ℚ)) = _
      rw [h1, h2]
    rw [hmul, ← hrow_split β col]
    simp_rw [neg_mul]
    rw [Finset.sum_neg_distrib]; ring
  -- Construct the uniform coprime denominator `U_den` clearing denominators of all `highSum` terms!
  let f_den : Fin m → ℕ := fun i => ρ_star * w_den i
  have hf_den_pos : ∀ i : Fin m, 1 ≤ f_den i := fun i => Nat.mul_pos hρ_star_pos (hw_den_pos i)
  have hf_den_cop : ∀ i : Fin m, Nat.Coprime (f_den i) Q :=
    fun i => Nat.Coprime.mul_left hρ_star_cop (hw_cop i)
  have hf_sub1 : ∀ i : Fin m, f i - 1 = (f_num i : ℚ) * (Q : ℚ) / (f_den i : ℚ) := by
    intro i
    dsimp only [f, f_den]
    have hwd_ne : (w_den i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hw_den_pos i; omega)
    have hcong := hf_cong i
    push_cast
    calc (ρ i : ℚ) * w i / (ρ_star : ℚ) - 1
        = ((ρ i : ℚ) * w i - (ρ_star : ℚ)) / (ρ_star : ℚ) := by field_simp [hρs_ne]
      _ = ((f_num i : ℚ) * (Q : ℚ) / (w_den i : ℚ)) / (ρ_star : ℚ) := by rw [hcong]
      _ = (f_num i : ℚ) * (Q : ℚ) / ((ρ_star : ℚ) * (w_den i : ℚ)) := by
            field_simp [hρs_ne, hwd_ne]
  let U_den : ℕ :=
    γ_den * z_den ^ (2 * K) * (∏ i : Fin m, (w_den i) ^ K) * (∏ i : Fin m, (f_den i) ^ K)
  have hU_cop : Nat.Coprime U_den Q := by
    dsimp only [U_den]
    refine Nat.Coprime.mul_left ?_ (Nat.Coprime.prod_left fun i _ => (hf_den_cop i).pow_left K)
    refine Nat.Coprime.mul_left ?_ (Nat.Coprime.prod_left fun i _ => (hw_cop i).pow_left K)
    exact Nat.Coprime.mul_left hγ_cop (hz_cop.pow_left (2 * K))
  have hU_high : ∀ (β : {β // β ∈ simplexFin m D₁}) (col : RowSlab m q),
      ∃ z_int : ℤ, (U_den : ℚ) * M_red (Sum.inr β) col =
        (Q : ℚ) ^ (D - ∑ i : Fin m, β.val i) * (z_int : ℚ) := by
    intro β col
    rw [hM_red_inr, Finset.mul_sum]
    have hβ_lt : ∑ i : Fin m, β.val i < D₁ := mem_simplexFin.mp β.property
    have hβ_le_D : ∑ i : Fin m, β.val i ≤ D := by dsimp only [D₁] at hβ_lt; omega
    have hβ_i_le_K : ∀ i : Fin m, β.val i ≤ K := fun i => by
      have hi : β.val i ≤ ∑ j : Fin m, β.val j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      dsimp only [D₁, K] at *; omega
    have hterm_int : ∀ r ∈ Finset.range (2 * K + 1), ∀ τ ∈ TauBox,
        ∃ z_rt : ℤ,
          (U_den : ℚ) *
            (if D ≤ q * r + ∑ i : Fin m, (β.val i + τ i) then
              coeff_β β.val r τ *
                ((intChoose ((T col).1 + (K : ℤ)) r : ℚ) *
                  ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℚ))
            else 0) =
          (Q : ℚ) ^ (D - ∑ i : Fin m, β.val i) * (z_rt : ℚ) := by
      intro r hr τ hτ
      by_cases hge : D ≤ q * r + ∑ i : Fin m, (β.val i + τ i)
      · simp only [hge, ↓reduceIte]
        have hr_le : r ≤ 2 * K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hτ_le : ∀ i : Fin m, τ i ≤ K := fun i =>
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hτ i))
        have hsum_ge : D - ∑ i : Fin m, β.val i ≤ q * r + ∑ i : Fin m, τ i := by
          rw [Finset.sum_add_distrib] at hge; omega
        set e_rem : ℕ := q * r + (∑ i : Fin m, τ i) - (D - ∑ i : Fin m, β.val i)
        let z_rt : ℤ :=
          γ_num * (z_den : ℤ) ^ (2 * K - r) * z_num ^ r *
            (∏ i : Fin m, (w_den i : ℤ) ^ (K - β.val i) * (w_num i) ^ (β.val i)) *
            (∏ i : Fin m, (f_den i : ℤ) ^ (K - τ i) * (f_num i) ^ (τ i)) *
            (ρ_star : ℤ) ^ (K - ∑ i : Fin m, β.val i) *
            (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℤ)) *
            (Q : ℤ) ^ e_rem *
            (intChoose ((T col).1 + (K : ℤ)) r *
              ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℤ))
        refine ⟨z_rt, ?_⟩
        have hγd_ne : (γ_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hzd_ne : (z_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hwd_ne : ∀ i : Fin m, (w_den i : ℚ) ≠ 0 :=
          fun i => Nat.cast_ne_zero.mpr (by have := hw_den_pos i; omega)
        have hfd_ne : ∀ i : Fin m, (f_den i : ℚ) ≠ 0 :=
          fun i => Nat.cast_ne_zero.mpr (by have := hf_den_pos i; omega)
        have hz_pow : (z_den : ℚ) ^ (2 * K) * (z - 1) ^ r =
            (z_den : ℚ) ^ (2 * K - r) * (z_num : ℚ) ^ r * (Q : ℚ) ^ (q * r) := by
          rw [hz_cong, div_pow, mul_pow, ← pow_mul]
          have hadd : (2 * K - r) + r = 2 * K := Nat.sub_add_cancel hr_le
          conv_lhs => rw [← hadd, pow_add]
          field_simp [pow_ne_zero r hzd_ne]
        have hw_pow : (∏ i : Fin m, ((w_den i : ℚ) ^ K)) * (∏ i : Fin m, (w i) ^ (β.val i)) =
            ∏ i : Fin m, ((w_den i : ℚ) ^ (K - β.val i) * (w_num i : ℚ) ^ (β.val i)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hw_eq i, div_pow]
          have hadd : (K - β.val i) + β.val i = K := Nat.sub_add_cancel (hβ_i_le_K i)
          conv_lhs => rw [← hadd, pow_add]
          field_simp [pow_ne_zero (β.val i) (hwd_ne i)]
        have hf_pow : (∏ i : Fin m, ((f_den i : ℚ) ^ K)) * (∏ i : Fin m, (f i - 1) ^ (τ i)) =
            (∏ i : Fin m, ((f_den i : ℚ) ^ (K - τ i) * (f_num i : ℚ) ^ (τ i))) *
              (Q : ℚ) ^ (∑ i : Fin m, τ i) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hf_sub1 i, div_pow, mul_pow]
          have hadd : (K - τ i) + τ i = K := Nat.sub_add_cancel (hτ_le i)
          conv_lhs => rw [← hadd, pow_add]
          field_simp [pow_ne_zero (τ i) (hfd_ne i)]
        have hQ_split : (Q : ℚ) ^ (q * r) * (Q : ℚ) ^ (∑ i : Fin m, τ i) =
            (Q : ℚ) ^ (D - ∑ i : Fin m, β.val i) * (Q : ℚ) ^ e_rem := by
          rw [← pow_add, ← pow_add]
          congr 1; dsimp only [e_rem]; omega
        have hγ_clear : (γ_den : ℚ) * γ = (γ_num : ℚ) := by
          dsimp only [γ]; field_simp [hγd_ne]
        dsimp only [U_den, coeff_β, z_rt]
        push_cast
        calc ((γ_den : ℚ) * (z_den : ℚ) ^ (2 * K) * (∏ i : Fin m, (w_den i : ℚ) ^ K) *
              (∏ i : Fin m, (f_den i : ℚ) ^ K)) *
              (γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) * (∏ i : Fin m, w i ^ β.val i) *
                (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) * (z - 1) ^ r *
                (∏ i : Fin m, (f i - 1) ^ τ i) *
                ((intChoose ((T col).1 + (K : ℤ)) r : ℚ) *
                  ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℚ)))
            = ((γ_den : ℚ) * γ) * ((z_den : ℚ) ^ (2 * K) * (z - 1) ^ r) *
                ((∏ i : Fin m, (w_den i : ℚ) ^ K) * (∏ i : Fin m, w i ^ β.val i)) *
                ((∏ i : Fin m, (f_den i : ℚ) ^ K) * (∏ i : Fin m, (f i - 1) ^ τ i)) *
                (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) *
                (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) *
                ((intChoose ((T col).1 + (K : ℤ)) r : ℚ) *
                  ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℚ)) := by ring
          _ = (γ_num : ℚ) * ((z_den : ℚ) ^ (2 * K - r) * (z_num : ℚ) ^ r * (Q : ℚ) ^ (q * r)) *
                (∏ i : Fin m, ((w_den i : ℚ) ^ (K - β.val i) * (w_num i : ℚ) ^ β.val i)) *
                ((∏ i : Fin m, ((f_den i : ℚ) ^ (K - τ i) * (f_num i : ℚ) ^ τ i)) *
                  (Q : ℚ) ^ (∑ i : Fin m, τ i)) *
                (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) *
                (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) *
                ((intChoose ((T col).1 + (K : ℤ)) r : ℚ) *
                  ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℚ)) := by
              rw [hγ_clear, hz_pow, hw_pow, hf_pow]
          _ = (γ_num : ℚ) * (z_den : ℚ) ^ (2 * K - r) * (z_num : ℚ) ^ r *
                (∏ i : Fin m, ((w_den i : ℚ) ^ (K - β.val i) * (w_num i : ℚ) ^ β.val i)) *
                (∏ i : Fin m, ((f_den i : ℚ) ^ (K - τ i) * (f_num i : ℚ) ^ τ i)) *
                (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) *
                (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) *
                ((Q : ℚ) ^ (q * r) * (Q : ℚ) ^ (∑ i : Fin m, τ i)) *
                ((intChoose ((T col).1 + (K : ℤ)) r : ℚ) *
                  ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℚ)) := by ring
          _ = _ := by rw [hQ_split]; ring
      · simp only [hge, ↓reduceIte, mul_zero]
        exact ⟨0, by simp⟩
    let z_fn : ℕ → (Fin m → ℕ) → ℤ := fun r τ =>
      if hr : r ∈ Finset.range (2 * K + 1) then
        if hτ : τ ∈ TauBox then (hterm_int r hr τ hτ).choose else 0
      else 0
    refine ⟨∑ r ∈ Finset.range (2 * K + 1), ∑ τ ∈ TauBox, z_fn r τ, ?_⟩
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    dsimp only [z_fn]
    rw [dif_pos hr, dif_pos hτ]
    exact (hterm_int r hr τ hτ).choose_spec
  choose z_high hz_high using hU_high
  let M_Z : Matrix (RowSlab m q) (RowSlab m q) ℤ := Matrix.of fun row col =>
    match row with
    | Sum.inl p => (U_den : ℤ) * matEntry (Sum.inl p) (T col)
    | Sum.inr β => z_high β col
  let rowPowQ : RowSlab m q → ℕ := fun row =>
    match row with
    | Sum.inl _ => 0
    | Sum.inr β => D - ∑ i : Fin m, β.val i
  have hscaled_mat :
      ((U_den : ℚ) • M_red) =
        Matrix.diagonal (fun row => (Q : ℚ) ^ rowPowQ row) * M_Z.map (Int.castRingHom ℚ) := by
    ext row col
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.map_apply]
    cases row with
    | inl p =>
      rw [hM_red_inl]
      dsimp only [M_Z, rowPowQ, Matrix.of_apply]
      simp
    | inr β =>
      rw [hz_high β col]
      dsimp only [M_Z, rowPowQ, Matrix.of_apply]
      simp
  have hdet_eq_rat :
      (U_den : ℚ) ^ Fintype.card (RowSlab m q) * (Δ : ℚ) =
        (Q : ℚ) ^ (∑ β ∈ simplexFin m D₁, (D - ∑ i : Fin m, β i)) * (M_Z.det : ℚ) := by
    have h1 := congrArg Matrix.det hscaled_mat
    rw [Matrix.det_smul, hM_red_det, Matrix.det_mul, Matrix.det_diagonal,
        matrix_map_det] at h1
    have hprod_Q : (∏ row : RowSlab m q, (Q : ℚ) ^ rowPowQ row) =
        (Q : ℚ) ^ (∑ β ∈ simplexFin m D₁, (D - ∑ i : Fin m, β i)) := by
      rw [Fintype.prod_sum_type]
      have hinl : (∏ p : {p // p ∈ weightSimplex m q D}, (Q : ℚ) ^ rowPowQ (Sum.inl p)) = 1 :=
        Finset.prod_eq_one fun _ _ => by simp [rowPowQ]
      have hinr : (∏ β : {β // β ∈ simplexFin m D₁}, (Q : ℚ) ^ rowPowQ (Sum.inr β)) =
          (Q : ℚ) ^ (∑ β ∈ simplexFin m D₁, (D - ∑ i : Fin m, β i)) := by
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        exact sum_subtype_eq_sum (simplexFin m D₁) _ _ fun _ => rfl
      rw [hinl, one_mul, hinr]
    rw [hprod_Q] at h1
    exact h1
  set E_exp : ℕ := ∑ β ∈ simplexFin m D₁, (D - ∑ i : Fin m, β i)
  have hQ_dvd_Δ : Q ^ E_exp ∣ Δ.natAbs := by
    have hint_eq : (U_den : ℤ) ^ Fintype.card (RowSlab m q) * Δ =
        (Q : ℤ) ^ E_exp * M_Z.det := by exact_mod_cast hdet_eq_rat
    have hnat_eq : U_den ^ Fintype.card (RowSlab m q) * Δ.natAbs =
        Q ^ E_exp * M_Z.det.natAbs := by
      have h := congrArg Int.natAbs hint_eq
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h
    have hdvd_mul : Q ^ E_exp ∣ U_den ^ Fintype.card (RowSlab m q) * Δ.natAbs :=
      ⟨M_Z.det.natAbs, hnat_eq⟩
    have hcop_pow : Nat.Coprime (Q ^ E_exp) (U_den ^ Fintype.card (RowSlab m q)) :=
      ((hU_cop.symm).pow_left E_exp).pow_right _
    exact hcop_pow.dvd_of_dvd_mul_left hdvd_mul
  have hQ_le_absΔ : ((Q : ℝ) ^ E_exp) ≤ |(Δ : ℝ)| := by
    have hΔ_pos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hΔ_ne
    have hle_nat : Q ^ E_exp ≤ Δ.natAbs := Nat.le_of_dvd hΔ_pos hQ_dvd_Δ
    have hle_r : ((Q ^ E_exp : ℕ) : ℝ) ≤ (Δ.natAbs : ℝ) := by exact_mod_cast hle_nat
    rw [Nat.cast_pow] at hle_r
    have habs_eq : (Δ.natAbs : ℝ) = |(Δ : ℝ)| := by
      have hz : ((Δ.natAbs : ℤ) : ℝ) = |(Δ : ℝ)| := by
        rw [Int.natCast_natAbs, Int.cast_abs]
      simpa using hz
    linarith
  -- Step 3: Archimedean Leibniz bound + `slab_height_archimedean_finish`!
  let rowBound : RowSlab m q → ℝ := fun row =>
    match row with
    | Sum.inl _ => (2 : ℝ) ^ (5 * D)
    | Sum.inr β => (2 : ℝ) ^ K * B_max * Real.exp (((K - ∑ i : Fin m, β.val i : ℕ) : ℝ) * t)
  have hrowBound_nn : ∀ row, 0 ≤ rowBound row := by
    intro row; cases row <;> dsimp only [rowBound] <;> positivity
  have hEntry_le : ∀ row col : RowSlab m q, |(matEntry row (T col) : ℝ)| ≤ rowBound row := by
    intro row col
    have hs := hT_mem col
    rcases slabS_coord_bounds hs with ⟨hxK_nn, hn_le, hyK⟩
    cases row with
    | inl p =>
      dsimp only [matEntry, rowBound]
      push_cast
      rw [abs_mul, intChoose_of_nonneg hxK_nn, Int.cast_natCast,
          abs_of_nonneg (Nat.cast_nonneg _), Finset.abs_prod]
      have h1' : (((T col).1 + (K : ℤ)).toNat.choose p.val.1 : ℝ) ≤ (2 : ℝ) ^ (2 * K) := by
        exact_mod_cast le_trans (Nat.choose_le_two_pow _ _) (Nat.pow_le_pow_right (by omega) hn_le)
      have h2' : (∏ i : Fin m, |(((T col).2 i).choose (p.val.2 i) : ℝ)|) ≤ (2 : ℝ) ^ K := by
        have hch_prod : (∏ i : Fin m, ((T col).2 i).choose (p.val.2 i)) ≤ 2 ^ K := by
          calc ∏ i : Fin m, ((T col).2 i).choose (p.val.2 i)
              ≤ ∏ i : Fin m, 2 ^ ((T col).2 i) :=
                Finset.prod_le_prod' fun i _ => Nat.choose_le_two_pow _ _
            _ = 2 ^ (∑ i : Fin m, (T col).2 i) := Finset.prod_pow_eq_pow_sum _ _ _
            _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hyK
        have hcast_prod : (∏ i : Fin m, |(((T col).2 i).choose (p.val.2 i) : ℝ)|) =
            ((∏ i : Fin m, ((T col).2 i).choose (p.val.2 i) : ℕ) : ℝ) := by
          rw [Nat.cast_prod]
          exact Finset.prod_congr rfl fun i _ => abs_of_nonneg (Nat.cast_nonneg _)
        rw [hcast_prod]; exact_mod_cast hch_prod
      have h3K_le : 3 * K ≤ 5 * D := by dsimp only [K, D]; nlinarith
      calc (((T col).1 + (K : ℤ)).toNat.choose p.val.1 : ℝ) *
            (∏ i : Fin m, |(((T col).2 i).choose (p.val.2 i) : ℝ)|)
          ≤ (2 : ℝ) ^ (2 * K) * (2 : ℝ) ^ K :=
            mul_le_mul h1' h2' (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (3 * K) := by rw [← pow_add]; congr 1; omega
        _ ≤ (2 : ℝ) ^ (5 * D) := pow_le_pow_right₀ (by norm_num) h3K_le
    | inr β =>
      dsimp only [matEntry, rowBound]
      by_cases hle : ∀ i : Fin m, β.val i ≤ (T col).2 i
      · push_cast
        rw [abs_mul, abs_mul, abs_mul]
        have hb_le := hb_bound (T col) hs
        have hch_le : |(∏ i : Fin m, (((T col).2 i).choose (β.val i) : ℝ))| ≤ (2 : ℝ) ^ K := by
          rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)]
          have hch_prod : (∏ i : Fin m, ((T col).2 i).choose (β.val i)) ≤ 2 ^ K := by
            calc ∏ i : Fin m, ((T col).2 i).choose (β.val i)
                ≤ ∏ i : Fin m, 2 ^ ((T col).2 i) :=
                  Finset.prod_le_prod' fun _ _ => Nat.choose_le_two_pow _ _
              _ = 2 ^ (∑ i : Fin m, (T col).2 i) := Finset.prod_pow_eq_pow_sum _ _ _
              _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hyK
          exact_mod_cast hch_prod
        have hρ1 : |((ρ_star : ℝ) ^ (K - ∑ i : Fin m, (T col).2 i))| ≤
            Real.exp (((K - ∑ i : Fin m, (T col).2 i : ℕ) : ℝ) * t) := by
          rw [abs_of_nonneg (by positivity), mul_comm, Real.exp_mul, Real.rpow_natCast]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hρ_star_le _
        have hρ2 : |(∏ i : Fin m, (ρ i : ℝ) ^ ((T col).2 i - β.val i))| ≤
            Real.exp (((∑ i : Fin m, ((T col).2 i - β.val i) : ℕ) : ℝ) * t) := by
          rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
          have hpr : ∏ i : Fin m, (ρ i : ℝ) ^ ((T col).2 i - β.val i) ≤
              ∏ i : Fin m, (Real.exp t) ^ ((T col).2 i - β.val i) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity)
              fun i _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hρ_le i) _
          have hps : (∏ i : Fin m, (Real.exp t) ^ ((T col).2 i - β.val i)) =
              (Real.exp t) ^ (∑ i : Fin m, ((T col).2 i - β.val i)) :=
            Finset.prod_pow_eq_pow_sum _ _ _
          have hexp_pow : (Real.exp t) ^ (∑ i : Fin m, ((T col).2 i - β.val i)) =
              Real.exp (((∑ i : Fin m, ((T col).2 i - β.val i) : ℕ) : ℝ) * t) := by
            set S_diff : ℕ := ∑ i : Fin m, ((T col).2 i - β.val i)
            rw [mul_comm, Real.exp_mul, Real.rpow_natCast]
          linarith
        have hexp_eq : Real.exp (((K - ∑ i : Fin m, (T col).2 i : ℕ) : ℝ) * t) *
            Real.exp (((∑ i : Fin m, ((T col).2 i - β.val i) : ℕ) : ℝ) * t) =
            Real.exp (((K - ∑ i : Fin m, β.val i : ℕ) : ℝ) * t) := by
          rw [← Real.exp_add]
          congr 1
          have hsum_add : (∑ i : Fin m, β.val i) + ∑ i : Fin m, ((T col).2 i - β.val i) =
              ∑ i : Fin m, (T col).2 i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hle i)
          have hnat_eq : (K - ∑ i : Fin m, (T col).2 i) + ∑ i : Fin m, ((T col).2 i - β.val i) =
              K - ∑ i : Fin m, β.val i := by omega
          have hcast : ((K - ∑ i : Fin m, (T col).2 i : ℕ) : ℝ) +
              ((∑ i : Fin m, ((T col).2 i - β.val i) : ℕ) : ℝ) =
              ((K - ∑ i : Fin m, β.val i : ℕ) : ℝ) := by
            rw [← Nat.cast_add, hnat_eq]
          rw [← add_mul, hcast]
        calc |(b_val (T col) : ℝ)| * |(∏ i : Fin m, (((T col).2 i).choose (β.val i) : ℝ))| *
              |((ρ_star : ℝ) ^ (K - ∑ i : Fin m, (T col).2 i))| *
              |(∏ i : Fin m, (ρ i : ℝ) ^ ((T col).2 i - β.val i))|
            ≤ (B_max * (2 : ℝ) ^ K) *
              (Real.exp (((K - ∑ i : Fin m, (T col).2 i : ℕ) : ℝ) * t) *
                Real.exp (((∑ i : Fin m, ((T col).2 i - β.val i) : ℕ) : ℝ) * t)) := by
              have hp1 := mul_le_mul hb_le hch_le (abs_nonneg _) (by positivity)
              have hp2 := mul_le_mul hρ1 hρ2 (abs_nonneg _) (by positivity)
              have hp3 := mul_le_mul hp1 hp2 (by positivity) (by positivity)
              linarith
          _ = (2 : ℝ) ^ K * B_max * Real.exp (((K - ∑ i : Fin m, β.val i : ℕ) : ℝ) * t) := by
              rw [hexp_eq]; ring
      · push Not at hle
        rcases hle with ⟨i₀, hi₀⟩
        have h0 : (∏ i : Fin m, (((T col).2 i).choose (β.val i) : ℤ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
        rw [h0, mul_zero, zero_mul, zero_mul, Int.cast_zero, abs_zero]
        positivity
  let M_real : Matrix (RowSlab m q) (RowSlab m q) ℝ := M_int.map (Int.castRingHom ℝ)
  have hM_real_det : M_real.det = (Δ : ℝ) := by
    dsimp only [M_real, Δ]; rw [matrix_map_det]; rfl
  have habsΔ_raw : |(Δ : ℝ)| ≤ ((Fintype.card (RowSlab m q)).factorial : ℝ) *
      ∏ row : RowSlab m q, rowBound row := by
    rw [← hM_real_det]
    exact abs_det_le_factorial_mul_prod_row M_real rowBound hrowBound_nn hEntry_le
  have hprod_eq : (∏ row : RowSlab m q, rowBound row) =
      (2 : ℝ) ^ (5 * D * (weightSimplex m q D).card) *
        ((2 : ℝ) ^ (K * (simplexFin m D₁).card) * B_max ^ (simplexFin m D₁).card *
          Real.exp (((E_exp + (simplexFin m D₁).card * q : ℕ) : ℝ) * t)) := by
    rw [Fintype.prod_sum_type]
    have hinl : (∏ _p : {p // p ∈ weightSimplex m q D}, rowBound (Sum.inl _p)) =
        (2 : ℝ) ^ (5 * D * (weightSimplex m q D).card) := by
      dsimp only [rowBound]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
    have hinr : (∏ β : {β // β ∈ simplexFin m D₁}, rowBound (Sum.inr β)) =
        (2 : ℝ) ^ (K * (simplexFin m D₁).card) * B_max ^ (simplexFin m D₁).card *
          Real.exp (((E_exp + (simplexFin m D₁).card * q : ℕ) : ℝ) * t) := by
      dsimp only [rowBound]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
          Finset.card_univ, Fintype.card_coe, ← pow_mul, ← Real.exp_sum, ← Finset.sum_mul]
      congr 2
      have hsub_sum : (∑ x : {β // β ∈ simplexFin m D₁}, ((K - ∑ i : Fin m, x.val i : ℕ) : ℝ)) =
          ∑ β ∈ simplexFin m D₁, ((K - ∑ i : Fin m, β i : ℕ) : ℝ) :=
        sum_subtype_eq_sum (simplexFin m D₁) _ _ fun _ => rfl
      rw [hsub_sum]
      have hnat_sum : ∑ β ∈ simplexFin m D₁, (K - ∑ i : Fin m, β i) =
          E_exp + (simplexFin m D₁).card * q := by
        dsimp only [E_exp]
        have h1 : ∀ β ∈ simplexFin m D₁, K - ∑ i : Fin m, β i = (D - ∑ i : Fin m, β i) + q := by
          intro β hβ
          have hlt := mem_simplexFin.mp hβ
          dsimp only [K, D₁] at *; omega
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have hcast_sum : (∑ β ∈ simplexFin m D₁, ((K - ∑ i : Fin m, β i : ℕ) : ℝ)) =
          ((E_exp + (simplexFin m D₁).card * q : ℕ) : ℝ) := by
        rw [← Nat.cast_sum, hnat_sum]
      rw [hcast_sum]
    rw [hinl, hinr]
  rw [hprod_eq] at habsΔ_raw
  have hN_eq : Fintype.card (RowSlab m q) =
      (weightSimplex m q D).card + (simplexFin m D₁).card := by
    dsimp only [RowSlab, D, D₁]
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  have hN₁_pos : 1 ≤ (simplexFin m D₁).card := by
    have hD₁_pos : 1 ≤ D₁ := by dsimp only [D₁]; omega
    have hzero_mem : (fun _ : Fin m => 0) ∈ simplexFin m D₁ := by
      rw [mem_simplexFin]; simp; omega
    exact Finset.card_pos.mpr ⟨_, hzero_mem⟩
  have hN₀_card : (weightSimplex m q D).card ≤ D * 2 ^ (D + m) := by
    calc (weightSimplex m q D).card
        ≤ (Finset.range D ×ˢ simplexFin m D).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = D * (simplexFin m D).card := by simp
      _ ≤ D * 2 ^ (D + m) := Nat.mul_le_mul_left D (card_simplexFin_le_two_pow m D)
  have hE_ge : ((simplexFin m D₁).card : ℝ) * (D : ℝ) / 2 ≤ (E_exp : ℝ) := by
    have hconst : ((simplexFin m D₁).card : ℝ) * (D : ℝ) / 2 =
        ∑ _β ∈ simplexFin m D₁, (D : ℝ) / 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    calc ((simplexFin m D₁).card : ℝ) * (D : ℝ) / 2
        = ∑ _β ∈ simplexFin m D₁, (D : ℝ) / 2 := hconst
      _ ≤ ∑ β ∈ simplexFin m D₁, ((D - ∑ i : Fin m, β i : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun β hβ => ?_
          have hlt : ∑ i : Fin m, β i < D₁ := mem_simplexFin.mp hβ
          have h2 : 2 * (∑ i : Fin m, β i) < D := by dsimp only [D₁] at hlt; omega
          have h3 : D ≤ 2 * (D - ∑ i : Fin m, β i) := by omega
          have h3r : (D : ℝ) ≤ 2 * ((D - ∑ i : Fin m, β i : ℕ) : ℝ) := by exact_mod_cast h3
          linarith
      _ = (E_exp : ℝ) := by dsimp only [E_exp]; rw [Nat.cast_sum]
  exact slab_height_archimedean_finish hm hq2 hQ ht_nn ht_le hB_ge1 hN_eq hN₁_pos
    hN₀_card (card_simplexFin_le_two_pow m D₁)
    (card_weightSimplex_le_mul_two_pow_halfSimplex hq1) hE_ge hQ_le_absΔ habsΔ_raw

end SlabHeightDeterminantInequality

/-! ## Section 4 (Part 4): 무조건적 전역 단일-$\log_3 R$ 부다항식 `abc` 정리 (`UnconditionalGlobalSingleLog3Abc`) -/

section UnconditionalGlobalSingleLog3Abc

/-! ### Sub-part 4A: 초등 체비셰프 구간 소수 하계 및 실수 페예르 핵 원주 균등분포 -/

private def primesInBand130 (A B : ℕ) : Finset ℕ :=
  (Finset.Icc A B).filter Nat.Prime

private lemma card_primes_le_ge_130 {X : ℕ} (hX : 10 ≤ X) :
    ((X : ℝ) * Real.log 2) / Real.log (X : ℝ) - 2 ≤ ((primesInBand130 1 X).card : ℝ) := by
  set n : ℕ := X / 2
  have hn_ge4 : 4 ≤ n := by omega
  have h2n_le : 2 * n ≤ X := Nat.mul_div_le X 2
  have hX_le : X ≤ 2 * n + 1 := by omega
  have hcb_pos : 0 < n.centralBinom := Nat.centralBinom_pos n
  have hpf_sub : n.centralBinom.primeFactors ⊆ primesInBand130 1 X := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ (2 * n).choose n := Nat.dvd_of_mem_primeFactors hp
    have hp_le : p ≤ 2 * n := by
      have hdvd_fac : p ∣ (2 * n).factorial := by
        have hmul := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
        exact dvd_trans hdvd ⟨n.factorial * (2 * n - n).factorial, by linarith only [hmul]⟩
      exact (hpr.dvd_factorial).mp hdvd_fac
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, by omega⟩, hpr⟩
  have hcb_le_pow : n.centralBinom ≤ X ^ (primesInBand130 1 X).card := by
    calc n.centralBinom
        = ∏ p ∈ n.centralBinom.primeFactors, p ^ n.centralBinom.factorization p :=
          Nat.prod_primeFactors_pow_factorization hcb_pos.ne'
      _ ≤ ∏ _p ∈ n.centralBinom.primeFactors, X := by
          refine Finset.prod_le_prod fun p hp => ?_
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hle_log : n.centralBinom.factorization p ≤ Nat.log p (2 * n) :=
            Nat.factorization_choose_le_log
          calc p ^ n.centralBinom.factorization p
              ≤ p ^ Nat.log p (2 * n) := Nat.pow_le_pow_right hpr.pos hle_log
            _ ≤ 2 * n := Nat.pow_log_le_self p (by omega)
            _ ≤ X := h2n_le
      _ = X ^ n.centralBinom.primeFactors.card := by simp
      _ ≤ X ^ (primesInBand130 1 X).card :=
          Nat.pow_le_pow_right (by omega) (Finset.card_le_card hpf_sub)
  have h4n : 4 ^ n < n * n.centralBinom := Nat.four_pow_lt_mul_centralBinom n hn_ge4
  have h4n_le : (4 : ℝ) ^ n ≤ (X : ℝ) * (X : ℝ) ^ (primesInBand130 1 X).card := by
    have h1 : 4 ^ n ≤ X * X ^ (primesInBand130 1 X).card :=
      le_trans h4n.le (Nat.mul_le_mul (by omega) hcb_le_pow)
    exact_mod_cast h1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hX_ne0 : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ineq := Real.log_le_log (by positivity) h4n_le
  rw [Real.log_pow, Real.log_mul hX_ne0 (pow_ne_zero _ hX_ne0), Real.log_pow] at hlog_ineq
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  rw [hlog4] at hlog_ineq
  have h2n_ge : (X : ℝ) - 1 ≤ 2 * (n : ℝ) := by
    have h1 : (X : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast hX_le
    linarith only [h1]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_logX : Real.log 2 ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ X))
  rw [sub_le_iff_le_add, div_le_iff₀ hlogX_pos]
  nlinarith only [hlog_ineq, h2n_ge, hlog2_pos, hlog2_le_logX, hlogX_pos]

private lemma card_primes_le_le_130 {Y : ℕ} (hY : 16 ≤ Y) :
    ((primesInBand130 1 Y).card : ℝ) ≤ Real.sqrt (Y : ℝ) + 4 * (Y : ℝ) * Real.log 2 / Real.log (Y : ℝ) := by
  set S_lo : Finset ℕ := (primesInBand130 1 Y).filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt (Y : ℝ))
  set S_hi : Finset ℕ := (primesInBand130 1 Y).filter (fun p : ℕ => Real.sqrt (Y : ℝ) < (p : ℝ))
  have hcard_split : (primesInBand130 1 Y).card = S_lo.card + S_hi.card := by
    have hnot : S_hi = (primesInBand130 1 Y).filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt (Y : ℝ)) := by
      ext p; simp [S_hi, not_le]
    rw [hnot, Finset.card_filter_add_card_filter_not]
  have hlo_le : (S_lo.card : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    have hsub : S_lo ⊆ Finset.Icc 1 ⌊Real.sqrt (Y : ℝ)⌋₊ := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hpIcc := (Finset.mem_filter.mp hp1.1).1
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpIcc).1, Nat.le_floor hp1.2⟩
    have h1 : S_lo.card ≤ ⌊Real.sqrt (Y : ℝ)⌋₊ := by
      simpa using Finset.card_le_card hsub
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (Real.sqrt_nonneg _))
  have hhi_le : (S_hi.card : ℝ) ≤ 4 * (Y : ℝ) * Real.log 2 / Real.log (Y : ℝ) := by
    have hsub_prim : S_hi ⊆ (Finset.range (Y + 1)).filter Nat.Prime := by
      intro p hp
      have hp1 := (Finset.mem_filter.mp hp).1
      have hpIcc := (Finset.mem_filter.mp hp1).1
      have hpr := (Finset.mem_filter.mp hp1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hpIcc).2; omega), hpr⟩
    have hprod_le : (∏ p ∈ S_hi, p) ≤ 4 ^ Y := by
      calc ∏ p ∈ S_hi, p
          ≤ ∏ p ∈ (Finset.range (Y + 1)).filter Nat.Prime, p :=
            Finset.prod_le_prod_of_subset_of_one_le' hsub_prim fun p hp _ =>
              (Finset.mem_filter.mp hp).2.one_lt.le
        _ = primorial Y := rfl
        _ ≤ 4 ^ Y := primorial_le_four_pow Y
    have hsqrt_pos : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < Y))
    have hpow_le : (Real.sqrt (Y : ℝ)) ^ S_hi.card ≤ (4 : ℝ) ^ Y := by
      calc (Real.sqrt (Y : ℝ)) ^ S_hi.card
          = ∏ _p ∈ S_hi, Real.sqrt (Y : ℝ) := by simp
        _ ≤ ∏ p ∈ S_hi, (p : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => hsqrt_pos.le) fun p hp => (Finset.mem_filter.mp hp).2.le
        _ = ((∏ p ∈ S_hi, p : ℕ) : ℝ) := by rw [Nat.cast_prod]
        _ ≤ (4 : ℝ) ^ Y := by exact_mod_cast hprod_le
    have hlog := Real.log_le_log (pow_pos hsqrt_pos _) hpow_le
    rw [Real.log_pow, Real.log_pow, Real.log_sqrt (by exact_mod_cast (by omega : 0 ≤ Y))] at hlog
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    rw [hlog4] at hlog
    have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
    rw [le_div_iff₀ hlogY_pos]
    linarith only [hlog]
  rw [hcard_split, Nat.cast_add]
  linarith only [hlo_le, hhi_le]

private lemma card_primes_in_band_ge_130 {X : ℕ} (hX : 10 ^ 6 ≤ X) :
    (X : ℝ) / (4 * Real.log (X : ℝ)) ≤ ((primesInBand130 (X / 16 + 1) X).card : ℝ) := by
  set Y : ℕ := X / 16
  have hY_ge : 16 ≤ Y := by omega
  have hdisj : Disjoint (primesInBand130 1 Y) (primesInBand130 (Y + 1) X) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  have hunion : primesInBand130 1 X = primesInBand130 1 Y ∪ primesInBand130 (Y + 1) X := by
    ext p; simp only [primesInBand130, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hpr⟩
      by_cases hle : p ≤ Y
      · exact Or.inl ⟨⟨h1, hle⟩, hpr⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hpr⟩
    · rintro (⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩)
      · exact ⟨⟨h1, by omega⟩, hpr⟩
      · exact ⟨⟨by omega, h2⟩, hpr⟩
  have hcard_eq : (primesInBand130 1 X).card = (primesInBand130 1 Y).card + (primesInBand130 (Y + 1) X).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hlo := card_primes_le_ge_130 (by omega : 10 ≤ X)
  have hhi := card_primes_le_le_130 hY_ge
  have hX_r : (10 ^ 6 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hY_r_le : (Y : ℝ) ≤ (X : ℝ) / 16 := by
    have h1 : 16 * Y ≤ X := Nat.mul_div_le X 16
    have h2 : 16 * (Y : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1
    linarith only [h2]
  have hY_r_ge : (X : ℝ) / 32 ≤ (Y : ℝ) := by
    have h1 : X ≤ 32 * Y := by omega
    have h2 : (X : ℝ) ≤ 32 * (Y : ℝ) := by exact_mod_cast h1
    linarith only [h2]
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith only [hX_r])
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hlog2_ge : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2_le : Real.log 2 ≤ 0.70 := by linarith only [Real.log_two_lt_d9]
  have hlogX_ge12 : (12 : ℝ) ≤ Real.log (X : ℝ) := by
    have h2_18 : (2 : ℝ) ^ (18 : ℕ) ≤ (X : ℝ) := by
      calc (2 : ℝ) ^ (18 : ℕ) = 262144 := by norm_num
        _ ≤ (10 ^ 6 : ℝ) := by norm_num
        _ ≤ (X : ℝ) := hX_r
    have h1 := Real.log_le_log (by positivity) h2_18
    rw [Real.log_pow] at h1
    push_cast at h1; linarith only [h1, hlog2_ge]
  have hlogY_ge : (7 : ℝ) / 10 * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hY_r_ge
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; ring
    rw [hlog32] at h1
    linarith only [h1, hlog2_le, hlogX_ge12]
  have hterm_hi : 4 * (Y : ℝ) * Real.log 2 / Real.log (Y : ℝ) ≤
      (5 : ℝ) / 14 * ((X : ℝ) * Real.log 2 / Real.log (X : ℝ)) := by
    have hnum : 4 * (Y : ℝ) * Real.log 2 ≤ ((X : ℝ) * Real.log 2) / 4 := by
      have hlog2_pos : 0 < Real.log 2 := by linarith only [hlog2_ge]
      nlinarith only [hY_r_le, hlog2_pos]
    calc 4 * (Y : ℝ) * Real.log 2 / Real.log (Y : ℝ)
        ≤ (((X : ℝ) * Real.log 2) / 4) / ((7 : ℝ) / 10 * Real.log (X : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hlogY_ge
      _ = (5 : ℝ) / 14 * ((X : ℝ) * Real.log 2 / Real.log (X : ℝ)) := by ring
  have hsqrtY_le : Real.sqrt (Y : ℝ) + 2 ≤ (X : ℝ) / (10 * Real.log (X : ℝ)) := by
    have hsqrt_le : Real.sqrt (Y : ℝ) ≤ Real.sqrt (X : ℝ) / 4 := by
      calc Real.sqrt (Y : ℝ) ≤ Real.sqrt ((X : ℝ) / 16) := Real.sqrt_le_sqrt hY_r_le
        _ = Real.sqrt (X : ℝ) / Real.sqrt 16 := Real.sqrt_div (by positivity) 16
        _ = Real.sqrt (X : ℝ) / 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_ge : (1000 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [show (1000 : ℝ) = Real.sqrt (10 ^ 6) by rw [show (10 ^ 6 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hX_r
    have hlog_le_sqrt : Real.log (X : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (X : ℝ)) := by
      have h1 : Real.log (Real.sqrt (Real.sqrt (X : ℝ))) ≤ Real.sqrt (Real.sqrt (X : ℝ)) :=
        le_trans (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity)))) (by linarith)
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (by positivity)] at h1
      linarith only [h1]
    have hmul_le : (Real.sqrt (X : ℝ) / 4 + 2) * (10 * Real.log (X : ℝ)) ≤ (X : ℝ) := by
      set s := Real.sqrt (X : ℝ)
      have hs_sq : s * s = (X : ℝ) := Real.mul_self_sqrt (by positivity)
      have hs_ge : 1000 ≤ s := hsqrt_ge
      have hss_le : Real.sqrt s ≤ s / 30 := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith only [hs_ge]
      have hlog_le_s : Real.log (X : ℝ) ≤ 4 * (s / 30) := by linarith only [hlog_le_sqrt, hss_le]
      nlinarith only [hs_sq, hs_ge, hlog_le_s, hlogX_pos]
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hsqrt_le, hmul_le, hlogX_pos]
  have hcard_r : ((primesInBand130 (Y + 1) X).card : ℝ) =
      ((primesInBand130 1 X).card : ℝ) - ((primesInBand130 1 Y).card : ℝ) := by
    have : ((primesInBand130 1 X).card : ℝ) = ((primesInBand130 1 Y).card : ℝ) + ((primesInBand130 (Y + 1) X).card : ℝ) := by
      exact_mod_cast hcard_eq
    linarith only [this]
  rw [hcard_r]
  have hmain : (X : ℝ) / (4 * Real.log (X : ℝ)) + (X : ℝ) / (10 * Real.log (X : ℝ)) ≤
      (9 : ℝ) / 14 * ((X : ℝ) * Real.log 2 / Real.log (X : ℝ)) := by
    have hlhs : (X : ℝ) / (4 * Real.log (X : ℝ)) + (X : ℝ) / (10 * Real.log (X : ℝ)) =
        (7 : ℝ) / 20 * ((X : ℝ) / Real.log (X : ℝ)) := by field_simp [hlogX_pos.ne']; ring
    have hrhs : (9 : ℝ) / 14 * ((X : ℝ) * Real.log 2 / Real.log (X : ℝ)) =
        ((9 : ℝ) / 14 * Real.log 2) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    rw [hlhs, hrhs]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith only [hlog2_ge]
  linarith only [hlo, hhi, hterm_hi, hsqrtY_le, hmain]

private lemma two_sin_mul_sum_cos_Icc_130 (A B : ℕ) (hAB : A ≤ B) (θ : ℝ) :
    2 * Real.sin (Real.pi * θ) * (∑ n ∈ Finset.Icc A B, Real.cos (2 * Real.pi * (n : ℝ) * θ)) =
      Real.sin (Real.pi * (2 * (B : ℝ) + 1) * θ) - Real.sin (Real.pi * (2 * (A : ℝ) - 1) * θ) := by
  have hstep : ∀ n : ℕ,
      2 * Real.sin (Real.pi * θ) * Real.cos (2 * Real.pi * (n : ℝ) * θ) =
        Real.sin (Real.pi * (2 * (n : ℝ) + 1) * θ) - Real.sin (Real.pi * (2 * (n : ℝ) - 1) * θ) := fun n => by
    have h1 := Real.sin_add (2 * Real.pi * (n : ℝ) * θ) (Real.pi * θ)
    have h2 := Real.sin_sub (2 * Real.pi * (n : ℝ) * θ) (Real.pi * θ)
    have ha1 : 2 * Real.pi * (n : ℝ) * θ + Real.pi * θ = Real.pi * (2 * (n : ℝ) + 1) * θ := by ring
    have ha2 : 2 * Real.pi * (n : ℝ) * θ - Real.pi * θ = Real.pi * (2 * (n : ℝ) - 1) * θ := by ring
    rw [ha1] at h1; rw [ha2] at h2
    linarith only [h1, h2]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun n _ => hstep n]
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have hIcc : Finset.Icc A (k + 1) = insert (k + 1) (Finset.Icc A k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc A k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hmatch : Real.pi * (2 * ((k + 1 : ℕ) : ℝ) - 1) * θ = Real.pi * (2 * (k : ℝ) + 1) * θ := by
      push_cast; ring
    rw [hmatch]; ring

private lemma two_sin_mul_sum_sin_Icc_130 (A B : ℕ) (hAB : A ≤ B) (θ : ℝ) :
    2 * Real.sin (Real.pi * θ) * (∑ n ∈ Finset.Icc A B, Real.sin (2 * Real.pi * (n : ℝ) * θ)) =
      Real.cos (Real.pi * (2 * (A : ℝ) - 1) * θ) - Real.cos (Real.pi * (2 * (B : ℝ) + 1) * θ) := by
  have hstep : ∀ n : ℕ,
      2 * Real.sin (Real.pi * θ) * Real.sin (2 * Real.pi * (n : ℝ) * θ) =
        Real.cos (Real.pi * (2 * (n : ℝ) - 1) * θ) - Real.cos (Real.pi * (2 * (n : ℝ) + 1) * θ) := fun n => by
    have h1 := Real.cos_add (2 * Real.pi * (n : ℝ) * θ) (Real.pi * θ)
    have h2 := Real.cos_sub (2 * Real.pi * (n : ℝ) * θ) (Real.pi * θ)
    have ha1 : 2 * Real.pi * (n : ℝ) * θ + Real.pi * θ = Real.pi * (2 * (n : ℝ) + 1) * θ := by ring
    have ha2 : 2 * Real.pi * (n : ℝ) * θ - Real.pi * θ = Real.pi * (2 * (n : ℝ) - 1) * θ := by ring
    rw [ha1] at h1; rw [ha2] at h2
    linarith only [h1, h2]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun n _ => hstep n]
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have hIcc : Finset.Icc A (k + 1) = insert (k + 1) (Finset.Icc A k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc A k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hmatch : Real.pi * (2 * ((k + 1 : ℕ) : ℝ) - 1) * θ = Real.pi * (2 * (k : ℝ) + 1) * θ := by
      push_cast; ring
    rw [hmatch]; ring

private lemma abs_sum_cos_Icc_le_130 (A B : ℕ) (hAB : A ≤ B) (θ : ℝ) (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    |∑ n ∈ Finset.Icc A B, Real.cos (2 * Real.pi * (n : ℝ) * θ)| ≤ 1 / |Real.sin (Real.pi * θ)| := by
  have h1 := congrArg abs (two_sin_mul_sum_cos_Icc_130 A B hAB θ)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  have h2 : |Real.sin (Real.pi * (2 * (B : ℝ) + 1) * θ) - Real.sin (Real.pi * (2 * (A : ℝ) - 1) * θ)| ≤ 2 := by
    calc _ ≤ |Real.sin (Real.pi * (2 * (B : ℝ) + 1) * θ)| + |Real.sin (Real.pi * (2 * (A : ℝ) - 1) * θ)| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  have h3 : 2 * |Real.sin (Real.pi * θ)| * |∑ n ∈ Finset.Icc A B, Real.cos (2 * Real.pi * (n : ℝ) * θ)| ≤ 2 := by
    linarith only [h1, h2]
  have hpos : 0 < |Real.sin (Real.pi * θ)| := abs_pos.mpr hsin
  rw [le_div_iff₀ hpos]; linarith only [h3]

private lemma fejer_kernel_identity_130 (M : ℕ) (θ : ℝ) :
    (∑ j ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
    (∑ j ∈ Finset.range (M + 1), Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2 =
      ((M + 1 : ℕ) : ℝ) +
      2 * ∑ k ∈ Finset.Icc 1 M, (((M + 1 - k : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * θ)) := by
  have hexp :
      (∑ j ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
      (∑ j ∈ Finset.range (M + 1), Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2 =
      ∑ j ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
        Real.cos (2 * Real.pi * ((j : ℝ) - (l : ℝ)) * θ) := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hsub := Real.cos_sub (2 * Real.pi * (j : ℝ) * θ) (2 * Real.pi * (l : ℝ) * θ)
    have harg : 2 * Real.pi * (j : ℝ) * θ - 2 * Real.pi * (l : ℝ) * θ =
        2 * Real.pi * ((j : ℝ) - (l : ℝ)) * θ := by ring
    rw [harg] at hsub; linarith only [hsub]
  rw [hexp]; clear hexp
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : ∑ j ∈ Finset.range (M + 2), ∑ l ∈ Finset.range (M + 2),
          Real.cos (2 * Real.pi * ((j : ℝ) - (l : ℝ)) * θ) =
        (∑ j ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
          Real.cos (2 * Real.pi * ((j : ℝ) - (l : ℝ)) * θ)) +
        1 + 2 * ∑ k ∈ Finset.Icc 1 (M + 1), Real.cos (2 * Real.pi * (k : ℝ) * θ) := by
      rw [Finset.sum_range_succ]
      have hinner : ∀ j ∈ Finset.range (M + 1),
          ∑ l ∈ Finset.range (M + 2), Real.cos (2 * Real.pi * ((j : ℝ) - (l : ℝ)) * θ) =
          (∑ l ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * ((j : ℝ) - (l : ℝ)) * θ)) +
          Real.cos (2 * Real.pi * ((M + 1 - j : ℕ) : ℝ) * θ) := fun j hj => by
        rw [Finset.sum_range_succ]
        have hjle : j ≤ M + 1 := by have := Finset.mem_range.mp hj; omega
        have harg : 2 * Real.pi * ((j : ℝ) - ((M + 1 : ℕ) : ℝ)) * θ =
            -(2 * Real.pi * ((M + 1 - j : ℕ) : ℝ) * θ) := by
          rw [Nat.cast_sub hjle]; ring
        rw [harg, Real.cos_neg]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ (f := fun l => Real.cos (2 * Real.pi * (((M + 1 : ℕ) : ℝ) - (l : ℝ)) * θ))]
      have hdiag : Real.cos (2 * Real.pi * (((M + 1 : ℕ) : ℝ) - ((M + 1 : ℕ) : ℝ)) * θ) = 1 := by simp
      rw [hdiag]
      have hbij : ∑ j ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * ((M + 1 - j : ℕ) : ℝ) * θ) =
          ∑ k ∈ Finset.Icc 1 (M + 1), Real.cos (2 * Real.pi * (k : ℝ) * θ) := by
        refine Finset.sum_bij (fun j _ => M + 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j₁ hj₁ j₂ hj₂ h; have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega
        · intro k hk; have := Finset.mem_Icc.mp hk
          exact ⟨M + 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      have hbij2 : ∑ l ∈ Finset.range (M + 1),
            Real.cos (2 * Real.pi * (((M + 1 : ℕ) : ℝ) - (l : ℝ)) * θ) =
          ∑ j ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * ((M + 1 - j : ℕ) : ℝ) * θ) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        have hle : l ≤ M + 1 := by have := Finset.mem_range.mp hl; omega
        rw [Nat.cast_sub hle]
      rw [hbij2, hbij]; ring
    rw [hsplit, ih]
    have hIcc_succ : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hIcc_succ, Finset.sum_insert hnot, Finset.sum_insert hnot]
    have hterm : ∀ k ∈ Finset.Icc 1 M,
        (((M + 2 - k : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * θ)) =
        (((M + 1 - k : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * θ)) +
        Real.cos (2 * Real.pi * (k : ℝ) * θ) := fun k hk => by
      have hk_le : k ≤ M := (Finset.mem_Icc.mp hk).2
      have hsub : M + 2 - k = (M + 1 - k) + 1 := by omega
      rw [hsub]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    simp only [show M + 2 - (M + 1) = 1 by omega, Nat.cast_one, one_mul]
    push_cast; ring

private lemma fejer_kernel_le_130 (M : ℕ) (θ : ℝ) (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    1 + 2 * ∑ k ∈ Finset.Icc 1 M, (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * θ) ≤
      2 / (((M + 1 : ℕ) : ℝ) * Real.sin (Real.pi * θ) ^ 2) := by
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hident := fejer_kernel_identity_130 M θ
  have hlhs_eq :
      1 + 2 * ∑ k ∈ Finset.Icc 1 M, (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * θ) =
      (((M + 1 : ℕ) : ℝ) +
        2 * ∑ k ∈ Finset.Icc 1 M, (((M + 1 - k : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * θ))) /
        ((M + 1 : ℕ) : ℝ) := by
    rw [add_div, div_self hM1_pos.ne', mul_div_assoc, Finset.sum_div]
    congr 2; refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ M + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
    rw [Nat.cast_sub hk_le]; field_simp [hM1_pos.ne']
  rw [hlhs_eq, ← hident]
  have hIcc_eq : Finset.range (M + 1) = Finset.Icc 0 M := by ext j; simp
  rw [hIcc_eq]
  have hcos_bd : |2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)| ≤ 2 := by
    rw [two_sin_mul_sum_cos_Icc_130 0 M (Nat.zero_le M) θ]
    calc _ ≤ |Real.sin (Real.pi * (2 * (M : ℝ) + 1) * θ)| + |Real.sin (Real.pi * (2 * (0 : ℝ) - 1) * θ)| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  have hsin_bd : |2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)| ≤ 2 := by
    rw [two_sin_mul_sum_sin_Icc_130 0 M (Nat.zero_le M) θ]
    calc _ ≤ |Real.cos (Real.pi * (2 * (0 : ℝ) - 1) * θ)| + |Real.cos (Real.pi * (2 * (M : ℝ) + 1) * θ)| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  have hsq1 : (2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 ≤ 4 := by
    have := sq_le_sq.mpr (show |2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)| ≤ |2| by simpa using hcos_bd)
    linarith only [this]
  have hsq2 : (2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2 ≤ 4 := by
    have := sq_le_sq.mpr (show |2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)| ≤ |2| by simpa using hsin_bd)
    linarith only [this]
  have hsin2_pos : 0 < Real.sin (Real.pi * θ) ^ 2 := sq_pos_of_ne_zero hsin
  have hsum_le :
      (∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
      (∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2 ≤
      2 / Real.sin (Real.pi * θ) ^ 2 := by
    rw [le_div_iff₀ hsin2_pos]
    have hexp1 : 4 * Real.sin (Real.pi * θ) ^ 2 *
        ((∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
         (∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2) =
        (2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
        (2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2 := by ring
    linarith only [hexp1, hsq1, hsq2]
  calc ((∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
        (∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2) / ((M + 1 : ℕ) : ℝ)
      ≤ (2 / Real.sin (Real.pi * θ) ^ 2) / ((M + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hsum_le hM1_pos.le
    _ = 2 / (((M + 1 : ℕ) : ℝ) * Real.sin (Real.pi * θ) ^ 2) := by ring

private lemma two_mul_le_abs_sin_pi_130 (x d : ℝ) (hd0 : 0 ≤ d) (hd_le : d ≤ 1 / 2)
    (hdist : ∀ m : ℤ, d ≤ |x - (m : ℝ)|) :
    2 * d ≤ |Real.sin (Real.pi * x)| := by
  set m : ℤ := ⌊x + 1 / 2⌋
  set y : ℝ := x - (m : ℝ)
  have hy_lo : -(1 / 2 : ℝ) ≤ y := by
    have h1 : (m : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
    dsimp only [y]; linarith only [h1]
  have hy_hi : y ≤ 1 / 2 := by
    have h1 : x + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
    dsimp only [y]; linarith only [h1]
  have hy_abs_le : |y| ≤ 1 / 2 := abs_le.mpr ⟨hy_lo, hy_hi⟩
  have hy_abs_ge : d ≤ |y| := hdist m
  have hsin_eq : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * y)| := by
    have hx : Real.pi * x = Real.pi * y + (m : ℝ) * Real.pi := by dsimp only [y]; ring
    rw [hx, Real.sin_add_int_mul_pi, abs_mul]
    have h1 : |((-1 : ℝ) ^ m)| = 1 := by
      rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, show (k + k : ℤ) = 2 * k by ring, _root_.zpow_mul]; norm_num
      · rw [hk, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), _root_.zpow_mul]; norm_num
    rw [h1, one_mul]
  rw [hsin_eq]
  have hsin_abs : |Real.sin (Real.pi * y)| = Real.sin (Real.pi * |y|) := by
    rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith only [Real.pi_pos, hy_hi]))]
    · have hnn : 0 ≤ -y := by linarith only [hy0]
      have hle : -y ≤ 1 / 2 := by linarith only [hy_lo]
      have hsin_nn : 0 ≤ Real.sin (Real.pi * (-y)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith only [Real.pi_pos, hle])
      have hneg_sin : Real.sin (Real.pi * y) = -Real.sin (Real.pi * (-y)) := by
        rw [← Real.sin_neg]; congr 1; ring
      rw [abs_of_nonpos hy0, hneg_sin, abs_neg, abs_of_nonneg hsin_nn]
  rw [hsin_abs]
  have h1 := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |y|)
    (by nlinarith only [Real.pi_pos, hy_abs_le] : Real.pi * |y| ≤ Real.pi / 2)
  have hsimp : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by field_simp [Real.pi_pos.ne']
  rw [hsimp] at h1
  linarith only [h1, hy_abs_ge]

private lemma harmonic_sum_le_one_add_log_130 (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [(by linarith only [hk_pos] : (k : ℝ) + 1 ≠ 0)]; ring
      linarith only [hlog, hsub]
    linarith only [ih, hstep]

private lemma sum_inv_inj_le_130 {α : Type*} (S : Finset α) (N : ℕ) (hN : 1 ≤ N)
    (hcard : S.card ≤ N) (d : α → ℕ) (hd_pos : ∀ x ∈ S, 1 ≤ d x)
    (hd_inj : Set.InjOn d S) :
    ∑ x ∈ S, (1 : ℝ) / (d x : ℝ) ≤ 2 + Real.log (N : ℝ) := by
  classical
  set S_le := S.filter (fun x => d x ≤ N)
  set S_gt := S.filter (fun x => ¬ d x ≤ N)
  have hsplit : ∑ x ∈ S, (1 : ℝ) / (d x : ℝ) =
      (∑ x ∈ S_le, (1 : ℝ) / (d x : ℝ)) + (∑ x ∈ S_gt, (1 : ℝ) / (d x : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not S (fun x => d x ≤ N) (fun x => (1 : ℝ) / (d x : ℝ))).symm
  have hle1 : ∑ x ∈ S_le, (1 : ℝ) / (d x : ℝ) ≤ 1 + Real.log (N : ℝ) := by
    have himg : ∑ x ∈ S_le, (1 : ℝ) / (d x : ℝ) = ∑ m ∈ S_le.image d, (1 : ℝ) / (m : ℝ) := by
      rw [Finset.sum_image]
      intro x hx y hy hxy
      exact hd_inj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
    rw [himg]
    have hsub : S_le.image d ⊆ Finset.Icc 1 N := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
      have hx1 := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨hd_pos x hx1.1, hx1.2⟩
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      (harmonic_sum_le_one_add_log_130 N hN)
  have hle2 : ∑ x ∈ S_gt, (1 : ℝ) / (d x : ℝ) ≤ 1 := by
    calc ∑ x ∈ S_gt, (1 : ℝ) / (d x : ℝ)
        ≤ ∑ _x ∈ S_gt, (1 : ℝ) / (N : ℝ) := Finset.sum_le_sum fun x hx => by
          have hgt : N < d x := not_le.mp (Finset.mem_filter.mp hx).2
          exact one_div_le_one_div_of_le (by exact_mod_cast hN) (by exact_mod_cast hgt.le)
      _ = (S_gt.card : ℝ) * (1 / (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast le_trans (Finset.card_filter_le _ _) hcard) (by positivity)
      _ = 1 := by field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]
  linarith only [hsplit, hle1, hle2]

private lemma sum_comm4_130 {α β γ δ : Type*} (s₁ : Finset α) (s₂ : Finset β) (s₃ : Finset γ) (s₄ : Finset δ)
    (g : α → β → γ → δ → ℝ) :
    ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, g a b c d =
      ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, ∑ a ∈ s₁, g a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

private lemma exists_prime_hit_all_buckets_130 {r e₀ U X : ℕ} (hr : 2 ≤ r) (he0 : 1 ≤ e₀) (hX : 10 ^ 6 ≤ X)
    (H : Finset ℕ) (hH_ne : H.Nonempty) (hH_sub : ∀ h ∈ H, 1 ≤ h ∧ h ≤ U)
    (hMU_lt : 2 * (32 * r ^ 2) * U < e₀)
    (hN_big : 64 * ((32 * r ^ 2 : ℕ) : ℝ) ^ 2 *
      ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (H.card : ℝ))) * Real.log (X : ℝ) <
      (H.card : ℝ) * (X : ℝ)) :
    ∃ q ∈ primesInBand130 (X / 16 + 1) X,
      ∀ b : Fin r, ∃ h ∈ H,
        (b.val : ℝ) / (r : ℝ) ≤ Int.fract ((q : ℝ) * (h : ℝ) / (e₀ : ℝ)) ∧
        Int.fract ((q : ℝ) * (h : ℝ) / (e₀ : ℝ)) < ((b.val : ℝ) + 1) / (r : ℝ) := by
  set M : ℕ := 32 * r ^ 2
  set N : ℕ := H.card
  have hN_pos : 1 ≤ N := Finset.card_pos.mpr hH_ne
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hr_rpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hM_pos : 1 ≤ M := by dsimp only [M]; nlinarith
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  set Qset := primesInBand130 (X / 16 + 1) X
  have hQ_ge := card_primes_in_band_ge_130 hX
  let E_fn : ℕ → ℝ := fun n =>
    ∑ k ∈ Finset.Icc 1 M,
      (((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h : ℝ) / (e₀ : ℝ))) / (N : ℝ)) ^ 2 +
       ((∑ h ∈ H, Real.sin (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h : ℝ) / (e₀ : ℝ))) / (N : ℝ)) ^ 2)
  have hE_nn : ∀ n, 0 ≤ E_fn n := fun n =>
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmiss_lb : ∀ q ∈ Qset,
      (¬ ∀ b : Fin r, ∃ h ∈ H,
        (b.val : ℝ) / (r : ℝ) ≤ Int.fract ((q : ℝ) * (h : ℝ) / (e₀ : ℝ)) ∧
        Int.fract ((q : ℝ) * (h : ℝ) / (e₀ : ℝ)) < ((b.val : ℝ) + 1) / (r : ℝ)) →
      1 / (16 * (M : ℝ)) ≤ E_fn q := fun q _ hmiss => by
    push Not at hmiss
    obtain ⟨b, hb⟩ := hmiss
    set phi : ℝ := ((b.val : ℝ) + 1 / 2) / (r : ℝ)
    have hdist : ∀ h ∈ H, ∀ m : ℤ, 1 / (2 * (r : ℝ)) ≤ |(q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi - (m : ℝ)| := fun h hh m => by
      set x : ℝ := (q : ℝ) * (h : ℝ) / (e₀ : ℝ)
      set fx : ℝ := Int.fract x
      have hfx0 : 0 ≤ fx := Int.fract_nonneg x
      have hfx1 : fx < 1 := Int.fract_lt_one x
      have hfx_out : fx < (b.val : ℝ) / (r : ℝ) ∨ ((b.val : ℝ) + 1) / (r : ℝ) ≤ fx := by
        by_contra hnot; push Not at hnot
        exact absurd (hb h hh hnot.1) (not_le.mpr hnot.2)
      set k : ℤ := ⌊x⌋ - m
      have hdiff_eq : x - phi - (m : ℝ) = fx - phi + (k : ℝ) := by
        dsimp only [fx, k, Int.fract]; push_cast; ring
      rw [hdiff_eq]
      have hb_hi : ((b.val : ℝ) + 1) / (r : ℝ) ≤ 1 := by
        rw [div_le_one hr_rpos]; exact_mod_cast b.isLt
      have hphi_lo : 1 / (2 * (r : ℝ)) ≤ phi := by
        dsimp only [phi]
        rw [div_le_div_iff₀ (by positivity) hr_rpos]
        have hb0 : (0 : ℝ) ≤ (b.val : ℝ) := Nat.cast_nonneg _
        nlinarith only [hb0, hr_rpos]
      have hphi_hi : phi ≤ 1 - 1 / (2 * (r : ℝ)) := by
        have h1 : phi + 1 / (2 * (r : ℝ)) = ((b.val : ℝ) + 1) / (r : ℝ) := by
          dsimp only [phi]; field_simp [hr_rpos.ne']; ring
        linarith only [h1, hb_hi]
      have h2r_pos : (0 : ℝ) < 1 / (2 * (r : ℝ)) := by positivity
      rcases lt_trichotomy k 0 with hk_neg | hk_zero | hk_pos
      · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
        have hneg : fx - phi + (k : ℝ) ≤ -(1 / (2 * (r : ℝ))) := by linarith only [hfx1, hphi_lo, hk_le]
        rw [abs_of_nonpos (by linarith only [hneg, h2r_pos])]; linarith only [hneg]
      · rw [hk_zero, Int.cast_zero, add_zero]
        rcases hfx_out with hlt | hge
        · have h1 : fx - phi ≤ -(1 / (2 * (r : ℝ))) := by
            have h2 : phi - (b.val : ℝ) / (r : ℝ) = 1 / (2 * (r : ℝ)) := by
              dsimp only [phi]; field_simp [hr_rpos.ne']; ring
            linarith only [hlt, h2]
          rw [abs_of_nonpos (by linarith only [h1, h2r_pos])]; linarith only [h1]
        · have h1 : 1 / (2 * (r : ℝ)) ≤ fx - phi := by
            have h2 : ((b.val : ℝ) + 1) / (r : ℝ) - phi = 1 / (2 * (r : ℝ)) := by
              dsimp only [phi]; field_simp [hr_rpos.ne']; ring
            linarith only [hge, h2]
          rw [abs_of_nonneg (by linarith only [h1, h2r_pos])]; exact h1
      · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        have hpos : 1 / (2 * (r : ℝ)) ≤ fx - phi + (k : ℝ) := by linarith only [hfx0, hphi_hi, hk_ge]
        rw [abs_of_nonneg (by linarith only [hpos, h2r_pos])]; exact hpos
    have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hfejer_h : ∀ h ∈ H,
        1 + 2 * ∑ k ∈ Finset.Icc 1 M,
          (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) ≤
        1 / 16 := fun h hh => by
      have hsin_ge : 1 / (r : ℝ) ≤ |Real.sin (Real.pi * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))| := by
        have h1 := two_mul_le_abs_sin_pi_130 ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi) (1 / (2 * (r : ℝ)))
          (by positivity) (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hr_ge2])
          (hdist h hh)
        have h2 : 2 * (1 / (2 * (r : ℝ))) = 1 / (r : ℝ) := by field_simp [hr_rpos.ne']
        linarith only [h1, h2]
      have hsin_ne : Real.sin (Real.pi * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) ≠ 0 :=
        abs_pos.mp (lt_of_lt_of_le (by positivity) hsin_ge)
      have hfk := fejer_kernel_le_130 M ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi) hsin_ne
      have hsq : (1 / (r : ℝ)) ^ 2 ≤ Real.sin (Real.pi * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) ^ 2 := by
        rw [← sq_abs (Real.sin _)]
        exact pow_le_pow_left₀ (by positivity) hsin_ge 2
      have hden_ge : 32 ≤ ((M + 1 : ℕ) : ℝ) * Real.sin (Real.pi * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) ^ 2 := by
        have hM_ge : 32 * (r : ℝ) ^ 2 ≤ ((M + 1 : ℕ) : ℝ) := by dsimp only [M]; push_cast; linarith
        calc (32 : ℝ) = 32 * (r : ℝ) ^ 2 * (1 / (r : ℝ)) ^ 2 := by field_simp [hr_rpos.ne']
          _ ≤ ((M + 1 : ℕ) : ℝ) * Real.sin (Real.pi * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) ^ 2 :=
              mul_le_mul hM_ge hsq (by positivity) (by positivity)
      calc _ ≤ 2 / (((M + 1 : ℕ) : ℝ) * Real.sin (Real.pi * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) ^ 2) := hfk
        _ ≤ 2 / 32 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
        _ = 1 / 16 := by norm_num
    have havg : (15 : ℝ) / 16 ≤
        -2 * ∑ k ∈ Finset.Icc 1 M,
          (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
          ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ)) := by
      have hsum := Finset.sum_le_sum hfejer_h
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm] at hsum
      have hcomm : ∑ k ∈ Finset.Icc 1 M, ∑ h ∈ H,
            (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) =
          ∑ k ∈ Finset.Icc 1 M,
            (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
            ∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) :=
        Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      rw [hcomm] at hsum
      have hdiv := div_le_div_of_nonneg_right hsum hN_rpos.le
      rw [add_div, div_self hN_rpos.ne', mul_div_assoc, Finset.sum_div, mul_div_cancel_left₀ _ hN_rpos.ne'] at hdiv
      have hterm_div : ∑ k ∈ Finset.Icc 1 M,
            ((1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
              ∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ) =
          ∑ k ∈ Finset.Icc 1 M,
            (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
            ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ)) :=
        Finset.sum_congr rfl fun _ _ => mul_div_assoc _ _ _
      rw [hterm_div] at hdiv
      linarith only [hdiv]
    let Ck : ℕ → ℝ := fun k => (∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * (q : ℝ) * (h : ℝ) / (e₀ : ℝ))) / (N : ℝ)
    let Sk : ℕ → ℝ := fun k => (∑ h ∈ H, Real.sin (2 * Real.pi * (k : ℝ) * (q : ℝ) * (h : ℝ) / (e₀ : ℝ))) / (N : ℝ)
    have hterm_le : ∀ k ∈ Finset.Icc 1 M,
        |(1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
          ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ))| ≤
        Real.sqrt (Ck k ^ 2 + Sk k ^ 2) := fun k hk => by
      have hk_le : (k : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ M + 1 by have := (Finset.mem_Icc.mp hk).2; omega)
      have hw0 : 0 ≤ 1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ) := by
        rw [sub_nonneg, div_le_one (by positivity)]; exact hk_le
      have hw1 : 1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 1 := by
        have : (0 : ℝ) ≤ (k : ℝ) / ((M + 1 : ℕ) : ℝ) := by positivity
        linarith only [this]
      have hcos_exp : (∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ) =
          Ck k * Real.cos (2 * Real.pi * (k : ℝ) * phi) + Sk k * Real.sin (2 * Real.pi * (k : ℝ) * phi) := by
        have h1 : ∀ h ∈ H,
            Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) =
            Real.cos (2 * Real.pi * (k : ℝ) * (q : ℝ) * (h : ℝ) / (e₀ : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * phi) +
            Real.sin (2 * Real.pi * (k : ℝ) * (q : ℝ) * (h : ℝ) / (e₀ : ℝ)) * Real.sin (2 * Real.pi * (k : ℝ) * phi) := fun h _ => by
          have ha : 2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi) =
              2 * Real.pi * (k : ℝ) * (q : ℝ) * (h : ℝ) / (e₀ : ℝ) - 2 * Real.pi * (k : ℝ) * phi := by ring
          rw [ha, Real.cos_sub]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, add_div]
        dsimp only [Ck, Sk]; ring
      rw [abs_mul, abs_of_nonneg hw0, hcos_exp]
      have hcs : |Ck k * Real.cos (2 * Real.pi * (k : ℝ) * phi) + Sk k * Real.sin (2 * Real.pi * (k : ℝ) * phi)| ≤
          Real.sqrt (Ck k ^ 2 + Sk k ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        have htrig : Real.cos (2 * Real.pi * (k : ℝ) * phi) ^ 2 + Real.sin (2 * Real.pi * (k : ℝ) * phi) ^ 2 = 1 :=
          Real.cos_sq_add_sin_sq _
        have hsq_nn : 0 ≤ (Ck k * Real.sin (2 * Real.pi * (k : ℝ) * phi) - Sk k * Real.cos (2 * Real.pi * (k : ℝ) * phi)) ^ 2 :=
          sq_nonneg _
        nlinarith only [htrig, hsq_nn]
      calc (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
              |Ck k * Real.cos (2 * Real.pi * (k : ℝ) * phi) + Sk k * Real.sin (2 * Real.pi * (k : ℝ) * phi)|
          ≤ 1 * Real.sqrt (Ck k ^ 2 + Sk k ^ 2) := mul_le_mul hw1 hcs (abs_nonneg _) (by norm_num)
        _ = Real.sqrt (Ck k ^ 2 + Sk k ^ 2) := one_mul _
    have hsum_sqrt : (15 : ℝ) / 32 ≤ ∑ k ∈ Finset.Icc 1 M, Real.sqrt (Ck k ^ 2 + Sk k ^ 2) := by
      have h1 : (15 : ℝ) / 32 ≤ |∑ k ∈ Finset.Icc 1 M,
          (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
          ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ))| := by
        have h2 : (15 : ℝ) / 32 ≤ -(∑ k ∈ Finset.Icc 1 M,
            (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
            ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ))) := by
          linarith only [havg]
        exact le_trans h2 (neg_le_abs _)
      exact le_trans h1 (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm_le))
    have hcs_M := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 M) (f := fun k => Real.sqrt (Ck k ^ 2 + Sk k ^ 2))
    have hcard_Icc : (Finset.Icc 1 M).card = M := by simp
    rw [hcard_Icc] at hcs_M
    have hsq_eq : ∑ k ∈ Finset.Icc 1 M, Real.sqrt (Ck k ^ 2 + Sk k ^ 2) ^ 2 = E_fn q :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [hsq_eq] at hcs_M
    have hsq_lb : ((15 : ℝ) / 32) ^ 2 ≤ (M : ℝ) * E_fn q :=
      le_trans (pow_le_pow_left₀ (by norm_num) hsum_sqrt 2) hcs_M
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hsq_lb, hM_rpos]
  set A_lo : ℕ := X / 16 + 1
  have hAX : A_lo ≤ X := by dsimp only [A_lo]; omega
  have hQ_sub : Qset ⊆ Finset.Icc A_lo X := Finset.filter_subset _ _
  have hsum_le_Icc : ∑ q ∈ Qset, E_fn q ≤ ∑ n ∈ Finset.Icc A_lo X, E_fn n :=
    Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun n _ _ => hE_nn n
  have hsum_Icc_ub : ∑ n ∈ Finset.Icc A_lo X, E_fn n ≤
      ((M : ℝ) / (N : ℝ)) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) := by
    have hrew : ∑ n ∈ Finset.Icc A_lo X, E_fn n =
        (1 / ((N : ℝ) ^ 2)) * ∑ k ∈ Finset.Icc 1 M, ∑ h₁ ∈ H, ∑ h₂ ∈ H,
          ∑ n ∈ Finset.Icc A_lo X, Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ))) := by
      let g : ℕ → ℕ → ℕ → ℕ → ℝ := fun n k h₁ h₂ =>
        Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ)))
      have hstep : ∀ n ∈ Finset.Icc A_lo X, E_fn n =
          (1 / ((N : ℝ) ^ 2)) * ∑ k ∈ Finset.Icc 1 M, ∑ h₁ ∈ H, ∑ h₂ ∈ H, g n k h₁ h₂ := fun n _ => by
        dsimp only [E_fn, g]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hdiv : ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h : ℝ) / (e₀ : ℝ))) / (N : ℝ)) ^ 2 +
            ((∑ h ∈ H, Real.sin (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h : ℝ) / (e₀ : ℝ))) / (N : ℝ)) ^ 2 =
            (1 / ((N : ℝ) ^ 2)) *
              ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h : ℝ) / (e₀ : ℝ))) ^ 2 +
               (∑ h ∈ H, Real.sin (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h : ℝ) / (e₀ : ℝ))) ^ 2) := by ring
        rw [hdiv]
        congr 1
        rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        have hsub := Real.cos_sub (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h₁ : ℝ) / (e₀ : ℝ))
          (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h₂ : ℝ) / (e₀ : ℝ))
        have harg : 2 * Real.pi * (k : ℝ) * (n : ℝ) * (h₁ : ℝ) / (e₀ : ℝ) -
            2 * Real.pi * (k : ℝ) * (n : ℝ) * (h₂ : ℝ) / (e₀ : ℝ) =
            2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ)) := by ring
        rw [harg] at hsub; linarith only [hsub]
      calc ∑ n ∈ Finset.Icc A_lo X, E_fn n
          = ∑ n ∈ Finset.Icc A_lo X, (1 / ((N : ℝ) ^ 2)) * ∑ k ∈ Finset.Icc 1 M, ∑ h₁ ∈ H, ∑ h₂ ∈ H, g n k h₁ h₂ :=
            Finset.sum_congr rfl hstep
        _ = (1 / ((N : ℝ) ^ 2)) * ∑ n ∈ Finset.Icc A_lo X, ∑ k ∈ Finset.Icc 1 M, ∑ h₁ ∈ H, ∑ h₂ ∈ H, g n k h₁ h₂ :=
            (Finset.mul_sum _ _ _).symm
        _ = (1 / ((N : ℝ) ^ 2)) * ∑ k ∈ Finset.Icc 1 M, ∑ h₁ ∈ H, ∑ h₂ ∈ H, ∑ n ∈ Finset.Icc A_lo X, g n k h₁ h₂ := by
            rw [sum_comm4_130]
    rw [hrew]
    have hinner_h1 : ∀ k ∈ Finset.Icc 1 M, ∀ h₁ ∈ H,
        ∑ h₂ ∈ H, ∑ n ∈ Finset.Icc A_lo X,
          Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ))) ≤
        (X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ)) := fun k hk h₁ hh₁ => by
      have hk_lo : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_hi : k ≤ M := (Finset.mem_Icc.mp hk).2
      have hsplit : ∑ h₂ ∈ H, ∑ n ∈ Finset.Icc A_lo X,
            Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ))) =
          (∑ n ∈ Finset.Icc A_lo X, Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₁ : ℝ)) / (e₀ : ℝ)))) +
          ∑ h₂ ∈ H.erase h₁, ∑ n ∈ Finset.Icc A_lo X,
            Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ))) :=
        (Finset.add_sum_erase H _ hh₁).symm
      rw [hsplit]
      have hdiag : ∑ n ∈ Finset.Icc A_lo X,
            Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₁ : ℝ)) / (e₀ : ℝ))) ≤ (X : ℝ) := by
        simp only [sub_self, mul_zero, zero_div, Real.cos_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard_le : (Finset.Icc A_lo X).card ≤ X := by rw [Nat.card_Icc]; dsimp only [A_lo]; omega
        exact_mod_cast hcard_le
      have hoff : ∀ h₂ ∈ H.erase h₁,
          ∑ n ∈ Finset.Icc A_lo X,
            Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ))) ≤
          (e₀ : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ) := fun h₂ hh₂ => by
        have hne : h₂ ≠ h₁ := (Finset.mem_erase.mp hh₂).1
        have hh₂_H : h₂ ∈ H := (Finset.mem_erase.mp hh₂).2
        set d_nat : ℕ := Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ))
        have hd_pos : 1 ≤ d_nat := by dsimp only [d_nat]; omega
        have hd_le_U : d_nat ≤ U := by
          have h1 := hH_sub h₁ hh₁; have h2 := hH_sub h₂ hh₂_H
          dsimp only [d_nat]; omega
        have hd_cast : |(h₁ : ℝ) - (h₂ : ℝ)| = (d_nat : ℝ) := by
          rcases le_total h₁ h₂ with hle | hle
          · have hd_eq : d_nat = h₂ - h₁ := by dsimp only [d_nat]; omega
            rw [hd_eq, Nat.cast_sub hle, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle))]; ring
          · have hd_eq : d_nat = h₁ - h₂ := by dsimp only [d_nat]; omega
            rw [hd_eq, Nat.cast_sub hle, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
        set θ : ℝ := (k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ)
        have hθ_abs : |θ| = (k : ℝ) * (d_nat : ℝ) / (e₀ : ℝ) := by
          dsimp only [θ]
          rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), hd_cast, abs_of_pos (by exact_mod_cast he0)]
        have hθ_lt_half : |θ| < 1 / 2 := by
          rw [hθ_abs, div_lt_iff₀ (by exact_mod_cast he0 : (0 : ℝ) < (e₀ : ℝ))]
          have hprod_le : 2 * (k * d_nat) < e₀ := by
            calc 2 * (k * d_nat) ≤ 2 * (M * U) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hk_hi hd_le_U)
              _ = 2 * M * U := by ring
              _ < e₀ := hMU_lt
          have hprod_r : 2 * ((k : ℝ) * (d_nat : ℝ)) < (e₀ : ℝ) := by exact_mod_cast hprod_le
          linarith only [hprod_r]
        have hθ_pos : 0 < |θ| := by rw [hθ_abs]; positivity
        have hsin_ge : 2 * |θ| ≤ |Real.sin (Real.pi * θ)| := by
          refine two_mul_le_abs_sin_pi_130 θ |θ| hθ_pos.le hθ_lt_half.le fun m => ?_
          rcases lt_trichotomy m 0 with hm | hm | hm
          · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
            have hlo : 1 - |θ| ≤ θ - (m : ℝ) := by have := neg_abs_le θ; linarith only [this, hm1]
            have : |θ| ≤ 1 - |θ| := by linarith only [hθ_lt_half]
            exact le_trans (by linarith only [this]) (le_trans hlo (le_abs_self _))
          · rw [hm, Int.cast_zero, sub_zero]
          · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            have hhi : θ - (m : ℝ) ≤ -(1 - |θ|) := by have := le_abs_self θ; linarith only [this, hm1]
            have : |θ| ≤ 1 - |θ| := by linarith only [hθ_lt_half]
            have hneg : 1 - |θ| ≤ |θ - (m : ℝ)| := le_trans (by linarith only [hhi]) (neg_le_abs _)
            linarith only [this, hneg]
        have hsin_ne : Real.sin (Real.pi * θ) ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hsin_ge)
        have hcos_le := le_trans (le_abs_self _) (abs_sum_cos_Icc_le_130 A_lo X hAX θ hsin_ne)
        have hinv_le : 1 / |Real.sin (Real.pi * θ)| ≤ (e₀ : ℝ) / (d_nat : ℝ) := by
          have h2θ_ge : (d_nat : ℝ) / (e₀ : ℝ) ≤ 2 * |θ| := by
            rw [hθ_abs]
            have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
            have h1 : (d_nat : ℝ) ≤ 2 * ((k : ℝ) * (d_nat : ℝ)) := by nlinarith only [hk_ge1, show (0 : ℝ) ≤ (d_nat : ℝ) by positivity]
            have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (e₀ : ℝ))
            rwa [mul_div_assoc] at h2
          calc 1 / |Real.sin (Real.pi * θ)|
              ≤ 1 / ((d_nat : ℝ) / (e₀ : ℝ)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_trans h2θ_ge hsin_ge)
            _ = (e₀ : ℝ) / (d_nat : ℝ) := by field_simp [(by exact_mod_cast hd_pos : (0 : ℝ) < (d_nat : ℝ)).ne',
                (by exact_mod_cast he0 : (0 : ℝ) < (e₀ : ℝ)).ne']
        exact le_trans hcos_le hinv_le
      set H_lt := (H.erase h₁).filter (fun h₂ => h₂ < h₁)
      set H_gt := (H.erase h₁).filter (fun h₂ => ¬ h₂ < h₁)
      have hsum_er : ∑ h₂ ∈ H.erase h₁, (e₀ : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ) ≤
          4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ)) := by
        have hsp : ∑ h₂ ∈ H.erase h₁, (e₀ : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ) =
            (e₀ : ℝ) * (∑ h₂ ∈ H_lt, (1 : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ)) +
            (e₀ : ℝ) * (∑ h₂ ∈ H_gt, (1 : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ)) := by
          rw [← Finset.sum_filter_add_sum_filter_not (H.erase h₁) (fun h₂ => h₂ < h₁),
              Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hsp]
        have hlt_bd : ∑ h₂ ∈ H_lt, (1 : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ) ≤ 2 + Real.log (N : ℝ) := by
          refine sum_inv_inj_le_130 H_lt N hN_pos
            (le_trans (Finset.card_filter_le _ _) (Finset.card_erase_le))
            (fun h₂ => Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)))
            (fun h₂ hh₂ => by have := (Finset.mem_filter.mp hh₂).2; omega)
            (fun x hx y hy hxy => by
              have hx1 := (Finset.mem_filter.mp hx).2; have hy1 := (Finset.mem_filter.mp hy).2
              dsimp only at hxy; omega)
        have hgt_bd : ∑ h₂ ∈ H_gt, (1 : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ) ≤ 2 + Real.log (N : ℝ) := by
          refine sum_inv_inj_le_130 H_gt N hN_pos
            (le_trans (Finset.card_filter_le _ _) (Finset.card_erase_le))
            (fun h₂ => Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)))
            (fun h₂ hh₂ => by
              have hne := (Finset.mem_erase.mp (Finset.mem_filter.mp hh₂).1).1
              have hge := not_lt.mp (Finset.mem_filter.mp hh₂).2
              omega)
            (fun x hx y hy hxy => by
              have hnx := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
              have hgx := not_lt.mp (Finset.mem_filter.mp hx).2
              have hny := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1
              have hgy := not_lt.mp (Finset.mem_filter.mp hy).2
              dsimp only at hxy; omega)
        have he0_nn : (0 : ℝ) ≤ (e₀ : ℝ) := Nat.cast_nonneg _
        have hlog_nn : 0 ≤ 2 + Real.log (N : ℝ) := by
          have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN_pos)
          linarith only [this]
        nlinarith only [hlt_bd, hgt_bd, he0_nn, hlog_nn]
      linarith only [hdiag, le_trans (Finset.sum_le_sum hoff) hsum_er]
    have htot : ∑ k ∈ Finset.Icc 1 M, ∑ h₁ ∈ H, ∑ h₂ ∈ H,
          ∑ n ∈ Finset.Icc A_lo X, Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ))) ≤
        (M : ℝ) * (N : ℝ) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) := by
      calc _ ≤ ∑ k ∈ Finset.Icc 1 M, ∑ _h₁ ∈ H, ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) :=
            Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun h₁ hh₁ => hinner_h1 k hk h₁ hh₁
        _ = (M : ℝ) * (N : ℝ) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) := by
            simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; push_cast; simp [N]; ring
    calc (1 / (N : ℝ) ^ 2) * _
        ≤ (1 / (N : ℝ) ^ 2) * ((M : ℝ) * (N : ℝ) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left htot (by positivity)
      _ = ((M : ℝ) / (N : ℝ)) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) := by
          field_simp [hN_rpos.ne']
  by_contra hnone; push Not at hnone
  have hlb_sum : (Qset.card : ℝ) * (1 / (16 * (M : ℝ))) ≤ ∑ q ∈ Qset, E_fn q := by
    calc (Qset.card : ℝ) * (1 / (16 * (M : ℝ)))
        = ∑ _q ∈ Qset, (1 / (16 * (M : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ Qset, E_fn q := Finset.sum_le_sum fun q hq => by
          refine hmiss_lb q hq ?_
          intro hall
          obtain ⟨b, hb⟩ := hnone q hq
          obtain ⟨h, hh, h1, h2⟩ := hall b
          exact absurd h2 (not_lt.mpr (hb h hh h1))
  have hcomb : ((X : ℝ) / (4 * Real.log (X : ℝ))) * (1 / (16 * (M : ℝ))) ≤
      ((M : ℝ) / (N : ℝ)) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) :=
    le_trans (mul_le_mul_of_nonneg_right hQ_ge (by positivity))
      (le_trans hlb_sum (le_trans hsum_le_Icc hsum_Icc_ub))
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 64 * (M : ℝ) * (N : ℝ) * Real.log (X : ℝ) by positivity)
  have hlhs_simp : (64 * (M : ℝ) * (N : ℝ) * Real.log (X : ℝ)) *
      (((X : ℝ) / (4 * Real.log (X : ℝ))) * (1 / (16 * (M : ℝ)))) = (N : ℝ) * (X : ℝ) := by
    field_simp [hlogX_pos.ne', hM_rpos.ne']; ring
  have hrhs_simp : (64 * (M : ℝ) * (N : ℝ) * Real.log (X : ℝ)) *
      (((M : ℝ) / (N : ℝ)) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ)))) =
      64 * (M : ℝ) ^ 2 * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) * Real.log (X : ℝ) := by
    field_simp [hN_rpos.ne']
  rw [hlhs_simp, hrhs_simp] at hmul
  linarith only [hmul, hN_big]

/-! ### Sub-part 4B: 초등 소인수 개수 상계 $\omega(n) \le \frac{4 W}{\log W}$ 및 기본 로그 부등식 -/

private def rad130 (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

private lemma rad130_pos (n : ℕ) : 0 < rad130 n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma rad130_dvd_of_dvd {m n : ℕ} (hn : n ≠ 0) (hdvd : m ∣ n) :
    rad130 m ∣ rad130 n := by
  refine Finset.prod_dvd_prod_of_subset _ _ id ?_
  intro p hp
  rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hpm, _⟩
  exact Nat.mem_primeFactors.mpr ⟨hpr, dvd_trans hpm hdvd, hn⟩

private lemma card_fact_le_prod_primes_130 {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    S.card.factorial ≤ ∏ p ∈ S, p := by
  let emb : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  have himg : Finset.univ.map emb.toEmbedding = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨i, rfl⟩; exact S.orderEmbOfFin_mem rfl i
    · intro hx
      have hrange : Set.range emb = (S : Set ℕ) := S.range_orderEmbOfFin rfl
      have hmem : x ∈ Set.range emb := hrange.symm ▸ hx
      exact hmem
  have hprod_eq : ∏ p ∈ S, p = ∏ i : Fin S.card, emb i := by
    conv_lhs => rw [← himg]
    rw [Finset.prod_map]; rfl
  rw [hprod_eq]
  have hge : ∀ i : Fin S.card, i.val + 1 ≤ emb i := by
    intro i
    induction h : i.val generalizing i with
    | zero =>
      have hp := hS (emb i) (S.orderEmbOfFin_mem rfl i)
      have := hp.two_le; omega
    | succ k ih =>
      let prev : Fin S.card := ⟨k, by omega⟩
      have hlt : emb prev < emb i :=
        emb.strictMono (by change prev.val < i.val; dsimp only [prev]; omega)
      have hprev := ih prev rfl
      omega
  have hfact : S.card.factorial = ∏ i : Fin S.card, (i.val + 1) := by
    induction S.card with
    | zero => simp
    | succ k ihk =>
      rw [Nat.factorial_succ, Fin.prod_univ_castSucc, ihk]
      simp [mul_comm]
  rw [hfact]
  exact Finset.prod_le_prod fun i _ => hge i

private lemma log_le_half_self_130 {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x / 2 by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at h1
  linarith

private lemma log_le_sqrt_self_130 {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := log_le_half_self_130 hs_pos
  rw [Real.log_sqrt hx.le] at h1
  linarith

/-- 임의의 `n : ℕ`와 `W ≥ max (Real.log (rad130 n)) 100`에 대하여
    `(n.primeFactors.card : ℝ) ≤ 4 * W / Real.log W`가 무조건 성립한다! -/
private lemma card_primeFactors_le_four_W_div_logW {n : ℕ} {W : ℝ}
    (hW_ge_rad : Real.log (rad130 n : ℝ) ≤ W) (hW_100 : 100 ≤ W) :
    (n.primeFactors.card : ℝ) ≤ 4 * W / Real.log W := by
  set k : ℕ := n.primeFactors.card
  have hW_pos : 0 < W := by linarith
  have hlogW_pos : 0 < Real.log W := Real.log_pos (by linarith)
  have hlogW_gt1 : 1 < Real.log W := by
    have he3 : Real.exp 1 < 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he3 hW_100)
    rwa [Real.log_exp] at h1
  by_contra hgt; push Not at hgt
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hgt
  have hlogW_le_sqrt : Real.log W ≤ Real.sqrt W := log_le_sqrt_self_130 hW_pos
  have hke_ge : Real.sqrt W ≤ (k : ℝ) / Real.exp 1 := by
    have he4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have h1 : W / Real.log W ≤ (k : ℝ) / Real.exp 1 := by
      rw [div_le_div_iff₀ hlogW_pos (Real.exp_pos 1)]
      have hmul : 4 * W < (k : ℝ) * Real.log W := (div_lt_iff₀ hlogW_pos).mp hgt
      nlinarith
    have h2 : Real.sqrt W ≤ W / Real.log W := by
      rw [le_div_iff₀ hlogW_pos]
      have hsq : Real.sqrt W * Real.sqrt W = W := Real.mul_self_sqrt hW_pos.le
      nlinarith [Real.sqrt_nonneg W]
    exact le_trans h2 h1
  have hk_fact : (k.factorial : ℝ) ≤ Real.exp W := by
    have h1 : k.factorial ≤ rad130 n :=
      card_fact_le_prod_primes_130 fun p hp => Nat.prime_of_mem_primeFactors hp
    have h2 : (rad130 n : ℝ) ≤ Real.exp W := by
      have hr_pos : (0 : ℝ) < (rad130 n : ℝ) := by exact_mod_cast rad130_pos n
      rw [← Real.exp_log hr_pos]
      exact Real.exp_le_exp.mpr hW_ge_rad
    exact le_trans (by exact_mod_cast h1) h2
  have hpow_le : ((k : ℝ) / Real.exp 1) ^ k ≤ Real.exp W := by
    rw [div_pow, ← Real.exp_natCast_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
    have hpf : (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ) := by
      have h := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
      have hfp : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      exact (div_le_iff₀ hfp).mp h
    calc (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ) := hpf
      _ ≤ Real.exp (k : ℝ) * Real.exp W := mul_le_mul_of_nonneg_left hk_fact (Real.exp_pos _).le
      _ = Real.exp W * Real.exp (k : ℝ) := by ring
  have hlog_le : (k : ℝ) * Real.log ((k : ℝ) / Real.exp 1) ≤ W := by
    have h1 := Real.log_le_log (pow_pos (div_pos hk_pos (Real.exp_pos 1)) k) hpow_le
    rwa [Real.log_pow, Real.log_exp] at h1
  have hlog_ge : Real.log W / 2 ≤ Real.log ((k : ℝ) / Real.exp 1) := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hW_pos) hke_ge
    rwa [Real.log_sqrt hW_pos.le] at h1
  have hmul : 4 * W < (k : ℝ) * Real.log W := (div_lt_iff₀ hlogW_pos).mp hgt
  have hprod_le : (k : ℝ) * (Real.log W / 2) ≤ (k : ℝ) * Real.log ((k : ℝ) / Real.exp 1) :=
    mul_le_mul_of_nonneg_left hlog_ge hk_pos.le
  linarith

/-! ### Sub-part 4C: 합성수 법 $Q_0 = \prod_{p \mid c} p^{\lfloor v_p(c)/d \rfloor}$ 의 가분성 및 크기 상하계 -/

private lemma composite_modulus_Q0_bounds {a b c d : ℕ} {W : ℝ}
    (hc : 2 ≤ c) (hd : 2 ≤ d) (hcop_abc : (a * b).Coprime c)
    (hW_rad : Real.log (rad130 (a * b * c) : ℝ) ≤ W)
    (hH_lo : 2 * (d : ℝ) * W ≤ Real.log (c : ℝ))
    (hH_hi : Real.log (c : ℝ) ≤ 2 * ((d : ℝ) + 1) * W) :
    ∃ Q₀ : ℕ, 1 ≤ Q₀ ∧ Q₀ ^ d ∣ c ∧ (a * b).Coprime Q₀ ∧
      W ≤ Real.log (Q₀ : ℝ) ∧ Real.log (Q₀ : ℝ) ≤ 3 * W := by
  let Q₀ : ℕ := ∏ p ∈ c.primeFactors, p ^ (c.factorization p / d)
  have hQ0_pos : 1 ≤ Q₀ := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hc_eq : c = ∏ p ∈ c.primeFactors, p ^ (c.factorization p) :=
    Nat.prod_primeFactors_pow_factorization (by omega : c ≠ 0)
  have hQ0_dvd : Q₀ ^ d ∣ c := by
    conv_rhs => rw [hc_eq]
    dsimp only [Q₀]
    rw [← Finset.prod_pow]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
    rw [← pow_mul, mul_comm _ d]
    exact Nat.pow_dvd_pow p (Nat.mul_div_le (c.factorization p) d)
  have hcop_Q0 : (a * b).Coprime Q₀ := by
    have hQ0_dvd_c : Q₀ ∣ c :=
      dvd_trans (dvd_pow_self Q₀ (by omega : d ≠ 0)) hQ0_dvd
    exact hcop_abc.coprime_dvd_right hQ0_dvd_c
  have hc_le_Q0R : c ≤ Q₀ ^ d * (rad130 (a * b * c)) ^ d := by
    have hrad_c_le : rad130 c ≤ rad130 (a * b * c) := by
      have hab_ne0 : a * b ≠ 0 := by
        intro h0; rw [h0, Nat.coprime_zero_left] at hcop_abc; omega
      exact Nat.le_of_dvd (rad130_pos _)
        (rad130_dvd_of_dvd (mul_ne_zero hab_ne0 (by omega)) (dvd_mul_left c (a * b)))
    calc c = ∏ p ∈ c.primeFactors, p ^ (c.factorization p) := hc_eq
      _ ≤ ∏ p ∈ c.primeFactors, (p ^ (d * (c.factorization p / d)) * p ^ d) := by
          refine Finset.prod_le_prod fun p hp => ?_
          rw [← _root_.pow_add]
          refine Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos ?_
          have hmod : c.factorization p % d < d := Nat.mod_lt _ (by omega)
          have hdiv := Nat.div_add_mod (c.factorization p) d
          omega
      _ = (∏ p ∈ c.primeFactors, (p ^ (c.factorization p / d)) ^ d) *
            (∏ p ∈ c.primeFactors, p) ^ d := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow]
          congr 1
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [← pow_mul, mul_comm]
      _ = Q₀ ^ d * (rad130 c) ^ d := by rw [Finset.prod_pow]; rfl
      _ ≤ Q₀ ^ d * (rad130 (a * b * c)) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad_c_le d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hQ0_rpos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ0_pos
  have hR_rpos : (0 : ℝ) < (rad130 (a * b * c) : ℝ) := by exact_mod_cast rad130_pos _
  have hlog_lo : W ≤ Real.log (Q₀ : ℝ) := by
    have hcr : (c : ℝ) ≤ (Q₀ : ℝ) ^ d * (rad130 (a * b * c) : ℝ) ^ d := by exact_mod_cast hc_le_Q0R
    have hlog := Real.log_le_log (by exact_mod_cast (by omega : 0 < c)) hcr
    rw [Real.log_mul (pow_ne_zero _ hQ0_rpos.ne') (pow_ne_zero _ hR_rpos.ne'),
        Real.log_pow, Real.log_pow] at hlog
    have hdR : (d : ℝ) * Real.log (rad130 (a * b * c) : ℝ) ≤ (d : ℝ) * W :=
      mul_le_mul_of_nonneg_left hW_rad hd_pos.le
    have hdQ : (d : ℝ) * W ≤ (d : ℝ) * Real.log (Q₀ : ℝ) := by linarith
    exact le_of_mul_le_mul_left hdQ hd_pos
  have hlog_hi : Real.log (Q₀ : ℝ) ≤ 3 * W := by
    have hle_c : Q₀ ^ d ≤ c := Nat.le_of_dvd (by omega) hQ0_dvd
    have hcr : (Q₀ : ℝ) ^ d ≤ (c : ℝ) := by exact_mod_cast hle_c
    have hlog := Real.log_le_log (pow_pos hQ0_rpos d) hcr
    rw [Real.log_pow] at hlog
    have hW_nn : 0 ≤ W := by
      have : 0 ≤ Real.log (rad130 (a * b * c) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast rad130_pos _)
      linarith
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h3d : 2 * ((d : ℝ) + 1) * W ≤ 3 * (d : ℝ) * W := by nlinarith
    have hdQ : (d : ℝ) * Real.log (Q₀ : ℝ) ≤ (d : ℝ) * (3 * W) := by linarith
    exact le_of_mul_le_mul_left hdQ hd_pos
  exact ⟨Q₀, hQ0_pos, hQ0_dvd, hcop_Q0, hlog_lo, hlog_hi⟩

/-! ### Sub-part 4D: 소인수 지수 분해 `z = -a/b = -∏ α_k^{e_k}` 및 상자-잉여류 비둘기집 섬유 추출 -/

private lemma ab_factorization_setup {a b c : ℕ} {W : ℝ}
    (ha : 1 ≤ a) (hb : a ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hH_10 : 10 ≤ Real.log (c : ℝ))
    (hW_rad : Real.log (rad130 (a * b * c) : ℝ) ≤ W) (hW_1 : 1 ≤ W) :
    let s := (a * b).primeFactors.card
    ∃ (α : Fin s → ℕ) (e_vec : Fin s → ℤ) (A : ℕ),
      (∀ k : Fin s, (α k).Prime) ∧
      (∀ k : Fin s, α k ∣ a * b) ∧
      1 ≤ A ∧
      (∀ k : Fin s, (e_vec k).natAbs ≤ A) ∧
      Real.log (c : ℝ) / (2 * W) ≤ (A : ℝ) ∧
      (A : ℝ) ≤ 3 * Real.log (c : ℝ) ∧
      (∏ k : Fin s, α k) ≤ rad130 (a * b * c) ∧
      (∏ k : Fin s, (α k) ^ (e_vec k).toNat) = a ∧
      (∏ k : Fin s, (α k) ^ (-e_vec k).toNat) = b ∧
      (∏ k : Fin s, (α k) ^ (e_vec k).natAbs) = a * b ∧
      (-(a : ℚ) / (b : ℚ)) = -∏ k : Fin s, ((α k : ℚ) ^ (e_vec k)) := by
  intro s
  have hb1 : 1 ≤ b := le_trans ha hb
  have hc2 : 2 ≤ c := by omega
  have hab_ne0 : a * b ≠ 0 := by positivity
  let S_ab := (a * b).primeFactors
  let emb : Fin s ↪o ℕ := S_ab.orderEmbOfFin rfl
  let α : Fin s → ℕ := fun k => emb k
  have hα_mem : ∀ k : Fin s, α k ∈ S_ab := fun k => S_ab.orderEmbOfFin_mem rfl k
  have hα_prime : ∀ k : Fin s, (α k).Prime := fun k => Nat.prime_of_mem_primeFactors (hα_mem k)
  have hα_dvd : ∀ k : Fin s, α k ∣ a * b := fun k => Nat.dvd_of_mem_primeFactors (hα_mem k)
  have himg_S : Finset.univ.map emb.toEmbedding = S_ab := by
    ext p
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨k, rfl⟩; exact hα_mem k
    · intro hp
      have hrange : Set.range emb = (S_ab : Set ℕ) := S_ab.range_orderEmbOfFin rfl
      have hmem : p ∈ Set.range emb := hrange.symm ▸ hp
      exact hmem
  have hprod_Sab : ∀ g : ℕ → ℕ, (∏ k : Fin s, g (α k)) = ∏ p ∈ S_ab, g p := by
    intro g
    conv_rhs => rw [← himg_S]
    rw [Finset.prod_map]; rfl
  let e_vec : Fin s → ℤ := fun k => (a.factorization (α k) : ℤ) - (b.factorization (α k) : ℤ)
  -- Since `a.Coprime b`, for every prime `p`, `a.factorization p = 0 ∨ b.factorization p = 0`!
  have hdisj_fac : ∀ p : ℕ, a.factorization p = 0 ∨ b.factorization p = 0 := by
    intro p
    by_contra hboth; push Not at hboth
    have hp_pr : p.Prime := by
      by_contra hnp
      exact hboth.1 (Nat.factorization_eq_zero_of_not_prime a hnp)
    have hpa : p ∣ a := hp_pr.dvd_iff_one_le_factorization (by omega) |>.mpr (by omega)
    have hpb : p ∣ b := hp_pr.dvd_iff_one_le_factorization (by omega) |>.mpr (by omega)
    have hp1 : p ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hpa hpb
    have := hp_pr.two_le
    have := Nat.le_of_dvd (by omega) hp1
    omega
  have he_toNat : ∀ k : Fin s, (e_vec k).toNat = a.factorization (α k) := by
    intro k; dsimp only [e_vec]
    rcases hdisj_fac (α k) with h0 | h0 <;> omega
  have he_neg_toNat : ∀ k : Fin s, (-e_vec k).toNat = b.factorization (α k) := by
    intro k; dsimp only [e_vec]
    rcases hdisj_fac (α k) with h0 | h0 <;> omega
  have he_natAbs : ∀ k : Fin s, (e_vec k).natAbs = (a * b).factorization (α k) := by
    intro k
    have hmul_f : (a * b).factorization (α k) = a.factorization (α k) + b.factorization (α k) := by
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
    dsimp only [e_vec]
    rw [hmul_f]
    rcases hdisj_fac (α k) with h0 | h0 <;> omega
  -- Product identities for `a`, `b`, `a * b`, and `rad`!
  have hprod_a : (∏ k : Fin s, (α k) ^ (e_vec k).toNat) = a := by
    simp_rw [he_toNat]
    rw [hprod_Sab (fun p => p ^ a.factorization p)]
    have hsub : a.primeFactors ⊆ S_ab := by
      intro p hp
      rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hpa, _⟩
      exact Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_of_dvd_left hpa b, hab_ne0⟩
    rw [← Finset.prod_subset hsub]
    · exact (Nat.prod_primeFactors_pow_factorization (by omega : a ≠ 0)).symm
    · intro p _ hpnot
      have h0 : a.factorization p = 0 := Finsupp.notMem_support_iff.mp hpnot
      simp [h0]
  have hprod_b : (∏ k : Fin s, (α k) ^ (-e_vec k).toNat) = b := by
    simp_rw [he_neg_toNat]
    rw [hprod_Sab (fun p => p ^ b.factorization p)]
    have hsub : b.primeFactors ⊆ S_ab := by
      intro p hp
      rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hpb, _⟩
      exact Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_of_dvd_right hpb a, hab_ne0⟩
    rw [← Finset.prod_subset hsub]
    · exact (Nat.prod_primeFactors_pow_factorization (by omega : b ≠ 0)).symm
    · intro p _ hpnot
      have h0 : b.factorization p = 0 := Finsupp.notMem_support_iff.mp hpnot
      simp [h0]
  have hprod_ab : (∏ k : Fin s, (α k) ^ (e_vec k).natAbs) = a * b := by
    simp_rw [he_natAbs]
    rw [hprod_Sab (fun p => p ^ (a * b).factorization p)]
    exact (Nat.prod_primeFactors_pow_factorization hab_ne0).symm
  have hprod_rad : (∏ k : Fin s, α k) ≤ rad130 (a * b * c) := by
    rw [hprod_Sab (fun p => p)]
    change rad130 (a * b) ≤ rad130 (a * b * c)
    exact Nat.le_of_dvd (rad130_pos _)
      (rad130_dvd_of_dvd (by positivity) (dvd_mul_right (a * b) c))
  -- Rational identity `-(a : ℚ) / (b : ℚ) = -∏ k, (α k : ℚ) ^ (e_vec k)`!
  have hz_rat : -(a : ℚ) / (b : ℚ) = -∏ k : Fin s, ((α k : ℚ) ^ (e_vec k)) := by
    have hb_qne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hprod_q : (∏ k : Fin s, ((α k : ℚ) ^ (e_vec k))) = (a : ℚ) / (b : ℚ) := by
      have hterm : ∀ k : Fin s, ((α k : ℚ) ^ (e_vec k)) =
          ((α k : ℚ) ^ (e_vec k).toNat) / ((α k : ℚ) ^ (-e_vec k).toNat) := by
        intro k
        have hα_ne : (α k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hα_prime k).ne_zero
        have hexp : e_vec k = ((e_vec k).toNat : ℤ) - ((-e_vec k).toNat : ℤ) := by omega
        conv_lhs => rw [hexp, zpow_sub₀ hα_ne, zpow_natCast, zpow_natCast]
      simp_rw [hterm, div_eq_mul_inv]
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      have ha_q : (∏ k : Fin s, ((α k : ℚ) ^ (e_vec k).toNat)) = (a : ℚ) := by
        exact_mod_cast hprod_a
      have hb_q : (∏ k : Fin s, ((α k : ℚ) ^ (-e_vec k).toNat)) = (b : ℚ) := by
        exact_mod_cast hprod_b
      rw [ha_q, hb_q, ← div_eq_mul_inv]
    rw [hprod_q]; ring
  -- Define `A := S_ab.sup (fun p => (a * b).factorization p)` and prove `A` bounds!
  set A : ℕ := S_ab.sup (fun p => (a * b).factorization p)
  have hA_ge_abs : ∀ k : Fin s, (e_vec k).natAbs ≤ A := by
    intro k; rw [he_natAbs k]
    exact Finset.le_sup (f := fun p => (a * b).factorization p) (hα_mem k)
  -- Show `b ≥ 2` from `2 * b ≥ c` and `10 ≤ log c`!
  have hb_ge2 : 2 ≤ b := by
    by_contra hlt; push Not at hlt
    have hc_le2 : (c : ℝ) ≤ 2 := by exact_mod_cast (by omega : c ≤ 2)
    have hlog_le : Real.log (c : ℝ) ≤ Real.log 2 :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < c)) hc_le2
    have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    linarith
  have hA_pos : 1 ≤ A := by
    obtain ⟨p₀, hp₀_pr, hp₀_dvd⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
    have hp₀_S : p₀ ∈ S_ab :=
      Nat.mem_primeFactors.mpr ⟨hp₀_pr, dvd_mul_of_dvd_right hp₀_dvd a, hab_ne0⟩
    have h1 : 1 ≤ (a * b).factorization p₀ :=
      (hp₀_pr.dvd_iff_one_le_factorization hab_ne0).mp (dvd_mul_of_dvd_right hp₀_dvd a)
    exact le_trans h1 (Finset.le_sup (f := fun p => (a * b).factorization p) hp₀_S)
  -- Lower bound `Real.log c / (2 * W) ≤ A`: since `b ≤ R_nat ^ A` and `c ≤ 2 * b`!
  have hA_lo : Real.log (c : ℝ) / (2 * W) ≤ (A : ℝ) := by
    have hb_le_RA : b ≤ (rad130 (a * b * c)) ^ A := by
      calc b = ∏ k : Fin s, (α k) ^ (-e_vec k).toNat := hprod_b.symm
        _ ≤ ∏ k : Fin s, (α k) ^ A := by
            refine Finset.prod_le_prod fun k _ =>
              Nat.pow_le_pow_right (hα_prime k).pos ?_
            have := hA_ge_abs k; omega
        _ = (∏ k : Fin s, α k) ^ A := Finset.prod_pow _ _ _
        _ ≤ (rad130 (a * b * c)) ^ A := Nat.pow_le_pow_left hprod_rad A
    have h2b_ge_c : (c : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (by omega : c ≤ 2 * b)
    have hb_r : (b : ℝ) ≤ (rad130 (a * b * c) : ℝ) ^ A := by exact_mod_cast hb_le_RA
    have hR_pos : (0 : ℝ) < (rad130 (a * b * c) : ℝ) := by exact_mod_cast rad130_pos _
    have hlog_c := Real.log_le_log (by exact_mod_cast (by omega : 0 < c)) h2b_ge_c
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : b ≠ 0))] at hlog_c
    have hlog_b := Real.log_le_log (by exact_mod_cast (by omega : 0 < b)) hb_r
    rw [Real.log_pow] at hlog_b
    have hAW : (A : ℝ) * Real.log (rad130 (a * b * c) : ℝ) ≤ (A : ℝ) * W :=
      mul_le_mul_of_nonneg_left hW_rad (Nat.cast_nonneg A)
    have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  -- Upper bound `(A : ℝ) ≤ 3 * Real.log c`!
  have hA_hi : (A : ℝ) ≤ 3 * Real.log (c : ℝ) := by
    have hS_ne : S_ab.Nonempty := by
      obtain ⟨p₀, hp₀_pr, hp₀_dvd⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
      exact ⟨p₀, Nat.mem_primeFactors.mpr ⟨hp₀_pr, dvd_mul_of_dvd_right hp₀_dvd a, hab_ne0⟩⟩
    obtain ⟨p₀, hp₀_S, hp₀_eq⟩ := Finset.exists_mem_eq_sup S_ab hS_ne (fun p => (a * b).factorization p)
    have h2A_le : 2 ^ A ≤ c ^ 2 := by
      have hp₀_pr : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀_S
      have hpA_dvd : p₀ ^ A ∣ a * b := by
        change p₀ ^ S_ab.sup (fun p => (a * b).factorization p) ∣ a * b
        rw [hp₀_eq]
        exact Nat.ordProj_dvd (a * b) p₀
      calc 2 ^ A ≤ p₀ ^ A := Nat.pow_le_pow_left hp₀_pr.two_le A
        _ ≤ a * b := Nat.le_of_dvd (by positivity) hpA_dvd
        _ ≤ c * c := by nlinarith [habc]
        _ = c ^ 2 := (sq c).symm
    have h2A_r : (2 : ℝ) ^ A ≤ (c : ℝ) ^ (2 : ℕ) := by exact_mod_cast h2A_le
    have hlog := Real.log_le_log (by positivity) h2A_r
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog2_ge : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    push_cast at hlog
    nlinarith
  exact ⟨α, e_vec, A, hα_prime, hα_dvd, hA_pos, hA_ge_abs, hA_lo, hA_hi,
    hprod_rad, hprod_a, hprod_b, hprod_ab, hz_rat⟩

/-- 구간 `[-1/2, 1/2]`을 `m`등분하는 상자 인덱스 `min (m - 1) ⌊m * (p + 1/2)⌋₊`:
    같은 상자에 속하는 두 점은 거리 `≤ 1 / m`을 만족한다. -/
private noncomputable def boxCoord130 (m : ℕ) (hm : 1 ≤ m) (p : ℝ) : Fin m :=
  ⟨min (m - 1) ⌊(m : ℝ) * (p + 1 / 2)⌋₊, by omega⟩

private lemma boxCoord130_close {m : ℕ} (hm : 1 ≤ m) {p₁ p₂ : ℝ}
    (hp₁ : -(1 / 2 : ℝ) ≤ p₁ ∧ p₁ ≤ 1 / 2)
    (hp₂ : -(1 / 2 : ℝ) ≤ p₂ ∧ p₂ ≤ 1 / 2)
    (heq : boxCoord130 m hm p₁ = boxCoord130 m hm p₂) :
    |p₁ - p₂| ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hbound : ∀ p : ℝ, -(1 / 2 : ℝ) ≤ p ∧ p ≤ 1 / 2 →
      ((boxCoord130 m hm p).val : ℝ) ≤ (m : ℝ) * (p + 1 / 2) ∧
      (m : ℝ) * (p + 1 / 2) ≤ ((boxCoord130 m hm p).val : ℝ) + 1 := by
    intro p hp
    dsimp only [boxCoord130]
    have hu_nn : 0 ≤ (m : ℝ) * (p + 1 / 2) := mul_nonneg hm_pos.le (by linarith)
    have hu_hi : (m : ℝ) * (p + 1 / 2) ≤ (m : ℝ) := by nlinarith
    set fl := ⌊(m : ℝ) * (p + 1 / 2)⌋₊
    by_cases hle : fl ≤ m - 1
    · rw [min_eq_right hle]
      exact ⟨Nat.floor_le hu_nn, (Nat.lt_floor_add_one _).le⟩
    · push Not at hle
      rw [min_eq_left hle.le]
      have hfl_ge_m : m ≤ fl := by omega
      have hmu_ge_m : (m : ℝ) ≤ (m : ℝ) * (p + 1 / 2) :=
        le_trans (by exact_mod_cast hfl_ge_m) (Nat.floor_le hu_nn)
      have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm]; simp
      rw [hm1_cast]
      constructor <;> linarith
  rcases hbound p₁ hp₁ with ⟨h1_lo, h1_hi⟩
  rcases hbound p₂ hp₂ with ⟨h2_lo, h2_hi⟩
  rw [heq] at h1_lo h1_hi
  have hm_abs : |(m : ℝ) * (p₁ - p₂)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_of_pos hm_pos] at hm_abs
  rw [le_div_iff₀ hm_pos, mul_comm]
  exact hm_abs

/-- 상자-잉여류 비둘기집 원리 (`exists_pigeonhole_Q_unit_fiber`):
    `1 ≤ j ≤ J`, `1 ≤ ρ ≤ M_ρ < Q₀` 쌍들을 `(ZMod Q₀) × (Fin s → Fin m)` (`Q₀ * m^s`개 클래스)로
    분류하여, 서로 다른 `j` 인덱스들로 이루어진 충돌 집합 `H_set ⊆ [1, J]`과 보정 인자 `ρ_of`를 추출한다. -/
private lemma exists_pigeonhole_Q_unit_fiber
    {s m J M_ρ Q₀ A : ℕ}
    (hm : 1 ≤ m) (hJ : 1 ≤ J) (hMρ : 1 ≤ M_ρ) (hMρ_lt : M_ρ < Q₀)
    (α : Fin s → ℕ) (hα_cop : ∀ k : Fin s, Nat.Coprime (α k) Q₀)
    (e_vec : Fin s → ℤ) (hA : 1 ≤ A) :
    let f_vec : ℕ → Fin s → ℤ := fun j k => ⌊(j : ℝ) * (e_vec k : ℝ) / (A : ℝ) + 1 / 2⌋
    let num_j : ℕ → ℕ := fun j => ∏ k : Fin s, (α k) ^ (f_vec j k).toNat
    let den_j : ℕ → ℕ := fun j => ∏ k : Fin s, (α k) ^ (-f_vec j k).toNat
    ∃ (H_set : Finset ℕ) (ρ_of : ℕ → ℕ),
      H_set.Nonempty ∧
      (∀ j ∈ H_set, 1 ≤ j ∧ j ≤ J) ∧
      (∀ j ∈ H_set, 1 ≤ ρ_of j ∧ ρ_of j ≤ M_ρ) ∧
      (J : ℝ) * (M_ρ : ℝ) ≤ (Q₀ : ℝ) * ((m : ℝ) ^ s) * (H_set.card : ℝ) ∧
      (∀ j₁ ∈ H_set, ∀ j₂ ∈ H_set, ∀ k : Fin s,
        |((f_vec j₁ k : ℝ) - (j₁ : ℝ) * (e_vec k : ℝ) / (A : ℝ)) -
          ((f_vec j₂ k : ℝ) - (j₂ : ℝ) * (e_vec k : ℝ) / (A : ℝ))| ≤ 1 / (m : ℝ)) ∧
      (∀ j₁ ∈ H_set, ∀ j₂ ∈ H_set,
        (Q₀ : ℤ) ∣ ((ρ_of j₁ * num_j j₁ * den_j j₂ : ℕ) : ℤ) -
          ((ρ_of j₂ * num_j j₂ * den_j j₁ : ℕ) : ℤ)) := by
  classical
  intro f_vec num_j den_j
  have hQ0_ge2 : 2 ≤ Q₀ := by omega
  haveI : NeZero Q₀ := ⟨by omega⟩
  have hnum_cop : ∀ j : ℕ, Nat.Coprime (num_j j) Q₀ := fun j =>
    Nat.Coprime.prod_left fun k _ => (hα_cop k).pow_left _
  have hden_cop : ∀ j : ℕ, Nat.Coprime (den_j j) Q₀ := fun j =>
    Nat.Coprime.prod_left fun k _ => (hα_cop k).pow_left _
  let p_rem : ℕ → Fin s → ℝ := fun j k => (f_vec j k : ℝ) - (j : ℝ) * (e_vec k : ℝ) / (A : ℝ)
  have hp_rem_bd : ∀ j k, -(1 / 2 : ℝ) ≤ p_rem j k ∧ p_rem j k ≤ 1 / 2 := by
    intro j k
    dsimp only [p_rem, f_vec]
    have h1 := Int.floor_le ((j : ℝ) * (e_vec k : ℝ) / (A : ℝ) + 1 / 2)
    have h2 := Int.lt_floor_add_one ((j : ℝ) * (e_vec k : ℝ) / (A : ℝ) + 1 / 2)
    constructor <;> linarith
  let resMod : ℕ → ℕ → ZMod Q₀ := fun j ρ =>
    (ρ : ZMod Q₀) * (num_j j : ZMod Q₀) * ((ZMod.unitOfCoprime (den_j j) (hden_cop j))⁻¹ : Units (ZMod Q₀))
  let classFn : ℕ × ℕ → ZMod Q₀ × (Fin s → Fin m) := fun jp =>
    (resMod jp.1 jp.2, fun k => boxCoord130 m hm (p_rem jp.1 k))
  let Pairs : Finset (ℕ × ℕ) := Finset.Icc 1 J ×ˢ Finset.Icc 1 M_ρ
  let Classes : Finset (ZMod Q₀ × (Fin s → Fin m)) := Finset.univ
  have hClasses_ne : Classes.Nonempty := by
    refine ⟨(0, fun _ => ⟨0, hm⟩), Finset.mem_univ _⟩
  have hClasses_card : Classes.card = Q₀ * m ^ s := by
    simp only [Classes, Finset.card_univ, Fintype.card_prod, ZMod.card,
      Fintype.card_fun, Fintype.card_fin]
  have hPairs_card : Pairs.card = J * M_ρ := by
    simp [Pairs, Nat.card_Icc]
  -- Partition `Pairs` into fibers of `classFn` and pick the largest fiber!
  obtain ⟨cl₀, _, hcl₀_max⟩ :=
    Classes.exists_max_image (fun cl => (Pairs.filter (fun jp => classFn jp = cl)).card) hClasses_ne
  set Fiber := Pairs.filter (fun jp => classFn jp = cl₀)
  have hsum_fibers : Pairs.card ≤ Classes.card * Fiber.card := by
    have hpart : Pairs.card = ∑ cl ∈ Classes, (Pairs.filter (fun jp => classFn jp = cl)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext jp; simp [Classes]
      · intro c₁ _ c₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro jp h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    calc ∑ cl ∈ Classes, (Pairs.filter (fun jp => classFn jp = cl)).card
        ≤ ∑ _cl ∈ Classes, Fiber.card := Finset.sum_le_sum fun cl hcl => hcl₀_max cl hcl
      _ = Classes.card * Fiber.card := by rw [Finset.sum_const, smul_eq_mul]
  have hFiber_ne : Fiber.Nonempty := by
    have hpos : 0 < Classes.card * Fiber.card :=
      lt_of_lt_of_le (by rw [hPairs_card]; exact Nat.mul_pos hJ hMρ) hsum_fibers
    exact Finset.card_pos.mp (Nat.pos_of_mul_pos_left hpos)
  -- Show `Prod.fst` is injective on `Fiber`!
  have hinj_fst : Set.InjOn Prod.fst (Fiber : Set (ℕ × ℕ)) := by
    intro jp₁ h₁ jp₂ h₂ hj_eq
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₁) with ⟨hp₁_mem, hcl₁⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₂) with ⟨hp₂_mem, hcl₂⟩
    have hres_eq : resMod jp₁.1 jp₁.2 = resMod jp₂.1 jp₂.2 :=
      congrArg Prod.fst (hcl₁.trans hcl₂.symm)
    rw [← hj_eq] at hres_eq
    dsimp only [resMod] at hres_eq
    -- Multiply by units `unitOfCoprime (den_j jp₁.1)` and `(unitOfCoprime (num_j jp₁.1))⁻¹` in `ZMod Q₀`!
    let u_den := ZMod.unitOfCoprime (den_j jp₁.1) (hden_cop jp₁.1)
    let u_num := ZMod.unitOfCoprime (num_j jp₁.1) (hnum_cop jp₁.1)
    have hmul_den :
        (jp₁.2 : ZMod Q₀) * (num_j jp₁.1 : ZMod Q₀) * ((u_den⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
          (u_den : ZMod Q₀) =
        (jp₂.2 : ZMod Q₀) * (num_j jp₁.1 : ZMod Q₀) * ((u_den⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
          (u_den : ZMod Q₀) :=
      congrArg (fun z : ZMod Q₀ => z * (u_den : ZMod Q₀)) hres_eq
    have hu_den_inv : ((u_den⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) * (u_den : ZMod Q₀) = 1 :=
      Units.inv_mul u_den
    rw [mul_assoc _ ((u_den⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) _, hu_den_inv, mul_one,
        mul_assoc _ ((u_den⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) _, hu_den_inv, mul_one] at hmul_den
    have hnum_coe : (num_j jp₁.1 : ZMod Q₀) = (u_num : ZMod Q₀) := by simp [u_num]
    rw [hnum_coe] at hmul_den
    have hmul_num :
        (jp₁.2 : ZMod Q₀) * (u_num : ZMod Q₀) * ((u_num⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) =
        (jp₂.2 : ZMod Q₀) * (u_num : ZMod Q₀) * ((u_num⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) :=
      congrArg (fun z : ZMod Q₀ => z * ((u_num⁻¹ : Units (ZMod Q₀)) : ZMod Q₀)) hmul_den
    have hu_num_inv : (u_num : ZMod Q₀) * ((u_num⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) = 1 :=
      Units.mul_inv u_num
    rw [mul_assoc, hu_num_inv, mul_one, mul_assoc, hu_num_inv, mul_one] at hmul_num
    -- Now `(jp₁.2 : ZMod Q₀) = (jp₂.2 : ZMod Q₀)` and `1 ≤ jp₁.2, jp₂.2 ≤ M_ρ < Q₀`!
    have hρ₁_lt : jp₁.2 < Q₀ := by
      have := (Finset.mem_Icc.mp (Finset.mem_product.mp hp₁_mem).2).2; omega
    have hρ₂_lt : jp₂.2 < Q₀ := by
      have := (Finset.mem_Icc.mp (Finset.mem_product.mp hp₂_mem).2).2; omega
    have hval := congrArg ZMod.val hmul_num
    rw [ZMod.val_natCast_of_lt hρ₁_lt, ZMod.val_natCast_of_lt hρ₂_lt] at hval
    exact Prod.ext hj_eq hval
  let H_set : Finset ℕ := Fiber.image Prod.fst
  have hH_card : H_set.card = Fiber.card := Finset.card_image_of_injOn hinj_fst
  have hH_ne : H_set.Nonempty := hFiber_ne.image Prod.fst
  have hchoose_ρ : ∀ j : ℕ, j ∈ H_set → ∃ ρ : ℕ, (j, ρ) ∈ Fiber := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨⟨j', ρ⟩, hmem, rfl⟩
    exact ⟨ρ, hmem⟩
  let ρ_of : ℕ → ℕ := fun j => if hj : j ∈ H_set then (hchoose_ρ j hj).choose else 1
  have hρ_mem : ∀ j ∈ H_set, (j, ρ_of j) ∈ Fiber := by
    intro j hj; dsimp only [ρ_of]; rw [dif_pos hj]; exact (hchoose_ρ j hj).choose_spec
  refine ⟨H_set, ρ_of, hH_ne, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hp := (Finset.mem_filter.mp (hρ_mem j hj)).1
    exact Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
  · intro j hj
    have hp := (Finset.mem_filter.mp (hρ_mem j hj)).1
    exact Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
  · rw [hH_card]
    have hnat_le : J * M_ρ ≤ (Q₀ * m ^ s) * Fiber.card := by
      rw [← hPairs_card, ← hClasses_card]
      exact hsum_fibers
    exact_mod_cast hnat_le
  · intro j₁ hj₁ j₂ hj₂ k
    have hcl₁ := (Finset.mem_filter.mp (hρ_mem j₁ hj₁)).2
    have hcl₂ := (Finset.mem_filter.mp (hρ_mem j₂ hj₂)).2
    have hbox_eq : boxCoord130 m hm (p_rem j₁ k) = boxCoord130 m hm (p_rem j₂ k) :=
      congrFun (congrArg Prod.snd (hcl₁.trans hcl₂.symm)) k
    exact boxCoord130_close hm (hp_rem_bd j₁ k) (hp_rem_bd j₂ k) hbox_eq
  · intro j₁ hj₁ j₂ hj₂
    have hcl₁ := (Finset.mem_filter.mp (hρ_mem j₁ hj₁)).2
    have hcl₂ := (Finset.mem_filter.mp (hρ_mem j₂ hj₂)).2
    have hres_eq : resMod j₁ (ρ_of j₁) = resMod j₂ (ρ_of j₂) :=
      congrArg Prod.fst (hcl₁.trans hcl₂.symm)
    dsimp only [resMod] at hres_eq
    let u₁ := ZMod.unitOfCoprime (den_j j₁) (hden_cop j₁)
    let u₂ := ZMod.unitOfCoprime (den_j j₂) (hden_cop j₂)
    have hmul : (ρ_of j₁ : ZMod Q₀) * (num_j j₁ : ZMod Q₀) * ((u₁⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
          (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀) =
        (ρ_of j₂ : ZMod Q₀) * (num_j j₂ : ZMod Q₀) * ((u₂⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
          (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀) :=
      congrArg (fun z : ZMod Q₀ => z * (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀)) hres_eq
    have hu₁ : ((u₁⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) * (u₁ : ZMod Q₀) = 1 := Units.inv_mul u₁
    have hu₂ : ((u₂⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) * (u₂ : ZMod Q₀) = 1 := Units.inv_mul u₂
    have hlhs : (ρ_of j₁ : ZMod Q₀) * (num_j j₁ : ZMod Q₀) * ((u₁⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
          (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀) =
        (ρ_of j₁ : ZMod Q₀) * (num_j j₁ : ZMod Q₀) * (den_j j₂ : ZMod Q₀) := by
      have hcoe₂ : (u₂ : ZMod Q₀) = (den_j j₂ : ZMod Q₀) := by simp [u₂]
      calc (ρ_of j₁ : ZMod Q₀) * (num_j j₁ : ZMod Q₀) * ((u₁⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
            (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀)
          = (ρ_of j₁ : ZMod Q₀) * (num_j j₁ : ZMod Q₀) *
              (((u₁⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) * (u₁ : ZMod Q₀)) * (u₂ : ZMod Q₀) := by ring
        _ = (ρ_of j₁ : ZMod Q₀) * (num_j j₁ : ZMod Q₀) * (den_j j₂ : ZMod Q₀) := by
            rw [hu₁, mul_one, hcoe₂]
    have hrhs : (ρ_of j₂ : ZMod Q₀) * (num_j j₂ : ZMod Q₀) * ((u₂⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
          (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀) =
        (ρ_of j₂ : ZMod Q₀) * (num_j j₂ : ZMod Q₀) * (den_j j₁ : ZMod Q₀) := by
      have hcoe₁ : (u₁ : ZMod Q₀) = (den_j j₁ : ZMod Q₀) := by simp [u₁]
      calc (ρ_of j₂ : ZMod Q₀) * (num_j j₂ : ZMod Q₀) * ((u₂⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
            (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀)
          = (ρ_of j₂ : ZMod Q₀) * (num_j j₂ : ZMod Q₀) *
              (((u₂⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) * (u₂ : ZMod Q₀)) * (u₁ : ZMod Q₀) := by ring
        _ = (ρ_of j₂ : ZMod Q₀) * (num_j j₂ : ZMod Q₀) * (den_j j₁ : ZMod Q₀) := by
            rw [hu₂, mul_one, hcoe₁]
    rw [hlhs, hrhs] at hmul
    have hz_sub : ((((ρ_of j₁ * num_j j₁ * den_j j₂ : ℕ) : ℤ) -
        ((ρ_of j₂ * num_j j₂ * den_j j₁ : ℕ) : ℤ) : ℤ) : ZMod Q₀) = 0 := by
      push_cast; exact sub_eq_zero.mpr hmul
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz_sub

/-! ### Sub-part 4E: 원주 버킷 → 슬래브 방향 벡터 $v_i \equiv i \pmod m$ 변환 및 분모 소거 높이 상계 -/

private lemma natCast_natAbs_eq_abs_130 (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  have hcast : ((z.natAbs : ℕ) : ℝ) = ((z.natAbs : ℤ) : ℝ) := (Int.cast_natCast z.natAbs).symm
  rcases le_or_gt 0 z with hz | hz
  · have h1 : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz
    rw [hcast, h1, abs_of_nonneg (by exact_mod_cast hz)]
  · have h1 : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hz.le
    rw [hcast, h1, Int.cast_neg, abs_of_neg (by exact_mod_cast hz)]

/-- `r = 8 * m`개의 원주 버킷을 모두 맞히는 소수 `q`로부터 기준점 `j_star`와 `m`개 방향점 `j_sel i`를 선택하여
    슬래브 방향 벡터 `v i ≡ i (mod m)`, `2 * |v i| ≤ m * q`, `|(j_sel i - j_star)/A - v i/(m q)| ≤ 1/(8 m q)`를 구성한다. -/
private lemma arc_buckets_to_slab_vectors
    {m q A J : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (hA : 1 ≤ A) (h16mJ : 16 * m * J ≤ A)
    (H_set : Finset ℕ) (hH_sub : ∀ j ∈ H_set, 1 ≤ j ∧ j ≤ J)
    (hhit : ∀ b : Fin (8 * m), ∃ j ∈ H_set,
      (b.val : ℝ) / ((8 * m : ℕ) : ℝ) ≤ Int.fract ((q : ℝ) * (j : ℝ) / (A : ℝ)) ∧
      Int.fract ((q : ℝ) * (j : ℝ) / (A : ℝ)) < ((b.val : ℝ) + 1) / ((8 * m : ℕ) : ℝ)) :
    ∃ (j_star : ℕ) (j_sel : Fin m → ℕ) (v : Fin m → ℤ),
      j_star ∈ H_set ∧
      (∀ i : Fin m, j_sel i ∈ H_set) ∧
      (∀ i : Fin m, v i % (m : ℤ) = (i.val : ℤ)) ∧
      (∀ i : Fin m, 2 * (v i).natAbs ≤ m * q) ∧
      (∀ i : Fin m,
        |((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ) - (v i : ℝ) / ((m * q : ℕ) : ℝ)| ≤
          1 / (8 * ((m * q : ℕ) : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have h8m_pos : (0 : ℝ) < ((8 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 8 * m)
  have hmq_pos : (0 : ℝ) < ((m * q : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < m * q)
  obtain ⟨j_star, hj_star_mem, hjs_lo, hjs_hi⟩ := hhit ⟨0, by omega⟩
  let b_of : Fin m → Fin (8 * m) := fun i => ⟨8 * i.val, by omega⟩
  let j_sel : Fin m → ℕ := fun i => (hhit (b_of i)).choose
  have hj_sel_mem : ∀ i : Fin m, j_sel i ∈ H_set := fun i => (hhit (b_of i)).choose_spec.1
  have hj_sel_lo : ∀ i : Fin m,
      ((8 * i.val : ℕ) : ℝ) / ((8 * m : ℕ) : ℝ) ≤ Int.fract ((q : ℝ) * (j_sel i : ℝ) / (A : ℝ)) :=
    fun i => (hhit (b_of i)).choose_spec.2.1
  have hj_sel_hi : ∀ i : Fin m,
      Int.fract ((q : ℝ) * (j_sel i : ℝ) / (A : ℝ)) <
        (((8 * i.val : ℕ) : ℝ) + 1) / ((8 * m : ℕ) : ℝ) :=
    fun i => (hhit (b_of i)).choose_spec.2.2
  let v : Fin m → ℤ := fun i =>
    (m : ℤ) * (⌊(q : ℝ) * (j_sel i : ℝ) / (A : ℝ)⌋ - ⌊(q : ℝ) * (j_star : ℝ) / (A : ℝ)⌋) +
      (i.val : ℤ)
  have hv_mod : ∀ i : Fin m, v i % (m : ℤ) = (i.val : ℤ) := by
    intro i
    dsimp only [v]
    rw [add_comm, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast i.isLt)
  -- Core approximation `|(m : ℝ) * (q : ℝ) * (j_sel i - j_star) / A - v i| ≤ 1 / 8`!
  have hv_approx_raw : ∀ i : Fin m,
      |(m : ℝ) * ((q : ℝ) * ((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) - (v i : ℝ)| ≤ 1 / 8 := by
    intro i
    set x_i : ℝ := (q : ℝ) * (j_sel i : ℝ) / (A : ℝ)
    set x_s : ℝ := (q : ℝ) * (j_star : ℝ) / (A : ℝ)
    have hx_i_eq : (⌊x_i⌋ : ℝ) + Int.fract x_i = x_i := Int.floor_add_fract x_i
    have hx_s_eq : (⌊x_s⌋ : ℝ) + Int.fract x_s = x_s := Int.floor_add_fract x_s
    have hdiff_x : (q : ℝ) * ((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ) = x_i - x_s := by
      dsimp only [x_i, x_s]; ring
    have hv_cast : (v i : ℝ) = (m : ℝ) * ((⌊x_i⌋ : ℝ) - (⌊x_s⌋ : ℝ)) + (i.val : ℝ) := by
      dsimp only [v, x_i, x_s]; push_cast; ring
    have hjs0 : 0 ≤ 8 * (m : ℝ) * Int.fract x_s := by
      have := Int.fract_nonneg x_s; positivity
    have hjs1 : 8 * (m : ℝ) * Int.fract x_s < 1 := by
      have h1 := (lt_div_iff₀ h8m_pos).mp hjs_hi
      push_cast at h1; linarith
    have hji0 : 8 * (i.val : ℝ) ≤ 8 * (m : ℝ) * Int.fract x_i := by
      have h1 := (div_le_iff₀ h8m_pos).mp (hj_sel_lo i)
      push_cast at h1; linarith
    have hji1 : 8 * (m : ℝ) * Int.fract x_i < 8 * (i.val : ℝ) + 1 := by
      have h1 := (lt_div_iff₀ h8m_pos).mp (hj_sel_hi i)
      push_cast at h1; linarith
    have hrew : (m : ℝ) * ((q : ℝ) * ((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) - (v i : ℝ) =
        (m : ℝ) * (Int.fract x_i - Int.fract x_s) - (i.val : ℝ) := by
      rw [hdiff_x, hv_cast]
      linarith [congrArg ((m : ℝ) * ·) hx_i_eq, congrArg ((m : ℝ) * ·) hx_s_eq]
    rw [hrew, abs_le]
    constructor <;> linarith
  have hv_approx : ∀ i : Fin m,
      |((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ) - (v i : ℝ) / ((m * q : ℕ) : ℝ)| ≤
        1 / (8 * ((m * q : ℕ) : ℝ)) := by
    intro i
    have hmq_eq : ((m * q : ℕ) : ℝ) = (m : ℝ) * (q : ℝ) := Nat.cast_mul m q
    have hrew : ((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ) - (v i : ℝ) / ((m * q : ℕ) : ℝ) =
        ((m : ℝ) * ((q : ℝ) * ((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) - (v i : ℝ)) /
          ((m * q : ℕ) : ℝ) := by
      rw [hmq_eq]
      field_simp [hm_pos.ne', hq_pos.ne', hA_pos.ne']
    rw [hrew, abs_div, abs_of_pos hmq_pos]
    have h1 := div_le_div_of_nonneg_right (hv_approx_raw i) hmq_pos.le
    have h2 : (1 / 8 : ℝ) / ((m * q : ℕ) : ℝ) = 1 / (8 * ((m * q : ℕ) : ℝ)) := by ring
    rwa [h2] at h1
  have hv_bound : ∀ i : Fin m, 2 * (v i).natAbs ≤ m * q := by
    intro i
    rcases hH_sub j_star hj_star_mem with ⟨hjs_1, hjs_J⟩
    rcases hH_sub (j_sel i) (hj_sel_mem i) with ⟨hji_1, hji_J⟩
    have hj_abs : |(j_sel i : ℝ) - (j_star : ℝ)| ≤ (J : ℝ) := by
      rw [abs_le]
      have h1 : (1 : ℝ) ≤ (j_star : ℝ) := by exact_mod_cast hjs_1
      have h2 : (j_star : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjs_J
      have h3 : (1 : ℝ) ≤ (j_sel i : ℝ) := by exact_mod_cast hji_1
      have h4 : (j_sel i : ℝ) ≤ (J : ℝ) := by exact_mod_cast hji_J
      constructor <;> linarith
    have h16mJ_r : 16 * (m : ℝ) * (J : ℝ) ≤ (A : ℝ) := by exact_mod_cast h16mJ
    have hmain_abs : |(m : ℝ) * ((q : ℝ) * ((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ))| ≤
        (q : ℝ) / 16 := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hm_pos, abs_of_pos hq_pos, abs_of_pos hA_pos,
          ← mul_div_assoc, div_le_div_iff₀ hA_pos (by norm_num)]
      have hmulJ : (m : ℝ) * ((q : ℝ) * |(j_sel i : ℝ) - (j_star : ℝ)|) ≤
          (m : ℝ) * ((q : ℝ) * (J : ℝ)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hj_abs hq_pos.le) hm_pos.le
      nlinarith
    have hv_abs : |(v i : ℝ)| ≤ (q : ℝ) / 16 + 1 / 8 := by
      have htri : |(v i : ℝ)| ≤
          |(m : ℝ) * ((q : ℝ) * ((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ))| +
          |(m : ℝ) * ((q : ℝ) * ((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) - (v i : ℝ)| := by
        have hsub := abs_sub_le ((v i : ℝ))
          ((m : ℝ) * ((q : ℝ) * ((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ))) 0
        rw [sub_zero, sub_zero, abs_sub_comm] at hsub
        linarith
      linarith [hv_approx_raw i]
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have h2v_r : 2 * (((v i).natAbs : ℕ) : ℝ) ≤ ((m * q : ℕ) : ℝ) := by
      rw [natCast_natAbs_eq_abs_130, Nat.cast_mul]
      nlinarith
    exact_mod_cast h2v_r
  exact ⟨j_star, j_sel, v, hj_star_mem, hj_sel_mem, hv_mod, hv_bound, hv_approx⟩

private lemma neg_one_pow_add_toNat_130 {x : ℤ} {K : ℕ} (hxK : 0 ≤ x + (K : ℤ)) :
    ((-1 : ℚ) ^ (x + (K : ℤ)).toNat) = (-1 : ℚ) ^ K * (-1 : ℚ) ^ x.natAbs := by
  rcases le_or_gt 0 x with hx | hx
  · have heq : (x + (K : ℤ)).toNat = K + x.natAbs := by omega
    rw [heq, pow_add]
  · have hadd : (x + (K : ℤ)).toNat + x.natAbs = K := by omega
    have h1 : ((-1 : ℚ) ^ (x + (K : ℤ)).toNat) * (-1 : ℚ) ^ x.natAbs = (-1 : ℚ) ^ K := by
      rw [← pow_add, hadd]
    have hsq : ((-1 : ℚ) ^ x.natAbs) * ((-1 : ℚ) ^ x.natAbs) = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℚ) ^ (x + (K : ℤ)).toNat
        = ((-1 : ℚ) ^ (x + (K : ℤ)).toNat * (-1 : ℚ) ^ x.natAbs) * (-1 : ℚ) ^ x.natAbs := by
          rw [mul_assoc, hsq, mul_one]
      _ = (-1 : ℚ) ^ K * (-1 : ℚ) ^ x.natAbs := by rw [h1]

private lemma finset_prod_zpow_eq_zpow_sum_130 {ι : Type*} (S : Finset ι) {u : ℚ} (hu : u ≠ 0)
    (f : ι → ℤ) : (∏ i ∈ S, u ^ (f i)) = u ^ (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hu, ih]

/-- 슬래브 `slabS m q v` 위에서의 지수 상쇄 및 공통 분모 `M_den` 소거 보조정리 (`slab_denominator_clearing_and_height`):
    `0 ≤ m q x + v · y < K + m q` 조건에 의해 지수 `x e_k + ∑ y_i g_i(k)`에서 주항 `x e_k`와 `∑ y_i (v_i/(m q)) e_k`가
    정확히 상쇄되어 `|n_exp| ≤ 4 |e_k| + (K/m + 1)`로 떨어지며, 결과적으로 정수화된 높이 `B_max`가
    `log B_max ≤ 16 * log c + 2 * (K / m + 1) * W`로 통제된다! -/
private lemma slab_denominator_clearing_and_height
    {a b c s m q A : ℕ} {W : ℝ}
    (ha : 1 ≤ a) (hb : a ≤ b) (habc : a + b = c)
    (hm : 2 ≤ m) (hq : 2 ≤ q) (hA : 1 ≤ A)
    (hW_rad : Real.log (rad130 (a * b * c) : ℝ) ≤ W) (hW_nn : 0 ≤ W)
    (α : Fin s → ℕ) (hα_prime : ∀ k : Fin s, (α k).Prime)
    (e_vec : Fin s → ℤ)
    (hprod_rad : (∏ k : Fin s, α k) ≤ rad130 (a * b * c))
    (hprod_a : (∏ k : Fin s, (α k) ^ (e_vec k).toNat) = a)
    (hprod_b : (∏ k : Fin s, (α k) ^ (-e_vec k).toNat) = b)
    (hprod_ab : (∏ k : Fin s, (α k) ^ (e_vec k).natAbs) = a * b)
    (hz_rat : -(a : ℚ) / (b : ℚ) = -∏ k : Fin s, ((α k : ℚ) ^ (e_vec k)))
    (j_star : ℕ) (j_sel : Fin m → ℕ) (v : Fin m → ℤ)
    (hv_approx : ∀ i : Fin m,
      |((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ) - (v i : ℝ) / ((m * q : ℕ) : ℝ)| ≤
        1 / (8 * ((m * q : ℕ) : ℝ)))
    (f_vec : ℕ → Fin s → ℤ)
    (hbox_close : ∀ i : Fin m, ∀ k : Fin s,
      |((f_vec (j_sel i) k : ℝ) - (j_sel i : ℝ) * (e_vec k : ℝ) / (A : ℝ)) -
        ((f_vec j_star k : ℝ) - (j_star : ℝ) * (e_vec k : ℝ) / (A : ℝ))| ≤ 1 / (m : ℝ)) :
    let K : ℕ := (m + 1) * q + q
    let g_vec : Fin m → Fin s → ℤ := fun i k => f_vec (j_sel i) k - f_vec j_star k
    let w : Fin m → ℚ := fun i => ∏ k : Fin s, ((α k : ℚ) ^ (g_vec i k))
    let B_max : ℝ := (c : ℝ) ^ 16 * Real.exp (2 * ((K / m + 1 : ℕ) : ℝ) * W)
    ∃ (b_val : ℤ × (Fin m → ℕ) → ℤ) (γ_num : ℤ),
      γ_num ≠ 0 ∧
      1 ≤ B_max ∧
      Real.log B_max ≤ 16 * Real.log (c : ℝ) + 2 * ((K / m + 1 : ℕ) : ℝ) * W ∧
      (∀ xy ∈ slabS m q v,
        (b_val xy : ℚ) = ((γ_num : ℚ) / ((a ^ K : ℕ) : ℚ)) *
          (-(a : ℚ) / (b : ℚ)) ^ (xy.1 + (K : ℤ)).toNat * ∏ i : Fin m, (w i) ^ (xy.2 i)) ∧
      (∀ xy ∈ slabS m q v, |(b_val xy : ℝ)| ≤ B_max) := by
  classical
  intro K g_vec w B_max
  have hb1 : 1 ≤ b := le_trans ha hb
  have hc2 : 2 ≤ c := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hmq_pos : (0 : ℝ) < ((m * q : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < m * q)
  have hα_qne : ∀ k : Fin s, (α k : ℚ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (hα_prime k).ne_zero
  let cap_k : Fin s → ℕ := fun k => 4 * (e_vec k).natAbs + (K / m + 1)
  let M_den : ℕ := ∏ k : Fin s, (α k) ^ (cap_k k)
  have hM_den_pos : 1 ≤ M_den := Finset.prod_pos fun k _ => pow_pos (hα_prime k).pos _
  let n_exp : ℤ × (Fin m → ℕ) → Fin s → ℤ := fun xy k =>
    xy.1 * e_vec k + ∑ i : Fin m, (xy.2 i : ℤ) * g_vec i k
  let b_val : ℤ × (Fin m → ℕ) → ℤ := fun xy =>
    (-1 : ℤ) ^ xy.1.natAbs * ∏ k : Fin s, ((α k : ℤ) ^ ((cap_k k : ℤ) + n_exp xy k).toNat)
  let γ_num : ℤ := (-1 : ℤ) ^ K * (M_den : ℤ) * (b : ℤ) ^ K
  have hγ_ne : γ_num ≠ 0 := by
    dsimp only [γ_num]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by omega))
      (pow_ne_zero _ (by omega))
  have hB_ge1 : 1 ≤ B_max := by
    dsimp only [B_max]
    have hc_ge1 : (1 : ℝ) ≤ (c : ℝ) ^ 16 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ c))
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (2 * ((K / m + 1 : ℕ) : ℝ) * W) :=
      Real.one_le_exp (by positivity)
    nlinarith
  have hlogB : Real.log B_max ≤ 16 * Real.log (c : ℝ) + 2 * ((K / m + 1 : ℕ) : ℝ) * W := by
    dsimp only [B_max]
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    rw [Real.log_mul (pow_pos hc_pos 16).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    linarith
  -- Key exponent cancellation bound on `slabS m q v`: `|n_exp xy k| ≤ cap_k k`!
  have hn_bound : ∀ xy ∈ slabS m q v, ∀ k : Fin s,
      (n_exp xy k).natAbs ≤ cap_k k := by
    intro xy hxy k
    have hmem := hxy
    simp only [slabS, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_simplexFin] at hmem
    rcases hmem with ⟨⟨_, hy_lt⟩, hslab_lo, hslab_hi⟩
    have hy_sum_le : ∑ i : Fin m, xy.2 i ≤ K := by omega
    have hK_le_2mq : K ≤ 2 * (m * q) := by dsimp only [K]; nlinarith
    have hslab_lo_r : 0 ≤ ((m * q : ℕ) : ℝ) * (xy.1 : ℝ) +
        ∑ i : Fin m, (v i : ℝ) * (xy.2 i : ℝ) := by
      exact_mod_cast hslab_lo
    have hslab_hi_r : ((m * q : ℕ) : ℝ) * (xy.1 : ℝ) +
        ∑ i : Fin m, (v i : ℝ) * (xy.2 i : ℝ) ≤ 3 * ((m * q : ℕ) : ℝ) := by
      have h1 : ((m * q : ℕ) : ℤ) * xy.1 + ∑ i : Fin m, v i * (xy.2 i : ℤ) ≤
          (K : ℤ) + ((m * q : ℕ) : ℤ) := le_of_lt hslab_hi
      have h2 : (K : ℤ) + ((m * q : ℕ) : ℤ) ≤ 3 * ((m * q : ℕ) : ℤ) := by
        exact_mod_cast (by omega : K + m * q ≤ 3 * (m * q))
      exact_mod_cast le_trans h1 h2
    set S_main : ℝ := (xy.1 : ℝ) + ∑ i : Fin m, (xy.2 i : ℝ) * ((v i : ℝ) / ((m * q : ℕ) : ℝ))
    have hS_main_abs : |S_main| ≤ 3 := by
      have hmul_eq : ((m * q : ℕ) : ℝ) * S_main =
          ((m * q : ℕ) : ℝ) * (xy.1 : ℝ) + ∑ i : Fin m, (v i : ℝ) * (xy.2 i : ℝ) := by
        dsimp only [S_main]
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [hmq_pos.ne']
      rw [abs_le]
      constructor <;> nlinarith [hmul_eq, hslab_lo_r, hslab_hi_r]
    set S_err1 : ℝ := ∑ i : Fin m, (xy.2 i : ℝ) *
      (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ) - (v i : ℝ) / ((m * q : ℕ) : ℝ))
    have hS_err1_abs : |S_err1| ≤ 1 := by
      calc |S_err1|
          ≤ ∑ i : Fin m, |(xy.2 i : ℝ) *
              (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ) - (v i : ℝ) / ((m * q : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, (xy.2 i : ℝ) * (1 / (8 * ((m * q : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hv_approx i) (Nat.cast_nonneg _)
        _ = (∑ i : Fin m, (xy.2 i : ℝ)) * (1 / (8 * ((m * q : ℕ) : ℝ))) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 := by
            have hsum_r : ∑ i : Fin m, (xy.2 i : ℝ) ≤ 2 * ((m * q : ℕ) : ℝ) := by
              rw [← Nat.cast_sum]
              exact_mod_cast le_trans hy_sum_le hK_le_2mq
            rw [mul_one_div, div_le_one (by positivity)]
            linarith
    set S_err2 : ℝ := ∑ i : Fin m, (xy.2 i : ℝ) *
      (((f_vec (j_sel i) k : ℝ) - (j_sel i : ℝ) * (e_vec k : ℝ) / (A : ℝ)) -
        ((f_vec j_star k : ℝ) - (j_star : ℝ) * (e_vec k : ℝ) / (A : ℝ)))
    have hS_err2_abs : |S_err2| ≤ ((K / m + 1 : ℕ) : ℝ) := by
      have hKm_ge : (K : ℝ) / (m : ℝ) ≤ ((K / m + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hm_pos]
        have hdiv : K < (K / m + 1) * m := by
          rw [mul_comm]; exact Nat.lt_mul_div_succ K (by omega : 0 < m)
        exact_mod_cast hdiv.le
      calc |S_err2|
          ≤ ∑ i : Fin m, |(xy.2 i : ℝ) *
              (((f_vec (j_sel i) k : ℝ) - (j_sel i : ℝ) * (e_vec k : ℝ) / (A : ℝ)) -
                ((f_vec j_star k : ℝ) - (j_star : ℝ) * (e_vec k : ℝ) / (A : ℝ)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, (xy.2 i : ℝ) * (1 / (m : ℝ)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hbox_close i k) (Nat.cast_nonneg _)
        _ = (∑ i : Fin m, (xy.2 i : ℝ)) * (1 / (m : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (K : ℝ) / (m : ℝ) := by
            rw [mul_one_div]
            refine div_le_div_of_nonneg_right ?_ hm_pos.le
            rw [← Nat.cast_sum]; exact_mod_cast hy_sum_le
        _ ≤ ((K / m + 1 : ℕ) : ℝ) := hKm_ge
    have hn_decomp : (n_exp xy k : ℝ) = S_main * (e_vec k : ℝ) + S_err1 * (e_vec k : ℝ) + S_err2 := by
      dsimp only [n_exp, g_vec, S_main, S_err1, S_err2]
      push_cast
      rw [add_mul, Finset.sum_mul, Finset.sum_mul, add_assoc, add_assoc,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have habs_n : |(n_exp xy k : ℝ)| ≤ ((cap_k k : ℕ) : ℝ) := by
      have he_abs : |(e_vec k : ℝ)| = ((e_vec k).natAbs : ℝ) :=
        (natCast_natAbs_eq_abs_130 (e_vec k)).symm
      have h1 : |S_main * (e_vec k : ℝ)| ≤ 3 * |(e_vec k : ℝ)| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hS_main_abs (abs_nonneg _)
      have h2 : |S_err1 * (e_vec k : ℝ)| ≤ 1 * |(e_vec k : ℝ)| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hS_err1_abs (abs_nonneg _)
      have htri : |(n_exp xy k : ℝ)| ≤
          |S_main * (e_vec k : ℝ)| + |S_err1 * (e_vec k : ℝ)| + |S_err2| := by
        rw [hn_decomp]
        have ha1 := abs_add_le (S_main * (e_vec k : ℝ) + S_err1 * (e_vec k : ℝ)) S_err2
        have ha2 := abs_add_le (S_main * (e_vec k : ℝ)) (S_err1 * (e_vec k : ℝ))
        linarith only [ha1, ha2]
      have hcap_r : ((cap_k k : ℕ) : ℝ) = 4 * |(e_vec k : ℝ)| + ((K / m + 1 : ℕ) : ℝ) := by
        dsimp only [cap_k]; push_cast; rw [he_abs]
      rw [hcap_r]
      linarith only [htri, h1, h2, hS_err2_abs]
    have hcast_abs : (((n_exp xy k).natAbs : ℕ) : ℝ) ≤ ((cap_k k : ℕ) : ℝ) := by
      rwa [natCast_natAbs_eq_abs_130]
    exact_mod_cast hcast_abs
  refine ⟨b_val, γ_num, hγ_ne, hB_ge1, hlogB, ?_, ?_⟩
  · -- Rational identity `hb_eq` on `slabS m q v`!
    intro xy hxy
    rcases slabS_coord_bounds hxy with ⟨hxK_nn, _, _⟩
    have ha_qne : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb_qne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have haK_qne : ((a ^ K : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero K (by omega))
    -- Compute `(-(a : ℚ) / (b : ℚ)) ^ (xy.1 + K).toNat`!
    have hz_pow : (-(a : ℚ) / (b : ℚ)) ^ (xy.1 + (K : ℤ)).toNat =
        (-1 : ℚ) ^ K * (-1 : ℚ) ^ xy.1.natAbs * (((a ^ K : ℕ) : ℚ) / ((b : ℚ) ^ K)) *
          ∏ k : Fin s, ((α k : ℚ) ^ (xy.1 * e_vec k)) := by
      rw [hz_rat, neg_eq_neg_one_mul, mul_pow, neg_one_pow_add_toNat_130 hxK_nn, ← Finset.prod_pow]
      have hprod_split : (∏ k : Fin s, (((α k : ℚ) ^ (e_vec k)) ^ (xy.1 + (K : ℤ)).toNat)) =
          (∏ k : Fin s, ((α k : ℚ) ^ ((K : ℤ) * e_vec k))) *
            (∏ k : Fin s, ((α k : ℚ) ^ (xy.1 * e_vec k))) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (hα_qne k)]
        congr 1
        have htoNat : (((xy.1 + (K : ℤ)).toNat : ℕ) : ℤ) = xy.1 + (K : ℤ) :=
          Int.toNat_of_nonneg hxK_nn
        rw [htoNat]; ring
      have hprod_K : (∏ k : Fin s, ((α k : ℚ) ^ ((K : ℤ) * e_vec k))) =
          ((a ^ K : ℕ) : ℚ) / ((b : ℚ) ^ K) := by
        have hbase : (∏ k : Fin s, ((α k : ℚ) ^ (e_vec k))) = (a : ℚ) / (b : ℚ) := by
          calc (∏ k : Fin s, ((α k : ℚ) ^ (e_vec k)))
              = -(-∏ k : Fin s, ((α k : ℚ) ^ (e_vec k))) := (neg_neg _).symm
            _ = -(-(a : ℚ) / (b : ℚ)) := by rw [← hz_rat]
            _ = (a : ℚ) / (b : ℚ) := by ring
        have hpowK : (∏ k : Fin s, ((α k : ℚ) ^ ((K : ℤ) * e_vec k))) =
            (∏ k : Fin s, ((α k : ℚ) ^ (e_vec k))) ^ K := by
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm]
        rw [hpowK, hbase, div_pow, Nat.cast_pow]
      rw [hprod_split, hprod_K]; ring
    -- Compute `∏ i : Fin m, (w i) ^ (xy.2 i)`!
    have hw_pow : (∏ i : Fin m, (w i) ^ (xy.2 i)) =
        ∏ k : Fin s, ((α k : ℚ) ^ (∑ i : Fin m, (xy.2 i : ℤ) * g_vec i k)) := by
      have hstep1 : ∀ i : Fin m, (w i) ^ (xy.2 i) =
          ∏ k : Fin s, ((α k : ℚ) ^ ((xy.2 i : ℤ) * g_vec i k)) := by
        intro i
        dsimp only [w]
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm]
      simp_rw [hstep1]
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun k _ =>
        finset_prod_zpow_eq_zpow_sum_130 Finset.univ (hα_qne k) _
    -- Combine `M_den * ∏ α_k ^ (n_exp xy k) = ∏ α_k ^ (cap_k k + n_exp xy k).toNat`!
    have hM_comb : (M_den : ℚ) *
          (∏ k : Fin s, ((α k : ℚ) ^ (xy.1 * e_vec k))) *
          (∏ k : Fin s, ((α k : ℚ) ^ (∑ i : Fin m, (xy.2 i : ℤ) * g_vec i k))) =
        ∏ k : Fin s, ((α k : ℚ) ^ ((cap_k k : ℤ) + n_exp xy k).toNat) := by
      dsimp only [M_den]
      push_cast
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hcap_nn : 0 ≤ (cap_k k : ℤ) + n_exp xy k := by
        have := hn_bound xy hxy k; omega
      rw [← zpow_natCast ((α k : ℚ)) (cap_k k), ← zpow_add₀ (hα_qne k), ← zpow_add₀ (hα_qne k),
          ← zpow_natCast]
      congr 1
      have htoNat : ((((cap_k k : ℤ) + n_exp xy k).toNat : ℕ) : ℤ) = (cap_k k : ℤ) + n_exp xy k :=
        Int.toNat_of_nonneg hcap_nn
      rw [htoNat]; dsimp only [n_exp]; ring
    have hsign_K : ((-1 : ℚ) ^ K) * ((-1 : ℚ) ^ K) = 1 := by
      rw [← mul_pow]; norm_num
    dsimp only [b_val, γ_num]
    push_cast
    rw [hz_pow, hw_pow]
    calc (-1 : ℚ) ^ xy.1.natAbs * ∏ k : Fin s, ((α k : ℚ) ^ ((cap_k k : ℤ) + n_exp xy k).toNat)
        = (-1 : ℚ) ^ xy.1.natAbs * ((M_den : ℚ) *
            (∏ k : Fin s, ((α k : ℚ) ^ (xy.1 * e_vec k))) *
            (∏ k : Fin s, ((α k : ℚ) ^ (∑ i : Fin m, (xy.2 i : ℤ) * g_vec i k)))) := by
          rw [hM_comb]
      _ = ((-1 : ℚ) ^ K * (-1 : ℚ) ^ K) * (-1 : ℚ) ^ xy.1.natAbs * (M_den : ℚ) *
            (((b : ℚ) ^ K * ((a : ℚ) ^ K)) / ((a : ℚ) ^ K * (b : ℚ) ^ K)) *
            (∏ k : Fin s, ((α k : ℚ) ^ (xy.1 * e_vec k))) *
            (∏ k : Fin s, ((α k : ℚ) ^ (∑ i : Fin m, (xy.2 i : ℤ) * g_vec i k))) := by
          have hab_one : ((b : ℚ) ^ K * (a : ℚ) ^ K) / ((a : ℚ) ^ K * (b : ℚ) ^ K) = 1 := by
            rw [mul_comm ((b : ℚ) ^ K)]; exact div_self (mul_ne_zero (pow_ne_zero K ha_qne) (pow_ne_zero K hb_qne))
          rw [hsign_K, hab_one]; ring
      _ = (-1 : ℚ) ^ K * (M_den : ℚ) * (b : ℚ) ^ K / (a : ℚ) ^ K *
            ((-1 : ℚ) ^ K * (-1 : ℚ) ^ xy.1.natAbs * ((((a ^ K : ℕ) : ℚ)) / (b : ℚ) ^ K) *
              ∏ k : Fin s, ((α k : ℚ) ^ (xy.1 * e_vec k))) *
            ∏ k : Fin s, ((α k : ℚ) ^ ∑ i : Fin m, (xy.2 i : ℤ) * g_vec i k) := by
          push_cast; field_simp [pow_ne_zero K ha_qne, pow_ne_zero K hb_qne]
  · -- Archimedean height bound `|(b_val xy : ℝ)| ≤ B_max`!
    intro xy hxy
    have hprod_nat_le : (∏ k : Fin s, (α k) ^ ((cap_k k : ℤ) + n_exp xy k).toNat) ≤
        c ^ 16 * (rad130 (a * b * c)) ^ (2 * (K / m + 1)) := by
      calc ∏ k : Fin s, (α k) ^ ((cap_k k : ℤ) + n_exp xy k).toNat
          ≤ ∏ k : Fin s, (α k) ^ (8 * (e_vec k).natAbs + 2 * (K / m + 1)) := by
            refine Finset.prod_le_prod fun k _ =>
              Nat.pow_le_pow_right (hα_prime k).pos ?_
            have := hn_bound xy hxy k
            dsimp only [cap_k] at *; omega
        _ = (∏ k : Fin s, (α k) ^ (8 * (e_vec k).natAbs)) *
              (∏ k : Fin s, (α k) ^ (2 * (K / m + 1))) := by
            simp_rw [_root_.pow_add]
            exact Finset.prod_mul_distrib
        _ = (∏ k : Fin s, (α k) ^ (e_vec k).natAbs) ^ 8 *
              (∏ k : Fin s, α k) ^ (2 * (K / m + 1)) := by
            have h1 : (∏ k : Fin s, (α k) ^ (8 * (e_vec k).natAbs)) =
                (∏ k : Fin s, (α k) ^ (e_vec k).natAbs) ^ 8 := by
              rw [← Finset.prod_pow]
              exact Finset.prod_congr rfl fun k _ => by rw [← pow_mul, mul_comm]
            rw [h1, Finset.prod_pow]
        _ ≤ c ^ 16 * (rad130 (a * b * c)) ^ (2 * (K / m + 1)) := by
            rw [hprod_ab]
            have hab_le_c2 : a * b ≤ c ^ 2 := by nlinarith [habc]
            have h1 : (a * b) ^ 8 ≤ c ^ 16 := by
              calc (a * b) ^ 8 ≤ (c ^ 2) ^ 8 := Nat.pow_le_pow_left hab_le_c2 8
                _ = c ^ 16 := by ring
            exact Nat.mul_le_mul h1 (Nat.pow_le_pow_left hprod_rad _)
    have habs_eq : |(b_val xy : ℝ)| =
        ((∏ k : Fin s, (α k) ^ ((cap_k k : ℤ) + n_exp xy k).toNat : ℕ) : ℝ) := by
      dsimp only [b_val]
      push_cast
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
    rw [habs_eq]
    have hrad_exp : ((rad130 (a * b * c) : ℝ) ^ (2 * (K / m + 1))) ≤
        Real.exp (2 * ((K / m + 1 : ℕ) : ℝ) * W) := by
      have hr_pos : (0 : ℝ) < (rad130 (a * b * c) : ℝ) := by exact_mod_cast rad130_pos _
      have hr_le : (rad130 (a * b * c) : ℝ) ≤ Real.exp W := by
        rw [← Real.exp_log hr_pos]; exact Real.exp_le_exp.mpr hW_rad
      calc (rad130 (a * b * c) : ℝ) ^ (2 * (K / m + 1))
          ≤ (Real.exp W) ^ (2 * (K / m + 1)) := pow_le_pow_left₀ hr_pos.le hr_le _
        _ = Real.exp (((2 * (K / m + 1) : ℕ) : ℝ) * W) := by rw [← Real.exp_natCast_mul]
        _ = Real.exp (2 * ((K / m + 1 : ℕ) : ℝ) * W) := by push_cast; ring
    have hnat_r : ((∏ k : Fin s, (α k) ^ ((cap_k k : ℤ) + n_exp xy k).toNat : ℕ) : ℝ) ≤
        (c : ℝ) ^ 16 * ((rad130 (a * b * c) : ℝ) ^ (2 * (K / m + 1))) := by
      exact_mod_cast hprod_nat_le
    dsimp only [B_max]
    exact le_trans hnat_r (mul_le_mul_of_nonneg_left hrad_exp (by positivity))

/-! ### Sub-part 4F: 척도 비대칭 모순 결합 및 무조건적 전역 단일-$\log_3 R$ `abc` 본정리 -/

private lemma w_growth_estimates_130 {W : ℝ} {m : ℕ}
    (hW : Real.exp 40000 ≤ W) (hm_eq : m = ⌊Real.log W / 2⌋₊) :
    0 < W ∧ 100 ≤ W ∧
    40000 ≤ Real.log W ∧
    10 ≤ Real.log (Real.log W) ∧
    20000 ≤ m ∧
    (m : ℝ) ≤ Real.log W / 2 ∧
    Real.log W / 3 ≤ (m : ℝ) ∧
    12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m ≤ W / (m : ℝ) ∧
    4096 * (m : ℝ) ^ 2 ≤ W ∧
    64 * ((32 * (8 * m) ^ 2 : ℕ) : ℝ) ^ 2 ≤ W ^ 2 := by
  have hW_100 : 100 ≤ W := by linarith [Real.add_one_le_exp 40000]
  have hW_pos : 0 < W := by linarith
  have hlogW : 40000 ≤ Real.log W := by
    have h1 := Real.log_le_log (Real.exp_pos 40000) hW
    rwa [Real.log_exp] at h1
  have hlog2W : 10 ≤ Real.log (Real.log W) := by
    have he_lt : Real.exp 1 ≤ 2.72 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have hexp10 : Real.exp 10 ≤ 40000 := by
      have h1 : Real.exp 10 = (Real.exp 1) ^ (10 : ℕ) := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [h1]
      exact le_trans (pow_le_pow_left₀ (Real.exp_pos 1).le he_lt 10) (by norm_num)
    have h2 := Real.log_le_log (Real.exp_pos 10) (le_trans hexp10 hlogW)
    rwa [Real.log_exp] at h2
  have hm_20000 : 20000 ≤ m := by
    rw [hm_eq]; exact Nat.le_floor (by linarith)
  have hm_hi : (m : ℝ) ≤ Real.log W / 2 := by
    rw [hm_eq]; exact Nat.floor_le (by linarith)
  have hm_lo : Real.log W / 3 ≤ (m : ℝ) := by
    have hlt : Real.log W / 2 < (m : ℝ) + 1 := by
      rw [hm_eq]; exact Nat.lt_floor_add_one _
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let w1 := Real.sqrt W
  let w2 := Real.sqrt w1
  let u := Real.sqrt w2
  have hw1_pos : 0 < w1 := Real.sqrt_pos.mpr hW_pos
  have hw2_pos : 0 < w2 := Real.sqrt_pos.mpr hw1_pos
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hw2_pos
  have hu4 : u ^ 4 = w1 := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = w1 := by rw [Real.sq_sqrt hw2_pos.le, Real.sq_sqrt hw1_pos.le]
  have hu8 : u ^ 8 = W := by
    calc u ^ 8 = (u ^ 4) ^ 2 := by ring
      _ = W := by rw [hu4, Real.sq_sqrt hW_pos.le]
  have hlog_u : Real.log u = Real.log W / 8 := by
    dsimp only [u, w2, w1]
    rw [Real.log_sqrt hw2_pos.le, Real.log_sqrt hw1_pos.le, Real.log_sqrt hW_pos.le]; ring
  have hu_ge : 5000 ≤ u := by
    have h1 : 5000 ≤ Real.log u := by linarith
    have h2 : Real.exp 5000 ≤ u := by
      rw [← Real.exp_log hu_pos]; exact Real.exp_le_exp.mpr h1
    linarith [Real.add_one_le_exp 5000]
  have hlogW_le_4u : Real.log W ≤ 4 * u := by
    have h1 := log_le_half_self_130 hu_pos
    linarith
  have hm_le_2u : (m : ℝ) ≤ 2 * u := by linarith
  have h2pow_m : (2 : ℝ) ^ m ≤ u ^ 4 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2e m
      _ = Real.exp (m : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ Real.exp (Real.log W / 2) := Real.exp_le_exp.mpr hm_hi
      _ = w1 := by rw [← Real.log_sqrt hW_pos.le, Real.exp_log hw1_pos]
      _ = u ^ 4 := hu4.symm
  have h12m_prod : 12 * (m : ℝ) * ((m : ℝ) + 2) ≤ u ^ 4 := by
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have h1 : 12 * (m : ℝ) * ((m : ℝ) + 2) ≤ 24 * (m : ℝ) ^ 2 := by nlinarith
    have h2 : 24 * (m : ℝ) ^ 2 ≤ 96 * u ^ 2 := by nlinarith [hm_pos.le, hm_le_2u]
    have h3 : 96 * u ^ 2 ≤ u ^ 4 := by
      have : (5000 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith [hu_ge]
      nlinarith
    linarith
  have h2m_bd : 12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m ≤ W / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    have hmul : (12 * (m : ℝ) * ((m : ℝ) + 2)) * (2 : ℝ) ^ m ≤ u ^ 4 * u ^ 4 :=
      mul_le_mul h12m_prod h2pow_m (by positivity) (by positivity)
    have hu44 : u ^ 4 * u ^ 4 = W := by rw [← hu8]; ring
    linarith
  have hu4_le_W : u ^ 4 ≤ W := by
    rw [← hu8]
    have hu4_ge1 : 1 ≤ u ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  have h4096_bd : 4096 * (m : ℝ) ^ 2 ≤ W := by
    have h1 : 4096 * (m : ℝ) ^ 2 ≤ 16384 * u ^ 2 := by nlinarith [hm_pos.le, hm_le_2u]
    have h2 : 16384 * u ^ 2 ≤ u ^ 4 := by
      have : (5000 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith [hu_ge]
      nlinarith
    linarith
  have h64M_bd : 64 * ((32 * (8 * m) ^ 2 : ℕ) : ℝ) ^ 2 ≤ W ^ 2 := by
    have hM_eq : ((32 * (8 * m) ^ 2 : ℕ) : ℝ) = 2048 * (m : ℝ) ^ 2 := by push_cast; ring
    rw [hM_eq]
    have hM_le_u4 : 2048 * (m : ℝ) ^ 2 ≤ u ^ 4 := by
      have h1 : 2048 * (m : ℝ) ^ 2 ≤ 8192 * u ^ 2 := by nlinarith [hm_pos.le, hm_le_2u]
      have h2 : 8192 * u ^ 2 ≤ u ^ 4 := by
        have : (5000 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith [hu_ge]
        nlinarith
      linarith
    have hsq_le_W : (2048 * (m : ℝ) ^ 2) ^ 2 ≤ W := by
      calc (2048 * (m : ℝ) ^ 2) ^ 2 ≤ (u ^ 4) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hM_le_u4 2
        _ = W := by rw [← hu8]; ring
    nlinarith [hW_100]
  exact ⟨hW_pos, hW_100, hlogW, hlog2W, hm_20000, hm_hi, hm_lo, h2m_bd, h4096_bd, h64M_bd⟩

private lemma d_and_X_scale_130 {W H : ℝ} {d X : ℕ}
    (hW_100 : 100 ≤ W) (hlogW : 40000 ≤ Real.log W) (hlog2W : 10 ≤ Real.log (Real.log W))
    (hH_gt : Real.exp (40000 * (W * Real.log (Real.log W) / Real.log W)) < H)
    (hd_eq : d = ⌊H / (2 * W)⌋₊) (hX_eq : X = d / 2) :
    10 ≤ H ∧ 10 ^ 8 ≤ d ∧ 10 ^ 6 ≤ X ∧
    2 * (d : ℝ) * W ≤ H ∧ H ≤ 2 * ((d : ℝ) + 1) * W ∧
    H / (8 * W) ≤ (X : ℝ) ∧ (X : ℝ) ≤ H ∧
    36000 * (W * Real.log (Real.log W) / Real.log W) ≤ Real.log (H / (2 * W)) ∧
    Real.log H ≤ 2 * Real.log (H / (2 * W)) := by
  have hW_pos : 0 < W := by linarith
  have hlogW_pos : 0 < Real.log W := by linarith
  have hH_pos : 0 < H := lt_trans (Real.exp_pos _) hH_gt
  set S_sc : ℝ := W * Real.log (Real.log W) / Real.log W
  have hW_div_logW : Real.log W ≤ W / Real.log W := by
    have hs := log_le_sqrt_self_130 hW_pos
    rw [le_div_iff₀ hlogW_pos]
    have hsq : Real.sqrt W * Real.sqrt W = W := Real.mul_self_sqrt hW_pos.le
    nlinarith [Real.sqrt_nonneg W]
  have hS_ge_10logW : 10 * Real.log W ≤ S_sc := by
    dsimp only [S_sc]
    have h1 : 10 * (W / Real.log W) ≤ W * Real.log (Real.log W) / Real.log W := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hlogW_pos]
      nlinarith only [hW_pos, hlog2W]
    nlinarith only [h1, hW_div_logW]
  have hlogH_gt : 40000 * S_sc < Real.log H := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hH_gt
    rwa [Real.log_exp] at h1
  have hlog2W_ub : Real.log (2 * W) ≤ S_sc := by
    rw [Real.log_mul (by norm_num) hW_pos.ne']
    have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    linarith
  have hH2W_pos : 0 < H / (2 * W) := div_pos hH_pos (by positivity)
  have hlog_div_eq : Real.log (H / (2 * W)) = Real.log H - Real.log (2 * W) :=
    Real.log_div hH_pos.ne' (by positivity)
  have hlog_div_ge : 36000 * S_sc ≤ Real.log (H / (2 * W)) := by linarith
  have hlogH_le_2 : Real.log H ≤ 2 * Real.log (H / (2 * W)) := by linarith
  have hH2W_big : (2 : ℝ) * 10 ^ 8 ≤ H / (2 * W) := by
    have hlog_35 : 35 ≤ Real.log (H / (2 * W)) := by linarith
    have hexp35 : Real.exp 35 ≤ H / (2 * W) := by
      rw [← Real.exp_log hH2W_pos]; exact Real.exp_le_exp.mpr hlog_35
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h2_35 : (2 : ℝ) ^ (35 : ℕ) ≤ Real.exp 35 := by
      calc (2 : ℝ) ^ (35 : ℕ) ≤ (Real.exp 1) ^ (35 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 35
        _ = Real.exp 35 := by rw [← Real.exp_natCast_mul]; norm_num
    linarith [show (2 : ℝ) * 10 ^ 8 ≤ (2 : ℝ) ^ (35 : ℕ) by norm_num]
  have hH_ge10 : 10 ≤ H := by
    have hmul := (le_div_iff₀ (show (0 : ℝ) < 2 * W by positivity)).mp hH2W_big
    nlinarith only [hmul, hW_100]
  have hd_ge : 10 ^ 8 ≤ d := by
    rw [hd_eq]; exact Nat.le_floor (by linarith)
  have hX_ge : 10 ^ 6 ≤ X := by omega
  have hd_lo : 2 * (d : ℝ) * W ≤ H := by
    have h1 : (d : ℝ) ≤ H / (2 * W) := by rw [hd_eq]; exact Nat.floor_le hH2W_pos.le
    have h2 := (le_div_iff₀ (show (0 : ℝ) < 2 * W by positivity)).mp h1
    linarith
  have hd_hi : H ≤ 2 * ((d : ℝ) + 1) * W := by
    have h1 : H / (2 * W) < (d : ℝ) + 1 := by rw [hd_eq]; exact Nat.lt_floor_add_one _
    have h2 := (div_lt_iff₀ (show (0 : ℝ) < 2 * W by positivity)).mp h1
    linarith
  have hX_lo : H / (8 * W) ≤ (X : ℝ) := by
    have h2X : d ≤ 2 * X + 1 := by omega
    have h2X_r : (d : ℝ) ≤ 2 * (X : ℝ) + 1 := by exact_mod_cast h2X
    have hd_r : (10 ^ 8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hX_hi : (X : ℝ) ≤ H := by
    have hXd : (X : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : X ≤ d)
    nlinarith
  exact ⟨hH_ge10, hd_ge, hX_ge, hd_lo, hd_hi, hX_lo, hX_hi, hlog_div_ge, hlogH_le_2⟩

private lemma pigeonhole_and_fejer_bounds_130 {W H G : ℝ} {m X Q₀ A s M_ρ J : ℕ}
    (hW_100 : 100 ≤ W) (hlogW : 40000 ≤ Real.log W) (hlog2W : 10 ≤ Real.log (Real.log W))
    (hm_20000 : 20000 ≤ m) (hm_hi : (m : ℝ) ≤ Real.log W / 2) (hm_lo : Real.log W / 3 ≤ (m : ℝ))
    (h4096_bd : 4096 * (m : ℝ) ^ 2 ≤ W)
    (h64M_bd : 64 * ((32 * (8 * m) ^ 2 : ℕ) : ℝ) ^ 2 ≤ W ^ 2)
    (hX_ge : 10 ^ 6 ≤ X) (hX_lo : H / (8 * W) ≤ (X : ℝ)) (hX_hi : (X : ℝ) ≤ H)
    (hlog_div_ge : 36000 * (W * Real.log (Real.log W) / Real.log W) ≤ Real.log (H / (2 * W)))
    (hlogH_le_2 : Real.log H ≤ 2 * Real.log (H / (2 * W)))
    (hH_pos : 10 ≤ H) (hQ0_pos : 1 ≤ Q₀) (hQ0_lo : W ≤ Real.log (Q₀ : ℝ))
    (hA_pos : 1 ≤ A) (hA_lo : H / (2 * W) ≤ (A : ℝ)) (hA_hi : (A : ℝ) ≤ 3 * H)
    (hs_ub : (s : ℝ) ≤ 4 * W / Real.log W)
    (hG_eq : G = min (Real.log (A : ℝ) / 4) (Real.log (Q₀ : ℝ) / 2))
    (hMρ_eq : M_ρ = ⌊(Q₀ : ℝ) * Real.exp (-G)⌋₊)
    (hJ_eq : J = ⌊Real.sqrt (A : ℝ) / (2 * ((32 * (8 * m) ^ 2 : ℕ) : ℝ))⌋₊) :
    6000 * (W / (m : ℝ)) ≤ G ∧
    1 ≤ M_ρ ∧ M_ρ < Q₀ ∧ (M_ρ : ℝ) ≤ (Q₀ : ℝ) * Real.exp (-G) ∧
    1 ≤ J ∧ 2 * (32 * (8 * m) ^ 2) * J < A ∧ 16 * m * J ≤ A ∧
    (∀ N : ℕ, 1 ≤ N → N ≤ J →
      (J : ℝ) * (M_ρ : ℝ) ≤ (Q₀ : ℝ) * ((m : ℝ) ^ s) * (N : ℝ) →
      64 * ((32 * (8 * m) ^ 2 : ℕ) : ℝ) ^ 2 *
        ((X : ℝ) + 4 * (A : ℝ) * (2 + Real.log (N : ℝ))) * Real.log (X : ℝ) <
        (N : ℝ) * (X : ℝ)) := by
  have hW_pos : 0 < W := by linarith
  have hlogW_pos : 0 < Real.log W := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hA_rpos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
  have hQ0_rpos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ0_pos
  set S_sc : ℝ := W * Real.log (Real.log W) / Real.log W
  set E : ℝ := W / (m : ℝ)
  have hW_div_logW : Real.log W ≤ W / Real.log W := by
    have hs := log_le_sqrt_self_130 hW_pos
    rw [le_div_iff₀ hlogW_pos]
    have hsq : Real.sqrt W * Real.sqrt W = W := Real.mul_self_sqrt hW_pos.le
    nlinarith [Real.sqrt_nonneg W]
  have hS_ge_10logW : 10 * Real.log W ≤ S_sc := by
    dsimp only [S_sc]
    have h1 : 10 * (W / Real.log W) ≤ W * Real.log (Real.log W) / Real.log W := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hlogW_pos]
      nlinarith only [hW_pos, hlog2W]
    nlinarith only [h1, hW_div_logW]
  have hE_le : E ≤ 3 * (W / Real.log W) := by
    dsimp only [E]
    rw [div_le_iff₀ hm_pos]
    have h1 : 3 * (W / Real.log W) * (Real.log W / 3) = W := by field_simp [hlogW_pos.ne']
    have h2 : 3 * (W / Real.log W) * (Real.log W / 3) ≤ 3 * (W / Real.log W) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hm_lo (by positivity)
    linarith only [h1, h2]
  have h3E_le_S : 3 * E ≤ S_sc := by
    dsimp only [S_sc]
    have h1 : 10 * (W / Real.log W) ≤ W * Real.log (Real.log W) / Real.log W := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hlogW_pos]
      nlinarith only [hW_pos, hlog2W]
    linarith only [hE_le, h1, hW_pos, hlogW_pos, hW_div_logW]
  have hlogA_ge_div : Real.log (H / (2 * W)) ≤ Real.log (A : ℝ) :=
    Real.log_le_log (div_pos (by linarith) (by positivity)) hA_lo
  have hlogA_ge_S : 36000 * S_sc ≤ Real.log (A : ℝ) := le_trans hlog_div_ge hlogA_ge_div
  have hlogH_le_2logA : Real.log H ≤ 2 * Real.log (A : ℝ) := by linarith
  -- Lower bound `6000 * E ≤ G`!
  have hG_ge : 6000 * E ≤ G := by
    have hE_nn : 0 ≤ E := by positivity
    rw [hG_eq, le_min_iff]
    constructor
    · linarith only [h3E_le_S, hlogA_ge_S, hE_nn]
    · have hm_20000_r : (20000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_20000
      have hmE : (m : ℝ) * E = W := mul_div_cancel₀ W hm_pos.ne'
      nlinarith only [hm_20000_r, hmE, hE_nn, hQ0_lo]
  -- Bounds on `M_ρ`!
  have hG_pos : 0 < G := by
    have hE_pos : 0 < E := by positivity
    linarith only [hE_pos, hG_ge]
  have hQ0_exp_ge : 4 ≤ (Q₀ : ℝ) * Real.exp (-G) := by
    have hG_le_Q : G ≤ Real.log (Q₀ : ℝ) / 2 := by rw [hG_eq]; exact min_le_right _ _
    have h1 : Real.exp (W / 2) ≤ (Q₀ : ℝ) * Real.exp (-G) := by
      rw [← Real.exp_log hQ0_rpos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hG_le_Q, hQ0_lo])
    linarith [Real.add_one_le_exp (W / 2)]
  have hMρ_pos : 1 ≤ M_ρ := by
    rw [hMρ_eq]; exact Nat.le_floor (by norm_num; linarith only [hQ0_exp_ge])
  have hMρ_ub : (M_ρ : ℝ) ≤ (Q₀ : ℝ) * Real.exp (-G) := by
    rw [hMρ_eq]; exact Nat.floor_le (by positivity)
  have hMρ_lb : (Q₀ : ℝ) * Real.exp (-G) / 2 ≤ (M_ρ : ℝ) := by
    have hlt : (Q₀ : ℝ) * Real.exp (-G) < (M_ρ : ℝ) + 1 := by
      rw [hMρ_eq]; exact Nat.lt_floor_add_one _
    linarith
  have hMρ_lt : M_ρ < Q₀ := by
    have hexp_lt1 : Real.exp (-G) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hlt_r : (M_ρ : ℝ) < (Q₀ : ℝ) :=
      lt_of_le_of_lt hMρ_ub (mul_lt_of_lt_one_right hQ0_rpos hexp_lt1)
    exact_mod_cast hlt_r
  -- Sixfold `Real.sqrt` scale `v = A ^ (1/64)`!
  let a1 := Real.sqrt (A : ℝ)
  let a2 := Real.sqrt a1
  let a3 := Real.sqrt a2
  let a4 := Real.sqrt a3
  let a5 := Real.sqrt a4
  let v := Real.sqrt a5
  have ha1_pos : 0 < a1 := Real.sqrt_pos.mpr hA_rpos
  have ha2_pos : 0 < a2 := Real.sqrt_pos.mpr ha1_pos
  have ha3_pos : 0 < a3 := Real.sqrt_pos.mpr ha2_pos
  have ha4_pos : 0 < a4 := Real.sqrt_pos.mpr ha3_pos
  have ha5_pos : 0 < a5 := Real.sqrt_pos.mpr ha4_pos
  have hv_pos : 0 < v := Real.sqrt_pos.mpr ha5_pos
  have hv16 : v ^ 16 = a2 := by
    calc v ^ 16 = ((((v ^ 2) ^ 2) ^ 2) ^ 2) := by ring
      _ = a2 := by
        rw [Real.sq_sqrt ha5_pos.le, Real.sq_sqrt ha4_pos.le,
            Real.sq_sqrt ha3_pos.le, Real.sq_sqrt ha2_pos.le]
  have hv32 : v ^ 32 = a1 := by
    calc v ^ 32 = (v ^ 16) ^ 2 := by ring
      _ = a1 := by rw [hv16, Real.sq_sqrt ha1_pos.le]
  have hlog_v : Real.log v = Real.log (A : ℝ) / 64 := by
    dsimp only [v, a5, a4, a3, a2, a1]
    rw [Real.log_sqrt ha5_pos.le, Real.log_sqrt ha4_pos.le, Real.log_sqrt ha3_pos.le,
        Real.log_sqrt ha2_pos.le, Real.log_sqrt ha1_pos.le, Real.log_sqrt hA_rpos.le]
    ring
  have hlog_v_ge : 5000 * Real.log W ≤ Real.log v := by linarith
  have hv_ge : 1000 ≤ v := by
    have h1 : 1000 ≤ Real.log v := by linarith
    have h2 : Real.exp 1000 ≤ v := by
      rw [← Real.exp_log hv_pos]; exact Real.exp_le_exp.mpr h1
    linarith [Real.add_one_le_exp 1000]
  have hW4_le_v : W ^ 4 ≤ v := by
    have h1 : Real.log (W ^ 4) ≤ Real.log v := by rw [Real.log_pow]; push_cast; linarith
    rw [← Real.exp_log (pow_pos hW_pos 4), ← Real.exp_log hv_pos]
    exact Real.exp_le_exp.mpr h1
  have hW_le_v : W ≤ v :=
    le_trans (le_self_pow₀ (by linarith only [hW_100] : 1 ≤ W) (by omega : 4 ≠ 0)) hW4_le_v
  have hlogA_le_32v : Real.log (A : ℝ) ≤ 32 * v := by
    have h1 := log_le_half_self_130 hv_pos
    linarith only [h1, hlog_v]
  -- Bounds on `J`!
  set M_f : ℕ := 32 * (8 * m) ^ 2
  have h2Mf_le_W : 2 * (M_f : ℝ) ≤ W := by
    have hMf_eq : 2 * (M_f : ℝ) = 4096 * (m : ℝ) ^ 2 := by dsimp only [M_f]; push_cast; ring
    linarith only [hMf_eq, h4096_bd]
  have h2Mf_pos : (0 : ℝ) < 2 * (M_f : ℝ) := by
    dsimp only [M_f]; exact_mod_cast (by positivity : 0 < 2 * (32 * (8 * m) ^ 2))
  have hJ_quot_ge : v ^ 31 ≤ a1 / (2 * (M_f : ℝ)) := by
    rw [le_div_iff₀ h2Mf_pos, ← hv32]
    have h2Mf_le_v : 2 * (M_f : ℝ) ≤ v := le_trans h2Mf_le_W hW_le_v
    calc v ^ 31 * (2 * (M_f : ℝ)) ≤ v ^ 31 * v :=
          mul_le_mul_of_nonneg_left h2Mf_le_v (by positivity)
      _ = v ^ 32 := by ring
  have hv31_ge4 : 4 ≤ v ^ 31 := by
    have hv1 : 1 ≤ v := by linarith only [hv_ge]
    have hv_le31 : v ≤ v ^ 31 := le_self_pow₀ hv1 (by omega)
    linarith only [hv_ge, hv_le31]
  have hJ_pos : 1 ≤ J := by
    rw [hJ_eq]; exact Nat.le_floor (by norm_num; linarith only [hv31_ge4, hJ_quot_ge])
  have hJ_ub : (J : ℝ) ≤ a1 / (2 * (M_f : ℝ)) := by
    rw [hJ_eq]; exact Nat.floor_le (by positivity)
  have hJ_lb : v ^ 31 / 2 ≤ (J : ℝ) := by
    have hlt : a1 / (2 * (M_f : ℝ)) < (J : ℝ) + 1 := by
      rw [hJ_eq]; exact Nat.lt_floor_add_one _
    linarith only [hv31_ge4, hJ_quot_ge, hlt]
  have h2MfJ_lt_A : 2 * M_f * J < A := by
    have h1 : 2 * (M_f : ℝ) * (J : ℝ) ≤ a1 := by
      have hmul := (le_div_iff₀ h2Mf_pos).mp hJ_ub
      linarith only [hmul]
    have ha1_lt_A : a1 < (A : ℝ) := by
      have ha1_ge2 : 2 ≤ a1 := by
        rw [← hv32]
        have hv1 : 1 ≤ v := by linarith only [hv_ge]
        have hv_le32 : v ≤ v ^ 32 := le_self_pow₀ hv1 (by omega : 32 ≠ 0)
        linarith only [hv_ge, hv_le32]
      have hsq : a1 * a1 = (A : ℝ) := Real.mul_self_sqrt hA_rpos.le
      have h2a1 : a1 < a1 * a1 := lt_mul_of_one_lt_left ha1_pos (by linarith only [ha1_ge2])
      linarith only [h2a1, hsq]
    have hlt_r : ((2 * M_f * J : ℕ) : ℝ) < (A : ℝ) := by
      push_cast; linarith only [h1, ha1_lt_A]
    exact_mod_cast hlt_r
  have h16mJ_le_A : 16 * m * J ≤ A := by
    have h16_le : 16 * m ≤ 2 * M_f := by
      dsimp only [M_f]; nlinarith only [hm_20000]
    exact le_trans (Nat.mul_le_mul_right J h16_le) h2MfJ_lt_A.le
  -- Now prove the post-pigeonhole Fejér condition for any `N`!
  refine ⟨hG_ge, hMρ_pos, hMρ_lt, hMρ_ub, hJ_pos, h2MfJ_lt_A, h16mJ_le_A, ?_⟩
  intro N hN_1 hN_J hN_pig
  have hms_le_v : (m : ℝ) ^ s ≤ v := by
    have hlog_ms : Real.log ((m : ℝ) ^ s) ≤ Real.log v := by
      rw [Real.log_pow]
      have hlogm_le : Real.log (m : ℝ) ≤ Real.log (Real.log W) :=
        Real.log_le_log hm_pos (by linarith only [hm_hi, hlogW])
      have hlogm_nn : 0 ≤ Real.log (m : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      have h1 : (s : ℝ) * Real.log (m : ℝ) ≤ (4 * W / Real.log W) * Real.log (Real.log W) :=
        mul_le_mul hs_ub hlogm_le hlogm_nn (by positivity)
      have h2 : (4 * W / Real.log W) * Real.log (Real.log W) = 4 * S_sc := by
        dsimp only [S_sc]; ring
      linarith only [h1, h2, hlogA_ge_S, hlog_v, hlogW_pos, hS_ge_10logW]
    rw [← Real.exp_log (pow_pos hm_pos s), ← Real.exp_log hv_pos]
    exact Real.exp_le_exp.mpr hlog_ms
  have hexp_negG_lb : (v ^ 16)⁻¹ ≤ Real.exp (-G) := by
    have hG_le_A : G ≤ 16 * Real.log v := by
      have h1 : G ≤ Real.log (A : ℝ) / 4 := by rw [hG_eq]; exact min_le_left _ _
      linarith only [h1, hlog_v]
    have h1 : Real.exp (-(16 * Real.log v)) ≤ Real.exp (-G) :=
      Real.exp_le_exp.mpr (by linarith only [hG_le_A])
    have h2 : Real.exp (-(16 * Real.log v)) = (v ^ 16)⁻¹ := by
      have hv16_log : 16 * Real.log v = Real.log (v ^ 16) := by rw [Real.log_pow]; norm_num
      rw [Real.exp_neg, hv16_log, Real.exp_log (pow_pos hv_pos 16)]
    rwa [h2] at h1
  have hN_lb : v ^ 14 / 4 ≤ (N : ℝ) := by
    have hMρ_v : (Q₀ : ℝ) / (2 * v ^ 16) ≤ (M_ρ : ℝ) := by
      have h1 : (Q₀ : ℝ) * (v ^ 16)⁻¹ / 2 ≤ (Q₀ : ℝ) * Real.exp (-G) / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hexp_negG_lb hQ0_rpos.le
        linarith only [hmul]
      have h2 : (Q₀ : ℝ) / (2 * v ^ 16) = (Q₀ : ℝ) * (v ^ 16)⁻¹ / 2 := by ring
      linarith only [h1, h2, hMρ_lb]
    have hJM_lb : (v ^ 31 / 2) * ((Q₀ : ℝ) / (2 * v ^ 16)) ≤ (J : ℝ) * (M_ρ : ℝ) :=
      mul_le_mul hJ_lb hMρ_v (by positivity) (by positivity)
    have hpig_ub : (Q₀ : ℝ) * ((m : ℝ) ^ s) * (N : ℝ) ≤ (Q₀ : ℝ) * v * (N : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hms_le_v hQ0_rpos.le) (Nat.cast_nonneg N)
    have hcomb : (v ^ 31 / 2) * ((Q₀ : ℝ) / (2 * v ^ 16)) ≤ (Q₀ : ℝ) * v * (N : ℝ) :=
      le_trans hJM_lb (le_trans hN_pig hpig_ub)
    have hlhs_eq : (v ^ 31 / 2) * ((Q₀ : ℝ) / (2 * v ^ 16)) = (Q₀ : ℝ) * v * (v ^ 14 / 4) := by
      field_simp [hv_pos.ne']; ring
    rw [hlhs_eq] at hcomb
    exact le_of_mul_le_mul_left hcomb (by positivity)
  -- Upper bound every factor on the LHS of `hN_big` in powers of `v`!
  have h64M_v : 64 * ((M_f : ℕ) : ℝ) ^ 2 ≤ v := by
    have hW2_le_W4 : W ^ 2 ≤ W ^ 4 := by
      have hW2_ge1 : 1 ≤ W ^ 2 := one_le_pow₀ (by linarith only [hW_100])
      have : W ^ 4 = W ^ 2 * W ^ 2 := by ring
      nlinarith only [hW2_ge1, this]
    exact le_trans h64M_bd (le_trans hW2_le_W4 hW4_le_v)
  have h4A_X : 4 * (A : ℝ) ≤ v * (X : ℝ) := by
    have hHX : H ≤ 8 * W * (X : ℝ) := by
      have hmul := (div_le_iff₀ (show (0 : ℝ) < 8 * W by positivity)).mp hX_lo
      linarith only [hmul]
    have h4A_96 : 4 * (A : ℝ) ≤ 96 * W * (X : ℝ) := by linarith only [hA_hi, hHX]
    have h96W_v : 96 * W ≤ v := by
      have h100_W3 : 96 ≤ W ^ 3 := by
        have : (100 : ℝ) ^ 3 ≤ W ^ 3 := pow_le_pow_left₀ (by norm_num) hW_100 3
        linarith only [this]
      have hW4_eq : W ^ 4 = W ^ 3 * W := by ring
      have h96_W4 : 96 * W ≤ W ^ 4 := by nlinarith only [h100_W3, hW4_eq, hW_pos]
      linarith only [h96_W4, hW4_le_v]
    have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
    exact le_trans h4A_96 (mul_le_mul_of_nonneg_right h96W_v hX_nn)
  have hlogN_v2 : 2 + Real.log (N : ℝ) ≤ v ^ 2 := by
    have hN_le_A : (N : ℝ) ≤ (A : ℝ) := by
      have hJA : J ≤ A := le_trans (Nat.le_mul_of_pos_left J (by positivity : 0 < 16 * m)) h16mJ_le_A
      exact_mod_cast le_trans hN_J hJA
    have hlogN_A : Real.log (N : ℝ) ≤ Real.log (A : ℝ) :=
      Real.log_le_log (by exact_mod_cast hN_1) hN_le_A
    have hv2_bd : 2 + 32 * v ≤ v ^ 2 := by nlinarith only [hv_ge]
    linarith only [hlogN_A, hlogA_le_32v, hv2_bd]
  have hlogX_v2 : Real.log (X : ℝ) ≤ v ^ 2 := by
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogX_H : Real.log (X : ℝ) ≤ Real.log H := Real.log_le_log hX_pos hX_hi
    have hv2_bd : 64 * v ≤ v ^ 2 := by nlinarith only [hv_ge]
    linarith only [hlogX_H, hlogH_le_2logA, hlogA_le_32v, hv2_bd]
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hlogN_nn : 0 ≤ 2 + Real.log (N : ℝ) := by
    have h0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN_1)
    linarith only [h0]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hmid_le : (X : ℝ) + 4 * (A : ℝ) * (2 + Real.log (N : ℝ)) ≤ (1 + v ^ 3) * (X : ℝ) := by
    have h1 : 4 * (A : ℝ) * (2 + Real.log (N : ℝ)) ≤ (v * (X : ℝ)) * v ^ 2 :=
      mul_le_mul h4A_X hlogN_v2 hlogN_nn (by positivity)
    have h2 : (v * (X : ℝ)) * v ^ 2 = v ^ 3 * (X : ℝ) := by ring
    linarith only [h1, h2]
  have hlhs_le : 64 * ((M_f : ℕ) : ℝ) ^ 2 *
      ((X : ℝ) + 4 * (A : ℝ) * (2 + Real.log (N : ℝ))) * Real.log (X : ℝ) ≤
      (v * (1 + v ^ 3) * v ^ 2) * (X : ℝ) := by
    have hp1 : 64 * ((M_f : ℕ) : ℝ) ^ 2 * ((X : ℝ) + 4 * (A : ℝ) * (2 + Real.log (N : ℝ))) ≤
        v * ((1 + v ^ 3) * (X : ℝ)) :=
      mul_le_mul h64M_v hmid_le (by positivity) hv_pos.le
    have hp2 : (64 * ((M_f : ℕ) : ℝ) ^ 2 * ((X : ℝ) + 4 * (A : ℝ) * (2 + Real.log (N : ℝ)))) *
        Real.log (X : ℝ) ≤ (v * ((1 + v ^ 3) * (X : ℝ))) * v ^ 2 :=
      mul_le_mul hp1 hlogX_v2 hlogX_nn (by positivity)
    have hrew : (v * ((1 + v ^ 3) * (X : ℝ))) * v ^ 2 = (v * (1 + v ^ 3) * v ^ 2) * (X : ℝ) := by ring
    linarith only [hp2, hrew]
  have hv6_lt_v14 : v * (1 + v ^ 3) * v ^ 2 < v ^ 14 / 4 := by
    have hv6_ub : v * (1 + v ^ 3) * v ^ 2 ≤ 2 * v ^ 6 := by
      have hv1 : 1 ≤ v ^ 3 := one_le_pow₀ (by linarith only [hv_ge])
      have hv3_pos : 0 < v ^ 3 := pow_pos hv_pos 3
      have hrew1 : v * (1 + v ^ 3) * v ^ 2 = v ^ 3 + v ^ 6 := by ring
      have hrew2 : v ^ 6 = v ^ 3 * v ^ 3 := by ring
      nlinarith only [hv1, hv3_pos, hrew1, hrew2]
    have hv7_lb : 8 * v ^ 6 < v ^ 7 := by
      have hv6_pos : 0 < v ^ 6 := pow_pos hv_pos 6
      have hvv : v ^ 7 = v * v ^ 6 := by ring
      nlinarith only [hv_ge, hv6_pos, hvv]
    have hv7_14 : v ^ 7 ≤ v ^ 14 :=
      le_trans (by norm_num) (show 1 * v ^ 7 ≤ v ^ 14 by
        have hv7_ge1 : 1 ≤ v ^ 7 := one_le_pow₀ (by linarith only [hv_ge])
        have hv7_nn : 0 ≤ v ^ 7 := (pow_pos hv_pos 7).le
        have h14 : v ^ 14 = v ^ 7 * v ^ 7 := by ring
        rw [h14]; exact mul_le_mul_of_nonneg_right hv7_ge1 hv7_nn)
    linarith only [hv6_ub, hv7_lb, hv7_14]
  calc 64 * ((M_f : ℕ) : ℝ) ^ 2 *
        ((X : ℝ) + 4 * (A : ℝ) * (2 + Real.log (N : ℝ))) * Real.log (X : ℝ)
      ≤ (v * (1 + v ^ 3) * v ^ 2) * (X : ℝ) := hlhs_le
    _ < (v ^ 14 / 4) * (X : ℝ) := mul_lt_mul_of_pos_right hv6_lt_v14 hX_pos
    _ ≤ (N : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right hN_lb hX_pos.le

/-- 정렬된 서로소 양의 정수 `1 ≤ a ≤ b`, `a + b = c`에 대한 단일-$\log_3 R$ 상계:
    `W = max (log rad(abc)) (exp 40000)`에 대하여
    `log c ≤ exp (40000 * W * log(log W) / log W)`가 무조건 성립한다! -/
private lemma single_log3_ordered_bound {a b c : ℕ}
    (ha : 1 ≤ a) (hb : a ≤ b) (hcop : a.Coprime b) (habc : a + b = c) :
    let W₀ : ℝ := Real.exp 40000
    let W : ℝ := max (Real.log (rad130 (a * b * c) : ℝ)) W₀
    Real.log (c : ℝ) ≤ Real.exp (40000 * (W * Real.log (Real.log W) / Real.log W)) := by
  classical
  intro W₀ W
  by_contra hgt; push Not at hgt
  have hW_ge_W0 : Real.exp 40000 ≤ W := le_max_right _ _
  have hW_rad : Real.log (rad130 (a * b * c) : ℝ) ≤ W := le_max_left _ _
  let m : ℕ := ⌊Real.log W / 2⌋₊
  obtain ⟨hW_pos, hW_100, hlogW, hlog2W, hm_20000, hm_hi, hm_lo, h2m_bd, h4096_bd, h64M_bd⟩ :=
    w_growth_estimates_130 hW_ge_W0 rfl
  let d : ℕ := ⌊Real.log (c : ℝ) / (2 * W)⌋₊
  let X : ℕ := d / 2
  obtain ⟨hH_10, hd_108, hX_106, hd_lo, hd_hi, hX_lo, hX_hi, hlog_div_ge, hlogH_le_2⟩ :=
    d_and_X_scale_130 hW_100 hlogW hlog2W hgt rfl rfl
  have hb1 : 1 ≤ b := le_trans ha hb
  have hc2 : 2 ≤ c := by omega
  have hab_cop_c : (a * b).Coprime c := by
    have ha_c : a.Coprime c := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      rw [← hcop.gcd_eq_one]
      refine Nat.dvd_gcd (Nat.gcd_dvd_left a c) ?_
      have h1 : a.gcd c ∣ a := Nat.gcd_dvd_left a c
      have h2 : a.gcd c ∣ a + b := habc ▸ Nat.gcd_dvd_right a c
      exact (Nat.dvd_add_right h1).mp h2
    have hb_c : b.Coprime c := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      rw [← hcop.symm.gcd_eq_one]
      refine Nat.dvd_gcd (Nat.gcd_dvd_left b c) ?_
      have h1 : b.gcd c ∣ b := Nat.gcd_dvd_left b c
      have h2 : b.gcd c ∣ b + a := (add_comm a b ▸ habc) ▸ Nat.gcd_dvd_right b c
      exact (Nat.dvd_add_right h1).mp h2
    exact ha_c.mul_left hb_c
  -- Step 1: Extract composite modulus `Q₀` with `Q₀ ^ d ∣ c` and `W ≤ log Q₀ ≤ 3 W`!
  obtain ⟨Q₀, hQ0_pos, hQ0_dvd, hcop_Q0, hQ0_lo, hQ0_hi⟩ :=
    composite_modulus_Q0_bounds hc2 (by omega : 2 ≤ d) hab_cop_c hW_rad hd_lo hd_hi
  -- Step 2: Prime factorization of `-a / b = -∏ α_k ^ e_k` and `ω(ab) ≤ 4 W / log W`!
  obtain ⟨α, e_vec, A, hα_prime, hα_dvd, hA_pos, _hA_ge_abs, hA_lo, hA_hi,
      hprod_rad, hprod_a, hprod_b, hprod_ab, hz_rat⟩ :=
    ab_factorization_setup ha hb hcop habc hH_10 hW_rad (by linarith : 1 ≤ W)
  let s : ℕ := (a * b).primeFactors.card
  have hs_ub : (s : ℝ) ≤ 4 * W / Real.log W := by
    have hrad_ab : Real.log (rad130 (a * b) : ℝ) ≤ W := by
      have hdvd_rad : rad130 (a * b) ≤ rad130 (a * b * c) :=
        Nat.le_of_dvd (rad130_pos _)
          (rad130_dvd_of_dvd (by positivity) (dvd_mul_right (a * b) c))
      exact le_trans (Real.log_le_log (by exact_mod_cast rad130_pos _) (by exact_mod_cast hdvd_rad)) hW_rad
    exact card_primeFactors_le_four_W_div_logW hrad_ab hW_100
  have hα_cop_Q0 : ∀ k : Fin s, Nat.Coprime (α k) Q₀ :=
    fun k => hcop_Q0.coprime_dvd_left (hα_dvd k)
  -- Step 3: Pigeonhole fiber extraction and Fejér equidistribution prime `q`!
  let G : ℝ := min (Real.log (A : ℝ) / 4) (Real.log (Q₀ : ℝ) / 2)
  let M_ρ : ℕ := ⌊(Q₀ : ℝ) * Real.exp (-G)⌋₊
  let J : ℕ := ⌊Real.sqrt (A : ℝ) / (2 * ((32 * (8 * m) ^ 2 : ℕ) : ℝ))⌋₊
  obtain ⟨hG_ge, hMρ_pos, hMρ_lt, hMρ_ub, hJ_pos, h2MfJ_lt_A, h16mJ_le_A, hfejer_imply⟩ :=
    pigeonhole_and_fejer_bounds_130 hW_100 hlogW hlog2W hm_20000 hm_hi hm_lo h4096_bd h64M_bd
      hX_106 hX_lo hX_hi hlog_div_ge hlogH_le_2 hH_10 hQ0_pos hQ0_lo hA_pos hA_lo hA_hi
      hs_ub rfl rfl rfl
  let f_vec : ℕ → Fin s → ℤ := fun j k => ⌊(j : ℝ) * (e_vec k : ℝ) / (A : ℝ) + 1 / 2⌋
  let num_j : ℕ → ℕ := fun j => ∏ k : Fin s, (α k) ^ (f_vec j k).toNat
  let den_j : ℕ → ℕ := fun j => ∏ k : Fin s, (α k) ^ (-f_vec j k).toNat
  obtain ⟨H_set, ρ_of, hH_ne, hH_sub, hρ_sub, hH_pig, hH_box, hH_cong⟩ :=
    exists_pigeonhole_Q_unit_fiber (by omega : 1 ≤ m) hJ_pos hMρ_pos hMρ_lt α hα_cop_Q0 e_vec hA_pos
  have hH_card_pos : 1 ≤ H_set.card := Finset.card_pos.mpr hH_ne
  have hH_card_le_J : H_set.card ≤ J := by
    have hsub_Icc : H_set ⊆ Finset.Icc 1 J := fun j hj => Finset.mem_Icc.mpr (hH_sub j hj)
    have hcard_le := Finset.card_le_card hsub_Icc
    simpa [Nat.card_Icc] using hcard_le
  have hN_big := hfejer_imply H_set.card hH_card_pos hH_card_le_J hH_pig
  obtain ⟨q, hq_mem, hq_hit⟩ :=
    exists_prime_hit_all_buckets_130 (by omega : 2 ≤ 8 * m) hA_pos hX_106 H_set hH_ne hH_sub
      h2MfJ_lt_A hN_big
  rcases Finset.mem_filter.mp hq_mem with ⟨hq_Icc, hq_prime⟩
  rcases Finset.mem_Icc.mp hq_Icc with ⟨hq_lo, hq_hi⟩
  have hq2 : 2 ≤ q := hq_prime.two_le
  have h32q_ge_d1 : d + 1 ≤ 32 * q := by omega
  have hq_le_d : q ≤ d := by omega
  -- Step 4: Convert arc buckets to slab direction vectors `(j_star, j_sel, v)`!
  obtain ⟨j_star, j_sel, v, hj_star_mem, hj_sel_mem, hv_mod, hv_bound, hv_approx⟩ :=
    arc_buckets_to_slab_vectors (by omega : 2 ≤ m) hq2 hA_pos h16mJ_le_A H_set hH_sub hq_hit
  -- Step 5: GCD normalization `g = gcd(ρ_of j_star, Q₀)`, `Q = Q₀ / g`, `ρ_star = ρ_of j_star / g`!
  let g : ℕ := Nat.gcd (ρ_of j_star) Q₀
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right _ hQ0_pos
  have hg_dvd_Q0 : g ∣ Q₀ := Nat.gcd_dvd_right _ _
  have hg_dvd_ρs : g ∣ ρ_of j_star := Nat.gcd_dvd_left _ _
  let Q : ℕ := Q₀ / g
  let ρ_star : ℕ := ρ_of j_star / g
  let ρ : Fin m → ℕ := fun i => ρ_of (j_sel i) / g
  have hgQ_eq : g * Q = Q₀ := Nat.mul_div_cancel' hg_dvd_Q0
  have hgρs_eq : g * ρ_star = ρ_of j_star := Nat.mul_div_cancel' hg_dvd_ρs
  have hQ_dvd_Q0 : Q ∣ Q₀ := ⟨g, by rw [mul_comm]; exact hgQ_eq.symm⟩
  have hρ_star_cop : Nat.Coprime ρ_star Q :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hρ_star_pos : 1 ≤ ρ_star := by
    have h1 := (hρ_sub j_star hj_star_mem).1
    rcases Nat.eq_zero_or_pos ρ_star with h0 | hpos
    · rw [h0, mul_zero] at hgρs_eq
      linarith only [h1, hgρs_eq]
    · exact hpos
  have hnum_cop_Q0 : ∀ j : ℕ, Nat.Coprime (num_j j) Q₀ :=
    fun j => Nat.Coprime.prod_left fun k _ => (hα_cop_Q0 k).pow_left _
  have hden_cop_Q0 : ∀ j : ℕ, Nat.Coprime (den_j j) Q₀ :=
    fun j => Nat.Coprime.prod_left fun k _ => (hα_cop_Q0 k).pow_left _
  have hg_dvd_ρi : ∀ i : Fin m, g ∣ ρ_of (j_sel i) := by
    intro i
    have hcong_i := hH_cong (j_sel i) (hj_sel_mem i) j_star hj_star_mem
    have hg_z_Q0 : (g : ℤ) ∣ (Q₀ : ℤ) := Int.ofNat_dvd.mpr hg_dvd_Q0
    have hg_z_diff : (g : ℤ) ∣ ((ρ_of (j_sel i) * num_j (j_sel i) * den_j j_star : ℕ) : ℤ) -
        ((ρ_of j_star * num_j j_star * den_j (j_sel i) : ℕ) : ℤ) := dvd_trans hg_z_Q0 hcong_i
    have hg_z_2 : (g : ℤ) ∣ ((ρ_of j_star * num_j j_star * den_j (j_sel i) : ℕ) : ℤ) := by
      refine Int.ofNat_dvd.mpr ?_
      rw [mul_assoc]
      exact dvd_mul_of_dvd_left hg_dvd_ρs _
    have hg_z_1 : (g : ℤ) ∣ ((ρ_of (j_sel i) * num_j (j_sel i) * den_j j_star : ℕ) : ℤ) := by
      have := dvd_add hg_z_diff hg_z_2
      rwa [sub_add_cancel] at this
    have hg_nat_1 : g ∣ ρ_of (j_sel i) * (num_j (j_sel i) * den_j j_star) := by
      rw [← mul_assoc]; exact Int.ofNat_dvd.mp hg_z_1
    have hcop_g : g.Coprime (num_j (j_sel i) * den_j j_star) :=
      ((hnum_cop_Q0 (j_sel i)).coprime_dvd_right hg_dvd_Q0).symm.mul_right
        ((hden_cop_Q0 j_star).coprime_dvd_right hg_dvd_Q0).symm
    exact hcop_g.dvd_of_dvd_mul_right hg_nat_1
  have hgρi_eq : ∀ i : Fin m, g * ρ i = ρ_of (j_sel i) :=
    fun i => Nat.mul_div_cancel' (hg_dvd_ρi i)
  have hρ_pos : ∀ i : Fin m, 1 ≤ ρ i := by
    intro i
    have h1 := (hρ_sub (j_sel i) (hj_sel_mem i)).1
    have heq := hgρi_eq i
    rcases Nat.eq_zero_or_pos (ρ i) with h0 | hpos
    · rw [h0, mul_zero] at heq
      linarith only [h1, heq]
    · exact hpos
  -- Bounds on `Q` and `t := log Q - G`!
  have hg_rpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hQ_expG : Real.exp G ≤ (Q : ℝ) := by
    have hg_le_Mρ : (g : ℝ) ≤ (M_ρ : ℝ) := by
      have h1 : g ≤ ρ_of j_star := Nat.le_of_dvd (hρ_sub j_star hj_star_mem).1 hg_dvd_ρs
      have h2 := (hρ_sub j_star hj_star_mem).2
      exact_mod_cast le_trans h1 h2
    have h1 : (g : ℝ) ≤ (g : ℝ) * (Q : ℝ) * Real.exp (-G) := by
      have hgQ_r : (g : ℝ) * (Q : ℝ) = (Q₀ : ℝ) := by exact_mod_cast hgQ_eq
      rw [hgQ_r]; exact le_trans hg_le_Mρ hMρ_ub
    have h2 : (g : ℝ) * Real.exp G ≤ (g : ℝ) * (Q : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos G).le
      rw [mul_assoc _ (Real.exp (-G)), ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
      exact hmul
    exact le_of_mul_le_mul_left h2 hg_rpos
  have hQ_ge2 : 2 ≤ Q := by
    have hE_pos : 0 < W / (m : ℝ) := div_pos hW_pos (by exact_mod_cast (by omega : 0 < m))
    have hG_ge1 : 1 ≤ G := by
      have hm_le_W : (m : ℝ) ≤ W := by linarith [log_le_half_self_130 hW_pos]
      have hE_ge1 : 1 ≤ W / (m : ℝ) := (one_le_div (by exact_mod_cast (by omega : 0 < m))).mpr hm_le_W
      linarith
    have h2_le_Q : (2 : ℝ) ≤ (Q : ℝ) :=
      le_trans (by linarith [Real.add_one_le_exp G]) hQ_expG
    exact_mod_cast h2_le_Q
  have hQ_rpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hG_le_logQ : G ≤ Real.log (Q : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos G) hQ_expG
    rwa [Real.log_exp] at h1
  let t : ℝ := Real.log (Q : ℝ) - G
  have ht_nn : 0 ≤ t := sub_nonneg.mpr hG_le_logQ
  have ht_ub : t ≤ 3 * W := by
    have hQ_le_Q0 : (Q : ℝ) ≤ (Q₀ : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hQ0_pos hQ_dvd_Q0
    have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log (Q₀ : ℝ) := Real.log_le_log hQ_rpos hQ_le_Q0
    have hG_nn : 0 ≤ G := by
      have : 0 ≤ W / (m : ℝ) := div_nonneg hW_pos.le (Nat.cast_nonneg m)
      linarith
    dsimp only [t]; linarith
  have hexp_t_eq : Real.exp t = (Q₀ : ℝ) * Real.exp (-G) / (g : ℝ) := by
    dsimp only [t]
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hQ_rpos]
    have hgQ_r : (g : ℝ) * (Q : ℝ) = (Q₀ : ℝ) := by exact_mod_cast hgQ_eq
    field_simp [hg_rpos.ne']
    rw [← hgQ_r]; ring
  have hρ_star_le : (ρ_star : ℝ) ≤ Real.exp t := by
    rw [hexp_t_eq, le_div_iff₀ hg_rpos]
    have h1 : (ρ_star : ℝ) * (g : ℝ) = (ρ_of j_star : ℝ) := by
      rw [mul_comm]; exact_mod_cast hgρs_eq
    rw [h1]
    exact le_trans (by exact_mod_cast (hρ_sub j_star hj_star_mem).2) hMρ_ub
  have hρ_le : ∀ i : Fin m, (ρ i : ℝ) ≤ Real.exp t := by
    intro i
    rw [hexp_t_eq, le_div_iff₀ hg_rpos]
    have h1 : (ρ i : ℝ) * (g : ℝ) = (ρ_of (j_sel i) : ℝ) := by
      rw [mul_comm]; exact_mod_cast hgρi_eq i
    rw [h1]
    exact le_trans (by exact_mod_cast (hρ_sub (j_sel i) (hj_sel_mem i)).2) hMρ_ub
  -- Step 6: Set up `z, w, z_num, z_den, w_num, w_den, f_num` and invoke Theorem 130.5!
  let z : ℚ := -(a : ℚ) / (b : ℚ)
  have hb_qne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz0 : z ≠ 0 := div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))) hb_qne
  have hz1 : z ≠ 1 := by
    intro h1
    have ha_pos_q : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
    have hb_pos_q : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb1
    have hneg : z < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos ha_pos_q) hb_pos_q
    linarith
  have hQq_dvd_c : Q ^ q ∣ c :=
    dvd_trans (pow_dvd_pow_of_dvd hQ_dvd_Q0 q) (dvd_trans (Nat.pow_dvd_pow Q₀ hq_le_d) hQ0_dvd)
  let c_quot : ℕ := c / Q ^ q
  let z_num : ℤ := -(c_quot : ℤ)
  have hz_cop : Nat.Coprime b Q :=
    (hcop_Q0.coprime_dvd_left (dvd_mul_left b a)).coprime_dvd_right hQ_dvd_Q0
  have hz_cong : z - 1 = (z_num : ℚ) * (Q : ℚ) ^ q / (b : ℚ) := by
    have hc_eq : c_quot * Q ^ q = c := Nat.div_mul_cancel hQq_dvd_c
    have hc_q : (c_quot : ℚ) * (Q : ℚ) ^ q = (c : ℚ) := by exact_mod_cast hc_eq
    have habc_q : (a : ℚ) + (b : ℚ) = (c : ℚ) := by exact_mod_cast habc
    have hz_num_q : (z_num : ℚ) = -(c_quot : ℚ) := by dsimp only [z_num]; push_cast; rfl
    dsimp only [z]
    rw [hz_num_q]
    field_simp [hb_qne]
    linarith only [hc_q, habc_q]
  let g_vec : Fin m → Fin s → ℤ := fun i k => f_vec (j_sel i) k - f_vec j_star k
  let w : Fin m → ℚ := fun i => ∏ k : Fin s, ((α k : ℚ) ^ (g_vec i k))
  have hα_qne : ∀ k : Fin s, (α k : ℚ) ≠ 0 :=
    fun k => Nat.cast_ne_zero.mpr (hα_prime k).ne_zero
  have hw0 : ∀ i : Fin m, w i ≠ 0 :=
    fun i => Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hα_qne k)
  let w_num : Fin m → ℤ := fun i => ((num_j (j_sel i) * den_j j_star : ℕ) : ℤ)
  let w_den : Fin m → ℕ := fun i => den_j (j_sel i) * num_j j_star
  have hnum_pos : ∀ j : ℕ, 1 ≤ num_j j :=
    fun j => Finset.prod_pos fun k _ => pow_pos (hα_prime k).pos _
  have hden_pos : ∀ j : ℕ, 1 ≤ den_j j :=
    fun j => Finset.prod_pos fun k _ => pow_pos (hα_prime k).pos _
  have hw_den_pos : ∀ i : Fin m, 1 ≤ w_den i :=
    fun i => Nat.mul_pos (hden_pos _) (hnum_pos _)
  have hw_cop : ∀ i : Fin m, Nat.Coprime (w_den i) Q := fun i =>
    ((hden_cop_Q0 (j_sel i)).coprime_dvd_right hQ_dvd_Q0).mul_left
      ((hnum_cop_Q0 j_star).coprime_dvd_right hQ_dvd_Q0)
  have hnum_div_den : ∀ j : ℕ,
      (num_j j : ℚ) / (den_j j : ℚ) = ∏ k : Fin s, ((α k : ℚ) ^ (f_vec j k)) := by
    intro j
    dsimp only [num_j, den_j]
    push_cast
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hexp : f_vec j k = ((f_vec j k).toNat : ℤ) - ((-f_vec j k).toNat : ℤ) := by omega
    conv_rhs => rw [hexp, zpow_sub₀ (hα_qne k), zpow_natCast, zpow_natCast]
  have hw_eq : ∀ i : Fin m, w i = (w_num i : ℚ) / (w_den i : ℚ) := by
    intro i
    have h1 := hnum_div_den (j_sel i)
    have h2 := hnum_div_den j_star
    have hw_quot : w i = (∏ k : Fin s, ((α k : ℚ) ^ (f_vec (j_sel i) k))) /
        (∏ k : Fin s, ((α k : ℚ) ^ (f_vec j_star k))) := by
      dsimp only [w, g_vec]
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun k _ => zpow_sub₀ (hα_qne k) _ _
    rw [hw_quot, ← h1, ← h2]
    have hd1 : (den_j (j_sel i) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hden_pos (j_sel i); omega)
    have hn2 : (num_j j_star : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hnum_pos j_star; omega)
    have hd2 : (den_j j_star : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hden_pos j_star; omega)
    dsimp only [w_num, w_den]
    push_cast
    field_simp [hd1, hn2, hd2]
  let diff_i : Fin m → ℤ := fun i =>
    ((ρ i * num_j (j_sel i) * den_j j_star : ℕ) : ℤ) -
      ((ρ_star * num_j j_star * den_j (j_sel i) : ℕ) : ℤ)
  have hQ_dvd_diff : ∀ i : Fin m, (Q : ℤ) ∣ diff_i i := by
    intro i
    have hcong_i := hH_cong (j_sel i) (hj_sel_mem i) j_star hj_star_mem
    have hg_mul : (g : ℤ) * diff_i i =
        ((ρ_of (j_sel i) * num_j (j_sel i) * den_j j_star : ℕ) : ℤ) -
          ((ρ_of j_star * num_j j_star * den_j (j_sel i) : ℕ) : ℤ) := by
      have h1 : g * (ρ i * num_j (j_sel i) * den_j j_star) =
          ρ_of (j_sel i) * num_j (j_sel i) * den_j j_star := by
        rw [← mul_assoc, ← mul_assoc, hgρi_eq i]
      have h2 : g * (ρ_star * num_j j_star * den_j (j_sel i)) =
          ρ_of j_star * num_j j_star * den_j (j_sel i) := by
        rw [← mul_assoc, ← mul_assoc, hgρs_eq]
      dsimp only [diff_i]
      rw [mul_sub, ← Int.natCast_mul, ← Int.natCast_mul, h1, h2]
    have hgQ_z : (Q₀ : ℤ) = (g : ℤ) * (Q : ℤ) := by exact_mod_cast hgQ_eq.symm
    rw [← hg_mul, hgQ_z] at hcong_i
    exact (mul_dvd_mul_iff_left (by omega : (g : ℤ) ≠ 0)).mp hcong_i
  let f_num : Fin m → ℤ := fun i => diff_i i / (Q : ℤ)
  have hf_cong : ∀ i : Fin m,
      (ρ i : ℚ) * w i - (ρ_star : ℚ) = (f_num i : ℚ) * (Q : ℚ) / (w_den i : ℚ) := by
    intro i
    have hfQ : f_num i * (Q : ℤ) = diff_i i := Int.ediv_mul_cancel (hQ_dvd_diff i)
    have hfQ_q : (f_num i : ℚ) * (Q : ℚ) = (diff_i i : ℚ) := by exact_mod_cast hfQ
    have hwd_ne : (w_den i : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hw_den_pos i))
    rw [hw_eq i, hfQ_q]
    field_simp [hwd_ne]
    dsimp only [diff_i, w_num, w_den]
    push_cast
    ring
  -- Step 7: Denominator clearing and height bound `B_max`, then Theorem 130.5 contradiction!
  have hbox_close : ∀ i : Fin m, ∀ k : Fin s,
      |((f_vec (j_sel i) k : ℝ) - (j_sel i : ℝ) * (e_vec k : ℝ) / (A : ℝ)) -
        ((f_vec j_star k : ℝ) - (j_star : ℝ) * (e_vec k : ℝ) / (A : ℝ))| ≤ 1 / (m : ℝ) :=
    fun i k => hH_box (j_sel i) (hj_sel_mem i) j_star hj_star_mem k
  let K : ℕ := (m + 1) * q + q
  let B_max : ℝ := (c : ℝ) ^ 16 * Real.exp (2 * ((K / m + 1 : ℕ) : ℝ) * W)
  obtain ⟨b_val, γ_num, hγ_ne, hB_ge1, hlogB_ub, hb_eq, hb_bound⟩ :=
    slab_denominator_clearing_and_height ha hb habc (by omega : 2 ≤ m) hq2 hA_pos
      hW_rad hW_pos.le α hα_prime e_vec hprod_rad hprod_a hprod_b hprod_ab hz_rat
      j_star j_sel v hv_approx f_vec hbox_close
  have haK_pos : 1 ≤ a ^ K := one_le_pow₀ ha
  have haK_cop_Q : Nat.Coprime (a ^ K) Q :=
    ((hcop_Q0.coprime_dvd_left (dvd_mul_right a b)).coprime_dvd_right hQ_dvd_Q0).pow_left K
  have hdet_ineq := slab_height_determinant_inequality
    (by omega : 2 ≤ m) hq_prime hQ_ge2 v hv_mod hv_bound
    z hz0 hz1 z_num b hb1 hz_cop hz_cong
    w hw0 w_num w_den hw_den_pos hw_cop hw_eq
    ρ_star ρ hρ_star_pos hρ_pos hρ_star_cop f_num hf_cong
    t B_max ht_nn hB_ge1 hρ_star_le hρ_le
    b_val γ_num (a ^ K) hγ_ne haK_pos haK_cop_Q hb_eq hb_bound
  dsimp only at hdet_ineq
  -- Final arithmetic contradiction: `3000 * E ≤ G / 2 ≤ 1034 * E` with `0 < E`!
  set E : ℝ := W / (m : ℝ)
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hD_rpos : (0 : ℝ) < (((m + 1) * q : ℕ) : ℝ) :=
    by exact_mod_cast (Nat.mul_pos (by omega) (by omega))
  have hE_pos : 0 < E := div_pos hW_pos hm_rpos
  have hlhs_eq : (Real.log (Q : ℝ) - t) / 2 = G / 2 := by dsimp only [t]; ring
  have hKm1_le_3q : K / m + 1 ≤ 3 * q := by
    have h2m : 2 ≤ m := le_trans (by norm_num) hm_20000
    have hK_le : K ≤ m * (2 * q) := by
      dsimp only [K]
      calc (m + 1) * q + q = m * q + 2 * q := by ring
        _ ≤ m * q + m * q := Nat.add_le_add_left (Nat.mul_le_mul_right q h2m) _
        _ = m * (2 * q) := by ring
    have hdiv : K / m ≤ 2 * q := Nat.div_le_of_le_mul hK_le
    have h1_le_q : 1 ≤ q := le_trans (by norm_num) hq2
    calc K / m + 1 ≤ 2 * q + q := Nat.add_le_add hdiv h1_le_q
      _ = 3 * q := by ring
  have hlogB_div_D : Real.log B_max / (((m + 1) * q : ℕ) : ℝ) ≤ 1030 * E := by
    have hH_le_64qW : Real.log (c : ℝ) ≤ 64 * (q : ℝ) * W := by
      have h32q_r : (d : ℝ) + 1 ≤ 32 * (q : ℝ) := by exact_mod_cast h32q_ge_d1
      nlinarith only [hd_hi, h32q_r, hW_pos]
    have hKm1_r : ((K / m + 1 : ℕ) : ℝ) ≤ 3 * (q : ℝ) := by exact_mod_cast hKm1_le_3q
    have hnum_le : Real.log B_max ≤ 1030 * (q : ℝ) * W := by
      nlinarith only [hlogB_ub, hH_le_64qW, hKm1_r, hW_pos]
    have hmq_le_D : (m : ℝ) * (q : ℝ) ≤ (((m + 1) * q : ℕ) : ℝ) := by
      push_cast; linarith only [hq_rpos]
    rw [div_le_iff₀ hD_rpos]
    have h1030 : 1030 * E * ((m : ℝ) * (q : ℝ)) = 1030 * (q : ℝ) * W := by
      dsimp only [E]; field_simp [hm_rpos.ne']
    have hmul : 1030 * E * ((m : ℝ) * (q : ℝ)) ≤ 1030 * E * (((m + 1) * q : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hmq_le_D (by positivity)
    linarith only [hnum_le, h1030, hmul]
  have ht_div_m1 : t / ((m : ℝ) + 1) ≤ 3 * E := by
    rw [div_le_iff₀ (by positivity)]
    have hmE : 3 * E * (m : ℝ) = 3 * W := by dsimp only [E]; field_simp [hm_rpos.ne']
    nlinarith only [ht_ub, hmE, hE_pos]
  linarith only [hdet_ineq, hlhs_eq, hG_ge, hlogB_div_D, ht_div_m1, h2m_bd, hE_pos]

/-- **정리 130.6 (`unconditional_global_single_log3_abc` — 무조건적 전역 단일-$\log_3 R$ 부다항식 `abc` 본정리)**:
    보조 가설(`0 axiom`, `0 sorry`), 시무라 곡선 입력, 베이커 정리 없이 순수 `Mathlib` 대수·산술 기하만으로,
    절대 상수 $C > 0$이 존재하여 **모든** 서로소 양의 정수 $a + b = c$ ($a, b \ge 1$)에 대하여
    $$\log c \;\le\; \exp\!\left( C \cdot \frac{\log R \cdot \log_3 R}{\log_2 R} \right)$$
    ($R = \operatorname{rad}(abc)$, $\log_2 R = \log\max(3, \log R)$, $\log_3 R = \log\max(3, \log_2 R)$)가
    전역적으로 무조건 성립한다! -/
theorem unconditional_global_single_log3_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let R : ℝ := ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ)
        let log2R : ℝ := Real.log (max 3 (Real.log R))
        let log3R : ℝ := Real.log (max 3 log2R)
        Real.log (c : ℝ) ≤ Real.exp (C * (Real.log R * log3R / log2R)) := by
  let W₀ : ℝ := Real.exp 40000
  let C : ℝ := 40000 * 40000 * W₀ / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hW0_pos : 0 < W₀ := Real.exp_pos 40000
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro a b c ha hb hcop habc R log2R log3R
  -- Step 1: Apply `single_log3_ordered_bound` via `a ≤ b` or `b ≤ a` symmetry!
  let W : ℝ := max (Real.log R) W₀
  have hR_eq : R = (rad130 (a * b * c) : ℝ) := rfl
  have hord_bound : Real.log (c : ℝ) ≤
      Real.exp (40000 * (W * Real.log (Real.log W) / Real.log W)) := by
    rcases le_total a b with hab | hba
    · exact single_log3_ordered_bound ha hab hcop habc
    · have hmul_comm : b * a * c = a * b * c := by ring
      have hb_ord := single_log3_ordered_bound hb hba hcop.symm (by omega : b + a = c)
      dsimp only at hb_ord
      rwa [hmul_comm] at hb_ord
  -- Step 2: Compare `40000 * (W * log(log W) / log W)` with `C * (log R * log3R / log2R)`!
  have hc2 : 2 ≤ c := by omega
  have hR_ge2 : (2 : ℝ) ≤ R := by
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    have hp_mem : p ∈ (a * b * c).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_of_dvd_right hp_dvd (a * b), by positivity⟩
    have hp_le_rad : p ≤ rad130 (a * b * c) :=
      Nat.le_of_dvd (rad130_pos _) (Finset.dvd_prod_of_mem _ hp_mem)
    rw [hR_eq]
    exact_mod_cast le_trans hp_pr.two_le hp_le_rad
  have hlogR_ge : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR_ge2
  have hlog3_gt1 : 1 < Real.log 3 := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 := Real.log_lt_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at h1
  have hlog2R_pos : 0 < log2R := by
    dsimp only [log2R]
    have : Real.log 3 ≤ Real.log (max 3 (Real.log R)) :=
      Real.log_le_log (by norm_num) (le_max_left 3 _)
    linarith
  have hlog3R_ge1 : 1 ≤ log3R := by
    dsimp only [log3R]
    have : Real.log 3 ≤ Real.log (max 3 log2R) :=
      Real.log_le_log (by norm_num) (le_max_left 3 _)
    linarith
  refine le_trans hord_bound (Real.exp_le_exp.mpr ?_)
  rcases le_or_gt (Real.log R) W₀ with hsmall | hlarge
  · -- Case 1: `log R ≤ W₀`, so `W = W₀` and `log2R ≤ 40000`!
    have hW_eq : W = W₀ := max_eq_right hsmall
    have hlogW0 : Real.log W₀ = 40000 := Real.log_exp 40000
    have hlhs_le : 40000 * (W * Real.log (Real.log W) / Real.log W) ≤ 40000 * W₀ := by
      rw [hW_eq, hlogW0]
      have hlog40k : Real.log 40000 ≤ 40000 :=
        le_trans (log_le_half_self_130 (by norm_num)) (by norm_num)
      have hcancel : 40000 * (W₀ * Real.log 40000 / 40000) = W₀ * Real.log 40000 := by ring
      rw [hcancel]
      nlinarith only [hlog40k, hW0_pos]
    have hW0_ge3 : (3 : ℝ) ≤ W₀ := by linarith [Real.add_one_le_exp 40000]
    have hlog2R_ub : log2R ≤ 40000 := by
      dsimp only [log2R]
      rw [← hlogW0]
      exact Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left 3 _))
        (max_le hW0_ge3 hsmall)
    have hrhs_lb : Real.log 2 / 40000 ≤ Real.log R * log3R / log2R := by
      rw [div_le_div_iff₀ (by norm_num) hlog2R_pos]
      have hprod_ge : Real.log 2 ≤ Real.log R * log3R := by
        nlinarith [hlogR_ge, hlog3R_ge1, hlog2_pos]
      nlinarith
    have h40k_eq : 40000 * W₀ = C * (Real.log 2 / 40000) := by
      dsimp only [C]; field_simp [hlog2_pos.ne']
    calc 40000 * (W * Real.log (Real.log W) / Real.log W)
        ≤ 40000 * W₀ := hlhs_le
      _ = C * (Real.log 2 / 40000) := h40k_eq
      _ ≤ C * (Real.log R * log3R / log2R) := mul_le_mul_of_nonneg_left hrhs_lb hC_pos.le
  · -- Case 2: `W₀ < log R`, so `W = log R`, `log2R = log W`, `log3R = log(log W)`!
    have hW_eq : W = Real.log R := max_eq_left hlarge.le
    have hW0_ge3 : (3 : ℝ) ≤ W₀ := by linarith [Real.add_one_le_exp 40000]
    have hlog2R_eq : log2R = Real.log W := by
      dsimp only [log2R]
      rw [hW_eq, max_eq_right (le_trans hW0_ge3 hlarge.le)]
    have hlogW_ge : 40000 ≤ Real.log W := by
      have h1 := Real.log_le_log hW0_pos (le_max_right (Real.log R) W₀)
      rwa [Real.log_exp] at h1
    have hlog3R_eq : log3R = Real.log (Real.log W) := by
      dsimp only [log3R]
      rw [hlog2R_eq, max_eq_right (by linarith : (3 : ℝ) ≤ Real.log W)]
    rw [← hW_eq, hlog2R_eq, hlog3R_eq]
    have h40k_le_C : 40000 ≤ C := by
      dsimp only [C]
      rw [le_div_iff₀ hlog2_pos]
      have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have hW0_ge1 : 1 ≤ W₀ := by linarith [Real.add_one_le_exp 40000]
      nlinarith
    have hfrac_nn : 0 ≤ W * Real.log (Real.log W) / Real.log W := by
      have hW_pos : 0 < W := lt_of_lt_of_le hW0_pos (le_max_right _ _)
      have hlog2W_nn : 0 ≤ Real.log (Real.log W) := Real.log_nonneg (by linarith)
      exact div_nonneg (mul_nonneg hW_pos.le hlog2W_nn) (by linarith)
    exact mul_le_mul_of_nonneg_right h40k_le_C hfrac_nn

end UnconditionalGlobalSingleLog3Abc

end AbcResearch
