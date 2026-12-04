import Mathlib
import AbcResearch.Core.Reductions

/-!
# 모듈 91: 가환 곱셈적 Ramanujan–Frey 2-비틀림 Hecke 대수 진폭 폭증(#28) & 단일 종수-2 CM 가족 정량 환원 (`CommutingHeckeAlgebraBlowupAndGenusTwoReduction`)

## 핵심 정리 (`sorry` 0개)
1. **보존법칙 #28 (`conservation_law_28_commuting_ramanujan_frey_hecke_blowup`)**:
   임의의 $k \ge 1$에 대해, $n = 6 k$개의 꼭짓점 위의 단순 대칭 3-정규 그래프 $G_k$ ($A_k$)와
   원시 차수-0 정수 고유벡터 $v_k \in \mathbb{Z}^{6 k}$ ($\sum v_k = 0$, $\gcd(v_k) = 1$,
   $A_k v_k = 0$, $\|v_k\|_\infty = 2^k$, $\langle v_k, v_k \rangle = 4(4^k - 1)$)를 명시적으로 구성하고,
   모든 홀수 소수 $\ell \ge 29$에 대해 $c_0(\ell) = (\ell + 1) \bmod 12$, $c_1(\ell) = (\ell + 1 - c_0(\ell)) / 3$,
   $$B_k(\ell) := c_0(\ell) I + c_1(\ell) A_k, \qquad B_k(\ell^2) := B_k(\ell)^2 - \ell I$$
   로 무한 가환 곱셈적 Hecke 대수를 정의한다. 그러면 모든 $\ell, \ell' \ge 29$에 대해:
   - 대칭성 ($B_k(\ell)^T = B_k(\ell)$), 비음 정수 성분 ($B_k(\ell)_{u, w} \ge 0$), 정확한 Brandt 행합 ($\ell + 1$),
   - 쌍별 가환성 ($B_k(\ell) B_k(\ell') = B_k(\ell') B_k(\ell)$),
   - 공통 고유벡터 ($B_k(\ell) v_k = c_0(\ell) v_k$),
   - 정확한 **Ramanujan–Hasse 부등식** ($c_0(\ell)^2 \le 4 \ell$),
   - 정확한 **Frey 2-비틀림 합동식** ($c_0(\ell) \equiv \ell + 1 \pmod 4$),
   - $\ell \equiv 11 \pmod{12}$일 때 정확한 대각합 소멸 ($\operatorname{tr}(B_k(\ell)) = 0$),
   - 비음 소수제곱 Hecke 연산자 $B_k(\ell^2)$ (성분 $\ge 0$, 행합 $\ell^2 + \ell + 1$, 고유값 $c_0(\ell)^2 - \ell$)
   이 **모두 동시에 성립하면서도** 공통 원시 차수-0 고유벡터 $v_k$의 진폭이 $\|v_k\|_\infty = 2^k = 2^{n / 6}$,
   노름이 $\langle v_k, v_k \rangle = 4(4^k - 1)$으로 지수적으로 폭증한다!
2. **CM 뒤틀림 정량 소인수 지지 정리 & 단일 종수-2 가족 정량 쌍방향 환원**:
   - `cmTwist_abc_radical_bound`: 모든 $p \ge 1$, $d \ge 1$, $(u, t) \in C_{p, d}(\mathbb{Q})$ ($t > 0$)에 대해
     재구성된 서로소 $a + b = c$ ($u.\mathrm{den} \le c \le 2 u.\mathrm{den}$)는
     $\operatorname{rad}(a b c) \mid \operatorname{rad}(2 d) \cdot M$ 및 $M^p \le c^4$를 만족한다!
   - `abc_implies_cmTwist_effective_mordell`: 모든 $p \ge 5$ (특히 종수-2 곡선족 $C_{5, d}$)에서
     `AbcConjecture` $\implies$ $\forall \varepsilon > 0,\ \exists K > 0,\ u.\mathrm{den} < K \cdot \operatorname{rad}(2 d)^{\frac{p}{p-4} + \varepsilon}$.
   - `genus_two_cmTwist_sharp_mordell_implies_abc`: 반대로 **단일 종수-2 가족** $C_{5, d} : u^2 + 4 d t^5 = 1$ 위의
     유효 Mordell 상계 $u.\mathrm{den} < K \cdot \operatorname{rad}(2 d)^{1 + \varepsilon}$만으로 전체 `AbcConjecture`가 도출된다!
   - `abc_iff_asymptotic_cmTwist_effective_mordell`: 전체 `AbcConjecture`와 점근적 $C_{p, d}$ 유효 Mordell의
     정확한 무손실 쌍방향 동치($\iff$)!
-/

namespace AbcResearch

open scoped Matrix

section CommutingHeckeBlowup

/-! ## Section 1: 보존법칙 #28 — 가환 곱셈적 Ramanujan–Frey 2-비틀림 Hecke 대수 진폭 폭증 -/

/-- $n = 6 k$ 꼭짓점 (`Fin k × Fin 6`) 위의 단순 대칭 3-정규 그래프 $G_k$의 인접 관계. -/
def heckeGraphEdge {k : ℕ} (u w : Fin k × Fin 6) : Bool :=
  let t₁ := u.1.val
  let r₁ := u.2.val
  let t₂ := w.1.val
  let r₂ := w.2.val
  -- 층 내부 7개 대칭 간선 (14개 방향)
  (t₁ == t₂ &&
    ((r₁ == 0 && r₂ == 1) || (r₁ == 1 && r₂ == 0) ||
     (r₁ == 0 && r₂ == 2) || (r₁ == 2 && r₂ == 0) ||
     (r₁ == 3 && r₂ == 4) || (r₁ == 4 && r₂ == 3) ||
     (r₁ == 3 && r₂ == 5) || (r₁ == 5 && r₂ == 3) ||
     (r₁ == 1 && r₂ == 5) || (r₁ == 5 && r₂ == 1) ||
     (r₁ == 4 && r₂ == 2) || (r₁ == 2 && r₂ == 4) ||
     (r₁ == 2 && r₂ == 5) || (r₁ == 5 && r₂ == 2))) ||
  -- 층간 간선: (t, 0) ↔ (t+1, 4), (t, 3) ↔ (t+1, 1)
  (t₁ + 1 == t₂ && ((r₁ == 0 && r₂ == 4) || (r₁ == 3 && r₂ == 1))) ||
  (t₂ + 1 == t₁ && ((r₁ == 4 && r₂ == 0) || (r₁ == 1 && r₂ == 3))) ||
  -- 바닥 경계 닫힘 (t = 0): (0, 1) ↔ (0, 4)
  (t₁ == 0 && t₂ == 0 && ((r₁ == 1 && r₂ == 4) || (r₁ == 4 && r₂ == 1))) ||
  -- 꼭대기 경계 닫힘 (t = k - 1): (k-1, 0) ↔ (k-1, 3)
  (t₁ + 1 == k && t₂ + 1 == k && ((r₁ == 0 && r₂ == 3) || (r₁ == 3 && r₂ == 0)))

/-- 그래프 $G_k$의 인접 행렬 $A_k \in M_{6k \times 6k}(\mathbb{Z})$. -/
def heckeGraphAdj (k : ℕ) : Matrix (Fin k × Fin 6) (Fin k × Fin 6) ℤ :=
  fun u w => if heckeGraphEdge u w then 1 else 0

/-- $G_k$ 위의 명시적 원시 차수-0 정수 벡터 $v_k$ ($\|v_k\|_\infty = 2^k$). -/
def heckeGraphVec (k : ℕ) : Fin k × Fin 6 → ℤ :=
  fun u =>
    match u.2.val with
    | 0 => 2 * (2 : ℤ) ^ u.1.val
    | 1 => (2 : ℤ) ^ u.1.val
    | 2 => (2 : ℤ) ^ u.1.val
    | 3 => -(2 * (2 : ℤ) ^ u.1.val)
    | 4 => -((2 : ℤ) ^ u.1.val)
    | _ => -((2 : ℤ) ^ u.1.val)

/-- 홀수 소수 $\ell$에 대한 Brandt–Hecke 연산자 $B_k(\ell) = c_0(\ell) I + c_1(\ell) A_k$. -/
def heckeBrandtOp (k ℓ : ℕ) : Matrix (Fin k × Fin 6) (Fin k × Fin 6) ℤ :=
  let c₀ : ℤ := ((ℓ + 1) % 12 : ℕ)
  let c₁ : ℤ := (((ℓ + 1) - (ℓ + 1) % 12) / 3 : ℕ)
  c₀ • (1 : Matrix (Fin k × Fin 6) (Fin k × Fin 6) ℤ) + c₁ • heckeGraphAdj k

private lemma fin6_v0 : (0 : Fin 6).val = 0 := rfl
private lemma fin6_v1 : (1 : Fin 6).val = 1 := rfl
private lemma fin6_v2 : (2 : Fin 6).val = 2 := rfl
private lemma fin6_v3 : (3 : Fin 6).val = 3 := rfl
private lemma fin6_v4 : (4 : Fin 6).val = 4 := rfl
private lemma fin6_v5 : (5 : Fin 6).val = 5 := rfl

private lemma heckeGraphEdge_symm {k : ℕ} (u w : Fin k × Fin 6) :
    heckeGraphEdge u w = heckeGraphEdge w u := by
  have hbeq : ∀ a b : ℕ, (a == b) = (b == a) := fun a b => by simp [beq_iff_eq, eq_comm]
  rcases u with ⟨⟨t₁, ht₁⟩, r₁⟩
  rcases w with ⟨⟨t₂, ht₂⟩, r₂⟩
  unfold heckeGraphEdge
  fin_cases r₁ <;> fin_cases r₂ <;>
    simp only [fin6_v0, fin6_v1, fin6_v2, fin6_v3, fin6_v4, fin6_v5,
      BEq.rfl, Nat.reduceBEq, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true] <;>
    first | rfl | (rw [hbeq t₁ t₂]; try rfl) | (rw [Bool.and_comm]; try rfl) |
      (rw [Bool.or_comm, hbeq t₁ t₂]; try rfl) | (rw [Bool.or_comm]; rw [Bool.and_comm]; try rfl)

private lemma heckeGraphEdge_irrefl {k : ℕ} (u : Fin k × Fin 6) :
    heckeGraphEdge u u = false := by
  rcases u with ⟨⟨t, ht⟩, r⟩
  unfold heckeGraphEdge
  fin_cases r <;> simp

private lemma heckeGraphAdj_symm (k : ℕ) : (heckeGraphAdj k)ᵀ = heckeGraphAdj k := by
  ext u w
  simp only [Matrix.transpose_apply, heckeGraphAdj, heckeGraphEdge_symm]

private lemma heckeGraphAdj_nonneg (k : ℕ) (u w : Fin k × Fin 6) :
    0 ≤ heckeGraphAdj k u w := by
  unfold heckeGraphAdj
  split_ifs <;> norm_num

private lemma heckeGraphAdj_diag_zero (k : ℕ) (u : Fin k × Fin 6) :
    heckeGraphAdj k u u = 0 := by
  simp [heckeGraphAdj, heckeGraphEdge_irrefl]

private lemma heckeGraphAdj_sq_entry (k : ℕ) (u w : Fin k × Fin 6) :
    heckeGraphAdj k u w * heckeGraphAdj k u w = heckeGraphAdj k u w := by
  unfold heckeGraphAdj
  split_ifs <;> norm_num

/-- 각 꼭짓점 `u`의 정확히 3개의 이웃을 계산하는 합 보조정리 (함수 `f : Fin k × Fin 6 → ℤ`에 대해). -/
private lemma heckeGraphAdj_weighted_sum {k : ℕ} (u : Fin k × Fin 6) (f : Fin k × Fin 6 → ℤ) :
    ∑ w : Fin k × Fin 6, heckeGraphAdj k u w * f w =
      match u.2 with
      | ⟨0, _⟩ =>
          f (u.1, ⟨1, by omega⟩) + f (u.1, ⟨2, by omega⟩) +
          (if h : u.1.val + 1 < k then f (⟨u.1.val + 1, h⟩, ⟨4, by omega⟩) else f (u.1, ⟨3, by omega⟩))
      | ⟨1, _⟩ =>
          f (u.1, ⟨0, by omega⟩) + f (u.1, ⟨5, by omega⟩) +
          (if h : 0 < u.1.val then f (⟨u.1.val - 1, by omega⟩, ⟨3, by omega⟩) else f (u.1, ⟨4, by omega⟩))
      | ⟨2, _⟩ =>
          f (u.1, ⟨0, by omega⟩) + f (u.1, ⟨4, by omega⟩) + f (u.1, ⟨5, by omega⟩)
      | ⟨3, _⟩ =>
          f (u.1, ⟨4, by omega⟩) + f (u.1, ⟨5, by omega⟩) +
          (if h : u.1.val + 1 < k then f (⟨u.1.val + 1, h⟩, ⟨1, by omega⟩) else f (u.1, ⟨0, by omega⟩))
      | ⟨4, _⟩ =>
          f (u.1, ⟨3, by omega⟩) + f (u.1, ⟨2, by omega⟩) +
          (if h : 0 < u.1.val then f (⟨u.1.val - 1, by omega⟩, ⟨0, by omega⟩) else f (u.1, ⟨1, by omega⟩))
      | ⟨5, _⟩ =>
          f (u.1, ⟨3, by omega⟩) + f (u.1, ⟨1, by omega⟩) + f (u.1, ⟨2, by omega⟩) := by
  have hsum_eq_one : ∀ (t₀ : Fin k) (g : Fin k → ℤ),
      (∑ t : Fin k, (if t₀.val == t.val then (1 : ℤ) else 0) * g t) = g t₀ := fun t₀ g => by
    rw [Finset.sum_eq_single t₀]
    · simp
    · intro t _ hne
      have hnv : ¬ t₀.val = t.val := fun h => hne (Fin.ext h.symm)
      simp [hnv]
    · intro h; exact absurd (Finset.mem_univ t₀) h
  have hsum_succ : ∀ (t₀ : Fin k) (g : Fin k → ℤ),
      (∑ t : Fin k, (if t₀.val + 1 == t.val then (1 : ℤ) else 0) * g t) =
        if h : t₀.val + 1 < k then g ⟨t₀.val + 1, h⟩ else 0 := fun t₀ g => by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨t₀.val + 1, h⟩]
      · simp
      · intro t _ hne
        have hnv : ¬ t₀.val + 1 = t.val := fun he => hne (Fin.ext he.symm)
        simp [hnv]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · refine Finset.sum_eq_zero fun t _ => ?_
      have hnv : ¬ t₀.val + 1 = t.val := by omega
      simp [hnv]
  have hsum_pred : ∀ (t₀ : Fin k) (g : Fin k → ℤ),
      (∑ t : Fin k, (if t.val + 1 == t₀.val then (1 : ℤ) else 0) * g t) =
        if h : 0 < t₀.val then g ⟨t₀.val - 1, by omega⟩ else 0 := fun t₀ g => by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨t₀.val - 1, by omega⟩]
      · simp [Nat.sub_add_cancel h]
      · intro t _ hne
        have hnv : ¬ t.val + 1 = t₀.val := fun he => hne (Fin.ext (by dsimp only; omega))
        simp [hnv]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · refine Finset.sum_eq_zero fun t _ => ?_
      have hnv : ¬ t.val + 1 = t₀.val := by omega
      simp [hnv]
  have hsum_zero : ∀ (t₀ : Fin k) (g : Fin k → ℤ),
      (∑ t : Fin k, (if t₀.val == 0 && t.val == 0 then (1 : ℤ) else 0) * g t) =
        if t₀.val = 0 then g t₀ else 0 := fun t₀ g => by
    split_ifs with h
    · rw [Finset.sum_eq_single t₀]
      · simp [h]
      · intro t _ hne
        have hnv : ¬ t.val = 0 := fun he => hne (Fin.ext (by omega))
        simp [hnv]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · refine Finset.sum_eq_zero fun t _ => ?_
      simp [h]
  have hsum_top : ∀ (t₀ : Fin k) (g : Fin k → ℤ),
      (∑ t : Fin k, (if t₀.val + 1 == k && t.val + 1 == k then (1 : ℤ) else 0) * g t) =
        if t₀.val + 1 = k then g t₀ else 0 := fun t₀ g => by
    split_ifs with h
    · rw [Finset.sum_eq_single t₀]
      · simp [h]
      · intro t _ hne
        have hnv : ¬ t.val + 1 = k := fun he => hne (Fin.ext (by omega))
        simp [hnv]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · refine Finset.sum_eq_zero fun t _ => ?_
      simp [h]
  rcases u with ⟨t₀, r₀⟩
  rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_six]
  fin_cases r₀
  · simp only [Fin.mk_zero, Fin.isValue, heckeGraphAdj, heckeGraphEdge]
    simp only [fin6_v0, fin6_v1, fin6_v2, fin6_v3, fin6_v4, fin6_v5,
      BEq.rfl, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.or_false, Bool.false_or, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      zero_mul, zero_add, add_zero]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hsum_eq_one, hsum_eq_one, hsum_top, hsum_succ]
    by_cases hlt : t₀.val + 1 < k
    · have hne : ¬ t₀.val + 1 = k := by omega
      simp [hlt, hne]; try ring
    · have heq : t₀.val + 1 = k := by omega
      simp [hlt, heq]; try ring
  · simp only [Fin.mk_one, Fin.isValue, heckeGraphAdj, heckeGraphEdge]
    simp only [fin6_v0, fin6_v1, fin6_v2, fin6_v3, fin6_v4, fin6_v5,
      BEq.rfl, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.or_false, Bool.false_or, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      zero_mul, zero_add, add_zero]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hsum_eq_one, hsum_pred, hsum_zero, hsum_eq_one]
    by_cases hgt : 0 < t₀.val
    · have hne : ¬ t₀.val = 0 := by omega
      simp [hgt, hne]; ring
    · have heq : t₀.val = 0 := by omega
      simp [hgt, heq]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, heckeGraphAdj, heckeGraphEdge]
    simp only [fin6_v0, fin6_v1, fin6_v2, fin6_v3, fin6_v4, fin6_v5,
      BEq.rfl, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.or_false, Bool.false_or, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      zero_mul, zero_add, add_zero]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hsum_eq_one, hsum_eq_one, hsum_eq_one]
  · simp only [Fin.reduceFinMk, Fin.isValue, heckeGraphAdj, heckeGraphEdge]
    simp only [fin6_v0, fin6_v1, fin6_v2, fin6_v3, fin6_v4, fin6_v5,
      BEq.rfl, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.or_false, Bool.false_or, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      zero_mul, zero_add, add_zero]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hsum_top, hsum_succ, hsum_eq_one, hsum_eq_one]
    by_cases hlt : t₀.val + 1 < k
    · have hne : ¬ t₀.val + 1 = k := by omega
      simp [hlt, hne]; try ring
    · have heq : t₀.val + 1 = k := by omega
      simp [hlt, heq]; try ring
  · simp only [Fin.reduceFinMk, Fin.isValue, heckeGraphAdj, heckeGraphEdge]
    simp only [fin6_v0, fin6_v1, fin6_v2, fin6_v3, fin6_v4, fin6_v5,
      BEq.rfl, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.or_false, Bool.false_or, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      zero_mul, zero_add, add_zero]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hsum_pred, hsum_zero, hsum_eq_one, hsum_eq_one]
    by_cases hgt : 0 < t₀.val
    · have hne : ¬ t₀.val = 0 := by omega
      simp [hgt, hne]; ring
    · have heq : t₀.val = 0 := by omega
      simp [hgt, heq]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, heckeGraphAdj, heckeGraphEdge]
    simp only [fin6_v0, fin6_v1, fin6_v2, fin6_v3, fin6_v4, fin6_v5,
      BEq.rfl, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.or_false, Bool.false_or, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      zero_mul, zero_add, add_zero]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hsum_eq_one, hsum_eq_one, hsum_eq_one]
    ring

private lemma heckeGraphAdj_rowSum (k : ℕ) (u : Fin k × Fin 6) :
    ∑ w : Fin k × Fin 6, heckeGraphAdj k u w = 3 := by
  have h := heckeGraphAdj_weighted_sum u (fun _ => (1 : ℤ))
  simp only [mul_one] at h
  rw [h]
  rcases u with ⟨t, r⟩
  fin_cases r <;> simp

private lemma heckeGraphAdj_mulVec_zero (k : ℕ) :
    (heckeGraphAdj k).mulVec (heckeGraphVec k) = 0 := by
  ext u
  change ∑ w : Fin k × Fin 6, heckeGraphAdj k u w * heckeGraphVec k w = 0
  rw [heckeGraphAdj_weighted_sum u (heckeGraphVec k)]
  rcases u with ⟨t, r⟩
  fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · split_ifs with h
    · simp only [heckeGraphVec, fin6_v0, fin6_v1, fin6_v2, fin6_v3, fin6_v4, fin6_v5]; rw [pow_succ]; ring
    · simp only [heckeGraphVec, fin6_v0, fin6_v1, fin6_v2, fin6_v3, fin6_v4, fin6_v5]; ring
  · split_ifs with h
    · simp only [heckeGraphVec, fin6_v0, fin6_v1, fin6_v2, fin6_v3, fin6_v4, fin6_v5]
      have hpow : (2 : ℤ) ^ t.val = 2 * (2 : ℤ) ^ (t.val - 1) := by
        conv_lhs => rw [show t.val = (t.val - 1) + 1 by omega]
        rw [pow_succ]; ring
      linarith only [hpow]
    · simp only [heckeGraphVec, fin6_v0, fin6_v1, fin6_v2, fin6_v3, fin6_v4, fin6_v5]; ring
  · simp only [heckeGraphVec, fin6_v0, fin6_v1, fin6_v2, fin6_v3, fin6_v4, fin6_v5]; ring
  · split_ifs with h
    · simp only [heckeGraphVec, fin6_v0, fin6_v1, fin6_v2, fin6_v3, fin6_v4, fin6_v5]; rw [pow_succ]; ring
    · simp only [heckeGraphVec, fin6_v0, fin6_v1, fin6_v2, fin6_v3, fin6_v4, fin6_v5]; ring
  · split_ifs with h
    · simp only [heckeGraphVec, fin6_v0, fin6_v1, fin6_v2, fin6_v3, fin6_v4, fin6_v5]
      have hpow : (2 : ℤ) ^ t.val = 2 * (2 : ℤ) ^ (t.val - 1) := by
        conv_lhs => rw [show t.val = (t.val - 1) + 1 by omega]
        rw [pow_succ]; ring
      linarith only [hpow]
    · simp only [heckeGraphVec, fin6_v0, fin6_v1, fin6_v2, fin6_v3, fin6_v4, fin6_v5]; ring
  · simp only [heckeGraphVec, fin6_v0, fin6_v1, fin6_v2, fin6_v3, fin6_v4, fin6_v5]; ring

private lemma heckeGraphVec_deg_zero (k : ℕ) :
    ∑ u : Fin k × Fin 6, heckeGraphVec k u = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Fin.sum_univ_six]
  simp only [heckeGraphVec, fin6_v0, fin6_v1, fin6_v2, fin6_v3, fin6_v4, fin6_v5]
  ring

private lemma heckeGraphVec_primitive {k : ℕ} (hk : 1 ≤ k) :
    ∀ g : ℕ, (∀ u : Fin k × Fin 6, (g : ℤ) ∣ heckeGraphVec k u) → g = 1 := by
  intro g hg
  have h1 := hg (⟨0, hk⟩, ⟨1, by omega⟩)
  dsimp only [heckeGraphVec] at h1
  norm_num at h1
  exact Int.natCast_dvd_natCast.mp h1 |> Nat.eq_one_of_dvd_one

private lemma heckeGraphVec_norm_sq (k : ℕ) :
    ∑ u : Fin k × Fin 6, heckeGraphVec k u * heckeGraphVec k u = 4 * ((4 : ℤ) ^ k - 1) := by
  rw [Fintype.sum_prod_type]
  have hlayer : ∀ t : Fin k,
      ∑ r : Fin 6, heckeGraphVec k (t, r) * heckeGraphVec k (t, r) = 12 * (4 : ℤ) ^ t.val := fun t => by
    rw [Fin.sum_univ_six]
    simp only [heckeGraphVec, fin6_v0, fin6_v1, fin6_v2, fin6_v3, fin6_v4, fin6_v5]
    have h4 : (2 : ℤ) ^ t.val * (2 : ℤ) ^ t.val = (4 : ℤ) ^ t.val := by
      rw [← mul_pow]; norm_num
    linarith only [h4]
  simp_rw [hlayer]
  have hfin : ∑ t : Fin k, 12 * (4 : ℤ) ^ t.val = ∑ i ∈ Finset.range k, 12 * (4 : ℤ) ^ i :=
    Fin.sum_univ_eq_sum_range (fun i => 12 * (4 : ℤ) ^ i) k
  rw [hfin]
  have hgeom : ∀ m : ℕ, ∑ i ∈ Finset.range m, 12 * (4 : ℤ) ^ i = 4 * ((4 : ℤ) ^ m - 1) := fun m => by
    induction m with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  exact hgeom k

/-- **보존법칙 #28 (`conservation_law_28_commuting_ramanujan_frey_hecke_blowup` — 가환 곱셈적 Ramanujan + Frey 2-비틀림 Hecke 대수 진폭 폭증)**:
임의의 $k \ge 1$에 대해, $n = 6 k$차원 공간 위의 명시적 원시 차수-0 정수 벡터 $v_k \in \mathbb{Z}^{6 k}$와
모든 홀수 소수 $\ell \ge 29$에 대한 Brandt–Hecke 연산자족 $B_k(\ell)$ 및 소수제곱 연산자 $B_k(\ell^2) = B_k(\ell)^2 - \ell I$는
1. 모든 $\ell \ge 29$에 대해 대칭성, 비음 정수 성분, 정확한 행합 $\ell + 1$,
2. 모든 $\ell, \ell' \ge 29$에 대해 쌍별 가환성 $B_k(\ell) B_k(\ell') = B_k(\ell') B_k(\ell)$,
3. 공통 고유벡터 $B_k(\ell) v_k = c_0(\ell) v_k$ ($c_0(\ell) = (\ell + 1) \bmod 12$),
4. 정확한 **Ramanujan–Hasse 부등식** $c_0(\ell)^2 \le 4 \ell$,
5. 정확한 **Frey 2-비틀림 합동식** $c_0(\ell) \equiv \ell + 1 \pmod 4$,
6. $\ell \equiv 11 \pmod{12}$일 때 대각합 소멸 $\operatorname{tr}(B_k(\ell)) = 0$,
7. 소수제곱 Hecke 연산자 $B_k(\ell^2) = B_k(\ell)^2 - \ell I$의 비음 성분·행합 $\ell^2 + \ell + 1$·고유값 $c_0(\ell)^2 - \ell$,
8. 그럼에도 $v_k$는 차수-0 원시 벡터이면서 $\|v_k\|_\infty \ge 2^k$ 및 $\langle v_k, v_k \rangle = 4(4^k - 1)$로 지수 폭증! -/
theorem conservation_law_28_commuting_ramanujan_frey_hecke_blowup
    {k : ℕ} (hk : 1 ≤ k) :
    let v := heckeGraphVec k
    (∑ u : Fin k × Fin 6, v u = 0) ∧
    (∀ g : ℕ, (∀ u, (g : ℤ) ∣ v u) → g = 1) ∧
    (v (⟨k - 1, by omega⟩, ⟨0, by omega⟩) = (2 : ℤ) ^ k) ∧
    (∑ u : Fin k × Fin 6, v u * v u = 4 * ((4 : ℤ) ^ k - 1)) ∧
    (∀ ℓ : ℕ, 29 ≤ ℓ → Odd ℓ →
      let B := heckeBrandtOp k ℓ
      let aℓ : ℤ := ((ℓ + 1) % 12 : ℕ)
      let Bsq : Matrix (Fin k × Fin 6) (Fin k × Fin 6) ℤ := B * B - (ℓ : ℤ) • 1
      Bᵀ = B ∧
      (∀ u w, 0 ≤ B u w) ∧
      (∀ u, ∑ w, B u w = (ℓ : ℤ) + 1) ∧
      B.mulVec v = aℓ • v ∧
      aℓ ^ 2 ≤ 4 * (ℓ : ℤ) ∧
      (4 : ℤ) ∣ (aℓ - ((ℓ : ℤ) + 1)) ∧
      ((ℓ + 1) % 12 = 0 → Matrix.trace B = 0) ∧
      (∀ u w, 0 ≤ Bsq u w) ∧
      (∀ u, ∑ w, Bsq u w = (ℓ : ℤ) ^ 2 + (ℓ : ℤ) + 1) ∧
      Bsq.mulVec v = (aℓ ^ 2 - (ℓ : ℤ)) • v) ∧
    (∀ ℓ₁ ℓ₂ : ℕ, heckeBrandtOp k ℓ₁ * heckeBrandtOp k ℓ₂ = heckeBrandtOp k ℓ₂ * heckeBrandtOp k ℓ₁) := by
  intro v
  have hamp : v (⟨k - 1, by omega⟩, ⟨0, by omega⟩) = (2 : ℤ) ^ k := by
    change 2 * (2 : ℤ) ^ (k - 1) = (2 : ℤ) ^ k
    conv_rhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ]; ring
  refine ⟨heckeGraphVec_deg_zero k, heckeGraphVec_primitive hk, hamp, heckeGraphVec_norm_sq k, ?_, ?_⟩
  · intro ℓ hℓ29 hℓodd
    intro B aℓ Bsq
    set c₀ : ℕ := (ℓ + 1) % 12
    set c₁ : ℕ := ((ℓ + 1) - (ℓ + 1) % 12) / 3
    have hc0_le10 : c₀ ≤ 10 := by
      rcases hℓodd with ⟨m, rfl⟩
      dsimp only [c₀]; omega
    have h3c1 : 3 * c₁ + c₀ = ℓ + 1 := by
      dsimp only [c₀, c₁]; omega
    have hB_def : B = (c₀ : ℤ) • (1 : Matrix (Fin k × Fin 6) (Fin k × Fin 6) ℤ) + (c₁ : ℤ) • heckeGraphAdj k := rfl
    have hsymm : Bᵀ = B := by
      rw [hB_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
          Matrix.transpose_one, heckeGraphAdj_symm]
    have hnonneg : ∀ u w, 0 ≤ B u w := fun u w => by
      rw [hB_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      have h1 : 0 ≤ (1 : Matrix (Fin k × Fin 6) (Fin k × Fin 6) ℤ) u w := by
        by_cases h : u = w <;> simp [Matrix.one_apply, h]
      have h2 := heckeGraphAdj_nonneg k u w
      positivity
    have hrowSum : ∀ u, ∑ w, B u w = (ℓ : ℤ) + 1 := fun u => by
      rw [hB_def]
      simp_rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, heckeGraphAdj_rowSum]
      have hone : ∑ w : Fin k × Fin 6, (1 : Matrix (Fin k × Fin 6) (Fin k × Fin 6) ℤ) u w = 1 := by
        rw [Finset.sum_eq_single u]
        · simp
        · intro w _ hne; simp [hne.symm]
        · intro hm; exact absurd (Finset.mem_univ u) hm
      rw [hone]; omega
    have hmulVec : B.mulVec v = aℓ • v := by
      rw [hB_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, heckeGraphAdj_mulVec_zero, smul_zero, add_zero]
    have hram : aℓ ^ 2 ≤ 4 * (ℓ : ℤ) := by
      have ha_le : aℓ ≤ 10 := by change (c₀ : ℤ) ≤ 10; exact_mod_cast hc0_le10
      have ha_nn : 0 ≤ aℓ := Nat.cast_nonneg _
      nlinarith only [ha_le, ha_nn, hℓ29]
    have hfrey4 : (4 : ℤ) ∣ (aℓ - ((ℓ : ℤ) + 1)) := by
      have hq : ∃ q : ℕ, ℓ + 1 = 12 * q + c₀ := ⟨(ℓ + 1) / 12, by dsimp only [c₀]; omega⟩
      rcases hq with ⟨q, hq⟩
      refine ⟨-3 * (q : ℤ), ?_⟩
      have hqz : (ℓ : ℤ) + 1 = 12 * (q : ℤ) + (c₀ : ℤ) := by exact_mod_cast hq
      change (c₀ : ℤ) - ((ℓ : ℤ) + 1) = 4 * (-3 * (q : ℤ))
      linarith only [hqz]
    have htr : (ℓ + 1) % 12 = 0 → Matrix.trace B = 0 := fun hc0_zero => by
      rw [hB_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
      have htrA : Matrix.trace (heckeGraphAdj k) = 0 := by
        unfold Matrix.trace Matrix.diag
        exact Finset.sum_eq_zero fun u _ => heckeGraphAdj_diag_zero k u
      have hc0z : (c₀ : ℤ) = 0 := by exact_mod_cast hc0_zero
      rw [htrA, hc0z, zero_smul, smul_zero, add_zero]
    have hA2_nonneg : ∀ u w, 0 ≤ (heckeGraphAdj k * heckeGraphAdj k) u w := fun u w => by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (heckeGraphAdj_nonneg k u z) (heckeGraphAdj_nonneg k z w)
    have hA2_diag : ∀ u, (heckeGraphAdj k * heckeGraphAdj k) u u = 3 := fun u => by
      rw [Matrix.mul_apply]
      have hrew : ∀ z, heckeGraphAdj k u z * heckeGraphAdj k z u = heckeGraphAdj k u z := fun z => by
        have hs : heckeGraphAdj k z u = heckeGraphAdj k u z := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun (heckeGraphAdj_symm k) u) z
        rw [hs, heckeGraphAdj_sq_entry]
      simp_rw [hrew]
      exact heckeGraphAdj_rowSum k u
    have hBsq_expand : Bsq = ((c₀ : ℤ) ^ 2 - (ℓ : ℤ)) • (1 : Matrix (Fin k × Fin 6) (Fin k × Fin 6) ℤ) +
        (2 * (c₀ : ℤ) * (c₁ : ℤ)) • heckeGraphAdj k +
        ((c₁ : ℤ) ^ 2) • (heckeGraphAdj k * heckeGraphAdj k) := by
      dsimp only [Bsq]
      rw [hB_def, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      ext u w
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hBsq_nonneg : ∀ u w, 0 ≤ Bsq u w := fun u w => by
      rw [hBsq_expand]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases h : u = w
      · subst h
        rw [Matrix.one_apply_eq, heckeGraphAdj_diag_zero, hA2_diag]
        have hc1_ge6 : 6 ≤ c₁ := by omega
        have hc1z : (6 : ℤ) ≤ (c₁ : ℤ) := by exact_mod_cast hc1_ge6
        have h3c1z : 3 * (c₁ : ℤ) + (c₀ : ℤ) = (ℓ : ℤ) + 1 := by exact_mod_cast h3c1
        have hc0z_le : (c₀ : ℤ) ≤ 10 := by exact_mod_cast hc0_le10
        nlinarith only [hc1z, h3c1z, hc0z_le]
      · rw [Matrix.one_apply_ne h, mul_zero, zero_add]
        have h1 := heckeGraphAdj_nonneg k u w
        have h2 := hA2_nonneg u w
        positivity
    have hBsq_rowSum : ∀ u, ∑ w, Bsq u w = (ℓ : ℤ) ^ 2 + (ℓ : ℤ) + 1 := fun u => by
      dsimp only [Bsq]
      simp_rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_comm]
      have h1 : ∑ z : Fin k × Fin 6, ∑ w : Fin k × Fin 6, B u z * B z w = ((ℓ : ℤ) + 1) ^ 2 := by
        have hin : ∀ z, ∑ w : Fin k × Fin 6, B u z * B z w = B u z * ((ℓ : ℤ) + 1) := fun z => by
          rw [← Finset.mul_sum, hrowSum z]
        simp_rw [hin, ← Finset.sum_mul, hrowSum u]
        ring
      have h2 : ∑ w : Fin k × Fin 6, (ℓ : ℤ) * (1 : Matrix (Fin k × Fin 6) (Fin k × Fin 6) ℤ) u w = (ℓ : ℤ) := by
        rw [← Finset.mul_sum, Finset.sum_eq_single u]
        · simp [Matrix.one_apply]
        · intro w _ hne; simp [Matrix.one_apply, hne.symm]
        · intro hm; exact absurd (Finset.mem_univ u) hm
      rw [h1, h2]; ring
    have hBsq_mulVec : Bsq.mulVec v = (aℓ ^ 2 - (ℓ : ℤ)) • v := by
      dsimp only [Bsq]
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hmulVec, Matrix.mulVec_smul, hmulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, ← sub_smul]
      congr 1; ring
    exact ⟨hsymm, hnonneg, hrowSum, hmulVec, hram, hfrey4, htr, hBsq_nonneg, hBsq_rowSum, hBsq_mulVec⟩
  · intro ℓ₁ ℓ₂
    unfold heckeBrandtOp
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    ext u w
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

end CommutingHeckeBlowup

section GenusTwoCMTwistReduction

/-! ## Section 2: CM 뒤틀림 정량 소인수 지지 정리 & 단일 종수-2 CM 가족 정량 환원 -/

/-- **정리 91.2 (`cmTwist_abc_radical_bound` — 무손실 CM 뒤틀림 소인수 지지 정리)**:
임의의 $p \ge 1$, $d \ge 1$, 그리고 $C_{p, d} : u^2 + 4 d t^p = 1$ 위의 임의의 유리점 $(u, t) \in \mathbb{Q}^2$ ($t > 0$)에 대해,
서로소 양의 정수 $a + b = c$ 및 양의 정수 $M \ge 1$이 존재하여:
1. $u.\mathrm{den} \le c \le 2 \cdot u.\mathrm{den}$,
2. $\operatorname{rad}(a b c) \mid \operatorname{rad}(2 d) \cdot M$,
3. $M^p \le c^4$!
따라서 $(\operatorname{rad}(a b c) : \mathbb{R}) \le (\operatorname{rad}(2 d) : \mathbb{R}) \cdot (c : \mathbb{R})^{4 / p}$가 무손실로 성립한다! -/
theorem cmTwist_abc_radical_bound {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d)
    {u t : ℚ} (ht : 0 < t) (hon : u ^ 2 + 4 * (d : ℚ) * t ^ p = 1) :
    ∃ a b c M : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a.Coprime b ∧ a + b = c ∧
      u.den ≤ c ∧ c ≤ 2 * u.den ∧ 1 ≤ M ∧
      rad (a * b * c) ∣ rad (2 * d) * M ∧ M ^ p ≤ c ^ 4 := by
  have hs_pos : 0 < u.den := u.den_pos
  have hu_sq_lt : u ^ 2 < 1 := by
    have hpos : (0 : ℚ) < 4 * (d : ℚ) * t ^ p := by positivity
    linarith only [hon, hpos]
  have hu_abs_lt : |u| < 1 := by
    nlinarith only [sq_abs u, hu_sq_lt, abs_nonneg u]
  have hnum_lt : u.num.natAbs < u.den := by
    have h1 : (u.num.natAbs : ℚ) / (u.den : ℚ) < 1 := by
      have hcast : |u| = (u.num.natAbs : ℚ) / (u.den : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den u]
        rw [abs_div, abs_of_pos (a := (u.den : ℚ)) (Nat.cast_pos.mpr hs_pos)]
        congr 1
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rwa [← hcast]
    have h2 : (u.num.natAbs : ℚ) < (u.den : ℚ) := (div_lt_one (Nat.cast_pos.mpr hs_pos)).mp h1
    exact_mod_cast h2
  set s : ℕ := u.den
  set r : ℤ := u.num
  have hr_abs : |r| < (s : ℤ) := by
    have h1 : (r.natAbs : ℤ) < (s : ℤ) := by exact_mod_cast hnum_lt
    rwa [← Int.abs_eq_natAbs] at h1
  have ha0_pos_z : 0 < (s : ℤ) + r := by linarith only [(abs_lt.mp hr_abs).1]
  have hb0_pos_z : 0 < (s : ℤ) - r := by linarith only [(abs_lt.mp hr_abs).2]
  set a₀ : ℕ := ((s : ℤ) + r).toNat
  set b₀ : ℕ := ((s : ℤ) - r).toNat
  have ha0_cast : (a₀ : ℤ) = (s : ℤ) + r := Int.toNat_of_nonneg ha0_pos_z.le
  have hb0_cast : (b₀ : ℤ) = (s : ℤ) - r := Int.toNat_of_nonneg hb0_pos_z.le
  have ha0_pos : 0 < a₀ := by omega
  have hb0_pos : 0 < b₀ := by omega
  have hab0_sum : a₀ + b₀ = 2 * s := by omega
  set g₀ : ℕ := Nat.gcd a₀ b₀
  have hg0_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left b₀ ha0_pos
  have hg0_dvd_2 : g₀ ∣ 2 := by
    have hga : g₀ ∣ a₀ := Nat.gcd_dvd_left a₀ b₀
    have hgb : g₀ ∣ b₀ := Nat.gcd_dvd_right a₀ b₀
    have hg2s : g₀ ∣ 2 * s := by rw [← hab0_sum]; exact Nat.dvd_add hga hgb
    have hg2r : (g₀ : ℤ) ∣ 2 * r := by
      have h1 : (g₀ : ℤ) ∣ (a₀ : ℤ) := Int.natCast_dvd_natCast.mpr hga
      have h2 : (g₀ : ℤ) ∣ (b₀ : ℤ) := Int.natCast_dvd_natCast.mpr hgb
      have hsub : (a₀ : ℤ) - (b₀ : ℤ) = 2 * r := by linarith only [ha0_cast, hb0_cast]
      rw [← hsub]; exact dvd_sub h1 h2
    have hg2ra : g₀ ∣ 2 * r.natAbs := by
      have h1 : (g₀ : ℤ) ∣ (2 * r).natAbs := Int.dvd_natAbs.mpr hg2r
      have h2 : (2 * r).natAbs = 2 * r.natAbs := by rw [Int.natAbs_mul]; norm_num
      rw [h2] at h1
      exact Int.natCast_dvd_natCast.mp h1
    have hcop_rs : r.natAbs.Coprime s := u.reduced
    have hgcd_eq : Nat.gcd (2 * r.natAbs) (2 * s) = 2 := by
      rw [Nat.gcd_mul_left, hcop_rs.gcd_eq_one, mul_one]
    rw [← hgcd_eq]
    exact Nat.dvd_gcd hg2ra hg2s
  have hg0_le2 : g₀ ≤ 2 := Nat.le_of_dvd (by norm_num) hg0_dvd_2
  set a : ℕ := a₀ / g₀
  set b : ℕ := b₀ / g₀
  set c : ℕ := (2 * s) / g₀
  have ha_mul : g₀ * a = a₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left a₀ b₀)
  have hb_mul : g₀ * b = b₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a₀ b₀)
  have hc_mul : g₀ * c = 2 * s := Nat.mul_div_cancel' (dvd_trans hg0_dvd_2 (dvd_mul_right 2 s))
  have ha_pos : 0 < a := by nlinarith only [ha_mul, ha0_pos, hg0_pos]
  have hb_pos : 0 < b := by nlinarith only [hb_mul, hb0_pos, hg0_pos]
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg0_pos
  have habc : a + b = c := by nlinarith only [ha_mul, hb_mul, hc_mul, hab0_sum, hg0_pos]
  have hc_pos : 0 < c := by omega
  have hs_le_c : s ≤ c := by nlinarith only [hc_mul, hg0_le2]
  have hc_le_2s : c ≤ 2 * s := by nlinarith only [hc_mul, hg0_pos]
  -- Extract exact integer identity `4 * d * s^2 * pt^p = g₀^2 * a * b * qt^p`!
  set pt : ℕ := t.num.natAbs
  set qt : ℕ := t.den
  have hpt_pos : 0 < pt := by
    have hnum_pos : 0 < t.num := Rat.num_pos.mpr ht
    omega
  have hqt_pos : 0 < qt := t.den_pos
  have hcop_pq : pt.Coprime qt := t.reduced
  have ht_cast : t = (pt : ℚ) / (qt : ℚ) := by
    have hnum_nn : 0 ≤ t.num := (Rat.num_pos.mpr ht).le
    have hnum_eq : (pt : ℤ) = t.num := Int.natAbs_of_nonneg hnum_nn
    rw [← Rat.num_div_den t]
    congr 1
    exact_mod_cast hnum_eq.symm
  have hkey_nat : 4 * d * s ^ 2 * pt ^ p = g₀ ^ 2 * (a * b) * qt ^ p := by
    have hq_id : ((4 * d * s ^ 2 * pt ^ p : ℕ) : ℚ) = ((g₀ ^ 2 * (a * b) * qt ^ p : ℕ) : ℚ) := by
      have hs_ne : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
      have hqt_ne : (qt : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqt_pos.ne'
      have hu_eq : u = (r : ℚ) / (s : ℚ) := (Rat.num_div_den u).symm
      rw [hu_eq, ht_cast, div_pow, div_pow] at hon
      have hclear : (r : ℚ) ^ 2 * (qt : ℚ) ^ p + 4 * (d : ℚ) * (s : ℚ) ^ 2 * (pt : ℚ) ^ p =
          (s : ℚ) ^ 2 * (qt : ℚ) ^ p := by
        field_simp [hs_ne, hqt_ne] at hon
        linarith only [hon]
      have hab_eq : ((g₀ ^ 2 * (a * b) : ℕ) : ℚ) = (s : ℚ) ^ 2 - (r : ℚ) ^ 2 := by
        have hga : ((g₀ * a : ℕ) : ℚ) = (s : ℚ) + (r : ℚ) := by
          rw [ha_mul]; exact_mod_cast ha0_cast
        have hgb : ((g₀ * b : ℕ) : ℚ) = (s : ℚ) - (r : ℚ) := by
          rw [hb_mul]; exact_mod_cast hb0_cast
        calc ((g₀ ^ 2 * (a * b) : ℕ) : ℚ)
            = ((g₀ * a : ℕ) : ℚ) * ((g₀ * b : ℕ) : ℚ) := by push_cast; ring
          _ = ((s : ℚ) + (r : ℚ)) * ((s : ℚ) - (r : ℚ)) := by rw [hga, hgb]
          _ = (s : ℚ) ^ 2 - (r : ℚ) ^ 2 := by ring
      push_cast at hab_eq ⊢
      linear_combination hclear - (qt : ℚ) ^ p * hab_eq
    exact_mod_cast hq_id
  -- Define `qt' := ∏_{ℓ ∈ qt.primeFactors, ¬ ℓ ∣ 2*d} ℓ^(qt.factorization ℓ)` and `M := pt * qt'`!
  set S_qt : Finset ℕ := qt.primeFactors.filter (fun ℓ => ¬ ℓ ∣ 2 * d)
  set qt' : ℕ := ∏ ℓ ∈ S_qt, ℓ ^ qt.factorization ℓ
  have hqt'_pos : 0 < qt' := Finset.prod_pos fun ℓ hℓ =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1).pos _
  have hqt'_dvd_qt : qt' ∣ qt := by
    conv_rhs => rw [← (Nat.prod_primeFactors_pow_factorization hqt_pos.ne').symm]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun ℓ => ℓ ^ qt.factorization ℓ) (Finset.filter_subset _ _)
  have hqt'_cop_2d : qt'.Coprime (2 * d) := by
    refine Nat.coprime_of_dvd' fun ℓ hℓp hℓ1 hℓ2 => ?_
    have hex : ∃ q ∈ S_qt, ℓ ∣ q ^ qt.factorization q := by
      have hind : ∀ (S : Finset ℕ) (f : ℕ → ℕ), ℓ ∣ ∏ q ∈ S, f q → ∃ q ∈ S, ℓ ∣ f q := by
        intro S f
        induction S using Finset.induction_on with
        | empty => intro h; simp at h; exact absurd h hℓp.ne_one
        | insert a s' ha ih =>
          intro h
          rw [Finset.prod_insert ha] at h
          rcases hℓp.dvd_mul.mp h with hfa | hfs
          · exact ⟨a, Finset.mem_insert_self a s', hfa⟩
          · rcases ih hfs with ⟨q, hq, hfq⟩
            exact ⟨q, Finset.mem_insert_of_mem hq, hfq⟩
      exact hind S_qt (fun q => q ^ qt.factorization q) hℓ1
    rcases hex with ⟨q, hq, hℓq⟩
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have heq : ℓ = q := (Nat.prime_dvd_prime_iff_eq hℓp hqp).mp (hℓp.dvd_of_dvd_pow hℓq)
    subst heq
    exact absurd hℓ2 (Finset.mem_filter.mp hq).2
  have hqt'_cop_pt : qt'.Coprime pt := (hcop_pq.symm.coprime_dvd_left hqt'_dvd_qt)
  have hpt_pow_le : pt ^ p ≤ c ^ 2 := by
    have hcop_pow : (pt ^ p).Coprime (qt ^ p) := hcop_pq.pow p p
    have hdvd_rhs : pt ^ p ∣ g₀ ^ 2 * (a * b) * qt ^ p := ⟨4 * d * s ^ 2, by linarith only [hkey_nat]⟩
    have hdvd_gab : pt ^ p ∣ g₀ ^ 2 * (a * b) := hcop_pow.dvd_of_dvd_mul_right hdvd_rhs
    have hle1 : pt ^ p ≤ g₀ ^ 2 * (a * b) := Nat.le_of_dvd (by positivity) hdvd_gab
    have h4ab : 4 * (a * b) ≤ c ^ 2 := by
      have hsq : (0 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := sq_nonneg _
      have hcz : (c : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast habc.symm
      have hz : 4 * ((a : ℤ) * (b : ℤ)) ≤ (c : ℤ) ^ 2 := by nlinarith only [hsq, hcz]
      exact_mod_cast hz
    have hg0sq : g₀ ^ 2 ≤ 4 := by nlinarith only [hg0_le2]
    nlinarith only [hle1, h4ab, hg0sq]
  have hqt'_pow_le : qt' ^ p ≤ c ^ 2 := by
    have hdvd_lhs : qt' ^ p ∣ 4 * d * s ^ 2 * pt ^ p := by
      have h1 : qt' ^ p ∣ qt ^ p := pow_dvd_pow_of_dvd hqt'_dvd_qt p
      exact dvd_trans h1 ⟨g₀ ^ 2 * (a * b), by linarith only [hkey_nat]⟩
    have hcop_4d : (qt' ^ p).Coprime (4 * d) := by
      have h4d : 4 * d = 2 * (2 * d) := by ring
      rw [h4d]
      have hc2 : qt'.Coprime 2 := hqt'_cop_2d.coprime_dvd_right (dvd_mul_right 2 d)
      exact (hc2.mul_right hqt'_cop_2d).pow_left p
    have hcop_ptp : (qt' ^ p).Coprime (pt ^ p) := hqt'_cop_pt.pow p p
    have hdvd1 : qt' ^ p ∣ 4 * d * s ^ 2 := hcop_ptp.dvd_of_dvd_mul_right hdvd_lhs
    have hdvd2 : qt' ^ p ∣ s ^ 2 := hcop_4d.dvd_of_dvd_mul_left hdvd1
    have hle1 : qt' ^ p ≤ s ^ 2 := Nat.le_of_dvd (pow_pos hs_pos 2) hdvd2
    exact le_trans hle1 (Nat.pow_le_pow_left hs_le_c 2)
  set M : ℕ := pt * qt'
  have hM_pos : 1 ≤ M := Nat.mul_pos hpt_pos hqt'_pos
  have hMp_le : M ^ p ≤ c ^ 4 := by
    calc M ^ p = pt ^ p * qt' ^ p := mul_pow pt qt' p
      _ ≤ c ^ 2 * c ^ 2 := Nat.mul_le_mul hpt_pow_le hqt'_pow_le
      _ = c ^ 4 := by ring
  -- Every prime `ℓ ∣ a * b * c` divides `rad (2 * d) * M`!
  have hrad_dvd : rad (a * b * c) ∣ rad (2 * d) * M := by
    have hprime_dvd : ∀ ℓ ∈ (a * b * c).primeFactors, ℓ ∣ rad (2 * d) * M := fun ℓ hℓ => by
      have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
      have hℓabc : ℓ ∣ a * b * c := Nat.dvd_of_mem_primeFactors hℓ
      by_cases h2d : ℓ ∣ 2 * d
      · exact dvd_mul_of_dvd_left
          (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hℓp, h2d, by positivity⟩)) M
      · refine dvd_mul_of_dvd_right ?_ (rad (2 * d))
        have hℓ_n2 : ¬ ℓ ∣ 2 := fun h => h2d (dvd_mul_of_dvd_left h d)
        have hℓ_ng0 : ¬ ℓ ∣ g₀ := fun h => hℓ_n2 (dvd_trans h hg0_dvd_2)
        have hℓ_n4d : ¬ ℓ ∣ 4 * d := fun h => by
          have h4d : 4 * d = 2 * (2 * d) := by ring
          rw [h4d] at h
          rcases hℓp.dvd_mul.mp h with h2 | hd'
          · exact hℓ_n2 h2
          · exact h2d hd'
        rcases hℓp.dvd_mul.mp hℓabc with hℓab | hℓc
        · -- `ℓ ∣ a * b`: since `a, b` coprime and `a + b = c`, `¬ ℓ ∣ c`, hence `¬ ℓ ∣ s`, so `ℓ ∣ pt`!
          have hℓ_nc : ¬ ℓ ∣ c := fun hc_d => by
            rcases hℓp.dvd_mul.mp hℓab with hℓa | hℓb
            · have hℓb : ℓ ∣ b := (Nat.dvd_add_right hℓa).mp (habc.symm ▸ hc_d)
              exact hℓp.not_dvd_one (hcop ▸ Nat.dvd_gcd hℓa hℓb)
            · have hℓa : ℓ ∣ a := (Nat.dvd_add_left hℓb).mp (habc.symm ▸ hc_d)
              exact hℓp.not_dvd_one (hcop ▸ Nat.dvd_gcd hℓa hℓb)
          have hℓ_ns : ¬ ℓ ∣ s := fun hs_d => by
            have h2s : ℓ ∣ g₀ * c := hc_mul.symm ▸ dvd_mul_of_dvd_right hs_d 2
            rcases hℓp.dvd_mul.mp h2s with hg | hc_d
            · exact hℓ_ng0 hg
            · exact hℓ_nc hc_d
          have hℓ_lhs : ℓ ∣ 4 * d * s ^ 2 * pt ^ p := by
            rw [hkey_nat]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓab (g₀ ^ 2)) (qt ^ p)
          rcases hℓp.dvd_mul.mp hℓ_lhs with h1 | hptp
          · rcases hℓp.dvd_mul.mp h1 with h4 | hs2
            · exact absurd h4 hℓ_n4d
            · exact absurd (hℓp.dvd_of_dvd_pow hs2) hℓ_ns
          · exact dvd_mul_of_dvd_left (hℓp.dvd_of_dvd_pow hptp) qt'
        · -- `ℓ ∣ c` and `¬ ℓ ∣ 2 * d`: `ℓ ∣ s`, `¬ ℓ ∣ a * b`, hence `ℓ ∣ qt'`, so `ℓ ∣ M`!
          have hℓ_nab : ¬ ℓ ∣ a * b := fun hab_d => by
            rcases hℓp.dvd_mul.mp hab_d with hℓa | hℓb
            · have hℓb : ℓ ∣ b := (Nat.dvd_add_right hℓa).mp (habc.symm ▸ hℓc)
              exact hℓp.not_dvd_one (hcop ▸ Nat.dvd_gcd hℓa hℓb)
            · have hℓa : ℓ ∣ a := (Nat.dvd_add_left hℓb).mp (habc.symm ▸ hℓc)
              exact hℓp.not_dvd_one (hcop ▸ Nat.dvd_gcd hℓa hℓb)
          have hℓ_s : ℓ ∣ s := by
            have h2s : ℓ ∣ 2 * s := hc_mul ▸ dvd_mul_of_dvd_right hℓc g₀
            rcases hℓp.dvd_mul.mp h2s with h2 | hs
            · exact absurd h2 hℓ_n2
            · exact hs
          have hℓ_rhs : ℓ ∣ g₀ ^ 2 * (a * b) * qt ^ p := by
            rw [← hkey_nat]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hℓ_s (by norm_num)) (4 * d)) (pt ^ p)
          have hℓ_qt : ℓ ∣ qt := by
            rcases hℓp.dvd_mul.mp hℓ_rhs with h1 | hqtp
            · rcases hℓp.dvd_mul.mp h1 with hg2 | hab_d
              · exact absurd (hℓp.dvd_of_dvd_pow hg2) hℓ_ng0
              · exact absurd hab_d hℓ_nab
            · exact hℓp.dvd_of_dvd_pow hqtp
          have hℓ_S : ℓ ∈ S_qt := Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hℓp, hℓ_qt, hqt_pos.ne'⟩, h2d⟩
          have hℓ_qt' : ℓ ∣ qt' := by
            have hpow_dvd : ℓ ^ qt.factorization ℓ ∣ qt' :=
              Finset.dvd_prod_of_mem (fun q => q ^ qt.factorization q) hℓ_S
            have hexp_pos : 0 < qt.factorization ℓ :=
              Nat.Prime.factorization_pos_of_dvd hℓp hqt_pos.ne' hℓ_qt
            exact dvd_trans (dvd_pow_self ℓ hexp_pos.ne') hpow_dvd
          exact dvd_mul_of_dvd_right hℓ_qt' pt
    -- Squarefree product of distinct primes dividing `rad (2 * d) * M` divides `rad (2 * d) * M`!
    unfold rad
    have hsqf : ∀ (S : Finset ℕ), (∀ ℓ ∈ S, ℓ.Prime) → (∀ ℓ ∈ S, ℓ ∣ rad (2 * d) * M) →
        (∏ ℓ ∈ S, ℓ) ∣ rad (2 * d) * M := by
      intro S hSp hSd
      induction S using Finset.induction_on with
      | empty => simp
      | insert q s' hq_not ih =>
        rw [Finset.prod_insert hq_not]
        have hqp : q.Prime := hSp q (Finset.mem_insert_self q s')
        have hqd : q ∣ rad (2 * d) * M := hSd q (Finset.mem_insert_self q s')
        have hsd : (∏ ℓ ∈ s', ℓ) ∣ rad (2 * d) * M :=
          ih (fun ℓ hℓ => hSp ℓ (Finset.mem_insert_of_mem hℓ))
             (fun ℓ hℓ => hSd ℓ (Finset.mem_insert_of_mem hℓ))
        have hcop_qs : q.Coprime (∏ ℓ ∈ s', ℓ) :=
          Nat.Coprime.prod_right fun ℓ hℓ => by
            have hℓp : ℓ.Prime := hSp ℓ (Finset.mem_insert_of_mem hℓ)
            have hne : q ≠ ℓ := fun heq => hq_not (heq ▸ hℓ)
            exact (Nat.coprime_primes hqp hℓp).mpr hne
        exact hcop_qs.mul_dvd_of_dvd_of_dvd hqd hsd
    exact hsqf _ (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ) hprime_dvd
  exact ⟨a, b, c, M, ha_pos, hb_pos, hc_pos, hcop, habc, hs_le_c, hc_le_2s, hM_pos, hrad_dvd, hMp_le⟩

/-- **정리 91.3 (`abc_implies_cmTwist_effective_mordell` — `abc` $\implies$ 모든 $p \ge 5$ CM 뒤틀림 유효 Mordell)**:
임의의 고정된 $p \ge 5$ (특히 종수-2 곡선족 $C_{5, d} : u^2 + 4 d t^5 = 1$)에 대해,
`AbcConjecture`가 성립하면 임의의 $\varepsilon > 0$에 대해 상수 $K > 0$이 존재하여
모든 $d \ge 1$과 $C_{p, d}(\mathbb{Q})$ 위의 모든 점 $(u, t)$ ($t > 0$)에서
$$(u.\mathrm{den} : \mathbb{R}) < K \cdot (\operatorname{rad}(2 d) : \mathbb{R})^{\frac{p}{p - 4} + \varepsilon}$$
이 성립한다! -/
theorem abc_implies_cmTwist_effective_mordell {p : ℕ} (hp : 5 ≤ p) (habc : AbcConjecture) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ (d : ℕ), 1 ≤ d → ∀ (u t : ℚ), 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ p = 1 →
        (u.den : ℝ) < K * ((rad (2 * d) : ℝ) ^ (((p : ℝ) / ((p : ℝ) - 4)) + ε)) := by
  intro ε hε
  have hp_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp_r]
  have hp4_pos : (0 : ℝ) < (p : ℝ) - 4 := by linarith only [hp_r]
  -- Choose `δ > 0` small enough that `4*(1+δ) < p` and `p*(1+δ)/(p - 4*(1+δ)) ≤ p/(p-4) + ε`!
  set δ : ℝ := min ((p : ℝ) - 4) (ε * ((p : ℝ) - 4) ^ 2) / (8 * (p : ℝ) ^ 2)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have hmin : 0 < min ((p : ℝ) - 4) (ε * ((p : ℝ) - 4) ^ 2) := lt_min hp4_pos (by positivity)
    positivity
  have hδ_le1 : 4 * δ ≤ ((p : ℝ) - 4) / 2 := by
    have h1 : min ((p : ℝ) - 4) (ε * ((p : ℝ) - 4) ^ 2) ≤ (p : ℝ) - 4 := min_le_left _ _
    have h2 : 4 * δ ≤ 4 * (((p : ℝ) - 4) / (8 * (p : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity)) (by norm_num)
    have h3 : 4 * (((p : ℝ) - 4) / (8 * (p : ℝ) ^ 2)) = ((p : ℝ) - 4) / (2 * (p : ℝ) ^ 2) := by
      field_simp [hp_pos.ne']; ring
    have h4 : ((p : ℝ) - 4) / (2 * (p : ℝ) ^ 2) ≤ ((p : ℝ) - 4) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hp_r, hp4_pos]
    linarith only [h2, h3, h4]
  have hden_ge : ((p : ℝ) - 4) / 2 ≤ (p : ℝ) - 4 * (1 + δ) := by linarith only [hδ_le1]
  have hden_pos : 0 < (p : ℝ) - 4 * (1 + δ) := lt_of_lt_of_le (by positivity) hden_ge
  have hexp_le : (p : ℝ) * (1 + δ) / ((p : ℝ) - 4 * (1 + δ)) ≤ (p : ℝ) / ((p : ℝ) - 4) + ε := by
    have hdiff : (p : ℝ) * (1 + δ) / ((p : ℝ) - 4 * (1 + δ)) - (p : ℝ) / ((p : ℝ) - 4) =
        (p : ℝ) ^ 2 * δ / (((p : ℝ) - 4 * (1 + δ)) * ((p : ℝ) - 4)) := by
      rw [div_sub_div _ _ hden_pos.ne' hp4_pos.ne']
      congr 1; ring
    have hδ_le2 : δ ≤ ε * ((p : ℝ) - 4) ^ 2 / (8 * (p : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    have hnum_le : (p : ℝ) ^ 2 * δ ≤ ε * (((p : ℝ) - 4 * (1 + δ)) * ((p : ℝ) - 4)) := by
      have h1 : (p : ℝ) ^ 2 * δ ≤ (p : ℝ) ^ 2 * (ε * ((p : ℝ) - 4) ^ 2 / (8 * (p : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hδ_le2 (by positivity)
      have h2 : (p : ℝ) ^ 2 * (ε * ((p : ℝ) - 4) ^ 2 / (8 * (p : ℝ) ^ 2)) =
          (1 / 8) * ε * ((p : ℝ) - 4) ^ 2 := by field_simp [hp_pos.ne']
      have h3 : (1 / 2) * ((p : ℝ) - 4) ^ 2 ≤ ((p : ℝ) - 4 * (1 + δ)) * ((p : ℝ) - 4) := by
        nlinarith only [hden_ge, hp4_pos]
      have hnn : 0 ≤ ε * ((p : ℝ) - 4) ^ 2 := by positivity
      nlinarith only [h1, h2, h3, hnn, hε]
    have hdiv_le : (p : ℝ) ^ 2 * δ / (((p : ℝ) - 4 * (1 + δ)) * ((p : ℝ) - 4)) ≤ ε := by
      rw [div_le_iff₀ (mul_pos hden_pos hp4_pos)]
      exact hnum_le
    linarith only [hdiff, hdiv_le]
  obtain ⟨K₀, hK0_pos, hK0⟩ := habc δ hδ_pos
  set α : ℝ := (p : ℝ) / ((p : ℝ) - 4 * (1 + δ))
  have hα_pos : 0 < α := div_pos hp_pos hden_pos
  refine ⟨K₀ ^ α, Real.rpow_pos_of_pos hK0_pos α, ?_⟩
  intro d hd u t ht hon
  obtain ⟨a, b, c, M, ha_pos, hb_pos, hc_pos, hcop, habc_sum, hu_le_c, _hc_le_2u, hM_pos, hrad_dvd, hMp_le⟩ :=
    cmTwist_abc_radical_bound (by omega : 1 ≤ p) hd ht hon
  have habc_bound : (c : ℝ) < K₀ * ((rad (a * b * c) : ℝ) ^ (1 + δ)) :=
    hK0 a b c ha_pos hb_pos hc_pos hcop habc_sum
  have hc_rpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc_pos
  have hR2d_pos_nat : 0 < rad (2 * d) := rad_pos (2 * d)
  have hR2d_rpos : (0 : ℝ) < (rad (2 * d) : ℝ) := Nat.cast_pos.mpr hR2d_pos_nat
  have hR2d_ge1 : (1 : ℝ) ≤ (rad (2 * d) : ℝ) := by exact_mod_cast hR2d_pos_nat
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_le_c4p : (M : ℝ) ≤ (c : ℝ) ^ ((4 : ℝ) / (p : ℝ)) := by
    have hMp_r : (M : ℝ) ^ p ≤ (c : ℝ) ^ (4 : ℕ) := by exact_mod_cast hMp_le
    have h1 := Real.rpow_le_rpow (by positivity) hMp_r (show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity)
    rw [← Real.rpow_natCast (M : ℝ) p, ← Real.rpow_mul hM_rpos.le,
        mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        ← Real.rpow_natCast (c : ℝ) 4, ← Real.rpow_mul hc_rpos.le] at h1
    simpa only [Nat.cast_ofNat, mul_one_div] using h1
  have hrad_le : (rad (a * b * c) : ℝ) ≤ (rad (2 * d) : ℝ) * (c : ℝ) ^ ((4 : ℝ) / (p : ℝ)) := by
    have hdvd_le : rad (a * b * c) ≤ rad (2 * d) * M :=
      Nat.le_of_dvd (Nat.mul_pos hR2d_pos_nat hM_pos) hrad_dvd
    have hr1 : (rad (a * b * c) : ℝ) ≤ (rad (2 * d) : ℝ) * (M : ℝ) := by exact_mod_cast hdvd_le
    exact le_trans hr1 (mul_le_mul_of_nonneg_left hM_le_c4p hR2d_rpos.le)
  have hrad_pow_le : (rad (a * b * c) : ℝ) ^ (1 + δ) ≤
      (rad (2 * d) : ℝ) ^ (1 + δ) * (c : ℝ) ^ (((4 : ℝ) / (p : ℝ)) * (1 + δ)) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le (by linarith only [hδ_pos] : (0 : ℝ) ≤ 1 + δ)
    rw [Real.mul_rpow hR2d_rpos.le (Real.rpow_nonneg hc_rpos.le _), ← Real.rpow_mul hc_rpos.le] at h1
    exact h1
  have hc_lt1 : (c : ℝ) < K₀ * (rad (2 * d) : ℝ) ^ (1 + δ) * (c : ℝ) ^ (((4 : ℝ) / (p : ℝ)) * (1 + δ)) := by
    calc (c : ℝ) < K₀ * (rad (a * b * c) : ℝ) ^ (1 + δ) := habc_bound
      _ ≤ K₀ * ((rad (2 * d) : ℝ) ^ (1 + δ) * (c : ℝ) ^ (((4 : ℝ) / (p : ℝ)) * (1 + δ))) :=
          mul_le_mul_of_nonneg_left hrad_pow_le hK0_pos.le
      _ = K₀ * (rad (2 * d) : ℝ) ^ (1 + δ) * (c : ℝ) ^ (((4 : ℝ) / (p : ℝ)) * (1 + δ)) := by ring
  have hc_inv_pos : 0 < (c : ℝ) ^ (1 - ((4 : ℝ) / (p : ℝ)) * (1 + δ)) := Real.rpow_pos_of_pos hc_rpos _
  have hc_split : (c : ℝ) ^ (1 - ((4 : ℝ) / (p : ℝ)) * (1 + δ)) * (c : ℝ) ^ (((4 : ℝ) / (p : ℝ)) * (1 + δ)) = (c : ℝ) := by
    rw [← Real.rpow_add hc_rpos, sub_add_cancel, Real.rpow_one]
  have hc_pow_lt : (c : ℝ) ^ (1 - ((4 : ℝ) / (p : ℝ)) * (1 + δ)) < K₀ * (rad (2 * d) : ℝ) ^ (1 + δ) := by
    have h1 : (c : ℝ) ^ (1 - ((4 : ℝ) / (p : ℝ)) * (1 + δ)) * (c : ℝ) ^ (((4 : ℝ) / (p : ℝ)) * (1 + δ)) <
        (K₀ * (rad (2 * d) : ℝ) ^ (1 + δ)) * (c : ℝ) ^ (((4 : ℝ) / (p : ℝ)) * (1 + δ)) := by
      rwa [hc_split]
    exact lt_of_mul_lt_mul_right h1 (Real.rpow_nonneg hc_rpos.le _)
  have hbase_lt := Real.rpow_lt_rpow hc_inv_pos.le hc_pow_lt hα_pos
  have hexp_mul_one : (1 - ((4 : ℝ) / (p : ℝ)) * (1 + δ)) * α = 1 := by
    dsimp only [α]; field_simp [hp_pos.ne', hden_pos.ne']
  rw [← Real.rpow_mul hc_rpos.le, hexp_mul_one, Real.rpow_one,
      Real.mul_rpow hK0_pos.le (Real.rpow_nonneg hR2d_rpos.le _),
      ← Real.rpow_mul hR2d_rpos.le] at hbase_lt
  have h1δ_α : (1 + δ) * α = (p : ℝ) * (1 + δ) / ((p : ℝ) - 4 * (1 + δ)) := by
    dsimp only [α]; ring
  rw [h1δ_α] at hbase_lt
  have hmono : (rad (2 * d) : ℝ) ^ ((p : ℝ) * (1 + δ) / ((p : ℝ) - 4 * (1 + δ))) ≤
      (rad (2 * d) : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 4) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hR2d_ge1 hexp_le
  have hu_le_cr : (u.den : ℝ) ≤ (c : ℝ) := by exact_mod_cast hu_le_c
  calc (u.den : ℝ) ≤ (c : ℝ) := hu_le_cr
    _ < K₀ ^ α * (rad (2 * d) : ℝ) ^ ((p : ℝ) * (1 + δ) / ((p : ℝ) - 4 * (1 + δ))) := hbase_lt
    _ ≤ K₀ ^ α * (rad (2 * d) : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 4) + ε) :=
        mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hK0_pos.le _)

/-- 임의의 `p ≥ 1`에 대해 `n = core * pw ^ p`로 분해하는 쿠머 분해 보조정리 (`core ∣ n`). -/
private lemma exists_kummer_decomp_rad (p n : ℕ) (_hp : 1 ≤ p) (hn : 0 < n) :
    ∃ core pw : ℕ, 0 < core ∧ 0 < pw ∧ n = core * pw ^ p ∧ core ∣ n := by
  let core : ℕ := ∏ q ∈ n.primeFactors, q ^ (n.factorization q % p)
  let pw : ℕ := ∏ q ∈ n.primeFactors, q ^ (n.factorization q / p)
  have hcore_pos : 0 < core := Finset.prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors hq).pos _
  have hpw_pos : 0 < pw := Finset.prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors hq).pos _
  have hmul : n = core * pw ^ p := by
    dsimp only [core, pw]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    conv_lhs => rw [← (Nat.prod_primeFactors_pow_factorization hn.ne').symm]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [← pow_mul, ← pow_add, Nat.mod_add_div']
  exact ⟨core, pw, hcore_pos, hpw_pos, hmul, ⟨pw ^ p, hmul⟩⟩

/-- 고정 `p ≥ 1`, 고정 `ε > 0`, 고정 `K > 0`에서의 단일 `C_{p, d}` 상계로부터 `abc` 부등식 도출. -/
private lemma abc_bound_of_cmTwist_single {p : ℕ} {ε K : ℝ}
    (hp : 1 ≤ p) (hε : 0 < ε) (hK_pos : 0 < K)
    (hK : ∀ (d : ℕ), 1 ≤ d → ∀ (u t : ℚ), 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ p = 1 →
      (u.den : ℝ) < K * ((rad (2 * d) : ℝ) ^ (1 + ε))) :
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → a + b = c →
      (c : ℝ) < (2 * K * (2 : ℝ) ^ (1 + ε)) * ((rad (a * b * c) : ℝ) ^ (1 + ε)) := by
  intro a b c ha hb hc hcop habc
  obtain ⟨a_p, A, hap_pos, hA_pos, ha_eq, hap_dvd⟩ := exists_kummer_decomp_rad p a hp ha
  obtain ⟨b_p, B, hbp_pos, hB_pos, hb_eq, hbp_dvd⟩ := exists_kummer_decomp_rad p b hp hb
  obtain ⟨c_p, C, hcp_pos, hC_pos, hc_eq, hcp_dvd⟩ := exists_kummer_decomp_rad p c hp hc
  set d : ℕ := a_p * b_p * c_p ^ (p - 1) * c_p ^ (p - 1)
  have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by dsimp only [d]; positivity)
  set u : ℚ := ((a : ℚ) - (b : ℚ)) / (c : ℚ)
  set t : ℚ := ((A : ℚ) * (B : ℚ)) / ((c_p : ℚ) ^ 2 * (C : ℚ) ^ 2)
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hon : u ^ 2 + 4 * (d : ℚ) * t ^ p = 1 := by
    have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    have hcp_ne : (c_p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcp_pos.ne'
    have hC_ne : (C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
    have ha_q : (a : ℚ) = (a_p : ℚ) * (A : ℚ) ^ p := by exact_mod_cast ha_eq
    have hb_q : (b : ℚ) = (b_p : ℚ) * (B : ℚ) ^ p := by exact_mod_cast hb_eq
    have hc_q : (c : ℚ) = (c_p : ℚ) * (C : ℚ) ^ p := by exact_mod_cast hc_eq
    have habc_q : (a : ℚ) + (b : ℚ) = (c : ℚ) := by exact_mod_cast habc
    have hcp_pow : ((c_p : ℚ) ^ (p - 1)) ^ 2 * (c_p : ℚ) ^ 2 = ((c_p : ℚ) ^ 2) ^ p := by
      rw [← pow_mul, ← pow_add, ← pow_mul]
      congr 1; omega
    have hprod_eq : 4 * (d : ℚ) * t ^ p = 4 * (a : ℚ) * (b : ℚ) / (c : ℚ) ^ 2 := by
      dsimp only [t, d]
      push_cast
      rw [div_pow, mul_pow, mul_pow, ← pow_mul (C : ℚ) 2 p, mul_comm 2 p, pow_mul (C : ℚ) p 2]
      field_simp [hc_ne, hcp_ne, hC_ne]
      rw [ha_q, hb_q, hc_q]
      calc (a_p : ℚ) * (b_p : ℚ) * ((c_p : ℚ) ^ (p - 1)) ^ 2 * (A : ℚ) ^ p * (B : ℚ) ^ p *
              ((c_p : ℚ) * (C : ℚ) ^ p) ^ 2
          = ((c_p : ℚ) ^ (p - 1)) ^ 2 * (c_p : ℚ) ^ 2 *
              (((C : ℚ) ^ p) ^ 2 * ((a_p : ℚ) * (A : ℚ) ^ p) * ((b_p : ℚ) * (B : ℚ) ^ p)) := by ring
        _ = ((c_p : ℚ) ^ 2) ^ p * ((C : ℚ) ^ p) ^ 2 *
              ((a_p : ℚ) * (A : ℚ) ^ p) * ((b_p : ℚ) * (B : ℚ) ^ p) := by rw [hcp_pow]; ring
    rw [hprod_eq]
    dsimp only [u]
    field_simp [hc_ne]
    rw [← habc_q]; ring
  have hu_bound := hK d hd_pos u t ht_pos hon
  have hc_le_2den : c ≤ 2 * u.den := by
    have hmul_q : (u.num : ℚ) * (c : ℚ) = ((a : ℤ) - (b : ℤ) : ℚ) * (u.den : ℚ) := by
      have hu_eq : (u.num : ℚ) / (u.den : ℚ) = ((a : ℚ) - (b : ℚ)) / (c : ℚ) := Rat.num_div_den u
      have hden_ne : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_pos.ne'
      have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
      field_simp [hden_ne, hc_ne] at hu_eq
      push_cast; linarith only [hu_eq]
    have hmul_z : u.num * (c : ℤ) = ((a : ℤ) - (b : ℤ)) * (u.den : ℤ) := by exact_mod_cast hmul_q
    have hmul_n : u.num.natAbs * c = ((a : ℤ) - (b : ℤ)).natAbs * u.den := by
      have h1 := congrArg Int.natAbs hmul_z
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h1
    have hcop_uc : Nat.gcd ((a : ℤ) - (b : ℤ)).natAbs c ∣ 2 := by
      set g := Nat.gcd ((a : ℤ) - (b : ℤ)).natAbs c
      have hg_diff : (g : ℤ) ∣ (a : ℤ) - (b : ℤ) :=
        Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
      have hg_sum : (g : ℤ) ∣ (a : ℤ) + (b : ℤ) := by
        have h1 : g ∣ c := Nat.gcd_dvd_right _ _
        rw [← habc] at h1; exact_mod_cast h1
      have hg_2a : (g : ℤ) ∣ 2 * (a : ℤ) := by
        have hadd := dvd_add hg_sum hg_diff
        rwa [show ((a : ℤ) + (b : ℤ)) + ((a : ℤ) - (b : ℤ)) = 2 * (a : ℤ) by ring] at hadd
      have hg_2b : (g : ℤ) ∣ 2 * (b : ℤ) := by
        have hsub := dvd_sub hg_sum hg_diff
        rwa [show ((a : ℤ) + (b : ℤ)) - ((a : ℤ) - (b : ℤ)) = 2 * (b : ℤ) by ring] at hsub
      have h2a_n : g ∣ 2 * a := by exact_mod_cast hg_2a
      have h2b_n : g ∣ 2 * b := by exact_mod_cast hg_2b
      have hgcd : Nat.gcd (2 * a) (2 * b) = 2 := by rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
      rw [← hgcd]; exact Nat.dvd_gcd h2a_n h2b_n
    have hdiv : c ∣ 2 * u.den := by
      set g := Nat.gcd ((a : ℤ) - (b : ℤ)).natAbs c
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hc
      have hcop_red : (((a : ℤ) - (b : ℤ)).natAbs / g).Coprime (c / g) :=
        Nat.coprime_div_gcd_div_gcd hg_pos
      have heq_red : u.num.natAbs * (c / g) = (((a : ℤ) - (b : ℤ)).natAbs / g) * u.den := by
        have hg1 : g * (((a : ℤ) - (b : ℤ)).natAbs / g) = ((a : ℤ) - (b : ℤ)).natAbs :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        have hg2 : g * (c / g) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
        have hmul_g : g * (u.num.natAbs * (c / g)) = g * ((((a : ℤ) - (b : ℤ)).natAbs / g) * u.den) := by
          calc g * (u.num.natAbs * (c / g)) = u.num.natAbs * (g * (c / g)) := by ring
            _ = u.num.natAbs * c := by rw [hg2]
            _ = ((a : ℤ) - (b : ℤ)).natAbs * u.den := hmul_n
            _ = (g * (((a : ℤ) - (b : ℤ)).natAbs / g)) * u.den := by rw [hg1]
            _ = g * ((((a : ℤ) - (b : ℤ)).natAbs / g) * u.den) := by ring
        exact Nat.eq_of_mul_eq_mul_left hg_pos hmul_g
      have hcg_dvd : c / g ∣ u.den :=
        hcop_red.symm.dvd_of_dvd_mul_left ⟨u.num.natAbs, by linarith only [heq_red]⟩
      have hcg_mul : g * (c / g) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have h1 : c ∣ g * u.den := by rw [← hcg_mul]; exact Nat.mul_dvd_mul_left g hcg_dvd
      exact dvd_trans h1 (Nat.mul_dvd_mul_right hcop_uc u.den)
    exact Nat.le_of_dvd (by positivity) hdiv
  have hrad_le : rad (2 * d) ≤ 2 * rad (a * b * c) := by
    have hsub : (2 * d).primeFactors ⊆ (2 * (a * b * c)).primeFactors := by
      intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqd : q ∣ 2 * d := Nat.dvd_of_mem_primeFactors hq
      refine Nat.mem_primeFactors.mpr ⟨hqp, ?_, by positivity⟩
      rcases hqp.dvd_mul.mp hqd with hq2 | hqd'
      · exact dvd_mul_of_dvd_left hq2 _
      · refine dvd_mul_of_dvd_right ?_ 2
        dsimp only [d] at hqd'
        rcases hqp.dvd_mul.mp hqd' with h1 | hcp2
        · rcases hqp.dvd_mul.mp h1 with h2 | hcp1
          · rcases hqp.dvd_mul.mp h2 with hap | hbp
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hap hap_dvd) b) c
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hbp hbp_dvd) a) c
          · exact dvd_mul_of_dvd_right (dvd_trans (hqp.dvd_of_dvd_pow hcp1) hcp_dvd) (a * b)
        · exact dvd_mul_of_dvd_right (dvd_trans (hqp.dvd_of_dvd_pow hcp2) hcp_dvd) (a * b)
    have h1 : rad (2 * d) ∣ rad (2 * (a * b * c)) := Finset.prod_dvd_prod_of_subset _ _ id hsub
    have h2 : rad (2 * (a * b * c)) ≤ 2 * rad (a * b * c) := by
      have hsub2 : (2 * (a * b * c)).primeFactors ⊆ insert 2 (a * b * c).primeFactors := by
        intro q hq
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        rcases hqp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with hq2 | hqabc
        · have heq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hq2
          rw [heq]; exact Finset.mem_insert_self 2 _
        · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hqp, hqabc, by positivity⟩)
      have hdvd2 : rad (2 * (a * b * c)) ∣ ∏ q ∈ insert 2 (a * b * c).primeFactors, q :=
        Finset.prod_dvd_prod_of_subset _ _ id hsub2
      have hle_ins : ∏ q ∈ insert 2 (a * b * c).primeFactors, q ≤ 2 * rad (a * b * c) := by
        by_cases h2m : 2 ∈ (a * b * c).primeFactors
        · rw [Finset.insert_eq_of_mem h2m]; unfold rad; omega
        · rw [Finset.prod_insert h2m]; rfl
      exact le_trans (Nat.le_of_dvd (Finset.prod_pos fun q hq => by
        rcases Finset.mem_insert.mp hq with rfl | hm
        · norm_num
        · exact (Nat.prime_of_mem_primeFactors hm).pos) hdvd2) hle_ins
    exact le_trans (Nat.le_of_dvd (rad_pos _) h1) h2
  have hc_r : (c : ℝ) ≤ 2 * (u.den : ℝ) := by exact_mod_cast hc_le_2den
  have hrad_r : (rad (2 * d) : ℝ) ≤ 2 * (rad (a * b * c) : ℝ) := by exact_mod_cast hrad_le
  have hpow_le : (rad (2 * d) : ℝ) ^ (1 + ε) ≤ (2 : ℝ) ^ (1 + ε) * (rad (a * b * c) : ℝ) ^ (1 + ε) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by linarith only [hε] : (0 : ℝ) ≤ 1 + ε)
    rwa [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at h1
  calc (c : ℝ) ≤ 2 * (u.den : ℝ) := hc_r
    _ < 2 * (K * (rad (2 * d) : ℝ) ^ (1 + ε)) := mul_lt_mul_of_pos_left hu_bound (by norm_num)
    _ ≤ 2 * (K * ((2 : ℝ) ^ (1 + ε) * (rad (a * b * c) : ℝ) ^ (1 + ε))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hK_pos.le) (by norm_num)
    _ = 2 * K * (2 : ℝ) ^ (1 + ε) * (rad (a * b * c) : ℝ) ^ (1 + ε) := by ring

/-- **정리 91.4 (`cmTwist_sharp_mordell_implies_abc` — 단일 차수 $p \ge 1$ 유효 Mordell $\implies$ 전체 `abc`)**:
임의의 고정된 $p \ge 1$ (특히 **단일 종수-2 가족** $C_{5, d} : u^2 + 4 d t^5 = 1$!)에 대해,
$C_{p, d}(\mathbb{Q})$ 위의 모든 점 $(u, t)$ ($t > 0$)가 $(u.\mathrm{den} : \mathbb{R}) < K \cdot (\operatorname{rad}(2 d) : \mathbb{R})^{1 + \varepsilon}$를
만족하면 전체 `AbcConjecture`가 무조건적으로 성립한다! -/
theorem cmTwist_sharp_mordell_implies_abc {p : ℕ} (hp : 1 ≤ p)
    (hMordell : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ (d : ℕ), 1 ≤ d → ∀ (u t : ℚ), 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ p = 1 →
        (u.den : ℝ) < K * ((rad (2 * d) : ℝ) ^ (1 + ε))) :
    AbcConjecture := by
  intro ε hε
  obtain ⟨K, hK_pos, hK⟩ := hMordell ε hε
  exact ⟨2 * K * (2 : ℝ) ^ (1 + ε), by positivity, abc_bound_of_cmTwist_single hp hε hK_pos hK⟩

/-- **따름정리 91.5 (`genus_two_cmTwist_sharp_mordell_implies_abc` — 단일 종수-2 가족 $C_{5, d}$ 환원)**:
단일 종수-2 CM 초타원 곡선족 $C_{5, d} : u^2 + 4 d t^5 = 1$ 위의 유효 Mordell 상계
$(u.\mathrm{den} : \mathbb{R}) < K \cdot (\operatorname{rad}(2 d) : \mathbb{R})^{1 + \varepsilon}$만으로
전체 `AbcConjecture`가 도출된다! -/
theorem genus_two_cmTwist_sharp_mordell_implies_abc
    (hG2 : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ (d : ℕ), 1 ≤ d → ∀ (u t : ℚ), 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1 →
        (u.den : ℝ) < K * ((rad (2 * d) : ℝ) ^ (1 + ε))) :
    AbcConjecture :=
  cmTwist_sharp_mordell_implies_abc (p := 5) (by norm_num) hG2

/-- **정리 91.6 (`abc_iff_asymptotic_cmTwist_effective_mordell` — 점근적 CM 뒤틀림 유효 Mordell 정확 양방향 동치)**:
$$\texttt{AbcConjecture} \iff
  \forall \varepsilon > 0,\ \exists p_0 \ge 5,\ \forall p \ge p_0,\ \exists K > 0,\ \forall d \ge 1,\
  \forall (u, t) \in C_{p, d}(\mathbb{Q})\ (t > 0),\
  (u.\mathrm{den} : \mathbb{R}) < K \cdot (\operatorname{rad}(2 d) : \mathbb{R})^{1 + \varepsilon}!$$ -/
theorem abc_iff_asymptotic_cmTwist_effective_mordell :
    AbcConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, 5 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p → ∃ K : ℝ, 0 < K ∧
        ∀ (d : ℕ), 1 ≤ d → ∀ (u t : ℚ), 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ p = 1 →
          (u.den : ℝ) < K * ((rad (2 * d) : ℝ) ^ (1 + ε)) := by
  constructor
  · intro habc ε hε
    set p₀ : ℕ := max 5 (⌈8 / ε⌉₊ + 5)
    refine ⟨p₀, le_max_left 5 _, fun p hp => ?_⟩
    have hp5 : 5 ≤ p := le_trans (le_max_left 5 _) hp
    obtain ⟨K, hK_pos, hK⟩ := abc_implies_cmTwist_effective_mordell hp5 habc (ε / 2) (by positivity)
    refine ⟨K, hK_pos, fun d hd u t ht hon => ?_⟩
    have hbound := hK d hd u t ht hon
    have hR2d_ge1 : (1 : ℝ) ≤ (rad (2 * d) : ℝ) := by exact_mod_cast rad_pos (2 * d)
    have hexp : (p : ℝ) / ((p : ℝ) - 4) + ε / 2 ≤ 1 + ε := by
      have hp_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      have hp4_pos : (0 : ℝ) < (p : ℝ) - 4 := by linarith only [hp_r]
      have h8ε : 8 / ε ≤ (p : ℝ) - 4 := by
        have h1 : (⌈8 / ε⌉₊ : ℝ) + 5 ≤ (p : ℝ) := by
          exact_mod_cast le_trans (le_max_right 5 _) hp
        have h2 : 8 / ε ≤ (⌈8 / ε⌉₊ : ℝ) := Nat.le_ceil _
        linarith only [h1, h2]
      have h4_le : 4 / ((p : ℝ) - 4) ≤ ε / 2 := by
        rw [div_le_div_iff₀ hp4_pos (by norm_num)]
        have h1 := (div_le_iff₀ hε).mp h8ε
        linarith only [h1]
      have hsplit : (p : ℝ) / ((p : ℝ) - 4) = 1 + 4 / ((p : ℝ) - 4) := by
        field_simp [hp4_pos.ne']; ring
      linarith only [hsplit, h4_le]
    exact lt_of_lt_of_le hbound
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR2d_ge1 hexp) hK_pos.le)
  · intro hAsymp ε hε
    obtain ⟨p₀, hp0_ge5, hp0⟩ := hAsymp ε hε
    obtain ⟨K, hK_pos, hK⟩ := hp0 p₀ le_rfl
    exact ⟨2 * K * (2 : ℝ) ^ (1 + ε), by positivity,
      abc_bound_of_cmTwist_single (by omega : 1 ≤ p₀) hε hK_pos hK⟩

end GenusTwoCMTwistReduction

end AbcResearch
