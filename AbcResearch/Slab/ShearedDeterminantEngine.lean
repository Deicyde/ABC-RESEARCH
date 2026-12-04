import Mathlib

/-!
# 모듈 53: 전단 $2K \times 2K$ 이항-지수 행렬식 엔진 (`ShearedDeterminantEngine`)

이 모듈은 `1/3` 지수 장벽을 전역적으로 격파하기 위한 **완전 초등 전단(sheared) $2K \times 2K$
이항-지수 행렬식 엔진**을 `sorry` / `admit` / 커스텀 `axiom` 0개로 형식 증명한다.

## 핵심 특징
- $p$-진 로그/지수 함수, Philippon 영점 추정, Siegel 보조정리, Blichfeldt 측도론, Chebyshev 소수 정리를
  **전혀 사용하지 않는다!**
- 5개의 완전 자립적·조합론적/대수적 핵심 정리로 구성된다:
  1. **`choose_mul_choose_eq_sum`**:
     $$\binom{n}{k}\binom{n}{r} = \sum_{s = 0}^{r} \binom{k}{r - s}\binom{k + s}{k}\binom{n}{k + s}.$$
  2. **`det_sheared_2K_padic_val_ge`**:
     $p$-진 부치 하계 $\alpha \equiv 1 \pmod{p^m}$, $\beta \equiv 1 \pmod{p}$일 때,
     임의의 $2K$-열 부분행렬 $M_T$에 대해
     $$\exists v \in \mathbb{N},\quad 4 K m \le 4 v + m^2 \;\wedge\; v_p(\det M_T) \ge v.$$
  3. **`exists_nonzero_minor_sheared_2K`**:
     전단 지수 $i(j+1) - i(j) \in \{0, \mathrm{sgn}\}$ 및 $\beta \ne 1$, $\alpha^{\mathrm{sgn}}\beta \ne 1$일 때,
     $2K \times 4K$ 행렬에 $\det(M_T) \ne 0$인 $2K$-열 부분집합 $T \subseteq [-2K, 2K)$가 존재한다.
  4. **`sum_top_bot_frac_le`**:
     $|\xi| \le \frac{1}{1000}$, $x_j = \lfloor -\xi j + \frac{1}{2}\rfloor + \xi j \in (-\frac{1}{2}, \frac{1}{2}]$일 때,
     임의의 크기 $K$ 부분집합 $A, B \subseteq [-2K, 2K)$에 대해
     $$\sum_{j \in A} x_j - \sum_{j \in B} x_j \le \frac{14}{15} K + 1.$$
  5. **`exists_sheared_auxiliary_beta`**:
     비둘기집 원리만으로 $p$-진 근사 원소 $\beta = p_a^{u_1} p_b^{u_2} \frac{d_1}{d_2} \equiv 1 \pmod p$를 구성한다.
-/

namespace AbcResearch

open Nat Finset Matrix Polynomial
open scoped Classical

/-! ## Section 1: 이항계수 곱 전개 항등식 -/

section BinomialProduct

/-- 정리 53.1 (`choose_mul_choose_eq_sum`):
모든 자연수 $n, k, r$에 대해
$$\binom{n}{k}\binom{n}{r} = \sum_{s = 0}^{r} \binom{k}{r - s}\binom{k + s}{k}\binom{n}{k + s}.$$ -/
theorem choose_mul_choose_eq_sum (n k r : ℕ) :
    n.choose k * n.choose r =
      ∑ s ∈ Finset.range (r + 1), k.choose (r - s) * (k + s).choose k * n.choose (k + s) := by
  by_cases hkn : k ≤ n
  · have hv : n.choose r = ∑ s ∈ Finset.range (r + 1), (n - k).choose s * k.choose (r - s) := by
      have h1 := Nat.add_choose_eq (n - k) k r
      rw [Nat.sub_add_cancel hkn] at h1
      rw [h1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun s t => (n - k).choose s * k.choose t)]
    rw [hv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hmul : n.choose k * (n - k).choose s = n.choose (k + s) * (k + s).choose k := by
      have h1 := Nat.choose_mul (n := n) (Nat.le_add_right k s)
      rw [Nat.add_sub_cancel_left] at h1
      exact h1.symm
    calc n.choose k * ((n - k).choose s * k.choose (r - s))
        = (n.choose k * (n - k).choose s) * k.choose (r - s) := by ring
      _ = (n.choose (k + s) * (k + s).choose k) * k.choose (r - s) := by rw [hmul]
      _ = k.choose (r - s) * (k + s).choose k * n.choose (k + s) := by ring
  · have hlt : n < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
    symm
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Nat.choose_eq_zero_of_lt (by omega : n < k + s), mul_zero]

end BinomialProduct

/-! ## Section 2: 유리수 $p$-진 부치 하계 술어 `QValGe` 및 전단 행렬식 $p$-진 하계 -/

section PadicShearedDet

/-- 유리수 $x \in \mathbb{Q}$가 $v_p(x) \ge v$를 만족함의 초등 정의:
$x = p^v \cdot a / b$ ($a \in \mathbb{Z}$, $b \in \mathbb{N}_{>0}$, $p \nmid b$). -/
def QValGe (p v : ℕ) (x : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ 0 < b ∧ x = (p : ℚ) ^ v * (a : ℚ) / (b : ℚ)

lemma QValGe_zero (p v : ℕ) (hp : p.Prime) : QValGe p v 0 :=
  ⟨0, 1, hp.not_dvd_one, Nat.one_pos, by simp⟩

lemma QValGe_int (p : ℕ) (hp : p.Prime) (a : ℤ) : QValGe p 0 (a : ℚ) :=
  ⟨a, 1, hp.not_dvd_one, Nat.one_pos, by simp⟩

lemma QValGe_nat (p : ℕ) (hp : p.Prime) (n : ℕ) : QValGe p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, hp.not_dvd_one, Nat.one_pos, by simp⟩

lemma QValGe_mono {p v₁ v₂ : ℕ} {x : ℚ} (hle : v₂ ≤ v₁) (hx : QValGe p v₁ x) :
    QValGe p v₂ x := by
  rcases hx with ⟨a, b, hpb, hb, rfl⟩
  refine ⟨(p : ℤ) ^ (v₁ - v₂) * a, b, hpb, hb, ?_⟩
  push_cast
  have hpow : (p : ℚ) ^ v₁ = (p : ℚ) ^ v₂ * (p : ℚ) ^ (v₁ - v₂) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow]; ring

lemma QValGe_neg {p v : ℕ} {x : ℚ} (hx : QValGe p v x) : QValGe p v (-x) := by
  rcases hx with ⟨a, b, hpb, hb, rfl⟩
  exact ⟨-a, b, hpb, hb, by push_cast; ring⟩

lemma QValGe_add {p v : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : QValGe p v x) (hy : QValGe p v y) : QValGe p v (x + y) := by
  rcases hx with ⟨a₁, b₁, hpb₁, hb₁, rfl⟩
  rcases hy with ⟨a₂, b₂, hpb₂, hb₂, rfl⟩
  refine ⟨a₁ * (b₂ : ℤ) + a₂ * (b₁ : ℤ), b₁ * b₂,
    fun hd => (hp.dvd_mul.mp hd).elim hpb₁ hpb₂, Nat.mul_pos hb₁ hb₂, ?_⟩
  have hb₁' : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁.ne'
  have hb₂' : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂.ne'
  push_cast
  field_simp [hb₁', hb₂']

lemma QValGe_sub {p v : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : QValGe p v x) (hy : QValGe p v y) : QValGe p v (x - y) := by
  rw [sub_eq_add_neg]; exact QValGe_add hp hx (QValGe_neg hy)

lemma QValGe_mul {p v₁ v₂ : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : QValGe p v₁ x) (hy : QValGe p v₂ y) : QValGe p (v₁ + v₂) (x * y) := by
  rcases hx with ⟨a₁, b₁, hpb₁, hb₁, rfl⟩
  rcases hy with ⟨a₂, b₂, hpb₂, hb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, fun hd => (hp.dvd_mul.mp hd).elim hpb₁ hpb₂, Nat.mul_pos hb₁ hb₂, ?_⟩
  push_cast; rw [pow_add]; ring

lemma QValGe_pow {p v : ℕ} (hp : p.Prime) {x : ℚ} (hx : QValGe p v x) (k : ℕ) :
    QValGe p (v * k) (x ^ k) := by
  induction k with
  | zero => simpa using QValGe_nat p hp 1
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact QValGe_mul hp ih hx

lemma QValGe_zpow_zero {p : ℕ} (hp : p.Prime) {x : ℚ}
    (hx : QValGe p 0 x) (hxinv : QValGe p 0 x⁻¹) (i : ℤ) : QValGe p 0 (x ^ i) := by
  cases i with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    simpa only [zero_mul] using QValGe_pow hp hx n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    simpa only [zero_mul] using QValGe_pow hp hxinv (n + 1)

lemma QValGe_sum {ι : Type*} {p v : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, QValGe p v (f i)) : QValGe p v (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using QValGe_zero p v hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact QValGe_add hp (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma QValGe_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (v : ι → ℕ) (f : ι → ℚ)
    (hf : ∀ i ∈ s, QValGe p (v i) (f i)) : QValGe p (∑ i ∈ s, v i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using QValGe_nat p hp 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact QValGe_mul hp (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- $\alpha \equiv 1 \pmod{p^m}$이고 $\alpha, \alpha^{-1} \in \mathbb{Z}_{(p)}$이면
모든 정수 $i \in \mathbb{Z}$에 대해 $\alpha^i \equiv 1 \pmod{p^m}$. -/
lemma QValGe_zpow_sub_one {p m : ℕ} (hp : p.Prime) {α : ℚ} (hα_ne : α ≠ 0)
    (hα0 : QValGe p 0 α) (hαinv0 : QValGe p 0 α⁻¹) (hαm : QValGe p m (α - 1)) (i : ℤ) :
    QValGe p m (α ^ i - 1) := by
  have hnat : ∀ n : ℕ, QValGe p m (α ^ n - 1) := fun n => by
    induction n with
    | zero => simpa using QValGe_zero p m hp
    | succ n ih =>
      have hrew : α ^ (n + 1) - 1 = (α ^ n - 1) * α + (α - 1) := by ring
      rw [hrew]
      refine QValGe_add hp ?_ hαm
      simpa only [add_zero] using QValGe_mul hp ih hα0
  cases i with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat n
  | negSucc n =>
    have hrew : α ^ Int.negSucc n - 1 = -(α ^ Int.negSucc n * (α ^ (n + 1) - 1)) := by
      rw [zpow_negSucc]
      have hne : α ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hα_ne
      field_simp [hne]; ring
    rw [hrew]
    refine QValGe_neg ?_
    simpa only [zero_add] using QValGe_mul hp (QValGe_zpow_zero hp hα0 hαinv0 (Int.negSucc n)) (hnat (n + 1))

/-- 행별 $p$-진 부치 하계로부터 행렬식의 $p$-진 부치 하계를 도출한다. -/
lemma QValGe_det_of_rows {n p : ℕ} (hp : p.Prime) (M : Matrix (Fin n) (Fin n) ℚ)
    (r : Fin n → ℕ) (hM : ∀ i j, QValGe p (r i) (M i j)) :
    QValGe p (∑ i : Fin n, r i) M.det := by
  rw [Matrix.det_apply]
  refine QValGe_sum hp Finset.univ _ fun σ _ => ?_
  have hprod : QValGe p (∑ i : Fin n, r i) (∏ i : Fin n, M (σ i) i) := by
    have hsum_eq : ∑ i : Fin n, r (σ i) = ∑ i : Fin n, r i :=
      Equiv.sum_comp σ r
    rw [← hsum_eq]
    exact QValGe_prod hp Finset.univ (fun i => r (σ i)) (fun i => M (σ i) i) fun i _ => hM (σ i) i
  have hsgn : QValGe p 0 ((Equiv.Perm.sign σ : ℤ) : ℚ) := QValGe_int p hp _
  rw [Units.smul_def, zsmul_eq_mul]
  simpa only [zero_add] using QValGe_mul hp hsgn hprod

/-- 정수가 `QValGe p v`를 만족하면 $p^v$로 나누어떨어진다. -/
lemma int_dvd_of_QValGe {p v : ℕ} (hp : p.Prime) {N : ℤ} (h : QValGe p v (N : ℚ)) :
    (p : ℤ) ^ v ∣ N := by
  rcases h with ⟨a, b, hpb, hb, heq⟩
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hq : (N : ℚ) * (b : ℚ) = (p : ℚ) ^ v * (a : ℚ) := by
    rw [heq]; field_simp [hb_ne]
  have hz : N * (b : ℤ) = (p : ℤ) ^ v * a := by exact_mod_cast hq
  have hcop : IsCoprime ((p : ℤ) ^ v) (b : ℤ) := by
    have hnat : Nat.Coprime (p ^ v) b := (hp.coprime_iff_not_dvd.mpr hpb).pow_left v
    exact_mod_cast hnat.isCoprime
  have hdvd_mul : (p : ℤ) ^ v ∣ N * (b : ℤ) := ⟨a, hz⟩
  exact hcop.dvd_of_dvd_mul_right hdvd_mul

/-- 전단 $2K \times 2K$ 이항-지수 행렬 정의:
- 상단 $K$행 ($r < K$): $\binom{T(c) + 2K}{r}$
- 하단 $K$행 ($K \le r < 2K$): $\binom{T(c) + 2K}{r - K} \cdot \alpha^{i(T(c))} \cdot \beta^{T(c)}$. -/
noncomputable def shearedMatrix (K : ℕ) (α β : ℚ) (i : ℤ → ℤ) (T : Fin (2 * K) → ℤ) :
    Matrix (Fin (2 * K)) (Fin (2 * K)) ℚ :=
  fun r c =>
    if h : r.val < K then
      ((T c + 2 * (K : ℤ)).toNat.choose r.val : ℚ)
    else
      ((T c + 2 * (K : ℤ)).toNat.choose (r.val - K) : ℚ) * α ^ (i (T c)) * β ^ (T c)

/-- 두 행이 한 행벡터의 스칼라배이면 행렬식은 $0$이다. -/
private lemma det_eq_zero_of_two_rows_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) {a₁ a₂ : ℚ} {v : Fin n → ℚ}
    (hr₁ : M r₁ = a₁ • v) (hr₂ : M r₂ = a₂ • v) : M.det = 0 := by
  by_cases ha₁ : a₁ = 0
  · refine Matrix.det_eq_zero_of_row_eq_zero r₁ fun j => ?_
    have := congr_fun hr₁ j; simp [ha₁] at this; exact this
  · have hlin : M r₂ = (a₂ / a₁) • M r₁ := by
      ext j
      have h1 := congr_fun hr₁ j
      have h2 := congr_fun hr₂ j
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      rw [h1, h2]; field_simp [ha₁]
    have hdep : ¬ LinearIndependent ℚ M := by
      intro hli
      have hcomb := (Fintype.linearIndependent_iff.mp hli)
        (fun i => if i = r₂ then (1 : ℚ) else if i = r₁ then -(a₂ / a₁) else 0)
      have hsum : ∑ i : Fin n, (if i = r₂ then (1 : ℚ) else if i = r₁ then -(a₂ / a₁) else 0) • M i = 0 := by
        have h1 : ∑ i : Fin n, (if i = r₂ then (1 : ℚ) else if i = r₁ then -(a₂ / a₁) else 0) • M i =
            (1 : ℚ) • M r₂ + (-(a₂ / a₁)) • M r₁ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₂)]
          have hr₁_mem : r₁ ∈ Finset.univ.erase r₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r₁⟩
          rw [← Finset.add_sum_erase _ _ hr₁_mem]
          simp only [ite_true, hne, ite_false]
          have hrest : ∑ x ∈ (Finset.univ.erase r₂).erase r₁,
              (if x = r₂ then (1 : ℚ) else if x = r₁ then -(a₂ / a₁) else 0) • M x = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            have hx1 : x ≠ r₁ := (Finset.mem_erase.mp hx).1
            have hx2 : x ≠ r₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [hx1, hx2]
          rw [hrest, add_zero]
        rw [h1, hlin, one_smul, neg_smul, add_neg_cancel]
      have h0 := hcomb hsum r₂
      simp at h0
    exact Matrix.det_eq_zero_of_not_linearIndependent_rows hdep

private lemma det_updateRow_finset_sum {n : ℕ} {α : Type*}
    (M : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) (s : Finset α) (v : α → Fin n → ℚ) :
    (M.updateRow i (∑ c ∈ s, v c)).det = ∑ c ∈ s, (M.updateRow i (v c)).det := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.det_updateRow_add, ih]

/-- 행렬의 마지막 $K$행이 합 $\sum_{c \in S} V(k, c)$ 꼴일 때,
다중선형성에 의해 $\det(M) = \sum_{f : \mathrm{Fin}\, K \to S} \det(M^{(f)})$로 전개된다. -/
private lemma det_expand_bottom_rows {K C : ℕ}
    (topRows : Fin K → Fin (2 * K) → ℚ)
    (botTerms : Fin K → Fin C → Fin (2 * K) → ℚ) :
    (Matrix.of fun r : Fin (2 * K) =>
      if h : r.val < K then topRows ⟨r.val, h⟩
      else ∑ c : Fin C, botTerms ⟨r.val - K, by omega⟩ c).det =
    ∑ f : Fin K → Fin C,
      (Matrix.of fun r : Fin (2 * K) =>
        if h : r.val < K then topRows ⟨r.val, h⟩
        else botTerms ⟨r.val - K, by omega⟩ (f ⟨r.val - K, by omega⟩)).det := by
  -- Induct on the number `t ≤ K` of bottom rows expanded so far!
  suffices hgen : ∀ t : ℕ, (ht : t ≤ K) →
      (Matrix.of fun r : Fin (2 * K) =>
        if h : r.val < K then topRows ⟨r.val, h⟩
        else ∑ c : Fin C, botTerms ⟨r.val - K, by omega⟩ c).det =
      ∑ f : Fin t → Fin C,
        (Matrix.of fun r : Fin (2 * K) =>
          if h : r.val < K then topRows ⟨r.val, h⟩
          else if h2 : r.val - K < t then botTerms ⟨r.val - K, by omega⟩ (f ⟨r.val - K, h2⟩)
          else ∑ c : Fin C, botTerms ⟨r.val - K, by omega⟩ c).det by
    have hK := hgen K (le_refl K)
    rw [hK]
    refine Finset.sum_congr rfl fun f _ => ?_
    congr 1; ext r j
    simp only [Matrix.of_apply]
    by_cases h1 : r.val < K
    · simp [h1]
    · have h2 : r.val - K < K := by omega
      simp [h1, h2]
  intro t ht
  induction t with
  | zero =>
    rw [Fintype.sum_unique]
    congr 1
  | succ t ih =>
    rw [ih (Nat.le_of_succ_le ht)]
    have hexpand : ∀ f : Fin t → Fin C,
        (Matrix.of fun r : Fin (2 * K) =>
          if h : r.val < K then topRows ⟨r.val, h⟩
          else if h2 : r.val - K < t then botTerms ⟨r.val - K, by omega⟩ (f ⟨r.val - K, h2⟩)
          else ∑ c : Fin C, botTerms ⟨r.val - K, by omega⟩ c).det =
        ∑ c : Fin C,
          (Matrix.of fun r : Fin (2 * K) =>
            if h : r.val < K then topRows ⟨r.val, h⟩
            else if h2 : r.val - K < t + 1 then
              botTerms ⟨r.val - K, by omega⟩
                (if h3 : r.val - K < t then f ⟨r.val - K, h3⟩ else c)
            else ∑ c' : Fin C, botTerms ⟨r.val - K, by omega⟩ c').det := fun f => by
      let rowIdx : Fin (2 * K) := ⟨K + t, by omega⟩
      let M_base : Matrix (Fin (2 * K)) (Fin (2 * K)) ℚ := Matrix.of fun r =>
        if h : r.val < K then topRows ⟨r.val, h⟩
        else if h2 : r.val - K < t then botTerms ⟨r.val - K, by omega⟩ (f ⟨r.val - K, h2⟩)
        else ∑ c : Fin C, botTerms ⟨r.val - K, by omega⟩ c
      have hupd_eq : M_base = M_base.updateRow rowIdx (∑ c : Fin C, botTerms ⟨t, ht⟩ c) := by
        ext r j
        by_cases hr : r = rowIdx
        · subst hr
          simp [M_base, rowIdx]
        · simp [Matrix.updateRow_ne hr]
      rw [show (Matrix.of fun r : Fin (2 * K) =>
          if h : r.val < K then topRows ⟨r.val, h⟩
          else if h2 : r.val - K < t then botTerms ⟨r.val - K, by omega⟩ (f ⟨r.val - K, h2⟩)
          else ∑ c : Fin C, botTerms ⟨r.val - K, by omega⟩ c) = M_base from rfl]
      rw [hupd_eq, det_updateRow_finset_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1; ext r j
      by_cases hr : r = rowIdx
      · subst hr
        have hle : K + t ≤ t + K := by omega
        simp [rowIdx, Matrix.of_apply, hle]
      · have hne_val : r.val ≠ K + t := fun h => hr (Fin.ext h)
        rw [Matrix.updateRow_ne hr]
        simp only [M_base, Matrix.of_apply]
        by_cases h1 : r.val < K
        · simp [h1]
        · by_cases h2 : r.val - K < t
          · have h2' : r.val - K < t + 1 := by omega
            simp [h1, h2, h2']
          · have h2' : ¬ r.val - K < t + 1 := by omega
            simp [h1, h2, h2']
    simp_rw [hexpand]
    rw [← Fintype.sum_prod_type']
    let e : (Fin t → Fin C) × Fin C ≃ (Fin (t + 1) → Fin C) :=
      { toFun := fun p k => if hk : k.val < t then p.1 ⟨k.val, hk⟩ else p.2
        invFun := fun g => (fun k => g ⟨k.val, by omega⟩, g ⟨t, by omega⟩)
        left_inv := fun ⟨f, c⟩ => by
          ext k
          · simp [k.isLt]
          · simp
        right_inv := fun g => by
          ext k
          by_cases hk : k.val < t
          · simp [hk]
          · have hkt : k = ⟨t, by omega⟩ :=
              Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hk) k.isLt)
            simp [hkt] }
    refine Fintype.sum_equiv e _ _ fun ⟨f, c⟩ => ?_
    congr 1

/-- 상단 $K$행의 선형결합을 하단 $K$행에서 빼도 행렬식은 불변이다. -/
private lemma det_sub_top_lincomb {K : ℕ}
    (topRows : Fin K → Fin (2 * K) → ℚ)
    (botRows : Fin K → Fin (2 * K) → ℚ)
    (coeff : Fin K → Fin K → ℚ) :
    (Matrix.of fun r : Fin (2 * K) =>
      if h : r.val < K then topRows ⟨r.val, h⟩
      else botRows ⟨r.val - K, by omega⟩ -
        ∑ d : Fin K, coeff ⟨r.val - K, by omega⟩ d • topRows d).det =
    (Matrix.of fun r : Fin (2 * K) =>
      if h : r.val < K then topRows ⟨r.val, h⟩
      else botRows ⟨r.val - K, by omega⟩).det := by
  let L : Matrix (Fin (2 * K)) (Fin (2 * K)) ℚ := Matrix.of fun r s =>
    if hr : r.val < K then (if r = s then 1 else 0)
    else if hs : s.val < K then -coeff ⟨r.val - K, by omega⟩ ⟨s.val, hs⟩
    else (if r = s then 1 else 0)
  let M : Matrix (Fin (2 * K)) (Fin (2 * K)) ℚ := Matrix.of fun r =>
    if h : r.val < K then topRows ⟨r.val, h⟩
    else botRows ⟨r.val - K, by omega⟩
  have hLM : L * M = Matrix.of fun r : Fin (2 * K) =>
      if h : r.val < K then topRows ⟨r.val, h⟩
      else botRows ⟨r.val - K, by omega⟩ -
        ∑ d : Fin K, coeff ⟨r.val - K, by omega⟩ d • topRows d := by
    ext r j
    simp only [Matrix.mul_apply, L, M, Matrix.of_apply]
    by_cases hr : r.val < K
    · simp only [hr, ↓reduceDIte]
      rw [Finset.sum_eq_single r]
      · simp [hr]
      · intro s _ hs; simp [hs.symm]
      · intro h; exact absurd (Finset.mem_univ r) h
    · simp only [hr, ↓reduceDIte, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin (2 * K) => s.val < K)]
      have hpart2 : (∑ s ∈ Finset.univ.filter (fun s : Fin (2 * K) => ¬ s.val < K),
          (if hs : s.val < K then -coeff ⟨r.val - K, by omega⟩ ⟨s.val, hs⟩
            else if r = s then 1 else 0) *
          (if h : s.val < K then topRows ⟨s.val, h⟩ else botRows ⟨s.val - K, by omega⟩) j) =
          botRows ⟨r.val - K, by omega⟩ j := by
        rw [Finset.sum_eq_single r]
        · simp [hr]
        · intro s hs hsr
          have hge : ¬ s.val < K := (Finset.mem_filter.mp hs).2
          simp [hge, hsr.symm]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩) h
      have hpart1 : (∑ s ∈ Finset.univ.filter (fun s : Fin (2 * K) => s.val < K),
          (if hs : s.val < K then -coeff ⟨r.val - K, by omega⟩ ⟨s.val, hs⟩
            else if r = s then 1 else 0) *
          (if h : s.val < K then topRows ⟨s.val, h⟩ else botRows ⟨s.val - K, by omega⟩) j) =
          -(∑ d : Fin K, coeff ⟨r.val - K, by omega⟩ d * topRows d j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun s hs => (⟨s.val, (Finset.mem_filter.mp hs).2⟩ : Fin K))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ hab => Fin.ext (by have := congr_arg Fin.val hab; simpa using this))
          (fun d _ => ⟨⟨d.val, by have := d.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.isLt⟩, rfl⟩)
          (fun s hs => by
            have hlt : s.val < K := (Finset.mem_filter.mp hs).2
            simp only [hlt, ↓reduceDIte]; ring)
      rw [hpart1, hpart2]; ring
  have hL_tri : L.IsLowerTriangular := by
    intro r s hlt
    have hlt' : r.val < s.val := hlt
    simp only [L, Matrix.of_apply]
    have hne : r ≠ s := fun h => by subst h; exact lt_irrefl _ hlt'
    split_ifs with hr hs
    · simp [hne]
    · omega
    · simp [hne]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun r _ => ?_
    by_cases hr : r.val < K <;> simp [L, hr]
  rw [← hLM, Matrix.det_mul, hL_det, one_mul]

/-- 하단 $K$행 전체에 스칼라 $\lambda$를 곱하면 행렬식에 $\lambda^K$가 곱해진다. -/
private lemma det_scale_bottom_rows {K : ℕ} (lam : ℚ)
    (topRows : Fin K → Fin (2 * K) → ℚ)
    (botRows : Fin K → Fin (2 * K) → ℚ) :
    (Matrix.of fun r : Fin (2 * K) =>
      if h : r.val < K then topRows ⟨r.val, h⟩
      else lam • botRows ⟨r.val - K, by omega⟩).det =
    lam ^ K * (Matrix.of fun r : Fin (2 * K) =>
      if h : r.val < K then topRows ⟨r.val, h⟩
      else botRows ⟨r.val - K, by omega⟩).det := by
  let D : Matrix (Fin (2 * K)) (Fin (2 * K)) ℚ :=
    Matrix.diagonal fun r : Fin (2 * K) => if r.val < K then (1 : ℚ) else lam
  let M : Matrix (Fin (2 * K)) (Fin (2 * K)) ℚ := Matrix.of fun r =>
    if h : r.val < K then topRows ⟨r.val, h⟩
    else botRows ⟨r.val - K, by omega⟩
  have hDM : D * M = Matrix.of fun r : Fin (2 * K) =>
      if h : r.val < K then topRows ⟨r.val, h⟩
      else lam • botRows ⟨r.val - K, by omega⟩ := by
    ext r j
    simp only [D, M, Matrix.diagonal_mul, Matrix.of_apply]
    split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]
  have hD_det : D.det = lam ^ K := by
    rw [Matrix.det_diagonal]
    have hsplit : (∏ r : Fin (2 * K), if r.val < K then (1 : ℚ) else lam) =
        (∏ r ∈ Finset.univ.filter (fun r : Fin (2 * K) => r.val < K), (1 : ℚ)) *
        (∏ r ∈ Finset.univ.filter (fun r : Fin (2 * K) => ¬ r.val < K), lam) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin (2 * K) => r.val < K)]
      congr 1
      · refine Finset.prod_congr rfl fun r hr => ite_eq_left (Finset.mem_filter.mp hr).2
      · refine Finset.prod_congr rfl fun r hr => ite_eq_right (Finset.mem_filter.mp hr).2
    rw [hsplit, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have hcard : (Finset.univ.filter (fun r : Fin (2 * K) => ¬ r.val < K)).card = K := by
      calc (Finset.univ.filter (fun r : Fin (2 * K) => ¬ r.val < K)).card
          = (Finset.univ : Finset (Fin K)).card :=
            Finset.card_bij (fun r _ => (⟨r.val - K, by omega⟩ : Fin K))
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb hab => by
                have ha' : ¬ a.val < K := (Finset.mem_filter.mp ha).2
                have hb' : ¬ b.val < K := (Finset.mem_filter.mp hb).2
                have hv : a.val - K = b.val - K := congr_arg Fin.val hab
                exact Fin.ext (by omega))
              (fun k _ => ⟨⟨K + k.val, by have := k.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by simp)⟩)
        _ = K := by simp
    exact hcard
  rw [← hDM, Matrix.det_mul, hD_det]

/-- 유한집합 $S \subseteq \mathrm{Fin}\, K$에 대해 서로 다른 $d_k \ge K$ ($k \in S$)들의 합과
$k \in S$들의 합 차이는 $|S|^2$ 이상이다:
$$\sum_{k \in S} (d_k - k) \ge |S|^2.$$ -/
private lemma sum_distinct_ge_K_sub_le_sq {K : ℕ} (S : Finset (Fin K)) (d : Fin K → ℕ)
    (hge : ∀ k ∈ S, K ≤ d k) (hinj : Set.InjOn d S) :
    S.card ^ 2 + ∑ k ∈ S, k.val ≤ ∑ k ∈ S, d k := by
  set s := S.card
  -- Lower bound `∑_{k ∈ S} d k`: image `S.image d` has size `s` and all elements `≥ K`!
  have hlow : s * K + s * (s - 1) / 2 ≤ ∑ k ∈ S, d k := by
    have himg_sum : ∑ k ∈ S, d k = ∑ x ∈ S.image d, x := (Finset.sum_image (f := id) hinj).symm
    have himg_card : (S.image d).card = s := Finset.card_image_of_injOn hinj
    rw [himg_sum]
    -- Every `s`-element set of naturals `≥ K` has sum `≥ ∑_{j < s} (K + j)`!
    have hshift : ∑ x ∈ S.image d, x = s * K + ∑ x ∈ S.image d, (x - K) := by
      rw [← himg_card]
      calc ∑ x ∈ S.image d, x = ∑ x ∈ S.image d, (K + (x - K)) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
            exact (Nat.add_sub_of_le (hge k hk)).symm
        _ = (S.image d).card * K + ∑ x ∈ S.image d, (x - K) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    rw [hshift]
    have hsub_inj : Set.InjOn (fun x => x - K) (S.image d) := fun x hx y hy hxy => by
      rcases Finset.mem_image.mp hx with ⟨kx, hkx, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨ky, hky, rfl⟩
      dsimp only at hxy
      have h1 := hge kx hkx; have h2 := hge ky hky; omega
    have hT_sum : ∑ x ∈ S.image d, (x - K) = ∑ y ∈ (S.image d).image (fun x => x - K), y :=
      (Finset.sum_image (f := fun y : ℕ => y) hsub_inj).symm
    have hT_card : ((S.image d).image (fun x => x - K)).card = s :=
      (Finset.card_image_of_injOn hsub_inj).trans himg_card
    -- Any `s`-element finset `T ⊆ ℕ` satisfies `s*(s-1)/2 ≤ ∑ y ∈ T, y`!
    have hsum_nat : ∀ T : Finset ℕ, T.card * (T.card - 1) / 2 ≤ ∑ y ∈ T, y := fun T => by
      induction T using Finset.strongInduction with
      | H T ih =>
        by_cases hne : T.Nonempty
        · set M := T.max' hne
          have hM_mem : M ∈ T := Finset.max'_mem T hne
          have hcard_lt : (T.erase M).card < T.card := Finset.card_erase_lt_of_mem hM_mem
          have hih := ih (T.erase M) (Finset.erase_ssubset hM_mem)
          have hM_ge : T.card - 1 ≤ M := by
            have hsub : T ⊆ Finset.range (M + 1) := fun x hx =>
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' T x hx))
            have hc := Finset.card_le_card hsub
            rw [Finset.card_range] at hc; omega
          have hce : (T.erase M).card = T.card - 1 := Finset.card_erase_of_mem hM_mem
          rw [← Finset.add_sum_erase _ _ hM_mem]
          rw [hce] at hih
          have htri : T.card * (T.card - 1) / 2 = (T.card - 1) + (T.card - 1) * (T.card - 1 - 1) / 2 := by
            rcases T.card with _ | c
            · simp
            · simp only [Nat.add_sub_cancel]
              rcases c with _ | c'
              · simp
              · simp only [Nat.add_sub_cancel]
                have h2 : (c' + 2) * (c' + 1) = 2 * (c' + 1) + (c' + 1) * c' := by ring
                rw [h2, Nat.mul_add_div (by norm_num)]
          omega
        · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    have hbound := hsum_nat ((S.image d).image (fun x => x - K))
    rw [hT_card, ← hT_sum] at hbound
    omega
  -- Upper bound `∑_{k ∈ S} k.val`: `∑_{k ∈ S} (K - 1 - k.val) ≥ s*(s-1)/2`!
  have hup : ∑ k ∈ S, k.val + s * (s - 1) / 2 ≤ s * (K - 1) := by
    have hcomp : ∀ k ∈ S, k.val ≤ K - 1 := fun k _ => by omega
    have hsum_nat : ∀ T : Finset ℕ, T.card * (T.card - 1) / 2 ≤ ∑ y ∈ T, y := fun T => by
      induction T using Finset.strongInduction with
      | H T ih =>
        by_cases hne : T.Nonempty
        · set M := T.max' hne
          have hM_mem : M ∈ T := Finset.max'_mem T hne
          have hih := ih (T.erase M) (Finset.erase_ssubset hM_mem)
          have hM_ge : T.card - 1 ≤ M := by
            have hsub : T ⊆ Finset.range (M + 1) := fun x hx =>
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' T x hx))
            have hc := Finset.card_le_card hsub; rw [Finset.card_range] at hc; omega
          have hce : (T.erase M).card = T.card - 1 := Finset.card_erase_of_mem hM_mem
          rw [← Finset.add_sum_erase _ _ hM_mem]; rw [hce] at hih
          have htri : T.card * (T.card - 1) / 2 = (T.card - 1) + (T.card - 1) * (T.card - 1 - 1) / 2 := by
            rcases T.card with _ | c
            · simp
            · simp only [Nat.add_sub_cancel]
              rcases c with _ | c'
              · simp
              · simp only [Nat.add_sub_cancel]
                have h2 : (c' + 2) * (c' + 1) = 2 * (c' + 1) + (c' + 1) * c' := by ring
                rw [h2, Nat.mul_add_div (by norm_num)]
          omega
        · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    let f : Fin K → ℕ := fun k => K - 1 - k.val
    have hfinj : Set.InjOn f S := fun a _ b _ hab => by
      dsimp only [f] at hab; exact Fin.ext (by omega)
    have hfb := hsum_nat (S.image f)
    rw [Finset.card_image_of_injOn hfinj, Finset.sum_image (f := fun y : ℕ => y) hfinj] at hfb
    have hadd : ∑ k ∈ S, k.val + ∑ k ∈ S, f k = s * (K - 1) := by
      rw [← Finset.sum_add_distrib]
      calc ∑ k ∈ S, (k.val + f k) = ∑ _k ∈ S, (K - 1) :=
            Finset.sum_congr rfl fun k hk => by dsimp only [f]; have := hcomp k hk; omega
        _ = s * (K - 1) := by rw [Finset.sum_const, smul_eq_mul]
    change s * (s - 1) / 2 ≤ ∑ k ∈ S, f k at hfb
    omega
  -- Combine `hlow` and `hup`! Notice `2 * (s * (s - 1) / 2) = s * (s - 1)`!
  have h2tri : 2 * (s * (s - 1) / 2) = s * (s - 1) := by
    have heven : 2 ∣ s * (s - 1) := by
      rcases Nat.even_or_odd s with ⟨q, hq⟩ | ⟨q, hq⟩
      · rw [hq]; exact ⟨q * (q + q - 1), by ring⟩
      · rw [hq]; refine ⟨(2 * q + 1) * q, ?_⟩; simp; ring
    exact Nat.mul_div_cancel' heven
  by_cases hs0 : s = 0
  · simp [hs0, Finset.card_eq_zero.mp hs0]
  · have hK1 : 1 ≤ K := by
      have : 0 < S.card := Nat.pos_of_ne_zero hs0
      rcases Finset.card_pos.mp this with ⟨k, _⟩
      have := k.isLt; omega
    have hsq : s ^ 2 = s + 2 * (s * (s - 1) / 2) := by
      rw [h2tri]
      have : s * (s - 1) + s = s * s := by
        calc s * (s - 1) + s = s * (s - 1) + s * 1 := by ring
          _ = s * (s - 1 + 1) := (Nat.mul_add s (s - 1) 1).symm
          _ = s * s := by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hs0)]
      rw [sq]; omega
    have hKsub : s * (K - 1) + s = s * K := by
      calc s * (K - 1) + s = s * (K - 1) + s * 1 := by ring
        _ = s * (K - 1 + 1) := (Nat.mul_add s (K - 1) 1).symm
        _ = s * K := by rw [Nat.sub_add_cancel hK1]
    omega

/-- **정리 53.2 (`det_sheared_2K_padic_val_ge` — 전단 $2K \times 2K$ 행렬식 $p$-진 부치 하계)**:
$p$가 소수이고, $\alpha \equiv 1 \pmod{p^m}$, $\beta \equiv 1 \pmod{p}$이며
$T : \mathrm{Fin}(2K) \to [-2K, 2K)$일 때,
$$\exists v \in \mathbb{N},\quad 4 K m \le 4 v + m^2 \;\wedge\; \mathrm{QValGe}\, p\, v\, (\mathrm{shearedMatrix}\, K\, \alpha\, \beta\, i\, T).\mathrm{det}.$$ -/
theorem det_sheared_2K_padic_val_ge {p K m : ℕ} (hp : p.Prime)
    {α β : ℚ} (hα_ne : α ≠ 0) (hβ_ne : β ≠ 0)
    (hα0 : QValGe p 0 α) (hαinv0 : QValGe p 0 α⁻¹) (hαm : QValGe p m (α - 1))
    (hβ0 : QValGe p 0 β) (hβinv0 : QValGe p 0 β⁻¹) (hβ1 : QValGe p 1 (β - 1))
    (i : ℤ → ℤ) (T : Fin (2 * K) → ℤ)
    (hT : ∀ c, -2 * (K : ℤ) ≤ T c ∧ T c < 2 * (K : ℤ)) :
    ∃ v : ℕ, 4 * K * m ≤ 4 * v + m * m ∧
      QValGe p v (shearedMatrix K α β i T).det := by
  let v : ℕ := (Finset.range (K + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
    (fun t => (K - t) ^ 2 + t * m)
  have hv_le : ∀ t ≤ K, v ≤ (K - t) ^ 2 + t * m := fun t ht =>
    Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  have hv_quad : 4 * K * m ≤ 4 * v + m * m := by
    obtain ⟨t, ht_mem, ht_eq⟩ := Finset.exists_mem_eq_inf'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ (fun t => (K - t) ^ 2 + t * m)
    have ht_le : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_mem)
    change v = (K - t) ^ 2 + t * m at ht_eq
    have hz : (4 * (K : ℤ) * m : ℤ) ≤ 4 * ((K - t : ℤ) ^ 2 + t * m) + (m : ℤ) * m := by
      have : 4 * ((K - t : ℤ) ^ 2 + t * m) + (m : ℤ) * m - 4 * (K : ℤ) * m =
          (2 * (K - t : ℤ) - m) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * (K - t : ℤ) - m)]
    have hsub : ((K - t : ℕ) : ℤ) = (K : ℤ) - t := Int.ofNat_sub ht_le
    rw [ht_eq]
    zify [ht_le]
    linarith only [hz]
  refine ⟨v, hv_quad, ?_⟩
  -- Define shifted non-negative column coordinates `j' c = (T c + 2K).toNat < 4K`!
  let j' : Fin (2 * K) → ℕ := fun c => (T c + 2 * (K : ℤ)).toNat
  have hj'_lt : ∀ c, j' c < 4 * K := fun c => by
    have ⟨h1, h2⟩ := hT c
    dsimp only [j']; omega
  have hj'_int : ∀ c, (j' c : ℤ) = T c + 2 * (K : ℤ) := fun c => by
    have ⟨h1, _⟩ := hT c
    dsimp only [j']; omega
  -- Scale bottom `K` rows by `β^(2K)` (which is a `p`-adic unit)!
  let topRows : Fin K → Fin (2 * K) → ℚ := fun k c => ((j' c).choose k.val : ℚ)
  let botOrig : Fin K → Fin (2 * K) → ℚ := fun k c =>
    ((j' c).choose k.val : ℚ) * α ^ (i (T c)) * β ^ (T c)
  let botScaled : Fin K → Fin (2 * K) → ℚ := fun k c =>
    ((j' c).choose k.val : ℚ) * α ^ (i (T c)) * β ^ (j' c)
  have hscaled_eq : ∀ k : Fin K, botScaled k = (β ^ (2 * K)) • botOrig k := fun k => by
    ext c
    simp only [botScaled, botOrig, Pi.smul_apply, smul_eq_mul]
    have hpow : β ^ (2 * K) * β ^ (T c) = β ^ (j' c) := by
      rw [← zpow_natCast β (2 * K), ← zpow_add₀ hβ_ne, ← zpow_natCast β (j' c)]
      congr 1
      have := hj'_int c; omega
    calc ((j' c).choose k.val : ℚ) * α ^ (i (T c)) * β ^ (j' c)
        = ((j' c).choose k.val : ℚ) * α ^ (i (T c)) * (β ^ (2 * K) * β ^ (T c)) := by rw [hpow]
      _ = β ^ (2 * K) * (((j' c).choose k.val : ℚ) * α ^ (i (T c)) * β ^ (T c)) := by ring
  have hM_orig : shearedMatrix K α β i T = Matrix.of fun r : Fin (2 * K) =>
      if h : r.val < K then topRows ⟨r.val, h⟩ else botOrig ⟨r.val - K, by omega⟩ := by
    ext r c; simp only [shearedMatrix, Matrix.of_apply, topRows, botOrig, j']
    split_ifs <;> rfl
  -- Since `(β^(2K))^K` is a unit with inverse `β^(-2K^2)` having `QValGe p 0`, it suffices to prove `QValGe p v` for the scaled matrix!
  suffices hdet_scaled : QValGe p v
      (Matrix.of fun r : Fin (2 * K) =>
        if h : r.val < K then topRows ⟨r.val, h⟩ else botScaled ⟨r.val - K, by omega⟩).det by
    have hscale_det := det_scale_bottom_rows (β ^ (2 * K)) topRows botOrig
    have hrew : (Matrix.of fun r : Fin (2 * K) =>
        if h : r.val < K then topRows ⟨r.val, h⟩ else botScaled ⟨r.val - K, by omega⟩) =
        (Matrix.of fun r : Fin (2 * K) =>
          if h : r.val < K then topRows ⟨r.val, h⟩ else (β ^ (2 * K)) • botOrig ⟨r.val - K, by omega⟩) := by
      ext r c; simp only [Matrix.of_apply]; split_ifs with h
      · rfl
      · exact congr_fun (hscaled_eq _) c
    rw [hrew, hscale_det] at hdet_scaled
    rw [hM_orig]
    have hinv_pow : QValGe p 0 ((β ^ (2 * K)) ^ K)⁻¹ := by
      rw [← pow_mul, ← inv_pow]
      simpa only [zero_mul] using QValGe_pow hp hβinv0 (2 * K * K)
    have hmul := QValGe_mul hp hinv_pow hdet_scaled
    rw [zero_add, inv_mul_cancel_left₀ (pow_ne_zero K (pow_ne_zero (2 * K) hβ_ne))] at hmul
    exact hmul
  -- Write `w := β - 1`, so `QValGe p 1 w` and `β^(j' c) = ∑_{r < 4K} choose (j' c) r * w^r`!
  let w : ℚ := β - 1
  have hw1 : QValGe p 1 w := hβ1
  have hβ_binom : ∀ c, β ^ (j' c) = ∑ r ∈ Finset.range (4 * K), ((j' c).choose r : ℚ) * w ^ r := fun c => by
    have h1 : β ^ (j' c) = (w + 1) ^ (j' c) := by dsimp only [w]; ring
    rw [h1, add_pow]
    have hsub : Finset.range (j' c + 1) ⊆ Finset.range (4 * K) :=
      Finset.range_mono (hj'_lt c)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun r _ => by ring
    · intro r _ hr
      have hgt : j' c < r := by
        simp only [Finset.mem_range] at hr; omega
      simp [Nat.choose_eq_zero_of_lt hgt]
  -- Define coefficients `A k d` for `k : Fin K`, `d : ℕ` (`0 ≤ d < 5 * K`)!
  let A : Fin K → ℕ → ℚ := fun k d =>
    if hd : k.val ≤ d then
      ∑ r ∈ Finset.range (4 * K),
        if d - k.val ≤ r then
          ((k.val.choose (r - (d - k.val)) : ℚ) * (d.choose k.val : ℚ)) * w ^ r
        else 0
    else 0
  have hA_val : ∀ (k : Fin K) (d : ℕ), QValGe p (d - k.val) (A k d) := fun k d => by
    dsimp only [A]
    split_ifs with hd
    · refine QValGe_sum hp (Finset.range (4 * K)) _ fun r _ => ?_
      split_ifs with hr
      · have h1 : QValGe p 0 ((k.val.choose (r - (d - k.val)) : ℚ) * (d.choose k.val : ℚ)) := by
          simpa only [add_zero] using QValGe_mul hp (QValGe_nat p hp _) (QValGe_nat p hp _)
        have h2 : QValGe p (d - k.val) (w ^ r) :=
          QValGe_mono hr (by simpa only [one_mul] using QValGe_pow hp hw1 r)
        simpa only [zero_add] using QValGe_mul hp h1 h2
      · exact QValGe_zero p _ hp
    · exact QValGe_zero p _ hp
  -- Exact identity: `choose (j' c) k * β^(j' c) = ∑_{d < 5K} A k d * choose (j' c) d`!
  have hrow_expand : ∀ (k : Fin K) (c : Fin (2 * K)),
      ((j' c).choose k.val : ℚ) * β ^ (j' c) =
        ∑ d ∈ Finset.range (5 * K), A k d * ((j' c).choose d : ℚ) := fun k c => by
    rw [hβ_binom c, Finset.mul_sum]
    have hstep1 : ∑ r ∈ Finset.range (4 * K), ((j' c).choose k.val : ℚ) * (((j' c).choose r : ℚ) * w ^ r) =
        ∑ r ∈ Finset.range (4 * K), ∑ s ∈ Finset.range (r + 1),
          ((k.val.choose (r - s) : ℚ) * ((k.val + s).choose k.val : ℚ) * ((j' c).choose (k.val + s) : ℚ)) * w ^ r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hnat := choose_mul_choose_eq_sum (j' c) k.val r
      have hq : ((j' c).choose k.val : ℚ) * ((j' c).choose r : ℚ) =
          ∑ s ∈ Finset.range (r + 1),
            (k.val.choose (r - s) : ℚ) * ((k.val + s).choose k.val : ℚ) * ((j' c).choose (k.val + s) : ℚ) := by
        exact_mod_cast hnat
      calc ((j' c).choose k.val : ℚ) * (((j' c).choose r : ℚ) * w ^ r)
          = (((j' c).choose k.val : ℚ) * ((j' c).choose r : ℚ)) * w ^ r := by ring
        _ = (∑ s ∈ Finset.range (r + 1),
              (k.val.choose (r - s) : ℚ) * ((k.val + s).choose k.val : ℚ) * ((j' c).choose (k.val + s) : ℚ)) * w ^ r := by rw [hq]
        _ = _ := Finset.sum_mul _ _ _
    rw [hstep1]
    -- Rewrite RHS by swapping `d` and `r`!
    have hrhs : ∑ d ∈ Finset.range (5 * K), A k d * ((j' c).choose d : ℚ) =
        ∑ r ∈ Finset.range (4 * K), ∑ d ∈ Finset.range (5 * K),
          (if k.val ≤ d ∧ d - k.val ≤ r then
            ((k.val.choose (r - (d - k.val)) : ℚ) * (d.choose k.val : ℚ)) * w ^ r * ((j' c).choose d : ℚ)
          else 0) := by
      calc ∑ d ∈ Finset.range (5 * K), A k d * ((j' c).choose d : ℚ)
          = ∑ d ∈ Finset.range (5 * K), ∑ r ∈ Finset.range (4 * K),
              (if k.val ≤ d ∧ d - k.val ≤ r then
                ((k.val.choose (r - (d - k.val)) : ℚ) * (d.choose k.val : ℚ)) * w ^ r * ((j' c).choose d : ℚ)
              else 0) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            dsimp only [A]
            by_cases hd : k.val ≤ d
            · simp only [hd, ↓reduceDIte, true_and, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => ?_
              split_ifs <;> simp
            · simp [hd]
        _ = _ := Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_lt : r < 4 * K := Finset.mem_range.mp hr
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun s _ => k.val + s)
      (fun s hs => by
        have hs_le : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩)
      (fun s₁ _ s₂ _ h => by omega)
      (fun d hd => by
        rcases Finset.mem_filter.mp hd with ⟨_, hkd, hdr⟩
        exact ⟨d - k.val, Finset.mem_range.mpr (by omega), Nat.add_sub_of_le hkd⟩)
      (fun s _ => by
        have h1 : k.val + s - k.val = s := Nat.add_sub_cancel_left k.val s
        rw [h1]; ring)
  -- Error rows `E k c := choose (j' c) k * β^(j' c) * (α^(i (T c)) - 1)` with `QValGe p m`!
  let E : Fin K → Fin (2 * K) → ℚ := fun k c =>
    ((j' c).choose k.val : ℚ) * β ^ (j' c) * (α ^ (i (T c)) - 1)
  have hE_val : ∀ (k : Fin K) (c : Fin (2 * K)), QValGe p m (E k c) := fun k c => by
    have h1 : QValGe p 0 ((j' c).choose k.val : ℚ) := QValGe_nat p hp _
    have h2 : QValGe p 0 (β ^ (j' c)) := by
      simpa only [zero_mul] using QValGe_pow hp hβ0 (j' c)
    have h3 : QValGe p m (α ^ (i (T c)) - 1) :=
      QValGe_zpow_sub_one hp hα_ne hα0 hαinv0 hαm (i (T c))
    have h12 : QValGe p 0 (((j' c).choose k.val : ℚ) * β ^ (j' c)) := by
      simpa only [add_zero] using QValGe_mul hp h1 h2
    simpa only [zero_add] using QValGe_mul hp h12 h3
  -- Subtract `∑ d : Fin K, A k d.val • topRows d` from `botScaled k`!
  let coeff : Fin K → Fin K → ℚ := fun k d => A k d.val
  rw [← det_sub_top_lincomb topRows botScaled coeff]
  -- Now bottom row `k` equals `E k + ∑ c : Fin (4 * K), A k (K + c.val) • b_(K + c.val)`!
  let botTerms : Fin K → Fin (4 * K + 1) → Fin (2 * K) → ℚ := fun k t =>
    if ht : t.val = 0 then E k
    else fun c => A k (K + t.val - 1) * ((j' c).choose (K + t.val - 1) : ℚ)
  have hbot_eq : ∀ (k : Fin K) (c : Fin (2 * K)),
      (botScaled k - ∑ d : Fin K, coeff k d • topRows d) c =
        ∑ t : Fin (4 * K + 1), botTerms k t c := fun k c => by
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff, topRows, botScaled]
    have hsplit_α : ((j' c).choose k.val : ℚ) * α ^ (i (T c)) * β ^ (j' c) =
        E k c + ((j' c).choose k.val : ℚ) * β ^ (j' c) := by dsimp only [E]; ring
    rw [hsplit_α, hrow_expand k c]
    have hsplit_5K : ∑ d ∈ Finset.range (5 * K), A k d * ((j' c).choose d : ℚ) =
        (∑ d ∈ Finset.range K, A k d * ((j' c).choose d : ℚ)) +
        (∑ u ∈ Finset.range (4 * K), A k (K + u) * ((j' c).choose (K + u) : ℚ)) := by
      rw [show 5 * K = K + 4 * K by omega, Finset.sum_range_add]
    have hfinK : (∑ d : Fin K, A k d.val * ((j' c).choose d.val : ℚ)) =
        ∑ d ∈ Finset.range K, A k d * ((j' c).choose d : ℚ) :=
      Fin.sum_univ_eq_sum_range (fun d => A k d * ((j' c).choose d : ℚ)) K
    rw [hsplit_5K, hfinK]
    have hcancel : E k c +
        ((∑ d ∈ Finset.range K, A k d * ((j' c).choose d : ℚ)) +
          ∑ u ∈ Finset.range (4 * K), A k (K + u) * ((j' c).choose (K + u) : ℚ)) -
        ∑ d ∈ Finset.range K, A k d * ((j' c).choose d : ℚ) =
        E k c + ∑ u ∈ Finset.range (4 * K), A k (K + u) * ((j' c).choose (K + u) : ℚ) := by ring
    rw [hcancel]
    rw [Fin.sum_univ_succ]
    simp only [botTerms, Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun u => A k (K + (u + 1) - 1) * ((j' c).choose (K + (u + 1) - 1) : ℚ)) (4 * K)]
    refine Finset.sum_congr rfl fun u _ => by
      have : K + (u + 1) - 1 = K + u := by omega
      rw [this]
  have hmat_eq : (Matrix.of fun r : Fin (2 * K) =>
      if h : r.val < K then topRows ⟨r.val, h⟩
      else botScaled ⟨r.val - K, by omega⟩ -
        ∑ d : Fin K, coeff ⟨r.val - K, by omega⟩ d • topRows d) =
      (Matrix.of fun r : Fin (2 * K) =>
        if h : r.val < K then topRows ⟨r.val, h⟩
        else ∑ t : Fin (4 * K + 1), botTerms ⟨r.val - K, by omega⟩ t) := by
    ext r c; simp only [Matrix.of_apply]; split_ifs with h
    · rfl
    · rw [Finset.sum_apply]; exact hbot_eq ⟨r.val - K, by omega⟩ c
  rw [hmat_eq, det_expand_bottom_rows topRows botTerms]
  -- Bound `QValGe p v` for EVERY summand `f : Fin K → Fin (4 * K + 1)`!
  refine QValGe_sum hp Finset.univ _ fun f _ => ?_
  let Mf : Matrix (Fin (2 * K)) (Fin (2 * K)) ℚ := Matrix.of fun r =>
    if h : r.val < K then topRows ⟨r.val, h⟩
    else botTerms ⟨r.val - K, by omega⟩ (f ⟨r.val - K, by omega⟩)
  change QValGe p v Mf.det
  let S₁ : Finset (Fin K) := Finset.univ.filter fun k => (f k).val ≠ 0
  by_cases hinj : Set.InjOn f S₁
  · -- Nonzero entries of `f` are pairwise distinct!
    let rowVal : Fin (2 * K) → ℕ := fun r =>
      if h : r.val < K then 0
      else
        let k : Fin K := ⟨r.val - K, by omega⟩
        if (f k).val = 0 then m else (K + (f k).val - 1) - k.val
    have hMf_rows : ∀ r c, QValGe p (rowVal r) (Mf r c) := fun r c => by
      simp only [Mf, Matrix.of_apply, rowVal]
      by_cases h : r.val < K
      · simp only [h, ↓reduceDIte, topRows]
        exact QValGe_nat p hp _
      · simp only [h, ↓reduceDIte, botTerms]
        set k : Fin K := ⟨r.val - K, by omega⟩
        by_cases hf0 : (f k).val = 0
        · simp only [hf0, ↓reduceDIte, ↓reduceIte]
          exact hE_val k c
        · simp only [hf0, ↓reduceDIte, ↓reduceIte]
          simpa only [add_zero] using
            QValGe_mul hp (hA_val k (K + (f k).val - 1)) (QValGe_nat p hp _)
    have hdet_rv := QValGe_det_of_rows hp Mf rowVal hMf_rows
    -- Show `v ≤ ∑ r : Fin (2 * K), rowVal r`!
    have hsum_rv : ∑ r : Fin (2 * K), rowVal r =
        (Finset.univ.filter (fun k : Fin K => (f k).val = 0)).card * m +
        ∑ k ∈ S₁, ((K + (f k).val - 1) - k.val) := by
      have htop_bot : ∑ r : Fin (2 * K), rowVal r =
          (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * K) => r.val < K), rowVal r) +
          (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * K) => ¬ r.val < K), rowVal r) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [htop_bot]
      have htop0 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * K) => r.val < K), rowVal r = 0 :=
        Finset.sum_eq_zero fun r hr => by simp [rowVal, (Finset.mem_filter.mp hr).2]
      rw [htop0, zero_add]
      have hbot_bij : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * K) => ¬ r.val < K), rowVal r =
          ∑ k : Fin K, if (f k).val = 0 then m else (K + (f k).val - 1) - k.val := by
        refine Finset.sum_bij (fun r _ => (⟨r.val - K, by omega⟩ : Fin K))
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb hab => by
            have ha' : ¬ a.val < K := (Finset.mem_filter.mp ha).2
            have hb' : ¬ b.val < K := (Finset.mem_filter.mp hb).2
            have hv : a.val - K = b.val - K := congr_arg Fin.val hab
            exact Fin.ext (by omega))
          (fun k _ => ⟨⟨K + k.val, by have := k.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by simp)⟩)
          (fun r hr => by
            have hge : ¬ r.val < K := (Finset.mem_filter.mp hr).2
            simp [rowVal, hge])
      rw [hbot_bij, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin K => (f k).val = 0)]
      congr 1
      · rw [Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_filter.mp hk).2,
            Finset.sum_const, smul_eq_mul]
      · refine Finset.sum_congr rfl fun k hk => ite_eq_right (Finset.mem_filter.mp hk).2
    let t := (Finset.univ.filter (fun k : Fin K => (f k).val = 0)).card
    have ht_le : t ≤ K := by
      calc t ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_filter_le _ _
        _ = K := by simp
    have hS₁_card : S₁.card = K - t := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
        (p := fun k : Fin K => (f k).val = 0)
      rw [Finset.card_univ, Fintype.card_fin] at hadd
      have hS1_eq : S₁ = Finset.univ.filter (fun k : Fin K => ¬ (f k).val = 0) := rfl
      rw [hS1_eq]; dsimp only [t] at *; omega
    let d : Fin K → ℕ := fun k => K + (f k).val - 1
    have hd_ge : ∀ k ∈ S₁, K ≤ d k := fun k hk => by
      have hne : (f k).val ≠ 0 := (Finset.mem_filter.mp hk).2
      dsimp only [d]; omega
    have hd_inj : Set.InjOn d S₁ := fun a ha b hb hab => by
      have ha' : (f a).val ≠ 0 := (Finset.mem_filter.mp ha).2
      have hb' : (f b).val ≠ 0 := (Finset.mem_filter.mp hb).2
      dsimp only [d] at hab
      exact hinj ha hb (Fin.ext (by omega))
    have hsq := sum_distinct_ge_K_sub_le_sq S₁ d hd_ge hd_inj
    have hsub_sum : ∑ k ∈ S₁, (d k - k.val) + ∑ k ∈ S₁, k.val = ∑ k ∈ S₁, d k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => Nat.sub_add_cancel (le_trans (le_of_lt k.isLt) (hd_ge k hk))
    have hS₁_ge : (K - t) ^ 2 ≤ ∑ k ∈ S₁, ((K + (f k).val - 1) - k.val) := by
      change (K - t) ^ 2 ≤ ∑ k ∈ S₁, (d k - k.val)
      rw [← hS₁_card]; omega
    have hv_le_sum : v ≤ ∑ r : Fin (2 * K), rowVal r := by
      rw [hsum_rv]
      have := hv_le t ht_le
      dsimp only [t] at this hS₁_ge ⊢; omega
    exact QValGe_mono hv_le_sum hdet_rv
  · -- Two distinct rows `k₁ ≠ k₂ ∈ S₁` share the same `f k₁ = f k₂ ≠ 0`, so `Mf.det = 0`!
    simp only [Set.InjOn, not_forall] at hinj
    rcases hinj with ⟨k₁, hk₁, k₂, hk₂, hfeq, hkne⟩
    have hf1_ne : (f k₁).val ≠ 0 := (Finset.mem_filter.mp hk₁).2
    have hf2_ne : (f k₂).val ≠ 0 := (Finset.mem_filter.mp hk₂).2
    let r₁ : Fin (2 * K) := ⟨K + k₁.val, by omega⟩
    let r₂ : Fin (2 * K) := ⟨K + k₂.val, by omega⟩
    have hrne : r₁ ≠ r₂ := fun h => hkne (Fin.ext (by have := congr_arg Fin.val h; dsimp only [r₁, r₂] at this; omega))
    let d0 : ℕ := K + (f k₁).val - 1
    let bv : Fin (2 * K) → ℚ := fun c => ((j' c).choose d0 : ℚ)
    have hr₁ : Mf r₁ = A k₁ d0 • bv := by
      ext c
      simp only [Mf, Matrix.of_apply, r₁, botTerms, Pi.smul_apply, smul_eq_mul, bv, d0]
      have hge : ¬ K + k₁.val < K := by omega
      have hsub : (⟨K + k₁.val - K, by omega⟩ : Fin K) = k₁ := Fin.ext (by simp)
      simp [hge, hsub, hf1_ne]
    have hr₂ : Mf r₂ = A k₂ d0 • bv := by
      ext c
      simp only [Mf, Matrix.of_apply, r₂, botTerms, Pi.smul_apply, smul_eq_mul, bv, d0]
      have hge : ¬ K + k₂.val < K := by omega
      have hsub : (⟨K + k₂.val - K, by omega⟩ : Fin K) = k₂ := Fin.ext (by simp)
      simp [hge, hsub, hf2_ne, hfeq]
    rw [det_eq_zero_of_two_rows_smul Mf hrne hr₁ hr₂]
    exact QValGe_zero p v hp

end PadicShearedDet

/-! ## Section 3: 4줄 초등 영점 추정 — 영이 아닌 $2K \times 2K$ 소행렬식 존재성 -/

section ElementaryZeroEstimate

/-- 이동 이항 다항식 $B_{K, k}(X) := \frac{1}{k!} \prod_{t=0}^{k-1} (X + 2K - t) \in \mathbb{Q}[X]$. -/
noncomputable def shiftedChoosePoly (K k : ℕ) : Polynomial ℚ :=
  ((k.factorial : ℚ)⁻¹) • ∏ t ∈ Finset.range k, (X + C ((2 * (K : ℤ) - (t : ℤ) : ℤ) : ℚ))

private lemma shiftedChoosePoly_natDegree (K k : ℕ) :
    (shiftedChoosePoly K k).natDegree = k := by
  dsimp only [shiftedChoosePoly]
  have hfac : ((k.factorial : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [← Polynomial.C_mul', Polynomial.natDegree_C_mul hfac]
  rw [Polynomial.natDegree_prod_of_monic _ _ fun t _ => Polynomial.monic_X_add_C _]
  exact (Finset.sum_congr rfl fun t _ => Polynomial.natDegree_X_add_C _).trans (by simp)

private lemma shiftedChoosePoly_ne_zero (K k : ℕ) :
    shiftedChoosePoly K k ≠ 0 := by
  dsimp only [shiftedChoosePoly]
  have hfac : ((k.factorial : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hmonic : (∏ t ∈ Finset.range k, (X + C ((2 * (K : ℤ) - (t : ℤ) : ℤ) : ℚ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_add_C _
  exact smul_ne_zero hfac hmonic.ne_zero

/-- 정수 $j \ge -2K$에서 `shiftedChoosePoly K k`의 값은 정확히 $\binom{j + 2K}{k}$이다. -/
private lemma shiftedChoosePoly_eval_int (K k : ℕ) (j : ℤ) (hj : -2 * (K : ℤ) ≤ j) :
    (shiftedChoosePoly K k).eval (j : ℚ) = (((j + 2 * (K : ℤ)).toNat.choose k : ℕ) : ℚ) := by
  set n : ℕ := (j + 2 * (K : ℤ)).toNat
  have hn : (n : ℤ) = j + 2 * (K : ℤ) := by dsimp only [n]; omega
  dsimp only [shiftedChoosePoly]
  rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_prod]
  have hprod : (∏ t ∈ Finset.range k,
      (X + C ((2 * (K : ℤ) - (t : ℤ) : ℤ) : ℚ)).eval (j : ℚ)) = (n.descFactorial k : ℚ) := by
    have hdesc : ∀ m : ℕ, (∏ t ∈ Finset.range m, ((n : ℚ) - (t : ℚ))) = (n.descFactorial m : ℚ) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
        by_cases hmn : m ≤ n
        · push_cast [Nat.cast_sub hmn]; ring
        · have hlt : n < m := by omega
          have h0 : n.descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
          simp [h0]
    rw [← hdesc k]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hcast : (j : ℚ) + ((2 * (K : ℤ) - (t : ℤ) : ℤ) : ℚ) = (n : ℚ) - (t : ℚ) := by
      have : (n : ℚ) = (j : ℚ) + 2 * (K : ℚ) := by exact_mod_cast hn
      push_cast; linarith only [this]
    exact hcast
  rw [hprod]
  have hfac_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnat : n.descFactorial k = k.factorial * n.choose k :=
    Nat.descFactorial_eq_factorial_mul_choose n k
  have hq : (n.descFactorial k : ℚ) = (k.factorial : ℚ) * (n.choose k : ℚ) := by exact_mod_cast hnat
  rw [hq, inv_mul_cancel_left₀ hfac_ne]

/-- 선형결합 $\sum_{k < K} u_k B_{K, k}(X)$는 $u = 0$일 때만 영다항식이다. -/
private lemma sum_shiftedChoosePoly_eq_zero_iff {K : ℕ} (u : Fin K → ℚ) :
    (∑ k : Fin K, C (u k) * shiftedChoosePoly K k.val) = 0 ↔ u = 0 := by
  constructor
  · intro hzero
    by_contra hne
    have hS : (Finset.univ.filter fun k : Fin K => u k ≠ 0).Nonempty := by
      by_contra hempty
      apply hne; ext k
      by_contra huk
      exact hempty ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, huk⟩⟩
    set kmax := (Finset.univ.filter fun k : Fin K => u k ≠ 0).max' hS
    have hkmax_mem : kmax ∈ Finset.univ.filter fun k : Fin K => u k ≠ 0 := Finset.max'_mem _ hS
    have hukmax : u kmax ≠ 0 := (Finset.mem_filter.mp hkmax_mem).2
    have hcoeff := congr_arg (fun P : Polynomial ℚ => P.coeff kmax.val) hzero
    rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul] at hcoeff
    have hsingle : (∑ k : Fin K, u k * (shiftedChoosePoly K k.val).coeff kmax.val) =
        u kmax * (shiftedChoosePoly K kmax.val).coeff kmax.val := by
      refine Finset.sum_eq_single kmax ?_ (fun h => absurd (Finset.mem_univ kmax) h)
      intro k _ hkne
      by_cases huk : u k = 0
      · simp [huk]
      · have hle : k ≤ kmax := Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, huk⟩)
        have hlt : k.val < kmax.val := lt_of_le_of_ne hle (fun h => hkne (Fin.ext h))
        have hdeg : (shiftedChoosePoly K k.val).natDegree < kmax.val := by
          rw [shiftedChoosePoly_natDegree]; exact hlt
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    rw [hsingle] at hcoeff
    have hlc_ne : (shiftedChoosePoly K kmax.val).coeff kmax.val ≠ 0 := by
      have hdeg : (shiftedChoosePoly K kmax.val).natDegree = kmax.val :=
        shiftedChoosePoly_natDegree K kmax.val
      have hne0 := Polynomial.leadingCoeff_ne_zero.mpr (shiftedChoosePoly_ne_zero K kmax.val)
      rw [Polynomial.leadingCoeff, hdeg] at hne0
      exact hne0
    exact mul_ne_zero hukmax hlc_ne hcoeff
  · rintro rfl; simp

/-- 선형결합 $\sum_{k < K} u_k B_{K, k}(X)$의 차수는 $K - 1$ 이하이다. -/
private lemma sum_shiftedChoosePoly_natDegree_le {K : ℕ} (u : Fin K → ℚ) :
    (∑ k : Fin K, C (u k) * shiftedChoosePoly K k.val).natDegree ≤ K - 1 := by
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  refine Finset.sup_le fun k _ => ?_
  dsimp only [Function.comp_apply]
  by_cases huk : u k = 0
  · simp [huk]
  · rw [Polynomial.natDegree_C_mul huk, shiftedChoosePoly_natDegree]
    omega

/-- 평행이동 $P(X + 1)$의 차수와 최고차항 계수는 $P(X)$와 같다. -/
private lemma comp_X_add_one_natDegree_and_lc (P : Polynomial ℚ) :
    (P.comp (X + 1)).natDegree = P.natDegree ∧
    (P.comp (X + 1)).leadingCoeff = P.leadingCoeff := by
  have h1 : (X + (1 : Polynomial ℚ)).natDegree = 1 := Polynomial.natDegree_X_add_C 1
  have h2 : (X + (1 : Polynomial ℚ)).leadingCoeff = 1 := (Polynomial.monic_X_add_C 1).leadingCoeff
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_comp, h1, mul_one]
  · rw [Polynomial.leadingCoeff_comp (by rw [h1]; norm_num), h2, one_pow, mul_one]

/-- 두 영이 아닌 다항식 $P_0, P_1$과 $\lambda \ne 1$에 대해
$P_0(X+1)P_1(X) - \lambda P_1(X+1)P_0(X) \ne 0$이며 차수는 $\deg P_0 + \deg P_1$ 이하이다. -/
private lemma shift_wronskian_ne_zero {P₀ P₁ : Polynomial ℚ} {lam : ℚ}
    (h0 : P₀ ≠ 0) (h1 : P₁ ≠ 0) (hlam : lam ≠ 1) :
    P₀.comp (X + 1) * P₁ - C lam * (P₁.comp (X + 1) * P₀) ≠ 0 ∧
    (P₀.comp (X + 1) * P₁ - C lam * (P₁.comp (X + 1) * P₀)).natDegree ≤ P₀.natDegree + P₁.natDegree := by
  have ⟨hd0, hlc0⟩ := comp_X_add_one_natDegree_and_lc P₀
  have ⟨hd1, hlc1⟩ := comp_X_add_one_natDegree_and_lc P₁
  have h0s : P₀.comp (X + 1) ≠ 0 := fun h => by
    have : P₀.leadingCoeff = 0 := by rw [← hlc0, h, Polynomial.leadingCoeff_zero]
    exact h0 (Polynomial.leadingCoeff_eq_zero.mp this)
  have h1s : P₁.comp (X + 1) ≠ 0 := fun h => by
    have : P₁.leadingCoeff = 0 := by rw [← hlc1, h, Polynomial.leadingCoeff_zero]
    exact h1 (Polynomial.leadingCoeff_eq_zero.mp this)
  let A := P₀.comp (X + 1) * P₁
  let B := P₁.comp (X + 1) * P₀
  have hA_deg : A.natDegree = P₀.natDegree + P₁.natDegree := by
    rw [Polynomial.natDegree_mul h0s h1, hd0]
  have hB_deg : B.natDegree = P₀.natDegree + P₁.natDegree := by
    rw [Polynomial.natDegree_mul h1s h0, hd1, add_comm]
  have hA_lc : A.leadingCoeff = P₀.leadingCoeff * P₁.leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, hlc0]
  have hB_lc : B.leadingCoeff = P₀.leadingCoeff * P₁.leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, hlc1, mul_comm]
  have hcoeff_ne : (A - C lam * B).coeff (P₀.natDegree + P₁.natDegree) ≠ 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← hA_deg, Polynomial.coeff_natDegree,
        hA_deg, ← hB_deg, Polynomial.coeff_natDegree, hA_lc, hB_lc]
    have hfac : P₀.leadingCoeff * P₁.leadingCoeff - lam * (P₀.leadingCoeff * P₁.leadingCoeff) =
        (1 - lam) * P₀.leadingCoeff * P₁.leadingCoeff := by ring
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hlam.symm)
      (Polynomial.leadingCoeff_ne_zero.mpr h0)) (Polynomial.leadingCoeff_ne_zero.mpr h1)
  refine ⟨fun hzero => hcoeff_ne (by rw [hzero, Polynomial.coeff_zero]), ?_⟩
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_of_eq hA_deg) ?_)
  exact le_trans (Polynomial.natDegree_C_mul_le lam B) (le_of_eq hB_deg)

/-- **정리 53.3 (`exists_nonzero_minor_sheared_2K` — 4줄 초등 영점 추정)**:
$K \ge 1$, $\alpha, \beta \in \mathbb{Q}^\times$, $\beta \ne 1$, $\mathrm{sgn} \in \{-1, 1\}$,
$\alpha^{\mathrm{sgn}} \beta \ne 1$, 그리고 모든 $j \in \mathbb{Z}$에 대해
$i(j + 1) - i(j) \in \{0, \mathrm{sgn}\}$이면,
$T : \mathrm{Fin}(2K) \to [-2K, 2K)$ 단사 사상이 존재하여
$$(\mathrm{shearedMatrix}\, K\, \alpha\, \beta\, i\, T).\mathrm{det} \ne 0.$$ -/
theorem exists_nonzero_minor_sheared_2K {K : ℕ} (hK : 1 ≤ K)
    {α β : ℚ} (hα_ne : α ≠ 0) (hβ_ne : β ≠ 0) (hβ_ne1 : β ≠ 1)
    {sgn : ℤ} (hαβ_ne1 : α ^ sgn * β ≠ 1)
    (i : ℤ → ℤ) (hstep : ∀ j : ℤ, i (j + 1) - i j = 0 ∨ i (j + 1) - i j = sgn) :
    ∃ T : Fin (2 * K) → ℤ, Function.Injective T ∧
      (∀ c, -2 * (K : ℤ) ≤ T c ∧ T c < 2 * (K : ℤ)) ∧
      (shearedMatrix K α β i T).det ≠ 0 := by
  let colVal : Fin (4 * K) → ℤ := fun c => (c.val : ℤ) - 2 * (K : ℤ)
  let Mfull : Matrix (Fin (2 * K)) (Fin (4 * K)) ℚ := fun r c =>
    if h : r.val < K then ((c.val.choose r.val : ℕ) : ℚ)
    else ((c.val.choose (r.val - K) : ℕ) : ℚ) * α ^ (i (colVal c)) * β ^ (colVal c)
  -- Step 1: The `2K` rows of `Mfull` are linearly independent over `ℚ`!
  have hrows_li : LinearIndependent ℚ Mfull := by
    rw [Fintype.linearIndependent_iff]
    intro u hu
    by_contra hu_ne
    let u0 : Fin K → ℚ := fun k => u ⟨k.val, by omega⟩
    let u1 : Fin K → ℚ := fun k => u ⟨K + k.val, by omega⟩
    let P₀ : Polynomial ℚ := ∑ k : Fin K, C (u0 k) * shiftedChoosePoly K k.val
    let P₁ : Polynomial ℚ := ∑ k : Fin K, C (u1 k) * shiftedChoosePoly K k.val
    have hP_eval : ∀ c : Fin (4 * K),
        P₀.eval (colVal c : ℚ) + P₁.eval (colVal c : ℚ) * (α ^ (i (colVal c)) * β ^ (colVal c)) = 0 := fun c => by
      have huc := congr_fun hu c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at huc
      have hsplit : ∑ r : Fin (2 * K), u r * Mfull r c =
          (∑ k : Fin K, u0 k * ((c.val.choose k.val : ℕ) : ℚ)) +
          (∑ k : Fin K, u1 k * (((c.val.choose k.val : ℕ) : ℚ) * α ^ (i (colVal c)) * β ^ (colVal c))) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (2 * K) => r.val < K)]
        congr 1
        · refine Finset.sum_bij (fun r hr => (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin K))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ hab => Fin.ext (by have := congr_arg Fin.val hab; simpa using this))
            (fun k _ => ⟨⟨k.val, by have := k.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
            (fun r hr => by
              have hlt : r.val < K := (Finset.mem_filter.mp hr).2
              simp [Mfull, hlt, u0])
        · refine Finset.sum_bij (fun r _ => (⟨r.val - K, by omega⟩ : Fin K))
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb hab => by
              have ha' : ¬ a.val < K := (Finset.mem_filter.mp ha).2
              have hb' : ¬ b.val < K := (Finset.mem_filter.mp hb).2
              have hv : a.val - K = b.val - K := by have := congr_arg Fin.val hab; simpa using this
              exact Fin.ext (by omega))
            (fun k _ => ⟨⟨K + k.val, by have := k.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by simp)⟩)
            (fun r hr => by
              have hge : ¬ r.val < K := (Finset.mem_filter.mp hr).2
              have hr_eq : (⟨K + (r.val - K), by omega⟩ : Fin (2 * K)) = r :=
                Fin.ext (by simp only [Fin.val_mk]; omega)
              simp [Mfull, hge, u1, hr_eq])
      have hcol_ge : -2 * (K : ℤ) ≤ colVal c := by dsimp only [colVal]; omega
      have htoNat : (colVal c + 2 * (K : ℤ)).toNat = c.val := by dsimp only [colVal]; omega
      have hP0_ev : P₀.eval (colVal c : ℚ) = ∑ k : Fin K, u0 k * ((c.val.choose k.val : ℕ) : ℚ) := by
        dsimp only [P₀]
        change Polynomial.evalRingHom (colVal c : ℚ) (∑ k : Fin K, C (u0 k) * shiftedChoosePoly K k.val) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            shiftedChoosePoly_eval_int K k.val (colVal c) hcol_ge, htoNat]
      have hP1_ev : P₁.eval (colVal c : ℚ) * (α ^ (i (colVal c)) * β ^ (colVal c)) =
          ∑ k : Fin K, u1 k * (((c.val.choose k.val : ℕ) : ℚ) * α ^ (i (colVal c)) * β ^ (colVal c)) := by
        dsimp only [P₁]
        change Polynomial.evalRingHom (colVal c : ℚ) (∑ k : Fin K, C (u1 k) * shiftedChoosePoly K k.val) * _ = _
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            shiftedChoosePoly_eval_int K k.val (colVal c) hcol_ge, htoNat]
        ring
      rw [hP0_ev, hP1_ev, ← hsplit]; exact huc
    -- Neither `P₀` nor `P₁` can be zero!
    have hP0_or_P1 : P₀ ≠ 0 ∨ P₁ ≠ 0 := by
      by_contra hboth; push Not at hboth
      have hu0 : u0 = 0 := (sum_shiftedChoosePoly_eq_zero_iff u0).mp hboth.1
      have hu1 : u1 = 0 := (sum_shiftedChoosePoly_eq_zero_iff u1).mp hboth.2
      apply hu_ne; intro r
      by_cases hr : r.val < K
      · exact congr_fun hu0 ⟨r.val, hr⟩
      · have hr' : (⟨K + (r.val - K), by omega⟩ : Fin (2 * K)) = r :=
          Fin.ext (by simp only [Fin.val_mk]; omega)
        have := congr_fun hu1 ⟨r.val - K, by omega⟩
        dsimp only [u1] at this; rwa [hr'] at this
    have hP0_ne : P₀ ≠ 0 := by
      intro h0
      have h1 : P₁ ≠ 0 := hP0_or_P1.resolve_left (not_not.mpr h0)
      have hroots : ∀ c : Fin (4 * K), (colVal c : ℚ) ∈ P₁.roots.toFinset := fun c => by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots h1]
        have hev := hP_eval c
        rw [h0, Polynomial.eval_zero, zero_add] at hev
        have hγ_ne : α ^ (i (colVal c)) * β ^ (colVal c) ≠ 0 :=
          mul_ne_zero (zpow_ne_zero _ hα_ne) (zpow_ne_zero _ hβ_ne)
        exact (mul_eq_zero.mp hev).resolve_right hγ_ne
      have hcard_le : 4 * K ≤ P₁.natDegree := by
        have hinj : Function.Injective (fun c : Fin (4 * K) => (colVal c : ℚ)) := fun a b hab => by
          dsimp only at hab
          have : colVal a = colVal b := by exact_mod_cast hab
          dsimp only [colVal] at this; exact Fin.ext (by omega)
        calc 4 * K = (Finset.univ.image (fun c : Fin (4 * K) => (colVal c : ℚ))).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          _ ≤ P₁.roots.toFinset.card := Finset.card_le_card fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩; exact hroots c
          _ ≤ P₁.roots.card := Multiset.toFinset_card_le _
          _ ≤ P₁.natDegree := Polynomial.card_roots' P₁
      have hdeg : P₁.natDegree ≤ K - 1 := sum_shiftedChoosePoly_natDegree_le u1
      omega
    have hP1_ne : P₁ ≠ 0 := by
      intro h1
      have hroots : ∀ c : Fin (4 * K), (colVal c : ℚ) ∈ P₀.roots.toFinset := fun c => by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0_ne]
        have hev := hP_eval c
        rw [h1, Polynomial.eval_zero, zero_mul, add_zero] at hev
        exact hev
      have hcard_le : 4 * K ≤ P₀.natDegree := by
        have hinj : Function.Injective (fun c : Fin (4 * K) => (colVal c : ℚ)) := fun a b hab => by
          dsimp only at hab
          have : colVal a = colVal b := by exact_mod_cast hab
          dsimp only [colVal] at this; exact Fin.ext (by omega)
        calc 4 * K = (Finset.univ.image (fun c : Fin (4 * K) => (colVal c : ℚ))).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          _ ≤ P₀.roots.toFinset.card := Finset.card_le_card fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩; exact hroots c
          _ ≤ P₀.roots.card := Multiset.toFinset_card_le _
          _ ≤ P₀.natDegree := Polynomial.card_roots' P₀
      have hdeg : P₀.natDegree ≤ K - 1 := sum_shiftedChoosePoly_natDegree_le u0
      omega
    -- Build `Q₀, Q₁` and `Q = Q₀ * Q₁` of degree `≤ 4K - 4` with `4K - 1` distinct roots!
    let Q₀ : Polynomial ℚ := P₀.comp (X + 1) * P₁ - C β * (P₁.comp (X + 1) * P₀)
    let Q₁ : Polynomial ℚ := P₀.comp (X + 1) * P₁ - C (α ^ sgn * β) * (P₁.comp (X + 1) * P₀)
    have ⟨hQ0_ne, hQ0_deg⟩ := shift_wronskian_ne_zero hP0_ne hP1_ne hβ_ne1
    have ⟨hQ1_ne, hQ1_deg⟩ := shift_wronskian_ne_zero hP0_ne hP1_ne hαβ_ne1
    let Q : Polynomial ℚ := Q₀ * Q₁
    have hQ_ne : Q ≠ 0 := mul_ne_zero hQ0_ne hQ1_ne
    have hQ_deg : Q.natDegree ≤ 4 * K - 4 := by
      have hd0 : P₀.natDegree ≤ K - 1 := sum_shiftedChoosePoly_natDegree_le u0
      have hd1 : P₁.natDegree ≤ K - 1 := sum_shiftedChoosePoly_natDegree_le u1
      have hq0 : Q₀.natDegree ≤ P₀.natDegree + P₁.natDegree := hQ0_deg
      have hq1 : Q₁.natDegree ≤ P₀.natDegree + P₁.natDegree := hQ1_deg
      rw [Polynomial.natDegree_mul hQ0_ne hQ1_ne]; omega
    have hQ_roots : ∀ c : Fin (4 * K - 1),
        (colVal ⟨c.val, by omega⟩ : ℚ) ∈ Q.roots.toFinset := fun c => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
      set j : ℤ := colVal ⟨c.val, by omega⟩
      have hj1 : colVal ⟨c.val + 1, by omega⟩ = j + 1 := by dsimp only [j, colVal]; omega
      have hev0 := hP_eval ⟨c.val, by omega⟩
      have hev1 := hP_eval ⟨c.val + 1, by omega⟩
      change P₀.eval (j : ℚ) + P₁.eval (j : ℚ) * (α ^ (i j) * β ^ j) = 0 at hev0
      rw [hj1] at hev1
      have hstep_j := hstep j
      have hcomp_ev : ∀ P : Polynomial ℚ, (P.comp (X + 1)).eval (j : ℚ) = P.eval ((j + 1 : ℤ) : ℚ) := fun P => by
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]; push_cast; rfl
      rw [Polynomial.eval_mul, _root_.mul_eq_zero]
      rcases hstep_j with h0 | hs
      · left
        have hi_eq : i (j + 1) = i j := by omega
        have hγ_rel : α ^ (i (j + 1)) * β ^ (j + 1) = β * (α ^ (i j) * β ^ j) := by
          rw [hi_eq, zpow_add₀ hβ_ne, zpow_one]; ring
        dsimp only [Q₀]
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_mul, hcomp_ev P₀, hcomp_ev P₁]
        have hp0 : P₀.eval (j : ℚ) = -(P₁.eval (j : ℚ) * (α ^ (i j) * β ^ j)) := by linarith only [hev0]
        have hp0' : P₀.eval ((j + 1 : ℤ) : ℚ) = -(P₁.eval ((j + 1 : ℤ) : ℚ) * (β * (α ^ (i j) * β ^ j))) := by
          rw [hγ_rel] at hev1; linarith only [hev1]
        rw [hp0, hp0']; ring
      · right
        have hi_eq : i (j + 1) = i j + sgn := by omega
        have hγ_rel : α ^ (i (j + 1)) * β ^ (j + 1) = (α ^ sgn * β) * (α ^ (i j) * β ^ j) := by
          rw [hi_eq, zpow_add₀ hα_ne, zpow_add₀ hβ_ne, zpow_one]; ring
        dsimp only [Q₁]
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_mul, hcomp_ev P₀, hcomp_ev P₁]
        have hp0 : P₀.eval (j : ℚ) = -(P₁.eval (j : ℚ) * (α ^ (i j) * β ^ j)) := by linarith only [hev0]
        have hp0' : P₀.eval ((j + 1 : ℤ) : ℚ) =
            -(P₁.eval ((j + 1 : ℤ) : ℚ) * ((α ^ sgn * β) * (α ^ (i j) * β ^ j))) := by
          rw [hγ_rel] at hev1; linarith only [hev1]
        rw [hp0, hp0']; ring
    have hcard_le : 4 * K - 1 ≤ Q.natDegree := by
      have hinj : Function.Injective (fun c : Fin (4 * K - 1) => (colVal ⟨c.val, by omega⟩ : ℚ)) := fun a b hab => by
        dsimp only at hab
        have : colVal ⟨a.val, by omega⟩ = colVal ⟨b.val, by omega⟩ := by exact_mod_cast hab
        dsimp only [colVal] at this; exact Fin.ext (by omega)
      calc 4 * K - 1 = (Finset.univ.image (fun c : Fin (4 * K - 1) => (colVal ⟨c.val, by omega⟩ : ℚ))).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        _ ≤ Q.roots.toFinset.card := Finset.card_le_card fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩; exact hQ_roots c
        _ ≤ Q.roots.card := Multiset.toFinset_card_le _
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
    omega
  -- Step 2: Columns of `Mfull` span all of `Fin (2*K) → ℚ`!
  have hspan : Submodule.span ℚ (Set.range Mfull.transpose) = ⊤ := by
    set W := Submodule.span ℚ (Set.range Mfull.transpose)
    by_contra hne_top
    obtain ⟨W', hcomp⟩ := Submodule.exists_isCompl W
    have hW'_ne : W' ≠ ⊥ := fun hbot => hne_top (by
      rw [← hcomp.sup_eq_top, hbot, sup_bot_eq])
    obtain ⟨w, hwW', hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne
    -- Project onto `W'` along `W` using `Submodule.projectionOnto`!
    let proj : (Fin (2 * K) → ℚ) →ₗ[ℚ] W' := W'.projectionOnto W hcomp.symm
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin (2 * K), w r₀ ≠ 0 := by
      by_contra h; push Not at h; exact hw_ne (funext h)
    let f : (Fin (2 * K) → ℚ) →ₗ[ℚ] ℚ := (LinearMap.proj r₀).comp (W'.subtype.comp proj)
    have hf_w : f w ≠ 0 := by
      dsimp only [f, proj]
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.proj_apply]
      have h1 : W'.projectionOnto W hcomp.symm w = ⟨w, hwW'⟩ :=
        Submodule.projectionOnto_apply_left hcomp.symm ⟨w, hwW'⟩
      rw [h1]; exact hr₀
    have hf_W : ∀ v ∈ W, f v = 0 := fun v hv => by
      dsimp only [f, proj]
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.proj_apply]
      have h0 : W'.projectionOnto W hcomp.symm v = 0 :=
        Submodule.projectionOnto_apply_right hcomp.symm ⟨v, hv⟩
      rw [h0]; rfl
    let u : Fin (2 * K) → ℚ := fun r => f (Pi.single r 1)
    have hf_eq : ∀ v : Fin (2 * K) → ℚ, f v = ∑ r : Fin (2 * K), u r * v r := fun v => by
      have hv : v = ∑ r : Fin (2 * K), v r • Pi.single r (1 : ℚ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hcomb : ∑ r : Fin (2 * K), u r • Mfull r = 0 := by
      ext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hmem : Mfull.transpose c ∈ W := Submodule.subset_span ⟨c, rfl⟩
      have h0 := hf_W (Mfull.transpose c) hmem
      rw [hf_eq] at h0
      simpa only [Matrix.transpose_apply] using h0
    have hu0 : ∀ r, u r = 0 := Fintype.linearIndependent_iff.mp hrows_li u hcomb
    have hfw0 : f w = 0 := by rw [hf_eq]; exact Finset.sum_eq_zero fun r _ => by simp [hu0 r]
    exact hf_w hfw0
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent ℚ (Set.range Mfull.transpose)
  have hI_fin : I.Finite := (Set.finite_range Mfull.transpose).subset hI_sub
  let _ : Fintype I := hI_fin.fintype
  let b : Module.Basis I ℚ (Fin (2 * K) → ℚ) :=
    Module.Basis.mk hI_li (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hI_span, hspan])
  have hI_card : Fintype.card I = 2 * K := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h1; exact h1.symm
  -- Map `Fin (2*K) ≃ I` and pick column index `idx : Fin (2*K) → Fin (4*K)`!
  let e : Fin (2 * K) ≃ I := (Fintype.equivFinOfCardEq hI_card).symm
  have hmem_range : ∀ k : Fin (2 * K), ∃ c : Fin (4 * K), Mfull.transpose c = (e k).val := fun k =>
    hI_sub (e k).property
  choose idx hidx using hmem_range
  have hidx_inj : Function.Injective idx := fun a b hab => by
    have heq : (e a).val = (e b).val := by rw [← hidx a, ← hidx b, hab]
    exact e.injective (Subtype.ext heq)
  let T : Fin (2 * K) → ℤ := fun k => colVal (idx k)
  have hT_inj : Function.Injective T := fun a b hab => by
    have hcol : (idx a).val = (idx b).val := by dsimp only [T, colVal] at hab; omega
    exact hidx_inj (Fin.ext hcol)
  have hT_range : ∀ k, -2 * (K : ℤ) ≤ T k ∧ T k < 2 * (K : ℤ) := fun k => by
    have hlt := (idx k).isLt
    dsimp only [T, colVal]; omega
  -- `shearedMatrix K α β i T` has columns equal to `Mfull.transpose (idx k) = (e k).val`, which are linearly independent!
  have hM_cols : (shearedMatrix K α β i T).transpose = fun k => (e k).val := by
    ext k r
    rw [← hidx k]
    rw [Matrix.transpose_apply, Matrix.transpose_apply]
    simp only [shearedMatrix, Mfull, T, colVal]
    have htoNat : (((idx k).val : ℤ) - 2 * (K : ℤ) + 2 * (K : ℤ)).toNat = (idx k).val := by omega
    by_cases h : r.val < K
    · simp only [h, ↓reduceDIte]; rw [htoNat]
    · simp only [h, ↓reduceDIte]; rw [htoNat]
  have hcols_li : LinearIndependent ℚ (shearedMatrix K α β i T).transpose := by
    rw [hM_cols]
    have hfun : (fun k : Fin (2 * K) => (e k).val) = (fun x : I => x.val) ∘ e := by
      ext k; rfl
    rw [hfun]
    exact hI_li.comp e e.injective
  have hdet_ne : (shearedMatrix K α β i T).det ≠ 0 := by
    rw [← Matrix.det_transpose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hcols_li)).ne_zero
  exact ⟨T, hT_inj, hT_range, hdet_ne⟩

end ElementaryZeroEstimate

/-! ## Section 4: 초등 균등분포 상계 `sum_top_bot_frac_le` -/

section ElementaryEquidistribution

/-- 대칭 소수부분 `centeredFrac ξ j := ⌊-ξ * j + 1/2⌋ + ξ * j ∈ (-1/2, 1/2]`. -/
noncomputable def centeredFrac (ξ : ℝ) (j : ℤ) : ℝ :=
  (⌊-ξ * (j : ℝ) + 1 / 2⌋ : ℝ) + ξ * (j : ℝ)

lemma centeredFrac_bounds (ξ : ℝ) (j : ℤ) :
    -(1 / 2 : ℝ) < centeredFrac ξ j ∧ centeredFrac ξ j ≤ 1 / 2 := by
  dsimp only [centeredFrac]
  have h1 := Int.floor_le (-ξ * (j : ℝ) + 1 / 2)
  have h2 := Int.lt_floor_add_one (-ξ * (j : ℝ) + 1 / 2)
  constructor <;> linarith only [h1, h2]

/-- 정수 구간 `[a, b]` 안의 정수 개수는 `b - a + 1` 이하이다 (`a ≤ b`). -/
private lemma card_int_in_interval_le {a b : ℝ} (hab : a ≤ b) (S : Finset ℤ)
    (hS : ∀ j ∈ S, a ≤ (j : ℝ) ∧ (j : ℝ) ≤ b) :
    (S.card : ℝ) ≤ b - a + 1 := by
  by_cases hne : S.Nonempty
  · have hsub : S ⊆ Finset.Icc ⌈a⌉ ⌊b⌋ := fun j hj => by
      have ⟨h1, h2⟩ := hS j hj
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr h1, Int.le_floor.mpr h2⟩
    have hcard : S.card ≤ (Finset.Icc ⌈a⌉ ⌊b⌋).card := Finset.card_le_card hsub
    have hle_fl : ⌈a⌉ ≤ ⌊b⌋ := by
      rcases hne with ⟨j, hj⟩
      have ⟨h1, h2⟩ := hS j hj
      exact le_trans (Int.ceil_le.mpr h1) (Int.le_floor.mpr h2)
    have hicc : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) = (⌊b⌋ : ℝ) - (⌈a⌉ : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hnn : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉ := by omega
      have hcast : ((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) = ⌊b⌋ + 1 - ⌈a⌉ := Int.toNat_of_nonneg hnn
      have hr : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) = (⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) := by exact_mod_cast hcast
      linarith only [hr]
    have hS_r : (S.card : ℝ) ≤ (⌊b⌋ : ℝ) - (⌈a⌉ : ℝ) + 1 := by
      rw [← hicc]; exact_mod_cast hcard
    have hcl := Int.le_ceil a
    have hfl := Int.floor_le b
    linarith only [hS_r, hcl, hfl]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]; linarith only [hab]

/-- 양수 `ξ ∈ (0, 1/1000]`에 대해 대칭 폐구간 `[-2K, 2K]`에서 `centeredFrac ξ j ≥ 2/5`인 인덱스 개수는
`2/3 * K + 2` 이하이다! -/
private lemma card_centeredFrac_ge_pos {K : ℕ} {ξ : ℝ} (hξ_pos : 0 < ξ) (hξ_le : ξ ≤ 1 / 1000) :
    (((Finset.Icc (-2 * (K : ℤ)) (2 * (K : ℤ))).filter
      (fun j => (2 / 5 : ℝ) ≤ centeredFrac ξ j)).card : ℝ) ≤ (2 / 3 : ℝ) * (K : ℝ) + 2 := by
  set S := (Finset.Icc (-2 * (K : ℤ)) (2 * (K : ℤ))).filter (fun j => (2 / 5 : ℝ) ≤ centeredFrac ξ j)
  set L : ℝ := 4 * (K : ℝ) * ξ
  have hL_nn : 0 ≤ L := by positivity
  -- Every `j ∈ S` satisfies `n + 2/5 ≤ ξ * j ≤ n + 1/2` for `n := -⌊-ξ * j + 1/2⌋`!
  have hmem_band : ∀ j ∈ S, ∃ n : ℤ,
      -(L / 2) ≤ (n : ℝ) + 1 / 2 ∧ (n : ℝ) + 2 / 5 ≤ L / 2 ∧
      (n : ℝ) + 2 / 5 ≤ ξ * (j : ℝ) ∧ ξ * (j : ℝ) ≤ (n : ℝ) + 1 / 2 := fun j hj => by
    have ⟨hj_icc, hj_cf⟩ := Finset.mem_filter.mp hj
    have ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj_icc
    have hj_lo : -(L / 2) ≤ ξ * (j : ℝ) := by
      have : -2 * (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      dsimp only [L]; nlinarith only [this, hξ_pos]
    have hj_hi : ξ * (j : ℝ) ≤ L / 2 := by
      have : (j : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hj2
      dsimp only [L]; nlinarith only [this, hξ_pos]
    let n : ℤ := -⌊-ξ * (j : ℝ) + 1 / 2⌋
    have hn_r : (n : ℝ) = -(⌊-ξ * (j : ℝ) + 1 / 2⌋ : ℝ) := by push_cast [n]; rfl
    have hcf_up := (centeredFrac_bounds ξ j).2
    dsimp only [centeredFrac] at hj_cf hcf_up
    refine ⟨n, ?_, ?_, ?_, ?_⟩ <;> linarith only [hj_lo, hj_hi, hj_cf, hcf_up, hn_r]
  -- Count `j ∈ S` inside a single band `n`: at most `(min (L/2) (n+1/2) - max (-L/2) (n+2/5)) / ξ + 1`!
  let bandSet : ℤ → Finset ℤ := fun n =>
    S.filter fun j => (n : ℝ) + 2 / 5 ≤ ξ * (j : ℝ) ∧ ξ * (j : ℝ) ≤ (n : ℝ) + 1 / 2
  have hband_card : ∀ n : ℤ, (bandSet n).card = 0 ∨
      ((bandSet n).card : ℝ) ≤
        (min (L / 2) ((n : ℝ) + 1 / 2) - max (-(L / 2)) ((n : ℝ) + 2 / 5)) / ξ + 1 := fun n => by
    by_cases hne : (bandSet n).Nonempty
    · right
      have hab : max (-(L / 2)) ((n : ℝ) + 2 / 5) / ξ ≤ min (L / 2) ((n : ℝ) + 1 / 2) / ξ := by
        rcases hne with ⟨j, hj⟩
        have ⟨hjS, h1, h2⟩ := Finset.mem_filter.mp hj
        have ⟨hj1, hj2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hjS).1
        have hj_lo : -(L / 2) ≤ ξ * (j : ℝ) := by
          have : -2 * (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
          dsimp only [L]; nlinarith only [this, hξ_pos]
        have hj_hi : ξ * (j : ℝ) ≤ L / 2 := by
          have : (j : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hj2
          dsimp only [L]; nlinarith only [this, hξ_pos]
        exact div_le_div_of_nonneg_right (le_trans (max_le hj_lo h1) (le_min hj_hi h2)) hξ_pos.le
      have hbd := card_int_in_interval_le hab (bandSet n) fun j hj => by
        have ⟨hjS, h1, h2⟩ := Finset.mem_filter.mp hj
        have ⟨hj1, hj2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hjS).1
        have hj_lo : -(L / 2) ≤ ξ * (j : ℝ) := by
          have : -2 * (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
          dsimp only [L]; nlinarith only [this, hξ_pos]
        have hj_hi : ξ * (j : ℝ) ≤ L / 2 := by
          have : (j : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hj2
          dsimp only [L]; nlinarith only [this, hξ_pos]
        constructor
        · rw [div_le_iff₀ hξ_pos, mul_comm]; exact max_le hj_lo h1
        · rw [le_div_iff₀ hξ_pos, mul_comm]; exact le_min hj_hi h2
      rw [sub_div]; exact hbd
    · left; exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
  -- Case split on `L < 14 / 5` vs `14 / 5 ≤ L`!
  by_cases hL_small : L < 14 / 5
  · -- Only `n ∈ {-1, 0}` can intersect `[-L/2, L/2]`!
    have hsub : S ⊆ bandSet (-1) ∪ bandSet 0 := fun j hj => by
      rcases hmem_band j hj with ⟨n, h1, h2, h3, h4⟩
      have hn_lo : (-2 : ℤ) < n := by
        have : (-19 / 10 : ℝ) < (n : ℝ) := by linarith only [h1, hL_small]
        have : (-2 : ℝ) < (n : ℝ) := by linarith only [this]
        exact_mod_cast this
      have hn_hi : n < (1 : ℤ) := by
        have : (n : ℝ) < 1 := by linarith only [h2, hL_small]
        exact_mod_cast this
      have hn_cases : n = -1 ∨ n = 0 := by omega
      rcases hn_cases with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h3, h4⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h3, h4⟩)
    have hcard_le : (S.card : ℝ) ≤ ((bandSet (-1)).card : ℝ) + ((bandSet 0).card : ℝ) := by
      have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      exact_mod_cast this
    -- Bound each of `bandSet (-1)` and `bandSet 0` cleanly!
    have h_m1 : ((bandSet (-1)).card : ℝ) ≤ max 0 (min (1 / 10) (L / 2 - 1 / 2)) / ξ + 1 := by
      rcases hband_card (-1) with h0 | hle
      · rw [h0, Nat.cast_zero]; positivity
      · refine le_trans hle ?_
        have hnum : min (L / 2) ((-1 : ℤ) + (1 / 2 : ℝ)) - max (-(L / 2)) ((-1 : ℤ) + (2 / 5 : ℝ)) ≤
            max 0 (min (1 / 10) (L / 2 - 1 / 2)) := by
          push_cast
          have h1 : min (L / 2) (-1 + (1 / 2 : ℝ)) ≤ -1 / 2 := by
            exact le_trans (min_le_right _ _) (by norm_num)
          have h2 : max (-(L / 2)) (-1 + (2 / 5 : ℝ)) ≥ -(L / 2) := le_max_left _ _
          have h3 : max (-(L / 2)) (-1 + (2 / 5 : ℝ)) ≥ -3 / 5 := by
            exact le_trans (by norm_num) (le_max_right _ _)
          exact le_trans (le_min (by linarith only [h1, h3]) (by linarith only [h1, h2])) (le_max_right _ _)
        have := div_le_div_of_nonneg_right hnum hξ_pos.le
        linarith only [this]
    have h_0 : ((bandSet 0).card : ℝ) ≤ max 0 (min (1 / 10) (L / 2 - 2 / 5)) / ξ + 1 := by
      rcases hband_card 0 with h0 | hle
      · rw [h0, Nat.cast_zero]; positivity
      · refine le_trans hle ?_
        have hnum : min (L / 2) ((0 : ℤ) + (1 / 2 : ℝ)) - max (-(L / 2)) ((0 : ℤ) + (2 / 5 : ℝ)) ≤
            max 0 (min (1 / 10) (L / 2 - 2 / 5)) := by
          push_cast
          have h1 : min (L / 2) (0 + (1 / 2 : ℝ)) ≤ 1 / 2 := le_trans (min_le_right _ _) (by norm_num)
          have h2 : min (L / 2) (0 + (1 / 2 : ℝ)) ≤ L / 2 := min_le_left _ _
          have h3 : max (-(L / 2)) (0 + (2 / 5 : ℝ)) ≥ 2 / 5 := le_trans (by norm_num) (le_max_right _ _)
          exact le_trans (le_min (by linarith only [h1, h3]) (by linarith only [h2, h3])) (le_max_right _ _)
        have := div_le_div_of_nonneg_right hnum hξ_pos.le
        linarith only [this]
    -- Elementary piecewise inequality: `max 0 (min (1/10) (L/2 - 1/2)) + max 0 (min (1/10) (L/2 - 2/5)) ≤ L / 6`!
    have hpw : max (0 : ℝ) (min (1 / 10) (L / 2 - 1 / 2)) +
        max (0 : ℝ) (min (1 / 10) (L / 2 - 2 / 5)) ≤ L / 6 := by
      by_cases hL1 : L ≤ 4 / 5
      · have a1 : min (1 / 10 : ℝ) (L / 2 - 1 / 2) ≤ 0 := le_trans (min_le_right _ _) (by linarith only [hL1])
        have a2 : min (1 / 10 : ℝ) (L / 2 - 2 / 5) ≤ 0 := le_trans (min_le_right _ _) (by linarith only [hL1])
        rw [max_eq_left a1, max_eq_left a2]; linarith only [hL_nn]
      · by_cases hL2 : L ≤ 1
        · have a1 : min (1 / 10 : ℝ) (L / 2 - 1 / 2) ≤ 0 := le_trans (min_le_right _ _) (by linarith only [hL2])
          have a2 : max (0 : ℝ) (min (1 / 10) (L / 2 - 2 / 5)) ≤ L / 2 - 2 / 5 :=
            max_le (by linarith only [hL1]) (min_le_right _ _)
          rw [max_eq_left a1]; linarith only [a2, hL2]
        · by_cases hL3 : L ≤ 6 / 5
          · have a1 : max (0 : ℝ) (min (1 / 10) (L / 2 - 1 / 2)) ≤ L / 2 - 1 / 2 :=
              max_le (by linarith only [hL2]) (min_le_right _ _)
            have a2 : max (0 : ℝ) (min (1 / 10) (L / 2 - 2 / 5)) ≤ 1 / 10 :=
              max_le (by norm_num) (min_le_left _ _)
            linarith only [a1, a2, hL3]
          · have a1 : max (0 : ℝ) (min (1 / 10) (L / 2 - 1 / 2)) ≤ 1 / 10 :=
              max_le (by norm_num) (min_le_left _ _)
            have a2 : max (0 : ℝ) (min (1 / 10) (L / 2 - 2 / 5)) ≤ 1 / 10 :=
              max_le (by norm_num) (min_le_left _ _)
            linarith only [a1, a2, hL3]
    have hdiv_le : (L / 6) / ξ = (2 / 3 : ℝ) * (K : ℝ) := by
      dsimp only [L]; field_simp [hξ_pos.ne']; ring
    have hsum_div : max (0 : ℝ) (min (1 / 10) (L / 2 - 1 / 2)) / ξ +
        max (0 : ℝ) (min (1 / 10) (L / 2 - 2 / 5)) / ξ ≤ (2 / 3 : ℝ) * (K : ℝ) := by
      rw [← add_div, ← hdiv_le]
      exact div_le_div_of_nonneg_right hpw hξ_pos.le
    linarith only [hcard_le, h_m1, h_0, hsum_div]
  · -- Case `L ≥ 14 / 5`: at most `L + 1.1 ≤ 1.4 * L` bands, each with `≤ 0.1 / ξ + 1` points!
    push Not at hL_small
    let Nset : Finset ℤ := Finset.Icc ⌈-(L / 2) - 1 / 2⌉ ⌊L / 2 - 2 / 5⌋
    have hsub : S ⊆ Nset.biUnion bandSet := fun j hj => by
      rcases hmem_band j hj with ⟨n, h1, h2, h3, h4⟩
      refine Finset.mem_biUnion.mpr ⟨n, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_filter.mpr ⟨hj, h3, h4⟩⟩
      · exact Int.ceil_le.mpr (by linarith only [h1])
      · exact Int.le_floor.mpr (by linarith only [h2])
    have hcard_each : ∀ n ∈ Nset, ((bandSet n).card : ℝ) ≤ (1 / 10 : ℝ) / ξ + 1 := fun n _ => by
      rcases hband_card n with h0 | hle
      · rw [h0, Nat.cast_zero]; positivity
      · refine le_trans hle ?_
        have hnum : min (L / 2) ((n : ℝ) + 1 / 2) - max (-(L / 2)) ((n : ℝ) + 2 / 5) ≤ 1 / 10 := by
          have h1 : min (L / 2) ((n : ℝ) + 1 / 2) ≤ (n : ℝ) + 1 / 2 := min_le_right _ _
          have h2 : (n : ℝ) + 2 / 5 ≤ max (-(L / 2)) ((n : ℝ) + 2 / 5) := le_max_right _ _
          linarith only [h1, h2]
        have := div_le_div_of_nonneg_right hnum hξ_pos.le
        linarith only [this]
    have hcard_N : (Nset.card : ℝ) ≤ L + 11 / 10 := by
      have hab : -(L / 2) - 1 / 2 ≤ L / 2 - 2 / 5 := by linarith only [hL_small]
      have h1 := card_int_in_interval_le hab Nset fun n hn => by
        have ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        exact ⟨Int.ceil_le.mp h1, Int.le_floor.mp h2⟩
      linarith only [h1]
    have hS_le : (S.card : ℝ) ≤ (Nset.card : ℝ) * ((1 / 10 : ℝ) / ξ + 1) := by
      have h1 : S.card ≤ ∑ n ∈ Nset, (bandSet n).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      have h2 : (S.card : ℝ) ≤ ∑ n ∈ Nset, ((bandSet n).card : ℝ) := by exact_mod_cast h1
      calc (S.card : ℝ) ≤ ∑ n ∈ Nset, ((bandSet n).card : ℝ) := h2
        _ ≤ ∑ _n ∈ Nset, ((1 / 10 : ℝ) / ξ + 1) := Finset.sum_le_sum hcard_each
        _ = (Nset.card : ℝ) * ((1 / 10 : ℝ) / ξ + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hN_le_14L : (Nset.card : ℝ) ≤ (7 / 5 : ℝ) * L := by linarith only [hcard_N, hL_small]
    have hprod : ((7 / 5 : ℝ) * L) * ((1 / 10 : ℝ) / ξ + 1) ≤ (2 / 3 : ℝ) * (K : ℝ) := by
      have heq : ((7 / 5 : ℝ) * L) * ((1 / 10 : ℝ) / ξ + 1) =
          (14 / 25 : ℝ) * (K : ℝ) + (28 / 5 : ℝ) * (K : ℝ) * ξ := by
        dsimp only [L]; field_simp [hξ_pos.ne']; ring
      rw [heq]
      have hξ_term : (28 / 5 : ℝ) * (K : ℝ) * ξ ≤ (28 / 5000 : ℝ) * (K : ℝ) := by
        have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        nlinarith only [hξ_le, hKnn]
      have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      linarith only [hξ_term, hKnn]
    have hpos_f : 0 ≤ (1 / 10 : ℝ) / ξ + 1 := by positivity
    calc (S.card : ℝ) ≤ (Nset.card : ℝ) * ((1 / 10 : ℝ) / ξ + 1) := hS_le
      _ ≤ ((7 / 5 : ℝ) * L) * ((1 / 10 : ℝ) / ξ + 1) := mul_le_mul_of_nonneg_right hN_le_14L hpos_f
      _ ≤ (2 / 3 : ℝ) * (K : ℝ) := hprod
      _ ≤ (2 / 3 : ℝ) * (K : ℝ) + 2 := by linarith

/-- 임의의 부호 $|\xi| \le 1/1000$에 대해 `centeredFrac ξ j ≥ 2/5`인 인덱스 개수 및
`centeredFrac ξ j ≤ -2/5`인 인덱스 개수 모두 `2/3 * K + 2` 이하이다! -/
private lemma card_centeredFrac_extreme_le {K : ℕ} {ξ : ℝ} (hξ : |ξ| ≤ 1 / 1000) :
    (((Finset.Ico (-2 * (K : ℤ)) (2 * (K : ℤ))).filter
      (fun j => (2 / 5 : ℝ) ≤ centeredFrac ξ j)).card : ℝ) ≤ (2 / 3 : ℝ) * (K : ℝ) + 2 ∧
    (((Finset.Ico (-2 * (K : ℤ)) (2 * (K : ℤ))).filter
      (fun j => centeredFrac ξ j ≤ -(2 / 5 : ℝ))).card : ℝ) ≤ (2 / 3 : ℝ) * (K : ℝ) + 2 := by
  -- Helper: negation symmetry `centeredFrac (-ξ) j ≤ -centeredFrac ξ j` (actually exact except at half-integers)!
  -- Even cleaner: `centeredFrac (-ξ) (-j) = centeredFrac ξ j`!
  have hsym_neg : ∀ (η : ℝ) (j : ℤ), centeredFrac (-η) (-j) = centeredFrac η j := fun η j => by
    simp only [centeredFrac, Int.cast_neg, neg_mul, mul_neg, neg_neg]
  -- And for `-centeredFrac ξ j`: if `centeredFrac ξ j ≤ -2/5`, then `centeredFrac ξ (-j) ≥ 2/5`!
  -- Wait: check! `centeredFrac ξ j = ⌊-ξ j + 1/2⌋ + ξ j ≤ -2/5`
  -- implies `-1/2 < ⌊-ξ j + 1/2⌋ + ξ j ≤ -2/5`, so setting `m = -⌊-ξ j + 1/2⌋`,
  -- `2/5 ≤ m - ξ j < 1/2`, hence `⌊ξ j + 1/2⌋ = m` (since `m < ξ j + 1/2 + 0.1`? Wait: `m ≤ ξ j + 1/2` and `m + 1 > ξ j + 1/2`!),
  -- so `centeredFrac ξ (-j) = ⌊ξ j + 1/2⌋ - ξ j = m - ξ j ≥ 2/5`!!
  have hflip : ∀ (η : ℝ) (j : ℤ), centeredFrac η j ≤ -(2 / 5 : ℝ) →
      (2 / 5 : ℝ) ≤ centeredFrac η (-j) := fun η j hle => by
    have hgt := (centeredFrac_bounds η j).1
    dsimp only [centeredFrac] at hle hgt ⊢
    let m : ℤ := -⌊-η * (j : ℝ) + 1 / 2⌋
    have hm_r : (m : ℝ) = -(⌊-η * (j : ℝ) + 1 / 2⌋ : ℝ) := by push_cast [m]; rfl
    have hfl : ⌊-η * ((-j : ℤ) : ℝ) + 1 / 2⌋ = m := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith only [hle, hgt, hm_r]
    rw [hfl]; push_cast; linarith only [hle, hm_r]
  -- First prove the bound on the symmetric closed interval `Icc (-2K) (2K)` for all `|ξ| ≤ 1/1000`!
  have hIcc_ge : ∀ (η : ℝ), |η| ≤ 1 / 1000 →
      (((Finset.Icc (-2 * (K : ℤ)) (2 * (K : ℤ))).filter
        (fun j => (2 / 5 : ℝ) ≤ centeredFrac η j)).card : ℝ) ≤ (2 / 3 : ℝ) * (K : ℝ) + 2 := fun η hη => by
    rcases lt_trichotomy η 0 with hneg | rfl | hpos
    · have hη'_pos : 0 < -η := by linarith only [hneg]
      have hη'_le : -η ≤ 1 / 1000 := by
        rw [abs_le] at hη; linarith only [hη.1]
      have hcard_eq : ((Finset.Icc (-2 * (K : ℤ)) (2 * (K : ℤ))).filter
          (fun j => (2 / 5 : ℝ) ≤ centeredFrac η j)).card =
          ((Finset.Icc (-2 * (K : ℤ)) (2 * (K : ℤ))).filter
          (fun j => (2 / 5 : ℝ) ≤ centeredFrac (-η) j)).card := by
        refine Finset.card_bij (fun j _ => -j)
          (fun j hj => by
            have ⟨h1, h2⟩ := Finset.mem_filter.mp hj
            have ⟨ha, hb⟩ := Finset.mem_Icc.mp h1
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
            rwa [hsym_neg η j])
          (fun a _ b _ hab => by omega)
          (fun j hj => by
            have ⟨h1, h2⟩ := Finset.mem_filter.mp hj
            have ⟨ha, hb⟩ := Finset.mem_Icc.mp h1
            refine ⟨-j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, neg_neg j⟩
            rw [← hsym_neg η (-j), neg_neg]; exact h2)
      rw [hcard_eq]
      exact card_centeredFrac_ge_pos hη'_pos hη'_le
    · have hempty : (Finset.Icc (-2 * (K : ℤ)) (2 * (K : ℤ))).filter
          (fun j => (2 / 5 : ℝ) ≤ centeredFrac 0 j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _
        simp only [centeredFrac, neg_zero, zero_mul, zero_add, add_zero]
        have hfl : (⌊(1 / 2 : ℝ)⌋ : ℤ) = 0 := by rw [Int.floor_eq_iff]; norm_num
        rw [hfl]; norm_num
      rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
    · exact card_centeredFrac_ge_pos hpos ((abs_le.mp hη).2)
  have hsub_ico : Finset.Ico (-2 * (K : ℤ)) (2 * (K : ℤ)) ⊆ Finset.Icc (-2 * (K : ℤ)) (2 * (K : ℤ)) :=
    Finset.Ico_subset_Icc_self
  constructor
  · have hle : ((Finset.Ico (-2 * (K : ℤ)) (2 * (K : ℤ))).filter
        (fun j => (2 / 5 : ℝ) ≤ centeredFrac ξ j)).card ≤
        ((Finset.Icc (-2 * (K : ℤ)) (2 * (K : ℤ))).filter
        (fun j => (2 / 5 : ℝ) ≤ centeredFrac ξ j)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub_ico)
    exact le_trans (by exact_mod_cast hle) (hIcc_ge ξ hξ)
  · have hcard_le : ((Finset.Ico (-2 * (K : ℤ)) (2 * (K : ℤ))).filter
        (fun j => centeredFrac ξ j ≤ -(2 / 5 : ℝ))).card ≤
        ((Finset.Icc (-2 * (K : ℤ)) (2 * (K : ℤ))).filter
        (fun j => (2 / 5 : ℝ) ≤ centeredFrac ξ j)).card := by
      refine Finset.card_le_card_of_injOn (fun j => -j) (fun j hj => ?_)
        (fun a _ b _ hab => by dsimp only at hab; omega)
      have ⟨h1, h2⟩ := Finset.mem_filter.mp hj
      have ⟨ha, hb⟩ := Finset.mem_Ico.mp h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, hflip ξ j h2⟩
    exact le_trans (by exact_mod_cast hcard_le) (hIcc_ge ξ hξ)

/-- **정리 53.4 (`sum_top_bot_frac_le` — 대칭 소수부분 상·하위 $K$합 차이 상계)**:
$|\xi| \le \frac{1}{1000}$일 때, 구간 $[-2K, 2K)$의 임의의 크기 $K$ 부분집합 $A, B$에 대해
$$\sum_{j \in A} \mathrm{centeredFrac}(\xi, j) - \sum_{j \in B} \mathrm{centeredFrac}(\xi, j)
  \le \frac{14}{15} K + 1.$$ -/
theorem sum_top_bot_frac_le {K : ℕ} {ξ : ℝ} (hξ : |ξ| ≤ 1 / 1000)
    {A B : Finset ℤ}
    (hA_sub : A ⊆ Finset.Ico (-2 * (K : ℤ)) (2 * (K : ℤ))) (hA_card : A.card = K)
    (hB_sub : B ⊆ Finset.Ico (-2 * (K : ℤ)) (2 * (K : ℤ))) (hB_card : B.card = K) :
    (∑ j ∈ A, centeredFrac ξ j) - (∑ j ∈ B, centeredFrac ξ j) ≤ (14 / 15 : ℝ) * (K : ℝ) + 1 := by
  have ⟨hhi, hlo⟩ := card_centeredFrac_extreme_le (K := K) hξ
  have hA_le : ∑ j ∈ A, centeredFrac ξ j ≤ (7 / 15 : ℝ) * (K : ℝ) + 1 / 5 := by
    have hpt : ∀ j ∈ A, centeredFrac ξ j ≤
        (2 / 5 : ℝ) + (if (2 / 5 : ℝ) ≤ centeredFrac ξ j then (1 / 10 : ℝ) else 0) := fun j _ => by
      have hub := (centeredFrac_bounds ξ j).2
      split_ifs with h <;> linarith only [h, hub]
    calc ∑ j ∈ A, centeredFrac ξ j
        ≤ ∑ j ∈ A, ((2 / 5 : ℝ) + (if (2 / 5 : ℝ) ≤ centeredFrac ξ j then (1 / 10 : ℝ) else 0)) :=
          Finset.sum_le_sum hpt
      _ = (A.card : ℝ) * (2 / 5 : ℝ) +
          ((A.filter (fun j => (2 / 5 : ℝ) ≤ centeredFrac ξ j)).card : ℝ) * (1 / 10 : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (2 / 5 : ℝ) + ((2 / 3 : ℝ) * (K : ℝ) + 2) * (1 / 10 : ℝ) := by
          rw [hA_card]
          have hsub : (A.filter (fun j => (2 / 5 : ℝ) ≤ centeredFrac ξ j)).card ≤
              ((Finset.Ico (-2 * (K : ℤ)) (2 * (K : ℤ))).filter (fun j => (2 / 5 : ℝ) ≤ centeredFrac ξ j)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ hA_sub)
          have hsub_r : ((A.filter (fun j => (2 / 5 : ℝ) ≤ centeredFrac ξ j)).card : ℝ) ≤
              (2 / 3 : ℝ) * (K : ℝ) + 2 := le_trans (by exact_mod_cast hsub) hhi
          linarith only [hsub_r]
      _ = (7 / 15 : ℝ) * (K : ℝ) + 1 / 5 := by ring
  have hB_ge : -((7 / 15 : ℝ) * (K : ℝ) + 1 / 5) ≤ ∑ j ∈ B, centeredFrac ξ j := by
    have hpt : ∀ j ∈ B, -centeredFrac ξ j ≤
        (2 / 5 : ℝ) + (if centeredFrac ξ j ≤ -(2 / 5 : ℝ) then (1 / 10 : ℝ) else 0) := fun j _ => by
      have hlb := (centeredFrac_bounds ξ j).1
      split_ifs with h <;> linarith only [h, hlb]
    have hneg : ∑ j ∈ B, (-centeredFrac ξ j) ≤ (7 / 15 : ℝ) * (K : ℝ) + 1 / 5 := by
      calc ∑ j ∈ B, (-centeredFrac ξ j)
          ≤ ∑ j ∈ B, ((2 / 5 : ℝ) + (if centeredFrac ξ j ≤ -(2 / 5 : ℝ) then (1 / 10 : ℝ) else 0)) :=
            Finset.sum_le_sum hpt
        _ = (B.card : ℝ) * (2 / 5 : ℝ) +
            ((B.filter (fun j => centeredFrac ξ j ≤ -(2 / 5 : ℝ))).card : ℝ) * (1 / 10 : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
                Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
        _ ≤ (K : ℝ) * (2 / 5 : ℝ) + ((2 / 3 : ℝ) * (K : ℝ) + 2) * (1 / 10 : ℝ) := by
            rw [hB_card]
            have hsub : (B.filter (fun j => centeredFrac ξ j ≤ -(2 / 5 : ℝ))).card ≤
                ((Finset.Ico (-2 * (K : ℤ)) (2 * (K : ℤ))).filter (fun j => centeredFrac ξ j ≤ -(2 / 5 : ℝ))).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ hB_sub)
            have hsub_r : ((B.filter (fun j => centeredFrac ξ j ≤ -(2 / 5 : ℝ))).card : ℝ) ≤
                (2 / 3 : ℝ) * (K : ℝ) + 2 := le_trans (by exact_mod_cast hsub) hlo
            linarith only [hsub_r]
        _ = (7 / 15 : ℝ) * (K : ℝ) + 1 / 5 := by ring
    rw [Finset.sum_neg_distrib] at hneg
    linarith only [hneg]
  linarith only [hA_le, hB_ge]

end ElementaryEquidistribution

/-! ## Section 5: 비둘기집 원리만으로 전단 보조원소 $\beta \equiv 1 \pmod p$ 구성 -/

section AuxiliaryBeta

/-- **정리 53.5 (`exists_sheared_auxiliary_beta` — 무-Chebyshev 비둘기집 $\beta$ 구성)**:
서로 다른 소수 $p, p_a, p_b$와 지수 $e_a, e_b \ge 1$, 그리고 파라미터 $U_{\max}, Q, B_{\text{buck}} \ge 1$가
$U_{\max} < e_a$, $2 \le Q < \min(p, p_a, p_b)$, $(p - 1) \cdot B_{\text{buck}} < U_{\max} \cdot (Q - Q / 2 + 1)$을
만족하면, 정수 $u_1, u_2$와 자연수 $d_1, d_2 \in [Q/2, Q]$가 존재하여:
1. $|u_1| < U_{\max}$,
2. $\left|u_2 + \frac{u_1}{e_a} e_b\right| \le \frac{1}{B_{\text{buck}}}$,
3. $\beta := p_a^{u_1} p_b^{u_2} \frac{d_1}{d_2}$가 $\beta \ne 1$, $\mathrm{QValGe}\, p\, 1\, (\beta - 1)$,
   $\mathrm{QValGe}\, p\, 0\, \beta$, $\mathrm{QValGe}\, p\, 0\, \beta^{-1}$을 만족하며,
4. $p_a \nmid a_0, b_0$인 임의의 $\alpha = \pm \frac{a_0 p_a^{e_a}}{b_0 p_b^{e_b}}$에 대해
   $\alpha \beta \ne 1$ 및 $\alpha^{-1} \beta \ne 1$이 성립한다! -/
theorem exists_sheared_auxiliary_beta
    {p p_a p_b e_a e_b U_max Q B_buck : ℕ}
    (hp : p.Prime) (hpa : p_a.Prime) (hpb : p_b.Prime)
    (hpa_p : p_a ≠ p) (hpb_p : p_b ≠ p) (hpa_pb : p_a ≠ p_b)
    (hea : 1 ≤ e_a) (hU_pos : 1 ≤ U_max) (hU_lt : U_max < e_a)
    (hB_pos : 1 ≤ B_buck) (hQ_ge2 : 2 ≤ Q)
    (hQ_lt_p : Q < p) (hQ_lt_pa : Q < p_a) (hQ_lt_pb : Q < p_b)
    (hpigeon : (p - 1) * B_buck < U_max * (Q - Q / 2 + 1)) :
    ∃ (u₁ u₂ : ℤ) (d₁ d₂ : ℕ),
      Q / 2 ≤ d₁ ∧ d₁ ≤ Q ∧ Q / 2 ≤ d₂ ∧ d₂ ≤ Q ∧
      u₁.natAbs < U_max ∧
      |(u₂ : ℝ) + (u₁ : ℝ) / (e_a : ℝ) * (e_b : ℝ)| ≤ 1 / (B_buck : ℝ) ∧
      let β : ℚ := (p_a : ℚ) ^ u₁ * (p_b : ℚ) ^ u₂ * (d₁ : ℚ) / (d₂ : ℚ)
      β ≠ 0 ∧ β ≠ 1 ∧
      QValGe p 0 β ∧ QValGe p 0 β⁻¹ ∧ QValGe p 1 (β - 1) ∧
      (∀ (s : ℤ) (a₀ b₀ : ℕ), (s = 1 ∨ s = -1) → 1 ≤ a₀ → 1 ≤ b₀ → ¬ p_a ∣ a₀ → ¬ p_a ∣ b₀ →
        let α : ℚ := (s : ℚ) * (a₀ : ℚ) * (p_a : ℚ) ^ e_a / ((b₀ : ℚ) * (p_b : ℚ) ^ e_b)
        α * β ≠ 1 ∧ α⁻¹ * β ≠ 1) := by
  -- Step 1: Bucket pigeonhole on `u ∈ range U_max` by `bucket u := B_buck * (u * e_b % e_a) / e_a < B_buck`!
  let bucket : ℕ → ℕ := fun u => B_buck * ((u * e_b) % e_a) / e_a
  have hbucket_lt : ∀ u ∈ Finset.range U_max, bucket u ∈ Finset.range B_buck := fun u _ => by
    rw [Finset.mem_range]
    dsimp only [bucket]
    have hmod : (u * e_b) % e_a < e_a := Nat.mod_lt _ (by omega)
    exact Nat.div_lt_of_lt_mul (by nlinarith)
  -- There exists a bucket `b₀ < B_buck` whose fiber `U₀` satisfies `U_max ≤ B_buck * U₀.card`!
  have hex_bucket : ∃ b₀ ∈ Finset.range B_buck,
      U_max ≤ B_buck * ((Finset.range U_max).filter (fun u => bucket u = b₀)).card := by
    by_contra hall; push Not at hall
    have hsum : ∑ b₀ ∈ Finset.range B_buck,
        ((Finset.range U_max).filter (fun u => bucket u = b₀)).card = U_max := by
      rw [← Finset.card_biUnion]
      · have heq : (Finset.range B_buck).biUnion (fun b₀ => (Finset.range U_max).filter (fun u => bucket u = b₀)) =
            Finset.range U_max := by
          ext u; simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun ⟨_, _, hu, _⟩ => hu, fun hu => ⟨bucket u, hbucket_lt u hu, hu, rfl⟩⟩
        rw [heq, Finset.card_range]
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
    have hlt_sum : B_buck * U_max < B_buck * U_max := by
      calc B_buck * U_max
          = ∑ b₀ ∈ Finset.range B_buck, B_buck * ((Finset.range U_max).filter (fun u => bucket u = b₀)).card := by
            rw [← Finset.mul_sum, hsum]
        _ < ∑ _b₀ ∈ Finset.range B_buck, U_max :=
            Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ hall
        _ = B_buck * U_max := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact lt_irrefl _ hlt_sum
  obtain ⟨b₀, _, hU₀_card⟩ := hex_bucket
  set U₀ := (Finset.range U_max).filter (fun u => bucket u = b₀)
  set D := Finset.Icc (Q / 2) Q
  have hD_card : D.card = Q - Q / 2 + 1 := by
    dsimp only [D]; rw [Nat.card_Icc]; omega
  -- Step 2: Pigeonhole on `U₀ ×ˢ D → (ZMod p)ˣ`!
  have : Fact p.Prime := ⟨hp⟩
  have hpa_ne0 : (p_a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => hpa_p ((Nat.prime_dvd_prime_iff_eq hp hpa).mp hd).symm
  have hpb_ne0 : (p_b : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => hpb_p ((Nat.prime_dvd_prime_iff_eq hp hpb).mp hd).symm
  have hd_ne0 : ∀ d ∈ D, (d : ZMod p) ≠ 0 := fun d hd => by
    have ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
    have hd_pos : 0 < d := by omega
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hd_pos (lt_of_le_of_lt h2 hQ_lt_p)
  let ψ : ℕ × ℕ → ZMod p := fun x =>
    (p_a : ZMod p) ^ x.1 * ((p_b : ZMod p) ^ (x.1 * e_b / e_a))⁻¹ * (x.2 : ZMod p)
  let target : Finset (ZMod p) := Finset.univ.erase 0
  have htarget_card : target.card = p - 1 := by
    dsimp only [target]
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
  have hmaps : ∀ x ∈ U₀ ×ˢ D, ψ x ∈ target := fun x hx => by
    have ⟨_, hx2⟩ := Finset.mem_product.mp hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    dsimp only [ψ]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hpa_ne0) (inv_ne_zero (pow_ne_zero _ hpb_ne0)))
      (hd_ne0 x.2 hx2)
  have hcard_gt : target.card < (U₀ ×ˢ D).card := by
    rw [htarget_card, Finset.card_product, hD_card]
    have hmul : (p - 1) * B_buck < (U₀.card * (Q - Q / 2 + 1)) * B_buck := by
      calc (p - 1) * B_buck < U_max * (Q - Q / 2 + 1) := hpigeon
        _ ≤ (B_buck * U₀.card) * (Q - Q / 2 + 1) := Nat.mul_le_mul_right _ hU₀_card
        _ = (U₀.card * (Q - Q / 2 + 1)) * B_buck := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  obtain ⟨⟨u₁n, d₁⟩, hmem1, ⟨u₂n, d₂⟩, hmem2, hne_pair, hφ_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_gt hmaps
  have ⟨hu1_U0, hd1_D⟩ := Finset.mem_product.mp hmem1
  have ⟨hu2_U0, hd2_D⟩ := Finset.mem_product.mp hmem2
  have ⟨hu1_lt, hbuck1⟩ := Finset.mem_filter.mp hu1_U0
  have ⟨hu2_lt, hbuck2⟩ := Finset.mem_filter.mp hu2_U0
  rw [Finset.mem_range] at hu1_lt hu2_lt
  have ⟨hd1_lo, hd1_hi⟩ := Finset.mem_Icc.mp hd1_D
  have ⟨hd2_lo, hd2_hi⟩ := Finset.mem_Icc.mp hd2_D
  have hd1_pos : 0 < d₁ := by omega
  have hd2_pos : 0 < d₂ := by omega
  let u₁ : ℤ := (u₁n : ℤ) - (u₂n : ℤ)
  let u₂ : ℤ := -((u₁n * e_b / e_a : ℕ) : ℤ) + ((u₂n * e_b / e_a : ℕ) : ℤ)
  refine ⟨u₁, u₂, d₁, d₂, hd1_lo, hd1_hi, hd2_lo, hd2_hi, ?_, ?_, ?_⟩
  · -- `u₁.natAbs < U_max`
    dsimp only [u₁]; omega
  · -- `|u₂ + u₁ / e_a * e_b| ≤ 1 / B_buck`
    have hea_pos : (0 : ℝ) < (e_a : ℝ) := by exact_mod_cast (by omega : 0 < e_a)
    have hB_rpos : (0 : ℝ) < (B_buck : ℝ) := by exact_mod_cast (by omega : 0 < B_buck)
    let q₁n : ℕ := u₁n * e_b / e_a
    let q₂n : ℕ := u₂n * e_b / e_a
    let r₁ := (u₁n * e_b) % e_a
    let r₂ := (u₂n * e_b) % e_a
    have hdiv1 : q₁n * e_a + r₁ = u₁n * e_b := Nat.div_add_mod' _ _
    have hdiv2 : q₂n * e_a + r₂ = u₂n * e_b := Nat.div_add_mod' _ _
    have hrew : (u₂ : ℝ) + (u₁ : ℝ) / (e_a : ℝ) * (e_b : ℝ) = ((r₁ : ℝ) - (r₂ : ℝ)) / (e_a : ℝ) := by
      have h1 : (q₁n : ℝ) * (e_a : ℝ) + (r₁ : ℝ) = (u₁n : ℝ) * (e_b : ℝ) := by exact_mod_cast hdiv1
      have h2 : (q₂n : ℝ) * (e_a : ℝ) + (r₂ : ℝ) = (u₂n : ℝ) * (e_b : ℝ) := by exact_mod_cast hdiv2
      have hu1_r : (u₁ : ℝ) = (u₁n : ℝ) - (u₂n : ℝ) := by dsimp only [u₁]; push_cast; rfl
      have hu2_r : (u₂ : ℝ) = -(q₁n : ℝ) + (q₂n : ℝ) := by dsimp only [u₂, q₁n, q₂n]; push_cast; rfl
      rw [hu1_r, hu2_r, eq_div_iff hea_pos.ne']
      have h3 : (-(q₁n : ℝ) + (q₂n : ℝ) + ((u₁n : ℝ) - (u₂n : ℝ)) / (e_a : ℝ) * (e_b : ℝ)) * (e_a : ℝ) =
          (-(q₁n : ℝ) * (e_a : ℝ) + (u₁n : ℝ) * (e_b : ℝ)) -
          (-(q₂n : ℝ) * (e_a : ℝ) + (u₂n : ℝ) * (e_b : ℝ)) := by
        field_simp [hea_pos.ne']; ring
      linarith only [h1, h2, h3]
    rw [hrew, abs_div, abs_of_pos hea_pos, div_le_div_iff₀ hea_pos hB_rpos, one_mul]
    have hb1 : b₀ * e_a ≤ B_buck * r₁ ∧ B_buck * r₁ < (b₀ + 1) * e_a := by
      have hq : B_buck * r₁ / e_a = b₀ := hbuck1
      have hm := Nat.div_add_mod' (B_buck * r₁) e_a
      have hml := Nat.mod_lt (B_buck * r₁) (by omega : 0 < e_a)
      have hsucc : (b₀ + 1) * e_a = b₀ * e_a + e_a := by ring
      rw [hq] at hm; omega
    have hb2 : b₀ * e_a ≤ B_buck * r₂ ∧ B_buck * r₂ < (b₀ + 1) * e_a := by
      have hq : B_buck * r₂ / e_a = b₀ := hbuck2
      have hm := Nat.div_add_mod' (B_buck * r₂) e_a
      have hml := Nat.mod_lt (B_buck * r₂) (by omega : 0 < e_a)
      have hsucc : (b₀ + 1) * e_a = b₀ * e_a + e_a := by ring
      rw [hq] at hm; omega
    have habs_nat : |(B_buck : ℝ) * (r₁ : ℝ) - (B_buck : ℝ) * (r₂ : ℝ)| ≤ (e_a : ℝ) := by
      have h1r : (b₀ : ℝ) * (e_a : ℝ) ≤ (B_buck : ℝ) * (r₁ : ℝ) := by exact_mod_cast hb1.1
      have h1u : (B_buck : ℝ) * (r₁ : ℝ) ≤ ((b₀ : ℝ) + 1) * (e_a : ℝ) := by exact_mod_cast hb1.2.le
      have h2r : (b₀ : ℝ) * (e_a : ℝ) ≤ (B_buck : ℝ) * (r₂ : ℝ) := by exact_mod_cast hb2.1
      have h2u : (B_buck : ℝ) * (r₂ : ℝ) ≤ ((b₀ : ℝ) + 1) * (e_a : ℝ) := by exact_mod_cast hb2.2.le
      rw [abs_le]; constructor <;> linarith only [h1r, h1u, h2r, h2u]
    have hfac : |(r₁ : ℝ) - (r₂ : ℝ)| * (B_buck : ℝ) = |(B_buck : ℝ) * (r₁ : ℝ) - (B_buck : ℝ) * (r₂ : ℝ)| := by
      rw [← abs_of_pos hB_rpos, ← abs_mul, abs_of_pos hB_rpos]; congr 1; ring
    linarith only [habs_nat, hfac]
  · -- All properties of `β`!
    dsimp only
    set β : ℚ := (p_a : ℚ) ^ u₁ * (p_b : ℚ) ^ u₂ * (d₁ : ℚ) / (d₂ : ℚ)
    have hpa_ne_q : (p_a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpa.ne_zero
    have hpb_ne_q : (p_b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpb.ne_zero
    have hd1_ne_q : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd1_pos.ne'
    have hd2_ne_q : (d₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd2_pos.ne'
    have hβ_ne0 : β ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hpa_ne_q) (zpow_ne_zero _ hpb_ne_q)) hd1_ne_q) hd2_ne_q
    -- Helper: `p_a ∤ d₁, d₂` and `p_b ∤ d₁, d₂` and `p ∤ p_a, p_b, d₁, d₂`!
    have hpa_ndvd_d1 : ¬ p_a ∣ d₁ := Nat.not_dvd_of_pos_of_lt hd1_pos (lt_of_le_of_lt hd1_hi hQ_lt_pa)
    have hpa_ndvd_d2 : ¬ p_a ∣ d₂ := Nat.not_dvd_of_pos_of_lt hd2_pos (lt_of_le_of_lt hd2_hi hQ_lt_pa)
    have hpb_ndvd_d1 : ¬ p_b ∣ d₁ := Nat.not_dvd_of_pos_of_lt hd1_pos (lt_of_le_of_lt hd1_hi hQ_lt_pb)
    have hpb_ndvd_d2 : ¬ p_b ∣ d₂ := Nat.not_dvd_of_pos_of_lt hd2_pos (lt_of_le_of_lt hd2_hi hQ_lt_pb)
    have hp_ndvd_pa : ¬ p ∣ p_a := fun hd => hpa_p ((Nat.prime_dvd_prime_iff_eq hp hpa).mp hd).symm
    have hp_ndvd_pb : ¬ p ∣ p_b := fun hd => hpb_p ((Nat.prime_dvd_prime_iff_eq hp hpb).mp hd).symm
    have hp_ndvd_d1 : ¬ p ∣ d₁ := Nat.not_dvd_of_pos_of_lt hd1_pos (lt_of_le_of_lt hd1_hi hQ_lt_p)
    have hp_ndvd_d2 : ¬ p ∣ d₂ := Nat.not_dvd_of_pos_of_lt hd2_pos (lt_of_le_of_lt hd2_hi hQ_lt_p)
    -- Write `β = N_β / D_β` where `N_β = p_a^{u₁n} * p_b^{q₂} * d₁` and `D_β = p_a^{u₂n} * p_b^{q₁} * d₂`!
    let q₁ : ℕ := u₁n * e_b / e_a
    let q₂ : ℕ := u₂n * e_b / e_a
    let Nβ : ℕ := p_a ^ u₁n * p_b ^ q₂ * d₁
    let Dβ : ℕ := p_a ^ u₂n * p_b ^ q₁ * d₂
    have hNβ_pos : 0 < Nβ := Nat.mul_pos (Nat.mul_pos (pow_pos hpa.pos _) (pow_pos hpb.pos _)) hd1_pos
    have hDβ_pos : 0 < Dβ := Nat.mul_pos (Nat.mul_pos (pow_pos hpa.pos _) (pow_pos hpb.pos _)) hd2_pos
    have hβ_frac : β = (Nβ : ℚ) / (Dβ : ℚ) := by
      dsimp only [β, Nβ, Dβ, u₁, u₂, q₁, q₂]
      rw [zpow_sub₀ hpa_ne_q, show -((u₁n * e_b / e_a : ℕ) : ℤ) + ((u₂n * e_b / e_a : ℕ) : ℤ) =
          ((u₂n * e_b / e_a : ℕ) : ℤ) - ((u₁n * e_b / e_a : ℕ) : ℤ) by ring,
          zpow_sub₀ hpb_ne_q, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
      push_cast
      have h1 : (p_a : ℚ) ^ u₂n ≠ 0 := pow_ne_zero _ hpa_ne_q
      have h2 : (p_b : ℚ) ^ (u₁n * e_b / e_a) ≠ 0 := pow_ne_zero _ hpb_ne_q
      field_simp [h1, h2, hd2_ne_q]
    have hp_ndvd_Nβ : ¬ p ∣ Nβ := fun hd => by
      rcases hp.dvd_mul.mp hd with h1 | h2
      · rcases hp.dvd_mul.mp h1 with h3 | h4
        · exact hp_ndvd_pa (hp.dvd_of_dvd_pow h3)
        · exact hp_ndvd_pb (hp.dvd_of_dvd_pow h4)
      · exact hp_ndvd_d1 h2
    have hp_ndvd_Dβ : ¬ p ∣ Dβ := fun hd => by
      rcases hp.dvd_mul.mp hd with h1 | h2
      · rcases hp.dvd_mul.mp h1 with h3 | h4
        · exact hp_ndvd_pa (hp.dvd_of_dvd_pow h3)
        · exact hp_ndvd_pb (hp.dvd_of_dvd_pow h4)
      · exact hp_ndvd_d2 h2
    have hβ_ne1 : β ≠ 1 := by
      intro h1
      have hND_q : (Nβ : ℚ) = (Dβ : ℚ) := by
        rw [hβ_frac] at h1
        exact (div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hDβ_pos.ne')).mp h1
      have hND : Nβ = Dβ := by exact_mod_cast hND_q
      have hpa_eq : u₁n = u₂n := by
        have hfac := congr_arg (fun m : ℕ => m.factorization p_a) hND
        dsimp only [Nβ, Dβ] at hfac
        rw [Nat.factorization_mul (Nat.mul_pos (pow_pos hpa.pos _) (pow_pos hpb.pos _)).ne' hd1_pos.ne',
            Nat.factorization_mul (pow_pos hpa.pos _).ne' (pow_pos hpb.pos _).ne',
            Nat.factorization_mul (Nat.mul_pos (pow_pos hpa.pos _) (pow_pos hpb.pos _)).ne' hd2_pos.ne',
            Nat.factorization_mul (pow_pos hpa.pos _).ne' (pow_pos hpb.pos _).ne'] at hfac
        simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            hpa.factorization_self, mul_one] at hfac
        have hf_pb : p_b.factorization p_a = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd => hpa_pb ((Nat.prime_dvd_prime_iff_eq hpa hpb).mp hd)
        have hf_d1 : d₁.factorization p_a = 0 := Nat.factorization_eq_zero_of_not_dvd hpa_ndvd_d1
        have hf_d2 : d₂.factorization p_a = 0 := Nat.factorization_eq_zero_of_not_dvd hpa_ndvd_d2
        rw [hf_pb, hf_d1, hf_d2] at hfac; omega
      have hq_eq : q₁ = q₂ := by dsimp only [q₁, q₂]; rw [hpa_eq]
      have hd_eq : d₁ = d₂ := by
        dsimp only [Nβ, Dβ] at hND
        rw [hpa_eq, hq_eq] at hND
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos hpa.pos _) (pow_pos hpb.pos _)) hND
      exact hne_pair (Prod.ext hpa_eq hd_eq)
    have hβ0 : QValGe p 0 β := ⟨(Nβ : ℤ), Dβ, hp_ndvd_Dβ, hDβ_pos, by rw [hβ_frac]; simp⟩
    have hβinv0 : QValGe p 0 β⁻¹ := ⟨(Dβ : ℤ), Nβ, hp_ndvd_Nβ, hNβ_pos, by rw [hβ_frac, inv_div]; simp⟩
    have hβ1 : QValGe p 1 (β - 1) := by
      -- From `hφ_eq`, `(Nβ : ZMod p) = (Dβ : ZMod p)`, so `p ∣ (Nβ : ℤ) - (Dβ : ℤ)`!
      have hmod : (Nβ : ZMod p) = (Dβ : ZMod p) := by
        have h1 : (p_a : ZMod p) ^ u₁n * ((p_b : ZMod p) ^ q₁)⁻¹ * (d₁ : ZMod p) =
            (p_a : ZMod p) ^ u₂n * ((p_b : ZMod p) ^ q₂)⁻¹ * (d₂ : ZMod p) := hφ_eq
        have hpb1 : (p_b : ZMod p) ^ q₁ ≠ 0 := pow_ne_zero _ hpb_ne0
        have hpb2 : (p_b : ZMod p) ^ q₂ ≠ 0 := pow_ne_zero _ hpb_ne0
        push_cast [Nβ, Dβ]
        have hmul := congr_arg (fun z : ZMod p => z * (p_b : ZMod p) ^ q₁ * (p_b : ZMod p) ^ q₂) h1
        calc (p_a : ZMod p) ^ u₁n * (p_b : ZMod p) ^ q₂ * (d₁ : ZMod p)
            = ((p_a : ZMod p) ^ u₁n * ((p_b : ZMod p) ^ q₁)⁻¹ * (d₁ : ZMod p)) *
                (p_b : ZMod p) ^ q₁ * (p_b : ZMod p) ^ q₂ := by
              rw [show ((p_a : ZMod p) ^ u₁n * ((p_b : ZMod p) ^ q₁)⁻¹ * (d₁ : ZMod p)) *
                  (p_b : ZMod p) ^ q₁ * (p_b : ZMod p) ^ q₂ =
                  (p_a : ZMod p) ^ u₁n * (((p_b : ZMod p) ^ q₁)⁻¹ * (p_b : ZMod p) ^ q₁) *
                  (p_b : ZMod p) ^ q₂ * (d₁ : ZMod p) by ring,
                  inv_mul_cancel₀ hpb1, mul_one]
          _ = ((p_a : ZMod p) ^ u₂n * ((p_b : ZMod p) ^ q₂)⁻¹ * (d₂ : ZMod p)) *
                (p_b : ZMod p) ^ q₁ * (p_b : ZMod p) ^ q₂ := hmul
          _ = (p_a : ZMod p) ^ u₂n * (p_b : ZMod p) ^ q₁ * (d₂ : ZMod p) := by
              rw [show ((p_a : ZMod p) ^ u₂n * ((p_b : ZMod p) ^ q₂)⁻¹ * (d₂ : ZMod p)) *
                  (p_b : ZMod p) ^ q₁ * (p_b : ZMod p) ^ q₂ =
                  (p_a : ZMod p) ^ u₂n * (((p_b : ZMod p) ^ q₂)⁻¹ * (p_b : ZMod p) ^ q₂) *
                  (p_b : ZMod p) ^ q₁ * (d₂ : ZMod p) by ring,
                  inv_mul_cancel₀ hpb2, mul_one]
      have hdvd_z : (p : ℤ) ∣ (Nβ : ℤ) - (Dβ : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hmod, sub_self]
      rcases hdvd_z with ⟨k, hk⟩
      refine ⟨k, Dβ, hp_ndvd_Dβ, hDβ_pos, ?_⟩
      rw [hβ_frac]
      have hD_ne : (Dβ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDβ_pos.ne'
      have hkq : (Nβ : ℚ) - (Dβ : ℚ) = (p : ℚ) * (k : ℚ) := by exact_mod_cast hk
      field_simp [hD_ne]; linarith only [hkq]
    refine ⟨hβ_ne0, hβ_ne1, hβ0, hβinv0, hβ1, ?_⟩
    -- Finally prove `α * β ≠ 1 ∧ α⁻¹ * β ≠ 1` by `p_a`-valuation!
    intro s a₀ b₀ hs ha₀ hb₀ hpa_a0 hpa_b0
    set α : ℚ := (s : ℚ) * (a₀ : ℚ) * (p_a : ℚ) ^ e_a / ((b₀ : ℚ) * (p_b : ℚ) ^ e_b)
    have hpa_val_ne : ∀ (ε : ℤ), ε = 1 ∨ ε = -1 →
        (a₀ : ℚ) * (p_a : ℚ) ^ e_a / ((b₀ : ℚ) * (p_b : ℚ) ^ e_b) *
          ((p_a : ℚ) ^ (ε * u₁) * (p_b : ℚ) ^ (ε * u₂) * ((d₁ : ℚ) / (d₂ : ℚ)) ^ ε) ≠ 1 ∧
        (a₀ : ℚ) * (p_a : ℚ) ^ e_a / ((b₀ : ℚ) * (p_b : ℚ) ^ e_b) *
          ((p_a : ℚ) ^ (ε * u₁) * (p_b : ℚ) ^ (ε * u₂) * ((d₁ : ℚ) / (d₂ : ℚ)) ^ ε) ≠ -1 := fun ε hε => by
      -- Actually `|α * β| = 1` or `|α⁻¹ * β| = 1` both imply `p_a`-adic valuation of RHS = 0, contradicting `e_a ± u₁ ≠ 0`!
      have hcheck : ∀ (rhs : ℚ), (rhs = 1 ∨ rhs = -1) →
          (a₀ : ℚ) * (p_a : ℚ) ^ e_a / ((b₀ : ℚ) * (p_b : ℚ) ^ e_b) *
            ((p_a : ℚ) ^ (ε * u₁) * (p_b : ℚ) ^ (ε * u₂) * ((d₁ : ℚ) / (d₂ : ℚ)) ^ ε) ≠ rhs := fun rhs hrhs heq => by
        -- Square both sides to kill sign `±1`!
        have hsq : ((a₀ : ℚ) * (p_a : ℚ) ^ e_a / ((b₀ : ℚ) * (p_b : ℚ) ^ e_b) *
            ((p_a : ℚ) ^ (ε * u₁) * (p_b : ℚ) ^ (ε * u₂) * ((d₁ : ℚ) / (d₂ : ℚ)) ^ ε)) ^ 2 = 1 := by
          rw [heq]; rcases hrhs with rfl | rfl <;> norm_num
        -- Clear all powers by multiplying by positive natural numbers so `L_nat = R_nat`!
        -- In `α * β` (when `ε = 1`): numerator has `p_a^(e_a + u₁n)`, denominator has `p_a^(u₂n)`.
        -- In `α * β⁻¹` (when `ε = -1`): numerator has `p_a^(e_a + u₂n)`, denominator has `p_a^(u₁n)`.
        -- In BOTH cases, `e_a + u₁n ≠ u₂n` and `e_a + u₂n ≠ u₁n` since `u₁n, u₂n < U_max < e_a`!
        have hf_pb : p_b.factorization p_a = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd => hpa_pb ((Nat.prime_dvd_prime_iff_eq hpa hpb).mp hd)
        have hf_a0 : a₀.factorization p_a = 0 := Nat.factorization_eq_zero_of_not_dvd hpa_a0
        have hf_b0 : b₀.factorization p_a = 0 := Nat.factorization_eq_zero_of_not_dvd hpa_b0
        have hf_d1 : d₁.factorization p_a = 0 := Nat.factorization_eq_zero_of_not_dvd hpa_ndvd_d1
        have hf_d2 : d₂.factorization p_a = 0 := Nat.factorization_eq_zero_of_not_dvd hpa_ndvd_d2
        have hba_ne : (b₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpb_eb_ne : (p_b : ℚ) ^ e_b ≠ 0 := pow_ne_zero _ hpb_ne_q
        rcases hε with rfl | rfl
        · -- `ε = 1`: `(a₀ * p_a^e_a * Nβ)^2 = (b₀ * p_b^e_b * Dβ)^2`
          have hβ_eq : (p_a : ℚ) ^ (1 * u₁) * (p_b : ℚ) ^ (1 * u₂) * ((d₁ : ℚ) / (d₂ : ℚ)) ^ (1 : ℤ) =
              (Nβ : ℚ) / (Dβ : ℚ) := by
            simp only [one_mul, zpow_one]; rw [← hβ_frac]; dsimp only [β]; ring
          rw [hβ_eq] at hsq
          have hD_ne : (Dβ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDβ_pos.ne'
          have hnat_q : ((a₀ * p_a ^ e_a * Nβ : ℕ) : ℚ) ^ 2 = ((b₀ * p_b ^ e_b * Dβ : ℕ) : ℚ) ^ 2 := by
            push_cast
            have h1 := congr_arg (fun z : ℚ => z * ((b₀ : ℚ) * (p_b : ℚ) ^ e_b * (Dβ : ℚ)) ^ 2) hsq
            have hden : (b₀ : ℚ) * (p_b : ℚ) ^ e_b ≠ 0 := mul_ne_zero hba_ne hpb_eb_ne
            field_simp [hden, hD_ne] at h1
            linarith only [h1]
          have hnat : (a₀ * p_a ^ e_a * Nβ) ^ 2 = (b₀ * p_b ^ e_b * Dβ) ^ 2 := by exact_mod_cast hnat_q
          have hnat1 : a₀ * p_a ^ e_a * Nβ = b₀ * p_b ^ e_b * Dβ :=
            Nat.pow_left_injective (by norm_num : 2 ≠ 0) hnat
          have hfac := congr_arg (fun m : ℕ => m.factorization p_a) hnat1
          dsimp only [Nβ, Dβ] at hfac
          have ha_ne0 : a₀ ≠ 0 := by omega
          have hb_ne0 : b₀ ≠ 0 := by omega
          have hpa_e_ne0 : p_a ^ e_a ≠ 0 := (pow_pos hpa.pos _).ne'
          have hpb_e_ne0 : p_b ^ e_b ≠ 0 := (pow_pos hpb.pos _).ne'
          have hpa_u1_ne0 : p_a ^ u₁n ≠ 0 := (pow_pos hpa.pos _).ne'
          have hpa_u2_ne0 : p_a ^ u₂n ≠ 0 := (pow_pos hpa.pos _).ne'
          have hpb_q1_ne0 : p_b ^ q₁ ≠ 0 := (pow_pos hpb.pos _).ne'
          have hpb_q2_ne0 : p_b ^ q₂ ≠ 0 := (pow_pos hpb.pos _).ne'
          rw [Nat.factorization_mul (mul_ne_zero ha_ne0 hpa_e_ne0) (mul_ne_zero (mul_ne_zero hpa_u1_ne0 hpb_q2_ne0) hd1_pos.ne'),
              Nat.factorization_mul ha_ne0 hpa_e_ne0,
              Nat.factorization_mul (mul_ne_zero hpa_u1_ne0 hpb_q2_ne0) hd1_pos.ne',
              Nat.factorization_mul hpa_u1_ne0 hpb_q2_ne0,
              Nat.factorization_mul (mul_ne_zero hb_ne0 hpb_e_ne0) (mul_ne_zero (mul_ne_zero hpa_u2_ne0 hpb_q1_ne0) hd2_pos.ne'),
              Nat.factorization_mul hb_ne0 hpb_e_ne0,
              Nat.factorization_mul (mul_ne_zero hpa_u2_ne0 hpb_q1_ne0) hd2_pos.ne',
              Nat.factorization_mul hpa_u2_ne0 hpb_q1_ne0] at hfac
          simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              hpa.factorization_self, mul_one, hf_pb, hf_a0, hf_b0, hf_d1, hf_d2, mul_zero,
              zero_add, add_zero] at hfac
          omega
        · -- `ε = -1`: `(a₀ * p_a^e_a * Dβ)^2 = (b₀ * p_b^e_b * Nβ)^2`
          have hβ_eq : (p_a : ℚ) ^ (-1 * u₁) * (p_b : ℚ) ^ (-1 * u₂) * ((d₁ : ℚ) / (d₂ : ℚ)) ^ (-1 : ℤ) =
              (Dβ : ℚ) / (Nβ : ℚ) := by
            have hinv : β⁻¹ = (Dβ : ℚ) / (Nβ : ℚ) := by rw [hβ_frac, inv_div]
            rw [← hinv]; dsimp only [β]
            rw [neg_one_mul, neg_one_mul, _root_.zpow_neg_one, _root_.zpow_neg, _root_.zpow_neg]
            field_simp [zpow_ne_zero u₁ hpa_ne_q, zpow_ne_zero u₂ hpb_ne_q, hd1_ne_q, hd2_ne_q]
          rw [hβ_eq] at hsq
          have hN_ne : (Nβ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hNβ_pos.ne'
          have hnat_q : ((a₀ * p_a ^ e_a * Dβ : ℕ) : ℚ) ^ 2 = ((b₀ * p_b ^ e_b * Nβ : ℕ) : ℚ) ^ 2 := by
            push_cast
            have h1 := congr_arg (fun z : ℚ => z * ((b₀ : ℚ) * (p_b : ℚ) ^ e_b * (Nβ : ℚ)) ^ 2) hsq
            have hden : (b₀ : ℚ) * (p_b : ℚ) ^ e_b ≠ 0 := mul_ne_zero hba_ne hpb_eb_ne
            field_simp [hden, hN_ne] at h1
            linarith only [h1]
          have hnat : (a₀ * p_a ^ e_a * Dβ) ^ 2 = (b₀ * p_b ^ e_b * Nβ) ^ 2 := by exact_mod_cast hnat_q
          have hnat1 : a₀ * p_a ^ e_a * Dβ = b₀ * p_b ^ e_b * Nβ :=
            Nat.pow_left_injective (by norm_num : 2 ≠ 0) hnat
          have hfac := congr_arg (fun m : ℕ => m.factorization p_a) hnat1
          dsimp only [Nβ, Dβ] at hfac
          have ha_ne0 : a₀ ≠ 0 := by omega
          have hb_ne0 : b₀ ≠ 0 := by omega
          have hpa_e_ne0 : p_a ^ e_a ≠ 0 := (pow_pos hpa.pos _).ne'
          have hpb_e_ne0 : p_b ^ e_b ≠ 0 := (pow_pos hpb.pos _).ne'
          have hpa_u1_ne0 : p_a ^ u₁n ≠ 0 := (pow_pos hpa.pos _).ne'
          have hpa_u2_ne0 : p_a ^ u₂n ≠ 0 := (pow_pos hpa.pos _).ne'
          have hpb_q1_ne0 : p_b ^ q₁ ≠ 0 := (pow_pos hpb.pos _).ne'
          have hpb_q2_ne0 : p_b ^ q₂ ≠ 0 := (pow_pos hpb.pos _).ne'
          rw [Nat.factorization_mul (mul_ne_zero ha_ne0 hpa_e_ne0) (mul_ne_zero (mul_ne_zero hpa_u2_ne0 hpb_q1_ne0) hd2_pos.ne'),
              Nat.factorization_mul ha_ne0 hpa_e_ne0,
              Nat.factorization_mul (mul_ne_zero hpa_u2_ne0 hpb_q1_ne0) hd2_pos.ne',
              Nat.factorization_mul hpa_u2_ne0 hpb_q1_ne0,
              Nat.factorization_mul (mul_ne_zero hb_ne0 hpb_e_ne0) (mul_ne_zero (mul_ne_zero hpa_u1_ne0 hpb_q2_ne0) hd1_pos.ne'),
              Nat.factorization_mul hb_ne0 hpb_e_ne0,
              Nat.factorization_mul (mul_ne_zero hpa_u1_ne0 hpb_q2_ne0) hd1_pos.ne',
              Nat.factorization_mul hpa_u1_ne0 hpb_q2_ne0] at hfac
          simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              hpa.factorization_self, mul_one, hf_pb, hf_a0, hf_b0, hf_d1, hf_d2, mul_zero,
              zero_add, add_zero] at hfac
          omega
      exact ⟨hcheck 1 (Or.inl rfl), hcheck (-1) (Or.inr rfl)⟩
    have hα_ne0 : α ≠ 0 := by
      dsimp only [α]
      have hs_ne : (s : ℚ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hs_ne (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero _ hpa_ne_q))
        (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hpb_ne_q))
    constructor
    · intro heq
      have h1 := hpa_val_ne 1 (Or.inl rfl)
      have hrew : α * β = (s : ℚ) * ((a₀ : ℚ) * (p_a : ℚ) ^ e_a / ((b₀ : ℚ) * (p_b : ℚ) ^ e_b) *
          ((p_a : ℚ) ^ ((1 : ℤ) * u₁) * (p_b : ℚ) ^ ((1 : ℤ) * u₂) * ((d₁ : ℚ) / (d₂ : ℚ)) ^ (1 : ℤ))) := by
        dsimp only [α, β]; simp only [one_mul, zpow_one]; ring
      rw [hrew] at heq
      rcases hs with rfl | rfl
      · rw [Int.cast_one, one_mul] at heq; exact h1.1 heq
      · rw [Int.cast_neg, Int.cast_one, neg_one_mul] at heq
        exact h1.2 (by linarith only [heq])
    · intro heq
      have heq_inv : α * β⁻¹ = 1 := by
        have := congr_arg (fun z : ℚ => α * z * β⁻¹) heq
        rw [← mul_assoc, mul_inv_cancel₀ hα_ne0, one_mul, mul_inv_cancel₀ hβ_ne0, mul_one] at this
        exact this.symm
      have h1 := hpa_val_ne (-1) (Or.inr rfl)
      have hrew : α * β⁻¹ = (s : ℚ) * ((a₀ : ℚ) * (p_a : ℚ) ^ e_a / ((b₀ : ℚ) * (p_b : ℚ) ^ e_b) *
          ((p_a : ℚ) ^ ((-1 : ℤ) * u₁) * (p_b : ℚ) ^ ((-1 : ℤ) * u₂) * ((d₁ : ℚ) / (d₂ : ℚ)) ^ (-1 : ℤ))) := by
        dsimp only [α, β]
        rw [neg_one_mul, neg_one_mul, _root_.zpow_neg_one, _root_.zpow_neg, _root_.zpow_neg]
        field_simp [zpow_ne_zero u₁ hpa_ne_q, zpow_ne_zero u₂ hpb_ne_q, hd1_ne_q, hd2_ne_q,
            Nat.cast_ne_zero.mpr (by omega : b₀ ≠ 0), pow_ne_zero e_b hpb_ne_q]
      rw [hrew] at heq_inv
      rcases hs with rfl | rfl
      · rw [Int.cast_one, one_mul] at heq_inv; exact h1.1 heq_inv
      · rw [Int.cast_neg, Int.cast_one, neg_one_mul] at heq_inv
        exact h1.2 (by linarith only [heq_inv])

end AuxiliaryBeta

end AbcResearch
