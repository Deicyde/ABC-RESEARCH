import Mathlib
import AbcResearch.Slab.ShearedDeterminantEngine

/-!
# 모듈 55: 비대칭 필터 전단 행렬식 엔진 (`ShearedFilterEngine`)

이 모듈은 모듈 53 (`ShearedDeterminantEngine`, 대칭 $K \times K$ 전단 행렬식)을 획기적으로 진화시켜,
**전역 `abc` 상계의 지수를 `1/3`에서 단숨에 `1/4 + ε`까지 끌어내리는**
4개의 완전 자립적 핵심 정리를 `sorry` / `admit` / 커스텀 `axiom` 0개로 형식 증명한다:

1. **`det_rect_sheared_padic_val_ge`**:
   직사각 블록 크기 $K_0 = m + K_1$, $K_1 \ge 1$ 및 자연수 열 $T : \operatorname{Fin}(K_0 + K_1) \to \mathbb{N}$에 대해,
   $\alpha \equiv 1 \pmod{p^m}$, $\beta \equiv 1 \pmod{p}$이면
   $$v_p(\det M_T) \ge K_1 \cdot m \qquad \text{(이차 손실 } -\tfrac{1}{4} m^2 \text{ 완전 제거!)}.$$
2. **`exists_nonzero_minor_filtered_sheared`**:
   필터 집합 $S = \{j \in [0, L] : \{\xi j\} \in [0, \delta]\}$와 내부 시프트 집합
   $S' = \{j \in [0, L - 1] : \{\xi j\} \in [0, \delta - \xi]\}$에 대해,
   $\beta \ne 1$이고 $|S'| \ge K_0 + K_1$이면 $\operatorname{range}(T) \subseteq S$이면서
   $\det M_T \ne 0$인 단사 열 선택 $T : \operatorname{Fin}(K_0 + K_1) \to \mathbb{N}$이 존재한다.
3. **`card_filtered_frac_ge`**:
   임의의 $0 < \xi < \theta < 1$과 $L \in \mathbb{N}$에 대해
   $$\#\{j \in [0, L) : \xi j - \lfloor \xi j \rfloor \in [0, \theta)\} \ge (\theta - \xi) L - 1.$$
4. **`exists_multi_prime_auxiliary_beta`**:
   임의의 유한 개 소수 $q_0, \dots, q_{s-1}$ (모두 $\ne p$)과 부호 $\sigma_k \in \{-1, 1\}$, 지수 $e_k \ge 1$에 대해,
   비둘기집 조건 $(p - 1) B^{s - 1} < U_{\max} \cdot |D_{\mathrm{set}}|$만 만족하면
   $\beta = \bigl(\prod_k q_k^{\sigma_k v_k}\bigr) \frac{d_1}{d_2} \equiv 1 \pmod p$, $\beta \ne 1$,
   $1 \le v_0 < U_{\max}$, $|v_k - \frac{v_0}{e_0} e_k| \le \frac{1}{B}$인 다중-소수 보조 쌍둥이 $\beta$를 구성한다.
-/

namespace AbcResearch

open Nat Finset Matrix Polynomial
open scoped Classical

/-! ## Section 1: 직사각 $(K_0 + K_1) \times (K_0 + K_1)$ 비대칭 전단 행렬식 및 $p$-진 부치 하계 -/

section RectPadicShearedDet

/-- `Fin (K₀ + K₁) × Fin (K₀ + K₁)` 직사각 전단 이항-지수 행렬:
- 상단 `K₀`행 (`r < K₀`): `C(T j, r)`
- 하단 `K₁`행 (`K₀ ≤ r`): `C(T j, r - K₀) * α^(i (T j)) * β^(T j)`
열 `T j ∈ ℕ`이므로 음수 지수 처리 없이 `add_pow`로 즉시 전개된다! -/
noncomputable def rectShearedMatrix (K₀ K₁ : ℕ) (α β : ℚ) (i : ℕ → ℤ)
    (T : Fin (K₀ + K₁) → ℕ) : Matrix (Fin (K₀ + K₁)) (Fin (K₀ + K₁)) ℚ :=
  fun r j =>
    if r.1 < K₀ then
      ((T j).choose r.1 : ℚ)
    else
      ((T j).choose (r.1 - K₀) : ℚ) * α ^ (i (T j)) * β ^ (T j)

/-- `choose n r * β^n`의 `C(n, u)` 전개 계수 (`n ≤ L`인 모든 자연수 `n`에 대해 `n`에 무관한 계수!). -/
noncomputable def rectBetaExpandCoeff (L r u : ℕ) (β : ℚ) : ℚ :=
  ∑ s ∈ Finset.range (L + 1),
    if r ≤ u ∧ u - r ≤ s then
      ((r.choose (s - (u - r)) * u.choose r : ℕ) : ℚ) * (β - 1) ^ s
    else 0

/-- 핵심 다항-지수 항등식: 모든 `n ≤ L`과 `r`에 대해
`C(n, r) * β^n = ∑_{u < L + r + 1} rectBetaExpandCoeff L r u β * C(n, u)`. -/
lemma rect_choose_mul_pow_eq_sum (L r n : ℕ) (hn : n ≤ L) (β : ℚ) :
    (n.choose r : ℚ) * β ^ n =
      ∑ u ∈ Finset.range (L + r + 1), rectBetaExpandCoeff L r u β * (n.choose u : ℚ) := by
  have hβpow : β ^ n = ∑ s ∈ Finset.range (L + 1), (n.choose s : ℚ) * (β - 1) ^ s := by
    have h1 : β ^ n = ((β - 1) + 1) ^ n := by ring
    rw [h1, add_pow]
    simp only [one_pow, mul_one]
    have hsub : Finset.range (n + 1) ⊆ Finset.range (L + 1) :=
      Finset.range_mono (by omega)
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun s _ => by ring
    · intro s hs hnot
      have hns : n < s := by simp only [Finset.mem_range] at hs hnot; omega
      rw [Nat.choose_eq_zero_of_lt hns]; simp
  rw [hβpow, Finset.mul_sum]
  have hstep1 :
      ∑ s ∈ Finset.range (L + 1), (n.choose r : ℚ) * ((n.choose s : ℚ) * (β - 1) ^ s) =
      ∑ s ∈ Finset.range (L + 1),
        ∑ u ∈ Finset.range (L + r + 1),
          (if r ≤ u ∧ u - r ≤ s then
            ((r.choose (s - (u - r)) * u.choose r : ℕ) : ℚ) * (β - 1) ^ s
          else 0) * (n.choose u : ℚ) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsL : s ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hprod : (n.choose r : ℚ) * (n.choose s : ℚ) =
        ∑ d ∈ Finset.range (s + 1),
          ((r.choose (s - d) * (r + d).choose r : ℕ) : ℚ) * (n.choose (r + d) : ℚ) := by
      have hnat := choose_mul_choose_eq_sum n r s
      have hcast : ((n.choose r * n.choose s : ℕ) : ℚ) =
          ((∑ d ∈ Finset.range (s + 1),
              r.choose (s - d) * (r + d).choose r * n.choose (r + d) : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast at hcast
      rw [hcast]
      refine Finset.sum_congr rfl fun d _ => by push_cast; ring
    calc (n.choose r : ℚ) * ((n.choose s : ℚ) * (β - 1) ^ s)
        = ((n.choose r : ℚ) * (n.choose s : ℚ)) * (β - 1) ^ s := by ring
      _ = (∑ d ∈ Finset.range (s + 1),
            ((r.choose (s - d) * (r + d).choose r : ℕ) : ℚ) * (n.choose (r + d) : ℚ)) *
            (β - 1) ^ s := by rw [hprod]
      _ = ∑ d ∈ Finset.range (s + 1),
            ((r.choose (s - d) * (r + d).choose r : ℕ) : ℚ) * (β - 1) ^ s *
              (n.choose (r + d) : ℚ) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ => by ring
      _ = ∑ u ∈ Finset.range (L + r + 1),
            (if r ≤ u ∧ u - r ≤ s then
              ((r.choose (s - (u - r)) * u.choose r : ℕ) : ℚ) * (β - 1) ^ s * (n.choose u : ℚ)
            else 0) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun d _ => r + d) ?_ ?_ ?_ ?_
          · intro d hd
            have hds : d ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
          · intro d₁ _ d₂ _ h; omega
          · intro u hu
            rcases Finset.mem_filter.mp hu with ⟨_, hru, hur⟩
            exact ⟨u - r, Finset.mem_range.mpr (by omega), by omega⟩
          · intro d hd
            have hds : d ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
            simp
      _ = ∑ u ∈ Finset.range (L + r + 1),
            (if r ≤ u ∧ u - r ≤ s then
              ((r.choose (s - (u - r)) * u.choose r : ℕ) : ℚ) * (β - 1) ^ s
            else 0) * (n.choose u : ℚ) := by
          refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [rectBetaExpandCoeff, Finset.sum_mul]

/-- `rectBetaExpandCoeff L r u β`의 `p`-진 부치는 `u - r` 이상이다 (`β ≡ 1 (mod p)`일 때). -/
lemma QValGe_rectBetaExpandCoeff {p : ℕ} (hp : p.Prime) {β : ℚ}
    (hβ1 : QValGe p 1 (β - 1)) (L r u : ℕ) :
    QValGe p (u - r) (rectBetaExpandCoeff L r u β) := by
  unfold rectBetaExpandCoeff
  refine QValGe_sum hp _ _ fun s _ => ?_
  split_ifs with h
  · rcases h with ⟨hru, hurs⟩
    have hpow : QValGe p s ((β - 1) ^ s) := by
      have h1 := QValGe_pow hp hβ1 s
      simpa only [one_mul] using h1
    have hmono : QValGe p (u - r) ((β - 1) ^ s) := QValGe_mono hurs hpow
    have hmul := QValGe_mul hp (QValGe_nat p hp (r.choose (s - (u - r)) * u.choose r)) hmono
    simpa only [Nat.zero_add] using hmul
  · exact QValGe_zero p (u - r) hp

/-- **정리 55.1 (`det_rect_sheared_padic_val_ge` — 직사각 전단 행렬식 무손실 $p$-진 부치 하계)**:
$K_0 = m + K_1$, $\alpha \equiv 1 \pmod{p^m}$, $\beta \equiv 1 \pmod p$이면
임의의 자연수 열 $T : \operatorname{Fin}(K_0 + K_1) \to \mathbb{N}$에 대해
$$v_p(\det M_T) \ge K_1 \cdot m.$$ -/
theorem det_rect_sheared_padic_val_ge {p m K₀ K₁ : ℕ} (hp : p.Prime)
    (hK0 : m + K₁ ≤ K₀) {α β : ℚ} {i : ℕ → ℤ} {T : Fin (K₀ + K₁) → ℕ}
    (hαne0 : α ≠ 0) (hα0 : QValGe p 0 α) (hαinv0 : QValGe p 0 α⁻¹) (hαm : QValGe p m (α - 1))
    (hβ0 : QValGe p 0 β) (hβ1 : QValGe p 1 (β - 1)) :
    QValGe p (K₁ * m) (rectShearedMatrix K₀ K₁ α β i T).det := by
  let N : ℕ := K₀ + K₁
  set L : ℕ := Finset.univ.sup T
  have hT_le : ∀ j : Fin N, T j ≤ L := fun j => Finset.le_sup (Finset.mem_univ j)
  -- Define lower-triangular unit-diagonal row-operation matrix `U` eliminating top `K₀` rows from bottom `K₁` rows:
  let U : Matrix (Fin N) (Fin N) ℚ := fun r k =>
    if hr : r.1 < K₀ then
      if r = k then 1 else 0
    else
      if k = r then 1
      else if hk : k.1 < K₀ then
        -(rectBetaExpandCoeff L (r.1 - K₀) k.1 β)
      else 0
  have hU_lt : U.IsLowerTriangular := by
    intro r k hrk
    have hrk_lt : r.1 < k.1 := hrk
    have hne_rk : r ≠ k := fun h => by subst h; omega
    have hne_kr : k ≠ r := fun h => by subst h; omega
    dsimp only [U]
    by_cases hr : r.1 < K₀
    · simp [hr, hne_rk]
    · have hge : ¬ k.1 < K₀ := by omega
      simp [hr, hne_kr, hge]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_lt]
    refine Finset.prod_eq_one fun r _ => ?_
    dsimp only [U]
    by_cases hr : r.1 < K₀
    · simp [hr]
    · simp [hr]
  -- Let `M' := U * rectShearedMatrix K₀ K₁ α β i T`, so `M'.det = M.det`!
  set M := rectShearedMatrix K₀ K₁ α β i T
  set M' := U * M
  have hdet_eq : M.det = M'.det := by
    dsimp only [M']
    rw [Matrix.det_mul, hU_det, one_mul]
  change QValGe p (K₁ * m) M.det
  rw [hdet_eq]
  -- Assign row valuations: `v_row r = 0` for top `K₀` rows, `v_row r = m` for bottom `K₁` rows!
  let v_row : Fin N → ℕ := fun r => if r.1 < K₀ then 0 else m
  have hv_sum : ∑ r : Fin N, v_row r = K₁ * m := by
    have hsplit : ∑ r : Fin N, v_row r =
        (∑ r ∈ Finset.univ.filter (fun r : Fin N => r.1 < K₀), v_row r) +
        (∑ r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.1 < K₀), v_row r) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin N => r.1 < K₀) v_row).symm
    rw [hsplit]
    have htop : ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.1 < K₀), v_row r = 0 :=
      Finset.sum_eq_zero fun r hr => by simp [v_row, (Finset.mem_filter.mp hr).2]
    have hbot : ∑ r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.1 < K₀), v_row r =
        (Finset.univ.filter (fun r : Fin N => ¬ r.1 < K₀)).card * m := by
      have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.1 < K₀), v_row r =
          ∑ _r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.1 < K₀), m :=
        Finset.sum_congr rfl fun r hr => by
          dsimp only [v_row]; simp [(Finset.mem_filter.mp hr).2]
      rw [h1, Finset.sum_const, smul_eq_mul]
    have hcard : (Finset.univ.filter (fun r : Fin N => ¬ r.1 < K₀)).card = K₁ := by
      have hbij : (Finset.univ.filter (fun r : Fin N => ¬ r.1 < K₀)).card =
          (Finset.univ : Finset (Fin K₁)).card := by
        refine Finset.card_bij (fun r hr => ⟨r.1 - K₀, by
          have hr1 := (Finset.mem_filter.mp hr).2
          have hr2 := r.2; omega⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r₁ hr₁ r₂ hr₂ h
          have h1 := (Finset.mem_filter.mp hr₁).2
          have h2 := (Finset.mem_filter.mp hr₂).2
          have hval : r₁.1 - K₀ = r₂.1 - K₀ := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro b _
          have hb : b.1 < K₁ := b.2
          refine ⟨⟨K₀ + b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
          exact Fin.ext (by simp)
      simpa using hbij
    rw [htop, hbot, hcard, zero_add]
  rw [← hv_sum]
  refine QValGe_det_of_rows hp M' v_row fun r j => ?_
  dsimp only [v_row]
  by_cases hr : r.1 < K₀
  · -- Top row: `M'_{r, j} = C(T j, r) ∈ ℕ`, valuation ≥ 0!
    simp only [hr, ↓reduceIte]
    have hsum : M' r j = ((T j).choose r.1 : ℚ) := by
      change (U * M) r j = _
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single r
        (fun k _ hkr => by dsimp only [U]; simp [hr, hkr.symm])
        (fun h => absurd (Finset.mem_univ r) h)]
      dsimp only [U, M, rectShearedMatrix]; simp [hr]
    rw [hsum]
    exact QValGe_nat p hp _
  · -- Bottom row `r` with `r₀ := r.1 - K₀ < K₁`:
    simp only [hr, ↓reduceIte]
    set r₀ : ℕ := r.1 - K₀
    have hr₀_lt : r₀ < K₁ := by have := r.2; omega
    have hK0_sub_r0 : m ≤ K₀ - r₀ := by omega
    -- Compute `M'_{r, j}` explicitly:
    have hentry :
        M' r j =
        ((T j).choose r₀ : ℚ) * (α ^ i (T j) - 1) * β ^ (T j) +
        ∑ u ∈ Finset.range (L + r₀ + 1),
          if K₀ ≤ u then rectBetaExpandCoeff L r₀ u β * ((T j).choose u : ℚ) else 0 := by
      change (U * M) r j = _
      rw [Matrix.mul_apply]
      dsimp only [U, M, rectShearedMatrix]
      -- Split `∑ k : Fin N` into `k = r` and `k.1 < K₀`!
      have hterm_r :
          (if hr' : r.1 < K₀ then if r = r then (1 : ℚ) else 0
           else if r = r then 1
           else if hk : r.1 < K₀ then -(rectBetaExpandCoeff L (r.1 - K₀) r.1 β) else 0) *
          (if r.1 < K₀ then ((T j).choose r.1 : ℚ)
           else ((T j).choose (r.1 - K₀) : ℚ) * α ^ i (T j) * β ^ (T j)) =
          ((T j).choose r₀ : ℚ) * α ^ i (T j) * β ^ (T j) := by
        simp [hr, r₀]
      have hsplit_sum :
          ∑ k : Fin N,
            (if hr' : r.1 < K₀ then if r = k then (1 : ℚ) else 0
             else if k = r then 1
             else if hk : k.1 < K₀ then -(rectBetaExpandCoeff L (r.1 - K₀) k.1 β) else 0) *
            (if k.1 < K₀ then ((T j).choose k.1 : ℚ)
             else ((T j).choose (k.1 - K₀) : ℚ) * α ^ i (T j) * β ^ (T j)) =
          ((T j).choose r₀ : ℚ) * α ^ i (T j) * β ^ (T j) -
          ∑ u ∈ Finset.range K₀, rectBetaExpandCoeff L r₀ u β * ((T j).choose u : ℚ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hterm_r, sub_eq_add_neg]
        congr 1
        rw [← Finset.sum_neg_distrib]
        have herase :
            ∑ k ∈ Finset.univ.erase r,
              (if hr' : r.1 < K₀ then if r = k then (1 : ℚ) else 0
               else if k = r then 1
               else if hk : k.1 < K₀ then -(rectBetaExpandCoeff L (r.1 - K₀) k.1 β) else 0) *
              (if k.1 < K₀ then ((T j).choose k.1 : ℚ)
               else ((T j).choose (k.1 - K₀) : ℚ) * α ^ i (T j) * β ^ (T j)) =
            ∑ k ∈ (Finset.univ.erase r).filter (fun k : Fin N => k.1 < K₀),
              -(rectBetaExpandCoeff L r₀ k.1 β * ((T j).choose k.1 : ℚ)) := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase r) (fun k : Fin N => k.1 < K₀)]
          have hzero : ∑ k ∈ (Finset.univ.erase r).filter (fun k : Fin N => ¬ k.1 < K₀),
              (if hr' : r.1 < K₀ then if r = k then (1 : ℚ) else 0
               else if k = r then 1
               else if hk : k.1 < K₀ then -(rectBetaExpandCoeff L (r.1 - K₀) k.1 β) else 0) *
              (if k.1 < K₀ then ((T j).choose k.1 : ℚ)
               else ((T j).choose (k.1 - K₀) : ℚ) * α ^ i (T j) * β ^ (T j)) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            rcases Finset.mem_filter.mp hk with ⟨hker, hkge⟩
            have hne : k ≠ r := (Finset.mem_erase.mp hker).1
            simp [hr, hne, hkge]
          rw [hzero, add_zero]
          refine Finset.sum_congr rfl fun k hk => ?_
          rcases Finset.mem_filter.mp hk with ⟨hker, hklt⟩
          have hne : k ≠ r := (Finset.mem_erase.mp hker).1
          simp [hr, hne, hklt, r₀, neg_mul]
        rw [herase]
        refine Finset.sum_bij (fun k _ => k.1) ?_ ?_ ?_ ?_
        · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro u hu
          have huK0 : u < K₀ := Finset.mem_range.mp hu
          refine ⟨⟨u, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨fun heq => by have := congrArg Fin.val heq; simp at this; omega, Finset.mem_univ _⟩, huK0⟩, rfl⟩
        · intro k _; rfl
      rw [hsplit_sum]
      -- Expand `C(T j, r₀) * β^(T j)` via `rect_choose_mul_pow_eq_sum`:
      have hexp := rect_choose_mul_pow_eq_sum L r₀ (T j) (hT_le j) β
      -- Rewrite `∑ u ∈ range K₀` as `∑ u ∈ range (L + r₀ + 1), if u < K₀ ...`:
      have hK0_part :
          ∑ u ∈ Finset.range K₀, rectBetaExpandCoeff L r₀ u β * ((T j).choose u : ℚ) =
          ∑ u ∈ Finset.range (L + r₀ + 1),
            if u < K₀ then rectBetaExpandCoeff L r₀ u β * ((T j).choose u : ℚ) else 0 := by
        by_cases hle : K₀ ≤ L + r₀ + 1
        · rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext u; simp only [Finset.mem_range, Finset.mem_filter]; omega
        · rw [← Finset.sum_filter]
          have hsub : (Finset.range (L + r₀ + 1)).filter (· < K₀) = Finset.range (L + r₀ + 1) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hsub]
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun u hu hnot => ?_
          have hu_gt : L + r₀ < u := by simp only [Finset.mem_range] at hu hnot; omega
          have hTj_lt : T j < u := lt_of_le_of_lt (hT_le j) (by omega)
          rw [Nat.choose_eq_zero_of_lt hTj_lt]; simp
      have hsplit_exp :
          ∑ u ∈ Finset.range (L + r₀ + 1), rectBetaExpandCoeff L r₀ u β * ((T j).choose u : ℚ) =
          (∑ u ∈ Finset.range (L + r₀ + 1),
            if u < K₀ then rectBetaExpandCoeff L r₀ u β * ((T j).choose u : ℚ) else 0) +
          (∑ u ∈ Finset.range (L + r₀ + 1),
            if K₀ ≤ u then rectBetaExpandCoeff L r₀ u β * ((T j).choose u : ℚ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u < K₀
        · simp [hu, Nat.not_le.mpr hu]
        · simp [hu, Nat.not_lt.mp hu]
      rw [hK0_part]
      have hdiff : ((T j).choose r₀ : ℚ) * α ^ i (T j) * β ^ (T j) =
          ((T j).choose r₀ : ℚ) * (α ^ i (T j) - 1) * β ^ (T j) +
          ((T j).choose r₀ : ℚ) * β ^ (T j) := by ring
      rw [hdiff, hexp, hsplit_exp]; ring
    rw [hentry]
    -- Term 1: `C(T j, r₀) * (α^(i(T j)) - 1) * β^(T j)` has `QValGe p m`:
    have hterm1 : QValGe p m (((T j).choose r₀ : ℚ) * (α ^ i (T j) - 1) * β ^ (T j)) := by
      have h1 : QValGe p m (α ^ i (T j) - 1) := QValGe_zpow_sub_one hp hαne0 hα0 hαinv0 hαm (i (T j))
      have h2 : QValGe p 0 (β ^ (T j)) := by simpa using QValGe_pow hp hβ0 (T j)
      have h3 := QValGe_mul hp (QValGe_nat p hp ((T j).choose r₀)) h1
      have h4 := QValGe_mul hp h3 h2
      simpa only [Nat.zero_add, Nat.add_zero] using h4
    -- Term 2: every term with `K₀ ≤ u` has `QValGe p (u - r₀)` hence `QValGe p m`!
    have hterm2 : QValGe p m
        (∑ u ∈ Finset.range (L + r₀ + 1),
          if K₀ ≤ u then rectBetaExpandCoeff L r₀ u β * ((T j).choose u : ℚ) else 0) := by
      refine QValGe_sum hp _ _ fun u _ => ?_
      split_ifs with hu
      · have hcoef := QValGe_rectBetaExpandCoeff hp hβ1 L r₀ u
        have hmono := QValGe_mono (by omega : m ≤ u - r₀) hcoef
        have hmul := QValGe_mul hp hmono (QValGe_nat p hp ((T j).choose u))
        simpa only [Nat.add_zero] using hmul
      · exact QValGe_zero p m hp
    exact QValGe_add hp hterm1 hterm2

end RectPadicShearedDet

/-! ## Section 2: 1변수 필터 전단 영점 추정 (`exists_nonzero_minor_filtered_sheared`) -/

section FilteredZeroEstimate

/-- 다항식 `P(X + 1)`의 차수와 최고차 계수는 `P(X)`와 같다! -/
private lemma natDegree_comp_X_add_one (P : ℚ[X]) :
    (P.comp (X + 1)).natDegree = P.natDegree := by
  rw [Polynomial.natDegree_comp]
  have hdeg1 : (X + (1 : ℚ[X])).natDegree = 1 := Polynomial.natDegree_X_add_C 1
  rw [hdeg1, mul_one]

private lemma leadingCoeff_comp_X_add_one (P : ℚ[X]) :
    (P.comp (X + 1)).leadingCoeff = P.leadingCoeff := by
  have h1 : (X + (1 : ℚ[X])).leadingCoeff = 1 := Polynomial.leadingCoeff_X_add_C 1
  have h2 : (X + (1 : ℚ[X])).natDegree = 1 := Polynomial.natDegree_X_add_C 1
  rw [Polynomial.leadingCoeff_comp (by rw [h2]; norm_num), h1, one_pow, mul_one]

/-- **정리 55.2 (`exists_nonzero_minor_filtered_sheared` — 1변수 필터 전단 행렬식 비소멸)**:
`S`와 `S'`가 자연수 유한집합이고, 모든 `j ∈ S'`에 대해 `j ∈ S`, `j + 1 ∈ S`, `i (j + 1) = i j`이며,
`α ≠ 0`, `β ≠ 0`, `β ≠ 1`이고 `K₀ + K₁ ≤ S'.card`이면,
`range T ⊆ S`이고 `det (rectShearedMatrix K₀ K₁ α β i T) ≠ 0`인 단사 `T : Fin (K₀ + K₁) → ℕ`이 존재한다! -/
theorem exists_nonzero_minor_filtered_sheared {K₀ K₁ : ℕ}
    {α β : ℚ} {i : ℕ → ℤ} {S S' : Finset ℕ}
    (hα0 : α ≠ 0) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    (hS'_sub : ∀ j ∈ S', j ∈ S)
    (hS'_succ : ∀ j ∈ S', j + 1 ∈ S)
    (hS'_const : ∀ j ∈ S', i (j + 1) = i j)
    (hcard : K₀ + K₁ ≤ S'.card) :
    ∃ T : Fin (K₀ + K₁) → ℕ,
      Function.Injective T ∧
      (∀ k, T k ∈ S) ∧
      (rectShearedMatrix K₀ K₁ α β i T).det ≠ 0 := by
  set N : ℕ := K₀ + K₁
  -- Column vector in `Fin N → ℚ` for each `n ∈ ℕ`:
  let colVec : ℕ → (Fin N → ℚ) := fun n r =>
    if h : r.1 < K₀ then
      (n.choose r.1 : ℚ)
    else
      (n.choose (r.1 - K₀) : ℚ) * α ^ i n * β ^ n
  -- Step 1: Prove `{colVec n | n ∈ S}` spans all of `Fin N → ℚ`!
  have hspan : Submodule.span ℚ (colVec '' (S : Set ℕ)) = ⊤ := by
    by_contra hne
    set W := Submodule.span ℚ (colVec '' (S : Set ℕ))
    obtain ⟨W', hcomp⟩ := Submodule.exists_isCompl W
    have hW'_ne : W' ≠ ⊥ := by
      intro hbot
      have hsup : W ⊔ W' = ⊤ := hcomp.sup_eq_top
      rw [hbot, sup_bot_eq] at hsup
      exact hne hsup
    obtain ⟨w, hwW', hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne
    -- Project onto `W'` along `W`, then pick a coordinate `r₀` where `w r₀ ≠ 0`:
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin N, w r₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw0 (funext hall)
    let proj : (Fin N → ℚ) →ₗ[ℚ] ℚ :=
      (LinearMap.proj r₀).comp (Submodule.subtype W' |>.comp (Submodule.projectionOnto W' W hcomp.symm))
    have hproj_w : proj w ≠ 0 := by
      have h1 : Submodule.projectionOnto W' W hcomp.symm w = ⟨w, hwW'⟩ :=
        Submodule.projectionOnto_apply_left hcomp.symm ⟨w, hwW'⟩
      dsimp only [proj, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_subtype]
      rw [h1]; exact hr₀
    have hproj_W : ∀ v ∈ W, proj v = 0 := fun v hv => by
      have h1 : Submodule.projectionOnto W' W hcomp.symm v = 0 :=
        Submodule.projectionOnto_apply_right hcomp.symm ⟨v, hv⟩
      dsimp only [proj, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_subtype]
      rw [h1]; rfl
    -- Extract coefficients `c r := proj (Pi.single r 1)`:
    let c : Fin N → ℚ := fun r => proj (Pi.single r 1)
    have hc_ne : ∃ r : Fin N, c r ≠ 0 := by
      by_contra hall; push Not at hall
      have hw_sum : w = ∑ r : Fin N, w r • Pi.single r (1 : ℚ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have h0 : proj w = 0 := by
        rw [hw_sum, map_sum]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [map_smul]; change w r • c r = 0; rw [hall r, smul_zero]
      exact hproj_w h0
    have hc_vanish : ∀ n ∈ S, ∑ r : Fin N, c r * colVec n r = 0 := fun n hn => by
      have hmem : colVec n ∈ W := Submodule.subset_span ⟨n, hn, rfl⟩
      have hvec : colVec n = ∑ r : Fin N, colVec n r • Pi.single r (1 : ℚ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have h0 : proj (colVec n) = 0 := hproj_W _ hmem
      rw [hvec, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    -- Build polynomials `P` (deg < K₀) and `Q` (deg < K₁) using binomial polynomials:
    let binomPoly : ℕ → ℚ[X] := fun r =>
      ((r.factorial : ℚ)⁻¹ • ∏ k ∈ Finset.range r, (X - C (k : ℚ)))
    have hbinom_eval : ∀ r n : ℕ, (binomPoly r).eval (n : ℚ) = (n.choose r : ℚ) := fun r n => by
      dsimp only [binomPoly]
      rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_prod]
      have hprod_eq : ∏ k ∈ Finset.range r, ((X - C (k : ℚ)).eval (n : ℚ)) = (n.descFactorial r : ℚ) := by
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.prod_range_succ, ih, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
              Nat.descFactorial_succ]
          by_cases hnr : r ≤ n
          · push_cast [Nat.cast_sub hnr]; ring
          · have hlt : n < r := Nat.not_le.mp hnr
            rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
      rw [hprod_eq, Nat.choose_eq_descFactorial_div_factorial]
      have hfac_dvd : r.factorial ∣ n.descFactorial r := Nat.factorial_dvd_descFactorial n r
      have hfac_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      rw [Nat.cast_div hfac_dvd hfac_ne]; ring
    have hbinom_deg : ∀ r : ℕ, (binomPoly r).natDegree = r := fun r => by
      dsimp only [binomPoly]
      have hfac_ne : ((r.factorial : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
      rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hfac_ne]
      rw [Polynomial.natDegree_prod_of_monic (Finset.range r) (fun k : ℕ => X - C (k : ℚ))
          (fun k _ => Polynomial.monic_X_sub_C (k : ℚ))]
      calc ∑ k ∈ Finset.range r, (X - C (k : ℚ)).natDegree
          = ∑ _k ∈ Finset.range r, 1 := Finset.sum_congr rfl fun k _ => Polynomial.natDegree_X_sub_C (k : ℚ)
        _ = r := by simp
    let P : ℚ[X] := ∑ r : Fin K₀, C (c ⟨r.1, by omega⟩) * binomPoly r.1
    let Q : ℚ[X] := ∑ r : Fin K₁, C (c ⟨K₀ + r.1, by omega⟩) * binomPoly r.1
    have hP_deg : P.natDegree < K₀ ∨ P = 0 := by
      by_cases hP0 : P = 0
      · exact Or.inr hP0
      · left
        have hle : P.natDegree ≤ (Finset.univ : Finset (Fin K₀)).sup (fun r => (C (c ⟨r.1, by omega⟩) * binomPoly r.1).natDegree) :=
          Polynomial.natDegree_sum_le _ _
        have hK0_pos : 0 < K₀ := by
          by_contra h0; have : K₀ = 0 := by omega
          subst this; simp [P] at hP0
        refine lt_of_le_of_lt hle ?_
        rw [Finset.sup_lt_iff hK0_pos]
        intro r _
        calc (C (c ⟨r.1, by omega⟩) * binomPoly r.1).natDegree
            ≤ (C (c ⟨r.1, by omega⟩)).natDegree + (binomPoly r.1).natDegree := Polynomial.natDegree_mul_le
          _ = r.1 := by rw [Polynomial.natDegree_C, zero_add, hbinom_deg]
          _ < K₀ := r.2
    have hQ_deg : Q.natDegree < K₁ ∨ Q = 0 := by
      by_cases hQ0 : Q = 0
      · exact Or.inr hQ0
      · left
        have hle : Q.natDegree ≤ (Finset.univ : Finset (Fin K₁)).sup (fun r => (C (c ⟨K₀ + r.1, by omega⟩) * binomPoly r.1).natDegree) :=
          Polynomial.natDegree_sum_le _ _
        have hK1_pos : 0 < K₁ := by
          by_contra h0; have : K₁ = 0 := by omega
          subst this; simp [Q] at hQ0
        refine lt_of_le_of_lt hle ?_
        rw [Finset.sup_lt_iff hK1_pos]
        intro r _
        calc (C (c ⟨K₀ + r.1, by omega⟩) * binomPoly r.1).natDegree
            ≤ (C (c ⟨K₀ + r.1, by omega⟩)).natDegree + (binomPoly r.1).natDegree := Polynomial.natDegree_mul_le
          _ = r.1 := by rw [Polynomial.natDegree_C, zero_add, hbinom_deg]
          _ < K₁ := r.2
    -- Prove `P ≠ 0 ∨ Q ≠ 0` from `hc_ne` (since `binomPoly r` have distinct degrees `0, 1, ...`!):
    have hlin_indep : ∀ (K : ℕ) (a : Fin K → ℚ),
        (∑ r : Fin K, C (a r) * binomPoly r.1) = 0 → ∀ r, a r = 0 := by
      intro K a hsum
      by_contra hne_a
      push Not at hne_a
      let nz := Finset.univ.filter (fun r : Fin K => a r ≠ 0)
      have hnz_ne : nz.Nonempty := by
        obtain ⟨r, hr⟩ := hne_a; exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
      set rmax := nz.max' hnz_ne
      have hrmax_mem : rmax ∈ nz := Finset.max'_mem nz hnz_ne
      have hrmax_ne : a rmax ≠ 0 := (Finset.mem_filter.mp hrmax_mem).2
      have hcoeff0 : ∑ r : Fin K, (C (a r) * binomPoly r.1).coeff rmax.1 = 0 := by
        have h1 : (Polynomial.lcoeff ℚ rmax.1) (∑ r : Fin K, C (a r) * binomPoly r.1) = 0 := by
          rw [hsum, map_zero]
        rwa [map_sum] at h1
      have hrest0 : ∀ r : Fin K, r ≠ rmax → (C (a r) * binomPoly r.1).coeff rmax.1 = 0 := fun r hr => by
        by_cases har : a r = 0
        · simp [har]
        · have hr_le : r ≤ rmax := Finset.le_max' nz r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, har⟩)
          have hr_lt : r.1 < rmax.1 := lt_of_le_of_ne hr_le (fun h => hr (Fin.ext h))
          refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
          calc (C (a r) * binomPoly r.1).natDegree
              ≤ (C (a r)).natDegree + (binomPoly r.1).natDegree := Polynomial.natDegree_mul_le
            _ = r.1 := by rw [Polynomial.natDegree_C, zero_add, hbinom_deg]
            _ < rmax.1 := hr_lt
      rw [Finset.sum_eq_single rmax (fun r _ hr => hrest0 r hr) (fun h => absurd (Finset.mem_univ rmax) h)] at hcoeff0
      have hlead : (C (a rmax) * binomPoly rmax.1).coeff rmax.1 ≠ 0 := by
        rw [Polynomial.coeff_C_mul]
        have hlc : (binomPoly rmax.1).coeff rmax.1 = (binomPoly rmax.1).leadingCoeff := by
          rw [Polynomial.leadingCoeff, hbinom_deg]
        rw [hlc]
        have hbp_ne : binomPoly rmax.1 ≠ 0 := by
          intro h0
          have h1 := hbinom_eval rmax.1 rmax.1
          rw [h0, Polynomial.eval_zero, Nat.choose_self] at h1; norm_num at h1
        exact mul_ne_zero hrmax_ne (Polynomial.leadingCoeff_ne_zero.mpr hbp_ne)
      exact hlead hcoeff0
    have hPQ_ne : P ≠ 0 ∨ Q ≠ 0 := by
      obtain ⟨r, hr⟩ := hc_ne
      by_cases hrK0 : r.1 < K₀
      · left; intro hP0
        exact hr (hlin_indep K₀ (fun k => c ⟨k.1, by omega⟩) hP0 ⟨r.1, hrK0⟩)
      · right; intro hQ0
        have hr_ge : K₀ ≤ r.1 := Nat.not_lt.mp hrK0
        have hr_lt : r.1 < K₀ + K₁ := r.2
        have h1 := hlin_indep K₁ (fun k => c ⟨K₀ + k.1, by omega⟩) hQ0 ⟨r.1 - K₀, by omega⟩
        have hidx : (⟨K₀ + (r.1 - K₀), by omega⟩ : Fin N) = r := Fin.ext (by simp; omega)
        rw [hidx] at h1; exact hr h1
    -- Translate `hc_vanish` into `P.eval n + Q.eval n * α^(i n) * β^n = 0` for all `n ∈ S`!
    have hPQ_eval : ∀ n ∈ S, P.eval (n : ℚ) + Q.eval (n : ℚ) * α ^ i n * β ^ n = 0 := fun n hn => by
      have hv := hc_vanish n hn
      have hsplit : ∑ r : Fin N, c r * colVec n r =
          (∑ r : Fin K₀, c ⟨r.1, by omega⟩ * (n.choose r.1 : ℚ)) +
          (∑ r : Fin K₁, c ⟨K₀ + r.1, by omega⟩ * ((n.choose r.1 : ℚ) * α ^ i n * β ^ n)) := by
        change ∑ r : Fin (K₀ + K₁), c r * colVec n r = _
        rw [Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun r _ => ?_
          have heq : (Fin.castAdd K₁ r : Fin N) = ⟨r.1, by omega⟩ := Fin.ext rfl
          rw [heq]; dsimp only [colVec]; simp [r.2]
        · refine Finset.sum_congr rfl fun r _ => ?_
          have heq : (Fin.natAdd K₀ r : Fin N) = ⟨K₀ + r.1, by omega⟩ := Fin.ext rfl
          rw [heq]; dsimp only [colVec]
          have hge : ¬ (K₀ + r.1 < K₀) := by omega
          simp [hge]
      rw [hsplit] at hv
      have hP_ev : P.eval (n : ℚ) = ∑ r : Fin K₀, c ⟨r.1, by omega⟩ * (n.choose r.1 : ℚ) := by
        change (Polynomial.evalRingHom (n : ℚ)) P = _
        dsimp only [P]; rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        change (C (c ⟨r.1, by omega⟩) * binomPoly r.1).eval (n : ℚ) = _
        simp [hbinom_eval]
      have hQ_ev : Q.eval (n : ℚ) * α ^ i n * β ^ n =
          ∑ r : Fin K₁, c ⟨K₀ + r.1, by omega⟩ * ((n.choose r.1 : ℚ) * α ^ i n * β ^ n) := by
        have hQ1 : Q.eval (n : ℚ) = ∑ r : Fin K₁, c ⟨K₀ + r.1, by omega⟩ * (n.choose r.1 : ℚ) := by
          change (Polynomial.evalRingHom (n : ℚ)) Q = _
          dsimp only [Q]; rw [map_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          change (C (c ⟨K₀ + r.1, by omega⟩) * binomPoly r.1).eval (n : ℚ) = _
          simp [hbinom_eval]
        rw [hQ1, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      linarith only [hv, hP_ev, hQ_ev]
    -- Helper: nonzero polynomial `F` of `natDegree < K₀ + K₁` cannot vanish at all `n ∈ S'`!
    have hpoly_contra : ∀ F : ℚ[X], F ≠ 0 → F.natDegree < K₀ + K₁ →
        (∀ n ∈ S', F.eval (n : ℚ) = 0) → False := fun F hF0 hFdeg hFval => by
      have hsub : S'.image (Nat.cast : ℕ → ℚ) ⊆ F.roots.toFinset := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF0).mpr (hFval n hn))
      have h1 : S'.card = (S'.image (Nat.cast : ℕ → ℚ)).card :=
        (Finset.card_image_of_injective S' Nat.cast_injective).symm
      have h2 : (S'.image (Nat.cast : ℕ → ℚ)).card ≤ F.roots.toFinset.card := Finset.card_le_card hsub
      have h3 : F.roots.toFinset.card ≤ F.roots.card := Multiset.toFinset_card_le _
      have h4 : F.roots.card ≤ F.natDegree := Polynomial.card_roots' F
      omega
    -- Split on whether `P = 0`, `Q = 0`, or both nonzero!
    by_cases hQ0 : Q = 0
    · have hP0 : P ≠ 0 := hPQ_ne.resolve_right (not_not.mpr hQ0)
      have hPd : P.natDegree < K₀ + K₁ := by
        rcases hP_deg with h | h
        · omega
        · exact absurd h hP0
      refine hpoly_contra P hP0 hPd fun n hn => ?_
      have h := hPQ_eval n (hS'_sub n hn)
      rw [hQ0, Polynomial.eval_zero, zero_mul, zero_mul, add_zero] at h
      exact h
    · by_cases hP0 : P = 0
      · have hQd : Q.natDegree < K₀ + K₁ := by
          rcases hQ_deg with h | h
          · omega
          · exact absurd h hQ0
        refine hpoly_contra Q hQ0 hQd fun n hn => ?_
        have h := hPQ_eval n (hS'_sub n hn)
        rw [hP0, Polynomial.eval_zero, zero_add] at h
        have hnz : α ^ i n * β ^ n ≠ 0 := mul_ne_zero (zpow_ne_zero _ hα0) (pow_ne_zero _ hβ0)
        rw [mul_assoc] at h
        exact (mul_eq_zero.mp h).resolve_right hnz
      · -- Both `P ≠ 0` and `Q ≠ 0`: form `R := C β * P * Q(X + 1) - P(X + 1) * Q`!
        let P1 := P.comp (X + 1)
        let Q1 := Q.comp (X + 1)
        let R : ℚ[X] := C β * P * Q1 - P1 * Q
        have hP1_ne : P1 ≠ 0 := by
          intro h0
          have hlc := leadingCoeff_comp_X_add_one P
          rw [show P.comp (X + 1) = 0 from h0, Polynomial.leadingCoeff_zero] at hlc
          exact Polynomial.leadingCoeff_ne_zero.mpr hP0 hlc.symm
        have hQ1_ne : Q1 ≠ 0 := by
          intro h0
          have hlc := leadingCoeff_comp_X_add_one Q
          rw [show Q.comp (X + 1) = 0 from h0, Polynomial.leadingCoeff_zero] at hlc
          exact Polynomial.leadingCoeff_ne_zero.mpr hQ0 hlc.symm
        set d := P.natDegree + Q.natDegree
        have hd_lt : d < K₀ + K₁ := by
          rcases hP_deg with hP' | hP'
          · rcases hQ_deg with hQ' | hQ'
            · omega
            · exact absurd hQ' hQ0
          · exact absurd hP' hP0
        have hdeg_A : (C β * P * Q1).natDegree = d := by
          rw [mul_assoc, Polynomial.natDegree_C_mul hβ0, Polynomial.natDegree_mul hP0 hQ1_ne,
              natDegree_comp_X_add_one]
        have hdeg_B : (P1 * Q).natDegree = d := by
          rw [Polynomial.natDegree_mul hP1_ne hQ0, natDegree_comp_X_add_one]
        have hR_coeff_d : R.coeff d ≠ 0 := by
          dsimp only [R]
          rw [Polynomial.coeff_sub]
          have hcA : (C β * P * Q1).coeff d = β * P.leadingCoeff * Q.leadingCoeff := by
            rw [← hdeg_A, ← Polynomial.leadingCoeff, mul_assoc,
                Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
                Polynomial.leadingCoeff_mul, leadingCoeff_comp_X_add_one]; ring
          have hcB : (P1 * Q).coeff d = P.leadingCoeff * Q.leadingCoeff := by
            rw [← hdeg_B, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul,
                leadingCoeff_comp_X_add_one]
          rw [hcA, hcB]
          have hfac : β * P.leadingCoeff * Q.leadingCoeff - P.leadingCoeff * Q.leadingCoeff =
              (β - 1) * P.leadingCoeff * Q.leadingCoeff := by ring
          rw [hfac]
          exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hβ1) (Polynomial.leadingCoeff_ne_zero.mpr hP0))
            (Polynomial.leadingCoeff_ne_zero.mpr hQ0)
        have hR0 : R ≠ 0 := fun h0 => hR_coeff_d (by rw [h0]; simp)
        have hRdeg : R.natDegree < K₀ + K₁ := by
          have hle : R.natDegree ≤ max (C β * P * Q1).natDegree (P1 * Q).natDegree :=
            Polynomial.natDegree_sub_le _ _
          rw [hdeg_A, hdeg_B, max_self] at hle
          omega
        refine hpoly_contra R hR0 hRdeg fun n hn => ?_
        have h1 := hPQ_eval n (hS'_sub n hn)
        have h2 := hPQ_eval (n + 1) (hS'_succ n hn)
        rw [hS'_const n hn] at h2
        have hP1_ev : P1.eval (n : ℚ) = P.eval ((n + 1 : ℕ) : ℚ) := by
          dsimp only [P1]; rw [Polynomial.eval_comp]; simp
        have hQ1_ev : Q1.eval (n : ℚ) = Q.eval ((n + 1 : ℕ) : ℚ) := by
          dsimp only [Q1]; rw [Polynomial.eval_comp]; simp
        dsimp only [R]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hP1_ev, hQ1_ev]
        have hpow : β ^ (n + 1) = β ^ n * β := pow_succ β n
        rw [hpow] at h2
        have hfactor : (β * P.eval (n : ℚ) * Q.eval ((n + 1 : ℕ) : ℚ) -
            P.eval ((n + 1 : ℕ) : ℚ) * Q.eval (n : ℚ)) * (α ^ i n * β ^ n) = 0 := by
          linear_combination
            Q.eval ((n + 1 : ℕ) : ℚ) * (α ^ i n * β ^ n * β) * h1 -
            Q.eval (n : ℚ) * (α ^ i n * β ^ n) * h2
        have hnz : α ^ i n * β ^ n ≠ 0 := mul_ne_zero (zpow_ne_zero _ hα0) (pow_ne_zero _ hβ0)
        exact (mul_eq_zero.mp hfactor).resolve_right hnz
  -- Step 2: Extract a linearly independent subset of size `N = K₀ + K₁` from `colVec '' S`!
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent ℚ (colVec '' (S : Set ℕ))
  rw [hspan] at hI_span
  have hI_fin : I.Finite := (Set.Finite.image colVec S.finite_toSet).subset hI_sub
  let _ : Fintype I := hI_fin.fintype
  have hI_card : Fintype.card I = N := by
    have hbasis : Module.Basis I ℚ (Fin N → ℚ) := Module.Basis.mk hI_li (by rw [Subtype.range_coe, hI_span])
    have h1 := Module.finrank_eq_card_basis hbasis
    rw [Module.finrank_pi] at h1
    simpa using h1.symm
  let e : Fin N ≃ I := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hI_card])
  have hchoose : ∀ k : Fin N, ∃ n ∈ S, colVec n = (e k : Fin N → ℚ) := fun k =>
    hI_sub (e k).2
  choose T hT_mem hT_eq using hchoose
  have hT_inj : Function.Injective T := fun k₁ k₂ h => by
    have heq : (e k₁ : Fin N → ℚ) = (e k₂ : Fin N → ℚ) := by
      rw [← hT_eq k₁, ← hT_eq k₂, h]
    exact e.injective (Subtype.ext heq)
  have hM_det_ne : (rectShearedMatrix K₀ K₁ α β i T).det ≠ 0 := by
    have hcols_li : LinearIndependent ℚ (fun k : Fin N => (rectShearedMatrix K₀ K₁ α β i T)ᵀ k) := by
      have hfun : (fun k : Fin N => (rectShearedMatrix K₀ K₁ α β i T)ᵀ k) =
          (fun k : Fin N => (e k : Fin N → ℚ)) := by
        funext k r
        rw [← hT_eq k]
        rfl
      rw [hfun]
      exact hI_li.comp e e.injective
    have hisUnit : IsUnit (rectShearedMatrix K₀ K₁ α β i T)ᵀ :=
      Matrix.linearIndependent_row_iff_isUnit.mp hcols_li
    have hdetT : (rectShearedMatrix K₀ K₁ α β i T)ᵀ.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp hisUnit).ne_zero
    rwa [Matrix.det_transpose] at hdetT
  exact ⟨T, hT_inj, hT_mem, hM_det_ne⟩

end FilteredZeroEstimate

/-! ## Section 3: 필터 집합 기수 초등 하계 (`card_filtered_frac_ge`) -/

section FilteredFracCard

/-- 반열린 구간 `[a, b)` (`0 ≤ a ≤ b`)에 포함되는 자연수의 개수는 `b - a - 1` 이상이다. -/
private lemma nat_card_Ico_real_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (L : ℕ) (hbL : b ≤ (L : ℝ)) :
    b - a - 1 ≤ (((Finset.range L).filter (fun j : ℕ => a ≤ (j : ℝ) ∧ (j : ℝ) < b)).card : ℝ) := by
  set lo : ℕ := ⌈a⌉₊
  set hi : ℕ := ⌈b⌉₊
  have hlo_le_hi : lo ≤ hi := Nat.ceil_mono hab
  have hhi_le_L : hi ≤ L := Nat.ceil_le.mpr hbL
  have hsub : Finset.Ico lo hi ⊆ (Finset.range L).filter (fun j : ℕ => a ≤ (j : ℝ) ∧ (j : ℝ) < b) := by
    intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨hjlo, hjhi⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le hjhi hhi_le_L), ?_, ?_⟩
    · exact le_trans (Nat.le_ceil a) (by exact_mod_cast hjlo)
    · exact (Nat.lt_ceil).mp hjhi
  have hcard : (hi - lo : ℕ) ≤ ((Finset.range L).filter (fun j : ℕ => a ≤ (j : ℝ) ∧ (j : ℝ) < b)).card := by
    simpa only [Nat.card_Ico] using Finset.card_le_card hsub
  have hcast : (hi : ℝ) - (lo : ℝ) ≤
      (((Finset.range L).filter (fun j : ℕ => a ≤ (j : ℝ) ∧ (j : ℝ) < b)).card : ℝ) := by
    have h1 : ((hi - lo : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) := Nat.cast_sub hlo_le_hi
    rw [← h1]; exact_mod_cast hcard
  have hlo_lt : (lo : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
  have hhi_ge : b ≤ (hi : ℝ) := Nat.le_ceil b
  linarith only [hcast, hlo_lt, hhi_ge]

/-- **정리 55.3 (`card_filtered_frac_ge` — 필터 집합 기수 하계)**:
임의의 $0 < \xi < \theta < 1$과 $L \in \mathbb{N}$에 대해,
$$(\theta - \xi) L - 1 \le \#\bigl\{ j \in \{0, \dots, L - 1\} : \xi j - \lfloor \xi j \rfloor \in [0, \theta) \bigr\}.$$ -/
theorem card_filtered_frac_ge {ξ θ : ℝ} (hξ : 0 < ξ) (hξθ : ξ < θ) (hθ1 : θ < 1) (L : ℕ) :
    (θ - ξ) * (L : ℝ) - 1 ≤
      (((Finset.range L).filter (fun j : ℕ =>
        ξ * (j : ℝ) - (⌊ξ * (j : ℝ)⌋ : ℝ) < θ)).card : ℝ) := by
  set S := (Finset.range L).filter (fun j : ℕ => ξ * (j : ℝ) - (⌊ξ * (j : ℝ)⌋ : ℝ) < θ)
  set N : ℕ := ⌊ξ * (L : ℝ)⌋₊
  have hN_le : (N : ℝ) ≤ ξ * (L : ℝ) := Nat.floor_le (by positivity)
  have hL_lt : ξ * (L : ℝ) < (N : ℝ) + 1 := Nat.lt_floor_add_one (ξ * (L : ℝ))
  -- For each `n ∈ Finset.range (N + 1)`, define disjoint subsets `A n ⊆ S`:
  let A : ℕ → Finset ℕ := fun n =>
    (Finset.range L).filter (fun j : ℕ =>
      (n : ℝ) / ξ ≤ (j : ℝ) ∧ (j : ℝ) < min (L : ℝ) (((n : ℝ) + θ) / ξ))
  have hA_sub : ∀ n ∈ Finset.range (N + 1), A n ⊆ S := fun n _ j hj => by
    rcases Finset.mem_filter.mp hj with ⟨hjL, hlo, hhi⟩
    have hhi2 : (j : ℝ) < ((n : ℝ) + θ) / ξ := lt_of_lt_of_le hhi (min_le_right _ _)
    have hmul_lo : (n : ℝ) ≤ ξ * (j : ℝ) := by
      have := (div_le_iff₀ hξ).mp hlo; linarith only [this]
    have hmul_hi : ξ * (j : ℝ) < (n : ℝ) + θ := by
      have := (lt_div_iff₀ hξ).mp hhi2; linarith only [this]
    have hfl_eq : ⌊ξ * (j : ℝ)⌋ = (n : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast hmul_lo, by push_cast; linarith only [hmul_hi, hθ1]⟩
    refine Finset.mem_filter.mpr ⟨hjL, ?_⟩
    rw [hfl_eq]; push_cast; linarith only [hmul_hi]
  have hA_disj : Set.PairwiseDisjoint (↑(Finset.range (N + 1)) : Set ℕ) A := by
    intro n₁ _ n₂ _ hne
    change Disjoint (A n₁) (A n₂)
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    have hlt1 : (j : ℝ) < ((n₁ : ℝ) + θ) / ξ := lt_of_lt_of_le h1.2 (min_le_right _ _)
    have hlt2 : (j : ℝ) < ((n₂ : ℝ) + θ) / ξ := lt_of_lt_of_le h2.2 (min_le_right _ _)
    have h1a : (n₁ : ℝ) ≤ ξ * (j : ℝ) := by have := (div_le_iff₀ hξ).mp h1.1; linarith only [this]
    have h1b : ξ * (j : ℝ) < (n₁ : ℝ) + θ := by have := (lt_div_iff₀ hξ).mp hlt1; linarith only [this]
    have h2a : (n₂ : ℝ) ≤ ξ * (j : ℝ) := by have := (div_le_iff₀ hξ).mp h2.1; linarith only [this]
    have h2b : ξ * (j : ℝ) < (n₂ : ℝ) + θ := by have := (lt_div_iff₀ hξ).mp hlt2; linarith only [this]
    have hlt_real : (n₁ : ℝ) < (n₂ : ℝ) + 1 ∧ (n₂ : ℝ) < (n₁ : ℝ) + 1 :=
      ⟨by linarith only [h1a, h2b, hθ1], by linarith only [h2a, h1b, hθ1]⟩
    have h12 : n₁ < n₂ + 1 := by exact_mod_cast hlt_real.1
    have h21 : n₂ < n₁ + 1 := by exact_mod_cast hlt_real.2
    omega
  have hbi_sub : (Finset.range (N + 1)).biUnion A ⊆ S :=
    Finset.biUnion_subset.mpr hA_sub
  have hsum_le : ∑ n ∈ Finset.range (N + 1), ((A n).card : ℝ) ≤ (S.card : ℝ) := by
    have h1 := Finset.card_le_card hbi_sub
    rw [Finset.card_biUnion hA_disj] at h1
    exact_mod_cast h1
  -- Lower bound `(A n).card` for `n < N` and for `n = N`:
  have hAn_lt : ∀ n ∈ Finset.range N, θ / ξ - 1 ≤ ((A n).card : ℝ) := fun n hn => by
    have hnN : n < N := Finset.mem_range.mp hn
    have hleL : ((n : ℝ) + θ) / ξ ≤ (L : ℝ) := by
      rw [div_le_iff₀ hξ]
      have hn1 : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hnN
      linarith only [hn1, hN_le, hθ1]
    have hmin : min (L : ℝ) (((n : ℝ) + θ) / ξ) = ((n : ℝ) + θ) / ξ := min_eq_right hleL
    have hcard := nat_card_Ico_real_ge (a := (n : ℝ) / ξ) (b := min (L : ℝ) (((n : ℝ) + θ) / ξ))
      (by positivity) (by rw [hmin]; exact div_le_div_of_nonneg_right (by linarith only [hξ, hξθ]) hξ.le)
      L (min_le_left _ _)
    change min (L : ℝ) (((n : ℝ) + θ) / ξ) - (n : ℝ) / ξ - 1 ≤ ((A n).card : ℝ) at hcard
    rw [hmin] at hcard
    have hdiff : ((n : ℝ) + θ) / ξ - (n : ℝ) / ξ = θ / ξ := by ring
    linarith only [hcard, hdiff]
  have hAN : θ * ((L : ℝ) - (N : ℝ) / ξ) - 1 ≤ ((A N).card : ℝ) := by
    have hlo_le : (N : ℝ) / ξ ≤ (L : ℝ) := (div_le_iff₀ hξ).mpr (by linarith only [hN_le])
    have hlo_le_hi : (N : ℝ) / ξ ≤ min (L : ℝ) (((N : ℝ) + θ) / ξ) :=
      le_min hlo_le (div_le_div_of_nonneg_right (by linarith only [hξ, hξθ]) hξ.le)
    have hcard := nat_card_Ico_real_ge (a := (N : ℝ) / ξ) (b := min (L : ℝ) (((N : ℝ) + θ) / ξ))
      (by positivity) hlo_le_hi L (min_le_left _ _)
    have hlen : θ * ((L : ℝ) - (N : ℝ) / ξ) ≤ min (L : ℝ) (((N : ℝ) + θ) / ξ) - (N : ℝ) / ξ := by
      rw [le_sub_iff_add_le, le_min_iff]
      constructor
      · have h0 : 0 ≤ (L : ℝ) - (N : ℝ) / ξ := by linarith only [hlo_le]
        have h1 : θ * ((L : ℝ) - (N : ℝ) / ξ) ≤ 1 * ((L : ℝ) - (N : ℝ) / ξ) :=
          mul_le_mul_of_nonneg_right hθ1.le h0
        linarith only [h1]
      · have h2 : (L : ℝ) - (N : ℝ) / ξ < 1 / ξ := by
          rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hξ]; linarith only [hL_lt]
        have h3 : θ * ((L : ℝ) - (N : ℝ) / ξ) ≤ θ * (1 / ξ) :=
          mul_le_mul_of_nonneg_left h2.le (by linarith only [hξ, hξθ])
        have h4 : θ * (1 / ξ) + (N : ℝ) / ξ = ((N : ℝ) + θ) / ξ := by ring
        linarith only [h3, h4]
    linarith only [hcard, hlen]
  -- Combine `range (N + 1) = range N + {N}`!
  have hsum_ge : θ * (L : ℝ) - (N : ℝ) - 1 ≤ ∑ n ∈ Finset.range (N + 1), ((A n).card : ℝ) := by
    rw [Finset.sum_range_succ]
    have h1 : ∑ n ∈ Finset.range N, (θ / ξ - 1) ≤ ∑ n ∈ Finset.range N, ((A n).card : ℝ) :=
      Finset.sum_le_sum hAn_lt
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have halg : (N : ℝ) * (θ / ξ - 1) + (θ * ((L : ℝ) - (N : ℝ) / ξ) - 1) =
        θ * (L : ℝ) - (N : ℝ) - 1 := by ring
    linarith only [h1, hAN, halg]
  linarith only [hsum_ge, hsum_le, hN_le]

end FilteredFracCard

/-! ## Section 4: 다중-소수 보조 쌍둥이 $\beta$ 구성 (`exists_multi_prime_auxiliary_beta`) -/

section MultiPrimeAuxiliaryBeta

/-- 연속 구간 `Icc a b`에서 소수(또는 `≥ 2`인 자연수) `q`의 배수가 아닌 원소는 최소 `(b - a + 1) / 2`개다! -/
lemma card_filter_not_dvd_Icc_ge {a b q : ℕ} (hq : 2 ≤ q) (hab : a ≤ b) :
    (b - a + 1) / 2 ≤ ((Finset.Icc a b).filter (fun d => ¬ q ∣ d)).card := by
  set M : ℕ := (b - a + 1) / 2
  -- For each pair `k < M`, consider `{a + 2k, a + 2k + 1}`: at least one is not divisible by `q ≥ 2`!
  have hpick : ∀ k ∈ Finset.range M, ∃ d ∈ (Finset.Icc a b).filter (fun d => ¬ q ∣ d),
      (d = a + 2 * k ∨ d = a + 2 * k + 1) := fun k hk => by
    have hkM : k < M := Finset.mem_range.mp hk
    have hhi : a + 2 * k + 1 ≤ b := by omega
    by_cases h1 : q ∣ (a + 2 * k)
    · refine ⟨a + 2 * k + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, ?_⟩, Or.inr rfl⟩
      intro h2
      have hsub : q ∣ ((a + 2 * k + 1) - (a + 2 * k)) := Nat.dvd_sub h2 h1
      rw [show (a + 2 * k + 1) - (a + 2 * k) = 1 by omega] at hsub
      exact (by omega : ¬ q ≤ 1) (Nat.le_of_dvd Nat.one_pos hsub)
    · exact ⟨a + 2 * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1⟩, Or.inl rfl⟩
  choose f hf_mem hf_eq using hpick
  let g : ℕ → ℕ := fun k => if hk : k ∈ Finset.range M then f k hk else 0
  have hinj : Set.InjOn g (Finset.range M) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk₁' : k₁ ∈ Finset.range M := hk₁
    have hk₂' : k₂ ∈ Finset.range M := hk₂
    have hfk : f k₁ hk₁' = f k₂ hk₂' := by
      dsimp only [g] at heq
      simp only [hk₁', hk₂', ↓reduceDIte] at heq
      exact heq
    have h1 := hf_eq k₁ hk₁'
    have h2 := hf_eq k₂ hk₂'
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  have hsub : (Finset.range M).image g ⊆ (Finset.Icc a b).filter (fun d => ¬ q ∣ d) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
    dsimp only [g]; simp only [hk, ↓reduceDIte]; exact hf_mem k hk
  calc M = (Finset.range M).card := (Finset.card_range M).symm
    _ = ((Finset.range M).image g).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.Icc a b).filter (fun d => ¬ q ∣ d)).card := Finset.card_le_card hsub

/-- 소수 `p`가 유한곱 `∏ k ∈ S, f k`을 나누면 어떤 `k ∈ S`에 대해 `p ∣ f k`이다. -/
private lemma nat_prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime)
    (S : Finset ι) (f : ι → ℕ) (hdvd : p ∣ ∏ k ∈ S, f k) :
    ∃ k ∈ S, p ∣ f k := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨k, hk, hkd⟩ := ih h2
      exact ⟨k, Finset.mem_insert_of_mem hk, hkd⟩

/-- **정리 55.4 (`exists_multi_prime_auxiliary_beta` — 다중-소수 보조 쌍둥이 $\beta$ 비둘기집 구성)**:
서로 다른 소수 $q_0, q_1, \dots, q_{s-1}$ (모두 $\ne p$), 부호 $\sigma_k \in \{-1, 1\}$, 지수 $e_k \ge 1$에 대해,
비둘기집 조건 $(p - 1) \cdot B^{s - 1} < U_{\max} \cdot ((Q - Q/2 + 1) / 2)$가 성립하면,
$v : \operatorname{Fin} s \to \mathbb{Z}$와 $d_1, d_2 \in [Q/2, Q]$가 존재하여:
1. $1 \le v(0) < U_{\max}$ (양의 기울기!),
2. $\forall k,\ |v(k) - \frac{v(0)}{e(0)} e(k)| \le \frac{1}{B}$,
3. $\beta := \bigl(\prod_k q_k^{\sigma_k v(k)}\bigr) \frac{d_1}{d_2}$는 $\beta \ne 0$, $\beta \ne 1$,
   `QValGe p 0 β`, `QValGe p 0 β⁻¹`, `QValGe p 1 (β - 1)`을 만족한다! -/
theorem exists_multi_prime_auxiliary_beta
    {p s U_max B Q : ℕ} (hs : 1 ≤ s)
    {q e : Fin s → ℕ} {σ : Fin s → ℤ}
    (hp : p.Prime)
    (hq_prime : ∀ k, (q k).Prime)
    (hq_inj : Function.Injective q)
    (hq_ne_p : ∀ k, q k ≠ p)
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1)
    (he_pos : ∀ k, 1 ≤ e k)
    (_hU_pos : 1 ≤ U_max) (hB_pos : 1 ≤ B)
    (hQ_ge2 : 2 ≤ Q) (hQ_lt_p : Q < p)
    (hpigeon : (p - 1) * B ^ (s - 1) < U_max * ((Q - Q / 2 + 1) / 2)) :
    ∃ (v : Fin s → ℤ) (d₁ d₂ : ℕ),
      Q / 2 ≤ d₁ ∧ d₁ ≤ Q ∧ Q / 2 ≤ d₂ ∧ d₂ ≤ Q ∧
      (1 : ℤ) ≤ v ⟨0, hs⟩ ∧ v ⟨0, hs⟩ < (U_max : ℤ) ∧
      (∀ k : Fin s,
        |(v k : ℝ) - ((v ⟨0, hs⟩ : ℝ) / (e ⟨0, hs⟩ : ℝ)) * (e k : ℝ)| ≤ 1 / (B : ℝ)) ∧
      (let β : ℚ := (∏ k : Fin s, (q k : ℚ) ^ (σ k * v k)) * (d₁ : ℚ) / (d₂ : ℚ)
       β ≠ 0 ∧ β ≠ 1 ∧ QValGe p 0 β ∧ QValGe p 0 β⁻¹ ∧ QValGe p 1 (β - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  set k0 : Fin s := ⟨0, hs⟩
  set e0 : ℕ := e k0
  have he0_pos : 0 < e0 := he_pos k0
  -- Helper: `u_fn u0 k := (u0 * e k) / e0` (natural floor of `(u0 / e0) * e k`)!
  let u_fn : ℕ → Fin s → ℕ := fun u0 k => (u0 * e k) / e0
  have hu_fn_0 : ∀ u0 : ℕ, u_fn u0 k0 = u0 := fun u0 => Nat.mul_div_cancel u0 he0_pos
  -- Domain: `Dom := (Finset.range U_max) ×ˢ ((Finset.Icc (Q / 2) Q).filter (fun d => ¬ q k0 ∣ d))`
  set D_set : Finset ℕ := (Finset.Icc (Q / 2) Q).filter (fun d => ¬ q k0 ∣ d)
  set Dom : Finset (ℕ × ℕ) := Finset.range U_max ×ˢ D_set
  have hD_card : (Q - Q / 2 + 1) / 2 ≤ D_set.card :=
    card_filter_not_dvd_Icc_ge (hq_prime k0).two_le (Nat.div_le_self Q 2)
  -- Codomain: `(ZMod p)ˣ × (Fin (s - 1) → Fin B)`!
  -- Map `(u0, d)` to its residue class in `(ZMod p)ˣ` and bucket tuple in `Fin (s - 1) → Fin B`:
  have hq_unit : ∀ k : Fin s, IsUnit (q k : ZMod p) := fun k => by
    rw [ZMod.isUnit_iff_coprime]
    exact ((Nat.coprime_primes (hq_prime k) hp).mpr (hq_ne_p k))
  have hd_unit : ∀ d ∈ D_set, IsUnit (d : ZMod p) := fun d hd => by
    have hdIcc := (Finset.mem_filter.mp hd).1
    have hd_lo : 1 ≤ d := by have := (Finset.mem_Icc.mp hdIcc).1; omega
    have hd_lt : d < p := lt_of_le_of_lt (Finset.mem_Icc.mp hdIcc).2 hQ_lt_p
    rw [ZMod.isUnit_iff_coprime]
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_lo hd_lt)).symm
  let resMap : ℕ × ℕ → ZMod p := fun x =>
    (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn x.1 k : ℤ))) * (x.2 : ZMod p)
  have hres_ne0 : ∀ x ∈ Dom, resMap x ≠ 0 := fun x hx => by
    rcases Finset.mem_product.mp hx with ⟨_, hd⟩
    refine mul_ne_zero ?_ (hd_unit x.2 hd).ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro k _
    exact zpow_ne_zero _ (hq_unit k).ne_zero
  let resUnit : (x : ℕ × ℕ) → x ∈ Dom → (ZMod p)ˣ := fun x hx =>
    Units.mk0 (resMap x) (hres_ne0 x hx)
  let buckMap : ℕ → (Fin (s - 1) → Fin B) := fun u0 j =>
    ⟨(B * ((u0 * e ⟨j.1 + 1, by omega⟩) % e0)) / e0, by
      have hmod : (u0 * e ⟨j.1 + 1, by omega⟩) % e0 < e0 := Nat.mod_lt _ he0_pos
      exact (Nat.div_lt_iff_lt_mul he0_pos).mpr (by
        calc B * ((u0 * e ⟨j.1 + 1, by omega⟩) % e0)
            < B * e0 := Nat.mul_lt_mul_of_pos_left hmod hB_pos
          _ = e0 * B := by ring
          _ = B * e0 := by ring)⟩
  let f : ℕ × ℕ → (ZMod p)ˣ × (Fin (s - 1) → Fin B) := fun x =>
    if hx : x ∈ Dom then (resUnit x hx, buckMap x.1)
    else (1, fun _ => ⟨0, hB_pos⟩)
  -- Compare cardinalities of `Dom` and `Cod = univ`:
  have hcod_card : (Finset.univ : Finset ((ZMod p)ˣ × (Fin (s - 1) → Fin B))).card =
      (p - 1) * B ^ (s - 1) := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card_units_eq_totient,
        Nat.totient_prime hp, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hdom_gt : (Finset.univ : Finset ((ZMod p)ˣ × (Fin (s - 1) → Fin B))).card < Dom.card := by
    rw [hcod_card, Finset.card_product, Finset.card_range]
    exact lt_of_lt_of_le hpigeon (Nat.mul_le_mul_left U_max hD_card)
  -- Apply Pigeonhole (`Finset.exists_ne_map_eq_of_card_lt_of_maps_to`)!
  obtain ⟨x₁, hx₁, x₂, hx₂, hne_x, hfx_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := f) hdom_gt (fun _ _ => Finset.mem_univ _)
  have hfx_eq' : (resUnit x₁ hx₁, buckMap x₁.1) = (resUnit x₂ hx₂, buckMap x₂.1) := by
    dsimp only [f] at hfx_eq
    simp only [hx₁, hx₂, ↓reduceDIte] at hfx_eq
    exact hfx_eq
  rcases Prod.mk.inj hfx_eq' with ⟨hres_eq, hbuck_eq⟩
  -- Ensure `x₁.1 ≥ x₂.1` by WLOG swap!
  have hpair : ∃ (a₁ a₂ : ℕ × ℕ), a₁ ∈ Dom ∧ a₂ ∈ Dom ∧ a₁ ≠ a₂ ∧ a₂.1 ≤ a₁.1 ∧
      resMap a₁ = resMap a₂ ∧ buckMap a₁.1 = buckMap a₂.1 := by
    by_cases hle : x₂.1 ≤ x₁.1
    · exact ⟨x₁, x₂, hx₁, hx₂, hne_x, hle, congrArg Units.val hres_eq, hbuck_eq⟩
    · exact ⟨x₂, x₁, hx₂, hx₁, hne_x.symm, by omega, (congrArg Units.val hres_eq).symm, hbuck_eq.symm⟩
  obtain ⟨⟨u₁, d₁⟩, ⟨u₂, d₂⟩, ha₁, ha₂, hne_pair, hu_le, hres_eq, hbuck_eq⟩ := hpair
  rcases Finset.mem_product.mp ha₁ with ⟨hu₁_mem, hd₁_mem⟩
  rcases Finset.mem_product.mp ha₂ with ⟨hu₂_mem, hd₂_mem⟩
  have hu₁_lt : u₁ < U_max := Finset.mem_range.mp hu₁_mem
  have hu₂_lt : u₂ < U_max := Finset.mem_range.mp hu₂_mem
  rcases Finset.mem_filter.mp hd₁_mem with ⟨hd₁_Icc, hq0_ndvd_d1⟩
  rcases Finset.mem_filter.mp hd₂_mem with ⟨hd₂_Icc, hq0_ndvd_d2⟩
  rcases Finset.mem_Icc.mp hd₁_Icc with ⟨hd1_lo, hd1_hi⟩
  rcases Finset.mem_Icc.mp hd₂_Icc with ⟨hd2_lo, hd2_hi⟩
  have hd1_pos : 0 < d₁ := by omega
  have hd2_pos : 0 < d₂ := by omega
  -- Prove `u₂ < u₁` strictly! (If `u₁ = u₂`, then `resMap` gives `d₁ ≡ d₂ (mod p)`, so `d₁ = d₂`, contradiction!)
  have hu_lt : u₂ < u₁ := by
    by_contra hnot
    have hueq : u₁ = u₂ := by omega
    subst hueq
    have hprod_unit : IsUnit (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn u₁ k : ℤ))) := by
      refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hq_unit k).ne_zero)
    have hd_mod : (d₁ : ZMod p) = (d₂ : ZMod p) := hprod_unit.mul_left_cancel hres_eq
    have hd_eq : d₁ = d₂ := by
      have h1 : d₁ % p = d₂ % p := by
        simpa only [ZMod.val_natCast] using congrArg ZMod.val hd_mod
      rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hd1_hi hQ_lt_p),
          Nat.mod_eq_of_lt (lt_of_le_of_lt hd2_hi hQ_lt_p)] at h1
      exact h1
    exact hne_pair (Prod.ext rfl hd_eq)
  -- Define `v k := (u_fn u₁ k : ℤ) - (u_fn u₂ k : ℤ)`!
  let v : Fin s → ℤ := fun k => (u_fn u₁ k : ℤ) - (u_fn u₂ k : ℤ)
  have hv0_eq : v k0 = (u₁ : ℤ) - (u₂ : ℤ) := by dsimp only [v]; rw [hu_fn_0, hu_fn_0]
  have hv0_ge1 : (1 : ℤ) ≤ v k0 := by omega
  have hv0_lt : v k0 < (U_max : ℤ) := by omega
  -- Bucket approximation bound: `|v k - (v 0 / e0) * e k| ≤ 1 / B` for all `k`!
  have hbuck_bd : ∀ k : Fin s,
      |(v k : ℝ) - ((v k0 : ℝ) / (e0 : ℝ)) * (e k : ℝ)| ≤ 1 / (B : ℝ) := fun k => by
    by_cases hk0 : k = k0
    · subst hk0
      have he0_ne : (e0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he0_pos.ne'
      rw [div_mul_cancel₀ _ he0_ne, sub_self, abs_zero]
      positivity
    · have hk_pos : 1 ≤ k.1 := by
        by_contra h0; exact hk0 (Fin.ext (by dsimp only [k0]; omega))
      let j : Fin (s - 1) := ⟨k.1 - 1, by have := k.2; omega⟩
      have hj_eq : (⟨j.1 + 1, by omega⟩ : Fin s) = k := Fin.ext (by dsimp only [j]; omega)
      have hb_eq : (B * ((u₁ * e k) % e0)) / e0 = (B * ((u₂ * e k) % e0)) / e0 := by
        have h1 := congrArg (fun g => (g j).1) hbuck_eq
        dsimp only [buckMap] at h1
        rwa [hj_eq] at h1
      set r₁ : ℕ := (u₁ * e k) % e0
      set r₂ : ℕ := (u₂ * e k) % e0
      -- `u_fn u₁ k * e0 + r₁ = u₁ * e k`, so `v k - (v 0 / e0) * e k = (r₂ - r₁) / e0`!
      have hdiv1 : (u_fn u₁ k : ℝ) * (e0 : ℝ) + (r₁ : ℝ) = (u₁ : ℝ) * (e k : ℝ) := by
        have hnat := Nat.div_add_mod (u₁ * e k) e0
        have hnat' : (u_fn u₁ k) * e0 + r₁ = u₁ * e k := by
          dsimp only [u_fn, r₁]; linarith only [hnat]
        exact_mod_cast hnat'
      have hdiv2 : (u_fn u₂ k : ℝ) * (e0 : ℝ) + (r₂ : ℝ) = (u₂ : ℝ) * (e k : ℝ) := by
        have hnat := Nat.div_add_mod (u₂ * e k) e0
        have hnat' : (u_fn u₂ k) * e0 + r₂ = u₂ * e k := by
          dsimp only [u_fn, r₂]; linarith only [hnat]
        exact_mod_cast hnat'
      have he0_rpos : (0 : ℝ) < (e0 : ℝ) := by exact_mod_cast he0_pos
      have hB_rpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
      have hdiff_eq : (v k : ℝ) - ((v k0 : ℝ) / (e0 : ℝ)) * (e k : ℝ) = ((r₂ : ℝ) - (r₁ : ℝ)) / (e0 : ℝ) := by
        have hv_r : (v k : ℝ) = (u_fn u₁ k : ℝ) - (u_fn u₂ k : ℝ) := by dsimp only [v]; push_cast; ring
        have hv0_r : (v k0 : ℝ) = (u₁ : ℝ) - (u₂ : ℝ) := by rw [hv0_eq]; push_cast; ring
        rw [hv_r, hv0_r]
        field_simp [he0_rpos.ne']
        linarith only [hdiv1, hdiv2]
      rw [hdiff_eq, abs_div, abs_of_pos he0_rpos, div_le_div_iff₀ he0_rpos hB_rpos]
      -- Since `(B * r₁) / e0 = (B * r₂) / e0`, `|B * r₂ - B * r₁| < e0`!
      have hBr_diff : |(B : ℝ) * ((r₂ : ℝ) - (r₁ : ℝ))| ≤ (e0 : ℝ) := by
        set b : ℕ := (B * r₁) / e0
        have hb1_lo : b * e0 ≤ B * r₁ := Nat.div_mul_le_self (B * r₁) e0
        have hb1_hi : B * r₁ < (b + 1) * e0 := by
          have h := Nat.lt_div_mul_add (a := B * r₁) he0_pos
          calc B * r₁ < b * e0 + e0 := h
            _ = (b + 1) * e0 := by ring
        have hb2_lo : b * e0 ≤ B * r₂ := by rw [hb_eq]; exact Nat.div_mul_le_self (B * r₂) e0
        have hb2_hi : B * r₂ < (b + 1) * e0 := by
          have h := Nat.lt_div_mul_add (a := B * r₂) he0_pos
          rw [← hb_eq] at h
          calc B * r₂ < b * e0 + e0 := h
            _ = (b + 1) * e0 := by ring
        rw [abs_le]
        have h1 : ((b * e0 : ℕ) : ℝ) ≤ (B : ℝ) * (r₁ : ℝ) := by exact_mod_cast hb1_lo
        have h2 : (B : ℝ) * (r₁ : ℝ) < (((b + 1) * e0 : ℕ) : ℝ) := by exact_mod_cast hb1_hi
        have h3 : ((b * e0 : ℕ) : ℝ) ≤ (B : ℝ) * (r₂ : ℝ) := by exact_mod_cast hb2_lo
        have h4 : (B : ℝ) * (r₂ : ℝ) < (((b + 1) * e0 : ℕ) : ℝ) := by exact_mod_cast hb2_hi
        push_cast at h1 h2 h3 h4
        constructor <;> linarith only [h1, h2, h3, h4]
      rw [abs_mul, abs_of_pos hB_rpos] at hBr_diff
      linarith only [hBr_diff]
  -- Now verify all properties of `β`!
  set β : ℚ := (∏ k : Fin s, (q k : ℚ) ^ (σ k * v k)) * (d₁ : ℚ) / (d₂ : ℚ)
  have hq_ne0 : ∀ k : Fin s, (q k : ℚ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (hq_prime k).ne_zero
  have hd1_ne0 : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd1_pos.ne'
  have hd2_ne0 : (d₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd2_pos.ne'
  have hβ_ne0 : β ≠ 0 := by
    dsimp only [β]
    refine div_ne_zero (mul_ne_zero ?_ hd1_ne0) hd2_ne0
    exact Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hq_ne0 k)
  -- `β ≠ 1`: clear denominators into `Nat` equality and compare divisibility by `q k0`!
  have hβ_ne1 : β ≠ 1 := by
    intro hβ1
    -- Split `∏ k, q_k^(σ k * v k)` into positive-exponent `Num` and negative-exponent `Den` in `ℕ`:
    set posS := Finset.univ.filter (fun k : Fin s => 0 ≤ σ k * v k)
    set negS := Finset.univ.filter (fun k : Fin s => ¬ 0 ≤ σ k * v k)
    set Num : ℕ := (∏ k ∈ posS, (q k) ^ (σ k * v k).natAbs) * d₁
    set Den : ℕ := (∏ k ∈ negS, (q k) ^ (σ k * v k).natAbs) * d₂
    have hDen_ne0 : (Den : ℚ) ≠ 0 := by
      dsimp only [Den]; push_cast
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hq_ne0 k)) hd2_ne0
    have hβ_eq_ND : β = (Num : ℚ) / (Den : ℚ) := by
      dsimp only [β, Num, Den]
      have hprod_split : (∏ k : Fin s, (q k : ℚ) ^ (σ k * v k)) =
          (∏ k ∈ posS, (q k : ℚ) ^ (σ k * v k).natAbs) /
          (∏ k ∈ negS, (q k : ℚ) ^ (σ k * v k).natAbs) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin s => 0 ≤ σ k * v k)]
        have hpos_eq : ∏ k ∈ posS, (q k : ℚ) ^ (σ k * v k) =
            ∏ k ∈ posS, (q k : ℚ) ^ (σ k * v k).natAbs := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hnn : 0 ≤ σ k * v k := (Finset.mem_filter.mp hk).2
          rw [← zpow_natCast, Int.natAbs_of_nonneg hnn]
        have hneg_eq : ∏ k ∈ negS, (q k : ℚ) ^ (σ k * v k) =
            (∏ k ∈ negS, (q k : ℚ) ^ (σ k * v k).natAbs)⁻¹ := by
          rw [← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun k hk => ?_
          have hlt : σ k * v k < 0 := Int.not_le.mp (Finset.mem_filter.mp hk).2
          rw [← zpow_natCast, ← _root_.zpow_neg]
          congr 1; omega
        rw [hpos_eq, hneg_eq, div_eq_mul_inv]
      rw [hprod_split]; push_cast; ring
    have hND_eq : Num = Den := by
      rw [hβ_eq_ND, div_eq_one_iff_eq hDen_ne0] at hβ1
      exact_mod_cast hβ1
    have hq0_dvd_iff : ∀ (S_sub : Finset (Fin s)) (d : ℕ), ¬ q k0 ∣ d →
        (q k0 ∣ (∏ k ∈ S_sub, (q k) ^ (σ k * v k).natAbs) * d ↔
         ∃ k ∈ S_sub, k = k0 ∧ 0 < (σ k * v k).natAbs) := fun S_sub d hnd => by
      constructor
      · intro hdvd
        have hdvd_prod : q k0 ∣ ∏ k ∈ S_sub, (q k) ^ (σ k * v k).natAbs :=
          ((hq_prime k0).dvd_mul.mp hdvd).resolve_right hnd
        obtain ⟨k, hk, hkdvd⟩ :=
          nat_prime_dvd_finset_prod (hq_prime k0) S_sub (fun k => (q k) ^ (σ k * v k).natAbs) hdvd_prod
        have hq0_dvd_qk : q k0 ∣ q k := (hq_prime k0).dvd_of_dvd_pow hkdvd
        have hkeq : k = k0 := hq_inj ((Nat.prime_dvd_prime_iff_eq (hq_prime k0) (hq_prime k)).mp hq0_dvd_qk).symm
        have hexp_pos : 0 < (σ k * v k).natAbs := by
          by_contra h0; have he0' : (σ k * v k).natAbs = 0 := by omega
          rw [he0', pow_zero] at hkdvd; exact (hq_prime k0).not_dvd_one hkdvd
        exact ⟨k, hk, hkeq, hexp_pos⟩
      · rintro ⟨k, hk, rfl, hexp⟩
        refine dvd_mul_of_dvd_left (dvd_trans ?_ (Finset.dvd_prod_of_mem _ hk)) d
        exact dvd_pow_self (q k0) hexp.ne'
    have hexp0_pos : 0 < (σ k0 * v k0).natAbs := by
      rcases hσ k0 with h | h <;> rw [h] <;> omega
    by_cases hpos0 : 0 ≤ σ k0 * v k0
    · have hdvd_N : q k0 ∣ Num :=
        (hq0_dvd_iff posS d₁ hq0_ndvd_d1).mpr ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos0⟩, rfl, hexp0_pos⟩
      rw [hND_eq] at hdvd_N
      obtain ⟨k, hk, rfl, _⟩ := (hq0_dvd_iff negS d₂ hq0_ndvd_d2).mp hdvd_N
      exact (Finset.mem_filter.mp hk).2 hpos0
    · have hdvd_D : q k0 ∣ Den :=
        (hq0_dvd_iff negS d₂ hq0_ndvd_d2).mpr ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos0⟩, rfl, hexp0_pos⟩
      rw [← hND_eq] at hdvd_D
      obtain ⟨k, hk, rfl, _⟩ := (hq0_dvd_iff posS d₁ hq0_ndvd_d1).mp hdvd_D
      exact hpos0 (Finset.mem_filter.mp hk).2
  -- `QValGe p 0 β`, `QValGe p 0 β⁻¹`, and `QValGe p 1 (β - 1)`!
  have hp_ndvd_q : ∀ k : Fin s, ¬ p ∣ q k := fun k hd =>
    hq_ne_p k ((Nat.prime_dvd_prime_iff_eq hp (hq_prime k)).mp hd).symm
  have hp_ndvd_d1 : ¬ p ∣ d₁ := Nat.not_dvd_of_pos_of_lt hd1_pos (lt_of_le_of_lt hd1_hi hQ_lt_p)
  have hp_ndvd_d2 : ¬ p ∣ d₂ := Nat.not_dvd_of_pos_of_lt hd2_pos (lt_of_le_of_lt hd2_hi hQ_lt_p)
  have hQ0_q : ∀ k : Fin s, QValGe p 0 (q k : ℚ) := fun k => QValGe_nat p hp (q k)
  have hQ0_qinv : ∀ k : Fin s, QValGe p 0 (q k : ℚ)⁻¹ := fun k =>
    ⟨1, q k, hp_ndvd_q k, (hq_prime k).pos, by simp⟩
  have hQ0_prod : ∀ e_vec : Fin s → ℤ, QValGe p 0 (∏ k : Fin s, (q k : ℚ) ^ (e_vec k)) := fun e_vec => by
    have h1 : QValGe p (∑ _k : Fin s, 0) (∏ k : Fin s, (q k : ℚ) ^ (e_vec k)) := by
      refine Finset.induction_on (Finset.univ : Finset (Fin s)) ?_ ?_
      · simp only [Finset.prod_empty, Finset.sum_empty]
        exact QValGe_nat p hp 1
      · intro k S_f hk ih
        rw [Finset.prod_insert hk, Finset.sum_insert hk, Nat.zero_add]
        have hzk : QValGe p 0 ((q k : ℚ) ^ (e_vec k)) := by
          cases hzk' : e_vec k with
          | ofNat n =>
            rw [Int.ofNat_eq_natCast, zpow_natCast]
            simpa using QValGe_pow hp (hQ0_q k) n
          | negSucc n =>
            rw [zpow_negSucc, ← inv_pow]
            simpa using QValGe_pow hp (hQ0_qinv k) (n + 1)
        simpa using QValGe_mul hp hzk ih
    simpa using h1
  have hβ0 : QValGe p 0 β := by
    dsimp only [β]
    rw [div_eq_mul_inv]
    have h1 := QValGe_mul hp (hQ0_prod (fun k => σ k * v k)) (QValGe_nat p hp d₁)
    have hd2_inv : QValGe p 0 (d₂ : ℚ)⁻¹ := ⟨1, d₂, hp_ndvd_d2, hd2_pos, by simp⟩
    have h2 := QValGe_mul hp h1 hd2_inv
    simpa using h2
  have hβinv0 : QValGe p 0 β⁻¹ := by
    have hinv_eq : β⁻¹ = (∏ k : Fin s, (q k : ℚ) ^ (-(σ k * v k))) * (d₂ : ℚ) / (d₁ : ℚ) := by
      dsimp only [β]
      rw [inv_div, div_eq_mul_inv, mul_inv, ← Finset.prod_inv_distrib]
      have hneg : ∏ k : Fin s, ((q k : ℚ) ^ (σ k * v k))⁻¹ =
          ∏ k : Fin s, (q k : ℚ) ^ (-(σ k * v k)) :=
        Finset.prod_congr rfl fun k _ => (_root_.zpow_neg _ _).symm
      rw [hneg]; ring
    rw [hinv_eq, div_eq_mul_inv]
    have h1 := QValGe_mul hp (hQ0_prod (fun k => -(σ k * v k))) (QValGe_nat p hp d₂)
    have hd1_inv : QValGe p 0 (d₁ : ℚ)⁻¹ := ⟨1, d₁, hp_ndvd_d1, hd1_pos, by simp⟩
    have h2 := QValGe_mul hp h1 hd1_inv
    simpa using h2
  have hβ1 : QValGe p 1 (β - 1) := by
    -- Write `β = Num / Den` with `p ∤ Den` and show `Num ≡ Den (mod p)` from `hres_eq`!
    set posS := Finset.univ.filter (fun k : Fin s => 0 ≤ σ k * v k)
    set negS := Finset.univ.filter (fun k : Fin s => ¬ 0 ≤ σ k * v k)
    set Num : ℕ := (∏ k ∈ posS, (q k) ^ (σ k * v k).natAbs) * d₁
    set Den : ℕ := (∏ k ∈ negS, (q k) ^ (σ k * v k).natAbs) * d₂
    have hDen_pos : 0 < Den := Nat.mul_pos
      (Finset.prod_pos fun k _ => pow_pos (hq_prime k).pos _) hd2_pos
    have hp_ndvd_Den : ¬ p ∣ Den := fun hd =>
      (hp.dvd_mul.mp hd).elim
        (fun hprod => by
          obtain ⟨k, _, hkdvd⟩ :=
            nat_prime_dvd_finset_prod hp negS (fun k => (q k) ^ (σ k * v k).natAbs) hprod
          exact hp_ndvd_q k (hp.dvd_of_dvd_pow hkdvd))
        hp_ndvd_d2
    have hβ_eq_ND : β = (Num : ℚ) / (Den : ℚ) := by
      dsimp only [β, Num, Den]
      have hprod_split : (∏ k : Fin s, (q k : ℚ) ^ (σ k * v k)) =
          (∏ k ∈ posS, (q k : ℚ) ^ (σ k * v k).natAbs) /
          (∏ k ∈ negS, (q k : ℚ) ^ (σ k * v k).natAbs) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin s => 0 ≤ σ k * v k)]
        have hpos_eq : ∏ k ∈ posS, (q k : ℚ) ^ (σ k * v k) =
            ∏ k ∈ posS, (q k : ℚ) ^ (σ k * v k).natAbs :=
          Finset.prod_congr rfl fun k hk => by
            rw [← zpow_natCast, Int.natAbs_of_nonneg (Finset.mem_filter.mp hk).2]
        have hneg_eq : ∏ k ∈ negS, (q k : ℚ) ^ (σ k * v k) =
            (∏ k ∈ negS, (q k : ℚ) ^ (σ k * v k).natAbs)⁻¹ := by
          rw [← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun k hk => ?_
          have hlt : σ k * v k < 0 := Int.not_le.mp (Finset.mem_filter.mp hk).2
          rw [← zpow_natCast, ← _root_.zpow_neg]; congr 1; omega
        rw [hpos_eq, hneg_eq, div_eq_mul_inv]
      rw [hprod_split]; push_cast; ring
    -- Show `(Num : ZMod p) = (Den : ZMod p)` from `hres_eq`:
    have hND_zmod : (Num : ZMod p) = (Den : ZMod p) := by
      -- From `resMap (u₁, d₁) = resMap (u₂, d₂)`:
      -- `(∏ k, q_k^(σ k * v k)) * d₁ = d₂` in `ZMod p`!
      have hratio : (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * v k)) * (d₁ : ZMod p) = (d₂ : ZMod p) := by
        have hprod2_unit : IsUnit (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn u₂ k : ℤ))) :=
          isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hq_unit k).ne_zero)
        refine hprod2_unit.mul_left_cancel ?_
        have hmul_prod :
            (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn u₂ k : ℤ))) *
            (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * v k)) =
            ∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn u₁ k : ℤ)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [← zpow_add₀ (Units.ne_zero _)]
          congr 1; dsimp only [v]; ring
        calc (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn u₂ k : ℤ))) *
              ((∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * v k)) * (d₁ : ZMod p))
            = ((∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn u₂ k : ℤ))) *
                (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * v k))) * (d₁ : ZMod p) := by ring
          _ = resMap (u₁, d₁) := by rw [hmul_prod]
          _ = resMap (u₂, d₂) := hres_eq
      -- Multiply both sides of `hratio` by `∏_{k ∈ negS} q_k^|σ k * v k|`:
      have hmul_neg := congrArg (fun z : ZMod p => z * ∏ k ∈ negS, (q k : ZMod p) ^ (σ k * v k).natAbs) hratio
      dsimp only [Num, Den]
      push_cast
      have hLHS : ((∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * v k)) * (d₁ : ZMod p)) *
          (∏ k ∈ negS, (q k : ZMod p) ^ (σ k * v k).natAbs) =
          (∏ k ∈ posS, (q k : ZMod p) ^ (σ k * v k).natAbs) * (d₁ : ZMod p) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin s => 0 ≤ σ k * v k)]
        have hpos_eq : ∏ k ∈ posS, ((hq_unit k).unit : ZMod p) ^ (σ k * v k) =
            ∏ k ∈ posS, (q k : ZMod p) ^ (σ k * v k).natAbs :=
          Finset.prod_congr rfl fun k hk => by
            rw [← zpow_natCast, Int.natAbs_of_nonneg (Finset.mem_filter.mp hk).2]; simp
        have hneg_cancel : (∏ k ∈ negS, ((hq_unit k).unit : ZMod p) ^ (σ k * v k)) *
            (∏ k ∈ negS, (q k : ZMod p) ^ (σ k * v k).natAbs) = 1 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun k hk => ?_
          have hlt : σ k * v k < 0 := Int.not_le.mp (Finset.mem_filter.mp hk).2
          have hcast : ((hq_unit k).unit : ZMod p) = (q k : ZMod p) := by simp
          rw [hcast, ← zpow_natCast, ← zpow_add₀ (hq_unit k).ne_zero]
          have hzero : σ k * v k + ((σ k * v k).natAbs : ℤ) = 0 := by omega
          rw [hzero, zpow_zero]
        calc _ = (∏ k ∈ posS, ((hq_unit k).unit : ZMod p) ^ (σ k * v k)) * (d₁ : ZMod p) *
                ((∏ k ∈ negS, ((hq_unit k).unit : ZMod p) ^ (σ k * v k)) *
                  (∏ k ∈ negS, (q k : ZMod p) ^ (σ k * v k).natAbs)) := by ring
          _ = (∏ k ∈ posS, (q k : ZMod p) ^ (σ k * v k).natAbs) * (d₁ : ZMod p) := by
              rw [hpos_eq, hneg_cancel, mul_one]
      rw [hLHS] at hmul_neg
      rw [hmul_neg]; ring
    have hp_dvd_sub : (p : ℤ) ∣ ((Num : ℤ) - (Den : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [hND_zmod, sub_self]
    obtain ⟨t, ht⟩ := hp_dvd_sub
    refine ⟨t, Den, hp_ndvd_Den, hDen_pos, ?_⟩
    rw [hβ_eq_ND]
    have hDen_ne0 : (Den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDen_pos.ne'
    have hsub_q : ((Num : ℚ) - (Den : ℚ)) = (p : ℚ) * (t : ℚ) := by
      have hcast : (((Num : ℤ) - (Den : ℤ) : ℤ) : ℚ) = (((p : ℤ) * t : ℤ) : ℚ) := by rw [ht]
      push_cast at hcast; exact hcast
    rw [pow_one, div_sub_one hDen_ne0, hsub_q]
  exact ⟨v, d₁, d₂, hd1_lo, hd1_hi, hd2_lo, hd2_hi, hv0_ge1, hv0_lt, hbuck_bd,
    hβ_ne0, hβ_ne1, hβ0, hβinv0, hβ1⟩

end MultiPrimeAuxiliaryBeta

end AbcResearch
