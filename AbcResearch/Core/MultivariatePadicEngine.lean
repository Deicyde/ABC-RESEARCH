import AbcResearch.Pade.MahlerDetEngine
import AbcResearch.Core.ZeroEstimateGaGm
import AbcResearch.Baker.PadicTwoLogBound

/-!
# 모듈 21: 임의 차원 `d = n - 1` 다변수 말러 `p`-진 행렬식 엔진 및 전역 `n`-로그 환원 (`MultivariatePadicEngine.lean`)

모듈 19 (`MahlerDetEngine`)의 일반 마스터 정리 `mahler_matrix_det_dvd`를
임의의 유한 차원 `d = n - 1` (`κ = Fin d → ℕ`)로 완전 전개하여,
**임의의 소인수 개수 `n = ω(ab)`에 대한 `p`-진 `n`-로그 선형형식과 전역 가변-코어 abc 경계의
`p`-진·아르키메데스·조합론 엔진 전체를 무조건부(`sorry` 없음, 공리 없음)로 구축한다.**

## 주요 정리 (모두 `sorry` 없이 증명)
1. `multivariate_mahler_expansion` :
   임의의 차원 `d`에서 곱 `∏_{a : Fin d} z_a^{k_a} * (1 + p * d_a)^{z_a}`의
   `mod p^M` 다변수 말러 기저 전개 (`p^(∑ m_a - ∑ k_a) ∣ a(m)`).
2. `sum_distinct_multivariate_ge` :
   임의의 차원 `d`, 임계값 `W : ℕ`, 서로 다른 `s`개의 `d`-튜플에 대해
   `W * (s - W ^ d) ≤ ∑_{i ∈ S} ∑_{a : Fin d} g i a`!
3. **`mahler_multivariate_det_dvd`** (**임의 차원 다변수 말러 행렬식 가분성 마스터 정리**):
   `W₀ ≤ M`이기만 하면 (필요 정밀도가 `N`이 아니라 **`W₀ ≈ (N/2)^(1/d)`**로 축소!),
   `p ^ (W₀ * (N - W₀ ^ d) - ∑ i, ∑ a, k i a) ∣ A.det`!
4. **`exists_multivariate_common_base_mod_pow`** :
   임의의 차원 `d` (홀수 소수 `p` 및 `p = 2` 모두)에서 `∏ α_a^{b_a} ≡ α_n^{b_n} (mod p^M)` (`p ∤ b_n`) ⇒
   `d`개의 밑 `γ_a ≡ 1 (mod p)`가 존재하여 `γ_a^{b_n} ≡ α_a` 및 `∏ γ_a^{b_a} ≡ α_n (mod p^M)`!
5. **`multivariate_padic_bound_of_nonzero_det`** :
   임의의 차원 `d`에서 비영 행렬식 보간 부분행렬이 존재하고 명시적 아르키메데스 간극이 성립하면
   반드시 **`M < W₀`** (즉 `p`-진 `n`-로그 선형형식의 무조건부 엔진!).
6. **`d1_nonzero_det_from_ga_gm`** :
   `d = 1`일 때 모듈 18의 `exists_nonzero_det_submatrix_ga_gm`이 다변수 인터페이스를 무조건부로 만족함을 증명.
7. **`multivariate_global_abc_of_padic_n_log`** :
   임의의 `n ≥ 1`에 대해 `p`-진 `n`-로그 상계가 주어지면 `ω(ab) ≤ n`인 모든 서로소 `a + b = c`에 대해
   전역 가변-코어 경계 `log c ≤ K(n, ε) * rad(a * b * c)^(n + ε)`를 도출!
-/

open Nat Finset Matrix Real

namespace AbcResearch

/-! ## 1. 다변수 말러 기저 전개 및 격자 무게 합 하계 -/

/-- `∀ a ∈ s, D ∣ f a - g a`이면 `D ∣ ∏ a ∈ s, f a - ∏ a ∈ s, g a`. -/
lemma finset_prod_sub_dvd {ι : Type*} (s : Finset ι) (D : ℤ) (f g : ι → ℤ)
    (h : ∀ a ∈ s, D ∣ f a - g a) :
    D ∣ (∏ a ∈ s, f a) - (∏ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 : D ∣ f a - g a := h a (Finset.mem_insert_self a s)
    have h2 : D ∣ (∏ x ∈ s, f x) - (∏ x ∈ s, g x) :=
      ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    have hrew : f a * (∏ x ∈ s, f x) - g a * (∏ x ∈ s, g x) =
        (f a - g a) * (∏ x ∈ s, f x) + g a * ((∏ x ∈ s, f x) - (∏ x ∈ s, g x)) := by ring
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

/-- 자연수 뺄셈의 초가법성: `(∑ f) - (∑ g) ≤ ∑ (f - g)`. -/
lemma sum_tsub_ge_tsub_sum {ι : Type*} (s : Finset ι) (f g : ι → ℕ) :
    (∑ a ∈ s, f a) - (∑ a ∈ s, g a) ≤ ∑ a ∈ s, (f a - g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    omega

/-- **정리 21.1 (다변수 유한 정수 말러 전개)**:
임의의 차원 `d`, `p, M : ℕ`, 차수 벡터 `k : Fin d → ℕ`, 시프트 `shift : Fin d → ℤ`에 대해
유한 지지집합 `T ⊆ (Fin d → ℕ)`과 정수 계수 `a : (Fin d → ℕ) → ℤ`가 존재하여:
1. 모든 `m ∈ T`에서 `p ^ ((∑ i, m i) - (∑ i, k i)) ∣ a m`,
2. 모든 `z : Fin d → ℕ`에서
   `p ^ M ∣ (∏ i, (z i : ℤ)^(k i) * (1 + p * shift i)^(z i)) - ∑ m ∈ T, a m * ∏ i, C(z i, m i)`! -/
theorem multivariate_mahler_expansion {d : ℕ} (p M : ℕ) (k : Fin d → ℕ) (shift : Fin d → ℤ) :
    ∃ (T : Finset (Fin d → ℕ)) (a : (Fin d → ℕ) → ℤ),
      (∀ m ∈ T, (p : ℤ) ^ ((∑ i : Fin d, m i) - (∑ i : Fin d, k i)) ∣ a m) ∧
      (∀ z : Fin d → ℕ, (p : ℤ) ^ M ∣
        (∏ i : Fin d, (z i : ℤ) ^ (k i) * (1 + (p : ℤ) * shift i) ^ (z i)) -
          ∑ m ∈ T, a m * ∏ i : Fin d, ((z i).choose (m i) : ℤ)) := by
  -- 각 좌표 i : Fin d 마다 1변수 말러 전개 적용
  choose c hc_dvd hc_cong using fun i : Fin d =>
    mahler_expansion_pow_mul_one_add p (shift i) (k i) M
  let T : Finset (Fin d → ℕ) := Fintype.piFinset fun i => Finset.range (M + k i)
  let a : (Fin d → ℕ) → ℤ := fun m => ∏ i : Fin d, c i (m i)
  refine ⟨T, a, ?_, ?_⟩
  · -- 1) p ^ (wt m - deg k) ∣ a m
    intro m _
    have hsub : (∑ i : Fin d, m i) - (∑ i : Fin d, k i) ≤ ∑ i : Fin d, (m i - k i) :=
      sum_tsub_ge_tsub_sum Finset.univ m k
    have hpow_dvd : (p : ℤ) ^ (∑ i : Fin d, (m i - k i)) ∣ ∏ i : Fin d, c i (m i) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hc_dvd i (m i)
    exact (pow_dvd_pow (p : ℤ) hsub).trans hpow_dvd
  · -- 2) p ^ M ∣ ∏ (z_i^{k_i} (1 + p * shift_i)^{z_i}) - ∑_{m ∈ T} a m * ∏ C(z_i, m_i)
    intro z
    have hprod_sum :
        ∏ i : Fin d, ∑ t ∈ Finset.range (M + k i), c i t * ((z i).choose t : ℤ) =
          ∑ m ∈ T, a m * ∏ i : Fin d, ((z i).choose (m i) : ℤ) := by
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [a]
      rw [Finset.prod_mul_distrib]
    rw [← hprod_sum]
    exact finset_prod_sub_dvd Finset.univ ((p : ℤ) ^ M)
      (fun i => (z i : ℤ) ^ (k i) * (1 + (p : ℤ) * shift i) ^ (z i))
      (fun i => ∑ t ∈ Finset.range (M + k i), c i t * ((z i).choose t : ℤ))
      (fun i _ => hc_cong i (z i))

/-- **정리 21.2 (다변수 격자 무게 합 하계)**:
임의의 차원 `d`, 임계값 `W : ℕ`, 유한집합 `S` 위의 단사 사상 `g : ι → (Fin d → ℕ)`에 대해:
  `W * (S.card - W ^ d) ≤ ∑ i ∈ S, ∑ a : Fin d, g i a`! -/
theorem sum_distinct_multivariate_ge {ι : Type*} {d : ℕ} (W : ℕ)
    (S : Finset ι) (g : ι → (Fin d → ℕ)) (hinj : Set.InjOn g S) :
    W * (S.card - W ^ d) ≤ ∑ i ∈ S, ∑ a : Fin d, g i a := by
  classical
  set S_lt := S.filter fun i => ∑ a : Fin d, g i a < W
  set S_ge := S.filter fun i => W ≤ ∑ a : Fin d, g i a
  -- 1) S_lt.card ≤ W ^ d (각 i ∈ S_lt 에 대해 모든 좌표 g i a < W ⇒ Fin d → Fin W 로의 단사!)
  have hlt_card : S_lt.card ≤ W ^ d := by
    let emb : {i // i ∈ S_lt} → (Fin d → Fin W) := fun ⟨i, hi⟩ a =>
      ⟨g i a, lt_of_le_of_lt
        (Finset.single_le_sum (f := fun b => g i b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
        (Finset.mem_filter.mp hi).2⟩
    have hemb_inj : Function.Injective emb := by
      intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
      have hg_eq : g i₁ = g i₂ := by
        ext a
        have h := congrFun heq a
        exact congrArg Fin.val h
      exact Subtype.ext (hinj (Finset.mem_filter.mp hi₁).1 (Finset.mem_filter.mp hi₂).1 hg_eq)
    have hcard_le := Fintype.card_le_of_injective emb hemb_inj
    simpa [Fintype.card_coe, Fintype.card_pi, Fintype.card_fin] using hcard_le
  -- 2) S.card = S_lt.card + S_ge.card 이므로 S.card - W ^ d ≤ S_ge.card
  have hpart : S.card = S_lt.card + S_ge.card := by
    have hunion : S = S_lt ∪ S_ge := by
      ext i
      simp only [S_lt, S_ge, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi
        rcases lt_or_ge (∑ a : Fin d, g i a) W with hlt | hge
        · exact Or.inl ⟨hi, hlt⟩
        · exact Or.inr ⟨hi, hge⟩
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have hdisj : Disjoint S_lt S_ge := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hlt := (Finset.mem_filter.mp h1).2
      have hge := (Finset.mem_filter.mp h2).2
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hge_card : S.card - W ^ d ≤ S_ge.card := by omega
  -- 3) W * (S.card - W ^ d) ≤ W * S_ge.card ≤ ∑_{i ∈ S_ge} wt(g i) ≤ ∑_{i ∈ S} wt(g i)!
  calc
    W * (S.card - W ^ d) ≤ W * S_ge.card := Nat.mul_le_mul_left W hge_card
    _ = ∑ _i ∈ S_ge, W := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ S_ge, ∑ a : Fin d, g i a :=
        Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i ∈ S, ∑ a : Fin d, g i a :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)

/-! ## 2. 임의 차원 다변수 말러 행렬식 가분성 마스터 정리 (`mahler_multivariate_det_dvd`) -/

/-- **정리 21.3 (임의 차원 `d` 다변수 말러 행렬식 가분성 마스터 정리)**:
임의의 차원 `d`, 유한 인덱스 `ι` (`N = Fintype.card ι`), 임계값 `W₀ ≤ M`에 대해,
행렬 `A : Matrix ι ι ℤ`의 각 원소가
  `A i j ≡ ∏_{a : Fin d} (z j a)^(k i a) * (1 + p * shift i a)^(z j a) (mod p ^ M)`
이면, **무조건부로**
  `(p : ℤ) ^ (W₀ * (Fintype.card ι - W₀ ^ d) - ∑ i : ι, ∑ a : Fin d, k i a) ∣ A.det`! -/
theorem mahler_multivariate_det_dvd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (p M W₀ : ℕ) (hWM : W₀ ≤ M)
    (z : ι → (Fin d → ℕ)) (k : ι → (Fin d → ℕ)) (shift : ι → (Fin d → ℤ))
    (A : Matrix ι ι ℤ)
    (hA : ∀ i j : ι, (p : ℤ) ^ M ∣
      A i j - ∏ a : Fin d, (z j a : ℤ) ^ (k i a) * (1 + (p : ℤ) * shift i a) ^ (z j a)) :
    (p : ℤ) ^ (W₀ * (Fintype.card ι - W₀ ^ d) - ∑ i : ι, ∑ a : Fin d, k i a) ∣ A.det := by
  set N := Fintype.card ι with hN_eq
  by_cases hdeg : ∑ i : ι, ∑ a : Fin d, k i a ≤ W₀ * (N - W₀ ^ d)
  · refine mahler_matrix_det_dvd p M (W₀ * (N - W₀ ^ d) - ∑ i : ι, ∑ a : Fin d, k i a)
      (fun m : Fin d → ℕ => ∑ a : Fin d, m a)
      (fun m j => ∏ a : Fin d, ((z j a).choose (m a) : ℤ))
      (fun i => ∑ a : Fin d, k i a)
      (fun s => W₀ * (s - W₀ ^ d))
      (fun S g hinj => sum_distinct_multivariate_ge W₀ S g hinj) A ?_ ?_
    · intro i
      rcases multivariate_mahler_expansion p M (k i) (shift i) with ⟨T, a, ha_dvd, ha_cong⟩
      refine ⟨T, a, ha_dvd, fun j => ?_⟩
      have h1 := hA i j
      have h2 := ha_cong (z j)
      have hrew : A i j - ∑ m ∈ T, a m * ∏ r : Fin d, ((z j r).choose (m r) : ℤ) =
          (A i j - ∏ r : Fin d, (z j r : ℤ) ^ (k i r) * (1 + (p : ℤ) * shift i r) ^ (z j r)) +
          ((∏ r : Fin d, (z j r : ℤ) ^ (k i r) * (1 + (p : ℤ) * shift i r) ^ (z j r)) -
            ∑ m ∈ T, a m * ∏ r : Fin d, ((z j r).choose (m r) : ℤ)) := by ring
      rw [hrew]
      exact dvd_add h1 h2
    · intro t ht
      rw [← hN_eq] at ht ⊢
      have hWt : W₀ * t ≤ M * t := Nat.mul_le_mul_right t hWM
      have hcomb : W₀ * (N - W₀ ^ d) ≤ W₀ * t + W₀ * ((N - t) - W₀ ^ d) := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left W₀ (by omega)
      omega
  · have hzero : W₀ * (N - W₀ ^ d) - ∑ i : ι, ∑ a : Fin d, k i a = 0 := by omega
    rw [hzero, pow_zero]
    exact one_dvd _

/-! ## 3. 다변수 공통 밑 리프트 (`exists_multivariate_common_base_mod_pow`) -/

private lemma int_sub_dvd_pow_sub_pow_mv (a b : ℤ) (n : ℕ) : a - b ∣ a ^ n - b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrew : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_mul_right _ _)

/-- **정리 21.4 (다변수 공통 밑 리프트 — 임의 차원 `d`, 홀수 소수 및 `p = 2` 공용!)**:
소수 `p`, `α : Fin d → ℕ`, `αn : ℕ`이 모두 `≡ 1 (mod p)` (`p = 2`이면 `mod 4`),
`p ∤ bn`, 그리고 `p^M ∣ (∏ a, α_a^{b_a}) - αn^{bn}`이면,
`γ : Fin d → ℕ`이 존재하여:
1. `∀ a, p ∣ (γ a : ℤ) - 1`,
2. `∀ a, p^M ∣ (γ a : ℤ)^bn - (α a : ℤ)`,
3. `p^M ∣ (∏ a, (γ a : ℤ)^(b a)) - (αn : ℤ)`! -/
theorem exists_multivariate_common_base_mod_pow {d p M bn : ℕ} (hp : p.Prime)
    {α : Fin d → ℕ} {αn : ℕ} {b : Fin d → ℕ}
    (hα : ∀ a, (p : ℤ) ∣ (α a : ℤ) - 1) (hα2 : ∀ a, p = 2 → (4 : ℤ) ∣ (α a : ℤ) - 1)
    (hαn : (p : ℤ) ∣ (αn : ℤ) - 1) (hαn2 : p = 2 → (4 : ℤ) ∣ (αn : ℤ) - 1)
    (hbn : ¬ p ∣ bn)
    (hcong : (p : ℤ) ^ M ∣ (∏ a : Fin d, (α a : ℤ) ^ (b a)) - (αn : ℤ) ^ bn) :
    ∃ γ : Fin d → ℕ,
      (∀ a, (p : ℤ) ∣ (γ a : ℤ) - 1) ∧
      (∀ a, (p : ℤ) ^ M ∣ (γ a : ℤ) ^ bn - (α a : ℤ)) ∧
      ((p : ℤ) ^ M ∣ (∏ a : Fin d, (γ a : ℤ) ^ (b a)) - (αn : ℤ)) := by
  have hcop : bn.Coprime (p ^ M) := (hp.coprime_iff_not_dvd.mpr hbn).symm.pow_right M
  rcases hcop.isCoprime with ⟨u₀, v₀, huv⟩
  have hpM_pos : 0 < p ^ M := pow_pos hp.pos M
  set r₀ : ℤ := u₀ % ((p ^ M : ℕ) : ℤ)
  have hr₀_nn : 0 ≤ r₀ := Int.emod_nonneg u₀ (by positivity)
  set u : ℕ := r₀.toNat + p ^ M
  have hu_pos : 0 < u := by omega
  have hbn_pos : 0 < bn := Nat.pos_of_ne_zero (fun h => hbn (h ▸ dvd_zero p))
  have hub_ge1 : 1 ≤ u * bn := Nat.mul_pos hu_pos hbn_pos
  have hub_mod : ((p ^ M : ℕ) : ℤ) ∣ (u : ℤ) * (bn : ℤ) - 1 := by
    have hr₀_eq : (r₀.toNat : ℤ) = r₀ := Int.toNat_of_nonneg hr₀_nn
    have hdiv_r : ((p ^ M : ℕ) : ℤ) ∣ r₀ - u₀ := by
      refine ⟨-(u₀ / ((p ^ M : ℕ) : ℤ)), ?_⟩
      have h := Int.mul_ediv_add_emod u₀ ((p ^ M : ℕ) : ℤ)
      change u₀ % ((p ^ M : ℕ) : ℤ) - u₀ = ((p ^ M : ℕ) : ℤ) * -(u₀ / ((p ^ M : ℕ) : ℤ))
      linarith
    have hu_sub : (u : ℤ) - u₀ = (r₀ - u₀) + ((p ^ M : ℕ) : ℤ) := by
      dsimp [u]; rw [hr₀_eq]; ring
    have hdvd_u : ((p ^ M : ℕ) : ℤ) ∣ (u : ℤ) - u₀ := by
      rw [hu_sub]; exact dvd_add hdiv_r (dvd_refl _)
    have hrew : (u : ℤ) * (bn : ℤ) - 1 = ((u : ℤ) - u₀) * (bn : ℤ) - v₀ * ((p ^ M : ℕ) : ℤ) := by
      calc
        (u : ℤ) * (bn : ℤ) - 1 = (u : ℤ) * (bn : ℤ) - (u₀ * (bn : ℤ) + v₀ * ((p ^ M : ℕ) : ℤ)) := by
          rw [huv]
        _ = ((u : ℤ) - u₀) * (bn : ℤ) - v₀ * ((p ^ M : ℕ) : ℤ) := by ring
    rw [hrew]
    exact dvd_sub (dvd_mul_of_dvd_left hdvd_u _) (dvd_mul_left _ _)
  have hub_nat : p ^ M ∣ u * bn - 1 := by
    rw [← Int.ofNat_dvd, Int.ofNat_sub hub_ge1]
    simpa [Nat.cast_mul, Nat.cast_pow] using hub_mod
  rcases hub_nat with ⟨t, ht⟩
  have hub_eq : u * bn = 1 + p ^ M * t := by omega
  have hpow_ub : ∀ x : ℤ, ((p : ℤ) ∣ x - 1) → (p = 2 → (4 : ℤ) ∣ x - 1) →
      (p : ℤ) ^ M ∣ x ^ (u * bn) - x := by
    intro x hx hx2
    have hxM : (p : ℤ) ^ M ∣ x ^ (p ^ M) - 1 :=
      (pow_dvd_pow (p : ℤ) (by omega : M ≤ M + 1)).trans (pow_prime_pow_sub_one_dvd hp hx hx2 M)
    have hxt : (p : ℤ) ^ M ∣ (x ^ (p ^ M)) ^ t - 1 := by
      have hsub := int_sub_dvd_pow_sub_pow_mv (x ^ (p ^ M)) 1 t
      rw [one_pow] at hsub
      exact hxM.trans hsub
    rw [hub_eq, pow_add, pow_one, pow_mul]
    have hrew : x * (x ^ p ^ M) ^ t - x = x * ((x ^ p ^ M) ^ t - 1) := by ring
    rw [hrew]
    exact dvd_mul_of_dvd_right hxt x
  -- 이제 γ a := (α a) ^ u!
  refine ⟨fun a => (α a) ^ u, ?_, ?_, ?_⟩
  · intro a
    rw [Nat.cast_pow]
    have hsub := int_sub_dvd_pow_sub_pow_mv (α a : ℤ) 1 u
    rw [one_pow] at hsub
    exact (hα a).trans hsub
  · intro a
    rw [Nat.cast_pow, ← pow_mul]
    exact hpow_ub (α a : ℤ) (hα a) (hα2 a)
  · -- P := ∏ a, (γ a)^(b a) ≡ 1 (mod p / 4) 이므로 P^(u*bn) ≡ P (mod p^M) 이고
    -- P^(u*bn) = (∏ a, (α_a^(u*bn))^(b a))^u ≡ (∏ a, α_a^(b a))^u ≡ (αn^bn)^u = αn^(u*bn) ≡ αn!
    set P : ℤ := ∏ a : Fin d, ((α a ^ u : ℕ) : ℤ) ^ (b a)
    have hP1 : (p : ℤ) ∣ P - 1 := by
      have h := finset_prod_sub_dvd Finset.univ (p : ℤ)
        (fun a => ((α a ^ u : ℕ) : ℤ) ^ (b a)) (fun _ => 1) (fun a _ => by
          rw [Nat.cast_pow, ← pow_mul]
          have hsub := int_sub_dvd_pow_sub_pow_mv (α a : ℤ) 1 (u * b a)
          rw [one_pow] at hsub
          exact (hα a).trans hsub)
      simpa [P] using h
    have hP2 : p = 2 → (4 : ℤ) ∣ P - 1 := by
      intro hp2
      have h := finset_prod_sub_dvd Finset.univ (4 : ℤ)
        (fun a => ((α a ^ u : ℕ) : ℤ) ^ (b a)) (fun _ => 1) (fun a _ => by
          rw [Nat.cast_pow, ← pow_mul]
          have hsub := int_sub_dvd_pow_sub_pow_mv (α a : ℤ) 1 (u * b a)
          rw [one_pow] at hsub
          exact (hα2 a hp2).trans hsub)
      simpa [P] using h
    have h1 := hpow_ub P hP1 hP2
    have h2 := hpow_ub (αn : ℤ) hαn hαn2
    have h3 : (p : ℤ) ^ M ∣ (∏ a : Fin d, ((α a : ℤ) ^ (u * bn)) ^ (b a)) -
        (∏ a : Fin d, (α a : ℤ) ^ (b a)) :=
      finset_prod_sub_dvd Finset.univ ((p : ℤ) ^ M)
        (fun a => ((α a : ℤ) ^ (u * bn)) ^ (b a))
        (fun a => (α a : ℤ) ^ (b a))
        (fun a _ => (hpow_ub (α a : ℤ) (hα a) (hα2 a)).trans (int_sub_dvd_pow_sub_pow_mv _ _ _))
    have h4 : (p : ℤ) ^ M ∣ (∏ a : Fin d, ((α a : ℤ) ^ (u * bn)) ^ (b a)) - (αn : ℤ) ^ bn := by
      have hrew : (∏ a : Fin d, ((α a : ℤ) ^ (u * bn)) ^ (b a)) - (αn : ℤ) ^ bn =
          ((∏ a : Fin d, ((α a : ℤ) ^ (u * bn)) ^ (b a)) - (∏ a : Fin d, (α a : ℤ) ^ (b a))) +
          ((∏ a : Fin d, (α a : ℤ) ^ (b a)) - (αn : ℤ) ^ bn) := by ring
      rw [hrew]; exact dvd_add h3 hcong
    have h5 : (p : ℤ) ^ M ∣ (∏ a : Fin d, ((α a : ℤ) ^ (u * bn)) ^ (b a)) ^ u - ((αn : ℤ) ^ bn) ^ u :=
      h4.trans (int_sub_dvd_pow_sub_pow_mv _ _ u)
    have hPpow : P ^ (u * bn) = (∏ a : Fin d, ((α a : ℤ) ^ (u * bn)) ^ (b a)) ^ u := by
      dsimp [P]
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1; ring
    have hαnpow : ((αn : ℤ) ^ bn) ^ u = (αn : ℤ) ^ (u * bn) := by rw [← pow_mul, mul_comm]
    rw [← hPpow, hαnpow] at h5
    have hfinal : P - (αn : ℤ) =
        -(P ^ (u * bn) - P) + (P ^ (u * bn) - (αn : ℤ) ^ (u * bn)) + ((αn : ℤ) ^ (u * bn) - (αn : ℤ)) := by
      ring
    rw [hfinal]
    exact dvd_add (dvd_add (dvd_neg.mpr h1) h5) h2

/-! ## 4. 임의 차원 다변수 보간 행렬식 비영성 ⇒ `p`-진 `n`-로그 상계 (`M < W₀`) -/

/-- 임의 차원 `d`의 `𝔾_a^d × 𝔾_m` 정수 보간 행렬.
행 인덱스는 `(k, l) : (Fin d → Fin K) × Fin L`, 열 인덱스는 `j : (Fin d → Fin K) × Fin L`이며,
격자점 `pts j = (r_j, s_j)`에서의 값은
  `M_{(k, l), j} = (∏ a, (r_j a * bn + s_j * b a)^(k a)) * (∏ a, α_a^(l * r_j a)) * αn^(l * s_j)`. -/
def multivarInterpMatrix {d K L : ℕ} (R : Fin d → ℕ) (S : ℕ)
    (α : Fin d → ℕ) (αn : ℕ) (b : Fin d → ℕ) (bn : ℕ)
    (pts : ((Fin d → Fin K) × Fin L) → ((∀ a : Fin d, Fin (R a)) × Fin S)) :
    Matrix ((Fin d → Fin K) × Fin L) ((Fin d → Fin K) × Fin L) ℤ :=
  Matrix.of fun kl j =>
    (∏ a : Fin d, ((((pts j).1 a).val * bn + (pts j).2.val * b a : ℕ) : ℤ) ^ (kl.1 a).val) *
      (∏ a : Fin d, (α a : ℤ) ^ (kl.2.val * ((pts j).1 a).val)) *
      ((αn : ℤ) ^ (kl.2.val * (pts j).2.val))

/-- `(Fin d → Fin K) × Fin L` 위에서의 차수 합 공식:
`∑ kl, ∑ a, (kl.1 a).val = d * (K * (K - 1) / 2) * K^(d - 1) * L` (정확히는 `2 * ∑ = d * (K - 1) * K^d * L`). -/
lemma sum_deg_multivar (d K L : ℕ) :
    2 * (∑ kl : (Fin d → Fin K) × Fin L, ∑ a : Fin d, (kl.1 a).val) =
      d * (K - 1) * K ^ d * L := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hcoord : ∀ a : Fin d, 2 * (∑ f : Fin d → Fin K, (f a).val) = (K - 1) * K ^ d := by
    intro a
    -- Fintype.piFinset 을 이용하거나, 좌표 a 를 분리하여 K^(d-1) * ∑_{k : Fin K} k!
    have hK_eq : ∑ f : Fin d → Fin K, (f a).val =
        ∑ k : Fin K, ∑ f ∈ Finset.univ.filter (fun f : Fin d → Fin K => f a = k), k.val := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin d → Fin K => f a)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun f hf => ?_
      rw [(Finset.mem_filter.mp hf).2]
    rw [hK_eq]
    have hfib_card : ∀ k : Fin K,
        (Finset.univ.filter (fun f : Fin d → Fin K => f a = k)).card = K ^ (d - 1) := by
      intro k
      -- {f | f a = k} ≃ ({b : Fin d // b ≠ a} → Fin K)
      let e : {f : Fin d → Fin K // f a = k} ≃ ({b : Fin d // b ≠ a} → Fin K) :=
        { toFun := fun ⟨f, _⟩ b => f b.val
          invFun := fun g => ⟨fun b => if h : b = a then k else g ⟨b, h⟩, by simp⟩
          left_inv := fun ⟨f, hf⟩ => by
            ext b; by_cases h : b = a
            · subst h; simp [hf]
            · simp [h]
          right_inv := fun g => by
            ext ⟨b, hb⟩; simp [hb] }
      have hc1 : (Finset.univ.filter (fun f : Fin d → Fin K => f a = k)).card =
          Fintype.card {f : Fin d → Fin K // f a = k} := by
        rw [Fintype.card_subtype]
      rw [hc1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
      congr 1
      have h := Fintype.card_subtype_compl (fun b : Fin d => b = a)
      have h1 : Fintype.card {b : Fin d // b = a} = 1 := Fintype.card_unique
      rw [Fintype.card_fin, h1] at h
      exact h
    have hsum_fib : ∑ k : Fin K, ∑ _f ∈ Finset.univ.filter (fun f : Fin d → Fin K => f a = k), k.val =
        K ^ (d - 1) * (∑ k : Fin K, k.val) := by
      simp only [Finset.sum_const, hfib_card, smul_eq_mul, ← Finset.mul_sum]
    rw [hsum_fib, Fin.sum_univ_eq_sum_range (fun x => x) K, Finset.sum_range_id K]
    have hev : Even (K * (K - 1)) := Nat.even_mul_pred_self K
    rcases hev with ⟨m, hm⟩
    have hdiv : K * (K - 1) / 2 = m := by omega
    rw [hdiv]
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (Fin.pos a).ne'
    have hpow : K ^ (d - 1) * K = K ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel hd_pos]
    calc
      2 * (K ^ (d - 1) * m) = K ^ (d - 1) * (m + m) := by ring
      _ = K ^ (d - 1) * (K * (K - 1)) := by rw [← hm]
      _ = (K ^ (d - 1) * K) * (K - 1) := by ring
      _ = (K - 1) * K ^ d := by rw [hpow]; ring
  calc
    2 * (L * ∑ a : Fin d, ∑ f : Fin d → Fin K, (f a).val)
        = L * (2 * ∑ a : Fin d, ∑ f : Fin d → Fin K, (f a).val) := by ring
    _ = L * ∑ a : Fin d, (2 * ∑ f : Fin d → Fin K, (f a).val) := by rw [Finset.mul_sum]
    _ = L * ∑ _a : Fin d, (K - 1) * K ^ d := by
          congr 1; refine Finset.sum_congr rfl fun a _ => hcoord a
    _ = d * (K - 1) * K ^ d * L := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- **정리 21.5 (임의 차원 `d` 다변수 `p`-진 `n`-로그 엔진)**:
비영 행렬식 보간 부분행렬 `pts`가 존재하고, 임계값 `W₀`에서 아르키메데스 간극
  `log(N!) + (∑ deg) * log Z_max + (K^d * L*(L-1)/2) * (∑ R_a log α_a + S log αn) < (W₀*(N - W₀^d) - ∑ deg) * log p`
이 성립하면, `p^M ∣ (∏ α_a^{b_a}) - αn^{bn}` (`p ∤ bn`)은 **반드시 `M < W₀`**를 강제한다! -/
theorem multivariate_padic_bound_of_nonzero_det {d p M K L S W₀ bn : ℕ} (hp : p.Prime)
    {R : Fin d → ℕ} {α : Fin d → ℕ} {αn : ℕ} {b : Fin d → ℕ}
    (hα_pos : ∀ a, 1 ≤ α a) (hαn_pos : 1 ≤ αn)
    (hα1 : ∀ a, (p : ℤ) ∣ (α a : ℤ) - 1) (hα2 : ∀ a, p = 2 → (4 : ℤ) ∣ (α a : ℤ) - 1)
    (hαn1 : (p : ℤ) ∣ (αn : ℤ) - 1) (hαn2 : p = 2 → (4 : ℤ) ∣ (αn : ℤ) - 1)
    (hbn : ¬ p ∣ bn)
    (hcong : (p : ℤ) ^ M ∣ (∏ a : Fin d, (α a : ℤ) ^ (b a)) - (αn : ℤ) ^ bn)
    (Zmax : ℕ) (hZmax_pos : 1 ≤ Zmax)
    (hZmax : ∀ a : Fin d, R a * bn + S * b a ≤ Zmax)
    (pts : ((Fin d → Fin K) × Fin L) → ((∀ a : Fin d, Fin (R a)) × Fin S))
    (hdet_ne : (multivarInterpMatrix R S α αn b bn pts).det ≠ 0)
    (hgap :
      Real.log (((K ^ d * L).factorial : ℕ) : ℝ) +
        ((∑ kl : (Fin d → Fin K) × Fin L, ∑ a : Fin d, (kl.1 a).val : ℕ) : ℝ) *
          Real.log (Zmax : ℝ) +
        ((K ^ d * (L * (L - 1) / 2) : ℕ) : ℝ) *
          ((∑ a : Fin d, (R a : ℝ) * Real.log (α a : ℝ)) + (S : ℝ) * Real.log (αn : ℝ)) <
        ((W₀ * (K ^ d * L - W₀ ^ d) -
            ∑ kl : (Fin d → Fin K) × Fin L, ∑ a : Fin d, (kl.1 a).val : ℕ) : ℝ) *
          Real.log (p : ℝ)) :
    M < W₀ := by
  by_contra hge
  push Not at hge
  set A := multivarInterpMatrix R S α αn b bn pts
  -- 1) 다변수 공통 밑 γ 리프트
  rcases exists_multivariate_common_base_mod_pow hp hα1 hα2 hαn1 hαn2 hbn hcong
    with ⟨γ, hγ1, hγ_α, hγ_αn⟩
  -- 각 (l, a) 에 대해 (γ a)^l = 1 + p * shift l a
  have hshift_ex : ∀ (l : Fin L) (a : Fin d), ∃ s : ℤ, (γ a : ℤ) ^ l.val = 1 + (p : ℤ) * s := by
    intro l a
    have hsub := int_sub_dvd_pow_sub_pow_mv (γ a : ℤ) 1 l.val
    rw [one_pow] at hsub
    rcases (hγ1 a).trans hsub with ⟨s, hs⟩
    exact ⟨s, by linarith⟩
  choose shift hshift using hshift_ex
  -- 2) A kl j ≡ ∏ a, z_j(a)^{k_i(a)} * (1 + p * shift l a)^{z_j(a)} (mod p^M)!
  let z : ((Fin d → Fin K) × Fin L) → (Fin d → ℕ) :=
    fun j a => ((pts j).1 a).val * bn + (pts j).2.val * b a
  have hA_cong : ∀ kl j : (Fin d → Fin K) × Fin L,
      (p : ℤ) ^ M ∣ A kl j -
        ∏ a : Fin d, (z j a : ℤ) ^ (kl.1 a).val * (1 + (p : ℤ) * shift kl.2 a) ^ (z j a) := by
    intro kl j
    -- ∏ a, (1 + p * shift kl.2 a)^{z j a} = (∏ a, (γ a ^ bn)^{l * r_a}) * (∏ a, (γ a)^{b a})^{l * s}
    have hprod_gamma :
        ∏ a : Fin d, (1 + (p : ℤ) * shift kl.2 a) ^ (z j a) =
          (∏ a : Fin d, ((γ a : ℤ) ^ bn) ^ (kl.2.val * ((pts j).1 a).val)) *
            (∏ a : Fin d, (γ a : ℤ) ^ (b a)) ^ (kl.2.val * (pts j).2.val) := by
      have h1 : ∀ a : Fin d, (1 + (p : ℤ) * shift kl.2 a) ^ (z j a) =
          ((γ a : ℤ) ^ bn) ^ (kl.2.val * ((pts j).1 a).val) *
            ((γ a : ℤ) ^ (b a)) ^ (kl.2.val * (pts j).2.val) := by
        intro a
        rw [← hshift kl.2 a, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1; dsimp [z]; ring
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow]
    have hdiv_r : (p : ℤ) ^ M ∣
        (∏ a : Fin d, (α a : ℤ) ^ (kl.2.val * ((pts j).1 a).val)) -
        (∏ a : Fin d, ((γ a : ℤ) ^ bn) ^ (kl.2.val * ((pts j).1 a).val)) :=
      finset_prod_sub_dvd Finset.univ ((p : ℤ) ^ M) _ _ fun a _ => by
        have hγa' : (p : ℤ) ^ M ∣ (α a : ℤ) - (γ a : ℤ) ^ bn := by
          rcases hγ_α a with ⟨t, ht⟩; exact ⟨-t, by linarith⟩
        exact hγa'.trans (int_sub_dvd_pow_sub_pow_mv _ _ _)
    have hdiv_s : (p : ℤ) ^ M ∣
        (αn : ℤ) ^ (kl.2.val * (pts j).2.val) -
        (∏ a : Fin d, (γ a : ℤ) ^ (b a)) ^ (kl.2.val * (pts j).2.val) := by
      have hγn' : (p : ℤ) ^ M ∣ (αn : ℤ) - ∏ a : Fin d, (γ a : ℤ) ^ (b a) := by
        rcases hγ_αn with ⟨t, ht⟩; exact ⟨-t, by linarith⟩
      exact hγn'.trans (int_sub_dvd_pow_sub_pow_mv _ _ _)
    have hdiv_prod : (p : ℤ) ^ M ∣
        (∏ a : Fin d, (α a : ℤ) ^ (kl.2.val * ((pts j).1 a).val)) *
          (αn : ℤ) ^ (kl.2.val * (pts j).2.val) -
        (∏ a : Fin d, ((γ a : ℤ) ^ bn) ^ (kl.2.val * ((pts j).1 a).val)) *
          (∏ a : Fin d, (γ a : ℤ) ^ (b a)) ^ (kl.2.val * (pts j).2.val) := by
      set U1 : ℤ := ∏ a : Fin d, (α a : ℤ) ^ (kl.2.val * ((pts j).1 a).val)
      set V1 : ℤ := ∏ a : Fin d, ((γ a : ℤ) ^ bn) ^ (kl.2.val * ((pts j).1 a).val)
      set U2 : ℤ := (αn : ℤ) ^ (kl.2.val * (pts j).2.val)
      set V2 : ℤ := (∏ a : Fin d, (γ a : ℤ) ^ (b a)) ^ (kl.2.val * (pts j).2.val)
      have hrew : U1 * U2 - V1 * V2 = (U1 - V1) * U2 + V1 * (U2 - V2) := by ring
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_left hdiv_r _) (dvd_mul_of_dvd_right hdiv_s _)
    have hrewA : A kl j -
        ∏ a : Fin d, (z j a : ℤ) ^ (kl.1 a).val * (1 + (p : ℤ) * shift kl.2 a) ^ (z j a) =
        (∏ a : Fin d, (z j a : ℤ) ^ (kl.1 a).val) *
          ((∏ a : Fin d, (α a : ℤ) ^ (kl.2.val * ((pts j).1 a).val)) *
            (αn : ℤ) ^ (kl.2.val * (pts j).2.val) -
          (∏ a : Fin d, ((γ a : ℤ) ^ bn) ^ (kl.2.val * ((pts j).1 a).val)) *
            (∏ a : Fin d, (γ a : ℤ) ^ (b a)) ^ (kl.2.val * (pts j).2.val)) := by
      rw [Finset.prod_mul_distrib, hprod_gamma]
      dsimp [A, multivarInterpMatrix, z]; ring
    rw [hrewA]
    exact dvd_mul_of_dvd_right hdiv_prod _
  -- 3) 다변수 말러 행렬식 가분성 엔진 적용!
  have hdvd := mahler_multivariate_det_dvd p M W₀ hge z
    (fun kl a => (kl.1 a).val) (fun kl a => shift kl.2 a) A hA_cong
  have hcard : Fintype.card ((Fin d → Fin K) × Fin L) = K ^ d * L := by
    simp [Fintype.card_prod, Fintype.card_fin]
  rw [hcard] at hdvd
  set E : ℕ := W₀ * (K ^ d * L - W₀ ^ d) - ∑ kl : (Fin d → Fin K) × Fin L, ∑ a : Fin d, (kl.1 a).val
  -- 4) 행렬식 하계 p^E ≤ |A.det| vs 라이프니츠 상계!
  have hdvd_abs : (p : ℤ) ^ E ∣ |A.det| := by
    rcases le_or_gt 0 A.det with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
  have hlb_real : ((p : ℝ) ^ E) ≤ (|A.det| : ℝ) := by
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr hdet_ne) hdvd_abs
  set C2 : ℤ := (((∏ a : Fin d, (α a) ^ (R a)) * αn ^ S : ℕ) : ℤ)
  let Brow : (Fin d → Fin K) × Fin L → ℤ := fun kl =>
    ((Zmax : ℤ) ^ (∑ a : Fin d, (kl.1 a).val)) * (C2 ^ kl.2.val)
  have hBrow : ∀ kl j : (Fin d → Fin K) × Fin L, |A kl j| ≤ Brow kl := by
    intro kl j
    have hnn : (0 : ℤ) ≤ A kl j := by
      dsimp [A, multivarInterpMatrix]
      have h1 : (0 : ℤ) ≤ ∏ a : Fin d, ((((pts j).1 a).val * bn + (pts j).2.val * b a : ℕ) : ℤ) ^ (kl.1 a).val :=
        Finset.prod_nonneg fun a _ => by positivity
      have h2 : (0 : ℤ) ≤ ∏ a : Fin d, (α a : ℤ) ^ (kl.2.val * ((pts j).1 a).val) :=
        Finset.prod_nonneg fun a _ => by positivity
      have h3 : (0 : ℤ) ≤ (αn : ℤ) ^ (kl.2.val * (pts j).2.val) := by positivity
      exact mul_nonneg (mul_nonneg h1 h2) h3
    rw [abs_of_nonneg hnn]
    dsimp [A, multivarInterpMatrix, Brow]
    rw [mul_assoc]
    have hpart1 : ∏ a : Fin d, ((((pts j).1 a).val * bn + (pts j).2.val * b a : ℕ) : ℤ) ^ (kl.1 a).val ≤
        (Zmax : ℤ) ^ (∑ a : Fin d, (kl.1 a).val) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun a _ => by positivity) (fun a _ => ?_)
      have hz_le : ((pts j).1 a).val * bn + (pts j).2.val * b a ≤ Zmax := by
        have h1 : ((pts j).1 a).val ≤ R a := ((pts j).1 a).isLt.le
        have h2 : (pts j).2.val ≤ S := (pts j).2.isLt.le
        exact le_trans (Nat.add_le_add (Nat.mul_le_mul_right bn h1) (Nat.mul_le_mul_right (b a) h2)) (hZmax a)
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hz_le) _
    have hpart2 : (∏ a : Fin d, (α a : ℤ) ^ (kl.2.val * ((pts j).1 a).val)) *
        (αn : ℤ) ^ (kl.2.val * (pts j).2.val) ≤ C2 ^ kl.2.val := by
      dsimp [C2]
      rw [Nat.cast_prod, mul_pow, ← Finset.prod_pow]
      have hp1 : ∏ a : Fin d, (α a : ℤ) ^ (kl.2.val * ((pts j).1 a).val) ≤
          ∏ a : Fin d, ((α a ^ R a : ℕ) : ℤ) ^ kl.2.val := by
        refine Finset.prod_le_prod₀ (fun a _ => by positivity) (fun a _ => ?_)
        rw [Nat.cast_pow, ← pow_mul]
        exact pow_le_pow_right₀ (by exact_mod_cast hα_pos a)
          (by have := ((pts j).1 a).isLt.le; nlinarith)
      have hp2 : (αn : ℤ) ^ (kl.2.val * (pts j).2.val) ≤ ((αn ^ S : ℕ) : ℤ) ^ kl.2.val := by
        rw [Nat.cast_pow, ← pow_mul]
        exact pow_le_pow_right₀ (by exact_mod_cast hαn_pos)
          (by have := (pts j).2.isLt.le; nlinarith)
      exact mul_le_mul hp1 hp2 (by positivity) (Finset.prod_nonneg fun a _ => by positivity)
    exact mul_le_mul hpart1 hpart2 (mul_nonneg (Finset.prod_nonneg fun a _ => by positivity) (by positivity))
      (by positivity)
  have hub_int := abs_det_le_factorial_mul_prod A Brow hBrow
  rw [hcard] at hub_int
  have hprod_Brow : ∏ kl : (Fin d → Fin K) × Fin L, Brow kl =
      (Zmax : ℤ) ^ (∑ kl : (Fin d → Fin K) × Fin L, ∑ a : Fin d, (kl.1 a).val) *
        C2 ^ (K ^ d * (L * (L - 1) / 2)) := by
    dsimp [Brow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [Fintype.prod_prod_type]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun x => x) L, Finset.sum_range_id L, mul_comm]
  rw [hprod_Brow] at hub_int
  have hub_real : (|A.det| : ℝ) ≤
      (((K ^ d * L).factorial : ℕ) : ℝ) *
        ((Zmax : ℝ) ^ (∑ kl : (Fin d → Fin K) × Fin L, ∑ a : Fin d, (kl.1 a).val)) *
        (((∏ a : Fin d, (α a : ℝ) ^ (R a)) * (αn : ℝ) ^ S) ^ (K ^ d * (L * (L - 1) / 2))) := by
    have h := (Int.cast_le (R := ℝ)).mpr hub_int
    simp only [C2, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, Nat.cast_prod,
      Nat.cast_pow] at h
    simpa [mul_assoc] using h
  -- 5) 양변에 log 취해 hgap 과 모순!
  have hpE_pos : (0 : ℝ) < (p : ℝ) ^ E := pow_pos (by exact_mod_cast hp.pos) E
  have hlog_le := Real.log_le_log hpE_pos (le_trans hlb_real hub_real)
  have hprod_α_pos : (0 : ℝ) < ∏ a : Fin d, (α a : ℝ) ^ (R a) :=
    Finset.prod_pos fun a _ => pow_pos (by exact_mod_cast hα_pos a) _
  have hαn_pos_r : (0 : ℝ) < (αn : ℝ) := by exact_mod_cast hαn_pos
  rw [Real.log_pow,
      Real.log_mul (by positivity) (pow_pos (mul_pos hprod_α_pos (pow_pos hαn_pos_r S)) _).ne',
      Real.log_mul (by exact_mod_cast (Nat.factorial_pos _).ne') (pow_pos (by exact_mod_cast hZmax_pos) _).ne',
      Real.log_pow, Real.log_pow,
      Real.log_mul hprod_α_pos.ne' (pow_pos hαn_pos_r S).ne',
      Real.log_prod (fun a _ => (pow_pos (by exact_mod_cast hα_pos a) _).ne'),
      Real.log_pow] at hlog_le
  simp_rw [Real.log_pow] at hlog_le
  linarith

/-! ## 5. `d = 1` 특수화: 모듈 18의 `ZeroEstimateGaGm`이 다변수 인터페이스를 무조건부 충족! -/

/-- **정리 21.6 (`d = 1` 무조건부 연결)**:
모듈 18의 `exists_nonzero_det_submatrix_ga_gm`로부터 `d = 1` 다변수 보간 행렬
`multivarInterpMatrix`의 비영 행렬식 부분행렬이 무조건부로 존재한다! -/
theorem d1_nonzero_det_from_ga_gm
    {α₁ α₂ b₁ b₂ K L R S : ℕ} (hα₁ : 1 < α₁) (hα₂ : 0 < α₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hcop : b₁.Coprime b₂)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hRS : R ≤ b₁ ∨ S ≤ b₂)
    (hR_gt : L ^ 2 < R) (hgrid : 2 * K * L < (R - L ^ 2) * S) :
    ∃ pts : ((Fin 1 → Fin K) × Fin L) → ((∀ _ : Fin 1, Fin R) × Fin S),
      (multivarInterpMatrix (d := 1) (fun _ => R) S (fun _ => α₁) α₂ (fun _ => b₁) b₂ pts).det ≠ 0 := by
  have hα₁_q : (1 : ℚ) < (α₁ : ℚ) := by exact_mod_cast hα₁
  have hα₂_q : (0 : ℚ) < (α₂ : ℚ) := by exact_mod_cast hα₂
  rcases exists_nonzero_det_submatrix_ga_gm hα₁_q hα₂_q hb₁ hb₂ hcop hK hL hRS hR_gt hgrid
    with ⟨pts₁, hdet₁⟩
  -- 표준 동치 e : (Fin 1 → Fin K) × Fin L ≃ Fin K × Fin L
  let e : ((Fin 1 → Fin K) × Fin L) ≃ (Fin K × Fin L) :=
    Equiv.prodCongr (Equiv.funUnique (Fin 1) (Fin K)) (Equiv.refl (Fin L))
  let pts : ((Fin 1 → Fin K) × Fin L) → ((∀ _ : Fin 1, Fin R) × Fin S) :=
    fun j => (fun _ => (pts₁ (e j)).1, (pts₁ (e j)).2)
  refine ⟨pts, ?_⟩
  intro h0
  apply hdet₁
  set M1 := multivarInterpMatrix (d := 1) (fun _ => R) S (fun _ => α₁) α₂ (fun _ => b₁) b₂ pts
  set Mq : Matrix (Fin K × Fin L) (Fin K × Fin L) ℚ :=
    Matrix.of fun kl j =>
      ((((pts₁ j).1.val * b₂ + (pts₁ j).2.val * b₁ : ℕ) : ℚ) ^ kl.1.val) *
        ((α₁ : ℚ) ^ (kl.2.val * (pts₁ j).1.val)) * ((α₂ : ℚ) ^ (kl.2.val * (pts₁ j).2.val))
  have hsub : (Int.castRingHom ℚ).mapMatrix M1 = Mq.submatrix e e := by
    ext kl j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
      Matrix.submatrix_apply, M1, Mq, multivarInterpMatrix, Matrix.of_apply, pts, e,
      Equiv.prodCongr_apply, Equiv.funUnique_apply, Fin.prod_univ_one]
    push_cast; rfl
  have hdet_eq : ((M1.det : ℤ) : ℚ) = Mq.det := by
    change (Int.castRingHom ℚ) M1.det = Mq.det
    rw [RingHom.map_det, hsub, Matrix.det_submatrix_equiv_self]
  rw [h0, Int.cast_zero] at hdet_eq
  exact hdet_eq.symm

/-! ## 6. 임의 `n`개 소인수에 대한 전역 가변-코어 `abc` 환원 정리 -/

/-- 임의의 `n ≥ 1`에 대한 `p`-진 `n`-로그 상계 공리적 인터페이스 (다변수 영점 추정에서 도출되는 정확 형태):
`a + b = c`, `gcd(a, b) = 1`, `ω(ab) ≤ n`일 때 모든 소수 `p ∣ c`에 대해
`v_p(c) * log p ≤ C_n * p^n * (log R + 2)^n * (log(log c + 4) + log R + 4)^E_n`. -/
def HasPadicNLogBound (n : ℕ) : Prop :=
  ∃ (C : ℝ) (E : ℕ), 1 ≤ C ∧ ∀ (a b c p : ℕ),
    1 ≤ a → 1 ≤ b → a + b = c → a.Coprime b →
    (a * b).primeFactors.card ≤ n → p ∈ c.primeFactors →
    (c.factorization p : ℝ) * Real.log (p : ℝ) ≤
      C * (p : ℝ) ^ n * (Real.log (rad (a * b * c) : ℝ) + 2) ^ n *
        (Real.log (Real.log (c : ℝ) + 4) + Real.log (rad (a * b * c) : ℝ) + 4) ^ E

/-- `∑ p ∈ s, p^n ≤ (∑ p ∈ s, p)^n` (`n ≥ 1`). -/
private lemma sum_pow_le_pow_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ s, f i ^ n ≤ (∑ i ∈ s, f i) ^ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (by omega : n ≠ 0)]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : ∀ x y : ℕ, x ^ n + y ^ n ≤ (x + y) ^ n := by
      intro x y
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
      rw [pow_succ, pow_succ, pow_succ]
      have hx_le : x ^ k ≤ (x + y) ^ k := Nat.pow_le_pow_left (Nat.le_add_right x y) k
      have hy_le : y ^ k ≤ (x + y) ^ k := Nat.pow_le_pow_left (Nat.le_add_left y x) k
      have h1 : x ^ k * x ≤ (x + y) ^ k * x := Nat.mul_le_mul_right x hx_le
      have h2 : y ^ k * y ≤ (x + y) ^ k * y := Nat.mul_le_mul_right y hy_le
      calc
        x ^ k * x + y ^ k * y ≤ (x + y) ^ k * x + (x + y) ^ k * y := Nat.add_le_add h1 h2
        _ = (x + y) ^ k * (x + y) := by ring
    exact le_trans (Nat.add_le_add_left ih (f a ^ n)) (hadd (f a) (∑ i ∈ s, f i))

/-- 임의 차수 `(n, E)` 부트스트랩:
`Y ≤ C * R^n * (log R + 2)^n * (log(Y + 4) + log R + 4)^E` ⇒ `∀ ε > 0, ∃ K > 0, Y ≤ K * R^(n + ε)`! -/
private lemma bootstrap_log_rad_bound_general {n E : ℕ} {C ε : ℝ}
    (hn : 1 ≤ n) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R Y : ℝ), 2 ≤ R → 0 < Y →
      Y ≤ C * R ^ n * (Real.log R + 2) ^ n * (Real.log (Y + 4) + Real.log R + 4) ^ E →
      Y ≤ K * R ^ ((n : ℝ) + ε) := by
  set M : ℕ := n + E
  have hM_pos : 1 ≤ M := by omega
  set δ : ℝ := ε / (M : ℝ)
  have hδ : 0 < δ := by positivity
  -- Case 1: Y ≤ R^(n + 1) ⇒ log(Y + 4) + log R + 4 ≤ (n + 4) * (log R + 2)
  set K₁ : ℝ := C * ((n + 4 : ℝ) ^ E) * (1 / δ + 2) ^ M
  -- Case 2: Y > R^(n + 1) ≥ 2^(n+1) ≥ 4 ⇒ R^n ≤ Y^(n / (n + 1)),
  --   pick α = 1 / (2 * (n + 1) * M) so M * α = 1 / (2 * (n + 1)), total exponent = 1 - 1 / (2 * (n + 1))!
  set D : ℕ := 2 * (n + 1) * M
  have hD_pos : 1 ≤ D := by dsimp [D]; nlinarith
  set α : ℝ := 1 / (D : ℝ)
  have hα : 0 < α := by positivity
  set K₂ : ℝ := (C * ((8 * (D : ℝ)) ^ M)) ^ (2 * (n + 1))
  refine ⟨max K₁ K₂, lt_of_lt_of_le (by positivity : 0 < K₁) (le_max_left _ _), fun R Y hR hY hineq => ?_⟩
  have hR_pos : 0 < R := by linarith
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  by_cases hY_le : Y ≤ R ^ (n + 1)
  · -- Case 1: Y ≤ R^(n + 1)
    have hlogY : Real.log (Y + 4) ≤ ((n + 1 : ℕ) : ℝ) * Real.log R + 2 := by
      have hRn_ge4 : (4 : ℝ) ≤ R ^ (n + 1) := by
        have h2 : (2 : ℝ) ^ (2 : ℕ) ≤ R ^ (n + 1) :=
          le_trans (pow_le_pow_right₀ (by norm_num) (by omega : 2 ≤ n + 1)) (pow_le_pow_left₀ (by norm_num) hR _)
        norm_num at h2; exact h2
      have hY4 : Y + 4 ≤ 2 * R ^ (n + 1) := by linarith
      have hl := Real.log_le_log (by linarith : 0 < Y + 4) hY4
      rw [Real.log_mul (by norm_num) (pow_pos hR_pos _).ne', Real.log_pow] at hl
      have hl2 : Real.log 2 < 2 := by linarith [Real.log_two_lt_d9]
      linarith
    have hsum_le : Real.log (Y + 4) + Real.log R + 4 ≤ ((n + 4 : ℝ)) * (Real.log R + 2) := by
      push_cast at hlogY
      nlinarith
    have hEpow : (Real.log (Y + 4) + Real.log R + 4) ^ E ≤ ((n + 4 : ℝ) ^ E) * (Real.log R + 2) ^ E := by
      have hnn : 0 ≤ Real.log (Y + 4) + Real.log R + 4 := by
        have : 0 ≤ Real.log (Y + 4) := Real.log_nonneg (by linarith)
        linarith
      calc
        (Real.log (Y + 4) + Real.log R + 4) ^ E ≤ (((n + 4 : ℝ)) * (Real.log R + 2)) ^ E :=
          pow_le_pow_left₀ hnn hsum_le E
        _ = ((n + 4 : ℝ) ^ E) * (Real.log R + 2) ^ E := mul_pow _ _ _
    have hlog_rpow : Real.log R + 2 ≤ (1 / δ + 2) * R ^ δ := by
      have h1 := real_log_le_rpow_div hδ hR_pos
      have hRδ_ge1 : (1 : ℝ) ≤ R ^ δ := Real.one_le_rpow (by linarith) hδ.le
      calc
        Real.log R + 2 ≤ R ^ δ / δ + 2 * R ^ δ := by linarith
        _ = (1 / δ + 2) * R ^ δ := by ring
    have hMpow : (Real.log R + 2) ^ M ≤ (1 / δ + 2) ^ M * R ^ ε := by
      have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log R + 2) hlog_rpow M
      have hrp : (R ^ δ) ^ M = R ^ ε := by
        rw [← Real.rpow_natCast (R ^ δ) M, ← Real.rpow_mul hR_pos.le]
        congr 1; dsimp [δ]; field_simp
      rw [mul_pow, hrp] at hpow
      exact hpow
    have hR_add : R ^ n * R ^ ε = R ^ ((n : ℝ) + ε) := by
      rw [Real.rpow_add hR_pos, Real.rpow_natCast]
    calc
      Y ≤ C * R ^ n * (Real.log R + 2) ^ n * (((n + 4 : ℝ) ^ E) * (Real.log R + 2) ^ E) :=
          le_trans hineq (mul_le_mul_of_nonneg_left hEpow (by positivity))
      _ = C * ((n + 4 : ℝ) ^ E) * R ^ n * ((Real.log R + 2) ^ n * (Real.log R + 2) ^ E) := by ring
      _ = C * ((n + 4 : ℝ) ^ E) * R ^ n * (Real.log R + 2) ^ M := by rw [← pow_add]
      _ ≤ C * ((n + 4 : ℝ) ^ E) * R ^ n * ((1 / δ + 2) ^ M * R ^ ε) :=
          mul_le_mul_of_nonneg_left hMpow (by positivity)
      _ = K₁ * (R ^ n * R ^ ε) := by dsimp [K₁]; ring
      _ = K₁ * R ^ ((n : ℝ) + ε) := by rw [hR_add]
      _ ≤ max K₁ K₂ * R ^ ((n : ℝ) + ε) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hR_pos _).le
  · -- Case 2: Y > R^(n + 1) ≥ 4 ⇒ Y ≤ K₂!
    push Not at hY_le
    have hY_gt4 : (4 : ℝ) < Y := by
      have h4 : (4 : ℝ) ≤ R ^ (n + 1) := by
        have h2 : (2 : ℝ) ^ (2 : ℕ) ≤ R ^ (n + 1) :=
          le_trans (pow_le_pow_right₀ (by norm_num) (by omega : 2 ≤ n + 1)) (pow_le_pow_left₀ (by norm_num) hR _)
        norm_num at h2; exact h2
      linarith
    have hR_le : R ≤ Y ^ (1 / ((n + 1 : ℕ) : ℝ)) := by
      have h1 : R ^ (n + 1) ≤ (Y ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ (n + 1) := by
        rw [← Real.rpow_natCast (Y ^ (1 / ((n + 1 : ℕ) : ℝ))) (n + 1), ← Real.rpow_mul hY.le]
        have hdiv : 1 / ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) = 1 := by field_simp
        rw [hdiv, Real.rpow_one]; exact hY_le.le
      by_contra hlt
      push Not at hlt
      have hpow := pow_lt_pow_left₀ hlt (Real.rpow_pos_of_pos hY _).le (by omega : n + 1 ≠ 0)
      linarith
    have hRn_le : R ^ n ≤ Y ^ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      have h1 := pow_le_pow_left₀ hR_pos.le hR_le n
      rw [← Real.rpow_natCast (Y ^ (1 / ((n + 1 : ℕ) : ℝ))) n, ← Real.rpow_mul hY.le] at h1
      have heq : 1 / ((n + 1 : ℕ) : ℝ) * (n : ℝ) = (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by ring
      rwa [heq] at h1
    have hlogY_gt : (1 : ℝ) < Real.log Y := by
      have hl := Real.log_lt_log (by norm_num) hY_gt4
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow] at hl
      push_cast at hl
      linarith [log_two_gt_half]
    have hlogR_le : Real.log R ≤ Real.log Y := by
      have hR_le_Rn1 : R ≤ R ^ (n + 1) := le_self_pow₀ (by linarith) (by omega)
      exact Real.log_le_log hR_pos (le_trans hR_le_Rn1 hY_le.le)
    have hlogY4_le : Real.log (Y + 4) ≤ 2 * Real.log Y := by
      have hl := Real.log_le_log (by linarith : 0 < Y + 4) (by linarith : Y + 4 ≤ 2 * Y)
      rw [Real.log_mul (by norm_num) hY.ne'] at hl
      linarith [Real.log_two_lt_d9]
    have hlogY_rpow : Real.log Y ≤ (D : ℝ) * Y ^ α := by
      have h1 := real_log_le_rpow_div hα hY
      have hrw : Y ^ α / α = (D : ℝ) * Y ^ α := by dsimp [α]; field_simp
      linarith
    have hf1 : Real.log R + 2 ≤ 8 * (D : ℝ) * Y ^ α := by linarith
    have hf2 : Real.log (Y + 4) + Real.log R + 4 ≤ 8 * (D : ℝ) * Y ^ α := by linarith
    have hY_le_pow : Y ≤ (C * (8 * (D : ℝ)) ^ M) * Y ^ (1 - 1 / (2 * ((n + 1 : ℕ) : ℝ))) := by
      have hp1 : (Real.log R + 2) ^ n ≤ (8 * (D : ℝ) * Y ^ α) ^ n :=
        pow_le_pow_left₀ (by linarith) hf1 n
      have hp2 : (Real.log (Y + 4) + Real.log R + 4) ^ E ≤ (8 * (D : ℝ) * Y ^ α) ^ E :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Y + 4)]) hf2 E
      have hpow_comb : Y ^ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * (Y ^ α) ^ M =
          Y ^ (1 - 1 / (2 * ((n + 1 : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast (Y ^ α) M, ← Real.rpow_mul hY.le, ← Real.rpow_add hY]
        congr 1
        dsimp [α, D]
        push_cast
        have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
        have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp
        ring
      have hC_nn : 0 ≤ C := by linarith
      have hcb_nn : 0 ≤ (Real.log (Y + 4) + Real.log R + 4) ^ E :=
        pow_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Y + 4)]) E
      calc
        Y ≤ C * R ^ n * (Real.log R + 2) ^ n * (Real.log (Y + 4) + Real.log R + 4) ^ E := hineq
        _ ≤ C * Y ^ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * (8 * (D : ℝ) * Y ^ α) ^ n *
              (8 * (D : ℝ) * Y ^ α) ^ E := by
            have h1 := mul_le_mul_of_nonneg_left hRn_le hC_nn
            have h2 := mul_le_mul h1 hp1 (by positivity) (by positivity)
            exact mul_le_mul h2 hp2 hcb_nn (by positivity)
        _ = C * Y ^ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * ((8 * (D : ℝ) * Y ^ α) ^ n *
              (8 * (D : ℝ) * Y ^ α) ^ E) := by ring
        _ = C * Y ^ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * (8 * (D : ℝ) * Y ^ α) ^ M := by rw [← pow_add]
        _ = (C * (8 * (D : ℝ)) ^ M) * (Y ^ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * (Y ^ α) ^ M) := by
            rw [mul_pow]; ring
        _ = (C * (8 * (D : ℝ)) ^ M) * Y ^ (1 - 1 / (2 * ((n + 1 : ℕ) : ℝ))) := by rw [hpow_comb]
    have hY_root : Y ^ (1 / (2 * ((n + 1 : ℕ) : ℝ))) ≤ C * (8 * (D : ℝ)) ^ M := by
      have hsplit : Y = Y ^ (1 / (2 * ((n + 1 : ℕ) : ℝ))) * Y ^ (1 - 1 / (2 * ((n + 1 : ℕ) : ℝ))) := by
        rw [← Real.rpow_add hY]; ring_nf; rw [Real.rpow_one]
      have hpos_r : 0 < Y ^ (1 - 1 / (2 * ((n + 1 : ℕ) : ℝ))) := Real.rpow_pos_of_pos hY _
      nlinarith
    have hY_le_K2 : Y ≤ K₂ := by
      have hpow := pow_le_pow_left₀ (Real.rpow_pos_of_pos hY _).le hY_root (2 * (n + 1))
      rw [← Real.rpow_natCast (Y ^ (1 / (2 * ((n + 1 : ℕ) : ℝ)))) (2 * (n + 1)),
          ← Real.rpow_mul hY.le] at hpow
      have hone : 1 / (2 * ((n + 1 : ℕ) : ℝ)) * ((2 * (n + 1) : ℕ) : ℝ) = 1 := by
        push_cast; field_simp
      rw [hone, Real.rpow_one] at hpow
      exact hpow
    have hR_ge1 : (1 : ℝ) ≤ R ^ ((n : ℝ) + ε) := Real.one_le_rpow (by linarith) (by positivity)
    have hK1_nn : 0 ≤ K₁ := by
      dsimp [K₁]
      have hC0 : 0 ≤ C := by linarith
      positivity
    calc
      Y ≤ K₂ := hY_le_K2
      _ ≤ max K₁ K₂ := le_max_right _ _
      _ = max K₁ K₂ * 1 := by ring
      _ ≤ max K₁ K₂ * R ^ ((n : ℝ) + ε) :=
          mul_le_mul_of_nonneg_left hR_ge1 (le_trans hK1_nn (le_max_left K₁ K₂))

/-- **정리 21.7 (임의 `n`에 대한 전역 가변-코어 `abc` 환원 정리)**:
임의의 `n ≥ 1`에 대해 `HasPadicNLogBound n`이 성립하면,
모든 `ε > 0`에 대해 전역 상수 `K > 0`이 존재하여 `ω(a * b) ≤ n`인 **모든** 서로소 `a + b = c`에서
  `Real.log (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ ((n : ℝ) + ε)`! -/
theorem multivariate_global_abc_of_padic_n_log {n : ℕ} (hn : 1 ≤ n)
    (hpadic : HasPadicNLogBound n) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b c : ℕ),
      1 ≤ a → 1 ≤ b → a + b = c → a.Coprime b →
      (a * b).primeFactors.card ≤ n →
      Real.log (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ ((n : ℝ) + ε) := by
  rcases hpadic with ⟨C, E, hC, hbound⟩
  rcases bootstrap_log_rad_bound_general hn hC hε with ⟨K, hK_pos, hboot⟩
  refine ⟨K, hK_pos, fun a b c ha hb hab hcop homega => ?_⟩
  set R := rad (a * b * c)
  have hc_ge2 : 2 ≤ c := by omega
  have habc_ne : a * b * c ≠ 0 := by positivity
  have hrad_c_le : rad c ≤ R := by
    unfold rad
    exact Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono (dvd_mul_left c _) habc_ne)
      (fun p hp _ => (Nat.mem_primeFactors.mp hp).1.one_lt.le)
  have hR_ge2 : 2 ≤ R := by
    rcases Nat.exists_prime_and_dvd (by omega : c ≠ 1) with ⟨p, hp, hpc⟩
    have hmem : p ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpc, by omega⟩
    have hle : p ≤ rad c :=
      le_trans (Finset.single_le_sum (f := fun q => q) (fun _ _ => Nat.zero_le _) hmem)
        (sum_primeFactors_le_rad c)
    exact le_trans hp.two_le (le_trans hle hrad_c_le)
  have hlogc : Real.log (c : ℝ) ≤
      C * (R : ℝ) ^ n * (Real.log (R : ℝ) + 2) ^ n *
        (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ E := by
    have hprod_c : ∏ p ∈ c.primeFactors, p ^ c.factorization p = c := by
      have h := Nat.prod_factorization_pow_eq_self (by omega : c ≠ 0)
      simpa [Finsupp.prod, Nat.support_factorization] using h
    have hlog_eq : Real.log (c : ℝ) = ∑ p ∈ c.primeFactors, (c.factorization p : ℝ) * Real.log (p : ℝ) := by
      conv_lhs => rw [← hprod_c]
      rw [Nat.cast_prod, Real.log_prod]
      · refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
      · intro p hp; exact_mod_cast (pow_pos (Nat.mem_primeFactors.mp hp).1.pos _).ne'
    conv_lhs => rw [hlog_eq]
    have hsum_pow : (∑ p ∈ c.primeFactors, (p : ℝ) ^ n) ≤ (R : ℝ) ^ n := by
      have hnat : ∑ p ∈ c.primeFactors, p ^ n ≤ R ^ n := by
        calc
          ∑ p ∈ c.primeFactors, p ^ n ≤ (∑ p ∈ c.primeFactors, p) ^ n := sum_pow_le_pow_sum _ _ n hn
          _ ≤ (rad c) ^ n := Nat.pow_le_pow_left (sum_primeFactors_le_rad c) n
          _ ≤ R ^ n := Nat.pow_le_pow_left hrad_c_le n
      exact_mod_cast hnat
    have hfac_nn : 0 ≤ C * (Real.log (R : ℝ) + 2) ^ n *
        (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ E := by
      have hC0 : 0 ≤ C := by linarith
      have h1 : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R))
      have h2 : 0 ≤ Real.log (Real.log (c : ℝ) + 4) :=
        Real.log_nonneg (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c) : (1 : ℝ) ≤ (c : ℝ))])
      positivity
    calc
      ∑ p ∈ c.primeFactors, (c.factorization p : ℝ) * Real.log (p : ℝ)
          ≤ ∑ p ∈ c.primeFactors,
              (p : ℝ) ^ n * (C * (Real.log (R : ℝ) + 2) ^ n *
                (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ E) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have h := hbound a b c p ha hb hab hcop homega hp
            linarith
      _ = (∑ p ∈ c.primeFactors, (p : ℝ) ^ n) * (C * (Real.log (R : ℝ) + 2) ^ n *
            (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ E) := (Finset.sum_mul _ _ _).symm
      _ ≤ (R : ℝ) ^ n * (C * (Real.log (R : ℝ) + 2) ^ n *
            (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ E) :=
            mul_le_mul_of_nonneg_right hsum_pow hfac_nn
      _ = C * (R : ℝ) ^ n * (Real.log (R : ℝ) + 2) ^ n *
            (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ E := by ring
  exact hboot (R : ℝ) (Real.log (c : ℝ)) (by exact_mod_cast hR_ge2)
    (Real.log_pos (by exact_mod_cast (by omega : 1 < c))) hlogc

/-- **정리 21.8 (`n = 1` 무조건부 `HasPadicNLogBound 1`)**:
모듈 17의 `ordProj_pow_sub_pow_le` (LTE)로부터 `HasPadicNLogBound 1`이 무조건부로 성립한다! -/
theorem hasPadicNLogBound_one : HasPadicNLogBound 1 := by
  refine ⟨4, 1, by norm_num, fun a b c p ha hb hab hcop homega hp_mem => ?_⟩
  set R := rad (a * b * c)
  have hc_ge2 : 2 ≤ c := by omega
  have habc_ne : a * b * c ≠ 0 := by positivity
  have hp := (Nat.mem_primeFactors.mp hp_mem).1
  have hp_dvd : p ∣ c := (Nat.mem_primeFactors.mp hp_mem).2.1
  have hrad_c_le : rad c ≤ R := by
    unfold rad
    exact Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono (dvd_mul_left c _) habc_ne)
      (fun q hq _ => (Nat.mem_primeFactors.mp hq).1.one_lt.le)
  have hR_ge2 : 2 ≤ R := by
    have hle : p ≤ rad c :=
      le_trans (Finset.single_le_sum (f := fun q => q) (fun _ _ => Nat.zero_le _) hp_mem)
        (sum_primeFactors_le_rad c)
    exact le_trans hp.two_le (le_trans hle hrad_c_le)
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R))
  have hlogc_nn : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))
  have hX_ge4 : (4 : ℝ) ≤ Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4 := by
    have : 0 ≤ Real.log (Real.log (c : ℝ) + 4) := Real.log_nonneg (by linarith)
    linarith
  have hpf0 : ∀ n : ℕ, 1 ≤ n → n.primeFactors.card = 0 → n = 1 := by
    intro n hn h0; by_contra hne1
    rcases Nat.exists_prime_and_dvd hne1 with ⟨q, hq, hqn⟩
    have := Finset.card_pos.mpr ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqn, by omega⟩⟩
    omega
  have hpf1 : ∀ n : ℕ, 1 ≤ n → n.primeFactors.card = 1 →
      ∃ q u, q.Prime ∧ 1 ≤ u ∧ n = q ^ u := by
    intro n hn h1
    rcases Finset.card_eq_one.mp h1 with ⟨q, hq_eq⟩
    have hmem : q ∈ n.primeFactors := by rw [hq_eq]; exact Finset.mem_singleton_self q
    have hq := (Nat.mem_primeFactors.mp hmem).1
    have hprod : ∏ r ∈ n.primeFactors, r ^ n.factorization r = n := by
      have h := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
      simpa [Finsupp.prod, Nat.support_factorization] using h
    rw [hq_eq, Finset.prod_singleton] at hprod
    have hu : 1 ≤ n.factorization q := Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hmem))
    exact ⟨q, n.factorization q, hq, hu, hprod.symm⟩
  have hprime_pow : ∀ (q u : ℕ), q.Prime → 1 ≤ u → q ^ u + 1 = c → q ≤ R →
      (c.factorization p : ℝ) * Real.log (p : ℝ) ≤
        4 * (p : ℝ) ^ 1 * (Real.log (R : ℝ) + 2) ^ 1 *
          (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ 1 := by
    intro q u hq hu hceq hq_le
    have h2u : 2 ^ u ≤ c := le_trans (Nat.pow_le_pow_left hq.two_le u) (by omega)
    have hu_le : (u : ℝ) ≤ 2 * Real.log (c : ℝ) := by
      have h2u_r : (2 : ℝ) ^ u ≤ (c : ℝ) := by exact_mod_cast h2u
      have hl := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ u) h2u_r
      rw [Real.log_pow] at hl
      nlinarith [log_two_gt_half, Nat.cast_nonneg (α := ℝ) u]
    have hc_dvd : c ∣ q ^ (2 * u) - 1 ^ (2 * u) := by
      rw [one_pow, mul_comm 2 u, pow_mul]
      refine ⟨q ^ u - 1, ?_⟩
      have h1 : 1 ≤ q ^ u := pow_pos hq.pos u
      have h2 : (q ^ u) ^ 2 - 1 = (q ^ u + 1) * (q ^ u - 1) := by
        zify [h1, show 1 ≤ (q ^ u) ^ 2 by nlinarith]; ring
      rw [h2, hceq]
    have hD_pos : 0 < q ^ (2 * u) - 1 ^ (2 * u) := by
      rw [one_pow]
      have : 2 ≤ q ^ (2 * u) := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
      omega
    have hfac_le : c.factorization p ≤ (q ^ (2 * u) - 1 ^ (2 * u)).factorization p :=
      (Nat.factorization_le_iff_dvd (by omega) hD_pos.ne').mpr hc_dvd p
    have hord := ordProj_pow_sub_pow_le hp (Nat.coprime_one_right q) hq.one_lt (by omega : 0 < 2 * u)
    have hpow_le : p ^ c.factorization p ≤ q ^ p * (2 * u) :=
      le_trans (Nat.pow_le_pow_right hp.pos hfac_le) hord
    have hpow_pos_r : (0 : ℝ) < ((p ^ c.factorization p : ℕ) : ℝ) := by
      exact_mod_cast pow_pos hp.pos (c.factorization p)
    have hpow_le_r : ((p ^ c.factorization p : ℕ) : ℝ) ≤ ((q ^ p * (2 * u) : ℕ) : ℝ) := by
      exact_mod_cast hpow_le
    have hl := Real.log_le_log hpow_pos_r hpow_le_r
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_pow,
        Real.log_mul (by exact_mod_cast (pow_pos hq.pos p).ne') (by exact_mod_cast (by omega : 2 * u ≠ 0)),
        Real.log_pow] at hl
    have hl_q : Real.log (q : ℝ) ≤ Real.log (R : ℝ) :=
      Real.log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast hq_le)
    have hl_2u : Real.log ((2 * u : ℕ) : ℝ) ≤ Real.log (Real.log (c : ℝ) + 4) + 2 := by
      have hle : ((2 * u : ℕ) : ℝ) ≤ 4 * (Real.log (c : ℝ) + 4) := by push_cast; linarith
      have hl2 := Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * u)) hle
      rw [Real.log_mul (by norm_num) (by linarith)] at hl2
      have hlog4 : Real.log (4 : ℝ) < 2 := by
        have h : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [h, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
      linarith
    have hp_ge2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    simp only [pow_one]
    have h1 : (p : ℝ) * Real.log (q : ℝ) ≤ (p : ℝ) * (Real.log (R : ℝ) + 2) := by nlinarith
    have h2 : (p : ℝ) * (Real.log (R : ℝ) + 2) ≤
        (p : ℝ) * (Real.log (R : ℝ) + 2) * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) := by
      have hp_log_nn : 0 ≤ (p : ℝ) * (Real.log (R : ℝ) + 2) := by nlinarith
      nlinarith
    have h3 : Real.log (Real.log (c : ℝ) + 4) + 2 ≤
        (p : ℝ) * (Real.log (R : ℝ) + 2) * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) := by
      have h4 : (4 : ℝ) ≤ (p : ℝ) * (Real.log (R : ℝ) + 2) := by nlinarith
      nlinarith
    have hpos_big : 0 ≤ (p : ℝ) * (Real.log (R : ℝ) + 2) *
        (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) := by
      have h1' : 0 ≤ (p : ℝ) * (Real.log (R : ℝ) + 2) := by nlinarith
      nlinarith
    linarith
  have hab_pf_card : a.primeFactors.card + b.primeFactors.card = (a * b).primeFactors.card := by
    rw [Nat.primeFactors_mul (by omega) (by omega), Finset.card_union_of_disjoint hcop.disjoint_primeFactors]
  have hcases : (a.primeFactors.card = 0 ∧ b.primeFactors.card = 0) ∨
      (a.primeFactors.card = 1 ∧ b.primeFactors.card = 0) ∨
      (a.primeFactors.card = 0 ∧ b.primeFactors.card = 1) := by omega
  rcases hcases with ⟨ha0, hb0⟩ | ⟨ha1, hb0⟩ | ⟨ha0, hb1⟩
  · have ha' := hpf0 a ha ha0; have hb' := hpf0 b hb hb0
    have hc2 : c = 2 := by omega
    have hp2 : p = 2 := by
      have : p ∣ 2 := hc2 ▸ hp_dvd
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
    subst hc2; subst hp2
    simp only [Nat.Prime.factorization_self Nat.prime_two, Nat.cast_one, one_mul, pow_one]
    have hl2 : Real.log (2 : ℝ) < 1 := by linarith [Real.log_two_lt_d9]
    push_cast at hX_ge4 ⊢
    nlinarith
  · rcases hpf1 a ha ha1 with ⟨q, u, hq, hu, rfl⟩
    have hb' := hpf0 b hb hb0; subst hb'
    have hq_le : q ≤ R := by
      have hmem : q ∈ (q ^ u * 1 * c).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _) _, habc_ne⟩
      exact le_trans (Finset.single_le_sum (f := fun r => r) (fun _ _ => Nat.zero_le _) hmem)
        (sum_primeFactors_le_rad _)
    exact hprime_pow q u hq hu hab hq_le
  · have ha' := hpf0 a ha ha0; subst ha'
    rcases hpf1 b hb hb1 with ⟨q, u, hq, hu, rfl⟩
    have hq_le : q ≤ R := by
      have hmem : q ∈ (1 * q ^ u * c).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _, habc_ne⟩
      exact le_trans (Finset.single_le_sum (f := fun r => r) (fun _ _ => Nat.zero_le _) hmem)
        (sum_primeFactors_le_rad _)
    exact hprime_pow q u hq hu (by omega) hq_le

/-- **정리 21.9 (무조건부 전역 가변-코어 `ω(ab) ≤ 1` 선형-지수 `1 + ε` abc 정리)**:
`hasPadicNLogBound_one` + `multivariate_global_abc_of_padic_n_log`의 즉각 결합! -/
theorem global_varying_core_omega1_abc (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b c : ℕ),
      1 ≤ a → 1 ≤ b → a + b = c → a.Coprime b →
      (a * b).primeFactors.card ≤ 1 →
      Real.log (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ ((1 : ℝ) + ε) := by
  simpa using multivariate_global_abc_of_padic_n_log (by omega : 1 ≤ 1) hasPadicNLogBound_one ε hε

end AbcResearch
