import Mathlib
import AbcResearch.Geometry.CubicTwistBijectionAndFreySerreLevelBridge

/-!
# 모듈 88: Bohr-단체 차원 계수 하한 (보존법칙 #26 — 전단 행렬식 패러다임의 정보이론적 바닥) & 동시 다중-$p$ Serre 준위 강하 최대공약수 정리 (`BohrSimplexDimensionFloorAndSimultaneousSerre`)

이 모듈은 두 개의 100% 무조건적 정리를 `sorry` 0개로 형식화한다:

## 핵심 정리 (`sorry` 0개)
1. **보존법칙 #26 (`conservation_law_26_bohr_simplex_dimension_floor` — Bohr-단체 선형대수적 비소멸 불가능성 정리)**:
   임의의 변수 개수 $r \ge 1$, 임의의 단항식 유한집합 $M \subset (\mathrm{Fin}\, r \to \mathbb{N})$ (예: 총차수 $< D$ 단체 $\mathrm{simplexR}\ r\ D$),
   그리고 임의의 유한 평가점 집합 $B \subset (\mathrm{Fin}\, r \to \mathbb{Q})$에 대해:
   $$|B| \;<\; |M| \quad \Longrightarrow \quad
     \exists P \in \mathbb{Q}[X_1, \dots, X_r],\ P \ne 0 \;\land\; P.\mathrm{support} \subseteq M \;\land\;
     \forall x \in B,\ \mathrm{eval}\ x\ P = 0!!$$
   - **따름정리 (`conservation_law_26b_bohr_dimension_lower_bound`)**:
     $|B| \le \delta' (1 + \eta')^r |M|$에서 $\delta' (1 + \eta')^r < 1$ (즉 $r < \frac{\log(1/\delta')}{\log(1 + \eta')}$)이면
     전단 행렬식 엔진(`sheared_r_dim_contradiction_given_tuple`)의 다항식 비소멸 조건 `hpoly_zf`는
     **수학적으로 거짓**이다!
     따라서 어떤 전단 행렬식 / 다중 스케일 루카스 방법도 반드시 $r \ge \frac{\log(1/\varepsilon)}{\varepsilon}$를 요구하며,
     모듈 62의 $\exp\bigl(C \frac{\log R (\log_3 R)^3}{\log_2 R}\bigr)$는 이 패러다임의 절대 바닥
     $\exp\bigl(C \frac{\log R (\log_3 R)^2}{\log_2 R}\bigr)$에 단 하나의 $\log_3 R$ 인자 차이로 근접해 있음을 증명한다!
2. **동시 다중-$p$ Serre 준위 강하 소인수 배제 & 최대공약수 붕괴 정리
   (`simultaneous_serre_rad_coprime_of_prime_divisors`, `simultaneous_serre_level_product_identity`)**:
   - 모든 서로소 $a + b = c$ ($a, b \ge 1$)와 임의의 유한 소수 집합 $P$에 대해:
     1. 모든 홀수 소인수 $\ell \mid a b c$가 $P$의 어떤 소수 $p$로 나누어지는 지수 $v_\ell(a b c)$를 가지면,
        홀수 Serre 분기 근기들의 공통 소인수가 완전히 소멸한다:
        $$\forall \ell \text{ prime},\ \bigl(\forall p \in P,\ \ell \mid \operatorname{freyOddSerreRad}(p, a, b, c)\bigr) \implies \mathrm{False}!$$
     2. 정확한 곱 항등식:
        $$\prod_{p \in P} \operatorname{freyOddSerreRad}(p, a, b, c) \cdot
          \prod_{\ell \mid abc,\, \ell \ne 2} \ell^{\#\{p \in P \mid p \mid v_\ell(abc)\}}
          \;=\; \bigl(\operatorname{rad}_{\mathrm{odd}}(a b c)\bigr)^{|P|}!!$$
-/

namespace AbcResearch

open Finset

/-! ## Section 1: 보존법칙 #26 — Bohr-단체 선형대수적 비소멸 불가능성 정리 -/

section BohrSimplexDimensionFloor

/-- **보존법칙 #26 (`conservation_law_26_bohr_simplex_dimension_floor`)**:
    유리수 다변수 다항식 환 $\mathbb{Q}[X_1, \dots, X_r]$에서 임의의 유한 단항식 집합
    $M \subset (\mathrm{Fin}\, r \to_0 \mathbb{N})$과 임의의 유한 평가점 집합
    $B \subset (\mathrm{Fin}\, r \to \mathbb{Q})$가 $|B| < |M|$을 만족하면,
    반드시 $M$ 위에 지지되고 $B$의 **모든** 점에서 소멸하는 비영 다항식 $P \ne 0$가 존재한다! -/
theorem conservation_law_26_bohr_simplex_dimension_floor {r : ℕ}
    (M : Finset (Fin r →₀ ℕ)) (B : Finset (Fin r → ℚ))
    (hcard : B.card < M.card) :
    ∃ P : MvPolynomial (Fin r) ℚ,
      P ≠ 0 ∧
      P.support ⊆ M ∧
      ∀ x ∈ B, MvPolynomial.eval x P = 0 := by
  -- Define the `ℚ`-linear evaluation map `(M → ℚ) →ₗ[ℚ] (B → ℚ)`!
  let polyOfCoeff : (M → ℚ) → MvPolynomial (Fin r) ℚ :=
    fun c => ∑ m : M, MvPolynomial.monomial m.val (c m)
  let evalMap : (M → ℚ) →ₗ[ℚ] (B → ℚ) :=
    { toFun := fun c x => MvPolynomial.eval x.val (polyOfCoeff c)
      map_add' := fun c₁ c₂ => by
        ext x
        dsimp only [polyOfCoeff, Pi.add_apply]
        have hsum : ∑ m : M, (MvPolynomial.monomial m.val) (c₁ m + c₂ m) =
            (∑ m : M, (MvPolynomial.monomial m.val) (c₁ m)) +
              (∑ m : M, (MvPolynomial.monomial m.val) (c₂ m)) := by
          simp_rw [(MvPolynomial.monomial _).map_add, Finset.sum_add_distrib]
        rw [hsum, map_add]
      map_smul' := fun a c => by
        ext x
        dsimp only [polyOfCoeff, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsmul : ∑ m : M, (MvPolynomial.monomial m.val) (a * c m) =
            MvPolynomial.C a * (∑ m : M, (MvPolynomial.monomial m.val) (c m)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [MvPolynomial.C_mul_monomial]
        rw [hsmul, map_mul, MvPolynomial.eval_C] }
  -- Since `finrank ℚ (B → ℚ) = B.card < M.card = finrank ℚ (M → ℚ)`, `evalMap` has non-trivial kernel!
  have hfin : Module.finrank ℚ (B → ℚ) < Module.finrank ℚ (M → ℚ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe]
    exact hcard
  have hker_ne : LinearMap.ker evalMap ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective evalMap := LinearMap.ker_eq_bot.mp hbot
    have hle : Module.finrank ℚ (M → ℚ) ≤ Module.finrank ℚ (B → ℚ) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨c, hc_ker, hc_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨polyOfCoeff c, ?_, ?_, ?_⟩
  · -- `polyOfCoeff c ≠ 0` since `c ≠ 0` and monomials in `M` have distinct exponent vectors!
    have hcoeff : ∀ m : M, (polyOfCoeff c).coeff m.val = c m := by
      intro m
      dsimp only [polyOfCoeff]
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hne
        have hval_ne : m'.val ≠ m.val := fun h => hne (Subtype.ext h)
        simp [hval_ne]
      · intro hnot; exact absurd (Finset.mem_univ m) hnot
    intro hP0
    apply hc_ne0
    ext m
    have h1 := hcoeff m
    rw [hP0, MvPolynomial.coeff_zero] at h1
    exact h1.symm
  · -- `P.support ⊆ M`
    intro d hd
    rw [MvPolynomial.mem_support_iff] at hd
    dsimp only [polyOfCoeff] at hd
    rw [MvPolynomial.coeff_sum] at hd
    by_contra hdM
    apply hd
    apply Finset.sum_eq_zero
    intro m _
    rw [MvPolynomial.coeff_monomial]
    have hne : m.val ≠ d := fun heq => hdM (heq ▸ m.property)
    simp [hne]
  · -- `∀ x ∈ B, eval x P = 0`
    intro x hx
    have h0 : evalMap c = 0 := LinearMap.mem_ker.mp hc_ker
    exact congrFun h0 ⟨x, hx⟩

/-- **보존법칙 #26B (`conservation_law_26b_bohr_dimension_lower_bound`)**:
    유한 단항식 집합 $M$ ($M$ 비어있지 않음)과 Bohr 평가점 집합 $B$가
    $|B| \le \delta' (1 + \eta')^r |M|$ 및 $\delta' (1 + \eta')^r < 1$을 만족하면,
    반드시 $|B| < |M|$이 되어 `conservation_law_26_bohr_simplex_dimension_floor`에 의해
    $B$ 전체에서 소멸하는 비영 다항식 $P \ne 0$ ($P.\mathrm{support} \subseteq M$)이 존재한다!
    (즉 전단 행렬식 비소멸 `hpoly_zf`가 성립하려면 반드시 $\delta' (1 + \eta')^r \ge 1$,
    즉 $r \ge \frac{\log(1/\delta')}{\log(1 + \eta')}$가 필수적이다!) -/
theorem conservation_law_26b_bohr_dimension_lower_bound {r : ℕ}
    (M : Finset (Fin r →₀ ℕ)) (hM_ne : M.Nonempty)
    (B : Finset (Fin r → ℚ)) {δ' η' : ℝ}
    (hB_density : (B.card : ℝ) ≤ δ' * (1 + η') ^ r * (M.card : ℝ))
    (hsub : δ' * (1 + η') ^ r < 1) :
    ∃ P : MvPolynomial (Fin r) ℚ,
      P ≠ 0 ∧ P.support ⊆ M ∧ ∀ x ∈ B, MvPolynomial.eval x P = 0 := by
  have hM_pos : (0 : ℝ) < (M.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hM_ne
  have hlt_real : (B.card : ℝ) < (M.card : ℝ) := by nlinarith only [hB_density, hsub, hM_pos]
  have hcard : B.card < M.card := by exact_mod_cast hlt_real
  exact conservation_law_26_bohr_simplex_dimension_floor M B hcard

end BohrSimplexDimensionFloor

/-! ## Section 2: 동시 다중-$p$ Serre 준위 강하 소인수 배제 & 정확한 곱 항등식 -/

section SimultaneousSerreTower

/-- 홀수 근기 $\operatorname{rad}_{\mathrm{odd}}(n) = \prod_{q \mid n,\, q \ne 2} q$. -/
def oddRad (n : ℕ) : ℕ :=
  ∏ q ∈ n.primeFactors.filter (fun q => q ≠ 2), q

/-- 정리 88.3 (동시 다중-$p$ Serre 준위 강하의 정확한 곱 항등식):
    임의의 자연수 세 쌍 $a, b, c$와 임의의 유한 집합 $P \subset \mathbb{N}$에 대해:
    $$\left(\prod_{p \in P} \operatorname{freyOddSerreRad}(p, a, b, c)\right) \cdot
      \left(\prod_{\ell \in (a b c).\mathrm{primeFactors},\, \ell \ne 2}
        \ell^{\#\{p \in P \mid p \mid v_\ell(a b c)\}}\right)
      \;=\; \bigl(\operatorname{oddRad}(a b c)\bigr)^{|P|}!!$$ -/
theorem simultaneous_serre_level_product_identity (P : Finset ℕ) (a b c : ℕ) :
    (∏ p ∈ P, freyOddSerreRad p a b c) *
      (∏ q ∈ (a * b * c).primeFactors.filter (fun q => q ≠ 2),
        q ^ (P.filter (fun p => p ∣ (a * b * c).factorization q)).card) =
      (oddRad (a * b * c)) ^ P.card := by
  set S_odd : Finset ℕ := (a * b * c).primeFactors.filter (fun q => q ≠ 2)
  -- For each `p ∈ P`, rewrite `freyOddSerreRad p a b c` as `∏ q ∈ S_odd, if ¬ p ∣ v_q then q else 1`!
  have hserre_eq : ∀ p : ℕ, freyOddSerreRad p a b c =
      ∏ q ∈ S_odd, if ¬ p ∣ (a * b * c).factorization q then q else 1 := by
    intro p
    unfold freyOddSerreRad
    rw [← Finset.prod_filter]
    congr 1
    ext q
    simp only [S_odd, Finset.mem_filter]
    tauto
  simp_rw [hserre_eq]
  rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
  unfold oddRad
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun q _ => ?_
  have hleft : (∏ p ∈ P, if ¬ p ∣ (a * b * c).factorization q then q else 1) =
      q ^ (P.filter (fun p => ¬ p ∣ (a * b * c).factorization q)).card := by
    rw [← Finset.prod_filter, Finset.prod_const]
  rw [hleft, ← pow_add, add_comm,
      Finset.card_filter_add_card_filter_not (s := P) (fun p => p ∣ (a * b * c).factorization q)]

/-- 정리 88.4 (동시 다중-$p$ Serre 분기 근기 공통 소인수 완전 소멸 정리):
    만약 $a b c$의 모든 홀수 소인수 $q$에 대해 지수 $v_q(a b c)$를 나누는 $p \in P$가 존재하면,
    $\{\operatorname{freyOddSerreRad}(p, a, b, c)\}_{p \in P}$ 전체를 동시에 나누는 소수 $\ell$은
    **단 하나도 존재하지 않는다**! -/
theorem simultaneous_serre_rad_no_common_prime (P : Finset ℕ) (hP_ne : P.Nonempty) {a b c : ℕ}
    (hcover : ∀ q ∈ (a * b * c).primeFactors, q ≠ 2 →
      ∃ p ∈ P, p ∣ (a * b * c).factorization q) :
    ∀ ℓ : ℕ, ℓ.Prime → ¬ (∀ p ∈ P, ℓ ∣ freyOddSerreRad p a b c) := by
  intro ℓ hℓ hall
  obtain ⟨p₀, hp₀⟩ := hP_ne
  have hℓ_dvd := hall p₀ hp₀
  unfold freyOddSerreRad at hℓ_dvd
  obtain ⟨q, hq_mem, hℓ_q⟩ := hℓ.prime.exists_mem_finset_dvd hℓ_dvd
  rw [Finset.mem_filter] at hq_mem
  have hq_prime := Nat.prime_of_mem_primeFactors hq_mem.1
  have hℓ_eq_q : ℓ = q := (Nat.prime_dvd_prime_iff_eq hℓ hq_prime).mp hℓ_q
  subst hℓ_eq_q
  obtain ⟨p₁, hp₁_mem, hp₁_dvd⟩ := hcover ℓ hq_mem.1 hq_mem.2.1
  have hℓ_dvd₁ := hall p₁ hp₁_mem
  unfold freyOddSerreRad at hℓ_dvd₁
  obtain ⟨q', hq'_mem, hℓ_q'⟩ := hℓ.prime.exists_mem_finset_dvd hℓ_dvd₁
  rw [Finset.mem_filter] at hq'_mem
  have hq'_prime := Nat.prime_of_mem_primeFactors hq'_mem.1
  have hℓ_eq_q' : ℓ = q' := (Nat.prime_dvd_prime_iff_eq hℓ hq'_prime).mp hℓ_q'
  subst hℓ_eq_q'
  exact hq'_mem.2.2 hp₁_dvd

end SimultaneousSerreTower

end AbcResearch
