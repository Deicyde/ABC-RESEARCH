import Mathlib
import AbcResearch.Geometry.FreyRealPeriodAndFaltingsHeight

/-!
# 모듈 66: $\Gamma_0(N)$ 정확한 지수 공식 $[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(N)] = \psi(N)$ 및 Goldfeld–Szpiro / Rankin–Selberg 모듈러 차수 `abc` 환원 (`FreyGamma0IndexAndGoldfeldSzpiro`)

## 수학적 목표 (`sorry` 0개, 표준 공리만 사용)
Mathlib의 공식 합동 부분군 `CongruenceSubgroup.Gamma0 N` 위에서 모듈러 곡선 $X_0(N)$의
정확한 쌍곡 면적·지수를 결정하는 Dedekind $\psi$ 정리와 Goldfeld–Szpiro 모듈러 차수 환원을
100% 바닥부터 형식 증명한다:

1. **Dedekind $\psi$ 함수의 정확한 산술 이론 (`dedekindPsi`)**:
   $$\psi(N) := \prod_{p \mid N} p^{v_p(N) - 1} (p + 1)$$
   - `dedekindPsi_one`, `dedekindPsi_prime_pow`, `dedekindPsi_mul_coprime`, `dedekindPsi_squarefree`,
   - 전역 극소 Frey 도체 $N = \operatorname{rad}((a/16)bc)$에서의 정확한 값:
     $$\psi(N(E^{\min}_{a,b})) = \prod_{p \mid (a/16)bc} (p + 1),$$
   - 초등적·무-PNT 유효 상계 (`dedekindPsi_le_rpow`):
     $$\forall \varepsilon > 0,\ \exists K > 0,\ \forall N \ge 1,\quad \psi(N) \le K \cdot N^{1 + \varepsilon}.$$

2. **사영직선 $\mathbb{P}^1(\mathbb{Z}/N\mathbb{Z})$ 및 공식 Mathlib $\Gamma_0(N)$ 지수 정리 (`Gamma0_index_eq_dedekindPsi`)**:
   - 초등 서로소 올림 보조정리 (`exists_coprime_lift_mod`): 모든 원시 열벡터 $(a, b) \in (\mathbb{Z}/N\mathbb{Z})^2$는
     $\operatorname{SL}_2(\mathbb{Z})$의 첫 번째 열로 정확히 올려진다.
   - 정확한 잉여류 전단사 (`SL2_quot_Gamma0_equiv_P1ZMod`):
     $$\operatorname{SL}_2(\mathbb{Z}) / \Gamma_0(N) \;\simeq\; \mathbb{P}^1(\mathbb{Z}/N\mathbb{Z}).$$
   - 중국인의 나머지 정리 분해 (`P1ZMod_mul_equiv`) 및 소수 거듭제곱 분해 (`P1ZMod_prime_pow_equiv`:
     $\mathbb{P}^1(\mathbb{Z}/p^k\mathbb{Z}) \simeq \mathbb{Z}/p^k\mathbb{Z} \oplus \mathbb{Z}/p^{k-1}\mathbb{Z}$)로
     **모든 $N \ge 1$에 대해 Mathlib 공식 `(CongruenceSubgroup.Gamma0 N).index = dedekindPsi N`** 증명!
   - 특히 Frey 도체에서:
     $$[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(N(E^{\min}_{a,b}))] = \prod_{p \mid (a/16)bc} (p + 1).$$

3. **Goldfeld–Szpiro / Frey–Murty 모듈러 차수 환원 (`goldfeldSzpiro_and_hoffsteinLockhart_implies_abc`, `abc_implies_goldfeldSzpiro_for_frey`)**:
   - 모듈 64의 `ModularParametrizationData` (Shimura–Zagier 항등식
     $\deg(\varphi_E) \cdot \operatorname{Area}(E^{\min}) = 4\pi^2 c_E^2 \langle f_E, f_E \rangle_{\Gamma_0(N)}$)과
     $\Gamma_0(N)$ 지수 상계 $\psi(N) \le K_\varepsilon N^{1+\varepsilon}$을 결합하여:
     - **Goldfeld–Szpiro 추측 ($\deg(\varphi_E) \le K_\varepsilon R^{2+\varepsilon}$) + Hoffstein–Lockhart Petersson 노름 하계 ($\langle f_E, f_E \rangle \ge c_\varepsilon R^{1-\varepsilon}$) $\implies$ `AbcConjecture`**!
     - **`AbcConjecture` + Rankin–Selberg Petersson 상계 ($\langle f_E, f_E \rangle \le C_\varepsilon \psi(N) R^\varepsilon$) + Manin 상수 상계 $\implies$ Goldfeld–Szpiro 추측 ($\deg(\varphi_E) \le K_\varepsilon R^{2+\varepsilon}$)**!
-/

namespace AbcResearch

section FreyGamma0IndexAndGoldfeldSzpiro

open Matrix Finset Real
open scoped MatrixGroups

/-! ## Section 1: Dedekind $\psi$ 함수와 무-PNT 유효 상계 $\psi(N) \le K_\varepsilon N^{1+\varepsilon}$ -/

/-- Dedekind 산술 함수 $\psi(N) = \prod_{p \mid N} p^{v_p(N) - 1} (p + 1) = [\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(N)]$. -/
def dedekindPsi (N : ℕ) : ℕ :=
  ∏ p ∈ N.primeFactors, p ^ (N.factorization p - 1) * (p + 1)

theorem dedekindPsi_one : dedekindPsi 1 = 1 := by
  simp [dedekindPsi]

theorem dedekindPsi_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    dedekindPsi (p ^ k) = p ^ (k - 1) * (p + 1) := by
  dsimp only [dedekindPsi]
  rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]

theorem dedekindPsi_mul_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : m.Coprime n) :
    dedekindPsi (m * n) = dedekindPsi m * dedekindPsi n := by
  dsimp only [dedekindPsi]
  have hdisj : Disjoint m.primeFactors n.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpm hpn
    have hp := Nat.prime_of_mem_primeFactors hpm
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpm) (Nat.dvd_of_mem_primeFactors hpn))
  rw [Nat.primeFactors_mul (by omega) (by omega), Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnotn : p ∉ n.primeFactors := Finset.disjoint_left.mp hdisj hp
    have hn0 : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hn0, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnotm : p ∉ m.primeFactors := Finset.disjoint_right.mp hdisj hp
    have hm0 : m.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hm0, zero_add]

theorem dedekindPsi_ge_self {N : ℕ} (hN : 1 ≤ N) : N ≤ dedekindPsi N := by
  have hfac := Nat.prod_factorization_pow_eq_self (by omega : N ≠ 0)
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  conv_lhs => rw [← hfac]
  dsimp only [dedekindPsi]
  refine Finset.prod_le_prod fun p hp => ?_
  have hk1 : 1 ≤ N.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hpow : p ^ N.factorization p = p ^ (N.factorization p - 1) * p := by
    conv_lhs => rw [show N.factorization p = (N.factorization p - 1) + 1 by omega, pow_succ]
  rw [hpow]
  exact Nat.mul_le_mul_left _ (Nat.le_succ p)

private lemma prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h; exact absurd h hp.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hpi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

theorem dedekindPsi_rad {m : ℕ} (_hm : 1 ≤ m) :
    dedekindPsi (rad m) = ∏ p ∈ m.primeFactors, (p + 1) := by
  dsimp only [dedekindPsi, rad]
  have hpf : (∏ p ∈ m.primeFactors, p).primeFactors = m.primeFactors := by
    ext q
    simp only [Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨hq, hdvd, _⟩
      obtain ⟨p, hp, hqp⟩ := prime_dvd_finset_prod hq hdvd
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_pr).mp hqp
      rw [heq]; exact Nat.mem_primeFactors.mp hp
    · rintro ⟨hq_pr, hdvd, hm0⟩
      have hq_mem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hdvd, hm0⟩
      refine ⟨hq_pr, Finset.dvd_prod_of_mem id hq_mem, (Finset.prod_pos fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).pos).ne'⟩
  rw [hpf]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hfac1 : (∏ q ∈ m.primeFactors, q).factorization p = 1 := by
    have hprod_ne : ∀ q ∈ m.primeFactors, q ≠ 0 := fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
    rw [Nat.factorization_prod hprod_ne]
    have hsum_apply : ∀ (s : Finset ℕ) (g : ℕ → ℕ →₀ ℕ), (∑ q ∈ s, g q) p = ∑ q ∈ s, g q p := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
    rw [hsum_apply, Finset.sum_eq_single p]
    · exact (Nat.prime_of_mem_primeFactors hp).factorization_self
    · intro q hq hqp
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      exact Finsupp.notMem_support_iff.mp (by
        rw [Nat.support_factorization, hq_pr.primeFactors, Finset.mem_singleton]
        exact Ne.symm hqp)
    · intro hnot; exact absurd hp hnot
  rw [hfac1]; simp

/-- **정리 66.1 (`dedekindPsi_freyMinConductor`)**:
전역 극소 Frey 도체 $N = N(E^{\min}_{a,b}) = \operatorname{rad}((a/16)bc)$에 대해
$$\psi(N(E^{\min}_{a,b})) = \prod_{p \mid (a/16) b c} (p + 1)!$$ -/
theorem dedekindPsi_freyMinConductor {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha16 : 16 ∣ a) (hb4 : b % 4 = 1) (habc : a + b = c) :
    dedekindPsi (freyMinConductor a b) = ∏ p ∈ ((a / 16) * b * c).primeFactors, (p + 1) := by
  rw [freyMinConductor_eq_rad ha hb ha16 hb4 habc]
  have ha' : 1 ≤ a / 16 := by rcases ha16 with ⟨a', rfl⟩; omega
  have hc : 1 ≤ c := by omega
  have hpos : 0 < (a / 16) * b * c := by positivity
  exact dedekindPsi_rad hpos

private lemma real_prod_le_prod_aux {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hprod_nn (le_trans hfa hfga)

private lemma real_prod_rpow_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- **정리 66.2 (`dedekindPsi_le_rpow` — 무-PNT 초등 유효 상계 $\psi(N) \le K_\varepsilon N^{1+\varepsilon}$)**:
임의의 $\varepsilon > 0$에 대해 유효 상수 $K = 2^{\lceil 2^{1/\varepsilon}\rceil} > 0$이 존재하여,
모든 $N \ge 1$에 대해 $(\psi(N) : \mathbb{R}) \le K \cdot N^{1 + \varepsilon}$이 성립한다! -/
theorem dedekindPsi_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → (dedekindPsi N : ℝ) ≤ K * (N : ℝ) ^ (1 + ε) := by
  set M : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε))
  refine ⟨(2 : ℝ) ^ M, by positivity, ?_⟩
  intro N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  -- Express `(dedekindPsi N : ℝ) / (N : ℝ) = ∏ p ∈ N.primeFactors, ((p + 1) / p)`!
  have hfac := Nat.prod_factorization_pow_eq_self (by omega : N ≠ 0)
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  have hpsi_eq : (dedekindPsi N : ℝ) = (N : ℝ) * ∏ p ∈ N.primeFactors, (((p : ℝ) + 1) / (p : ℝ)) := by
    have h1 : (dedekindPsi N : ℝ) =
        ∏ p ∈ N.primeFactors, ((p : ℝ) ^ (N.factorization p - 1) * ((p : ℝ) + 1)) := by
      dsimp only [dedekindPsi]; push_cast; rfl
    have h2 : (N : ℝ) = ∏ p ∈ N.primeFactors, (p : ℝ) ^ (N.factorization p) := by
      conv_lhs => rw [← hfac]
      push_cast; rfl
    rw [h1, h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pr.ne_zero
    have hk1 : 1 ≤ N.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    have hpow : (p : ℝ) ^ (N.factorization p) = (p : ℝ) ^ (N.factorization p - 1) * (p : ℝ) := by
      conv_lhs => rw [show N.factorization p = (N.factorization p - 1) + 1 by omega, pow_succ]
    rw [hpow]; field_simp [hp_ne]
  -- Bound each factor `(p + 1) / p`: `≤ p^ε` if `M ≤ p`, and `≤ 2 * p^ε` if `p < M`!
  have hrad_le_N : (rad N : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  have hprod_le : ∏ p ∈ N.primeFactors, (((p : ℝ) + 1) / (p : ℝ)) ≤
      (2 : ℝ) ^ M * (N : ℝ) ^ ε := by
    let S_lo : Finset ℕ := N.primeFactors.filter (fun p => p < M)
    let S_hi : Finset ℕ := N.primeFactors.filter (fun p => M ≤ p)
    have hunion : N.primeFactors = S_lo ∪ S_hi := by
      ext p; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp; by_cases h : p < M
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hlo_card : S_lo.card ≤ M := by
      have hsub : S_lo ⊆ Finset.range M := fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      simpa [Finset.card_range] using Finset.card_le_card hsub
    have hlo_le : ∏ p ∈ S_lo, (((p : ℝ) + 1) / (p : ℝ)) ≤ (2 : ℝ) ^ M * ∏ p ∈ S_lo, (p : ℝ) ^ ε := by
      have h1 : ∏ p ∈ S_lo, (((p : ℝ) + 1) / (p : ℝ)) ≤ ∏ _p ∈ S_lo, (2 : ℝ) := by
        refine real_prod_le_prod_aux (fun _ _ => by positivity) fun p hp => ?_
        have hp_pos : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le
        rw [div_le_iff₀ (by linarith)]; linarith
      have h2 : (2 : ℝ) ^ S_lo.card ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hlo_card
      have h3 : (1 : ℝ) ≤ ∏ p ∈ S_lo, (p : ℝ) ^ ε := by
        have h := real_prod_le_prod_aux (s := S_lo) (f := fun _ => (1 : ℝ)) (g := fun p => (p : ℝ) ^ ε)
          (fun _ _ => zero_le_one) (fun p hp => Real.one_le_rpow
            (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le) hε.le)
        simpa using h
      rw [Finset.prod_const] at h1
      nlinarith [h1, h2, h3, show (0 : ℝ) ≤ (2 : ℝ) ^ M by positivity]
    have hhi_le : ∏ p ∈ S_hi, (((p : ℝ) + 1) / (p : ℝ)) ≤ ∏ p ∈ S_hi, (p : ℝ) ^ ε := by
      refine real_prod_le_prod_aux (fun _ _ => by positivity) fun p hp => ?_
      have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp_geM : M ≤ p := (Finset.mem_filter.mp hp).2
      have hp_ge_2eps : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hp_geM)
      have h2_le_peps : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        have h := Real.rpow_le_rpow (by positivity) hp_ge_2eps hε.le
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε.ne', Real.rpow_one] at h
        exact h
      have hle2 : ((p : ℝ) + 1) / (p : ℝ) ≤ 2 := by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.one_lt.le
        rw [div_le_iff₀ (by linarith)]; linarith
      exact le_trans hle2 h2_le_peps
    have hhi_nn : 0 ≤ ∏ p ∈ S_hi, (((p : ℝ) + 1) / (p : ℝ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hmul : ∏ p ∈ N.primeFactors, (((p : ℝ) + 1) / (p : ℝ)) ≤
        (2 : ℝ) ^ M * ∏ p ∈ N.primeFactors, (p : ℝ) ^ ε := by
      rw [hunion, Finset.prod_union hdisj, Finset.prod_union hdisj]
      have h := mul_le_mul hlo_le hhi_le hhi_nn (by positivity)
      linarith [h, show ((2 : ℝ) ^ M * ∏ p ∈ S_lo, (p : ℝ) ^ ε) * (∏ p ∈ S_hi, (p : ℝ) ^ ε) =
        (2 : ℝ) ^ M * ((∏ p ∈ S_lo, (p : ℝ) ^ ε) * (∏ p ∈ S_hi, (p : ℝ) ^ ε)) by ring]
    have hrad_eps : ∏ p ∈ N.primeFactors, (p : ℝ) ^ ε ≤ (N : ℝ) ^ ε := by
      rw [← real_prod_rpow_aux N.primeFactors (fun p => (p : ℝ)) ε (fun _ _ => Nat.cast_nonneg _)]
      have heq : (∏ p ∈ N.primeFactors, (p : ℝ)) = (rad N : ℝ) := by dsimp only [rad]; push_cast; rfl
      rw [heq]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le_N hε.le
    exact le_trans hmul (mul_le_mul_of_nonneg_left hrad_eps (by positivity))
  rw [hpsi_eq, Real.rpow_add hN_pos, Real.rpow_one]
  have h := mul_le_mul_of_nonneg_left hprod_le hN_pos.le
  linarith [h, show (N : ℝ) * ((2 : ℝ) ^ M * (N : ℝ) ^ ε) = (2 : ℝ) ^ M * ((N : ℝ) * (N : ℝ) ^ ε) by ring]

/-! ## Section 2: 사영직선 $\mathbb{P}^1(\mathbb{Z}/N\mathbb{Z})$와 공식 Mathlib $\Gamma_0(N)$ 지수 정리 -/

section Gamma0Index

/-- $\mathbb{Z}/N\mathbb{Z}$ 위의 원시 열벡터 집합: $\{(a, b) \in (\mathbb{Z}/N\mathbb{Z})^2 \mid \exists c, d,\ a d - b c = 1\}$. -/
def PrimCol (N : ℕ) : Type :=
  { v : ZMod N × ZMod N // ∃ c d : ZMod N, v.1 * d - v.2 * c = 1 }

/-- 단위원 곱 동치관계: $v \sim w \iff \exists u \in (\mathbb{Z}/N\mathbb{Z})^\times,\ u \cdot v = w$. -/
def p1Rel (N : ℕ) (v w : PrimCol N) : Prop :=
  ∃ u : (ZMod N)ˣ, (u : ZMod N) * v.1.1 = w.1.1 ∧ (u : ZMod N) * v.1.2 = w.1.2

def p1Setoid (N : ℕ) : Setoid (PrimCol N) where
  r := p1Rel N
  iseqv :=
    ⟨fun v => ⟨1, by simp, by simp⟩,
     fun ⟨u, h1, h2⟩ => ⟨u⁻¹, by rw [← h1, ← mul_assoc, Units.inv_mul, one_mul],
                               by rw [← h2, ← mul_assoc, Units.inv_mul, one_mul]⟩,
     fun ⟨u₁, h1a, h1b⟩ ⟨u₂, h2a, h2b⟩ => ⟨u₂ * u₁,
       by rw [Units.val_mul, mul_assoc, h1a, h2a],
       by rw [Units.val_mul, mul_assoc, h1b, h2b]⟩⟩

/-- 유한 사영직선 $\mathbb{P}^1(\mathbb{Z}/N\mathbb{Z})$. -/
def P1ZMod (N : ℕ) : Type := Quotient (p1Setoid N)

/-- **보조정리 66.3 (`exists_coprime_lift_mod` — 초등 서로소 올림 정리)**:
임의의 $N \ge 1$과 원시 열벡터 $v \in \mathrm{PrimCol}(N)$에 대해,
첫 번째 열이 $v \pmod N$과 일치하는 행렬 $\gamma \in \operatorname{SL}_2(\mathbb{Z})$가 존재한다! -/
theorem exists_coprime_lift_mod {N : ℕ} (hN : 1 ≤ N) (v : PrimCol N) :
    ∃ γ : SL(2, ℤ), (γ 0 0 : ZMod N) = v.1.1 ∧ (γ 1 0 : ZMod N) = v.1.2 := by
  have : NeZero N := ⟨by omega⟩
  let a₀ : ℤ := (v.1.1.val : ℤ)
  let b₀ : ℤ := (v.1.2.val : ℤ)
  let a₁ : ℤ := if a₀ = 0 then (N : ℤ) else a₀
  have ha₁_ne : a₁ ≠ 0 := by
    dsimp only [a₁]; split_ifs with h0
    · exact_mod_cast (by omega : N ≠ 0)
    · exact h0
  have ha₁_mod : (a₁ : ZMod N) = v.1.1 := by
    dsimp only [a₁]; split_ifs with h0
    · have h0' : v.1.1.val = 0 := Int.natCast_eq_zero.mp h0
      rw [Int.cast_natCast, ZMod.natCast_self]
      have hval := ZMod.natCast_zmod_val v.1.1
      rw [h0', Nat.cast_zero] at hval
      exact hval
    · dsimp only [a₀]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  let S_filt : Finset ℕ := a₁.natAbs.primeFactors.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ b₀))
  let k : ℕ := ∏ p ∈ S_filt, p
  let b₁ : ℤ := b₀ + (k : ℤ) * (N : ℤ)
  have hb₁_mod : (b₁ : ZMod N) = v.1.2 := by
    simp [b₁, b₀]
  have hgcd : Int.gcd a₁ b₁ = 1 := by
    by_contra hne1
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hp_a₁_nat : p ∣ a₁.natAbs := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
    have hp_b₁_nat : p ∣ b₁.natAbs := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
    have hp_a₁ : (p : ℤ) ∣ a₁ := Int.natCast_dvd.mpr hp_a₁_nat
    have hp_b₁ : (p : ℤ) ∣ b₁ := Int.natCast_dvd.mpr hp_b₁_nat
    by_cases hpb₀ : (p : ℤ) ∣ b₀
    · have hp_kN_int : (p : ℤ) ∣ (k : ℤ) * (N : ℤ) := by
        have : (k : ℤ) * (N : ℤ) = b₁ - b₀ := by dsimp only [b₁]; ring
        rw [this]; exact dvd_sub hp_b₁ hpb₀
      have hp_kN : p ∣ k * N := by
        have : ((p : ℤ) ∣ ((k * N : ℕ) : ℤ)) := by push_cast; exact hp_kN_int
        exact Int.natCast_dvd_natCast.mp this
      have hp_not_k : ¬ p ∣ k := by
        intro hpk
        obtain ⟨q, hq_mem, hpq⟩ := prime_dvd_finset_prod hp_pr hpk
        have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq_mem).1
        have hq_ndvd := (Finset.mem_filter.mp hq_mem).2
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hpq
        exact hq_ndvd (heq ▸ hpb₀)
      have hp_N : p ∣ N := (hp_pr.dvd_mul.mp hp_kN).resolve_left hp_not_k
      rcases v.2 with ⟨c, d, hcd⟩
      let c₀ : ℤ := (c.val : ℤ)
      let d₀ : ℤ := (d.val : ℤ)
      have hmod1 : ((a₁ * d₀ - b₀ * c₀ - 1 : ℤ) : ZMod N) = 0 := by
        push_cast
        have hc₀ : (c₀ : ZMod N) = c := by dsimp only [c₀]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        have hd₀ : (d₀ : ZMod N) = d := by dsimp only [d₀]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        have hb₀' : (b₀ : ZMod N) = v.1.2 := by dsimp only [b₀]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        rw [ha₁_mod, hb₀', hc₀, hd₀, hcd, sub_self]
      have hN_dvd : (N : ℤ) ∣ (a₁ * d₀ - b₀ * c₀ - 1) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod1
      have hp_sub : (p : ℤ) ∣ (a₁ * d₀ - b₀ * c₀ - 1) :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hp_N) hN_dvd
      have hp_lin : (p : ℤ) ∣ (a₁ * d₀ - b₀ * c₀) :=
        dvd_sub (dvd_mul_of_dvd_left hp_a₁ d₀) (dvd_mul_of_dvd_left hpb₀ c₀)
      have hp_1 : (p : ℤ) ∣ 1 := by
        have : (1 : ℤ) = (a₁ * d₀ - b₀ * c₀) - (a₁ * d₀ - b₀ * c₀ - 1) := by ring
        rw [this]; exact dvd_sub hp_lin hp_sub
      exact hp_pr.not_dvd_one (Int.natCast_dvd_natCast.mp hp_1)
    · have hp_mem : p ∈ S_filt :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hp_a₁_nat, Int.natAbs_ne_zero.mpr ha₁_ne⟩, hpb₀⟩
      have hp_k : p ∣ k := Finset.dvd_prod_of_mem id hp_mem
      have hp_kN : (p : ℤ) ∣ (k : ℤ) * (N : ℤ) :=
        dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hp_k) (N : ℤ)
      have : b₀ = b₁ - (k : ℤ) * (N : ℤ) := by dsimp only [b₁]; ring
      exact hpb₀ (this ▸ dvd_sub hp_b₁ hp_kN)
  have hbez := Int.gcd_eq_gcd_ab a₁ b₁
  rw [hgcd, Nat.cast_one] at hbez
  refine ⟨⟨!![a₁, -Int.gcdB a₁ b₁; b₁, Int.gcdA a₁ b₁], ?_⟩, ?_, ?_⟩
  · simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · simpa using ha₁_mod
  · simpa using hb₁_mod

/-- 행렬 $\gamma \in \operatorname{SL}_2(\mathbb{Z})$의 첫 번째 열을 $\mathbb{P}^1(\mathbb{Z}/N\mathbb{Z})$로 보내는 사상. -/
def sl2ToP1 (N : ℕ) (γ : SL(2, ℤ)) : P1ZMod N :=
  Quotient.mk (p1Setoid N)
    ⟨((γ 0 0 : ZMod N), (γ 1 0 : ZMod N)),
     ⟨(γ 0 1 : ZMod N), (γ 1 1 : ZMod N), by
        have hdet : (γ.val.det : ZMod N) = 1 := by rw [γ.property, Int.cast_one]
        rw [Matrix.det_fin_two] at hdet
        simpa [mul_comm] using hdet⟩⟩

/-- **정리 66.4 (`SL2_quot_Gamma0_equiv_P1ZMod` — 정확한 잉여류 전단사 $\operatorname{SL}_2(\mathbb{Z})/\Gamma_0(N) \simeq \mathbb{P}^1(\mathbb{Z}/N\mathbb{Z})$)**:
모든 $N \ge 1$에 대해 $\gamma \mapsto [\gamma e_1]$은 Mathlib 공식 잉여류 공간
`SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N`과 `P1ZMod N` 사이의 정확한 전단사를 유도한다! -/
noncomputable def SL2_quot_Gamma0_equiv_P1ZMod {N : ℕ} (hN : 1 ≤ N) :
    (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) ≃ P1ZMod N := by
  have hiff : ∀ γ₁ γ₂ : SL(2, ℤ),
      sl2ToP1 N γ₁ = sl2ToP1 N γ₂ ↔ γ₁⁻¹ * γ₂ ∈ CongruenceSubgroup.Gamma0 N := by
    intro γ₁ γ₂
    dsimp only [sl2ToP1]
    rw [CongruenceSubgroup.Gamma0_mem]
    refine Iff.trans ⟨Quotient.exact, Quotient.sound⟩ ?_
    change p1Rel N _ _ ↔ _
    have hdet1 : (γ₁ 0 0 : ZMod N) * (γ₁ 1 1 : ZMod N) - (γ₁ 0 1 : ZMod N) * (γ₁ 1 0 : ZMod N) = 1 := by
      have h : (γ₁.val.det : ZMod N) = 1 := by rw [γ₁.property, Int.cast_one]
      rw [Matrix.det_fin_two] at h; simpa using h
    have hdet2 : (γ₂ 0 0 : ZMod N) * (γ₂ 1 1 : ZMod N) - (γ₂ 0 1 : ZMod N) * (γ₂ 1 0 : ZMod N) = 1 := by
      have h : (γ₂.val.det : ZMod N) = 1 := by rw [γ₂.property, Int.cast_one]
      rw [Matrix.det_fin_two] at h; simpa using h
    have hmul10 : (((γ₁⁻¹ * γ₂ : SL(2, ℤ)) 1 0 : ℤ) : ZMod N) =
        -(γ₁ 1 0 : ZMod N) * (γ₂ 0 0 : ZMod N) + (γ₁ 0 0 : ZMod N) * (γ₂ 1 0 : ZMod N) := by
      have hinv := Matrix.SpecialLinearGroup.SL2_inv_expl γ₁
      have hm := (Matrix.two_mul_expl (γ₁⁻¹).val γ₂.val).2.2.1
      change (((γ₁⁻¹).val * γ₂.val) 1 0 : ZMod N) = _
      rw [hm, hinv]
      simp [Matrix.of_apply]
    rw [hmul10]
    constructor
    · rintro ⟨u, hu1, hu2⟩
      dsimp only at hu1 hu2
      rw [← hu1, ← hu2]; ring
    · intro hzero
      have hcross : (γ₁ 0 0 : ZMod N) * (γ₂ 1 0 : ZMod N) = (γ₁ 1 0 : ZMod N) * (γ₂ 0 0 : ZMod N) := by
        linear_combination hzero
      let u : ZMod N := (γ₁ 1 1 : ZMod N) * (γ₂ 0 0 : ZMod N) - (γ₁ 0 1 : ZMod N) * (γ₂ 1 0 : ZMod N)
      let u' : ZMod N := (γ₂ 1 1 : ZMod N) * (γ₁ 0 0 : ZMod N) - (γ₂ 0 1 : ZMod N) * (γ₁ 1 0 : ZMod N)
      have hu1 : u * (γ₁ 0 0 : ZMod N) = (γ₂ 0 0 : ZMod N) := by
        dsimp only [u]
        linear_combination (γ₂ 0 0 : ZMod N) * hdet1 - (γ₁ 0 1 : ZMod N) * hcross
      have hu2 : u * (γ₁ 1 0 : ZMod N) = (γ₂ 1 0 : ZMod N) := by
        dsimp only [u]
        linear_combination (γ₂ 1 0 : ZMod N) * hdet1 - (γ₁ 1 1 : ZMod N) * hcross
      have huu' : u * u' = 1 := by
        have h1 : u * u' = (γ₂ 1 1 : ZMod N) * (u * (γ₁ 0 0 : ZMod N)) -
            (γ₂ 0 1 : ZMod N) * (u * (γ₁ 1 0 : ZMod N)) := by dsimp only [u']; ring
        rw [h1, hu1, hu2]
        linear_combination hdet2
      exact ⟨⟨u, u', huu', by rw [mul_comm, huu']⟩, hu1, hu2⟩
  let f : (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) → P1ZMod N :=
    Quotient.lift (sl2ToP1 N) (fun γ₁ γ₂ hrel => (hiff γ₁ γ₂).mpr (by
      have h := QuotientGroup.leftRel_apply.mp hrel
      exact h))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    refine Quotient.inductionOn₂' x y (fun γ₁ γ₂ h => ?_) hxy
    exact QuotientGroup.eq.mpr ((hiff γ₁ γ₂).mp h)
  · intro z
    refine Quotient.inductionOn' z (fun v => ?_)
    obtain ⟨γ, h00, h10⟩ := exists_coprime_lift_mod hN v
    refine ⟨QuotientGroup.mk γ, ?_⟩
    change sl2ToP1 N γ = Quotient.mk (p1Setoid N) v
    dsimp only [sl2ToP1]
    exact Quotient.sound ⟨1, by simpa using h00, by simpa using h10⟩

/-- `P1ZMod 1`의 원소 개수는 정확히 1이다. -/
theorem P1ZMod_one_card : Nat.card (P1ZMod 1) = 1 := by
  have : Subsingleton (P1ZMod 1) := ⟨fun x y =>
    Quotient.inductionOn₂' x y fun v w => Quotient.sound ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  have : Nonempty (P1ZMod 1) :=
    ⟨Quotient.mk (p1Setoid 1) ⟨(0, 0), ⟨0, 0, Subsingleton.elim _ _⟩⟩⟩
  exact Nat.card_unique

/-- **정리 66.5 (`P1ZMod_mul_equiv` — 중국인의 나머지 정리 곱셈 분해)**:
서로소 $m, n$에 대해 $\mathbb{P}^1(\mathbb{Z}/mn\mathbb{Z}) \simeq \mathbb{P}^1(\mathbb{Z}/m\mathbb{Z}) \times \mathbb{P}^1(\mathbb{Z}/n\mathbb{Z})$! -/
noncomputable def P1ZMod_mul_equiv {m n : ℕ} (hcop : m.Coprime n) :
    P1ZMod (m * n) ≃ P1ZMod m × P1ZMod n := by
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  let toFun_col : PrimCol (m * n) → P1ZMod m × P1ZMod n := fun v =>
    (Quotient.mk (p1Setoid m) ⟨((e v.1.1).1, (e v.1.2).1),
      by rcases v.2 with ⟨c, d, hcd⟩
         refine ⟨(e c).1, (e d).1, ?_⟩
         have h := congrArg (fun x => (e x).1) hcd
         simpa using h⟩,
     Quotient.mk (p1Setoid n) ⟨((e v.1.1).2, (e v.1.2).2),
      by rcases v.2 with ⟨c, d, hcd⟩
         refine ⟨(e c).2, (e d).2, ?_⟩
         have h := congrArg (fun x => (e x).2) hcd
         simpa using h⟩)
  let toFun : P1ZMod (m * n) → P1ZMod m × P1ZMod n :=
    Quotient.lift toFun_col (fun v w ⟨u, hu1, hu2⟩ => by
      dsimp only [toFun_col]
      refine Prod.ext (Quotient.sound ?_) (Quotient.sound ?_)
      · refine ⟨Units.map (RingHom.fst (ZMod m) (ZMod n) |>.comp e.toRingHom).toMonoidHom u, ?_, ?_⟩
        · have h := congrArg (fun x => (e x).1) hu1; simpa using h
        · have h := congrArg (fun x => (e x).1) hu2; simpa using h
      · refine ⟨Units.map (RingHom.snd (ZMod m) (ZMod n) |>.comp e.toRingHom).toMonoidHom u, ?_, ?_⟩
        · have h := congrArg (fun x => (e x).2) hu1; simpa using h
        · have h := congrArg (fun x => (e x).2) hu2; simpa using h)
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · intro x y hxy
    refine Quotient.inductionOn₂' x y (fun v w h => ?_) hxy
    have hm_rel : p1Rel m _ _ := Quotient.exact (congrArg Prod.fst h)
    have hn_rel : p1Rel n _ _ := Quotient.exact (congrArg Prod.snd h)
    rcases hm_rel with ⟨um, hum1, hum2⟩
    rcases hn_rel with ⟨un, hun1, hun2⟩
    let u_prod : (ZMod m × ZMod n)ˣ :=
      ⟨(um.1, un.1), (um.inv, un.inv),
       Prod.ext um.val_inv un.val_inv, Prod.ext um.inv_val un.inv_val⟩
    let u : (ZMod (m * n))ˣ := Units.map e.symm.toRingHom.toMonoidHom u_prod
    refine Quotient.sound ⟨u, ?_, ?_⟩
    · apply e.injective
      ext
      · simpa [u, u_prod] using hum1
      · simpa [u, u_prod] using hun1
    · apply e.injective
      ext
      · simpa [u, u_prod] using hum2
      · simpa [u, u_prod] using hun2
  · rintro ⟨xm, xn⟩
    refine Quotient.inductionOn₂' xm xn (fun vm vn => ?_)
    let v : PrimCol (m * n) :=
      ⟨(e.symm (vm.1.1, vn.1.1), e.symm (vm.1.2, vn.1.2)), by
        rcases vm.2 with ⟨cm, dm, hcm⟩
        rcases vn.2 with ⟨cn, dn, hcn⟩
        refine ⟨e.symm (cm, cn), e.symm (dm, dn), ?_⟩
        apply e.injective
        ext <;> simp [hcm, hcn]⟩
    refine ⟨Quotient.mk (p1Setoid (m * n)) v, ?_⟩
    change toFun_col v = (Quotient.mk (p1Setoid m) vm, Quotient.mk (p1Setoid n) vn)
    dsimp only [toFun_col, v]
    refine Prod.ext (Quotient.sound ⟨1, by simp, by simp⟩) (Quotient.sound ⟨1, by simp, by simp⟩)

/-- **정리 66.6 (`P1ZMod_prime_pow_equiv` — 소수 거듭제곱 분해 $\mathbb{P}^1(\mathbb{Z}/p^k\mathbb{Z}) \simeq \mathbb{Z}/p^k\mathbb{Z} \oplus \mathbb{Z}/p^{k-1}\mathbb{Z}$)**:
모든 소수 $p$와 $k \ge 1$에 대해 $\mathbb{P}^1(\mathbb{Z}/p^k\mathbb{Z})$의 원소 개수는 정확히
$p^k + p^{k-1} = p^{k-1}(p + 1) = \psi(p^k)$이다! -/
noncomputable def P1ZMod_prime_pow_equiv {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (ZMod (p ^ k) ⊕ ZMod (p ^ (k - 1))) ≃ P1ZMod (p ^ k) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  haveI : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
  have hpk_eq : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  let f : ZMod (p ^ k) ⊕ ZMod (p ^ (k - 1)) → P1ZMod (p ^ k)
    | Sum.inl x => Quotient.mk (p1Setoid (p ^ k)) ⟨(1, x), ⟨0, 1, by ring⟩⟩
    | Sum.inr y => Quotient.mk (p1Setoid (p ^ k))
        ⟨((p : ZMod (p ^ k)) * (y.val : ZMod (p ^ k)), 1), ⟨-1, 0, by ring⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro s₁ s₂ hs
    cases s₁ with
    | inl x₁ =>
      cases s₂ with
      | inl x₂ =>
        rcases Quotient.exact hs with ⟨u, hu1, hu2⟩
        dsimp only at hu1 hu2
        rw [mul_one] at hu1
        rw [hu1, one_mul] at hu2
        exact congrArg Sum.inl hu2
      | inr y₂ =>
        rcases Quotient.exact hs with ⟨u, hu1, _⟩
        dsimp only at hu1
        rw [mul_one] at hu1
        -- `u = p * y₂.val` is a unit in `ZMod (p^k)` ⇒ `p` is a unit in `ZMod (p^k)`, impossible!
        have hp_unit : IsUnit (p : ZMod (p ^ k)) := isUnit_of_mul_isUnit_left (hu1.symm ▸ u.isUnit)
        have hnot : ¬ p ∣ p ^ k := (ZMod.isUnit_prime_iff_not_dvd hp).mp hp_unit
        exact absurd (dvd_pow_self p (by omega : k ≠ 0)) hnot
    | inr y₁ =>
      cases s₂ with
      | inl x₂ =>
        rcases Quotient.exact hs with ⟨u, hu1, _⟩
        dsimp only at hu1
        have hp_unit : IsUnit (p : ZMod (p ^ k)) :=
          isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right (hu1.symm ▸ isUnit_one))
        have hnot : ¬ p ∣ p ^ k := (ZMod.isUnit_prime_iff_not_dvd hp).mp hp_unit
        exact absurd (dvd_pow_self p (by omega : k ≠ 0)) hnot
      | inr y₂ =>
        rcases Quotient.exact hs with ⟨u, hu1, hu2⟩
        dsimp only at hu1 hu2
        rw [mul_one] at hu2
        rw [hu2, one_mul] at hu1
        have heq_nat : ((p * y₁.val : ℕ) : ZMod (p ^ k)) = ((p * y₂.val : ℕ) : ZMod (p ^ k)) := by
          push_cast; exact hu1
        have hlt1 : p * y₁.val < p ^ k := by
          rw [hpk_eq]; exact Nat.mul_lt_mul_of_pos_left y₁.val_lt hp.pos
        have hlt2 : p * y₂.val < p ^ k := by
          rw [hpk_eq]; exact Nat.mul_lt_mul_of_pos_left y₂.val_lt hp.pos
        have hval_eq := congrArg ZMod.val heq_nat
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval_eq
        have hy_val : y₁.val = y₂.val := Nat.eq_of_mul_eq_mul_left hp.pos hval_eq
        exact congrArg Sum.inr (ZMod.val_injective _ hy_val)
  · intro z
    refine Quotient.inductionOn' z (fun v => ?_)
    by_cases hu : IsUnit v.1.1
    · rcases hu with ⟨u, hu_eq⟩
      refine ⟨Sum.inl ((u⁻¹ : (ZMod (p ^ k))ˣ) * v.1.2), ?_⟩
      change Quotient.mk (p1Setoid (p ^ k)) _ = Quotient.mk (p1Setoid (p ^ k)) v
      refine Quotient.sound ⟨u, ?_, ?_⟩
      · dsimp only; rw [mul_one, hu_eq]
      · dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]
    · -- `¬ IsUnit v.1.1` in `ZMod (p^k)` ⇒ `p ∣ v.1.1.val` ⇒ `IsUnit v.1.2`!
      have hnot_cop_a : ¬ v.1.1.val.Coprime (p ^ k) := by
        intro hcop; apply hu
        rw [← ZMod.natCast_zmod_val v.1.1]
        exact (ZMod.isUnit_iff_coprime _ _).mpr hcop
      have hp_dvd_a : p ∣ v.1.1.val := by
        by_contra hndvd
        exact hnot_cop_a ((hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k)
      have hv2_unit : IsUnit v.1.2 := by
        by_contra hnot_u2
        have hnot_cop_b : ¬ v.1.2.val.Coprime (p ^ k) := by
          intro hcop; apply hnot_u2
          rw [← ZMod.natCast_zmod_val v.1.2]
          exact (ZMod.isUnit_iff_coprime _ _).mpr hcop
        have hp_dvd_b : p ∣ v.1.2.val := by
          by_contra hndvd
          exact hnot_cop_b ((hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k)
        rcases v.2 with ⟨c, d, hcd⟩
        have hmod : (((v.1.1.val * d.val : ℤ) - (v.1.2.val * c.val : ℤ) - 1 : ℤ) : ZMod (p ^ k)) = 0 := by
          push_cast; simp only [ZMod.natCast_zmod_val, hcd, sub_self]
        have hpk_dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
        have hp_dvd_all : (p : ℤ) ∣ ((v.1.1.val * d.val : ℤ) - (v.1.2.val * c.val : ℤ) - 1) :=
          dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega : k ≠ 0))) hpk_dvd
        have hp_lin : (p : ℤ) ∣ ((v.1.1.val * d.val : ℤ) - (v.1.2.val * c.val : ℤ)) :=
          dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hp_dvd_a) _)
                  (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hp_dvd_b) _)
        have hp_1 : (p : ℤ) ∣ 1 := by
          have : (1 : ℤ) = ((v.1.1.val * d.val : ℤ) - (v.1.2.val * c.val : ℤ)) -
              ((v.1.1.val * d.val : ℤ) - (v.1.2.val * c.val : ℤ) - 1) := by ring
          rw [this]; exact dvd_sub hp_lin hp_dvd_all
        exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp_1)
      rcases hv2_unit with ⟨u, hu_eq⟩
      let a' : ZMod (p ^ k) := (u⁻¹ : (ZMod (p ^ k))ˣ) * v.1.1
      have ha'_not_unit : ¬ IsUnit a' := fun ha'u =>
        hu (isUnit_of_mul_isUnit_right ha'u)
      have hp_dvd_a' : p ∣ a'.val := by
        by_contra hndvd
        apply ha'_not_unit
        rw [← ZMod.natCast_zmod_val a']
        exact (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k)
      rcases hp_dvd_a' with ⟨q, hq_eq⟩
      have hq_lt : q < p ^ (k - 1) := by
        have hlt := a'.val_lt
        rw [hq_eq, hpk_eq] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      refine ⟨Sum.inr (q : ZMod (p ^ (k - 1))), ?_⟩
      change Quotient.mk (p1Setoid (p ^ k)) _ = Quotient.mk (p1Setoid (p ^ k)) v
      refine Quotient.sound ⟨u, ?_, ?_⟩
      · dsimp only
        rw [ZMod.val_natCast_of_lt hq_lt, ← Nat.cast_mul, ← hq_eq, ZMod.natCast_zmod_val]
        dsimp only [a']
        rw [← mul_assoc, Units.mul_inv, one_mul]
      · dsimp only; rw [mul_one, hu_eq]

/-- **정리 66.7 (`P1ZMod_card_eq_dedekindPsi`)**:
모든 $N \ge 1$에 대해 `Nat.card (P1ZMod N) = dedekindPsi N`! -/
theorem P1ZMod_card_eq_dedekindPsi : ∀ N : ℕ, 1 ≤ N → Nat.card (P1ZMod N) = dedekindPsi N := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN
    by_cases hN1 : N = 1
    · subst hN1; rw [P1ZMod_one_card, dedekindPsi_one]
    · obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hN1
      let k : ℕ := N.factorization p
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
        rw [Nat.support_factorization]
        exact Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩))
      let M : ℕ := N / p ^ k
      have hpk_dvd : p ^ k ∣ N := Nat.ordProj_dvd N p
      have hN_eq : N = p ^ k * M := (Nat.mul_div_cancel' hpk_dvd).symm
      have hM1 : 1 ≤ M := by
        have hpk_pos : 0 < p ^ k := pow_pos hp_pr.pos k
        have hpk_le : p ^ k ≤ N := Nat.le_of_dvd hN hpk_dvd
        exact Nat.div_pos hpk_le hpk_pos
      have hcop : (p ^ k).Coprime M := by
        refine (hp_pr.coprime_iff_not_dvd.mpr ?_).pow_left k
        intro hpM
        have hpk1_dvd : p ^ (k + 1) ∣ N := by
          rcases hpM with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          rw [hN_eq, ht, pow_succ]; ring
        have hle := (hp_pr.pow_dvd_iff_le_factorization (by omega : N ≠ 0)).mp hpk1_dvd
        omega
      have hcard_pk : Nat.card (P1ZMod (p ^ k)) = dedekindPsi (p ^ k) := by
        have : NeZero (p ^ k) := ⟨pow_ne_zero k hp_pr.ne_zero⟩
        have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp_pr.ne_zero⟩
        rw [← Nat.card_congr (P1ZMod_prime_pow_equiv hp_pr hk1), Nat.card_sum,
            Nat.card_zmod, Nat.card_zmod, dedekindPsi_prime_pow hp_pr hk1]
        have hk_eq : p ^ k = p ^ (k - 1) * p := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        rw [hk_eq]; ring
      by_cases hM_eq1 : M = 1
      · have hN_pk : N = p ^ k := by rw [hN_eq, hM_eq1, mul_one]
        rw [hN_pk]; exact hcard_pk
      · have hM_lt : M < N := by
          have hpk2 : 2 ≤ p ^ k := le_trans hp_pr.two_le (Nat.le_self_pow (by omega) p)
          nlinarith
        have hcard_M : Nat.card (P1ZMod M) = dedekindPsi M := ih M hM_lt hM1
        conv_lhs => rw [hN_eq]
        rw [Nat.card_congr (P1ZMod_mul_equiv hcop), Nat.card_prod, hcard_pk, hcard_M,
            ← dedekindPsi_mul_coprime (pow_pos hp_pr.pos k) hM1 hcop, ← hN_eq]

/-- **정리 66.8 (`Gamma0_index_eq_dedekindPsi` — Mathlib 공식 `CongruenceSubgroup.Gamma0` 지수 정리!!)**:
모든 $N \ge 1$에 대해 Mathlib 공식 합동 부분군 `CongruenceSubgroup.Gamma0 N`의
$\operatorname{SL}_2(\mathbb{Z})$ 내 지수는 정확히 Dedekind $\psi$ 함수와 같다:
$$[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(N)] = \psi(N) = \prod_{p \mid N} p^{v_p(N) - 1} (p + 1)!$$ -/
theorem Gamma0_index_eq_dedekindPsi {N : ℕ} (hN : 1 ≤ N) :
    (CongruenceSubgroup.Gamma0 N).index = dedekindPsi N := by
  rw [Subgroup.index_eq_card, Nat.card_congr (SL2_quot_Gamma0_equiv_P1ZMod hN),
      P1ZMod_card_eq_dedekindPsi N hN]

/-- **따름정리 66.9 (`Gamma0_freyMinConductor_index`)**:
전역 극소 준안정 Frey 타원곡선 $E^{\min}_{a,b}$의 정확한 산술 도체 $N = N(E^{\min}_{a,b})$에서:
$$[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(N(E^{\min}_{a,b}))] = \prod_{p \mid (a/16) b c} (p + 1)!$$ -/
theorem Gamma0_freyMinConductor_index {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha16 : 16 ∣ a) (hb4 : b % 4 = 1) (habc : a + b = c) :
    (CongruenceSubgroup.Gamma0 (freyMinConductor a b)).index =
      ∏ p ∈ ((a / 16) * b * c).primeFactors, (p + 1) := by
  have hN1 : 1 ≤ freyMinConductor a b := by
    dsimp only [freyMinConductor]; exact rad_pos _
  rw [Gamma0_index_eq_dedekindPsi hN1, dedekindPsi_freyMinConductor ha hb ha16 hb4 habc]

end Gamma0Index

/-! ## Section 3: Goldfeld–Szpiro / Frey–Murty 모듈러 차수 추측 $\longleftrightarrow$ `AbcConjecture` -/

section GoldfeldSzpiroBridge

/-- **Frey 곡선족에 대한 Goldfeld–Szpiro / Frey–Murty 모듈러 차수 추측 (`GoldfeldSzpiroForFrey`)**:
모든 서로소 $a + b = c$의 Frey 곡선 모듈러 매개화 $M_{a,b}$의 차수가
$$\deg(\varphi_{E_{a,b}}) \le K_\varepsilon \cdot \operatorname{rad}(a b c)^{2 + \varepsilon}$$
를 만족한다. -/
def GoldfeldSzpiroForFrey (M : ∀ a b : ℕ, ModularParametrizationData a b) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
      (M a b).degPhi ≤ K * ((rad (a * b * c) : ℝ) ^ (2 + ε))

/-- **Hoffstein–Lockhart Petersson 노름 하계 (`HoffsteinLockhartLowerBound`)**:
$X_0(N)$ 위 비정규화 Petersson 노름 $\langle f_E, f_E \rangle_{\Gamma_0(N)} = \frac{\psi(N)}{8\pi^3} L(\operatorname{Sym}^2 f_E, 2)$의
Hoffstein–Lockhart 하계 $\langle f_E, f_E \rangle_{\Gamma_0(N)} \ge c_\varepsilon \cdot R^{1 - \varepsilon}$. -/
def HoffsteinLockhartLowerBound (M : ∀ a b : ℕ, ModularParametrizationData a b) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
      c₀ * ((rad (a * b * c) : ℝ) ^ (1 - ε)) ≤ (M a b).peterssonNorm

/-- **Rankin–Selberg Petersson 노름 상계 + 유계 Manin 상수 (`RankinSelbergUpperBound`)**:
$X_0(N)$의 지수 $\psi(N) = [\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(N)]$에 비례하는
Petersson 노름 상계 $\langle f_E, f_E \rangle \le C_\varepsilon \cdot \psi(R) \cdot R^\varepsilon$ 및 $c_E \le C_M$. -/
def RankinSelbergUpperBound (M : ∀ a b : ℕ, ModularParametrizationData a b) : Prop :=
  (∃ C_M : ℝ, 1 ≤ C_M ∧ ∀ a b : ℕ, (M a b).maninConst ≤ C_M) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
      (M a b).peterssonNorm ≤
        C₁ * ((CongruenceSubgroup.Gamma0 (rad (a * b * c))).index : ℝ) *
          ((rad (a * b * c) : ℝ) ^ ε))

/-- **정리 66.10 (`goldfeldSzpiro_and_hoffsteinLockhart_implies_abc` — Goldfeld–Szpiro $\implies$ `AbcConjecture`!!)**:
Frey 곡선의 모듈러 차수가 $\deg(\varphi_E) \le K_\varepsilon R^{2 + \varepsilon}$를 만족하고
Petersson 노름이 Hoffstein–Lockhart 하계 $\langle f_E, f_E \rangle \ge c_\varepsilon R^{1 - \varepsilon}$를 만족하면,
**Oesterlé–Masser `AbcConjecture`가 성립한다!** -/
theorem goldfeldSzpiro_and_hoffsteinLockhart_implies_abc
    (M : ∀ a b : ℕ, ModularParametrizationData a b)
    (hGS : GoldfeldSzpiroForFrey M)
    (hHL : HoffsteinLockhartLowerBound M) :
    AbcConjecture := by
  refine modularDegree_petersson_bound_implies_abc ?_
  intro ε hε
  obtain ⟨K, hK_pos, hK⟩ := hGS (ε / 2) (by linarith)
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hHL (ε / 2) (by linarith)
  refine ⟨K / c₀, by positivity, ?_⟩
  intro a b c ha hb hcop habc
  refine ⟨M a b, ?_⟩
  have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hdeg := hK a b c ha hb hcop habc
  have hpet := hc₀ a b c ha hb hcop habc
  have hp_pos : 0 < (M a b).peterssonNorm := (M a b).peterssonNorm_pos
  have hden_pos : 0 < c₀ * (rad (a * b * c) : ℝ) ^ (1 - ε / 2) := by positivity
  calc (M a b).degPhi / (M a b).peterssonNorm
      ≤ (K * (rad (a * b * c) : ℝ) ^ (2 + ε / 2)) / (c₀ * (rad (a * b * c) : ℝ) ^ (1 - ε / 2)) :=
        div_le_div₀ (by positivity) hdeg hden_pos hpet
    _ = (K / c₀) * ((rad (a * b * c) : ℝ) ^ (2 + ε / 2) / (rad (a * b * c) : ℝ) ^ (1 - ε / 2)) := by
        ring
    _ = (K / c₀) * (rad (a * b * c) : ℝ) ^ (1 + ε) := by
        rw [← Real.rpow_sub hR_pos]; congr 2; ring

/-- **정리 66.11 (`abc_implies_goldfeldSzpiro_for_frey` — 역방향 `AbcConjecture` $\implies$ Goldfeld–Szpiro!!)**:
`AbcConjecture`와 $\Gamma_0(R)$ 지수 기반 Rankin–Selberg Petersson 상계(`RankinSelbergUpperBound`)로부터
**Goldfeld–Szpiro 모듈러 차수 추측 $\deg(\varphi_E) \le K_\varepsilon R^{2 + \varepsilon}$**이 따라나온다!
(정리 66.8 `Gamma0_index_eq_dedekindPsi`와 정리 66.2 `dedekindPsi_le_rpow`를 직접 사용!) -/
theorem abc_implies_goldfeldSzpiro_for_frey
    (M : ∀ a b : ℕ, ModularParametrizationData a b)
    (hAbc : AbcConjecture)
    (hRS : RankinSelbergUpperBound M) :
    GoldfeldSzpiroForFrey M := by
  intro ε hε
  obtain ⟨C_M, hCM1, hCM⟩ := hRS.1
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hRS.2 (ε / 3) (by linarith)
  obtain ⟨K_psi, hKpsi_pos, hKpsi⟩ := dedekindPsi_le_rpow (ε / 3) (by linarith)
  obtain ⟨K_abc, hKabc_pos, hKabc⟩ := hAbc (ε / 3) (by linarith)
  refine ⟨C_M ^ 2 * C₁ * K_psi * K_abc, by positivity, ?_⟩
  intro a b c ha hb hcop habc
  have hc_pos_nat : 0 < c := by omega
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos_nat
  have hR_pos_nat : 1 ≤ rad (a * b * c) := rad_pos (a * b * c)
  have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast hR_pos_nat
  have harea_lb := (freyMinArchArea_bounds ha hb habc).1
  have harea_pos : 0 < freyMinArchArea a b := lt_of_lt_of_le (by positivity) harea_lb
  have hsz := (M a b).shimura_zagier_identity
  have hdeg_le : (M a b).degPhi ≤ (c : ℝ) * (M a b).maninConst ^ 2 * (M a b).peterssonNorm := by
    have h4pi2_pos : 0 < 4 * Real.pi ^ 2 := by positivity
    have h1 : (M a b).degPhi * (4 * Real.pi ^ 2 / (c : ℝ)) ≤
        (M a b).degPhi * freyMinArchArea a b :=
      mul_le_mul_of_nonneg_left harea_lb (M a b).degPhi_pos.le
    rw [hsz] at h1
    have h2 : (M a b).degPhi / (c : ℝ) ≤ (M a b).maninConst ^ 2 * (M a b).peterssonNorm := by
      have hmul : ((M a b).degPhi / (c : ℝ)) * (4 * Real.pi ^ 2) ≤
          ((M a b).maninConst ^ 2 * (M a b).peterssonNorm) * (4 * Real.pi ^ 2) := by
        linarith [h1, show (M a b).degPhi * (4 * Real.pi ^ 2 / (c : ℝ)) = ((M a b).degPhi / (c : ℝ)) * (4 * Real.pi ^ 2) by ring,
          show 4 * Real.pi ^ 2 * (M a b).maninConst ^ 2 * (M a b).peterssonNorm =
            ((M a b).maninConst ^ 2 * (M a b).peterssonNorm) * (4 * Real.pi ^ 2) by ring]
      exact le_of_mul_le_mul_right hmul h4pi2_pos
    exact (div_le_iff₀ hc_pos).mp h2 |>.trans (by ring_nf; rfl)
  have hc_lt := (hKabc a b c ha hb hc_pos_nat hcop habc).le
  have hmanin : (M a b).maninConst ^ 2 ≤ C_M ^ 2 :=
    pow_le_pow_left₀ (by linarith [(M a b).maninConst_ge_one]) (hCM a b) 2
  have hpet_le : (M a b).peterssonNorm ≤ C₁ * K_psi * (rad (a * b * c) : ℝ) ^ (1 + 2 * ε / 3) := by
    have h1 := hC₁ a b c ha hb hcop habc
    rw [Gamma0_index_eq_dedekindPsi hR_pos_nat] at h1
    have hpsi := hKpsi (rad (a * b * c)) hR_pos_nat
    calc (M a b).peterssonNorm
        ≤ C₁ * (dedekindPsi (rad (a * b * c)) : ℝ) * (rad (a * b * c) : ℝ) ^ (ε / 3) := h1
      _ ≤ C₁ * (K_psi * (rad (a * b * c) : ℝ) ^ (1 + ε / 3)) * (rad (a * b * c) : ℝ) ^ (ε / 3) := by
          gcongr
      _ = C₁ * K_psi * ((rad (a * b * c) : ℝ) ^ (1 + ε / 3) * (rad (a * b * c) : ℝ) ^ (ε / 3)) := by ring
      _ = C₁ * K_psi * (rad (a * b * c) : ℝ) ^ (1 + 2 * ε / 3) := by
          rw [← Real.rpow_add hR_pos]; congr 2; ring
  have hm_nn : 0 ≤ (M a b).maninConst ^ 2 := sq_nonneg _
  have hp_nn : 0 ≤ (M a b).peterssonNorm := (M a b).peterssonNorm_pos.le
  calc (M a b).degPhi
      ≤ (c : ℝ) * (M a b).maninConst ^ 2 * (M a b).peterssonNorm := hdeg_le
    _ ≤ (K_abc * (rad (a * b * c) : ℝ) ^ (1 + ε / 3)) * C_M ^ 2 *
          (C₁ * K_psi * (rad (a * b * c) : ℝ) ^ (1 + 2 * ε / 3)) := by
        have h12 : (c : ℝ) * (M a b).maninConst ^ 2 ≤ (K_abc * (rad (a * b * c) : ℝ) ^ (1 + ε / 3)) * C_M ^ 2 :=
          mul_le_mul hc_lt hmanin hm_nn (by positivity)
        exact mul_le_mul h12 hpet_le hp_nn (by positivity)
    _ = (C_M ^ 2 * C₁ * K_psi * K_abc) *
          ((rad (a * b * c) : ℝ) ^ (1 + ε / 3) * (rad (a * b * c) : ℝ) ^ (1 + 2 * ε / 3)) := by ring
    _ = (C_M ^ 2 * C₁ * K_psi * K_abc) * (rad (a * b * c) : ℝ) ^ (2 + ε) := by
        rw [← Real.rpow_add hR_pos]; congr 2; ring

end GoldfeldSzpiroBridge

end FreyGamma0IndexAndGoldfeldSzpiro

end AbcResearch
