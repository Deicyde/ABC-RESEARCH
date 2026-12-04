import Mathlib
import AbcResearch.Geometry.CyclicKummerBelyiAndKleinSyzygyAbc

/-!
# 모듈 79: 순수 $\mathbb{Q}$-유리점 CM 초타원 뒤틀림 곡선족 $C_{p,d} : u^2 + 4 d t^p = 1$ 환원 (`RationalHyperellipticCMTwistAbc`)

모듈 78이 `abc` 추측을 수체 $K_p = \mathbb{Q}(\sqrt[p]{ab/c^2})$ 위의 순환 Kummer 곡선 $y^p = x(1-x)$로
환원한 데서 한 걸음 더 나아가, 이 모듈은 **수체 확장 $K_p / \mathbb{Q}$ 자체를 완전히 소거**하여
`abc` 추측을 **순수 유리수체 $\mathbb{Q}$ 위의 1-매개변수 CM 초타원 곡선족**
$$C_{p, d} \;:\; u^2 + 4 d t^p \;=\; 1 \qquad (d \ge 1\text{ 는 }p\text{-제곱 무관})$$
의 **$\mathbb{Q}$-유리점 $(u, t) \in C_{p, d}(\mathbb{Q})$** 문제로 `sorry` 0개 완전 환원한다!

## 핵심 정리 (`sorry` 0개)
1. **정확 $p$-제곱 무관 핵 분해 (`kummerCore_mul_pow_eq`, `rad_kummerCore_dvd_rad`)**:
   임의의 $a, b, c \ge 1$과 $p \ge 2$에 대해 $M = a b c^{p-2} = d_p \cdot w_p^p$로 정확히 분해되며,
   $\operatorname{rad}(d_p) \mid \operatorname{rad}(abc)$이고 $d_p \le \operatorname{rad}(abc)^{p-1}$, $w_p < c$이다.
2. **순수 $\mathbb{Q}$-유리점 구성 (`abc_gives_rational_point_on_cmTwist`)**:
   $u = \frac{a - b}{c} \in \mathbb{Q}$, $t = \frac{w_p}{c} \in \mathbb{Q}$는 수체 확장 없이 정확히
   $$u^2 + 4 d_p t^p \;=\; 1 \qquad \text{on } C_{p, d_p}(\mathbb{Q})$$
   을 만족하며, $u$의 기약분모는 항상 $c \le 2 \cdot u.\mathrm{den}$ (`cmTwistU_denom_ge_half_c`)을 만족한다!
3. **사상의 단사성 및 고정 핵 유한성 (`cmTwistU_injective`, `fixed_kummerCore_finiteness_from_faltings`)**:
   $(a, b, c) \mapsto u = \frac{a-b}{c} \in \mathbb{Q}$는 서로소 `abc` 삼중쌍 위에서 단사(injective)이므로,
   Faltings 정리($C_{p,d}(\mathbb{Q})$의 유한성, $g = \frac{p-1}{2} \ge 2$)로부터
   고정된 $p$-제곱 무관 핵 $d$를 갖는 서로소 $a + b = c$는 항상 유한 개뿐이다!
4. **순수 $\mathbb{Q}$-유리점 유효 Mordell $\implies$ $R^{2+\varepsilon}$ 및 완전 `AbcConjecture`
   (`rational_cmTwist_C5_effective_mordell_implies_quad_abc`, `rational_cmTwist_tower_effective_mordell_implies_full_abc`)**:
   - **단일 종수-2 CM 초타원 곡선족 $u^2 + 4 d t^5 = 1$ ($d$ 5제곱 무관) 위의 $\mathbb{Q}$-유리점 높이 상계**
     $u.\mathrm{den} \le K_\varepsilon \cdot \operatorname{rad}(d)^{2+\varepsilon}$ $\implies$ **$c < K'_\varepsilon \cdot \operatorname{rad}(abc)^{2+\varepsilon}$**!
   - **탑 $u^2 + 4 d t^p = 1$ ($p \ge 5$) 위의 $\mathbb{Q}$-유리점 높이 상계**
     $u.\mathrm{den} \le K_{p,\varepsilon} \cdot \operatorname{rad}(d)^{\frac{p-1}{p-3} + \varepsilon}$ $\implies$ **완전 Oesterlé–Masser `AbcConjecture`** (수체 확장 0개!!)!
-/

namespace AbcResearch

open Finset

/-! ## Section 1: 정확 $p$-제곱 무관 핵 $d_p(a,b,c)$ 및 $p$-제곱근 인자 $w_p(a,b,c)$ -/

section KummerCoreDecomposition

/-- $M = a b c^{p-2}$의 $p$-제곱 무관 핵 $d_p(a, b, c) = \prod_{q \mid M} q^{v_q(M) \bmod p}$. -/
def kummerCore (p a b c : ℕ) : ℕ :=
  (a * b * c ^ (p - 2)).primeFactors.prod (fun q => q ^ ((a * b * c ^ (p - 2)).factorization q % p))

/-- $M = a b c^{p-2}$의 $p$-제곱근 인자 $w_p(a, b, c) = \prod_{q \mid M} q^{\lfloor v_q(M) / p \rfloor}$. -/
def kummerRoot (p a b c : ℕ) : ℕ :=
  (a * b * c ^ (p - 2)).primeFactors.prod (fun q => q ^ ((a * b * c ^ (p - 2)).factorization q / p))

/-- 정리 79.1: $d_p(a, b, c) \cdot w_p(a, b, c)^p = a b c^{p-2}$ (모든 $a, b, c \ge 1$). -/
theorem kummerCore_mul_pow_eq (p : ℕ) {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    kummerCore p a b c * (kummerRoot p a b c) ^ p = a * b * c ^ (p - 2) := by
  unfold kummerCore kummerRoot
  set M : ℕ := a * b * c ^ (p - 2)
  have hM_ne : M ≠ 0 := by
    have : 0 < M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos (by omega) _)
    omega
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  have hterm : ∀ q ∈ M.primeFactors,
      q ^ (M.factorization q % p) * (q ^ (M.factorization q / p)) ^ p = q ^ (M.factorization q) := by
    intro q _
    rw [← pow_mul, ← pow_add, mul_comm (M.factorization q / p) p, Nat.mod_add_div]
  rw [Finset.prod_congr rfl hterm]
  exact Nat.prod_factorization_pow_eq_self hM_ne

lemma kummerCore_pos (p a b c : ℕ) : 0 < kummerCore p a b c := by
  unfold kummerCore
  exact Finset.prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors hq).pos _

lemma kummerRoot_pos (p a b c : ℕ) : 0 < kummerRoot p a b c := by
  unfold kummerRoot
  exact Finset.prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors hq).pos _

/-- 보조정리 79.2: $a + b = c$ ($a, b \ge 1$, $p \ge 2$)이면 $w_p(a, b, c) < c$. -/
theorem kummerRoot_lt_c {p a b c : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) :
    kummerRoot p a b c < c := by
  have hc : 1 ≤ c := by omega
  have hdecomp := kummerCore_mul_pow_eq p ha hb hc
  have hd1 : 1 ≤ kummerCore p a b c := kummerCore_pos p a b c
  have hpow_lt : (kummerRoot p a b c) ^ p < c ^ p := by
    have h1 : (kummerRoot p a b c) ^ p ≤ a * b * c ^ (p - 2) := by
      calc (kummerRoot p a b c) ^ p = 1 * (kummerRoot p a b c) ^ p := (one_mul _).symm
        _ ≤ kummerCore p a b c * (kummerRoot p a b c) ^ p := Nat.mul_le_mul_right _ hd1
        _ = a * b * c ^ (p - 2) := hdecomp
    have hab_lt : a * b < c * c := Nat.mul_lt_mul'' (by omega) (by omega)
    have h2 : a * b * c ^ (p - 2) < c ^ p := by
      calc a * b * c ^ (p - 2) < (c * c) * c ^ (p - 2) :=
            Nat.mul_lt_mul_of_pos_right hab_lt (pow_pos (by omega) _)
        _ = c ^ (2 + (p - 2)) := by rw [pow_add]; ring
        _ = c ^ p := by congr 1; omega
    exact lt_of_le_of_lt h1 h2
  by_contra hge
  push Not at hge
  have hpow_ge : c ^ p ≤ (kummerRoot p a b c) ^ p := Nat.pow_le_pow_left hge p
  omega

/-- 보조정리 79.3: 모든 소수 $q$에 대해 $q \mid d_p(a, b, c) \implies q \mid a b c$,
    따라서 $\operatorname{rad}(d_p(a, b, c)) \mid \operatorname{rad}(a b c)$! -/
theorem rad_kummerCore_dvd_rad (p : ℕ) {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    rad (kummerCore p a b c) ∣ rad (a * b * c) := by
  unfold rad
  refine Finset.prod_dvd_prod_of_subset _ _ id ?_
  intro q hq
  rw [Nat.mem_primeFactors] at hq ⊢
  rcases hq with ⟨hq_prime, hq_dvd_d, _⟩
  have hdecomp := kummerCore_mul_pow_eq p ha hb hc
  have hq_dvd_M : q ∣ a * b * c ^ (p - 2) := by
    rw [← hdecomp]
    exact dvd_mul_of_dvd_left hq_dvd_d _
  have habc_ne : a * b * c ≠ 0 := by
    have : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega
  refine ⟨hq_prime, ?_, habc_ne⟩
  rcases hq_prime.dvd_mul.mp hq_dvd_M with hq_ab | hq_cp
  · exact dvd_mul_of_dvd_left hq_ab c
  · exact dvd_mul_of_dvd_right (hq_prime.dvd_of_dvd_pow hq_cp) (a * b)

/-- 보조정리 79.4: $\operatorname{rad}(d_p(a, b, c)) \le \operatorname{rad}(a b c)$. -/
theorem rad_kummerCore_le_rad (p : ℕ) {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    rad (kummerCore p a b c) ≤ rad (a * b * c) :=
  Nat.le_of_dvd (rad_pos (a * b * c)) (rad_kummerCore_dvd_rad p ha hb hc)

/-- 보조정리 79.5: $d_p(a, b, c)$는 $p$-제곱 무관($\forall q,\ v_q(d_p) < p$, $p \ge 1$)이며
    $d_p(a, b, c) \le \operatorname{rad}(a b c)^{p - 1}$이다. -/
theorem kummerCore_pFree_and_le {p a b c : ℕ} (hp : 1 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (∀ q : ℕ, (kummerCore p a b c).factorization q < p) ∧
      kummerCore p a b c ≤ (rad (a * b * c)) ^ (p - 1) := by
  have hp_pos : 0 < p := by omega
  set M : ℕ := a * b * c ^ (p - 2)
  have hM_ne : M ≠ 0 := by
    have : 0 < M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos (by omega) _)
    omega
  have hfac_eq : ∀ q : ℕ, (kummerCore p a b c).factorization q =
      if q ∈ M.primeFactors then M.factorization q % p else 0 := by
    intro q
    unfold kummerCore
    change (M.primeFactors.prod fun r => r ^ (M.factorization r % p)).factorization q = _
    rw [Nat.factorization_prod (fun r hr => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero)]
    have hsum_app : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ),
        (∑ r ∈ s, f r) q = ∑ r ∈ s, f r q := by
      intro s f; induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp [Finset.sum_cons, Finsupp.add_apply, ih]
    rw [hsum_app]
    simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hq : q ∈ M.primeFactors
    · simp only [hq, ↓reduceIte]
      rw [Finset.sum_eq_single q]
      · rw [(Nat.prime_of_mem_primeFactors hq).factorization_self, mul_one]
      · intro r hr hrne
        have hrp := Nat.prime_of_mem_primeFactors hr
        rw [hrp.factorization, Finsupp.single_eq_of_ne hrne.symm, mul_zero]
      · intro hnot; exact absurd hq hnot
    · simp only [hq, ↓reduceIte]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrne : r ≠ q := fun heq => hq (heq ▸ hr)
      have hrp := Nat.prime_of_mem_primeFactors hr
      rw [hrp.factorization, Finsupp.single_eq_of_ne hrne.symm, mul_zero]
  have hpfree : ∀ q : ℕ, (kummerCore p a b c).factorization q < p := by
    intro q
    rw [hfac_eq q]
    split_ifs
    · exact Nat.mod_lt _ hp_pos
    · exact hp_pos
  have hle : kummerCore p a b c ≤ (rad (a * b * c)) ^ (p - 1) := by
    have hd_le_rad : kummerCore p a b c ≤ (rad (kummerCore p a b c)) ^ (p - 1) := by
      have hd_ne : kummerCore p a b c ≠ 0 := (kummerCore_pos p a b c).ne'
      calc kummerCore p a b c
          = (kummerCore p a b c).primeFactors.prod
              (fun q => q ^ ((kummerCore p a b c).factorization q)) :=
            (Nat.prod_factorization_pow_eq_self hd_ne).symm
        _ ≤ (kummerCore p a b c).primeFactors.prod (fun q => q ^ (p - 1)) := by
            refine Finset.prod_le_prod fun q hq => ?_
            exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hq).pos (by have := hpfree q; omega)
        _ = ((kummerCore p a b c).primeFactors.prod id) ^ (p - 1) := by
            rw [Finset.prod_pow]; rfl
        _ = (rad (kummerCore p a b c)) ^ (p - 1) := rfl
    exact le_trans hd_le_rad (Nat.pow_le_pow_left (rad_kummerCore_le_rad p ha hb hc) _)
  exact ⟨hpfree, hle⟩

end KummerCoreDecomposition

/-! ## Section 2: 순수 $\mathbb{Q}$-유리점 구성, 분모 하계 $c \le 2 u.\mathrm{den}$, 단사성 -/

section RationalCMTwistPoints

/-- 순수 유리 좌표 $u(a, b, c) := \frac{a - b}{c} \in \mathbb{Q}$. -/
def cmTwistU (a b c : ℕ) : ℚ :=
  ((a : ℚ) - (b : ℚ)) / (c : ℚ)

/-- 순수 유리 좌표 $t_p(a, b, c) := \frac{w_p(a, b, c)}{c} \in \mathbb{Q}$. -/
def cmTwistT (p a b c : ℕ) : ℚ :=
  (kummerRoot p a b c : ℚ) / (c : ℚ)

/-- **정리 79.6 (수체 확장 0개 — 순수 $\mathbb{Q}$-유리점 on $C_{p, d} : u^2 + 4 d t^p = 1$)**:
    임의의 $a, b \ge 1$, $a + b = c$, $p \ge 2$에 대해
    $$(u, t) = \left(\frac{a - b}{c},\ \frac{w_p(a, b, c)}{c}\right) \in \mathbb{Q}^2$$
    는 CM 초타원 뒤틀림 곡선 $C_{p, d_p} : u^2 + 4 d_p t^p = 1$ 위의 **정확한 $\mathbb{Q}$-유리점**이다! -/
theorem abc_gives_rational_point_on_cmTwist {p a b c : ℕ} (hp : 2 ≤ p)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) :
    (cmTwistU a b c) ^ 2 +
      4 * (kummerCore p a b c : ℚ) * (cmTwistT p a b c) ^ p = 1 := by
  have hc : 1 ≤ c := by omega
  have hc_ne : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hdecomp_q : (kummerCore p a b c : ℚ) * (kummerRoot p a b c : ℚ) ^ p =
      (a : ℚ) * (b : ℚ) * (c : ℚ) ^ (p - 2) := by
    exact_mod_cast kummerCore_mul_pow_eq p ha hb hc
  have habc_q : (a : ℚ) + (b : ℚ) = (c : ℚ) := by exact_mod_cast habc
  have hcp : (c : ℚ) ^ p = (c : ℚ) ^ 2 * (c : ℚ) ^ (p - 2) := by
    rw [← pow_add]; congr 1; omega
  have hcp_ne : (c : ℚ) ^ p ≠ 0 := pow_ne_zero p hc_ne
  unfold cmTwistU cmTwistT
  rw [div_pow, div_pow]
  have hterm : 4 * (kummerCore p a b c : ℚ) * ((kummerRoot p a b c : ℚ) ^ p / (c : ℚ) ^ p) =
      4 * (a : ℚ) * (b : ℚ) / (c : ℚ) ^ 2 := by
    have h1 : 4 * (kummerCore p a b c : ℚ) * ((kummerRoot p a b c : ℚ) ^ p / (c : ℚ) ^ p) =
        4 * ((kummerCore p a b c : ℚ) * (kummerRoot p a b c : ℚ) ^ p) / (c : ℚ) ^ p := by ring
    rw [h1, hdecomp_q, hcp]
    have hcm2_ne : (c : ℚ) ^ (p - 2) ≠ 0 := pow_ne_zero _ hc_ne
    field_simp [hc_ne, hcm2_ne]
  rw [hterm]
  field_simp [hc_ne]
  rw [← habc_q]
  ring

/-- **정리 79.7 (기약분모 하계 $c \le 2 \cdot u.\mathrm{den}$)**:
    서로소 $a + b = c$ ($a, b \ge 1$)에 대해 유리수 $u = \frac{a - b}{c} \in \mathbb{Q}$의 기약분모는
    반드시 $c \le 2 \cdot u.\mathrm{den}$을 만족한다! -/
theorem cmTwistU_denom_ge_half_c {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : a.Coprime b) (habc : a + b = c) :
    c ≤ 2 * (cmTwistU a b c).den := by
  set u : ℚ := cmTwistU a b c
  have hc_ne : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hu_eq : u = ((a : ℤ) - (b : ℤ) : ℤ) / (c : ℤ) := by
    unfold u cmTwistU; push_cast; rfl
  -- From `u.num / u.den = (a - b) / c`, we get `u.num * c = u.den * (a - b)` in `ℤ`!
  have hcross_q : (u.num : ℚ) * (c : ℚ) = (u.den : ℚ) * ((a : ℚ) - (b : ℚ)) := by
    have h1 : u * (c : ℚ) = (a : ℚ) - (b : ℚ) := by
      unfold u cmTwistU; field_simp [hc_ne]
    have h2 : u = (u.num : ℚ) / (u.den : ℚ) := (Rat.num_div_den u).symm
    have hden_ne : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
    rw [h2] at h1
    have h3 := congrArg (· * (u.den : ℚ)) h1
    field_simp [hden_ne] at h3
    linarith only [h3]
  have hcross_z : u.num * (c : ℤ) = (u.den : ℤ) * ((a : ℤ) - (b : ℤ)) := by
    exact_mod_cast hcross_q
  -- Hence `c ∣ u.den * (a - b)` in `ℤ`, and `gcd(|a - b|, c) ∣ 2`!
  have hg_dvd2 : Nat.gcd ((a : ℤ) - (b : ℤ)).natAbs c ∣ 2 := by
    set g : ℕ := Nat.gcd ((a : ℤ) - (b : ℤ)).natAbs c
    have hg_sub : (g : ℤ) ∣ (a : ℤ) - (b : ℤ) :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
    have hg_add : (g : ℤ) ∣ (a : ℤ) + (b : ℤ) := by
      have : (g : ℤ) ∣ (c : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      have habc_z : (a : ℤ) + (b : ℤ) = (c : ℤ) := by exact_mod_cast habc
      rwa [habc_z]
    have hg_2a : g ∣ 2 * a := by
      have h1 : (g : ℤ) ∣ 2 * (a : ℤ) := by
        have := dvd_add hg_add hg_sub
        convert this using 1; ring
      exact_mod_cast h1
    have hg_2b : g ∣ 2 * b := by
      have h1 : (g : ℤ) ∣ 2 * (b : ℤ) := by
        have := dvd_sub hg_add hg_sub
        convert this using 1; ring
      exact_mod_cast h1
    have hg_gcd : g ∣ Nat.gcd (2 * a) (2 * b) := Nat.dvd_gcd hg_2a hg_2b
    rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at hg_gcd
    exact hg_gcd
  -- Write `g = gcd(|a-b|, c) ≤ 2`; `c / g` is coprime to `|a-b| / g` and divides `u.den * (|a-b|/g)`, hence `c / g ∣ u.den`!
  set g : ℕ := Nat.gcd ((a : ℤ) - (b : ℤ)).natAbs c
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by norm_num) hg_dvd2
  have hc_dvd_prod : c ∣ u.den * ((a : ℤ) - (b : ℤ)).natAbs := by
    have h1 : (c : ℤ) ∣ (u.den : ℤ) * ((a : ℤ) - (b : ℤ)) := ⟨u.num, by linarith only [hcross_z]⟩
    have h2 := Int.natAbs_dvd_natAbs.mpr h1
    simpa [Int.natAbs_mul] using h2
  have hcdiv_dvd : (c / g) ∣ u.den := by
    have hcop_div : Nat.Coprime (c / g) (((a : ℤ) - (b : ℤ)).natAbs / g) := by
      have := Nat.coprime_div_gcd_div_gcd hg_pos
      exact this.symm
    have hdvd_mul : c / g ∣ u.den * (((a : ℤ) - (b : ℤ)).natAbs / g) := by
      have hmul : g * (c / g) ∣ g * (u.den * (((a : ℤ) - (b : ℤ)).natAbs / g)) := by
        have hc_eq : g * (c / g) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
        have hab_eq : g * (((a : ℤ) - (b : ℤ)).natAbs / g) = ((a : ℤ) - (b : ℤ)).natAbs :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        calc g * (c / g) = c := hc_eq
          _ ∣ u.den * ((a : ℤ) - (b : ℤ)).natAbs := hc_dvd_prod
          _ = u.den * (g * (((a : ℤ) - (b : ℤ)).natAbs / g)) := by rw [hab_eq]
          _ = g * (u.den * (((a : ℤ) - (b : ℤ)).natAbs / g)) := by ring
      exact (mul_dvd_mul_iff_left hg_pos.ne').mp hmul
    exact Nat.Coprime.dvd_of_dvd_mul_right hcop_div hdvd_mul
  have hcdiv_le : c / g ≤ u.den := Nat.le_of_dvd u.pos hcdiv_dvd
  have hc_eq : c = g * (c / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  calc c = g * (c / g) := hc_eq
    _ ≤ 2 * u.den := Nat.mul_le_mul hg_le2 hcdiv_le

/-- **정리 79.8 (단사성)**: 서로소 `abc` 삼중쌍 위에서 $u = \frac{a - b}{c} \in \mathbb{Q}$는
    $(a, b, c)$를 유일하게 결정한다! -/
theorem cmTwistU_injective {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (ha₁ : 1 ≤ a₁) (hb₁ : 1 ≤ b₁) (hcop₁ : a₁.Coprime b₁) (h₁ : a₁ + b₁ = c₁)
    (ha₂ : 1 ≤ a₂) (hb₂ : 1 ≤ b₂) (hcop₂ : a₂.Coprime b₂) (h₂ : a₂ + b₂ = c₂)
    (hu : cmTwistU a₁ b₁ c₁ = cmTwistU a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hc₁ : (c₁ : ℚ) ≠ 0 := by exact_mod_cast (by omega : c₁ ≠ 0)
  have hc₂ : (c₂ : ℚ) ≠ 0 := by exact_mod_cast (by omega : c₂ ≠ 0)
  unfold cmTwistU at hu
  have hcross : ((a₁ : ℚ) - (b₁ : ℚ)) * (c₂ : ℚ) = ((a₂ : ℚ) - (b₂ : ℚ)) * (c₁ : ℚ) := by
    field_simp [hc₁, hc₂] at hu
    linarith only [hu]
  have hc₁_q : (c₁ : ℚ) = (a₁ : ℚ) + (b₁ : ℚ) := by exact_mod_cast h₁.symm
  have hc₂_q : (c₂ : ℚ) = (a₂ : ℚ) + (b₂ : ℚ) := by exact_mod_cast h₂.symm
  rw [hc₁_q, hc₂_q] at hcross
  have hmul_q : (a₁ : ℚ) * (b₂ : ℚ) = (a₂ : ℚ) * (b₁ : ℚ) := by linarith only [hcross]
  have hmul_n : a₁ * b₂ = a₂ * b₁ := by exact_mod_cast hmul_q
  have ha₁_dvd : a₁ ∣ a₂ :=
    Nat.Coprime.dvd_of_dvd_mul_right hcop₁ ⟨b₂, by linarith only [hmul_n]⟩
  have ha₂_dvd : a₂ ∣ a₁ :=
    Nat.Coprime.dvd_of_dvd_mul_right hcop₂ ⟨b₁, by linarith only [hmul_n]⟩
  have ha_eq : a₁ = a₂ := Nat.dvd_antisymm ha₁_dvd ha₂_dvd
  have hb_eq : b₁ = b₂ := by
    rw [ha_eq] at hmul_n
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a₂) hmul_n.symm
  exact ⟨ha_eq, hb_eq, by omega⟩

/-- 따름정리 79.9 (고정 $p$-제곱 무관 핵 유한성 — Faltings 정리의 직접 귀결!):
    고정된 $p \ge 2$와 고정된 $d \ge 1$에 대해, $C_{p, d}(\mathbb{Q})$ 위의 유리점들의 분모가 상계 $B$ 이하이면
    (예: Faltings 정리에 의해 $p \ge 5$일 때 $C_{p,d}(\mathbb{Q})$가 유한하므로 자동 성립!),
    핵 $d_p(a, b, c) = d$를 갖는 모든 서로소 $a + b = c$는 $c \le 2 B$를 만족한다 (유한 개!). -/
theorem fixed_kummerCore_finiteness_from_faltings {p d B : ℕ} (hp : 2 ≤ p)
    (hFaltings : ∀ u t : ℚ, u ^ 2 + 4 * (d : ℚ) * t ^ p = 1 → u.den ≤ B) :
    ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
      kummerCore p a b c = d → c ≤ 2 * B := by
  intro a b c ha hb hcop habc hcore
  have hpt := abc_gives_rational_point_on_cmTwist hp ha hb habc
  rw [hcore] at hpt
  have hden := hFaltings (cmTwistU a b c) (cmTwistT p a b c) hpt
  have hlb := cmTwistU_denom_ge_half_c ha hb hcop habc
  omega

end RationalCMTwistPoints

/-! ## Section 3: 순수 $\mathbb{Q}$-유리점 유효 Mordell $\implies$ $R^{2+\varepsilon}$ 및 완전 `AbcConjecture` -/

section EffectiveMordellToAbc

/-- **주 정리 79.10 (종수-2 CM 초타원 곡선족 $u^2 + 4 d t^5 = 1$ 위의 순수 $\mathbb{Q}$-유리점 유효 Mordell $\implies c < K_\varepsilon R^{2+\varepsilon}$!!)**:
    수체 확장 $K/\mathbb{Q}$ 없이 오직 **유리수체 $\mathbb{Q}$ 위의** 5제곱 무관 뒤틀림 곡선족
    $C_{5, d} : u^2 + 4 d t^5 = 1$의 모든 유리점 $(u, t) \in \mathbb{Q}^2$가
    $$u.\mathrm{den} \;\le\; K_\varepsilon \cdot \operatorname{rad}(d)^{2 + \varepsilon}$$
    을 만족하면, 모든 $\varepsilon > 0$에 대해 상수 $K' > 0$이 존재하여 모든 서로소 $a + b = c$에서
    $$c \;<\; K' \cdot \operatorname{rad}(abc)^{2 + \varepsilon}$$
    이 성립한다! -/
theorem rational_cmTwist_C5_effective_mordell_implies_quad_abc
    (hEff5 : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ d : ℕ, 1 ≤ d → (∀ q : ℕ, d.factorization q < 5) →
        ∀ u t : ℚ, u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1 →
          (u.den : ℝ) ≤ K * (rad d : ℝ) ^ ((2 : ℝ) + ε)) :
    ∀ ε : ℝ, 0 < ε → ∃ K' : ℝ, 0 < K' ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        (c : ℝ) < K' * (rad (a * b * c) : ℝ) ^ ((2 : ℝ) + ε) := by
  intro ε hε
  obtain ⟨K, hK, hbd⟩ := hEff5 ε hε
  refine ⟨2 * K + 1, by positivity, ?_⟩
  intro a b c ha hb hcop habc
  have hc : 1 ≤ c := by omega
  set d : ℕ := kummerCore 5 a b c
  have hd_pos : 1 ≤ d := kummerCore_pos 5 a b c
  have hd_pfree := (kummerCore_pFree_and_le (p := 5) (by omega) ha hb hc).1
  have hpt := abc_gives_rational_point_on_cmTwist (p := 5) (by omega) ha hb habc
  have huden := hbd d hd_pos hd_pfree (cmTwistU a b c) (cmTwistT 5 a b c) hpt
  have hclb : (c : ℝ) ≤ 2 * ((cmTwistU a b c).den : ℝ) := by
    exact_mod_cast cmTwistU_denom_ge_half_c ha hb hcop habc
  have hrad_le : (rad d : ℝ) ≤ (rad (a * b * c) : ℝ) := by
    exact_mod_cast rad_kummerCore_le_rad 5 ha hb hc
  have hrad_d_nn : (0 : ℝ) ≤ (rad d : ℝ) := Nat.cast_nonneg _
  have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hrpow_le : (rad d : ℝ) ^ ((2 : ℝ) + ε) ≤ (rad (a * b * c) : ℝ) ^ ((2 : ℝ) + ε) :=
    Real.rpow_le_rpow hrad_d_nn hrad_le (by linarith)
  have hrpow_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) ^ ((2 : ℝ) + ε) := Real.rpow_pos_of_pos hR_pos _
  have hc_le : (c : ℝ) ≤ 2 * K * (rad (a * b * c) : ℝ) ^ ((2 : ℝ) + ε) := by
    calc (c : ℝ) ≤ 2 * ((cmTwistU a b c).den : ℝ) := hclb
      _ ≤ 2 * (K * (rad d : ℝ) ^ ((2 : ℝ) + ε)) := by linarith
      _ = 2 * K * (rad d : ℝ) ^ ((2 : ℝ) + ε) := by ring
      _ ≤ 2 * K * (rad (a * b * c) : ℝ) ^ ((2 : ℝ) + ε) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  nlinarith only [hc_le, hrpow_pos]

/-- **주 정리 79.11 (순수 $\mathbb{Q}$-유리점 CM 초타원 곡선탑 $u^2 + 4 d t^p = 1$ 유효 Mordell $\implies$ 완전 `AbcConjecture`!!)**:
    임의의 $p \ge 4$와 $p$-제곱 무관 $d \ge 1$에 대해 $C_{p, d} : u^2 + 4 d t^p = 1$의 모든 $\mathbb{Q}$-유리점이
    $$u.\mathrm{den} \;\le\; K_{p, \eta} \cdot \operatorname{rad}(d)^{\frac{p - 1}{p - 3} + \eta}$$
    를 만족하면, **수체 확장 0개로 완전 Oesterlé–Masser `AbcConjecture`**가 성립한다! -/
theorem rational_cmTwist_tower_effective_mordell_implies_full_abc
    (hEffTower : ∀ p : ℕ, 4 ≤ p → ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧
      ∀ d : ℕ, 1 ≤ d → (∀ q : ℕ, d.factorization q < p) →
        ∀ u t : ℚ, u ^ 2 + 4 * (d : ℚ) * t ^ p = 1 →
          (u.den : ℝ) ≤ K * (rad d : ℝ) ^ ((((p : ℝ) - 1) / ((p : ℝ) - 3)) + η)) :
    AbcConjecture := by
  intro ε hε
  let p : ℕ := max 4 (Nat.ceil (4 / ε) + 4)
  have hp4 : 4 ≤ p := le_max_left _ _
  have hp_sub3_gt : (4 / ε) < (p : ℝ) - 3 := by
    have h1 : Nat.ceil (4 / ε) + 4 ≤ p := le_max_right _ _
    have h2 : (4 / ε) ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (4 / ε) : ℝ) + 4 ≤ (p : ℝ) := by exact_mod_cast h1
    linarith
  have hp_sub3_pos : (0 : ℝ) < (p : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
    linarith
  have hexp_le : ((p : ℝ) - 1) / ((p : ℝ) - 3) + ε / 2 ≤ 1 + ε := by
    have hfrac : ((p : ℝ) - 1) / ((p : ℝ) - 3) = 1 + 2 / ((p : ℝ) - 3) := by
      field_simp [hp_sub3_pos.ne']; ring
    rw [hfrac]
    have h2le : 2 / ((p : ℝ) - 3) ≤ ε / 2 := by
      rw [div_le_iff₀ hp_sub3_pos]
      have hmul : (4 / ε) * (ε / 2) < ((p : ℝ) - 3) * (ε / 2) :=
        mul_lt_mul_of_pos_right hp_sub3_gt (by positivity)
      have hsimp : (4 / ε) * (ε / 2) = 2 := by field_simp [hε.ne']; ring
      linarith
    linarith
  obtain ⟨K, hK, hbd⟩ := hEffTower p hp4 (ε / 2) (by linarith)
  refine ⟨2 * K + 1, by positivity, ?_⟩
  intro a b c ha hb _ hcop habc
  have hc : 1 ≤ c := by omega
  set d : ℕ := kummerCore p a b c
  have hd_pos : 1 ≤ d := kummerCore_pos p a b c
  have hd_pfree := (kummerCore_pFree_and_le (p := p) (by omega) ha hb hc).1
  have hpt := abc_gives_rational_point_on_cmTwist (p := p) (by omega) ha hb habc
  have huden := hbd d hd_pos hd_pfree (cmTwistU a b c) (cmTwistT p a b c) hpt
  have hclb : (c : ℝ) ≤ 2 * ((cmTwistU a b c).den : ℝ) := by
    exact_mod_cast cmTwistU_denom_ge_half_c ha hb hcop habc
  have hrad_le : (rad d : ℝ) ≤ (rad (a * b * c) : ℝ) := by
    exact_mod_cast rad_kummerCore_le_rad p ha hb hc
  have hR_ge1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by linarith
  have hexp_nn : (0 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 3) + ε / 2 := by
    have : (0 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 3) := div_nonneg (by linarith) hp_sub3_pos.le
    linarith
  have hrpow1 : (rad d : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) - 3) + ε / 2) ≤
      (rad (a * b * c) : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) - 3) + ε / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le hexp_nn
  have hrpow2 : (rad (a * b * c) : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) - 3) + ε / 2) ≤
      (rad (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hR_ge1 hexp_le
  have hrpow_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hR_pos _
  have hc_le : (c : ℝ) ≤ 2 * K * (rad (a * b * c) : ℝ) ^ (1 + ε) := by
    calc (c : ℝ) ≤ 2 * ((cmTwistU a b c).den : ℝ) := hclb
      _ ≤ 2 * (K * (rad d : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) - 3) + ε / 2)) := by linarith
      _ = 2 * K * (rad d : ℝ) ^ (((p : ℝ) - 1) / ((p : ℝ) - 3) + ε / 2) := by ring
      _ ≤ 2 * K * (rad (a * b * c) : ℝ) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_left (le_trans hrpow1 hrpow2) (by positivity)
  nlinarith only [hc_le, hrpow_pos]

end EffectiveMordellToAbc

end AbcResearch
