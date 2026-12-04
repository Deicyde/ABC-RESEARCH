import AbcResearch.Baker.SquarefreeBaseCExpArchimedeanBaker
import AbcResearch.Baker.SquarefreeBaseCExpPadicBaker
import AbcResearch.AbcBounds.SharpSubpolynomialAbc

/-!
# 모듈 116: 전역 제곱포함 근기($R_{\mathrm{sq}}$) 첨예 부다항식 `abc` 및 거의-무제곱 전역 다항로그 `abc` 정리

본 모듈은 모듈 114(`SquarefreeBaseCExpArchimedeanBaker`, 무제곱 서로소 기저 Besicovitch 및 무-$n^n$
아르키메데스 Baker), 모듈 115(`SquarefreeBaseCExpPadicBaker`, 무제곱 서로소 기저 무-$n^n$ $p$-진 Baker),
그리고 모듈 62(`SharpSubpolynomialAbc`, 다중 스케일 계단식 루카스 전단 엔진)를 융합하여
기존 전역 `abc` 상계(Stewart–Yu 2001 및 모듈 62의 $R^{C (\log_3 R)^3 / \log_2 R}$)를
**모든 서로소 $a + b = c$에서 엄격히 지배하는 전역 돌파구 정리**를 무조건적으로(`sorry`, `admit`,
커스텀 `axiom` 0개) 증명한다!

## 핵심 주 정리
1. **제곱포함 근기 정의**:
   $$R_{\mathrm{sq}}(m) := \prod_{\substack{p \mid m \\ p^2 \mid m}} p \qquad (R = \operatorname{rad}(a b c),\; R_{\mathrm{sq}} = R_{\mathrm{sq}}(a b c) \le R).$$
   무제곱 소인수 $p \parallel a b c$들은 단 2개의 무제곱 기저로 묶어 Baker 차원 및 전단 차원에서 **완전 소거**된다!
2. **주 정리 116.1 (`unconditional_polylog_abc_of_bounded_squarefullRadical`)**:
   임의의 상수 $R_0 \ge 1$에 대해, $R_{\mathrm{sq}}(a b c) \le R_0$인 모든 서로소 $a + b = c$
   ($\omega(a), \omega(b), \omega(c)$ 모두 완전 무제한!)에서
   $$\log c \le K(R_0) \cdot (\log(\operatorname{rad}(a b c) + 2))^3.$$
3. **주 정리 116.2 (`unconditional_global_squarefullRadical_sharp_subpolynomial_abc`) — 전역 돌파구**:
   절대 상수 $C > 0$가 존재하여, **모든** 서로소 $a + b = c$ ($1 \le a, b$, $\omega(a), \omega(b), \omega(c)$ 무제한)에서:
   $$\log c \le \exp\!\left(C \cdot \frac{\log(R_{\mathrm{sq}} + 2) \cdot (\log_3(R_{\mathrm{sq}} + 2))^3}{\log_2(R_{\mathrm{sq}} + 2)}\right) \cdot (\log(\operatorname{rad}(a b c) + 2))^3.$$
4. **따름정리 116.3 (`unconditional_global_polylog_abc_of_almost_squarefree`)**:
   임의의 $A > 0$에 대해 상수 $C_A > 0$가 존재하여,
   $R_{\mathrm{sq}}(a b c) \le \exp\!\left(A \cdot \frac{(\log_2 R)^2}{(\log_3 R)^3}\right)$인
   모든 서로소 $a + b = c$ ($\omega(a), \omega(b), \omega(c)$ 모두 무제한!)에서 순수 다항로그 상계
   $$\log c \le (\log(\operatorname{rad}(a b c) + 2))^{C_A}$$
   가 성립한다!
5. **따름정리 116.4 (`unconditional_global_squarefullRadical_sharp_subpolynomial_frey_szpiro`)**:
   Frey 타원곡선 $E_{a,b}$의 고차 나쁜 환원 근기 $R_{\mathrm{sq}}(a b c)$에 대한 전역 첨예 부다항식 Szpiro 상계!
-/

namespace AbcResearch

open Nat Finset Matrix BigOperators
open scoped Classical

/-! ## Section 1: 무제곱 / 제곱포함 분해 및 쌍마다 서로소 무제곱 기저 묶음 -/

section SquarefullDecomposition

/-- `m`의 제곱포함 소인수 집합: `{p ∈ m.primeFactors | 2 ≤ m.factorization p}`. -/
def sqfullPrimes (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => 2 ≤ m.factorization p)

/-- `m`의 무제곱(1차) 소인수 집합: `{p ∈ m.primeFactors | m.factorization p = 1}`. -/
def sfPrimes (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => m.factorization p = 1)

/-- `m`의 제곱포함 근기: `R_sq(m) := ∏_{p^2 ∣ m} p`. -/
def sqfullRad (m : ℕ) : ℕ :=
  ∏ p ∈ sqfullPrimes m, p

/-- `m`의 무제곱 부분: `∏_{p ∥ m} p`. -/
def sfPart (m : ℕ) : ℕ :=
  ∏ p ∈ sfPrimes m, p

/-- `m`의 제곱포함 부분: `∏_{p^2 ∣ m} p^{v_p(m)}`. -/
def sqPart (m : ℕ) : ℕ :=
  ∏ p ∈ sqfullPrimes m, p ^ m.factorization p

lemma sqfullRad_pos (m : ℕ) : 1 ≤ sqfullRad m :=
  Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne'

lemma sfPart_pos (m : ℕ) : 1 ≤ sfPart m :=
  Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne'

lemma sqPart_pos (m : ℕ) : 1 ≤ sqPart m :=
  Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _).ne'

lemma sqfullRad_dvd_rad (m : ℕ) : sqfullRad m ∣ rad m :=
  Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)

lemma sqfullRad_le_rad (m : ℕ) : sqfullRad m ≤ rad m :=
  Nat.le_of_dvd (rad_pos m) (sqfullRad_dvd_rad m)

lemma sfPart_dvd_rad (m : ℕ) : sfPart m ∣ rad m :=
  Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)

lemma sfPart_le_rad (m : ℕ) : sfPart m ≤ rad m :=
  Nat.le_of_dvd (rad_pos m) (sfPart_dvd_rad m)

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (h : p ∣ ∏ q ∈ s, q) : ∃ q ∈ s, p ∣ q := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd h hp.not_dvd_one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · rcases ih h2 with ⟨q, hqt, hqp⟩
      exact ⟨q, Finset.mem_insert_of_mem hqt, hqp⟩

lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpdvd : p ∣ ∏ q ∈ s, q := dvd_trans (dvd_mul_right p p) hpp
  obtain ⟨q, hqs, hpq⟩ := prime_dvd_finset_prod hp s hpdvd
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hs q hqs)).mp hpq
  subst heq
  rw [← Finset.mul_prod_erase s (fun x => x) hqs] at hpp
  have hpdvd_er : p ∣ ∏ q ∈ s.erase p, q :=
    (mul_dvd_mul_iff_left hp.ne_zero).mp hpp
  obtain ⟨q', hq'er, hpq'⟩ := prime_dvd_finset_prod hp (s.erase p) hpdvd_er
  have hne : q' ≠ p := (Finset.mem_erase.mp hq'er).1
  have hq'p : q'.Prime := hs q' (Finset.mem_erase.mp hq'er).2
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq'p).mp hpq').symm

lemma sfPart_squarefree (m : ℕ) : Squarefree (sfPart m) :=
  squarefree_prod_primes (sfPrimes m) fun _ hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

lemma primeFactors_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  ext q
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hqdvd, _⟩
    obtain ⟨p, hps, hqp⟩ := prime_dvd_finset_prod hq s hqdvd
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq (hs p hps)).mp hqp
    rwa [heq]
  · intro hqs
    refine ⟨hs q hqs, Finset.dvd_prod_of_mem id hqs, ?_⟩
    exact (Finset.prod_pos fun p hp => (hs p hp).pos).ne'

lemma sqfullRad_primeFactors (m : ℕ) : (sqfullRad m).primeFactors = sqfullPrimes m :=
  primeFactors_prod_primes (sqfullPrimes m) fun _ hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

lemma rad_sqfullRad (m : ℕ) : rad (sqfullRad m) = sqfullRad m := by
  unfold rad
  rw [sqfullRad_primeFactors]
  rfl

lemma sfPart_mul_sqPart {m : ℕ} (hm : 1 ≤ m) : sfPart m * sqPart m = m := by
  have hm0 : m ≠ 0 := by omega
  have h1 : sfPart m = ∏ p ∈ sfPrimes m, p ^ m.factorization p := by
    unfold sfPart
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2, pow_one]
  have hnot : sqfullPrimes m = m.primeFactors.filter (fun p => ¬ m.factorization p = 1) := by
    ext p; simp only [sqfullPrimes, Finset.mem_filter]
    refine ⟨fun ⟨hp, h2⟩ => ⟨hp, by omega⟩, fun ⟨hp, hne1⟩ => ⟨hp, ?_⟩⟩
    have hge1 : 1 ≤ m.factorization p :=
      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hm0 (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [h1, sqPart, hnot, sfPrimes, Finset.prod_filter_mul_prod_filter_not]
  exact Nat.prod_factorization_pow_eq_self hm0

lemma sfPart_dvd {m : ℕ} (hm : 1 ≤ m) : sfPart m ∣ m :=
  ⟨sqPart m, (sfPart_mul_sqPart hm).symm⟩

lemma sqPart_dvd {m : ℕ} (hm : 1 ≤ m) : sqPart m ∣ m :=
  ⟨sfPart m, by rw [mul_comm]; exact (sfPart_mul_sqPart hm).symm⟩

lemma coprime_sfPart_sqfullPrime {m p : ℕ} (hp : p ∈ sqfullPrimes m) :
    (sfPart m).Coprime p := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  rw [Nat.coprime_comm]
  refine hpr.coprime_iff_not_dvd.mpr fun hdvd => ?_
  obtain ⟨q, hqs, hpq⟩ := prime_dvd_finset_prod hpr (sfPrimes m) hdvd
  have hqpr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqs).1
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hpq
  have h1 : m.factorization p = 1 := heq ▸ (Finset.mem_filter.mp hqs).2
  have h2 : 2 ≤ m.factorization p := (Finset.mem_filter.mp hp).2
  omega

lemma sqfullPrimes_mul_of_coprime {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hcop : u.Coprime v) :
    sqfullPrimes (u * v) = sqfullPrimes u ∪ sqfullPrimes v := by
  ext p
  simp only [sqfullPrimes, Finset.mem_union, Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, hpdvd, _⟩, h2⟩
    rcases hp.dvd_mul.mp hpdvd with hdu | hdv
    · left
      have hnv : ¬ p ∣ v := fun h => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hdu h)
      have hfeq : (u * v).factorization p = u.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnv, add_zero]
      exact ⟨⟨hp, hdu, by omega⟩, by omega⟩
    · right
      have hnu : ¬ p ∣ u := fun h => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h hdv)
      have hfeq : (u * v).factorization p = v.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnu, zero_add]
      exact ⟨⟨hp, hdv, by omega⟩, by omega⟩
  · rintro (⟨⟨hp, hdu, _⟩, h2⟩ | ⟨⟨hp, hdv, _⟩, h2⟩)
    · have hnv : ¬ p ∣ v := fun h => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hdu h)
      have hfeq : (u * v).factorization p = u.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnv, add_zero]
      exact ⟨⟨hp, dvd_mul_of_dvd_left hdu v, by positivity⟩, by omega⟩
    · have hnu : ¬ p ∣ u := fun h => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h hdv)
      have hfeq : (u * v).factorization p = v.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnu, zero_add]
      exact ⟨⟨hp, dvd_mul_of_dvd_right hdv u, by positivity⟩, by omega⟩

lemma sqfullRad_mul_of_coprime {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hcop : u.Coprime v) :
    sqfullRad (u * v) = sqfullRad u * sqfullRad v := by
  unfold sqfullRad
  rw [sqfullPrimes_mul_of_coprime hu hv hcop]
  refine Finset.prod_union ?_
  rw [Finset.disjoint_left]
  intro p hpu hpv
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpu).1
  exact hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd
    (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpu).1)
    (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpv).1))

lemma sqfullRad_le_mul_of_coprime {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hcop : u.Coprime v) :
    sqfullRad u ≤ sqfullRad (u * v) := by
  rw [sqfullRad_mul_of_coprime hu hv hcop]
  exact Nat.le_mul_of_pos_right _ (sqfullRad_pos v)

/-- 서로소 `x, y ≥ 1`의 무제곱 묶음 기저 집합 `bundledBasis x y`:
`sqfullPrimes (x * y)`에 (크기가 `≥ 2`인 경우에만) `sfPart x`, `sfPart y`를 추가한 집합! -/
def bundledBasis (x y : ℕ) : Finset ℕ :=
  sqfullPrimes (x * y) ∪
    (if 2 ≤ sfPart x then {sfPart x} else ∅) ∪
    (if 2 ≤ sfPart y then {sfPart y} else ∅)

lemma bundledBasis_properties {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    (∀ q ∈ bundledBasis x y, 2 ≤ q) ∧
    (∀ q ∈ bundledBasis x y, Squarefree q) ∧
    (∀ q ∈ bundledBasis x y, q ∣ x * y) ∧
    (∀ q₁ ∈ bundledBasis x y, ∀ q₂ ∈ bundledBasis x y, q₁ ≠ q₂ → q₁.Coprime q₂) ∧
    (bundledBasis x y).card ≤ (sqfullPrimes (x * y)).card + 2 := by
  have hmem_cases : ∀ q ∈ bundledBasis x y,
      q ∈ sqfullPrimes (x * y) ∨ (2 ≤ sfPart x ∧ q = sfPart x) ∨ (2 ≤ sfPart y ∧ q = sfPart y) := by
    intro q hq
    unfold bundledBasis at hq
    rcases Finset.mem_union.mp hq with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact Or.inl h1
      · right; left
        split_ifs at h2 with hsx
        · exact ⟨hsx, Finset.mem_singleton.mp h2⟩
        · exact absurd h2 (Finset.notMem_empty _)
    · right; right
      split_ifs at h3 with hsy
      · exact ⟨hsy, Finset.mem_singleton.mp h3⟩
      · exact absurd h3 (Finset.notMem_empty _)
  have hsf_cop_sq : ∀ p ∈ sqfullPrimes (x * y), (sfPart x).Coprime p ∧ (sfPart y).Coprime p := by
    intro p hp
    rw [sqfullPrimes_mul_of_coprime hx hy hcop] at hp
    rcases Finset.mem_union.mp hp with hpx | hpy
    · refine ⟨coprime_sfPart_sqfullPrime hpx, ?_⟩
      exact hcop.symm.coprime_dvd_left (sfPart_dvd hy)
        |>.coprime_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpx).1)
    · refine ⟨?_, coprime_sfPart_sqfullPrime hpy⟩
      exact hcop.coprime_dvd_left (sfPart_dvd hx)
        |>.coprime_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpy).1)
  have hsfxy_cop : (sfPart x).Coprime (sfPart y) :=
    (hcop.coprime_dvd_left (sfPart_dvd hx)).coprime_dvd_right (sfPart_dvd hy)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases hmem_cases q hq with h1 | ⟨h2, rfl⟩ | ⟨h3, rfl⟩
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1).two_le
    · exact h2
    · exact h3
  · intro q hq
    rcases hmem_cases q hq with h1 | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1).squarefree
    · exact sfPart_squarefree x
    · exact sfPart_squarefree y
  · intro q hq
    rcases hmem_cases q hq with h1 | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h1).1
    · exact dvd_mul_of_dvd_left (sfPart_dvd hx) y
    · exact dvd_mul_of_dvd_right (sfPart_dvd hy) x
  · intro q₁ hq₁ q₂ hq₂ hne
    rcases hmem_cases q₁ hq₁ with h1 | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases hmem_cases q₂ hq₂ with g1 | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp g1).1)).mpr hne
    · exact (hsf_cop_sq q₁ h1).1.symm
    · exact (hsf_cop_sq q₁ h1).2.symm
    · exact (hsf_cop_sq q₂ g1).1
    · exact absurd rfl hne
    · exact hsfxy_cop
    · exact (hsf_cop_sq q₂ g1).2
    · exact hsfxy_cop.symm
    · exact absurd rfl hne
  · unfold bundledBasis
    have hc1 : (if 2 ≤ sfPart x then ({sfPart x} : Finset ℕ) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have hc2 : (if 2 ≤ sfPart y then ({sfPart y} : Finset ℕ) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    calc (sqfullPrimes (x * y) ∪ (if 2 ≤ sfPart x then {sfPart x} else ∅) ∪
            (if 2 ≤ sfPart y then {sfPart y} else ∅)).card
        ≤ (sqfullPrimes (x * y) ∪ (if 2 ≤ sfPart x then {sfPart x} else ∅)).card +
            (if 2 ≤ sfPart y then ({sfPart y} : Finset ℕ) else ∅).card := Finset.card_union_le _ _
      _ ≤ (sqfullPrimes (x * y)).card + (if 2 ≤ sfPart x then ({sfPart x} : Finset ℕ) else ∅).card +
            (if 2 ≤ sfPart y then ({sfPart y} : Finset ℕ) else ∅).card := by
          have := Finset.card_union_le (sqfullPrimes (x * y)) (if 2 ≤ sfPart x then {sfPart x} else ∅)
          omega
      _ ≤ (sqfullPrimes (x * y)).card + 2 := by omega

/-- `bundledBasis x y` 위에서의 지수 분해: `x = ∏ q ∈ B, q ^ expX q` 및 `y = ∏ q ∈ B, q ^ expY q`! -/
def bundledExpX (x : ℕ) (q : ℕ) : ℕ :=
  if q = sfPart x ∧ 2 ≤ sfPart x then 1
  else if q ∈ sqfullPrimes x then x.factorization q
  else 0

lemma bundledBasis_prod_eq {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    (∏ q ∈ bundledBasis x y, q ^ bundledExpX x q) = x ∧
    (∏ q ∈ bundledBasis x y, q ^ bundledExpX y q) = y := by
  have hpart : ∀ (u v : ℕ), 1 ≤ u → 1 ≤ v → u.Coprime v →
      (∏ q ∈ bundledBasis u v, q ^ bundledExpX u q) = u := by
    intro u v hu hv huv
    have hsf_not_sq : ∀ (h2 : 2 ≤ sfPart u), sfPart u ∉ sqfullPrimes u := fun h2 hmem => by
      have hc := coprime_sfPart_sqfullPrime hmem
      have h1 : sfPart u = 1 := by simpa [Nat.Coprime] using hc
      omega
    have hsf_not_sq_uv : ∀ (h2 : 2 ≤ sfPart u), sfPart u ∉ sqfullPrimes (u * v) := fun h2 hmem => by
      rw [sqfullPrimes_mul_of_coprime hu hv huv] at hmem
      rcases Finset.mem_union.mp hmem with h1 | h2'
      · exact hsf_not_sq h2 h1
      · have hd : sfPart u ∣ v := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h2').1
        have h1 : sfPart u ∣ Nat.gcd u v := Nat.dvd_gcd (sfPart_dvd hu) hd
        rw [huv] at h1; have := Nat.le_of_dvd (by norm_num) h1; omega
    have hsub_sq : sqfullPrimes u ⊆ bundledBasis u v := by
      intro p hp
      unfold bundledBasis
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (by rw [sqfullPrimes_mul_of_coprime hu hv huv]; exact Finset.mem_union_left _ hp))
    by_cases hsf2 : 2 ≤ sfPart u
    · have hsf_mem : sfPart u ∈ bundledBasis u v := by
        unfold bundledBasis
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hsf2]))
      have hdisj : sfPart u ∉ sqfullPrimes u := hsf_not_sq hsf2
      have hsub_all : insert (sfPart u) (sqfullPrimes u) ⊆ bundledBasis u v :=
        Finset.insert_subset hsf_mem hsub_sq
      have hprod_sub : ∏ q ∈ bundledBasis u v, q ^ bundledExpX u q =
          ∏ q ∈ insert (sfPart u) (sqfullPrimes u), q ^ bundledExpX u q := by
        symm
        refine Finset.prod_subset hsub_all fun q _ hq_not => ?_
        have hq_ne : q ≠ sfPart u := fun heq => hq_not (heq ▸ Finset.mem_insert_self _ _)
        have hq_nsq : q ∉ sqfullPrimes u := fun hm => hq_not (Finset.mem_insert_of_mem hm)
        simp [bundledExpX, hq_ne, hq_nsq]
      rw [hprod_sub, Finset.prod_insert hdisj]
      have h1 : (sfPart u) ^ bundledExpX u (sfPart u) = sfPart u := by
        simp [bundledExpX, hsf2]
      have h2 : ∏ q ∈ sqfullPrimes u, q ^ bundledExpX u q = sqPart u := by
        unfold sqPart
        refine Finset.prod_congr rfl fun q hq => ?_
        have hne : q ≠ sfPart u := fun heq => hdisj (heq ▸ hq)
        simp [bundledExpX, hne, hq]
      rw [h1, h2, sfPart_mul_sqPart hu]
    · have hsf1 : sfPart u = 1 := by have := sfPart_pos u; omega
      have hprod_sub : ∏ q ∈ bundledBasis u v, q ^ bundledExpX u q =
          ∏ q ∈ sqfullPrimes u, q ^ bundledExpX u q := by
        symm
        refine Finset.prod_subset hsub_sq fun q _ hq_nsq => ?_
        simp [bundledExpX, hsf2, hq_nsq]
      rw [hprod_sub]
      have h2 : ∏ q ∈ sqfullPrimes u, q ^ bundledExpX u q = sqPart u := by
        unfold sqPart
        refine Finset.prod_congr rfl fun q hq => ?_
        simp [bundledExpX, hsf2, hq]
      rw [h2, ← one_mul (sqPart u), ← hsf1, sfPart_mul_sqPart hu]
  refine ⟨hpart x y hx hy hcop, ?_⟩
  have hsym : bundledBasis x y = bundledBasis y x := by
    unfold bundledBasis
    rw [mul_comm x y]
    ext q; simp only [Finset.mem_union]; tauto
  rw [hsym]
  exact hpart y x hy hx hcop.symm

lemma bundledBasis_prod_log_le {x y R : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y)
    (hrad : rad (x * y) ≤ R) :
    (∏ q ∈ bundledBasis x y, Real.log (q : ℝ)) ≤
      (Real.log ((R : ℝ) + 2)) ^ 2 * (∏ p ∈ sqfullPrimes (x * y), Real.log (p : ℝ)) := by
  have hLR_ge1 : (1 : ℝ) ≤ Real.log ((R : ℝ) + 2) := by
    have h3 : Real.exp 1 ≤ (R : ℝ) + 2 := by
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by
        have := rad_pos (x * y); exact_mod_cast le_trans this hrad
      linarith only [hR1, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hsf_le_R : ∀ (u : ℕ), u ∣ x * y → Real.log (sfPart u : ℝ) ≤ Real.log ((R : ℝ) + 2) := fun u hdu => by
    have h1 : sfPart u ≤ rad (x * y) := by
      have h2 : sfPart u ≤ rad u := sfPart_le_rad u
      have h3 : rad u ≤ rad (x * y) :=
        Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
          (Nat.primeFactors_mono hdu (by positivity)))
      omega
    exact Real.log_le_log (by exact_mod_cast sfPart_pos u)
      (by have : sfPart u ≤ R := le_trans h1 hrad; exact_mod_cast (by omega : sfPart u ≤ R + 2))
  have hlog_pos_sq : ∀ p ∈ sqfullPrimes (x * y), 0 ≤ Real.log (p : ℝ) := fun p hp =>
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le)
  have hB_pos : ∀ q ∈ bundledBasis x y, 0 ≤ Real.log (q : ℝ) := fun q hq =>
    Real.log_nonneg (by have := (bundledBasis_properties hx hy hcop).1 q hq; exact_mod_cast (by omega : 1 ≤ q))
  have hstep : ∀ (S : Finset ℕ) (a : ℕ),
      (∀ q ∈ S, 0 ≤ Real.log (q : ℝ)) →
      Real.log (a : ℝ) ≤ Real.log ((R : ℝ) + 2) →
      (∏ q ∈ S ∪ (if 2 ≤ a then ({a} : Finset ℕ) else ∅), Real.log (q : ℝ)) ≤
        (∏ q ∈ S, Real.log (q : ℝ)) * Real.log ((R : ℝ) + 2) := by
    intro S a hS ha
    have hP_nn : 0 ≤ ∏ q ∈ S, Real.log (q : ℝ) := Finset.prod_nonneg hS
    split_ifs with ha2
    · by_cases hmem : a ∈ S
      · rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hmem)]
        exact le_mul_of_one_le_right hP_nn hLR_ge1
      · rw [Finset.union_comm, Finset.singleton_union, Finset.prod_insert hmem, mul_comm]
        exact mul_le_mul_of_nonneg_left ha hP_nn
    · rw [Finset.union_empty]
      exact le_mul_of_one_le_right hP_nn hLR_ge1
  have h1 := hstep (sqfullPrimes (x * y) ∪ (if 2 ≤ sfPart x then {sfPart x} else ∅)) (sfPart y)
    (fun q hq => by
      rcases Finset.mem_union.mp hq with hsq | hsf
      · exact hlog_pos_sq q hsq
      · split_ifs at hsf with hsx
        · rw [Finset.mem_singleton.mp hsf]
          exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ sfPart x))
        · exact absurd hsf (Finset.notMem_empty _))
    (hsf_le_R y (dvd_mul_left y x))
  have h2 := hstep (sqfullPrimes (x * y)) (sfPart x) hlog_pos_sq (hsf_le_R x (dvd_mul_right x y))
  unfold bundledBasis
  calc (∏ q ∈ sqfullPrimes (x * y) ∪ (if 2 ≤ sfPart x then {sfPart x} else ∅) ∪
          (if 2 ≤ sfPart y then {sfPart y} else ∅), Real.log (q : ℝ))
      ≤ (∏ q ∈ sqfullPrimes (x * y) ∪ (if 2 ≤ sfPart x then {sfPart x} else ∅), Real.log (q : ℝ)) *
          Real.log ((R : ℝ) + 2) := h1
    _ ≤ ((∏ p ∈ sqfullPrimes (x * y), Real.log (p : ℝ)) * Real.log ((R : ℝ) + 2)) *
          Real.log ((R : ℝ) + 2) := mul_le_mul_of_nonneg_right h2 (by linarith only [hLR_ge1])
    _ = (Real.log ((R : ℝ) + 2)) ^ 2 * (∏ p ∈ sqfullPrimes (x * y), Real.log (p : ℝ)) := by ring

end SquarefullDecomposition

/-! ## Section 2: 제곱포함 근기($R_{\mathrm{sq}}$) 묶음 Baker 간격·평활부 상계 및 유계 $R_{\mathrm{sq}}$ 다항로그 `abc` -/

section SquarefullBakerBounds

private lemma log_le_four_rpow_sixth_m116 {x : ℝ} (hx : 1 ≤ x) :
    Real.log (x + 2) ≤ 4 * x ^ ((1 : ℝ) / 6) := by
  have hx_pos : 0 < x := by linarith only [hx]
  have h1 : Real.log ((x + 2) ^ ((1 : ℝ) / 6)) ≤ (x + 2) ^ ((1 : ℝ) / 6) :=
    le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith only [hx]) _)) (by linarith)
  rw [Real.log_rpow (by linarith only [hx])] at h1
  have h2 : Real.log (x + 2) ≤ 6 * (x + 2) ^ ((1 : ℝ) / 6) := by linarith only [h1]
  -- Even cleaner: `log (x + 2) ≤ 6 * (3 * x)^(1/6) ≤ 8 * x^(1/6)`? Wait: let's check `4` vs `8`!
  -- Actually `log(t) ≤ 6/e * t^(1/6) ≤ 3 * t^(1/6)` since `log(u) ≤ u / e` for all `u > 0`!
  have he_bound : ∀ u : ℝ, 0 < u → Real.log u ≤ u / Real.exp 1 := fun u hu => by
    have h := Real.log_le_sub_one_of_pos (div_pos hu (Real.exp_pos 1))
    rw [Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    linarith only [h]
  have h3 := he_bound ((x + 2) ^ ((1 : ℝ) / 6)) (Real.rpow_pos_of_pos (by linarith only [hx]) _)
  rw [Real.log_rpow (by linarith only [hx])] at h3
  have h3x : x + 2 ≤ 3 * x := by linarith only [hx]
  have hpow : (x + 2) ^ ((1 : ℝ) / 6) ≤ (3 * x) ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow (by linarith only [hx]) h3x (by norm_num)
  rw [Real.mul_rpow (by norm_num) hx_pos.le] at hpow
  have h3_sixth : (3 : ℝ) ^ ((1 : ℝ) / 6) ≤ 13 / 10 := by
    have h13 : (3 : ℝ) ≤ ((13 / 10 : ℝ)) ^ (6 : ℕ) := by norm_num
    have h := Real.rpow_le_rpow (by norm_num) h13 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast (13 / 10 : ℝ) 6, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h; exact h
  have he_ge : (2.7 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
  have hx6_pos : 0 < x ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hx_pos _
  have h4 : Real.log (x + 2) ≤ (6 / Real.exp 1) * (x + 2) ^ ((1 : ℝ) / 6) := by
    have := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 6)
    linarith only [this, show 6 * ((x + 2) ^ ((1 : ℝ) / 6) / Real.exp 1) = (6 / Real.exp 1) * (x + 2) ^ ((1 : ℝ) / 6) by ring]
  have h5 : 6 / Real.exp 1 ≤ 6 / 2.7 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) he_ge
  have h6 : (x + 2) ^ ((1 : ℝ) / 6) ≤ (13 / 10) * x ^ ((1 : ℝ) / 6) :=
    le_trans hpow (mul_le_mul_of_nonneg_right h3_sixth hx6_pos.le)
  have h7 : (6 / Real.exp 1) * (x + 2) ^ ((1 : ℝ) / 6) ≤ (6 / 2.7) * ((13 / 10) * x ^ ((1 : ℝ) / 6)) :=
    mul_le_mul h5 h6 (Real.rpow_nonneg (by linarith only [hx]) _) (by positivity)
  linarith only [h4, h7, hx6_pos]

private lemma log_cube_le_64_sqrt_m116 {x : ℝ} (hx : 1 ≤ x) :
    (Real.log (x + 2)) ^ (3 : ℕ) ≤ 64 * Real.sqrt x := by
  have hlog_nn : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith only [hx])
  have h := pow_le_pow_left₀ hlog_nn (log_le_four_rpow_sixth_m116 hx) 3
  rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 6)) 3, ← Real.rpow_mul (by linarith only [hx]),
      show ((1 : ℝ) / 6) * ((3 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
  norm_num at h; exact h

private lemma log_sq_le_16_rpow_third_m116 {x : ℝ} (hx : 1 ≤ x) :
    (Real.log (x + 2)) ^ (2 : ℕ) ≤ 16 * x ^ ((1 : ℝ) / 3) := by
  have hlog_nn : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith only [hx])
  have h := pow_le_pow_left₀ hlog_nn (log_le_four_rpow_sixth_m116 hx) 2
  rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 6)) 2, ← Real.rpow_mul (by linarith only [hx]),
      show ((1 : ℝ) / 6) * ((2 : ℕ) : ℝ) = 1 / 3 by norm_num] at h
  norm_num at h; exact h

private lemma card_primeFactors_le_four_log_div_log2_m116 {m R : ℕ}
    (hL3 : 3 ≤ Real.log (R : ℝ)) (hrad : rad m ≤ R) :
    (m.primeFactors.card : ℝ) ≤ 4 * Real.log (R : ℝ) / log2R (R : ℝ) := by
  set n := m.primeFactors.card
  set L := Real.log (R : ℝ)
  set L2 := log2R (R : ℝ)
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := by
    rw [hL2_eq]
    have h1 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hL3)
    rwa [Real.log_exp] at this
  -- Use `c_exp_baker_prefactor_subpoly`? Even simpler: direct 10-line prime counting!
  -- Wait: every prime `p ∈ m.primeFactors` satisfies `p ≥ 2`, and at most `⌊L^2⌋` primes are `≤ L^2`,
  -- wait: `≤ L / (2 * L2)` primes are `> sqrt L`!
  let S_hi := m.primeFactors.filter (fun p : ℕ => Real.sqrt L < (p : ℝ))
  let S_lo := m.primeFactors.filter (fun p : ℕ => ¬ Real.sqrt L < (p : ℝ))
  have hcard_split : n = S_lo.card + S_hi.card := by
    dsimp only [n, S_lo, S_hi]
    rw [add_comm, Finset.card_filter_add_card_filter_not]
  have hlo_le : (S_lo.card : ℝ) ≤ Real.sqrt L := by
    have hsub : S_lo ⊆ Finset.Icc 1 ⌊Real.sqrt L⌋₊ := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpf, hle⟩
      push Not at hle
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpf).pos, Nat.le_floor hle⟩
    have hc : S_lo.card ≤ ⌊Real.sqrt L⌋₊ := le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Icc]; omega)
    exact le_trans (by exact_mod_cast hc) (Nat.floor_le (Real.sqrt_nonneg L))
  have hsqrt_le : Real.sqrt L ≤ 2 * L / L2 := by
    have h1 : L2 ≤ 2 * Real.sqrt L := by
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
      rw [Real.log_sqrt hL_pos.le, ← hL2_eq] at h2; linarith only [h2]
    rw [le_div_iff₀ (by linarith only [hL2_gt1])]
    calc Real.sqrt L * L2 ≤ Real.sqrt L * (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg L)
      _ = 2 * (Real.sqrt L * Real.sqrt L) := by ring
      _ = 2 * L := by rw [Real.mul_self_sqrt hL_pos.le]
  have hhi_le : (S_hi.card : ℝ) ≤ 2 * L / L2 := by
    have hprod_le : ∏ p ∈ S_hi, p ≤ R :=
      le_trans (Nat.le_of_dvd (rad_pos m) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))) hrad
    have hlog_sum : ∑ p ∈ S_hi, Real.log (p : ℝ) ≤ L := by
      rw [← Real.log_prod (fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne')]
      exact Real.log_le_log (Finset.prod_pos fun p hp =>
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
        (by rw [← Nat.cast_prod]; exact_mod_cast hprod_le)
    have hlow : (S_hi.card : ℝ) * (L2 / 2) ≤ ∑ p ∈ S_hi, Real.log (p : ℝ) := by
      calc (S_hi.card : ℝ) * (L2 / 2) = ∑ _p ∈ S_hi, (L2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ S_hi, Real.log (p : ℝ) := Finset.sum_le_sum fun p hp => by
            have hgt : Real.sqrt L < (p : ℝ) := (Finset.mem_filter.mp hp).2
            have h1 := Real.log_lt_log (Real.sqrt_pos.mpr hL_pos) hgt
            rw [Real.log_sqrt hL_pos.le, ← hL2_eq] at h1; exact h1.le
    rw [le_div_iff₀ (by linarith only [hL2_gt1])]
    linarith only [hlow, hlog_sum]
  have hcast : (n : ℝ) = (S_lo.card : ℝ) + (S_hi.card : ℝ) := by exact_mod_cast hcard_split
  linarith only [hcast, hlo_le, hsqrt_le, hhi_le,
    show 2 * L / L2 + 2 * L / L2 = 4 * L / L2 by ring]

/-- 묶음 기저의 Baker 전치인자 상계: `n ≤ m_sq + 2`, `sqfullRad (x * y) ≤ R_sq`, `rad (x * y) ≤ R`이면
`2^(450 n + 130) * (log(n+2))^(4n) * ∏_{q ∈ B} log q ≤ exp(4900 * E_sub(R_sq)) * (log(R + 2))^2`! -/
theorem c_exp_baker_prefactor_squarefull_subpoly {x y R_sq R : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y)
    (hL3 : 3 ≤ Real.log (R_sq : ℝ))
    (hsq_le : sqfullRad (x * y) ≤ R_sq) (hrad_le : rad (x * y) ≤ R) :
    let n := (bundledBasis x y).card
    (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
      (∏ q ∈ bundledBasis x y, Real.log (q : ℝ)) ≤
      Real.exp (4900 * (Real.log (R_sq : ℝ) * log3R (R_sq : ℝ) / log2R (R_sq : ℝ))) *
        (Real.log ((R : ℝ) + 2)) ^ (2 : ℕ) := by
  intro n
  set L : ℝ := Real.log (R_sq : ℝ)
  set L2 : ℝ := log2R (R_sq : ℝ)
  set L3 : ℝ := log3R (R_sq : ℝ)
  set E_sub : ℝ := L * L3 / L2
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := by
    rw [hL2_eq]
    have h1 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hL3)
    rwa [Real.log_exp] at this
  have hL3_gt1 : 1 < L3 := by
    dsimp only [L3, log3R]
    have h1 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 (le_max_left 3 L2))
    rwa [Real.log_exp] at this
  have hL_div_L2_ge1 : 1 ≤ L / L2 := by
    rw [one_le_div (by linarith only [hL2_gt1])]
    have h1 : L2 ≤ L / 2 := by
      rw [hL2_eq]
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h
      have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      linarith only [h, hlog2]
    linarith only [h1, hL3]
  have hLdiv_le_E : L / L2 ≤ E_sub := by
    have h1 := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
    linarith only [h1, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  have hE_ge1 : 1 ≤ E_sub := le_trans hL_div_L2_ge1 hLdiv_le_E
  -- Count `m_sq = (sqfullPrimes (x * y)).card = (sqfullRad (x * y)).primeFactors.card`
  set m_sq := (sqfullPrimes (x * y)).card
  have hm_sq_le : (m_sq : ℝ) ≤ 4 * L / L2 := by
    have h1 := card_primeFactors_le_four_log_div_log2_m116 (m := sqfullRad (x * y)) hL3
      (by rwa [rad_sqfullRad])
    rwa [sqfullRad_primeFactors] at h1
  have hn_le_m : n ≤ m_sq + 2 := (bundledBasis_properties hx hy hcop).2.2.2.2
  have hn_le : (n : ℝ) ≤ 6 * (L / L2) := by
    have hn_r : (n : ℝ) ≤ (m_sq : ℝ) + 2 := by exact_mod_cast hn_le_m
    linarith only [hn_r, hm_sq_le, hL_div_L2_ge1, show 4 * L / L2 = 4 * (L / L2) by ring]
  -- Bound 1: `2^(450 n + 130) ≤ exp(2830 * E_sub)`
  have hf1 : (2 : ℝ) ^ (450 * n + 130) ≤ Real.exp (2830 * E_sub) := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]; push_cast
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have h1 : (450 * (n : ℝ) + 130) * Real.log 2 ≤ 450 * (n : ℝ) + 130 :=
      mul_le_of_le_one_right (by positivity) hlog2
    linarith only [h1, hn_le, hLdiv_le_E, hE_ge1]
  -- Bound 2: `(log(n + 2))^(4 n) ≤ exp(70 * E_sub)`
  have hlogn_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hf2 : (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ Real.exp (70 * E_sub) := by
    rw [← Real.log_le_iff_le_exp (pow_pos hlogn_pos _), Real.log_pow]; push_cast
    have hn2_le : (n : ℝ) + 2 ≤ L ^ (3 : ℕ) := by
      have hn6L : (n : ℝ) ≤ 6 * L := by
        calc (n : ℝ) ≤ 6 * (L / L2) := hn_le
          _ ≤ 6 * L := mul_le_mul_of_nonneg_left (div_le_self hL_pos.le hL2_gt1.le) (by norm_num)
      have hL2_ge9 : 9 ≤ L ^ (2 : ℕ) := by nlinarith only [hL3]
      nlinarith only [hn6L, hL2_ge9, hL3]
    have hlogn_le : Real.log ((n : ℝ) + 2) ≤ 3 * L2 := by
      have h1 := Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) n]) hn2_le
      rw [Real.log_pow, Nat.cast_ofNat, ← hL2_eq] at h1; exact h1
    have hloglog_le : Real.log (Real.log ((n : ℝ) + 2)) ≤ 2 * L3 := by
      have h1 := Real.log_le_log hlogn_pos hlogn_le
      have h2 : Real.log (3 * L2) = Real.log 3 + Real.log L2 :=
        Real.log_mul (by norm_num) (by linarith only [hL2_gt1])
      have hlogL2 : Real.log L2 ≤ L3 := by
        dsimp only [L3, log3R]
        exact Real.log_le_log (by linarith only [hL2_gt1]) (le_max_right 3 L2)
      have hlog3 : Real.log 3 ≤ 1.2 := by
        have h3e : (3 : ℝ) ≤ Real.exp 1.2 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.2) 5
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        have := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at this
      have h3le : Real.log 3 ≤ L3 := by
        dsimp only [L3, log3R]
        have h1' : (3 : ℝ) ≤ max 3 L2 := le_max_left 3 L2
        exact Real.log_le_log (by norm_num) h1'
      linarith only [h1, h2, hlogL2, h3le]
    have h4n_le : 4 * (n : ℝ) ≤ 24 * (L / L2) := by linarith only [hn_le]
    by_cases hll : 0 ≤ Real.log (Real.log ((n : ℝ) + 2))
    · calc 4 * (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2))
          ≤ (24 * (L / L2)) * (2 * L3) := mul_le_mul h4n_le hloglog_le hll (by positivity)
        _ = 48 * E_sub := by dsimp only [E_sub]; ring
        _ ≤ 70 * E_sub := by linarith only [hE_ge1]
    · push Not at hll
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hll.le) (by positivity)
  -- Bound 3: `∏_{p ∈ sqfullPrimes} log p ≤ exp(2000 * E_sub)` directly from `c_exp_baker_prefactor_subpoly`!
  have hprod_sq_le : (∏ p ∈ sqfullPrimes (x * y), Real.log (p : ℝ)) ≤ Real.exp (2000 * E_sub) := by
    have hpre := c_exp_baker_prefactor_subpoly (m := sqfullRad (x * y)) hL3 (by rwa [rad_sqfullRad])
    dsimp only at hpre
    rw [sqfullRad_primeFactors] at hpre
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * m_sq + 130) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (Real.log ((m_sq : ℝ) + 2)) ^ (4 * m_sq) := by
      have h3 : (1 : ℝ) ≤ Real.log 3 := by
        have h := Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
        rwa [Real.log_exp] at h
      by_cases hm0 : m_sq = 0
      · simp [hm0]
      · exact one_le_pow₀ (le_trans h3 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ m_sq + 2))))
    have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * m_sq + 130) * (Real.log ((m_sq : ℝ) + 2)) ^ (4 * m_sq) := by
      nlinarith only [h1, h2]
    have hprod_nn : 0 ≤ ∏ p ∈ sqfullPrimes (x * y), Real.log (p : ℝ) :=
      Finset.prod_nonneg fun p hp =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le)
    nlinarith only [hpre, h12, hprod_nn]
  have hprod_B := bundledBasis_prod_log_le hx hy hcop hrad_le
  have hprod_B_nn : 0 ≤ ∏ q ∈ bundledBasis x y, Real.log (q : ℝ) :=
    Finset.prod_nonneg fun q hq =>
      Real.log_nonneg (by have := (bundledBasis_properties hx hy hcop).1 q hq; exact_mod_cast (by omega : 1 ≤ q))
  have h12_le : (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ Real.exp (2900 * E_sub) := by
    calc _ ≤ Real.exp (2830 * E_sub) * Real.exp (70 * E_sub) :=
          mul_le_mul hf1 hf2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (2900 * E_sub) := by rw [← Real.exp_add]; congr 1; ring
  calc (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
          (∏ q ∈ bundledBasis x y, Real.log (q : ℝ))
      ≤ Real.exp (2900 * E_sub) * ((Real.log ((R : ℝ) + 2)) ^ (2 : ℕ) * Real.exp (2000 * E_sub)) :=
        mul_le_mul h12_le (le_trans hprod_B (mul_le_mul_of_nonneg_left hprod_sq_le (sq_nonneg _)))
          hprod_B_nn (Real.exp_pos _).le
    _ = (Real.exp (2900 * E_sub) * Real.exp (2000 * E_sub)) * (Real.log ((R : ℝ) + 2)) ^ (2 : ℕ) := by ring
    _ = Real.exp (4900 * E_sub) * (Real.log ((R : ℝ) + 2)) ^ (2 : ℕ) := by
        rw [← Real.exp_add]; congr 2; ring

/-- 보조: `W^3` 묶음 상계 (`Ω ≤ exp(4900 E_sub) * L_R^2`, `L_R ≤ 5 * M`, `p ≤ R_sq`, `B ≤ 4 * M`, `n ≤ 6 L / L2`). -/
private lemma baker_W_cube_squarefull_subpoly {R_sq p B n : ℕ} {M Ω L_R : ℝ}
    (hL3 : 3 ≤ Real.log (R_sq : ℝ)) (hM2 : 2 ≤ M) (hpR : p ≤ R_sq)
    (hLR_ge1 : 1 ≤ L_R) (hLR_le : L_R ≤ 5 * M)
    (hΩ_pos : 0 < Ω)
    (hΩ_le : Ω ≤ Real.exp (4900 * (Real.log (R_sq : ℝ) * log3R (R_sq : ℝ) / log2R (R_sq : ℝ))) * L_R ^ (2 : ℕ))
    (hB_le : (B : ℝ) ≤ 4 * M)
    (hn_le : (n : ℝ) ≤ 6 * Real.log (R_sq : ℝ) / log2R (R_sq : ℝ)) :
    (Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) ≤
      Real.exp (200 * (Real.log (R_sq : ℝ) * log3R (R_sq : ℝ) / log2R (R_sq : ℝ))) *
        (Real.log (M + 2)) ^ (3 : ℕ) := by
  set L := Real.log (R_sq : ℝ)
  set L2 := log2R (R_sq : ℝ)
  set L3 := log3R (R_sq : ℝ)
  set E_sub := L * L3 / L2
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := by
    rw [hL2_eq]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) hL3)
    rwa [Real.log_exp] at this
  have hL3_gt1 : 1 < L3 := by
    dsimp only [L3, log3R]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) (le_max_left 3 L2))
    rwa [Real.log_exp] at this
  have hL_div_L2_ge1 : 1 ≤ L / L2 := by
    rw [one_le_div (by linarith only [hL2_gt1])]
    have h1 : L2 ≤ L / 2 := by
      rw [hL2_eq]
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h
      linarith only [h, Real.log_two_lt_d9]
    linarith only [h1, hL3]
  have hE_ge_Ldiv : L / L2 ≤ E_sub := by
    have h1 := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
    linarith only [h1, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  have hE_ge1 : 1 ≤ E_sub := le_trans hL_div_L2_ge1 hE_ge_Ldiv
  have hL_le_4E2 : L ≤ 4 * E_sub ^ (2 : ℕ) := by
    have hL2_le_sqrt : L2 ≤ 2 * Real.sqrt L := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
      rw [Real.log_sqrt hL_pos.le, ← hL2_eq] at h; linarith only [h]
    have h1 : Real.sqrt L ≤ 2 * (L / L2) := by
      rw [show 2 * (L / L2) = 2 * L / L2 by ring, le_div_iff₀ (by linarith only [hL2_gt1])]
      calc Real.sqrt L * L2 ≤ Real.sqrt L * (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left hL2_le_sqrt (Real.sqrt_nonneg L)
        _ = 2 * (Real.sqrt L * Real.sqrt L) := by ring
        _ = 2 * L := by rw [Real.mul_self_sqrt hL_pos.le]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg L) (le_trans h1 (by linarith only [hE_ge_Ldiv] : 2 * (L / L2) ≤ 2 * E_sub)) 2
    rw [Real.sq_sqrt hL_pos.le] at hsq
    linarith only [hsq, show (2 * E_sub) ^ 2 = 4 * E_sub ^ (2 : ℕ) by ring]
  have hlogM_ge1 : 1 ≤ Real.log (M + 2) := by
    have h4 : Real.exp 1 ≤ M + 2 := by linarith only [hM2, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
  have hRsq_pos : (0 : ℝ) < (R_sq : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : R_sq = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg R_sq)
    dsimp only [L] at hL3; rw [h0] at hL3; simp at hL3; linarith only [hL3]
  have hprod_le : (p : ℝ) * Ω * (B : ℝ) + 2 ≤ Real.exp (L + 4900 * E_sub) * (102 * (M + 2) ^ (3 : ℕ)) := by
    have hp_le_exp : (p : ℝ) ≤ Real.exp L := by
      calc (p : ℝ) ≤ (R_sq : ℝ) := by exact_mod_cast hpR
        _ = Real.exp L := (Real.exp_log hRsq_pos).symm
    have hLR2 : L_R ^ (2 : ℕ) ≤ 25 * M ^ (2 : ℕ) := by
      have h := pow_le_pow_left₀ (by linarith only [hLR_ge1]) hLR_le 2
      linarith only [h, show (5 * M) ^ 2 = 25 * M ^ (2 : ℕ) by ring]
    have hΩB : (p : ℝ) * Ω * (B : ℝ) ≤ Real.exp (L + 4900 * E_sub) * (100 * M ^ (3 : ℕ)) := by
      have h1 : (p : ℝ) * Ω ≤ Real.exp (L + 4900 * E_sub) * (25 * M ^ (2 : ℕ)) := by
        calc (p : ℝ) * Ω ≤ Real.exp L * (Real.exp (4900 * E_sub) * L_R ^ (2 : ℕ)) :=
              mul_le_mul hp_le_exp hΩ_le hΩ_pos.le (Real.exp_pos _).le
          _ ≤ Real.exp L * (Real.exp (4900 * E_sub) * (25 * M ^ (2 : ℕ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLR2 (Real.exp_pos _).le) (Real.exp_pos _).le
          _ = (Real.exp L * Real.exp (4900 * E_sub)) * (25 * M ^ (2 : ℕ)) := by ring
          _ = Real.exp (L + 4900 * E_sub) * (25 * M ^ (2 : ℕ)) := by rw [← Real.exp_add]
      calc (p : ℝ) * Ω * (B : ℝ)
          ≤ (Real.exp (L + 4900 * E_sub) * (25 * M ^ (2 : ℕ))) * (4 * M) :=
            mul_le_mul h1 hB_le (Nat.cast_nonneg B) (by positivity)
        _ = Real.exp (L + 4900 * E_sub) * (100 * M ^ (3 : ℕ)) := by ring
    have hM3 : M ^ (3 : ℕ) ≤ (M + 2) ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith only [hM2]) (by linarith) 3
    have hexp1 : (1 : ℝ) ≤ Real.exp (L + 4900 * E_sub) := Real.one_le_exp (by positivity)
    have h2le : (2 : ℝ) ≤ Real.exp (L + 4900 * E_sub) * (2 * (M + 2) ^ (3 : ℕ)) := by
      have hM1 : (1 : ℝ) ≤ (M + 2) ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hM2])
      nlinarith only [hexp1, hM1]
    have h100 : Real.exp (L + 4900 * E_sub) * (100 * M ^ (3 : ℕ)) ≤
        Real.exp (L + 4900 * E_sub) * (100 * (M + 2) ^ (3 : ℕ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM3 (by norm_num)) (Real.exp_pos _).le
    linarith only [hΩB, h100, h2le]
  have hlog_arg : Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) ≤ L + 4900 * E_sub + 5 + 3 * Real.log (M + 2) := by
    have hpos_lhs : 0 < (p : ℝ) * Ω * (B : ℝ) + 2 := by positivity
    have h1 := Real.log_le_log hpos_lhs hprod_le
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat] at h1
    have hlog102 : Real.log 102 ≤ 5 := by
      have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
        simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
      have h5 : (102 : ℝ) ≤ Real.exp 5 := by
        calc (102 : ℝ) ≤ (2.7 : ℝ) ^ 5 := by norm_num
          _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he27 5
          _ = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
      have := Real.log_le_log (by norm_num) h5; rwa [Real.log_exp] at this
    linarith only [h1, hlog102]
  have hW_le : Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2 ≤ 4920 * E_sub ^ (2 : ℕ) * Real.log (M + 2) := by
    have hnE : (n : ℝ) ≤ 6 * E_sub := by
      linarith only [hn_le, hE_ge_Ldiv, show 6 * L / L2 = 6 * (L / L2) by ring]
    have hE_le_E2 : E_sub ≤ E_sub ^ (2 : ℕ) := by nlinarith only [hE_ge1]
    have h1_le_E2 : 1 ≤ E_sub ^ (2 : ℕ) := one_le_pow₀ hE_ge1
    have hsum : L + 4900 * E_sub + 5 + 3 * Real.log (M + 2) + (n : ℝ) + 2 ≤
        4917 * E_sub ^ (2 : ℕ) + 3 * Real.log (M + 2) := by
      linarith only [hL_le_4E2, hnE, hE_le_E2, h1_le_E2]
    have hfin : 4917 * E_sub ^ (2 : ℕ) + 3 * Real.log (M + 2) ≤ 4920 * E_sub ^ (2 : ℕ) * Real.log (M + 2) := by
      nlinarith only [h1_le_E2, hlogM_ge1]
    linarith only [hlog_arg, hsum, hfin]
  have hW_nn : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2 := by
    have h1 : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (p : ℝ) * Ω * (B : ℝ) by positivity])
    linarith only [h1, Nat.cast_nonneg (α := ℝ) n]
  have hcube := pow_le_pow_left₀ hW_nn hW_le 3
  have hcoeff_le : (4920 * E_sub ^ (2 : ℕ)) ^ (3 : ℕ) ≤ Real.exp (200 * E_sub) := by
    have h6_le : E_sub ^ (6 : ℕ) ≤ 720 * Real.exp E_sub := by
      have h := Real.sum_le_exp_of_nonneg (by linarith only [hE_ge1] : 0 ≤ E_sub) 7
      simp [Finset.sum_range_succ, Nat.factorial] at h
      have hnn : 0 ≤ 1 + E_sub + E_sub ^ 2 / 2 + E_sub ^ 3 / 6 + E_sub ^ 4 / 24 + E_sub ^ 5 / 120 := by positivity
      linarith only [h, hnn]
    have h4920_le : (4920 : ℝ) ^ (3 : ℕ) * 720 ≤ Real.exp (199 * E_sub) := by
      have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
        simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
      have h40 : (4920 : ℝ) ^ (3 : ℕ) * 720 ≤ Real.exp 40 := by
        calc (4920 : ℝ) ^ (3 : ℕ) * 720 ≤ (2.7 : ℝ) ^ (40 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (40 : ℕ) := pow_le_pow_left₀ (by norm_num) he27 40
          _ = Real.exp 40 := by rw [← Real.exp_natCast_mul]; norm_num
      exact le_trans h40 (Real.exp_le_exp.mpr (by linarith only [hE_ge1]))
    calc (4920 * E_sub ^ (2 : ℕ)) ^ (3 : ℕ)
        = (4920 : ℝ) ^ (3 : ℕ) * E_sub ^ (6 : ℕ) := by ring
      _ ≤ (4920 : ℝ) ^ (3 : ℕ) * (720 * Real.exp E_sub) := mul_le_mul_of_nonneg_left h6_le (by positivity)
      _ = ((4920 : ℝ) ^ (3 : ℕ) * 720) * Real.exp E_sub := by ring
      _ ≤ Real.exp (199 * E_sub) * Real.exp E_sub := mul_le_mul_of_nonneg_right h4920_le (Real.exp_pos _).le
      _ = Real.exp (200 * E_sub) := by rw [← Real.exp_add]; congr 1; ring
  calc (Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ)
      ≤ (4920 * E_sub ^ (2 : ℕ) * Real.log (M + 2)) ^ (3 : ℕ) := hcube
    _ = (4920 * E_sub ^ (2 : ℕ)) ^ (3 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by ring
    _ ≤ Real.exp (200 * E_sub) * (Real.log (M + 2)) ^ (3 : ℕ) :=
        mul_le_mul_of_nonneg_right hcoeff_le (by positivity)

/-- **정리 116.1 (`c_exp_arch_gap_squarefull_subpoly` — 제곱포함 근기 묶음 아르키메데스 간격 상계)**:
서로소 `1 ≤ a ≤ b`, `a + b = c`, `rad (b * c) ≤ R`, `sqfullRad (b * c) ≤ R_sq` (`3 ≤ log R_sq`, `R ≤ c^3`)이면:
$$\log c - \log a \le \exp\!\left(5110 \cdot \frac{\log R_{\mathrm{sq}} \cdot \log_3 R_{\mathrm{sq}}}{\log_2 R_{\mathrm{sq}}}\right) \cdot (\log(R + 2))^2 \cdot (\log(\max 2 (\log c) + 2))^3.$$ -/
theorem c_exp_arch_gap_squarefull_subpoly {a b c R_sq R : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hL3 : 3 ≤ Real.log (R_sq : ℝ))
    (hsq_bc : sqfullRad (b * c) ≤ R_sq) (hrad_bc : rad (b * c) ≤ R) (hR_le_c3 : R ≤ c ^ 3) :
    Real.log (c : ℝ) - Real.log (a : ℝ) ≤
      Real.exp (5110 * (Real.log (R_sq : ℝ) * log3R (R_sq : ℝ) / log2R (R_sq : ℝ))) *
        (Real.log ((R : ℝ) + 2)) ^ (2 : ℕ) *
        (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by
  have hc2 : 2 ≤ c := by omega
  have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  set L : ℝ := Real.log (R_sq : ℝ)
  set L2 : ℝ := log2R (R_sq : ℝ)
  set L3 : ℝ := log3R (R_sq : ℝ)
  set E_sub : ℝ := L * L3 / L2
  set L_R : ℝ := Real.log ((R : ℝ) + 2)
  set M : ℝ := max 2 (Real.log (c : ℝ))
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := by
    rw [hL2_eq]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) hL3)
    rwa [Real.log_exp] at this
  have hL3_gt1 : 1 < L3 := by
    dsimp only [L3, log3R]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) (le_max_left 3 L2))
    rwa [Real.log_exp] at this
  have hL_div_L2_ge1 : 1 ≤ L / L2 := by
    rw [one_le_div (by linarith only [hL2_gt1])]
    have h1 : L2 ≤ L / 2 := by
      rw [hL2_eq]
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h
      linarith only [h, Real.log_two_lt_d9]
    linarith only [h1, hL3]
  have hE_ge1 : 1 ≤ E_sub := by
    have h1 := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
    linarith only [h1, hL_div_L2_ge1, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  have hM2 : 2 ≤ M := le_max_left 2 _
  have hlogM_ge1 : 1 ≤ Real.log (M + 2) := by
    have h4 : Real.exp 1 ≤ M + 2 := by linarith only [hM2, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
  have hR_ge1 : 1 ≤ R := le_trans (rad_pos (b * c)) hrad_bc
  have hLR_ge1 : 1 ≤ L_R := by
    have h3 : Real.exp 1 ≤ (R : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
      linarith only [this, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hLR_le_5M : L_R ≤ 5 * M := by
    have h1 : (R : ℝ) + 2 ≤ 3 * (c : ℝ) ^ (3 : ℕ) := by
      have hRc : (R : ℝ) ≤ (c : ℝ) ^ (3 : ℕ) := by exact_mod_cast hR_le_c3
      have hc1 : (1 : ℝ) ≤ (c : ℝ) ^ (3 : ℕ) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ c))
      linarith only [hRc, hc1]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat] at h2
    have hlog3 : Real.log 3 ≤ 2 := by
      have h3e : (3 : ℝ) ≤ Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
      have := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at this
    have hlogc_M : Real.log (c : ℝ) ≤ M := le_max_right 2 _
    linarith only [h2, hlog3, hlogc_M, hM2]
  -- Enumerate `S := bundledBasis b c`
  set S : Finset ℕ := bundledBasis b c
  have hBprops := bundledBasis_properties hb (by omega : 1 ≤ c) hcop_bc
  have hBprod := bundledBasis_prod_eq hb (by omega : 1 ≤ c) hcop_bc
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hc1 : (∏ q ∈ S, q ^ bundledExpX c q) = 1 := by rw [hempty, Finset.prod_empty]
    rw [hBprod.2] at hc1; omega
  let n : ℕ := S.card
  have hn1 : 1 ≤ n := Finset.card_pos.mpr hS_ne
  let e : Fin n ≃ {q // q ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let q : Fin n → ℕ := fun i => (e i).val
  have hq2 : ∀ i, 2 ≤ q i := fun i => hBprops.1 (q i) (e i).property
  have hq_sqf : ∀ i, Squarefree (q i) := fun i => hBprops.2.1 (q i) (e i).property
  have hq_inj : Function.Injective q := fun i j hij => e.injective (Subtype.ext hij)
  have hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j) := fun i j hij =>
    hBprops.2.2.2.1 (q i) (e i).property (q j) (e j).property (fun h => hij (hq_inj h))
  let bv : Fin n → ℤ := fun i => (bundledExpX c (q i) : ℤ) - (bundledExpX b (q i) : ℤ)
  have hsum_eq : ∑ i : Fin n, (bv i : ℝ) * Real.log (q i : ℝ) = Real.log (c : ℝ) - Real.log (b : ℝ) := by
    have hlog_u : ∀ (u : ℕ), 1 ≤ u → (∏ r ∈ S, r ^ bundledExpX u r) = u →
        Real.log (u : ℝ) = ∑ i : Fin n, (bundledExpX u (q i) : ℝ) * Real.log (q i : ℝ) := fun u hu hpu => by
      conv_lhs => rw [← hpu]
      push_cast
      rw [Real.log_prod (fun r hr => (pow_pos (by have := hBprops.1 r hr; exact_mod_cast (by omega : 0 < r)) _).ne')]
      have h1 : ∑ r ∈ S, Real.log ((r : ℝ) ^ bundledExpX u r) =
          ∑ r ∈ S, (bundledExpX u r : ℝ) * Real.log (r : ℝ) :=
        Finset.sum_congr rfl fun r _ => Real.log_pow _ _
      rw [h1]
      calc ∑ r ∈ S, (bundledExpX u r : ℝ) * Real.log (r : ℝ)
          = ∑ r : {r // r ∈ S}, (bundledExpX u r.val : ℝ) * Real.log (r.val : ℝ) :=
            (Finset.sum_coe_sort S _).symm
        _ = ∑ i : Fin n, (bundledExpX u (q i) : ℝ) * Real.log (q i : ℝ) :=
            (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    rw [hlog_u c (by omega) hBprod.2, hlog_u b hb hBprod.1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by dsimp only [bv]; push_cast; ring
  have hbv_ne : bv ≠ 0 := by
    intro h0
    have hzero : ∑ i : Fin n, (bv i : ℝ) * Real.log (q i : ℝ) = 0 := by simp [h0]
    rw [hsum_eq] at hzero
    have hlt : Real.log (b : ℝ) < Real.log (c : ℝ) :=
      Real.log_lt_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b < c))
    linarith only [hzero, hlt]
  have hbak := c_exp_archimedean_n_log_baker_squarefree hn1 hq2 hq_sqf hq_cop hbv_ne
  dsimp only at hbak
  rw [hsum_eq, abs_of_pos (sub_pos.mpr (Real.log_lt_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b < c))))] at hbak
  have hgap_ub : Real.log (c : ℝ) - Real.log (b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr (by omega : 0 < c)) (Nat.cast_pos.mpr (by omega : 0 < b)))
    rw [Real.log_div (by exact_mod_cast (by omega : c ≠ 0)) (by exact_mod_cast (by omega : b ≠ 0))] at h1
    have h2 : (c : ℝ) / (b : ℝ) - 1 = (a : ℝ) / (b : ℝ) := by
      have hc_eq : (c : ℝ) = (a : ℝ) + (b : ℝ) := by exact_mod_cast habc.symm
      rw [hc_eq]; field_simp [(by exact_mod_cast (by omega : b ≠ 0) : (b : ℝ) ≠ 0)]; ring
    linarith only [h1, h2]
  set Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
  set B_nat : ℕ := max 1 (Finset.univ.sup fun i : Fin n => (bv i).natAbs)
  have hlog_ba : Real.log (b : ℝ) - Real.log (a : ℝ) ≤
      (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω *
        (Real.log (Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) := by
    have hle := le_trans hbak hgap_ub
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rw [Real.log_exp, Real.log_div (by exact_mod_cast (by omega : a ≠ 0)) (by exact_mod_cast (by omega : b ≠ 0))] at hlog
    linarith only [hlog]
  have hlog_cb : Real.log (c : ℝ) - Real.log (b : ℝ) ≤ 1 :=
    le_trans hgap_ub ((div_le_one (Nat.cast_pos.mpr (by omega : 0 < b))).mpr (by exact_mod_cast hab))
  have hΩ_eq : Ω = ∏ r ∈ S, Real.log (r : ℝ) := by
    dsimp only [Ω]
    calc ∏ i : Fin n, Real.log ((e i).val : ℝ) = ∏ r : {r // r ∈ S}, Real.log (r.val : ℝ) :=
          Fintype.prod_equiv e _ _ fun _ => rfl
      _ = ∏ r ∈ S, Real.log (r : ℝ) := Finset.prod_coe_sort S (fun r => Real.log (r : ℝ))
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ => Real.log_pos (by have := hq2 i; exact_mod_cast (by omega : 1 < q i))
  have hpre : (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤
      Real.exp (4900 * E_sub) * L_R ^ (2 : ℕ) := by
    rw [hΩ_eq]; exact c_exp_baker_prefactor_squarefull_subpoly hb (by omega) hcop_bc hL3 hsq_bc hrad_bc
  have hΩ_le : Ω ≤ Real.exp (4900 * E_sub) * L_R ^ (2 : ℕ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * n + 130) := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ Real.log 3 := by
      have h := Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
      rwa [Real.log_exp] at h
    have h2 : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
      one_le_pow₀ (le_trans h3 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n + 2))))
    have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) := by nlinarith only [h1, h2]
    nlinarith only [hpre, h12, hΩ_pos]
  have hB_le : (B_nat : ℝ) ≤ 4 * M := by
    have hsup : ∀ i : Fin n, ((bv i).natAbs : ℝ) ≤ 4 * M := fun i => by
      have hqi2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq2 i
      have hlogqi : (1 : ℝ) / 2 ≤ Real.log (q i : ℝ) := by
        have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
        exact le_trans h2 (Real.log_le_log (by norm_num) hqi2)
      have hexp_le : ∀ (u : ℕ), 1 ≤ u → u ≤ c → (∏ r ∈ S, r ^ bundledExpX u r) = u →
          (bundledExpX u (q i) : ℝ) ≤ 2 * Real.log (c : ℝ) := fun u hu huc hpu => by
        have hdvd : (q i) ^ bundledExpX u (q i) ∣ ∏ r ∈ S, r ^ bundledExpX u r :=
          Finset.dvd_prod_of_mem (fun r => r ^ bundledExpX u r) (e i).property
        rw [hpu] at hdvd
        have hle : (q i) ^ bundledExpX u (q i) ≤ c := le_trans (Nat.le_of_dvd hu hdvd) huc
        have h1 := Real.log_le_log (pow_pos (by have := hq2 i; exact_mod_cast (by omega : 0 < q i)) _)
          (by exact_mod_cast hle : (q i : ℝ) ^ bundledExpX u (q i) ≤ (c : ℝ))
        rw [Real.log_pow] at h1; nlinarith only [h1, hlogqi]
      have hfc := hexp_le c (by omega) le_rfl hBprod.2
      have hfb := hexp_le b hb (by omega) hBprod.1
      have habs : ((bv i).natAbs : ℝ) ≤ (bundledExpX c (q i) : ℝ) + (bundledExpX b (q i) : ℝ) := by
        have h1 : ((bv i).natAbs : ℝ) = |(bv i : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h1]; dsimp only [bv]; push_cast
        exact le_trans (abs_sub _ _) (by rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)])
      have hle_m : Real.log (c : ℝ) ≤ M := le_max_right 2 _
      linarith only [habs, hfc, hfb, hle_m]
    rcases max_choice 1 (Finset.univ.sup fun i : Fin n => (bv i).natAbs) with h | h
    · rw [show B_nat = 1 from h]; push_cast; linarith only [hM2]
    · rw [show B_nat = Finset.univ.sup fun i : Fin n => (bv i).natAbs from h]
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn1⟩⟩)
        (fun i : Fin n => (bv i).natAbs)
      rw [hi]; exact hsup i
  have hn_le : (n : ℝ) ≤ 6 * L / L2 := by
    have hm := card_primeFactors_le_four_log_div_log2_m116 (m := sqfullRad (b * c)) hL3 (by rwa [rad_sqfullRad])
    rw [sqfullRad_primeFactors] at hm
    have hn_r : (n : ℝ) ≤ ((sqfullPrimes (b * c)).card : ℝ) + 2 := by exact_mod_cast hBprops.2.2.2.2
    linarith only [hn_r, hm, hL_div_L2_ge1, show 4 * L / L2 + 2 * (L / L2) = 6 * L / L2 by ring]
  have hRsq_ge1 : 1 ≤ R_sq := le_trans (sqfullRad_pos (b * c)) hsq_bc
  have hW_cube := baker_W_cube_squarefull_subpoly (R_sq := R_sq) (p := 1) (B := B_nat) (n := n)
    (M := M) (Ω := Ω) (L_R := L_R) hL3 hM2 hRsq_ge1 hLR_ge1 hLR_le_5M hΩ_pos hΩ_le hB_le hn_le
  simp only [Nat.cast_one, one_mul] at hW_cube
  have hW_nn : 0 ≤ (Real.log (Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2) ^ (3 : ℕ) := by
    have h1 : 0 ≤ Real.log (Ω * (B_nat : ℝ) + 2) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ Ω * (B_nat : ℝ) by positivity])
    positivity
  have hba_le : Real.log (b : ℝ) - Real.log (a : ℝ) ≤
      Real.exp (5100 * E_sub) * L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by
    calc Real.log (b : ℝ) - Real.log (a : ℝ)
        ≤ (Real.exp (4900 * E_sub) * L_R ^ (2 : ℕ)) * (Real.exp (200 * E_sub) * (Real.log (M + 2)) ^ (3 : ℕ)) :=
          le_trans hlog_ba (mul_le_mul hpre hW_cube hW_nn (by positivity))
      _ = (Real.exp (4900 * E_sub) * Real.exp (200 * E_sub)) * L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by ring
      _ = Real.exp (5100 * E_sub) * L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by
          rw [← Real.exp_add]; congr 3; ring
  have h1_le_exp : 1 ≤ (Real.exp (5110 * E_sub) - Real.exp (5100 * E_sub)) * L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by
    have hdiff : 1 ≤ Real.exp (5110 * E_sub) - Real.exp (5100 * E_sub) := by
      have h10 : 2 ≤ Real.exp (10 * E_sub) := by
        have h := Real.add_one_le_exp (10 * E_sub); linarith only [h, hE_ge1]
      have h5100 : 1 ≤ Real.exp (5100 * E_sub) := Real.one_le_exp (by positivity)
      have hmul : Real.exp (5110 * E_sub) = Real.exp (5100 * E_sub) * Real.exp (10 * E_sub) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith only [h10, h5100, hmul]
    have hL2_1 : 1 ≤ L_R ^ (2 : ℕ) := one_le_pow₀ hLR_ge1
    have hM3_1 : 1 ≤ (Real.log (M + 2)) ^ (3 : ℕ) := one_le_pow₀ hlogM_ge1
    have h12 : 1 ≤ (Real.exp (5110 * E_sub) - Real.exp (5100 * E_sub)) * L_R ^ (2 : ℕ) := by nlinarith only [hdiff, hL2_1]
    nlinarith only [h12, hM3_1]
  linarith only [hlog_cb, hba_le, h1_le_exp]

/-- **정리 116.2 (`c_exp_padic_per_prime_squarefull_subpoly` — 제곱포함 근기 묶음 $p$-진 소수별 상계)**:
서로소 `x, y, z ≥ 1` (`x + y = z` 또는 `x - y = z` 또는 `y - x = z`), `p ∈ z.primeFactors` (`p ≤ R_sq`),
`sqfullRad (x * y) ≤ R_sq` (`3 ≤ log R_sq`), `rad (x * y) ≤ R` (`R ≤ M_val^3`), `x, y ≤ M_val`이면:
$$v_p(z) \log p \le \exp\!\left(5110 \cdot \frac{\log R_{\mathrm{sq}} \cdot \log_3 R_{\mathrm{sq}}}{\log_2 R_{\mathrm{sq}}}\right) \cdot p \cdot (\log(R + 2))^2 \cdot (\log(\max 2 (\log M_{\mathrm{val}}) + 2))^3.$$ -/
theorem c_exp_padic_per_prime_squarefull_subpoly {x y z R_sq R M_val p : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hM2 : 2 ≤ M_val)
    (hL3 : 3 ≤ Real.log (R_sq : ℝ))
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hsq_xy : sqfullRad (x * y) ≤ R_sq) (hp_le_Rsq : p ≤ R_sq)
    (hrad_xy : rad (x * y) ≤ R) (hR_le_M3 : R ≤ M_val ^ 3)
    (hxM : x ≤ M_val) (hyM : y ≤ M_val)
    (hrel : (x : ℤ) + (y : ℤ) = (z : ℤ) ∨ (x : ℤ) - (y : ℤ) = (z : ℤ) ∨ (y : ℤ) - (x : ℤ) = (z : ℤ))
    (hp_mem : p ∈ z.primeFactors) :
    (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
      Real.exp (5110 * (Real.log (R_sq : ℝ) * log3R (R_sq : ℝ) / log2R (R_sq : ℝ))) * (p : ℝ) *
        (Real.log ((R : ℝ) + 2)) ^ (2 : ℕ) *
        (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ (3 : ℕ) := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd_z : p ∣ z := Nat.dvd_of_mem_primeFactors hp_mem
  set L : ℝ := Real.log (R_sq : ℝ)
  set L2 : ℝ := log2R (R_sq : ℝ)
  set L3 : ℝ := log3R (R_sq : ℝ)
  set E_sub : ℝ := L * L3 / L2
  set L_R : ℝ := Real.log ((R : ℝ) + 2)
  set M : ℝ := max 2 (Real.log (M_val : ℝ))
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := by
    rw [hL2_eq]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) hL3)
    rwa [Real.log_exp] at this
  have hL3_gt1 : 1 < L3 := by
    dsimp only [L3, log3R]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) (le_max_left 3 L2))
    rwa [Real.log_exp] at this
  have hL_div_L2_ge1 : 1 ≤ L / L2 := by
    rw [one_le_div (by linarith only [hL2_gt1])]
    have h1 : L2 ≤ L / 2 := by
      rw [hL2_eq]
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h
      linarith only [h, Real.log_two_lt_d9]
    linarith only [h1, hL3]
  have hE_ge1 : 1 ≤ E_sub := by
    have h1 := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
    linarith only [h1, hL_div_L2_ge1, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  have hM2_r : 2 ≤ M := le_max_left 2 _
  have hlogM_ge1 : 1 ≤ Real.log (M + 2) := by
    have h4 : Real.exp 1 ≤ M + 2 := by linarith only [hM2_r, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
  have hR_ge1 : 1 ≤ R := le_trans (rad_pos (x * y)) hrad_xy
  have hLR_ge1 : 1 ≤ L_R := by
    have h3 : Real.exp 1 ≤ (R : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
      linarith only [this, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hLR_le_5M : L_R ≤ 5 * M := by
    have h1 : (R : ℝ) + 2 ≤ 3 * (M_val : ℝ) ^ (3 : ℕ) := by
      have hRM : (R : ℝ) ≤ (M_val : ℝ) ^ (3 : ℕ) := by exact_mod_cast hR_le_M3
      have hM1 : (1 : ℝ) ≤ (M_val : ℝ) ^ (3 : ℕ) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ M_val))
      linarith only [hRM, hM1]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat] at h2
    have hlog3 : Real.log 3 ≤ 2 := by
      have h3e : (3 : ℝ) ≤ Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
      have := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at this
    have hlogM_M : Real.log (M_val : ℝ) ≤ M := le_max_right 2 _
    linarith only [h2, hlog3, hlogM_M, hM2_r]
  set S : Finset ℕ := bundledBasis x y
  have hBprops := bundledBasis_properties hx hy hcop_xy
  have hBprod := bundledBasis_prod_eq hx hy hcop_xy
  by_cases hS0 : S.card = 0
  · have hSemp : S = ∅ := Finset.card_eq_zero.mp hS0
    have hx1 : x = 1 := by have h1 : (∏ q ∈ S, q ^ bundledExpX x q) = x := hBprod.1; rw [hSemp, Finset.prod_empty] at h1; exact h1.symm
    have hy1 : y = 1 := by have h2 : (∏ q ∈ S, q ^ bundledExpX y q) = y := hBprod.2; rw [hSemp, Finset.prod_empty] at h2; exact h2.symm
    have hz2 : z ≤ 2 := by omega
    have hpm : p ^ z.factorization p ≤ 2 := le_trans (Nat.le_of_dvd hz (Nat.ordProj_dvd z p)) hz2
    have hlog_le : (z.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log 2 := by
      have h1 := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) (by exact_mod_cast hpm : (p : ℝ) ^ z.factorization p ≤ 2)
      rwa [Real.log_pow] at h1
    have h1 : (1 : ℝ) ≤ Real.exp (5110 * E_sub) := Real.one_le_exp (by positivity)
    have h2 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
    have h3 : (1 : ℝ) ≤ L_R ^ (2 : ℕ) := one_le_pow₀ hLR_ge1
    have h4 : (1 : ℝ) ≤ (Real.log (M + 2)) ^ (3 : ℕ) := one_le_pow₀ hlogM_ge1
    have h12a : (1 : ℝ) ≤ Real.exp (5110 * E_sub) * (p : ℝ) := by nlinarith only [h1, h2]
    have h12b : (1 : ℝ) ≤ Real.exp (5110 * E_sub) * (p : ℝ) * L_R ^ (2 : ℕ) := by nlinarith only [h12a, h3]
    have h12 : (1 : ℝ) ≤ Real.exp (5110 * E_sub) * (p : ℝ) * L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by nlinarith only [h12b, h4]
    linarith only [hlog_le, Real.log_two_lt_d9, h12]
  let n : ℕ := S.card
  have hn1 : 1 ≤ n := by omega
  let e : Fin n ≃ {q // q ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let q : Fin n → ℕ := fun i => (e i).val
  have hq2 : ∀ i, 2 ≤ q i := fun i => hBprops.1 (q i) (e i).property
  have hq_sqf : ∀ i, Squarefree (q i) := fun i => hBprops.2.1 (q i) (e i).property
  have hq_inj : Function.Injective q := fun i j hij => e.injective (Subtype.ext hij)
  have hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j) := fun i j hij =>
    hBprops.2.2.2.1 (q i) (e i).property (q j) (e j).property (fun h => hij (hq_inj h))
  have hq_p : ∀ i, ¬ p ∣ q i := fun i hdvd => by
    have hq_dvd_xy : q i ∣ x * y := hBprops.2.2.1 (q i) (e i).property
    rcases hp.dvd_mul.mp (dvd_trans hdvd hq_dvd_xy) with hdx | hdy
    · exact hp.not_dvd_one (hcop_xz ▸ Nat.dvd_gcd hdx hp_dvd_z)
    · exact hp.not_dvd_one (hcop_yz ▸ Nat.dvd_gcd hdy hp_dvd_z)
  let u : Fin n → ℕ := fun i => bundledExpX x (q i)
  let v : Fin n → ℕ := fun i => bundledExpX y (q i)
  have hprod_cast : ∀ (w : ℕ), (∏ r ∈ S, r ^ bundledExpX w r) = w →
      (w : ℤ) = ∏ i : Fin n, (q i : ℤ) ^ (bundledExpX w (q i)) := fun w hpw => by
    conv_lhs => rw [← hpw]
    rw [Nat.cast_prod]
    calc ∏ r ∈ S, ((r ^ bundledExpX w r : ℕ) : ℤ)
        = ∏ r : {r // r ∈ S}, ((r.val ^ bundledExpX w r.val : ℕ) : ℤ) := (Finset.prod_coe_sort S (fun r => ((r ^ bundledExpX w r : ℕ) : ℤ))).symm
      _ = ∏ i : Fin n, ((q i ^ bundledExpX w (q i) : ℕ) : ℤ) := (Fintype.prod_equiv e _ _ fun _ => rfl).symm
      _ = ∏ i : Fin n, (q i : ℤ) ^ (bundledExpX w (q i)) := Finset.prod_congr rfl fun i _ => Nat.cast_pow _ _
  have hx_prod : (x : ℤ) = ∏ i : Fin n, (q i : ℤ) ^ (u i) := hprod_cast x hBprod.1
  have hy_prod : (y : ℤ) = ∏ i : Fin n, (q i : ℤ) ^ (v i) := hprod_cast y hBprod.2
  have huv_ne : u ≠ v := by
    intro h0
    have hxy_eq : x = y := by
      have : (x : ℤ) = (y : ℤ) := by rw [hx_prod, hy_prod, h0]
      exact_mod_cast this
    have hx1 : x = 1 := by
      have h := hcop_xy; rw [← hxy_eq] at h; simpa [Nat.Coprime] using h
    have hy1 : y = 1 := by omega
    have hS_emp : S = ∅ := by
      dsimp only [S, bundledBasis, sqfullPrimes, sfPart, sfPrimes]
      rw [hx1, hy1]; simp
    exact hS0 (by rw [hS_emp]; simp)
  set V : ℕ := z.factorization p
  have hpV_dvd_z : ((p : ℤ) ^ V) ∣ (z : ℤ) := by exact_mod_cast Nat.ordProj_dvd z p
  set Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
  set B_nat : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
  set W : ℝ := Real.log ((p : ℝ) * Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2
  have hbak : (V : ℝ) * Real.log (p : ℝ) ≤
      (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ (3 : ℕ) := by
    rcases hrel with hadd | hsub1 | hsub2
    · have hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) + ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        rw [← hx_prod, ← hy_prod, hadd]; exact hpV_dvd_z
      exact c_exp_padic_n_log_baker_squarefree_sum_squarefree hn1 hp hq2 hq_sqf hq_cop hq_p hdvd
    · have hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        rw [← hx_prod, ← hy_prod, hsub1]; exact hpV_dvd_z
      have h1 := c_exp_padic_n_log_baker_squarefree hn1 hp hq2 hq_sqf hq_cop hq_p huv_ne hdvd
      have hpow : (2 : ℝ) ^ (255 * n + 95) ≤ (2 : ℝ) ^ (255 * n + 105) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ =>
        Real.log_nonneg (by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i))
      have hW_nn : 0 ≤ W ^ (3 : ℕ) := by
        have : 0 ≤ Real.log ((p : ℝ) * Ω * (B_nat : ℝ) + 2) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (p : ℝ) * Ω * (B_nat : ℝ) by positivity])
        dsimp only [W]; positivity
      have hln_nn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
        pow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) _
      calc (V : ℝ) * Real.log (p : ℝ)
          ≤ (2 : ℝ) ^ (255 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ (3 : ℕ) := h1
        _ ≤ (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ (3 : ℕ) := by gcongr
    · have hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (v i) - ∏ i : Fin n, (q i : ℤ) ^ (u i)) := by
        rw [← hx_prod, ← hy_prod, hsub2]; exact hpV_dvd_z
      have h1 := c_exp_padic_n_log_baker_squarefree hn1 hp hq2 hq_sqf hq_cop hq_p huv_ne.symm hdvd
      have hBeq : (Finset.univ.sup fun i : Fin n => ((v i : ℤ) - (u i : ℤ)).natAbs) =
          (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs) := by
        congr 1; funext i; rw [← Int.natAbs_neg]; congr 1; ring
      dsimp only at h1; rw [hBeq] at h1
      have hpow : (2 : ℝ) ^ (255 * n + 95) ≤ (2 : ℝ) ^ (255 * n + 105) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ =>
        Real.log_nonneg (by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i))
      have hW_nn : 0 ≤ W ^ (3 : ℕ) := by
        have : 0 ≤ Real.log ((p : ℝ) * Ω * (B_nat : ℝ) + 2) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (p : ℝ) * Ω * (B_nat : ℝ) by positivity])
        dsimp only [W]; positivity
      have hln_nn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
        pow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) _
      calc (V : ℝ) * Real.log (p : ℝ)
          ≤ (2 : ℝ) ^ (255 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ (3 : ℕ) := h1
        _ ≤ (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ (3 : ℕ) := by gcongr
  have hΩ_eq : Ω = ∏ r ∈ S, Real.log (r : ℝ) := by
    dsimp only [Ω]
    calc ∏ i : Fin n, Real.log ((e i).val : ℝ) = ∏ r : {r // r ∈ S}, Real.log (r.val : ℝ) :=
          Fintype.prod_equiv e _ _ fun _ => rfl
      _ = ∏ r ∈ S, Real.log (r : ℝ) := Finset.prod_coe_sort S (fun r => Real.log (r : ℝ))
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ => Real.log_pos (by have := hq2 i; exact_mod_cast (by omega : 1 < q i))
  have hpre_raw : (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤
      Real.exp (4900 * E_sub) * L_R ^ (2 : ℕ) := by
    rw [hΩ_eq]; exact c_exp_baker_prefactor_squarefull_subpoly hx hy hcop_xy hL3 hsq_xy hrad_xy
  have hpre : (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤
      Real.exp (4900 * E_sub) * L_R ^ (2 : ℕ) := by
    have hpow : (2 : ℝ) ^ (255 * n + 105) ≤ (2 : ℝ) ^ (450 * n + 130) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hln_nn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
      pow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) _
    exact le_trans (by gcongr) hpre_raw
  have hΩ_le : Ω ≤ Real.exp (4900 * E_sub) * L_R ^ (2 : ℕ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * n + 130) := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ Real.log 3 := by
      have h := Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
      rwa [Real.log_exp] at h
    have h2 : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
      one_le_pow₀ (le_trans h3 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n + 2))))
    have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) := by nlinarith only [h1, h2]
    nlinarith only [hpre_raw, h12, hΩ_pos]
  have hB_le : (B_nat : ℝ) ≤ 4 * M := by
    have hsup : ∀ i : Fin n, (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ 4 * M := fun i => by
      have hqi2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq2 i
      have hlogqi : (1 : ℝ) / 2 ≤ Real.log (q i : ℝ) :=
        le_trans (by linarith only [Real.log_two_gt_d9] : (1 : ℝ) / 2 ≤ Real.log 2) (Real.log_le_log (by norm_num) hqi2)
      have hexp_le : ∀ (w : ℕ), 1 ≤ w → w ≤ M_val → (∏ r ∈ S, r ^ bundledExpX w r) = w →
          (bundledExpX w (q i) : ℝ) ≤ 2 * Real.log (M_val : ℝ) := fun w hw hwM hpw => by
        have hdvd : (q i) ^ bundledExpX w (q i) ∣ ∏ r ∈ S, r ^ bundledExpX w r :=
          Finset.dvd_prod_of_mem (fun r => r ^ bundledExpX w r) (e i).property
        rw [hpw] at hdvd
        have hle : (q i) ^ bundledExpX w (q i) ≤ M_val := le_trans (Nat.le_of_dvd hw hdvd) hwM
        have h1 := Real.log_le_log (pow_pos (by have := hq2 i; exact_mod_cast (by omega : 0 < q i)) _)
          (by exact_mod_cast hle : (q i : ℝ) ^ bundledExpX w (q i) ≤ (M_val : ℝ))
        rw [Real.log_pow] at h1; nlinarith only [h1, hlogqi]
      have hfx := hexp_le x hx hxM hBprod.1
      have hfy := hexp_le y hy hyM hBprod.2
      have habs : (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ (u i : ℝ) + (v i : ℝ) := by
        have h1 : (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) = |(((u i : ℤ) - (v i : ℤ) : ℤ) : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h1, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
        exact le_trans (abs_sub _ _) (by rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)])
      have hle_m : Real.log (M_val : ℝ) ≤ M := le_max_right 2 _
      dsimp only [u, v] at habs; linarith only [habs, hfx, hfy, hle_m]
    rcases max_choice 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs) with h | h
    · rw [show B_nat = 1 from h]; push_cast; linarith only [hM2_r]
    · rw [show B_nat = Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs from h]
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn1⟩⟩)
        (fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
      rw [hi]; exact hsup i
  have hn_le : (n : ℝ) ≤ 6 * L / L2 := by
    have hm := card_primeFactors_le_four_log_div_log2_m116 (m := sqfullRad (x * y)) hL3 (by rwa [rad_sqfullRad])
    rw [sqfullRad_primeFactors] at hm
    have hn_r : (n : ℝ) ≤ ((sqfullPrimes (x * y)).card : ℝ) + 2 := by exact_mod_cast hBprops.2.2.2.2
    linarith only [hn_r, hm, hL_div_L2_ge1, show 4 * L / L2 + 2 * (L / L2) = 6 * L / L2 by ring]
  have hW_cube := baker_W_cube_squarefull_subpoly (R_sq := R_sq) (p := p) (B := B_nat) (n := n)
    (M := M) (Ω := Ω) (L_R := L_R) hL3 hM2_r hp_le_Rsq hLR_ge1 hLR_le_5M hΩ_pos hΩ_le hB_le hn_le
  have hW_nn : 0 ≤ W ^ (3 : ℕ) := by
    have h1 : 0 ≤ Real.log ((p : ℝ) * Ω * (B_nat : ℝ) + 2) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (p : ℝ) * Ω * (B_nat : ℝ) by positivity])
    dsimp only [W]; positivity
  calc (V : ℝ) * Real.log (p : ℝ)
      ≤ ((2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) * (p : ℝ) * W ^ (3 : ℕ) := by
        have hre : (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω =
            ((2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) * (p : ℝ) := by ring
        calc (V : ℝ) * Real.log (p : ℝ)
            ≤ ((2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω) * W ^ (3 : ℕ) := hbak
          _ = (((2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) * (p : ℝ)) * W ^ (3 : ℕ) := by rw [hre]
    _ ≤ (Real.exp (4900 * E_sub) * L_R ^ (2 : ℕ)) * (p : ℝ) * (Real.exp (200 * E_sub) * (Real.log (M + 2)) ^ (3 : ℕ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hpre (Nat.cast_nonneg p)) hW_cube hW_nn (by positivity)
    _ = (Real.exp (4900 * E_sub) * Real.exp (200 * E_sub)) * (p : ℝ) * L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by ring
    _ = Real.exp (5100 * E_sub) * (p : ℝ) * L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by
        rw [← Real.exp_add]; congr 4; ring
    _ ≤ Real.exp (5110 * E_sub) * (p : ℝ) * L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by
        gcongr; linarith only [hE_ge1]

/-- **정리 116.3 (`c_exp_smooth_part_squarefull_subpoly` — 제곱포함 평활부 상계)**:
서로소 `a + b = c`, `R = rad(abc)`, `sqfullRad (a * b * c) ≤ R_sq` (`3 ≤ log R_sq`), `Q ≥ 0`이면:
$$\sum_{\substack{p \in \mathrm{sqfullPrimes}(abc) \\ p \le Q}} v_p(abc) \log p
  \le \exp\!\left(5120 \cdot \frac{\log R_{\mathrm{sq}} \cdot \log_3 R_{\mathrm{sq}}}{\log_2 R_{\mathrm{sq}}}\right) \cdot Q \cdot
    (\log(R + 2))^2 \cdot (\log(\max 2 (\log c) + 2))^3.$$ -/
theorem c_exp_smooth_part_squarefull_subpoly {a b c R_sq : ℕ} {Q : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hL3 : 3 ≤ Real.log (R_sq : ℝ)) (hsq_le : sqfullRad (a * b * c) ≤ R_sq) (hQ : 0 ≤ Q) :
    (∑ p ∈ (sqfullPrimes (a * b * c)).filter (fun p : ℕ => (p : ℝ) ≤ Q),
      ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) ≤
      Real.exp (5120 * (Real.log (R_sq : ℝ) * log3R (R_sq : ℝ) / log2R (R_sq : ℝ))) * Q *
        (Real.log ((rad (a * b * c) : ℝ) + 2)) ^ (2 : ℕ) *
        (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by
  set R : ℕ := rad (a * b * c)
  set L : ℝ := Real.log (R_sq : ℝ)
  set L2 : ℝ := log2R (R_sq : ℝ)
  set L3 : ℝ := log3R (R_sq : ℝ)
  set E_sub : ℝ := L * L3 / L2
  have hc2 : 2 ≤ c := by omega
  have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hR_le_c3 : R ≤ c ^ 3 := by
    have h1 : R ≤ a * b * c := Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd (a * b * c))
    have h2 : a * b * c ≤ c * c * c := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl
    linarith only [h1, h2, show c * c * c = c ^ 3 by ring]
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := by
    rw [hL2_eq]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) hL3)
    rwa [Real.log_exp] at this
  have hL3_gt1 : 1 < L3 := by
    dsimp only [L3, log3R]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) (le_max_left 3 L2))
    rwa [Real.log_exp] at this
  have hL_div_L2_ge1 : 1 ≤ L / L2 := by
    rw [one_le_div (by linarith only [hL2_gt1])]
    have h1 : L2 ≤ L / 2 := by
      rw [hL2_eq]
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h
      linarith only [h, Real.log_two_lt_d9]
    linarith only [h1, hL3]
  have hE_ge1 : 1 ≤ E_sub := by
    have h1 := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
    linarith only [h1, hL_div_L2_ge1, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  have hper : ∀ p ∈ sqfullPrimes (a * b * c),
      ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
        Real.exp (5110 * E_sub) * (p : ℝ) * (Real.log ((R : ℝ) + 2)) ^ (2 : ℕ) *
          (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := fun p hp_sq => by
    have hp_mem : p ∈ (a * b * c).primeFactors := (Finset.mem_filter.mp hp_sq).1
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_le_Rsq : p ≤ R_sq := le_trans (Nat.le_of_dvd (sqfullRad_pos _) (Finset.dvd_prod_of_mem id hp_sq)) hsq_le
    have hpdvd : p ∣ a * b * c := Nat.dvd_of_mem_primeFactors hp_mem
    rcases hp.dvd_mul.mp hpdvd with hp_ab | hp_c
    · rcases hp.dvd_mul.mp hp_ab with hp_a | hp_b
      · have hp_nb : ¬ p ∣ b := fun h => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_a h)
        have hp_nc : ¬ p ∣ c := fun h => hp.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd hp_a h)
        have hfeq : (a * b * c).factorization p = a.factorization p := by
          rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
          simp [Nat.factorization_eq_zero_of_not_dvd hp_nb, Nat.factorization_eq_zero_of_not_dvd hp_nc]
        rw [hfeq]
        have hsq_cb : sqfullRad (c * b) ≤ R_sq := by
          have h1 : sqfullRad (c * b) ≤ sqfullRad ((c * b) * a) :=
            sqfullRad_le_mul_of_coprime (Nat.mul_pos (by omega) hb) ha (Nat.Coprime.mul_left hcop_ac.symm hcop.symm)
          rw [show (c * b) * a = a * b * c by ring] at h1; exact le_trans h1 hsq_le
        exact c_exp_padic_per_prime_squarefull_subpoly (x := c) (y := b) (z := a) (R_sq := R_sq) (R := R) (M_val := c) (p := p)
          (by omega) hb ha hc2 hL3 hcop_bc.symm hcop_ac.symm hcop.symm hsq_cb hp_le_Rsq
          (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono ⟨a, by ring⟩ (by positivity))))
          hR_le_c3 le_rfl (by omega) (Or.inr (Or.inl (by omega))) (Nat.mem_primeFactors.mpr ⟨hp, hp_a, by omega⟩)
      · have hp_na : ¬ p ∣ a := fun h => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h hp_b)
        have hp_nc : ¬ p ∣ c := fun h => hp.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hp_b h)
        have hfeq : (a * b * c).factorization p = b.factorization p := by
          rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
          simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nc]
        rw [hfeq]
        have hsq_ca : sqfullRad (c * a) ≤ R_sq := by
          have h1 : sqfullRad (c * a) ≤ sqfullRad ((c * a) * b) :=
            sqfullRad_le_mul_of_coprime (Nat.mul_pos (by omega) ha) hb (Nat.Coprime.mul_left hcop_bc.symm hcop)
          rw [show (c * a) * b = a * b * c by ring] at h1; exact le_trans h1 hsq_le
        exact c_exp_padic_per_prime_squarefull_subpoly (x := c) (y := a) (z := b) (R_sq := R_sq) (R := R) (M_val := c) (p := p)
          (by omega) ha hb hc2 hL3 hcop_ac.symm hcop_bc.symm hcop hsq_ca hp_le_Rsq
          (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono ⟨b, by ring⟩ (by positivity))))
          hR_le_c3 le_rfl (by omega) (Or.inr (Or.inl (by omega))) (Nat.mem_primeFactors.mpr ⟨hp, hp_b, by omega⟩)
    · have hp_na : ¬ p ∣ a := fun h => hp.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hp_c)
      have hp_nb : ¬ p ∣ b := fun h => hp.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hp_c)
      have hfeq : (a * b * c).factorization p = c.factorization p := by
        rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nb]
      rw [hfeq]
      have hsq_ab : sqfullRad (a * b) ≤ R_sq :=
        le_trans (sqfullRad_le_mul_of_coprime (Nat.mul_pos ha hb) (by omega) (Nat.Coprime.mul_left hcop_ac hcop_bc)) hsq_le
      exact c_exp_padic_per_prime_squarefull_subpoly (x := a) (y := b) (z := c) (R_sq := R_sq) (R := R) (M_val := c) (p := p)
        ha hb (by omega) hc2 hL3 hcop hcop_ac hcop_bc hsq_ab hp_le_Rsq
        (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono ⟨c, by ring⟩ (by positivity))))
        hR_le_c3 (by omega) (by omega) (Or.inl (by omega)) (Nat.mem_primeFactors.mpr ⟨hp, hp_c, by omega⟩)
  set S_sm := (sqfullPrimes (a * b * c)).filter (fun p : ℕ => (p : ℝ) ≤ Q)
  have hcard_le : (S_sm.card : ℝ) ≤ 4 * E_sub := by
    have h1 : S_sm.card ≤ (sqfullPrimes (a * b * c)).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 := card_primeFactors_le_four_log_div_log2_m116 (m := sqfullRad (a * b * c)) hL3 (by rwa [rad_sqfullRad])
    rw [sqfullRad_primeFactors] at h2
    have h3 : 4 * L / L2 ≤ 4 * E_sub := by
      have := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ 4 * L / L2 by positivity)
      linarith only [this, show 4 * L / L2 * L3 = 4 * E_sub by dsimp only [E_sub]; ring]
    exact le_trans (by exact_mod_cast h1) (le_trans h2 h3)
  have h4E_le : 4 * E_sub ≤ Real.exp (10 * E_sub) := by
    have := Real.add_one_le_exp (10 * E_sub); linarith only [this, hE_ge1]
  have hM_nn : 0 ≤ (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by
    have h1 : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := Real.log_nonneg (by linarith [le_max_left (2 : ℝ) (Real.log (c : ℝ))])
    positivity
  calc ∑ p ∈ S_sm, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)
      ≤ ∑ _p ∈ S_sm, (Real.exp (5110 * E_sub) * Q * (Real.log ((R : ℝ) + 2)) ^ (2 : ℕ) *
          (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have h1 := hper p (Finset.mem_filter.mp hp).1
        have hpQ : (p : ℝ) ≤ Q := (Finset.mem_filter.mp hp).2
        have h2 := mul_le_mul_of_nonneg_left hpQ (Real.exp_pos (5110 * E_sub)).le
        have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (sq_nonneg (Real.log ((R : ℝ) + 2))) hM_nn)
        linarith only [h1, h3]
    _ = (S_sm.card : ℝ) * (Real.exp (5110 * E_sub) * Q * (Real.log ((R : ℝ) + 2)) ^ (2 : ℕ) *
          (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (10 * E_sub) * (Real.exp (5110 * E_sub) * Q * (Real.log ((R : ℝ) + 2)) ^ (2 : ℕ) *
          (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ)) :=
        mul_le_mul_of_nonneg_right (le_trans hcard_le h4E_le) (by positivity)
    _ = (Real.exp (10 * E_sub) * Real.exp (5110 * E_sub)) * Q * (Real.log ((R : ℝ) + 2)) ^ (2 : ℕ) *
          (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by ring
    _ = Real.exp (5120 * E_sub) * Q * (Real.log ((R : ℝ) + 2)) ^ (2 : ℕ) *
          (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by
        rw [← Real.exp_add]; congr 4; ring

/-- **정리 116.4 (`unconditional_polylog_abc_of_bounded_squarefullRadical` — 유계 $R_{\mathrm{sq}}$ 전역 다항로그 `abc`!)**:
임의의 상수 $R_0 \ge 1$에 대해 양의 상수 $K(R_0) > 0$가 존재하여,
$R_{\mathrm{sq}}(a b c) \le R_0$인 **모든** 서로소 $a + b = c$ ($\omega(a), \omega(b), \omega(c)$ 모두 무제한!)에서:
$$\log c \le K(R_0) \cdot (\log(\operatorname{rad}(a b c) + 2))^3.$$ -/
theorem unconditional_polylog_abc_of_bounded_squarefullRadical (R_bound : ℕ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        sqfullRad (a * b * c) ≤ R_bound →
        Real.log (c : ℝ) ≤ K * (Real.log ((rad (a * b * c) : ℝ) + 2)) ^ (3 : ℕ) := by
  set R_eff : ℕ := max 30 R_bound
  have hL3 : 3 ≤ Real.log (R_eff : ℝ) := by
    have he3 : Real.exp 3 ≤ 30 := by
      have h1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 3
      rw [← Real.exp_natCast_mul] at h2; norm_num at h2; linarith only [h2]
    have h30 : (30 : ℝ) ≤ (R_eff : ℝ) := by exact_mod_cast le_max_left 30 R_bound
    have := Real.log_le_log (Real.exp_pos 3) (le_trans he3 h30); rwa [Real.log_exp] at this
  set E_eff : ℝ := Real.log (R_eff : ℝ) * log3R (R_eff : ℝ) / log2R (R_eff : ℝ)
  set A₀ : ℝ := Real.exp (5120 * E_eff) * (R_eff : ℝ) + 2
  have hA₀_ge2 : 2 ≤ A₀ := by
    have h1 : 0 ≤ Real.exp (5120 * E_eff) * (R_eff : ℝ) := by positivity
    dsimp only [A₀]; linarith only [h1]
  -- Initial bootstrap: H ≤ (64 * A₀)^2 * L_R^4; second bootstrap: (log(H+2))^3 ≤ C₁ * L_R^(1/2) ⇒ H ≤ K * L_R^3!
  set C_boot : ℝ := (Real.log ((64 * A₀) ^ (2 : ℕ) + 2) + 16) ^ (3 : ℕ)
  set K_fin : ℝ := max 1 (A₀ * C_boot)
  refine ⟨K_fin, lt_of_lt_of_le (by norm_num) (le_max_left 1 _), ?_⟩
  intro a b c ha hb hcop habc hsq_bd
  have hc2 : 2 ≤ c := by omega
  set R : ℕ := rad (a * b * c)
  set L_R : ℝ := Real.log ((R : ℝ) + 2)
  have hLR_ge1 : 1 ≤ L_R := by
    have h3 : Real.exp 1 ≤ (R : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast rad_pos (a * b * c)
      linarith only [this, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hsq_eff : sqfullRad (a * b * c) ≤ R_eff := le_trans hsq_bd (le_max_right 30 R_bound)
  -- All squarefull primes of `a * b * c` are `≤ R_eff`, so smooth-part with `Q = R_eff` captures ALL of them!
  have hsm := c_exp_smooth_part_squarefull_subpoly ha hb hcop habc hL3 hsq_eff (Nat.cast_nonneg R_eff)
  have hfilt_eq : (sqfullPrimes (a * b * c)).filter (fun p : ℕ => (p : ℝ) ≤ (R_eff : ℝ)) = sqfullPrimes (a * b * c) := by
    refine Finset.filter_true_of_mem fun p hp => ?_
    exact_mod_cast le_trans (Nat.le_of_dvd (sqfullRad_pos _) (Finset.dvd_prod_of_mem id hp)) hsq_eff
  rw [hfilt_eq] at hsm
  -- Bound `log c ≤ log(abc) = sum(sf) + sum(sq) ≤ L_R + exp(5120 E_eff) * R_eff * L_R^2 * (log(M+2))^3`!
  set M : ℝ := max 2 (Real.log (c : ℝ))
  have hM2 : 2 ≤ M := le_max_left 2 _
  have hlogM_ge1 : 1 ≤ Real.log (M + 2) := by
    have h4 : Real.exp 1 ≤ M + 2 := by linarith only [hM2, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
  have hlogc_le_A : M ≤ A₀ * L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by
    have hsf_sum : ∑ p ∈ sfPrimes (a * b * c), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤ L_R := by
      have h1 : ∑ p ∈ sfPrimes (a * b * c), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) =
          ∑ p ∈ sfPrimes (a * b * c), Real.log (p : ℝ) :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2, Nat.cast_one, one_mul]
      rw [h1]
      have hlp := Real.log_prod (s := sfPrimes (a * b * c)) (f := fun p : ℕ => (p : ℝ)) (fun p hp =>
        (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne')
      rw [← hlp]
      have hprod_le : ∏ p ∈ sfPrimes (a * b * c), p ≤ R := sfPart_le_rad (a * b * c)
      exact Real.log_le_log (Finset.prod_pos fun p hp =>
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
        (by rw [← Nat.cast_prod]; exact_mod_cast (by omega : ∏ p ∈ sfPrimes (a * b * c), p ≤ R + 2))
    have hlog_abc_split : Real.log ((a * b * c : ℕ) : ℝ) =
        (∑ p ∈ sfPrimes (a * b * c), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ sqfullPrimes (a * b * c), ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) := by
      rw [log_eq_sum_factorization_mul_log (Nat.mul_pos (Nat.mul_pos ha hb) (by omega))]
      have hnot : sqfullPrimes (a * b * c) = (a * b * c).primeFactors.filter (fun p => ¬ (a * b * c).factorization p = 1) := by
        ext p; simp only [sqfullPrimes, Finset.mem_filter]
        refine ⟨fun ⟨hp, h2⟩ => ⟨hp, by omega⟩, fun ⟨hp, hne1⟩ => ⟨hp, ?_⟩⟩
        have hge1 : 1 ≤ (a * b * c).factorization p :=
          Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) (by positivity) (Nat.dvd_of_mem_primeFactors hp)
        omega
      rw [hnot, sfPrimes, Finset.sum_filter_add_sum_filter_not]
    have hlogc_le_abc : Real.log (c : ℝ) ≤ Real.log ((a * b * c : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < c))
        (by exact_mod_cast (Nat.le_mul_of_pos_left c (Nat.mul_pos ha hb) : c ≤ a * b * c))
    have hLR1 : L_R ≤ L_R ^ (2 : ℕ) := by nlinarith only [hLR_ge1]
    have hLR2_ge1 : 1 ≤ L_R ^ (2 : ℕ) := one_le_pow₀ hLR_ge1
    have hM3_ge1 : 1 ≤ (Real.log (M + 2)) ^ (3 : ℕ) := one_le_pow₀ hlogM_ge1
    have h2le : (2 : ℝ) ≤ 2 * L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by nlinarith only [hLR2_ge1, hM3_ge1]
    have hLR_term : L_R ≤ 2 * L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by nlinarith only [hLR1, hM3_ge1]
    dsimp only [M]
    refine max_le ?_ ?_
    · have hA2 : 2 ≤ A₀ := hA₀_ge2
      nlinarith only [h2le, hA2, hLR2_ge1, hM3_ge1]
    · dsimp only [A₀]; linarith only [hlogc_le_abc, hlog_abc_split, hsf_sum, hsm, hLR_term]
  -- Bootstrap 1: `M ≤ (64 * A₀)^2 * L_R^4`
  have hM_boot1 : M ≤ (64 * A₀) ^ (2 : ℕ) * L_R ^ (4 : ℕ) := by
    have h64 := log_cube_le_64_sqrt_m116 (by linarith only [hM2] : 1 ≤ M)
    have h1 : M ≤ (64 * A₀ * L_R ^ (2 : ℕ)) * Real.sqrt M := by
      calc M ≤ A₀ * L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := hlogc_le_A
        _ ≤ A₀ * L_R ^ (2 : ℕ) * (64 * Real.sqrt M) := mul_le_mul_of_nonneg_left h64 (by positivity)
        _ = (64 * A₀ * L_R ^ (2 : ℕ)) * Real.sqrt M := by ring
    have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by linarith only [hM2])
    have hsq_M : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (by linarith only [hM2])
    have hsqrt_le : Real.sqrt M ≤ 64 * A₀ * L_R ^ (2 : ℕ) := by nlinarith only [h1, hsq_M, hsqrt_pos]
    have h2 := pow_le_pow_left₀ hsqrt_pos.le hsqrt_le 2
    rw [Real.sq_sqrt (by linarith only [hM2])] at h2
    linarith only [h2, show (64 * A₀ * L_R ^ (2 : ℕ)) ^ 2 = (64 * A₀) ^ (2 : ℕ) * L_R ^ (4 : ℕ) by ring]
  -- Bootstrap 2: `(log(M + 2))^3 ≤ C_boot * L_R`
  have hlogM_boot2 : (Real.log (M + 2)) ^ (3 : ℕ) ≤ C_boot * L_R := by
    have h1 : M + 2 ≤ ((64 * A₀) ^ (2 : ℕ) + 2) * L_R ^ (4 : ℕ) := by
      have hL4 : 1 ≤ L_R ^ (4 : ℕ) := one_le_pow₀ hLR_ge1
      nlinarith only [hM_boot1, hL4]
    have h2 := Real.log_le_log (by linarith only [hM2]) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at h2
    have hlogLR_le : Real.log L_R ≤ 4 * L_R ^ ((1 : ℝ) / 6) :=
      le_trans (Real.log_le_log (by linarith only [hLR_ge1]) (by linarith : L_R ≤ L_R + 2))
        (log_le_four_rpow_sixth_m116 hLR_ge1)
    have hLR6_ge1 : (1 : ℝ) ≤ L_R ^ ((1 : ℝ) / 6) := Real.one_le_rpow hLR_ge1 (by norm_num)
    have h3 : Real.log (M + 2) ≤ (Real.log ((64 * A₀) ^ (2 : ℕ) + 2) + 16) * L_R ^ ((1 : ℝ) / 6) := by
      have hlogA_nn : 0 ≤ Real.log ((64 * A₀) ^ (2 : ℕ) + 2) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (64 * A₀) ^ (2 : ℕ) by positivity])
      nlinarith only [h2, hlogLR_le, hLR6_ge1, hlogA_nn]
    have hcube := pow_le_pow_left₀ (by linarith only [hlogM_ge1]) h3 3
    rw [mul_pow, ← Real.rpow_natCast (L_R ^ ((1 : ℝ) / 6)) 3, ← Real.rpow_mul (by linarith only [hLR_ge1]),
        show ((1 : ℝ) / 6) * ((3 : ℕ) : ℝ) = 1 / 2 by norm_num] at hcube
    have hhalf_le : L_R ^ ((1 : ℝ) / 2) ≤ L_R := by
      calc L_R ^ ((1 : ℝ) / 2) ≤ L_R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hLR_ge1 (by norm_num)
        _ = L_R := Real.rpow_one L_R
    have hCb_nn : 0 ≤ C_boot := by
      have hlogA_nn : 0 ≤ Real.log ((64 * A₀) ^ (2 : ℕ) + 2) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (64 * A₀) ^ (2 : ℕ) by positivity])
      dsimp only [C_boot]; positivity
    exact le_trans hcube (mul_le_mul_of_nonneg_left hhalf_le hCb_nn)
  calc Real.log (c : ℝ) ≤ M := le_max_right 2 _
    _ ≤ A₀ * L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := hlogc_le_A
    _ ≤ A₀ * L_R ^ (2 : ℕ) * (C_boot * L_R) := mul_le_mul_of_nonneg_left hlogM_boot2 (by positivity)
    _ = (A₀ * C_boot) * L_R ^ (3 : ℕ) := by ring
    _ ≤ K_fin * L_R ^ (3 : ℕ) := mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)

end SquarefullBakerBounds

/-! ## Section 3: 제곱포함 근기($R_{\mathrm{sq}}$) 다중 스케일 계단식 루카스 전단 소거 엔진 -/

section SquarefullShearedEngine

private lemma one_lt_log_three_m116 : (1 : ℝ) < Real.log 3 := by
  have h : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 := Real.log_lt_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at h1

private lemma log_two_lt_one_m116 : Real.log 2 < (1 : ℝ) := by
  have h : (2 : ℝ) < Real.exp 1 := by linarith only [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have h1 := Real.log_lt_log (by norm_num) h
  rwa [Real.log_exp] at h1

private lemma log2R_gt_one_m116 (x : ℝ) : 1 < log2R x :=
  lt_of_lt_of_le one_lt_log_three_m116 (Real.log_le_log (by norm_num) (le_max_left 3 _))

private lemma log3R_gt_one_m116 (x : ℝ) : 1 < log3R x :=
  lt_of_lt_of_le one_lt_log_three_m116 (Real.log_le_log (by norm_num) (le_max_left 3 _))

private lemma log_le_half_self_m116 {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x / 2 by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at h1
  linarith only [h1, log_two_lt_one_m116]

private lemma log_le_sqrt_self_m116 {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := log_le_half_self_m116 hs_pos
  rw [Real.log_sqrt hx.le] at h1
  linarith only [h1]

private lemma log_le_four_rpow_quarter_m116 {u : ℝ} (hu : 0 < u) : Real.log u ≤ 4 * u ^ ((1 : ℝ) / 4) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu ((1 : ℝ) / 4))
  rw [Real.log_rpow hu] at h1
  linarith only [h1]

private lemma card_large_primes_le_m116 {S : Finset ℕ} {R : ℕ} {α : ℝ}
    (hR : (2 : ℝ) ≤ (R : ℝ)) (hα : 0 < α)
    (hprod : ∏ q ∈ S, q ≤ R) (hbig : ∀ q ∈ S, (R : ℝ) ^ α < (q : ℝ)) :
    (S.card : ℝ) * α ≤ 1 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR])
  have h1 : ((R : ℝ) ^ α) ^ S.card ≤ (R : ℝ) := by
    calc ((R : ℝ) ^ α) ^ S.card
        = ∏ _q ∈ S, (R : ℝ) ^ α := by simp
      _ ≤ ∏ q ∈ S, (q : ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q hq => (hbig q hq).le
      _ = ((∏ q ∈ S, q : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (R : ℝ) := by exact_mod_cast hprod
  have h2 := Real.log_le_log (pow_pos (Real.rpow_pos_of_pos hR_pos α) S.card) h1
  rw [Real.log_pow, Real.log_rpow hR_pos] at h2
  nlinarith only [h2, hlogR_pos]

set_option maxHeartbeats 1600000 in
/-- **핵심 보조정리 116.5 (`kill_at_weighted_prime_squarefull_m116`)**:
제곱포함 근기 $R_{\mathrm{sq}}$에 대한 가중 우세 소인수 $p \in \mathrm{sqfullPrimes}(z)$ ($p > R_{\mathrm{sq}}^{\varepsilon/8}$)에서
다중 스케일 계단식 루카스 전단 엔진으로 모순을 도출한다! -/
private lemma kill_at_weighted_prime_squarefull_m116
    {x y z R p : ℕ} {ε H L_R : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hrel : x + y = z ∨ y + z = x)
    (hR_eq : R = sqfullRad (x * y * z))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hH_pos : 0 < H)
    (hLR_ge_Lsq : Real.log (R : ℝ) ≤ L_R)
    (hBR_sq_le : (Real.log (L_R + 2)) ^ (2 : ℕ) ≤ L_R ^ ((1 : ℝ) / 2))
    (hx_le_H : Real.log (x : ℝ) ≤ H) (hy_le_H : Real.log (y : ℝ) ≤ H) (hz_le_H : Real.log (z : ℝ) ≤ H)
    (hgap_x : H - Real.log (x : ℝ) ≤ (R : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2))
    (hgap_y : H - Real.log (y : ℝ) ≤ (R : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2))
    (hsmooth : ∑ q ∈ (x * y * z).primeFactors.filter (fun q : ℕ =>
          (x * y * z).factorization q = 1 ∨ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)),
        ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) ≤ (R : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2))
    (hp_sq : p ∈ sqfullPrimes z)
    (hp_big : (R : ℝ) ^ (ε / 8) < (p : ℝ))
    (hp_weighted : Real.log (p : ℝ) / Real.log (R : ℝ) ≤ (2 / 5) * (((z.factorization p : ℝ) * Real.log (p : ℝ)) / H))
    (hH_big_full : (R : ℝ) ^ ε * L_R ^ (3 : ℕ) < H)
    (hR_ge2 : (2 : ℝ) ≤ (R : ℝ))
    (hR_thresh :
      let γ : ℝ := ((z.factorization p : ℝ) * Real.log (p : ℝ)) / H
      let τ : ℝ := min (1 / 2) (ε / (2 * γ))
      let δ : ℝ := (τ / 5) * γ
      let k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / ε⌉₊ + 1))
      let K_step : ℕ := ⌈40 * (k_sc : ℝ) / τ⌉₊
      let η : ℝ := τ / 80
      let M_bud : ℝ := (τ * γ) / 200
      let m_blk : ℕ := 128 * K_step
      let r : ℕ := k_sc * m_blk
      let N_buck : ℕ := 2 ^ k_sc * m_blk
      let M_fejer : ℕ := 32 * N_buck ^ 2
      let B_const : ℕ := max 1 (⌈64 / (ε * M_bud)⌉₊ + 1)
      let C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
      let C_eX : ℝ := 32 * (K_step : ℝ) / (ε * γ)
      let C_pig : ℝ := 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 10
      let C_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX)
      max (1000 / ε) (C_NK * 16 / (ε * M_bud)) ≤ Real.log (R : ℝ) ∧
      30 / M_bud ≤ (R : ℝ) ^ (ε / 12) ∧
      (16 / ε + 3) / M_bud ≤ (R : ℝ) ^ (ε / 4) ∧
      (12 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) / M_bud ≤ (R : ℝ) ^ ε ∧
      (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ)) * Real.log (R : ℝ) ≤ (R : ℝ) ^ ε ∧
      (8 : ℝ) ≤ (R : ℝ) ^ (ε ^ 2 / 16) ∧
      C_pig ≤ (R : ℝ) ^ (ε / 30) ∧
      (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) ∧
      44 * C_fejer * (Real.log (R : ℝ)) ^ 2 < (R : ℝ) ^ (ε / 10) ∧
      H ≤ (R : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ)) :
    False := by
  have hp_mem : p ∈ z.primeFactors := (Finset.mem_filter.mp hp_sq).1
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_ge2]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR_ge2])
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  set m : ℕ := z.factorization p
  have hm_pos : 1 ≤ m := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)
  set γ : ℝ := ((m : ℝ) * Real.log (p : ℝ)) / H
  have hlogp_ge : (ε / 8) * Real.log (R : ℝ) ≤ Real.log (p : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos _) hp_big
    rw [Real.log_rpow hR_pos] at h1; exact h1.le
  have hlogp_le : Real.log (p : ℝ) ≤ Real.log (R : ℝ) := by
    have hp_dvd_R : p ∣ R := by
      rw [hR_eq]
      have hsub : sqfullPrimes z ⊆ sqfullPrimes (x * y * z) := by
        rw [sqfullPrimes_mul_of_coprime (Nat.mul_pos hx hy) hz (Nat.Coprime.mul_left hcop_xz hcop_yz)]
        exact Finset.subset_union_right
      exact Finset.dvd_prod_of_mem id (hsub hp_sq)
    exact Real.log_le_log hp_rpos (by exact_mod_cast Nat.le_of_dvd (by rw [hR_eq]; exact sqfullRad_pos _) hp_dvd_R)
  have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by positivity) hlogp_ge
  have hγ_le1 : γ ≤ 1 := by
    dsimp only [γ]; rw [div_le_one hH_pos]
    have hpm_le_z : p ^ m ≤ z := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd z p)
    have h1 := Real.log_le_log (pow_pos hp_rpos m) (by exact_mod_cast hpm_le_z : (p : ℝ) ^ m ≤ (z : ℝ))
    rw [Real.log_pow] at h1; exact le_trans h1 hz_le_H
  have hγ_ge : (5 / 16) * ε ≤ γ := by
    have h1 : ε / 8 ≤ Real.log (p : ℝ) / Real.log (R : ℝ) := (le_div_iff₀ hlogR_pos).mpr hlogp_ge
    have h2 : ε / 8 ≤ (2 / 5) * γ := le_trans h1 hp_weighted
    linarith only [h2]
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_ge
  set τ : ℝ := min (1 / 2) (ε / (2 * γ))
  have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
  have hτ_le_frac : τ ≤ ε / (2 * γ) := min_le_right _ _
  have hτ_ge_eps2 : ε / 2 ≤ τ := by
    refine le_min (by linarith only [hε_le]) ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [hγ_le1, hε_pos]
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by positivity) hτ_ge_eps2
  set δ : ℝ := (τ / 5) * γ
  have hδ_ge_lin : ε / 32 ≤ δ := by
    dsimp only [δ]
    by_cases hcase : ε / (2 * γ) ≤ 1 / 2
    · rw [show τ = ε / (2 * γ) from min_eq_right hcase]
      have hrew : (ε / (2 * γ) / 5) * γ = ε / 10 := by field_simp [hγ_pos.ne']; ring
      linarith only [hrew, hε_pos]
    · push Not at hcase
      rw [show τ = 1 / 2 from min_eq_left hcase.le]
      linarith only [hγ_ge]
  set k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / ε⌉₊ + 1))
  set K_step : ℕ := ⌈40 * (k_sc : ℝ) / τ⌉₊
  set η : ℝ := τ / 80
  set M_bud : ℝ := (τ * γ) / 200
  set m_blk : ℕ := 128 * K_step
  set r : ℕ := k_sc * m_blk
  set N_buck : ℕ := 2 ^ k_sc * m_blk
  set M_fejer : ℕ := 32 * N_buck ^ 2
  set B_const : ℕ := max 1 (⌈64 / (ε * M_bud)⌉₊ + 1)
  set C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
  set C_eX : ℝ := 32 * (K_step : ℝ) / (ε * γ)
  set C_pig : ℝ := 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 10
  set C_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX)
  rcases hR_thresh with ⟨hR_log_big, hRt1, hRt2, hRt3, hRt4, hRt5, hRt6, hRt7, hRt8, hR_H_le⟩
  change max (1000 / ε) (C_NK * 16 / (ε * M_bud)) ≤ Real.log (R : ℝ) at hR_log_big
  change 30 / M_bud ≤ (R : ℝ) ^ (ε / 12) at hRt1
  change (16 / ε + 3) / M_bud ≤ (R : ℝ) ^ (ε / 4) at hRt2
  change (12 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) / M_bud ≤ (R : ℝ) ^ ε at hRt3
  change (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ)) * Real.log (R : ℝ) ≤ (R : ℝ) ^ ε at hRt4
  change C_pig ≤ (R : ℝ) ^ (ε / 30) at hRt6
  change (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) at hRt7
  change 44 * C_fejer * (Real.log (R : ℝ)) ^ 2 < (R : ℝ) ^ (ε / 10) at hRt8
  change H ≤ (R : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) at hR_H_le
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by dsimp only [δ]; nlinarith only [hτ_le_half, hτ_pos, hγ_le1, hγ_pos]
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 160 := by dsimp only [η]; linarith only [hτ_le_half]
  have hMbud_pos : 0 < M_bud := by positivity
  have hk_pos : 1 ≤ k_sc := le_max_left _ _
  have hK_ge_real : 40 * (k_sc : ℝ) / τ ≤ (K_step : ℝ) := Nat.le_ceil _
  have hK_ge80 : (80 : ℝ) ≤ (K_step : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k_sc : ℝ) := by exact_mod_cast hk_pos
    have h1 : (80 : ℝ) ≤ 40 * (k_sc : ℝ) / τ := by
      rw [le_div_iff₀ hτ_pos]; nlinarith only [hτ_le_half, hk1, hτ_pos]
    exact le_trans h1 hK_ge_real
  have hK_pos : 1 ≤ K_step := by
    have h1 : (1 : ℝ) ≤ (K_step : ℝ) := by linarith only [hK_ge80]
    exact_mod_cast h1
  have hmblk_pos : 1 ≤ m_blk := by dsimp only [m_blk]; omega
  have hr_ge2 : 2 ≤ r := by dsimp only [r, m_blk]; nlinarith only [hk_pos, hK_pos]
  have hr_ge1 : 1 ≤ r := by omega
  have hr_rpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_ge1
  have hNbuck_ge2 : 2 ≤ N_buck := by
    have h2k : 2 ≤ 2 ^ k_sc := Nat.le_self_pow (by omega) 2
    dsimp only [N_buck]; nlinarith only [h2k, hmblk_pos]
  have hB_pos : 1 ≤ B_const := le_max_left _ _
  have hCNK_ge1 : 1 ≤ C_NK := by dsimp only [C_NK]; linarith [pow_nonneg (show (0 : ℝ) ≤ 16 * (r : ℝ) / η by positivity) r]
  have hlogR_ge_1000 : 1000 / ε ≤ Real.log (R : ℝ) := le_trans (le_max_left _ _) hR_log_big
  have hlogR_ge1 : 1 ≤ Real.log (R : ℝ) := by
    have : (1 : ℝ) ≤ 1000 / ε := (one_le_div hε_pos).mpr (by linarith only [hε_le])
    linarith only [hlogR_ge_1000, this]
  have hLR_ge10 : (10 : ℝ) ≤ L_R := by
    have : (10000 : ℝ) ≤ 1000 / ε := by rw [le_div_iff₀ hε_pos]; linarith only [hε_le, hε_pos]
    linarith only [hlogR_ge_1000, hLR_ge_Lsq, this]
  have hLR_ge1 : (1 : ℝ) ≤ L_R := by linarith only [hLR_ge10]
  have hLR_pos : 0 < L_R := by linarith only [hLR_ge10]
  set B_R : ℝ := Real.log (L_R + 2)
  have hBR_ge1 : 1 ≤ B_R := by
    have h4 : Real.exp 1 ≤ L_R + 2 := by linarith only [hLR_ge10, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
  have hBR_le_LR : B_R ≤ L_R := by
    have h := Real.log_le_sub_one_of_pos (by linarith only [hLR_ge10] : 0 < L_R + 2)
    have h1 : B_R ≤ L_R + 1 := by dsimp only [B_R]; linarith only [h]
    have h2 : B_R ^ (2 : ℕ) ≤ L_R ^ ((1 : ℝ) / 2) := hBR_sq_le
    have h3 : B_R ≤ B_R ^ (2 : ℕ) := by nlinarith only [hBR_ge1]
    have h4 : L_R ^ ((1 : ℝ) / 2) ≤ L_R := by
      calc L_R ^ ((1 : ℝ) / 2) ≤ L_R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hLR_ge1 (by norm_num)
        _ = L_R := Real.rpow_one L_R
    linarith only [h2, h3, h4]
  have hH_big : (R : ℝ) ^ ε < H := by
    have h1 : (1 : ℝ) ≤ L_R ^ (3 : ℕ) := one_le_pow₀ hLR_ge1
    have h2 : (R : ℝ) ^ ε ≤ (R : ℝ) ^ ε * L_R ^ (3 : ℕ) := le_mul_of_one_le_right (by positivity) h1
    exact lt_of_le_of_lt h2 hH_big_full
  have hp_tau_le_R5 : (p : ℝ) ^ τ ≤ (R : ℝ) ^ (ε / 5) := by
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hp_rpos τ) (Real.rpow_pos_of_pos hR_pos _),
        Real.log_rpow hp_rpos, Real.log_rpow hR_pos]
    have hlogp_wt : Real.log (p : ℝ) ≤ (2 / 5) * γ * Real.log (R : ℝ) := (div_le_iff₀ hlogR_pos).mp hp_weighted
    calc τ * Real.log (p : ℝ)
        ≤ (ε / (2 * γ)) * ((2 / 5) * γ * Real.log (R : ℝ)) :=
          mul_le_mul hτ_le_frac hlogp_wt hlogp_pos.le (by positivity)
      _ = (ε / 5) * Real.log (R : ℝ) := by field_simp [hγ_pos.ne']
  have hm_ge_raw : γ * H / Real.log (R : ℝ) ≤ (m : ℝ) := by
    have h1 : γ * H = (m : ℝ) * Real.log (p : ℝ) := by dsimp only [γ]; field_simp [hH_pos.ne']
    rw [div_le_iff₀ hlogR_pos]
    exact le_trans h1.le (mul_le_mul_of_nonneg_left hlogp_le (Nat.cast_nonneg m))
  have hm_le_raw : (m : ℝ) ≤ (8 / ε) * (H / Real.log (R : ℝ)) := by
    have h1 : (m : ℝ) * ((ε / 8) * Real.log (R : ℝ)) ≤ H :=
      le_trans (mul_le_mul_of_nonneg_left hlogp_ge (Nat.cast_nonneg m)) ((div_le_one hH_pos).mp hγ_le1)
    have h3 : (m : ℝ) ≤ H / ((ε / 8) * Real.log (R : ℝ)) := (le_div_iff₀ (by positivity)).mpr h1
    have h4 : H / ((ε / 8) * Real.log (R : ℝ)) = (8 / ε) * (H / Real.log (R : ℝ)) := by
      field_simp [hε_pos.ne', hlogR_pos.ne']
    linarith only [h3, h4]
  have hm_big : 10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η ≤ (m : ℝ) := by
    have h1 : (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η) * Real.log (R : ℝ) =
        γ * ((10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ)) * Real.log (R : ℝ)) := by
      field_simp [hγ_pos.ne', hη_pos.ne']
    have h2 : (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η) * Real.log (R : ℝ) ≤ γ * H := by
      rw [h1]; exact mul_le_mul_of_nonneg_left (le_trans hRt4 hH_big.le) hγ_pos.le
    exact le_trans ((le_div_iff₀ hlogR_pos).mpr h2) hm_ge_raw
  -- Split `x`, `y` into (squarefree OR `≤ R^(ε/8)`) vs (squarefull AND `> R^(ε/8)`):
  set Px : Finset ℕ := x.primeFactors.filter (fun q : ℕ => 2 ≤ x.factorization q ∧ (R : ℝ) ^ (ε / 8) < (q : ℝ))
  set Py : Finset ℕ := y.primeFactors.filter (fun q : ℕ => 2 ≤ y.factorization q ∧ (R : ℝ) ^ (ε / 8) < (q : ℝ))
  have hdisj_xy : Disjoint x.primeFactors y.primeFactors := by
    rw [Finset.disjoint_left]; intro q hqx hqy
    exact (Nat.prime_of_mem_primeFactors hqx).not_dvd_one
      (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqx) (Nat.dvd_of_mem_primeFactors hqy))
  have hdisj_Pxy : Disjoint Px Py := hdisj_xy.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  set Pxy : Finset ℕ := Px ∪ Py
  set a₀ : ℕ := ∏ q ∈ x.primeFactors.filter (fun q : ℕ => x.factorization q = 1 ∨ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)), q ^ x.factorization q
  set b₀ : ℕ := ∏ q ∈ y.primeFactors.filter (fun q : ℕ => y.factorization q = 1 ∨ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)), q ^ y.factorization q
  have ha0_pos : 1 ≤ a₀ := Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _).ne'
  have hb0_pos : 1 ≤ b₀ := Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _).ne'
  have hx_fact : a₀ * (∏ q ∈ Px, q ^ x.factorization q) = x := by
    dsimp only [a₀, Px]
    have hnot : x.primeFactors.filter (fun q : ℕ => 2 ≤ x.factorization q ∧ (R : ℝ) ^ (ε / 8) < (q : ℝ)) =
        x.primeFactors.filter (fun q : ℕ => ¬ (x.factorization q = 1 ∨ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8))) := by
      ext q; simp only [Finset.mem_filter, not_or, not_le]
      constructor
      · rintro ⟨hq, h2, hgt⟩; exact ⟨hq, by omega, hgt⟩
      · rintro ⟨hq, hne1, hgt⟩
        have hge1 : 1 ≤ x.factorization q :=
          Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hq) (by omega) (Nat.dvd_of_mem_primeFactors hq)
        exact ⟨hq, by omega, hgt⟩
    rw [hnot, Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt (by omega : 0 < x))
  have hy_fact : b₀ * (∏ q ∈ Py, q ^ y.factorization q) = y := by
    dsimp only [b₀, Py]
    have hnot : y.primeFactors.filter (fun q : ℕ => 2 ≤ y.factorization q ∧ (R : ℝ) ^ (ε / 8) < (q : ℝ)) =
        y.primeFactors.filter (fun q : ℕ => ¬ (y.factorization q = 1 ∨ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8))) := by
      ext q; simp only [Finset.mem_filter, not_or, not_le]
      constructor
      · rintro ⟨hq, h2, hgt⟩; exact ⟨hq, by omega, hgt⟩
      · rintro ⟨hq, hne1, hgt⟩
        have hge1 : 1 ≤ y.factorization q :=
          Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hq) (by omega) (Nat.dvd_of_mem_primeFactors hq)
        exact ⟨hq, by omega, hgt⟩
    rw [hnot, Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt (by omega : 0 < y))
  have hp_ndvd_x : ¬ p ∣ x := fun hd => hp.not_dvd_one (hcop_xz ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp_mem))
  have hp_ndvd_y : ¬ p ∣ y := fun hd => hp.not_dvd_one (hcop_yz ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp_mem))
  have hp_ndvd_a0 : ¬ p ∣ a₀ := fun hd => hp_ndvd_x (dvd_trans hd ⟨_, hx_fact.symm⟩)
  have hp_ndvd_b0 : ¬ p ∣ b₀ := fun hd => hp_ndvd_y (dvd_trans hd ⟨_, hy_fact.symm⟩)
  have hlog_a0b0_le : Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ (R : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) := by
    set Sx := x.primeFactors.filter (fun q : ℕ => x.factorization q = 1 ∨ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8))
    set Sy := y.primeFactors.filter (fun q : ℕ => y.factorization q = 1 ∨ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8))
    set Sabc := (x * y * z).primeFactors.filter (fun q : ℕ => (x * y * z).factorization q = 1 ∨ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8))
    have hloga0 : Real.log (a₀ : ℝ) = ∑ q ∈ Sx, (x.factorization q : ℝ) * Real.log (q : ℝ) := by
      dsimp only [a₀]; push_cast
      rw [Real.log_prod (fun q hq => (pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne')]
      refine Finset.sum_congr rfl fun q _ => Real.log_pow _ _
    have hlogb0 : Real.log (b₀ : ℝ) = ∑ q ∈ Sy, (y.factorization q : ℝ) * Real.log (q : ℝ) := by
      dsimp only [b₀]; push_cast
      rw [Real.log_prod (fun q hq => (pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne')]
      refine Finset.sum_congr rfl fun q _ => Real.log_pow _ _
    rw [Real.log_mul (by exact_mod_cast (by omega : a₀ ≠ 0)) (by exact_mod_cast (by omega : b₀ ≠ 0)), hloga0, hlogb0]
    have hSx_sub : Sx ⊆ Sabc := fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hqx, hcond⟩
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqx
      have hqd : q ∣ x := Nat.dvd_of_mem_primeFactors hqx
      have hny : ¬ q ∣ y := fun h => hqp.not_dvd_one (hcop_xy ▸ Nat.dvd_gcd hqd h)
      have hnz : ¬ q ∣ z := fun h => hqp.not_dvd_one (hcop_xz ▸ Nat.dvd_gcd hqd h)
      have hfeq : (x * y * z).factorization q = x.factorization q := by
        rw [Nat.factorization_mul (Nat.mul_pos hx hy).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hny, Nat.factorization_eq_zero_of_not_dvd hnz]
      refine Finset.mem_filter.mpr ⟨Nat.primeFactors_mono ⟨y * z, by ring⟩ (Nat.mul_pos (Nat.mul_pos hx hy) hz).ne' hqx, ?_⟩
      rw [hfeq]; exact hcond
    have hSy_sub : Sy ⊆ Sabc := fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hqy, hcond⟩
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqy
      have hqd : q ∣ y := Nat.dvd_of_mem_primeFactors hqy
      have hnx : ¬ q ∣ x := fun h => hqp.not_dvd_one (hcop_xy ▸ Nat.dvd_gcd h hqd)
      have hnz : ¬ q ∣ z := fun h => hqp.not_dvd_one (hcop_yz ▸ Nat.dvd_gcd hqd h)
      have hfeq : (x * y * z).factorization q = y.factorization q := by
        rw [Nat.factorization_mul (Nat.mul_pos hx hy).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hnx, Nat.factorization_eq_zero_of_not_dvd hnz]
      refine Finset.mem_filter.mpr ⟨Nat.primeFactors_mono ⟨x * z, by ring⟩ (Nat.mul_pos (Nat.mul_pos hx hy) hz).ne' hqy, ?_⟩
      rw [hfeq]; exact hcond
    have hdisj_Sxy : Disjoint Sx Sy := hdisj_xy.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_le : (∑ q ∈ Sx, (x.factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ Sy, (y.factorization q : ℝ) * Real.log (q : ℝ)) ≤
        ∑ q ∈ Sabc, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) := by
      have h1 : ∑ q ∈ Sx, (x.factorization q : ℝ) * Real.log (q : ℝ) ≤
          ∑ q ∈ Sx, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) :=
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.factorization_le_iff_dvd (by omega) (Nat.mul_pos (Nat.mul_pos hx hy) hz).ne').mpr ⟨y * z, by ring⟩ q)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt.le))
      have h2 : ∑ q ∈ Sy, (y.factorization q : ℝ) * Real.log (q : ℝ) ≤
          ∑ q ∈ Sy, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) :=
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.factorization_le_iff_dvd (by omega) (Nat.mul_pos (Nat.mul_pos hx hy) hz).ne').mpr ⟨x * z, by ring⟩ q)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt.le))
      calc _ ≤ (∑ q ∈ Sx, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ)) +
              (∑ q ∈ Sy, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ)) := by linarith only [h1, h2]
        _ = ∑ q ∈ Sx ∪ Sy, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) := (Finset.sum_union hdisj_Sxy).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hSx_sub hSy_sub) fun q hq _ =>
            mul_nonneg (Nat.cast_nonneg _)
              (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt.le))
    exact le_trans hsum_le hsmooth
  have hPxy_sub_sq : Pxy ⊆ sqfullPrimes (x * y * z) := by
    rw [sqfullPrimes_mul_of_coprime (Nat.mul_pos hx hy) hz (Nat.Coprime.mul_left hcop_xz hcop_yz),
        sqfullPrimes_mul_of_coprime hx hy hcop_xy]
    exact Finset.union_subset
      (fun q hq => Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.1⟩)))
      (fun q hq => Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.1⟩)))
  have hPxy_prod_le : ∏ q ∈ Pxy, q ≤ R := by
    rw [hR_eq]
    exact Nat.le_of_dvd (sqfullRad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id hPxy_sub_sq)
  have hPxy_card_le : (Pxy.card : ℝ) ≤ 8 / ε := by
    have h1 := card_large_primes_le_m116 hR_ge2 (by positivity : (0 : ℝ) < ε / 8) hPxy_prod_le
      (fun q hq => by rcases Finset.mem_union.mp hq with h | h <;> exact (Finset.mem_filter.mp h).2.2)
    rw [le_div_iff₀ hε_pos]; linarith only [h1]
  have hPxy_sum_big : H ≤ ∑ q ∈ Pxy, ((x * y).factorization q : ℝ) * Real.log (q : ℝ) := by
    have hlogx : Real.log (x : ℝ) = Real.log (a₀ : ℝ) + ∑ q ∈ Px, (x.factorization q : ℝ) * Real.log (q : ℝ) := by
      conv_lhs => rw [← hx_fact]
      push_cast
      rw [Real.log_mul (by exact_mod_cast (by omega : a₀ ≠ 0))
            (Finset.prod_pos fun q hq => pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne',
          Real.log_prod (fun q hq => (pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne')]
      congr 1; refine Finset.sum_congr rfl fun q _ => Real.log_pow _ _
    have hlogy : Real.log (y : ℝ) = Real.log (b₀ : ℝ) + ∑ q ∈ Py, (y.factorization q : ℝ) * Real.log (q : ℝ) := by
      conv_lhs => rw [← hy_fact]
      push_cast
      rw [Real.log_mul (by exact_mod_cast (by omega : b₀ ≠ 0))
            (Finset.prod_pos fun q hq => pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne',
          Real.log_prod (fun q hq => (pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne')]
      congr 1; refine Finset.sum_congr rfl fun q _ => Real.log_pow _ _
    have hlog_xy : Real.log (x : ℝ) + Real.log (y : ℝ) =
        Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + ∑ q ∈ Pxy, ((x * y).factorization q : ℝ) * Real.log (q : ℝ) := by
      rw [Real.log_mul (by exact_mod_cast (by omega : a₀ ≠ 0)) (by exact_mod_cast (by omega : b₀ ≠ 0)),
          hlogx, hlogy, Finset.sum_union hdisj_Pxy]
      have hPx_eq : ∑ q ∈ Px, (x.factorization q : ℝ) * Real.log (q : ℝ) =
          ∑ q ∈ Px, ((x * y).factorization q : ℝ) * Real.log (q : ℝ) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqy : y.factorization q = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).not_dvd_one
              (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hd)
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqy, add_zero]
      have hPy_eq : ∑ q ∈ Py, (y.factorization q : ℝ) * Real.log (q : ℝ) =
          ∑ q ∈ Py, ((x * y).factorization q : ℝ) * Real.log (q : ℝ) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqx : x.factorization q = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).not_dvd_one
              (hcop_xy ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1))
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqx, zero_add]
      rw [hPx_eq, hPy_eq]; ring
    have herr_le : 2 * ((R : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2)) + (R : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) ≤ H := by
      have h1 : (R : ℝ) ^ (ε / 16) ≤ (R : ℝ) ^ (ε / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      have hmb : M_bud ≤ 1 := by dsimp only [M_bud]; nlinarith only [hτ_le_half, hτ_pos, hγ_le1, hγ_pos]
      have h3le : (3 : ℝ) ≤ (R : ℝ) ^ (ε / 12) := le_trans (by
        have : (1 : ℝ) ≤ 10 / M_bud := (one_le_div hMbud_pos).mpr (by linarith only [hmb])
        linarith only [this, show 30 / M_bud = 3 * (10 / M_bud) by ring]) hRt1
      have h3 : (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ ε := by
        rw [← Real.rpow_add hR_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      have hLR52 : L_R ^ ((5 : ℝ) / 2) ≤ L_R ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast L_R 3]
        exact Real.rpow_le_rpow_of_exponent_le hLR_ge1 (by norm_num)
      calc 2 * ((R : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2)) + (R : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2)
          ≤ 3 * (R : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) := by nlinarith only [h1, Real.rpow_pos_of_pos hLR_pos ((5 : ℝ) / 2)]
        _ ≤ ((R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4)) * L_R ^ (3 : ℕ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h3le (by positivity)) hLR52 (by positivity) (by positivity)
        _ ≤ (R : ℝ) ^ ε * L_R ^ (3 : ℕ) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ ≤ H := hH_big_full.le
    linarith only [hlog_xy, hgap_x, hgap_y, hlog_a0b0_le, herr_le]
  have hPxy_ne : Pxy.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hPxy_sum_big; linarith only [hPxy_sum_big, hH_pos]
  obtain ⟨q₀, hq₀_mem, hq₀_max⟩ :=
    Finset.exists_max_image Pxy (fun q => ((x * y).factorization q : ℝ) * Real.log (q : ℝ)) hPxy_ne
  have hq₀_big : (ε / 8) * H ≤ ((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ) := by
    have hsum_le : ∑ q ∈ Pxy, ((x * y).factorization q : ℝ) * Real.log (q : ℝ) ≤
        (Pxy.card : ℝ) * (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ)) := by
      calc _ ≤ ∑ _q ∈ Pxy, (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ)) :=
            Finset.sum_le_sum fun q hq => hq₀_max q hq
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul := le_trans hPxy_sum_big (le_trans hsum_le (mul_le_mul_of_nonneg_right hPxy_card_le
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
        have hq0p : q₀.Prime := by
          rcases Finset.mem_union.mp hq₀_mem with h | h <;> exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
        exact_mod_cast hq0p.one_lt.le)))))
    have h1 := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ ε / 8 by positivity)
    have h2 : (ε / 8) * ((8 / ε) * (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ))) =
        ((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ) := by field_simp [hε_pos.ne']
    linarith only [h1, h2]
  set s : ℕ := Pxy.card
  have hs_pos : 1 ≤ s := Finset.card_pos.mpr hPxy_ne
  have hs_le_ceil : s - 1 ≤ ⌈8 / ε⌉₊ := by
    have h1 : (s : ℝ) ≤ (⌈8 / ε⌉₊ : ℝ) := le_trans hPxy_card_le (Nat.le_ceil _)
    have h2 : s ≤ ⌈8 / ε⌉₊ := by exact_mod_cast h1
    omega
  set Pxy_rest : Finset ℕ := Pxy.erase q₀
  have hrest_card : Pxy_rest.card = s - 1 := Finset.card_erase_of_mem hq₀_mem
  let emb_rest : Fin (s - 1) ≃ {q // q ∈ Pxy_rest} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrest_card])).symm
  let q_fn : Fin s → ℕ := fun k => if hk : k.val = 0 then q₀ else (emb_rest ⟨k.val - 1, by omega⟩).val
  have hq0_eq : q_fn ⟨0, hs_pos⟩ = q₀ := by simp [q_fn]
  have hq_mem : ∀ k : Fin s, q_fn k ∈ Pxy := fun k => by
    dsimp only [q_fn]; split_ifs with hk
    · exact hq₀_mem
    · exact Finset.mem_of_mem_erase (emb_rest ⟨k.val - 1, by omega⟩).property
  have hq_inj : Function.Injective q_fn := fun k₁ k₂ h => by
    dsimp only [q_fn] at h
    split_ifs at h with h1 h2
    · exact Fin.ext (by omega)
    · exfalso; exact (Finset.mem_erase.mp (emb_rest ⟨k₂.val - 1, by omega⟩).property).1 h.symm
    · exfalso; exact (Finset.mem_erase.mp (emb_rest ⟨k₁.val - 1, by omega⟩).property).1 h
    · have heq := emb_rest.injective (Subtype.ext h)
      have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
  have hq_surj : Finset.univ.image q_fn = Pxy := by
    refine Finset.eq_of_subset_of_card_le (fun q hq => ?_) ?_
    · rcases Finset.mem_image.mp hq with ⟨k, _, rfl⟩; exact hq_mem k
    · rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin]
  have hq_prime : ∀ k : Fin s, (q_fn k).Prime := fun k => by
    rcases Finset.mem_union.mp (hq_mem k) with h | h <;> exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have hq_ne_p : ∀ k : Fin s, q_fn k ≠ p := fun k heq => by
    rcases Finset.mem_union.mp (hq_mem k) with h | h
    · exact hp_ndvd_x (heq ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
    · exact hp_ndvd_y (heq ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
  let σ_fn : Fin s → ℤ := fun k => if q_fn k ∈ Px then 1 else -1
  have hσ_fn : ∀ k : Fin s, σ_fn k = 1 ∨ σ_fn k = -1 := fun k => by dsimp only [σ_fn]; split_ifs <;> simp
  let e_fn : Fin s → ℕ := fun k => (x * y).factorization (q_fn k)
  have he_pos : ∀ k : Fin s, 1 ≤ e_fn k := fun k => by
    dsimp only [e_fn]
    refine Nat.Prime.factorization_pos_of_dvd (hq_prime k) (by positivity) ?_
    rcases Finset.mem_union.mp (hq_mem k) with h | h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1) y
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1) x
  have hq0_big_R : (R : ℝ) ^ (ε / 8) < (q₀ : ℝ) := by
    rcases Finset.mem_union.mp hq₀_mem with h | h <;> exact (Finset.mem_filter.mp h).2.2
  have hlog_q0_ge : (ε / 8) * Real.log (R : ℝ) ≤ Real.log (q₀ : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos _) hq0_big_R
    rw [Real.log_rpow hR_pos] at h1; exact h1.le
  have hlog_q0_le : Real.log (q₀ : ℝ) ≤ Real.log (R : ℝ) := by
    have hq0_dvd : q₀ ∣ R := by
      have h1 : q₀ ∣ ∏ q ∈ Pxy, q := Finset.dvd_prod_of_mem id hq₀_mem
      exact dvd_trans h1 (by rw [hR_eq]; exact Finset.prod_dvd_prod_of_subset _ _ id hPxy_sub_sq)
    have hq0p : q₀.Prime := hq0_eq ▸ hq_prime ⟨0, hs_pos⟩
    exact Real.log_le_log (by exact_mod_cast hq0p.pos) (by exact_mod_cast Nat.le_of_dvd (by rw [hR_eq]; exact sqfullRad_pos _) hq0_dvd)
  set e₀ : ℕ := e_fn ⟨0, hs_pos⟩
  have he0_pos : 1 ≤ e₀ := he_pos ⟨0, hs_pos⟩
  have he0_big : (ε / 8) * H / Real.log (R : ℝ) ≤ (e₀ : ℝ) := by
    have he0_eq : e₀ = (x * y).factorization q₀ := by dsimp only [e₀, e_fn]; rw [hq0_eq]
    rw [he0_eq, div_le_iff₀ hlogR_pos]
    exact le_trans hq₀_big (mul_le_mul_of_nonneg_left hlog_q0_le (Nat.cast_nonneg _))
  have he0_le : (e₀ : ℝ) ≤ (16 / ε) * (H / Real.log (R : ℝ)) := by
    have he0_eq : e₀ = (x * y).factorization q₀ := by dsimp only [e₀, e_fn]; rw [hq0_eq]
    have hq0p : q₀.Prime := hq0_eq ▸ hq_prime ⟨0, hs_pos⟩
    have hpow_le : q₀ ^ e₀ ≤ x * y := by
      rw [he0_eq]; exact Nat.le_of_dvd (by positivity) (Nat.ordProj_dvd (x * y) q₀)
    have hlog_le : (e₀ : ℝ) * Real.log (q₀ : ℝ) ≤ 2 * H := by
      have h1 := Real.log_le_log (pow_pos (by exact_mod_cast hq0p.pos) e₀)
        (by exact_mod_cast hpow_le : (q₀ : ℝ) ^ e₀ ≤ ((x * y : ℕ) : ℝ))
      rw [Real.log_pow, Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : x ≠ 0)) (by exact_mod_cast (by omega : y ≠ 0))] at h1
      linarith only [h1, hx_le_H, hy_le_H]
    have h2 : (e₀ : ℝ) * ((ε / 8) * Real.log (R : ℝ)) ≤ 2 * H :=
      le_trans (mul_le_mul_of_nonneg_left hlog_q0_ge (Nat.cast_nonneg e₀)) hlog_le
    have h3 : (e₀ : ℝ) ≤ (2 * H) / ((ε / 8) * Real.log (R : ℝ)) := (le_div_iff₀ (by positivity)).mpr h2
    have h4 : (2 * H) / ((ε / 8) * Real.log (R : ℝ)) = (16 / ε) * (H / Real.log (R : ℝ)) := by
      field_simp [hε_pos.ne', hlogR_pos.ne']; ring
    linarith only [h3, h4]
  set D₁ : ℕ := max 1 ⌈η * (m : ℝ) / 4⌉₊
  have hD1_pos : 1 ≤ D₁ := le_max_left _ _
  set D₀ : ℕ := m + D₁
  set D_tot : ℕ := D₀ + D₁
  have hD1_ge_2r : 2 * (r : ℝ) ≤ (D₁ : ℝ) := by
    have h1 : η * (m : ℝ) / 4 ≤ (D₁ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 ⌈η * (m : ℝ) / 4⌉₊)
    have h2 : 250 * (r : ℝ) ≤ η * (m : ℝ) / 4 := by
      have hm1 := mul_le_mul_of_nonneg_left hm_big hη_pos.le
      have hsimp : η * (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η) = 10 ^ 7 * (K_step : ℝ) * (r : ℝ) := by field_simp [hη_pos.ne']
      nlinarith only [hm1, hsimp, hK_ge80, hr_rpos]
    linarith only [h1, h2, hr_rpos]
  have hD1_le : (D₁ : ℝ) ≤ η * (m : ℝ) / 2 := by
    have h2 : (1 : ℝ) ≤ η * (m : ℝ) / 4 := by
      have hm1 := mul_le_mul_of_nonneg_left hm_big hη_pos.le
      have hsimp : η * (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η) = 10 ^ 7 * (K_step : ℝ) * (r : ℝ) := by field_simp [hη_pos.ne']
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
      nlinarith only [hm1, hsimp, hK_ge80, hr1]
    have hceil_ge1 : 1 ≤ ⌈η * (m : ℝ) / 4⌉₊ := by exact_mod_cast le_trans h2 (Nat.le_ceil _)
    rw [show D₁ = ⌈η * (m : ℝ) / 4⌉₊ from max_eq_right hceil_ge1]
    have h1 : (⌈η * (m : ℝ) / 4⌉₊ : ℝ) ≤ η * (m : ℝ) / 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    linarith only [h1, h2]
  have hDtot_le : (D_tot : ℝ) ≤ (1 + η) * (m : ℝ) := by dsimp only [D_tot, D₀]; push_cast; linarith only [hD1_le]
  set X : ℕ := D_tot / K_step
  have hX_ge_1e6 : 10 ^ 6 ≤ X := by
    have hDtot_ge : (10 ^ 6 : ℝ) * (K_step : ℝ) ≤ (D_tot : ℝ) := by
      have hm1 : (10 ^ 6 : ℝ) * (K_step : ℝ) ≤ (m : ℝ) := by
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
        have hmul : (10 ^ 6 : ℝ) * (K_step : ℝ) ≤ 10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η := by
          rw [le_div_iff₀ hη_pos]; nlinarith only [hK_ge80, hr1, hη_pos, hη_le]
        exact le_trans hmul hm_big
      have hle : (m : ℝ) ≤ (D_tot : ℝ) := by
        dsimp only [D_tot, D₀]; push_cast
        have hD1_nn : (0 : ℝ) ≤ (D₁ : ℝ) := Nat.cast_nonneg D₁
        linarith only [hD1_nn]
      exact le_trans hm1 hle
    have hnat : 10 ^ 6 * K_step ≤ D_tot := by exact_mod_cast hDtot_ge
    exact (Nat.le_div_iff_mul_le (by omega : 0 < K_step)).mpr hnat
  have hX_ge_div2K : (γ / (2 * (K_step : ℝ))) * (H / Real.log (R : ℝ)) ≤ (X : ℝ) := by
    have hdiv_add : D_tot ≤ K_step * X + K_step := by
      have h1 := Nat.div_add_mod D_tot K_step
      have h2 := Nat.mod_lt D_tot (by omega : 0 < K_step)
      change K_step * X + D_tot % K_step = D_tot at h1
      omega
    have hr1 : (D_tot : ℝ) ≤ (K_step : ℝ) * (X : ℝ) + (K_step : ℝ) := by exact_mod_cast hdiv_add
    have hK_le : (K_step : ℝ) ≤ (K_step : ℝ) * (X : ℝ) := by
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
      nlinarith only [hK_ge80, hX1]
    have hD_le_2KX : (D_tot : ℝ) ≤ 2 * (K_step : ℝ) * (X : ℝ) := by linarith only [hr1, hK_le]
    have hm_le_D : (m : ℝ) ≤ (D_tot : ℝ) := by
      dsimp only [D_tot, D₀]; push_cast
      have hD1_nn : (0 : ℝ) ≤ (D₁ : ℝ) := Nat.cast_nonneg D₁
      linarith only [hD1_nn]
    have h1 : γ * (H / Real.log (R : ℝ)) ≤ 2 * (K_step : ℝ) * (X : ℝ) := by
      calc γ * (H / Real.log (R : ℝ)) = γ * H / Real.log (R : ℝ) := by ring
        _ ≤ (m : ℝ) := hm_ge_raw
        _ ≤ (D_tot : ℝ) := hm_le_D
        _ ≤ 2 * (K_step : ℝ) * (X : ℝ) := hD_le_2KX
    have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (K_step : ℝ))
    have hsimp : (2 * (K_step : ℝ) * (X : ℝ)) / (2 * (K_step : ℝ)) = (X : ℝ) := by
      have hK_ne : (K_step : ℝ) ≠ 0 := by linarith only [hK_ge80]
      field_simp [hK_ne]
    linarith only [h2, hsimp, show γ * (H / Real.log (R : ℝ)) / (2 * (K_step : ℝ)) =
      (γ / (2 * (K_step : ℝ))) * (H / Real.log (R : ℝ)) by ring]
  have he0_le_CeX : (e₀ : ℝ) ≤ C_eX * (X : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hX_ge_div2K (show (0 : ℝ) ≤ C_eX by positivity)
    have hsimp : C_eX * ((γ / (2 * (K_step : ℝ))) * (H / Real.log (R : ℝ))) = (16 / ε) * (H / Real.log (R : ℝ)) := by
      have hK_ne : (K_step : ℝ) ≠ 0 := by linarith only [hK_ge80]
      dsimp only [C_eX]; field_simp [hK_ne, hε_pos.ne', hγ_pos.ne']; ring
    linarith only [he0_le, h1, hsimp]
  set Q : ℕ := ⌊(p : ℝ) ^ (1 - τ)⌋₊
  have hp_pow_tau : (8 : ℝ) ≤ (p : ℝ) ^ τ := by
    have h1 : (R : ℝ) ^ (ε ^ 2 / 16) = ((R : ℝ) ^ (ε / 8)) ^ (ε / 2) := by
      rw [← Real.rpow_mul hR_pos.le]; congr 1; ring
    have h2 : ((R : ℝ) ^ (ε / 8)) ^ (ε / 2) ≤ (p : ℝ) ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) hp_big.le (by positivity)
    have h3 : (p : ℝ) ^ (ε / 2) ≤ (p : ℝ) ^ τ :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) hτ_ge_eps2
    linarith only [hRt5, h1, h2, h3]
  have hp_pow_main : (8 : ℝ) ≤ (p : ℝ) ^ (1 - τ) := by
    have h1 : (p : ℝ) ^ τ ≤ (p : ℝ) ^ (1 - τ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by linarith only [hτ_le_half])
    exact le_trans hp_pow_tau h1
  have hQ_ge7 : 7 ≤ Q := by
    have h1 : (7 : ℝ) ≤ (p : ℝ) ^ (1 - τ) - 1 := by linarith only [hp_pow_main]
    have h2 : (p : ℝ) ^ (1 - τ) - 1 < (Q : ℝ) := by
      have := Nat.lt_floor_add_one ((p : ℝ) ^ (1 - τ)); linarith only [this]
    exact_mod_cast (lt_of_le_of_lt h1 h2).le
  have hQ_ge2 : 2 ≤ Q := by omega
  have hQ_le_rpow : (Q : ℝ) ≤ (p : ℝ) ^ (1 - τ) := Nat.floor_le (by positivity)
  have hQ_lt_p : Q < p := by
    have hprod : (p : ℝ) ^ (1 - τ) * (p : ℝ) ^ τ = (p : ℝ) := by rw [← Real.rpow_add hp_rpos]; simp
    exact_mod_cast (by nlinarith only [hQ_le_rpow, hprod, hp_pow_tau, hp_pow_main] : (Q : ℝ) < (p : ℝ))
  have hlogQ_le : Real.log (Q : ℝ) ≤ (1 - τ) * Real.log (p : ℝ) := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) hQ_le_rpow
    rwa [Real.log_rpow hp_rpos] at h1
  set N_fib : ℕ := ⌈(R : ℝ) ^ (ε / 10) * B_R ^ (2 : ℕ)⌉₊
  have hBR2_ge1 : 1 ≤ B_R ^ (2 : ℕ) := one_le_pow₀ hBR_ge1
  have hNfib_pos : 1 ≤ N_fib := by
    have h1 : (1 : ℝ) ≤ (R : ℝ) ^ (ε / 10) := Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity)
    have h12 : (1 : ℝ) ≤ (R : ℝ) ^ (ε / 10) * B_R ^ (2 : ℕ) := by nlinarith only [h1, hBR2_ge1]
    exact_mod_cast le_trans h12 (Nat.le_ceil _)
  have hNfib_le : (N_fib : ℝ) ≤ 2 * (R : ℝ) ^ (ε / 10) * B_R ^ (2 : ℕ) := by
    have h1 : (N_fib : ℝ) ≤ (R : ℝ) ^ (ε / 10) * B_R ^ (2 : ℕ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (1 : ℝ) ≤ (R : ℝ) ^ (ε / 10) := Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity)
    nlinarith only [h1, h2, hBR2_ge1]
  set U_cnt : ℕ := ⌈32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)⌉₊ + 2
  have hU_le_R3 : (U_cnt : ℝ) ≤ (R : ℝ) ^ (ε / 3) * B_R ^ (2 : ℕ) := by
    have h1 : (U_cnt : ℝ) ≤ 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 3 := by
      dsimp only [U_cnt]; push_cast
      have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) by positivity)).le
      linarith only [this]
    have hpow_add : (R : ℝ) ^ (ε / 10) * (R : ℝ) ^ (ε / 5) = (R : ℝ) ^ (3 * ε / 10) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    have hpow_ge1 : (1 : ℝ) ≤ (R : ℝ) ^ (3 * ε / 10) * B_R ^ (2 : ℕ) := by
      have ha : (1 : ℝ) ≤ (R : ℝ) ^ (3 * ε / 10) := Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity)
      nlinarith only [ha, hBR2_ge1]
    have h2 : 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) ≤
        64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * ((R : ℝ) ^ (3 * ε / 10) * B_R ^ (2 : ℕ)) := by
      calc 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)
          ≤ 32 * (2 * (R : ℝ) ^ (ε / 10) * B_R ^ (2 : ℕ)) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) := by
            have hnn : 0 ≤ (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) := by positivity
            nlinarith only [hNfib_le, hnn]
        _ = 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * (((R : ℝ) ^ (ε / 10) * (R : ℝ) ^ (ε / 5)) * B_R ^ (2 : ℕ)) := by ring
        _ = 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * ((R : ℝ) ^ (3 * ε / 10) * B_R ^ (2 : ℕ)) := by rw [hpow_add]
    have h3 : (U_cnt : ℝ) ≤ C_pig * ((R : ℝ) ^ (3 * ε / 10) * B_R ^ (2 : ℕ)) := by
      dsimp only [C_pig]; nlinarith only [h1, h2, hpow_ge1]
    calc (U_cnt : ℝ) ≤ C_pig * ((R : ℝ) ^ (3 * ε / 10) * B_R ^ (2 : ℕ)) := h3
      _ ≤ (R : ℝ) ^ (ε / 30) * ((R : ℝ) ^ (3 * ε / 10) * B_R ^ (2 : ℕ)) := mul_le_mul_of_nonneg_right hRt6 (by positivity)
      _ = ((R : ℝ) ^ (ε / 30) * (R : ℝ) ^ (3 * ε / 10)) * B_R ^ (2 : ℕ) := by ring
      _ = (R : ℝ) ^ (ε / 3) * B_R ^ (2 : ℕ) := by rw [← Real.rpow_add hR_pos]; congr 2; ring
  have hpigeon : N_fib * ((p - 1) * B_const ^ (s - 1)) < U_cnt * ((Q - Q / 2 + 1) / 2) := by
    have hQ4 : (p : ℝ) ^ (1 - τ) ≤ 8 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
      have hnat : Q ≤ 4 * ((Q - Q / 2 + 1) / 2) := by omega
      have hr1 : (Q : ℝ) ≤ 4 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hQ_gt : (p : ℝ) ^ (1 - τ) / 2 ≤ (Q : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((p : ℝ) ^ (1 - τ)); linarith only [hlt, hp_pow_main]
      linarith only [hQ_gt, hr1]
    have hp_le : (p : ℝ) ≤ 8 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) * (R : ℝ) ^ (ε / 5) := by
      have hprod : (p : ℝ) = (p : ℝ) ^ (1 - τ) * (p : ℝ) ^ τ := by rw [← Real.rpow_add hp_rpos]; simp
      rw [hprod]; exact mul_le_mul hQ4 hp_tau_le_R5 (by positivity) (by positivity)
    have hB_mono : (B_const : ℝ) ^ (s - 1) ≤ (B_const : ℝ) ^ (⌈8 / ε⌉₊) :=
      pow_le_pow_right₀ (by exact_mod_cast hB_pos) hs_le_ceil
    have hU_gt : 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) < (U_cnt : ℝ) := by
      dsimp only [U_cnt]; push_cast
      have := Nat.le_ceil (32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊))
      linarith only [this]
    have hQdiv_pos : (0 : ℝ) < (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
      have : 1 ≤ (Q - Q / 2 + 1) / 2 := by omega
      exact_mod_cast this
    have hr_lt : ((N_fib * ((p - 1) * B_const ^ (s - 1)) : ℕ) : ℝ) < ((U_cnt * ((Q - Q / 2 + 1) / 2) : ℕ) : ℝ) := by
      push_cast
      have hpm1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      calc (N_fib : ℝ) * (((p - 1 : ℕ) : ℝ) * (B_const : ℝ) ^ (s - 1))
          ≤ (N_fib : ℝ) * ((p : ℝ) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hpm1 hB_mono (by positivity) (by positivity)) (Nat.cast_nonneg _)
        _ ≤ (N_fib : ℝ) * ((8 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) * (R : ℝ) ^ (ε / 5)) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp_le (by positivity)) (Nat.cast_nonneg _)
        _ = (8 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by ring
        _ ≤ (32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
            have hnn : 0 ≤ (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by positivity
            linarith only [hnn]
        _ < (U_cnt : ℝ) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := mul_lt_mul_of_pos_right hU_gt hQdiv_pos
    exact_mod_cast hr_lt
  obtain ⟨H_fib, d₀, v_fib, d_fib, hHfib_ne, hHfib_card, hHfib_sub, hd0_lo, hd0_hi, hd_Icc_fib,
      _hv_k0_fib, hbuck_fib, hβ_fib⟩ :=
    exists_collision_fiber_subexp hs_pos hp hq_prime hq_inj hq_ne_p hσ_fn he_pos
      hB_pos hQ_ge2 hQ_lt_p hNfib_pos hpigeon
  have hBR2_le_LR3 : B_R ^ (2 : ℕ) ≤ L_R ^ (3 : ℕ) := by
    have h1 : B_R ^ (2 : ℕ) ≤ L_R ^ ((1 : ℝ) / 2) := hBR_sq_le
    have h2 : L_R ^ ((1 : ℝ) / 2) ≤ L_R ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast L_R 3]
      exact Real.rpow_le_rpow_of_exponent_le hLR_ge1 (by norm_num)
    exact le_trans h1 h2
  have hMU_lt : 2 * M_fejer * U_cnt < e₀ := by
    have h1 : (2 * (M_fejer : ℝ)) * ((8 / ε) * Real.log (R : ℝ)) < (R : ℝ) ^ (ε / 6) := by
      have hpos : 0 < (16 / (ε * δ) + 1) * (8 / ε) * Real.log (R : ℝ) := by positivity
      linarith only [hRt7, hpos]
    have h2 : (R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3) ≤ (R : ℝ) ^ ε := by
      rw [← Real.rpow_add hR_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
    have h3 : (2 * (M_fejer : ℝ) * (U_cnt : ℝ)) * ((8 / ε) * Real.log (R : ℝ)) < H := by
      calc (2 * (M_fejer : ℝ) * (U_cnt : ℝ)) * ((8 / ε) * Real.log (R : ℝ))
          = ((2 * (M_fejer : ℝ)) * ((8 / ε) * Real.log (R : ℝ))) * (U_cnt : ℝ) := by ring
        _ < (R : ℝ) ^ (ε / 6) * ((R : ℝ) ^ (ε / 3) * B_R ^ (2 : ℕ)) := by
            have hU_pos : (0 : ℝ) < (U_cnt : ℝ) := by dsimp only [U_cnt]; positivity
            calc _ < (R : ℝ) ^ (ε / 6) * (U_cnt : ℝ) := mul_lt_mul_of_pos_right h1 hU_pos
              _ ≤ (R : ℝ) ^ (ε / 6) * ((R : ℝ) ^ (ε / 3) * B_R ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left hU_le_R3 (by positivity)
        _ = ((R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3)) * B_R ^ (2 : ℕ) := by ring
        _ ≤ (R : ℝ) ^ ε * L_R ^ (3 : ℕ) := mul_le_mul h2 hBR2_le_LR3 (by positivity) (by positivity)
        _ < H := hH_big_full
    have h4 : (2 * (M_fejer : ℝ) * (U_cnt : ℝ)) < (ε / 8) * H / Real.log (R : ℝ) := by
      rw [lt_div_iff₀ hlogR_pos]
      have hmul := mul_lt_mul_of_pos_left h3 (show (0 : ℝ) < ε / 8 by positivity)
      have hsimp : (ε / 8) * ((2 * (M_fejer : ℝ) * (U_cnt : ℝ)) * ((8 / ε) * Real.log (R : ℝ))) =
          (2 * (M_fejer : ℝ) * (U_cnt : ℝ)) * Real.log (R : ℝ) := by field_simp [hε_pos.ne']
      linarith only [hmul, hsimp]
    have h5 : ((2 * M_fejer * U_cnt : ℕ) : ℝ) < (e₀ : ℝ) := by push_cast; exact lt_of_lt_of_le h4 he0_big
    exact_mod_cast h5
  have hN_big_fejer :
      64 * (M_fejer : ℝ) ^ 2 * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ))) * Real.log (X : ℝ) <
      (H_fib.card : ℝ) * (X : ℝ) := by
    have hH_le_U : H_fib.card ≤ U_cnt := by
      have hsub : H_fib ⊆ Finset.Icc 1 U_cnt := fun h hh => Finset.mem_Icc.mpr (hHfib_sub h hh)
      calc H_fib.card ≤ (Finset.Icc 1 U_cnt).card := Finset.card_le_card hsub
        _ = U_cnt := by rw [Nat.card_Icc]; omega
    have hlogH_le : Real.log (H_fib.card : ℝ) ≤ Real.log (R : ℝ) + 2 * B_R := by
      have hle_R : (H_fib.card : ℝ) ≤ (R : ℝ) * B_R ^ (2 : ℕ) := by
        calc (H_fib.card : ℝ) ≤ (U_cnt : ℝ) := by exact_mod_cast hH_le_U
          _ ≤ (R : ℝ) ^ (ε / 3) * B_R ^ (2 : ℕ) := hU_le_R3
          _ ≤ (R : ℝ) ^ (1 : ℝ) * B_R ^ (2 : ℕ) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_le])) (by positivity)
          _ = (R : ℝ) * B_R ^ (2 : ℕ) := by rw [Real.rpow_one]
      have h1 := Real.log_le_log (by exact_mod_cast Finset.card_pos.mpr hHfib_ne) hle_R
      rw [Real.log_mul hR_pos.ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at h1
      have hlogBR : Real.log B_R ≤ B_R := le_trans (Real.log_le_sub_one_of_pos (by linarith only [hBR_ge1])) (by linarith)
      linarith only [h1, hlogBR]
    have hlogX_le : Real.log (X : ℝ) ≤ 11 * Real.log (R : ℝ) * B_R := by
      have hX_le_H : (X : ℝ) ≤ (R : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) := by
        have hX_le_D : (X : ℝ) ≤ (D_tot : ℝ) := by exact_mod_cast Nat.div_le_self D_tot K_step
        have hD_le_2m : (D_tot : ℝ) ≤ 2 * (m : ℝ) := by
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith only [hDtot_le, hη_le, hm_nn]
        have h16_le : 16 / ε ≤ Real.log (R : ℝ) := by
          have h16 : 16 / ε ≤ 1000 / ε := div_le_div_of_nonneg_right (by norm_num) hε_pos.le
          linarith only [hlogR_ge_1000, h16]
        have h2m_le : 2 * (m : ℝ) ≤ H := by
          calc 2 * (m : ℝ) ≤ 2 * ((8 / ε) * (H / Real.log (R : ℝ))) := mul_le_mul_of_nonneg_left hm_le_raw (by norm_num)
            _ = ((16 / ε) / Real.log (R : ℝ)) * H := by ring
            _ ≤ 1 * H := mul_le_mul_of_nonneg_right ((div_le_one hlogR_pos).mpr h16_le) hH_pos.le
            _ = H := one_mul _
        linarith only [hX_le_D, hD_le_2m, h2m_le, hR_H_le]
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) hX_le_H
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      have hlogLR : Real.log L_R ≤ B_R := Real.log_le_log hLR_pos (by linarith)
      have h7 : 7 * Real.log (R : ℝ) ≤ 7 * Real.log (R : ℝ) * B_R := by nlinarith only [hlogR_pos, hBR_ge1]
      have h4 : 4 * Real.log L_R ≤ 4 * Real.log (R : ℝ) * B_R := by nlinarith only [hlogLR, hlogR_ge1, hBR_ge1]
      linarith only [h1, h7, h4]
    have h2logH : 2 + Real.log (H_fib.card : ℝ) ≤ 12 * (Real.log (R : ℝ) * B_R) := by
      have h1 : 2 + Real.log (R : ℝ) + 2 * B_R ≤ 5 * (Real.log (R : ℝ) * B_R) := by nlinarith only [hlogR_ge1, hBR_ge1]
      linarith only [hlogH_le, h1, hlogR_ge1, hBR_ge1]
    have hX_rpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hinner : (X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ)) ≤
        4 * (1 + 12 * C_eX) * (Real.log (R : ℝ) * B_R) * (X : ℝ) := by
      have h1 : 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ)) ≤ 4 * (C_eX * (X : ℝ)) * (12 * (Real.log (R : ℝ) * B_R)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left he0_le_CeX (by norm_num)) h2logH
          (by have := Real.log_nonneg (show (1 : ℝ) ≤ (H_fib.card : ℝ) by exact_mod_cast Finset.card_pos.mpr hHfib_ne); linarith only [this])
          (by positivity)
      have h2 : (X : ℝ) ≤ 4 * (Real.log (R : ℝ) * B_R) * (X : ℝ) := by
        have hLB : 1 ≤ Real.log (R : ℝ) * B_R := by nlinarith only [hlogR_ge1, hBR_ge1]
        nlinarith only [hLB, hX_rpos]
      linarith only [h1, h2, show 4 * (C_eX * (X : ℝ)) * (12 * (Real.log (R : ℝ) * B_R)) =
        48 * C_eX * (Real.log (R : ℝ) * B_R) * (X : ℝ) by ring]
    have hH_ge_R10 : (R : ℝ) ^ (ε / 10) * B_R ^ (2 : ℕ) ≤ (H_fib.card : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hHfib_card)
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    calc 64 * (M_fejer : ℝ) ^ 2 * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ))) * Real.log (X : ℝ)
        ≤ 64 * (M_fejer : ℝ) ^ 2 * (4 * (1 + 12 * C_eX) * (Real.log (R : ℝ) * B_R) * (X : ℝ)) * (11 * Real.log (R : ℝ) * B_R) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinner (by positivity)) hlogX_le hlogX_nn (by positivity)
      _ = (44 * C_fejer * (Real.log (R : ℝ)) ^ 2) * (B_R ^ (2 : ℕ) * (X : ℝ)) := by dsimp only [C_fejer]; ring
      _ < (R : ℝ) ^ (ε / 10) * (B_R ^ (2 : ℕ) * (X : ℝ)) := mul_lt_mul_of_pos_right hRt8 (by positivity)
      _ = ((R : ℝ) ^ (ε / 10) * B_R ^ (2 : ℕ)) * (X : ℝ) := by ring
      _ ≤ (H_fib.card : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right hH_ge_R10 hX_rpos.le
  -- Hit all `N_buck = 2^k_sc * m_blk` uniform buckets via Fejér, then cherry-pick the `r = k_sc * m_blk` multi-scale slots!
  obtain ⟨q_aux, hqaux_mem, hqaux_hit⟩ :=
    exists_prime_hit_all_buckets hNbuck_ge2 he0_pos hX_ge_1e6 H_fib hHfib_ne hHfib_sub hMU_lt hN_big_fejer
  have hqaux_pr : q_aux.Prime := (Finset.mem_filter.mp hqaux_mem).2
  have hqaux_Icc : X / 16 + 1 ≤ q_aux ∧ q_aux ≤ X := Finset.mem_Icc.mp (Finset.mem_filter.mp hqaux_mem).1
  choose h_buck hh_buck_mem hh_buck_lo hh_buck_hi using hqaux_hit
  let pickBuck : Fin (k_sc * m_blk) → Fin N_buck := fun idx =>
    ⟨2 ^ (k_sc - idx.val / m_blk) * (idx.val % m_blk), by
      have hdiv : idx.val / m_blk < k_sc := (Nat.div_lt_iff_lt_mul (by omega : 0 < m_blk)).mpr (by simpa only [mul_comm] using idx.isLt)
      have hmod : idx.val % m_blk < m_blk := Nat.mod_lt idx.val (by omega)
      have hpow_le : 2 ^ (k_sc - idx.val / m_blk) ≤ 2 ^ k_sc := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      have hpow_pos : 0 < 2 ^ (k_sc - idx.val / m_blk) := Nat.pos_of_ne_zero (by positivity)
      calc 2 ^ (k_sc - idx.val / m_blk) * (idx.val % m_blk)
          < 2 ^ (k_sc - idx.val / m_blk) * m_blk := Nat.mul_lt_mul_of_pos_left hmod hpow_pos
        _ ≤ 2 ^ k_sc * m_blk := Nat.mul_le_mul_right m_blk hpow_le⟩
  let mkIdx : Fin k_sc → Fin m_blk → Fin (k_sc * m_blk) := fun i t =>
    ⟨i.val * m_blk + t.val, by
      have h1 : i.val + 1 ≤ k_sc := i.isLt
      have h2 : i.val * m_blk + m_blk = (i.val + 1) * m_blk := by ring
      have h3 : (i.val + 1) * m_blk ≤ k_sc * m_blk := Nat.mul_le_mul_right m_blk h1
      omega⟩
  have hpick_blk : ∀ (i : Fin k_sc) (t : Fin m_blk),
      (pickBuck (mkIdx i t)).val = 2 ^ (k_sc - i.val) * t.val := fun i t => by
    dsimp only [pickBuck, mkIdx]
    have hm_pos' : 0 < m_blk := by omega
    have hdiv : (i.val * m_blk + t.val) / m_blk = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos', Nat.div_eq_of_lt t.isLt, zero_add]
    have hmod : (i.val * m_blk + t.val) % m_blk = t.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]
    rw [hdiv, hmod]
  let h_sel : Fin r → ℕ := fun idx => h_buck (pickBuck idx)
  have hh_sel_mem : ∀ idx : Fin r, h_sel idx ∈ H_fib := fun idx => hh_buck_mem (pickBuck idx)
  set L : ℕ := D_tot + k_sc * q_aux + 1
  have hL_ge2 : 2 ≤ L := by omega
  have hξ_max_le_R2 : (U_cnt : ℝ) / (e₀ : ℝ) ≤ (R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2) := by
    have h1 : (8 / ε) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) := by
      have hpos : 0 ≤ (2 * (M_fejer : ℝ) + 16 / (ε * δ)) * (8 / ε) * Real.log (R : ℝ) := by positivity
      linarith only [hRt7, hpos]
    have hpow : (R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3) = (R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ ε := by
      rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; ring
    have hLR_pow : L_R ^ (-(5 : ℝ) / 2) * L_R ^ (3 : ℕ) = L_R ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast L_R 3, ← Real.rpow_add hLR_pos]; congr 1; norm_num
    have he0_rpos : (0 : ℝ) < (e₀ : ℝ) := by exact_mod_cast he0_pos
    rw [div_le_iff₀ he0_rpos]
    have h2 : (U_cnt : ℝ) ≤ ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * ((ε / 8) * H / Real.log (R : ℝ)) := by
      rw [show ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * ((ε / 8) * H / Real.log (R : ℝ)) =
          (((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * H) / ((8 / ε) * Real.log (R : ℝ)) by field_simp [hε_pos.ne', hlogR_pos.ne'],
          le_div_iff₀ (by positivity)]
      calc (U_cnt : ℝ) * ((8 / ε) * Real.log (R : ℝ))
          ≤ ((R : ℝ) ^ (ε / 3) * B_R ^ (2 : ℕ)) * (R : ℝ) ^ (ε / 6) := mul_le_mul hU_le_R3 h1 (by positivity) (by positivity)
        _ = ((R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3)) * B_R ^ (2 : ℕ) := by ring
        _ ≤ ((R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ ε) * L_R ^ ((1 : ℝ) / 2) := by
            rw [hpow]; exact mul_le_mul_of_nonneg_left hBR_sq_le (by positivity)
        _ = ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * ((R : ℝ) ^ ε * L_R ^ (3 : ℕ)) := by
            rw [← hLR_pow]; ring
        _ ≤ ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * H := mul_le_mul_of_nonneg_left hH_big_full.le (by positivity)
    exact le_trans h2 (mul_le_mul_of_nonneg_left he0_big (by positivity))
  have hξ_max_le_δhalf : (U_cnt : ℝ) / (e₀ : ℝ) ≤ δ / 2 := by
    have h1 : (2 / δ) * ((8 / ε) * Real.log (R : ℝ)) ≤ (R : ℝ) ^ (ε / 6) := by
      have hpos : 0 ≤ (2 * (M_fejer : ℝ) + 1) * (8 / ε) * Real.log (R : ℝ) := by positivity
      have h2le : 2 / δ ≤ 16 / (ε * δ) := by
        rw [div_le_div_iff₀ hδ_pos (by positivity)]
        have : 2 * ε ≤ 16 := by linarith only [hε_le]
        nlinarith only [this, hδ_pos]
      have h3 : (2 / δ) * ((8 / ε) * Real.log (R : ℝ)) ≤ (16 / (ε * δ)) * ((8 / ε) * Real.log (R : ℝ)) :=
        mul_le_mul_of_nonneg_right h2le (by positivity)
      linarith only [hRt7, hpos, h3]
    have hpow : (R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3) ≤ (R : ℝ) ^ ε := by
      rw [← Real.rpow_add hR_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
    have he0_rpos : (0 : ℝ) < (e₀ : ℝ) := by exact_mod_cast he0_pos
    rw [div_le_iff₀ he0_rpos]
    have h2 : (U_cnt : ℝ) ≤ (δ / 2) * ((ε / 8) * H / Real.log (R : ℝ)) := by
      rw [show (δ / 2) * ((ε / 8) * H / Real.log (R : ℝ)) =
          H / ((2 / δ) * ((8 / ε) * Real.log (R : ℝ))) by field_simp [hδ_pos.ne', hε_pos.ne', hlogR_pos.ne'],
          le_div_iff₀ (by positivity)]
      calc (U_cnt : ℝ) * ((2 / δ) * ((8 / ε) * Real.log (R : ℝ)))
          ≤ ((R : ℝ) ^ (ε / 3) * B_R ^ (2 : ℕ)) * (R : ℝ) ^ (ε / 6) := mul_le_mul hU_le_R3 h1 (by positivity) (by positivity)
        _ = ((R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3)) * B_R ^ (2 : ℕ) := by ring
        _ ≤ (R : ℝ) ^ ε * L_R ^ (3 : ℕ) := mul_le_mul hpow hBR2_le_LR3 (by positivity) (by positivity)
        _ ≤ H := hH_big_full.le
    exact le_trans h2 (mul_le_mul_of_nonneg_left he0_big (by positivity))
  -- Apply Multi-Scale Cascading Unimodular Lucas Zero-Free Theorem!
  have hpoly_zf :
      let ξ : Fin r → ℝ := fun t => (h_sel t : ℝ) / (e₀ : ℝ)
      ∀ P : MvPolynomial (Fin r) ℚ, P ≠ 0 → P.totalDegree < (m + D₁) + D₁ →
        ∃ j ∈ simplexR r (L - 1),
          Int.fract (∑ t : Fin r, ξ t * (j t : ℝ)) ≤ δ - ξ ⟨0, hr_ge1⟩ ∧
          MvPolynomial.eval (fun t => (j t : ℚ)) P ≠ 0 := by
    intro ξ P hP0 hPdeg
    have hL1 : L - 1 = D_tot + k_sc * q_aux := by dsimp only [L]; omega
    rw [hL1]
    set δ' : ℝ := δ - ξ ⟨0, hr_ge1⟩
    have hξ0_le : ξ ⟨0, hr_ge1⟩ ≤ δ / 2 := by
      have hle : ξ ⟨0, hr_ge1⟩ ≤ (U_cnt : ℝ) / (e₀ : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (hHfib_sub _ (hh_sel_mem ⟨0, hr_ge1⟩)).2) (Nat.cast_nonneg _)
      exact le_trans hle hξ_max_le_δhalf
    have hδ'_ge : δ / 2 ≤ δ' := by dsimp only [δ']; linarith only [hξ0_le]
    have hδ'_pos : 0 < δ' := lt_of_lt_of_le (by positivity) hδ'_ge
    have hδ'_lt1 : δ' < 1 := by
      have hξ0_pos : 0 < ξ ⟨0, hr_ge1⟩ :=
        div_pos (by exact_mod_cast (hHfib_sub _ (hh_sel_mem ⟨0, hr_ge1⟩)).1) (by exact_mod_cast he0_pos)
      dsimp only [δ']; linarith only [hδ_lt1, hξ0_pos]
    let ρ : Fin k_sc → ℝ := fun i => 1 / (2 : ℝ) ^ i.val
    let Δ : Fin k_sc → ℝ := fun i => 2 / ((2 : ℝ) ^ i.val * (m_blk : ℝ))
    have hdiv_le : (D_tot - 1) / q_aux + 1 ≤ 16 * K_step := by
      have h16q : X + 1 ≤ 16 * q_aux := by omega
      have hD_lt : D_tot < K_step * (X + 1) := by
        have h1 := Nat.div_add_mod D_tot K_step
        have h2 := Nat.mod_lt D_tot (by omega : 0 < K_step)
        change K_step * X + D_tot % K_step = D_tot at h1
        have hmul : K_step * (X + 1) = K_step * X + K_step := by ring
        omega
      have hD_lt_16Kq : D_tot < 16 * K_step * q_aux := by
        calc D_tot < K_step * (X + 1) := hD_lt
          _ ≤ K_step * (16 * q_aux) := Nat.mul_le_mul_left K_step h16q
          _ = 16 * K_step * q_aux := by ring
      have hq_div_lt : (D_tot - 1) / q_aux < 16 * K_step :=
        (Nat.div_lt_iff_lt_mul hqaux_pr.pos).mpr (lt_trans (by omega : D_tot - 1 < D_tot) hD_lt_16Kq)
      omega
    have hstep_gen : ∀ i : Fin k_sc,
        (((D_tot - 1) / q_aux + 1 : ℕ) : ℝ) * Δ i ≤ 1 / (4 * (2 : ℝ) ^ i.val) := fun i => by
      have hdiv_r : (((D_tot - 1) / q_aux + 1 : ℕ) : ℝ) ≤ 16 * (K_step : ℝ) := by exact_mod_cast hdiv_le
      have hK_ne : (K_step : ℝ) ≠ 0 := by linarith only [hK_ge80]
      have h2_ne : (2 : ℝ) ^ i.val ≠ 0 := by positivity
      calc (((D_tot - 1) / q_aux + 1 : ℕ) : ℝ) * Δ i
          ≤ (16 * (K_step : ℝ)) * (2 / ((2 : ℝ) ^ i.val * (m_blk : ℝ))) :=
            mul_le_mul_of_nonneg_right hdiv_r (by dsimp only [Δ]; positivity)
        _ = 1 / (4 * (2 : ℝ) ^ i.val) := by
            dsimp only [m_blk]; push_cast; field_simp [hK_ne, h2_ne]; ring
    have h2k_gt : 256 / ε < (2 : ℝ) ^ k_sc := by
      have h1 : ⌈256 / ε⌉₊ + 1 ≤ 2 ^ Nat.clog 2 (⌈256 / ε⌉₊ + 1) := Nat.le_pow_clog (by norm_num) _
      have h2 : 2 ^ Nat.clog 2 (⌈256 / ε⌉₊ + 1) ≤ 2 ^ k_sc :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _)
      have h3 : (⌈256 / ε⌉₊ : ℝ) + 1 ≤ (2 : ℝ) ^ k_sc := by exact_mod_cast le_trans h1 h2
      have h4 : 256 / ε ≤ (⌈256 / ε⌉₊ : ℝ) := Nat.le_ceil _
      linarith only [h3, h4]
    have hstep_last : (((D_tot - 1) / q_aux + 1 : ℕ) : ℝ) * Δ ⟨k_sc - 1, by omega⟩ ≤ δ' / 2 := by
      have h1 := hstep_gen ⟨k_sc - 1, by omega⟩
      dsimp only at h1
      have hpow_eq : (2 : ℝ) ^ k_sc = 2 * (2 : ℝ) ^ (k_sc - 1) := by
        conv_lhs => rw [show k_sc = (k_sc - 1) + 1 by omega]
        rw [pow_succ]; ring
      have h2 : 1 / (4 * (2 : ℝ) ^ (k_sc - 1)) ≤ ε / 512 := by
        rw [show 4 * (2 : ℝ) ^ (k_sc - 1) = 2 * (2 : ℝ) ^ k_sc by linarith only [hpow_eq],
            div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_lt_iff₀ hε_pos).mp h2k_gt
        linarith only [this]
      linarith only [h1, h2, hδ_ge_lin, hδ'_ge, hε_pos]
    have hstep_link : ∀ i : Fin k_sc, (hi : i.val + 1 < k_sc) →
        (((D_tot - 1) / q_aux + 1 : ℕ) : ℝ) * Δ i ≤ ρ ⟨i.val + 1, hi⟩ / 2 := fun i hi => by
      have h1 := hstep_gen i
      have hrew : 1 / (4 * (2 : ℝ) ^ i.val) = ρ ⟨i.val + 1, hi⟩ / 2 := by
        dsimp only [ρ]; rw [pow_succ]; ring
      linarith only [h1, hrew]
    have hqξ_eq : ∀ idx : Fin (k_sc * m_blk),
        (q_aux : ℝ) * ξ idx = (q_aux : ℝ) * (h_buck (pickBuck idx) : ℝ) / (e₀ : ℝ) := fun idx => by
      dsimp only [ξ, h_sel]; ring
    have hNbuck_cast : (N_buck : ℝ) = (2 : ℝ) ^ k_sc * (m_blk : ℝ) := by dsimp only [N_buck]; push_cast; rfl
    have hpow_split : ∀ i : Fin k_sc, (2 : ℝ) ^ k_sc = (2 : ℝ) ^ (k_sc - i.val) * (2 : ℝ) ^ i.val := fun i => by
      rw [← pow_add, Nat.sub_add_cancel (by omega : i.val ≤ k_sc)]
    have hα_lo : ∀ i : Fin k_sc, Int.fract ((q_aux : ℝ) * ξ (mkIdx i ⟨0, hmblk_pos⟩)) ≤ Δ i := fun i => by
      rw [hqξ_eq]
      have hhi := hh_buck_hi (pickBuck (mkIdx i ⟨0, hmblk_pos⟩))
      rw [hpick_blk i ⟨0, hmblk_pos⟩] at hhi
      simp only [mul_zero, Nat.cast_zero, zero_add] at hhi
      have h2i_le : (2 : ℝ) ^ i.val ≤ (2 : ℝ) ^ k_sc :=
        pow_le_pow_right₀ (by norm_num) (by omega : i.val ≤ k_sc)
      have h1 : 1 / (N_buck : ℝ) ≤ 2 / ((2 : ℝ) ^ i.val * (m_blk : ℝ)) := by
        rw [hNbuck_cast, div_le_div_iff₀ (by positivity) (by positivity)]
        have hm_rpos : (0 : ℝ) < (m_blk : ℝ) := by exact_mod_cast hmblk_pos
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k_sc := by positivity
        nlinarith only [h2i_le, hm_rpos, h2k_pos]
      exact le_trans hhi.le h1
    have hα_mono : ∀ (i : Fin k_sc) (t : Fin m_blk) (ht : t.val + 1 < m_blk),
        Int.fract ((q_aux : ℝ) * ξ (mkIdx i t)) ≤ Int.fract ((q_aux : ℝ) * ξ (mkIdx i ⟨t.val + 1, ht⟩)) := fun i t ht => by
      rw [hqξ_eq, hqξ_eq]
      have hhi := hh_buck_hi (pickBuck (mkIdx i t))
      have hlo := hh_buck_lo (pickBuck (mkIdx i ⟨t.val + 1, ht⟩))
      rw [hpick_blk] at hhi hlo
      have hle_num : ((2 ^ (k_sc - i.val) * t.val : ℕ) : ℝ) + 1 ≤ ((2 ^ (k_sc - i.val) * (t.val + 1) : ℕ) : ℝ) := by
        have h1 : 1 ≤ 2 ^ (k_sc - i.val) := Nat.one_le_pow _ _ (by norm_num)
        have h2 : 2 ^ (k_sc - i.val) * t.val + 1 ≤ 2 ^ (k_sc - i.val) * (t.val + 1) := by
          rw [mul_add, mul_one]; omega
        exact_mod_cast h2
      have hdiv := div_le_div_of_nonneg_right hle_num (Nat.cast_nonneg N_buck)
      linarith only [hhi, hlo, hdiv]
    have hα_gap : ∀ (i : Fin k_sc) (t : Fin m_blk) (ht : t.val + 1 < m_blk),
        Int.fract ((q_aux : ℝ) * ξ (mkIdx i ⟨t.val + 1, ht⟩)) - Int.fract ((q_aux : ℝ) * ξ (mkIdx i t)) ≤ Δ i := fun i t ht => by
      rw [hqξ_eq, hqξ_eq]
      have hlo := hh_buck_lo (pickBuck (mkIdx i t))
      have hhi := hh_buck_hi (pickBuck (mkIdx i ⟨t.val + 1, ht⟩))
      rw [hpick_blk] at hlo hhi
      have hnum : (((2 ^ (k_sc - i.val) * (t.val + 1) : ℕ) : ℝ) + 1) - ((2 ^ (k_sc - i.val) * t.val : ℕ) : ℝ) ≤
          2 * (2 : ℝ) ^ (k_sc - i.val) := by
        push_cast
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k_sc - i.val) := one_le_pow₀ (by norm_num)
        linarith only [h1]
      have hfrac : ((((2 ^ (k_sc - i.val) * (t.val + 1) : ℕ) : ℝ) + 1) - ((2 ^ (k_sc - i.val) * t.val : ℕ) : ℝ)) / (N_buck : ℝ) ≤ Δ i := by
        have h1 := div_le_div_of_nonneg_right hnum (Nat.cast_nonneg N_buck)
        have h2 : 2 * (2 : ℝ) ^ (k_sc - i.val) / (N_buck : ℝ) = Δ i := by
          dsimp only [Δ]; rw [hNbuck_cast, hpow_split i]
          have hne1 : (2 : ℝ) ^ (k_sc - i.val) ≠ 0 := by positivity
          have hne2 : (2 : ℝ) ^ i.val ≠ 0 := by positivity
          have hne3 : (m_blk : ℝ) ≠ 0 := by exact_mod_cast (by omega : m_blk ≠ 0)
          field_simp [hne1, hne2, hne3]
        linarith only [h1, h2]
      have hsub : (((2 ^ (k_sc - i.val) * (t.val + 1) : ℕ) : ℝ) + 1) / (N_buck : ℝ) -
          ((2 ^ (k_sc - i.val) * t.val : ℕ) : ℝ) / (N_buck : ℝ) =
          ((((2 ^ (k_sc - i.val) * (t.val + 1) : ℕ) : ℝ) + 1) - ((2 ^ (k_sc - i.val) * t.val : ℕ) : ℝ)) / (N_buck : ℝ) := by ring
      linarith only [hlo, hhi, hfrac, hsub]
    have hα_hi : ∀ i : Fin k_sc, ρ i - Δ i ≤ Int.fract ((q_aux : ℝ) * ξ (mkIdx i ⟨m_blk - 1, by omega⟩)) := fun i => by
      rw [hqξ_eq]
      have hlo := hh_buck_lo (pickBuck (mkIdx i ⟨m_blk - 1, by omega⟩))
      rw [hpick_blk] at hlo
      have hval : ((2 ^ (k_sc - i.val) * (m_blk - 1) : ℕ) : ℝ) / (N_buck : ℝ) =
          1 / (2 : ℝ) ^ i.val - 1 / ((2 : ℝ) ^ i.val * (m_blk : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hmblk_pos, Nat.cast_one,
            hNbuck_cast, hpow_split i]
        have hne1 : (2 : ℝ) ^ (k_sc - i.val) ≠ 0 := by positivity
        have hne2 : (2 : ℝ) ^ i.val ≠ 0 := by positivity
        have hne3 : (m_blk : ℝ) ≠ 0 := by exact_mod_cast (by omega : m_blk ≠ 0)
        field_simp [hne1, hne2, hne3]
      have h12 : 1 / ((2 : ℝ) ^ i.val * (m_blk : ℝ)) ≤ Δ i := by
        dsimp only [Δ]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      dsimp only [ρ] at *; linarith only [hlo, hval, h12]
    exact multiscale_cascading_lucas_zero_free hk_pos hmblk_pos (by dsimp only [D_tot, D₀]; omega : 1 ≤ D_tot) hqaux_pr
      ξ δ' hδ'_pos hδ'_lt1 ρ Δ (by dsimp only [ρ]; norm_num) (fun i => by dsimp only [Δ]; positivity)
      hstep_last hstep_link hα_lo hα_mono hα_gap hα_hi P hP0 hPdeg
  set s_α : ℤ := if x + y = z then -1 else 1
  have hs_α : s_α = 1 ∨ s_α = -1 := by dsimp only [s_α]; split_ifs <;> simp
  have hα_val_eq :
      (s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
      (s_α : ℚ) * ((x : ℚ) / (y : ℚ)) := by
    have hprod_split : (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
        ((∏ q ∈ Px, q ^ x.factorization q : ℕ) : ℚ) / ((∏ q ∈ Py, q ^ y.factorization q : ℕ) : ℚ) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin s => q_fn k ∈ Px)]
      have hp1 : (∏ k ∈ Finset.univ.filter (fun k : Fin s => q_fn k ∈ Px), (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
          ((∏ q ∈ Px, q ^ x.factorization q : ℕ) : ℚ) := by
        have himg : (Finset.univ.filter (fun k : Fin s => q_fn k ∈ Px)).image q_fn = Px := by
          ext q; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, hk, rfl⟩; exact hk
          · intro hq
            have hq_Pxy : q ∈ Pxy := Finset.mem_union_left Py hq
            rw [← hq_surj] at hq_Pxy
            rcases Finset.mem_image.mp hq_Pxy with ⟨k, _, rfl⟩
            exact ⟨k, hq, rfl⟩
        conv_rhs => rw [← himg]
        rw [Finset.prod_image (fun a _ b _ h => hq_inj h), Nat.cast_prod]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hpx : q_fn k ∈ Px := (Finset.mem_filter.mp hk).2
        have hσ1 : σ_fn k = 1 := by dsimp only [σ_fn]; simp [hpx]
        have hqy : y.factorization (q_fn k) = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            (hq_prime k).not_dvd_one (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpx).1) hd)
        have heq : e_fn k = x.factorization (q_fn k) := by
          dsimp only [e_fn]; rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqy, add_zero]
        rw [hσ1, one_mul, zpow_natCast, heq]; push_cast; rfl
      have hp2 : (∏ k ∈ Finset.univ.filter (fun k : Fin s => ¬ q_fn k ∈ Px), (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
          (((∏ q ∈ Py, q ^ y.factorization q : ℕ) : ℚ))⁻¹ := by
        have himg : (Finset.univ.filter (fun k : Fin s => ¬ q_fn k ∈ Px)).image q_fn = Py := by
          ext q; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, hk, rfl⟩; exact (Finset.mem_union.mp (hq_mem k)).resolve_left hk
          · intro hq
            have hq_Pxy : q ∈ Pxy := Finset.mem_union_right Px hq
            rw [← hq_surj] at hq_Pxy
            rcases Finset.mem_image.mp hq_Pxy with ⟨k, _, rfl⟩
            exact ⟨k, Finset.disjoint_right.mp hdisj_Pxy hq, rfl⟩
        conv_rhs => rw [← himg]
        rw [Finset.prod_image (fun a _ b _ h => hq_inj h), Nat.cast_prod, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hnpx : q_fn k ∉ Px := (Finset.mem_filter.mp hk).2
        have hpy : q_fn k ∈ Py := (Finset.mem_union.mp (hq_mem k)).resolve_left hnpx
        have hσm : σ_fn k = -1 := by dsimp only [σ_fn]; simp [hnpx]
        have hqx : x.factorization (q_fn k) = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            (hq_prime k).not_dvd_one (hcop_xy ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpy).1))
        have heq : e_fn k = y.factorization (q_fn k) := by
          dsimp only [e_fn]; rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqx, zero_add]
        rw [hσm, neg_one_mul, _root_.zpow_neg, zpow_natCast, heq]; push_cast; rfl
      rw [hp1, hp2, div_eq_mul_inv]
    rw [hprod_split]
    have hx_q : (x : ℚ) = (a₀ : ℚ) * ((∏ q ∈ Px, q ^ x.factorization q : ℕ) : ℚ) := by exact_mod_cast hx_fact.symm
    have hy_q : (y : ℚ) = (b₀ : ℚ) * ((∏ q ∈ Py, q ^ y.factorization q : ℕ) : ℚ) := by exact_mod_cast hy_fact.symm
    rw [hx_q, hy_q]; ring
  have hα_cong : QValGe p m
      ((s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) - 1) := by
    rw [hα_val_eq]
    have hpm_dvd_z : p ^ m ∣ z := Nat.ordProj_dvd z p
    rcases hpm_dvd_z with ⟨z_q, hz_q⟩
    have hy_ne0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rcases hrel with hxy_z | hyz_x
    · have hs_eq : s_α = -1 := by dsimp only [s_α]; simp [hxy_z]
      refine ⟨-(z_q : ℤ), y, hp_ndvd_y, by omega, ?_⟩
      rw [hs_eq]; push_cast
      have hnum : -(x : ℚ) - (y : ℚ) = -(z : ℚ) := by exact_mod_cast (by omega : -(x : ℤ) - (y : ℤ) = -(z : ℤ))
      have hz_cast : (z : ℚ) = (p : ℚ) ^ m * (z_q : ℚ) := by exact_mod_cast hz_q
      field_simp [hy_ne0]; linarith only [hnum, hz_cast]
    · have hne : ¬ (x + y = z) := by omega
      have hs_eq : s_α = 1 := by dsimp only [s_α]; simp [hne]
      refine ⟨(z_q : ℤ), y, hp_ndvd_y, by omega, ?_⟩
      rw [hs_eq]; push_cast
      have hnum : (x : ℚ) - (y : ℚ) = (z : ℚ) := by exact_mod_cast (by omega : (x : ℤ) - (y : ℤ) = (z : ℤ))
      have hz_cast : (z : ℚ) = (p : ℚ) ^ m * (z_q : ℚ) := by exact_mod_cast hz_q
      field_simp [hy_ne0]; linarith only [hnum, hz_cast]
  refine sheared_r_dim_contradiction_given_tuple hr_ge1 hs_pos hp hq_prime hq_ne_p hσ_fn he_pos
    ha0_pos hb0_pos hp_ndvd_a0 hp_ndvd_b0 hs_α hm_pos hD1_pos hL_ge2 hB_pos hQ_ge2
    hd0_lo hd0_hi (fun t => hd_Icc_fib (h_sel t) (hh_sel_mem t))
    (fun t => (hHfib_sub (h_sel t) (hh_sel_mem t)).1)
    (fun t => (hHfib_sub (h_sel t) (hh_sel_mem t)).2)
    (fun t k => hbuck_fib (h_sel t) (hh_sel_mem t) k)
    (fun t => hβ_fib (h_sel t) (hh_sel_mem t))
    hδ_pos hδ_lt1 hpoly_zf hα_cong ?_
  dsimp only
  set K₀ : ℕ := (simplexR r D₀).card
  set K₁ : ℕ := (simplexR r D₁).card
  set N : ℕ := K₀ + K₁
  have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast card_simplexR_pos (r := r) hD1_pos
  have hL_le_m116 : (L : ℝ) ≤ (1 + τ / 20) * (m : ℝ) := by
    have hq_le_DK : (q_aux : ℝ) ≤ (D_tot : ℝ) / (K_step : ℝ) := by
      have h1 : q_aux ≤ D_tot / K_step := hqaux_Icc.2
      have h2 : K_step * q_aux ≤ D_tot := le_trans (Nat.mul_le_mul_left K_step h1) (Nat.mul_div_le D_tot K_step)
      rw [le_div_iff₀ (by exact_mod_cast hK_pos : (0 : ℝ) < (K_step : ℝ))]
      have h3 : (K_step : ℝ) * (q_aux : ℝ) ≤ (D_tot : ℝ) := by exact_mod_cast h2
      linarith only [h3]
    have hkq_le_tau : (k_sc : ℝ) * (q_aux : ℝ) ≤ (τ / 40) * (D_tot : ℝ) := by
      have hk_rpos : (0 : ℝ) < (k_sc : ℝ) := by exact_mod_cast hk_pos
      calc (k_sc : ℝ) * (q_aux : ℝ)
          ≤ (k_sc : ℝ) * ((D_tot : ℝ) / (K_step : ℝ)) := mul_le_mul_of_nonneg_left hq_le_DK hk_rpos.le
        _ ≤ (k_sc : ℝ) * ((D_tot : ℝ) / (40 * (k_sc : ℝ) / τ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hK_ge_real) hk_rpos.le
        _ = (τ / 40) * (D_tot : ℝ) := by field_simp [hτ_pos.ne', hk_rpos.ne']
    have h1_le_m : (1 : ℝ) ≤ (τ / 100) * (m : ℝ) := by
      have hm1 : (100 / τ) ≤ (m : ℝ) := by
        have h100 : 100 / τ ≤ 10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η := by
          rw [div_le_div_iff₀ hτ_pos hη_pos]
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
          have hKr : (80 : ℝ) ≤ (K_step : ℝ) * (r : ℝ) := by nlinarith only [hK_ge80, hr1]
          dsimp only [η]; nlinarith only [hKr, hτ_pos]
        exact le_trans h100 hm_big
      have h2 := mul_le_mul_of_nonneg_left hm1 (show (0 : ℝ) ≤ τ / 100 by positivity)
      have h3 : (τ / 100) * (100 / τ) = 1 := by field_simp [hτ_pos.ne']
      linarith only [h2, h3]
    have hL_r : (L : ℝ) = (D_tot : ℝ) + (k_sc : ℝ) * (q_aux : ℝ) + 1 := by dsimp only [L]; push_cast; ring
    have hD_prod : (1 + τ / 40) * (1 + η) ≤ 1 + 4 * τ / 100 := by
      dsimp only [η]; nlinarith only [hτ_pos, hτ_le_half]
    calc (L : ℝ) = (D_tot : ℝ) + (k_sc : ℝ) * (q_aux : ℝ) + 1 := hL_r
      _ ≤ (1 + τ / 40) * (D_tot : ℝ) + (τ / 100) * (m : ℝ) := by linarith only [hkq_le_tau, h1_le_m]
      _ ≤ (1 + τ / 40) * ((1 + η) * (m : ℝ)) + (τ / 100) * (m : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left hDtot_le (show (0 : ℝ) ≤ 1 + τ / 40 by positivity)]
      _ ≤ (1 + 4 * τ / 100) * (m : ℝ) + (τ / 100) * (m : ℝ) := by
          linarith [mul_le_mul_of_nonneg_right hD_prod (Nat.cast_nonneg (α := ℝ) m)]
      _ = (1 + τ / 20) * (m : ℝ) := by ring
  have hL_le_2m : (L : ℝ) ≤ 2 * (m : ℝ) := by
    have : 1 + τ / 20 ≤ 2 := by linarith only [hτ_le_half]
    exact le_trans hL_le_m116 (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg m))
  have hNK1_le : (N : ℝ) / (K₁ : ℝ) ≤ C_NK := by
    have hD0_le : (D₀ : ℝ) ≤ 2 * (m : ℝ) := by
      dsimp only [D₀]; push_cast
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith only [hD1_le, hη_le, hm_nn]
    have hK0_le : (K₀ : ℝ) ≤ (2 * (m : ℝ)) ^ r := by
      have h1 : (K₀ : ℝ) ≤ (D₀ : ℝ) ^ r := by exact_mod_cast card_simplexR_le_pow r D₀
      exact le_trans h1 (pow_le_pow_left₀ (Nat.cast_nonneg _) hD0_le r)
    have hK1_ge : ((η / (8 * (r : ℝ))) * (m : ℝ)) ^ r ≤ (K₁ : ℝ) := by
      have h1 := card_simplexR_ge_div_pow (r := r) (D := D₁) hr_ge1
      have hdiv_ge : (η / (8 * (r : ℝ))) * (m : ℝ) ≤ ((D₁ / r : ℕ) : ℝ) := by
        have hnat : D₁ ≤ r * (D₁ / r) + r := by
          have := Nat.div_add_mod D₁ r; have := Nat.mod_lt D₁ (by omega : 0 < r); omega
        have hr1 : (D₁ : ℝ) ≤ (r : ℝ) * ((D₁ / r : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hnat
        have h2 : (D₁ : ℝ) / 2 ≤ (r : ℝ) * ((D₁ / r : ℕ) : ℝ) := by linarith only [hr1, hD1_ge_2r]
        have h3 : η * (m : ℝ) / 4 ≤ (D₁ : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 ⌈η * (m : ℝ) / 4⌉₊)
        have h4 : η * (m : ℝ) / 8 ≤ (r : ℝ) * ((D₁ / r : ℕ) : ℝ) := by linarith only [h2, h3]
        rw [show (η / (8 * (r : ℝ))) * (m : ℝ) = (η * (m : ℝ) / 8) / (r : ℝ) by ring, div_le_iff₀ hr_rpos]
        linarith only [h4]
      exact le_trans (pow_le_pow_left₀ (by positivity) hdiv_ge r) (by exact_mod_cast h1)
    have hK0_div : (K₀ : ℝ) / (K₁ : ℝ) ≤ (16 * (r : ℝ) / η) ^ r := by
      rw [div_le_iff₀ hK1_pos]
      have hpow_mul : (16 * (r : ℝ) / η) ^ r * ((η / (8 * (r : ℝ))) * (m : ℝ)) ^ r = (2 * (m : ℝ)) ^ r := by
        rw [← mul_pow]; congr 1; field_simp [hη_pos.ne', hr_rpos.ne']; ring
      calc (K₀ : ℝ) ≤ (2 * (m : ℝ)) ^ r := hK0_le
        _ = (16 * (r : ℝ) / η) ^ r * ((η / (8 * (r : ℝ))) * (m : ℝ)) ^ r := hpow_mul.symm
        _ ≤ (16 * (r : ℝ) / η) ^ r * (K₁ : ℝ) := mul_le_mul_of_nonneg_left hK1_ge (by positivity)
    have hN_div : (N : ℝ) / (K₁ : ℝ) = 1 + (K₀ : ℝ) / (K₁ : ℝ) := by
      dsimp only [N]; push_cast; rw [add_div, div_self hK1_pos.ne']; ring
    rw [hN_div]; dsimp only [C_NK]; linarith only [hK0_div]
  rw [show (K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ) = (K₁ : ℝ) * (γ * H) by
    dsimp only [γ]; field_simp [hH_pos.ne']]
  suffices hdiv_goal :
      ((N : ℝ) / (K₁ : ℝ)) * Real.log (N : ℝ) + ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2 +
      (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      δ * max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
              (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) +
      δ * |Real.log ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))))| +
      δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      (2 * (L : ℝ) / (B_const : ℝ) + 1) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) +
      (L : ℝ) * Real.log (Q : ℝ) < γ * H by
    have hmul := mul_lt_mul_of_pos_left hdiv_goal hK1_pos
    have hlhs_eq : (K₁ : ℝ) * (((N : ℝ) / (K₁ : ℝ)) * Real.log (N : ℝ) + ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2 +
        (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        δ * max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
                (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) +
        δ * |Real.log ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))))| +
        δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        (2 * (L : ℝ) / (B_const : ℝ) + 1) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) +
        (L : ℝ) * Real.log (Q : ℝ)) =
        (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * (L : ℝ) * Real.log 2 +
        (K₁ : ℝ) * ((((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
          δ * max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
                  (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) +
          δ * |Real.log ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))))| +
          δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
          (2 * (L : ℝ) / (B_const : ℝ) + 1) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) +
          (L : ℝ) * Real.log (Q : ℝ)) := by field_simp [hK1_pos.ne']; ring
    linarith only [hmul, hlhs_eq]
  have hmaxW_le : max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
      (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤ H := by
    refine max_le ?_ ?_
    · have hle_x : (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤ Real.log (x : ℝ) := by
        have h1 : ∀ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), q_fn k ∈ Px ∧ e_fn k = x.factorization (q_fn k) := fun k hk => by
          have hσ1 : σ_fn k = 1 := (Finset.mem_filter.mp hk).2
          have hpx : q_fn k ∈ Px := by dsimp only [σ_fn] at hσ1; split_ifs at hσ1 with h; exact h
          have hqy : y.factorization (q_fn k) = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hd =>
              (hq_prime k).not_dvd_one (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpx).1) hd)
          exact ⟨hpx, by dsimp only [e_fn]; rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqy, add_zero]⟩
        have hsum_eq : (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤
            ∑ q ∈ x.primeFactors, (x.factorization q : ℝ) * Real.log (q : ℝ) := by
          have himg : (∑ q ∈ (Finset.univ.filter (fun k : Fin s => σ_fn k = 1)).image q_fn, (x.factorization q : ℝ) * Real.log (q : ℝ)) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (x.factorization (q_fn k) : ℝ) * Real.log (q_fn k : ℝ) :=
            Finset.sum_image (fun a _ b _ h => hq_inj h)
          calc _ = ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (x.factorization (q_fn k) : ℝ) * Real.log (q_fn k : ℝ) :=
                Finset.sum_congr rfl fun k hk => by rw [(h1 k hk).2]
            _ = ∑ q ∈ (Finset.univ.filter (fun k : Fin s => σ_fn k = 1)).image q_fn, (x.factorization q : ℝ) * Real.log (q : ℝ) := himg.symm
            _ ≤ ∑ q ∈ x.primeFactors, (x.factorization q : ℝ) * Real.log (q : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun q hq => by rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩; exact (Finset.mem_filter.mp (h1 k hk).1).1)
                  (fun q hq _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le)))
        rwa [← log_eq_sum_factorization_mul_log (by omega : 0 < x)] at hsum_eq
      exact le_trans hle_x hx_le_H
    · have hle_y : (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤ Real.log (y : ℝ) := by
        have h1 : ∀ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), q_fn k ∈ Py ∧ e_fn k = y.factorization (q_fn k) := fun k hk => by
          have hσm : σ_fn k = -1 := (Finset.mem_filter.mp hk).2
          have hnpx : q_fn k ∉ Px := by dsimp only [σ_fn] at hσm; split_ifs at hσm with h; exact h
          have hpy : q_fn k ∈ Py := (Finset.mem_union.mp (hq_mem k)).resolve_left hnpx
          have hqx : x.factorization (q_fn k) = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hd =>
              (hq_prime k).not_dvd_one (hcop_xy ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpy).1))
          exact ⟨hpy, by dsimp only [e_fn]; rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqx, zero_add]⟩
        have hsum_eq : (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤
            ∑ q ∈ y.primeFactors, (y.factorization q : ℝ) * Real.log (q : ℝ) := by
          have himg : (∑ q ∈ (Finset.univ.filter (fun k : Fin s => σ_fn k = -1)).image q_fn, (y.factorization q : ℝ) * Real.log (q : ℝ)) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (y.factorization (q_fn k) : ℝ) * Real.log (q_fn k : ℝ) :=
            Finset.sum_image (fun a _ b _ h => hq_inj h)
          calc _ = ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (y.factorization (q_fn k) : ℝ) * Real.log (q_fn k : ℝ) :=
                Finset.sum_congr rfl fun k hk => by rw [(h1 k hk).2]
            _ = ∑ q ∈ (Finset.univ.filter (fun k : Fin s => σ_fn k = -1)).image q_fn, (y.factorization q : ℝ) * Real.log (q : ℝ) := himg.symm
            _ ≤ ∑ q ∈ y.primeFactors, (y.factorization q : ℝ) * Real.log (q : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun q hq => by rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩; exact (Finset.mem_filter.mp (h1 k hk).1).1)
                  (fun q hq _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le)))
        rwa [← log_eq_sum_factorization_mul_log (by omega : 0 < y)] at hsum_eq
      exact le_trans hle_y hy_le_H
  have hmargin : 10 * M_bud * H ≤ (γ - δ) * H - (L : ℝ) * Real.log (Q : ℝ) := by
    have hmp_eq : (m : ℝ) * Real.log (p : ℝ) = γ * H := by dsimp only [γ]; field_simp [hH_pos.ne']
    have hLlogQ_le : (L : ℝ) * Real.log (Q : ℝ) ≤ (1 + τ / 20) * (1 - τ) * (γ * H) := by
      calc (L : ℝ) * Real.log (Q : ℝ)
          ≤ ((1 + τ / 20) * (m : ℝ)) * ((1 - τ) * Real.log (p : ℝ)) :=
            mul_le_mul hL_le_m116 hlogQ_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))) (by positivity)
        _ = (1 + τ / 20) * (1 - τ) * ((m : ℝ) * Real.log (p : ℝ)) := by ring
        _ = (1 + τ / 20) * (1 - τ) * (γ * H) := by rw [hmp_eq]
    have hcoeff : 10 * M_bud ≤ (1 - τ / 5 - (1 + τ / 20) * (1 - τ)) * γ := by
      have h1 : (3 / 4) * τ ≤ 1 - τ / 5 - (1 + τ / 20) * (1 - τ) := by nlinarith only [hτ_pos]
      dsimp only [M_bud]; nlinarith only [h1, hτ_pos, hγ_pos]
    have h1 := mul_le_mul_of_nonneg_right hcoeff hH_pos.le
    dsimp only [δ]
    nlinarith only [h1, hLlogQ_le, hH_pos, hγ_pos]
  have herr1 : ((N : ℝ) / (K₁ : ℝ)) * Real.log (N : ℝ) ≤ M_bud * H := by
    have hlogN_le : Real.log (N : ℝ) ≤ (12 * (r : ℝ) + 2) * Real.log (R : ℝ) * B_R := by
      have hN_le2 : (N : ℝ) ≤ (R : ℝ) ^ (8 * r + 1) * L_R ^ (4 * r) := by
        have hD1m_r : (D₁ : ℝ) ≤ (m : ℝ) := by
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith only [hD1_le, hη_le, hm_nn]
        have hD1m : D₁ ≤ m := by exact_mod_cast hD1m_r
        have hK0_le : K₀ ≤ (2 * m) ^ r := le_trans (card_simplexR_le_pow r D₀) (Nat.pow_le_pow_left (by dsimp only [D₀]; omega) r)
        have hK1_le : K₁ ≤ (2 * m) ^ r := le_trans (card_simplexR_le_pow r D₁) (Nat.pow_le_pow_left (by omega) r)
        have hm_le_H : (m : ℝ) ≤ (R : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) := by
          have h1 : (m : ℝ) * Real.log (p : ℝ) ≤ H := (div_le_one hH_pos).mp hγ_le1
          have hlp1 : 1 ≤ Real.log (p : ℝ) := by
            have h1' := mul_le_mul_of_nonneg_left hlogR_ge_1000 (show (0 : ℝ) ≤ ε / 8 by positivity)
            have h2' : (ε / 8) * (1000 / ε) = 125 := by field_simp [hε_pos.ne']; norm_num
            linarith only [hlogp_ge, h1', h2']
          nlinarith only [h1, hlp1, hR_H_le]
        have h2m_le : 2 * (m : ℝ) ≤ (R : ℝ) ^ (8 : ℕ) * L_R ^ (4 : ℕ) := by
          have hR8 : 2 * (R : ℝ) ^ (7 : ℕ) ≤ (R : ℝ) ^ (8 : ℕ) := by
            have hp7 : (0 : ℝ) < (R : ℝ) ^ (7 : ℕ) := pow_pos hR_pos 7
            have hpow8 : (R : ℝ) ^ (8 : ℕ) = (R : ℝ) * (R : ℝ) ^ (7 : ℕ) := by ring
            nlinarith only [hR_ge2, hp7, hpow8]
          calc 2 * (m : ℝ) ≤ 2 * ((R : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ)) := by linarith only [hm_le_H]
            _ = (2 * (R : ℝ) ^ (7 : ℕ)) * L_R ^ (4 : ℕ) := by ring
            _ ≤ (R : ℝ) ^ (8 : ℕ) * L_R ^ (4 : ℕ) := mul_le_mul_of_nonneg_right hR8 (by positivity)
        have hN_r : (N : ℝ) ≤ 2 * (2 * (m : ℝ)) ^ r := by exact_mod_cast (by dsimp only [N]; omega : N ≤ 2 * (2 * m) ^ r)
        calc (N : ℝ) ≤ 2 * (2 * (m : ℝ)) ^ r := hN_r
          _ ≤ (R : ℝ) * ((R : ℝ) ^ (8 : ℕ) * L_R ^ (4 : ℕ)) ^ r :=
              mul_le_mul hR_ge2 (pow_le_pow_left₀ (by positivity) h2m_le r) (by positivity) hR_pos.le
          _ = (R : ℝ) ^ (8 * r + 1) * L_R ^ (4 * r) := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      have hN_pos : (0 : ℝ) < (N : ℝ) := by
        have : 1 ≤ N := by dsimp only [N]; have := card_simplexR_pos (r := r) hD1_pos; omega
        exact_mod_cast this
      have h1 := Real.log_le_log hN_pos hN_le2
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      have hlogLR : Real.log L_R ≤ B_R := Real.log_le_log hLR_pos (by linarith)
      have ha : (8 * (r : ℝ) + 1) * Real.log (R : ℝ) ≤ (8 * (r : ℝ) + 2) * Real.log (R : ℝ) * B_R := by
        have hnn : 0 ≤ (8 * (r : ℝ) + 1) * Real.log (R : ℝ) := by positivity
        nlinarith only [hnn, hBR_ge1, hlogR_pos]
      have hb : 4 * (r : ℝ) * Real.log L_R ≤ 4 * (r : ℝ) * Real.log (R : ℝ) * B_R := by
        have hnn : 0 ≤ 4 * (r : ℝ) := by positivity
        have h1' : Real.log L_R ≤ Real.log (R : ℝ) * B_R := by nlinarith only [hlogLR, hlogR_ge1, hBR_ge1]
        have h2' := mul_le_mul_of_nonneg_left h1' hnn
        linarith only [h2', show 4 * (r : ℝ) * (Real.log (R : ℝ) * B_R) = 4 * (r : ℝ) * Real.log (R : ℝ) * B_R by ring]
      linarith only [h1, ha, hb]
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ N := by dsimp only [N]; have := card_simplexR_pos (r := r) hD1_pos; omega
      exact_mod_cast this
    have hBR_le_LR3 : B_R ≤ L_R ^ (3 : ℕ) := by
      have hsq : L_R ≤ L_R ^ (2 : ℕ) := by nlinarith only [hLR_ge1]
      have h1 : L_R ≤ L_R ^ (3 : ℕ) := by nlinarith only [hLR_ge1, hsq]
      exact le_trans hBR_le_LR h1
    calc ((N : ℝ) / (K₁ : ℝ)) * Real.log (N : ℝ)
        ≤ C_NK * ((12 * (r : ℝ) + 2) * Real.log (R : ℝ) * B_R) :=
          mul_le_mul hNK1_le hlogN_le (Real.log_nonneg hN_ge1) (by linarith only [hCNK_ge1])
      _ = (C_NK * (12 * (r : ℝ) + 2)) * Real.log (R : ℝ) * B_R := by ring
      _ ≤ ((12 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ)) * L_R ^ (3 : ℕ) := by
          have : C_NK * (12 * (r : ℝ) + 2) ≤ 12 * C_NK * ((r : ℝ) + 2) + 2 := by nlinarith only [hCNK_ge1]
          exact mul_le_mul (mul_le_mul_of_nonneg_right this hlogR_pos.le) hBR_le_LR3 (by linarith only [hBR_ge1]) (by positivity)
      _ ≤ (M_bud * (R : ℝ) ^ ε) * L_R ^ (3 : ℕ) :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hMbud_pos).mp hRt3 |>.trans (by ring_nf; rfl)) (by positivity)
      _ = M_bud * ((R : ℝ) ^ ε * L_R ^ (3 : ℕ)) := by ring
      _ ≤ M_bud * H := mul_le_mul_of_nonneg_left hH_big_full.le hMbud_pos.le
  have herr2 : ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2 ≤ M_bud * H := by
    have hlog2_le1 : Real.log 2 ≤ 1 := log_two_lt_one_m116.le
    have hlogR_ge : C_NK * 16 / (ε * M_bud) ≤ Real.log (R : ℝ) := le_trans (le_max_right _ _) hR_log_big
    calc ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2
        ≤ C_NK * (2 * ((8 / ε) * (H / Real.log (R : ℝ)))) * 1 := by
          refine mul_le_mul ?_ hlog2_le1 (Real.log_nonneg (by norm_num)) (by positivity)
          exact mul_le_mul hNK1_le (le_trans hL_le_2m (mul_le_mul_of_nonneg_left hm_le_raw (by norm_num)))
            (Nat.cast_nonneg L) (by linarith only [hCNK_ge1])
      _ = (C_NK * 16 / (ε * Real.log (R : ℝ))) * H := by ring
      _ ≤ M_bud * H := by
          refine mul_le_mul_of_nonneg_right ?_ hH_pos.le
          rw [div_le_iff₀ (mul_pos hε_pos hlogR_pos)]
          have h1 := (div_le_iff₀ (mul_pos hε_pos hMbud_pos)).mp hlogR_ge
          linarith only [h1]
  have herr3 : (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ M_bud * H := by
    have hlog_a0b0_nn : 0 ≤ Real.log ((a₀ : ℝ) * (b₀ : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by nlinarith only [ha0_pos, hb0_pos] : 1 ≤ a₀ * b₀))
    have hL_H : (L : ℝ) ≤ (16 / ε) * H := by
      calc (L : ℝ) ≤ 2 * ((8 / ε) * (H / Real.log (R : ℝ))) :=
            le_trans hL_le_2m (mul_le_mul_of_nonneg_left hm_le_raw (by norm_num))
        _ = (16 / ε) * (H / Real.log (R : ℝ)) := by ring
        _ ≤ (16 / ε) * H := mul_le_mul_of_nonneg_left (div_le_self hH_pos.le hlogR_ge1) (by positivity)
    have hξL_le : ((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) ≤ (16 / ε) * ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * H := by
      calc ((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ)
          ≤ ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * ((16 / ε) * H) :=
            mul_le_mul hξ_max_le_R2 hL_H (Nat.cast_nonneg L) (by positivity)
        _ = (16 / ε) * ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * H := by ring
    have h1_le_H : 1 + δ ≤ 3 * ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * H := by
      have hpow : (R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ ε = (R : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_add hR_pos]; congr 1; ring
      have hLR_pow : L_R ^ (-(5 : ℝ) / 2) * L_R ^ (3 : ℕ) = L_R ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast L_R 3, ← Real.rpow_add hLR_pos]; congr 1; norm_num
      have hge1 : 1 ≤ (R : ℝ) ^ (ε / 2) * L_R ^ ((1 : ℝ) / 2) := by
        have ha : 1 ≤ (R : ℝ) ^ (ε / 2) := Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity)
        have hb : 1 ≤ L_R ^ ((1 : ℝ) / 2) := Real.one_le_rpow hLR_ge1 (by norm_num)
        nlinarith only [ha, hb]
      have hle : 1 ≤ ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * H := by
        calc (1 : ℝ) ≤ (R : ℝ) ^ (ε / 2) * L_R ^ ((1 : ℝ) / 2) := hge1
          _ = ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * ((R : ℝ) ^ ε * L_R ^ (3 : ℕ)) := by
              rw [← hpow, ← hLR_pow]; ring
          _ ≤ ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * H :=
              mul_le_mul_of_nonneg_left hH_big_full.le (by positivity)
      linarith only [hle, hδ_lt1]
    have hpow_comb : (R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ (ε / 4) = ((R : ℝ) ^ (ε / 4))⁻¹ := by
      rw [← Real.rpow_add hR_pos, ← Real.rpow_neg hR_pos.le]; congr 1; ring
    have hLR_cancel : L_R ^ (-(5 : ℝ) / 2) * L_R ^ ((5 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hLR_pos, show -(5 : ℝ) / 2 + (5 : ℝ) / 2 = 0 by norm_num, Real.rpow_zero]
    calc (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ))
        = (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + (1 + δ)) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by ring
      _ ≤ ((16 / ε + 3) * ((R : ℝ) ^ (-(ε / 2)) * L_R ^ (-(5 : ℝ) / 2)) * H) * ((R : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2)) :=
          mul_le_mul (by linarith only [hξL_le, h1_le_H]) hlog_a0b0_le hlog_a0b0_nn (by positivity)
      _ = ((16 / ε + 3) * ((R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ (ε / 4)) * (L_R ^ (-(5 : ℝ) / 2) * L_R ^ ((5 : ℝ) / 2))) * H := by ring
      _ = ((16 / ε + 3) / (R : ℝ) ^ (ε / 4)) * H := by rw [hpow_comb, hLR_cancel, mul_one, div_eq_mul_inv (16 / ε + 3)]
      _ ≤ M_bud * H := by
          refine mul_le_mul_of_nonneg_right ?_ hH_pos.le
          rw [div_le_iff₀ (Real.rpow_pos_of_pos hR_pos _)]
          have h1 := (div_le_iff₀ hMbud_pos).mp hRt2; linarith only [h1]
  have herr4 : δ * |Real.log ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))))| ≤ M_bud * H := by
    have hα_r_eq : (a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))) = (x : ℝ) / (y : ℝ) := by
      have hq_cast := congrArg (Rat.cast : ℚ → ℝ) hα_val_eq
      push_cast at hq_cast
      have hs_ne : (s_α : ℝ) ≠ 0 := by rcases hs_α with h | h <;> rw [h] <;> norm_num
      have h1 : (s_α : ℝ) * ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ)))) =
          (s_α : ℝ) * ((x : ℝ) / (y : ℝ)) := by linear_combination hq_cast
      exact mul_left_cancel₀ hs_ne h1
    rw [hα_r_eq, Real.log_div (by exact_mod_cast (by omega : x ≠ 0)) (by exact_mod_cast (by omega : y ≠ 0))]
    have habs_le : |Real.log (x : ℝ) - Real.log (y : ℝ)| ≤ (R : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) := by
      rw [abs_le]; constructor <;> linarith only [hx_le_H, hy_le_H, hgap_x, hgap_y]
    have hpow_le : (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 16) ≤ (R : ℝ) ^ ε := by
      rw [← Real.rpow_add hR_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
    have hLR52 : L_R ^ ((5 : ℝ) / 2) ≤ L_R ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast L_R 3]
      exact Real.rpow_le_rpow_of_exponent_le hLR_ge1 (by norm_num)
    calc δ * |Real.log (x : ℝ) - Real.log (y : ℝ)|
        ≤ 1 * ((R : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2)) := mul_le_mul hδ_lt1.le habs_le (abs_nonneg _) (by norm_num)
      _ ≤ (M_bud * (R : ℝ) ^ (ε / 12)) * ((R : ℝ) ^ (ε / 16) * L_R ^ (3 : ℕ)) := by
          refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hLR52 (by positivity)) (by positivity) (by positivity)
          have h1 : 30 ≤ M_bud * (R : ℝ) ^ (ε / 12) := by
            have := (div_le_iff₀ hMbud_pos).mp hRt1; linarith only [this]
          linarith only [h1]
      _ = M_bud * (((R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 16)) * L_R ^ (3 : ℕ)) := by ring
      _ ≤ M_bud * ((R : ℝ) ^ ε * L_R ^ (3 : ℕ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (by positivity)) hMbud_pos.le
      _ ≤ M_bud * H := mul_le_mul_of_nonneg_left hH_big_full.le hMbud_pos.le
  have herr5 : (2 * (L : ℝ) / (B_const : ℝ) + 1) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) ≤ 2 * M_bud * H := by
    have hWall_le : ∑ k : Fin s, Real.log (q_fn k : ℝ) ≤ Real.log (R : ℝ) := by
      have hpos_q : ∀ k ∈ (Finset.univ : Finset (Fin s)), (q_fn k : ℝ) ≠ 0 := fun k _ =>
        (Nat.cast_pos.mpr (hq_prime k).pos).ne'
      rw [← Real.log_prod hpos_q]
      have hprod_eq : ∏ k : Fin s, (q_fn k : ℝ) = ((∏ q ∈ Pxy, q : ℕ) : ℝ) := by
        rw [← hq_surj, Nat.cast_prod, Finset.prod_image (fun a _ b _ h => hq_inj h)]
      rw [hprod_eq]
      exact Real.log_le_log (by exact_mod_cast Finset.prod_pos fun q hq =>
        (by rcases Finset.mem_union.mp hq with h | h <;> exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos))
        (by exact_mod_cast hPxy_prod_le)
    have hWall_nn : 0 ≤ ∑ k : Fin s, Real.log (q_fn k : ℝ) :=
      Finset.sum_nonneg fun k _ => Real.log_nonneg (by exact_mod_cast (hq_prime k).one_lt.le)
    have hB_big : 32 / (ε * M_bud) ≤ (B_const : ℝ) := by
      have h1 : 64 / (ε * M_bud) ≤ (B_const : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 1 (⌈64 / (ε * M_bud)⌉₊ + 1)))
      have h32 : 32 / (ε * M_bud) ≤ 64 / (ε * M_bud) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith only [h1, h32]
    have hterm1 : (2 * (L : ℝ) / (B_const : ℝ)) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) ≤ M_bud * H := by
      calc (2 * (L : ℝ) / (B_const : ℝ)) * (∑ k : Fin s, Real.log (q_fn k : ℝ))
          ≤ (2 * (2 * ((8 / ε) * (H / Real.log (R : ℝ)))) / (B_const : ℝ)) * Real.log (R : ℝ) := by
            refine mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (le_trans hL_le_2m (mul_le_mul_of_nonneg_left hm_le_raw (by norm_num))) (by norm_num)) (by positivity))
              hWall_le hWall_nn (by positivity)
        _ = (32 / (ε * (B_const : ℝ))) * H := by
            field_simp [hlogR_pos.ne', hε_pos.ne', (show (0 : ℝ) < (B_const : ℝ) by exact_mod_cast hB_pos).ne']; ring
        _ ≤ M_bud * H := by
            refine mul_le_mul_of_nonneg_right ?_ hH_pos.le
            have hB_rpos : (0 : ℝ) < (B_const : ℝ) := by exact_mod_cast hB_pos
            rw [div_le_iff₀ (mul_pos hε_pos hB_rpos)]
            have h1 := (div_le_iff₀ (mul_pos hε_pos hMbud_pos)).mp hB_big
            linarith only [h1]
    have hterm2 : Real.log (R : ℝ) ≤ M_bud * H := by
      have h1 : (12 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) ≤ M_bud * (R : ℝ) ^ ε := by
        have h1' := (div_le_iff₀ hMbud_pos).mp hRt3; linarith only [h1']
      have h2 : Real.log (R : ℝ) ≤ (12 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) := by
        have : 1 ≤ 12 * C_NK * ((r : ℝ) + 2) + 2 := by nlinarith only [hCNK_ge1, hr_rpos]
        nlinarith only [this, hlogR_pos]
      exact le_trans (le_trans h2 h1) (mul_le_mul_of_nonneg_left hH_big.le hMbud_pos.le)
    linarith only [hterm1, hterm2, hWall_le]
  have hδW_le : δ * max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
      (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤ δ * H :=
    mul_le_mul_of_nonneg_left hmaxW_le hδ_pos.le
  nlinarith only [hδW_le, hmargin, herr1, herr2, herr3, herr4, herr5, hMbud_pos, hH_pos]


end SquarefullShearedEngine

/-! ## Section 4: 전역 제곱포함 근기($R_{\mathrm{sq}}$) 첨예 부다항식 `abc`, 거의-무제곱 다항로그 `abc`, Frey–Szpiro 주 정리 -/

section GlobalSquarefullBreakthrough

set_option maxHeartbeats 2400000 in
/-- **주 정리 116.6 (`unconditional_global_squarefullRadical_sharp_subpolynomial_abc` — 전역 제곱포함 근기 첨예 부다항식 `abc` 돌파구!!)**:
절대 상수 $C > 0$가 존재하여, **모든** 서로소 자연수 $a + b = c$ ($1 \le a, b$, $\omega(a), \omega(b), \omega(c)$ 모두 완전 무제한!)에서
$R = \operatorname{rad}(a b c)$, $R_{\mathrm{sq}} = \prod_{p^2 \mid a b c} p$라 할 때:
$$\log c \le \exp\!\left(C \cdot \log(R_{\mathrm{sq}} + 2) \cdot \frac{(\log_3(R_{\mathrm{sq}} + 2))^3}{\log_2(R_{\mathrm{sq}} + 2)}\right) \cdot (\log(R + 2))^3$$
가 무조건적으로 성립한다! -/
theorem unconditional_global_squarefullRadical_sharp_subpolynomial_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let R : ℕ := rad (a * b * c)
        let R_sq : ℕ := sqfullRad (a * b * c)
        Real.log (c : ℝ) ≤
          Real.exp (C * Real.log ((R_sq : ℝ) + 2) *
            ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2))) *
            (Real.log ((R : ℝ) + 2)) ^ (3 : ℕ) := by
  set R0_real : ℝ := Real.exp (Real.exp ((10 : ℝ) ^ 40))
  set R0 : ℕ := max 30 (⌈R0_real⌉₊ + 1)
  obtain ⟨K0, hK0_pos, hK0⟩ := unconditional_polylog_abc_of_bounded_squarefullRadical R0
  set C_small : ℝ := Real.log (K0 + 2) * Real.log (max 3 (Real.log ((R0 : ℝ) + 2)))
  set C_tot : ℝ := max 8000000 (C_small + 1)
  have hC_ge8M : (8000000 : ℝ) ≤ C_tot := le_max_left _ _
  refine ⟨C_tot, by linarith only [hC_ge8M], ?_⟩
  intro a b c_nat ha hb hcop habc
  dsimp only
  set R : ℕ := rad (a * b * c_nat)
  set R_sq : ℕ := sqfullRad (a * b * c_nat)
  have hc1 : 1 ≤ c_nat := by omega
  have hc2 : 2 ≤ c_nat := by omega
  have hR_pos_nat : 1 ≤ R := rad_pos _
  have hRsq_pos_nat : 1 ≤ R_sq := sqfullRad_pos _
  have hRsq_le_R : R_sq ≤ R := sqfullRad_le_rad _
  set L_R : ℝ := Real.log ((R : ℝ) + 2)
  have hLR_ge1 : 1 ≤ L_R := by
    have h3 : Real.exp 1 ≤ (R : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_pos_nat
      linarith only [this, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hLsq2_ge1 : 1 ≤ Real.log ((R_sq : ℝ) + 2) := by
    have h3 : Real.exp 1 ≤ (R_sq : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (R_sq : ℝ) := by exact_mod_cast hRsq_pos_nat
      linarith only [this, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hL2p_gt1 : 1 < log2R ((R_sq : ℝ) + 2) := log2R_gt_one_m116 ((R_sq : ℝ) + 2)
  have hL3p_gt1 : 1 < log3R ((R_sq : ℝ) + 2) := log3R_gt_one_m116 ((R_sq : ℝ) + 2)
  -- Case 1: Bounded `R_sq ≤ R0` → immediate pure polylog bound from `unconditional_polylog_abc_of_bounded_squarefullRadical`!
  by_cases hRsq_small : R_sq ≤ R0
  · have h1 := hK0 a b c_nat ha hb hcop habc hRsq_small
    have hL2p_le : log2R ((R_sq : ℝ) + 2) ≤ Real.log (max 3 (Real.log ((R0 : ℝ) + 2))) := by
      dsimp only [log2R]
      refine Real.log_le_log (by norm_num) (max_le (le_max_left _ _) ?_)
      have hpos : (0 : ℝ) < (R_sq : ℝ) + 2 := by positivity
      have hle : (R_sq : ℝ) + 2 ≤ (R0 : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hRsq_small 2
      exact le_trans (Real.log_le_log hpos hle) (le_max_right _ _)
    have hcube_ge : 1 / log2R ((R_sq : ℝ) + 2) ≤ (log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2) :=
      div_le_div_of_nonneg_right (one_le_pow₀ hL3p_gt1.le) (by linarith only [hL2p_gt1])
    have hexp_ge : Real.log (K0 + 2) ≤ C_tot * Real.log ((R_sq : ℝ) + 2) *
        ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2)) := by
      have hCsm : C_small ≤ C_tot := le_trans (by linarith) (le_max_right _ _)
      have hlogK_nn : 0 ≤ Real.log (K0 + 2) := Real.log_nonneg (by linarith only [hK0_pos])
      have hL2p_ne : log2R ((R_sq : ℝ) + 2) ≠ 0 := by linarith only [hL2p_gt1]
      calc Real.log (K0 + 2)
          ≤ Real.log (K0 + 2) * Real.log ((R_sq : ℝ) + 2) := le_mul_of_one_le_right hlogK_nn hLsq2_ge1
        _ = (Real.log (K0 + 2) * log2R ((R_sq : ℝ) + 2)) * (Real.log ((R_sq : ℝ) + 2) * (1 / log2R ((R_sq : ℝ) + 2))) := by
            field_simp [hL2p_ne]
        _ ≤ C_small * (Real.log ((R_sq : ℝ) + 2) * ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hL2p_le hlogK_nn)
              (mul_le_mul_of_nonneg_left hcube_ge (by linarith only [hLsq2_ge1])) (by positivity)
              (mul_nonneg hlogK_nn (Real.log_nonneg (le_trans (by norm_num) (le_max_left 3 _))))
        _ ≤ C_tot * (Real.log ((R_sq : ℝ) + 2) * ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_right hCsm (by positivity)
        _ = C_tot * Real.log ((R_sq : ℝ) + 2) * ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2)) := by ring
    have hK0_le_exp : K0 ≤ Real.exp (C_tot * Real.log ((R_sq : ℝ) + 2) *
        ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2))) := by
      calc K0 ≤ K0 + 2 := by linarith
        _ = Real.exp (Real.log (K0 + 2)) := (Real.exp_log (by linarith only [hK0_pos])).symm
        _ ≤ _ := Real.exp_le_exp.mpr hexp_ge
    exact le_trans h1 (mul_le_mul_of_nonneg_right hK0_le_exp (by positivity))
  -- Case 2: Large `R_sq > R0` (`L2 ≥ 10^40`)!
  push Not at hRsq_small
  have hRsq_gt_real : R0_real < (R_sq : ℝ) := by
    have h1 : (R0 : ℝ) < (R_sq : ℝ) := by exact_mod_cast hRsq_small
    have h2 : R0_real ≤ (⌈R0_real⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈R0_real⌉₊ : ℝ) + 1 ≤ (R0 : ℝ) := by exact_mod_cast le_max_right 30 (⌈R0_real⌉₊ + 1)
    linarith only [h1, h2, h3]
  have hRsq_ge2 : (2 : ℝ) ≤ (R_sq : ℝ) := by exact_mod_cast (by omega : 2 ≤ R_sq)
  have hRsq_pos : (0 : ℝ) < (R_sq : ℝ) := by linarith only [hRsq_ge2]
  set L : ℝ := Real.log (R_sq : ℝ)
  set L2 : ℝ := log2R (R_sq : ℝ)
  set L3 : ℝ := log3R (R_sq : ℝ)
  have hL_ge_exp40 : Real.exp ((10 : ℝ) ^ 40) ≤ L := by
    have h2 := Real.log_le_log (Real.exp_pos _) hRsq_gt_real.le; rwa [Real.log_exp] at h2
  have hL_ge3 : 3 ≤ L := le_trans (by have := Real.add_one_le_exp ((10 : ℝ) ^ 40); linarith only [this]) hL_ge_exp40
  have hL_pos : 0 < L := by linarith only [hL_ge3]
  have hL2_ge : (10 : ℝ) ^ 40 ≤ L2 := by
    have h3 := Real.log_le_log (Real.exp_pos _) hL_ge_exp40; rw [Real.log_exp] at h3
    dsimp only [L2, log2R]; rw [max_eq_right hL_ge3]; exact h3
  have hL2_gt1 : 1 < L2 := log2R_gt_one_m116 (R_sq : ℝ)
  have hL3_gt1 : 1 < L3 := log3R_gt_one_m116 (R_sq : ℝ)
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL_ge3]
  have hL3_eq : L3 = Real.log L2 := by
    dsimp only [L3, log3R]; rw [max_eq_right (by linarith only [hL2_ge] : 3 ≤ L2)]
  have hL3_ge2 : (2 : ℝ) ≤ L3 := by
    have he2 : Real.exp 2 ≤ (10 : ℝ) ^ 40 := by
      have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
      have h2 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      have h3 := pow_le_pow_left₀ (Real.exp_pos 1).le h2 2
      linarith only [h1, h3]
    have h4 := Real.log_le_log (Real.exp_pos 2) (le_trans he2 hL2_ge)
    rwa [Real.log_exp, ← hL3_eq] at h4
  have hL3_le_L2 : L3 ≤ L2 := by
    rw [hL3_eq]; exact le_trans (log_le_half_self_m116 (by linarith only [hL2_ge])) (by linarith only [hL2_ge])
  have hLR_ge_L : L ≤ L_R := by
    refine Real.log_le_log hRsq_pos ?_
    exact_mod_cast (by omega : R_sq ≤ R + 2)
  have hLR_ge_exp40 : Real.exp ((10 : ℝ) ^ 40) ≤ L_R := le_trans hL_ge_exp40 hLR_ge_L
  -- Key `B_R^2 ≤ L_R^(1/2)` (from `log_sq_le_16_rpow_third_m116` since `16 ≤ L_R^(1/6)`)!
  have hBR_sq_le : (Real.log (L_R + 2)) ^ (2 : ℕ) ≤ L_R ^ ((1 : ℝ) / 2) := by
    have h1 := log_sq_le_16_rpow_third_m116 hLR_ge1
    have h16_le : (16 : ℝ) ≤ L_R ^ ((1 : ℝ) / 6) := by
      have h16_6 : (16 : ℝ) ^ (6 : ℕ) ≤ L_R := by
        have hsum := Real.add_one_le_exp ((10 : ℝ) ^ 40)
        have hnum : (16 : ℝ) ^ (6 : ℕ) ≤ (10 : ℝ) ^ 40 + 1 := by norm_num
        linarith only [hsum, hnum, hLR_ge_exp40]
      have h := Real.rpow_le_rpow (by positivity) h16_6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_natCast (16 : ℝ) 6, ← Real.rpow_mul (by norm_num),
          show ((6 : ℕ) : ℝ) * ((1 : ℝ) / 6) = 1 by norm_num, Real.rpow_one] at h
      exact h
    have hpow : L_R ^ ((1 : ℝ) / 6) * L_R ^ ((1 : ℝ) / 3) = L_R ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add (by linarith only [hLR_ge1])]; norm_num
    calc (Real.log (L_R + 2)) ^ (2 : ℕ) ≤ 16 * L_R ^ ((1 : ℝ) / 3) := h1
      _ ≤ L_R ^ ((1 : ℝ) / 6) * L_R ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right h16_le (by positivity)
      _ = L_R ^ ((1 : ℝ) / 2) := hpow
  -- Dynamic `ε := 4000000 * (L3^3 / L2)` and comparison with `(R_sq + 2)` exponent!
  set ε : ℝ := 4000000 * (L3 ^ (3 : ℕ) / L2)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 10 := by
    have h1 : L3 ≤ 4 * L2 ^ ((1 : ℝ) / 4) := by rw [hL3_eq]; exact log_le_four_rpow_quarter_m116 (by linarith only [hL2_ge])
    have hcube : L3 ^ (3 : ℕ) ≤ 64 * L2 ^ ((3 : ℝ) / 4) := by
      have h := pow_le_pow_left₀ (by linarith only [hL3_gt1]) h1 3
      rw [mul_pow, ← Real.rpow_natCast (L2 ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul (by linarith only [hL2_ge])] at h
      norm_num at h; exact h
    have h14 : (10 : ℝ) ^ 10 ≤ L2 ^ ((1 : ℝ) / 4) := by
      have h := Real.rpow_le_rpow (by positivity) hL2_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h10 : ((10 : ℝ) ^ 40) ^ ((1 : ℝ) / 4) = (10 : ℝ) ^ 10 := by
        rw [← Real.rpow_natCast (10 : ℝ) 40, ← Real.rpow_mul (by norm_num),
            show ((40 : ℕ) : ℝ) * ((1 : ℝ) / 4) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith only [h, h10]
    have hpow : L2 ^ ((3 : ℝ) / 4) * L2 ^ ((1 : ℝ) / 4) = L2 := by
      rw [← Real.rpow_add (by linarith only [hL2_ge] : 0 < L2)]; norm_num
    have hrat : L3 ^ (3 : ℕ) / L2 ≤ 64 / (10 : ℝ) ^ 10 := by
      rw [div_le_div_iff₀ (by linarith only [hL2_ge]) (by positivity)]
      calc L3 ^ (3 : ℕ) * (10 : ℝ) ^ 10 ≤ (64 * L2 ^ ((3 : ℝ) / 4)) * L2 ^ ((1 : ℝ) / 4) :=
            mul_le_mul hcube h14 (by positivity) (by positivity)
        _ = 64 * (L2 ^ ((3 : ℝ) / 4) * L2 ^ ((1 : ℝ) / 4)) := by ring
        _ = 64 * L2 := by rw [hpow]
    dsimp only [ε]; linarith only [hrat]
  have hε_ge_4M : 4000000 / L2 ≤ ε := by
    have h1 : 1 ≤ L3 ^ (3 : ℕ) := one_le_pow₀ hL3_gt1.le
    dsimp only [ε]
    have h2 := div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ L2 by linarith only [hL2_ge])
    linarith only [h2, show 4000000 / L2 = 4000000 * (1 / L2) by ring]
  have hinv_eps_4M : 1 / ε ≤ L2 / 4000000 := by
    rw [div_le_div_iff₀ hε_pos (by norm_num)]
    have h1 := (div_le_iff₀ (by linarith only [hL2_ge] : 0 < L2)).mp hε_ge_4M
    linarith only [h1]
  have hinv_eps_le : 1 / ε ≤ L2 := by linarith only [hinv_eps_4M, hL2_ge]
  set E_sub : ℝ := L * L3 / L2
  have hE_pos : 0 < E_sub := by dsimp only [E_sub]; positivity
  have hE_le_eps : 5200 * E_sub ≤ (ε / 100) * L := by
    have h1 : L3 ≤ L3 ^ (3 : ℕ) := by
      have hsq : L3 ≤ L3 ^ (2 : ℕ) := by nlinarith only [hL3_gt1]
      nlinarith only [hL3_gt1, hsq]
    have h2 : 5200 * (L3 / L2) ≤ 40000 * (L3 ^ (3 : ℕ) / L2) := by
      have hdiv := div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ L2 by linarith only [hL2_ge])
      have hnn : 0 ≤ L3 ^ (3 : ℕ) / L2 := by positivity
      linarith only [hdiv, hnn]
    have h3 := mul_le_mul_of_nonneg_right h2 hL_pos.le
    dsimp only [E_sub, ε]
    linarith only [h3, show 5200 * (L * L3 / L2) = 5200 * (L3 / L2) * L by ring,
      show 4000000 * (L3 ^ (3 : ℕ) / L2) / 100 * L = 40000 * (L3 ^ (3 : ℕ) / L2) * L by ring]
  have hexp_le_R100 : Real.exp (5200 * E_sub) ≤ (R_sq : ℝ) ^ (ε / 100) := by
    rw [Real.rpow_def_of_pos hRsq_pos]
    exact Real.exp_le_exp.mpr (by linarith only [hE_le_eps])
  -- Prove contradiction if `Real.log c > exp(C_tot * log(R_sq + 2) * (L3(R_sq+2)^3 / L2(R_sq+2))) * L_R^3`!
  by_contra hnot; push Not at hnot
  set H : ℝ := Real.log (c_nat : ℝ)
  have hH_big_full : (R_sq : ℝ) ^ ε * L_R ^ (3 : ℕ) < H := by
    have hRε : (R_sq : ℝ) ^ ε ≤ Real.exp (C_tot * Real.log ((R_sq : ℝ) + 2) *
        ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2))) := by
      rw [Real.rpow_def_of_pos hRsq_pos]
      refine Real.exp_le_exp.mpr ?_
      have hL_le : L ≤ Real.log ((R_sq : ℝ) + 2) := Real.log_le_log hRsq_pos (by linarith)
      have hL2_le_2 : log2R ((R_sq : ℝ) + 2) ≤ 2 * L2 := by
        have hsq : (R_sq : ℝ) + 2 ≤ (R_sq : ℝ) ^ (2 : ℕ) := by nlinarith only [hRsq_ge2]
        have h1 := Real.log_le_log (by positivity) hsq
        rw [Real.log_pow, Nat.cast_ofNat] at h1
        have h2L_ge3 : 3 ≤ 2 * L := by linarith only [hL_ge3]
        have h2 : log2R ((R_sq : ℝ) + 2) ≤ Real.log (2 * L) := by
          dsimp only [log2R]
          exact Real.log_le_log (by norm_num) (max_le h2L_ge3 h1)
        rw [Real.log_mul (by norm_num) hL_pos.ne', ← hL2_eq] at h2
        linarith only [h2, log_two_lt_one_m116, hL2_ge]
      have hL3_mono : L3 ≤ log3R ((R_sq : ℝ) + 2) := by
        dsimp only [L3, log3R]
        refine Real.log_le_log (by norm_num) (max_le (le_max_left 3 _) (le_trans ?_ (le_max_right 3 _)))
        dsimp only [log2R]
        exact Real.log_le_log (by norm_num) (max_le (le_max_left 3 _) (le_trans hL_le (le_max_right 3 _)))
      have hfrac : L3 ^ (3 : ℕ) / L2 ≤ 2 * ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2)) := by
        have h1 : L3 ^ (3 : ℕ) ≤ (log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith only [hL3_gt1]) hL3_mono 3
        have h2 : L3 ^ (3 : ℕ) / (2 * L2) ≤ (log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2) :=
          div_le_div₀ (by positivity) h1 (by linarith only [hL2p_gt1]) hL2_le_2
        linarith only [h2, show L3 ^ (3 : ℕ) / (2 * L2) = (L3 ^ (3 : ℕ) / L2) / 2 by ring]
      have hprod : L * (L3 ^ (3 : ℕ) / L2) ≤ 2 * (Real.log ((R_sq : ℝ) + 2) *
          ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2))) := by
        calc L * (L3 ^ (3 : ℕ) / L2)
            ≤ Real.log ((R_sq : ℝ) + 2) * (2 * ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2))) :=
              mul_le_mul hL_le hfrac (by positivity) (by linarith only [hLsq2_ge1])
          _ = 2 * (Real.log ((R_sq : ℝ) + 2) * ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2))) := by ring
      dsimp only [ε]
      have hnn : 0 ≤ Real.log ((R_sq : ℝ) + 2) * ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2)) := by positivity
      have h4M : L * (4000000 * (L3 ^ (3 : ℕ) / L2)) = 4000000 * (L * (L3 ^ (3 : ℕ) / L2)) := by ring
      nlinarith only [h4M, hprod, hC_ge8M, hnn]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hRε (by positivity)) hnot
  have hH_big : (R_sq : ℝ) ^ ε < H := by
    have h1 : (1 : ℝ) ≤ L_R ^ (3 : ℕ) := one_le_pow₀ hLR_ge1
    exact lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) h1) hH_big_full
  have hH_pos : 0 < H := lt_trans (Real.rpow_pos_of_pos hRsq_pos _) hH_big
  have hcop_ac : a.Coprime c_nat := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c_nat := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hR_le_c3 : R ≤ c_nat ^ 3 := by
    have h1 : R ≤ a * b * c_nat := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos ha hb) hc1) (Nat.prod_primeFactors_dvd (a * b * c_nat))
    have h2 : a * b * c_nat ≤ c_nat * c_nat * c_nat := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl
    linarith only [h1, h2, show c_nat * c_nat * c_nat = c_nat ^ 3 by ring]
  -- Initial global upper bound `H ≤ R_sq^7 * L_R^4` directly from `c_exp_smooth_part_squarefull_subpoly` with `Q = R_sq`!
  have hH_upper : H ≤ (R_sq : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) := by
    set M : ℝ := max 2 H
    have hM2 : 2 ≤ M := le_max_left 2 H
    have hsm_all := c_exp_smooth_part_squarefull_subpoly ha hb hcop habc hL_ge3 le_rfl (Nat.cast_nonneg R_sq)
    have hfilt : (sqfullPrimes (a * b * c_nat)).filter (fun p : ℕ => (p : ℝ) ≤ (R_sq : ℝ)) = sqfullPrimes (a * b * c_nat) :=
      Finset.filter_true_of_mem fun p hp => by
        exact_mod_cast Nat.le_of_dvd (sqfullRad_pos _) (Finset.dvd_prod_of_mem id hp)
    rw [hfilt] at hsm_all
    have h5120_le_L : 5120 * E_sub ≤ L := by
      have h1 : (ε / 100) * L ≤ L := mul_le_of_le_one_left hL_pos.le (by linarith only [hε_le])
      linarith only [hE_le_eps, h1, hE_pos]
    have hexp_le_Rsq : Real.exp (5120 * E_sub) ≤ (R_sq : ℝ) := by
      calc Real.exp (5120 * E_sub) ≤ Real.exp L := Real.exp_le_exp.mpr h5120_le_L
        _ = (R_sq : ℝ) := Real.exp_log hRsq_pos
    have hsf_sum : ∑ p ∈ sfPrimes (a * b * c_nat), ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤ L_R := by
      have h1 : ∑ p ∈ sfPrimes (a * b * c_nat), ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) =
          ∑ p ∈ sfPrimes (a * b * c_nat), Real.log (p : ℝ) :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2, Nat.cast_one, one_mul]
      rw [h1]
      have hlp := Real.log_prod (s := sfPrimes (a * b * c_nat)) (f := fun p : ℕ => (p : ℝ)) (fun p hp =>
        (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne')
      rw [← hlp]
      have hprod_le : ∏ p ∈ sfPrimes (a * b * c_nat), p ≤ R := sfPart_le_rad (a * b * c_nat)
      exact Real.log_le_log (Finset.prod_pos fun p hp =>
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
        (by rw [← Nat.cast_prod]; exact_mod_cast (by omega : ∏ p ∈ sfPrimes (a * b * c_nat), p ≤ R + 2))
    have hlog_abc_split : Real.log ((a * b * c_nat : ℕ) : ℝ) =
        (∑ p ∈ sfPrimes (a * b * c_nat), ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ sqfullPrimes (a * b * c_nat), ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ)) := by
      rw [log_eq_sum_factorization_mul_log (Nat.mul_pos (Nat.mul_pos ha hb) hc1)]
      have hnot : sqfullPrimes (a * b * c_nat) = (a * b * c_nat).primeFactors.filter (fun p => ¬ (a * b * c_nat).factorization p = 1) := by
        ext p; simp only [sqfullPrimes, Finset.mem_filter]
        refine ⟨fun ⟨hp, h2⟩ => ⟨hp, by omega⟩, fun ⟨hp, hne1⟩ => ⟨hp, ?_⟩⟩
        have hge1 : 1 ≤ (a * b * c_nat).factorization p :=
          Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) (Nat.mul_pos (Nat.mul_pos ha hb) hc1).ne' (Nat.dvd_of_mem_primeFactors hp)
        omega
      rw [hnot, sfPrimes, Finset.sum_filter_add_sum_filter_not]
    have hH_le_abc : H ≤ Real.log ((a * b * c_nat : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hc1) (by exact_mod_cast (Nat.le_mul_of_pos_left c_nat (Nat.mul_pos ha hb) : c_nat ≤ a * b * c_nat))
    have hlogM_ge1 : 1 ≤ Real.log (M + 2) := by
      have h4 : Real.exp 1 ≤ M + 2 := by linarith only [hM2, Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
    have hM_le_prod : M ≤ 2 * (R_sq : ℝ) ^ (2 : ℕ) * L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by
      have hRsq2_ge1 : (1 : ℝ) ≤ (R_sq : ℝ) ^ (2 : ℕ) := one_le_pow₀ (by linarith only [hRsq_ge2])
      have hLR2_ge1 : (1 : ℝ) ≤ L_R ^ (2 : ℕ) := one_le_pow₀ hLR_ge1
      have hM3_ge1 : (1 : ℝ) ≤ (Real.log (M + 2)) ^ (3 : ℕ) := one_le_pow₀ hlogM_ge1
      have hLR_le_sq : L_R ≤ (R_sq : ℝ) ^ (2 : ℕ) * L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by
        have h1 : L_R ≤ L_R ^ (2 : ℕ) := by nlinarith only [hLR_ge1]
        have h2 : L_R ≤ (R_sq : ℝ) ^ (2 : ℕ) * L_R ^ (2 : ℕ) := by nlinarith only [h1, hRsq2_ge1, hLR_ge1]
        nlinarith only [h2, hM3_ge1, hLR_ge1]
      have hsm_R2 : Real.exp (5120 * E_sub) * (R_sq : ℝ) * L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) ≤
          (R_sq : ℝ) ^ (2 : ℕ) * L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by
        have h1 : Real.exp (5120 * E_sub) * (R_sq : ℝ) ≤ (R_sq : ℝ) ^ (2 : ℕ) := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hexp_le_Rsq hRsq_pos.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
      dsimp only [M]
      refine max_le ?_ ?_
      · have h12 : (1 : ℝ) ≤ (R_sq : ℝ) ^ (2 : ℕ) * L_R ^ (2 : ℕ) := by nlinarith only [hRsq2_ge1, hLR2_ge1]
        nlinarith only [h12, hM3_ge1]
      · linarith only [hH_le_abc, hlog_abc_split, hsf_sum, hsm_all, hsm_R2, hLR_le_sq]
    have h64 := log_cube_le_64_sqrt_m116 (by linarith only [hM2] : 1 ≤ M)
    have h1 : M ≤ (128 * (R_sq : ℝ) ^ (2 : ℕ) * L_R ^ (2 : ℕ)) * Real.sqrt M := by
      calc M ≤ 2 * (R_sq : ℝ) ^ (2 : ℕ) * L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := hM_le_prod
        _ ≤ 2 * (R_sq : ℝ) ^ (2 : ℕ) * L_R ^ (2 : ℕ) * (64 * Real.sqrt M) := mul_le_mul_of_nonneg_left h64 (by positivity)
        _ = (128 * (R_sq : ℝ) ^ (2 : ℕ) * L_R ^ (2 : ℕ)) * Real.sqrt M := by ring
    have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by linarith only [hM2])
    have hsq_M : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (by linarith only [hM2])
    have hsqrt_le : Real.sqrt M ≤ 128 * (R_sq : ℝ) ^ (2 : ℕ) * L_R ^ (2 : ℕ) := by nlinarith only [h1, hsq_M, hsqrt_pos]
    have hM_sq := pow_le_pow_left₀ hsqrt_pos.le hsqrt_le 2
    rw [Real.sq_sqrt (by linarith only [hM2])] at hM_sq
    have h16k_le : (16384 : ℝ) ≤ (R_sq : ℝ) ^ (3 : ℕ) := by
      have h1 : (16384 : ℝ) ≤ (R_sq : ℝ) := by
        have hsum := Real.sum_le_exp_of_nonneg (by linarith only [hL_ge3] : 0 ≤ L) 2
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        have h16k_L : (16384 : ℝ) ≤ L := by
          have h2 := Real.add_one_le_exp ((10 : ℝ) ^ 40)
          have hnum : (16384 : ℝ) ≤ (10 : ℝ) ^ 40 + 1 := by norm_num
          linarith only [h2, hnum, hL_ge_exp40]
        rw [Real.exp_log hRsq_pos] at hsum; linarith only [hsum, h16k_L]
      have hsq : (R_sq : ℝ) ≤ (R_sq : ℝ) ^ (2 : ℕ) := by nlinarith only [hRsq_ge2]
      nlinarith only [h1, hsq, hRsq_ge2]
    calc H ≤ M := le_max_right 2 H
      _ ≤ (128 * (R_sq : ℝ) ^ (2 : ℕ) * L_R ^ (2 : ℕ)) ^ 2 := hM_sq
      _ = 16384 * (R_sq : ℝ) ^ (4 : ℕ) * L_R ^ (4 : ℕ) := by ring
      _ ≤ (R_sq : ℝ) ^ (3 : ℕ) * (R_sq : ℝ) ^ (4 : ℕ) * L_R ^ (4 : ℕ) := by gcongr
      _ = (R_sq : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) := by ring
  -- Bound `(log (max 2 H + 2))^3 ≤ exp(12 * E_sub) * L_R^(1/2)`!
  have hlogM_cube_le : (Real.log (max 2 H + 2)) ^ (3 : ℕ) ≤ Real.exp (12 * E_sub) * L_R ^ ((1 : ℝ) / 2) := by
    have hmax_le : max 2 H + 2 ≤ (R_sq : ℝ) ^ (8 : ℕ) * L_R ^ (4 : ℕ) := by
      have h1 : max 2 H ≤ (R_sq : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) := by
        refine max_le ?_ hH_upper
        have hR7 : (2 : ℝ) ≤ (R_sq : ℝ) ^ (7 : ℕ) := le_trans hRsq_ge2 (le_self_pow₀ (by linarith only [hRsq_ge2]) (by omega))
        have hL4 : (1 : ℝ) ≤ L_R ^ (4 : ℕ) := one_le_pow₀ hLR_ge1
        nlinarith only [hR7, hL4]
      have h2 : (2 : ℝ) ≤ (R_sq : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) := by
        have hR7 : (2 : ℝ) ≤ (R_sq : ℝ) ^ (7 : ℕ) := le_trans hRsq_ge2 (le_self_pow₀ (by linarith only [hRsq_ge2]) (by omega))
        have hL4 : (1 : ℝ) ≤ L_R ^ (4 : ℕ) := one_le_pow₀ hLR_ge1
        nlinarith only [hR7, hL4]
      have hR8 : 2 * (R_sq : ℝ) ^ (7 : ℕ) ≤ (R_sq : ℝ) ^ (8 : ℕ) := by
        have hp7 : (0 : ℝ) < (R_sq : ℝ) ^ (7 : ℕ) := pow_pos hRsq_pos 7
        have hpow8 : (R_sq : ℝ) ^ (8 : ℕ) = (R_sq : ℝ) * (R_sq : ℝ) ^ (7 : ℕ) := by ring
        nlinarith only [hRsq_ge2, hp7, hpow8]
      calc max 2 H + 2 ≤ 2 * ((R_sq : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ)) := by linarith only [h1, h2]
        _ = (2 * (R_sq : ℝ) ^ (7 : ℕ)) * L_R ^ (4 : ℕ) := by ring
        _ ≤ (R_sq : ℝ) ^ (8 : ℕ) * L_R ^ (4 : ℕ) := mul_le_mul_of_nonneg_right hR8 (by positivity)
    have hlog_le : Real.log (max 2 H + 2) ≤ 24 * L * L_R ^ ((1 : ℝ) / 6) := by
      have h2 : (2 : ℝ) ≤ max 2 H := le_max_left 2 H
      have h1 := Real.log_le_log (by linarith only [h2]) hmax_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      have hlogLR : Real.log L_R ≤ 4 * L_R ^ ((1 : ℝ) / 6) :=
        le_trans (Real.log_le_log (by linarith only [hLR_ge1]) (by linarith : L_R ≤ L_R + 2))
          (log_le_four_rpow_sixth_m116 hLR_ge1)
      have hLR6 : (1 : ℝ) ≤ L_R ^ ((1 : ℝ) / 6) := Real.one_le_rpow hLR_ge1 (by norm_num)
      have h8L : 8 * L ≤ 8 * L * L_R ^ ((1 : ℝ) / 6) := by nlinarith only [hL_pos, hLR6]
      have h16 : 4 * Real.log L_R ≤ 16 * L * L_R ^ ((1 : ℝ) / 6) := by
        have h1' : 4 * Real.log L_R ≤ 16 * L_R ^ ((1 : ℝ) / 6) := by linarith only [hlogLR]
        have hLR6_nn : 0 ≤ L_R ^ ((1 : ℝ) / 6) := by positivity
        nlinarith only [h1', hL_ge3, hLR6_nn]
      linarith only [h1, h8L, h16]
    have hlog_nn : 0 ≤ Real.log (max 2 H + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) H])
    have hcube := pow_le_pow_left₀ hlog_nn hlog_le 3
    rw [mul_pow, ← Real.rpow_natCast (L_R ^ ((1 : ℝ) / 6)) 3, ← Real.rpow_mul (by linarith only [hLR_ge1]),
        show ((1 : ℝ) / 6) * ((3 : ℕ) : ℝ) = 1 / 2 by norm_num] at hcube
    have h24L3 : (24 * L) ^ (3 : ℕ) ≤ Real.exp (12 * E_sub) := by
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Real.log_mul (by norm_num) hL_pos.ne']
      push_cast; rw [← hL2_eq]
      have hL2_le_E : L2 ≤ E_sub := by
        have hsq : L2 ≤ Real.sqrt L := by rw [hL2_eq]; exact log_le_sqrt_self_m116 hL_pos
        have h1 : L2 * L2 ≤ L := by
          have h := mul_le_mul hsq hsq (by linarith only [hL2_gt1]) (Real.sqrt_nonneg L)
          rwa [Real.mul_self_sqrt hL_pos.le] at h
        have h2 : L2 ≤ L / L2 := (le_div_iff₀ (by linarith only [hL2_gt1])).mpr h1
        have h3 : L / L2 ≤ E_sub := by
          have := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
          linarith only [this, show L / L2 * L3 = E_sub by dsimp only [E_sub]; ring]
        exact le_trans h2 h3
      have hlog24 : Real.log 24 ≤ 4 := by
        have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        have h4 : (24 : ℝ) ≤ Real.exp 4 := by
          calc (24 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he27 4
            _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
        have := Real.log_le_log (by norm_num) h4; rwa [Real.log_exp] at this
      linarith only [hlog24, hL2_le_E, hL2_ge]
    exact le_trans hcube (mul_le_mul_of_nonneg_right h24L3 (by positivity))
  -- Archimedean gap bounds for `a` and `b`!
  have hgap_ab : H - Real.log (a : ℝ) ≤ (R_sq : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) ∧
      H - Real.log (b : ℝ) ≤ (R_sq : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) := by
    have hR100_16 : (R_sq : ℝ) ^ (ε / 100) ≤ (R_sq : ℝ) ^ (ε / 16) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hRsq_ge2]) (by linarith only [hε_pos])
    have hgap_of_le : ∀ {u v : ℕ}, 1 ≤ u → 1 ≤ v → u ≤ v → u.Coprime v → u + v = c_nat →
        sqfullRad (v * c_nat) ≤ R_sq → rad (v * c_nat) ≤ R →
        H - Real.log (u : ℝ) ≤ (R_sq : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) ∧
        H - Real.log (v : ℝ) ≤ (R_sq : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) := by
      intro u v hu hv huv hcop_uv huvc hsq_vc hrad_vc
      have h1 := c_exp_arch_gap_squarefull_subpoly hu hv huv hcop_uv huvc hL_ge3 hsq_vc hrad_vc hR_le_c3
      have hLR_pow : L_R ^ (2 : ℕ) * L_R ^ ((1 : ℝ) / 2) = L_R ^ ((5 : ℝ) / 2) := by
        rw [← Real.rpow_natCast L_R 2, ← Real.rpow_add (by linarith only [hLR_ge1])]; norm_num
      have h2 : H - Real.log (u : ℝ) ≤ Real.exp (5122 * E_sub) * L_R ^ ((5 : ℝ) / 2) := by
        calc H - Real.log (u : ℝ)
            ≤ Real.exp (5110 * E_sub) * L_R ^ (2 : ℕ) * (Real.log (max 2 H + 2)) ^ (3 : ℕ) := h1
          _ ≤ Real.exp (5110 * E_sub) * L_R ^ (2 : ℕ) * (Real.exp (12 * E_sub) * L_R ^ ((1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hlogM_cube_le (by positivity)
          _ = (Real.exp (5110 * E_sub) * Real.exp (12 * E_sub)) * (L_R ^ (2 : ℕ) * L_R ^ ((1 : ℝ) / 2)) := by ring
          _ = Real.exp (5122 * E_sub) * L_R ^ ((5 : ℝ) / 2) := by rw [← Real.exp_add, hLR_pow]; congr 2; ring
      have h3 : Real.exp (5122 * E_sub) ≤ (R_sq : ℝ) ^ (ε / 16) :=
        le_trans (Real.exp_le_exp.mpr (by linarith only [hE_pos])) (le_trans hexp_le_R100 hR100_16)
      have h4 : H - Real.log (u : ℝ) ≤ (R_sq : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) :=
        le_trans h2 (mul_le_mul_of_nonneg_right h3 (by positivity))
      have hu_le_v : Real.log (u : ℝ) ≤ Real.log (v : ℝ) := Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast huv)
      exact ⟨h4, by linarith only [h4, hu_le_v]⟩
    rcases le_total a b with hab | hba
    · have hsq_bc : sqfullRad (b * c_nat) ≤ R_sq := by
        have h1 := sqfullRad_le_mul_of_coprime (Nat.mul_pos hb hc1) ha (Nat.Coprime.mul_left hcop.symm hcop_ac.symm)
        rwa [show b * c_nat * a = a * b * c_nat by ring] at h1
      exact hgap_of_le ha hb hab hcop habc hsq_bc
        (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
          (Nat.primeFactors_mono ⟨a, by ring⟩ (Nat.mul_pos (Nat.mul_pos ha hb) hc1).ne')))
    · have hsq_ac : sqfullRad (a * c_nat) ≤ R_sq := by
        have h1 := sqfullRad_le_mul_of_coprime (Nat.mul_pos ha hc1) hb (Nat.Coprime.mul_left hcop hcop_bc.symm)
        rwa [show a * c_nat * b = a * b * c_nat by ring] at h1
      have h := hgap_of_le hb ha hba hcop.symm (by omega) hsq_ac
        (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
          (Nat.primeFactors_mono ⟨b, by ring⟩ (Nat.mul_pos (Nat.mul_pos ha hb) hc1).ne')))
      exact ⟨h.2, h.1⟩
  have hgap_a' : H - Real.log (a : ℝ) ≤ (R_sq : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) := hgap_ab.1
  have hgap_b' : H - Real.log (b : ℝ) ≤ (R_sq : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) := hgap_ab.2
  have hgap_c' : H - Real.log (c_nat : ℝ) ≤ (R_sq : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2) := by rw [sub_self]; positivity
  -- Smooth + squarefree part bound: `≤ R_sq^(ε/4) * L_R^(5/2)`!
  have hεL_ge : 1000 * L ^ ((3 : ℝ) / 4) ≤ ε * L := by
    have hL2_le : L2 ≤ 4 * L ^ ((1 : ℝ) / 4) := by rw [hL2_eq]; exact log_le_four_rpow_quarter_m116 hL_pos
    have hpow_split : L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) = L := by rw [← Real.rpow_add hL_pos]; norm_num
    have h1 : 1000000 * L ^ ((3 : ℝ) / 4) ≤ (4000000 / L2) * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hL2_ge] : 0 < L2)]
      calc 1000000 * L ^ ((3 : ℝ) / 4) * L2
          ≤ 1000000 * L ^ ((3 : ℝ) / 4) * (4 * L ^ ((1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hL2_le (by positivity)
        _ = 4000000 * (L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4)) := by ring
        _ = 4000000 * L := by rw [hpow_split]
    have h2 : (4000000 / L2) * L ≤ ε * L := mul_le_mul_of_nonneg_right hε_ge_4M hL_pos.le
    have hnn : 0 ≤ L ^ ((3 : ℝ) / 4) := by positivity
    linarith only [h1, h2, hnn]
  have hsmooth : ∑ q ∈ (a * b * c_nat).primeFactors.filter (fun q : ℕ =>
        (a * b * c_nat).factorization q = 1 ∨ (q : ℝ) ≤ (R_sq : ℝ) ^ (ε / 8)),
      ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ) ≤ (R_sq : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) := by
    set S_tot := (a * b * c_nat).primeFactors.filter (fun q : ℕ =>
      (a * b * c_nat).factorization q = 1 ∨ (q : ℝ) ≤ (R_sq : ℝ) ^ (ε / 8))
    set S_sf := sfPrimes (a * b * c_nat)
    set S_sq_sm := (sqfullPrimes (a * b * c_nat)).filter (fun q : ℕ => (q : ℝ) ≤ (R_sq : ℝ) ^ (ε / 8))
    have hsub_u : S_tot ⊆ S_sf ∪ S_sq_sm := fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hqpf, h1 | hle⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqpf, h1⟩)
      · by_cases hv1 : (a * b * c_nat).factorization q = 1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqpf, hv1⟩)
        · have hge1 : 1 ≤ (a * b * c_nat).factorization q :=
            Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hqpf)
              (Nat.mul_pos (Nat.mul_pos ha hb) hc1).ne' (Nat.dvd_of_mem_primeFactors hqpf)
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqpf, by omega⟩, hle⟩)
    have hdisj : Disjoint S_sf S_sq_sm := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have hv1 : (a * b * c_nat).factorization q = 1 := (Finset.mem_filter.mp h1).2
      have hv2 : 2 ≤ (a * b * c_nat).factorization q := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      omega
    have hsf_le : ∑ q ∈ S_sf, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ) ≤ L_R := by
      have h1 : ∑ q ∈ S_sf, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ) = ∑ q ∈ S_sf, Real.log (q : ℝ) :=
        Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2, Nat.cast_one, one_mul]
      rw [h1]
      have hlp := Real.log_prod (s := S_sf) (f := fun p : ℕ => (p : ℝ)) (fun p hp =>
        (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne')
      rw [← hlp]
      have hprod_le : ∏ p ∈ S_sf, p ≤ R := sfPart_le_rad (a * b * c_nat)
      exact Real.log_le_log (Finset.prod_pos fun p hp =>
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
        (by rw [← Nat.cast_prod]; exact_mod_cast (by omega : ∏ p ∈ S_sf, p ≤ R + 2))
    have hsq_sm_le : ∑ q ∈ S_sq_sm, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ) ≤
        (R_sq : ℝ) ^ (ε / 100) * (R_sq : ℝ) ^ (ε / 8) * L_R ^ ((5 : ℝ) / 2) := by
      have h1 := c_exp_smooth_part_squarefull_subpoly ha hb hcop habc hL_ge3 le_rfl (show (0 : ℝ) ≤ (R_sq : ℝ) ^ (ε / 8) by positivity)
      have hLR_pow : L_R ^ (2 : ℕ) * L_R ^ ((1 : ℝ) / 2) = L_R ^ ((5 : ℝ) / 2) := by
        rw [← Real.rpow_natCast L_R 2, ← Real.rpow_add (by linarith only [hLR_ge1])]; norm_num
      calc ∑ q ∈ S_sq_sm, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)
          ≤ Real.exp (5120 * E_sub) * (R_sq : ℝ) ^ (ε / 8) * L_R ^ (2 : ℕ) * (Real.log (max 2 H + 2)) ^ (3 : ℕ) := h1
        _ ≤ Real.exp (5120 * E_sub) * (R_sq : ℝ) ^ (ε / 8) * L_R ^ (2 : ℕ) * (Real.exp (12 * E_sub) * L_R ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hlogM_cube_le (by positivity)
        _ = (Real.exp (5120 * E_sub) * Real.exp (12 * E_sub)) * (R_sq : ℝ) ^ (ε / 8) * (L_R ^ (2 : ℕ) * L_R ^ ((1 : ℝ) / 2)) := by ring
        _ = Real.exp (5132 * E_sub) * (R_sq : ℝ) ^ (ε / 8) * L_R ^ ((5 : ℝ) / 2) := by rw [← Real.exp_add, hLR_pow]; congr 3; ring
        _ ≤ (R_sq : ℝ) ^ (ε / 100) * (R_sq : ℝ) ^ (ε / 8) * L_R ^ ((5 : ℝ) / 2) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
            exact le_trans (Real.exp_le_exp.mpr (by linarith only [hE_pos])) hexp_le_R100
    have hsum_u : ∑ q ∈ S_tot, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ) ≤
        (∑ q ∈ S_sf, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ S_sq_sm, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) := by
      rw [← Finset.sum_union hdisj]
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun q hq _ => ?_
      have hqp : q.Prime := by
        rcases Finset.mem_union.mp hq with h | h
        · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
        · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hqp.one_lt.le))
    have h2_le_R : (2 : ℝ) ≤ (R_sq : ℝ) ^ (ε / 16) := by
      rw [Real.rpow_def_of_pos hRsq_pos]
      have h1 : (2 : ℝ) ≤ (1 / 16) * (ε * L) := by
        have hL34 : (1 : ℝ) ≤ L ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith only [hL_ge3]) (by norm_num)
        linarith only [hεL_ge, hL34]
      exact le_trans (by linarith only [h1, show L * (ε / 16) = (1 / 16) * (ε * L) by ring]) (Real.add_one_le_exp _)
    have hLR_le_52 : L_R ≤ L_R ^ ((5 : ℝ) / 2) := by
      conv_lhs => rw [← Real.rpow_one L_R]
      exact Real.rpow_le_rpow_of_exponent_le hLR_ge1 (by norm_num)
    have hcomb : 1 + (R_sq : ℝ) ^ (ε / 100) * (R_sq : ℝ) ^ (ε / 8) ≤ (R_sq : ℝ) ^ (ε / 4) := by
      have h1 : (R_sq : ℝ) ^ (ε / 100) * (R_sq : ℝ) ^ (ε / 8) = (R_sq : ℝ) ^ (27 * ε / 200) := by
        rw [← Real.rpow_add hRsq_pos]; congr 1; ring
      have hge1 : (1 : ℝ) ≤ (R_sq : ℝ) ^ (27 * ε / 200) := Real.one_le_rpow (by linarith only [hRsq_ge2]) (by positivity)
      have h2 : (R_sq : ℝ) ^ (ε / 16) * (R_sq : ℝ) ^ (27 * ε / 200) ≤ (R_sq : ℝ) ^ (ε / 4) := by
        rw [← Real.rpow_add hRsq_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hRsq_ge2]) (by linarith only [hε_pos])
      calc 1 + (R_sq : ℝ) ^ (ε / 100) * (R_sq : ℝ) ^ (ε / 8)
          = 1 + (R_sq : ℝ) ^ (27 * ε / 200) := by rw [h1]
        _ ≤ 2 * (R_sq : ℝ) ^ (27 * ε / 200) := by linarith only [hge1]
        _ ≤ (R_sq : ℝ) ^ (ε / 16) * (R_sq : ℝ) ^ (27 * ε / 200) := mul_le_mul_of_nonneg_right h2_le_R (by positivity)
        _ ≤ (R_sq : ℝ) ^ (ε / 4) := h2
    calc ∑ q ∈ S_tot, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)
        ≤ L_R + (R_sq : ℝ) ^ (ε / 100) * (R_sq : ℝ) ^ (ε / 8) * L_R ^ ((5 : ℝ) / 2) := by linarith only [hsum_u, hsf_le, hsq_sm_le]
      _ ≤ (1 + (R_sq : ℝ) ^ (ε / 100) * (R_sq : ℝ) ^ (ε / 8)) * L_R ^ ((5 : ℝ) / 2) := by linarith only [hLR_le_52]
      _ ≤ (R_sq : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) := mul_le_mul_of_nonneg_right hcomb (by positivity)
  -- Large squarefull primes `P_big` and weighted pigeonhole!
  set P_big : Finset ℕ := (sqfullPrimes (a * b * c_nat)).filter (fun q : ℕ => (R_sq : ℝ) ^ (ε / 8) < (q : ℝ))
  let γ_fn : ℕ → ℝ := fun q => (((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) / H
  have hsum_Pbig_ge : (5 : ℝ) / 2 ≤ ∑ q ∈ P_big, γ_fn q := by
    have hlog_abc : Real.log ((a * b * c_nat : ℕ) : ℝ) = Real.log (a : ℝ) + Real.log (b : ℝ) + Real.log (c_nat : ℝ) := by
      push_cast
      rw [Real.log_mul (mul_pos (by exact_mod_cast ha) (by exact_mod_cast hb)).ne' (by exact_mod_cast hc1 : (0 : ℝ) < (c_nat : ℝ)).ne',
          Real.log_mul (by exact_mod_cast ha : (0 : ℝ) < (a : ℝ)).ne' (by exact_mod_cast hb : (0 : ℝ) < (b : ℝ)).ne']
    have hsum_all : Real.log ((a * b * c_nat : ℕ) : ℝ) =
        (∑ q ∈ (a * b * c_nat).primeFactors.filter (fun q : ℕ =>
            (a * b * c_nat).factorization q = 1 ∨ (q : ℝ) ≤ (R_sq : ℝ) ^ (ε / 8)),
          ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ P_big, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) := by
      rw [log_eq_sum_factorization_mul_log (Nat.mul_pos (Nat.mul_pos ha hb) hc1)]
      have hnot : P_big = (a * b * c_nat).primeFactors.filter (fun q : ℕ =>
          ¬ ((a * b * c_nat).factorization q = 1 ∨ (q : ℝ) ≤ (R_sq : ℝ) ^ (ε / 8))) := by
        ext q; simp only [P_big, sqfullPrimes, Finset.mem_filter, not_or, not_le]
        constructor
        · rintro ⟨⟨hq, h2⟩, hgt⟩; exact ⟨hq, by omega, hgt⟩
        · rintro ⟨hq, hne1, hgt⟩
          have hge1 : 1 ≤ (a * b * c_nat).factorization q :=
            Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hq)
              (Nat.mul_pos (Nat.mul_pos ha hb) hc1).ne' (Nat.dvd_of_mem_primeFactors hq)
          exact ⟨⟨hq, by omega⟩, hgt⟩
      rw [hnot, Finset.sum_filter_add_sum_filter_not]
    have herr : 2 * ((R_sq : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2)) + (R_sq : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2) ≤ (1 / 2) * H := by
      have h1 : (R_sq : ℝ) ^ (ε / 16) ≤ (R_sq : ℝ) ^ (ε / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hRsq_ge2]) (by linarith only [hε_pos])
      have h6_le : (6 : ℝ) ≤ (R_sq : ℝ) ^ (3 * ε / 4) := by
        rw [Real.rpow_def_of_pos hRsq_pos]
        have h34 : (6 : ℝ) ≤ (3 / 4) * (ε * L) := by
          have hL34 : (1 : ℝ) ≤ L ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith only [hL_ge3]) (by norm_num)
          linarith only [hεL_ge, hL34]
        exact le_trans (by linarith only [h34, show L * (3 * ε / 4) = (3 / 4) * (ε * L) by ring]) (Real.add_one_le_exp _)
      have hpow : (R_sq : ℝ) ^ (3 * ε / 4) * (R_sq : ℝ) ^ (ε / 4) = (R_sq : ℝ) ^ ε := by
        rw [← Real.rpow_add hRsq_pos]; congr 1; ring
      have hLR52 : L_R ^ ((5 : ℝ) / 2) ≤ L_R ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast L_R 3]
        exact Real.rpow_le_rpow_of_exponent_le hLR_ge1 (by norm_num)
      calc 2 * ((R_sq : ℝ) ^ (ε / 16) * L_R ^ ((5 : ℝ) / 2)) + (R_sq : ℝ) ^ (ε / 4) * L_R ^ ((5 : ℝ) / 2)
          ≤ (1 / 2) * (6 * (R_sq : ℝ) ^ (ε / 4)) * L_R ^ ((5 : ℝ) / 2) := by
              nlinarith only [h1, Real.rpow_pos_of_pos (by linarith only [hLR_ge1] : 0 < L_R) ((5 : ℝ) / 2)]
        _ ≤ (1 / 2) * ((R_sq : ℝ) ^ (3 * ε / 4) * (R_sq : ℝ) ^ (ε / 4)) * L_R ^ (3 : ℕ) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6_le (by positivity)) (by norm_num))
                hLR52 (by positivity) (by positivity)
        _ = (1 / 2) * ((R_sq : ℝ) ^ ε * L_R ^ (3 : ℕ)) := by rw [hpow]; ring
        _ ≤ (1 / 2) * H := by linarith only [hH_big_full]
    have hsum_H : ((5 : ℝ) / 2) * H ≤ ∑ q ∈ P_big, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ) := by
      linarith only [hlog_abc, hsum_all, hgap_a', hgap_b', hsmooth, herr]
    have hdiv : ∑ q ∈ P_big, γ_fn q = (∑ q ∈ P_big, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) / H := by
      dsimp only [γ_fn]; rw [Finset.sum_div]
    rw [hdiv, le_div_iff₀ hH_pos]; exact hsum_H
  have hex_weighted : ∃ p ∈ P_big, Real.log (p : ℝ) / L ≤ (2 / 5) * γ_fn p := by
    by_contra hnone; push Not at hnone
    have hsum_x_le : ∑ q ∈ P_big, (Real.log (q : ℝ) / L) ≤ 1 := by
      rw [← Finset.sum_div, div_le_one hL_pos]
      have hpos_q : ∀ q ∈ P_big, (q : ℝ) ≠ 0 := fun q hq =>
        (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).pos).ne'
      have hlp := Real.log_prod (s := P_big) (f := fun q : ℕ => (q : ℝ)) hpos_q
      rw [← hlp]
      have hprod_le : ∏ q ∈ P_big, q ≤ R_sq :=
        Nat.le_of_dvd (sqfullRad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
      exact Real.log_le_log (Finset.prod_pos fun q hq =>
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).pos)
        (by rw [← Nat.cast_prod]; exact_mod_cast hprod_le)
    have hPbig_ne : P_big.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum_Pbig_ge; linarith only [hsum_Pbig_ge]
    have hstrict : ∑ q ∈ P_big, ((2 / 5) * γ_fn q) < ∑ q ∈ P_big, (Real.log (q : ℝ) / L) :=
      Finset.sum_lt_sum_of_nonempty hPbig_ne hnone
    rw [← Finset.mul_sum] at hstrict
    linarith only [hsum_Pbig_ge, hstrict, hsum_x_le]
  obtain ⟨p, hp_big_mem, hp_wt⟩ := hex_weighted
  have hp_sq_abc : p ∈ sqfullPrimes (a * b * c_nat) := (Finset.mem_filter.mp hp_big_mem).1
  have hp_pf : p ∈ (a * b * c_nat).primeFactors := (Finset.mem_filter.mp hp_sq_abc).1
  have hp_v2 : 2 ≤ (a * b * c_nat).factorization p := (Finset.mem_filter.mp hp_sq_abc).2
  have hp_big : (R_sq : ℝ) ^ (ε / 8) < (p : ℝ) := (Finset.mem_filter.mp hp_big_mem).2
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  set γ_p : ℝ := γ_fn p
  have hγp_le1 : γ_p ≤ 1 := by
    dsimp only [γ_p, γ_fn]; rw [div_le_one hH_pos]
    have hpdvd : p ∣ a * b * c_nat := Nat.dvd_of_mem_primeFactors hp_pf
    rcases hp_pr.dvd_mul.mp hpdvd with hab_d | hc_d
    · rcases hp_pr.dvd_mul.mp hab_d with ha_d | hb_d
      · have hnb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd ha_d h)
        have hnc : ¬ p ∣ c_nat := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd ha_d h)
        have heq : (a * b * c_nat).factorization p = a.factorization p := by
          rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
          simp [Nat.factorization_eq_zero_of_not_dvd hnb, Nat.factorization_eq_zero_of_not_dvd hnc]
        rw [heq]
        have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp_pr.pos) _)
          (by exact_mod_cast Nat.le_of_dvd ha (Nat.ordProj_dvd a p) : (p : ℝ) ^ a.factorization p ≤ (a : ℝ))
        rw [Real.log_pow] at h1
        exact le_trans h1 (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (by omega : a ≤ c_nat)))
      · have hna : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd h hb_d)
        have hnc : ¬ p ∣ c_nat := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hb_d h)
        have heq : (a * b * c_nat).factorization p = b.factorization p := by
          rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
          simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnc]
        rw [heq]
        have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp_pr.pos) _)
          (by exact_mod_cast Nat.le_of_dvd hb (Nat.ordProj_dvd b p) : (p : ℝ) ^ b.factorization p ≤ (b : ℝ))
        rw [Real.log_pow] at h1
        exact le_trans h1 (Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c_nat)))
    · have hna : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hc_d)
      have hnb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hc_d)
      have heq : (a * b * c_nat).factorization p = c_nat.factorization p := by
        rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnb]
      rw [heq]
      have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp_pr.pos) _)
        (by exact_mod_cast Nat.le_of_dvd hc1 (Nat.ordProj_dvd c_nat p) : (p : ℝ) ^ c_nat.factorization p ≤ (c_nat : ℝ))
      rwa [Real.log_pow] at h1
  have hγp_ge : (5 / 16) * ε ≤ γ_p := by
    have hlogp_ge : (ε / 8) * L ≤ Real.log (p : ℝ) := by
      have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hRsq_pos _) hp_big
      rw [Real.log_rpow hRsq_pos] at h1; exact h1.le
    have h1 : ε / 8 ≤ Real.log (p : ℝ) / L := (le_div_iff₀ hL_pos).mpr hlogp_ge
    linarith only [le_trans h1 hp_wt]
  have hγp_pos : 0 < γ_p := lt_of_lt_of_le (by positivity) hγp_ge
  -- Verify the 10 threshold inequalities on `R_sq`!
  set τ : ℝ := min (1 / 2) (ε / (2 * γ_p))
  have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
  have hτ_ge_eps2 : ε / 2 ≤ τ := le_min (by linarith only [hε_le])
    (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith only [hγp_le1, hε_pos])
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by positivity) hτ_ge_eps2
  set δ : ℝ := (τ / 5) * γ_p
  set k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / ε⌉₊ + 1))
  set K_step : ℕ := ⌈40 * (k_sc : ℝ) / τ⌉₊
  set η : ℝ := τ / 80
  set M_bud : ℝ := (τ * γ_p) / 200
  set m_blk : ℕ := 128 * K_step
  set r : ℕ := k_sc * m_blk
  set N_buck : ℕ := 2 ^ k_sc * m_blk
  set M_fejer : ℕ := 32 * N_buck ^ 2
  set B_const : ℕ := max 1 (⌈64 / (ε * M_bud)⌉₊ + 1)
  set C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
  set C_eX : ℝ := 32 * (K_step : ℝ) / (ε * γ_p)
  set C_pig : ℝ := 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 10
  set C_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX)
  have hn_sc_gt1 : 1 < ⌈256 / ε⌉₊ + 1 := by
    have h1 : 1 ≤ ⌈256 / ε⌉₊ := by
      have : (1 : ℝ) ≤ 256 / ε := (one_le_div hε_pos).mpr (by linarith only [hε_le])
      exact_mod_cast le_trans this (Nat.le_ceil _)
    omega
  have hk_eq_clog : k_sc = Nat.clog 2 (⌈256 / ε⌉₊ + 1) :=
    max_eq_right (Nat.clog_pos (by norm_num) hn_sc_gt1)
  have hk_pos : 1 ≤ k_sc := le_max_left _ _
  have h2_pred_lt : (2 : ℝ) ^ (k_sc - 1) < L2 := by
    have hnat : 2 ^ (k_sc - 1) < ⌈256 / ε⌉₊ + 1 := by
      rw [hk_eq_clog]; exact Nat.pow_pred_clog_lt_self 2 hn_sc_gt1
    have hr1 : (2 : ℝ) ^ (k_sc - 1) < (⌈256 / ε⌉₊ : ℝ) + 1 := by exact_mod_cast hnat
    have hceil : (⌈256 / ε⌉₊ : ℝ) ≤ 256 / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h256 : 256 / ε + 2 ≤ L2 := by
      have h1 : 256 / ε = 256 * (1 / ε) := by ring
      linarith only [h1, hinv_eps_4M, hL2_ge]
    linarith only [hr1, hceil, h256]
  have hk_le_2L3 : (k_sc : ℝ) ≤ 2 * L3 := by
    have hlog := Real.log_lt_log (by positivity) h2_pred_lt
    rw [Real.log_pow, ← hL3_eq] at hlog
    have hlog2 : (69 : ℝ) / 100 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hsub : ((k_sc - 1 : ℕ) : ℝ) = (k_sc : ℝ) - 1 := by rw [Nat.cast_sub hk_pos, Nat.cast_one]
    rw [hsub] at hlog
    have h1k : (1 : ℝ) ≤ (k_sc : ℝ) := by exact_mod_cast hk_pos
    have h1 : ((k_sc : ℝ) - 1) * (69 / 100) ≤ L3 :=
      le_trans (mul_le_mul_of_nonneg_left hlog2 (by linarith only [h1k])) hlog.le
    linarith only [h1, hL3_ge2]
  have h2k_le_2L2 : (2 : ℝ) ^ k_sc ≤ 2 * L2 := by
    have hpow_eq : (2 : ℝ) ^ k_sc = 2 * (2 : ℝ) ^ (k_sc - 1) := by
      conv_lhs => rw [show k_sc = (k_sc - 1) + 1 by omega]
      rw [pow_succ]; ring
    linarith only [hpow_eq, h2_pred_lt]
  have hK_le : (K_step : ℝ) ≤ 82 * (k_sc : ℝ) / ε := by
    have h1 : (K_step : ℝ) ≤ 40 * (k_sc : ℝ) / τ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hk1 : (1 : ℝ) ≤ (k_sc : ℝ) := by exact_mod_cast hk_pos
    have h2 : (1 : ℝ) ≤ (k_sc : ℝ) / τ := (one_le_div hτ_pos).mpr (by linarith only [hτ_le_half, hk1])
    have h3 : 41 * (k_sc : ℝ) / τ ≤ 82 * (k_sc : ℝ) / ε := by
      rw [show 82 * (k_sc : ℝ) / ε = 41 * (k_sc : ℝ) / (ε / 2) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hτ_ge_eps2
    linarith only [h1, h2, h3, show 40 * (k_sc : ℝ) / τ + (k_sc : ℝ) / τ = 41 * (k_sc : ℝ) / τ by ring]
  have hmblk_le : (m_blk : ℝ) ≤ 11000 * (k_sc : ℝ) / ε := by
    dsimp only [m_blk]; push_cast
    have h1 := mul_le_mul_of_nonneg_left hK_le (by norm_num : (0 : ℝ) ≤ 128)
    have hnn : 0 ≤ (k_sc : ℝ) / ε := by positivity
    linarith only [h1, hnn, show 128 * (82 * (k_sc : ℝ) / ε) = 10496 * ((k_sc : ℝ) / ε) by ring,
      show 11000 * (k_sc : ℝ) / ε = 11000 * ((k_sc : ℝ) / ε) by ring]
  have hr_le : (r : ℝ) ≤ 44000 * L3 ^ (2 : ℕ) / ε := by
    have hr1 : (r : ℝ) ≤ (k_sc : ℝ) * (11000 * (k_sc : ℝ) / ε) := by
      dsimp only [r]; push_cast; exact mul_le_mul_of_nonneg_left hmblk_le (Nat.cast_nonneg _)
    have hksq : (k_sc : ℝ) ^ 2 ≤ 4 * L3 ^ (2 : ℕ) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_2L3 2
      linarith only [h, show (2 * L3) ^ 2 = 4 * L3 ^ (2 : ℕ) by ring]
    have hr2 : (k_sc : ℝ) * (11000 * (k_sc : ℝ) / ε) = 11000 * (k_sc : ℝ) ^ 2 / ε := by ring
    have hr3 : 11000 * (k_sc : ℝ) ^ 2 / ε ≤ 11000 * (4 * L3 ^ (2 : ℕ)) / ε :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hksq (by norm_num)) hε_pos.le
    linarith only [hr1, hr2, hr3, show 11000 * (4 * L3 ^ (2 : ℕ)) / ε = 44000 * L3 ^ (2 : ℕ) / ε by ring]
  have hCNK_le : C_NK ≤ 2 * L ^ ((1 : ℝ) / 10) := by
    have hbase_le : 16 * (r : ℝ) / η ≤ L2 ^ (4 : ℕ) := by
      have hη_ge : ε / 160 ≤ η := by dsimp only [η]; linarith only [hτ_ge_eps2]
      have h1 : 16 * (r : ℝ) / η ≤ 112640000 * L3 ^ (2 : ℕ) * (1 / ε) ^ 2 := by
        calc 16 * (r : ℝ) / η
            ≤ 16 * (44000 * L3 ^ (2 : ℕ) / ε) / (ε / 160) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hr_le (by norm_num)) (by positivity) hη_ge
          _ = 112640000 * L3 ^ (2 : ℕ) * (1 / ε) ^ 2 := by field_simp [hε_pos.ne']; ring
      have h2 : L3 ^ (2 : ℕ) ≤ L2 ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hL3_le_L2 2
      have h3 : (1 / ε) ^ 2 ≤ (L2 / 4000000) ^ 2 := pow_le_pow_left₀ (by positivity) hinv_eps_4M 2
      calc 16 * (r : ℝ) / η
          ≤ 112640000 * L3 ^ (2 : ℕ) * (1 / ε) ^ 2 := h1
        _ ≤ 112640000 * L2 ^ (2 : ℕ) * (L2 / 4000000) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h3 (by positivity) (by positivity)
        _ ≤ L2 ^ (4 : ℕ) := by
            have hnn : 0 ≤ L2 ^ (4 : ℕ) := by positivity
            linarith only [hnn, show 112640000 * L2 ^ (2 : ℕ) * (L2 / 4000000) ^ 2 = (112640000 / 16000000000000 : ℝ) * L2 ^ (4 : ℕ) by ring]
    have hbase_pos : 0 < 16 * (r : ℝ) / η := by
      have hr_p : (0 : ℝ) < (r : ℝ) := by
        have hK1 : 1 ≤ K_step := by
          have hk1 : (1 : ℝ) ≤ (k_sc : ℝ) := by exact_mod_cast hk_pos
          have h1 : (1 : ℝ) ≤ 40 * (k_sc : ℝ) / τ := by rw [le_div_iff₀ hτ_pos]; nlinarith only [hτ_le_half, hk1, hτ_pos]
          have h2 : (1 : ℝ) ≤ (K_step : ℝ) := le_trans h1 (Nat.le_ceil _)
          exact_mod_cast h2
        exact_mod_cast (by dsimp only [r, m_blk]; nlinarith only [hk_pos, hK1] : 1 ≤ r)
      dsimp only [η]; positivity
    have hlog_base : Real.log (16 * (r : ℝ) / η) ≤ 4 * L3 := by
      have h1 := Real.log_le_log hbase_pos hbase_le
      rw [Real.log_pow, Nat.cast_ofNat, ← hL3_eq] at h1; exact h1
    have hpow_le : (16 * (r : ℝ) / η) ^ r ≤ L ^ ((1 : ℝ) / 10) := by
      rw [← Real.log_le_log_iff (pow_pos hbase_pos r) (Real.rpow_pos_of_pos hL_pos _),
          Real.log_pow, Real.log_rpow hL_pos, ← hL2_eq]
      have hr_L2 : (r : ℝ) ≤ (11 / 1000) * (L2 / L3) := by
        calc (r : ℝ) ≤ 44000 * L3 ^ (2 : ℕ) / ε := hr_le
          _ = (11 / 1000) * (L2 / L3) := by
              dsimp only [ε]; field_simp [(by linarith only [hL2_ge] : L2 ≠ 0), (by linarith only [hL3_gt1] : L3 ≠ 0)]; ring
      calc (r : ℝ) * Real.log (16 * (r : ℝ) / η)
          ≤ ((11 / 1000) * (L2 / L3)) * (4 * L3) := by
            by_cases hln : 0 ≤ Real.log (16 * (r : ℝ) / η)
            · exact mul_le_mul hr_L2 hlog_base hln (by positivity)
            · push Not at hln
              exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) hln.le) (by positivity)
        _ = (44 / 1000) * L2 := by field_simp [(by linarith only [hL3_gt1] : L3 ≠ 0)]; ring
        _ ≤ (1 / 10) * L2 := by linarith only [hL2_ge]
    have hL10_ge1 : (1 : ℝ) ≤ L ^ ((1 : ℝ) / 10) := Real.one_le_rpow (by linarith only [hL_ge3]) (by norm_num)
    dsimp only [C_NK]; linarith only [hpow_le, hL10_ge1]
  have hL2_le_L10 : L2 ≤ L ^ ((1 : ℝ) / 10) := by
    have h2 : Real.log (L ^ ((1 : ℝ) / 20)) ≤ L ^ ((1 : ℝ) / 20) :=
      le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos _)) (by linarith)
    rw [Real.log_rpow hL_pos, ← hL2_eq] at h2
    have h20 : (20 : ℝ) ≤ L ^ ((1 : ℝ) / 20) := by
      have hL20 : (20 : ℝ) ^ 20 ≤ L := by
        have h3 : (20 : ℝ) ^ 20 ≤ Real.exp ((10 : ℝ) ^ 40) := by
          have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 40) 2
          simp [Finset.sum_range_succ, Nat.factorial] at hsum; norm_num at hsum ⊢; linarith only [hsum]
        exact le_trans h3 hL_ge_exp40
      have h4 := Real.rpow_le_rpow (by positivity) hL20 (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rw [← Real.rpow_natCast (20 : ℝ) 20, ← Real.rpow_mul (by norm_num),
          show ((20 : ℕ) : ℝ) * ((1 : ℝ) / 20) = 1 by norm_num, Real.rpow_one] at h4
      exact h4
    calc L2 ≤ 20 * L ^ ((1 : ℝ) / 20) := by linarith only [h2]
      _ ≤ L ^ ((1 : ℝ) / 20) * L ^ ((1 : ℝ) / 20) := mul_le_mul_of_nonneg_right h20 (by positivity)
      _ = L ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_add hL_pos]; norm_num
  have hMbud_ge : ε ^ 2 / 6400 ≤ M_bud := by dsimp only [M_bud]; nlinarith only [hτ_ge_eps2, hγp_ge, hε_pos]
  have hδ_ge : ε ^ 2 / 32 ≤ δ := by dsimp only [δ]; nlinarith only [hτ_ge_eps2, hγp_ge, hε_pos]
  have hL_pow_le_R : ∀ (c_exp : ℝ), 0 < c_exp → (1 : ℝ) / 100 ≤ c_exp →
      L ^ (30 : ℕ) ≤ (R_sq : ℝ) ^ (c_exp * ε) := fun c_exp _hc_pos hc_ge => by
    rw [← Real.log_le_log_iff (pow_pos hL_pos 30) (Real.rpow_pos_of_pos hRsq_pos _),
        Real.log_pow, Nat.cast_ofNat, ← hL2_eq, Real.log_rpow hRsq_pos]
    have hL34_ge : 30 * L2 ≤ (1 / 100) * (1000 * L ^ ((3 : ℝ) / 4)) := by
      have h1 : L2 ≤ L ^ ((1 : ℝ) / 10) := hL2_le_L10
      have h2 : L ^ ((1 : ℝ) / 10) * 3 ≤ L ^ ((3 : ℝ) / 4) := by
        have h3le : (3 : ℝ) ≤ L ^ ((13 : ℝ) / 20) := by
          have h10 : (3 : ℝ) ^ 2 ≤ L := by
            have hsum := Real.add_one_le_exp ((10 : ℝ) ^ 40)
            have hnum : (3 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 40 + 1 := by norm_num
            linarith only [hsum, hnum, hL_ge_exp40]
          have hroot := Real.rpow_le_rpow (by positivity) h10 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_natCast (3 : ℝ) 2, ← Real.rpow_mul (by norm_num),
              show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one] at hroot
          exact le_trans hroot (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num))
        have hmul := mul_le_mul_of_nonneg_left h3le (Real.rpow_nonneg hL_pos.le ((1 : ℝ) / 10))
        rw [← Real.rpow_add hL_pos, show (1 : ℝ) / 10 + 13 / 20 = 3 / 4 by norm_num] at hmul
        exact hmul
      linarith only [h1, h2]
    have h1 : (1 / 100) * (ε * L) ≤ c_exp * (ε * L) := mul_le_mul_of_nonneg_right hc_ge (by positivity)
    linarith only [hL34_ge, hεL_ge, h1, show L * (c_exp * ε) = c_exp * (ε * L) by ring]
  have h10_thresh :
      max (1000 / ε) (C_NK * 16 / (ε * M_bud)) ≤ L ∧
      30 / M_bud ≤ (R_sq : ℝ) ^ (ε / 12) ∧
      (16 / ε + 3) / M_bud ≤ (R_sq : ℝ) ^ (ε / 4) ∧
      (12 * C_NK * ((r : ℝ) + 2) + 2) * L / M_bud ≤ (R_sq : ℝ) ^ ε ∧
      (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ_p)) * L ≤ (R_sq : ℝ) ^ ε ∧
      (8 : ℝ) ≤ (R_sq : ℝ) ^ (ε ^ 2 / 16) ∧
      C_pig ≤ (R_sq : ℝ) ^ (ε / 30) ∧
      (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * L ≤ (R_sq : ℝ) ^ (ε / 6) ∧
      44 * C_fejer * L ^ 2 < (R_sq : ℝ) ^ (ε / 10) ∧
      H ≤ (R_sq : ℝ) ^ (7 : ℕ) * L_R ^ (4 : ℕ) := by
    have h10_40_le_L10 : (10 : ℝ) ^ 40 ≤ L ^ ((1 : ℝ) / 10) := le_trans hL2_ge hL2_le_L10
    have hL_ge_L2 : L2 ≤ L := le_trans hL2_le_L10 (le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num : (1 : ℝ) / 10 ≤ 1)) (by rw [Real.rpow_one]))
    have hinv_eps_L10 : 1 / ε ≤ L ^ ((1 : ℝ) / 10) := le_trans hinv_eps_le hL2_le_L10
    have hinv_Mbud : 1 / M_bud ≤ L := by
      have h1 : 1 / M_bud ≤ 6400 * (1 / ε) ^ 2 := by
        rw [div_le_iff₀ (by dsimp only [M_bud]; positivity)]
        have h2 : 6400 * (1 / ε) ^ 2 * (ε ^ 2 / 6400) = 1 := by field_simp [hε_pos.ne']
        have h3 := mul_le_mul_of_nonneg_left hMbud_ge (show (0 : ℝ) ≤ 6400 * (1 / ε) ^ 2 by positivity)
        linarith only [h2, h3]
      calc 1 / M_bud ≤ 6400 * (1 / ε) ^ 2 := h1
        _ ≤ L ^ ((1 : ℝ) / 10) * (L ^ ((1 : ℝ) / 10)) ^ 2 :=
            mul_le_mul (by linarith only [h10_40_le_L10]) (pow_le_pow_left₀ (by positivity) hinv_eps_L10 2) (by positivity) (by positivity)
        _ = L ^ ((3 : ℝ) / 10) := by
            rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 2, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
        _ = L := Real.rpow_one L
    have hK_L : (K_step : ℝ) ≤ L := by
      calc (K_step : ℝ) ≤ 82 * (k_sc : ℝ) / ε := hK_le
        _ ≤ 164 * L3 * (1 / ε) := by
            have := mul_le_mul_of_nonneg_left hk_le_2L3 (by norm_num : (0 : ℝ) ≤ 82)
            have h2 := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 1 / ε by positivity)
            linarith only [h2, show 82 * (k_sc : ℝ) / ε = 82 * (k_sc : ℝ) * (1 / ε) by ring,
              show 82 * (2 * L3) * (1 / ε) = 164 * L3 * (1 / ε) by ring]
        _ ≤ L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) :=
            mul_le_mul (mul_le_mul (by linarith only [h10_40_le_L10]) (le_trans hL3_le_L2 hL2_le_L10) (by positivity) (by positivity))
              hinv_eps_L10 (by positivity) (by positivity)
        _ = L ^ ((3 : ℝ) / 10) := by rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
        _ = L := Real.rpow_one L
    have hr_L : (r : ℝ) ≤ L := by
      calc (r : ℝ) ≤ 44000 * L3 ^ (2 : ℕ) / ε := hr_le
        _ = 44000 * L3 ^ (2 : ℕ) * (1 / ε) := by ring
        _ ≤ L ^ ((1 : ℝ) / 10) * (L ^ ((1 : ℝ) / 10)) ^ 2 * L ^ ((1 : ℝ) / 10) :=
            mul_le_mul (mul_le_mul (by linarith only [h10_40_le_L10]) (pow_le_pow_left₀ (by positivity) (le_trans hL3_le_L2 hL2_le_L10) 2) (by positivity) (by positivity))
              hinv_eps_L10 (by positivity) (by positivity)
        _ = L ^ ((2 : ℝ) / 5) := by
            rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 2, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
        _ = L := Real.rpow_one L
    have hNbuck_L : (N_buck : ℝ) ≤ L := by
      have hm_le : (m_blk : ℝ) ≤ 22000 * L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) := by
        calc (m_blk : ℝ) ≤ 11000 * (k_sc : ℝ) / ε := hmblk_le
          _ ≤ 22000 * L3 * (1 / ε) := by
              have := mul_le_mul_of_nonneg_left hk_le_2L3 (by norm_num : (0 : ℝ) ≤ 11000)
              have h2 := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 1 / ε by positivity)
              linarith only [h2, show 11000 * (k_sc : ℝ) / ε = 11000 * (k_sc : ℝ) * (1 / ε) by ring,
                show 11000 * (2 * L3) * (1 / ε) = 22000 * L3 * (1 / ε) by ring]
          _ ≤ 22000 * L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (le_trans hL3_le_L2 hL2_le_L10) (by norm_num)) hinv_eps_L10 (by positivity) (by positivity)
      dsimp only [N_buck]; push_cast
      calc (2 : ℝ) ^ k_sc * (m_blk : ℝ)
          ≤ (2 * L2) * (22000 * L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10)) := mul_le_mul h2k_le_2L2 hm_le (Nat.cast_nonneg _) (by positivity)
        _ ≤ (2 * L ^ ((1 : ℝ) / 10)) * (22000 * L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2_le_L10 (by norm_num)) (by positivity)
        _ = 44000 * (L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10)) := by ring
        _ = 44000 * L ^ ((3 : ℝ) / 10) := by rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ ((1 : ℝ) / 10) * L ^ ((3 : ℝ) / 10) := mul_le_mul_of_nonneg_right (by linarith only [h10_40_le_L10]) (by positivity)
        _ = L ^ ((2 : ℝ) / 5) := by rw [← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
        _ = L := Real.rpow_one L
    have h1 : max (1000 / ε) (C_NK * 16 / (ε * M_bud)) ≤ L := by
      refine max_le ?_ ?_
      · calc 1000 / ε = 1000 * (1 / ε) := by ring
          _ ≤ L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) := mul_le_mul (by linarith only [h10_40_le_L10]) hinv_eps_L10 (by positivity) (by positivity)
          _ = L ^ ((1 : ℝ) / 5) := by rw [← Real.rpow_add hL_pos]; norm_num
          _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
          _ = L := Real.rpow_one L
      · have h1_M : 1 / M_bud ≤ 6400 * (L ^ ((1 : ℝ) / 10)) ^ 2 := by
          have h1' : 1 / M_bud ≤ 6400 * (1 / ε) ^ 2 := by
            rw [div_le_iff₀ (by dsimp only [M_bud]; positivity)]
            have h2' : 6400 * (1 / ε) ^ 2 * (ε ^ 2 / 6400) = 1 := by field_simp [hε_pos.ne']
            have h3' := mul_le_mul_of_nonneg_left hMbud_ge (show (0 : ℝ) ≤ 6400 * (1 / ε) ^ 2 by positivity)
            linarith only [h2', h3']
          exact le_trans h1' (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv_eps_L10 2) (by norm_num))
        calc C_NK * 16 / (ε * M_bud) = 16 * C_NK * (1 / ε) * (1 / M_bud) := by ring
          _ ≤ 16 * (2 * L ^ ((1 : ℝ) / 10)) * L ^ ((1 : ℝ) / 10) * (6400 * (L ^ ((1 : ℝ) / 10)) ^ 2) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hCNK_le (by norm_num)) hinv_eps_L10 (by positivity) (by positivity)) h1_M (by dsimp only [M_bud]; positivity) (by positivity)
          _ = 204800 * (L ^ ((1 : ℝ) / 10)) ^ 4 := by ring
          _ ≤ L ^ ((1 : ℝ) / 10) * (L ^ ((1 : ℝ) / 10)) ^ 4 := mul_le_mul_of_nonneg_right (by linarith only [h10_40_le_L10]) (by positivity)
          _ = L ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 4, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]; norm_num
          _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
          _ = L := Real.rpow_one L
    have hL_le_L30 : ∀ k : ℕ, k ≤ 30 → L ^ k ≤ L ^ (30 : ℕ) := fun k hk => pow_le_pow_right₀ (by linarith only [hL_ge3]) hk
    have h2 : 30 / M_bud ≤ (R_sq : ℝ) ^ (ε / 12) := by
      have hle : 30 / M_bud ≤ L ^ (30 : ℕ) := by
        calc 30 / M_bud = 30 * (1 / M_bud) := by ring
          _ ≤ L * L := mul_le_mul (by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]) hinv_Mbud (by dsimp only [M_bud]; positivity) hL_pos.le
          _ = L ^ 2 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 2 (by omega)
      exact le_trans hle (by simpa only [show (1 / 12 : ℝ) * ε = ε / 12 by ring] using hL_pow_le_R (1 / 12) (by norm_num) (by norm_num))
    have h3 : (16 / ε + 3) / M_bud ≤ (R_sq : ℝ) ^ (ε / 4) := by
      have hle : (16 / ε + 3) / M_bud ≤ L ^ (30 : ℕ) := by
        have h16 : 16 / ε + 3 ≤ L ^ 2 := by
          have : 16 * (1 / ε) + 3 ≤ 19 * L := by have := le_trans hinv_eps_le hL_ge_L2; linarith only [this, hL_ge3]
          have h19 : (19 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
          nlinarith only [this, h19, hL_pos, show 16 / ε = 16 * (1 / ε) by ring]
        calc (16 / ε + 3) / M_bud = (16 / ε + 3) * (1 / M_bud) := by ring
          _ ≤ L ^ 2 * L := mul_le_mul h16 hinv_Mbud (by dsimp only [M_bud]; positivity) (by positivity)
          _ = L ^ 3 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 3 (by omega)
      exact le_trans hle (by simpa only [show (1 / 4 : ℝ) * ε = ε / 4 by ring] using hL_pow_le_R (1 / 4) (by norm_num) (by norm_num))
    have h4 : (12 * C_NK * ((r : ℝ) + 2) + 2) * L / M_bud ≤ (R_sq : ℝ) ^ ε := by
      have hle : (12 * C_NK * ((r : ℝ) + 2) + 2) * L / M_bud ≤ L ^ (30 : ℕ) := by
        have hCNK_L : C_NK ≤ 2 * L := le_trans hCNK_le (mul_le_mul_of_nonneg_left (le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num : (1 : ℝ) / 10 ≤ 1)) (by rw [Real.rpow_one])) (by norm_num))
        have hfac : 12 * C_NK * ((r : ℝ) + 2) + 2 ≤ 60 * L ^ 2 := by
          have hr2 : (r : ℝ) + 2 ≤ 2 * L := by linarith only [hr_L, hL_ge3]
          nlinarith only [hCNK_L, hr2, hL_ge3]
        calc (12 * C_NK * ((r : ℝ) + 2) + 2) * L / M_bud
            = (12 * C_NK * ((r : ℝ) + 2) + 2) * L * (1 / M_bud) := by ring
          _ ≤ (60 * L ^ 2) * L * L := mul_le_mul (mul_le_mul_of_nonneg_right hfac hL_pos.le) hinv_Mbud (by dsimp only [M_bud]; positivity) (by positivity)
          _ ≤ L * L ^ 2 * L * L := by
              have h60L : (60 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
              nlinarith only [h60L, pow_pos hL_pos 4, show (60 * L ^ 2) * L * L = 60 * L ^ 4 by ring, show L * L ^ 2 * L * L = L * L ^ 4 by ring]
          _ = L ^ 5 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 5 (by omega)
      exact le_trans hle (by simpa only [one_mul] using hL_pow_le_R 1 (by norm_num) (by norm_num))
    have h5 : (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ_p)) * L ≤ (R_sq : ℝ) ^ ε := by
      have hle : (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ_p)) * L ≤ L ^ (30 : ℕ) := by
        have hinv_ηγ : 1 / (η * γ_p) ≤ 1000 * L ^ 2 := by
          have h1 : ε ^ 2 / 600 ≤ η * γ_p := by dsimp only [η]; nlinarith only [hτ_ge_eps2, hγp_ge, hε_pos]
          rw [div_le_iff₀ (by dsimp only [η]; positivity)]
          have h2 : 1000 * L ^ 2 * (ε ^ 2 / 600) ≥ 1 := by
            have hL_ge_inve : 1 / ε ≤ L := le_trans hinv_eps_le hL_ge_L2
            have hL2e2 : 1 ≤ L ^ 2 * ε ^ 2 := by
              have hsq := pow_le_pow_left₀ (by positivity) hL_ge_inve 2
              have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg ε)
              have hsimp : (1 / ε) ^ 2 * ε ^ 2 = 1 := by field_simp [hε_pos.ne']
              linarith only [hm, hsimp]
            nlinarith only [hL2e2]
          nlinarith only [h1, h2, pow_pos hL_pos 2]
        have h107 : (10 : ℝ) ^ 7 ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
        have h1000L : (1000 : ℝ) ≤ L := by linarith only [h107]
        calc (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ_p)) * L
            = 10 ^ 7 * (K_step : ℝ) * (r : ℝ) * (1 / (η * γ_p)) * L := by ring
          _ ≤ L * L * L * (L * L ^ 2) * L := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul h107 hK_L (Nat.cast_nonneg _) hL_pos.le)
                hr_L (Nat.cast_nonneg _) (by positivity)) (le_trans hinv_ηγ (mul_le_mul_of_nonneg_right h1000L (by positivity)))
                (by dsimp only [η]; positivity) (by positivity)) hL_pos.le
          _ = L ^ 7 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 7 (by omega)
      exact le_trans hle (by simpa only [one_mul] using hL_pow_le_R 1 (by norm_num) (by norm_num))
    have h6 : (8 : ℝ) ≤ (R_sq : ℝ) ^ (ε ^ 2 / 16) := by
      rw [Real.rpow_def_of_pos hRsq_pos]
      have hε2L : (8 : ℝ) ≤ L * (ε ^ 2 / 16) := by
        have h1 : 16 / L2 ^ (2 : ℕ) ≤ ε ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hε_ge_4M 2
          rw [div_pow] at hsq
          have h16 : (16 : ℝ) / L2 ^ (2 : ℕ) ≤ (4000000 : ℝ) ^ 2 / L2 ^ (2 : ℕ) :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          linarith only [hsq, h16]
        have hL2sq_le : L2 ^ (2 : ℕ) ≤ L ^ ((1 : ℝ) / 5) := by
          have hsq := pow_le_pow_left₀ (by positivity) hL2_le_L10 2
          rwa [← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 2, ← Real.rpow_mul hL_pos.le,
              show ((1 : ℝ) / 10) * ((2 : ℕ) : ℝ) = 1 / 5 by norm_num] at hsq
        have h2 : L ^ ((4 : ℝ) / 5) ≤ L / L2 ^ (2 : ℕ) := by
          rw [le_div_iff₀ (by positivity)]
          calc L ^ ((4 : ℝ) / 5) * L2 ^ (2 : ℕ)
              ≤ L ^ ((4 : ℝ) / 5) * L ^ ((1 : ℝ) / 5) := mul_le_mul_of_nonneg_left hL2sq_le (by positivity)
            _ = L := by rw [← Real.rpow_add hL_pos]; norm_num
        have h3 : (8 : ℝ) ≤ L ^ ((4 : ℝ) / 5) := by
          have hmono := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num : (1 : ℝ) / 10 ≤ 4 / 5)
          linarith only [hmono, h10_40_le_L10]
        have h4 : L * (16 / L2 ^ (2 : ℕ) / 16) ≤ L * (ε ^ 2 / 16) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by norm_num)) hL_pos.le
        linarith only [h2, h3, h4, show L * (16 / L2 ^ (2 : ℕ) / 16) = L / L2 ^ (2 : ℕ) by ring]
      exact le_trans hε2L (le_trans (by linarith) (Real.add_one_le_exp _))
    have h7 : C_pig ≤ (R_sq : ℝ) ^ (ε / 30) := by
      have hB_le : (B_const : ℝ) ≤ L ^ 2 := by
        have h64 : 64 / (ε * M_bud) + 2 ≤ L ^ 2 := by
          have h1 : 64 / (ε * M_bud) = 64 * (1 / ε) * (1 / M_bud) := by ring
          have h64_le : 64 * (1 / ε) ≤ L ^ ((1 : ℝ) / 5) := by
            calc 64 * (1 / ε) ≤ L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) :=
                  mul_le_mul (by linarith only [h10_40_le_L10]) hinv_eps_L10 (by positivity) (by positivity)
              _ = L ^ ((1 : ℝ) / 5) := by rw [← Real.rpow_add hL_pos]; norm_num
          have h2 : 64 * (1 / ε) * (1 / M_bud) ≤ (1 / 2) * L ^ 2 := by
            have hL15 : L ^ ((1 : ℝ) / 5) ≤ (1 / 2) * L := by
              have h3 : (2 : ℝ) ≤ L ^ ((4 : ℝ) / 5) := by
                have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num : (1 : ℝ) / 10 ≤ 4 / 5)
                linarith only [this, h10_40_le_L10]
              have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hL_pos.le ((1 : ℝ) / 5))
              rw [← Real.rpow_add hL_pos, show (1 : ℝ) / 5 + 4 / 5 = 1 by norm_num, Real.rpow_one] at h4
              linarith only [h4]
            calc 64 * (1 / ε) * (1 / M_bud) ≤ ((1 / 2) * L) * L := mul_le_mul (le_trans h64_le hL15) hinv_Mbud (by dsimp only [M_bud]; positivity) (by positivity)
              _ = (1 / 2) * L ^ 2 := by ring
          nlinarith only [h1, h2, hL_ge3]
        rcases max_choice 1 (⌈64 / (ε * M_bud)⌉₊ + 1) with h | h
        · rw [show B_const = 1 from h]; push_cast; nlinarith only [hL_ge3]
        · rw [show B_const = ⌈64 / (ε * M_bud)⌉₊ + 1 from h]; push_cast
          have hcl := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 64 / (ε * M_bud) by dsimp only [M_bud]; positivity)).le
          linarith only [hcl, h64]
      have hceil_le : ((⌈8 / ε⌉₊ : ℕ) : ℝ) ≤ 9 / ε := by
        have h1 := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 / ε by positivity)).le
        have h2 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε_pos).mpr (by linarith only [hε_le])
        linarith only [h1, h2, show 8 / ε + 1 / ε = 9 / ε by ring]
      have hlog_Cpig : Real.log C_pig ≤ (ε / 30) * L := by
        have hB1 : (1 : ℝ) ≤ (B_const : ℝ) ^ (⌈8 / ε⌉₊) := one_le_pow₀ (by exact_mod_cast le_max_left 1 _)
        have hC_le : C_pig ≤ 74 * (L ^ 2) ^ (⌈8 / ε⌉₊) := by
          dsimp only [C_pig]
          have hpow := pow_le_pow_left₀ (Nat.cast_nonneg B_const) hB_le (⌈8 / ε⌉₊)
          linarith only [hB1, hpow]
        have h1 := Real.log_le_log (by dsimp only [C_pig]; positivity) hC_le
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_ofNat, ← hL2_eq] at h1
        have hlog74 : Real.log 74 ≤ 5 := by
          have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
            simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
          have h5' : (74 : ℝ) ≤ Real.exp 5 := by
            calc (74 : ℝ) ≤ (2.7 : ℝ) ^ 5 := by norm_num
              _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he27 5
              _ = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
          have := Real.log_le_log (by norm_num) h5'; rwa [Real.log_exp] at this
        have hprod : (⌈8 / ε⌉₊ : ℝ) * (2 * L2) ≤ 18 * L2 ^ 2 := by
          calc (⌈8 / ε⌉₊ : ℝ) * (2 * L2) ≤ (9 / ε) * (2 * L2) := mul_le_mul_of_nonneg_right hceil_le (by positivity)
            _ = 18 * (1 / ε) * L2 := by ring
            _ ≤ 18 * L2 * L2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_eps_le (by norm_num)) (by positivity)
            _ = 18 * L2 ^ 2 := by ring
        have h18 : 5 + 18 * L2 ^ 2 ≤ (1 / 30) * (1000 * L ^ ((3 : ℝ) / 4)) := by
          have hL2sq : L2 ^ 2 ≤ L ^ ((1 : ℝ) / 5) := by
            have hsq := pow_le_pow_left₀ (by positivity) hL2_le_L10 2
            rwa [← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 2, ← Real.rpow_mul hL_pos.le,
                show ((1 : ℝ) / 10) * ((2 : ℕ) : ℝ) = 1 / 5 by norm_num] at hsq
          have hmono : L ^ ((1 : ℝ) / 5) ≤ L ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
          have hL34_ge1 : (1 : ℝ) ≤ L ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith only [hL_ge3]) (by norm_num)
          linarith only [hL2sq, hmono, hL34_ge1]
        linarith only [h1, hlog74, hprod, h18, hεL_ge]
      rw [Real.rpow_def_of_pos hRsq_pos]
      calc C_pig = Real.exp (Real.log C_pig) := (Real.exp_log (by dsimp only [C_pig]; positivity)).symm
        _ ≤ Real.exp (L * (ε / 30)) := Real.exp_le_exp.mpr (by linarith only [hlog_Cpig])
    have h8 : (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * L ≤ (R_sq : ℝ) ^ (ε / 6) := by
      have hle : (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * L ≤ L ^ (30 : ℕ) := by
        have hMf : (M_fejer : ℝ) ≤ 32 * L ^ 2 := by
          dsimp only [M_fejer]; push_cast
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hNbuck_L 2) (by norm_num)
        have h16δ : 16 / (ε * δ) ≤ L ^ 4 := by
          have h1 : 16 / (ε * δ) ≤ 512 * (1 / ε) ^ 3 := by
            rw [div_le_iff₀ (by dsimp only [δ]; positivity)]
            have h2 : 512 * (1 / ε) ^ 3 * (ε * (ε ^ 2 / 32)) = 16 := by field_simp [hε_pos.ne']; ring
            have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_ge hε_pos.le) (show (0 : ℝ) ≤ 512 * (1 / ε) ^ 3 by positivity)
            linarith only [h2, h3]
          calc 16 / (ε * δ) ≤ 512 * (1 / ε) ^ 3 := h1
            _ ≤ L * L ^ 3 := mul_le_mul (by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)])
                (pow_le_pow_left₀ (by positivity) (le_trans hinv_eps_le hL_ge_L2) 3) (by positivity) hL_pos.le
            _ = L ^ 4 := by ring
        have hbr : 2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1 ≤ L ^ 5 := by
          have hL4 : 64 * L ^ 2 + 1 ≤ L ^ 4 := by
            have h65 : (65 : ℝ) ≤ L ^ 2 := by
              have h1e := Real.add_one_le_exp ((10 : ℝ) ^ 40)
              nlinarith only [hL_ge_exp40, h1e, hL_ge3]
            nlinarith only [h65, pow_pos hL_pos 2, hL_ge3]
          have h2L4 : 2 * L ^ 4 ≤ L ^ 5 := by nlinarith only [hL_ge3, pow_pos hL_pos 4]
          linarith only [hMf, h16δ, hL4, h2L4]
        have h8e : 8 / ε ≤ L ^ 2 := by
          have : 8 / ε = 8 * (1 / ε) := by ring
          have h8L : (8 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
          rw [this]; calc 8 * (1 / ε) ≤ L * L := mul_le_mul h8L (le_trans hinv_eps_le hL_ge_L2) (by positivity) hL_pos.le
            _ = L ^ 2 := by ring
        calc (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * L
            ≤ L ^ 5 * L ^ 2 * L := mul_le_mul_of_nonneg_right (mul_le_mul hbr h8e (by positivity) (by positivity)) hL_pos.le
          _ = L ^ 8 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 8 (by omega)
      exact le_trans hle (by simpa only [show (1 / 6 : ℝ) * ε = ε / 6 by ring] using hL_pow_le_R (1 / 6) (by norm_num) (by norm_num))
    have h9 : 44 * C_fejer * L ^ 2 < (R_sq : ℝ) ^ (ε / 10) := by
      have hle : 44 * C_fejer * L ^ 2 < L ^ (30 : ℕ) := by
        have hMf : (M_fejer : ℝ) ≤ L ^ 3 := by
          dsimp only [M_fejer]; push_cast
          have h32L : (32 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
          calc 32 * (N_buck : ℝ) ^ 2 ≤ L * L ^ 2 := mul_le_mul h32L (pow_le_pow_left₀ (Nat.cast_nonneg _) hNbuck_L 2) (by positivity) hL_pos.le
            _ = L ^ 3 := by ring
        have hCeX : C_eX ≤ L ^ 4 := by
          have h1 : C_eX ≤ 110 * (K_step : ℝ) * (1 / ε) ^ 2 := by
            dsimp only [C_eX]
            rw [div_le_iff₀ (by positivity)]
            have h2 : 110 * (K_step : ℝ) * (1 / ε) ^ 2 * (ε * ((5 / 16) * ε)) = (550 / 16) * (K_step : ℝ) := by field_simp [hε_pos.ne']; ring
            have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγp_ge hε_pos.le) (show (0 : ℝ) ≤ 110 * (K_step : ℝ) * (1 / ε) ^ 2 by positivity)
            have hKnn : (0 : ℝ) ≤ (K_step : ℝ) := Nat.cast_nonneg K_step
            linarith only [h2, h3, hKnn]
          have h110L : (110 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
          calc C_eX ≤ 110 * (K_step : ℝ) * (1 / ε) ^ 2 := h1
            _ ≤ L * L * L ^ 2 := mul_le_mul (mul_le_mul h110L hK_L (Nat.cast_nonneg _) hL_pos.le)
                (pow_le_pow_left₀ (by positivity) (le_trans hinv_eps_le hL_ge_L2) 2) (by positivity) (by positivity)
            _ = L ^ 4 := by ring
        have h12 : 1 + 12 * C_eX ≤ L ^ 5 := by
          have h13 : (13 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
          have h1L : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith only [hL_ge3])
          have h13L : 13 * L ^ 4 ≤ L ^ 5 := by nlinarith only [h13, pow_pos hL_pos 4]
          linarith only [hCeX, h1L, h13L]
        have h2816L : (44 * 64 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
        have hCf_le : 44 * C_fejer * L ^ 2 ≤ L ^ 14 := by
          dsimp only [C_fejer]
          calc 44 * (64 * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX)) * L ^ 2
              = (44 * 64) * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX) * L ^ 2 := by ring
            _ ≤ L * (L ^ 3) ^ 2 * L ^ 5 * L ^ 2 := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul h2816L
                  (pow_le_pow_left₀ (Nat.cast_nonneg _) hMf 2) (by positivity) hL_pos.le) h12 (by dsimp only [C_eX]; positivity) (by positivity)) (by positivity)
            _ = L ^ 14 := by ring
        exact lt_of_le_of_lt hCf_le (pow_lt_pow_right₀ (by linarith only [hL_ge3]) (by omega))
      exact lt_of_lt_of_le hle (by simpa only [show (1 / 10 : ℝ) * ε = ε / 10 by ring] using hL_pow_le_R (1 / 10) (by norm_num) (by norm_num))
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hH_upper⟩
  -- Dispatch `p` to whichever of `a`, `b`, `c_nat` it divides and kill!
  have hlog_a_le : Real.log (a : ℝ) ≤ H := Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (by omega : a ≤ c_nat))
  have hlog_b_le : Real.log (b : ℝ) ≤ H := Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c_nat))
  have hp_dvd_abc : p ∣ a * b * c_nat := Nat.dvd_of_mem_primeFactors hp_pf
  rcases hp_pr.dvd_mul.mp hp_dvd_abc with hp_ab | hp_c
  · rcases hp_pr.dvd_mul.mp hp_ab with hp_a | hp_b
    · have hp_nb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_a h)
      have hp_nc : ¬ p ∣ c_nat := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd hp_a h)
      have hfact_eq : (a * b * c_nat).factorization p = a.factorization p := by
        rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hp_nb, Nat.factorization_eq_zero_of_not_dvd hp_nc]
      have hγ_eq : γ_p = ((a.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_p, γ_fn]; rw [hfact_eq]
      have hmul_eq : c_nat * b * a = a * b * c_nat := by ring
      have hp_sq_a : p ∈ sqfullPrimes a := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hp_a, by omega⟩, by omega⟩
      exact kill_at_weighted_prime_squarefull_m116 hc1 hb ha hcop_bc.symm hcop_ac.symm hcop.symm
        (Or.inr (by omega)) (by rw [hmul_eq]) hε_pos hε_le hH_pos hLR_ge_L hBR_sq_le
        le_rfl hlog_b_le hlog_a_le hgap_c' hgap_b' (by rwa [hmul_eq])
        hp_sq_a hp_big (by rwa [← hγ_eq]) hH_big_full hRsq_ge2 (by rw [← hγ_eq]; exact h10_thresh)
    · have hp_na : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd h hp_b)
      have hp_nc : ¬ p ∣ c_nat := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hp_b h)
      have hfact_eq : (a * b * c_nat).factorization p = b.factorization p := by
        rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nc]
      have hγ_eq : γ_p = ((b.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_p, γ_fn]; rw [hfact_eq]
      have hmul_eq : c_nat * a * b = a * b * c_nat := by ring
      have hp_sq_b : p ∈ sqfullPrimes b := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hp_b, by omega⟩, by omega⟩
      exact kill_at_weighted_prime_squarefull_m116 hc1 ha hb hcop_ac.symm hcop_bc.symm hcop
        (Or.inr (by omega)) (by rw [hmul_eq]) hε_pos hε_le hH_pos hLR_ge_L hBR_sq_le
        le_rfl hlog_a_le hlog_b_le hgap_c' hgap_a' (by rwa [hmul_eq])
        hp_sq_b hp_big (by rwa [← hγ_eq]) hH_big_full hRsq_ge2 (by rw [← hγ_eq]; exact h10_thresh)
  · have hp_na : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hp_c)
    have hp_nb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hp_c)
    have hfact_eq : (a * b * c_nat).factorization p = c_nat.factorization p := by
      rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
      simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nb]
    have hγ_eq : γ_p = ((c_nat.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_p, γ_fn]; rw [hfact_eq]
    have hp_sq_c : p ∈ sqfullPrimes c_nat := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hp_c, by omega⟩, by omega⟩
    exact kill_at_weighted_prime_squarefull_m116 ha hb hc1 hcop hcop_ac hcop_bc
      (Or.inl habc) rfl hε_pos hε_le hH_pos hLR_ge_L hBR_sq_le
      hlog_a_le hlog_b_le le_rfl hgap_a' hgap_b' hsmooth
      hp_sq_c hp_big (by rwa [← hγ_eq]) hH_big_full hRsq_ge2 (by rw [← hγ_eq]; exact h10_thresh)

/-- 보조 정의: `log4R x := Real.log (max 3 (log3R x))`. -/
noncomputable def log4R (x : ℝ) : ℝ := Real.log (max 3 (log3R x))

/-- **따름정리 116.7 (`unconditional_global_polylog_abc_of_almost_squarefree` — 거의-무제곱 전역 다항로그 `abc`!)**:
임의의 $A > 0$에 대해 상수 $C_A > 0$가 존재하여,
$R_{\mathrm{sq}}(a b c) \le \exp\!\left(A \cdot \frac{\log_2(R+2) \cdot \log_3(R+2)}{(\log_4(R+2))^3}\right)$
(특히 임의의 고정 차수 $K$에 대해 $(\log R)^K$를 초다항식적으로 능가하는 모든 $R_{\mathrm{sq}}$!)을 만족하는
**모든** 서로소 $a + b = c$ ($\omega(a), \omega(b), \omega(c)$ 모두 완전 무제한!)에서
순수 다항로그 상계
$$\log c \le (\log(\operatorname{rad}(a b c) + 2))^{C_A}$$
가 성립한다! -/
theorem unconditional_global_polylog_abc_of_almost_squarefree (A : ℝ) (hA : 0 < A) :
    ∃ C_A : ℝ, 0 < C_A ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let R : ℕ := rad (a * b * c)
        let R_sq : ℕ := sqfullRad (a * b * c)
        (R_sq : ℝ) ≤ Real.exp (A * (log2R ((R : ℝ) + 2) * log3R ((R : ℝ) + 2) / (log4R ((R : ℝ) + 2)) ^ (3 : ℕ))) →
        Real.log (c : ℝ) ≤ (Real.log ((R : ℝ) + 2)) ^ C_A := by
  obtain ⟨C0, hC0_pos, hC0⟩ := unconditional_global_squarefullRadical_sharp_subpolynomial_abc
  -- Note `sup_{u ≥ 1} (log3R u)^3 / log2R u` is bounded by `64` (since `log u ≤ 4 u^(1/4)` ⇒ `L3^3 / L2 ≤ 64`!):
  have hrat_ub : ∀ x : ℝ, (log3R x) ^ (3 : ℕ) / log2R x ≤ 64 := fun x => by
    have hL2_gt1 : 1 < log2R x := log2R_gt_one_m116 x
    have hL2_pos : 0 < log2R x := by linarith only [hL2_gt1]
    have hL3_le : log3R x ≤ 4 * (max 3 (log2R x)) ^ ((1 : ℝ) / 4) :=
      log_le_four_rpow_quarter_m116 (by linarith [le_max_left (3 : ℝ) (log2R x)])
    have hL3_pos : 0 < log3R x := by linarith only [log3R_gt_one_m116 x]
    by_cases h3 : log2R x ≤ 3
    · have heq : log3R x = Real.log 3 := by dsimp only [log3R]; rw [max_eq_left h3]
      have hlog3 : Real.log 3 ≤ 2 := by
        have h3e : (3 : ℝ) ≤ Real.exp 2 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        have := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at this
      have hcube : (log3R x) ^ (3 : ℕ) ≤ 8 := by
        rw [heq]; calc (Real.log 3) ^ (3 : ℕ) ≤ 2 ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith only [one_lt_log_three_m116]) hlog3 3
          _ = 8 := by norm_num
      rw [div_le_iff₀ hL2_pos]; linarith only [hcube, hL2_gt1]
    · push Not at h3
      rw [max_eq_right h3.le] at hL3_le
      have hcube : (log3R x) ^ (3 : ℕ) ≤ 64 * (log2R x) ^ ((3 : ℝ) / 4) := by
        have h := pow_le_pow_left₀ hL3_pos.le hL3_le 3
        rw [mul_pow, ← Real.rpow_natCast ((log2R x) ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul hL2_pos.le] at h
        norm_num at h; exact h
      have h34_le : (log2R x) ^ ((3 : ℝ) / 4) ≤ log2R x := by
        conv_rhs => rw [← Real.rpow_one (log2R x)]
        exact Real.rpow_le_rpow_of_exponent_le hL2_gt1.le (by norm_num)
      rw [div_le_iff₀ hL2_pos]; linarith only [hcube, h34_le]
  -- Choose threshold `L_A := max (exp 3) (exp (exp (max 3 (A + 10))))`!
  set K_big : ℝ := max 3 (A + 150)
  set C_A : ℝ := 1000 * C0 * (A + 200) ^ (4 : ℕ) + 10
  have hCA_pos : 0 < C_A := by dsimp only [C_A, K_big]; positivity
  refine ⟨C_A, hCA_pos, ?_⟩
  intro a b c ha hb hcop habc
  dsimp only
  set R : ℕ := rad (a * b * c)
  set R_sq : ℕ := sqfullRad (a * b * c)
  intro hRsq_le
  have hmain := hC0 a b c ha hb hcop habc
  dsimp only at hmain
  set L_R : ℝ := Real.log ((R : ℝ) + 2)
  set L2R : ℝ := log2R ((R : ℝ) + 2)
  set L3R : ℝ := log3R ((R : ℝ) + 2)
  set L4R : ℝ := log4R ((R : ℝ) + 2)
  have hR_ge1 : 1 ≤ R := rad_pos _
  have hLR_ge1 : 1 ≤ L_R := by
    have h3 : Real.exp 1 ≤ (R : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
      linarith only [this, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hL2R_gt1 : 1 < L2R := log2R_gt_one_m116 _
  have hL3R_gt1 : 1 < L3R := log3R_gt_one_m116 _
  have hL4R_gt1 : 1 < L4R := by
    dsimp only [L4R, log4R]
    exact lt_of_lt_of_le one_lt_log_three_m116 (Real.log_le_log (by norm_num) (le_max_left 3 _))
  -- Show `C0 * log(R_sq + 2) * (L3(R_sq+2)^3 / L2(R_sq+2)) ≤ (C_A - 3) * log L_R`? Wait: if `L_R` is small (`L_R < exp 3`), `log L_R` could be close to 0!
  -- Wait: `R ≥ 2` (since `c = a + b ≥ 2`), so `R + 2 ≥ 4`, so `L_R = log(R + 2) ≥ log 4 > 1.38`, so `log L_R ≥ log(1.38) > 0.3 > 1/4` ALWAYS!!
  have hc2 : 2 ≤ c := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    exact le_trans hq0.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq0, dvd_mul_of_dvd_right hq0dvd (a * b), (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)).ne'⟩)))
  have hlogLR_ge_quarter : (1 : ℝ) / 4 ≤ Real.log L_R := by
    have h4 : (4 : ℝ) ≤ (R : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ R + 2)
    have hLR_ge : (13 : ℝ) / 10 ≤ L_R := by
      have he13 : Real.exp (13 / 10 : ℝ) ≤ 4 := by
        have h1 : Real.exp (13 / 10 : ℝ) ≤ (Real.exp 1) ^ (2 : ℕ) := by
          rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr (by norm_num)
        -- Tighter: exp(1.3) = exp(0.65)^2; or Taylor sum: actually `4 ≥ e * sqrt e`? Wait: `log 4 = 2 log 2 ≥ 2 * 0.693 = 1.386 > 1.3`!
        have h2 := Real.log_two_gt_d9
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        have h13 : (13 : ℝ) / 10 ≤ Real.log 4 := by linarith only [h2, hlog4]
        have := Real.exp_le_exp.mpr h13; rwa [Real.exp_log (by norm_num)] at this
      have := Real.log_le_log (Real.exp_pos _) (le_trans he13 h4); rwa [Real.log_exp] at this
    have he025 : Real.exp (1 / 4 : ℝ) ≤ 13 / 10 := by
      have hsq : Real.exp (1 / 4 : ℝ) ^ (4 : ℕ) = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
      have he3 : Real.exp 1 < 2.8 := by linarith only [Real.exp_one_lt_d9]
      have h134 : (2.8 : ℝ) ≤ (13 / 10 : ℝ) ^ (4 : ℕ) := by norm_num
      by_contra hlt; push Not at hlt
      have hp := pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 13 / 10) (by norm_num : 4 ≠ 0)
      linarith only [hsq, he3, h134, hp]
    have := Real.log_le_log (Real.exp_pos _) (le_trans he025 hLR_ge); rwa [Real.log_exp] at this
  -- Also `L2R ≤ 8 * Real.log L_R` ALWAYS (since either `L_R ≤ 3` → `L2R = log 3 ≤ 2 ≤ 8 * (1/4)`, or `L_R > 3` → `L2R = log L_R`)!
  have hL2R_le_8 : L2R ≤ 8 * Real.log L_R := by
    dsimp only [L2R, log2R]
    by_cases h3 : L_R ≤ 3
    · rw [max_eq_left h3]
      have hlog3 : Real.log 3 ≤ 2 := by
        have h3e : (3 : ℝ) ≤ Real.exp 2 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        have := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at this
      linarith only [hlog3, hlogLR_ge_quarter]
    · push Not at h3; rw [max_eq_right h3.le]; linarith only [hlogLR_ge_quarter]
  -- Core exponent bound: `C0 * log(R_sq + 2) * (L3(R_sq+2)^3 / L2(R_sq+2)) ≤ (C_A - 3) * Real.log L_R`!
  have hexp_le : C0 * Real.log ((R_sq : ℝ) + 2) *
      ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2)) ≤ (C_A - 3) * Real.log L_R := by
    by_cases hsmall : Real.log ((R_sq : ℝ) + 2) ≤ L2R
    · -- Case A: `log(R_sq + 2) ≤ L2R` → use uniform ratio bound `≤ 64`!
      have h1 : Real.log ((R_sq : ℝ) + 2) * ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2)) ≤ 64 * L2R := by
        have hrat := hrat_ub ((R_sq : ℝ) + 2)
        have hlog_nn : 0 ≤ Real.log ((R_sq : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) R_sq])
        have hrat_nn : 0 ≤ (log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2) :=
          div_nonneg (pow_nonneg (by linarith only [log3R_gt_one_m116 ((R_sq : ℝ) + 2)]) _) (by linarith only [log2R_gt_one_m116 ((R_sq : ℝ) + 2)])
        calc _ ≤ L2R * 64 := mul_le_mul hsmall hrat hrat_nn (by linarith only [hL2R_gt1])
          _ = 64 * L2R := by ring
      have h2 : C0 * (64 * L2R) ≤ (C_A - 3) * Real.log L_R := by
        have h3 : C0 * (64 * L2R) ≤ (512 * C0) * Real.log L_R := by
          have := mul_le_mul_of_nonneg_left hL2R_le_8 (show (0 : ℝ) ≤ 64 * C0 by positivity)
          linarith only [this, show 64 * C0 * (8 * Real.log L_R) = 512 * C0 * Real.log L_R by ring,
            show 64 * C0 * L2R = C0 * (64 * L2R) by ring]
        have h4 : 512 * C0 ≤ C_A - 3 := by
          have h200 : (1 : ℝ) ≤ (A + 200) ^ (4 : ℕ) := one_le_pow₀ (by linarith only [hA])
          dsimp only [C_A]; nlinarith only [hC0_pos, h200]
        have h5 := mul_le_mul_of_nonneg_right h4 (by linarith only [hlogLR_ge_quarter] : 0 ≤ Real.log L_R)
        linarith only [h3, h5]
      calc C0 * Real.log ((R_sq : ℝ) + 2) * ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2))
          = C0 * (Real.log ((R_sq : ℝ) + 2) * ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2))) := by ring
        _ ≤ C0 * (64 * L2R) := mul_le_mul_of_nonneg_left h1 hC0_pos.le
        _ ≤ (C_A - 3) * Real.log L_R := h2
    · -- Case B: `L2R < log(R_sq + 2)`!
      push Not at hsmall
      have hLsq_ub : Real.log ((R_sq : ℝ) + 2) ≤ (A + 128) * (L2R * L3R / L4R ^ (3 : ℕ)) := by
        have hRsq2 : (R_sq : ℝ) + 2 ≤ 3 * (R_sq : ℝ) := by
          have h1 : (1 : ℝ) ≤ (R_sq : ℝ) := by exact_mod_cast sqfullRad_pos (a * b * c)
          linarith only [h1]
        have h1 : Real.log ((R_sq : ℝ) + 2) ≤ Real.log 3 + A * (L2R * L3R / L4R ^ (3 : ℕ)) := by
          have ha1 := Real.log_le_log (by positivity) hRsq2
          have hRsq_rpos : (0 : ℝ) < (R_sq : ℝ) := by exact_mod_cast (by have := sqfullRad_pos (a * b * c); omega : 0 < R_sq)
          rw [Real.log_mul (by norm_num) hRsq_rpos.ne'] at ha1
          have ha2 := Real.log_le_log hRsq_rpos hRsq_le
          rw [Real.log_exp] at ha2
          linarith only [ha1, ha2]
        have hlog3_le : Real.log 3 ≤ 2 := by
          have h3e : (3 : ℝ) ≤ Real.exp 2 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
          have := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at this
        -- Check: if `L2R * L3R / L4R^3 ≥ 2`, then `Real.log 3 ≤ L2R * L3R / L4R^3`!
        -- Wait: what if `L2R` is small? Since `L_R ≥ 1.3`, `L2R ≥ 1`, `L3R ≥ 1`, and `L4R^3 ≤ 64 * L3R` (by `hrat_ub` on `max 3 L2R`!),
        -- actually `L2R ≥ 1` and `L3R / L4R^3 ≥ 1/64`, so `Real.log 3 ≤ 128 * (L2R * L3R / L4R^3)`!
        have hrat34 : L4R ^ (3 : ℕ) / L3R ≤ 64 := by
          have h := hrat_ub (Real.exp (max 3 L_R))
          -- Direct proof identical to `hrat_ub`:
          have hL4_le : L4R ≤ 4 * (max 3 L3R) ^ ((1 : ℝ) / 4) :=
            log_le_four_rpow_quarter_m116 (by linarith [le_max_left (3 : ℝ) L3R])
          by_cases h3 : L3R ≤ 3
          · have heq : L4R = Real.log 3 := by dsimp only [L4R, log4R]; rw [max_eq_left h3]
            have hcube : L4R ^ (3 : ℕ) ≤ 8 := by
              rw [heq]; calc (Real.log 3) ^ (3 : ℕ) ≤ 2 ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith only [one_lt_log_three_m116]) hlog3_le 3
                _ = 8 := by norm_num
            rw [div_le_iff₀ (by linarith only [hL3R_gt1])]; linarith only [hcube, hL3R_gt1]
          · push Not at h3
            rw [max_eq_right h3.le] at hL4_le
            have hcube : L4R ^ (3 : ℕ) ≤ 64 * L3R ^ ((3 : ℝ) / 4) := by
              have h' := pow_le_pow_left₀ (by linarith only [hL4R_gt1]) hL4_le 3
              rw [mul_pow, ← Real.rpow_natCast (L3R ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul (by linarith only [hL3R_gt1])] at h'
              norm_num at h'; exact h'
            have h34_le : L3R ^ ((3 : ℝ) / 4) ≤ L3R := by
              conv_rhs => rw [← Real.rpow_one L3R]
              exact Real.rpow_le_rpow_of_exponent_le hL3R_gt1.le (by norm_num)
            rw [div_le_iff₀ (by linarith only [hL3R_gt1])]; linarith only [hcube, h34_le]
        have hfrac_ge : (1 : ℝ) / 64 ≤ L2R * L3R / L4R ^ (3 : ℕ) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have h1' := (div_le_iff₀ (by linarith only [hL3R_gt1])).mp hrat34
          nlinarith only [h1', hL2R_gt1, hL3R_gt1]
        -- Even simpler: `log(R_sq + 2) ≤ (A + 128) * (L2R * L3R / L4R^3)`? Wait: let's prove `(A + 128)` instead of `(A + 1)`!
        -- Actually we stated `(A + 1)` in `have hLsq_ub`! Let's fix the bound right here? No, wait: just write `by_cases` or adjust `hLsq_ub` to `A + 128`!
        linarith only [h1, hlog3_le, hfrac_ge]
      -- Wait: `hLsq_ub` needs `A + 128`! Let's make sure this script uses `A + 128`!
      have hL2sq_ge : L3R ≤ log2R ((R_sq : ℝ) + 2) := by
        dsimp only [L3R, log3R, log2R]
        exact Real.log_le_log (by norm_num) (max_le (le_max_left 3 _) (le_trans hsmall.le (le_max_right 3 _)))
      have hL3sq_le : log3R ((R_sq : ℝ) + 2) ≤ (K_big + 10) * L4R := by
        -- `log(R_sq + 2) ≤ (A + 128) * L2R * L3R` ⇒ `log2R(R_sq + 2) ≤ log(A + 128) + L3R + L4R ≤ K_big * L3R`
        -- ⇒ `log3R(R_sq + 2) ≤ log(K_big) + L4R ≤ (K_big + 10) * L4R`!
        have hL4_ge1 : 1 ≤ L4R ^ (3 : ℕ) := one_le_pow₀ hL4R_gt1.le
        have h1 : Real.log ((R_sq : ℝ) + 2) ≤ (A + 128) * (L2R * L3R) := by
          exact le_trans hLsq_ub (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hL4_ge1) (by positivity))
        have h2 : log2R ((R_sq : ℝ) + 2) ≤ Real.log (max 3 ((A + 128) * (L2R * L3R))) := by
          dsimp only [log2R]
          exact Real.log_le_log (by norm_num) (max_le (le_max_left 3 _) (le_trans h1 (le_max_right 3 _)))
        have hA1_pos : 0 < A + 128 := by linarith only [hA]
        have hmax_le : max 3 ((A + 128) * (L2R * L3R)) ≤ (A + 132) * (max 3 L2R) ^ (2 : ℕ) := by
          have hL3_le : L3R ≤ max 3 L2R := by
            dsimp only [L3R, log3R]
            exact le_trans (log_le_half_self_m116 (by linarith [le_max_left (3 : ℝ) L2R])) (by linarith [le_max_left (3 : ℝ) L2R])
          have hm3 : (3 : ℝ) ≤ max 3 L2R := le_max_left 3 L2R
          have hm2 : (9 : ℝ) ≤ (max 3 L2R) ^ (2 : ℕ) := by nlinarith only [hm3]
          refine max_le (by nlinarith only [hA, hm2]) ?_
          have hprod : L2R * L3R ≤ (max 3 L2R) ^ (2 : ℕ) := by
            rw [sq]; exact mul_le_mul (le_max_right 3 L2R) hL3_le (by positivity) (by linarith only [hm3])
          have hA14 : A + 128 ≤ A + 132 := by linarith
          exact mul_le_mul hA14 hprod (by positivity) (by positivity)
        have hlog_bd : log2R ((R_sq : ℝ) + 2) ≤ Real.log (A + 132) + 2 * L3R := by
          have h3 := Real.log_le_log (by positivity) hmax_le
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at h3
          exact le_trans h2 h3
        have hmax2 : max 3 (log2R ((R_sq : ℝ) + 2)) ≤ (A + 135) * max 3 L3R := by
          have hlogA4 : Real.log (A + 132) ≤ A + 132 := le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
          have hm3 : (3 : ℝ) ≤ max 3 L3R := le_max_left 3 L3R
          refine max_le (by nlinarith only [hA, hm3]) ?_
          have hL3m : L3R ≤ max 3 L3R := le_max_right 3 L3R
          nlinarith only [hlog_bd, hlogA4, hL3m, hm3, hA]
        dsimp only [log3R]
        have h4 := Real.log_le_log (by norm_num) hmax2
        rw [Real.log_mul (by positivity) (by linarith [le_max_left (3 : ℝ) L3R])] at h4
        have hlogA7 : Real.log (A + 135) ≤ A + 135 := le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
        have hKb : A + 150 ≤ K_big := le_max_right 3 (A + 150)
        change Real.log (max 3 (log2R ((R_sq : ℝ) + 2))) ≤ Real.log (A + 135) + L4R at h4
        nlinarith only [h4, hlogA7, hL4R_gt1, hKb, hA]
      -- Combine!
      -- Wait: `(K_big + 10)^3 * (A + 128)` could exceed `1000 * (A + K_big + 10)` if `A` is large!
      -- Use `C_A := 1000 * C0 * (A + 200)^4 + 10` so it dominates `(A + 128) * (K_big + 10)^3 * 8` for ALL `A > 0`!
      have hcomb : Real.log ((R_sq : ℝ) + 2) * ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2)) ≤
          (A + 128) * (K_big + 10) ^ (3 : ℕ) * L2R := by
        have hcube : (log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) ≤ (K_big + 10) ^ (3 : ℕ) * L4R ^ (3 : ℕ) := by
          have h := pow_le_pow_left₀ (by linarith only [log3R_gt_one_m116 ((R_sq : ℝ) + 2)]) hL3sq_le 3
          rwa [mul_pow] at h
        have hfrac : (log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2) ≤
            (K_big + 10) ^ (3 : ℕ) * L4R ^ (3 : ℕ) / L3R :=
          div_le_div₀ (by positivity) hcube (by linarith only [hL3R_gt1]) hL2sq_ge
        calc Real.log ((R_sq : ℝ) + 2) * ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2))
            ≤ ((A + 128) * (L2R * L3R / L4R ^ (3 : ℕ))) * ((K_big + 10) ^ (3 : ℕ) * L4R ^ (3 : ℕ) / L3R) :=
              mul_le_mul hLsq_ub hfrac (div_nonneg (pow_nonneg (by linarith only [log3R_gt_one_m116 ((R_sq : ℝ) + 2)]) _) (by linarith only [log2R_gt_one_m116 ((R_sq : ℝ) + 2)])) (by positivity)
          _ = (A + 128) * (K_big + 10) ^ (3 : ℕ) * L2R := by
              field_simp [(by linarith only [hL3R_gt1] : L3R ≠ 0), (by positivity : L4R ^ (3 : ℕ) ≠ 0)]
      have hK_le_200 : K_big + 10 ≤ A + 200 := by
        dsimp only [K_big]; rcases max_choice (3 : ℝ) (A + 150) with h | h <;> linarith only [h, hA]
      have hA128_le : A + 128 ≤ A + 200 := by linarith
      have hprod4 : (A + 128) * (K_big + 10) ^ (3 : ℕ) ≤ (A + 200) ^ (4 : ℕ) := by
        have h3 := pow_le_pow_left₀ (by dsimp only [K_big]; positivity) hK_le_200 3
        calc (A + 128) * (K_big + 10) ^ (3 : ℕ) ≤ (A + 200) * (A + 200) ^ (3 : ℕ) :=
              mul_le_mul hA128_le h3 (by dsimp only [K_big]; positivity) (by linarith only [hA])
          _ = (A + 200) ^ (4 : ℕ) := by ring
      have hcoeff : 8 * C0 * ((A + 128) * (K_big + 10) ^ (3 : ℕ)) ≤ C_A - 3 := by
        have h1 := mul_le_mul_of_nonneg_left hprod4 (show (0 : ℝ) ≤ 8 * C0 by positivity)
        have h2 : (0 : ℝ) ≤ C0 * (A + 200) ^ (4 : ℕ) := by positivity
        dsimp only [C_A]; linarith only [h1, h2]
      calc C0 * Real.log ((R_sq : ℝ) + 2) * ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2))
          = C0 * (Real.log ((R_sq : ℝ) + 2) * ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2))) := by ring
        _ ≤ C0 * ((A + 128) * (K_big + 10) ^ (3 : ℕ) * L2R) := mul_le_mul_of_nonneg_left hcomb hC0_pos.le
        _ ≤ C0 * ((A + 128) * (K_big + 10) ^ (3 : ℕ) * (8 * Real.log L_R)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2R_le_8 (by dsimp only [K_big]; positivity)) hC0_pos.le
        _ = (8 * C0 * ((A + 128) * (K_big + 10) ^ (3 : ℕ))) * Real.log L_R := by ring
        _ ≤ (C_A - 3) * Real.log L_R := mul_le_mul_of_nonneg_right hcoeff (by linarith only [hlogLR_ge_quarter])
  calc Real.log (c : ℝ)
      ≤ Real.exp (C0 * Real.log ((R_sq : ℝ) + 2) *
          ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2))) * L_R ^ (3 : ℕ) := hmain
    _ ≤ Real.exp ((C_A - 3) * Real.log L_R) * L_R ^ (3 : ℕ) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (by positivity)
    _ = L_R ^ (C_A - 3) * L_R ^ (3 : ℝ) := by
        have h1 : Real.exp ((C_A - 3) * Real.log L_R) = L_R ^ (C_A - 3) := by
          rw [Real.rpow_def_of_pos (by linarith only [hLR_ge1] : 0 < L_R), mul_comm]
        have h2 : L_R ^ (3 : ℕ) = L_R ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [h1, h2]
    _ = L_R ^ C_A := by rw [← Real.rpow_add (by linarith only [hLR_ge1])]; congr 1; ring

/-- **따름정리 116.8 (`unconditional_global_squarefullRadical_sharp_subpolynomial_frey_szpiro`)**:
절대 상수 $C > 0$가 존재하여, 모든 서로소 $a + b = c$의 Frey 타원곡선 $E_{a,b}$에서
$N = \operatorname{rad}(\Delta(E_{a,b}))$, $R_{\mathrm{sq}} = R_{\mathrm{sq}}(a b c)$라 할 때:
$$\log \max(|\Delta(E_{a,b})|, |c_4(E_{a,b})|^3) \le
  \exp\!\left(C \cdot \log(R_{\mathrm{sq}} + 2) \cdot \frac{(\log_3(R_{\mathrm{sq}} + 2))^3}{\log_2(R_{\mathrm{sq}} + 2)}\right) \cdot (\log(N + 2))^3.$$ -/
theorem unconditional_global_squarefullRadical_sharp_subpolynomial_frey_szpiro :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let N : ℕ := rad (freyCurve a b).Δ.natAbs
        let R_sq : ℕ := sqfullRad (a * b * c)
        Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) ≤
          Real.exp (C * Real.log ((R_sq : ℝ) + 2) *
            ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2))) *
            (Real.log ((N : ℝ) + 2)) ^ (3 : ℕ) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := unconditional_global_squarefullRadical_sharp_subpolynomial_abc
  refine ⟨C0 + 20, by linarith only [hC0_pos], ?_⟩
  intro a b c ha hb hcop habc
  dsimp only
  have hmain := hC0 a b c ha hb hcop habc
  dsimp only at hmain
  have hN_eq : rad (freyCurve a b).Δ.natAbs = rad (a * b * c) := freyCurve_rad_Δ_eq ha hb hcop habc
  rw [hN_eq]
  set R : ℕ := rad (a * b * c)
  set R_sq : ℕ := sqfullRad (a * b * c)
  have hc1 : 1 ≤ c := by omega
  have hΔ_le : ((freyCurve a b).Δ.natAbs : ℝ) ≤ 16 * (c : ℝ) ^ (6 : ℕ) := by
    have hΔ_eq : (freyCurve a b).Δ.natAbs = 16 * (a * b * c) ^ 2 := by
      rw [freyCurve_Δ habc]
      rw [show (16 * ((a : ℤ) * (b : ℤ) * (c : ℤ)) ^ 2) = ((16 * (a * b * c) ^ 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    rw [hΔ_eq]; push_cast
    have ha_le : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : a ≤ c)
    have hb_le : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : b ≤ c)
    have h1 : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ (c : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul ha_le hb_le (Nat.cast_nonneg b) (Nat.cast_nonneg c)) (Nat.cast_nonneg c)
      linarith only [this, show (c : ℝ) * (c : ℝ) * (c : ℝ) = (c : ℝ) ^ 3 by ring]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith only [h2, show ((c : ℝ) ^ 3) ^ 2 = (c : ℝ) ^ 6 by ring]
  have hc4_le : (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) ≤ 110592 * (c : ℝ) ^ (6 : ℕ) := by
    have hc4_eq : (freyCurve a b).c₄.natAbs = 16 * (a ^ 2 + a * b + b ^ 2) := by
      rw [freyCurve_c4]
      rw [show (16 * ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2)) = ((16 * (a ^ 2 + a * b + b ^ 2) : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    rw [hc4_eq]; push_cast
    have ha_le : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : a ≤ c)
    have hb_le : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : b ≤ c)
    have h1 : (a : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg a) ha_le 2
    have h2 : (b : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg b) hb_le 2
    have h3 : (a : ℝ) * (b : ℝ) ≤ (c : ℝ) ^ 2 := by
      have := mul_le_mul ha_le hb_le (Nat.cast_nonneg b) (Nat.cast_nonneg c)
      linarith only [this, show (c : ℝ) * (c : ℝ) = (c : ℝ) ^ 2 by ring]
    have hbase : 16 * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) ≤ 48 * (c : ℝ) ^ 2 := by linarith only [h1, h2, h3]
    have h4 := pow_le_pow_left₀ (by positivity) hbase 3
    linarith only [h4, show (48 * (c : ℝ) ^ 2) ^ 3 = 110592 * (c : ℝ) ^ 6 by ring]
  have hmax_le : max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) ≤
      110592 * (c : ℝ) ^ (6 : ℕ) := by
    refine max_le ?_ hc4_le
    have hnn : (0 : ℝ) ≤ (c : ℝ) ^ (6 : ℕ) := by positivity
    linarith only [hΔ_le, hnn]
  have hmax_pos : 0 < max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [freyCurve_Δ habc]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by positivity))
  have hlog_max := Real.log_le_log hmax_pos hmax_le
  rw [Real.log_mul (by norm_num) (pow_pos (by exact_mod_cast (by omega : 0 < c)) 6).ne',
      Real.log_pow, Nat.cast_ofNat] at hlog_max
  have hlog110k : Real.log (110592 : ℝ) ≤ 14 := by
    have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
    have h14 : (110592 : ℝ) ≤ Real.exp 14 := by
      calc (110592 : ℝ) ≤ (2.7 : ℝ) ^ 14 := by norm_num
        _ ≤ (Real.exp 1) ^ 14 := pow_le_pow_left₀ (by norm_num) he27 14
        _ = Real.exp 14 := by rw [← Real.exp_natCast_mul]; norm_num
    have := Real.log_le_log (by norm_num) h14; rwa [Real.log_exp] at this
  set X_R : ℝ := Real.log ((R_sq : ℝ) + 2) * ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2))
  have hXR_ge : (1 : ℝ) / 2 ≤ X_R := by
    set L : ℝ := Real.log ((R_sq : ℝ) + 2)
    set L2 : ℝ := log2R ((R_sq : ℝ) + 2)
    set L3 : ℝ := log3R ((R_sq : ℝ) + 2)
    have hL_ge1 : (1 : ℝ) ≤ L := by
      have h3 : Real.exp 1 ≤ (R_sq : ℝ) + 2 := by
        have : (1 : ℝ) ≤ (R_sq : ℝ) := by exact_mod_cast sqfullRad_pos (a * b * c)
        linarith only [this, Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
    have hL2_gt1 : 1 < L2 := log2R_gt_one_m116 _
    have hL3_gt1 : 1 < L3 := log3R_gt_one_m116 _
    have hL2_le_2L : L2 ≤ 2 * L := by
      dsimp only [L2, log2R]
      by_cases h : L ≤ 3
      · rw [max_eq_left h]
        have hlog3_le : Real.log 3 ≤ 2 := by
          have he : (3 : ℝ) ≤ Real.exp 2 := by
            have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h1; norm_num at h1; linarith only [h1]
          have := Real.log_le_log (by norm_num) he; rwa [Real.log_exp] at this
        linarith only [hlog3_le, hL_ge1]
      · push Not at h; rw [max_eq_right h.le]; exact le_trans (log_le_half_self_m116 (by linarith only [h])) (by linarith only [h])
    dsimp only [X_R]
    rw [← mul_div_assoc, le_div_iff₀ (by linarith only [hL2_gt1])]
    have h1 : (1 : ℝ) ≤ L3 ^ (3 : ℕ) := one_le_pow₀ hL3_gt1.le
    nlinarith only [hL2_le_2L, h1, hL_ge1]
  have h20_le : 20 ≤ Real.exp (20 * X_R) := by
    have h1 : (10 : ℝ) ≤ 20 * X_R := by linarith only [hXR_ge]
    have h2 : (20 : ℝ) ≤ Real.exp (10 : ℝ) := by
      have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h3; norm_num at h3; linarith only [h3]
    exact le_trans h2 (Real.exp_le_exp.mpr h1)
  have hLR_ge1 : (1 : ℝ) ≤ Real.log ((R : ℝ) + 2) := by
    have h3 : Real.exp 1 ≤ (R : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast rad_pos (a * b * c)
      linarith only [this, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have h1_le_exp : (1 : ℝ) ≤ Real.exp (C0 * X_R) * (Real.log ((R : ℝ) + 2)) ^ (3 : ℕ) := by
    have ha1 : (1 : ℝ) ≤ Real.exp (C0 * X_R) := Real.one_le_exp (by nlinarith only [hC0_pos, hXR_ge])
    have hb1 : (1 : ℝ) ≤ (Real.log ((R : ℝ) + 2)) ^ (3 : ℕ) := one_le_pow₀ hLR_ge1
    nlinarith only [ha1, hb1]
  have hmain' : Real.log (c : ℝ) ≤ Real.exp (C0 * X_R) * (Real.log ((R : ℝ) + 2)) ^ (3 : ℕ) := by
    simpa only [X_R, mul_assoc] using hmain
  calc Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)))
      ≤ 14 + 6 * Real.log (c : ℝ) := by linarith only [hlog_max, hlog110k]
    _ ≤ 14 + 6 * (Real.exp (C0 * X_R) * (Real.log ((R : ℝ) + 2)) ^ (3 : ℕ)) := by linarith only [hmain']
    _ ≤ 20 * (Real.exp (C0 * X_R) * (Real.log ((R : ℝ) + 2)) ^ (3 : ℕ)) := by linarith only [h1_le_exp]
    _ ≤ Real.exp (20 * X_R) * (Real.exp (C0 * X_R) * (Real.log ((R : ℝ) + 2)) ^ (3 : ℕ)) :=
        mul_le_mul_of_nonneg_right h20_le (by positivity)
    _ = (Real.exp (20 * X_R) * Real.exp (C0 * X_R)) * (Real.log ((R : ℝ) + 2)) ^ (3 : ℕ) := by ring
    _ = Real.exp ((C0 + 20) * Real.log ((R_sq : ℝ) + 2) *
          ((log3R ((R_sq : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_sq : ℝ) + 2))) * (Real.log ((R : ℝ) + 2)) ^ (3 : ℕ) := by
        rw [← Real.exp_add]; congr 2; dsimp only [X_R]; ring

end GlobalSquarefullBreakthrough

end AbcResearch
