import AbcResearch.Core.CarryLattice

/-!
# 모듈 3: 돌파구 2 — 쿠머 올림수-억제 및 외부 소수 강제 방출 정리 (`KummerEntropy.lean`)

크기 `c` 집합에서 크기 `a` 부분집합을 고르는 지시함수 `f : Fin c → Fin 2`의 개수 `c.choose a`에 대해,
쿠머 정리와 우리의 `0`-올림수 잠금 정리(`carry_eq_zero_of_pow_dvd_left` / `right`)를
전 소수에 걸쳐 동시에 결합한다.

## 주요 정리 (모두 `sorry` 없이 증명)
1. `choose_factorization_eq_card_carries` :
   소수 `p`와 `a + b = c`에 대해 `v_p(c.choose a)` = `p`진 올림수(`carry p a b i = 1`)의 총개수.
2. `choose_factorization_le_log` : 임의의 소수 `p`에 대해 `v_p(c.choose a) ≤ Nat.log p c`,
   따라서 `p ^ v_p(c.choose a) ≤ c`.
3. `pow_choose_mul_ordProj_le` : `p ∣ a` 또는 `p ∣ b`이면 하위 `v_p`자리 올림수가 전부 `0`으로
   잠기므로 `p ^ v_p(c.choose a) * p ^ v_p(a) ≤ c` (및 `b` 동일).
4. `chooseInternal_mul_chooseExternal` : `c.choose a = chooseInternal a b c * chooseExternal a b c`.
5. `kummer_carry_suppression` : **내부 소인수 억제 정리**
     `chooseInternal a b c * a * b ≤ c ^ (a * b * c).primeFactors.card`.
6. `external_prime_forcing` : **외부 소수 강제 방출 정리**
     `a * b * c.choose a ≤ c ^ (a * b * c).primeFactors.card * chooseExternal a b c`.
7. `exists_external_prime_dvd_choose` : `c ^ ω(abc) < a * b * c.choose a`이면
   `abc` 바깥의 외부 소수 `p ∤ abc`가 반드시 `c.choose a`를 나눈다!
-/

open Nat Finset

namespace AbcResearch

lemma carry_eq_one_iff {p a b i : ℕ} (hp : 0 < p) :
    carry p a b i = 1 ↔ p ^ i ≤ a % p ^ i + b % p ^ i := by
  have hpk : 0 < p ^ i := pow_pos hp i
  have ha : a % p ^ i < p ^ i := Nat.mod_lt a hpk
  have hb : b % p ^ i < p ^ i := Nat.mod_lt b hpk
  unfold carry
  constructor
  · intro h
    have hge : 1 ≤ (a % p ^ i + b % p ^ i) / p ^ i := by omega
    exact (Nat.le_div_iff_mul_le hpk).mp hge |> fun h1 => by simpa using h1
  · intro h
    have hle1 : (a % p ^ i + b % p ^ i) / p ^ i ≤ 1 := by
      have hlt : (a % p ^ i + b % p ^ i) / p ^ i < 2 :=
        (Nat.div_lt_iff_lt_mul hpk).mpr (by omega)
      omega
    have hge1 : 1 ≤ (a % p ^ i + b % p ^ i) / p ^ i :=
      (Nat.le_div_iff_mul_le hpk).mpr (by simpa using h)
    omega

/-- **정리 3.1 (쿠머 정리 — 우리의 `carry` 함수와 직결)**:
소수 `p`, `a + b = c`에 대해 `v_p(c.choose a)`는 `1 ≤ i ≤ log_p c` 범위에서
`carry p a b i = 1`인 자리의 개수와 정확히 같다. -/
theorem choose_factorization_eq_card_carries {p a b c : ℕ} (hp : p.Prime) (habc : a + b = c) :
    (c.choose a).factorization p =
      #{i ∈ Finset.Ico 1 (Nat.log p c + 1) | carry p a b i = 1} := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hle : a ≤ c := by omega
  have hne : c.choose a ≠ 0 := Nat.choose_ne_zero hle
  have hfac : (c.choose a).factorization p = multiplicity p (c.choose a) :=
    Nat.factorization_def (c.choose a) hp
  rw [hfac]
  have hkum := multiplicity_choose (p := p) (n := c) (k := a) (b := Nat.log p c + 1)
    hle (Nat.lt_succ_self (Nat.log p c))
  rw [hkum]
  have hsub : c - a = b := by omega
  rw [hsub]
  congr 1
  ext i
  simp only [Finset.mem_filter, carry_eq_one_iff hp.pos]

/-- **정리 3.2 (임의의 소수에 대한 상계)**: `v_p(c.choose a) ≤ log_p c` 및 `p ^ v_p(c.choose a) ≤ c`. -/
theorem choose_factorization_le_log {p a b c : ℕ} (hp : p.Prime) (habc : a + b = c) :
    (c.choose a).factorization p ≤ Nat.log p c := by
  rw [choose_factorization_eq_card_carries hp habc]
  calc
    #{i ∈ Finset.Ico 1 (Nat.log p c + 1) | carry p a b i = 1}
        ≤ #(Finset.Ico 1 (Nat.log p c + 1)) := Finset.card_filter_le _ _
    _ = Nat.log p c := by simp

theorem pow_choose_factorization_le {p a b c : ℕ} (hp : p.Prime) (hc : 0 < c) (habc : a + b = c) :
    p ^ (c.choose a).factorization p ≤ c := by
  calc
    p ^ (c.choose a).factorization p ≤ p ^ Nat.log p c :=
      Nat.pow_le_pow_right hp.pos (choose_factorization_le_log hp habc)
    _ ≤ c := Nat.pow_log_le_self p hc.ne'

/-- **정리 3.3 (0-올림수 잠금에 의한 내부 지수 억제 — 왼쪽 `a`)**:
`p ∣ a`이면 `v_p(a)`개의 하위 자리에서 올림수가 `0`으로 잠겨 삭제되므로
`v_p(c.choose a) + v_p(a) ≤ log_p c`, 즉 `p ^ v_p(c.choose a) * p ^ v_p(a) ≤ c`! -/
theorem choose_factorization_add_le_log_left {p a b c : ℕ} (hp : p.Prime)
    (ha : 0 < a) (habc : a + b = c) :
    (c.choose a).factorization p + a.factorization p ≤ Nat.log p c := by
  rw [choose_factorization_eq_card_carries hp habc]
  set e := a.factorization p
  have he_le : e ≤ Nat.log p c := by
    have hpe_le : p ^ e ≤ c := by
      have h1 : p ^ e ≤ a := Nat.le_of_dvd ha (Nat.ordProj_dvd a p)
      omega
    exact (Nat.le_log_iff_pow_le hp.one_lt (by omega : c ≠ 0)).mpr hpe_le
  have hsub : {i ∈ Finset.Ico 1 (Nat.log p c + 1) | carry p a b i = 1} ⊆
      Finset.Ico (e + 1) (Nat.log p c + 1) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    refine ⟨?_, hi.1.2⟩
    by_contra hlt
    push_neg at hlt
    have hi_le : i ≤ e := by omega
    have h0 := carry_eq_zero_of_pow_dvd_left (b := b) hp.pos (Nat.ordProj_dvd a p) hi_le
    omega
  have hcard : #{i ∈ Finset.Ico 1 (Nat.log p c + 1) | carry p a b i = 1} ≤
      #(Finset.Ico (e + 1) (Nat.log p c + 1)) := Finset.card_le_card hsub
  simp only [Nat.card_Ico] at hcard
  omega

theorem pow_choose_mul_ordProj_le_left {p a b c : ℕ} (hp : p.Prime)
    (ha : 0 < a) (habc : a + b = c) :
    p ^ (c.choose a).factorization p * p ^ a.factorization p ≤ c := by
  rw [← pow_add]
  calc
    p ^ ((c.choose a).factorization p + a.factorization p)
        ≤ p ^ Nat.log p c :=
      Nat.pow_le_pow_right hp.pos (choose_factorization_add_le_log_left hp ha habc)
    _ ≤ c := Nat.pow_log_le_self p (by omega)

theorem pow_choose_mul_ordProj_le_right {p a b c : ℕ} (hp : p.Prime)
    (hb : 0 < b) (habc : a + b = c) :
    p ^ (c.choose a).factorization p * p ^ b.factorization p ≤ c := by
  have hsymm : c.choose a = c.choose b := by
    have h : c - a = b := by omega
    rw [← Nat.choose_symm (by omega : a ≤ c), h]
  rw [hsymm]
  exact pow_choose_mul_ordProj_le_left hp hb (add_comm a b ▸ habc)

/-! ## 2. 이항계수의 내부/외부 소인수 분해와 외부 소수 강제 방출 정리 -/

/-- `c.choose a` 중 `abc`의 소인수들로 이루어진 내부 부분. -/
def chooseInternal (a b c : ℕ) : ℕ :=
  ∏ p ∈ (a * b * c).primeFactors, p ^ (c.choose a).factorization p

/-- `c.choose a` 중 `abc` 바깥의 새로운 외부 소수들로 이루어진 외부 부분. -/
def chooseExternal (a b c : ℕ) : ℕ :=
  ∏ p ∈ (c.choose a).primeFactors \ (a * b * c).primeFactors, p ^ (c.choose a).factorization p

/-- **정리 3.4**: `chooseInternal a b c * chooseExternal a b c = c.choose a`. -/
theorem chooseInternal_mul_chooseExternal {a b c : ℕ} (habc : a + b = c) :
    chooseInternal a b c * chooseExternal a b c = c.choose a := by
  have hne : c.choose a ≠ 0 := Nat.choose_ne_zero (by omega)
  unfold chooseInternal chooseExternal
  set S := (a * b * c).primeFactors
  set T := (c.choose a).primeFactors
  have h1 : ∏ p ∈ S, p ^ (c.choose a).factorization p =
      ∏ p ∈ S ∩ T, p ^ (c.choose a).factorization p := by
    symm
    refine Finset.prod_subset Finset.inter_subset_left fun p hpS hpNot => ?_
    have hpNotT : p ∉ T := fun hT => hpNot (Finset.mem_inter.mpr ⟨hpS, hT⟩)
    have hzero : (c.choose a).factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [T, Nat.support_factorization] using hpNotT)
    rw [hzero, pow_zero]
  have hdisj_ST : Disjoint (S ∩ T) (T \ S) :=
    Finset.disjoint_left.mpr fun p h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  rw [h1, ← Finset.prod_union hdisj_ST]
  have hunion : S ∩ T ∪ T \ S = T := by
    ext p
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [hunion]
  exact (Nat.prod_primeFactors_pow_factorization hne).symm

/-- **정리 3.5 (돌파구 2 — 쿠머 올림수-억제 정리)**:
서로소 양의 정수 `a + b = c`에 대해
`chooseInternal a b c * a * b ≤ c ^ ω(abc)`.
즉, `a * b`의 소수 거듭제곱이 내부 올림수 용량을 정확히 `a * b`배만큼 깎아내린다! -/
theorem kummer_carry_suppression {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (habc : a + b = c) :
    chooseInternal a b c * a * b ≤ c ^ (a * b * c).primeFactors.card := by
  have hc : 0 < c := by omega
  rcases coprime_triple_of_add hab habc with ⟨hac, hbc, hab_c⟩
  unfold chooseInternal
  have hpf : (a * b * c).primeFactors = a.primeFactors ∪ b.primeFactors ∪ c.primeFactors := by
    rw [hab_c.primeFactors_mul, hab.primeFactors_mul]
  have hdisj_ab : Disjoint a.primeFactors b.primeFactors := hab.disjoint_primeFactors
  have hdisj_abc : Disjoint (a.primeFactors ∪ b.primeFactors) c.primeFactors := by
    rw [← hab.primeFactors_mul]
    exact hab_c.disjoint_primeFactors
  rw [hpf, Finset.prod_union hdisj_abc, Finset.prod_union hdisj_ab]
  have hcard : (a.primeFactors ∪ b.primeFactors ∪ c.primeFactors).card =
      a.primeFactors.card + b.primeFactors.card + c.primeFactors.card := by
    rw [Finset.card_union_of_disjoint hdisj_abc, Finset.card_union_of_disjoint hdisj_ab]
  rw [hcard, pow_add, pow_add]
  have ha_eq : a = ∏ p ∈ a.primeFactors, p ^ a.factorization p :=
    Nat.prod_primeFactors_pow_factorization ha.ne'
  have hb_eq : b = ∏ p ∈ b.primeFactors, p ^ b.factorization p :=
    Nat.prod_primeFactors_pow_factorization hb.ne'
  have hA : (∏ p ∈ a.primeFactors, p ^ (c.choose a).factorization p) * a ≤
      c ^ a.primeFactors.card := by
    conv_lhs => arg 2; rw [ha_eq]
    rw [← Finset.prod_mul_distrib]
    calc
      ∏ p ∈ a.primeFactors, p ^ (c.choose a).factorization p * p ^ a.factorization p
          ≤ ∏ _p ∈ a.primeFactors, c :=
        Finset.prod_le_prod' fun p hp =>
          pow_choose_mul_ordProj_le_left (Nat.prime_of_mem_primeFactors hp) ha habc
      _ = c ^ a.primeFactors.card := Finset.prod_const c
  have hB : (∏ p ∈ b.primeFactors, p ^ (c.choose a).factorization p) * b ≤
      c ^ b.primeFactors.card := by
    conv_lhs => arg 2; rw [hb_eq]
    rw [← Finset.prod_mul_distrib]
    calc
      ∏ p ∈ b.primeFactors, p ^ (c.choose a).factorization p * p ^ b.factorization p
          ≤ ∏ _p ∈ b.primeFactors, c :=
        Finset.prod_le_prod' fun p hp =>
          pow_choose_mul_ordProj_le_right (Nat.prime_of_mem_primeFactors hp) hb habc
      _ = c ^ b.primeFactors.card := Finset.prod_const c
  have hC : (∏ p ∈ c.primeFactors, p ^ (c.choose a).factorization p) ≤
      c ^ c.primeFactors.card := by
    calc
      ∏ p ∈ c.primeFactors, p ^ (c.choose a).factorization p
          ≤ ∏ _p ∈ c.primeFactors, c :=
        Finset.prod_le_prod' fun p hp =>
          pow_choose_factorization_le (Nat.prime_of_mem_primeFactors hp) hc habc
      _ = c ^ c.primeFactors.card := Finset.prod_const c
  calc
    (∏ p ∈ a.primeFactors, p ^ (c.choose a).factorization p) *
        (∏ p ∈ b.primeFactors, p ^ (c.choose a).factorization p) *
        (∏ p ∈ c.primeFactors, p ^ (c.choose a).factorization p) * a * b
        = ((∏ p ∈ a.primeFactors, p ^ (c.choose a).factorization p) * a) *
          ((∏ p ∈ b.primeFactors, p ^ (c.choose a).factorization p) * b) *
          (∏ p ∈ c.primeFactors, p ^ (c.choose a).factorization p) := by ring
    _ ≤ c ^ a.primeFactors.card * c ^ b.primeFactors.card * c ^ c.primeFactors.card :=
      Nat.mul_le_mul (Nat.mul_le_mul hA hB) hC

/-- **정리 3.6 (외부 소수 강제 방출 정리)**:
`a * b * c.choose a ≤ c ^ ω(abc) * chooseExternal a b c`. -/
theorem external_prime_forcing {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (habc : a + b = c) :
    a * b * c.choose a ≤ c ^ (a * b * c).primeFactors.card * chooseExternal a b c := by
  have hsup := kummer_carry_suppression ha hb hab habc
  calc
    a * b * c.choose a
        = a * b * (chooseInternal a b c * chooseExternal a b c) := by
          rw [chooseInternal_mul_chooseExternal habc]
    _ = (chooseInternal a b c * a * b) * chooseExternal a b c := by ring
    _ ≤ c ^ (a * b * c).primeFactors.card * chooseExternal a b c :=
      Nat.mul_le_mul_right _ hsup

/-- **따름정리 3.7**: `c ^ ω(abc) < a * b * c.choose a`이면,
`abc`의 소인수가 아닌 **새로운 외부 소수 `p ∤ abc`**가 반드시 `c.choose a`를 나눈다! -/
theorem exists_external_prime_dvd_choose {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (habc : a + b = c)
    (hbig : c ^ (a * b * c).primeFactors.card < a * b * c.choose a) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ a * b * c ∧ p ∣ c.choose a := by
  have hforce := external_prime_forcing ha hb hab habc
  have hgt1 : 1 < chooseExternal a b c := by
    by_contra hle
    have hle1 : chooseExternal a b c ≤ 1 := by omega
    have hmul : c ^ (a * b * c).primeFactors.card * chooseExternal a b c ≤
        c ^ (a * b * c).primeFactors.card := by
      calc
        c ^ (a * b * c).primeFactors.card * chooseExternal a b c
            ≤ c ^ (a * b * c).primeFactors.card * 1 := Nat.mul_le_mul_left _ hle1
        _ = c ^ (a * b * c).primeFactors.card := mul_one _
    omega
  have hnonempty : ((c.choose a).primeFactors \ (a * b * c).primeFactors).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h1 : chooseExternal a b c = 1 := by
      unfold chooseExternal
      rw [hempty, Finset.prod_empty]
    omega
  rcases hnonempty with ⟨p, hp⟩
  rw [Finset.mem_sdiff] at hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp.1
  have hdvd : p ∣ c.choose a := Nat.dvd_of_mem_primeFactors hp.1
  have hnotdvd : ¬ p ∣ a * b * c := by
    intro h
    have habc_ne : a * b * c ≠ 0 := by
      have hc : 0 < c := by omega
      exact mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hc.ne'
    exact hp.2 (Nat.mem_primeFactors.mpr ⟨hprime, h, habc_ne⟩)
  exact ⟨p, hprime, hnotdvd, hdvd⟩

end AbcResearch
