import AbcResearch.Core.KummerEntropy

/-!
# 모듈 14: 올림수-계층 이동 및 잠금-자유 분해 정리 (`CarryHierarchy.lean`)

`CarryLattice.lean`의 `0`-잠금 / `1`-잠금과 `KummerEntropy.lean`의 쿠머 지수 정리를
**정확한 등식 수준**의 올림수-계층 이동 정리(Carry-Hierarchy Stratification)로 끌어올린다.

## 핵심 통찰
`a + b = c` (`gcd(a, b) = 1`)에서 소수 `p`의 거듭제곱 `p^e`가 `a`, `b`, `c` 중 하나를 나눌 때,
하위 `e`자리의 올림수는 완전히 잠기고(`0` 또는 `1`), 상위 자리 `e + j`의 올림수는
`p^e`로 나눈 몫 `(a / p^e, b / p^e)`의 `j`번째 올림수와 **정확히 일치**한다!

## 주요 정리 (모두 `sorry` 없이 증명)
1. `carry_shift_of_pow_dvd_left` / `right` :
   `p^e ∣ a` (또는 `b`)이면 모든 `j ∈ ℕ`에 대해
   `carry p a b (e + j) = carry p (a / p^e) (b / p^e) j`.
2. `carry_shift_of_exact_pow_dvd_add` :
   소수 `p`, 서로소 `a, b`, `e = (a + b).factorization p ≥ 1`일 때, 모든 `j ≥ 1`에 대해
   `carry p a b (e + j) = carry p (a / p^e) (b / p^e) j`.
3. `choose_factorization_eq_of_pow_dvd_left` / `right` :
   `p^e ∣ a`이면 `v_p(c.choose a) = v_p((c / p^e).choose (a / p^e))` (정확 등식!).
4. `choose_factorization_eq_exact_c` :
   `p ∣ c`이고 `gcd(a, b) = 1`, `e = v_p(c)`이면
   `v_p(c.choose a) = e + v_p((c / p^e - 1).choose (a / p^e))` (잠금 올림수 `e` + 자유 올림수 정확 분리!).
5. `c_dvd_choose_of_coprime` :
   `gcd(a, b) = 1`, `a + b = c` ⇒ `c ∣ c.choose a` (1-올림수 잠금으로부터 직접 증명).
6. `prime_pow_c_zero_free_carries` :
   `c = p^e`이고 `gcd(a, b) = 1`이면 `v_p(c.choose a) = e` (자유 올림수 = 0!).
7. `pow_choose_le_c_sub_ordProj` :
   `p ∣ c`이고 `c / p^{v_p(c)} > 1`이면 `p ^ v_p(c.choose a) ≤ c - p ^ v_p(c)` (엄밀 강화 상계!).
-/

open Nat Finset

namespace AbcResearch

/-! ## 1. 보조 산술 정리: 자릿수 이동과 로그 분해 -/

lemma mod_pow_add_eq {p n e j : ℕ} (hp : 0 < p) :
    n % p ^ (e + j) = p ^ e * ((n / p ^ e) % p ^ j) + n % p ^ e := by
  have hpe : 0 < p ^ e := pow_pos hp e
  have hpj : 0 < p ^ j := pow_pos hp j
  have h1 : n = p ^ e * (n / p ^ e) + n % p ^ e := (Nat.div_add_mod n (p ^ e)).symm
  have h2 : n / p ^ e = p ^ j * ((n / p ^ e) / p ^ j) + (n / p ^ e) % p ^ j :=
    (Nat.div_add_mod (n / p ^ e) (p ^ j)).symm
  have h3 : n = p ^ (e + j) * ((n / p ^ e) / p ^ j) +
      (p ^ e * ((n / p ^ e) % p ^ j) + n % p ^ e) := by
    rw [pow_add]
    calc
      n = p ^ e * (n / p ^ e) + n % p ^ e := h1
      _ = p ^ e * (p ^ j * ((n / p ^ e) / p ^ j) + (n / p ^ e) % p ^ j) + n % p ^ e := by
            congr 2
      _ = p ^ e * p ^ j * ((n / p ^ e) / p ^ j) + (p ^ e * ((n / p ^ e) % p ^ j) + n % p ^ e) := by ring
  have hlt : p ^ e * ((n / p ^ e) % p ^ j) + n % p ^ e < p ^ (e + j) := by
    have ha : (n / p ^ e) % p ^ j + 1 ≤ p ^ j := Nat.mod_lt _ hpj
    have hb : n % p ^ e < p ^ e := Nat.mod_lt _ hpe
    rw [pow_add]
    nlinarith
  conv_lhs => rw [h3]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

lemma log_eq_add_log_div {p c e : ℕ} (hp : 1 < p) (hle : p ^ e ≤ c) :
    Nat.log p c = e + Nat.log p (c / p ^ e) := by
  have hpe_pos : 0 < p ^ e := pow_pos (by omega) e
  have hq_pos : 0 < c / p ^ e := Nat.div_pos hle hpe_pos
  have hc_pos : 0 < c := lt_of_lt_of_le hpe_pos hle
  set L := Nat.log p (c / p ^ e)
  have hL1 : p ^ L ≤ c / p ^ e := Nat.pow_log_le_self p hq_pos.ne'
  have hL2 : c / p ^ e < p ^ (L + 1) := Nat.lt_pow_succ_log_self hp _
  have h1 : p ^ (e + L) ≤ c := by
    rw [pow_add, mul_comm]
    exact (Nat.le_div_iff_mul_le hpe_pos).mp hL1
  have h2 : c < p ^ (e + L + 1) := by
    have : e + L + 1 = (L + 1) + e := by omega
    rw [this, pow_add]
    exact (Nat.div_lt_iff_lt_mul hpe_pos).mp hL2
  exact (Nat.log_eq_iff (Or.inr ⟨hp, hc_pos.ne'⟩)).mpr ⟨h1, h2⟩

lemma log_sub_one_eq_of_not_dvd {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hnd : ¬ p ∣ m) :
    Nat.log p (m - 1) = Nat.log p m := by
  set L := Nat.log p m
  have hL1 : p ^ L ≤ m := Nat.pow_log_le_self p (by omega)
  have hL2 : m < p ^ (L + 1) := Nat.lt_pow_succ_log_self hp.one_lt m
  have hlt1 : p ^ L ≤ m - 1 := by
    rcases L with _ | L'
    · simp; omega
    · have hne : m ≠ p ^ (L' + 1) := by
        intro heq
        exact hnd (heq ▸ dvd_pow_self p (Nat.succ_ne_zero L'))
      omega
  have hlt2 : m - 1 < p ^ (L + 1) := by omega
  exact (Nat.log_eq_iff (Or.inr ⟨hp.one_lt, by omega⟩)).mpr ⟨hlt1, hlt2⟩

/-! ## 2. 올림수-계층 이동 정리 (Shift Identities) -/

/-- **정리 14.1A (왼쪽 0-잠금 올림수 이동)**:
`p^e ∣ a`이면 모든 `j ∈ ℕ`에 대해 `carry p a b (e + j) = carry p (a / p^e) (b / p^e) j`. -/
theorem carry_shift_of_pow_dvd_left {p a b e : ℕ} (hp : 0 < p) (hdvd : p ^ e ∣ a) (j : ℕ) :
    carry p a b (e + j) = carry p (a / p ^ e) (b / p ^ e) j := by
  unfold carry
  rw [mod_pow_add_eq hp, mod_pow_add_eq hp, Nat.mod_eq_zero_of_dvd hdvd, add_zero]
  have hpe : 0 < p ^ e := pow_pos hp e
  have hpj : 0 < p ^ j := pow_pos hp j
  have hrew : p ^ e * (a / p ^ e % p ^ j) + (p ^ e * (b / p ^ e % p ^ j) + b % p ^ e) =
      p ^ e * (a / p ^ e % p ^ j + b / p ^ e % p ^ j) + b % p ^ e := by ring
  rw [hrew, pow_add, ← Nat.div_div_eq_div_mul]
  have hdiv1 : (p ^ e * (a / p ^ e % p ^ j + b / p ^ e % p ^ j) + b % p ^ e) / p ^ e =
      a / p ^ e % p ^ j + b / p ^ e % p ^ j := by
    rw [Nat.mul_add_div hpe, Nat.div_eq_of_lt (Nat.mod_lt b hpe), add_zero]
  rw [hdiv1]

/-- **정리 14.1B (오른쪽 0-잠금 올림수 이동)**:
`p^e ∣ b`이면 모든 `j ∈ ℕ`에 대해 `carry p a b (e + j) = carry p (a / p^e) (b / p^e) j`. -/
theorem carry_shift_of_pow_dvd_right {p a b e : ℕ} (hp : 0 < p) (hdvd : p ^ e ∣ b) (j : ℕ) :
    carry p a b (e + j) = carry p (a / p ^ e) (b / p ^ e) j := by
  have hsym : ∀ x y k, carry p x y k = carry p y x k := fun x y k => by
    unfold carry; rw [add_comm]
  rw [hsym a b, hsym (a / p ^ e) (b / p ^ e)]
  exact carry_shift_of_pow_dvd_left hp hdvd j

/-- **정리 14.2 (`c = a + b`의 정확한 `p`-지수에서의 1-잠금 올림수 이동)**:
소수 `p`, 서로소 `a, b`, `a + b = c`, `e = c.factorization p ≥ 1`일 때,
하위 `e`자리는 전부 `1`로 잠기고, 모든 `j ≥ 1`에 대해
`carry p a b (e + j) = carry p (a / p^e) (b / p^e) j`이다! -/
theorem carry_shift_of_exact_pow_dvd_add {p a b c : ℕ} (hp : p.Prime)
    (hcop : a.Coprime b) (habc : a + b = c) (hc : 0 < c)
    (he : 1 ≤ c.factorization p) {j : ℕ} (hj : 1 ≤ j) :
    carry p a b (c.factorization p + j) =
      carry p (a / p ^ c.factorization p) (b / p ^ c.factorization p) j := by
  set e := c.factorization p
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
  have hpe_dvd_c : p ^ e ∣ c := Nat.ordProj_dvd c p
  -- p ∤ (c / p^e) (정확한 p-지수이므로!)
  have hp_ndvd_c' : ¬ p ∣ c / p ^ e := by
    intro hdiv
    have hpow : p ^ (e + 1) ∣ c := by
      rcases hdiv with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hc_eq : c = p ^ e * (c / p ^ e) := (Nat.mul_div_cancel' hpe_dvd_c).symm
      rw [pow_succ, mul_assoc, ← ht, ← hc_eq]
    have hle : e + 1 ≤ c.factorization p :=
      (hp.pow_dvd_iff_le_factorization hc.ne').mp hpow
    omega
  -- a % p^e + b % p^e = p^e (1-올림수 잠금!)
  have hmod_sum : a % p ^ e + b % p ^ e = p ^ e := by
    have hc1 : carry p a b e = 1 :=
      carry_eq_one_of_pow_dvd_add hp hcop (habc.symm ▸ hpe_dvd_c) he le_rfl
    have hEq := carry_add_mod p a b e
    rw [habc, Nat.mod_eq_zero_of_dvd hpe_dvd_c, hc1] at hEq
    omega
  -- 따라서 a / p^e + b / p^e + 1 = c / p^e
  have hq_sum : a / p ^ e + b / p ^ e + 1 = c / p ^ e := by
    have h1 : p ^ e * (a / p ^ e + b / p ^ e + 1) = p ^ e * (c / p ^ e) := by
      have ha := Nat.div_add_mod a (p ^ e)
      have hb := Nat.div_add_mod b (p ^ e)
      have hc' := Nat.mul_div_cancel' hpe_dvd_c
      linarith
    exact Nat.eq_of_mul_eq_mul_left hpe_pos h1
  -- a' % p^j + b' % p^j ≠ p^j - 1 (만약 같으면 p^j ∣ c / p^e 이고 j ≥ 1 이므로 p ∣ c / p^e 모순!)
  set a' := a / p ^ e
  set b' := b / p ^ e
  have hne_sub : a' % p ^ j + b' % p ^ j ≠ p ^ j - 1 := by
    intro heq
    have hsum_mod : (a' + b' + 1) % p ^ j = 0 := by
      have h1 : (a' + b' + 1) % p ^ j = (a' % p ^ j + b' % p ^ j + 1) % p ^ j := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [h1, heq, Nat.sub_add_cancel hpj_pos, Nat.mod_self]
    have hpj_dvd : p ^ j ∣ c / p ^ e := by
      rw [← hq_sum]
      exact Nat.dvd_of_mod_eq_zero hsum_mod
    have hp_dvd : p ∣ c / p ^ e := (dvd_pow_self p (by omega)).trans hpj_dvd
    exact hp_ndvd_c' hp_dvd
  -- 이제 carry p a b (e + j) 를 직접 계산!
  unfold carry
  rw [mod_pow_add_eq hp.pos, mod_pow_add_eq hp.pos]
  have hrew : p ^ e * (a' % p ^ j) + a % p ^ e + (p ^ e * (b' % p ^ j) + b % p ^ e) =
      p ^ e * (a' % p ^ j + b' % p ^ j + 1) := by
    linarith [hmod_sum]
  rw [hrew, pow_add, Nat.mul_div_mul_left _ _ hpe_pos]
  -- (a' % p^j + b' % p^j + 1) / p^j = (a' % p^j + b' % p^j) / p^j
  set S := a' % p ^ j + b' % p ^ j
  have hS_lt : S < 2 * p ^ j := by
    have ha' := Nat.mod_lt a' hpj_pos
    have hb' := Nat.mod_lt b' hpj_pos
    omega
  by_cases hS_ge : p ^ j ≤ S
  · have h1 : (S + 1) / p ^ j = 1 := by
      have hlt : S + 1 < 2 * p ^ j := by
        have ha' := Nat.mod_lt a' hpj_pos
        have hb' := Nat.mod_lt b' hpj_pos
        omega
      have hle1 : (S + 1) / p ^ j < 2 := (Nat.div_lt_iff_lt_mul hpj_pos).mpr hlt
      have hge1 : 1 ≤ (S + 1) / p ^ j := (Nat.le_div_iff_mul_le hpj_pos).mpr (by omega)
      omega
    have h2 : S / p ^ j = 1 := by
      have hle1 : S / p ^ j < 2 := (Nat.div_lt_iff_lt_mul hpj_pos).mpr hS_lt
      have hge1 : 1 ≤ S / p ^ j := (Nat.le_div_iff_mul_le hpj_pos).mpr (by omega)
      omega
    rw [h1, h2]
  · have hlt : S + 1 < p ^ j := by omega
    rw [Nat.div_eq_of_lt hlt, Nat.div_eq_of_lt (by omega)]

/-! ## 3. 쿠머 이항계수 정확 계층 분해 정리 -/

/-- **정리 14.3A (왼쪽 0-잠금 쿠머 정확 등식)**:
소수 `p`, `a + b = c`, `a > 0`, `p^e ∣ a`이면
`v_p(c.choose a) = v_p((c / p^e).choose (a / p^e))`. -/
theorem choose_factorization_eq_of_pow_dvd_left {p a b c e : ℕ} (hp : p.Prime)
    (ha : 0 < a) (habc : a + b = c) (hdvd : p ^ e ∣ a) :
    (c.choose a).factorization p = ((c / p ^ e).choose (a / p ^ e)).factorization p := by
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hle_a : p ^ e ≤ a := Nat.le_of_dvd ha hdvd
  have hle_c : p ^ e ≤ c := by omega
  have hdiv_add : a / p ^ e + b / p ^ e = c / p ^ e := by
    rw [← habc]
    rcases hdvd with ⟨k, rfl⟩
    rw [Nat.mul_div_cancel_left k hpe_pos, Nat.mul_add_div hpe_pos]
  rw [choose_factorization_eq_card_carries hp habc,
      choose_factorization_eq_card_carries hp hdiv_add]
  have hlog : Nat.log p c = e + Nat.log p (c / p ^ e) := log_eq_add_log_div hp.one_lt hle_c
  rw [hlog]
  -- 필터링된 집합 사이의 전단사 j ↦ e + j
  refine Finset.card_bij (fun i _ => i - e) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    rcases hi with ⟨⟨hi1, hi2⟩, hci⟩
    have hi_gt : e < i := by
      by_contra hle
      have hc0 := carry_eq_zero_of_pow_dvd_left (b := b) hp.pos hdvd (by omega : i ≤ e)
      omega
    have hshift := carry_shift_of_pow_dvd_left (b := b) hp.pos hdvd (i - e)
    rw [show e + (i - e) = i by omega] at hshift
    exact ⟨⟨by omega, by omega⟩, hshift.symm.trans hci⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi₁ hi₂
    have h1 : e < i₁ := by
      by_contra hle
      have := carry_eq_zero_of_pow_dvd_left (b := b) hp.pos hdvd (by omega : i₁ ≤ e)
      omega
    have h2 : e < i₂ := by
      by_contra hle
      have := carry_eq_zero_of_pow_dvd_left (b := b) hp.pos hdvd (by omega : i₂ ≤ e)
      omega
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    refine ⟨e + j, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [carry_shift_of_pow_dvd_left hp.pos hdvd j]
    exact hj.2

/-- **정리 14.3B (오른쪽 0-잠금 쿠머 정확 등식)**:
소수 `p`, `a + b = c`, `b > 0`, `p^e ∣ b`이면
`v_p(c.choose a) = v_p((c / p^e).choose (b / p^e))`. -/
theorem choose_factorization_eq_of_pow_dvd_right {p a b c e : ℕ} (hp : p.Prime)
    (hb : 0 < b) (habc : a + b = c) (hdvd : p ^ e ∣ b) :
    (c.choose a).factorization p = ((c / p ^ e).choose (b / p ^ e)).factorization p := by
  have hsym : c.choose a = c.choose b := by
    have hle : a ≤ c := by omega
    have hsub : c - a = b := by omega
    rw [← Nat.choose_symm hle, hsub]
  rw [hsym]
  exact choose_factorization_eq_of_pow_dvd_left hp hb (show b + a = c by omega) hdvd

/-- **정리 14.4 (잠금 올림수 vs 자유 올림수 정확 분리 정리)**:
소수 `p`, 서로소 `a, b`, `a + b = c`, `c > 0`, `e = c.factorization p ≥ 1`일 때,
`v_p(c.choose a) = e + v_p((c / p^e - 1).choose (a / p^e))`!
즉 `c`의 소인수 `p`에 대한 이항계수 지수는 정확히 **잠금 올림수 `e` + 자유 올림수**의 합이다. -/
theorem choose_factorization_eq_exact_c {p a b c : ℕ} (hp : p.Prime)
    (hcop : a.Coprime b) (habc : a + b = c) (hc : 0 < c) (he : 1 ≤ c.factorization p) :
    (c.choose a).factorization p =
      c.factorization p + ((c / p ^ c.factorization p - 1).choose (a / p ^ c.factorization p)).factorization p := by
  set e := c.factorization p
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hpe_dvd : p ^ e ∣ c := Nat.ordProj_dvd c p
  have hle_c : p ^ e ≤ c := Nat.le_of_dvd hc hpe_dvd
  have hc'_pos : 0 < c / p ^ e := Nat.div_pos hle_c hpe_pos
  have hmod_sum : a % p ^ e + b % p ^ e = p ^ e := by
    have hc1 : carry p a b e = 1 :=
      carry_eq_one_of_pow_dvd_add hp hcop (habc.symm ▸ hpe_dvd) he le_rfl
    have hEq := carry_add_mod p a b e
    rw [habc, Nat.mod_eq_zero_of_dvd hpe_dvd, hc1] at hEq
    omega
  have hq_sum : a / p ^ e + b / p ^ e = c / p ^ e - 1 := by
    have h1 : p ^ e * (a / p ^ e + b / p ^ e + 1) = p ^ e * (c / p ^ e) := by
      have ha := Nat.div_add_mod a (p ^ e)
      have hb := Nat.div_add_mod b (p ^ e)
      have hc' := Nat.mul_div_cancel' hpe_dvd
      linarith
    have h2 : a / p ^ e + b / p ^ e + 1 = c / p ^ e := Nat.eq_of_mul_eq_mul_left hpe_pos h1
    omega
  rw [choose_factorization_eq_card_carries hp habc,
      choose_factorization_eq_card_carries hp hq_sum]
  have hlog : Nat.log p c = e + Nat.log p (c / p ^ e) := log_eq_add_log_div hp.one_lt hle_c
  -- Ico 1 (log p c + 1) 를 잠금 구간 Ico 1 (e + 1) 과 자유 구간 Ico (e + 1) (log p c + 1) 로 분할!
  have hsplit : Finset.Ico 1 (Nat.log p c + 1) =
      Finset.Ico 1 (e + 1) ∪ Finset.Ico (e + 1) (Nat.log p c + 1) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Ico 1 (e + 1)) (Finset.Ico (e + 1) (Nat.log p c + 1)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_Ico] at h1 h2
    omega
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  -- 1) 잠금 구간의 크기 = e
  have hlock_card : #{i ∈ Finset.Ico 1 (e + 1) | carry p a b i = 1} = e := by
    have hfilt : {i ∈ Finset.Ico 1 (e + 1) | carry p a b i = 1} = Finset.Ico 1 (e + 1) := by
      rw [Finset.filter_eq_self]
      intro i hi
      simp only [Finset.mem_Ico] at hi
      exact carry_eq_one_of_pow_dvd_add hp hcop (habc.symm ▸ hpe_dvd) hi.1 (by omega)
    rw [hfilt]; simp
  rw [hlock_card]
  congr 1
  -- 2) 자유 구간의 크기 = #{j ∈ Ico 1 (log p (c / p^e - 1) + 1) | carry p (a / p^e) (b / p^e) j = 1}
  have hlog_eq : Nat.log p (c / p ^ e - 1) = Nat.log p (c / p ^ e) := by
    by_cases h1 : c / p ^ e = 1
    · simp [h1]
    · have hge2 : 2 ≤ c / p ^ e := by omega
      have hp_ndvd : ¬ p ∣ c / p ^ e := by
        intro hdiv
        have hpow : p ^ (e + 1) ∣ c := by
          rcases hdiv with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          have hc_eq : c = p ^ e * (c / p ^ e) := (Nat.mul_div_cancel' hpe_dvd).symm
          rw [pow_succ, mul_assoc, ← ht, ← hc_eq]
        have hle := (hp.pow_dvd_iff_le_factorization hc.ne').mp hpow
        omega
      exact log_sub_one_eq_of_not_dvd hp hge2 hp_ndvd
  rw [hlog, hlog_eq]
  refine Finset.card_bij (fun i _ => i - e) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    rcases hi with ⟨⟨hi1, hi2⟩, hci⟩
    have hj1 : 1 ≤ i - e := by omega
    have hshift := carry_shift_of_exact_pow_dvd_add hp hcop habc hc he hj1
    rw [show e + (i - e) = i by omega] at hshift
    exact ⟨⟨hj1, by omega⟩, hshift.symm.trans hci⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi₁ hi₂
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    refine ⟨e + j, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [carry_shift_of_exact_pow_dvd_add hp hcop habc hc he hj.1.1]
    exact hj.2

/-! ## 4. 직접 따름정리: 강제 나눗셈, 소수 거듭제곱 무-자유올림수, 엄밀 상계 -/

/-- **따름정리 14.5 (`1`-올림수 잠금으로부터의 강제 나눗셈)**:
서로소 `a, b`와 `a + b = c`에 대해 `c ∣ c.choose a`! -/
theorem c_dvd_choose_of_coprime {a b c : ℕ} (hcop : a.Coprime b) (habc : a + b = c) :
    c ∣ c.choose a := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    simp at hcop
  have hchoose_ne : c.choose a ≠ 0 := Nat.choose_ne_zero (by omega)
  rw [← Nat.factorization_le_iff_dvd hc.ne' hchoose_ne]
  intro p
  by_cases hpc : p ∣ c
  · by_cases hp : p.Prime
    · have he : 1 ≤ c.factorization p := by
        have hne : c.factorization p ≠ 0 :=
          (hp.dvd_iff_one_le_factorization hc.ne').mp hpc |> Nat.pos_iff_ne_zero.mp
        omega
      rw [choose_factorization_eq_exact_c hp hcop habc hc he]
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime c hp]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_dvd hpc]
    exact Nat.zero_le _

/-- **따름정리 14.6 (소수 거듭제곱 `c = p^e`의 자유 올림수 완전 소멸)**:
`c = p^e` (`e ≥ 1`), 서로소 `a, b`, `a + b = p^e`이면 `v_p(c.choose a) = e` (자유 올림수 = 0!). -/
theorem prime_pow_c_zero_free_carries {p a b e : ℕ} (hp : p.Prime)
    (hcop : a.Coprime b) (habc : a + b = p ^ e) (he : 1 ≤ e) :
    ((p ^ e).choose a).factorization p = e := by
  have hc : 0 < p ^ e := pow_pos hp.pos e
  have hfac : (p ^ e).factorization p = e := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
  have he' : 1 ≤ (p ^ e).factorization p := by rwa [hfac]
  rw [choose_factorization_eq_exact_c hp hcop habc hc he', hfac, Nat.div_self hc]
  have ha_lt : a < p ^ e := by
    by_contra hge
    have ha_eq : a = p ^ e := by omega
    have hb0 : b = 0 := by omega
    subst ha_eq; subst hb0
    have hp1 : p ^ e = 1 := by simpa using hcop
    have hgt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
    omega
  rw [Nat.div_eq_of_lt ha_lt]
  simp

/-- **따름정리 14.7 (잠금-자유 분해로부터의 엄밀 강화 상계)**:
소수 `p ∣ c`, 서로소 `a, b`, `a + b = c`, `c / p^{v_p(c)} ≥ 2`이면
`p ^ v_p(c.choose a) ≤ c - p ^ v_p(c)`! (기존 `≤ c`보다 정확히 `p^{v_p(c)}`만큼 엄밀 강화!) -/
theorem pow_choose_le_c_sub_ordProj {p a b c : ℕ} (hp : p.Prime)
    (hcop : a.Coprime b) (habc : a + b = c) (hc : 0 < c)
    (he : 1 ≤ c.factorization p) (hgt : 2 ≤ c / p ^ c.factorization p) :
    p ^ (c.choose a).factorization p ≤ c - p ^ c.factorization p := by
  set e := c.factorization p
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hpe_dvd : p ^ e ∣ c := Nat.ordProj_dvd c p
  have hmod_sum : a % p ^ e + b % p ^ e = p ^ e := by
    have hc1 : carry p a b e = 1 :=
      carry_eq_one_of_pow_dvd_add hp hcop (habc.symm ▸ hpe_dvd) he le_rfl
    have hEq := carry_add_mod p a b e
    rw [habc, Nat.mod_eq_zero_of_dvd hpe_dvd, hc1] at hEq
    omega
  have hq_sum : a / p ^ e + b / p ^ e = c / p ^ e - 1 := by
    have h1 : p ^ e * (a / p ^ e + b / p ^ e + 1) = p ^ e * (c / p ^ e) := by
      have ha := Nat.div_add_mod a (p ^ e)
      have hb := Nat.div_add_mod b (p ^ e)
      have hc' := Nat.mul_div_cancel' hpe_dvd
      linarith
    have h2 : a / p ^ e + b / p ^ e + 1 = c / p ^ e := Nat.eq_of_mul_eq_mul_left hpe_pos h1
    omega
  rw [choose_factorization_eq_exact_c hp hcop habc hc he, pow_add]
  have hfree : p ^ ((c / p ^ e - 1).choose (a / p ^ e)).factorization p ≤ c / p ^ e - 1 :=
    pow_choose_factorization_le hp (by omega) hq_sum
  calc
    p ^ e * p ^ ((c / p ^ e - 1).choose (a / p ^ e)).factorization p
        ≤ p ^ e * (c / p ^ e - 1) := Nat.mul_le_mul_left _ hfree
    _ = p ^ e * (c / p ^ e) - p ^ e := by rw [Nat.mul_sub_left_distrib, mul_one]
    _ = c - p ^ e := by rw [Nat.mul_div_cancel' hpe_dvd]

end AbcResearch
