import AbcResearch.Baker.SquarefreeBaseCExpArchimedeanBaker
import AbcResearch.Baker.SquarefreeBaseCExpPadicBaker
import AbcResearch.AbcBounds.GlobalSquarefullRadicalSharpSubpolynomialAbc

/-!
# 모듈 117: 무제곱 기저 페르마-카탈랑-빌 다항로그 `abc` 및 지수 스펙트럼 축약 정리

모듈 114(`SquarefreeBaseCExpArchimedeanBaker`), 모듈 115(`SquarefreeBaseCExpPadicBaker`),
모듈 116(`GlobalSquarefullRadicalSharpSubpolynomialAbc`)의 무제곱 기저 Matveev 엔진을
**지수 스펙트럼 묶기(Valuation-Spectrum Bundling)** 및 **2진/최소소인수 LTE + $p$-진 + 아르키메데스 Matveev 융합**과
결합하여, 일반화된 페르마-카탈랑-빌 방정식 $x^p + y^q = z^r$ 및 $A x^p + B y^q = C z^r$에 대한
**전역 순수 다항로그 상계** 및 **1승 $\log_3/\log_2$ 전역 $R_{\mathrm{sq}}(xyz)$ 상계**를 무조건 증명한다.

## 핵심 주정리
1. `unconditional_polylog_fermat_catalan_squarefree_bases`:
   임의의 무제곱 서로소 $x, y, z \ge 1$ ($\omega(x), \omega(y), \omega(z)$ 모두 완전 무제한!)과
   임의의 $p, q, r \ge 1$에 대해 $x^p + y^q = z^r$이면:
   $$\log(z^r) \le C \cdot (\log(x y z + 2))^3 \cdot (\log_2(x y z + 2))^3.$$
2. `unconditional_polylog_exponent_bound_fermat_catalan_squarefree_bases`:
   $x, y, z \ge 2$ 무제곱 서로소, $x^p + y^q = z^r$이면 세 지수 모두 동시에:
   $$\max(p, q, r) \le C \cdot (\log(x y z + 2))^3 \cdot (\log_2(x y z + 2))^3.$$
3. `unconditional_global_squarefullBaseRadical_fermat_catalan_log3_abc`:
   **임의의**(비무제곱 포함!) 서로소 $x, y, z \ge 1$과 $x^p + y^q = z^r$에 대해:
   $$\log(z^r) \le \exp\!\left(C \cdot \frac{\log(R_{\mathrm{sq}}(x y z) + 2) \cdot \log_3(R_{\mathrm{sq}}(x y z) + 2)}{\log_2(R_{\mathrm{sq}}(x y z) + 2)}\right)
     \cdot (\log(\operatorname{rad}(x y z) + 2))^2 \cdot \log(x y z + 2) \cdot (\log_2(x y z + 2))^3.$$
   ($R_{\mathrm{sq}}(x^p y^q z^r)$가 아닌 훨씬 작은 $R_{\mathrm{sq}}(xyz)$에 의존하며, $(\log_3)^3$가 아닌 **1승 $\log_3$**!)
4. `unconditional_polylog_fermat_catalan_of_bounded_valuation_spectrum`:
   지수 스펙트럼 크기 $|\mathrm{Spec}(x)|, |\mathrm{Spec}(y)|, |\mathrm{Spec}(z)| \le K$인 임의의 서로소 $x^p + y^q = z^r$
   (제곱충만 소인수 개수마저 무제한!)에서:
   $$\log(z^r) \le \exp(C \cdot K \cdot \log(K + 2)) \cdot (\log(\operatorname{rad}(x y z) + 2))^{2 K} \cdot \log(x y z + 2) \cdot (\log_2(x y z + 2))^3.$$
5. `unconditional_polylog_generalized_fermat_catalan_with_coefficients`:
   임의의 무제곱 계수 $A, B, C$와 무제곱 기저 $x, y, z$ ($A x, B y$ 서로소, $A \perp x$, $B \perp y$, $C \perp z$,
   $A x^p + B y^q = C z^r$) 및 임의의 소수 $\ell \mid x y z$에 대해:
   $$\log(C z^r) \le C_0 \cdot \ell \cdot (\log(A B C x y z + 2))^5 \cdot (\log_2(A B C x y z + 2))^3.$$
-/

open scoped BigOperators

namespace AbcResearch

/-! ### 1절: 통일된 LTE 보조정리, 로그 부트스트랩, 및 지수 스펙트럼 묶기 -/

section LteAndBootstrap

private lemma lte_geom_sum_not_dvd_sq {p a : ℕ} (hp : p.Prime)
    (h1 : p ∣ a - 1) (h2 : p = 2 → 4 ∣ a - 1) (ha : 1 ≤ a) :
    ¬ (p ^ 2 ∣ ∑ j ∈ Finset.range p, a ^ j) := by
  obtain ⟨t, ht⟩ := h1
  have ha_eq : a = 1 + p * t := by omega
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨s, hs⟩ := h2 rfl
    have ha4 : a = 1 + 4 * s := by omega
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one]
    rw [ha4]
    intro h4
    omega
  · -- Odd prime `p`: for every `j`, `(1 + p * t)^j ≡ 1 + j * p * t (mod p^2)`
    have hpow_mod : ∀ j : ℕ, (1 + p * t) ^ j % (p ^ 2) = (1 + j * p * t) % (p ^ 2) := by
      intro j
      induction j with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod]
        have hexp : (1 + n * p * t) * (1 + p * t) = (1 + (n + 1) * p * t) + (n * t * t) * p ^ 2 := by ring
        rw [hexp, Nat.add_mul_mod_self_right]
    have hsum_mod : (∑ j ∈ Finset.range p, a ^ j) % (p ^ 2) =
        (∑ j ∈ Finset.range p, (1 + j * p * t)) % (p ^ 2) := by
      rw [ha_eq, Finset.sum_nat_mod]
      conv_rhs => rw [Finset.sum_nat_mod]
      congr 1
      exact Finset.sum_congr rfl fun j _ => hpow_mod j
    have hsum_eval : ∑ j ∈ Finset.range p, (1 + j * p * t) =
        p + (∑ j ∈ Finset.range p, j) * (p * t) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
          Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have h2_dvd : 2 ∣ p - 1 := by
      obtain ⟨k, hk⟩ := hp_odd
      exact ⟨k, by omega⟩
    obtain ⟨k, hk⟩ := h2_dvd
    have htri : ∑ j ∈ Finset.range p, j = p * k := by
      have h1 := Finset.sum_range_id_mul_two p
      rw [hk] at h1
      nlinarith only [h1]
    have hsum_eq : ∑ j ∈ Finset.range p, (1 + j * p * t) = p + (k * t) * p ^ 2 := by
      rw [hsum_eval, htri]; ring
    rw [hsum_eq, Nat.add_mul_mod_self_right] at hsum_mod
    have hp_lt_sq : p < p ^ 2 := by
      have hp2' := hp.two_le
      nlinarith
    rw [Nat.mod_eq_of_lt hp_lt_sq] at hsum_mod
    intro hdvd
    have h0 : (∑ j ∈ Finset.range p, a ^ j) % (p ^ 2) = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hsum_mod] at h0
    exact hp.ne_zero h0

private lemma factorization_pow_sub_one_le {p a : ℕ} (hp : p.Prime)
    (ha : 2 ≤ a) (h1 : p ∣ a - 1) (h2 : p = 2 → 4 ∣ a - 1) :
    ∀ m : ℕ, 1 ≤ m →
      (a ^ m - 1).factorization p ≤ (a - 1).factorization p + m.factorization p := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hpow_ge : 2 ≤ a ^ m := le_trans ha (Nat.le_self_pow (by omega) a)
    by_cases hpm : p ∣ m
    · obtain ⟨m', hm'⟩ := hpm
      have hm'_pos : 1 ≤ m' := by
        rcases eq_or_ne m' 0 with rfl | hne
        · simp at hm'; omega
        · omega
      have hm'_lt : m' < m := by
        have hp2 := hp.two_le
        nlinarith
      have hb_ge2 : 2 ≤ a ^ m' := le_trans ha (Nat.le_self_pow (by omega) a)
      have hb_dvd1 : p ∣ a ^ m' - 1 := dvd_trans h1 (by
        have h := Nat.sub_dvd_pow_sub_pow a 1 m'
        simpa only [one_pow] using h)
      have hb_dvd2 : p = 2 → 4 ∣ a ^ m' - 1 := fun hp2 => dvd_trans (h2 hp2) (by
        have h := Nat.sub_dvd_pow_sub_pow a 1 m'
        simpa only [one_pow] using h)
      have hfactor : a ^ m - 1 = (a ^ m' - 1) * ∑ j ∈ Finset.range p, (a ^ m') ^ j := by
        rw [hm', mul_comm, pow_mul]
        have hz : ((a ^ m' : ℤ) ^ p - 1) = ((a ^ m' : ℤ) - 1) * ∑ j ∈ Finset.range p, (a ^ m' : ℤ) ^ j := by
          have := geom_sum_mul (a ^ m' : ℤ) p
          linarith only [this]
        have h1' : (((a ^ m') ^ p - 1 : ℕ) : ℤ) = ((a ^ m' : ℤ) ^ p - 1) := by
          rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; push_cast; rfl
        have h2' : (((a ^ m' - 1) * ∑ j ∈ Finset.range p, (a ^ m') ^ j : ℕ) : ℤ) =
            ((a ^ m' : ℤ) - 1) * ∑ j ∈ Finset.range p, (a ^ m' : ℤ) ^ j := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; rfl
        exact_mod_cast (h1'.trans (hz.trans h2'.symm))
      have hgeom_pos : ∑ j ∈ Finset.range p, (a ^ m') ^ j ≠ 0 := by
        have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
        have hge : (a ^ m') ^ 0 ≤ ∑ j ∈ Finset.range p, (a ^ m') ^ j :=
          Finset.single_le_sum (f := fun j => (a ^ m') ^ j) (fun _ _ => Nat.zero_le _) h0
        simp only [pow_zero] at hge
        omega
      have hnot_sq := lte_geom_sum_not_dvd_sq hp hb_dvd1 hb_dvd2 (by omega)
      have hval_geom : (∑ j ∈ Finset.range p, (a ^ m') ^ j).factorization p ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hdvd : p ^ 2 ∣ ∑ j ∈ Finset.range p, (a ^ m') ^ j :=
          (hp.pow_dvd_iff_le_factorization hgeom_pos).mpr (by omega)
        exact hnot_sq hdvd
      rw [hfactor, Nat.factorization_mul (by omega) hgeom_pos, Finsupp.add_apply,
          hm', Nat.factorization_mul hp.ne_zero (by omega), Finsupp.add_apply,
          hp.factorization_self]
      have hih := ih m' hm'_lt hm'_pos
      omega
    · have hfactor : a ^ m - 1 = (a - 1) * ∑ j ∈ Finset.range m, a ^ j := by
        have hz : ((a : ℤ) ^ m - 1) = ((a : ℤ) - 1) * ∑ j ∈ Finset.range m, (a : ℤ) ^ j := by
          have := geom_sum_mul (a : ℤ) m
          linarith only [this]
        have h1' : ((a ^ m - 1 : ℕ) : ℤ) = ((a : ℤ) ^ m - 1) := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        have h2' : (((a - 1) * ∑ j ∈ Finset.range m, a ^ j : ℕ) : ℤ) =
            ((a : ℤ) - 1) * ∑ j ∈ Finset.range m, (a : ℤ) ^ j := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; rfl
        exact_mod_cast (h1'.trans (hz.trans h2'.symm))
      have hgeom_pos : ∑ j ∈ Finset.range m, a ^ j ≠ 0 := by
        have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
        have hge : a ^ 0 ≤ ∑ j ∈ Finset.range m, a ^ j :=
          Finset.single_le_sum (f := fun j => a ^ j) (fun _ _ => Nat.zero_le _) h0
        simp only [pow_zero] at hge
        omega
      have hnot_p : ¬ (p ∣ ∑ j ∈ Finset.range m, a ^ j) := by
        obtain ⟨t, ht⟩ := h1
        have ha_eq : a = 1 + p * t := by omega
        have hpow1 : ∀ j : ℕ, a ^ j % p = 1 % p := fun j => by
          rw [ha_eq, Nat.pow_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.one_lt, one_pow, Nat.mod_eq_of_lt hp.one_lt]
        have hsum_mod : (∑ j ∈ Finset.range m, a ^ j) % p = m % p := by
          rw [Finset.sum_nat_mod]
          have h1' : ∑ j ∈ Finset.range m, a ^ j % p = ∑ _j ∈ Finset.range m, (1 % p) :=
            Finset.sum_congr rfl fun j _ => hpow1 j
          rw [h1', Finset.sum_const, Finset.card_range, smul_eq_mul,
              Nat.mod_eq_of_lt hp.one_lt, mul_one]
        intro hdvd
        have h0 := Nat.mod_eq_zero_of_dvd hdvd
        rw [hsum_mod] at h0
        exact hpm (Nat.dvd_of_mod_eq_zero h0)
      rw [hfactor, Nat.factorization_mul (by omega) hgeom_pos, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnot_p, add_zero]
      exact Nat.le_add_right _ _

/-- **통일된 LTE 상계 (`unified_lte_pow_pm_one_bound`)**:
임의의 소수 $\ell \ge 2$, $\ell \nmid y$인 $y \ge 2$, 그리고 $q \ge 1$에 대해
$\ell^V \mid (y^q - 1)$ 또는 $\ell^V \mid (y^q + 1)$이면:
$$V \cdot \log \ell \le \ell \cdot \log y + \log(2 q).$$ -/
theorem unified_lte_pow_pm_one_bound {ℓ y q V : ℕ} (hℓ : ℓ.Prime)
    (hy : 2 ≤ y) (hnd : ¬ ℓ ∣ y) (hq : 1 ≤ q)
    (hdvd : ((ℓ : ℤ) ^ V) ∣ ((y : ℤ) ^ q - 1) ∨ ((ℓ : ℤ) ^ V) ∣ ((y : ℤ) ^ q + 1)) :
    (V : ℝ) * Real.log (ℓ : ℝ) ≤ (ℓ : ℝ) * Real.log (y : ℝ) + Real.log ((2 * q : ℕ) : ℝ) := by
  have hdvd_2q_int : ((ℓ : ℤ) ^ V) ∣ ((y : ℤ) ^ (2 * q) - 1) := by
    have hfac : (y : ℤ) ^ (2 * q) - 1 = ((y : ℤ) ^ q - 1) * ((y : ℤ) ^ q + 1) := by
      rw [mul_comm, pow_mul]; ring
    rw [hfac]
    rcases hdvd with h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  let k : ℕ := if ℓ = 2 then 2 else ℓ - 1
  have hk_pos : 1 ≤ k := by dsimp only [k]; split_ifs <;> have := hℓ.two_le <;> omega
  have hk_le : k ≤ ℓ := by dsimp only [k]; split_ifs <;> omega
  have ha_ge2 : 2 ≤ y ^ k := le_trans hy (Nat.le_self_pow (by omega) y)
  have hdvd_k_int : ((ℓ : ℤ) ^ V) ∣ (((y ^ k : ℕ) : ℤ) ^ (2 * q) - 1) := by
    have h1 : ((y : ℤ) ^ (2 * q) - 1) ∣ (((y : ℤ) ^ (2 * q)) ^ k - 1) := by
      simpa only [one_pow] using sub_dvd_pow_sub_pow ((y : ℤ) ^ (2 * q)) 1 k
    have h2 : (((y : ℤ) ^ (2 * q)) ^ k - 1) = (((y ^ k : ℕ) : ℤ) ^ (2 * q) - 1) := by
      push_cast; rw [← pow_mul, ← pow_mul, mul_comm]
    rw [← h2]; exact dvd_trans hdvd_2q_int h1
  have hdvd_nat : ℓ ^ V ∣ (y ^ k) ^ (2 * q) - 1 := by
    have hsub : ((((y ^ k) ^ (2 * q) - 1 : ℕ) : ℤ)) = (((y ^ k : ℕ) : ℤ) ^ (2 * q) - 1) := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; push_cast; rfl
    rw [← hsub] at hdvd_k_int
    exact_mod_cast hdvd_k_int
  have h1 : ℓ ∣ y ^ k - 1 := by
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2
      have hk2 : k = 2 := rfl
      rw [hk2]
      have hodd : y % 2 = 1 := by omega
      have hsq : y ^ 2 % 2 = 1 := by rw [pow_two, Nat.mul_mod, hodd]
      omega
    · have hk_eq : k = ℓ - 1 := if_neg hℓ2
      rw [hk_eq]
      have : Fact ℓ.Prime := ⟨hℓ⟩
      have hnz : (y : ZMod ℓ) ≠ 0 := by
        intro h0; exact hnd ((ZMod.natCast_eq_zero_iff y ℓ).mp h0)
      have hflt : (y : ZMod ℓ) ^ (ℓ - 1) = 1 := ZMod.pow_card_sub_one_eq_one hnz
      have h0 : ((y ^ (ℓ - 1) - 1 : ℕ) : ZMod ℓ) = 0 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one, hflt, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ _).mp h0
  have h2 : ℓ = 2 → 4 ∣ y ^ k - 1 := fun hℓ2 => by
    subst hℓ2
    have hk2 : k = 2 := rfl
    rw [hk2]
    have hodd : y % 2 = 1 := by omega
    have h4 : (y % 4 = 1 ∨ y % 4 = 3) := by omega
    rcases h4 with h | h
    · have : y ^ 2 % 4 = 1 := by rw [pow_two, Nat.mul_mod, h]
      omega
    · have : y ^ 2 % 4 = 1 := by rw [pow_two, Nat.mul_mod, h]
      omega
  have hpow_ne0 : (y ^ k) ^ (2 * q) - 1 ≠ 0 := by
    have hge : 2 ≤ (y ^ k) ^ (2 * q) := le_trans ha_ge2 (Nat.le_self_pow (by omega) _)
    omega
  have hV_le_val : V ≤ ((y ^ k) ^ (2 * q) - 1).factorization ℓ :=
    (hℓ.pow_dvd_iff_le_factorization hpow_ne0).mp hdvd_nat
  have hlte := factorization_pow_sub_one_le hℓ ha_ge2 h1 h2 (2 * q) (by omega)
  have hV_le : V ≤ (y ^ k - 1).factorization ℓ + (2 * q).factorization ℓ := le_trans hV_le_val hlte
  have hlogℓ_nn : 0 ≤ Real.log (ℓ : ℝ) := Real.log_nonneg (by exact_mod_cast hℓ.one_lt.le)
  have hval1 : ((y ^ k - 1).factorization ℓ : ℝ) * Real.log (ℓ : ℝ) ≤ (k : ℝ) * Real.log (y : ℝ) := by
    have hdvd1 : ℓ ^ (y ^ k - 1).factorization ℓ ∣ y ^ k - 1 := Nat.ordProj_dvd (y ^ k - 1) ℓ
    have hle1 : ℓ ^ (y ^ k - 1).factorization ℓ ≤ y ^ k :=
      le_trans (Nat.le_of_dvd (by omega) hdvd1) (Nat.sub_le _ _)
    have hlog := Real.log_le_log (pow_pos (by exact_mod_cast hℓ.pos) _)
      (by exact_mod_cast hle1 : ((ℓ : ℝ) ^ (y ^ k - 1).factorization ℓ) ≤ (y : ℝ) ^ k)
    rwa [Real.log_pow, Real.log_pow] at hlog
  have hval2 : ((2 * q).factorization ℓ : ℝ) * Real.log (ℓ : ℝ) ≤ Real.log ((2 * q : ℕ) : ℝ) := by
    have hdvd2 : ℓ ^ (2 * q).factorization ℓ ∣ 2 * q := Nat.ordProj_dvd (2 * q) ℓ
    have hle2 : ℓ ^ (2 * q).factorization ℓ ≤ 2 * q := Nat.le_of_dvd (by omega) hdvd2
    have hlog := Real.log_le_log (pow_pos (by exact_mod_cast hℓ.pos) _)
      (by exact_mod_cast hle2 : ((ℓ : ℝ) ^ (2 * q).factorization ℓ) ≤ ((2 * q : ℕ) : ℝ))
    rwa [Real.log_pow] at hlog
  have hk_log : (k : ℝ) * Real.log (y : ℝ) ≤ (ℓ : ℝ) * Real.log (y : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ y)))
  have hV_r : (V : ℝ) ≤ ((y ^ k - 1).factorization ℓ : ℝ) + ((2 * q).factorization ℓ : ℝ) := by exact_mod_cast hV_le
  calc (V : ℝ) * Real.log (ℓ : ℝ)
      ≤ (((y ^ k - 1).factorization ℓ : ℝ) + ((2 * q).factorization ℓ : ℝ)) * Real.log (ℓ : ℝ) :=
        mul_le_mul_of_nonneg_right hV_r hlogℓ_nn
    _ = ((y ^ k - 1).factorization ℓ : ℝ) * Real.log (ℓ : ℝ) + ((2 * q).factorization ℓ : ℝ) * Real.log (ℓ : ℝ) := by ring
    _ ≤ (ℓ : ℝ) * Real.log (y : ℝ) + Real.log ((2 * q : ℕ) : ℝ) := by linarith only [hval1, hval2, hk_log]

/-- 로그 3승 부트스트랩 보조정리: $H \ge 0$, $A \ge 2$, $H \le A \cdot (\log(H + 2))^3$이면
$H \le 8000 \cdot A \cdot (\log(A + 2))^3$. -/
theorem bootstrap_log_cube_m117 {H A : ℝ} (hH : 0 ≤ H) (hA : 2 ≤ A)
    (hle : H ≤ A * (Real.log (H + 2)) ^ (3 : ℕ)) :
    H ≤ 8000 * A * (Real.log (A + 2)) ^ (3 : ℕ) := by
  have hlogA_pos : 0 < Real.log (A + 2) := Real.log_pos (by linarith only [hA])
  have hlogA_ge1 : 1 ≤ Real.log (A + 2) := by
    have h4 : Real.exp 1 ≤ A + 2 := by linarith only [hA, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
  by_cases hH1 : H ≤ 1
  · have h1 : (1 : ℝ) ≤ (Real.log (A + 2)) ^ (3 : ℕ) := one_le_pow₀ hlogA_ge1
    nlinarith only [hH1, hA, h1]
  · push Not at hH1
    have hH_pos : 0 < H := by linarith only [hH1]
    -- Show `Real.log (H + 2) ≤ 12 * H ^ (1 / 12 : ℝ)`!
    have hlogH_rpow : Real.log (H + 2) ≤ 12 * H ^ ((1 : ℝ) / 12) := by
      have hH2_le : H + 2 ≤ 3 * H := by linarith only [hH1]
      have h1 : Real.log ((3 * H) ^ ((1 : ℝ) / 12)) ≤ (3 * H) ^ ((1 : ℝ) / 12) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity) _)
      rw [Real.log_rpow (by positivity)] at h1
      have h312 : (3 : ℝ) ^ ((1 : ℝ) / 12) ≤ 2 := by
        rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (show (0 : ℝ) < 12 by norm_num),
            ← Real.rpow_mul (by norm_num)]
        norm_num
      have h3H : (3 * H) ^ ((1 : ℝ) / 12) ≤ 2 * H ^ ((1 : ℝ) / 12) := by
        rw [Real.mul_rpow (by norm_num) hH_pos.le]
        exact mul_le_mul_of_nonneg_right h312 (Real.rpow_nonneg hH_pos.le _)
      have hlog_le : Real.log (H + 2) ≤ Real.log (3 * H) := Real.log_le_log (by linarith only [hH_pos]) hH2_le
      -- Even tighter: `log(H + 2) ≤ log(3) + log(H)` and `log(H)/12 ≤ H^(1/12) - 1` → `log(H + 2) ≤ 12 * H^(1/12)` since `log 3 ≤ 12`!
      have h1' : Real.log (H ^ ((1 : ℝ) / 12)) ≤ H ^ ((1 : ℝ) / 12) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hH_pos _)
      rw [Real.log_rpow hH_pos] at h1'
      have hlog3 : Real.log 3 ≤ 2 := by
        have h3e : (3 : ℝ) ≤ Real.exp 2 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        have := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at this
      rw [Real.log_mul (by norm_num) hH_pos.ne'] at hlog_le
      linarith only [hlog_le, h1', hlog3]
    have hlogH_cube : (Real.log (H + 2)) ^ (3 : ℕ) ≤ 1728 * H ^ ((1 : ℝ) / 4) := by
      have hnn : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH])
      have h := pow_le_pow_left₀ hnn hlogH_rpow 3
      rw [mul_pow, ← Real.rpow_natCast (H ^ ((1 : ℝ) / 12)) 3, ← Real.rpow_mul hH_pos.le] at h
      norm_num at h; exact h
    have hH_le_rpow : H ≤ (1728 * A) * H ^ ((1 : ℝ) / 4) := by
      calc H ≤ A * (Real.log (H + 2)) ^ (3 : ℕ) := hle
        _ ≤ A * (1728 * H ^ ((1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hlogH_cube (by linarith only [hA])
        _ = (1728 * A) * H ^ ((1 : ℝ) / 4) := by ring
    have hH34 : H ^ ((3 : ℝ) / 4) ≤ 1728 * A := by
      have hsplit : H ^ ((3 : ℝ) / 4) * H ^ ((1 : ℝ) / 4) = H := by
        rw [← Real.rpow_add hH_pos]; norm_num
      have hp4 : 0 < H ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hH_pos _
      nlinarith only [hH_le_rpow, hsplit, hp4]
    have hH_poly : H ≤ 25000 * A ^ (2 : ℕ) := by
      have h1 : (H ^ ((3 : ℝ) / 4)) ^ ((4 : ℝ) / 3) ≤ (1728 * A) ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hH_pos.le _) hH34 (by norm_num)
      rw [← Real.rpow_mul hH_pos.le, show ((3 : ℝ) / 4) * ((4 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
      rw [Real.mul_rpow (by norm_num) (by linarith only [hA])] at h1
      have h1728 : (1728 : ℝ) ^ ((4 : ℝ) / 3) ≤ 25000 := by
        rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (show (0 : ℝ) < 3 by norm_num),
            ← Real.rpow_mul (by norm_num)]
        norm_num
      have hA_pow : A ^ ((4 : ℝ) / 3) ≤ A ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast A 2]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hA]) (by norm_num)
      exact le_trans h1 (mul_le_mul h1728 hA_pow (by positivity) (by norm_num))
    have hlogH_le_20 : Real.log (H + 2) ≤ 20 * Real.log (A + 2) := by
      have hA2_ge : (1 : ℝ) ≤ A ^ (2 : ℕ) := by nlinarith only [hA]
      have h25k : H + 2 ≤ 25002 * (A + 2) ^ (2 : ℕ) := by
        have hAsq : A ^ (2 : ℕ) ≤ (A + 2) ^ (2 : ℕ) := by nlinarith only [hA]
        nlinarith only [hH_poly, hAsq, hA2_ge]
      have hlog1 := Real.log_le_log (by linarith only [hH_pos]) h25k
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat] at hlog1
      have hlog25k : Real.log 25002 ≤ 18 := by
        have h2e : (2.5 : ℝ) ≤ Real.exp 1 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        have h18 : (25002 : ℝ) ≤ Real.exp 18 := by
          calc (25002 : ℝ) ≤ (2.5 : ℝ) ^ (18 : ℕ) := by norm_num
            _ ≤ (Real.exp 1) ^ (18 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 18
            _ = Real.exp 18 := by rw [← Real.exp_natCast_mul]; norm_num
        have := Real.log_le_log (by norm_num) h18; rwa [Real.log_exp] at this
      linarith only [hlog1, hlog25k, hlogA_ge1]
    have hcube := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hH])) hlogH_le_20 3
    rw [mul_pow] at hcube
    calc H ≤ A * (Real.log (H + 2)) ^ (3 : ℕ) := hle
      _ ≤ A * (20 ^ (3 : ℕ) * (Real.log (A + 2)) ^ (3 : ℕ)) := mul_le_mul_of_nonneg_left hcube (by linarith only [hA])
      _ = 8000 * A * (Real.log (A + 2)) ^ (3 : ℕ) := by ring

end LteAndBootstrap

/-! ### 2절: 지수 스펙트럼(Valuation-Spectrum) 묶기 기저 -/

section SpectrumBundling

/-- 양의 정수 `m`의 지수 스펙트럼: `m`의 소인수 분해에 나타나는 서로 다른 지수들의 집합. -/
def valSpectrum (m : ℕ) : Finset ℕ :=
  m.primeFactors.image (fun p => m.factorization p)

/-- 지수 `e`를 갖는 `m`의 모든 소인수들의 곱 (무제곱!). -/
def specBundle (m e : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => m.factorization p = e), p

/-- 서로소 정수 쌍 `(x, y)`의 지수 스펙트럼 묶기 기저:
    `x`와 `y`의 각 지수 수준별 무제곱 묶음들의 합집합. -/
def specBasis (x y : ℕ) : Finset ℕ :=
  (valSpectrum x).image (specBundle x) ∪ (valSpectrum y).image (specBundle y)

/-- 기저 원소 `q`에 대한 `x`의 지수. -/
noncomputable def specExp (x q : ℕ) : ℕ :=
  if h : ∃ e ∈ valSpectrum x, specBundle x e = q then Classical.choose h else 0

lemma specBundle_ge_two {m e : ℕ} (he : e ∈ valSpectrum m) : 2 ≤ specBundle m e := by
  obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp he
  have hpmem : p ∈ m.primeFactors.filter (fun q => m.factorization q = e) :=
    Finset.mem_filter.mpr ⟨hp, hpe⟩
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < specBundle m e :=
    Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
  exact le_trans hpr.two_le (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem id hpmem))

lemma specBundle_squarefree (m e : ℕ) : Squarefree (specBundle m e) :=
  squarefree_prod_primes _ fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

lemma specBundle_primeFactors (m e : ℕ) :
    (specBundle m e).primeFactors = m.primeFactors.filter (fun p => m.factorization p = e) :=
  primeFactors_prod_primes _ fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

lemma specBundle_dvd_rad (m e : ℕ) : specBundle m e ∣ rad m :=
  Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)

lemma specBundle_dvd_self {m e : ℕ} (hm : 1 ≤ m) : specBundle m e ∣ m :=
  dvd_trans (specBundle_dvd_rad m e) (by
    dsimp only [rad]
    have h1 := Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)
    conv_rhs => rw [h1]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hge1 : 1 ≤ m.factorization p :=
      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) (by omega)
        (Nat.dvd_of_mem_primeFactors hp)
    exact dvd_pow_self p (by omega))

lemma specBundle_coprime_same {m e₁ e₂ : ℕ} (hne : e₁ ≠ e₂) :
    (specBundle m e₁).Coprime (specBundle m e₂) := by
  refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
  have hp1 : p ∈ (specBundle m e₁).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, h1, (Finset.prod_pos fun q hq =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos).ne'⟩
  have hp2 : p ∈ (specBundle m e₂).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, h2, (Finset.prod_pos fun q hq =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos).ne'⟩
  rw [specBundle_primeFactors] at hp1 hp2
  exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)

lemma specBundle_inj {m e₁ e₂ : ℕ} (h1 : e₁ ∈ valSpectrum m) (h2 : e₂ ∈ valSpectrum m)
    (heq : specBundle m e₁ = specBundle m e₂) : e₁ = e₂ := by
  by_contra hne
  have hcop := specBundle_coprime_same (m := m) hne
  rw [heq] at hcop
  have hge2 := specBundle_ge_two h2
  have h1' : specBundle m e₂ = 1 := by simpa only [Nat.coprime_self] using hcop
  omega

lemma specBundle_coprime_of_coprime {x y e₁ e₂ : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    (specBundle x e₁).Coprime (specBundle y e₂) :=
  Nat.Coprime.coprime_dvd_left (specBundle_dvd_self hx)
    (Nat.Coprime.coprime_dvd_right (specBundle_dvd_self hy) hcop)

lemma specBundle_ne_of_coprime {x y e₁ e₂ : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y)
    (he1 : e₁ ∈ valSpectrum x) : specBundle x e₁ ≠ specBundle y e₂ := by
  intro heq
  have hcop' := specBundle_coprime_of_coprime (e₁ := e₁) (e₂ := e₂) hx hy hcop
  rw [heq] at hcop'
  have hge2 := specBundle_ge_two he1
  rw [heq] at hge2
  have h1' : specBundle y e₂ = 1 := by simpa only [Nat.coprime_self] using hcop'
  omega

lemma specBasis_properties {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    (∀ q ∈ specBasis x y, 2 ≤ q) ∧
    (∀ q ∈ specBasis x y, Squarefree q) ∧
    (∀ q₁ ∈ specBasis x y, ∀ q₂ ∈ specBasis x y, q₁ ≠ q₂ → q₁.Coprime q₂) ∧
    (∀ q ∈ specBasis x y, q ∣ rad (x * y)) ∧
    (specBasis x y).card ≤ (valSpectrum x).card + (valSpectrum y).card := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_union.mp hq with hx' | hy'
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx'; exact specBundle_ge_two he
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy'; exact specBundle_ge_two he
  · intro q hq
    rcases Finset.mem_union.mp hq with hx' | hy'
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx'; exact specBundle_squarefree x e
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hy'; exact specBundle_squarefree y e
  · intro q₁ hq₁ q₂ hq₂ hne
    rcases Finset.mem_union.mp hq₁ with h1 | h1 <;> rcases Finset.mem_union.mp hq₂ with h2 | h2
    · obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp h2
      exact specBundle_coprime_same (fun h => hne (by rw [h]))
    · obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp h2
      exact specBundle_coprime_of_coprime hx hy hcop
    · obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp h2
      exact (specBundle_coprime_of_coprime hx hy hcop).symm
    · obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp h2
      exact specBundle_coprime_same (fun h => hne (by rw [h]))
  · intro q hq
    rcases Finset.mem_union.mp hq with hx' | hy'
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx'
      exact dvd_trans (specBundle_dvd_rad x e)
        (Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono ⟨y, rfl⟩ (Nat.mul_pos hx hy).ne'))
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hy'
      exact dvd_trans (specBundle_dvd_rad y e)
        (Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono ⟨x, mul_comm x y⟩ (Nat.mul_pos hx hy).ne'))
  · exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

lemma prod_specBundle_pow_eq_self {m : ℕ} (hm : 1 ≤ m) :
    ∏ e ∈ valSpectrum m, (specBundle m e) ^ e = m := by
  have h1 := Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)
  conv_rhs => rw [h1]
  have hfib := Finset.prod_fiberwise_of_maps_to (s := m.primeFactors) (t := valSpectrum m)
    (g := fun p => m.factorization p) (f := fun p => p ^ m.factorization p)
    (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  rw [← hfib]
  refine Finset.prod_congr rfl fun e _ => ?_
  dsimp only [specBundle]
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]

lemma specBasis_prod_eq {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    (∏ q ∈ specBasis x y, q ^ specExp x q = x) ∧
    (∏ q ∈ specBasis x y, q ^ specExp y q = y) := by
  have hdisj : Disjoint ((valSpectrum x).image (specBundle x)) ((valSpectrum y).image (specBundle y)) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp h2
    exact specBundle_ne_of_coprime hx hy hcop he₁ heq.symm
  have hspecX : ∀ e ∈ valSpectrum x, specExp x (specBundle x e) = e := fun e he => by
    have hex : ∃ e' ∈ valSpectrum x, specBundle x e' = specBundle x e := ⟨e, he, rfl⟩
    dsimp only [specExp]; rw [dif_pos hex]
    exact specBundle_inj (Classical.choose_spec hex).1 he (Classical.choose_spec hex).2
  have hspecX_zero : ∀ q ∈ (valSpectrum y).image (specBundle y), specExp x q = 0 := fun q hq => by
    dsimp only [specExp]
    rw [dif_neg]
    rintro ⟨e, he, rfl⟩
    exact Finset.disjoint_left.mp hdisj (Finset.mem_image.mpr ⟨e, he, rfl⟩) hq
  have hspecY : ∀ e ∈ valSpectrum y, specExp y (specBundle y e) = e := fun e he => by
    have hex : ∃ e' ∈ valSpectrum y, specBundle y e' = specBundle y e := ⟨e, he, rfl⟩
    dsimp only [specExp]; rw [dif_pos hex]
    exact specBundle_inj (Classical.choose_spec hex).1 he (Classical.choose_spec hex).2
  have hspecY_zero : ∀ q ∈ (valSpectrum x).image (specBundle x), specExp y q = 0 := fun q hq => by
    dsimp only [specExp]
    rw [dif_neg]
    rintro ⟨e, he, rfl⟩
    exact Finset.disjoint_right.mp hdisj (Finset.mem_image.mpr ⟨e, he, rfl⟩) hq
  constructor
  · dsimp only [specBasis]
    rw [Finset.prod_union hdisj]
    have h2 : ∏ q ∈ (valSpectrum y).image (specBundle y), q ^ specExp x q = 1 :=
      Finset.prod_eq_one fun q hq => by rw [hspecX_zero q hq, pow_zero]
    rw [h2, mul_one, Finset.prod_image (fun e₁ h1 e₂ h2 heq => specBundle_inj h1 h2 heq)]
    calc ∏ e ∈ valSpectrum x, (specBundle x e) ^ specExp x (specBundle x e)
        = ∏ e ∈ valSpectrum x, (specBundle x e) ^ e :=
          Finset.prod_congr rfl fun e he => by rw [hspecX e he]
      _ = x := prod_specBundle_pow_eq_self hx
  · dsimp only [specBasis]
    rw [Finset.prod_union hdisj]
    have h1 : ∏ q ∈ (valSpectrum x).image (specBundle x), q ^ specExp y q = 1 :=
      Finset.prod_eq_one fun q hq => by rw [hspecY_zero q hq, pow_zero]
    rw [h1, one_mul, Finset.prod_image (fun e₁ h1 e₂ h2 heq => specBundle_inj h1 h2 heq)]
    calc ∏ e ∈ valSpectrum y, (specBundle y e) ^ specExp y (specBundle y e)
        = ∏ e ∈ valSpectrum y, (specBundle y e) ^ e :=
          Finset.prod_congr rfl fun e he => by rw [hspecY e he]
      _ = y := prod_specBundle_pow_eq_self hy

lemma valSpectrum_card_le_one_of_squarefree {m : ℕ} (hm : Squarefree m) :
    (valSpectrum m).card ≤ 1 := by
  have hsub : valSpectrum m ⊆ {1} := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hne0 : m ≠ 0 := by intro h; simp [h] at hp
    have hge1 : 1 ≤ m.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hpr hne0 (Nat.dvd_of_mem_primeFactors hp)
    have hle1 : m.factorization p ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hsq : p * p ∣ m := by
        have h := Nat.ordProj_dvd m p
        have h2 : p * p ∣ p ^ m.factorization p := by rw [← pow_two]; exact pow_dvd_pow p (by omega)
        exact dvd_trans h2 h
      exact hpr.not_isUnit (hm p hsq)
    exact Finset.mem_singleton.mpr (by omega)
  exact le_trans (Finset.card_le_card hsub) (by simp)

end SpectrumBundling

/-! ### 3절: 임의의 무제곱 기저 위에서의 $p$-진 및 아르키메데스 거듭제곱 마스터 엔진 -/

section SquarefreeBasisPowerEngine

/-- 임의의 쌍별 서로소 무제곱 기저 `S` 위의 표현 `v = ∏ q^ev`, `w = ∏ q^ew`에 대한
    $p$-진 거듭제곱 합/차 상계 (모든 $|S| = 0, 1, \ge 2$ 통합!). -/
theorem padic_val_power_sum_diff_of_squarefree_basis
    {S : Finset ℕ} {v w a b ℓ V : ℕ} {ev ew : ℕ → ℕ} {P_pref N_bd H_bd : ℝ}
    (hv : 1 ≤ v) (hw : 1 ≤ w) (hcop_vw : v.Coprime w)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hℓ : ℓ.Prime)
    (hS_ge2 : ∀ q ∈ S, 2 ≤ q) (hS_sqf : ∀ q ∈ S, Squarefree q)
    (hS_cop : ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ → q₁.Coprime q₂)
    (hS_nd : ∀ q ∈ S, ¬ ℓ ∣ q)
    (hv_eq : ∏ q ∈ S, q ^ ev q = v) (hw_eq : ∏ q ∈ S, q ^ ew q = w)
    (hP_ge2 : 2 ≤ P_pref)
    (hPref : (2 : ℝ) ^ (450 * S.card + 130) * (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) *
        (∏ q ∈ S, Real.log (q : ℝ)) ≤ P_pref)
    (hN_le : (S.card : ℝ) ≤ N_bd) (hN_nn : 0 ≤ N_bd)
    (hH_ge2 : 2 ≤ H_bd)
    (hva_le : Real.log ((v ^ a : ℕ) : ℝ) ≤ H_bd) (hwb_le : Real.log ((w ^ b : ℕ) : ℝ) ≤ H_bd)
    (hdvd : (((ℓ : ℤ) ^ V) ∣ ((v : ℤ) ^ a - (w : ℤ) ^ b) ∧ v ^ a ≠ w ^ b) ∨
            ((ℓ : ℤ) ^ V) ∣ ((v : ℤ) ^ a + (w : ℤ) ^ b)) :
    (V : ℝ) * Real.log (ℓ : ℝ) ≤
      1000 * ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref *
        (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + N_bd + 4) ^ (2 : ℕ) := by
  have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.pos
  have hℓ_ge2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.two_le
  have hlogℓ_pos : 0 < Real.log (ℓ : ℝ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  have hlogℓ_ge : (1 : ℝ) / 2 ≤ Real.log (ℓ : ℝ) := by
    have h1 := Real.log_le_log (by norm_num) hℓ_ge2
    linarith only [h1, Real.log_two_gt_d9]
  have hlog_big_nn : 0 ≤ Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) := by
    have hnn : (0 : ℝ) ≤ (ℓ : ℝ) * P_pref * H_bd := by positivity
    exact Real.log_nonneg (by linarith only [hnn])
  have hW_big_ge4 : 4 ≤ Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + N_bd + 4 := by
    linarith only [hlog_big_nn, hN_nn]
  -- Helper: bound each exponent `a * ev q` and `b * ew q` by `2 * H_bd`:
  have hexp_le_2H : ∀ q ∈ S, ((a * ev q : ℕ) : ℝ) ≤ 2 * H_bd ∧ ((b * ew q : ℕ) : ℝ) ≤ 2 * H_bd := by
    intro q hq
    have hq2 := hS_ge2 q hq
    have h1 : q ^ ev q ≤ v := by
      rw [← hv_eq]; exact Nat.le_of_dvd (Finset.prod_pos fun r hr => pow_pos (by have := hS_ge2 r hr; omega) _)
        (Finset.dvd_prod_of_mem (fun r => r ^ ev r) hq)
    have h2 : q ^ ew q ≤ w := by
      rw [← hw_eq]; exact Nat.le_of_dvd (Finset.prod_pos fun r hr => pow_pos (by have := hS_ge2 r hr; omega) _)
        (Finset.dvd_prod_of_mem (fun r => r ^ ew r) hq)
    have h2a : (2 : ℝ) ^ (a * ev q) ≤ ((v ^ a : ℕ) : ℝ) := by
      have : 2 ^ (a * ev q) ≤ v ^ a := by
        rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (le_trans (Nat.pow_le_pow_left hq2 _) h1) a
      exact_mod_cast this
    have h2b : (2 : ℝ) ^ (b * ew q) ≤ ((w ^ b : ℕ) : ℝ) := by
      have : 2 ^ (b * ew q) ≤ w ^ b := by
        rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (le_trans (Nat.pow_le_pow_left hq2 _) h2) b
      exact_mod_cast this
    have hla := Real.log_le_log (by positivity) h2a
    have hlb := Real.log_le_log (by positivity) h2b
    rw [Real.log_pow] at hla hlb
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    constructor <;> nlinarith only [hla, hlb, hlog2, hva_le, hwb_le, Nat.cast_nonneg (α := ℝ) (a * ev q), Nat.cast_nonneg (α := ℝ) (b * ew q)]
  -- Case split on `S.card`: `0`, `1`, or `≥ 2`!
  by_cases hcard2 : 2 ≤ S.card
  · -- Case `|S| ≥ 2`: apply Module 115 directly!
    let eS := S.equivFin
    let q_fn : Fin S.card → ℕ := fun i => (eS.symm i).val
    let u_fn : Fin S.card → ℕ := fun i => a * ev (q_fn i)
    let v_fn : Fin S.card → ℕ := fun i => b * ew (q_fn i)
    have hq_mem : ∀ i, q_fn i ∈ S := fun i => (eS.symm i).2
    have hq2 : ∀ i, 2 ≤ q_fn i := fun i => hS_ge2 _ (hq_mem i)
    have hq_sqf : ∀ i, Squarefree (q_fn i) := fun i => hS_sqf _ (hq_mem i)
    have hq_cop : ∀ i j, i ≠ j → (q_fn i).Coprime (q_fn j) := fun i j hij =>
      hS_cop _ (hq_mem i) _ (hq_mem j) (fun heq => hij (eS.symm.injective (Subtype.ext heq)))
    have hq_nd : ∀ i, ¬ ℓ ∣ q_fn i := fun i => hS_nd _ (hq_mem i)
    have hprod_v : ∏ i : Fin S.card, (q_fn i : ℤ) ^ (u_fn i) = (v : ℤ) ^ a := by
      have hnat : ∏ i : Fin S.card, (q_fn i) ^ (u_fn i) = v ^ a := by
        rw [← hv_eq, ← Finset.prod_pow]
        have h1 : ∏ i : Fin S.card, (q_fn i) ^ (u_fn i) = ∏ q ∈ S, q ^ (a * ev q) := by
          rw [← Finset.prod_coe_sort S]
          exact Fintype.prod_equiv eS.symm (fun i => (q_fn i) ^ (u_fn i)) (fun x => (x.val) ^ (a * ev x.val)) (fun _ => rfl)
        rw [h1]
        exact Finset.prod_congr rfl fun q _ => by rw [mul_comm, pow_mul]
      exact_mod_cast hnat
    have hprod_w : ∏ i : Fin S.card, (q_fn i : ℤ) ^ (v_fn i) = (w : ℤ) ^ b := by
      have hnat : ∏ i : Fin S.card, (q_fn i) ^ (v_fn i) = w ^ b := by
        rw [← hw_eq, ← Finset.prod_pow]
        have h1 : ∏ i : Fin S.card, (q_fn i) ^ (v_fn i) = ∏ q ∈ S, q ^ (b * ew q) := by
          rw [← Finset.prod_coe_sort S]
          exact Fintype.prod_equiv eS.symm (fun i => (q_fn i) ^ (v_fn i)) (fun x => (x.val) ^ (b * ew x.val)) (fun _ => rfl)
        rw [h1]
        exact Finset.prod_congr rfl fun q _ => by rw [mul_comm, pow_mul]
      exact_mod_cast hnat
    set Ω : ℝ := ∏ i : Fin S.card, Real.log (q_fn i : ℝ)
    set B : ℕ := max 1 (Finset.univ.sup fun i : Fin S.card => ((u_fn i : ℤ) - (v_fn i : ℤ)).natAbs)
    set W : ℝ := Real.log ((ℓ : ℝ) * Ω * (B : ℝ) + 2) + (S.card : ℝ) + 2
    have hΩ_eq : Ω = ∏ q ∈ S, Real.log (q : ℝ) := by
      dsimp only [Ω]; rw [← Finset.prod_coe_sort S]
      exact Fintype.prod_equiv eS.symm (fun i => Real.log (q_fn i : ℝ)) (fun x => Real.log (x.val : ℝ)) (fun _ => rfl)
    have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ => Real.log_pos (by have := hq2 i; exact_mod_cast (by omega : 1 < q_fn i))
    have hΩ_le_P : Ω ≤ P_pref := by
      rw [hΩ_eq]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * S.card + 130) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) := by
        refine one_le_pow₀ ?_
        have h3 : Real.exp 1 ≤ (S.card : ℝ) + 2 := by
          have : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard2
          linarith only [this, Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
      have hprod_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * S.card + 130) * (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) := by
        nlinarith only [h1, h2]
      have hΩ_nn : 0 ≤ ∏ q ∈ S, Real.log (q : ℝ) := hΩ_eq ▸ hΩ_pos.le
      nlinarith only [hPref, hprod_ge1, hΩ_nn]
    have hB_le : (B : ℝ) ≤ 2 * H_bd := by
      dsimp only [B]
      have hsup : ((Finset.univ.sup fun i : Fin S.card => ((u_fn i : ℤ) - (v_fn i : ℤ)).natAbs : ℕ) : ℝ) ≤ 2 * H_bd := by
        by_cases h0 : (Finset.univ.sup fun i : Fin S.card => ((u_fn i : ℤ) - (v_fn i : ℤ)).natAbs) = 0
        · rw [h0]; push_cast; positivity
        · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin S.card)))
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i => ((u_fn i : ℤ) - (v_fn i : ℤ)).natAbs)
          rw [hi₀]
          have hna : (((u_fn i₀ : ℤ) - (v_fn i₀ : ℤ)).natAbs : ℝ) ≤ max (u_fn i₀ : ℝ) (v_fn i₀ : ℝ) := by
            have : ((u_fn i₀ : ℤ) - (v_fn i₀ : ℤ)).natAbs ≤ max (u_fn i₀) (v_fn i₀) := by omega
            exact_mod_cast this
          have hpair := hexp_le_2H (q_fn i₀) (hq_mem i₀)
          exact le_trans hna (max_le hpair.1 hpair.2)
      rcases max_choice 1 (Finset.univ.sup fun i : Fin S.card => ((u_fn i : ℤ) - (v_fn i : ℤ)).natAbs) with h | h
      · rw [h]; push_cast; linarith only [hH_ge2]
      · rw [h]; exact hsup
    have hW_le : W ≤ Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + N_bd + 4 := by
      have harg : (ℓ : ℝ) * Ω * (B : ℝ) + 2 ≤ 2 * ((ℓ : ℝ) * P_pref * H_bd + 2) := by
        have h1 : (ℓ : ℝ) * Ω * (B : ℝ) ≤ (ℓ : ℝ) * P_pref * (2 * H_bd) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hΩ_le_P hℓ_rpos.le) hB_le (Nat.cast_nonneg B) (by positivity)
        linarith only [h1]
      have hlog := Real.log_le_log (by positivity) harg
      rw [Real.log_mul (by norm_num) (by positivity)] at hlog
      have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      dsimp only [W]; linarith only [hlog, hlog2, hN_le]
    have hW_ge3 : 3 ≤ W := by
      dsimp only [W]
      have hnn0 : (0 : ℝ) ≤ (ℓ : ℝ) * Ω * (B : ℝ) := by positivity
      have hnn : 0 ≤ Real.log ((ℓ : ℝ) * Ω * (B : ℝ) + 2) := Real.log_nonneg (by linarith only [hnn0])
      have h2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard2
      linarith only [hnn, h2]
    -- Apply Module 115 (either diff or sum)!
    have hraw : (V : ℝ) * Real.log (ℓ : ℝ) ≤
        (2 : ℝ) ^ (251 * S.card + 97) * (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) *
          ((ℓ : ℝ) * Ω / Real.log (ℓ : ℝ)) * (1 + W ^ 2 / (Real.log (ℓ : ℝ)) ^ 2) + 210 * W := by
      rcases hdvd with ⟨hdvd_d, hne⟩ | hdvd_s
      · have huv : u_fn ≠ v_fn := by
          intro heq; apply hne
          have h1 : (v : ℤ) ^ a = (w : ℤ) ^ b := by rw [← hprod_v, ← hprod_w, heq]
          exact_mod_cast h1
        have hbd := sharp_c_exp_padic_n_log_baker_squarefree hcard2 hℓ hq2 hq_sqf hq_cop hq_nd huv
          (by rwa [hprod_v, hprod_w])
        dsimp only at hbd
        have hpow_le : (2 : ℝ) ^ (251 * S.card + 95) ≤ (2 : ℝ) ^ (251 * S.card + 97) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hfac_nn : 0 ≤ (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) *
            ((ℓ : ℝ) * Ω / Real.log (ℓ : ℝ)) * (1 + W ^ 2 / (Real.log (ℓ : ℝ)) ^ 2) := by
          have : 0 ≤ Real.log ((S.card : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) S.card])
          positivity
        have h1 := mul_le_mul_of_nonneg_right hpow_le hfac_nn
        linarith only [hbd, h1, hW_ge3]
      · exact sharp_c_exp_padic_n_log_baker_squarefree_sum_squarefree hcard2 hℓ hq2 hq_sqf hq_cop hq_nd
          (by rwa [hprod_v, hprod_w])
    -- Absorb `(2^(251 n + 97) * (log(n+2))^(4n) * Ω) ≤ P_pref`, `1 + W^2/(log ℓ)^2 ≤ 5 W^2`, `210 W ≤ 210 * (ℓ/log ℓ) * P_pref * W^2`:
    have hpref_sub : (2 : ℝ) ^ (251 * S.card + 97) * (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) * Ω ≤ P_pref := by
      have hpow_le : (2 : ℝ) ^ (251 * S.card + 97) ≤ (2 : ℝ) ^ (450 * S.card + 130) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hlog_nn : 0 ≤ (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) :=
        pow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) S.card])) _
      calc (2 : ℝ) ^ (251 * S.card + 97) * (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) * Ω
          ≤ (2 : ℝ) ^ (450 * S.card + 130) * (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) * Ω :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le hlog_nn) hΩ_pos.le
        _ ≤ P_pref := by rw [hΩ_eq]; exact hPref
    have h1W : 1 + W ^ (2 : ℕ) / (Real.log (ℓ : ℝ)) ^ (2 : ℕ) ≤ 5 * W ^ (2 : ℕ) := by
      have hinv : 1 / (Real.log (ℓ : ℝ)) ^ (2 : ℕ) ≤ 4 := by
        rw [div_le_iff₀ (pow_pos hlogℓ_pos 2)]
        nlinarith only [hlogℓ_ge]
      have hdiv : W ^ (2 : ℕ) / (Real.log (ℓ : ℝ)) ^ (2 : ℕ) ≤ 4 * W ^ (2 : ℕ) := by
        rw [show W ^ (2 : ℕ) / (Real.log (ℓ : ℝ)) ^ (2 : ℕ) = W ^ (2 : ℕ) * (1 / (Real.log (ℓ : ℝ)) ^ (2 : ℕ)) by ring]
        nlinarith only [hinv, sq_nonneg W]
      nlinarith only [hdiv, hW_ge3]
    have hℓ_div_ge1 : 1 ≤ (ℓ : ℝ) / Real.log (ℓ : ℝ) := by
      rw [le_div_iff₀ hlogℓ_pos, one_mul]
      exact le_trans (Real.log_le_sub_one_of_pos hℓ_rpos) (by linarith)
    have h210 : 210 * W ≤ 210 * ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref * W ^ (2 : ℕ) := by
      have h12 : (1 : ℝ) ≤ ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref := by nlinarith only [hℓ_div_ge1, hP_ge2]
      have h1 : (1 : ℝ) ≤ ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref * W := by nlinarith only [h12, hW_ge3]
      nlinarith only [h1, hW_ge3]
    have hWsq : W ^ (2 : ℕ) ≤ (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + N_bd + 4) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by linarith only [hW_ge3]) hW_le 2
    have hterm1 : (2 : ℝ) ^ (251 * S.card + 97) * (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) *
        ((ℓ : ℝ) * Ω / Real.log (ℓ : ℝ)) * (1 + W ^ (2 : ℕ) / (Real.log (ℓ : ℝ)) ^ (2 : ℕ)) ≤
        5 * ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref * W ^ (2 : ℕ) := by
      have hrew : (2 : ℝ) ^ (251 * S.card + 97) * (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) *
          ((ℓ : ℝ) * Ω / Real.log (ℓ : ℝ)) =
          ((ℓ : ℝ) / Real.log (ℓ : ℝ)) *
          ((2 : ℝ) ^ (251 * S.card + 97) * (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) * Ω) := by ring
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_left hpref_sub (div_nonneg hℓ_rpos.le hlogℓ_pos.le)
      have h2 := mul_le_mul h1 h1W (by positivity) (by positivity)
      linarith only [h2, show ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref * (5 * W ^ (2 : ℕ)) =
        5 * ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref * W ^ (2 : ℕ) by ring]
    have hcomb : (V : ℝ) * Real.log (ℓ : ℝ) ≤ 215 * ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref * W ^ (2 : ℕ) := by
      linarith only [hraw, hterm1, h210]
    calc (V : ℝ) * Real.log (ℓ : ℝ)
        ≤ 215 * ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref * W ^ (2 : ℕ) := hcomb
      _ ≤ 1000 * ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref *
            (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + N_bd + 4) ^ (2 : ℕ) := by
          have h1 := mul_le_mul_of_nonneg_left hWsq (show (0 : ℝ) ≤ 215 * ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref by positivity)
          have h2 : 0 ≤ ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref *
              (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + N_bd + 4) ^ (2 : ℕ) := by positivity
          linarith only [h1, h2]
  · -- Case `|S| ≤ 1`: either `S = ∅` (`v = w = 1`) or `S = {q₀}` (unified LTE!!)!
    push Not at hcard2
    have hℓ_div_ge : (1 : ℝ) ≤ (ℓ : ℝ) / Real.log (ℓ : ℝ) := by
      rw [le_div_iff₀ hlogℓ_pos, one_mul]
      exact le_trans (Real.log_le_sub_one_of_pos hℓ_rpos) (by linarith)
    by_cases hS0 : S.card = 0
    · have hSemp : S = ∅ := Finset.card_eq_zero.mp hS0
      rw [hSemp, Finset.prod_empty] at hv_eq hw_eq
      subst hv_eq hw_eq
      simp only [one_pow] at hdvd
      rcases hdvd with ⟨_, hne⟩ | hsum
      · exact absurd rfl hne
      · have hsum2 : ((ℓ : ℤ) ^ V) ∣ ((2 : ℕ) : ℤ) := by
          have h11 : (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) := by norm_num
          simpa only [Nat.cast_one, one_pow, h11] using hsum
        have hdvd2 : ℓ ^ V ∣ 2 := by exact_mod_cast hsum2
        have hle2 : ℓ ^ V ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
        have hlogV : (V : ℝ) * Real.log (ℓ : ℝ) ≤ Real.log 2 := by
          have := Real.log_le_log (pow_pos hℓ_rpos V) (by exact_mod_cast hle2 : (ℓ : ℝ) ^ V ≤ 2)
          rwa [Real.log_pow] at this
        have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
        have hWsq : (16 : ℝ) ≤ (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + N_bd + 4) ^ (2 : ℕ) := by nlinarith only [hW_big_ge4]
        have hRHS : (1 : ℝ) ≤ 1000 * ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref *
            (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + N_bd + 4) ^ (2 : ℕ) := by
          have h1' : (1 : ℝ) ≤ ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref := by nlinarith only [hℓ_div_ge, hP_ge2]
          nlinarith only [h1', hWsq]
        linarith only [hlogV, hlog2, hRHS]
    · have hS1 : S.card = 1 := by omega
      obtain ⟨q₀, hSq⟩ := Finset.card_eq_one.mp hS1
      have hq₀_mem : q₀ ∈ S := by rw [hSq]; exact Finset.mem_singleton_self q₀
      have hq₀_ge2 : 2 ≤ q₀ := hS_ge2 q₀ hq₀_mem
      have hq₀_nd : ¬ ℓ ∣ q₀ := hS_nd q₀ hq₀_mem
      rw [hSq, Finset.prod_singleton] at hv_eq hw_eq
      have hev_or_ew : ev q₀ = 0 ∨ ew q₀ = 0 := by
        by_contra hboth; push Not at hboth
        have hq_v : q₀ ∣ v := by rw [← hv_eq]; exact dvd_pow_self q₀ hboth.1
        have hq_w : q₀ ∣ w := by rw [← hw_eq]; exact dvd_pow_self q₀ hboth.2
        have h1 := Nat.dvd_gcd hq_v hq_w
        rw [hcop_vw.gcd_eq_one] at h1
        have := Nat.le_of_dvd (by norm_num) h1; omega
      have hlogq₀_le_P : Real.log (q₀ : ℝ) ≤ P_pref := by
        rw [hS1, hSq, Finset.prod_singleton, Nat.cast_one] at hPref
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * 1 + 130) := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) ≤ (Real.log ((1 : ℝ) + 2)) ^ (4 * 1) := by
          refine one_le_pow₀ ?_
          have h3 : Real.exp 1 ≤ (1 : ℝ) + 2 := by linarith only [Real.exp_one_lt_d9]
          have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
        have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * 1 + 130) * (Real.log ((1 : ℝ) + 2)) ^ (4 * 1) := by nlinarith only [h1, h2]
        have hlogq_nn : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₀))
        nlinarith only [hPref, h12, hlogq_nn]
      have hfinish : ∀ E : ℕ, 1 ≤ E → (E : ℝ) ≤ 2 * H_bd →
          (((ℓ : ℤ) ^ V) ∣ ((q₀ : ℤ) ^ E - 1) ∨ ((ℓ : ℤ) ^ V) ∣ ((q₀ : ℤ) ^ E + 1)) →
          (V : ℝ) * Real.log (ℓ : ℝ) ≤
            1000 * ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref *
              (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + N_bd + 4) ^ (2 : ℕ) := by
        intro E hE1 hE_le hdvdE
        have hlte := unified_lte_pow_pm_one_bound hℓ hq₀_ge2 hq₀_nd hE1 hdvdE
        have hlog2E : Real.log ((2 * E : ℕ) : ℝ) ≤ Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 2 := by
          have h1 : ((2 * E : ℕ) : ℝ) ≤ 4 * H_bd := by push_cast; linarith only [hE_le]
          have hℓP : (4 : ℝ) ≤ (ℓ : ℝ) * P_pref := by nlinarith only [hℓ_ge2, hP_ge2]
          have h2 : 4 * H_bd ≤ (ℓ : ℝ) * P_pref * H_bd + 2 := by nlinarith only [hℓP, hH_ge2]
          have h3 := Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * E)) (le_trans h1 h2)
          linarith only [h3]
        have hlogℓ_le_W : Real.log (ℓ : ℝ) ≤ Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + N_bd + 4 := by
          have hPH : (4 : ℝ) ≤ P_pref * H_bd := by nlinarith only [hP_ge2, hH_ge2]
          have h1 : (ℓ : ℝ) ≤ (ℓ : ℝ) * P_pref * H_bd + 2 := by nlinarith only [hℓ_ge2, hPH]
          have h2 := Real.log_le_log hℓ_rpos h1
          linarith only [h2, hN_nn]
        have htermA : (ℓ : ℝ) * Real.log (q₀ : ℝ) ≤
            ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref * (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + N_bd + 4) := by
          have h1 : (ℓ : ℝ) * Real.log (q₀ : ℝ) = ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * Real.log (q₀ : ℝ) * Real.log (ℓ : ℝ) := by
            field_simp [hlogℓ_pos.ne']
          rw [h1]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hlogq₀_le_P (div_nonneg hℓ_rpos.le hlogℓ_pos.le))
            hlogℓ_le_W hlogℓ_pos.le (by positivity)
        set W_big : ℝ := Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + N_bd + 4
        have hW_ge4 : 4 ≤ W_big := hW_big_ge4
        have htermA2 : (ℓ : ℝ) * Real.log (q₀ : ℝ) ≤ ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref * W_big ^ (2 : ℕ) := by
          have hW_sq : W_big ≤ W_big ^ (2 : ℕ) := by nlinarith only [hW_ge4]
          exact le_trans htermA (mul_le_mul_of_nonneg_left hW_sq (by positivity))
        have htermB : Real.log ((2 * E : ℕ) : ℝ) ≤ ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref * W_big ^ (2 : ℕ) := by
          have h1 : Real.log ((2 * E : ℕ) : ℝ) ≤ W_big := by dsimp only [W_big]; linarith only [hlog2E, hN_nn]
          have h12 : (1 : ℝ) ≤ ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref := by nlinarith only [hℓ_div_ge, hP_ge2]
          have h2 : (1 : ℝ) ≤ ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref * W_big := by nlinarith only [h12, hW_ge4]
          nlinarith only [h1, h2, hW_ge4]
        have hnn : 0 ≤ ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref * W_big ^ (2 : ℕ) := by positivity
        linarith only [hlte, htermA2, htermB, hnn]
      rcases hev_or_ew with hev0 | hew0
      · have hv1 : v = 1 := by rw [← hv_eq, hev0, pow_zero]
        by_cases hew0' : ew q₀ = 0
        · have hw1 : w = 1 := by rw [← hw_eq, hew0', pow_zero]
          subst hv1 hw1; simp only [one_pow] at hdvd
          rcases hdvd with ⟨_, hne⟩ | hsum
          · exact absurd rfl hne
          · have hsum2 : ((ℓ : ℤ) ^ V) ∣ ((2 : ℕ) : ℤ) := by
              have h11 : (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) := by norm_num
              simpa only [Nat.cast_one, one_pow, h11] using hsum
            have hdvd2 : ℓ ^ V ∣ 2 := by exact_mod_cast hsum2
            have hle2 : ℓ ^ V ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
            have hlogV : (V : ℝ) * Real.log (ℓ : ℝ) ≤ Real.log 2 := by
              have := Real.log_le_log (pow_pos hℓ_rpos V) (by exact_mod_cast hle2 : (ℓ : ℝ) ^ V ≤ 2)
              rwa [Real.log_pow] at this
            have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
            have hWsq : (16 : ℝ) ≤ (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + N_bd + 4) ^ (2 : ℕ) := by nlinarith only [hW_big_ge4]
            have h1' : (1 : ℝ) ≤ ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref := by nlinarith only [hℓ_div_ge, hP_ge2]
            nlinarith only [hlogV, hlog2, hWsq, h1']
        · refine hfinish (b * ew q₀) (by have := Nat.pos_of_ne_zero hew0'; nlinarith only [hb, this])
            (hexp_le_2H q₀ hq₀_mem).2 ?_
          rw [hv1, ← hw_eq] at hdvd
          simp only [Nat.cast_one, one_pow, Nat.cast_pow, ← pow_mul, mul_comm (ew q₀) b] at hdvd
          rcases hdvd with ⟨h, _⟩ | h
          · left; exact dvd_neg.mp (by simpa only [neg_sub] using h)
          · right; simpa only [add_comm] using h
      · have hw1 : w = 1 := by rw [← hw_eq, hew0, pow_zero]
        by_cases hev0' : ev q₀ = 0
        · have hv1 : v = 1 := by rw [← hv_eq, hev0', pow_zero]
          subst hv1 hw1; simp only [one_pow] at hdvd
          rcases hdvd with ⟨_, hne⟩ | hsum
          · exact absurd rfl hne
          · have hsum2 : ((ℓ : ℤ) ^ V) ∣ ((2 : ℕ) : ℤ) := by
              have h11 : (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) := by norm_num
              simpa only [Nat.cast_one, one_pow, h11] using hsum
            have hdvd2 : ℓ ^ V ∣ 2 := by exact_mod_cast hsum2
            have hle2 : ℓ ^ V ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
            have hlogV : (V : ℝ) * Real.log (ℓ : ℝ) ≤ Real.log 2 := by
              have := Real.log_le_log (pow_pos hℓ_rpos V) (by exact_mod_cast hle2 : (ℓ : ℝ) ^ V ≤ 2)
              rwa [Real.log_pow] at this
            have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
            have hWsq : (16 : ℝ) ≤ (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + N_bd + 4) ^ (2 : ℕ) := by nlinarith only [hW_big_ge4]
            have h1' : (1 : ℝ) ≤ ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref := by nlinarith only [hℓ_div_ge, hP_ge2]
            nlinarith only [hlogV, hlog2, hWsq, h1']
        · refine hfinish (a * ev q₀) (by have := Nat.pos_of_ne_zero hev0'; nlinarith only [ha, this])
            (hexp_le_2H q₀ hq₀_mem).1 ?_
          rw [hw1, ← hv_eq] at hdvd
          simp only [Nat.cast_one, one_pow, Nat.cast_pow, ← pow_mul, mul_comm (ev q₀) a] at hdvd
          rcases hdvd with ⟨h, _⟩ | h
          · left; exact h
          · right; exact h

/-- 임의의 쌍별 서로소 무제곱 기저 `S` 위의 표현 `v = ∏ q^ev`, `w = ∏ q^ew`에 대한
    아르키메데스 간격 상계 (`w^b > v^a`이고 `w^b - v^a < w^b / 2`일 때). -/
theorem arch_gap_power_of_squarefree_basis
    {S : Finset ℕ} {v w a b : ℕ} {ev ew : ℕ → ℕ} {P_pref N_bd H_bd : ℝ}
    (hv : 1 ≤ v) (hw : 1 ≤ w) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hlt : v ^ a < w ^ b) (hbig : w ^ b ≤ 2 * v ^ a)
    (hS_ge2 : ∀ q ∈ S, 2 ≤ q) (hS_sqf : ∀ q ∈ S, Squarefree q)
    (hS_cop : ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ → q₁.Coprime q₂)
    (hv_eq : ∏ q ∈ S, q ^ ev q = v) (hw_eq : ∏ q ∈ S, q ^ ew q = w)
    (hP_ge2 : 2 ≤ P_pref)
    (hPref : (2 : ℝ) ^ (450 * S.card + 130) * (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) *
        (∏ q ∈ S, Real.log (q : ℝ)) ≤ P_pref)
    (hN_le : (S.card : ℝ) ≤ N_bd) (hN_nn : 0 ≤ N_bd)
    (hH_ge2 : 2 ≤ H_bd) (hwb_le : Real.log ((w ^ b : ℕ) : ℝ) ≤ H_bd) :
    Real.log ((w ^ b : ℕ) : ℝ) - Real.log (((w ^ b - v ^ a : ℕ) : ℝ)) ≤
      2 * P_pref * (Real.log (P_pref * H_bd + 2) + N_bd + 4) ^ (3 : ℕ) := by
  have hS_pos : 1 ≤ S.card := by
    by_contra h0; push Not at h0
    have hSemp : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hSemp, Finset.prod_empty] at hv_eq hw_eq
    subst hv_eq hw_eq; simp at hlt
  let eS := S.equivFin
  let q_fn : Fin S.card → ℕ := fun i => (eS.symm i).val
  let b_fn : Fin S.card → ℤ := fun i => ((b * ew (q_fn i) : ℕ) : ℤ) - ((a * ev (q_fn i) : ℕ) : ℤ)
  have hq_mem : ∀ i, q_fn i ∈ S := fun i => (eS.symm i).2
  have hq2 : ∀ i, 2 ≤ q_fn i := fun i => hS_ge2 _ (hq_mem i)
  have hq_sqf : ∀ i, Squarefree (q_fn i) := fun i => hS_sqf _ (hq_mem i)
  have hq_cop : ∀ i j, i ≠ j → (q_fn i).Coprime (q_fn j) := fun i j hij =>
    hS_cop _ (hq_mem i) _ (hq_mem j) (fun heq => hij (eS.symm.injective (Subtype.ext heq)))
  have hsum_log : ∑ i : Fin S.card, (b_fn i : ℝ) * Real.log (q_fn i : ℝ) =
      Real.log ((w ^ b : ℕ) : ℝ) - Real.log ((v ^ a : ℕ) : ℝ) := by
    have hlog_v : Real.log ((v ^ a : ℕ) : ℝ) = ∑ i : Fin S.card, ((a * ev (q_fn i) : ℕ) : ℝ) * Real.log (q_fn i : ℝ) := by
      have hnat : ∏ i : Fin S.card, (q_fn i) ^ (a * ev (q_fn i)) = v ^ a := by
        rw [← hv_eq, ← Finset.prod_pow]
        have h1 : ∏ i : Fin S.card, (q_fn i) ^ (a * ev (q_fn i)) = ∏ q ∈ S, q ^ (a * ev q) := by
          rw [← Finset.prod_coe_sort S]
          exact Fintype.prod_equiv eS.symm (fun i => (q_fn i) ^ (a * ev (q_fn i))) (fun x => x.val ^ (a * ev x.val)) (fun _ => rfl)
        rw [h1]; exact Finset.prod_congr rfl fun q _ => by rw [mul_comm, pow_mul]
      have hcast_v : ((v ^ a : ℕ) : ℝ) = ∏ i : Fin S.card, ((q_fn i : ℝ) ^ (a * ev (q_fn i))) := by
        rw [← hnat, Nat.cast_prod]; exact Finset.prod_congr rfl fun i _ => by rw [Nat.cast_pow]
      rw [hcast_v, Real.log_prod (fun i _ => (pow_pos (by have := hq2 i; exact_mod_cast (by omega : 0 < q_fn i)) _).ne')]
      exact Finset.sum_congr rfl fun i _ => Real.log_pow _ _
    have hlog_w : Real.log ((w ^ b : ℕ) : ℝ) = ∑ i : Fin S.card, ((b * ew (q_fn i) : ℕ) : ℝ) * Real.log (q_fn i : ℝ) := by
      have hnat : ∏ i : Fin S.card, (q_fn i) ^ (b * ew (q_fn i)) = w ^ b := by
        rw [← hw_eq, ← Finset.prod_pow]
        have h1 : ∏ i : Fin S.card, (q_fn i) ^ (b * ew (q_fn i)) = ∏ q ∈ S, q ^ (b * ew q) := by
          rw [← Finset.prod_coe_sort S]
          exact Fintype.prod_equiv eS.symm (fun i => (q_fn i) ^ (b * ew (q_fn i))) (fun x => x.val ^ (b * ew x.val)) (fun _ => rfl)
        rw [h1]; exact Finset.prod_congr rfl fun q _ => by rw [mul_comm, pow_mul]
      have hcast_w : ((w ^ b : ℕ) : ℝ) = ∏ i : Fin S.card, ((q_fn i : ℝ) ^ (b * ew (q_fn i))) := by
        rw [← hnat, Nat.cast_prod]; exact Finset.prod_congr rfl fun i _ => by rw [Nat.cast_pow]
      rw [hcast_w, Real.log_prod (fun i _ => (pow_pos (by have := hq2 i; exact_mod_cast (by omega : 0 < q_fn i)) _).ne')]
      exact Finset.sum_congr rfl fun i _ => Real.log_pow _ _
    rw [hlog_w, hlog_v, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [b_fn]; push_cast; ring
  have hb_ne : b_fn ≠ 0 := by
    intro h0
    have hsum0 : ∑ i : Fin S.card, (b_fn i : ℝ) * Real.log (q_fn i : ℝ) = 0 := by simp [h0]
    rw [hsum_log] at hsum0
    have hlt_r : Real.log ((v ^ a : ℕ) : ℝ) < Real.log ((w ^ b : ℕ) : ℝ) :=
      Real.log_lt_log (by exact_mod_cast Nat.pow_pos hv) (by exact_mod_cast hlt)
    linarith only [hsum0, hlt_r]
  have harch := c_exp_archimedean_n_log_baker_squarefree hS_pos hq2 hq_sqf hq_cop hb_ne
  dsimp only at harch
  set Ω : ℝ := ∏ i : Fin S.card, Real.log (q_fn i : ℝ)
  set B : ℕ := max 1 (Finset.univ.sup fun i : Fin S.card => (b_fn i).natAbs)
  set W : ℝ := Real.log (Ω * (B : ℝ) + 2) + (S.card : ℝ) + 2
  have hΩ_eq : Ω = ∏ q ∈ S, Real.log (q : ℝ) := by
    dsimp only [Ω]; rw [← Finset.prod_coe_sort S]
    exact Fintype.prod_equiv eS.symm (fun i => Real.log (q_fn i : ℝ)) (fun x => Real.log (x.val : ℝ)) (fun _ => rfl)
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ => Real.log_pos (by have := hq2 i; exact_mod_cast (by omega : 1 < q_fn i))
  have hΩ_le_P : Ω ≤ P_pref := by
    rw [hΩ_eq]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * S.card + 130) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) := by
      refine one_le_pow₀ ?_
      have h3 : Real.exp 1 ≤ (S.card : ℝ) + 2 := by
        have : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_pos
        linarith only [this, Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
    have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * S.card + 130) * (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) := by
      nlinarith only [h1, h2]
    have hΩ_nn : 0 ≤ ∏ q ∈ S, Real.log (q : ℝ) := hΩ_eq ▸ hΩ_pos.le
    nlinarith only [hPref, h12, hΩ_nn]
  have hB_le : (B : ℝ) ≤ 2 * H_bd := by
    have hva_le : Real.log ((v ^ a : ℕ) : ℝ) ≤ H_bd :=
      le_trans (Real.log_le_log (by exact_mod_cast Nat.pow_pos hv) (by exact_mod_cast hlt.le)) hwb_le
    have hexp_le : ∀ i : Fin S.card, ((a * ev (q_fn i) : ℕ) : ℝ) ≤ 2 * H_bd ∧ ((b * ew (q_fn i) : ℕ) : ℝ) ≤ 2 * H_bd := by
      intro i
      have hq := hq_mem i
      have h1 : (q_fn i) ^ ev (q_fn i) ≤ v := by
        rw [← hv_eq]; exact Nat.le_of_dvd (Finset.prod_pos fun r hr => pow_pos (by have := hS_ge2 r hr; omega) _)
          (Finset.dvd_prod_of_mem (fun r => r ^ ev r) hq)
      have h2 : (q_fn i) ^ ew (q_fn i) ≤ w := by
        rw [← hw_eq]; exact Nat.le_of_dvd (Finset.prod_pos fun r hr => pow_pos (by have := hS_ge2 r hr; omega) _)
          (Finset.dvd_prod_of_mem (fun r => r ^ ew r) hq)
      have h2a : (2 : ℝ) ^ (a * ev (q_fn i)) ≤ ((v ^ a : ℕ) : ℝ) := by
        have : 2 ^ (a * ev (q_fn i)) ≤ v ^ a := by
          rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (le_trans (Nat.pow_le_pow_left (hq2 i) _) h1) a
        exact_mod_cast this
      have h2b : (2 : ℝ) ^ (b * ew (q_fn i)) ≤ ((w ^ b : ℕ) : ℝ) := by
        have : 2 ^ (b * ew (q_fn i)) ≤ w ^ b := by
          rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (le_trans (Nat.pow_le_pow_left (hq2 i) _) h2) b
        exact_mod_cast this
      have hla := Real.log_le_log (by positivity) h2a
      have hlb := Real.log_le_log (by positivity) h2b
      rw [Real.log_pow] at hla hlb
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      constructor <;> nlinarith only [hla, hlb, hlog2, hva_le, hwb_le,
        Nat.cast_nonneg (α := ℝ) (a * ev (q_fn i)), Nat.cast_nonneg (α := ℝ) (b * ew (q_fn i))]
    dsimp only [B]
    have hsup : ((Finset.univ.sup fun i : Fin S.card => (b_fn i).natAbs : ℕ) : ℝ) ≤ 2 * H_bd := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin S.card)))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i => (b_fn i).natAbs)
      rw [hi₀]
      have hna : ((b_fn i₀).natAbs : ℝ) ≤ max ((b * ew (q_fn i₀) : ℕ) : ℝ) ((a * ev (q_fn i₀) : ℕ) : ℝ) := by
        have : (b_fn i₀).natAbs ≤ max (b * ew (q_fn i₀)) (a * ev (q_fn i₀)) := by dsimp only [b_fn]; omega
        exact_mod_cast this
      exact le_trans hna (max_le (hexp_le i₀).2 (hexp_le i₀).1)
    rcases max_choice 1 (Finset.univ.sup fun i : Fin S.card => (b_fn i).natAbs) with h | h
    · rw [h]; push_cast; linarith only [hH_ge2]
    · rw [h]; exact hsup
  have hW_le : W ≤ Real.log (P_pref * H_bd + 2) + N_bd + 4 := by
    have harg : Ω * (B : ℝ) + 2 ≤ 2 * (P_pref * H_bd + 2) := by
      have h1 : Ω * (B : ℝ) ≤ P_pref * (2 * H_bd) := mul_le_mul hΩ_le_P hB_le (Nat.cast_nonneg B) (by positivity)
      linarith only [h1]
    have hlog := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    dsimp only [W]; linarith only [hlog, hlog2, hN_le]
  have hW_nn : 0 ≤ W := by
    dsimp only [W]; have := Real.log_nonneg (show (1 : ℝ) ≤ Ω * (B : ℝ) + 2 by nlinarith only [hΩ_pos, Nat.cast_nonneg (α := ℝ) B])
    linarith only [this, Nat.cast_nonneg (α := ℝ) S.card]
  -- Now relate `|log(w^b) - log(v^a)|` to `(w^b - v^a) / w^b`:
  have hdiff_pos : 0 < ((w ^ b - v ^ a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < w ^ b - v ^ a)
  have hwb_pos : 0 < ((w ^ b : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hw
  have hva_pos : 0 < ((v ^ a : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hv
  have hdiff_sub : ((w ^ b - v ^ a : ℕ) : ℝ) = ((w ^ b : ℕ) : ℝ) - ((v ^ a : ℕ) : ℝ) := by
    rw [Nat.cast_sub hlt.le]
  have hlog_ub : |∑ i : Fin S.card, (b_fn i : ℝ) * Real.log (q_fn i : ℝ)| ≤ 2 * (((w ^ b - v ^ a : ℕ) : ℝ) / ((w ^ b : ℕ) : ℝ)) := by
    rw [hsum_log, abs_of_pos (sub_pos.mpr (Real.log_lt_log hva_pos (by exact_mod_cast hlt)))]
    rw [← Real.log_div hwb_pos.ne' hva_pos.ne']
    have h1 : Real.log (((w ^ b : ℕ) : ℝ) / ((v ^ a : ℕ) : ℝ)) ≤ ((w ^ b : ℕ) : ℝ) / ((v ^ a : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hwb_pos hva_pos)
    have h2 : ((w ^ b : ℕ) : ℝ) / ((v ^ a : ℕ) : ℝ) - 1 = ((w ^ b - v ^ a : ℕ) : ℝ) / ((v ^ a : ℕ) : ℝ) := by
      rw [hdiff_sub]; field_simp [hva_pos.ne']
    have h3 : ((w ^ b - v ^ a : ℕ) : ℝ) / ((v ^ a : ℕ) : ℝ) ≤ 2 * (((w ^ b - v ^ a : ℕ) : ℝ) / ((w ^ b : ℕ) : ℝ)) := by
      rw [show 2 * (((w ^ b - v ^ a : ℕ) : ℝ) / ((w ^ b : ℕ) : ℝ)) = (2 * ((w ^ b - v ^ a : ℕ) : ℝ)) / ((w ^ b : ℕ) : ℝ) by ring,
          div_le_div_iff₀ hva_pos hwb_pos]
      have hbig_r : ((w ^ b : ℕ) : ℝ) ≤ 2 * ((v ^ a : ℕ) : ℝ) := by exact_mod_cast hbig
      nlinarith only [hbig_r, hdiff_pos]
    linarith only [h1, h2, h3]
  have hcomb : Real.exp (-((2 : ℝ) ^ (450 * S.card + 130) * (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) * Ω * W ^ (3 : ℕ))) ≤
      2 * (((w ^ b - v ^ a : ℕ) : ℝ) / ((w ^ b : ℕ) : ℝ)) := le_trans harch hlog_ub
  have hlog_both := Real.log_le_log (Real.exp_pos _) hcomb
  rw [Real.log_exp, Real.log_mul (by norm_num) (div_pos hdiff_pos hwb_pos).ne',
      Real.log_div hdiff_pos.ne' hwb_pos.ne'] at hlog_both
  have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hpref_W : (2 : ℝ) ^ (450 * S.card + 130) * (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) * Ω * W ^ (3 : ℕ) ≤
      P_pref * (Real.log (P_pref * H_bd + 2) + N_bd + 4) ^ (3 : ℕ) := by
    rw [hΩ_eq]
    exact mul_le_mul hPref (pow_le_pow_left₀ hW_nn hW_le 3) (pow_nonneg hW_nn 3) (by positivity)
  have hW3_ge1 : (1 : ℝ) ≤ P_pref * (Real.log (P_pref * H_bd + 2) + N_bd + 4) ^ (3 : ℕ) := by
    have hlog_nn : 0 ≤ Real.log (P_pref * H_bd + 2) := Real.log_nonneg (by nlinarith only [hP_ge2, hH_ge2])
    have h4 : (4 : ℝ) ≤ Real.log (P_pref * H_bd + 2) + N_bd + 4 := by linarith only [hlog_nn, hN_nn]
    have h64 : (64 : ℝ) ≤ (Real.log (P_pref * H_bd + 2) + N_bd + 4) ^ (3 : ℕ) :=
      calc (64 : ℝ) = 4 ^ (3 : ℕ) := by norm_num
        _ ≤ (Real.log (P_pref * H_bd + 2) + N_bd + 4) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) h4 3
    nlinarith only [hP_ge2, h64]
  linarith only [hlog_both, hlog2, hpref_W, hW3_ge1]

/-- **통합 페르마-카탈랑 마스터 정리 (`master_fermat_catalan_of_uniform_prefactor`)**:
서로소 $x, y, z \ge 1$ 및 $x^p + y^q = z^r$에 대해, 임의의 두 항 $(v, w)$가 공통 크기 상한 $N_{\mathrm{bd}}$ 및
공통 Matveev 전인수 상한 $P_{\mathrm{pref}} \ge 2$를 갖는 쌍별 서로소 무제곱 기저로 표현되면:
$$\log(z^r) \le 10^{11} \cdot P_{\mathrm{pref}} \cdot (\log(x y z + 2)) \cdot
  (\log(P_{\mathrm{pref}} + 2) + N_{\mathrm{bd}} + \log_2(x y z + 2) + 4)^3.$$ -/
theorem master_fermat_catalan_of_uniform_prefactor
    {x y z p q r : ℕ} {P_pref N_bd : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hcop : x.Coprime y) (heq : x ^ p + y ^ q = z ^ r)
    (hP_ge2 : 2 ≤ P_pref) (hN_nn : 0 ≤ N_bd)
    (hrep : ∀ (v w : ℕ), (v = x ∧ w = y ∨ v = x ∧ w = z ∨ v = y ∧ w = z ∨
        v = y ∧ w = x ∨ v = z ∧ w = x ∨ v = z ∧ w = y) →
      ∃ (S : Finset ℕ) (ev ew : ℕ → ℕ),
        (∀ s ∈ S, 2 ≤ s) ∧ (∀ s ∈ S, Squarefree s) ∧
        (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → s₁.Coprime s₂) ∧
        (∀ s ∈ S, s ∣ v * w) ∧
        (∏ s ∈ S, s ^ ev s = v) ∧ (∏ s ∈ S, s ^ ew s = w) ∧
        (S.card : ℝ) ≤ N_bd ∧
        (2 : ℝ) ^ (450 * S.card + 130) * (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) *
          (∏ s ∈ S, Real.log (s : ℝ)) ≤ P_pref) :
    Real.log ((z ^ r : ℕ) : ℝ) ≤
      (10 : ℝ) ^ 11 * P_pref * Real.log (((x * y * z : ℕ) : ℝ) + 2) *
        (Real.log (P_pref + 2) + N_bd + log2R (((x * y * z : ℕ) : ℝ) + 2) + 4) ^ (3 : ℕ) := by
  have hcop_xz : x.Coprime z := by
    refine Nat.coprime_of_dvd fun d hd hdx hdz => ?_
    have h1 : d ∣ x ^ p := dvd_trans hdx (dvd_pow_self x (by omega))
    have h2 : d ∣ z ^ r := dvd_trans hdz (dvd_pow_self z (by omega))
    have h3 : d ∣ y ^ q := by
      have : y ^ q = z ^ r - x ^ p := by omega
      rw [this]; exact Nat.dvd_sub h2 h1
    exact hd.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdx (hd.dvd_of_dvd_pow h3))
  have hcop_yz : y.Coprime z := by
    refine Nat.coprime_of_dvd fun d hd hdy hdz => ?_
    have h1 : d ∣ y ^ q := dvd_trans hdy (dvd_pow_self y (by omega))
    have h2 : d ∣ z ^ r := dvd_trans hdz (dvd_pow_self z (by omega))
    have h3 : d ∣ x ^ p := by
      have : x ^ p = z ^ r - y ^ q := by omega
      rw [this]; exact Nat.dvd_sub h2 h1
    exact hd.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hd.dvd_of_dvd_pow h3) hdy)
  set H : ℝ := Real.log ((z ^ r : ℕ) : ℝ)
  set H_bd : ℝ := max 2 H
  have hH_nn : 0 ≤ H := Real.log_nonneg (by exact_mod_cast Nat.one_le_pow r z hz)
  have hH_bd_ge2 : 2 ≤ H_bd := le_max_left 2 H
  have hH_le_Hbd : H ≤ H_bd := le_max_right 2 H
  have hxp_le_Hbd : Real.log ((x ^ p : ℕ) : ℝ) ≤ H_bd :=
    le_trans (Real.log_le_log (by exact_mod_cast Nat.pow_pos hx) (by exact_mod_cast (by omega : x ^ p ≤ z ^ r))) hH_le_Hbd
  have hyq_le_Hbd : Real.log ((y ^ q : ℕ) : ℝ) ≤ H_bd :=
    le_trans (Real.log_le_log (by exact_mod_cast Nat.pow_pos hy) (by exact_mod_cast (by omega : y ^ q ≤ z ^ r))) hH_le_Hbd
  have hxyz_pos : 1 ≤ x * y * z := Nat.mul_pos (Nat.mul_pos hx hy) hz
  set L_xyz : ℝ := Real.log (((x * y * z : ℕ) : ℝ) + 2)
  have hLxyz_ge1 : 1 ≤ L_xyz := by
    have h3 : Real.exp 1 ≤ ((x * y * z : ℕ) : ℝ) + 2 := by
      have h1 : (1 : ℝ) ≤ ((x * y * z : ℕ) : ℝ) := by exact_mod_cast hxyz_pos
      linarith only [h1, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  -- Parity: at least one of `x, y, z` is even!
  have h2_dvd : 2 ∣ z ∨ 2 ∣ x ∨ 2 ∣ y := by
    by_cases h2x : 2 ∣ x
    · exact Or.inr (Or.inl h2x)
    · by_cases h2y : 2 ∣ y
      · exact Or.inr (Or.inr h2y)
      · left
        have hxp_odd : x ^ p % 2 = 1 := by rw [Nat.pow_mod, show x % 2 = 1 by omega, one_pow, Nat.one_mod]
        have hyq_odd : y ^ q % 2 = 1 := by rw [Nat.pow_mod, show y % 2 = 1 by omega, one_pow, Nat.one_mod]
        have hzr_even : 2 ∣ z ^ r := by omega
        exact Nat.prime_two.dvd_of_dvd_pow hzr_even
  -- Helper: bound `log(u^eu)` when `2 ∣ u` and `u^eu = ± (v^a ± w^b)`!
  have h2adic_bound : ∀ {u v w eu a b : ℕ},
      1 ≤ u → 1 ≤ v → 1 ≤ w → 1 ≤ eu → 1 ≤ a → 1 ≤ b →
      v.Coprime w → u.Coprime v → u.Coprime w → 2 ∣ u → u ≤ x * y * z →
      Real.log ((v ^ a : ℕ) : ℝ) ≤ H_bd → Real.log ((w ^ b : ℕ) : ℝ) ≤ H_bd →
      (v = x ∧ w = y ∨ v = x ∧ w = z ∨ v = y ∧ w = z ∨
        v = y ∧ w = x ∨ v = z ∧ w = x ∨ v = z ∧ w = y) →
      ((((2 : ℤ) ^ eu) ∣ ((v : ℤ) ^ a - (w : ℤ) ^ b) ∧ v ^ a ≠ w ^ b) ∨
        ((2 : ℤ) ^ eu) ∣ ((v : ℤ) ^ a + (w : ℤ) ^ b)) →
      Real.log ((u ^ eu : ℕ) : ℝ) ≤
        8000 * P_pref * L_xyz * (Real.log (2 * P_pref * H_bd + 2) + N_bd + 4) ^ (2 : ℕ) := by
    intro u v w eu a b hu hv hw heu ha hb hcop_vw hcop_uv hcop_uw h2u hu_le hva_le hwb_le hvw_case hdvd2
    obtain ⟨S, ev, ew, hS2, hSsqf, hScop, hSrad, hv_eq, hw_eq, hScard, hSpref⟩ := hrep v w hvw_case
    have hSnd : ∀ s ∈ S, ¬ 2 ∣ s := fun s hs h2s => by
      have h2vw : 2 ∣ v * w := dvd_trans h2s (hSrad s hs)
      rcases Nat.prime_two.dvd_mul.mp h2vw with h2v | h2w
      · exact Nat.prime_two.not_dvd_one (hcop_uv.gcd_eq_one ▸ Nat.dvd_gcd h2u h2v)
      · exact Nat.prime_two.not_dvd_one (hcop_uw.gcd_eq_one ▸ Nat.dvd_gcd h2u h2w)
    have hpad := padic_val_power_sum_diff_of_squarefree_basis hv hw hcop_vw ha hb Nat.prime_two
      hS2 hSsqf hScop hSnd hv_eq hw_eq hP_ge2 hSpref hScard hN_nn hH_bd_ge2 hva_le hwb_le hdvd2
    have h2div : (2 : ℝ) / Real.log 2 ≤ 4 := by
      rw [div_le_iff₀ (by linarith only [hlog2_ge])]; linarith only [hlog2_ge]
    have heu_le : (eu : ℝ) ≤ 8000 * P_pref * (Real.log (2 * P_pref * H_bd + 2) + N_bd + 4) ^ (2 : ℕ) := by
      have h1 : (eu : ℝ) * (1 / 2) ≤ (eu : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg eu)
      have h2 : 1000 * ((2 : ℝ) / Real.log 2) * P_pref * (Real.log (2 * P_pref * H_bd + 2) + N_bd + 4) ^ (2 : ℕ) ≤
          4000 * P_pref * (Real.log (2 * P_pref * H_bd + 2) + N_bd + 4) ^ (2 : ℕ) := by
        have hnn : 0 ≤ P_pref * (Real.log (2 * P_pref * H_bd + 2) + N_bd + 4) ^ (2 : ℕ) := by positivity
        nlinarith only [h2div, hnn]
      push_cast at hpad
      linarith only [h1, hpad, h2]
    have hlogu_le : Real.log (u : ℝ) ≤ L_xyz :=
      Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast (by omega : u ≤ x * y * z + 2))
    rw [Nat.cast_pow, Real.log_pow]
    calc (eu : ℝ) * Real.log (u : ℝ)
        ≤ (8000 * P_pref * (Real.log (2 * P_pref * H_bd + 2) + N_bd + 4) ^ (2 : ℕ)) * L_xyz :=
          mul_le_mul heu_le hlogu_le (Real.log_nonneg (by exact_mod_cast hu)) (by positivity)
      _ = 8000 * P_pref * L_xyz * (Real.log (2 * P_pref * H_bd + 2) + N_bd + 4) ^ (2 : ℕ) := by ring
  -- Now establish `H ≤ 9000 * P_pref * L_xyz * (Real.log (2 * P_pref * H_bd + 2) + N_bd + 4)^3`!
  have hH_raw : H ≤ 9000 * P_pref * L_xyz * (Real.log (2 * P_pref * H_bd + 2) + N_bd + 4) ^ (3 : ℕ) := by
    set W_all : ℝ := Real.log (2 * P_pref * H_bd + 2) + N_bd + 4
    have hWall_ge4 : 4 ≤ W_all := by
      have : 0 ≤ Real.log (2 * P_pref * H_bd + 2) := Real.log_nonneg (by nlinarith only [hP_ge2, hH_bd_ge2])
      dsimp only [W_all]; linarith only [this, hN_nn]
    have hW2_le_W3 : W_all ^ (2 : ℕ) ≤ W_all ^ (3 : ℕ) := by nlinarith only [hWall_ge4]
    rcases h2_dvd with h2z | h2x | h2y
    · -- `2 ∣ z` ⇒ `2^r ∣ z^r = x^p + y^q`!
      have hdvd2 : ((2 : ℤ) ^ r) ∣ ((x : ℤ) ^ p + (y : ℤ) ^ q) := by
        have hnat : 2 ^ r ∣ x ^ p + y ^ q := by rw [heq]; exact pow_dvd_pow_of_dvd h2z r
        exact_mod_cast hnat
      have hbd := h2adic_bound hz hx hy hr hp hq hcop hcop_xz.symm hcop_yz.symm h2z
        (Nat.le_of_dvd hxyz_pos ⟨x * y, by ring⟩) hxp_le_Hbd hyq_le_Hbd (Or.inl ⟨rfl, rfl⟩) (Or.inr hdvd2)
      have h1 : 8000 * P_pref * L_xyz * W_all ^ (2 : ℕ) ≤ 9000 * P_pref * L_xyz * W_all ^ (3 : ℕ) := by
        have hnn : 0 ≤ P_pref * L_xyz := by positivity
        nlinarith only [hW2_le_W3, hnn, hWall_ge4]
      exact le_trans hbd h1
    · -- `2 ∣ x` ⇒ `2^p ∣ x^p = z^r - y^q` + Archimedean gap on `(y^q, z^r)`!
      have hlt_yz : y ^ q < z ^ r := by have := Nat.pow_pos hx (n := p); omega
      have hdvd2 : ((2 : ℤ) ^ p) ∣ ((y : ℤ) ^ q - (z : ℤ) ^ r) := by
        have hnat : 2 ^ p ∣ z ^ r - y ^ q := by
          rw [show z ^ r - y ^ q = x ^ p by omega]; exact pow_dvd_pow_of_dvd h2x p
        have hint : ((2 : ℤ) ^ p) ∣ ((z : ℤ) ^ r - (y : ℤ) ^ q) := by
          have hsub : (((z ^ r - y ^ q : ℕ) : ℤ)) = (z : ℤ) ^ r - (y : ℤ) ^ q := by
            rw [Nat.cast_sub hlt_yz.le]; push_cast; rfl
          rw [← hsub]; exact_mod_cast hnat
        exact dvd_neg.mp (by simpa only [neg_sub] using hint)
      have hbd_x := h2adic_bound hx hy hz hp hq hr hcop_yz hcop hcop_xz h2x
        (Nat.le_of_dvd hxyz_pos ⟨y * z, by ring⟩) hyq_le_Hbd hH_le_Hbd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        (Or.inl ⟨hdvd2, by omega⟩)
      by_cases hhalf : z ^ r ≤ 2 * x ^ p
      · have hlog_h := Real.log_le_log (by exact_mod_cast Nat.pow_pos hz) (by exact_mod_cast hhalf : ((z ^ r : ℕ) : ℝ) ≤ 2 * ((x ^ p : ℕ) : ℝ))
        rw [Real.log_mul (by norm_num) (by exact_mod_cast (Nat.pow_pos hx (n := p)).ne')] at hlog_h
        have hlog2_le : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
        have h1 : 1 + 8000 * P_pref * L_xyz * W_all ^ (2 : ℕ) ≤ 9000 * P_pref * L_xyz * W_all ^ (3 : ℕ) := by
          have hPL : (2 : ℝ) ≤ P_pref * L_xyz := by nlinarith only [hP_ge2, hLxyz_ge1]
          nlinarith only [hW2_le_W3, hPL, hWall_ge4]
        linarith only [hlog_h, hlog2_le, hbd_x, h1]
      · push Not at hhalf
        have hbig_y : z ^ r ≤ 2 * y ^ q := by omega
        obtain ⟨S, ev, ew, hS2, hSsqf, hScop, _, hv_eq, hw_eq, hScard, hSpref⟩ :=
          hrep y z (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have harch := arch_gap_power_of_squarefree_basis hy hz hq hr hlt_yz hbig_y hS2 hSsqf hScop
          hv_eq hw_eq hP_ge2 hSpref hScard hN_nn hH_bd_ge2 hH_le_Hbd
        rw [show z ^ r - y ^ q = x ^ p by omega] at harch
        have hlog_mono : Real.log (P_pref * H_bd + 2) ≤ Real.log (2 * P_pref * H_bd + 2) :=
          Real.log_le_log (by positivity) (by nlinarith only [hP_ge2, hH_bd_ge2])
        have hW_mono : (Real.log (P_pref * H_bd + 2) + N_bd + 4) ^ (3 : ℕ) ≤ W_all ^ (3 : ℕ) := by
          refine pow_le_pow_left₀ ?_ (by dsimp only [W_all]; linarith only [hlog_mono]) 3
          have : 0 ≤ Real.log (P_pref * H_bd + 2) := Real.log_nonneg (by nlinarith only [hP_ge2, hH_bd_ge2])
          linarith only [this, hN_nn]
        have harch2 : H - Real.log ((x ^ p : ℕ) : ℝ) ≤ 2 * P_pref * L_xyz * W_all ^ (3 : ℕ) := by
          have h1 : 2 * P_pref * W_all ^ (3 : ℕ) ≤ 2 * P_pref * L_xyz * W_all ^ (3 : ℕ) := by
            have hnn : 0 ≤ 2 * P_pref * W_all ^ (3 : ℕ) := by positivity
            nlinarith only [hLxyz_ge1, hnn]
          exact le_trans harch (le_trans (mul_le_mul_of_nonneg_left hW_mono (by positivity)) h1)
        have hnn : 0 ≤ P_pref * L_xyz := by positivity
        nlinarith only [hbd_x, harch2, hW2_le_W3, hnn, hWall_ge4]
    · -- `2 ∣ y` ⇒ symmetric!
      have hlt_xz : x ^ p < z ^ r := by have := Nat.pow_pos hy (n := q); omega
      have hdvd2 : ((2 : ℤ) ^ q) ∣ ((x : ℤ) ^ p - (z : ℤ) ^ r) := by
        have hnat : 2 ^ q ∣ z ^ r - x ^ p := by
          rw [show z ^ r - x ^ p = y ^ q by omega]; exact pow_dvd_pow_of_dvd h2y q
        have hint : ((2 : ℤ) ^ q) ∣ ((z : ℤ) ^ r - (x : ℤ) ^ p) := by
          have hsub : (((z ^ r - x ^ p : ℕ) : ℤ)) = (z : ℤ) ^ r - (x : ℤ) ^ p := by
            rw [Nat.cast_sub hlt_xz.le]; push_cast; rfl
          rw [← hsub]; exact_mod_cast hnat
        exact dvd_neg.mp (by simpa only [neg_sub] using hint)
      have hbd_y := h2adic_bound hy hx hz hq hp hr hcop_xz hcop.symm hcop_yz h2y
        (Nat.le_of_dvd hxyz_pos ⟨x * z, by ring⟩) hxp_le_Hbd hH_le_Hbd (Or.inr (Or.inl ⟨rfl, rfl⟩))
        (Or.inl ⟨hdvd2, by omega⟩)
      by_cases hhalf : z ^ r ≤ 2 * y ^ q
      · have hlog_h := Real.log_le_log (by exact_mod_cast Nat.pow_pos hz) (by exact_mod_cast hhalf : ((z ^ r : ℕ) : ℝ) ≤ 2 * ((y ^ q : ℕ) : ℝ))
        rw [Real.log_mul (by norm_num) (by exact_mod_cast (Nat.pow_pos hy (n := q)).ne')] at hlog_h
        have hlog2_le : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
        have h1 : 1 + 8000 * P_pref * L_xyz * W_all ^ (2 : ℕ) ≤ 9000 * P_pref * L_xyz * W_all ^ (3 : ℕ) := by
          have hPL : (2 : ℝ) ≤ P_pref * L_xyz := by nlinarith only [hP_ge2, hLxyz_ge1]
          nlinarith only [hW2_le_W3, hPL, hWall_ge4]
        linarith only [hlog_h, hlog2_le, hbd_y, h1]
      · push Not at hhalf
        have hbig_x : z ^ r ≤ 2 * x ^ p := by omega
        obtain ⟨S, ev, ew, hS2, hSsqf, hScop, _, hv_eq, hw_eq, hScard, hSpref⟩ :=
          hrep x z (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have harch := arch_gap_power_of_squarefree_basis hx hz hp hr hlt_xz hbig_x hS2 hSsqf hScop
          hv_eq hw_eq hP_ge2 hSpref hScard hN_nn hH_bd_ge2 hH_le_Hbd
        rw [show z ^ r - x ^ p = y ^ q by omega] at harch
        have hlog_mono : Real.log (P_pref * H_bd + 2) ≤ Real.log (2 * P_pref * H_bd + 2) :=
          Real.log_le_log (by positivity) (by nlinarith only [hP_ge2, hH_bd_ge2])
        have hW_mono : (Real.log (P_pref * H_bd + 2) + N_bd + 4) ^ (3 : ℕ) ≤ W_all ^ (3 : ℕ) := by
          refine pow_le_pow_left₀ ?_ (by dsimp only [W_all]; linarith only [hlog_mono]) 3
          have : 0 ≤ Real.log (P_pref * H_bd + 2) := Real.log_nonneg (by nlinarith only [hP_ge2, hH_bd_ge2])
          linarith only [this, hN_nn]
        have harch2 : H - Real.log ((y ^ q : ℕ) : ℝ) ≤ 2 * P_pref * L_xyz * W_all ^ (3 : ℕ) := by
          have h1 : 2 * P_pref * W_all ^ (3 : ℕ) ≤ 2 * P_pref * L_xyz * W_all ^ (3 : ℕ) := by
            have hnn : 0 ≤ 2 * P_pref * W_all ^ (3 : ℕ) := by positivity
            nlinarith only [hLxyz_ge1, hnn]
          exact le_trans harch (le_trans (mul_le_mul_of_nonneg_left hW_mono (by positivity)) h1)
        have hnn : 0 ≤ P_pref * L_xyz := by positivity
        nlinarith only [hbd_y, harch2, hW2_le_W3, hnn, hWall_ge4]
  -- Bootstrap `H ≤ 9000 * P_pref * L_xyz * (log(2 * P_pref * H_bd + 2) + N_bd + 4)^3`!
  set K_fac : ℝ := Real.log (P_pref + 2) + N_bd + 4
  have hK_ge4 : 4 ≤ K_fac := by
    have : 0 ≤ Real.log (P_pref + 2) := Real.log_nonneg (by linarith only [hP_ge2])
    dsimp only [K_fac]; linarith only [this, hN_nn]
  have hL2_gt1 : 1 < log2R (((x * y * z : ℕ) : ℝ) + 2) := by
    dsimp only [log2R]
    have h3 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
    have hlog3 : 1 < Real.log 3 := by
      have := Real.log_lt_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
    exact lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) (le_max_left 3 _))
  have hW_lin : Real.log (2 * P_pref * H_bd + 2) + N_bd + 4 ≤ K_fac + 1 + Real.log (H + 2) := by
    have hHbd_le : H_bd ≤ H + 2 := max_le (by linarith only [hH_nn]) (by linarith)
    have harg : 2 * P_pref * H_bd + 2 ≤ 2 * (P_pref + 2) * (H + 2) := by nlinarith only [hP_ge2, hH_nn, hHbd_le]
    have hlog1 := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by positivity) (by linarith only [hH_nn]), Real.log_mul (by norm_num) (by positivity)] at hlog1
    have hlog2_le : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    dsimp only [K_fac]; linarith only [hlog1, hlog2_le]
  have hW_nn : 0 ≤ Real.log (2 * P_pref * H_bd + 2) + N_bd + 4 := by
    have : 0 ≤ Real.log (2 * P_pref * H_bd + 2) := Real.log_nonneg (by nlinarith only [hP_ge2, hH_bd_ge2])
    linarith only [this, hN_nn]
  set G : ℝ := Real.log (P_pref + 2) + N_bd + log2R (((x * y * z : ℕ) : ℝ) + 2) + 4
  have hK_le_G : K_fac ≤ G := by dsimp only [K_fac, G]; linarith only [hL2_gt1]
  have hG_ge5 : 5 ≤ G := by linarith only [hK_ge4, hL2_gt1, show G = K_fac + log2R (((x * y * z : ℕ) : ℝ) + 2) by dsimp only [K_fac, G]; ring]
  by_cases hcase : Real.log (H + 2) ≤ K_fac + 1
  · have hW_le_3G : Real.log (2 * P_pref * H_bd + 2) + N_bd + 4 ≤ 3 * G := by linarith only [hW_lin, hcase, hK_le_G, hG_ge5]
    have hcube := pow_le_pow_left₀ hW_nn hW_le_3G 3
    rw [mul_pow] at hcube
    have h1 : H ≤ 9000 * P_pref * L_xyz * (27 * G ^ (3 : ℕ)) := by
      calc H ≤ 9000 * P_pref * L_xyz * (Real.log (2 * P_pref * H_bd + 2) + N_bd + 4) ^ (3 : ℕ) := hH_raw
        _ ≤ 9000 * P_pref * L_xyz * (3 ^ (3 : ℕ) * G ^ (3 : ℕ)) := mul_le_mul_of_nonneg_left hcube (by positivity)
        _ = 9000 * P_pref * L_xyz * (27 * G ^ (3 : ℕ)) := by norm_num
    have hnn : 0 ≤ P_pref * L_xyz * G ^ (3 : ℕ) := by positivity
    linarith only [h1, hnn, show 9000 * P_pref * L_xyz * (27 * G ^ (3 : ℕ)) = 243000 * (P_pref * L_xyz * G ^ (3 : ℕ)) by ring,
      show (10 : ℝ) ^ 11 * P_pref * L_xyz * G ^ (3 : ℕ) = (10 : ℝ) ^ 11 * (P_pref * L_xyz * G ^ (3 : ℕ)) by ring]
  · push Not at hcase
    have hW_le_2logH : Real.log (2 * P_pref * H_bd + 2) + N_bd + 4 ≤ 2 * Real.log (H + 2) := by
      linarith only [hW_lin, hcase]
    have hcube := pow_le_pow_left₀ hW_nn hW_le_2logH 3
    rw [mul_pow] at hcube
    set A : ℝ := 72000 * P_pref * L_xyz
    have hA_ge2 : 2 ≤ A := by dsimp only [A]; nlinarith only [hP_ge2, hLxyz_ge1]
    have hH_le_A : H ≤ A * (Real.log (H + 2)) ^ (3 : ℕ) := by
      calc H ≤ 9000 * P_pref * L_xyz * (Real.log (2 * P_pref * H_bd + 2) + N_bd + 4) ^ (3 : ℕ) := hH_raw
        _ ≤ 9000 * P_pref * L_xyz * (2 ^ (3 : ℕ) * (Real.log (H + 2)) ^ (3 : ℕ)) := mul_le_mul_of_nonneg_left hcube (by positivity)
        _ = A * (Real.log (H + 2)) ^ (3 : ℕ) := by dsimp only [A]; ring
    have hboot := bootstrap_log_cube_m117 hH_nn hA_ge2 hH_le_A
    have hlogA_le : Real.log (A + 2) ≤ 4 * G := by
      have harg : A + 2 ≤ 72002 * (P_pref + 2) * max 3 L_xyz := by
        have h1 : L_xyz ≤ max 3 L_xyz := le_max_right 3 L_xyz
        have h2 : (1 : ℝ) ≤ (P_pref + 2) * max 3 L_xyz := by nlinarith only [hP_ge2, le_max_left (3 : ℝ) L_xyz]
        have h3 : P_pref * L_xyz ≤ (P_pref + 2) * max 3 L_xyz :=
          mul_le_mul (by linarith) h1 (by linarith only [hLxyz_ge1]) (by linarith only [hP_ge2])
        dsimp only [A]; nlinarith only [h2, h3]
      have hlog1 := Real.log_le_log (by linarith only [hA_ge2]) harg
      rw [Real.log_mul (by positivity) (by linarith [le_max_left (3 : ℝ) L_xyz]),
          Real.log_mul (by norm_num) (by linarith only [hP_ge2])] at hlog1
      have hlog72k : Real.log 72002 ≤ 15 := by
        have h2e : (2.5 : ℝ) ≤ Real.exp 1 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        have h15 : (72002 : ℝ) ≤ Real.exp 15 := by
          calc (72002 : ℝ) ≤ (2.5 : ℝ) ^ (15 : ℕ) := by norm_num
            _ ≤ (Real.exp 1) ^ (15 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 15
            _ = Real.exp 15 := by rw [← Real.exp_natCast_mul]; norm_num
        have := Real.log_le_log (by norm_num) h15; rwa [Real.log_exp] at this
      change Real.log (A + 2) ≤ Real.log 72002 + Real.log (P_pref + 2) + log2R (((x * y * z : ℕ) : ℝ) + 2) at hlog1
      dsimp only [G]
      have hlogP_nn : 0 ≤ Real.log (P_pref + 2) := Real.log_nonneg (by linarith only [hP_ge2])
      linarith only [hlog1, hlog72k, hlogP_nn, hN_nn, hL2_gt1]
    have hcubeA := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hA_ge2])) hlogA_le 3
    rw [mul_pow] at hcubeA
    have h1 : H ≤ 8000 * A * (64 * G ^ (3 : ℕ)) := by
      calc H ≤ 8000 * A * (Real.log (A + 2)) ^ (3 : ℕ) := hboot
        _ ≤ 8000 * A * (4 ^ (3 : ℕ) * G ^ (3 : ℕ)) := mul_le_mul_of_nonneg_left hcubeA (by positivity)
        _ = 8000 * A * (64 * G ^ (3 : ℕ)) := by norm_num
    have hnn : 0 ≤ P_pref * L_xyz * G ^ (3 : ℕ) := by positivity
    have hrew : 8000 * A * (64 * G ^ (3 : ℕ)) = 36864000000 * (P_pref * L_xyz * G ^ (3 : ℕ)) := by dsimp only [A]; ring
    linarith only [h1, hrew, hnn, show (10 : ℝ) ^ 11 * P_pref * L_xyz * G ^ (3 : ℕ) = (10 : ℝ) ^ 11 * (P_pref * L_xyz * G ^ (3 : ℕ)) by ring]

end SquarefreeBasisPowerEngine

/-! ### 4절: 5대 주정리 (무제곱 기저 페르마-카탈랑-빌 다항로그 `abc`, $K$-스펙트럼, 전역 $R_{\mathrm{sq}}(xyz)$ $\log_3^1/\log_2$, 일반 계수 $A x^p + B y^q = C z^r$) -/

section HeadlineTheorems

/-- **주정리 117.4 (`unconditional_polylog_fermat_catalan_of_bounded_valuation_spectrum`)**:
절대 상수 $C > 0$가 존재하여, 임의의 지수 스펙트럼 크기 상한 $K \ge 1$ 및
$|\mathrm{Spec}(x)|, |\mathrm{Spec}(y)|, |\mathrm{Spec}(z)| \le K$인 **모든** 서로소 $x, y, z \ge 1$
($\omega(x), \omega(y), \omega(z)$ 및 제곱충만 소인수 개수 모두 완전 무제한!)과
임의의 $p, q, r \ge 1$에 대해 $x^p + y^q = z^r$이면:
$$\log(z^r) \le \exp\bigl(C \cdot K \cdot \log(K + 2)\bigr) \cdot
  (\log(\operatorname{rad}(x y z) + 2))^{2 K} \cdot \log(x y z + 2) \cdot (\log_2(x y z + 2))^3.$$ -/
theorem unconditional_polylog_fermat_catalan_of_bounded_valuation_spectrum :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K x y z p q r : ℕ), 1 ≤ K → 1 ≤ x → 1 ≤ y → 1 ≤ z → 1 ≤ p → 1 ≤ q → 1 ≤ r →
        x.Coprime y → x ^ p + y ^ q = z ^ r →
        (valSpectrum x).card ≤ K → (valSpectrum y).card ≤ K → (valSpectrum z).card ≤ K →
        Real.log ((z ^ r : ℕ) : ℝ) ≤
          Real.exp (C * (K : ℝ) * Real.log ((K : ℝ) + 2)) *
            (Real.log ((rad (x * y * z) : ℝ) + 2)) ^ (2 * K) *
            Real.log (((x * y * z : ℕ) : ℝ) + 2) *
            (log2R (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) := by
  refine ⟨20000, by norm_num, ?_⟩
  intro K x y z p q r hK hx hy hz hp hq hr hcop heq hSx hSy hSz
  have hcop_xz : x.Coprime z := by
    refine Nat.coprime_of_dvd fun d hd hdx hdz => ?_
    have h1 : d ∣ x ^ p := dvd_trans hdx (dvd_pow_self x (by omega))
    have h2 : d ∣ z ^ r := dvd_trans hdz (dvd_pow_self z (by omega))
    have h3 : d ∣ y ^ q := by rw [show y ^ q = z ^ r - x ^ p by omega]; exact Nat.dvd_sub h2 h1
    exact hd.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdx (hd.dvd_of_dvd_pow h3))
  have hcop_yz : y.Coprime z := by
    refine Nat.coprime_of_dvd fun d hd hdy hdz => ?_
    have h1 : d ∣ y ^ q := dvd_trans hdy (dvd_pow_self y (by omega))
    have h2 : d ∣ z ^ r := dvd_trans hdz (dvd_pow_self z (by omega))
    have h3 : d ∣ x ^ p := by rw [show x ^ p = z ^ r - y ^ q by omega]; exact Nat.dvd_sub h2 h1
    exact hd.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hd.dvd_of_dvd_pow h3) hdy)
  set R : ℕ := rad (x * y * z)
  set L_R : ℝ := Real.log ((R : ℝ) + 2)
  set L_xyz : ℝ := Real.log (((x * y * z : ℕ) : ℝ) + 2)
  set L2_xyz : ℝ := log2R (((x * y * z : ℕ) : ℝ) + 2)
  have hR_pos : 1 ≤ R := rad_pos _
  have hLR_ge1 : 1 ≤ L_R := by
    have h3 : Real.exp 1 ≤ (R : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_pos
      linarith only [this, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hxyz_pos : 1 ≤ x * y * z := Nat.mul_pos (Nat.mul_pos hx hy) hz
  have hLxyz_ge1 : 1 ≤ L_xyz := by
    have h3 : Real.exp 1 ≤ ((x * y * z : ℕ) : ℝ) + 2 := by
      have : (1 : ℝ) ≤ ((x * y * z : ℕ) : ℝ) := by exact_mod_cast hxyz_pos
      linarith only [this, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hL2_gt1 : 1 < L2_xyz := by
    dsimp only [L2_xyz, log2R]
    have h3 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
    have hlog3 : 1 < Real.log 3 := by
      have := Real.log_lt_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
    exact lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) (le_max_left 3 _))
  have hR_le_xyz : R ≤ x * y * z := by
    dsimp only [R, rad]
    have hne : x * y * z ≠ 0 := by omega
    have h1 := Nat.prod_primeFactors_pow_factorization hne
    refine Nat.le_of_dvd (by omega) ?_
    conv_rhs => rw [h1]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => dvd_pow_self q
      (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hq) hne (Nat.dvd_of_mem_primeFactors hq)).ne'
  have hLR_le_Lxyz : L_R ≤ L_xyz := by
    have hR_r : (R : ℝ) ≤ ((x * y * z : ℕ) : ℝ) := by exact_mod_cast hR_le_xyz
    exact Real.log_le_log (by positivity) (by linarith only [hR_r])
  have hlogK_ge1 : 1 ≤ Real.log ((K : ℝ) + 2) := by
    have h3 : Real.exp 1 ≤ (K : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith only [this, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hK_r1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  -- Define `P_pref := Real.exp (2000 * K * log(K + 2)) * L_R ^ (2 * K)`!
  set P_pref : ℝ := Real.exp (2000 * (K : ℝ) * Real.log ((K : ℝ) + 2)) * L_R ^ (2 * K)
  have hP_ge2 : 2 ≤ P_pref := by
    have h1 : (2 : ℝ) ≤ Real.exp (2000 * (K : ℝ) * Real.log ((K : ℝ) + 2)) := by
      have : (1 : ℝ) ≤ 2000 * (K : ℝ) * Real.log ((K : ℝ) + 2) := by nlinarith only [hK_r1, hlogK_ge1]
      linarith only [this, Real.add_one_le_exp (2000 * (K : ℝ) * Real.log ((K : ℝ) + 2))]
    have h2 : (1 : ℝ) ≤ L_R ^ (2 * K) := one_le_pow₀ hLR_ge1
    dsimp only [P_pref]; nlinarith only [h1, h2]
  have hrep : ∀ (v w : ℕ), (v = x ∧ w = y ∨ v = x ∧ w = z ∨ v = y ∧ w = z ∨
      v = y ∧ w = x ∨ v = z ∧ w = x ∨ v = z ∧ w = y) →
      ∃ (S : Finset ℕ) (ev ew : ℕ → ℕ),
        (∀ s ∈ S, 2 ≤ s) ∧ (∀ s ∈ S, Squarefree s) ∧
        (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → s₁.Coprime s₂) ∧
        (∀ s ∈ S, s ∣ v * w) ∧
        (∏ s ∈ S, s ^ ev s = v) ∧ (∏ s ∈ S, s ^ ew s = w) ∧
        (S.card : ℝ) ≤ 2 * (K : ℝ) ∧
        (2 : ℝ) ^ (450 * S.card + 130) * (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) *
          (∏ s ∈ S, Real.log (s : ℝ)) ≤ P_pref := by
    intro v w hvw
    have hv_hw : 1 ≤ v ∧ 1 ≤ w ∧ v.Coprime w ∧ (valSpectrum v).card ≤ K ∧ (valSpectrum w).card ≤ K ∧ rad (v * w) ≤ R := by
      have hrad_sub : ∀ {u : ℕ}, u ∣ x * y * z → rad u ≤ R := fun {u} hdvd => by
        refine Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
          (Nat.primeFactors_mono hdvd (by omega)))
      rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hx, hy, hcop, hSx, hSy, hrad_sub ⟨z, by ring⟩⟩
      · exact ⟨hx, hz, hcop_xz, hSx, hSz, hrad_sub ⟨y, by ring⟩⟩
      · exact ⟨hy, hz, hcop_yz, hSy, hSz, hrad_sub ⟨x, by ring⟩⟩
      · exact ⟨hy, hx, hcop.symm, hSy, hSx, hrad_sub ⟨z, by ring⟩⟩
      · exact ⟨hz, hx, hcop_xz.symm, hSz, hSx, hrad_sub ⟨y, by ring⟩⟩
      · exact ⟨hz, hy, hcop_yz.symm, hSz, hSy, hrad_sub ⟨x, by ring⟩⟩
    obtain ⟨hv, hw, hcop_vw, hSv, hSw, hrad_le⟩ := hv_hw
    obtain ⟨hS2, hSsqf, hScop, hSrad, hScard_le⟩ := specBasis_properties hv hw hcop_vw
    obtain ⟨hv_eq, hw_eq⟩ := specBasis_prod_eq hv hw hcop_vw
    have hS_dvd_vw : ∀ s ∈ specBasis v w, s ∣ v * w := fun s hs =>
      dvd_trans (hSrad s hs) (by
        dsimp only [rad]
        have h1 := Nat.prod_primeFactors_pow_factorization (Nat.mul_pos hv hw).ne'
        conv_rhs => rw [h1]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => dvd_pow_self q
          (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hq) (Nat.mul_pos hv hw).ne'
            (Nat.dvd_of_mem_primeFactors hq)).ne')
    refine ⟨specBasis v w, specExp v, specExp w, hS2, hSsqf, hScop, hS_dvd_vw, hv_eq, hw_eq,
      by exact_mod_cast (by omega : (specBasis v w).card ≤ 2 * K), ?_⟩
    have hcard_2K : (specBasis v w).card ≤ 2 * K := by omega
    have hprod_le : ∏ s ∈ specBasis v w, Real.log (s : ℝ) ≤ L_R ^ (2 * K) := by
      have h1 : ∏ s ∈ specBasis v w, Real.log (s : ℝ) ≤ ∏ _s ∈ specBasis v w, L_R := by
        refine Finset.prod_le_prod₀ (fun s hs => Real.log_nonneg (by have := hS2 s hs; exact_mod_cast (by omega : 1 ≤ s))) fun s hs => ?_
        have hs_le_R : s ≤ R := le_trans (Nat.le_of_dvd (rad_pos _) (hSrad s hs)) hrad_le
        have hs_pos : (0 : ℝ) < (s : ℝ) := by have := hS2 s hs; exact_mod_cast (by omega : 0 < s)
        have hs_r : (s : ℝ) ≤ (R : ℝ) := by exact_mod_cast hs_le_R
        exact Real.log_le_log hs_pos (by linarith only [hs_r])
      rw [Finset.prod_const] at h1
      exact le_trans h1 (pow_le_pow_right₀ hLR_ge1 hcard_2K)
    have hcoeff_le : (2 : ℝ) ^ (450 * (specBasis v w).card + 130) *
        (Real.log (((specBasis v w).card : ℝ) + 2)) ^ (4 * (specBasis v w).card) ≤
        Real.exp (2000 * (K : ℝ) * Real.log ((K : ℝ) + 2)) := by
      have hpow2 : (2 : ℝ) ^ (450 * (specBasis v w).card + 130) ≤ (2 : ℝ) ^ (1030 * K) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hlog_card : Real.log (((specBasis v w).card : ℝ) + 2) ≤ 2 * Real.log ((K : ℝ) + 2) := by
        have h1 : ((specBasis v w).card : ℝ) + 2 ≤ 2 * ((K : ℝ) + 2) := by
          have : ((specBasis v w).card : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hcard_2K
          linarith only [this]
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by norm_num) (by positivity)] at h2
        have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
        linarith only [h2, hlog2, hlogK_ge1]
      have hlog_pow : (Real.log (((specBasis v w).card : ℝ) + 2)) ^ (4 * (specBasis v w).card) ≤
          (2 * Real.log ((K : ℝ) + 2)) ^ (8 * K) := by
        have hnn : 0 ≤ Real.log (((specBasis v w).card : ℝ) + 2) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (specBasis v w).card])
        calc (Real.log (((specBasis v w).card : ℝ) + 2)) ^ (4 * (specBasis v w).card)
            ≤ (2 * Real.log ((K : ℝ) + 2)) ^ (4 * (specBasis v w).card) := pow_le_pow_left₀ hnn hlog_card _
          _ ≤ (2 * Real.log ((K : ℝ) + 2)) ^ (8 * K) := pow_le_pow_right₀ (by linarith only [hlogK_ge1]) (by omega)
      have hcomb_le : (2 : ℝ) ^ (1030 * K) * (2 * Real.log ((K : ℝ) + 2)) ^ (8 * K) ≤
          Real.exp (2000 * (K : ℝ) * Real.log ((K : ℝ) + 2)) := by
        rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by positivity)]
        push_cast
        have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
        have hloglog : Real.log (Real.log ((K : ℝ) + 2)) ≤ Real.log ((K : ℝ) + 2) :=
          le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
        nlinarith only [hlog2, hloglog, hlogK_ge1, hK_r1]
      exact le_trans (mul_le_mul hpow2 hlog_pow (pow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (specBasis v w).card])) _) (by positivity)) hcomb_le
    exact mul_le_mul hcoeff_le hprod_le (Finset.prod_nonneg fun s hs => Real.log_nonneg (by have := hS2 s hs; exact_mod_cast (by omega : 1 ≤ s))) (by positivity)
  have hmaster := master_fermat_catalan_of_uniform_prefactor hx hy hz hp hq hr hcop heq hP_ge2 (by positivity) hrep
  -- Bound `(log(P_pref + 2) + 2 K + L2_xyz + 4)^3 ≤ exp(18000 * K * log(K + 2)) * L2_xyz^3`!
  have hlogP_le : Real.log (P_pref + 2) ≤ 2005 * (K : ℝ) * Real.log ((K : ℝ) + 2) + 2 * (K : ℝ) * L2_xyz := by
    have hP2 : P_pref + 2 ≤ 2 * P_pref := by linarith only [hP_ge2]
    have h1 := Real.log_le_log (by linarith only [hP_ge2]) hP2
    rw [Real.log_mul (by norm_num) (by linarith only [hP_ge2])] at h1
    dsimp only [P_pref] at h1
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos (by linarith only [hLR_ge1]) _).ne',
        Real.log_exp, Real.log_pow] at h1
    push_cast at h1
    have hlogLR_le : Real.log L_R ≤ L2_xyz := by
      dsimp only [L2_xyz, log2R]
      exact Real.log_le_log (by linarith only [hLR_ge1]) (le_trans hLR_le_Lxyz (le_max_right 3 _))
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have hmul := mul_le_mul_of_nonneg_left hlogLR_le (show (0 : ℝ) ≤ 2 * (K : ℝ) by positivity)
    nlinarith only [h1, hlog2, hmul, hK_r1, hlogK_ge1]
  have hG_le : Real.log (P_pref + 2) + 2 * (K : ℝ) + L2_xyz + 4 ≤
      (2015 * (K : ℝ) * Real.log ((K : ℝ) + 2)) * L2_xyz := by
    have h1 : 2005 * (K : ℝ) * Real.log ((K : ℝ) + 2) + 2 * (K : ℝ) + 4 ≤
        2011 * (K : ℝ) * Real.log ((K : ℝ) + 2) := by nlinarith only [hK_r1, hlogK_ge1]
    have h2 : 2 * (K : ℝ) + 1 ≤ 4 * (K : ℝ) * Real.log ((K : ℝ) + 2) := by nlinarith only [hK_r1, hlogK_ge1]
    nlinarith only [hlogP_le, h1, h2, hL2_gt1, hK_r1, hlogK_ge1]
  have hG_cube : (Real.log (P_pref + 2) + 2 * (K : ℝ) + L2_xyz + 4) ^ (3 : ℕ) ≤
      (2015 * (K : ℝ) * Real.log ((K : ℝ) + 2)) ^ (3 : ℕ) * L2_xyz ^ (3 : ℕ) := by
    have hnn : 0 ≤ Real.log (P_pref + 2) + 2 * (K : ℝ) + L2_xyz + 4 := by
      have : 0 ≤ Real.log (P_pref + 2) := Real.log_nonneg (by linarith only [hP_ge2])
      linarith only [this, hL2_gt1, Nat.cast_nonneg (α := ℝ) K]
    have h := pow_le_pow_left₀ hnn hG_le 3
    rwa [mul_pow] at h
  have habsorb : (10 : ℝ) ^ 11 * Real.exp (2000 * (K : ℝ) * Real.log ((K : ℝ) + 2)) *
      (2015 * (K : ℝ) * Real.log ((K : ℝ) + 2)) ^ (3 : ℕ) ≤
      Real.exp (20000 * (K : ℝ) * Real.log ((K : ℝ) + 2)) := by
    set U : ℝ := (K : ℝ) * Real.log ((K : ℝ) + 2)
    have hU_ge1 : 1 ≤ U := by dsimp only [U]; nlinarith only [hK_r1, hlogK_ge1]
    have h1 : (10 : ℝ) ^ 11 * (2015 * U) ^ (3 : ℕ) ≤ Real.exp (18000 * U) := by
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by positivity)]
      push_cast
      have hlog10 : Real.log 10 ≤ 3 := by
        have h10 : (10 : ℝ) ≤ Real.exp 3 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        have := Real.log_le_log (by norm_num) h10; rwa [Real.log_exp] at this
      have hlog2015 : Real.log 2015 ≤ 10 := by
        have h2e : (2.5 : ℝ) ≤ Real.exp 1 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        have h10 : (2015 : ℝ) ≤ Real.exp 10 := by
          calc (2015 : ℝ) ≤ (2.5 : ℝ) ^ (10 : ℕ) := by norm_num
            _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 10
            _ = Real.exp 10 := by rw [← Real.exp_natCast_mul]; norm_num
        have := Real.log_le_log (by norm_num) h10; rwa [Real.log_exp] at this
      have hlogU : Real.log U ≤ U := le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
      linarith only [hlog10, hlog2015, hlogU, hU_ge1]
    have hexp_split : Real.exp (2000 * U) * Real.exp (18000 * U) = Real.exp (20000 * U) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : (10 : ℝ) ^ 11 * Real.exp (2000 * U) * (2015 * U) ^ (3 : ℕ) ≤ Real.exp (2000 * U) * Real.exp (18000 * U) := by
      calc (10 : ℝ) ^ 11 * Real.exp (2000 * U) * (2015 * U) ^ (3 : ℕ)
          = Real.exp (2000 * U) * ((10 : ℝ) ^ 11 * (2015 * U) ^ (3 : ℕ)) := by ring
        _ ≤ Real.exp (2000 * U) * Real.exp (18000 * U) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    rw [hexp_split] at h2
    simpa only [U, mul_assoc] using h2
  calc Real.log ((z ^ r : ℕ) : ℝ)
      ≤ (10 : ℝ) ^ 11 * P_pref * L_xyz * (Real.log (P_pref + 2) + 2 * (K : ℝ) + L2_xyz + 4) ^ (3 : ℕ) := hmaster
    _ ≤ (10 : ℝ) ^ 11 * P_pref * L_xyz * ((2015 * (K : ℝ) * Real.log ((K : ℝ) + 2)) ^ (3 : ℕ) * L2_xyz ^ (3 : ℕ)) :=
        mul_le_mul_of_nonneg_left hG_cube (by positivity)
    _ = ((10 : ℝ) ^ 11 * Real.exp (2000 * (K : ℝ) * Real.log ((K : ℝ) + 2)) *
          (2015 * (K : ℝ) * Real.log ((K : ℝ) + 2)) ^ (3 : ℕ)) *
          L_R ^ (2 * K) * L_xyz * L2_xyz ^ (3 : ℕ) := by dsimp only [P_pref]; ring
    _ ≤ Real.exp (20000 * (K : ℝ) * Real.log ((K : ℝ) + 2)) * L_R ^ (2 * K) * L_xyz * L2_xyz ^ (3 : ℕ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habsorb (by positivity)) (by positivity)) (by positivity)

/-- **주정리 117.1 (`unconditional_polylog_fermat_catalan_squarefree_bases` — 무제곱 기저 페르마-카탈랑-빌 순수 3차 다항로그 `abc`!!)**:
절대 상수 $C > 0$가 존재하여, 임의의 무제곱 서로소 양의 정수 $x, y, z \ge 1$
($\omega(x), \omega(y), \omega(z)$ 모두 완전 무제한!)과 임의의 지수 $p, q, r \ge 1$에 대해
$x^p + y^q = z^r$이면 순수 3차 다항로그 상계
$$\log(z^r) \le C \cdot (\log(x y z + 2))^3 \cdot (\log_2(x y z + 2))^3$$
가 무조건 성립한다! -/
theorem unconditional_polylog_fermat_catalan_squarefree_bases :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x y z p q r : ℕ), 1 ≤ x → 1 ≤ y → 1 ≤ z → 1 ≤ p → 1 ≤ q → 1 ≤ r →
        Squarefree x → Squarefree y → Squarefree z →
        x.Coprime y → x ^ p + y ^ q = z ^ r →
        Real.log ((z ^ r : ℕ) : ℝ) ≤
          C * (Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) *
            (log2R (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := unconditional_polylog_fermat_catalan_of_bounded_valuation_spectrum
  refine ⟨Real.exp (C0 * 1 * Real.log (1 + 2)), Real.exp_pos _, ?_⟩
  intro x y z p q r hx hy hz hp hq hr hsqx hsqy hsqz hcop heq
  have hbd := hC0 1 x y z p q r le_rfl hx hy hz hp hq hr hcop heq
    (valSpectrum_card_le_one_of_squarefree hsqx)
    (valSpectrum_card_le_one_of_squarefree hsqy)
    (valSpectrum_card_le_one_of_squarefree hsqz)
  have hxyz_pos : 1 ≤ x * y * z := Nat.mul_pos (Nat.mul_pos hx hy) hz
  have hR_le_xyz : rad (x * y * z) ≤ x * y * z := by
    dsimp only [rad]
    have hne : x * y * z ≠ 0 := by omega
    have h1 := Nat.prod_primeFactors_pow_factorization hne
    refine Nat.le_of_dvd (by omega) ?_
    conv_rhs => rw [h1]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => dvd_pow_self q
      (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hq) hne (Nat.dvd_of_mem_primeFactors hq)).ne'
  have hLR_le : Real.log ((rad (x * y * z) : ℝ) + 2) ≤ Real.log (((x * y * z : ℕ) : ℝ) + 2) := by
    have hR_r : (rad (x * y * z) : ℝ) ≤ ((x * y * z : ℕ) : ℝ) := by exact_mod_cast hR_le_xyz
    exact Real.log_le_log (by positivity) (by linarith only [hR_r])
  have hsq_le : (Real.log ((rad (x * y * z) : ℝ) + 2)) ^ (2 : ℕ) ≤ (Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (rad (x * y * z))])) hLR_le 2
  have hLxyz_nn : 0 ≤ Real.log (((x * y * z : ℕ) : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (x * y * z)])
  have hL2_nn : 0 ≤ (log2R (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) := by
    refine pow_nonneg ?_ 3
    dsimp only [log2R]
    exact Real.log_nonneg (by linarith [le_max_left (3 : ℝ) (Real.log (((x * y * z : ℕ) : ℝ) + 2))])
  calc Real.log ((z ^ r : ℕ) : ℝ)
      ≤ Real.exp (C0 * (1 : ℝ) * Real.log ((1 : ℝ) + 2)) *
          (Real.log ((rad (x * y * z) : ℝ) + 2)) ^ (2 * 1) *
          Real.log (((x * y * z : ℕ) : ℝ) + 2) *
          (log2R (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) := by simpa only [Nat.cast_one] using hbd
    _ ≤ Real.exp (C0 * 1 * Real.log (1 + 2)) *
          (Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (2 : ℕ) *
          Real.log (((x * y * z : ℕ) : ℝ) + 2) *
          (log2R (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (Real.exp_pos _).le) hLxyz_nn) hL2_nn
    _ = Real.exp (C0 * 1 * Real.log (1 + 2)) *
          (Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) *
          (log2R (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) := by ring

/-- **주정리 117.2 (`unconditional_polylog_exponent_bound_fermat_catalan_squarefree_bases` — 세 지수 $p, q, r$ 동시 다항로그 상계)**:
절대 상수 $C > 0$가 존재하여, 임의의 무제곱 서로소 $x, y, z \ge 2$와 임의의 $p, q, r \ge 1$에 대해
$x^p + y^q = z^r$이면 세 지수 모두 동시에:
$$\max(p, q, r) \le C \cdot (\log(x y z + 2))^3 \cdot (\log_2(x y z + 2))^3.$$ -/
theorem unconditional_polylog_exponent_bound_fermat_catalan_squarefree_bases :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x y z p q r : ℕ), 2 ≤ x → 2 ≤ y → 2 ≤ z → 1 ≤ p → 1 ≤ q → 1 ≤ r →
        Squarefree x → Squarefree y → Squarefree z →
        x.Coprime y → x ^ p + y ^ q = z ^ r →
        (max p (max q r) : ℝ) ≤
          C * (Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) *
            (log2R (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := unconditional_polylog_fermat_catalan_squarefree_bases
  refine ⟨2 * C0, by positivity, ?_⟩
  intro x y z p q r hx hy hz hp hq hr hsqx hsqy hsqz hcop heq
  have hbd := hC0 x y z p q r (by omega) (by omega) (by omega) hp hq hr hsqx hsqy hsqz hcop heq
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hbound_exp : ∀ {u e : ℕ}, 2 ≤ u → u ^ e ≤ z ^ r →
      (e : ℝ) ≤ 2 * C0 * (Real.log (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) *
        (log2R (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) := by
    intro u e hu hle
    have hlog_u : (1 : ℝ) / 2 ≤ Real.log (u : ℝ) :=
      le_trans hlog2 (Real.log_le_log (by norm_num) (by exact_mod_cast hu))
    have h1 : (e : ℝ) * (1 / 2) ≤ Real.log ((u ^ e : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_left hlog_u (Nat.cast_nonneg e)
    have h2 : Real.log ((u ^ e : ℕ) : ℝ) ≤ Real.log ((z ^ r : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast Nat.pow_pos (by omega : 0 < u)) (by exact_mod_cast hle)
    linarith only [h1, h2, hbd]
  have hp_bd := hbound_exp hx (by omega : x ^ p ≤ z ^ r)
  have hq_bd := hbound_exp hy (by omega : y ^ q ≤ z ^ r)
  have hr_bd := hbound_exp hz le_rfl
  exact max_le hp_bd (max_le hq_bd hr_bd)

/-- **주정리 117.3 (`unconditional_global_squarefullBaseRadical_fermat_catalan_log3_abc` — 임의의 비무제곱 기저 $x^p + y^q = z^r$ 전역 $R_{\mathrm{sq}}(xyz)$ 1승 $\log_3 / \log_2$ 정리!!)**:
절대 상수 $C > 0$가 존재하여, **모든**(비무제곱 포함!) 서로소 $x, y, z \ge 1$과 모든 $p, q, r \ge 1$에 대해
$x^p + y^q = z^r$이면 ($R_{\mathrm{sq}, 0} = R_{\mathrm{sq}}(x y z)$, $R_0 = \operatorname{rad}(x y z)$):
$$\log(z^r) \le
  \exp\!\left(C \cdot \frac{\log(R_{\mathrm{sq}, 0} + 2) \cdot \log_3(R_{\mathrm{sq}, 0} + 2)}{\log_2(R_{\mathrm{sq}, 0} + 2)}\right) \cdot
  (\log(R_0 + 2))^2 \cdot \log(x y z + 2) \cdot (\log_2(x y z + 2))^3.$$
모듈 62/116의 $R_{\mathrm{sq}}(x^p y^q z^r)$가 아닌 훨씬 작은 $R_{\mathrm{sq}}(xyz)$에 의존하며,
$(\log_3)^3 / \log_2$ 장벽마저 **1승 $\log_3 / \log_2$**로 돌파한다! -/
theorem unconditional_global_squarefullBaseRadical_fermat_catalan_log3_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x y z p q r : ℕ), 1 ≤ x → 1 ≤ y → 1 ≤ z → 1 ≤ p → 1 ≤ q → 1 ≤ r →
        x.Coprime y → x ^ p + y ^ q = z ^ r →
        let R_sq0 : ℕ := sqfullRad (x * y * z)
        let R0 : ℕ := rad (x * y * z)
        Real.log ((z ^ r : ℕ) : ℝ) ≤
          Real.exp (C * Real.log ((R_sq0 : ℝ) + 2) *
            (log3R ((R_sq0 : ℝ) + 2) / log2R ((R_sq0 : ℝ) + 2))) *
            (Real.log ((R0 : ℝ) + 2)) ^ (2 : ℕ) *
            Real.log (((x * y * z : ℕ) : ℝ) + 2) *
            (log2R (((x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) := by
  refine ⟨200000, by norm_num, ?_⟩
  intro x y z p q r hx hy hz hp hq hr hcop heq
  dsimp only
  have hcop_xz : x.Coprime z := by
    refine Nat.coprime_of_dvd fun d hd hdx hdz => ?_
    have h1 : d ∣ x ^ p := dvd_trans hdx (dvd_pow_self x (by omega))
    have h2 : d ∣ z ^ r := dvd_trans hdz (dvd_pow_self z (by omega))
    have h3 : d ∣ y ^ q := by rw [show y ^ q = z ^ r - x ^ p by omega]; exact Nat.dvd_sub h2 h1
    exact hd.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdx (hd.dvd_of_dvd_pow h3))
  have hcop_yz : y.Coprime z := by
    refine Nat.coprime_of_dvd fun d hd hdy hdz => ?_
    have h1 : d ∣ y ^ q := dvd_trans hdy (dvd_pow_self y (by omega))
    have h2 : d ∣ z ^ r := dvd_trans hdz (dvd_pow_self z (by omega))
    have h3 : d ∣ x ^ p := by rw [show x ^ p = z ^ r - y ^ q by omega]; exact Nat.dvd_sub h2 h1
    exact hd.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hd.dvd_of_dvd_pow h3) hdy)
  set R_sq0 : ℕ := sqfullRad (x * y * z)
  set R0 : ℕ := rad (x * y * z)
  set L0 : ℝ := Real.log ((R0 : ℝ) + 2)
  set L_xyz : ℝ := Real.log (((x * y * z : ℕ) : ℝ) + 2)
  set L2_xyz : ℝ := log2R (((x * y * z : ℕ) : ℝ) + 2)
  set E_sq : ℝ := Real.log ((R_sq0 : ℝ) + 2) * (log3R ((R_sq0 : ℝ) + 2) / log2R ((R_sq0 : ℝ) + 2))
  have hRsq0_pos : 1 ≤ R_sq0 := sqfullRad_pos _
  have hR0_pos : 1 ≤ R0 := rad_pos _
  have hL0_ge1 : 1 ≤ L0 := by
    have h3 : Real.exp 1 ≤ (R0 : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (R0 : ℝ) := by exact_mod_cast hR0_pos
      linarith only [this, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hxyz_pos : 1 ≤ x * y * z := Nat.mul_pos (Nat.mul_pos hx hy) hz
  have hLxyz_ge1 : 1 ≤ L_xyz := by
    have h3 : Real.exp 1 ≤ ((x * y * z : ℕ) : ℝ) + 2 := by
      have : (1 : ℝ) ≤ ((x * y * z : ℕ) : ℝ) := by exact_mod_cast hxyz_pos
      linarith only [this, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hlog3_gt1 : 1 < Real.log 3 := by
    have h3 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hL2_gt1 : 1 < L2_xyz := lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (le_max_left 3 _))
  have hL2sq_gt1 : 1 < log2R ((R_sq0 : ℝ) + 2) := lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (le_max_left 3 _))
  have hL3sq_gt1 : 1 < log3R ((R_sq0 : ℝ) + 2) := lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (le_max_left 3 _))
  have hEsq_ge1 : 1 / 2 ≤ E_sq := by
    have hlog_ge1 : 1 ≤ Real.log ((R_sq0 : ℝ) + 2) := by
      have h3 : Real.exp 1 ≤ (R_sq0 : ℝ) + 2 := by
        have : (1 : ℝ) ≤ (R_sq0 : ℝ) := by exact_mod_cast hRsq0_pos
        linarith only [this, Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
    -- Notice `log(R_sq0 + 2) / log2R(R_sq0 + 2) ≥ 1 / 2`!
    have hdiv_ge : (1 : ℝ) / 2 ≤ Real.log ((R_sq0 : ℝ) + 2) / log2R ((R_sq0 : ℝ) + 2) := by
      rw [le_div_iff₀ (by linarith only [hL2sq_gt1])]
      dsimp only [log2R]
      by_cases h3 : Real.log ((R_sq0 : ℝ) + 2) ≤ 3
      · rw [max_eq_left h3]
        have hlog3_le2 : Real.log 3 ≤ 2 := by
          have h3e : (3 : ℝ) ≤ Real.exp 2 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
          have := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at this
        linarith only [hlog_ge1, hlog3_le2]
      · push Not at h3; rw [max_eq_right h3.le]
        have hlog_half : Real.log (Real.log ((R_sq0 : ℝ) + 2)) ≤ Real.log ((R_sq0 : ℝ) + 2) :=
          le_trans (Real.log_le_sub_one_of_pos (by linarith only [hlog_ge1])) (by linarith)
        linarith only [hlog_half, h3]
    dsimp only [E_sq]
    have hrew : Real.log ((R_sq0 : ℝ) + 2) * (log3R ((R_sq0 : ℝ) + 2) / log2R ((R_sq0 : ℝ) + 2)) =
        (Real.log ((R_sq0 : ℝ) + 2) / log2R ((R_sq0 : ℝ) + 2)) * log3R ((R_sq0 : ℝ) + 2) := by ring
    rw [hrew]
    nlinarith only [hdiv_ge, hL3sq_gt1]
  -- Pad `R_sq_pad := max 25 R_sq0` so `3 ≤ Real.log R_sq_pad`, and compare `E_pad` with `E_sq`!
  set R_pad : ℕ := max 25 R_sq0
  have hLpad_ge3 : 3 ≤ Real.log (R_pad : ℝ) := by
    have h25 : Real.exp 3 ≤ (25 : ℝ) := by
      have h3 : Real.exp 1 ≤ (2.8 : ℝ) := by linarith only [Real.exp_one_lt_d9]
      have hexp3 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
      rw [hexp3]
      calc (Real.exp 1) ^ (3 : ℕ) ≤ (2.8 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le h3 3
        _ ≤ 25 := by norm_num
    have hle : (25 : ℝ) ≤ (R_pad : ℝ) := by exact_mod_cast le_max_left 25 R_sq0
    have := Real.log_le_log (Real.exp_pos 3) (le_trans h25 hle); rwa [Real.log_exp] at this
  have hEpad_le : Real.log (R_pad : ℝ) * log3R (R_pad : ℝ) / log2R (R_pad : ℝ) ≤ 16 * E_sq := by
    by_cases h25 : R_sq0 ≤ 25
    · have hpad25 : R_pad = 25 := max_eq_left h25
      rw [hpad25]
      have hlog25 : Real.log (25 : ℝ) ≤ 4 := by
        have h4 : (25 : ℝ) ≤ Real.exp 4 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 5
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        have := Real.log_le_log (by norm_num) h4; rwa [Real.log_exp] at this
      have hL3_le : log3R (25 : ℝ) ≤ 2 := by
        dsimp only [log3R, log2R]
        have h1 : Real.log (max 3 (Real.log (25 : ℝ))) ≤ Real.log 4 :=
          Real.log_le_log (by norm_num) (max_le (by norm_num) hlog25)
        have hlog4 : Real.log 4 ≤ 2 := by
          have h4 : (4 : ℝ) ≤ Real.exp 2 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
          have := Real.log_le_log (by norm_num) h4; rwa [Real.log_exp] at this
        have hmax : max 3 (Real.log (max 3 (Real.log (25 : ℝ)))) ≤ 3 := max_le le_rfl (by linarith only [h1, hlog4])
        have h2 := Real.log_le_log (by norm_num) hmax
        have hlog3 : Real.log 3 ≤ 2 := le_trans (Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 4)) hlog4
        linarith only [h2, hlog3]
      have hL2_gt1' : 1 < log2R (25 : ℝ) := lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (le_max_left 3 _))
      have hdiv : Real.log (25 : ℝ) * log3R (25 : ℝ) / log2R (25 : ℝ) ≤ 8 := by
        rw [div_le_iff₀ (by linarith only [hL2_gt1'])]
        have hL3_nn : 0 ≤ log3R (25 : ℝ) := by
          dsimp only [log3R]; linarith only [lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (le_max_left 3 (log2R 25)))]
        nlinarith only [hlog25, hL3_le, hL2_gt1', hL3_nn]
      linarith only [hdiv, hEsq_ge1]
    · push Not at h25
      have hpad_eq : R_pad = R_sq0 := max_eq_right h25.le
      rw [hpad_eq]
      have hlog_le : Real.log (R_sq0 : ℝ) ≤ Real.log ((R_sq0 : ℝ) + 2) :=
        Real.log_le_log (by exact_mod_cast hRsq0_pos) (by linarith)
      have hL3_le : log3R (R_sq0 : ℝ) ≤ log3R ((R_sq0 : ℝ) + 2) := by
        dsimp only [log3R, log2R]
        exact Real.log_le_log (by norm_num) (max_le (le_max_left 3 _) (le_trans (Real.log_le_log (by norm_num) (max_le (le_max_left 3 _) (le_trans hlog_le (le_max_right 3 _)))) (le_max_right 3 _)))
      have hL2_ge : log2R ((R_sq0 : ℝ) + 2) ≤ 2 * log2R (R_sq0 : ℝ) := by
        have hRsq2 : (R_sq0 : ℝ) + 2 ≤ (R_sq0 : ℝ) ^ (2 : ℕ) := by
          have : (25 : ℝ) ≤ (R_sq0 : ℝ) := by exact_mod_cast h25.le
          nlinarith only [this]
        have hlog2x : Real.log ((R_sq0 : ℝ) + 2) ≤ 2 * Real.log (R_sq0 : ℝ) := by
          have h := Real.log_le_log (by positivity) hRsq2
          rw [Real.log_pow] at h; push_cast at h; exact h
        have hlog3_le : 3 ≤ Real.log (R_sq0 : ℝ) := by rwa [hpad_eq] at hLpad_ge3
        have hL2_eq1 : log2R (R_sq0 : ℝ) = Real.log (Real.log (R_sq0 : ℝ)) := by
          dsimp only [log2R]; rw [max_eq_right hlog3_le]
        have hL2_eq2 : log2R ((R_sq0 : ℝ) + 2) = Real.log (Real.log ((R_sq0 : ℝ) + 2)) := by
          dsimp only [log2R]; rw [max_eq_right (le_trans hlog3_le hlog_le)]
        rw [hL2_eq1, hL2_eq2]
        have h1 := Real.log_le_log (by linarith only [hlog3_le, hlog_le]) hlog2x
        rw [Real.log_mul (by norm_num) (by linarith only [hlog3_le])] at h1
        have hlog2_le : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
        have hL2_gt1' : 1 < Real.log (Real.log (R_sq0 : ℝ)) :=
          lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) hlog3_le)
        linarith only [h1, hlog2_le, hL2_gt1']
      have hL2_pos' : 0 < log2R (R_sq0 : ℝ) := by
        dsimp only [log2R]
        linarith only [lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (le_max_left 3 (Real.log (R_sq0 : ℝ))))]
      have hL3_nn : 0 ≤ log3R (R_sq0 : ℝ) := by
        dsimp only [log3R]
        linarith only [lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (le_max_left 3 (log2R (R_sq0 : ℝ))))]
      have hfrac : log3R (R_sq0 : ℝ) / log2R (R_sq0 : ℝ) ≤ 2 * (log3R ((R_sq0 : ℝ) + 2) / log2R ((R_sq0 : ℝ) + 2)) := by
        rw [show 2 * (log3R ((R_sq0 : ℝ) + 2) / log2R ((R_sq0 : ℝ) + 2)) =
            (2 * log3R ((R_sq0 : ℝ) + 2)) / log2R ((R_sq0 : ℝ) + 2) by ring,
            div_le_div_iff₀ hL2_pos' (by linarith only [hL2sq_gt1])]
        nlinarith only [hL3_le, hL2_ge, hL3_nn, hL2_pos']
      have hmul := mul_le_mul hlog_le hfrac
        (div_nonneg hL3_nn hL2_pos'.le)
        (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) R_sq0]))
      dsimp only [E_sq]
      linarith only [hmul, hEsq_ge1,
        show Real.log (R_sq0 : ℝ) * log3R (R_sq0 : ℝ) / log2R (R_sq0 : ℝ) = Real.log (R_sq0 : ℝ) * (log3R (R_sq0 : ℝ) / log2R (R_sq0 : ℝ)) by ring,
        show Real.log ((R_sq0 : ℝ) + 2) * (2 * (log3R ((R_sq0 : ℝ) + 2) / log2R ((R_sq0 : ℝ) + 2))) =
          2 * (Real.log ((R_sq0 : ℝ) + 2) * (log3R ((R_sq0 : ℝ) + 2) / log2R ((R_sq0 : ℝ) + 2))) by ring]
  -- Set `P_pref := Real.exp (80000 * E_sq) * L0 ^ 2` and `N_bd := 2 * Real.log (P_pref + 2)`!
  set P_pref : ℝ := Real.exp (80000 * E_sq) * L0 ^ (2 : ℕ)
  have hP_ge2 : 2 ≤ P_pref := by
    have h1 : (2 : ℝ) ≤ Real.exp (80000 * E_sq) := by
      have : (1 : ℝ) ≤ 80000 * E_sq := by linarith only [hEsq_ge1]
      linarith only [this, Real.add_one_le_exp (80000 * E_sq)]
    have h2 : (1 : ℝ) ≤ L0 ^ (2 : ℕ) := one_le_pow₀ hL0_ge1
    dsimp only [P_pref]; nlinarith only [h1, h2]
  set N_bd : ℝ := 2 * Real.log (P_pref + 2)
  have hN_nn : 0 ≤ N_bd := by
    dsimp only [N_bd]; have := Real.log_nonneg (show (1 : ℝ) ≤ P_pref + 2 by linarith only [hP_ge2]); linarith only [this]
  have hrep : ∀ (v w : ℕ), (v = x ∧ w = y ∨ v = x ∧ w = z ∨ v = y ∧ w = z ∨
      v = y ∧ w = x ∨ v = z ∧ w = x ∨ v = z ∧ w = y) →
      ∃ (S : Finset ℕ) (ev ew : ℕ → ℕ),
        (∀ s ∈ S, 2 ≤ s) ∧ (∀ s ∈ S, Squarefree s) ∧
        (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → s₁.Coprime s₂) ∧
        (∀ s ∈ S, s ∣ v * w) ∧
        (∏ s ∈ S, s ^ ev s = v) ∧ (∏ s ∈ S, s ^ ew s = w) ∧
        (S.card : ℝ) ≤ N_bd ∧
        (2 : ℝ) ^ (450 * S.card + 130) * (Real.log ((S.card : ℝ) + 2)) ^ (4 * S.card) *
          (∏ s ∈ S, Real.log (s : ℝ)) ≤ P_pref := by
    intro v w hvw
    have hv_hw : 1 ≤ v ∧ 1 ≤ w ∧ v.Coprime w ∧ sqfullRad (v * w) ≤ R_pad ∧ rad (v * w) ≤ R0 := by
      have hrad_sub : ∀ {u : ℕ}, u ∣ x * y * z → rad u ≤ R0 := fun {u} hdvd =>
        Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
          (Nat.primeFactors_mono hdvd (by omega)))
      have hsq_sub : ∀ {u t : ℕ}, 1 ≤ u → 1 ≤ t → u.Coprime t → u * t = x * y * z → sqfullRad u ≤ R_pad := by
        intro u t hu ht hcop_ut hmul
        have h1 := sqfullRad_le_mul_of_coprime hu ht hcop_ut
        rw [hmul] at h1
        exact le_trans h1 (le_max_right 25 R_sq0)
      rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hx, hy, hcop, hsq_sub (Nat.mul_pos hx hy) hz (Nat.Coprime.mul_left hcop_xz hcop_yz) rfl, hrad_sub ⟨z, by ring⟩⟩
      · exact ⟨hx, hz, hcop_xz, hsq_sub (Nat.mul_pos hx hz) hy (Nat.Coprime.mul_left hcop hcop_yz.symm) (by ring), hrad_sub ⟨y, by ring⟩⟩
      · exact ⟨hy, hz, hcop_yz, hsq_sub (Nat.mul_pos hy hz) hx (Nat.Coprime.mul_left hcop.symm hcop_xz.symm) (by ring), hrad_sub ⟨x, by ring⟩⟩
      · exact ⟨hy, hx, hcop.symm, hsq_sub (Nat.mul_pos hy hx) hz (Nat.Coprime.mul_left hcop_yz hcop_xz) (by ring), hrad_sub ⟨z, by ring⟩⟩
      · exact ⟨hz, hx, hcop_xz.symm, hsq_sub (Nat.mul_pos hz hx) hy (Nat.Coprime.mul_left hcop_yz.symm hcop) (by ring), hrad_sub ⟨y, by ring⟩⟩
      · exact ⟨hz, hy, hcop_yz.symm, hsq_sub (Nat.mul_pos hz hy) hx (Nat.Coprime.mul_left hcop_xz.symm hcop.symm) (by ring), hrad_sub ⟨x, by ring⟩⟩
    obtain ⟨hv, hw, hcop_vw, hsq_le, hrad_le⟩ := hv_hw
    obtain ⟨hS2, hSsqf, hSdvd, hScop, _⟩ := bundledBasis_properties hv hw hcop_vw
    obtain ⟨hv_eq, hw_eq⟩ := bundledBasis_prod_eq hv hw hcop_vw
    have hpref_raw := c_exp_baker_prefactor_squarefull_subpoly hv hw hcop_vw hLpad_ge3 hsq_le hrad_le
    dsimp only at hpref_raw
    have hpref_P : (2 : ℝ) ^ (450 * (bundledBasis v w).card + 130) *
        (Real.log (((bundledBasis v w).card : ℝ) + 2)) ^ (4 * (bundledBasis v w).card) *
        (∏ s ∈ bundledBasis v w, Real.log (s : ℝ)) ≤ P_pref := by
      have hexp_le : Real.exp (4900 * (Real.log (R_pad : ℝ) * log3R (R_pad : ℝ) / log2R (R_pad : ℝ))) ≤
          Real.exp (80000 * E_sq) := Real.exp_le_exp.mpr (by linarith only [hEpad_le, hEsq_ge1])
      exact le_trans hpref_raw (mul_le_mul_of_nonneg_right hexp_le (by positivity))
    -- Deduce `(bundledBasis v w).card ≤ 2 * Real.log (P_pref + 2)` from `hpref_P`!
    have hcard_le : ((bundledBasis v w).card : ℝ) ≤ N_bd := by
      set n := (bundledBasis v w).card
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hprod_ge : ((1 : ℝ) / 2) ^ n ≤ ∏ s ∈ bundledBasis v w, Real.log (s : ℝ) := by
        have h1 : ∏ _s ∈ bundledBasis v w, ((1 : ℝ) / 2) ≤ ∏ s ∈ bundledBasis v w, Real.log (s : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun s hs => ?_
          have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hS2 s hs
          exact le_trans hlog2_ge (Real.log_le_log (by norm_num) hs2)
        rwa [Finset.prod_const] at h1
      have hlogn_ge : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) := by
        by_cases hn0 : n = 0
        · rw [hn0]; simp
        · refine one_le_pow₀ ?_
          have h3 : Real.exp 1 ≤ (n : ℝ) + 2 := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
            linarith only [this, Real.exp_one_lt_d9]
          have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
      have h2n_le : (2 : ℝ) ^ n ≤ P_pref := by
        have hpow_split : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (450 * n + 130) * ((1 : ℝ) / 2) ^ n := by
          have hmul : (2 : ℝ) ^ (450 * n + 130) * ((1 : ℝ) / 2) ^ n = (2 : ℝ) ^ (449 * n + 130) := by
            rw [show (2 : ℝ) ^ (450 * n + 130) = (2 : ℝ) ^ (449 * n + 130) * (2 : ℝ) ^ n by rw [← pow_add]; congr 1; omega]
            rw [mul_assoc, ← mul_pow]; norm_num
          rw [hmul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hlogn_nn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) := by linarith only [hlogn_ge]
        calc (2 : ℝ) ^ n
            ≤ (2 : ℝ) ^ (450 * n + 130) * ((1 : ℝ) / 2) ^ n := hpow_split
          _ ≤ (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * ((1 : ℝ) / 2) ^ n := by
              have h1 := mul_le_mul_of_nonneg_left hlogn_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (450 * n + 130))
              rw [mul_one] at h1
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
                (∏ s ∈ bundledBasis v w, Real.log (s : ℝ)) :=
              mul_le_mul_of_nonneg_left hprod_ge (mul_nonneg (by positivity) hlogn_nn)
          _ ≤ P_pref := hpref_P
      have hlog := Real.log_le_log (pow_pos (by norm_num) n) (le_trans h2n_le (by linarith : P_pref ≤ P_pref + 2))
      rw [Real.log_pow] at hlog
      dsimp only [N_bd]; nlinarith only [hlog, hlog2_ge, Nat.cast_nonneg (α := ℝ) n]
    exact ⟨bundledBasis v w, bundledExpX v, bundledExpX w, hS2, hSsqf, hScop, hSdvd, hv_eq, hw_eq, hcard_le, hpref_P⟩
  have hmaster := master_fermat_catalan_of_uniform_prefactor hx hy hz hp hq hr hcop heq hP_ge2 hN_nn hrep
  have hR0_le_xyz : R0 ≤ x * y * z := by
    dsimp only [R0, rad]
    have hne : x * y * z ≠ 0 := by omega
    have h1 := Nat.prod_primeFactors_pow_factorization hne
    refine Nat.le_of_dvd (by omega) ?_
    conv_rhs => rw [h1]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => dvd_pow_self q
      (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hq) hne (Nat.dvd_of_mem_primeFactors hq)).ne'
  have hL0_le_Lxyz : L0 ≤ L_xyz := by
    have hR0_r : (R0 : ℝ) ≤ ((x * y * z : ℕ) : ℝ) := by exact_mod_cast hR0_le_xyz
    exact Real.log_le_log (by positivity) (by linarith only [hR0_r])
  have hlogP_le : Real.log (P_pref + 2) ≤ 80005 * E_sq + 2 * L2_xyz := by
    have hP2 : P_pref + 2 ≤ 2 * P_pref := by linarith only [hP_ge2]
    have h1 := Real.log_le_log (by linarith only [hP_ge2]) hP2
    rw [Real.log_mul (by norm_num) (by linarith only [hP_ge2])] at h1
    dsimp only [P_pref] at h1
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos (by linarith only [hL0_ge1]) _).ne',
        Real.log_exp, Real.log_pow] at h1
    push_cast at h1
    have hlogL0 : Real.log L0 ≤ L2_xyz := by
      dsimp only [L2_xyz, log2R]
      exact Real.log_le_log (by linarith only [hL0_ge1]) (le_trans hL0_le_Lxyz (le_max_right 3 _))
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    linarith only [h1, hlogL0, hlog2, hEsq_ge1]
  have hG_le : Real.log (P_pref + 2) + N_bd + L2_xyz + 4 ≤ (300000 * E_sq) * L2_xyz := by
    dsimp only [N_bd]
    nlinarith only [hlogP_le, hEsq_ge1, hL2_gt1]
  have hG_cube : (Real.log (P_pref + 2) + N_bd + L2_xyz + 4) ^ (3 : ℕ) ≤
      (300000 * E_sq) ^ (3 : ℕ) * L2_xyz ^ (3 : ℕ) := by
    have hnn : 0 ≤ Real.log (P_pref + 2) + N_bd + L2_xyz + 4 := by
      have : 0 ≤ Real.log (P_pref + 2) := Real.log_nonneg (by linarith only [hP_ge2])
      linarith only [this, hN_nn, hL2_gt1]
    have h := pow_le_pow_left₀ hnn hG_le 3
    rwa [mul_pow] at h
  have habsorb : (10 : ℝ) ^ 11 * Real.exp (80000 * E_sq) * (300000 * E_sq) ^ (3 : ℕ) ≤
      Real.exp (200000 * E_sq) := by
    have h1 : (10 : ℝ) ^ 11 * (300000 * E_sq) ^ (3 : ℕ) ≤ Real.exp (120000 * E_sq) := by
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by linarith only [hEsq_ge1])]
      push_cast
      have h2e : (2.5 : ℝ) ≤ Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
      have hlog10 : Real.log 10 ≤ 3 := by
        have h10 : (10 : ℝ) ≤ Real.exp 3 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        have := Real.log_le_log (by norm_num) h10; rwa [Real.log_exp] at this
      have hlog300k : Real.log 300000 ≤ 16 := by
        have h16 : (300000 : ℝ) ≤ Real.exp 16 := by
          calc (300000 : ℝ) ≤ (2.5 : ℝ) ^ (16 : ℕ) := by norm_num
            _ ≤ (Real.exp 1) ^ (16 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 16
            _ = Real.exp 16 := by rw [← Real.exp_natCast_mul]; norm_num
        have := Real.log_le_log (by norm_num) h16; rwa [Real.log_exp] at this
      have hlogE : Real.log E_sq ≤ E_sq := le_trans (Real.log_le_sub_one_of_pos (by linarith only [hEsq_ge1])) (by linarith)
      linarith only [hlog10, hlog300k, hlogE, hEsq_ge1]
    have hexp_split : Real.exp (80000 * E_sq) * Real.exp (120000 * E_sq) = Real.exp (200000 * E_sq) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hexp_split]
    calc (10 : ℝ) ^ 11 * Real.exp (80000 * E_sq) * (300000 * E_sq) ^ (3 : ℕ)
        = Real.exp (80000 * E_sq) * ((10 : ℝ) ^ 11 * (300000 * E_sq) ^ (3 : ℕ)) := by ring
      _ ≤ Real.exp (80000 * E_sq) * Real.exp (120000 * E_sq) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  calc Real.log ((z ^ r : ℕ) : ℝ)
      ≤ (10 : ℝ) ^ 11 * P_pref * L_xyz * (Real.log (P_pref + 2) + N_bd + L2_xyz + 4) ^ (3 : ℕ) := hmaster
    _ ≤ (10 : ℝ) ^ 11 * P_pref * L_xyz * ((300000 * E_sq) ^ (3 : ℕ) * L2_xyz ^ (3 : ℕ)) :=
        mul_le_mul_of_nonneg_left hG_cube (by positivity)
    _ = ((10 : ℝ) ^ 11 * Real.exp (80000 * E_sq) * (300000 * E_sq) ^ (3 : ℕ)) *
          L0 ^ (2 : ℕ) * L_xyz * L2_xyz ^ (3 : ℕ) := by dsimp only [P_pref]; ring
    _ ≤ Real.exp (200000 * E_sq) * L0 ^ (2 : ℕ) * L_xyz * L2_xyz ^ (3 : ℕ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habsorb (by positivity)) (by positivity)) (by positivity)
    _ = Real.exp (200000 * Real.log ((R_sq0 : ℝ) + 2) *
          (log3R ((R_sq0 : ℝ) + 2) / log2R ((R_sq0 : ℝ) + 2))) *
          L0 ^ (2 : ℕ) * L_xyz * L2_xyz ^ (3 : ℕ) := by dsimp only [E_sq]; ring_nf

/-- **주정리 117.5 (`unconditional_polylog_generalized_fermat_catalan_with_coefficients` — 임의 무제곱 계수 $A x^p + B y^q = C z^r$ 다항로그 상계!!)**:
절대 상수 $C_0 > 0$가 존재하여, 임의의 무제곱 양의 정수 $A, B, C, x, y, z \ge 1$
($\omega(A), \omega(B), \omega(C), \omega(x), \omega(y), \omega(z)$ 모두 완전 무제한!)이
$\gcd(A x, B y) = 1$, $\gcd(A, x) = \gcd(B, y) = \gcd(C, z) = 1$, $A x^p + B y^q = C z^r$를 만족하고
임의의 소수 $\ell \mid x y z$가 주어지면:
$$\log(C z^r) \le C_0 \cdot \ell \cdot (\log(A B C x y z + 2))^5 \cdot
  \bigl(\log(\ell + 2) + \log_2(A B C x y z + 2)\bigr)^3.$$
특히 $2 \mid x y z$인 모든 경우에 순수 다항로그 상계
$\log(C z^r) \le C_1 \cdot (\log(A B C x y z + 2))^5 \cdot (\log_2(A B C x y z + 2))^3$가 성립한다! -/
theorem unconditional_polylog_generalized_fermat_catalan_with_coefficients :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (A B C x y z p q r ℓ : ℕ),
        1 ≤ A → 1 ≤ B → 1 ≤ C → 1 ≤ x → 1 ≤ y → 1 ≤ z → 1 ≤ p → 1 ≤ q → 1 ≤ r →
        Squarefree A → Squarefree B → Squarefree C →
        Squarefree x → Squarefree y → Squarefree z →
        (A * x).Coprime (B * y) → A.Coprime x → B.Coprime y → C.Coprime z →
        A * x ^ p + B * y ^ q = C * z ^ r →
        ℓ.Prime → ℓ ∣ x * y * z →
        Real.log (((C * z ^ r : ℕ) : ℝ)) ≤
          C₀ * (ℓ : ℝ) * (Real.log (((A * B * C * x * y * z : ℕ) : ℝ) + 2)) ^ (5 : ℕ) *
            (Real.log ((ℓ : ℝ) + 2) + log2R (((A * B * C * x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) := by
  refine ⟨Real.exp 1500, Real.exp_pos _, ?_⟩
  intro A B C x y z p q r ℓ hA hB hC hx hy hz hp hq hr hsqA hsqB hsqC hsqx hsqy hsqz
    hcop_AB hcop_Ax hcop_By hcop_Cz heq hℓ hℓ_dvd
  -- Derive pairwise coprimality of `A*x^p`, `B*y^q`, `C*z^r`:
  have hcop_Axp_Byq : (A * x ^ p).Coprime (B * y ^ q) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_left (dvd_mul_right A x) (Nat.Coprime.coprime_dvd_right (dvd_mul_right B y) hcop_AB))
        ((Nat.Coprime.coprime_dvd_left (dvd_mul_right A x) (Nat.Coprime.coprime_dvd_right (dvd_mul_left y B) hcop_AB)).pow_right q))
      (Nat.Coprime.mul_right ((Nat.Coprime.coprime_dvd_left (dvd_mul_left x A) (Nat.Coprime.coprime_dvd_right (dvd_mul_right B y) hcop_AB)).pow_left p)
        (((Nat.Coprime.coprime_dvd_left (dvd_mul_left x A) (Nat.Coprime.coprime_dvd_right (dvd_mul_left y B) hcop_AB)).pow_left p).pow_right q))
  have hcop_Axp_Czr : (A * x ^ p).Coprime (C * z ^ r) := by
    rw [← heq, add_comm]; exact Nat.coprime_add_self_right.mpr hcop_Axp_Byq
  have hcop_Byq_Czr : (B * y ^ q).Coprime (C * z ^ r) := by
    rw [← heq]; exact Nat.coprime_add_self_right.mpr hcop_Axp_Byq.symm
  -- Helper: any term `U * u^e` with `U, u` coprime squarefree has `|valSpectrum(U * u^e)| ≤ 2`!
  have hspec_term : ∀ {U u e : ℕ}, 1 ≤ U → 1 ≤ u → 1 ≤ e → Squarefree U → Squarefree u → U.Coprime u →
      (valSpectrum (U * u ^ e)).card ≤ 2 := by
    intro U u e hU hu he hsqU hsqu hcop_Uu
    have hsub : valSpectrum (U * u ^ e) ⊆ ({1, e} : Finset ℕ) := by
      intro d hd
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
      have hw_pr := Nat.prime_of_mem_primeFactors hw
      have hwdvd := Nat.dvd_of_mem_primeFactors hw
      have hneU : U ≠ 0 := by omega
      have hneu : u ^ e ≠ 0 := (Nat.pow_pos hu).ne'
      rw [Nat.factorization_mul hneU hneu, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      rcases hw_pr.dvd_mul.mp hwdvd with hwU | hwu
      · have hnw : ¬ w ∣ u := fun h => hw_pr.not_dvd_one (hcop_Uu.gcd_eq_one ▸ Nat.dvd_gcd hwU h)
        have hvU : U.factorization w = 1 := by
          have hge1 : 1 ≤ U.factorization w := Nat.Prime.factorization_pos_of_dvd hw_pr hneU hwU
          have hle1 : U.factorization w ≤ 1 := by
            by_contra hgt; push Not at hgt
            exact hw_pr.not_isUnit (hsqU w (dvd_trans (by rw [← pow_two]; exact pow_dvd_pow w (by omega)) (Nat.ordProj_dvd U w)))
          omega
        rw [hvU, Nat.factorization_eq_zero_of_not_dvd hnw, mul_zero, add_zero]
        exact Finset.mem_insert_self 1 {e}
      · have hwu' : w ∣ u := hw_pr.dvd_of_dvd_pow hwu
        have hnU : ¬ w ∣ U := fun h => hw_pr.not_dvd_one (hcop_Uu.gcd_eq_one ▸ Nat.dvd_gcd h hwu')
        have hvu : u.factorization w = 1 := by
          have hge1 : 1 ≤ u.factorization w := Nat.Prime.factorization_pos_of_dvd hw_pr (by omega) hwu'
          have hle1 : u.factorization w ≤ 1 := by
            by_contra hgt; push Not at hgt
            exact hw_pr.not_isUnit (hsqu w (dvd_trans (by rw [← pow_two]; exact pow_dvd_pow w (by omega)) (Nat.ordProj_dvd u w)))
          omega
        rw [Nat.factorization_eq_zero_of_not_dvd hnU, hvu, zero_add, mul_one]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self e)
    exact le_trans (Finset.card_le_card hsub) (by exact le_trans (Finset.card_insert_le _ _) (by simp))
  set T₁ : ℕ := A * x ^ p
  set T₂ : ℕ := B * y ^ q
  set T₃ : ℕ := C * z ^ r
  have hT1_pos : 1 ≤ T₁ := Nat.mul_pos hA (Nat.pow_pos hx)
  have hT2_pos : 1 ≤ T₂ := Nat.mul_pos hB (Nat.pow_pos hy)
  have hT3_pos : 1 ≤ T₃ := Nat.mul_pos hC (Nat.pow_pos hz)
  set M_all : ℕ := A * B * C * x * y * z
  set L_all : ℝ := Real.log ((M_all : ℝ) + 2)
  set L2_all : ℝ := log2R ((M_all : ℝ) + 2)
  have hM_pos : 1 ≤ M_all := by
    dsimp only [M_all]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hA hB) hC) hx) hy) hz
  have hLall_ge1 : 1 ≤ L_all := by
    have h3 : Real.exp 1 ≤ (M_all : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (M_all : ℝ) := by exact_mod_cast hM_pos
      linarith only [this, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hlog3_gt1 : 1 < Real.log 3 := by
    have h3 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hL2_gt1 : 1 < L2_all := lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (le_max_left 3 _))
  -- Notice `rad (T_i * T_j) ≤ M_all` for any two terms!
  have hrad_le_M : ∀ u : ℕ, (∀ w : ℕ, w.Prime → w ∣ u → w ∣ M_all) → rad u ≤ M_all := by
    intro u hu
    have hsub : u.primeFactors ⊆ M_all.primeFactors := fun w hw =>
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hw, hu w (Nat.prime_of_mem_primeFactors hw) (Nat.dvd_of_mem_primeFactors hw), (by omega)⟩
    have h1 : rad u ∣ rad M_all := Finset.prod_dvd_prod_of_subset _ _ id hsub
    have h2 : rad M_all ∣ M_all := by
      dsimp only [rad]
      have hne : M_all ≠ 0 := by omega
      conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hne]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun w hw => dvd_pow_self w
        (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hw) hne (Nat.dvd_of_mem_primeFactors hw)).ne'
    exact Nat.le_of_dvd (by omega) (dvd_trans h1 h2)
  -- Uniform prefactor for ANY pair `(v, w)` from `{T₁, T₂, T₃}` using `specBasis v w` (`|S| ≤ 4`):
  set P_pref : ℝ := Real.exp 1400 * L_all ^ (4 : ℕ)
  have hexp1400_ge2 : (2 : ℝ) ≤ Real.exp 1400 := by
    have := Real.add_one_le_exp (1400 : ℝ); linarith only [this]
  have hP_ge2 : 2 ≤ P_pref := by
    have h1 : (1 : ℝ) ≤ L_all ^ (4 : ℕ) := one_le_pow₀ hLall_ge1
    dsimp only [P_pref]; nlinarith only [hexp1400_ge2, h1]
  have hpair_pref : ∀ {v w : ℕ}, 1 ≤ v → 1 ≤ w → v.Coprime w →
      (valSpectrum v).card ≤ 2 → (valSpectrum w).card ≤ 2 → rad (v * w) ≤ M_all →
      ((specBasis v w).card : ℝ) ≤ 4 ∧
      (2 : ℝ) ^ (450 * (specBasis v w).card + 130) * (Real.log (((specBasis v w).card : ℝ) + 2)) ^ (4 * (specBasis v w).card) *
        (∏ s ∈ specBasis v w, Real.log (s : ℝ)) ≤ P_pref := by
    intro v w hv hw hcop_vw hSv hSw hrad_vw
    obtain ⟨hS2, _, _, hSrad, hScard⟩ := specBasis_properties hv hw hcop_vw
    have hc4 : (specBasis v w).card ≤ 4 := by omega
    refine ⟨by exact_mod_cast hc4, ?_⟩
    have hprod_le : ∏ s ∈ specBasis v w, Real.log (s : ℝ) ≤ L_all ^ (4 : ℕ) := by
      have h1 : ∏ s ∈ specBasis v w, Real.log (s : ℝ) ≤ ∏ _s ∈ specBasis v w, L_all := by
        refine Finset.prod_le_prod₀ (fun s hs => Real.log_nonneg (by have := hS2 s hs; exact_mod_cast (by omega : 1 ≤ s))) fun s hs => ?_
        have hsM : s ≤ M_all := le_trans (Nat.le_of_dvd (rad_pos _) (hSrad s hs)) hrad_vw
        have hs_pos : (0 : ℝ) < (s : ℝ) := by have := hS2 s hs; exact_mod_cast (by omega : 0 < s)
        have hs_r : (s : ℝ) ≤ (M_all : ℝ) := by exact_mod_cast hsM
        exact Real.log_le_log hs_pos (by linarith only [hs_r])
      rw [Finset.prod_const] at h1
      exact le_trans h1 (pow_le_pow_right₀ hLall_ge1 hc4)
    have hpow2 : (2 : ℝ) ^ (450 * (specBasis v w).card + 130) ≤ (2 : ℝ) ^ (1930 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hlog6 : Real.log (((specBasis v w).card : ℝ) + 2) ≤ 2 := by
      have h4r : ((specBasis v w).card : ℝ) ≤ 4 := by exact_mod_cast hc4
      have hle6 : ((specBasis v w).card : ℝ) + 2 ≤ 6 := by linarith only [h4r]
      have h6e : (6 : ℝ) ≤ Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
        simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
      have := Real.log_le_log (by positivity) (le_trans hle6 h6e); rwa [Real.log_exp] at this
    have hlogpow : (Real.log (((specBasis v w).card : ℝ) + 2)) ^ (4 * (specBasis v w).card) ≤ (2 : ℝ) ^ (16 : ℕ) := by
      have hnn : 0 ≤ Real.log (((specBasis v w).card : ℝ) + 2) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (specBasis v w).card])
      exact le_trans (pow_le_pow_left₀ hnn hlog6 _) (pow_le_pow_right₀ (by norm_num) (by omega))
    have hnum : (2 : ℝ) ^ (1930 : ℕ) * (2 : ℝ) ^ (16 : ℕ) ≤ Real.exp 1400 := by
      rw [← pow_add, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
      push_cast
      have hlog2 : Real.log 2 < 0.7 := by linarith only [Real.log_two_lt_d9]
      linarith only [hlog2]
    have hlog_card_nn : 0 ≤ Real.log (((specBasis v w).card : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (specBasis v w).card])
    calc (2 : ℝ) ^ (450 * (specBasis v w).card + 130) * (Real.log (((specBasis v w).card : ℝ) + 2)) ^ (4 * (specBasis v w).card) *
          (∏ s ∈ specBasis v w, Real.log (s : ℝ))
        ≤ ((2 : ℝ) ^ (1930 : ℕ) * (2 : ℝ) ^ (16 : ℕ)) * L_all ^ (4 : ℕ) :=
          mul_le_mul (mul_le_mul hpow2 hlogpow (pow_nonneg hlog_card_nn _) (by positivity))
            hprod_le (Finset.prod_nonneg fun s hs => Real.log_nonneg (by have := hS2 s hs; exact_mod_cast (by omega : 1 ≤ s))) (by positivity)
      _ ≤ Real.exp 1400 * L_all ^ (4 : ℕ) := mul_le_mul_of_nonneg_right hnum (by positivity)
  -- Now bound `H := Real.log T₃` using `ℓ ∣ x ∨ ℓ ∣ y ∨ ℓ ∣ z`!
  set H : ℝ := Real.log (T₃ : ℝ)
  set H_bd : ℝ := max 2 H
  have hH_nn : 0 ≤ H := Real.log_nonneg (by exact_mod_cast hT3_pos)
  have hHbd_ge2 : 2 ≤ H_bd := le_max_left 2 H
  have hH_le_Hbd : H ≤ H_bd := le_max_right 2 H
  have hT1_le_Hbd : Real.log (T₁ : ℝ) ≤ H_bd :=
    le_trans (Real.log_le_log (by exact_mod_cast hT1_pos) (by exact_mod_cast (by omega : T₁ ≤ T₃))) hH_le_Hbd
  have hT2_le_Hbd : Real.log (T₂ : ℝ) ≤ H_bd :=
    le_trans (Real.log_le_log (by exact_mod_cast hT2_pos) (by exact_mod_cast (by omega : T₂ ≤ T₃))) hH_le_Hbd
  have hℓ_ge2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.two_le
  have hlogℓ_ge : (1 : ℝ) / 2 ≤ Real.log (ℓ : ℝ) := by
    have h1 := Real.log_le_log (by norm_num) hℓ_ge2
    linarith only [h1, Real.log_two_gt_d9]
  -- Helper: bound `log(U * u^e)` when `ℓ ∣ u` and `ℓ^e ∣ v ± w`!
  have hℓ_term_bd : ∀ {U u e v w : ℕ},
      1 ≤ U → 1 ≤ u → 1 ≤ e → 1 ≤ v → 1 ≤ w →
      v.Coprime w → (U * u ^ e).Coprime v → (U * u ^ e).Coprime w →
      (valSpectrum v).card ≤ 2 → (valSpectrum w).card ≤ 2 → rad (v * w) ≤ M_all →
      U * u ≤ M_all → ℓ ∣ u →
      Real.log (v : ℝ) ≤ H_bd → Real.log (w : ℝ) ≤ H_bd →
      ((((ℓ : ℤ) ^ e) ∣ ((v : ℤ) - (w : ℤ)) ∧ v ≠ w) ∨ ((ℓ : ℤ) ^ e) ∣ ((v : ℤ) + (w : ℤ))) →
      Real.log (((U * u ^ e : ℕ) : ℝ)) ≤
        5000 * (ℓ : ℝ) * P_pref * L_all * (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8) ^ (2 : ℕ) := by
    intro U u e v w hU hu he hv hw hcop_vw hcop_1 hcop_2 hSv hSw hrad_vw hUuM hℓu hv_le hw_le hdvdℓ
    obtain ⟨hS2, hSsqf, hScop, hSrad, _⟩ := specBasis_properties hv hw hcop_vw
    obtain ⟨hv_eq, hw_eq⟩ := specBasis_prod_eq hv hw hcop_vw
    obtain ⟨hScard, hSpref⟩ := hpair_pref hv hw hcop_vw hSv hSw hrad_vw
    have hSnd : ∀ s ∈ specBasis v w, ¬ ℓ ∣ s := fun s hs hℓs => by
      have hℓvw : ℓ ∣ v * w := dvd_trans (dvd_trans hℓs (hSrad s hs)) (by
        dsimp only [rad]
        conv_rhs => rw [Nat.prod_primeFactors_pow_factorization (Nat.mul_pos hv hw).ne']
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => dvd_pow_self q
          (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hq) (Nat.mul_pos hv hw).ne'
            (Nat.dvd_of_mem_primeFactors hq)).ne')
      have hℓUue : ℓ ∣ U * u ^ e := dvd_mul_of_dvd_right (dvd_trans hℓu (dvd_pow_self u (by omega))) U
      rcases hℓ.dvd_mul.mp hℓvw with hℓv | hℓw
      · exact hℓ.not_dvd_one (hcop_1.gcd_eq_one ▸ Nat.dvd_gcd hℓUue hℓv)
      · exact hℓ.not_dvd_one (hcop_2.gcd_eq_one ▸ Nat.dvd_gcd hℓUue hℓw)
    have hpad := padic_val_power_sum_diff_of_squarefree_basis (a := 1) (b := 1) hv hw hcop_vw le_rfl le_rfl hℓ
      hS2 hSsqf hScop hSnd hv_eq hw_eq hP_ge2 hSpref hScard (by norm_num) hHbd_ge2
      (by simpa only [pow_one] using hv_le) (by simpa only [pow_one] using hw_le)
      (by simpa only [pow_one] using hdvdℓ)
    have h4add : (4 : ℝ) + 4 = 8 := by norm_num
    rw [add_assoc, h4add] at hpad
    have hlogℓ_pos : 0 < Real.log (ℓ : ℝ) := by linarith only [hlogℓ_ge]
    have hinv_sq : 1 / (Real.log (ℓ : ℝ)) ^ (2 : ℕ) ≤ 4 := by
      rw [div_le_iff₀ (pow_pos hlogℓ_pos 2)]; nlinarith only [hlogℓ_ge]
    have he_le : (e : ℝ) ≤ 4000 * (ℓ : ℝ) * P_pref * (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8) ^ (2 : ℕ) := by
      have hdiv := (le_div_iff₀ hlogℓ_pos).mpr hpad
      have hrew : 1000 * ((ℓ : ℝ) / Real.log (ℓ : ℝ)) * P_pref * (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8) ^ (2 : ℕ) / Real.log (ℓ : ℝ) =
          1000 * (1 / (Real.log (ℓ : ℝ)) ^ (2 : ℕ)) * (ℓ : ℝ) * P_pref * (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8) ^ (2 : ℕ) := by
        field_simp [hlogℓ_pos.ne']
      rw [hrew] at hdiv
      have hnn : 0 ≤ (ℓ : ℝ) * P_pref * (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8) ^ (2 : ℕ) := by positivity
      nlinarith only [hdiv, hinv_sq, hnn]
    have hlogU_le : Real.log (U : ℝ) ≤ L_all :=
      Real.log_le_log (by exact_mod_cast hU) (by exact_mod_cast (by nlinarith only [hu, hUuM] : U ≤ M_all + 2))
    have hlogu_le : Real.log (u : ℝ) ≤ L_all :=
      Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast (by nlinarith only [hU, hUuM] : u ≤ M_all + 2))
    have hW_ge8 : 8 ≤ Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8 := by
      have hnn : (0 : ℝ) ≤ (ℓ : ℝ) * P_pref * H_bd := by positivity
      have : 0 ≤ Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) := Real.log_nonneg (by linarith)
      linarith only [this]
    have hW2_ge64 : 64 ≤ (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8) ^ (2 : ℕ) := by nlinarith only [hW_ge8]
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : U ≠ 0)) (by exact_mod_cast (Nat.pow_pos hu (n := e)).ne'),
        Nat.cast_pow, Real.log_pow]
    have h1 : (e : ℝ) * Real.log (u : ℝ) ≤ 4000 * (ℓ : ℝ) * P_pref * L_all * (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8) ^ (2 : ℕ) := by
      calc (e : ℝ) * Real.log (u : ℝ)
          ≤ (4000 * (ℓ : ℝ) * P_pref * (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8) ^ (2 : ℕ)) * L_all :=
            mul_le_mul he_le hlogu_le (Real.log_nonneg (by exact_mod_cast hu)) (by positivity)
        _ = 4000 * (ℓ : ℝ) * P_pref * L_all * (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8) ^ (2 : ℕ) := by ring
    have h2 : L_all ≤ 1000 * (ℓ : ℝ) * P_pref * L_all * (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8) ^ (2 : ℕ) := by
      have hℓP : (4 : ℝ) ≤ (ℓ : ℝ) * P_pref := by nlinarith only [hℓ_ge2, hP_ge2]
      have hfac : (1 : ℝ) ≤ 1000 * (ℓ : ℝ) * P_pref * (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8) ^ (2 : ℕ) := by
        nlinarith only [hℓP, hW2_ge64]
      have h3 := mul_le_mul_of_nonneg_right hfac (by linarith only [hLall_ge1])
      linarith only [h3, show 1000 * (ℓ : ℝ) * P_pref * (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8) ^ (2 : ℕ) * L_all =
        1000 * (ℓ : ℝ) * P_pref * L_all * (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8) ^ (2 : ℕ) by ring]
    linarith only [hlogU_le, h1, h2]
  -- Establish `H ≤ 6000 * ℓ * P_pref * L_all * (Real.log (ℓ * P_pref * H_bd + 2) + 8)^3`!
  have hH_raw : H ≤ 6000 * (ℓ : ℝ) * P_pref * L_all * (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8) ^ (3 : ℕ) := by
    set W_all : ℝ := Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8
    have hWall_ge8 : 8 ≤ W_all := by
      have hnn : (0 : ℝ) ≤ (ℓ : ℝ) * P_pref * H_bd := by positivity
      have : 0 ≤ Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) := Real.log_nonneg (by linarith)
      dsimp only [W_all]; linarith only [this]
    have hW2_le_W3 : W_all ^ (2 : ℕ) ≤ W_all ^ (3 : ℕ) := by nlinarith only [hWall_ge8]
    have hrad12 : rad (T₁ * T₂) ≤ M_all := hrad_le_M (T₁ * T₂) fun w hw hwd => by
      rcases hw.dvd_mul.mp hwd with h1 | h2
      · rcases hw.dvd_mul.mp h1 with hA' | hx'
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hA' B) C) x) y) z
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow hx') _) y) z
      · rcases hw.dvd_mul.mp h2 with hB' | hy'
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hB' A) C) x) y) z
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow hy') _) z
    have hrad13 : rad (T₁ * T₃) ≤ M_all := hrad_le_M (T₁ * T₃) fun w hw hwd => by
      rcases hw.dvd_mul.mp hwd with h1 | h2
      · rcases hw.dvd_mul.mp h1 with hA' | hx'
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hA' B) C) x) y) z
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow hx') _) y) z
      · rcases hw.dvd_mul.mp h2 with hC' | hz'
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hC' (A * B)) x) y) z
        · exact dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow hz') _
    have hrad23 : rad (T₂ * T₃) ≤ M_all := hrad_le_M (T₂ * T₃) fun w hw hwd => by
      rcases hw.dvd_mul.mp hwd with h1 | h2
      · rcases hw.dvd_mul.mp h1 with hB' | hy'
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hB' A) C) x) y) z
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow hy') _) z
      · rcases hw.dvd_mul.mp h2 with hC' | hz'
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hC' (A * B)) x) y) z
        · exact dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow hz') _
    have hCz_le : C * z ≤ M_all := by
      have h1 : C * z ∣ M_all := ⟨A * B * x * y, by dsimp only [M_all]; ring⟩
      exact Nat.le_of_dvd (by omega) h1
    have hAx_le : A * x ≤ M_all := by
      have h1 : A * x ∣ M_all := ⟨B * C * y * z, by dsimp only [M_all]; ring⟩
      exact Nat.le_of_dvd (by omega) h1
    have hBy_le : B * y ≤ M_all := by
      have h1 : B * y ∣ M_all := ⟨A * C * x * z, by dsimp only [M_all]; ring⟩
      exact Nat.le_of_dvd (by omega) h1
    rcases hℓ.dvd_mul.mp hℓ_dvd with hℓxy | hℓz
    · rcases hℓ.dvd_mul.mp hℓxy with hℓx | hℓy
      · -- `ℓ ∣ x`: bound `T₁`, then Archimedean gap on `(T₂, T₃)`!
        have hlt23 : T₂ < T₃ := by omega
        have hdvd : ((ℓ : ℤ) ^ p) ∣ ((T₂ : ℤ) - (T₃ : ℤ)) := by
          have hnat : ℓ ^ p ∣ T₃ - T₂ := by rw [show T₃ - T₂ = T₁ by omega]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hℓx p) A
          have hint : ((ℓ : ℤ) ^ p) ∣ ((T₃ : ℤ) - (T₂ : ℤ)) := by
            have hsub : (((T₃ - T₂ : ℕ) : ℤ)) = (T₃ : ℤ) - (T₂ : ℤ) := by rw [Nat.cast_sub hlt23.le]
            rw [← hsub]; exact_mod_cast hnat
          exact dvd_neg.mp (by simpa only [neg_sub] using hint)
        have hbd1 := hℓ_term_bd hA hx hp hT2_pos hT3_pos hcop_Byq_Czr hcop_Axp_Byq hcop_Axp_Czr
          (hspec_term hB hy hq hsqB hsqy hcop_By) (hspec_term hC hz hr hsqC hsqz hcop_Cz) hrad23 hAx_le hℓx
          hT2_le_Hbd hH_le_Hbd (Or.inl ⟨hdvd, by omega⟩)
        by_cases hhalf : T₃ ≤ 2 * T₁
        · have hlog_h := Real.log_le_log (by exact_mod_cast hT3_pos) (by exact_mod_cast hhalf : (T₃ : ℝ) ≤ 2 * (T₁ : ℝ))
          rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : T₁ ≠ 0))] at hlog_h
          have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
          have hℓP : (4 : ℝ) ≤ (ℓ : ℝ) * P_pref := by nlinarith only [hℓ_ge2, hP_ge2]
          have hPL : (4 : ℝ) ≤ (ℓ : ℝ) * P_pref * L_all := by nlinarith only [hℓP, hLall_ge1]
          nlinarith only [hlog_h, hlog2, hbd1, hW2_le_W3, hPL, hWall_ge8]
        · push Not at hhalf
          obtain ⟨hS2, hSsqf, hScop, _, _⟩ := specBasis_properties hT2_pos hT3_pos hcop_Byq_Czr
          obtain ⟨hv_eq, hw_eq⟩ := specBasis_prod_eq hT2_pos hT3_pos hcop_Byq_Czr
          obtain ⟨hScard, hSpref⟩ := hpair_pref hT2_pos hT3_pos hcop_Byq_Czr
            (hspec_term hB hy hq hsqB hsqy hcop_By) (hspec_term hC hz hr hsqC hsqz hcop_Cz) hrad23
          have harch := arch_gap_power_of_squarefree_basis (a := 1) (b := 1) hT2_pos hT3_pos le_rfl le_rfl
            (by simpa only [pow_one] using hlt23) (by simpa only [pow_one] using (show T₃ ≤ 2 * T₂ by omega))
            hS2 hSsqf hScop hv_eq hw_eq hP_ge2 hSpref hScard (by norm_num) hHbd_ge2 (by simpa only [pow_one] using hH_le_Hbd)
          simp only [pow_one, show T₃ - T₂ = T₁ by omega] at harch
          have hW_mono : (Real.log (P_pref * H_bd + 2) + 4 + 4) ^ (3 : ℕ) ≤ W_all ^ (3 : ℕ) := by
            have hPH : (0 : ℝ) ≤ P_pref * H_bd := by positivity
            have h1 := Real.log_le_log (by linarith only [hPH]) (show P_pref * H_bd + 2 ≤ (ℓ : ℝ) * P_pref * H_bd + 2 by nlinarith only [hℓ_ge2, hPH])
            refine pow_le_pow_left₀ ?_ (by dsimp only [W_all]; linarith only [h1]) 3
            have : 0 ≤ Real.log (P_pref * H_bd + 2) := Real.log_nonneg (by linarith only [hPH])
            linarith only [this]
          have harch2 : H - Real.log (T₁ : ℝ) ≤ 2 * (ℓ : ℝ) * P_pref * L_all * W_all ^ (3 : ℕ) := by
            have h1 : 2 * P_pref * W_all ^ (3 : ℕ) ≤ 2 * (ℓ : ℝ) * P_pref * L_all * W_all ^ (3 : ℕ) := by
              have hnn : 0 ≤ 2 * P_pref * W_all ^ (3 : ℕ) := by positivity
              have hℓL : (1 : ℝ) ≤ (ℓ : ℝ) * L_all := by nlinarith only [hℓ_ge2, hLall_ge1]
              nlinarith only [hnn, hℓL]
            exact le_trans harch (le_trans (mul_le_mul_of_nonneg_left hW_mono (by positivity)) h1)
          have hnn : 0 ≤ (ℓ : ℝ) * P_pref * L_all := by positivity
          nlinarith only [hbd1, harch2, hW2_le_W3, hnn, hWall_ge8]
      · -- `ℓ ∣ y`: symmetric!
        have hlt13 : T₁ < T₃ := by omega
        have hdvd : ((ℓ : ℤ) ^ q) ∣ ((T₁ : ℤ) - (T₃ : ℤ)) := by
          have hnat : ℓ ^ q ∣ T₃ - T₁ := by rw [show T₃ - T₁ = T₂ by omega]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hℓy q) B
          have hint : ((ℓ : ℤ) ^ q) ∣ ((T₃ : ℤ) - (T₁ : ℤ)) := by
            have hsub : (((T₃ - T₁ : ℕ) : ℤ)) = (T₃ : ℤ) - (T₁ : ℤ) := by rw [Nat.cast_sub hlt13.le]
            rw [← hsub]; exact_mod_cast hnat
          exact dvd_neg.mp (by simpa only [neg_sub] using hint)
        have hbd2 := hℓ_term_bd hB hy hq hT1_pos hT3_pos hcop_Axp_Czr hcop_Axp_Byq.symm hcop_Byq_Czr
          (hspec_term hA hx hp hsqA hsqx hcop_Ax) (hspec_term hC hz hr hsqC hsqz hcop_Cz) hrad13 hBy_le hℓy
          hT1_le_Hbd hH_le_Hbd (Or.inl ⟨hdvd, by omega⟩)
        by_cases hhalf : T₃ ≤ 2 * T₂
        · have hlog_h := Real.log_le_log (by exact_mod_cast hT3_pos) (by exact_mod_cast hhalf : (T₃ : ℝ) ≤ 2 * (T₂ : ℝ))
          rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : T₂ ≠ 0))] at hlog_h
          have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
          have hℓP : (4 : ℝ) ≤ (ℓ : ℝ) * P_pref := by nlinarith only [hℓ_ge2, hP_ge2]
          have hPL : (4 : ℝ) ≤ (ℓ : ℝ) * P_pref * L_all := by nlinarith only [hℓP, hLall_ge1]
          nlinarith only [hlog_h, hlog2, hbd2, hW2_le_W3, hPL, hWall_ge8]
        · push Not at hhalf
          obtain ⟨hS2, hSsqf, hScop, _, _⟩ := specBasis_properties hT1_pos hT3_pos hcop_Axp_Czr
          obtain ⟨hv_eq, hw_eq⟩ := specBasis_prod_eq hT1_pos hT3_pos hcop_Axp_Czr
          obtain ⟨hScard, hSpref⟩ := hpair_pref hT1_pos hT3_pos hcop_Axp_Czr
            (hspec_term hA hx hp hsqA hsqx hcop_Ax) (hspec_term hC hz hr hsqC hsqz hcop_Cz) hrad13
          have harch := arch_gap_power_of_squarefree_basis (a := 1) (b := 1) hT1_pos hT3_pos le_rfl le_rfl
            (by simpa only [pow_one] using hlt13) (by simpa only [pow_one] using (show T₃ ≤ 2 * T₁ by omega))
            hS2 hSsqf hScop hv_eq hw_eq hP_ge2 hSpref hScard (by norm_num) hHbd_ge2 (by simpa only [pow_one] using hH_le_Hbd)
          simp only [pow_one, show T₃ - T₁ = T₂ by omega] at harch
          have hW_mono : (Real.log (P_pref * H_bd + 2) + 4 + 4) ^ (3 : ℕ) ≤ W_all ^ (3 : ℕ) := by
            have hPH : (0 : ℝ) ≤ P_pref * H_bd := by positivity
            have h1 := Real.log_le_log (by linarith only [hPH]) (show P_pref * H_bd + 2 ≤ (ℓ : ℝ) * P_pref * H_bd + 2 by nlinarith only [hℓ_ge2, hPH])
            refine pow_le_pow_left₀ ?_ (by dsimp only [W_all]; linarith only [h1]) 3
            have : 0 ≤ Real.log (P_pref * H_bd + 2) := Real.log_nonneg (by linarith only [hPH])
            linarith only [this]
          have harch2 : H - Real.log (T₂ : ℝ) ≤ 2 * (ℓ : ℝ) * P_pref * L_all * W_all ^ (3 : ℕ) := by
            have h1 : 2 * P_pref * W_all ^ (3 : ℕ) ≤ 2 * (ℓ : ℝ) * P_pref * L_all * W_all ^ (3 : ℕ) := by
              have hnn : 0 ≤ 2 * P_pref * W_all ^ (3 : ℕ) := by positivity
              have hℓL : (1 : ℝ) ≤ (ℓ : ℝ) * L_all := by nlinarith only [hℓ_ge2, hLall_ge1]
              nlinarith only [hnn, hℓL]
            exact le_trans harch (le_trans (mul_le_mul_of_nonneg_left hW_mono (by positivity)) h1)
          have hnn : 0 ≤ (ℓ : ℝ) * P_pref * L_all := by positivity
          nlinarith only [hbd2, harch2, hW2_le_W3, hnn, hWall_ge8]
    · -- `ℓ ∣ z`: direct `ℓ^r ∣ T₁ + T₂ = T₃`!
      have hdvd : ((ℓ : ℤ) ^ r) ∣ ((T₁ : ℤ) + (T₂ : ℤ)) := by
        have hnat : ℓ ^ r ∣ T₁ + T₂ := by rw [heq]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hℓz r) C
        exact_mod_cast hnat
      have hbd3 := hℓ_term_bd hC hz hr hT1_pos hT2_pos hcop_Axp_Byq hcop_Axp_Czr.symm hcop_Byq_Czr.symm
        (hspec_term hA hx hp hsqA hsqx hcop_Ax) (hspec_term hB hy hq hsqB hsqy hcop_By) hrad12 hCz_le hℓz
        hT1_le_Hbd hT2_le_Hbd (Or.inr hdvd)
      have hnn : 0 ≤ (ℓ : ℝ) * P_pref * L_all := by positivity
      nlinarith only [hbd3, hW2_le_W3, hnn, hWall_ge8]
  -- Bootstrap `H ≤ 6000 * ℓ * P_pref * L_all * (log(ℓ * P_pref * H_bd + 2) + 8)^3`!
  set G : ℝ := Real.log ((ℓ : ℝ) + 2) + L2_all
  have hlogℓ2_ge1 : 1 ≤ Real.log ((ℓ : ℝ) + 2) := by
    have h4 : Real.exp 1 ≤ (ℓ : ℝ) + 2 := by linarith only [hℓ_ge2, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
  have hG_ge2 : 2 ≤ G := by dsimp only [G]; linarith only [hlogℓ2_ge1, hL2_gt1]
  have hlogP_le : Real.log (P_pref + 2) ≤ 2000 + 4 * L2_all := by
    have hP2 : P_pref + 2 ≤ 2 * P_pref := by linarith only [hP_ge2]
    have h1 := Real.log_le_log (by linarith only [hP_ge2]) hP2
    rw [Real.log_mul (by norm_num) (by linarith only [hP_ge2])] at h1
    dsimp only [P_pref] at h1
    rw [Real.log_mul (Real.exp_pos 1400).ne' (pow_pos (by linarith only [hLall_ge1]) _).ne',
        Real.log_exp, Real.log_pow] at h1
    push_cast at h1
    have hlogL : Real.log L_all ≤ L2_all := by
      dsimp only [L2_all, log2R]; exact Real.log_le_log (by linarith only [hLall_ge1]) (le_max_right 3 _)
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    linarith only [h1, hlogL, hlog2]
  have hW_lin : Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8 ≤ 2020 * G + Real.log (H + 2) := by
    have hHbd_le : H_bd ≤ H + 2 := max_le (by linarith only [hH_nn]) (by linarith)
    have harg : (ℓ : ℝ) * P_pref * H_bd + 2 ≤ ((ℓ : ℝ) + 2) * (P_pref + 2) * (H + 2) := by
      have h1 : (ℓ : ℝ) * P_pref ≤ ((ℓ : ℝ) + 2) * (P_pref + 2) - 2 := by nlinarith only [hℓ_ge2, hP_ge2]
      have h2 : ((ℓ : ℝ) + 2) * (P_pref + 2) * H_bd ≤ ((ℓ : ℝ) + 2) * (P_pref + 2) * (H + 2) :=
        mul_le_mul_of_nonneg_left hHbd_le (by positivity)
      have h3 : (ℓ : ℝ) * P_pref * H_bd + 2 * H_bd ≤ ((ℓ : ℝ) + 2) * (P_pref + 2) * H_bd := by
        have := mul_le_mul_of_nonneg_right h1 (by linarith only [hHbd_ge2])
        linarith only [this]
      linarith only [h2, h3, hHbd_ge2]
    have harg_pos : (0 : ℝ) < (ℓ : ℝ) * P_pref * H_bd + 2 := by
      have hnn : (0 : ℝ) ≤ (ℓ : ℝ) * P_pref * H_bd := by positivity
      linarith only [hnn]
    have hlog1 := Real.log_le_log harg_pos harg
    rw [Real.log_mul (by positivity) (by linarith only [hH_nn]),
        Real.log_mul (by linarith only [hℓ_ge2]) (by linarith only [hP_ge2])] at hlog1
    dsimp only [G] at *
    linarith only [hlog1, hlogP_le, hlogℓ2_ge1, hL2_gt1]
  have hW_nn : 0 ≤ Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8 := by
    have hnn : (0 : ℝ) ≤ (ℓ : ℝ) * P_pref * H_bd := by positivity
    have : 0 ≤ Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) := Real.log_nonneg (by linarith)
    linarith only [this]
  have h2e : (2.5 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
  by_cases hcase : Real.log (H + 2) ≤ 2020 * G
  · have hW_le : Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8 ≤ 4040 * G := by linarith only [hW_lin, hcase]
    have hcube := pow_le_pow_left₀ hW_nn hW_le 3
    rw [mul_pow] at hcube
    have h1 : H ≤ 6000 * (ℓ : ℝ) * P_pref * L_all * ((4040 : ℝ) ^ (3 : ℕ) * G ^ (3 : ℕ)) :=
      le_trans hH_raw (mul_le_mul_of_nonneg_left hcube (by positivity))
    have hrew : 6000 * (ℓ : ℝ) * P_pref * L_all * ((4040 : ℝ) ^ (3 : ℕ) * G ^ (3 : ℕ)) =
        (6000 * (4040 : ℝ) ^ (3 : ℕ) * Real.exp 1400) * ((ℓ : ℝ) * L_all ^ (5 : ℕ) * G ^ (3 : ℕ)) := by
      dsimp only [P_pref]; ring
    have hcoeff : 6000 * (4040 : ℝ) ^ (3 : ℕ) * Real.exp 1400 ≤ Real.exp 1500 := by
      have h6000 : 6000 * (4040 : ℝ) ^ (3 : ℕ) ≤ Real.exp 100 := by
        calc 6000 * (4040 : ℝ) ^ (3 : ℕ) ≤ (2.5 : ℝ) ^ (40 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (40 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 40
          _ = Real.exp 40 := by rw [← Real.exp_natCast_mul]; norm_num
          _ ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
      have hsplit : Real.exp 1500 = Real.exp 100 * Real.exp 1400 := by rw [← Real.exp_add]; norm_num
      rw [hsplit]; exact mul_le_mul_of_nonneg_right h6000 (Real.exp_pos _).le
    have hnn : 0 ≤ (ℓ : ℝ) * L_all ^ (5 : ℕ) * G ^ (3 : ℕ) := by positivity
    have h2 := mul_le_mul_of_nonneg_right hcoeff hnn
    rw [hrew] at h1
    linarith only [h1, h2, show Real.exp 1500 * (ℓ : ℝ) * L_all ^ (5 : ℕ) * G ^ (3 : ℕ) =
      Real.exp 1500 * ((ℓ : ℝ) * L_all ^ (5 : ℕ) * G ^ (3 : ℕ)) by ring]
  · push Not at hcase
    have hW_le : Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8 ≤ 2 * Real.log (H + 2) := by linarith only [hW_lin, hcase]
    have hcube := pow_le_pow_left₀ hW_nn hW_le 3
    rw [mul_pow] at hcube
    set A_boot : ℝ := 48000 * (ℓ : ℝ) * P_pref * L_all
    have hA_ge2 : 2 ≤ A_boot := by
      have hℓP : (4 : ℝ) ≤ (ℓ : ℝ) * P_pref := by nlinarith only [hℓ_ge2, hP_ge2]
      dsimp only [A_boot]; nlinarith only [hℓP, hLall_ge1]
    have hH_le_A : H ≤ A_boot * (Real.log (H + 2)) ^ (3 : ℕ) := by
      calc H ≤ 6000 * (ℓ : ℝ) * P_pref * L_all * (Real.log ((ℓ : ℝ) * P_pref * H_bd + 2) + 8) ^ (3 : ℕ) := hH_raw
        _ ≤ 6000 * (ℓ : ℝ) * P_pref * L_all * (2 ^ (3 : ℕ) * (Real.log (H + 2)) ^ (3 : ℕ)) := mul_le_mul_of_nonneg_left hcube (by positivity)
        _ = A_boot * (Real.log (H + 2)) ^ (3 : ℕ) := by dsimp only [A_boot]; ring
    have hboot := bootstrap_log_cube_m117 hH_nn hA_ge2 hH_le_A
    have hlogA_le : Real.log (A_boot + 2) ≤ 3000 * G := by
      have harg : A_boot + 2 ≤ 48002 * ((ℓ : ℝ) + 2) * (P_pref + 2) * max 3 L_all := by
        have h1 : (ℓ : ℝ) * P_pref * L_all ≤ ((ℓ : ℝ) + 2) * (P_pref + 2) * max 3 L_all :=
          mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith only [hP_ge2]) (by linarith only [hℓ_ge2]))
            (le_max_right 3 L_all) (by linarith only [hLall_ge1]) (by positivity)
        have hℓP2 : (1 : ℝ) ≤ ((ℓ : ℝ) + 2) * (P_pref + 2) := by nlinarith only [hℓ_ge2, hP_ge2]
        have h2 : (1 : ℝ) ≤ ((ℓ : ℝ) + 2) * (P_pref + 2) * max 3 L_all := by
          have hm3 : (3 : ℝ) ≤ max 3 L_all := le_max_left 3 L_all
          nlinarith only [hℓP2, hm3]
        dsimp only [A_boot]; nlinarith only [h1, h2]
      have hlog1 := Real.log_le_log (by linarith only [hA_ge2]) harg
      have hmul_pos1 : (0 : ℝ) < 48002 * ((ℓ : ℝ) + 2) := by positivity
      have hmul_pos2 : (0 : ℝ) < 48002 * ((ℓ : ℝ) + 2) * (P_pref + 2) := mul_pos hmul_pos1 (by linarith only [hP_ge2])
      rw [Real.log_mul hmul_pos2.ne' (by linarith [le_max_left (3 : ℝ) L_all]),
          Real.log_mul hmul_pos1.ne' (by linarith only [hP_ge2]),
          Real.log_mul (by norm_num) (by linarith only [hℓ_ge2])] at hlog1
      have hlog48k : Real.log 48002 ≤ 15 := by
        have h15 : (48002 : ℝ) ≤ Real.exp 15 := by
          calc (48002 : ℝ) ≤ (2.5 : ℝ) ^ (15 : ℕ) := by norm_num
            _ ≤ (Real.exp 1) ^ (15 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 15
            _ = Real.exp 15 := by rw [← Real.exp_natCast_mul]; norm_num
        have := Real.log_le_log (by norm_num) h15; rwa [Real.log_exp] at this
      change Real.log (A_boot + 2) ≤ Real.log 48002 + Real.log ((ℓ : ℝ) + 2) + Real.log (P_pref + 2) + L2_all at hlog1
      dsimp only [G]
      linarith only [hlog1, hlog48k, hlogP_le, hlogℓ2_ge1, hL2_gt1]
    have hcubeA := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hA_ge2])) hlogA_le 3
    rw [mul_pow] at hcubeA
    have h1 : H ≤ 8000 * A_boot * ((3000 : ℝ) ^ (3 : ℕ) * G ^ (3 : ℕ)) :=
      le_trans hboot (mul_le_mul_of_nonneg_left hcubeA (by positivity))
    have hrew : 8000 * A_boot * ((3000 : ℝ) ^ (3 : ℕ) * G ^ (3 : ℕ)) =
        (8000 * 48000 * (3000 : ℝ) ^ (3 : ℕ) * Real.exp 1400) * ((ℓ : ℝ) * L_all ^ (5 : ℕ) * G ^ (3 : ℕ)) := by
      dsimp only [A_boot, P_pref]; ring
    have hcoeff : 8000 * 48000 * (3000 : ℝ) ^ (3 : ℕ) * Real.exp 1400 ≤ Real.exp 1500 := by
      have hsmall : 8000 * 48000 * (3000 : ℝ) ^ (3 : ℕ) ≤ Real.exp 100 := by
        calc 8000 * 48000 * (3000 : ℝ) ^ (3 : ℕ) ≤ (2.5 : ℝ) ^ (50 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (50 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 50
          _ = Real.exp 50 := by rw [← Real.exp_natCast_mul]; norm_num
          _ ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
      have hsplit : Real.exp 1500 = Real.exp 100 * Real.exp 1400 := by rw [← Real.exp_add]; norm_num
      rw [hsplit]; exact mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
    have hnn : 0 ≤ (ℓ : ℝ) * L_all ^ (5 : ℕ) * G ^ (3 : ℕ) := by positivity
    have h2 := mul_le_mul_of_nonneg_right hcoeff hnn
    rw [hrew] at h1
    linarith only [h1, h2, show Real.exp 1500 * (ℓ : ℝ) * L_all ^ (5 : ℕ) * G ^ (3 : ℕ) =
      Real.exp 1500 * ((ℓ : ℝ) * L_all ^ (5 : ℕ) * G ^ (3 : ℕ)) by ring]

/-- **따름정리 117.6 (`unconditional_polylog_generalized_fermat_catalan_even_base`)**:
$A x^p + B y^q = C z^r$에서 $2 \mid x y z$이면 순수 다항로그 상계
$$\log(C z^r) \le C_1 \cdot (\log(A B C x y z + 2))^5 \cdot (\log_2(A B C x y z + 2))^3$$
가 무조건 성립한다! -/
theorem unconditional_polylog_generalized_fermat_catalan_even_base :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (A B C x y z p q r : ℕ),
        1 ≤ A → 1 ≤ B → 1 ≤ C → 1 ≤ x → 1 ≤ y → 1 ≤ z → 1 ≤ p → 1 ≤ q → 1 ≤ r →
        Squarefree A → Squarefree B → Squarefree C →
        Squarefree x → Squarefree y → Squarefree z →
        (A * x).Coprime (B * y) → A.Coprime x → B.Coprime y → C.Coprime z →
        A * x ^ p + B * y ^ q = C * z ^ r →
        2 ∣ x * y * z →
        Real.log (((C * z ^ r : ℕ) : ℝ)) ≤
          C₁ * (Real.log (((A * B * C * x * y * z : ℕ) : ℝ) + 2)) ^ (5 : ℕ) *
            (log2R (((A * B * C * x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := unconditional_polylog_generalized_fermat_catalan_with_coefficients
  refine ⟨54 * C₀, by positivity, ?_⟩
  intro A B C x y z p q r hA hB hC hx hy hz hp hq hr hsqA hsqB hsqC hsqx hsqy hsqz
    hcop_AB hcop_Ax hcop_By hcop_Cz heq h2dvd
  have hbd := hC₀ A B C x y z p q r 2 hA hB hC hx hy hz hp hq hr hsqA hsqB hsqC hsqx hsqy hsqz
    hcop_AB hcop_Ax hcop_By hcop_Cz heq Nat.prime_two h2dvd
  have hlog4 : Real.log ((2 : ℝ) + 2) ≤ 2 := by
    have h4 : (2 : ℝ) + 2 ≤ Real.exp 2 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
    have := Real.log_le_log (by norm_num) h4; rwa [Real.log_exp] at this
  have hL2_gt1 : 1 < log2R (((A * B * C * x * y * z : ℕ) : ℝ) + 2) := by
    dsimp only [log2R]
    have h3 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
    have hlog3 : 1 < Real.log 3 := by
      have := Real.log_lt_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
    exact lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) (le_max_left 3 _))
  have hsum_le : Real.log ((2 : ℝ) + 2) + log2R (((A * B * C * x * y * z : ℕ) : ℝ) + 2) ≤
      3 * log2R (((A * B * C * x * y * z : ℕ) : ℝ) + 2) := by linarith only [hlog4, hL2_gt1]
  have hcube := pow_le_pow_left₀ (by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ (2 : ℝ) + 2); linarith only [this, hL2_gt1]) hsum_le 3
  rw [mul_pow] at hcube
  have hL5_nn : 0 ≤ (Real.log (((A * B * C * x * y * z : ℕ) : ℝ) + 2)) ^ (5 : ℕ) :=
    pow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (A * B * C * x * y * z)])) 5
  calc Real.log (((C * z ^ r : ℕ) : ℝ))
      ≤ C₀ * ((2 : ℕ) : ℝ) * (Real.log (((A * B * C * x * y * z : ℕ) : ℝ) + 2)) ^ (5 : ℕ) *
          (Real.log (((2 : ℕ) : ℝ) + 2) + log2R (((A * B * C * x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) := hbd
    _ ≤ C₀ * 2 * (Real.log (((A * B * C * x * y * z : ℕ) : ℝ) + 2)) ^ (5 : ℕ) *
          (3 ^ (3 : ℕ) * (log2R (((A * B * C * x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ)) := by
        simp only [Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left hcube (by positivity)
    _ = 54 * C₀ * (Real.log (((A * B * C * x * y * z : ℕ) : ℝ) + 2)) ^ (5 : ℕ) *
          (log2R (((A * B * C * x * y * z : ℕ) : ℝ) + 2)) ^ (3 : ℕ) := by ring

end HeadlineTheorems

end AbcResearch


