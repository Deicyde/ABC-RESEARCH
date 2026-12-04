import Mathlib
import AbcResearch.Core.Reductions

/-!
# 모듈 92: 고종수 CM 탑 $C_{p, d}$의 $p$-Selmer 소수 지지 유한성 · 뒤틀림 Fermat 덮개 올림 · 일반화 Wieferich 법-$p^2$ 국소 장애 (`HigherGenusSelmerTowerAndGeneralizedWieferichObstruction`)

## 핵심 정리 (`sorry` 0개)
1. **고종수 CM 탑 전체의 $p$-Selmer 소수 지지 유한성 (`cmTwist_pSelmer_padicVal_dvd`)**:
   임의의 홀수 $p \ge 3$, $d \ge 1$, $C_{p, d} : u^2 + 4 d t^p = 1$ 위의 임의의 유리점 $(u, t) \in \mathbb{Q}^2$ ($t \ne 0$),
   그리고 모든 소수 $\ell \nmid 2 d$에 대해:
   $$p \mid v_\ell(1 + u) \qquad \text{및} \qquad p \mid v_\ell(1 - u)!$$
   (모듈 89의 종수-1 3-Selmer 유한성 정리를 **임의의 종수 $g = (p - 1)/2$**로 완전히 일반화한다!)
2. **명시적 뒤틀림 Fermat 곡선 덮개 올림 (`cmTwist_lifts_to_twistFermat_cover`)**:
   임의의 홀수 $p \ge 3$, $d \ge 1$, $(u, t) \in C_{p, d}(\mathbb{Q})$ ($t > 0$)는
   $p$-제곱 무관 계수 $m_1, m_2, m_3 \ge 1$이 **오직 $\ell \mid 2 d$인 소수들에서만 지지**되는
   명시적 뒤틀림 Fermat 곡선
   $$\mathcal{F}_{p; m_1, m_2, m_3} : m_1 X^p + m_2 Y^p = m_3 Z^p$$
   위의 원시 양의 정수해 $(X, Y, Z)$ ($\gcd(m_1 X^p, m_2 Y^p) = 1$, $u.\mathrm{den} \le m_3 Z^p \le 2 u.\mathrm{den}$)로 올려진다!
3. **일반화 Wieferich 법-$p^2$ 국소 장애 정리 (`twistFermat_generalized_wieferich_mod_p_sq`, `abc_kummerCore_wieferich_obstruction`)**:
   - 임의의 홀수 소수 $p \ge 3$과 정수해 $m_1 X^p + m_2 Y^p = m_3 Z^p$에서 $p^2 \mid m_3 Z^p$, $p \nmid X Y$이면:
     $$m_1^{p - 1} \equiv m_2^{p - 1} \pmod{p^2}!$$
   - 모든 서로소 `abc` 세 쌍 $a + b = c$와 $p^2 \mid c$인 모든 홀수 소수 $p \ge 3$에 대해,
     $a = a_p A^p$, $b = b_p B^p$의 $p$-쿠머 핵은 반드시
     $$a_p^{p - 1} \equiv b_p^{p - 1} \pmod{p^2}$$
     을 만족한다! 특히 $a = 1, b = m B^p$이면 $m^{p - 1} \equiv 1 \pmod{p^2}$ (고전 Wieferich 소수 조건!).
-/

namespace AbcResearch

section HigherGenusPSelmer

/-! ## Section 1: 고종수 CM 탑 $C_{p, d}$의 $p$-Selmer 소수 지지 유한성 정리 -/

/-- **정리 92.1 (`cmTwist_pSelmer_padicVal_dvd` — 전 종수 $p$-Selmer 소수 지지 유한성)**:
임의의 홀수 $p \ge 3$, $d \ge 1$, $C_{p, d} : u^2 + 4 d t^p = 1$ 위의 임의의 유리점 $(u, t) \in \mathbb{Q}^2$ ($t \ne 0$),
그리고 $\ell \nmid 2 d$인 모든 소수 $\ell$에 대해:
$$p \mid v_\ell(1 + u) \qquad \text{및} \qquad p \mid v_\ell(1 - u)!$$ -/
theorem cmTwist_pSelmer_padicVal_dvd
    {p d ℓ : ℕ} {u t : ℚ}
    (hp_odd : Odd p) (hd : 1 ≤ d)
    (hℓ : ℓ.Prime) (hℓ2d : ¬ ℓ ∣ 2 * d)
    (ht0 : t ≠ 0) (hon : u ^ 2 + 4 * (d : ℚ) * t ^ p = 1) :
    (p : ℤ) ∣ padicValRat ℓ (1 + u) ∧ (p : ℤ) ∣ padicValRat ℓ (1 - u) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ_n2 : ¬ ℓ ∣ 2 := fun h => hℓ2d (dvd_mul_of_dvd_left h d)
  have hℓ_nd : ¬ ℓ ∣ d := fun h => hℓ2d (dvd_mul_of_dvd_right h 2)
  have hℓ_n4d : ¬ ℓ ∣ 4 * d := fun h => by
    rw [show 4 * d = 2 * (2 * d) by ring] at h
    rcases hℓ.dvd_mul.mp h with h2 | h2d'
    · exact hℓ_n2 h2
    · exact hℓ2d h2d'
  have h4d_ne : (4 * (d : ℚ)) ≠ 0 := by positivity
  have hfac : (1 - u) * (1 + u) = 4 * (d : ℚ) * t ^ p := by linarith only [hon]
  have hrhs_ne : 4 * (d : ℚ) * t ^ p ≠ 0 := mul_ne_zero h4d_ne (pow_ne_zero p ht0)
  have h1mu_ne : 1 - u ≠ 0 := left_ne_zero_of_mul (hfac.symm ▸ hrhs_ne)
  have h1pu_ne : 1 + u ≠ 0 := right_ne_zero_of_mul (hfac.symm ▸ hrhs_ne)
  have hv4d : padicValRat ℓ (4 * (d : ℚ)) = 0 := by
    have hcast : (4 * (d : ℚ)) = ((4 * d : ℕ) : ℚ) := by push_cast; ring
    rw [hcast, padicValRat.of_nat]
    exact_mod_cast padicValNat.eq_zero_of_not_dvd hℓ_n4d
  have hv2 : padicValRat ℓ (2 : ℚ) = 0 := by
    have hcast : (2 : ℚ) = ((2 : ℕ) : ℚ) := rfl
    rw [hcast, padicValRat.of_nat]
    exact_mod_cast padicValNat.eq_zero_of_not_dvd hℓ_n2
  have hvtp : padicValRat ℓ (t ^ p) = (p : ℤ) * padicValRat ℓ t := by
    have hind : ∀ n : ℕ, padicValRat ℓ (t ^ n) = (n : ℤ) * padicValRat ℓ t := fun n => by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, padicValRat.mul (pow_ne_zero m ht0) ht0, ih]
        push_cast; ring
    exact hind p
  have hvsum : padicValRat ℓ (1 - u) + padicValRat ℓ (1 + u) = (p : ℤ) * padicValRat ℓ t := by
    rw [← padicValRat.mul h1mu_ne h1pu_ne, hfac,
        padicValRat.mul h4d_ne (pow_ne_zero p ht0), hv4d, zero_add, hvtp]
  by_cases hu0 : u = 0
  · subst hu0
    simp only [add_zero, sub_zero, padicValRat.one]
    exact ⟨dvd_zero _, dvd_zero _⟩
  · by_cases hv_lt : padicValRat ℓ u < 0
    · have hv1_gt : padicValRat ℓ u < padicValRat ℓ (1 : ℚ) := by rw [padicValRat.one]; exact hv_lt
      have hv_1pu : padicValRat ℓ (1 + u) = padicValRat ℓ u := by
        rw [padicValRat.add_eq_min h1pu_ne one_ne_zero hu0 hv1_gt.ne']
        exact min_eq_right hv1_gt.le
      have hv_1mu : padicValRat ℓ (1 - u) = padicValRat ℓ u := by
        have hsub : (1 : ℚ) - u = 1 + (-u) := sub_eq_add_neg 1 u
        have hneg_ne : -u ≠ 0 := neg_ne_zero.mpr hu0
        have hv_negu : padicValRat ℓ (-u) = padicValRat ℓ u := padicValRat.neg u
        rw [hsub, padicValRat.add_eq_min (hsub ▸ h1mu_ne) one_ne_zero hneg_ne (hv_negu.symm ▸ hv1_gt.ne'),
            hv_negu]
        exact min_eq_right hv1_gt.le
      have h2v : 2 * padicValRat ℓ u = (p : ℤ) * padicValRat ℓ t := by
        linarith only [hvsum, hv_1pu, hv_1mu]
      have hp_dvd_2v : (p : ℤ) ∣ 2 * padicValRat ℓ u := ⟨padicValRat ℓ t, h2v⟩
      have hcop_p2 : IsCoprime (p : ℤ) 2 := by
        have hcop_nat : p.Coprime 2 := by
          rcases hp_odd with ⟨m, rfl⟩
          exact Nat.coprime_two_right.mpr (by simp [Nat.odd_iff])
        exact_mod_cast hcop_nat.isCoprime
      have hp_dvd_u : (p : ℤ) ∣ padicValRat ℓ u := hcop_p2.dvd_of_dvd_mul_left hp_dvd_2v
      rw [hv_1pu, hv_1mu]
      exact ⟨hp_dvd_u, hp_dvd_u⟩
    · push Not at hv_lt
      have hv_1pu_nn : 0 ≤ padicValRat ℓ (1 + u) := by
        have h1 := padicValRat.min_le_padicValRat_add (p := ℓ) h1pu_ne
        rw [padicValRat.one] at h1
        exact le_trans (le_min le_rfl hv_lt) h1
      have hv_1mu_nn : 0 ≤ padicValRat ℓ (1 - u) := by
        have hsub : (1 : ℚ) - u = 1 + (-u) := sub_eq_add_neg 1 u
        have h1 := padicValRat.min_le_padicValRat_add (p := ℓ) (hsub ▸ h1mu_ne)
        rw [padicValRat.one, padicValRat.neg] at h1
        rw [hsub]; exact le_trans (le_min le_rfl hv_lt) h1
      have hmin_le0 : min (padicValRat ℓ (1 + u)) (padicValRat ℓ (1 - u)) ≤ 0 := by
        have hadd2 : (1 + u) + (1 - u) = (2 : ℚ) := by ring
        have h1 := padicValRat.min_le_padicValRat_add (p := ℓ) (q := 1 + u) (r := 1 - u)
          (by rw [hadd2]; norm_num)
        rw [hadd2, hv2] at h1
        exact h1
      have hor : padicValRat ℓ (1 + u) = 0 ∨ padicValRat ℓ (1 - u) = 0 := by omega
      rcases hor with h0 | h0
      · rw [h0] at hvsum ⊢
        exact ⟨dvd_zero _, ⟨padicValRat ℓ t, by linarith only [hvsum]⟩⟩
      · rw [h0] at hvsum ⊢
        exact ⟨⟨padicValRat ℓ t, by linarith only [hvsum]⟩, dvd_zero _⟩

/-- **정리 92.2 (`cmTwist_lifts_to_twistFermat_cover` — 명시적 뒤틀림 Fermat 곡선 덮개 올림)**:
임의의 홀수 $p \ge 3$, $d \ge 1$, 그리고 $C_{p, d} : u^2 + 4 d t^p = 1$ 위의 임의의 유리점 $(u, t)$ ($t > 0$)는
$p$-제곱 무관이며 소인수가 **오직 $\ell \mid 2 d$에만 지지되는** 계수 $(m_1, m_2, m_3)$을 갖는
뒤틀림 Fermat 곡선 $m_1 X^p + m_2 Y^p = m_3 Z^p$ 위의 원시 정수해 $(X, Y, Z)$로 올려진다! -/
theorem cmTwist_lifts_to_twistFermat_cover
    {p d : ℕ} (hp_odd : Odd p) (hp3 : 3 ≤ p) (hd : 1 ≤ d)
    {u t : ℚ} (ht : 0 < t) (hon : u ^ 2 + 4 * (d : ℚ) * t ^ p = 1) :
    ∃ m₁ m₂ m₃ X Y Z : ℕ,
      0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ ∧ 0 < X ∧ 0 < Y ∧ 0 < Z ∧
      m₁ * X ^ p + m₂ * Y ^ p = m₃ * Z ^ p ∧
      (m₁ * X ^ p).Coprime (m₂ * Y ^ p) ∧
      u.den ≤ m₃ * Z ^ p ∧ m₃ * Z ^ p ≤ 2 * u.den ∧
      (∀ q : ℕ, q.Prime → m₁.factorization q < p ∧ m₂.factorization q < p ∧ m₃.factorization q < p) ∧
      (∀ q : ℕ, q.Prime → q ∣ m₁ * m₂ * m₃ → q ∣ 2 * d) := by
  have hs_pos : 0 < u.den := u.den_pos
  have hu_sq_lt : u ^ 2 < 1 := by
    have hpos : (0 : ℚ) < 4 * (d : ℚ) * t ^ p := by positivity
    linarith only [hon, hpos]
  have hu_abs_lt : |u| < 1 := by nlinarith only [sq_abs u, hu_sq_lt, abs_nonneg u]
  have hnum_lt : u.num.natAbs < u.den := by
    have h1 : (u.num.natAbs : ℚ) / (u.den : ℚ) < 1 := by
      have hcast : |u| = (u.num.natAbs : ℚ) / (u.den : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den u]
        rw [abs_div, abs_of_pos (a := (u.den : ℚ)) (Nat.cast_pos.mpr hs_pos)]
        congr 1
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rwa [← hcast]
    exact_mod_cast (div_lt_one (Nat.cast_pos.mpr hs_pos)).mp h1
  set s : ℕ := u.den
  set r : ℤ := u.num
  have hr_abs : |r| < (s : ℤ) := by
    have h1 : (r.natAbs : ℤ) < (s : ℤ) := by exact_mod_cast hnum_lt
    rwa [← Int.abs_eq_natAbs] at h1
  set a₀ : ℕ := ((s : ℤ) + r).toNat
  set b₀ : ℕ := ((s : ℤ) - r).toNat
  have ha0_cast : (a₀ : ℤ) = (s : ℤ) + r := Int.toNat_of_nonneg (by linarith only [(abs_lt.mp hr_abs).1])
  have hb0_cast : (b₀ : ℤ) = (s : ℤ) - r := Int.toNat_of_nonneg (by linarith only [(abs_lt.mp hr_abs).2])
  have ha0_pos : 0 < a₀ := by omega
  have hb0_pos : 0 < b₀ := by omega
  have hab0_sum : a₀ + b₀ = 2 * s := by omega
  set g₀ : ℕ := Nat.gcd a₀ b₀
  have hg0_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left b₀ ha0_pos
  have hg0_dvd_2 : g₀ ∣ 2 := by
    have hga : g₀ ∣ a₀ := Nat.gcd_dvd_left a₀ b₀
    have hgb : g₀ ∣ b₀ := Nat.gcd_dvd_right a₀ b₀
    have hg2s : g₀ ∣ 2 * s := by rw [← hab0_sum]; exact Nat.dvd_add hga hgb
    have hg2r : (g₀ : ℤ) ∣ 2 * r := by
      have h1 : (g₀ : ℤ) ∣ (a₀ : ℤ) := Int.natCast_dvd_natCast.mpr hga
      have h2 : (g₀ : ℤ) ∣ (b₀ : ℤ) := Int.natCast_dvd_natCast.mpr hgb
      rw [show 2 * r = (a₀ : ℤ) - (b₀ : ℤ) by linarith only [ha0_cast, hb0_cast]]
      exact dvd_sub h1 h2
    have hg2ra : g₀ ∣ 2 * r.natAbs := by
      have h1 : (g₀ : ℤ) ∣ (2 * r).natAbs := Int.dvd_natAbs.mpr hg2r
      have h2 : (2 * r).natAbs = 2 * r.natAbs := by rw [Int.natAbs_mul]; norm_num
      rw [h2] at h1; exact Int.natCast_dvd_natCast.mp h1
    have hgcd_eq : Nat.gcd (2 * r.natAbs) (2 * s) = 2 := by
      rw [Nat.gcd_mul_left, u.reduced.gcd_eq_one, mul_one]
    rw [← hgcd_eq]; exact Nat.dvd_gcd hg2ra hg2s
  have hg0_le2 : g₀ ≤ 2 := Nat.le_of_dvd (by norm_num) hg0_dvd_2
  set a : ℕ := a₀ / g₀
  set b : ℕ := b₀ / g₀
  set c : ℕ := (2 * s) / g₀
  have ha_mul : g₀ * a = a₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left a₀ b₀)
  have hb_mul : g₀ * b = b₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a₀ b₀)
  have hc_mul : g₀ * c = 2 * s := Nat.mul_div_cancel' (dvd_trans hg0_dvd_2 (dvd_mul_right 2 s))
  have ha_pos : 0 < a := by nlinarith only [ha_mul, ha0_pos, hg0_pos]
  have hb_pos : 0 < b := by nlinarith only [hb_mul, hb0_pos, hg0_pos]
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg0_pos
  have habc : a + b = c := by nlinarith only [ha_mul, hb_mul, hc_mul, hab0_sum, hg0_pos]
  have hc_pos : 0 < c := by omega
  have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  -- Exact rational ratios `a / c = (1 + u) / 2` and `b / c = (1 - u) / 2`!
  have hac_eq : (a : ℚ) / (c : ℚ) = (1 + u) / 2 := by
    have hg0_ne : (g₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg0_pos.ne'
    have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
    have hs_ne : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
    have hu_eq : u = (r : ℚ) / (s : ℚ) := (Rat.num_div_den u).symm
    have ha_q : (g₀ : ℚ) * (a : ℚ) = (s : ℚ) + (r : ℚ) := by
      have : ((g₀ * a : ℕ) : ℚ) = ((a₀ : ℤ) : ℚ) := by exact_mod_cast ha_mul
      rw [ha0_cast] at this; push_cast at this; exact this
    have hc_q : (g₀ : ℚ) * (c : ℚ) = 2 * (s : ℚ) := by exact_mod_cast hc_mul
    rw [← mul_div_mul_left (a : ℚ) (c : ℚ) hg0_ne, ha_q, hc_q, hu_eq]
    field_simp [hs_ne]
  have hbc_eq : (b : ℚ) / (c : ℚ) = (1 - u) / 2 := by
    have hg0_ne : (g₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg0_pos.ne'
    have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
    have hs_ne : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
    have hu_eq : u = (r : ℚ) / (s : ℚ) := (Rat.num_div_den u).symm
    have hb_q : (g₀ : ℚ) * (b : ℚ) = (s : ℚ) - (r : ℚ) := by
      have : ((g₀ * b : ℕ) : ℚ) = ((b₀ : ℤ) : ℚ) := by exact_mod_cast hb_mul
      rw [hb0_cast] at this; push_cast at this; exact this
    have hc_q : (g₀ : ℚ) * (c : ℚ) = 2 * (s : ℚ) := by exact_mod_cast hc_mul
    rw [← mul_div_mul_left (b : ℚ) (c : ℚ) hg0_ne, hb_q, hc_q, hu_eq]
    field_simp [hs_ne]
  -- Kummer `p`-th-power-free decomposition of `a, b, c`!
  let decomp : ∀ n : ℕ, 0 < n → ∃ m w : ℕ, 0 < m ∧ 0 < w ∧ n = m * w ^ p ∧
      (∀ q : ℕ, q.Prime → m.factorization q = n.factorization q % p) := fun n hn => by
    let m : ℕ := ∏ q ∈ n.primeFactors, q ^ (n.factorization q % p)
    let w : ℕ := ∏ q ∈ n.primeFactors, q ^ (n.factorization q / p)
    have hm_pos : 0 < m := Finset.prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors hq).pos _
    have hw_pos : 0 < w := Finset.prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors hq).pos _
    have hmul : n = m * w ^ p := by
      dsimp only [m, w]
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      conv_lhs => rw [← (Nat.prod_primeFactors_pow_factorization hn.ne').symm]
      refine Finset.prod_congr rfl fun q _ => ?_
      rw [← pow_mul, ← pow_add, Nat.mod_add_div']
    have hfact : ∀ q : ℕ, q.Prime → m.factorization q = n.factorization q % p := fun q hqp => by
      dsimp only [m]
      rw [Nat.factorization_prod (fun r hr => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero)]
      change (Finsupp.applyAddHom q) (∑ r ∈ n.primeFactors, (r ^ (n.factorization r % p)).factorization) = _
      rw [map_sum]
      simp only [Finsupp.applyAddHom_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hqm : q ∈ n.primeFactors
      · rw [Finset.sum_eq_single q]
        · rw [hqp.factorization_self, mul_one]
        · intro r hr hne
          have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
          have hnd : ¬ q ∣ r := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hqp hrp).mp hd).symm
          rw [Nat.factorization_eq_zero_of_not_dvd hnd, mul_zero]
        · intro h; exact absurd hqm h
      · have hzero : n.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hqm (Nat.mem_primeFactors.mpr ⟨hqp, hd, hn.ne'⟩)
        rw [hzero, Nat.zero_mod]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hne : r ≠ q := fun heq => hqm (heq ▸ hr)
        have hnd : ¬ q ∣ r := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hqp hrp).mp hd).symm
        rw [Nat.factorization_eq_zero_of_not_dvd hnd, mul_zero]
    exact ⟨m, w, hm_pos, hw_pos, hmul, hfact⟩
  obtain ⟨m₁, X, hm1_pos, hX_pos, ha_eq, hm1_fact⟩ := decomp a ha_pos
  obtain ⟨m₂, Y, hm2_pos, hY_pos, hb_eq, hm2_fact⟩ := decomp b hb_pos
  obtain ⟨m₃, Z, hm3_pos, hZ_pos, hc_eq, hm3_fact⟩ := decomp c hc_pos
  refine ⟨m₁, m₂, m₃, X, Y, Z, hm1_pos, hm2_pos, hm3_pos, hX_pos, hY_pos, hZ_pos,
    by rw [← ha_eq, ← hb_eq, ← hc_eq]; exact habc,
    by rw [← ha_eq, ← hb_eq]; exact hcop,
    by rw [← hc_eq]; nlinarith only [hc_mul, hg0_le2],
    by rw [← hc_eq]; nlinarith only [hc_mul, hg0_pos],
    fun q hqp => ⟨by rw [hm1_fact q hqp]; exact Nat.mod_lt _ (by omega),
                  by rw [hm2_fact q hqp]; exact Nat.mod_lt _ (by omega),
                  by rw [hm3_fact q hqp]; exact Nat.mod_lt _ (by omega)⟩,
    ?_⟩
  intro q hqp hqdvd
  by_contra hqn2d
  have : Fact q.Prime := ⟨hqp⟩
  obtain ⟨hp_1pu, hp_1mu⟩ := cmTwist_pSelmer_padicVal_dvd hp_odd hd hqp hqn2d ht.ne' hon
  have hqn2 : ¬ q ∣ 2 := fun h => hqn2d (dvd_mul_of_dvd_left h d)
  have hv2 : padicValRat q (2 : ℚ) = 0 := by
    have hcast : (2 : ℚ) = ((2 : ℕ) : ℚ) := rfl
    rw [hcast, padicValRat.of_nat]
    exact_mod_cast padicValNat.eq_zero_of_not_dvd hqn2
  have hv_ac : (p : ℤ) ∣ padicValRat q (a : ℚ) - padicValRat q (c : ℚ) := by
    have h1 : padicValRat q ((a : ℚ) / (c : ℚ)) = padicValRat q (a : ℚ) - padicValRat q (c : ℚ) :=
      padicValRat.div (Nat.cast_ne_zero.mpr ha_pos.ne') (Nat.cast_ne_zero.mpr hc_pos.ne')
    have h2 : padicValRat q ((1 + u) / 2) = padicValRat q (1 + u) := by
      have h1pu_ne : 1 + u ≠ 0 := by
        intro h0
        have : (a : ℚ) / (c : ℚ) = 0 := by rw [hac_eq, h0, zero_div]
        have hpos : (0 : ℚ) < (a : ℚ) / (c : ℚ) := by positivity
        linarith only [this, hpos]
      rw [padicValRat.div h1pu_ne two_ne_zero, hv2, sub_zero]
    rw [← h1, hac_eq, h2]; exact hp_1pu
  have hv_bc : (p : ℤ) ∣ padicValRat q (b : ℚ) - padicValRat q (c : ℚ) := by
    have h1 : padicValRat q ((b : ℚ) / (c : ℚ)) = padicValRat q (b : ℚ) - padicValRat q (c : ℚ) :=
      padicValRat.div (Nat.cast_ne_zero.mpr hb_pos.ne') (Nat.cast_ne_zero.mpr hc_pos.ne')
    have h2 : padicValRat q ((1 - u) / 2) = padicValRat q (1 - u) := by
      have h1mu_ne : 1 - u ≠ 0 := by
        intro h0
        have : (b : ℚ) / (c : ℚ) = 0 := by rw [hbc_eq, h0, zero_div]
        have hpos : (0 : ℚ) < (b : ℚ) / (c : ℚ) := by positivity
        linarith only [this, hpos]
      rw [padicValRat.div h1mu_ne two_ne_zero, hv2, sub_zero]
    rw [← h1, hbc_eq, h2]; exact hp_1mu
  have hv_nat : ∀ n : ℕ, 0 < n → padicValRat q (n : ℚ) = (n.factorization q : ℤ) := fun n _ => by
    rw [padicValRat.of_nat, Nat.factorization_def n hqp]
  rw [hv_nat a ha_pos, hv_nat c hc_pos] at hv_ac
  rw [hv_nat b hb_pos, hv_nat c hc_pos] at hv_bc
  -- Since `q ∣ m₁ * m₂ * m₃`, `q` divides one of `m₁, m₂, m₃`, hence divides one of `a, b, c` (and NOT the other two)!
  have hm1_nz : m₁.factorization q = 0 := by
    rw [hm1_fact q hqp]
    by_cases hqa : q ∣ a
    · have hqnc : ¬ q ∣ c := fun h => hqp.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd hqa h)
      rw [Nat.factorization_eq_zero_of_not_dvd hqnc, Nat.cast_zero, sub_zero] at hv_ac
      have hdvd : p ∣ a.factorization q := Int.natCast_dvd_natCast.mp hv_ac
      exact Nat.mod_eq_zero_of_dvd hdvd
    · rw [Nat.factorization_eq_zero_of_not_dvd hqa, Nat.zero_mod]
  have hm2_nz : m₂.factorization q = 0 := by
    rw [hm2_fact q hqp]
    by_cases hqb : q ∣ b
    · have hqnc : ¬ q ∣ c := fun h => hqp.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hqb h)
      rw [Nat.factorization_eq_zero_of_not_dvd hqnc, Nat.cast_zero, sub_zero] at hv_bc
      have hdvd : p ∣ b.factorization q := Int.natCast_dvd_natCast.mp hv_bc
      exact Nat.mod_eq_zero_of_dvd hdvd
    · rw [Nat.factorization_eq_zero_of_not_dvd hqb, Nat.zero_mod]
  have hm3_nz : m₃.factorization q = 0 := by
    rw [hm3_fact q hqp]
    by_cases hqc : q ∣ c
    · have hqna : ¬ q ∣ a := fun h => hqp.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hqc)
      rw [Nat.factorization_eq_zero_of_not_dvd hqna, Nat.cast_zero, zero_sub, dvd_neg] at hv_ac
      have hdvd : p ∣ c.factorization q := Int.natCast_dvd_natCast.mp hv_ac
      exact Nat.mod_eq_zero_of_dvd hdvd
    · rw [Nat.factorization_eq_zero_of_not_dvd hqc, Nat.zero_mod]
  have hprod_fact : (m₁ * m₂ * m₃).factorization q = 0 := by
    rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity)]
    simp [hm1_nz, hm2_nz, hm3_nz]
  have hpos_fact : 0 < (m₁ * m₂ * m₃).factorization q :=
    Nat.Prime.factorization_pos_of_dvd hqp (by positivity) hqdvd
  omega

end HigherGenusPSelmer

section GeneralizedWieferichObstruction

/-! ## Section 2: 일반화 Wieferich 법-$p^2$ 국소 장애 정리 -/

/-- **정리 92.3 (`twistFermat_super_wieferich_mod_prime_pow` — 초-Wieferich 법-$p^{r+1}$ 국소 장애)**:
임의의 홀수 소수 $p \ge 3$, 임의의 $r \ge 1$, 그리고 정수해 $m_1 X^{p^r} + m_2 Y^{p^r} = m_3 Z$에 대해:
$p^{r + 1} \mid m_3 Z$, $p \nmid X$, $p \nmid Y$이면 반드시
$$p^{r + 1} \mid (m_1^{p - 1} - m_2^{p - 1})!$$ -/
theorem twistFermat_super_wieferich_mod_prime_pow
    {p r : ℕ} {m₁ m₂ m₃ X Y Z : ℤ}
    (hp : p.Prime) (hp_odd : Odd p) (hr : 1 ≤ r)
    (heq : m₁ * X ^ (p ^ r) + m₂ * Y ^ (p ^ r) = m₃ * Z)
    (hpr_dvd : ((p : ℤ) ^ (r + 1)) ∣ m₃ * Z)
    (hpX : ¬ (p : ℤ) ∣ X) (hpY : ¬ (p : ℤ) ∣ Y) :
    ((p : ℤ) ^ (r + 1)) ∣ (m₁ ^ (p - 1) - m₂ ^ (p - 1)) := by
  have htot : Nat.totient (p ^ (r + 1)) = p ^ r * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < r + 1)]
    simp
  have heuler : ∀ w : ℤ, ¬ (p : ℤ) ∣ w → ((p : ℤ) ^ (r + 1)) ∣ (w ^ (p ^ r * (p - 1)) - 1) := fun w hpw => by
    have hcop_nat : w.natAbs.Coprime (p ^ (r + 1)) := by
      have hcop_p : w.natAbs.Coprime p := by
        rw [Nat.coprime_comm]
        exact hp.coprime_iff_not_dvd.mpr fun hd => hpw (Int.natCast_dvd.mpr hd)
      exact hcop_p.pow_right (r + 1)
    have hmod_nat : (w.natAbs ^ (p ^ r * (p - 1))) % (p ^ (r + 1)) = 1 % (p ^ (r + 1)) := by
      rw [← htot]
      exact Nat.ModEq.pow_totient hcop_nat
    have heven : Even (p ^ r * (p - 1)) := by
      rcases hp_odd with ⟨k, rfl⟩
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]
      exact ⟨(2 * k + 1) ^ r * k, by ring⟩
    have hw_pow_eq : (w.natAbs : ℤ) ^ (p ^ r * (p - 1)) = w ^ (p ^ r * (p - 1)) := by
      rcases heven with ⟨t, ht⟩
      rw [ht, ← two_mul, pow_mul, pow_mul, Int.natAbs_sq]
    have h1_lt : 1 < p ^ (r + 1) := Nat.one_lt_pow (by omega) hp.one_lt
    have hmod_1 : (w.natAbs ^ (p ^ r * (p - 1))) % (p ^ (r + 1)) = 1 := by
      rwa [Nat.mod_eq_of_lt h1_lt] at hmod_nat
    have hpos_pow : 1 ≤ w.natAbs ^ (p ^ r * (p - 1)) := by
      have hw_ne : w ≠ 0 := fun h0 => hpw (h0 ▸ dvd_zero _)
      exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hw_ne))
    have hdvd_nat : p ^ (r + 1) ∣ w.natAbs ^ (p ^ r * (p - 1)) - 1 := by
      have hdm := Nat.div_add_mod (w.natAbs ^ (p ^ r * (p - 1))) (p ^ (r + 1))
      rw [hmod_1] at hdm
      exact ⟨w.natAbs ^ (p ^ r * (p - 1)) / p ^ (r + 1), by omega⟩
    have hdvd_int : ((p : ℤ) ^ (r + 1)) ∣ ((w.natAbs : ℤ) ^ (p ^ r * (p - 1)) - 1) := by
      have h1 : ((p ^ (r + 1) : ℕ) : ℤ) ∣ ((w.natAbs ^ (p ^ r * (p - 1)) - 1 : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr hdvd_nat
      rw [Nat.cast_sub hpos_pow] at h1
      simpa only [Nat.cast_pow, Nat.cast_one] using h1
    rwa [hw_pow_eq] at hdvd_int
  have hX_eul := heuler X hpX
  have hY_eul := heuler Y hpY
  have hcongr : ((p : ℤ) ^ (r + 1)) ∣ (m₁ * X ^ (p ^ r) - (-(m₂ * Y ^ (p ^ r)))) := by
    rw [sub_neg_eq_add, heq]; exact hpr_dvd
  have hpow_dvd : ((p : ℤ) ^ (r + 1)) ∣ ((m₁ * X ^ (p ^ r)) ^ (p - 1) - (-(m₂ * Y ^ (p ^ r))) ^ (p - 1)) :=
    dvd_trans hcongr (sub_dvd_pow_sub_pow (m₁ * X ^ (p ^ r)) (-(m₂ * Y ^ (p ^ r))) (p - 1))
  have hpm1_even : Even (p - 1) := by
    rcases hp_odd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have hneg_pow : (-(m₂ * Y ^ (p ^ r))) ^ (p - 1) = (m₂ * Y ^ (p ^ r)) ^ (p - 1) := hpm1_even.neg_pow _
  rw [hneg_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hpow_dvd
  have hident : m₁ ^ (p - 1) - m₂ ^ (p - 1) =
      (m₁ ^ (p - 1) * X ^ (p ^ r * (p - 1)) - m₂ ^ (p - 1) * Y ^ (p ^ r * (p - 1))) -
      m₁ ^ (p - 1) * (X ^ (p ^ r * (p - 1)) - 1) +
      m₂ ^ (p - 1) * (Y ^ (p ^ r * (p - 1)) - 1) := by ring
  rw [hident]
  exact dvd_add (dvd_sub hpow_dvd (dvd_mul_of_dvd_right hX_eul _)) (dvd_mul_of_dvd_right hY_eul _)

/-- **따름정리 92.3b (`twistFermat_generalized_wieferich_mod_p_sq` — 법-$p^2$ 특수화)**:
$m_1 X^p + m_2 Y^p = m_3 Z^p$, $p^2 \mid m_3 Z^p$, $p \nmid X Y$이면 $p^2 \mid (m_1^{p - 1} - m_2^{p - 1})$. -/
theorem twistFermat_generalized_wieferich_mod_p_sq
    {p : ℕ} {m₁ m₂ m₃ X Y Z : ℤ}
    (hp : p.Prime) (hp_odd : Odd p)
    (heq : m₁ * X ^ p + m₂ * Y ^ p = m₃ * Z ^ p)
    (hp2_dvd : ((p : ℤ) ^ 2) ∣ m₃ * Z ^ p)
    (hpX : ¬ (p : ℤ) ∣ X) (hpY : ¬ (p : ℤ) ∣ Y) :
    ((p : ℤ) ^ 2) ∣ (m₁ ^ (p - 1) - m₂ ^ (p - 1)) := by
  have h := twistFermat_super_wieferich_mod_prime_pow (r := 1) (Z := Z ^ p) hp hp_odd le_rfl
    (by simpa only [pow_one] using heq) hp2_dvd hpX hpY
  simpa only [Nat.reduceAdd] using h

/-- **정리 92.4 (`abc_kummerCore_wieferich_obstruction` — `abc` 세 쌍의 보편 초-Wieferich 법-$p^{r+1}$ 법칙)**:
모든 서로소 양의 정수 $a + b = c$, 임의의 $r \ge 1$, $p^{r + 1} \mid c$인 모든 홀수 소수 $p \ge 3$, 그리고
임의의 $p^r$-거듭제곱 분해 $a = a_0 A^{p^r}$, $b = b_0 B^{p^r}$에 대해 반드시
$$p^{r + 1} \mid ((a_0 : \mathbb{Z})^{p - 1} - (b_0 : \mathbb{Z})^{p - 1})!$$ -/
theorem abc_kummerCore_wieferich_obstruction
    {a b c p r a₀ b₀ A B : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hr : 1 ≤ r)
    (hcop : a.Coprime b) (habc : a + b = c)
    (hpr_c : p ^ (r + 1) ∣ c)
    (ha_eq : a = a₀ * A ^ (p ^ r)) (hb_eq : b = b₀ * B ^ (p ^ r)) :
    ((p : ℤ) ^ (r + 1)) ∣ ((a₀ : ℤ) ^ (p - 1) - (b₀ : ℤ) ^ (p - 1)) := by
  have hp_c : p ∣ c := dvd_trans (dvd_pow_self p (by omega)) hpr_c
  have hp_na : ¬ p ∣ a := fun ha_d => by
    have hb_d : p ∣ b := (Nat.dvd_add_right ha_d).mp (habc.symm ▸ hp_c)
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd ha_d hb_d)
  have hp_nb : ¬ p ∣ b := fun hb_d => by
    have ha_d : p ∣ a := (Nat.dvd_add_left hb_d).mp (habc.symm ▸ hp_c)
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd ha_d hb_d)
  have hpr_ne : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  have hpA : ¬ (p : ℤ) ∣ (A : ℤ) := fun h => by
    have hnat : p ∣ A := Int.natCast_dvd_natCast.mp h
    exact hp_na (ha_eq ▸ dvd_mul_of_dvd_right (dvd_pow hnat hpr_ne) a₀)
  have hpB : ¬ (p : ℤ) ∣ (B : ℤ) := fun h => by
    have hnat : p ∣ B := Int.natCast_dvd_natCast.mp h
    exact hp_nb (hb_eq ▸ dvd_mul_of_dvd_right (dvd_pow hnat hpr_ne) b₀)
  have heq : (a₀ : ℤ) * (A : ℤ) ^ (p ^ r) + (b₀ : ℤ) * (B : ℤ) ^ (p ^ r) = (c : ℤ) * (1 : ℤ) := by
    have h1 : a₀ * A ^ (p ^ r) + b₀ * B ^ (p ^ r) = c := by rw [← ha_eq, ← hb_eq]; exact habc
    have h2 : ((a₀ * A ^ (p ^ r) + b₀ * B ^ (p ^ r) : ℕ) : ℤ) = (c : ℤ) := by exact_mod_cast h1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, mul_one] at h2 ⊢
    exact h2
  have hpr_z : ((p : ℤ) ^ (r + 1)) ∣ (c : ℤ) * (1 : ℤ) := by
    rw [mul_one]
    exact_mod_cast hpr_c
  exact twistFermat_super_wieferich_mod_prime_pow hp hp_odd hr heq hpr_z hpA hpB

/-- **따름정리 92.5 (`abc_super_wieferich_unconditional_val_cap` — 무조건 Zero-Baker $p$-진 지수 상계)**:
임의의 $m \ge 2$, $r \ge 1$, 홀수 소수 $p \ge 3$에 대해 $1 + m B^{p^r} = c$이고 $p^{r + 1} \mid c$이면:
1. $p^{r + 1} \mid (m^{p - 1} - 1)$ (초-Wieferich 소수 조건),
2. **무조건적 초등 상계**: $p^{r + 1} \le m^{p - 1} - 1 < m^p$! -/
theorem abc_super_wieferich_unconditional_val_cap
    {m B c p r : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hr : 1 ≤ r) (hm : 2 ≤ m)
    (heq : 1 + m * B ^ (p ^ r) = c) (hpr_c : p ^ (r + 1) ∣ c) :
    ((p : ℤ) ^ (r + 1)) ∣ ((m : ℤ) ^ (p - 1) - 1) ∧ p ^ (r + 1) < m ^ p := by
  have h := abc_kummerCore_wieferich_obstruction (a := 1) (b := m * B ^ (p ^ r)) (c := c)
    (a₀ := 1) (b₀ := m) (A := 1) (B := B)
    hp hp_odd hr (Nat.coprime_one_left _) heq hpr_c (by simp) rfl
  simp only [Nat.cast_one, one_pow] at h
  have hdvd : ((p : ℤ) ^ (r + 1)) ∣ ((m : ℤ) ^ (p - 1) - 1) := by
    have hneg : (m : ℤ) ^ (p - 1) - 1 = -(1 - (m : ℤ) ^ (p - 1)) := by ring
    rw [hneg]; exact dvd_neg.mpr h
  refine ⟨hdvd, ?_⟩
  have hpm1_pos : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hm_pow_gt1 : 1 < m ^ (p - 1) := Nat.one_lt_pow (by omega) (by omega)
  have hnat_dvd : p ^ (r + 1) ∣ m ^ (p - 1) - 1 := by
    have h1 : ((p ^ (r + 1) : ℕ) : ℤ) ∣ ((m ^ (p - 1) - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hm_pow_gt1.le]; simpa only [Nat.cast_pow, Nat.cast_one] using hdvd
    exact Int.natCast_dvd_natCast.mp h1
  have hle1 : p ^ (r + 1) ≤ m ^ (p - 1) - 1 := Nat.le_of_dvd (by omega) hnat_dvd
  have hlt2 : m ^ (p - 1) < m ^ p := Nat.pow_lt_pow_right (by omega) (by have := hp.two_le; omega)
  omega

end GeneralizedWieferichObstruction

end AbcResearch
