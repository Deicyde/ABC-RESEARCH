import Mathlib
import AbcResearch.Geometry.CMTwistColemanChabautyAndLocalRigidity

/-!
# 모듈 82: 양부호 CM 초타원 곡선쌍 $(C_{5, d_1}, C_{5, -d_2})$ · 홀수 패리티 $\ell = 2$ 소거 · 가중 Chabauty–Coleman 다항식 `abc` 및 보존법칙 #19 (`DualSignCMTwistAndOddParityChabautyAbc`)

모듈 81의 중심이항 $\ell$-진 Coleman–Chabauty 지수 상계 엔진을 완성하여,
음부호 쌍대 곡선 $C_{p, -d_2} : u_2^2 - 4 d_2 t_2^p = 1$을 도입함으로써 $\ell \mid a b$뿐 아니라
**$\ell \mid c$를 포함한 모든 홀수 소인수 $\ell \mid a b c$**를 동시에 제어하고,
$p = 5$ ($g = 2$)에서의 유일한 예외 소수 $\ell = 2$를 **순수 초등 패리티 논법만으로 완전히 소거**한다!

## 핵심 정리 (`sorry` 0개)
1. **음부호 쌍대 CM 초타원 뒤틀림 곡선 (`abc_gives_rational_point_on_negCmTwist`, `negCmTwistT_padicVal_eq_div_p`)**:
   서로소 $a + b = c$에 대해 $b c a^{p-2} = d_2 w_2^p$로 분해하면,
   $u_2 = \frac{c + b}{a} \in \mathbb{Q}$, $t_2 = \frac{w_2}{a} \in \mathbb{Q}$는
   $$u_2^2 - 4 d_2 t_2^p \;=\; 1$$
   위의 정확한 $\mathbb{Q}$-유리점을 이루며, 모든 소수 $\ell \nmid a$ (특히 모든 $\ell \mid c$!)에서
   $v_\ell(t_2) = \lfloor v_\ell(b c) / p \rfloor$가 성립한다!
2. **교대 중심이항 급수의 정확 부치 보존 (`negColemanTrunc_padicVal_exact`)**:
   $(1 + 4 d_2 t_2^p)^{-1/2} = \sum_{k \ge 0} (-1)^k \binom{2k}{k} d_2^k t_2^{pk}$의 절단 Coleman 적분 역시
   모든 절단 차수 $N \ge 0$에서 정확히 $v_\ell(I_{j, N}^-) = (j + 1) v_\ell(t_2)$를 유지한다!
3. **$\ell = 2$ 패리티 완전 소거 (`odd_valuation_bound_implies_c_le`)**:
   서로소 $a + b = c$에서 모든 홀수 소인수 $\ell \mid a b c$가 $v_\ell(a b c) \le E(\ell)$을 만족하면,
   $c$가 홀수이면 $c$ 자체, $c$가 짝수이면 $a, b$ 둘 다 홀수이므로 Baker 이론 없이 무조건
   $$c \;\le\; 2 \cdot \prod_{\ell \mid a b c,\ \ell \ne 2} \ell^{E(\ell)}!!$$
4. **양부호 종수-2 Chabauty–Coleman $\implies$ 다항식 `abc` (`dual_sign_C5_rank_zero_implies_c_le_two_rad_pow_four`, `dual_sign_C5_weighted_chabauty_implies_poly_abc`)**:
   - 랭크-0 ($\alpha_0 \in \mathbb{Z}_\ell^\times$) 쌍 $(C_{5, d_1}, C_{5, -d_2})$ $\implies$ **무조건 $c \le 2 \cdot \operatorname{rad}(a b c)^4$**!
   - 일반 가중 기울기 합 $\sum_{\ell \mid abc,\ \ell \ne 2} M(\ell) \log \ell \le A \log R + C_0$ $\implies$ **$c \le 2 e^{5 C_0} \cdot \operatorname{rad}(a b c)^{4 + 5 A}$**!
5. **보존법칙 #19 — Chabauty–Coleman 자기조율 이중성 (`conservation_law_19_chabauty_self_tuning_duality`)**:
   $g = 2$에서 단일 생성원 $I = (I_0, I_1)$ ($v_\ell(I_0) = m, v_\ell(I_1) = 2m$)에 직교하는
   원시 소멸 미분형식 $\alpha = (-I_1, I_0)$은 항상 $v_\ell(\alpha_0) - v_\ell(\alpha_1) = m$으로 자기조율(self-tuning)됨을 증명한다!
-/

namespace AbcResearch

open Finset
open scoped Classical

/-! ## Section 1: 음부호 쌍대 CM 초타원 뒤틀림 $u_2^2 - 4 d_2 t_2^p = 1$ & 교대 Coleman 부치 보존 -/

section NegativeSignDualTwist

/-- $b c a^{p-2}$의 $p$-제곱 무관 핵 $d_2(a, b, c) := \mathrm{kummerCore}\ p\ b\ c\ a$. -/
def negKummerCore (p a b c : ℕ) : ℕ := kummerCore p b c a

/-- $b c a^{p-2}$의 $p$-제곱근 인자 $w_2(a, b, c) := \mathrm{kummerRoot}\ p\ b\ c\ a$. -/
def negKummerRoot (p a b c : ℕ) : ℕ := kummerRoot p b c a

/-- 음부호 쌍대 곡선의 순수 유리 좌표 $u_2(a, b, c) := \frac{c + b}{a} \in \mathbb{Q}$. -/
def negCmTwistU (a b c : ℕ) : ℚ := ((c : ℚ) + (b : ℚ)) / (a : ℚ)

/-- 음부호 쌍대 곡선의 순수 유리 좌표 $t_2(p, a, b, c) := \frac{w_2(a, b, c)}{a} \in \mathbb{Q}$. -/
def negCmTwistT (p a b c : ℕ) : ℚ := (negKummerRoot p a b c : ℚ) / (a : ℚ)

/-- **정리 82.1 (음부호 쌍대 CM 초타원 곡선 위의 순수 $\mathbb{Q}$-유리점)**:
    임의의 $a, b \ge 1$, $a + b = c$, $p \ge 2$에 대해
    $$(u_2, t_2) = \left(\frac{c + b}{a},\ \frac{w_2}{a}\right) \in \mathbb{Q}^2$$
    는 $u_2^2 - 4 d_2 t_2^p = 1$을 정확히 만족한다! -/
theorem abc_gives_rational_point_on_negCmTwist {p a b c : ℕ} (hp : 2 ≤ p)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) :
    (negCmTwistU a b c) ^ 2 -
      4 * (negKummerCore p a b c : ℚ) * (negCmTwistT p a b c) ^ p = 1 := by
  have hc : 1 ≤ c := by omega
  have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hdecomp_q : (negKummerCore p a b c : ℚ) * (negKummerRoot p a b c : ℚ) ^ p =
      (b : ℚ) * (c : ℚ) * (a : ℚ) ^ (p - 2) := by
    exact_mod_cast kummerCore_mul_pow_eq p hb hc ha
  have habc_q : (a : ℚ) + (b : ℚ) = (c : ℚ) := by exact_mod_cast habc
  have hap : (a : ℚ) ^ p = (a : ℚ) ^ 2 * (a : ℚ) ^ (p - 2) := by
    rw [← pow_add]; congr 1; omega
  unfold negCmTwistU negCmTwistT
  rw [div_pow, div_pow]
  have hterm : 4 * (negKummerCore p a b c : ℚ) * ((negKummerRoot p a b c : ℚ) ^ p / (a : ℚ) ^ p) =
      4 * (b : ℚ) * (c : ℚ) / (a : ℚ) ^ 2 := by
    have h1 : 4 * (negKummerCore p a b c : ℚ) * ((negKummerRoot p a b c : ℚ) ^ p / (a : ℚ) ^ p) =
        4 * ((negKummerCore p a b c : ℚ) * (negKummerRoot p a b c : ℚ) ^ p) / (a : ℚ) ^ p := by ring
    rw [h1, hdecomp_q, hap]
    have ham2_ne : (a : ℚ) ^ (p - 2) ≠ 0 := pow_ne_zero _ ha_ne
    field_simp [ha_ne, ham2_ne]
  rw [hterm]
  field_simp [ha_ne]
  rw [← habc_q]
  ring

/-- 보조정리 82.2: 모든 소수 $\ell \nmid a$ (특히 모든 $\ell \mid c$!)에서
    $\mathrm{padicValRat}\ \ell\ (\mathrm{negCmTwistT}\ p\ a\ b\ c) = \lfloor v_\ell(b c) / p \rfloor$. -/
theorem negCmTwistT_padicVal_eq_div_p {p a b c ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    (_hp : 2 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c)
    (hnd_a : ¬ (ℓ ∣ a)) :
    padicValRat ℓ (negCmTwistT p a b c) = (((b * c).factorization ℓ / p : ℕ) : ℤ) := by
  have hℓ_prime : Nat.Prime ℓ := Fact.out
  have hc : 1 ≤ c := by omega
  have hw_pos : 0 < negKummerRoot p a b c := kummerRoot_pos p b c a
  unfold negCmTwistT
  rw [padicValRat.div (by exact_mod_cast hw_pos.ne') (by exact_mod_cast (by omega : a ≠ 0)),
      padicValRat.of_nat, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd hnd_a, Nat.cast_zero, sub_zero]
  have hval_w : (negKummerRoot p a b c).factorization ℓ = (b * c).factorization ℓ / p := by
    set M : ℕ := b * c * a ^ (p - 2)
    have hM_ne : M ≠ 0 := by
      have : 0 < M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos (by omega) _)
      omega
    have hM_fac : M.factorization ℓ = (b * c).factorization ℓ := by
      dsimp only [M]
      rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ (by omega)),
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have ha0 : a.factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_dvd hnd_a
      rw [ha0, mul_zero, add_zero]
    unfold negKummerRoot kummerRoot
    change (M.primeFactors.prod fun r => r ^ (M.factorization r / p)).factorization ℓ = _
    rw [Nat.factorization_prod (fun r hr => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero)]
    have hsum_app : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ),
        (∑ r ∈ s, f r) ℓ = ∑ r ∈ s, f r ℓ := by
      intro s f; induction s using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih => rw [Finset.sum_cons, Finsupp.add_apply, ih, Finset.sum_cons]
    rw [hsum_app]
    simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hℓM : ℓ ∈ M.primeFactors
    · rw [Finset.sum_eq_single ℓ]
      · rw [hℓ_prime.factorization_self, mul_one, hM_fac]
      · intro r hr hrne
        rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_eq_of_ne hrne.symm, mul_zero]
      · intro hnot; exact absurd hℓM hnot
    · have hM0 : M.factorization ℓ = 0 := by
        rw [Nat.mem_primeFactors] at hℓM
        exact Nat.factorization_eq_zero_of_not_dvd fun hd => hℓM ⟨hℓ_prime, hd, hM_ne⟩
      rw [← hM_fac, hM0, Nat.zero_div]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrne : r ≠ ℓ := fun heq => hℓM (heq ▸ hr)
      rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_eq_of_ne hrne.symm, mul_zero]
  rw [← Nat.factorization_def (negKummerRoot p a b c) hℓ_prime, hval_w]

/-- 음부호 쌍대 곡선 $u_2^2 = 1 + 4 d_2 t_2^p$ 위의 교대 중심이항 절단 Coleman 적분. -/
def negColemanTerm (p d j k : ℕ) (t : ℚ) : ℚ :=
  (-1 : ℚ) ^ k * colemanTerm p d j k t

def negColemanTrunc (p d j : ℕ) (t : ℚ) (N : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (N + 1), negColemanTerm p d j k t

/-- 정리 82.3: 교대 중심이항 Coleman 적분도 모든 절단 차수 $N \ge 0$에서
    정확히 $\mathrm{negColemanTrunc}\ p\ d\ j\ t\ N \ne 0$ 및 부치 $(j + 1) v_\ell(t)$를 유지한다! -/
theorem negColemanTrunc_padicVal_exact {p d j ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    (hp : 5 ≤ p) (hd : 1 ≤ d) (hj : 2 * j + 3 ≤ p) (hℓ3 : 3 ≤ ℓ) (hℓj : j + 1 < ℓ)
    {t : ℚ} (ht : t ≠ 0) (hm : 1 ≤ padicValRat ℓ t) (N : ℕ) :
    negColemanTrunc p d j t N ≠ 0 ∧
      padicValRat ℓ (negColemanTrunc p d j t N) = ((j + 1 : ℕ) : ℤ) * padicValRat ℓ t := by
  have hneg_val : ∀ k : ℕ, padicValRat ℓ (negColemanTerm p d j k t) =
      padicValRat ℓ (colemanTerm p d j k t) := by
    intro k
    unfold negColemanTerm
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : (-1 : ℚ) ^ (m + m) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [h1, one_mul]
    · have h1 : (-1 : ℚ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [h1, neg_one_mul, padicValRat.neg]
  induction N with
  | zero =>
    have h0 : negColemanTrunc p d j t 0 = colemanTrunc p d j t 0 := by
      unfold negColemanTrunc negColemanTerm colemanTrunc
      simp
    rw [h0]
    exact colemanTrunc_padicVal_exact hp hd hj hℓ3 hℓj ht hm 0
  | succ N ih =>
    rcases ih with ⟨ih_ne, ih_val⟩
    have hstep : negColemanTrunc p d j t (N + 1) =
        negColemanTrunc p d j t N + negColemanTerm p d j (N + 1) t := by
      unfold negColemanTrunc; rw [Finset.sum_range_succ]
    have hct_ne : colemanTerm p d j (N + 1) t ≠ 0 := by
      unfold colemanTerm
      have hcb_ne : (Nat.centralBinom (N + 1) : ℚ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos _).ne'
      have hd_ne : ((d : ℚ) ^ (N + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : d ≠ 0))
      have ht_ne : t ^ (p * (N + 1) + j + 1) ≠ 0 := pow_ne_zero _ ht
      have hden_ne : ((p * (N + 1) + j + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p * (N + 1) + j + 1 ≠ 0)
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hcb_ne hd_ne) ht_ne) hden_ne
    have hterm_ne : negColemanTerm p d j (N + 1) t ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) hct_ne
    have hterm_gt : ((j + 1 : ℕ) : ℤ) * padicValRat ℓ t <
        padicValRat ℓ (negColemanTerm p d j (N + 1) t) := by
      rw [hneg_val]
      exact colemanTerm_padicVal_gt_lead hp hd hj hℓ3 (by omega) ht hm
    have hval_ne : padicValRat ℓ (negColemanTrunc p d j t N) ≠
        padicValRat ℓ (negColemanTerm p d j (N + 1) t) := by
      rw [ih_val]; exact hterm_gt.ne
    have hsum_ne : negColemanTrunc p d j t N + negColemanTerm p d j (N + 1) t ≠ 0 := by
      intro h0
      have heq := eq_neg_of_add_eq_zero_left h0
      have hv := congrArg (padicValRat ℓ) heq
      rw [padicValRat.neg] at hv
      exact hval_ne hv
    rw [hstep]
    refine ⟨hsum_ne, ?_⟩
    rw [padicValRat.add_eq_min hsum_ne ih_ne hterm_ne hval_ne, ih_val, min_eq_left hterm_gt.le]

/-- 정리 82.4 (음부호 쌍대 곡선의 Chabauty–Coleman $\implies$ $v_\ell(b c) < p (M + 1)$):
    $C_{p, -d_2}$ 위에서 Newton-다각형 기울기가 $M$ 이하인 비영 소멸 미분형식이 존재하면,
    모든 소수 $\ell \nmid a$에서 $(b * c).\mathrm{factorization}\ \ell < p \cdot (M + 1)$! -/
theorem dual_sign_chabauty_caps_bc_valuation {p g a b c ℓ M : ℕ} [Fact (Nat.Prime ℓ)]
    (hp : 5 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c)
    (hnd_a : ¬ (ℓ ∣ a))
    (I : Fin g → ℚ_[ℓ]) (α : Fin g → ℤ_[ℓ])
    (hI : ∀ j : Fin g, I j ≠ 0 ∧ (I j).valuation = ((j.val + 1 : ℕ) : ℤ) * padicValRat ℓ (negCmTwistT p a b c))
    (hα_nz : ∃ j₀ : Fin g, (α j₀ : ℚ_[ℓ]) ≠ 0)
    (hsum0 : ∑ j : Fin g, (α j : ℚ_[ℓ]) * I j = 0)
    (hM : ∀ j₁ j₂ : Fin g, j₁.val < j₂.val → (α j₁ : ℚ_[ℓ]) ≠ 0 → (α j₂ : ℚ_[ℓ]) ≠ 0 →
      (α j₁ : ℚ_[ℓ]).valuation - (α j₂ : ℚ_[ℓ]).valuation ≤ (M : ℤ) * ((j₂.val - j₁.val : ℕ) : ℤ)) :
    (b * c).factorization ℓ < p * (M + 1) := by
  by_contra hge
  push Not at hge
  have hm_eq := negCmTwistT_padicVal_eq_div_p (p := p) (by omega) ha hb habc hnd_a
  have hm_ge : (M + 1 : ℤ) ≤ padicValRat ℓ (negCmTwistT p a b c) := by
    rw [hm_eq]
    have hdiv : M + 1 ≤ (b * c).factorization ℓ / p :=
      (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by linarith only [hge, mul_comm (M + 1) p])
    exact_mod_cast hdiv
  obtain ⟨j₁, j₂, hlt, hα1, hα2, hslope, _⟩ :=
    chabauty_coleman_newton_polygon_slope I α hI hα_nz hsum0
  have hup := hM j₁ j₂ hlt hα1 hα2
  have hdiff_pos : (0 : ℤ) < ((j₂.val - j₁.val : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < j₂.val - j₁.val)
  nlinarith only [hslope, hup, hm_ge, hdiff_pos]

end NegativeSignDualTwist

/-! ## Section 2: 순수 패리티 $\ell = 2$ 완전 소거 & 양부호 종수-2 Chabauty–Coleman 다항식 `abc` -/

section ParityEliminationAndPolyAbc

/-- 보조정리 82.5: $n \ge 1$이 홀수이고 $n \mid a b c$이면,
    $n \le \prod_{\ell \in (a*b*c).\mathrm{primeFactors},\ \ell \ne 2} \ell^{E(\ell)}$
    (모든 홀수 소인수 $\ell$에서 $(a*b*c).\mathrm{factorization}\ \ell \le E(\ell)$일 때). -/
private lemma odd_divisor_le_odd_prod {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hdvd : n ∣ m) (hodd : ¬ (2 ∣ n)) (E : ℕ → ℕ)
    (hE : ∀ ℓ ∈ m.primeFactors, ℓ ≠ 2 → m.factorization ℓ ≤ E ℓ) :
    n ≤ (m.primeFactors.filter (fun ℓ => ℓ ≠ 2)).prod (fun ℓ => ℓ ^ E ℓ) := by
  have hn_ne : n ≠ 0 := by omega
  have hm_ne : m ≠ 0 := by omega
  have hsub : n.primeFactors ⊆ m.primeFactors.filter (fun ℓ => ℓ ≠ 2) := by
    intro ℓ hℓ
    rw [Finset.mem_filter]
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have hℓn := Nat.dvd_of_mem_primeFactors hℓ
    refine ⟨Nat.mem_primeFactors.mpr ⟨hℓp, dvd_trans hℓn hdvd, hm_ne⟩, ?_⟩
    intro h2; subst h2; exact hodd hℓn
  calc n = n.primeFactors.prod (fun ℓ => ℓ ^ n.factorization ℓ) :=
        (Nat.prod_factorization_pow_eq_self hn_ne).symm
    _ ≤ n.primeFactors.prod (fun ℓ => ℓ ^ E ℓ) := by
        refine Finset.prod_le_prod fun ℓ hℓ => ?_
        have hℓm := Finset.mem_filter.mp (hsub hℓ)
        have hfac_le : n.factorization ℓ ≤ m.factorization ℓ :=
          (Nat.factorization_le_iff_dvd hn_ne hm_ne).mpr hdvd ℓ
        exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hℓ).pos
          (le_trans hfac_le (hE ℓ hℓm.1 hℓm.2))
    _ ≤ (m.primeFactors.filter (fun ℓ => ℓ ≠ 2)).prod (fun ℓ => ℓ ^ E ℓ) :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub fun ℓ hℓ _ =>
          Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1).pos

/-- **정리 82.6 ($\ell = 2$ 패리티 완전 소거 정리 — Baker 0개!)**:
    서로소 $a + b = c$ ($a, b \ge 1$)의 모든 홀수 소인수 $\ell \mid a b c$가
    $(a * b * c).\mathrm{factorization}\ \ell \le E(\ell)$을 만족하면,
    $c$가 홀수이면 $c \le P_{\text{odd}}$, $c$가 짝수이면 $a, b$ 모두 홀수이므로 $c = a + b \le 2 P_{\text{odd}}$:
    $$c \;\le\; 2 \cdot \prod_{\ell \in (a*b*c).\mathrm{primeFactors},\ \ell \ne 2} \ell^{E(\ell)}!!$$ -/
theorem odd_valuation_bound_implies_c_le {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : a.Coprime b) (habc : a + b = c) (E : ℕ → ℕ)
    (hE : ∀ ℓ ∈ (a * b * c).primeFactors, ℓ ≠ 2 → (a * b * c).factorization ℓ ≤ E ℓ) :
    c ≤ 2 * ((a * b * c).primeFactors.filter (fun ℓ => ℓ ≠ 2)).prod (fun ℓ => ℓ ^ E ℓ) := by
  have hc : 1 ≤ c := by omega
  have habc_pos : 1 ≤ a * b * c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  by_cases h2c : 2 ∣ c
  · -- If `c` is even, since `gcd(a, b) = 1` and `a + b = c`, BOTH `a` and `b` MUST be odd!
    have h2a : ¬ (2 ∣ a) := by
      intro h2a
      have h2b : 2 ∣ b := by
        obtain ⟨ka, rfl⟩ := h2a; obtain ⟨kc, hkc⟩ := h2c
        exact ⟨kc - ka, by omega⟩
      have h2g : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h2a h2b
      rw [hcop.gcd_eq_one] at h2g; omega
    have h2b : ¬ (2 ∣ b) := by
      intro h2b
      have h2a' : 2 ∣ a := by
        obtain ⟨kb, rfl⟩ := h2b; obtain ⟨kc, hkc⟩ := h2c
        exact ⟨kc - kb, by omega⟩
      exact h2a h2a'
    have ha_le := odd_divisor_le_odd_prod ha habc_pos
      (dvd_mul_of_dvd_left (dvd_mul_right a b) c) h2a E hE
    have hb_le := odd_divisor_le_odd_prod hb habc_pos
      (dvd_mul_of_dvd_left (dvd_mul_left b a) c) h2b E hE
    omega
  · -- If `c` is odd, `c` itself is bounded by the odd product!
    have hc_le := odd_divisor_le_odd_prod hc habc_pos (dvd_mul_left c (a * b)) h2c E hE
    omega

/-- 따름정리 82.7 (균일 홀수 지수 상계 $K \implies c \le 2 \cdot \operatorname{rad}(a b c)^K$):
    모든 홀수 소인수 $\ell \mid a b c$가 $v_\ell(a b c) \le K$를 만족하면 $c \le 2 \cdot \operatorname{rad}(a b c)^K$! -/
theorem odd_uniform_valuation_bound_implies_c_le_two_rad_pow {a b c K : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hK : ∀ ℓ ∈ (a * b * c).primeFactors, ℓ ≠ 2 → (a * b * c).factorization ℓ ≤ K) :
    c ≤ 2 * (rad (a * b * c)) ^ K := by
  have h1 := odd_valuation_bound_implies_c_le ha hb hcop habc (fun _ => K) hK
  have h2 : ((a * b * c).primeFactors.filter (fun ℓ => ℓ ≠ 2)).prod (fun ℓ => ℓ ^ K) ≤
      (rad (a * b * c)) ^ K := by
    calc ((a * b * c).primeFactors.filter (fun ℓ => ℓ ≠ 2)).prod (fun ℓ => ℓ ^ K)
        ≤ (a * b * c).primeFactors.prod (fun ℓ => ℓ ^ K) :=
          Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) fun ℓ hℓ _ =>
            Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hℓ).pos
      _ = ((a * b * c).primeFactors.prod id) ^ K := by rw [Finset.prod_pow]; rfl
      _ = (rad (a * b * c)) ^ K := rfl
  exact le_trans h1 (Nat.mul_le_mul_left 2 h2)

/-- **주 정리 82.8 (양부호 종수-2 랭크-0 Chabauty–Coleman $\implies c \le 2 \cdot \operatorname{rad}(a b c)^4$, Baker 0개!)**:
    $p = 5$ ($g = 2$)에서 모든 홀수 소인수 $\ell \mid a b c$에 대해:
    - $\ell \mid a b$이면 $C_{5, d_1}$의 랭크-0 소멸 미분형식이 $v_\ell(a b) < 5$를 강제하고,
    - $\ell \mid c$이면 $C_{5, -d_2}$의 랭크-0 소멸 미분형식이 $v_\ell(b c) < 5$를 강제하면,
    **예외 소수 $\ell = 2$가 패리티로 자동 소거되어 무조건 $c \le 2 \cdot \operatorname{rad}(a b c)^4$**가 성립한다! -/
theorem dual_sign_C5_rank_zero_implies_c_le_two_rad_pow_four {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hDual : ∀ ℓ : ℕ, [Fact (Nat.Prime ℓ)] → ℓ ∣ a * b * c → ℓ ≠ 2 →
      (¬ (ℓ ∣ c) → ∃ (I : Fin 2 → ℚ_[ℓ]) (α : Fin 2 → ℤ_[ℓ]),
        (∀ j : Fin 2, I j ≠ 0 ∧ (I j).valuation = ((j.val + 1 : ℕ) : ℤ) * padicValRat ℓ (cmTwistT 5 a b c)) ∧
        ((α ⟨0, by omega⟩ : ℚ_[ℓ]) ≠ 0 ∧ (α ⟨0, by omega⟩ : ℚ_[ℓ]).valuation = 0) ∧
        ∑ j : Fin 2, (α j : ℚ_[ℓ]) * I j = 0) ∧
      (¬ (ℓ ∣ a) → ∃ (I : Fin 2 → ℚ_[ℓ]) (α : Fin 2 → ℤ_[ℓ]),
        (∀ j : Fin 2, I j ≠ 0 ∧ (I j).valuation = ((j.val + 1 : ℕ) : ℤ) * padicValRat ℓ (negCmTwistT 5 a b c)) ∧
        (∃ j₀ : Fin 2, (α j₀ : ℚ_[ℓ]) ≠ 0) ∧
        (∑ j : Fin 2, (α j : ℚ_[ℓ]) * I j = 0) ∧
        (∀ j₁ j₂ : Fin 2, j₁.val < j₂.val → (α j₁ : ℚ_[ℓ]) ≠ 0 → (α j₂ : ℚ_[ℓ]) ≠ 0 →
          (α j₁ : ℚ_[ℓ]).valuation - (α j₂ : ℚ_[ℓ]).valuation ≤ 0))) :
    c ≤ 2 * (rad (a * b * c)) ^ 4 := by
  refine odd_uniform_valuation_bound_implies_c_le_two_rad_pow ha hb hcop habc ?_
  intro ℓ hℓ hℓ2
  have hℓp : Nat.Prime ℓ := Nat.prime_of_mem_primeFactors hℓ
  haveI : Fact (Nat.Prime ℓ) := ⟨hℓp⟩
  have hℓ_dvd := Nat.dvd_of_mem_primeFactors hℓ
  have hc : 1 ≤ c := by omega
  have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by rw [← habc]; exact (Nat.coprime_add_self_left.mpr hcop).symm
  obtain ⟨hpos_sign, hneg_sign⟩ := hDual ℓ hℓ_dvd hℓ2
  by_cases hℓc : ℓ ∣ c
  · have hnd_a : ¬ (ℓ ∣ a) := fun hℓa => by
      have := Nat.dvd_gcd hℓa hℓc; rw [hcop_ac.gcd_eq_one] at this; exact hℓp.not_dvd_one this
    obtain ⟨I, α, hI, hαnz, hsum0, hM0⟩ := hneg_sign hnd_a
    have hlt := dual_sign_chabauty_caps_bc_valuation (p := 5) (M := 0) (by omega) ha hb habc hnd_a
      I α hI hαnz hsum0 (fun j₁ j₂ hlt h1 h2 => by simpa using hM0 j₁ j₂ hlt h1 h2)
    have hfac_eq : (a * b * c).factorization ℓ = (b * c).factorization ℓ := by
      have ha0 : a.factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_dvd hnd_a
      have h1 : a * b * c = a * (b * c) := by ring
      rw [h1, Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply, ha0, zero_add]
    rw [hfac_eq]; omega
  · obtain ⟨I, α, hI, hα0, hsum0⟩ := hpos_sign hℓc
    have hlt := rank_zero_chabauty_caps_abc_valuation (p := 5) (g := 2) (by omega) (by omega)
      ha hb hcop habc hℓc I α hI hα0 hsum0
    have hfac_eq : (a * b * c).factorization ℓ = (a * b).factorization ℓ := by
      have hc0 : c.factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_dvd hℓc
      rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply, hc0, add_zero]
    rw [hfac_eq]; omega

/-- **주 정리 82.9 (가중 Chabauty–Coleman 기울기 합 $\implies$ 다항식 `abc`!)**:
    홀수 소인수 $\ell \mid a b c$마다 허용 기울기 $M(\ell) \in \mathbb{N}$이 달라질 수 있더라도,
    $(a * b * c).\mathrm{factorization}\ \ell \le 5 M(\ell) + 4$이고 $\log \ell$-가중 평균이
    $$\sum_{\ell \mid a b c,\ \ell \ne 2} (M(\ell) : \mathbb{R}) \cdot \log \ell \;\le\; A \cdot \log R + C_0$$
    을 만족하면, **즉시 다항식 `abc`**
    $$(c : \mathbb{R}) \;\le\; 2 \cdot e^{5 C_0} \cdot \operatorname{rad}(a b c)^{4 + 5 A}$$
    가 성립한다! -/
theorem dual_sign_C5_weighted_chabauty_implies_poly_abc {a b c : ℕ} {A C₀ : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (M : ℕ → ℕ)
    (hVal : ∀ ℓ ∈ (a * b * c).primeFactors, ℓ ≠ 2 → (a * b * c).factorization ℓ ≤ 5 * M ℓ + 4)
    (hSum : ∑ ℓ ∈ (a * b * c).primeFactors.filter (fun ℓ => ℓ ≠ 2),
        (M ℓ : ℝ) * Real.log (ℓ : ℝ) ≤ A * Real.log (rad (a * b * c) : ℝ) + C₀) :
    (c : ℝ) ≤ 2 * Real.exp (5 * C₀) * (rad (a * b * c) : ℝ) ^ (4 + 5 * A) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  let S := (a * b * c).primeFactors.filter (fun ℓ => ℓ ≠ 2)
  have hc_le_nat := odd_valuation_bound_implies_c_le ha hb hcop habc (fun ℓ => 5 * M ℓ + 4) hVal
  have hc_le_real : (c : ℝ) ≤ 2 * ∏ ℓ ∈ S, (ℓ : ℝ) ^ (5 * M ℓ + 4) := by
    have hcast : ((2 * S.prod (fun ℓ => ℓ ^ (5 * M ℓ + 4)) : ℕ) : ℝ) =
        2 * ∏ ℓ ∈ S, (ℓ : ℝ) ^ (5 * M ℓ + 4) := by push_cast; rfl
    rw [← hcast]; exact_mod_cast hc_le_nat
  have hprod_pos : 0 < ∏ ℓ ∈ S, (ℓ : ℝ) ^ (5 * M ℓ + 4) :=
    Finset.prod_pos fun ℓ hℓ => pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1).pos) _
  -- Take log of the product: `log (∏ ℓ^(5 M(ℓ) + 4)) = 5 ∑ M(ℓ) log ℓ + 4 ∑ log ℓ`!
  have hlog_prod : Real.log (∏ ℓ ∈ S, (ℓ : ℝ) ^ (5 * M ℓ + 4)) =
      5 * (∑ ℓ ∈ S, (M ℓ : ℝ) * Real.log (ℓ : ℝ)) + 4 * (∑ ℓ ∈ S, Real.log (ℓ : ℝ)) := by
    rw [Real.log_prod fun ℓ hℓ => (pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1).pos) _).ne']
    have hterm : ∀ ℓ ∈ S, Real.log ((ℓ : ℝ) ^ (5 * M ℓ + 4)) =
        5 * ((M ℓ : ℝ) * Real.log (ℓ : ℝ)) + 4 * Real.log (ℓ : ℝ) := by
      intro ℓ _
      rw [Real.log_pow]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Bound `∑_{ℓ ∈ S} log ℓ ≤ log (rad (a * b * c))`!
  have hlog_S_le : ∑ ℓ ∈ S, Real.log (ℓ : ℝ) ≤ Real.log (rad (a * b * c) : ℝ) := by
    have hS_prod_le : (S.prod id : ℕ) ≤ rad (a * b * c) :=
      Nat.le_of_dvd (rad_pos (a * b * c)) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
    have hS_prod_pos : (0 : ℝ) < (S.prod id : ℕ) := by
      exact_mod_cast Finset.prod_pos fun ℓ hℓ =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1).pos
    have hlog_eq : ∑ ℓ ∈ S, Real.log (ℓ : ℝ) = Real.log ((S.prod id : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      simp only [id_eq]
      rw [Real.log_prod fun ℓ hℓ => by
        have hpos : (0 : ℝ) < (ℓ : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1).pos
        exact hpos.ne']
    rw [hlog_eq]
    exact Real.log_le_log hS_prod_pos (by exact_mod_cast hS_prod_le)
  have hlog_le : Real.log (∏ ℓ ∈ S, (ℓ : ℝ) ^ (5 * M ℓ + 4)) ≤
      (4 + 5 * A) * Real.log (rad (a * b * c) : ℝ) + 5 * C₀ := by
    rw [hlog_prod]
    linarith [hSum, hlog_S_le]
  have hexp_le := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log hprod_pos, Real.exp_add, mul_comm (4 + 5 * A), ← Real.rpow_def_of_pos hR_pos] at hexp_le
  calc (c : ℝ) ≤ 2 * ∏ ℓ ∈ S, (ℓ : ℝ) ^ (5 * M ℓ + 4) := hc_le_real
    _ ≤ 2 * ((rad (a * b * c) : ℝ) ^ (4 + 5 * A) * Real.exp (5 * C₀)) := by linarith
    _ = 2 * Real.exp (5 * C₀) * (rad (a * b * c) : ℝ) ^ (4 + 5 * A) := by ring

end ParityEliminationAndPolyAbc

/-! ## Section 3: 보존법칙 #19 — 종수-2 Chabauty–Coleman 자기조율 이중성 -/

section ConservationLaw19

/-- **정리 82.10 (보존법칙 #19 — Chabauty–Coleman 자기조율 이중성)**:
    종수 $g = 2$에서 단일 점 $P$의 Coleman 적분 벡터 $I = (I_0, I_1) \in \mathbb{Q}_\ell^2$가
    $v_\ell(I_0) = m$, $v_\ell(I_1) = 2 m$ ($m \ge 1$)을 만족할 때,
    $I$에 직교하는 임의의 비영 소멸 미분형식 $\alpha = (\alpha_0, \alpha_1) \in \mathbb{Q}_\ell^2$
    ($\alpha_0 I_0 + \alpha_1 I_1 = 0$)는 반드시
    $$v_\ell(\alpha_0) - v_\ell(\alpha_1) \;=\; m$$
    으로 **자기조율(self-tuning)**된다!
    따라서 $P_{a,b}$ 자신이 랭크-1 생성원인 경우, $M(\ell)$의 상계는 단독 국소 해석만으로는
    $m = \lfloor v_\ell(a b)/5 \rfloor$ 아래로 내려갈 수 없으며, 랭크-0 또는 독립적 저높이 점 $Q_0$이 필수적이다! -/
theorem conservation_law_19_chabauty_self_tuning_duality {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {I₀ I₁ α₀ α₁ : ℚ_[ℓ]} {m : ℤ}
    (hI₀ : I₀ ≠ 0) (hI₁ : I₁ ≠ 0) (hv₀ : I₀.valuation = m) (hv₁ : I₁.valuation = 2 * m)
    (hα_nz : α₀ ≠ 0 ∨ α₁ ≠ 0)
    (horth : α₀ * I₀ + α₁ * I₁ = 0) :
    α₀ ≠ 0 ∧ α₁ ≠ 0 ∧ α₀.valuation - α₁.valuation = m := by
  have hα₀_ne : α₀ ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_add] at horth
    rcases mul_eq_zero.mp horth with h1 | h2
    · rcases hα_nz with ha | hb
      · exact ha h0
      · exact hb h1
    · exact hI₁ h2
  have hα₁_ne : α₁ ≠ 0 := by
    intro h1; rw [h1, zero_mul, add_zero] at horth
    rcases mul_eq_zero.mp horth with h0 | h2
    · exact hα₀_ne h0
    · exact hI₀ h2
  have heq : α₀ * I₀ = -(α₁ * I₁) := eq_neg_of_add_eq_zero_left horth
  have hnorm_eq : ‖α₀ * I₀‖ = ‖α₁ * I₁‖ := by rw [heq, norm_neg]
  rw [Padic.norm_eq_zpow_neg_valuation (mul_ne_zero hα₀_ne hI₀),
      Padic.norm_eq_zpow_neg_valuation (mul_ne_zero hα₁_ne hI₁)] at hnorm_eq
  have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt
  have hv_neg : -(α₀ * I₀).valuation = -(α₁ * I₁).valuation :=
    zpow_right_injective₀ (by positivity) hℓ_gt1.ne' hnorm_eq
  have hv_eq : (α₀ * I₀).valuation = (α₁ * I₁).valuation := by omega
  rw [Padic.valuation_mul hα₀_ne hI₀, Padic.valuation_mul hα₁_ne hI₁, hv₀, hv₁] at hv_eq
  exact ⟨hα₀_ne, hα₁_ne, by linarith only [hv_eq]⟩

end ConservationLaw19

end AbcResearch
