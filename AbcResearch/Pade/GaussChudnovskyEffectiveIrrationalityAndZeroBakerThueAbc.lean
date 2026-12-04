import Mathlib
import AbcResearch.Pade.AllDegreePade
import AbcResearch.Core.AllScaleRepulsion
import AbcResearch.Geometry.GenusTwoKummerSurfaceDuplicationAndCanonicalHeight

/-!
# 모듈 104: 1812 Gauss–1964 Baker–1979 Chudnovsky 초등 초월로그-무(ZERO-BAKER)
# 유효 무리수 측도, 유효 다항식 Thue–Siegel 경계, 및 $C_{5, d}(\mathbb{Q})$ 균형점 높이 상계

모듈 13(`AllDegreePade.lean`)과 모듈 15(`AllScaleRepulsion.lean`)에서 구축한 전 차수 Gauss–Padé
다항식 $\hat{P}_r(\pm 1/n; X)$ 위에, **1808년 Legendre 공식 + 1979년 Chudnovsky의 소인수 분모 최적화**와
**1964년 Baker의 초등 초기하 무리수 측도 엔진**을 결합하여,
**단 하나의 Baker 로그 선형형식도 없이** 100% 유효한 다항식형 Diophantine 상계들을 `sorry` 0개로 형식화한다.

## 핵심 정리 목록

1. **`factorial_dvd_chudnovsky_pow_mul_arithProg` & `padeHat_chudnovsky_int_scaled`** (1979 Chudnovsky 분모 최적화):
   임의의 $n \ge 1$에 대해 Chudnovsky 분모 승수
   $$\mu_{\mathrm{Ch}}(n, r) := \prod_{p \in n.\mathrm{primeFactors}} p^{\lfloor r / (p - 1) \rfloor}, \qquad
     \Delta_{\mathrm{Ch}}(n) := n \cdot \prod_{p \in n.\mathrm{primeFactors}} p^{\frac{1}{p - 1}}$$
   를 정의하면, 모든 $r, k \in \mathbb{N}$과 $s \in \mathbb{Z}$에 대해
   $$n^r \cdot \mu_{\mathrm{Ch}}(n, r) \cdot \bigl(\hat{P}_r(s / n)\bigr).\mathrm{coeff}\;k \;\in\; \mathbb{Z},
     \qquad n^r \cdot \mu_{\mathrm{Ch}}(n, r) \le \Delta_{\mathrm{Ch}}(n)^r!$$
   (특히 $n = 5$에서 모듈 13의 $25^r$을 **$5^{5 r / 4} \approx 7.477^r$**로 차수당 3.34배 지수적 개선!)

2. **`effective_gauss_baker_chudnovsky_irrationality_measure`** (1812 Gauss–1964 Baker–1979 Chudnovsky 유효 무리수 측도):
   임의의 $n \ge 2$, $1 \le k \le b / 2$에 대해 $\Delta := \Delta_{\mathrm{Ch}}(n)$,
   $A := \frac{2 (b - k)^2}{\Delta \, b \, k^2} > 1$, $B := 4 \Delta b$, $\mu := \frac{\log B}{\log A}$라 두면,
   모든 정수 $p \in \mathbb{Z}$와 모든 자연수 $q \ge 1$에 대해 **100% 유효하게**:
   $$\bigl|q \cdot (1 - k / b)^{1 / n} - p\bigr| \;\ge\; \frac{1}{2 B^2 \cdot 6^\mu} \cdot q^{-\mu}.$$
   ($k / b \to 0$일 때 $\mu \to 1 + \varepsilon$ — Liouville 지수 $n - 1$을 완전히 깨고 Roth 지수 $2$까지 유효 돌파!)

3. **`effective_zeroBaker_polynomial_thue_bound`** (무-Baker 유효 다항식 Thue–Siegel 경계):
   $n \ge 3$, $1 \le k \le b / 2$, $A > 1$, $\mu < n - 1$이면,
   Thue 방정식 $b x^n - (b - k) y^n = m$ ($x, y \ge 1$, $m \ne 0$)의 모든 정수해가
   $$y^{n - 1 - \mu} \;\le\; 2 B^2 \cdot 6^\mu \cdot \frac{|m|}{b - k}$$
   를 만족한다!

4. **`effective_zeroBaker_genusTwo_balanced_point_lower_and_height_bound`** ($C_{5, d}(\mathbb{Q})$ 균형점 유효 높이 상계):
   $4 d = M^5 - K$ ($1 \le K \le M^5 / 2$, $2 (M^5 - K)^2 > 5^{5/4} M^5 K^2$)인 무한 2-매개변수 가족
   $C_{5, d} : u^2 + 4 d t^5 = 1$ 위의 모든 양수 유리점 $(u, t)$ ($t = N_t / D_t > 0$)에서:
   $$\frac{1}{2 B_5^2 \cdot 6^{\mu_5}} \cdot (M N_t)^{-\mu_5} \;\le\; D_t \cdot u^2,$$
   따라서 균형점($u^2 \le C_0 D_t^{-(\mu_5 + 1 + \delta)}$)에 대해 **Baker 로그 없이 순수 다항식형 유효 높이 상계**가 즉시 성립한다!
-/

namespace AbcResearch.GaussChudnovskyEffectiveIrrationalityAndZeroBakerThueAbc

open AbcResearch
open AbcResearch.GenusTwoKummerSurfaceDuplicationAndCanonicalHeight

/-! ## 제1부: 1808 Legendre + 1979 Chudnovsky 소인수 분모 최적화 -/

/-- Chudnovsky 정수 분모 승수 $\mu_{\mathrm{Ch}}(n, j) = \prod_{p \in n.\mathrm{primeFactors}} p^{\lfloor j / (p - 1) \rfloor}$. -/
def chudnovskyMul (n j : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (j / (p - 1))

/-- Chudnovsky 실수 분모 기저 $\Delta_{\mathrm{Ch}}(n) = n \cdot \prod_{p \in n.\mathrm{primeFactors}} p^{1 / (p - 1)}$. -/
noncomputable def chudnovskyBase (n : ℕ) : ℝ :=
  (n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))

lemma chudnovskyMul_pos (n j : ℕ) : 0 < chudnovskyMul n j := by
  dsimp only [chudnovskyMul]
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

lemma chudnovskyMul_dvd_of_le (n : ℕ) {k r : ℕ} (hkr : k ≤ r) :
    chudnovskyMul n k ∣ chudnovskyMul n r := by
  dsimp only [chudnovskyMul]
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  exact Nat.pow_dvd_pow p (Nat.div_le_div_right hkr)

lemma chudnovskyBase_pos {n : ℕ} (hn : 1 ≤ n) : 0 < chudnovskyBase n := by
  dsimp only [chudnovskyBase]
  apply mul_pos (by exact_mod_cast hn)
  apply Finset.prod_pos
  intro p hp
  exact Real.rpow_pos_of_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _

lemma chudnovskyBase_prime {p : ℕ} (hp : p.Prime) :
    chudnovskyBase p = (p : ℝ) ^ (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
  dsimp only [chudnovskyBase]
  rw [hp.primeFactors, Finset.prod_singleton]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  rw [Real.rpow_add hp_pos, Real.rpow_one]

lemma chudnovsky_scale_le_base_pow {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    ((n ^ r * chudnovskyMul n r : ℕ) : ℝ) ≤ (chudnovskyBase n) ^ r := by
  dsimp only [chudnovskyMul, chudnovskyBase]
  rw [mul_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, ← Finset.prod_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hprod_le : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      ∏ p ∈ s, ((p ^ (r / (p - 1)) : ℕ) : ℝ) ≤
        ∏ p ∈ s, ((p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ r := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p t hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      have hpp : p.Prime := hs p (Finset.mem_insert_self p t)
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        linarith
      have hsingle : ((p ^ (r / (p - 1)) : ℕ) : ℝ) ≤ ((p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ r := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
        apply Real.rpow_le_rpow_of_exponent_le hp1
        have hdiv_nat : (r / (p - 1)) * (p - 1) ≤ r := Nat.div_mul_le_self r (p - 1)
        have hdiv_r : ((r / (p - 1) : ℕ) : ℝ) * ((p : ℝ) - 1) ≤ (r : ℝ) := by
          have hp_ge1 : 1 ≤ p := hpp.one_le
          have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub hp_ge1
          rw [← hcast]
          exact_mod_cast hdiv_nat
        have hle : ((r / (p - 1) : ℕ) : ℝ) ≤ (r : ℝ) / ((p : ℝ) - 1) :=
          (le_div_iff₀ hsub_pos).mpr hdiv_r
        linarith [show (1 : ℝ) / ((p : ℝ) - 1) * (r : ℝ) = (r : ℝ) / ((p : ℝ) - 1) by ring]
      exact mul_le_mul hsingle (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))
        (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  exact hprod_le n.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h)

/-- **정리 104.1a (`factorial_dvd_chudnovsky_pow_mul_arithProg` — 1979 Chudnovsky 산술급수 가분성)**:
$n \ge 1$, $j \in \mathbb{N}$, $m \in \mathbb{Z}$에 대해
$(j! : \mathbb{Z}) \mid \mu_{\mathrm{Ch}}(n, j) \cdot \prod_{i < j} (m - i n)$. -/
theorem factorial_dvd_chudnovsky_pow_mul_arithProg {n : ℕ} (hn : 0 < n) (j : ℕ) (m : ℤ) :
    ((j.factorial : ℕ) : ℤ) ∣
      (chudnovskyMul n j : ℤ) * ∏ i ∈ Finset.range j, (m - (i : ℤ) * (n : ℤ)) := by
  set RHS : ℤ := (chudnovskyMul n j : ℤ) * ∏ i ∈ Finset.range j, (m - (i : ℤ) * (n : ℤ))
  have hfac_ne : j.factorial ≠ 0 := Nat.factorial_ne_zero j
  suffices hprime : ∀ p ∈ j.factorial.primeFactors,
      ((p ^ j.factorial.factorization p : ℕ) : ℤ) ∣ RHS by
    have hprod_eq : j.factorial = ∏ p ∈ j.factorial.primeFactors, p ^ j.factorial.factorization p :=
      Nat.prod_primeFactors_pow_factorization hfac_ne
    rw [hprod_eq]
    have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ j.factorial.primeFactors) →
        ((∏ p ∈ s, p ^ j.factorial.factorization p : ℕ) : ℤ) ∣ RHS := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert p t hp ih =>
        rw [Finset.prod_insert hp, Nat.cast_mul]
        have hp_mem := hs p (Finset.mem_insert_self p t)
        have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
        have hcop_nat : (p ^ j.factorial.factorization p).Coprime
            (∏ q ∈ t, q ^ j.factorial.factorization q) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hq_mem := hs q (Finset.mem_insert_of_mem hq)
          have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
          have hne : p ≠ q := fun h => hp (h ▸ hq)
          exact ((Nat.coprime_primes hp_prime hq_prime).mpr hne).pow _ _
        exact hcop_nat.isCoprime.mul_dvd (hprime p hp_mem) (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))
    exact hgen j.factorial.primeFactors (fun _ h => h)
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  set e := j.factorial.factorization p
  by_cases hpn : p ∣ n
  · -- Case 1: `p ∣ n` ⇒ Legendre gives `(p - 1) * e ≤ j ⇒ e ≤ j / (p - 1) ⇒ p^e ∣ chudnovskyMul n j`!
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpn, hn.ne'⟩
    have he_le : e ≤ j / (p - 1) := by
      have hleg := hpp.sub_one_mul_multiplicity_factorial (n := j)
      have hfac_eq : e = multiplicity p j.factorial := Nat.factorization_def j.factorial hpp
      have hp1 : 0 < p - 1 := by have := hpp.two_le; omega
      rw [← hfac_eq] at hleg
      exact (Nat.le_div_iff_mul_le hp1).mpr (by rw [mul_comm]; omega)
    have hpe_dvd : p ^ e ∣ chudnovskyMul n j := by
      dsimp only [chudnovskyMul]
      exact dvd_trans (Nat.pow_dvd_pow p he_le)
        (Finset.dvd_prod_of_mem (fun q => q ^ (j / (q - 1))) hmem)
    dsimp only [RHS]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hpe_dvd) _
  · -- Case 2: `p ∤ n` ⇒ `p^e` ALREADY divides `∏_{i < j} (m - i * n)` by `factorial_dvd_pow_mul_arithProg`!
    have hfull := factorial_dvd_pow_mul_arithProg hn j m
    have hpe_dvd_fac : ((p ^ e : ℕ) : ℤ) ∣ ((j.factorial : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd j.factorial p)
    have hpe_dvd_all : ((p ^ e : ℕ) : ℤ) ∣
        (n : ℤ) ^ j * ∏ i ∈ Finset.range j, (m - (i : ℤ) * (n : ℤ)) :=
      dvd_trans hpe_dvd_fac hfull
    have hcop : IsCoprime ((p ^ e : ℕ) : ℤ) ((n : ℤ) ^ j) := by
      have hc : (p ^ e).Coprime (n ^ j) := ((hpp.coprime_iff_not_dvd.mpr hpn).pow_left e).pow_right j
      exact_mod_cast hc.isCoprime
    have hpe_dvd_prod : ((p ^ e : ℕ) : ℤ) ∣ ∏ i ∈ Finset.range j, (m - (i : ℤ) * (n : ℤ)) :=
      hcop.dvd_of_dvd_mul_left hpe_dvd_all
    dsimp only [RHS]
    exact dvd_mul_of_dvd_right hpe_dvd_prod _

/-- **정리 104.1b (`padeHat_chudnovsky_int_scaled` — Chudnovsky 최적화 분모 정수화 정리)**:
모든 $n \ge 1$, $s \in \mathbb{Z}$, $r, k \in \mathbb{N}$에 대해
$n^r \cdot \mu_{\mathrm{Ch}}(n, r) \cdot \bigl(\hat{P}_r(s / n)\bigr).\mathrm{coeff}\;k \in \mathbb{Z}$! -/
theorem padeHat_chudnovsky_int_scaled {n : ℕ} (hn : 0 < n) (s : ℤ) (r k : ℕ) :
    ∃ z : ℤ, ((n ^ r * chudnovskyMul n r : ℕ) : ℚ) *
      (padeHat ((s : ℚ) / (n : ℚ)) r).coeff k = (z : ℚ) := by
  have hgen_int : ∀ j : ℕ, j ≤ r →
      ∃ z₀ : ℤ, ((n ^ j * chudnovskyMul n j : ℕ) : ℚ) *
        genBinom ((r : ℚ) + (s : ℚ) / (n : ℚ)) j = (z₀ : ℚ) := by
    intro j _
    set m : ℤ := (r : ℤ) * (n : ℤ) + s
    rcases factorial_dvd_chudnovsky_pow_mul_arithProg hn j m with ⟨z₀, hz₀⟩
    refine ⟨z₀, ?_⟩
    unfold genBinom
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have hfacQ : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have hprod_eq : (n : ℚ) ^ j * ∏ i ∈ Finset.range j, ((r : ℚ) + (s : ℚ) / (n : ℚ) - (i : ℚ)) =
        ∏ i ∈ Finset.range j, ((m : ℚ) - (i : ℚ) * (n : ℚ)) := by
      have hpow : (n : ℚ) ^ j = ∏ _i ∈ Finset.range j, (n : ℚ) := by simp
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [m]; push_cast; field_simp [hnQ]
    have hzQ : (chudnovskyMul n j : ℚ) * ∏ i ∈ Finset.range j, ((m : ℚ) - (i : ℚ) * (n : ℚ)) =
        (j.factorial : ℚ) * (z₀ : ℚ) := by
      exact_mod_cast hz₀
    rw [Nat.cast_mul, Nat.cast_pow]
    calc (n : ℚ) ^ j * (chudnovskyMul n j : ℚ) *
          ((∏ i ∈ Finset.range j, ((r : ℚ) + (s : ℚ) / (n : ℚ) - (i : ℚ))) / (j.factorial : ℚ))
        = ((chudnovskyMul n j : ℚ) *
            ((n : ℚ) ^ j * ∏ i ∈ Finset.range j, ((r : ℚ) + (s : ℚ) / (n : ℚ) - (i : ℚ)))) /
          (j.factorial : ℚ) := by ring
      _ = ((chudnovskyMul n j : ℚ) * ∏ i ∈ Finset.range j, ((m : ℚ) - (i : ℚ) * (n : ℚ))) /
          (j.factorial : ℚ) := by rw [hprod_eq]
      _ = ((j.factorial : ℚ) * (z₀ : ℚ)) / (j.factorial : ℚ) := by rw [hzQ]
      _ = (z₀ : ℚ) := mul_div_cancel_left₀ _ hfacQ
  unfold padeHat
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hkr : k ≤ r
  · have hk_mem : k ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single k]
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one]
      rcases hgen_int k hkr with ⟨z₀, hz₀⟩
      rcases chudnovskyMul_dvd_of_le n hkr with ⟨qch, hqch⟩
      refine ⟨((2 * r - k).choose r : ℤ) * (-1 : ℤ) ^ k * ((n : ℤ) ^ (r - k)) * (qch : ℤ) * z₀, ?_⟩
      have hpow_split : (n : ℚ) ^ r = (n : ℚ) ^ (r - k) * (n : ℚ) ^ k := by
        rw [← pow_add]; congr 1; omega
      rw [Nat.cast_mul, Nat.cast_pow, hpow_split, hqch, Nat.cast_mul]
      push_cast
      rw [← hz₀, Nat.cast_mul, Nat.cast_pow]
      ring
    · intro j _ hjk
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjk.symm, ite_false, mul_zero]
    · intro hnot; exact absurd hk_mem hnot
  · have hsum0 : ∑ j ∈ Finset.range (r + 1),
        (Polynomial.C (((2 * r - j).choose r : ℚ) * genBinom ((r : ℚ) + (s : ℚ) / (n : ℚ)) j *
          (-1 : ℚ) ^ j) * Polynomial.X ^ j).coeff k = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjk : k ≠ j := by omega
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjk, ite_false, mul_zero]
    rw [hsum0, mul_zero]
    exact ⟨0, by simp⟩

/-- 유한 유리점 $z = k / b$에서 $n^r \mu_{\mathrm{Ch}}(n, r) b^r \hat{P}_r(s/n; k/b)$는 정확히 정수이다! -/
lemma padeHat_chudnovsky_eval_isInt {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    (s k : ℤ) (r : ℕ) :
    ∃ z : ℤ, ((n ^ r * chudnovskyMul n r : ℕ) : ℚ) * (b : ℚ) ^ r *
      Polynomial.eval ((k : ℚ) / (b : ℚ)) (padeHat ((s : ℚ) / (n : ℚ)) r) = (z : ℚ) := by
  have hdeg : (padeHat ((s : ℚ) / (n : ℚ)) r).natDegree ≤ r := by
    unfold padeHat
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) hjr
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self r)), Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (r + 1), ∃ zj : ℤ,
      ((n ^ r * chudnovskyMul n r : ℕ) : ℚ) * (b : ℚ) ^ r *
        ((padeHat ((s : ℚ) / (n : ℚ)) r).coeff j * ((k : ℚ) / (b : ℚ)) ^ j) = (zj : ℚ) := by
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases padeHat_chudnovsky_int_scaled hn s r j with ⟨cj, hcj⟩
    refine ⟨cj * k ^ j * (b : ℤ) ^ (r - j), ?_⟩
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hb_split : (b : ℚ) ^ r = (b : ℚ) ^ (r - j) * (b : ℚ) ^ j := by
      rw [← pow_add]; congr 1; omega
    calc ((n ^ r * chudnovskyMul n r : ℕ) : ℚ) * (b : ℚ) ^ r *
          ((padeHat ((s : ℚ) / (n : ℚ)) r).coeff j * ((k : ℚ) / (b : ℚ)) ^ j)
        = (((n ^ r * chudnovskyMul n r : ℕ) : ℚ) * (padeHat ((s : ℚ) / (n : ℚ)) r).coeff j) *
            ((b : ℚ) ^ (r - j) * ((b : ℚ) ^ j * ((k : ℚ) / (b : ℚ)) ^ j)) := by
          rw [hb_split]; ring
      _ = (cj : ℚ) * ((b : ℚ) ^ (r - j) * (k : ℚ) ^ j) := by
          rw [hcj, div_pow, mul_div_cancel₀ _ (pow_ne_zero j hbQ)]
      _ = ((cj * k ^ j * (b : ℤ) ^ (r - j) : ℤ) : ℚ) := by push_cast; ring
  choose f hf using hterm
  refine ⟨∑ j ∈ (Finset.range (r + 1)).attach, f j.1 j.2, ?_⟩
  rw [Int.cast_sum, ← Finset.sum_attach (Finset.range (r + 1))]
  exact Finset.sum_congr rfl fun j _ => hf j.1 j.2

/-! ## 제2부: 1812 Gauss–1964 Baker–1979 Chudnovsky 유효 무리수 측도 (ZERO BAKER LOGARITHMS!) -/

private lemma two_mul_add_one_le_three_mul_three_halves_pow (r : ℕ) :
    (2 * (r : ℝ) + 1) / (3 : ℝ) ^ r ≤ 3 / (2 : ℝ) ^ r := by
  have hnum : (2 * (r : ℝ) + 1) * (2 : ℝ) ^ r ≤ 3 * (3 : ℝ) ^ r := by
    induction r with
    | zero => norm_num
    | succ m ih =>
      rcases m with _ | m'
      · norm_num
      · rcases m' with _ | m''
        · norm_num
        · push_cast at ih ⊢
          have hstep1 : (2 * ((m'' : ℝ) + 1 + 1) + 1) * (2 : ℝ) ^ (m'' + 1 + 1) ≤
              3 * (3 : ℝ) ^ (m'' + 1 + 1) := ih
          have hstep2 : (4 : ℝ) * (2 : ℝ) ^ (m'' + 1 + 1) ≤
              (2 * ((m'' : ℝ) + 1 + 1) + 1) * (2 : ℝ) ^ (m'' + 1 + 1) := by
            have hpos : (0 : ℝ) < (2 : ℝ) ^ (m'' + 1 + 1) := by positivity
            have hm_nn : (0 : ℝ) ≤ (m'' : ℝ) := Nat.cast_nonneg m''
            nlinarith
          have hlhs : (2 * ((m'' : ℝ) + 1 + 1 + 1) + 1) * (2 : ℝ) ^ (m'' + 1 + 1 + 1) =
              2 * ((2 * ((m'' : ℝ) + 1 + 1) + 1) * (2 : ℝ) ^ (m'' + 1 + 1)) +
                4 * (2 : ℝ) ^ (m'' + 1 + 1) := by
            rw [pow_succ]; ring
          have hrhs : 3 * (3 : ℝ) ^ (m'' + 1 + 1 + 1) = 3 * (3 * (3 : ℝ) ^ (m'' + 1 + 1)) := by
            rw [pow_succ]; ring
          linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact hnum

private lemma choose_two_mul_le_four_pow (r : ℕ) : ((2 * r).choose r : ℝ) ≤ (4 : ℝ) ^ r := by
  have h1 : (2 * r).choose r ≤ 2 ^ (2 * r) := by
    have hsum := Nat.sum_range_choose (2 * r)
    have hmem : r ∈ Finset.range (2 * r + 1) := Finset.mem_range.mpr (by omega)
    exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem) hsum.le
  have h2 : (2 ^ (2 * r) : ℕ) = 4 ^ r := by rw [pow_mul]; norm_num
  rw [h2] at h1
  exact_mod_cast h1

/-- **정리 104.2 (`effective_gauss_baker_chudnovsky_irrationality_measure`)**:
임의의 $n \ge 2$, $1 \le k$, $2 k \le b$에 대해
$\Delta := \Delta_{\mathrm{Ch}}(n)$, $A := \frac{2 (b - k)^2}{\Delta \, b \, k^2} > 1$,
$B := 4 \Delta b$, $\mu := \frac{\log B}{\log A}$라 두면,
**모든 정수 $p \in \mathbb{Z}$와 모든 자연수 $q \ge 1$**에 대해 100% 유효하게
$$\frac{1}{2 B^2 \cdot 6^\mu} \cdot q^{-\mu}
  \;\le\; \bigl|(q : \mathbb{R}) \cdot (1 - (k : \mathbb{R}) / (b : \mathbb{R}))^{1 / (n : \mathbb{R})} - (p : \mathbb{R})\bigr|!$$ -/
theorem effective_gauss_baker_chudnovsky_irrationality_measure
    {n b k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkb : 2 * k ≤ b)
    (hA_gt1 : 1 < (2 * ((b : ℝ) - (k : ℝ)) ^ 2) / (chudnovskyBase n * (b : ℝ) * (k : ℝ) ^ 2))
    (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    let Δ : ℝ := chudnovskyBase n
    let A : ℝ := (2 * ((b : ℝ) - (k : ℝ)) ^ 2) / (Δ * (b : ℝ) * (k : ℝ) ^ 2)
    let B : ℝ := 4 * Δ * (b : ℝ)
    let μ : ℝ := Real.log B / Real.log A
    1 / (2 * B ^ 2 * (6 : ℝ) ^ μ) * (q : ℝ) ^ (-μ) ≤
      |(q : ℝ) * (1 - (k : ℝ) / (b : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) - (p : ℝ)| := by
  intro Δ A B μ
  have hn_pos : 0 < n := by omega
  have hb_pos : 0 < b := by omega
  have hΔ_pos : 0 < Δ := chudnovskyBase_pos (by omega)
  have hΔ_ge2 : 2 ≤ Δ := by
    dsimp only [Δ, chudnovskyBase]
    have hprod_ge1 : 1 ≤ ∏ pr ∈ n.primeFactors, (pr : ℝ) ^ ((1 : ℝ) / ((pr : ℝ) - 1)) := by
      have hgen : ∀ s : Finset ℕ, (∀ pr ∈ s, pr.Prime) →
          1 ≤ ∏ pr ∈ s, (pr : ℝ) ^ ((1 : ℝ) / ((pr : ℝ) - 1)) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert pr t hpr ih =>
          rw [Finset.prod_insert hpr]
          have hpp : pr.Prime := hs pr (Finset.mem_insert_self pr t)
          have h1 : (1 : ℝ) ≤ (pr : ℝ) ^ ((1 : ℝ) / ((pr : ℝ) - 1)) :=
            Real.one_le_rpow (by exact_mod_cast hpp.one_le) (by
              have h2p : (2 : ℝ) ≤ (pr : ℝ) := by exact_mod_cast hpp.two_le
              have hsub : (0 : ℝ) < (pr : ℝ) - 1 := by linarith
              positivity)
          have h2 : (1 : ℝ) ≤ ∏ q ∈ t, (q : ℝ) ^ ((1 : ℝ) / ((q : ℝ) - 1)) :=
            ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
          nlinarith
      exact hgen n.primeFactors fun _ h => Nat.prime_of_mem_primeFactors h
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hb_rpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hB_ge1 : 1 < B := by dsimp only [B]; nlinarith [show (2 : ℝ) ≤ (b : ℝ) by exact_mod_cast (by omega : 2 ≤ b)]
  have hlogA_pos : 0 < Real.log A := Real.log_pos hA_gt1
  have hlogB_pos : 0 < Real.log B := Real.log_pos hB_ge1
  have hμ_pos : 0 < μ := div_pos hlogB_pos hlogA_pos
  -- Choose `r : ℕ := Nat.floor (Real.log (6 * q) / Real.log A) + 1`, so `6 * q < A^r` and `r ≤ log(6*q)/log A + 1`!
  set r : ℕ := Nat.floor (Real.log (6 * (q : ℝ)) / Real.log A) + 1
  have h6q_gt1 : 1 < 6 * (q : ℝ) := by linarith [show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq]
  have hlog6q_pos : 0 < Real.log (6 * (q : ℝ)) := Real.log_pos h6q_gt1
  have hr_gt : Real.log (6 * (q : ℝ)) / Real.log A < (r : ℝ) := by
    dsimp only [r]; push_cast; exact Nat.lt_floor_add_one _
  have hr_le : (r : ℝ) ≤ Real.log (6 * (q : ℝ)) / Real.log A + 1 := by
    dsimp only [r]; push_cast
    have hfl := Nat.floor_le (div_nonneg hlog6q_pos.le hlogA_pos.le)
    linarith
  have h6q_lt_Ar : 6 * (q : ℝ) < A ^ r := by
    have h1 : Real.log (6 * (q : ℝ)) < Real.log A * (r : ℝ) := by
      have := (div_lt_iff₀ hlogA_pos).mp hr_gt
      linarith
    have h2 := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log (by positivity), ← Real.rpow_def_of_pos (by linarith : 0 < A),
      Real.rpow_natCast] at h2
    exact h2
  -- Pick winning index `m ∈ {r, r + 1}` where `q * P̂_m(k/b) - p * Q̂_m(k/b) ≠ 0`!
  set α : ℚ := (1 : ℚ) / (n : ℚ)
  have hα0 : (0 : ℚ) < α := by dsimp only [α]; positivity
  have hα1 : α < (1 : ℚ) := by
    dsimp only [α]
    rw [div_lt_one (by exact_mod_cast hn_pos)]
    exact_mod_cast (by omega : 1 < n)
  set zQ : ℚ := (k : ℚ) / (b : ℚ)
  have hzQ_ne : zQ ≠ 0 := div_ne_zero (by exact_mod_cast (by omega : k ≠ 0)) (by exact_mod_cast hb_pos.ne')
  have hnbz := padeHat_not_both_zero hα0 hα1 r hzQ_ne ((p : ℚ) / (q : ℚ))
  have hex_m : ∃ m : ℕ, r ≤ m ∧ m ≤ r + 1 ∧
      Polynomial.eval zQ (padeHat α m) - ((p : ℚ) / (q : ℚ)) * Polynomial.eval zQ (padeHat (-α) m) ≠ 0 := by
    rcases hnbz with h0 | h1
    · exact ⟨r, le_refl r, Nat.le_succ r, h0⟩
    · exact ⟨r + 1, Nat.le_succ r, le_refl (r + 1), h1⟩
  rcases hex_m with ⟨m, hrm, hmr1, hnz_m⟩
  -- Integer scaling at index `m`: `D_m * b^m * (q * P̂_m(zQ) - p * Q̂_m(zQ))` is a NONZERO integer ⇒ `|·| ≥ 1`!
  set Dm : ℕ := n ^ m * chudnovskyMul n m
  have hDm_pos : 0 < Dm := mul_pos (pow_pos hn_pos m) (chudnovskyMul_pos n m)
  have hP_int := padeHat_chudnovsky_eval_isInt hn_pos hb_pos (1 : ℤ) (k : ℤ) m
  have hQ_int := padeHat_chudnovsky_eval_isInt hn_pos hb_pos (-1 : ℤ) (k : ℤ) m
  rcases hP_int with ⟨zP, hzP⟩
  rcases hQ_int with ⟨zQ_int, hzQ_int⟩
  have hα_eq : α = ((1 : ℤ) : ℚ) / (n : ℚ) := by simp [α]
  have hnegα_eq : -α = ((-1 : ℤ) : ℚ) / (n : ℚ) := by simp [α]; ring
  set L_int : ℤ := (q : ℤ) * zP - p * zQ_int
  have hL_q : (L_int : ℚ) = (Dm : ℚ) * (b : ℚ) ^ m *
      ((q : ℚ) * Polynomial.eval zQ (padeHat α m) -
        (p : ℚ) * Polynomial.eval zQ (padeHat (-α) m)) := by
    dsimp only [L_int, Dm, zQ]
    push_cast
    rw [← hzP, ← hzQ_int, ← hα_eq, ← hnegα_eq]
    push_cast
    ring
  have hL_ne : L_int ≠ 0 := by
    intro h0
    apply hnz_m
    have hq0 : (Dm : ℚ) * (b : ℚ) ^ m *
        ((q : ℚ) * Polynomial.eval zQ (padeHat α m) -
          (p : ℚ) * Polynomial.eval zQ (padeHat (-α) m)) = 0 := by
      rw [← hL_q, h0]; simp
    have hfac_ne : (Dm : ℚ) * (b : ℚ) ^ m ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hDm_pos.ne') (pow_ne_zero m (by exact_mod_cast hb_pos.ne'))
    have hdiff0 := (mul_eq_zero.mp hq0).resolve_left hfac_ne
    have hq_ne : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    field_simp [hq_ne]
    linarith
  have hL_ge1 : (1 : ℝ) ≤ |(L_int : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |L_int| := Int.one_le_abs hL_ne
    exact_mod_cast h1
  -- Rewrite `(L_int : ℝ)` via `padeHat_eq_choose_mul_padeP` and `padeHat_neg_eq_choose_mul_padeQ`!
  set zR : ℝ := (k : ℝ) / (b : ℝ)
  have hzR0 : 0 < zR := div_pos hk_rpos hb_rpos
  have hzR1 : zR ≤ 1 / 2 := by
    dsimp only [zR]
    rw [div_le_div_iff₀ hb_rpos (by norm_num)]
    have : 2 * (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hkb
    linarith
  have h1mz_pos : 0 < 1 - zR := by linarith
  have hP_cast : ((Polynomial.eval zQ (padeHat α m) : ℚ) : ℝ) =
      ((2 * m).choose m : ℝ) * ((padeP α m).map (Rat.castHom ℝ)).eval zR := by
    rw [padeHat_eq_choose_mul_padeP α m, Polynomial.eval_mul, Polynomial.eval_C]
    push_cast
    congr 1
    have hhom := Polynomial.hom_eval₂ (padeP α m) (RingHom.id ℚ) (Rat.castHom ℝ) zQ
    change (Rat.castHom ℝ) (Polynomial.eval₂ (RingHom.id ℚ) zQ (padeP α m)) = _
    rw [hhom, ← Polynomial.eval_map]
    simp [zQ, zR]
  have hQ_cast : ((Polynomial.eval zQ (padeHat (-α) m) : ℚ) : ℝ) =
      ((2 * m).choose m : ℝ) * ((padeQ α m).map (Rat.castHom ℝ)).eval zR := by
    rw [padeHat_neg_eq_choose_mul_padeQ α m, Polynomial.eval_mul, Polynomial.eval_C]
    push_cast
    congr 1
    have hhom := Polynomial.hom_eval₂ (padeQ α m) (RingHom.id ℚ) (Rat.castHom ℝ) zQ
    change (Rat.castHom ℝ) (Polynomial.eval₂ (RingHom.id ℚ) zQ (padeQ α m)) = _
    rw [hhom, ← Polynomial.eval_map]
    simp [zQ, zR]
  set Pval : ℝ := ((padeP α m).map (Rat.castHom ℝ)).eval zR
  set Qval : ℝ := ((padeQ α m).map (Rat.castHom ℝ)).eval zR
  set θ : ℝ := (1 - zR) ^ ((1 : ℝ) / (n : ℝ))
  have hαR : (α : ℝ) = (1 : ℝ) / (n : ℝ) := by simp [α]
  -- Triangle inequality: `1 ≤ Dm * b^m * C(2m,m) * (q * |Pval - θ * Qval| + |Qval| * |q*θ - p|)`!
  have hL_real : (L_int : ℝ) = (Dm : ℝ) * (b : ℝ) ^ m * ((2 * m).choose m : ℝ) *
      ((q : ℝ) * (Pval - θ * Qval) + Qval * ((q : ℝ) * θ - (p : ℝ))) := by
    have hcast : ((L_int : ℚ) : ℝ) = (L_int : ℝ) := by simp
    rw [← hcast, hL_q]
    push_cast
    rw [hP_cast, hQ_cast]
    dsimp only [Pval, Qval]
    ring
  have herr := pade_approx_error_all_deg hα0 hα1 hzR0 hzR1 m
  rw [hαR] at herr
  have hQ_nn : 0 ≤ Qval := le_trans (by positivity) (padeQ_real_bounds hα0 hα1 hzR0.le hzR1 m).1
  have hQ_le1 : Qval ≤ 1 := padeQ_real_le_one hα0 hα1 hzR0.le hzR1 m
  have hDm_le : (Dm : ℝ) ≤ Δ ^ m := chudnovsky_scale_le_base_pow (by omega) m
  have hch_le : ((2 * m).choose m : ℝ) ≤ (4 : ℝ) ^ m := choose_two_mul_le_four_pow m
  -- Term 1 bound: `Dm * b^m * C(2m,m) * q * (Pval - θ * Qval) < 1 / 2`!
  have hT1_lt : (Dm : ℝ) * (b : ℝ) ^ m * ((2 * m).choose m : ℝ) *
      ((q : ℝ) * (Pval - θ * Qval)) < 1 / 2 := by
    have hkap := padeKappa_le hα0 hα1 m
    have hkap_r : (padeKappa α m : ℝ) ≤ (1 / (n : ℝ)) / (12 : ℝ) ^ m := by
      have : (padeKappa α m : ℝ) ≤ (α : ℝ) / (12 : ℝ) ^ m := by exact_mod_cast hkap
      rwa [hαR] at this
    have hbk_ne : (b : ℝ) - (k : ℝ) ≠ 0 := by
      have h2k : 2 * (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hkb
      linarith
    have hz_div : zR / (1 - zR) = (k : ℝ) / ((b : ℝ) - (k : ℝ)) := by
      dsimp only [zR]
      field_simp [hb_rpos.ne', hbk_ne]
    have hz_div_le1 : zR / (1 - zR) ≤ 1 := by
      rw [div_le_one h1mz_pos]; linarith
    have herr_step : Pval - θ * Qval ≤
        (1 / (n : ℝ)) * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m) * (zR / (1 - zR)) ^ (2 * m + 1) := by
      have h1 : Pval - θ * Qval ≤
          ((2 * (m : ℝ) + 1) * (padeKappa α m : ℝ) * zR ^ (2 * m + 1)) / (1 - zR) ^ (2 * m + 1) :=
        herr.2
      have h2 : (2 * (m : ℝ) + 1) * (padeKappa α m : ℝ) ≤
          (1 / (n : ℝ)) * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m) := by
        have hpos : (0 : ℝ) ≤ 2 * (m : ℝ) + 1 := by positivity
        have := mul_le_mul_of_nonneg_left hkap_r hpos
        linarith [show (2 * (m : ℝ) + 1) * ((1 / (n : ℝ)) / (12 : ℝ) ^ m) =
          (1 / (n : ℝ)) * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m) by ring]
      rw [div_pow]
      calc Pval - θ * Qval
          ≤ ((2 * (m : ℝ) + 1) * (padeKappa α m : ℝ)) * (zR ^ (2 * m + 1) / (1 - zR) ^ (2 * m + 1)) := by
            linarith [show ((2 * (m : ℝ) + 1) * (padeKappa α m : ℝ) * zR ^ (2 * m + 1)) / (1 - zR) ^ (2 * m + 1) =
              ((2 * (m : ℝ) + 1) * (padeKappa α m : ℝ)) * (zR ^ (2 * m + 1) / (1 - zR) ^ (2 * m + 1)) by ring]
        _ ≤ ((1 / (n : ℝ)) * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m)) * (zR ^ (2 * m + 1) / (1 - zR) ^ (2 * m + 1)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
    have hA_inv : Δ * (b : ℝ) * (zR / (1 - zR)) ^ 2 / 2 = A⁻¹ := by
      dsimp only [A]
      rw [hz_div, inv_div]
      field_simp [hΔ_pos.ne', hb_rpos.ne', hk_rpos.ne', hbk_ne]
    have hT1_le : (Dm : ℝ) * (b : ℝ) ^ m * ((2 * m).choose m : ℝ) *
        ((q : ℝ) * (Pval - θ * Qval)) ≤ (3 * (q : ℝ) / (n : ℝ)) * A⁻¹ ^ m := by
      have h32 := two_mul_add_one_le_three_mul_three_halves_pow m
      have hcomb : ((2 * m).choose m : ℝ) * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m) ≤ 3 / (2 : ℝ) ^ m := by
        have h1 : ((2 * m).choose m : ℝ) * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m) ≤
            (4 : ℝ) ^ m * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_right hch_le (by positivity)
        have h2 : (4 : ℝ) ^ m * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m) = (2 * (m : ℝ) + 1) / (3 : ℝ) ^ m := by
          have h12 : (12 : ℝ) ^ m = (4 : ℝ) ^ m * (3 : ℝ) ^ m := by rw [← mul_pow]; norm_num
          rw [h12]
          field_simp [show (4 : ℝ) ^ m ≠ 0 by positivity, show (3 : ℝ) ^ m ≠ 0 by positivity]
        linarith
      have hpow_z : (zR / (1 - zR)) ^ (2 * m + 1) ≤ ((zR / (1 - zR)) ^ 2) ^ m := by
        rw [pow_succ, ← pow_mul]
        exact mul_le_of_le_one_right (by positivity) hz_div_le1
      have hprod_bound : (Dm : ℝ) * (b : ℝ) ^ m * ((2 * m).choose m : ℝ) *
          ((q : ℝ) * (Pval - θ * Qval)) ≤
          Δ ^ m * (b : ℝ) ^ m * (3 / (2 : ℝ) ^ m) * ((q : ℝ) * (1 / (n : ℝ)) * ((zR / (1 - zR)) ^ 2) ^ m) := by
        have h1 : (Dm : ℝ) * (b : ℝ) ^ m * ((2 * m).choose m : ℝ) * ((q : ℝ) * (Pval - θ * Qval)) ≤
            Δ ^ m * (b : ℝ) ^ m * (((2 * m).choose m : ℝ) * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m)) *
              ((q : ℝ) * (1 / (n : ℝ)) * (zR / (1 - zR)) ^ (2 * m + 1)) := by
          have hDm_b : (Dm : ℝ) * (b : ℝ) ^ m ≤ Δ ^ m * (b : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hDm_le (by positivity)
          have hqP : (q : ℝ) * (Pval - θ * Qval) ≤
              (q : ℝ) * ((1 / (n : ℝ)) * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m) * (zR / (1 - zR)) ^ (2 * m + 1)) :=
            mul_le_mul_of_nonneg_left herr_step hq_rpos.le
          have hstep := mul_le_mul hDm_b (mul_le_mul_of_nonneg_left hqP (by positivity : (0 : ℝ) ≤ ((2 * m).choose m : ℝ)))
            (by have := herr.1; positivity) (by positivity)
          linarith [hstep, show Δ ^ m * (b : ℝ) ^ m *
            (((2 * m).choose m : ℝ) * ((q : ℝ) * ((1 / (n : ℝ)) * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m) *
              (zR / (1 - zR)) ^ (2 * m + 1)))) =
            Δ ^ m * (b : ℝ) ^ m * (((2 * m).choose m : ℝ) * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m)) *
              ((q : ℝ) * (1 / (n : ℝ)) * (zR / (1 - zR)) ^ (2 * m + 1)) by ring]
        refine le_trans h1 ?_
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ Δ ^ m * (b : ℝ) ^ m))
          (mul_le_mul_of_nonneg_left hpow_z (by positivity : (0 : ℝ) ≤ (q : ℝ) * (1 / (n : ℝ))))
          (by positivity) (by positivity)
        exact h2
      refine le_trans hprod_bound ?_
      have heq_rhs : Δ ^ m * (b : ℝ) ^ m * (3 / (2 : ℝ) ^ m) *
          ((q : ℝ) * (1 / (n : ℝ)) * ((zR / (1 - zR)) ^ 2) ^ m) =
          (3 * (q : ℝ) / (n : ℝ)) * A⁻¹ ^ m := by
        rw [← hA_inv]
        simp only [div_pow, mul_pow]
        ring
      rw [heq_rhs]
    refine lt_of_le_of_lt hT1_le ?_
    have hAm : A ^ r ≤ A ^ m := pow_le_pow_right₀ hA_gt1.le hrm
    have h6q_Am : 6 * (q : ℝ) < A ^ m := lt_of_lt_of_le h6q_lt_Ar hAm
    have hAm_pos : 0 < A ^ m := pow_pos (by linarith) m
    have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h3qn : 3 * (q : ℝ) / (n : ℝ) ≤ 3 * (q : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hn2_r
    rw [inv_pow]
    calc (3 * (q : ℝ) / (n : ℝ)) * (A ^ m)⁻¹
        ≤ (3 * (q : ℝ) / 2) * (A ^ m)⁻¹ := mul_le_mul_of_nonneg_right h3qn (by positivity)
      _ < (A ^ m / 4) * (A ^ m)⁻¹ := by
          apply mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hAm_pos)
      _ = 1 / 4 := by field_simp [hAm_pos.ne']
      _ < 1 / 2 := by norm_num
  -- Therefore Term 2 ≥ 1 / 2, giving `B^m * |q*θ - p| ≥ 1/2`!
  have hT2_ge : 1 / 2 ≤ (Dm : ℝ) * (b : ℝ) ^ m * ((2 * m).choose m : ℝ) *
      (Qval * |(q : ℝ) * θ - (p : ℝ)|) := by
    have habs_le : |(L_int : ℝ)| ≤
        (Dm : ℝ) * (b : ℝ) ^ m * ((2 * m).choose m : ℝ) * ((q : ℝ) * (Pval - θ * Qval)) +
        (Dm : ℝ) * (b : ℝ) ^ m * ((2 * m).choose m : ℝ) * (Qval * |(q : ℝ) * θ - (p : ℝ)|) := by
      rw [hL_real, abs_mul]
      have hfac_nn : 0 ≤ (Dm : ℝ) * (b : ℝ) ^ m * ((2 * m).choose m : ℝ) := by positivity
      rw [abs_of_nonneg hfac_nn]
      have htri : |(q : ℝ) * (Pval - θ * Qval) + Qval * ((q : ℝ) * θ - (p : ℝ))| ≤
          (q : ℝ) * (Pval - θ * Qval) + Qval * |(q : ℝ) * θ - (p : ℝ)| := by
        calc |(q : ℝ) * (Pval - θ * Qval) + Qval * ((q : ℝ) * θ - (p : ℝ))|
            ≤ |(q : ℝ) * (Pval - θ * Qval)| + |Qval * ((q : ℝ) * θ - (p : ℝ))| := abs_add_le _ _
          _ = (q : ℝ) * (Pval - θ * Qval) + Qval * |(q : ℝ) * θ - (p : ℝ)| := by
              rw [abs_of_pos (mul_pos hq_rpos herr.1), abs_mul, abs_of_nonneg hQ_nn]
      nlinarith [mul_le_mul_of_nonneg_left htri hfac_nn]
    linarith
  have hBm_ge : 1 / 2 ≤ B ^ m * |(q : ℝ) * θ - (p : ℝ)| := by
    have hcoeff_le : (Dm : ℝ) * (b : ℝ) ^ m * ((2 * m).choose m : ℝ) * Qval ≤ B ^ m := by
      have h1 : (Dm : ℝ) * (b : ℝ) ^ m * ((2 * m).choose m : ℝ) ≤ B ^ m := by
        dsimp only [B]
        rw [mul_pow, mul_pow]
        calc (Dm : ℝ) * (b : ℝ) ^ m * ((2 * m).choose m : ℝ)
            ≤ Δ ^ m * (b : ℝ) ^ m * (4 : ℝ) ^ m := by
              exact mul_le_mul (mul_le_mul_of_nonneg_right hDm_le (by positivity)) hch_le
                (by positivity) (by positivity)
          _ = (4 : ℝ) ^ m * Δ ^ m * (b : ℝ) ^ m := by ring
      exact le_trans (mul_le_of_le_one_right (by positivity) hQ_le1) h1
    have := mul_le_mul_of_nonneg_right hcoeff_le (abs_nonneg ((q : ℝ) * θ - (p : ℝ)))
    linarith [hT2_ge, show (Dm : ℝ) * (b : ℝ) ^ m * ((2 * m).choose m : ℝ) *
      (Qval * |(q : ℝ) * θ - (p : ℝ)|) =
      (Dm : ℝ) * (b : ℝ) ^ m * ((2 * m).choose m : ℝ) * Qval * |(q : ℝ) * θ - (p : ℝ)| by ring]
  -- Bound `B^m ≤ B^(r+1) ≤ B^2 * (6 * q)^μ`!
  have hBm_le : B ^ m ≤ B ^ 2 * (6 : ℝ) ^ μ * (q : ℝ) ^ μ := by
    have h1 : B ^ m ≤ B ^ (r + 1) := pow_le_pow_right₀ hB_ge1.le hmr1
    have hB_pos : 0 < B := by linarith
    have hm_rpow : B ^ (r + 1) = B ^ ((r : ℝ) + 1) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    have hexp_le : (r : ℝ) + 1 ≤ 2 + Real.log (6 * (q : ℝ)) / Real.log A := by linarith
    have h2 : B ^ ((r : ℝ) + 1) ≤ B ^ (2 + Real.log (6 * (q : ℝ)) / Real.log A) :=
      Real.rpow_le_rpow_of_exponent_le hB_ge1.le hexp_le
    have h3 : B ^ (2 + Real.log (6 * (q : ℝ)) / Real.log A) = B ^ 2 * (6 * (q : ℝ)) ^ μ := by
      rw [Real.rpow_add hB_pos, Real.rpow_two]
      congr 1
      rw [Real.rpow_def_of_pos hB_pos, Real.rpow_def_of_pos (by positivity)]
      congr 1
      dsimp only [μ]; ring
    rw [Real.mul_rpow (by norm_num) hq_rpos.le] at h3
    linarith [h1, h2, h3, show B ^ 2 * ((6 : ℝ) ^ μ * (q : ℝ) ^ μ) = B ^ 2 * (6 : ℝ) ^ μ * (q : ℝ) ^ μ by ring]
  -- Conclude `1 / (2 * B^2 * 6^μ) * q^(-μ) ≤ |q*θ - p|`!
  have hfinal_mul : 1 / 2 ≤ (B ^ 2 * (6 : ℝ) ^ μ * (q : ℝ) ^ μ) * |(q : ℝ) * θ - (p : ℝ)| :=
    le_trans hBm_ge (mul_le_mul_of_nonneg_right hBm_le (abs_nonneg _))
  have hden_pos : 0 < 2 * B ^ 2 * (6 : ℝ) ^ μ * (q : ℝ) ^ μ := by positivity
  rw [Real.rpow_neg hq_rpos.le]
  calc 1 / (2 * B ^ 2 * (6 : ℝ) ^ μ) * ((q : ℝ) ^ μ)⁻¹
      = (1 / 2) / (B ^ 2 * (6 : ℝ) ^ μ * (q : ℝ) ^ μ) := by
        field_simp [show (0 : ℝ) < B ^ 2 by positivity, show (0 : ℝ) < (6 : ℝ) ^ μ by positivity,
          show (0 : ℝ) < (q : ℝ) ^ μ by positivity]
    _ ≤ |(q : ℝ) * θ - (p : ℝ)| := (div_le_iff₀ (by positivity)).mpr (by linarith)

/-! ## 제3부: 무-Baker 유효 다항식 Thue–Siegel 경계 & $C_{5, d}(\mathbb{Q})$ 균형점 높이 상계 -/

/-- **정리 104.3 (`effective_zeroBaker_polynomial_thue_bound`)**:
$n \ge 3$, $1 \le k$, $2 k \le b$, $A > 1$, $\mu = \frac{\log B}{\log A} < n - 1$이면,
Thue 방정식 $b x^n - (b - k) y^n = m$ ($x, y \ge 1$, $m \ne 0$)의 모든 정수해가
**Baker 로그 없이** 유효 다항식 상계
$$(y : \mathbb{R})^{n - 1 - \mu} \;\le\; 2 B^2 \cdot 6^\mu \cdot \frac{|(m : \mathbb{R})|}{(b : \mathbb{R}) - (k : \mathbb{R})}$$
를 만족한다! -/
theorem effective_zeroBaker_polynomial_thue_bound
    {n b k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkb : 2 * k ≤ b)
    (hA_gt1 : 1 < (2 * ((b : ℝ) - (k : ℝ)) ^ 2) / (chudnovskyBase n * (b : ℝ) * (k : ℝ) ^ 2))
    {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) {m : ℤ}
    (hth : (b : ℤ) * (x : ℤ) ^ n - ((b : ℤ) - (k : ℤ)) * (y : ℤ) ^ n = m) :
    let Δ : ℝ := chudnovskyBase n
    let A : ℝ := (2 * ((b : ℝ) - (k : ℝ)) ^ 2) / (Δ * (b : ℝ) * (k : ℝ) ^ 2)
    let B : ℝ := 4 * Δ * (b : ℝ)
    let μ : ℝ := Real.log B / Real.log A
    (y : ℝ) ^ ((n : ℝ) - 1 - μ) ≤ 2 * B ^ 2 * (6 : ℝ) ^ μ * (|(m : ℝ)| / ((b : ℝ) - (k : ℝ))) := by
  intro Δ A B μ
  have hn2 : 2 ≤ n := by omega
  have hb_rpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hbk_pos : (0 : ℝ) < (b : ℝ) - (k : ℝ) := by
    have : 2 * (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hkb
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hy_rpos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hx_rpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  set z : ℝ := (k : ℝ) / (b : ℝ)
  set θ : ℝ := (1 - z) ^ ((1 : ℝ) / (n : ℝ))
  have h1mz_pos : 0 < 1 - z := by
    dsimp only [z]; rw [sub_pos, div_lt_one hb_rpos]
    have : 2 * (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hkb
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h1mz_le1 : 1 - z ≤ 1 := by dsimp only [z]; linarith [div_nonneg (Nat.cast_nonneg k) hb_rpos.le]
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos h1mz_pos _
  have hθn : θ ^ n = 1 - z := by
    dsimp only [θ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1mz_pos.le, one_div_mul_cancel (by exact_mod_cast (by omega : n ≠ 0)),
      Real.rpow_one]
  -- Exact telescoping factorization `x^n - (θ y)^n = (x - θ y) * ∑_{j<n} x^j (θ y)^{n-1-j}`!
  have hgeom : (x : ℝ) ^ n - (θ * (y : ℝ)) ^ n =
      ((x : ℝ) - θ * (y : ℝ)) * ∑ j ∈ Finset.range n, (x : ℝ) ^ j * (θ * (y : ℝ)) ^ (n - 1 - j) := by
    have h := geom_sum₂_mul (x : ℝ) (θ * (y : ℝ)) n
    have hrew : ∑ j ∈ Finset.range n, (x : ℝ) ^ j * (θ * (y : ℝ)) ^ (n - 1 - j) =
        ∑ j ∈ Finset.range n, (x : ℝ) ^ j * (θ * (y : ℝ)) ^ (n - 1 - j) := rfl
    linarith [h]
  have hsum_ge : ((b : ℝ) - (k : ℝ)) / (b : ℝ) * (y : ℝ) ^ (n - 1) ≤
      ∑ j ∈ Finset.range n, (x : ℝ) ^ j * (θ * (y : ℝ)) ^ (n - 1 - j) := by
    have h0_mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hterm0 : (θ * (y : ℝ)) ^ (n - 1) ≤
        ∑ j ∈ Finset.range n, (x : ℝ) ^ j * (θ * (y : ℝ)) ^ (n - 1 - j) := by
      have h1 := Finset.single_le_sum (f := fun j => (x : ℝ) ^ j * (θ * (y : ℝ)) ^ (n - 1 - j))
        (fun j _ => by positivity) h0_mem
      simpa using h1
    have hθ_ge : 1 - z ≤ θ ^ (n - 1) := by
      dsimp only [θ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1mz_pos.le]
      have hexp : (1 : ℝ) / (n : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ 1 := by
        have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        rw [one_div_mul_eq_div, div_le_one (by exact_mod_cast (by omega : 0 < n))]
        exact this
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h1mz_pos h1mz_le1 hexp
    have h1mz_eq : 1 - z = ((b : ℝ) - (k : ℝ)) / (b : ℝ) := by
      dsimp only [z]; field_simp [hb_rpos.ne']
    rw [mul_pow] at hterm0
    rw [← h1mz_eq]
    exact le_trans (mul_le_mul_of_nonneg_right hθ_ge (by positivity)) hterm0
  have hdiff_eq : (x : ℝ) ^ n - (θ * (y : ℝ)) ^ n = (m : ℝ) / (b : ℝ) := by
    rw [mul_pow, hθn]
    have hth_r : (b : ℝ) * (x : ℝ) ^ n - ((b : ℝ) - (k : ℝ)) * (y : ℝ) ^ n = (m : ℝ) := by
      exact_mod_cast hth
    dsimp only [z]
    field_simp [hb_rpos.ne']
    linarith
  have hupper : |(y : ℝ) * θ - (x : ℝ)| ≤ |(m : ℝ)| / (((b : ℝ) - (k : ℝ)) * (y : ℝ) ^ (n - 1)) := by
    have habs_eq : |(x : ℝ) - θ * (y : ℝ)| *
        (∑ j ∈ Finset.range n, (x : ℝ) ^ j * (θ * (y : ℝ)) ^ (n - 1 - j)) =
        |(m : ℝ)| / (b : ℝ) := by
      have hsum_pos : 0 < ∑ j ∈ Finset.range n, (x : ℝ) ^ j * (θ * (y : ℝ)) ^ (n - 1 - j) :=
        lt_of_lt_of_le (by positivity) hsum_ge
      calc |(x : ℝ) - θ * (y : ℝ)| * (∑ j ∈ Finset.range n, (x : ℝ) ^ j * (θ * (y : ℝ)) ^ (n - 1 - j))
          = |((x : ℝ) - θ * (y : ℝ)) * ∑ j ∈ Finset.range n, (x : ℝ) ^ j * (θ * (y : ℝ)) ^ (n - 1 - j)| := by
            rw [abs_mul, abs_of_pos hsum_pos]
        _ = |(x : ℝ) ^ n - (θ * (y : ℝ)) ^ n| := by rw [← hgeom]
        _ = |(m : ℝ) / (b : ℝ)| := by rw [hdiff_eq]
        _ = |(m : ℝ)| / (b : ℝ) := by rw [abs_div, abs_of_pos hb_rpos]
    have hle1 : |(x : ℝ) - θ * (y : ℝ)| * (((b : ℝ) - (k : ℝ)) / (b : ℝ) * (y : ℝ) ^ (n - 1)) ≤
        |(m : ℝ)| / (b : ℝ) := by
      rw [← habs_eq]
      exact mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
    have hsym : |(y : ℝ) * θ - (x : ℝ)| = |(x : ℝ) - θ * (y : ℝ)| := by
      rw [← abs_neg]; congr 1; ring
    rw [hsym, le_div_iff₀ (by positivity)]
    have hmul_b := mul_le_mul_of_nonneg_right hle1 hb_rpos.le
    have hL : |(x : ℝ) - θ * (y : ℝ)| * (((b : ℝ) - (k : ℝ)) / (b : ℝ) * (y : ℝ) ^ (n - 1)) * (b : ℝ) =
        |(x : ℝ) - θ * (y : ℝ)| * (((b : ℝ) - (k : ℝ)) * (y : ℝ) ^ (n - 1)) := by
      field_simp [hb_rpos.ne']
    have hR : |(m : ℝ)| / (b : ℝ) * (b : ℝ) = |(m : ℝ)| := div_mul_cancel₀ _ hb_rpos.ne'
    linarith
  have hlower := effective_gauss_baker_chudnovsky_irrationality_measure hn2 hk hkb hA_gt1 (x : ℤ) hy
  have hcomb : 1 / (2 * B ^ 2 * (6 : ℝ) ^ μ) * (y : ℝ) ^ (-μ) ≤
      |(m : ℝ)| / (((b : ℝ) - (k : ℝ)) * (y : ℝ) ^ (n - 1)) := by
    exact le_trans (by simpa [z, θ] using hlower) hupper
  have hB_pos : 0 < B := by
    dsimp only [B]; exact mul_pos (mul_pos (by norm_num) (chudnovskyBase_pos (by omega))) hb_rpos
  have hC_pos : 0 < 2 * B ^ 2 * (6 : ℝ) ^ μ := by positivity
  -- Multiply by `(2 * B^2 * 6^μ) * y^(n - 1)`!
  have hpow_combine : (y : ℝ) ^ ((n : ℝ) - 1 - μ) = (y : ℝ) ^ (-μ) * (y : ℝ) ^ (n - 1) := by
    rw [← Real.rpow_natCast (y : ℝ) (n - 1), ← Real.rpow_add hy_rpos]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  rw [hpow_combine]
  have h1 := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ (2 * B ^ 2 * (6 : ℝ) ^ μ) * (y : ℝ) ^ (n - 1) by positivity)
  have hL : (2 * B ^ 2 * (6 : ℝ) ^ μ) * (y : ℝ) ^ (n - 1) *
      (1 / (2 * B ^ 2 * (6 : ℝ) ^ μ) * (y : ℝ) ^ (-μ)) = (y : ℝ) ^ (-μ) * (y : ℝ) ^ (n - 1) := by
    field_simp [hC_pos.ne']
  have hR : (2 * B ^ 2 * (6 : ℝ) ^ μ) * (y : ℝ) ^ (n - 1) *
      (|(m : ℝ)| / (((b : ℝ) - (k : ℝ)) * (y : ℝ) ^ (n - 1))) =
      2 * B ^ 2 * (6 : ℝ) ^ μ * (|(m : ℝ)| / ((b : ℝ) - (k : ℝ))) := by
    field_simp [hbk_pos.ne', (show (y : ℝ) ^ (n - 1) ≠ 0 by positivity)]
  linarith

/-- **정리 104.4 (`effective_zeroBaker_genusTwo_balanced_point_bound`)**:
종수-2 CM 5차 곡선 $C_{5, d} : u^2 + 4 d t^5 = 1$에서 $4 d = M^5 - K$
($1 \le K$, $2 K \le M^5$, $2 (M^5 - K)^2 > 5^{5/4} M^5 K^2$)인 무한 2-매개변수 가족 위에서,
**모든 양수 유리점 $P = (u, t) \in C_{5, d}(\mathbb{Q})$** ($t = N_t / D_t > 0$)는
**Baker 로그 없이** Chudnovsky 기저 $\Delta_5 = 5^{5/4}$로 제어되는 유효 하계
$$\frac{1}{2 B_5^2 \cdot 6^{\mu_5}} \cdot (M \cdot t.\mathrm{num}.\mathrm{natAbs})^{-\mu_5}
  \;\le\; (t.\mathrm{den} : \mathbb{R}) \cdot (u : \mathbb{R})^2$$
를 무조건 만족한다! -/
theorem effective_zeroBaker_genusTwo_balanced_point_bound
    {d M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hKM : 2 * K ≤ M ^ 5)
    (hd_eq : 4 * d + K = M ^ 5)
    (hA_gt1 : 1 < (2 * ((M ^ 5 : ℝ) - (K : ℝ)) ^ 2) /
      ((5 : ℝ) ^ ((5 : ℝ) / 4) * (M ^ 5 : ℝ) * (K : ℝ) ^ 2))
    {u t : ℚ} (ht : 0 < t) (hcurve : u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1) :
    let Δ₅ : ℝ := (5 : ℝ) ^ ((5 : ℝ) / 4)
    let A₅ : ℝ := (2 * ((M ^ 5 : ℝ) - (K : ℝ)) ^ 2) / (Δ₅ * (M ^ 5 : ℝ) * (K : ℝ) ^ 2)
    let B₅ : ℝ := 4 * Δ₅ * (M ^ 5 : ℝ)
    let μ₅ : ℝ := Real.log B₅ / Real.log A₅
    1 / (2 * B₅ ^ 2 * (6 : ℝ) ^ μ₅) * ((M * t.num.natAbs : ℕ) : ℝ) ^ (-μ₅) ≤
      (t.den : ℝ) * (u : ℝ) ^ 2 := by
  intro Δ₅ A₅ B₅ μ₅
  have hΔ5 : chudnovskyBase 5 = Δ₅ := by
    rw [chudnovskyBase_prime (by norm_num : Nat.Prime 5)]
    dsimp only [Δ₅]; norm_num
  have hM5_cast : ((M ^ 5 : ℕ) : ℝ) = (M ^ 5 : ℝ) := by rw [Nat.cast_pow]
  have hA_cast : 1 < (2 * (((M ^ 5 : ℕ) : ℝ) - (K : ℝ)) ^ 2) /
      (chudnovskyBase 5 * ((M ^ 5 : ℕ) : ℝ) * (K : ℝ) ^ 2) := by
    rw [hΔ5, hM5_cast]; exact hA_gt1
  set Nt : ℕ := t.num.natAbs
  set Dt : ℕ := t.den
  have hNt_pos : 1 ≤ Nt := by
    have : 0 < t.num := Rat.num_pos.mpr ht
    omega
  have hMNt_pos : 1 ≤ M * Nt := Nat.mul_pos (by omega) (by omega)
  have hlower := effective_gauss_baker_chudnovsky_irrationality_measure (n := 5) (b := M ^ 5) (k := K)
    (by norm_num) hK hKM hA_cast (Dt : ℤ) hMNt_pos
  rw [hΔ5, hM5_cast] at hlower
  -- Upper bound `|(M*Nt) * (1 - K/M^5)^(1/5) - Dt| ≤ Dt * u^2` from `u^2 + 4 d (Nt/Dt)^5 = 1`!
  set θ : ℝ := (1 - (K : ℝ) / (M ^ 5 : ℝ)) ^ ((1 : ℝ) / (5 : ℝ))
  have hM5_pos : (0 : ℝ) < (M ^ 5 : ℝ) := by positivity
  have h1mz_pos : 0 < 1 - (K : ℝ) / (M ^ 5 : ℝ) := by
    rw [sub_pos, div_lt_one hM5_pos]
    have : 2 * (K : ℝ) ≤ (M ^ 5 : ℝ) := by rw [← hM5_cast]; exact_mod_cast hKM
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos h1mz_pos _
  have hθ5 : θ ^ 5 = 4 * (d : ℝ) / (M ^ 5 : ℝ) := by
    dsimp only [θ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1mz_pos.le]
    norm_num
    have hd_r : 4 * (d : ℝ) + (K : ℝ) = (M ^ 5 : ℝ) := by
      rw [← hM5_cast]; exact_mod_cast hd_eq
    field_simp [hM5_pos.ne']
    linarith
  have hDt_pos : (0 : ℝ) < (Dt : ℝ) := by exact_mod_cast t.den_pos
  have hNt_eq : (Nt : ℝ) = (t.num : ℝ) := by
    have : (Nt : ℤ) = t.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr ht).le
    exact_mod_cast this
  have ht_r : (t : ℝ) = (Nt : ℝ) / (Dt : ℝ) := by
    have hq : t = (t.num : ℚ) / (t.den : ℚ) := (Rat.num_div_den t).symm
    calc (t : ℝ) = ((t.num : ℚ) / (t.den : ℚ) : ℚ) := by rw [← hq]
      _ = (t.num : ℝ) / (Dt : ℝ) := by push_cast; rfl
      _ = (Nt : ℝ) / (Dt : ℝ) := by rw [hNt_eq]
  have hcurve_r : (u : ℝ) ^ 2 + 4 * (d : ℝ) * (t : ℝ) ^ 5 = 1 := by exact_mod_cast hcurve
  have hdiff5 : (Dt : ℝ) ^ 5 - (θ * ((M * Nt : ℕ) : ℝ)) ^ 5 = (Dt : ℝ) ^ 5 * (u : ℝ) ^ 2 := by
    rw [mul_pow, hθ5, Nat.cast_mul, mul_pow]
    rw [ht_r, div_pow] at hcurve_r
    have h1 := congrArg (fun x => x * (Dt : ℝ) ^ 5) hcurve_r
    field_simp [hM5_pos.ne', hDt_pos.ne'] at h1 ⊢
    linarith
  have hfact5 : (Dt : ℝ) ^ 5 - (θ * ((M * Nt : ℕ) : ℝ)) ^ 5 =
      ((Dt : ℝ) - θ * ((M * Nt : ℕ) : ℝ)) *
        ((Dt : ℝ) ^ 4 + (Dt : ℝ) ^ 3 * (θ * ((M * Nt : ℕ) : ℝ)) +
          (Dt : ℝ) ^ 2 * (θ * ((M * Nt : ℕ) : ℝ)) ^ 2 +
          (Dt : ℝ) * (θ * ((M * Nt : ℕ) : ℝ)) ^ 3 +
          (θ * ((M * Nt : ℕ) : ℝ)) ^ 4) := by ring
  have hsum5_ge : (Dt : ℝ) ^ 4 ≤
      (Dt : ℝ) ^ 4 + (Dt : ℝ) ^ 3 * (θ * ((M * Nt : ℕ) : ℝ)) +
        (Dt : ℝ) ^ 2 * (θ * ((M * Nt : ℕ) : ℝ)) ^ 2 +
        (Dt : ℝ) * (θ * ((M * Nt : ℕ) : ℝ)) ^ 3 +
        (θ * ((M * Nt : ℕ) : ℝ)) ^ 4 := by
    have hpos1 : 0 ≤ (Dt : ℝ) ^ 3 * (θ * ((M * Nt : ℕ) : ℝ)) := by positivity
    have hpos2 : 0 ≤ (Dt : ℝ) ^ 2 * (θ * ((M * Nt : ℕ) : ℝ)) ^ 2 := by positivity
    have hpos3 : 0 ≤ (Dt : ℝ) * (θ * ((M * Nt : ℕ) : ℝ)) ^ 3 := by positivity
    have hpos4 : 0 ≤ (θ * ((M * Nt : ℕ) : ℝ)) ^ 4 := by positivity
    linarith
  have hdiff_nn : 0 ≤ (Dt : ℝ) - θ * ((M * Nt : ℕ) : ℝ) := by
    have hsum_pos : 0 < (Dt : ℝ) ^ 4 + (Dt : ℝ) ^ 3 * (θ * ((M * Nt : ℕ) : ℝ)) +
        (Dt : ℝ) ^ 2 * (θ * ((M * Nt : ℕ) : ℝ)) ^ 2 +
        (Dt : ℝ) * (θ * ((M * Nt : ℕ) : ℝ)) ^ 3 +
        (θ * ((M * Nt : ℕ) : ℝ)) ^ 4 := lt_of_lt_of_le (by positivity) hsum5_ge
    have hprod_nn : 0 ≤ (Dt : ℝ) ^ 5 * (u : ℝ) ^ 2 := by positivity
    rw [← hdiff5, hfact5] at hprod_nn
    exact nonneg_of_mul_nonneg_left hprod_nn hsum_pos
  have hupper : |((M * Nt : ℕ) : ℝ) * θ - (Dt : ℝ)| ≤ (Dt : ℝ) * (u : ℝ) ^ 2 := by
    have habs : |((M * Nt : ℕ) : ℝ) * θ - (Dt : ℝ)| = (Dt : ℝ) - θ * ((M * Nt : ℕ) : ℝ) := by
      rw [← abs_neg]
      have : -(((M * Nt : ℕ) : ℝ) * θ - (Dt : ℝ)) = (Dt : ℝ) - θ * ((M * Nt : ℕ) : ℝ) := by ring
      rw [this, abs_of_nonneg hdiff_nn]
    rw [habs]
    have h1 : ((Dt : ℝ) - θ * ((M * Nt : ℕ) : ℝ)) * (Dt : ℝ) ^ 4 ≤ (Dt : ℝ) ^ 5 * (u : ℝ) ^ 2 := by
      rw [← hdiff5, hfact5]
      exact mul_le_mul_of_nonneg_left hsum5_ge hdiff_nn
    have hDt4_pos : (0 : ℝ) < (Dt : ℝ) ^ 4 := by positivity
    nlinarith [show (Dt : ℝ) ^ 5 * (u : ℝ) ^ 2 = ((Dt : ℝ) * (u : ℝ) ^ 2) * (Dt : ℝ) ^ 4 by ring]
  exact le_trans (by simpa [θ, Nat.cast_ofNat] using hlower) hupper

end AbcResearch.GaussChudnovskyEffectiveIrrationalityAndZeroBakerThueAbc
