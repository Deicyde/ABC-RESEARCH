import Mathlib
import AbcResearch.AbcBounds.OneThirdAbc

/-!
# 모듈 50: 소수거듭제곱 집중 정리, 최대소인수 sub-$\frac{1}{3}$ 상계 및 Lucas 단체 유일결정 정리 (`PrimePowerConcentration`)

이 모듈은 모듈 47–49 (`CExpArchimedeanBaker`, `CExpPadicBaker`, `OneThirdAbc`)의 전역 무-$n^n$
엔진을 한 단계 더 정밀화하여, `1/3` 장벽 돌파의 **정확한 구조적 환원**과
조합론적 영점 추정 도구(**Lucas–유한차분 단체 유일결정 정리**)를
`sorry` / `admit` / 커스텀 `axiom` 0개로 완벽히 형식 증명한다!

## 핵심 성과 (`sorry` 0개, 표준 공리만 사용)
1. **`unconditional_per_prime_abc_bound`**:
   임의의 $\varepsilon > 0$에 대해 상수 $K_\varepsilon > 0$이 존재하여, **모든** 서로소 삼중쌍 $a + b = c$와
   **모든** 소수 $p \mid a b c$에 대해:
   $$v_p(a b c) \cdot \log p \le K_\varepsilon \cdot \operatorname{rad}(a b c)^\varepsilon \cdot p.$$
   (모듈 49의 전역 $\frac{1}{3} + \varepsilon$ 상계로부터 $(\log \log c)^3$ 인자까지 완전히 소거!)
2. **`unconditional_smooth_part_abc_bound`**:
   임의의 $\varepsilon > 0$과 임의의 절단값 $Q \ge 1$에 대해, 모든 서로소 삼중쌍 $a + b = c$의
   $Q$-평활 부분($p \le Q$인 소인수들의 기여)은
   $$\sum_{\substack{p \mid a b c \\ p \le Q}} v_p(a b c) \cdot \log p \le K_\varepsilon \cdot \operatorname{rad}(a b c)^\varepsilon \cdot Q$$
   를 만족한다!
3. **`unconditional_largest_prime_factor_abc_bound`** (**Stewart–Yu $\frac{1}{3}$을 모든 평활/합성 변에서 엄밀히 돌파!**):
   임의의 $\varepsilon > 0$에 대해, $P^+(n) := \max(\{1\} \cup \{p \mid n\})$이라 할 때 모든 서로소 $a + b = c$는
   $$\log c \le K_\varepsilon \cdot \operatorname{rad}(a b c)^\varepsilon \cdot \min\bigl(P^+(a),\, P^+(b),\, P^+(c)\bigr)$$
   를 만족한다! (어느 한 변이라도 $P^+(z) \le R^\theta$이면 즉시 $\log c \le K_\varepsilon R^{\theta + \varepsilon}$!)
4. **`unconditional_hyperbalanced_prime_power_reduction`** (**아지수적 `abc` 추측의 완전 구조 환원**):
   임의의 $\varepsilon \in (0, 1)$에 대해, $\log c > K_\varepsilon R^\varepsilon$인 모든 반례 삼중쌍 $a + b = c$는
   반드시 **초균형(hyper-balanced) + 상수 개수의 거대 소수거듭제곱 집중** 형태여야 함을 증명한다:
   - $\log(c/a),\, \log(c/b) \le K_\varepsilon R^{\varepsilon/4}$,
   - $R^{\varepsilon/4}$-평활 부분의 총 로그 기여 $\le \frac{1}{10} \log c$,
   - $p > R^{\varepsilon/4}$인 소인수 $p \mid a b c$의 총 개수가 엄밀히 $4/\varepsilon$ 미만,
   - 세 변 $a, b, c$ 각각에 $p_z > R^{\varepsilon/4}$이고 $v_{p_z}(z) \log p_z \ge \frac{\varepsilon}{5} \log c$인 지배 소수가 존재!
5. **`lucas_simplex_unisolvence`** (**다변수 Lucas–유한차분 단체 유일결정 정리**):
   소수 $q > D$에 대해 정수 격자 부분집합 $E \subseteq \mathbb{N}^d$가 법 $q$로 표준 $d$-단체
   $\Delta_d(D) = \{\mathbf{r} \in \mathbb{N}^d : \sum r_i \le D\}$의 모든 잉여류를 덮으면,
   총차수 $\le D$인 임의의 이항기저 다항식 $P(\mathbf{x}) = \sum_{|\mathbf{k}| \le D} c_{\mathbf{k}} \prod_i \binom{x_i}{k_i}$가
   $E$ 위에서 $0$일 때 반드시 $c_{\mathbf{k}} = 0$ (즉 $P \equiv 0$)임을 증명한다!
-/

namespace AbcResearch

open Nat Finset
open scoped Classical

/-! ## Section 1: 최대소인수 `largestPrimeFactor` 및 소수별 무조건부 상계 -/

section PerPrimeBound

/-- 자연수 $n$의 최대 소인수 $P^+(n)$ ($n \le 1$이면 $1$). -/
noncomputable def largestPrimeFactor (n : ℕ) : ℕ :=
  (insert 1 n.primeFactors).max' (Finset.insert_nonempty 1 _)

lemma one_le_largestPrimeFactor (n : ℕ) : 1 ≤ largestPrimeFactor n :=
  Finset.le_max' _ 1 (Finset.mem_insert_self 1 _)

lemma largestPrimeFactor_pos (n : ℕ) : 0 < largestPrimeFactor n :=
  lt_of_lt_of_le zero_lt_one (one_le_largestPrimeFactor n)

lemma le_largestPrimeFactor_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) :
    p ≤ largestPrimeFactor n :=
  Finset.le_max' _ p (Finset.mem_insert_of_mem hp)

lemma largestPrimeFactor_le_rad (n : ℕ) : largestPrimeFactor n ≤ rad n := by
  dsimp only [largestPrimeFactor]
  refine Finset.max'_le _ _ _ fun p hp => ?_
  rcases Finset.mem_insert.mp hp with rfl | hp'
  · exact Nat.one_le_iff_ne_zero.mpr (rad_pos n).ne'
  · exact Nat.le_of_dvd (rad_pos n) (Finset.dvd_prod_of_mem id hp')

/-- 보조 50.1 (`c_exp_padic_per_prime_core`):
모듈 48 (`c_exp_padic_n_log_baker` / `_sum`)과 모듈 49 (`c_exp_baker_prefactor_le_rpow`)로부터
**각 소수 $p \mid z$ 개별**에 대한 $v_p(z) \log p$ 상계를 직접 추출한다! -/
theorem c_exp_padic_per_prime_core {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (x y z R M_val p : ℕ), 1 ≤ x → 1 ≤ y → 1 ≤ z → 2 ≤ R → 2 ≤ M_val →
        x.Coprime y → x.Coprime z → y.Coprime z →
        rad (x * y) ≤ R → rad z ≤ R → x ≤ M_val → y ≤ M_val →
        ((x : ℤ) + (y : ℤ) = (z : ℤ) ∨ (x : ℤ) - (y : ℤ) = (z : ℤ) ∨ (y : ℤ) - (x : ℤ) = (z : ℤ)) →
        p ∈ z.primeFactors →
        (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
          K * (R : ℝ) ^ δ * (p : ℝ) * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := by
  have hδ2 : 0 < δ / 2 := by linarith only [hδ]
  obtain ⟨K_pre, hK_pre1, hK_pre⟩ := c_exp_baker_prefactor_le_rpow hδ2
  -- Absorb `(log(p * Ω * B + 2) + n + 2)^3 ≤ K_W * R^(δ/2) * (log(max 2 (log M) + 2))^3`
  have hW_aux : ∃ K_W : ℝ, 1 ≤ K_W ∧ ∀ (R : ℕ) (M : ℝ) (p : ℕ) (Ω : ℝ) (B n : ℕ),
      2 ≤ R → 2 ≤ M → p ≤ R → 0 < Ω → Ω ≤ (R : ℝ) * M → (B : ℝ) ≤ 4 * M → (n : ℝ) ≤ 2 * Real.log (R : ℝ) + 1 →
      (Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 ≤
        K_W * (R : ℝ) ^ (δ / 2) * (Real.log (M + 2)) ^ 3 := by
    let η : ℝ := min (δ / 6) 1
    have hη_pos : 0 < η := lt_min (by linarith only [hδ]) zero_lt_one
    have h3η : 3 * η ≤ δ / 2 := by have := min_le_left (δ / 6) 1; linarith only [this]
    refine ⟨(10 * (1 / η + 1)) ^ 3, one_le_pow₀ (by
      have : 0 < 1 / η := by positivity
      linarith only [this]), ?_⟩
    intro R M p Ω B n hR hM hpR hΩ_pos hΩ_le hB_le hn_le
    have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
    have hlogM_ge1 : 1 ≤ Real.log (M + 2) := by
      have he4 : Real.exp 1 ≤ M + 2 := le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith only [hM])
      have := Real.log_le_log (Real.exp_pos 1) he4; rwa [Real.log_exp] at this
    have hlogR_le : Real.log (R : ℝ) ≤ (1 / η) * (R : ℝ) ^ η := by
      have h := log_le_rpow_div_sub hη_pos hR_pos
      linarith only [h, show (R : ℝ) ^ η / η = (1 / η) * (R : ℝ) ^ η by ring]
    have hRη_ge1 : 1 ≤ (R : ℝ) ^ η := Real.one_le_rpow (by linarith only [hR_r]) hη_pos.le
    have hprod_le : (p : ℝ) * Ω * (B : ℝ) + 2 ≤ (R : ℝ) ^ 2 * (M + 2) ^ 3 := by
      have h1 : (p : ℝ) * Ω ≤ (R : ℝ) * ((R : ℝ) * M) :=
        mul_le_mul (by exact_mod_cast hpR) hΩ_le hΩ_pos.le hR_pos.le
      have h2 : (p : ℝ) * Ω * (B : ℝ) ≤ ((R : ℝ) * ((R : ℝ) * M)) * (4 * M) :=
        mul_le_mul h1 hB_le (Nat.cast_nonneg B) (by positivity)
      have h3 : 4 * M ^ 2 + 2 ≤ (M + 2) ^ 3 := by nlinarith only [hM]
      have h4 : (R : ℝ) ^ 2 * (4 * M ^ 2 + 2) ≤ (R : ℝ) ^ 2 * (M + 2) ^ 3 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have hR2_ge1 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith only [hR_r]
      nlinarith only [h2, h4, hR2_ge1]
    have hlog_prod : Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) ≤ 2 * Real.log (R : ℝ) + 3 * Real.log (M + 2) := by
      have hpos1 : 0 < (p : ℝ) * Ω * (B : ℝ) + 2 := by positivity
      have h1 := Real.log_le_log hpos1 hprod_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
      push_cast at h1; exact h1
    have hbase : Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2 ≤
        (10 * (1 / η + 1)) * (R : ℝ) ^ η * Real.log (M + 2) := by
      have hsum : Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2 ≤
          4 * Real.log (R : ℝ) + 6 * Real.log (M + 2) := by
        linarith only [hlog_prod, hn_le, hlogM_ge1]
      have h4R : 4 * Real.log (R : ℝ) ≤ 4 * (1 / η) * (R : ℝ) ^ η * Real.log (M + 2) := by
        have ha : 4 * Real.log (R : ℝ) ≤ 4 * ((1 / η) * (R : ℝ) ^ η) := by linarith only [hlogR_le]
        have hb : 0 ≤ 4 * (1 / η) * (R : ℝ) ^ η := by positivity
        nlinarith only [ha, hb, hlogM_ge1]
      have h6M : 6 * Real.log (M + 2) ≤ 6 * (R : ℝ) ^ η * Real.log (M + 2) := by
        nlinarith only [hRη_ge1, hlogM_ge1]
      have h10 : 4 * (1 / η) * (R : ℝ) ^ η * Real.log (M + 2) + 6 * (R : ℝ) ^ η * Real.log (M + 2) ≤
          (10 * (1 / η + 1)) * (R : ℝ) ^ η * Real.log (M + 2) := by
        have hnn1 : 0 ≤ (1 / η) * (R : ℝ) ^ η * Real.log (M + 2) := by positivity
        have hnn2 : 0 ≤ (R : ℝ) ^ η * Real.log (M + 2) := by positivity
        linarith only [hnn1, hnn2]
      linarith only [hsum, h4R, h6M, h10]
    have hpow := pow_le_pow_left₀ (by
      have : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) :=
        Real.log_nonneg (by have : 0 ≤ (p : ℝ) * Ω * (B : ℝ) := by { positivity }; linarith only [this])
      linarith only [this, Nat.cast_nonneg (α := ℝ) n]) hbase 3
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ η) 3, ← Real.rpow_mul hR_pos.le] at hpow
    have hR3 : (R : ℝ) ^ (η * ((3 : ℕ) : ℝ)) ≤ (R : ℝ) ^ (δ / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by push_cast; linarith only [h3η])
    calc (Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3
        ≤ (10 * (1 / η + 1)) ^ 3 * (R : ℝ) ^ (η * ((3 : ℕ) : ℝ)) * (Real.log (M + 2)) ^ 3 := hpow
      _ ≤ (10 * (1 / η + 1)) ^ 3 * (R : ℝ) ^ (δ / 2) * (Real.log (M + 2)) ^ 3 := by
          gcongr
  obtain ⟨K_W, hK_W1, hK_W⟩ := hW_aux
  refine ⟨K_pre * K_W + 2, by nlinarith only [hK_pre1, hK_W1], ?_⟩
  intro x y z R M_val p hx hy hz hR hM hcop_xy hcop_xz hcop_yz hrad_xy hrad_z hxM hyM hrel hpz
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  have hM_bd : 2 ≤ max 2 (Real.log (M_val : ℝ)) := le_max_left 2 _
  have hlogM_ge1 : 1 ≤ Real.log (max 2 (Real.log (M_val : ℝ)) + 2) := by
    have he4 : Real.exp 1 ≤ max 2 (Real.log (M_val : ℝ)) + 2 :=
      le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith only [hM_bd])
    have := Real.log_le_log (Real.exp_pos 1) he4; rwa [Real.log_exp] at this
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpz
  have hpdvd_z : p ∣ z := Nat.dvd_of_mem_primeFactors hpz
  by_cases hxy1 : x * y = 1
  · have hx1 : x = 1 := (mul_eq_one.mp hxy1).1
    have hy1 : y = 1 := (mul_eq_one.mp hxy1).2
    have hz_le2 : z ≤ 2 := by omega
    have hlogz : (z.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log (z : ℝ) := by
      have h1 : ((p : ℝ) ^ z.factorization p) ≤ (z : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hz (Nat.ordProj_dvd z p)
      have h2 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos) _) h1
      rwa [Real.log_pow] at h2
    have hlog2_le : Real.log (z : ℝ) ≤ 1 := by
      calc Real.log (z : ℝ) ≤ Real.log 2 := Real.log_le_log (by exact_mod_cast hz) (by exact_mod_cast hz_le2)
        _ ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
    have hRδ1 : (1 : ℝ) ≤ (R : ℝ) ^ δ := Real.one_le_rpow (by linarith only [hR_r]) hδ.le
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    have hM3 : (1 : ℝ) ≤ (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := one_le_pow₀ hlogM_ge1
    have hprod1 : (1 : ℝ) ≤ (R : ℝ) ^ δ * (p : ℝ) * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := by
      have ha : (1 : ℝ) ≤ (R : ℝ) ^ δ * (p : ℝ) := by nlinarith only [hRδ1, hp1]
      nlinarith only [ha, hM3]
    have hK1 : (1 : ℝ) ≤ K_pre * K_W + 2 := by nlinarith only [hK_pre1, hK_W1]
    nlinarith only [hlogz, hlog2_le, hprod1, hK1]
  set S := (x * y).primeFactors
  let n : ℕ := S.card
  have hn1 : 1 ≤ n := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd hxy1
    exact Finset.card_pos.mpr ⟨q0, Nat.mem_primeFactors.mpr ⟨hq0, hq0dvd, by positivity⟩⟩
  let e : Fin n ≃ {q // q ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let q : Fin n → ℕ := fun i => (e i).val
  have hq_prime : ∀ i, (q i).Prime := fun i => Nat.prime_of_mem_primeFactors (e i).property
  have hq_inj : Function.Injective q := fun i j hij => e.injective (Subtype.ext hij)
  let u : Fin n → ℕ := fun i => x.factorization (q i)
  let v : Fin n → ℕ := fun i => y.factorization (q i)
  have hprod_x : (∏ i : Fin n, (q i : ℤ) ^ (u i)) = (x : ℤ) := by
    have hnat : (∏ i : Fin n, q i ^ u i) = x := by
      have hsub : x.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_right x y) (by positivity)
      calc ∏ i : Fin n, q i ^ u i = ∏ r : {r // r ∈ S}, r.val ^ x.factorization r.val := Fintype.prod_equiv e _ _ fun _ => rfl
        _ = ∏ r ∈ S, r ^ x.factorization r := Finset.prod_coe_sort S (fun r => r ^ x.factorization r)
        _ = ∏ r ∈ x.primeFactors, r ^ x.factorization r := by
            refine (Finset.prod_subset hsub fun r _ hr => ?_).symm
            have h0 : x.factorization r = 0 := by
              by_contra hne; exact hr (Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr hne)
            simp [h0]
        _ = x := by rw [← Nat.support_factorization x]; exact Nat.prod_factorization_pow_eq_self (by omega)
    exact_mod_cast hnat
  have hprod_y : (∏ i : Fin n, (q i : ℤ) ^ (v i)) = (y : ℤ) := by
    have hnat : (∏ i : Fin n, q i ^ v i) = y := by
      have hsub : y.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_left y x) (by positivity)
      calc ∏ i : Fin n, q i ^ v i = ∏ r : {r // r ∈ S}, r.val ^ y.factorization r.val := Fintype.prod_equiv e _ _ fun _ => rfl
        _ = ∏ r ∈ S, r ^ y.factorization r := Finset.prod_coe_sort S (fun r => r ^ y.factorization r)
        _ = ∏ r ∈ y.primeFactors, r ^ y.factorization r := by
            refine (Finset.prod_subset hsub fun r _ hr => ?_).symm
            have h0 : y.factorization r = 0 := by
              by_contra hne; exact hr (Nat.support_factorization y ▸ Finsupp.mem_support_iff.mpr hne)
            simp [h0]
        _ = y := by rw [← Nat.support_factorization y]; exact Nat.prod_factorization_pow_eq_self (by omega)
    exact_mod_cast hnat
  let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
  have hΩ_eq : Ω = ∏ r ∈ S, Real.log (r : ℝ) := by
    dsimp only [Ω]
    calc ∏ i : Fin n, Real.log ((e i).val : ℝ) = ∏ r : {r // r ∈ S}, Real.log (r.val : ℝ) :=
          Fintype.prod_equiv e _ _ fun _ => rfl
      _ = ∏ r ∈ S, Real.log (r : ℝ) := Finset.prod_coe_sort S (fun r => Real.log (r : ℝ))
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ => Real.log_pos (by exact_mod_cast (hq_prime i).one_lt)
  have hΩ_le : Ω ≤ (R : ℝ) * max 2 (Real.log (M_val : ℝ)) := by
    rw [hΩ_eq]
    have h1 : ∏ r ∈ S, Real.log (r : ℝ) ≤ (rad (x * y) : ℝ) := by
      dsimp only [rad]; push_cast; gcongr with r hr
      linarith only [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hr).pos)]
    have h2 : (rad (x * y) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrad_xy
    nlinarith only [h1, h2, hM_bd, hR_pos]
  let B : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
  have hB_le : (B : ℝ) ≤ 4 * max 2 (Real.log (M_val : ℝ)) := by
    have hsup : ∀ i : Fin n, (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ 4 * max 2 (Real.log (M_val : ℝ)) := fun i => by
      have hx_f := factorization_le_two_log (m := x) (p := q i) hx
      have hy_f := factorization_le_two_log (m := y) (p := q i) hy
      have hx_log := Real.log_le_log (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hxM)
      have hy_log := Real.log_le_log (Nat.cast_pos.mpr hy) (Nat.cast_le.mpr hyM)
      have habs : (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ (x.factorization (q i) : ℝ) + (y.factorization (q i) : ℝ) := by
        exact_mod_cast (by dsimp only [u, v]; omega : ((u i : ℤ) - (v i : ℤ)).natAbs ≤ x.factorization (q i) + y.factorization (q i))
      linarith only [habs, hx_f, hy_f, hx_log, hy_log, le_max_right 2 (Real.log (M_val : ℝ))]
    have hB_nat : (B : ℝ) ≤ max 1 (4 * max 2 (Real.log (M_val : ℝ))) := by
      dsimp only [B]; rw [Nat.cast_max, Nat.cast_one]
      refine max_le (le_max_left 1 _) (le_trans ?_ (le_max_right 1 _))
      have hle_sup : (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs) ≤
          ⌊4 * max 2 (Real.log (M_val : ℝ))⌋₊ := Finset.sup_le fun i _ => Nat.le_floor (hsup i)
      exact le_trans (by exact_mod_cast hle_sup) (Nat.floor_le (by positivity))
    rw [max_eq_right (by linarith only [hM_bd] : (1 : ℝ) ≤ 4 * max 2 (Real.log (M_val : ℝ)))] at hB_nat; exact hB_nat
  have hn_le : (n : ℝ) ≤ 2 * Real.log (R : ℝ) + 1 := by
    have h1 := card_primeFactors_le_two_log (m := x * y)
    have h2 := Real.log_le_log (Nat.cast_pos.mpr (rad_pos (x * y))) (Nat.cast_le.mpr hrad_xy)
    dsimp only [n, S]; linarith only [h1, h2]
  have hpre_bd := hK_pre (x * y) R hR hrad_xy
  rw [← hΩ_eq] at hpre_bd
  have hR2 : (R : ℝ) ^ (δ / 2) * (R : ℝ) ^ (δ / 2) = (R : ℝ) ^ δ := by
    rw [← Real.rpow_add hR_pos]; congr 1; ring
  have hp_le_R : p ≤ R := le_trans (Nat.le_of_dvd (rad_pos z) (Finset.dvd_prod_of_mem id hpz)) hrad_z
  have hq_p : ∀ i : Fin n, ¬ p ∣ q i := fun i hd => by
    have hqi_dvd : q i ∣ x * y := Nat.dvd_of_mem_primeFactors (e i).property
    have hp_xy : p ∣ x * y := dvd_trans hd hqi_dvd
    have hcop_zxy : z.Coprime (x * y) := hcop_xz.symm.mul_right hcop_yz.symm
    exact hp.not_dvd_one (hcop_zxy ▸ Nat.dvd_gcd hpdvd_z hp_xy)
  set V : ℕ := z.factorization p
  have hpV_dvd_z : ((p : ℤ) ^ V) ∣ (z : ℤ) := by exact_mod_cast Nat.ordProj_dvd z p
  have hLn_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by have : (1 : ℝ) ≤ (n : ℝ) := by { exact_mod_cast hn1 }; linarith only [this])
  have hWp_nn : 0 ≤ (Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 :=
    pow_nonneg (add_nonneg (add_nonneg (Real.log_nonneg (by have : 0 ≤ (p : ℝ) * Ω * (B : ℝ) := by { positivity }; linarith only [this]))
      (Nat.cast_nonneg _)) (by norm_num)) 3
  have hfac_nn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
      (Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 := by positivity
  have hbak_p : (V : ℝ) * Real.log (p : ℝ) ≤
      (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        (p : ℝ) * Ω * (Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 := by
    rcases hrel with hsum | hdiff1 | hdiff2
    · have hdvd_sum : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) + ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        rw [hprod_x, hprod_y, hsum]; exact hpV_dvd_z
      exact c_exp_padic_n_log_baker_sum hn1 hp hq_prime hq_inj hq_p hdvd_sum
    · have huv : u ≠ v := fun heq => by
        have : (x : ℤ) = (y : ℤ) := by rw [← hprod_x, ← hprod_y, heq]
        omega
      have hdvd_sub : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        rw [hprod_x, hprod_y, hdiff1]; exact hpV_dvd_z
      have h1 := c_exp_padic_n_log_baker hn1 hp hq_prime hq_inj hq_p huv hdvd_sub
      dsimp only at h1
      have h2pow : (2 : ℝ) ^ (255 * n + 95) ≤ (2 : ℝ) ^ (255 * n + 105) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 := mul_le_mul_of_nonneg_right h2pow hfac_nn
      linarith only [h1, h2]
    · have huv : u ≠ v := fun heq => by
        have : (x : ℤ) = (y : ℤ) := by rw [← hprod_x, ← hprod_y, heq]
        omega
      have hdvd_sub : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        rw [hprod_x, hprod_y, show (x : ℤ) - (y : ℤ) = -(z : ℤ) by omega]
        exact dvd_neg.mpr hpV_dvd_z
      have h1 := c_exp_padic_n_log_baker hn1 hp hq_prime hq_inj hq_p huv hdvd_sub
      dsimp only at h1
      have h2pow : (2 : ℝ) ^ (255 * n + 95) ≤ (2 : ℝ) ^ (255 * n + 105) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 := mul_le_mul_of_nonneg_right h2pow hfac_nn
      linarith only [h1, h2]
  have h2pow_le : (2 : ℝ) ^ (255 * n + 105) ≤ (2 : ℝ) ^ (450 * n + 130) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hW_bd := hK_W R (max 2 (Real.log (M_val : ℝ))) p Ω B n hR hM_bd hp_le_R hΩ_pos hΩ_le hB_le hn_le
  have hmain : (V : ℝ) * Real.log (p : ℝ) ≤
      (K_pre * K_W) * (R : ℝ) ^ δ * (p : ℝ) * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := by
    calc (V : ℝ) * Real.log (p : ℝ)
        ≤ ((2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) * (p : ℝ) *
            (Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 := by
            have h1 := mul_le_mul_of_nonneg_right h2pow_le hfac_nn
            linarith only [hbak_p, h1]
      _ ≤ (K_pre * (R : ℝ) ^ (δ / 2)) * (p : ℝ) *
            (K_W * (R : ℝ) ^ (δ / 2) * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_right hpre_bd (Nat.cast_nonneg p)) hW_bd hWp_nn (by positivity)
      _ = (K_pre * K_W) * ((R : ℝ) ^ (δ / 2) * (R : ℝ) ^ (δ / 2)) * (p : ℝ) *
            (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := by ring
      _ = (K_pre * K_W) * (R : ℝ) ^ δ * (p : ℝ) * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := by rw [hR2]
  have hnn : 0 ≤ (R : ℝ) ^ δ * (p : ℝ) * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := by positivity
  linarith only [hmain, hnn]

/-- 보조 50.2 (`log_log_c_cube_le_rpow`):
모듈 49의 전역 `1/3 + ε` 상계 (`unconditional_global_abc_exp_one_third`) 덕분에,
모든 서로소 $a + b = c$에 대해 $(\log(\max 2 (\log c) + 2))^3 \le C_\delta R^\delta$! -/
theorem log_log_c_cube_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 ≤ C * (rad (a * b * c) : ℝ) ^ δ := by
  obtain ⟨K0, hK0_pos, hK0⟩ := unconditional_global_abc_exp_one_third (1 / 6) (by norm_num)
  let η : ℝ := min (δ / 3) (1 / 2)
  have hη_pos : 0 < η := lt_min (by linarith only [hδ]) (by norm_num)
  have h3η : 3 * η ≤ δ := by have := min_le_left (δ / 3) (1 / 2); linarith only [this]
  let A : ℝ := K0 + 4
  have hA1 : 1 ≤ A := by dsimp only [A]; linarith only [hK0_pos]
  let C0 : ℝ := (Real.log A + 1 / η) ^ 3
  refine ⟨max 1 C0, le_max_left 1 C0, ?_⟩
  intro a b c ha hb hcop habc
  set R : ℕ := rad (a * b * c)
  have hc2 : 2 ≤ c := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    exact le_trans hp.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right hpdvd (a * b), by positivity⟩)))
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  have hRη_ge1 : 1 ≤ (R : ℝ) ^ η := Real.one_le_rpow (by linarith only [hR_r]) hη_pos.le
  have hlogc_bd := hK0 a b c ha hb hcop habc
  have hexp12 : (1 : ℝ) / 3 + 1 / 6 = 1 / 2 := by norm_num
  rw [hexp12] at hlogc_bd
  have hR12_le : (R : ℝ) ^ ((1 : ℝ) / 2) ≤ (R : ℝ) := by
    calc (R : ℝ) ^ ((1 : ℝ) / 2) ≤ (R : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by norm_num)
      _ = (R : ℝ) := Real.rpow_one _
  have hmax_le : max 2 (Real.log (c : ℝ)) + 2 ≤ A * (R : ℝ) := by
    have h1 : Real.log (c : ℝ) ≤ K0 * (R : ℝ) := le_trans hlogc_bd (mul_le_mul_of_nonneg_left hR12_le hK0_pos.le)
    have h2 : max 2 (Real.log (c : ℝ)) ≤ max 2 (K0 * (R : ℝ)) := max_le_max_left 2 h1
    have h3 : max 2 (K0 * (R : ℝ)) + 2 ≤ (K0 + 4) * (R : ℝ) := by
      rcases le_total 2 (K0 * (R : ℝ)) with h | h
      · rw [max_eq_right h]; nlinarith only [hR_r]
      · rw [max_eq_left h]; nlinarith only [hR_r, hK0_pos]
    linarith only [h2, h3]
  have hlog_bd : Real.log (max 2 (Real.log (c : ℝ)) + 2) ≤ (Real.log A + 1 / η) * (R : ℝ) ^ η := by
    have h1 := Real.log_le_log (by linarith only [le_max_left 2 (Real.log (c : ℝ))]) hmax_le
    rw [Real.log_mul (by linarith only [hA1]) hR_pos.ne'] at h1
    have h2 : Real.log (R : ℝ) ≤ (1 / η) * (R : ℝ) ^ η := by
      have h := log_le_rpow_div_sub hη_pos hR_pos
      linarith only [h, show (R : ℝ) ^ η / η = (1 / η) * (R : ℝ) ^ η by ring]
    have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg hA1
    nlinarith only [h1, h2, hRη_ge1, hlogA_nn]
  have hpow := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [le_max_left 2 (Real.log (c : ℝ))])) hlog_bd 3
  rw [mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ η) 3, ← Real.rpow_mul hR_pos.le] at hpow
  have hR3 : (R : ℝ) ^ (η * ((3 : ℕ) : ℝ)) ≤ (R : ℝ) ^ δ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by push_cast; linarith only [h3η])
  have hC0_le : C0 ≤ max 1 C0 := le_max_right 1 C0
  calc (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3
      ≤ C0 * (R : ℝ) ^ (η * ((3 : ℕ) : ℝ)) := hpow
    _ ≤ max 1 C0 * (R : ℝ) ^ δ := mul_le_mul hC0_le hR3 (by positivity) (by positivity)

/-- **주 정리 50.1 (`unconditional_per_prime_abc_bound`)**:
임의의 $\varepsilon > 0$에 대해 상수 $K_\varepsilon > 0$이 존재하여,
**모든** 서로소 양의 정수 삼중쌍 $a + b = c$와 **모든** 소수 $p$에 대해:
$$v_p(a b c) \cdot \log p \le K_\varepsilon \cdot \operatorname{rad}(a b c)^\varepsilon \cdot p.$$ -/
theorem unconditional_per_prime_abc_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (a b c p : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
          K * (rad (a * b * c) : ℝ) ^ ε * (p : ℝ) := by
  have hε2 : 0 < ε / 2 := by linarith only [hε]
  obtain ⟨K_p, hKp1, hKp⟩ := c_exp_padic_per_prime_core hε2
  obtain ⟨C_l, hCl1, hCl⟩ := log_log_c_cube_le_rpow hε2
  refine ⟨K_p * C_l, by nlinarith only [hKp1, hCl1], ?_⟩
  intro a b c p ha hb hcop habc
  set R : ℕ := rad (a * b * c)
  have hc1 : 1 ≤ c := by omega
  have hc2 : 2 ≤ c := by omega
  have habc_pos : 1 ≤ a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc1
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    exact le_trans hq0.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq0, dvd_mul_of_dvd_right hq0dvd (a * b), by positivity⟩)))
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  by_cases hp_mem : p ∈ (a * b * c).primeFactors
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
    have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
    have hrad_a : rad a ≤ R := rad_le_of_dvd ha habc_pos ⟨b * c, by ring⟩
    have hrad_b : rad b ≤ R := rad_le_of_dvd hb habc_pos ⟨a * c, by ring⟩
    have hrad_c : rad c ≤ R := rad_le_of_dvd hc1 habc_pos ⟨a * b, by ring⟩
    have hrad_ab : rad (a * b) ≤ R := rad_le_of_dvd (Nat.mul_pos ha hb) habc_pos ⟨c, by ring⟩
    have hrad_ac : rad (a * c) ≤ R := rad_le_of_dvd (Nat.mul_pos ha hc1) habc_pos ⟨b, by ring⟩
    have hrad_bc : rad (b * c) ≤ R := rad_le_of_dvd (Nat.mul_pos hb hc1) habc_pos ⟨a, by ring⟩
    have hcl_bd := hCl a b c ha hb hcop habc
    have hR2 : (R : ℝ) ^ (ε / 2) * (R : ℝ) ^ (ε / 2) = (R : ℝ) ^ ε := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    have hfact_add : (a * b * c).factorization p = a.factorization p + b.factorization p + c.factorization p := by
      rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega : c ≠ 0),
          Nat.factorization_mul (by omega : a ≠ 0) (by omega : b ≠ 0)]
      simp
    have hpdvd : p ∣ a ∨ p ∣ b ∨ p ∣ c := by
      have h := Nat.dvd_of_mem_primeFactors hp_mem
      rcases hp.dvd_mul.mp h with hab | hc
      · rcases hp.dvd_mul.mp hab with ha' | hb'
        · exact Or.inl ha'
        · exact Or.inr (Or.inl hb')
      · exact Or.inr (Or.inr hc)
    have hzero_of_not_dvd : ∀ {m : ℕ}, ¬ p ∣ m → m.factorization p = 0 :=
      fun {m} h => Nat.factorization_eq_zero_of_not_dvd h
    rcases hpdvd with hpa | hpb | hpc
    · have hnb : ¬ p ∣ b := fun h => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa h)
      have hnc : ¬ p ∣ c := fun h => hp.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd hpa h)
      rw [hfact_add, hzero_of_not_dvd hnb, hzero_of_not_dvd hnc, add_zero, add_zero]
      have hpa_mem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩
      have hcore := hKp b c a R c p hb hc1 ha hR_ge2 hc2 hcop_bc hcop.symm hcop_ac.symm hrad_bc hrad_a
        (by omega) le_rfl (Or.inr (Or.inr (by omega))) hpa_mem
      calc (a.factorization p : ℝ) * Real.log (p : ℝ)
          ≤ K_p * (R : ℝ) ^ (ε / 2) * (p : ℝ) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := hcore
        _ ≤ K_p * (R : ℝ) ^ (ε / 2) * (p : ℝ) * (C_l * (R : ℝ) ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left hcl_bd (by positivity)
        _ = (K_p * C_l) * ((R : ℝ) ^ (ε / 2) * (R : ℝ) ^ (ε / 2)) * (p : ℝ) := by ring
        _ = (K_p * C_l) * (R : ℝ) ^ ε * (p : ℝ) := by rw [hR2]
    · have hna : ¬ p ∣ a := fun h => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h hpb)
      have hnc : ¬ p ∣ c := fun h => hp.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hpb h)
      rw [hfact_add, hzero_of_not_dvd hna, hzero_of_not_dvd hnc, zero_add, add_zero]
      have hpb_mem : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpb, by omega⟩
      have hcore := hKp a c b R c p ha hc1 hb hR_ge2 hc2 hcop_ac hcop hcop_bc.symm hrad_ac hrad_b
        (by omega) le_rfl (Or.inr (Or.inr (by omega))) hpb_mem
      calc (b.factorization p : ℝ) * Real.log (p : ℝ)
          ≤ K_p * (R : ℝ) ^ (ε / 2) * (p : ℝ) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := hcore
        _ ≤ K_p * (R : ℝ) ^ (ε / 2) * (p : ℝ) * (C_l * (R : ℝ) ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left hcl_bd (by positivity)
        _ = (K_p * C_l) * ((R : ℝ) ^ (ε / 2) * (R : ℝ) ^ (ε / 2)) * (p : ℝ) := by ring
        _ = (K_p * C_l) * (R : ℝ) ^ ε * (p : ℝ) := by rw [hR2]
    · have hna : ¬ p ∣ a := fun h => hp.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hpc)
      have hnb : ¬ p ∣ b := fun h => hp.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hpc)
      rw [hfact_add, hzero_of_not_dvd hna, hzero_of_not_dvd hnb, zero_add, zero_add]
      have hpc_mem : p ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpc, by omega⟩
      have hcore := hKp a b c R c p ha hb hc1 hR_ge2 hc2 hcop hcop_ac hcop_bc hrad_ab hrad_c
        (by omega) (by omega) (Or.inl (by exact_mod_cast habc)) hpc_mem
      calc (c.factorization p : ℝ) * Real.log (p : ℝ)
          ≤ K_p * (R : ℝ) ^ (ε / 2) * (p : ℝ) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := hcore
        _ ≤ K_p * (R : ℝ) ^ (ε / 2) * (p : ℝ) * (C_l * (R : ℝ) ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left hcl_bd (by positivity)
        _ = (K_p * C_l) * ((R : ℝ) ^ (ε / 2) * (R : ℝ) ^ (ε / 2)) * (p : ℝ) := by ring
        _ = (K_p * C_l) * (R : ℝ) ^ ε * (p : ℝ) := by rw [hR2]
  · have h0 : (a * b * c).factorization p = 0 := by
      by_contra hne
      exact hp_mem (Nat.support_factorization (a * b * c) ▸ Finsupp.mem_support_iff.mpr hne)
    rw [h0, Nat.cast_zero, zero_mul]
    positivity

/-- **주 정리 50.2 (`unconditional_smooth_part_abc_bound`)**:
임의의 $\varepsilon > 0$에 대해 상수 $K_\varepsilon > 0$이 존재하여, 모든 서로소 $a + b = c$와
임의의 절단값 $Q \ge 1$에 대해 $Q$ 이하 소인수들의 총 로그 기여는:
$$\sum_{\substack{p \in (a b c).\text{primeFactors} \\ (p : \mathbb{R}) \le Q}} v_p(a b c) \cdot \log p
  \le K_\varepsilon \cdot \operatorname{rad}(a b c)^\varepsilon \cdot Q.$$ -/
theorem unconditional_smooth_part_abc_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (a b c : ℕ) (Q : ℝ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c → 0 ≤ Q →
        (∑ p ∈ (a * b * c).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Q),
          ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) ≤
          K * (rad (a * b * c) : ℝ) ^ ε * Q := by
  have hε2 : 0 < ε / 2 := by linarith only [hε]
  obtain ⟨K_p, hKp1, hKp⟩ := unconditional_per_prime_abc_bound hε2
  refine ⟨K_p * (2 / (ε / 2) + 1), by
    have : (1 : ℝ) ≤ 2 / (ε / 2) + 1 := by have : 0 < 2 / (ε / 2) := by { positivity }; linarith only [this]
    nlinarith only [hKp1, this], ?_⟩
  intro a b c Q ha hb hcop habc hQ
  set R : ℕ := rad (a * b * c)
  have hc2 : 2 ≤ c := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    exact le_trans hq0.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq0, dvd_mul_of_dvd_right hq0dvd (a * b), by positivity⟩)))
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  have hcard_le : ((a * b * c).primeFactors.card : ℝ) ≤ (2 / (ε / 2) + 1) * (R : ℝ) ^ (ε / 2) := by
    have h1 := card_primeFactors_le_two_log (m := a * b * c)
    have h2 : Real.log (R : ℝ) ≤ (1 / (ε / 2)) * (R : ℝ) ^ (ε / 2) := by
      have h := log_le_rpow_div_sub hε2 hR_pos
      linarith only [h, show (R : ℝ) ^ (ε / 2) / (ε / 2) = (1 / (ε / 2)) * (R : ℝ) ^ (ε / 2) by ring]
    have hRε1 : (1 : ℝ) ≤ (R : ℝ) ^ (ε / 2) := Real.one_le_rpow (by linarith only [hR_r]) hε2.le
    dsimp only [R] at h2 hRε1 ⊢
    nlinarith only [h1, h2, hRε1, show 2 * (1 / (ε / 2)) = 2 / (ε / 2) by ring]
  have hfilt_card : (((a * b * c).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Q)).card : ℝ) ≤
      ((a * b * c).primeFactors.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  have hR2 : (R : ℝ) ^ (ε / 2) * (R : ℝ) ^ (ε / 2) = (R : ℝ) ^ ε := by
    rw [← Real.rpow_add hR_pos]; congr 1; ring
  calc ∑ p ∈ (a * b * c).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Q),
        ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)
      ≤ ∑ p ∈ (a * b * c).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Q),
        (K_p * (R : ℝ) ^ (ε / 2) * Q) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpQ : (p : ℝ) ≤ Q := (Finset.mem_filter.mp hp).2
        exact le_trans (hKp a b c p ha hb hcop habc) (mul_le_mul_of_nonneg_left hpQ (by positivity))
    _ = (((a * b * c).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Q)).card : ℝ) * (K_p * (R : ℝ) ^ (ε / 2) * Q) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 / (ε / 2) + 1) * (R : ℝ) ^ (ε / 2)) * (K_p * (R : ℝ) ^ (ε / 2) * Q) :=
        mul_le_mul_of_nonneg_right (le_trans hfilt_card hcard_le) (by positivity)
    _ = (K_p * (2 / (ε / 2) + 1)) * ((R : ℝ) ^ (ε / 2) * (R : ℝ) ^ (ε / 2)) * Q := by ring
    _ = (K_p * (2 / (ε / 2) + 1)) * (R : ℝ) ^ ε * Q := by rw [hR2]

/-- **주 정리 50.3 (`unconditional_largest_prime_factor_abc_bound` — 모든 평활/합성 변에서 $\frac{1}{3}$ 돌파!)**:
임의의 $\varepsilon > 0$에 대해 상수 $K_\varepsilon > 0$이 존재하여, 모든 서로소 $a + b = c$는:
$$\log c \le K_\varepsilon \cdot \operatorname{rad}(a b c)^\varepsilon \cdot
  \min\bigl(P^+(a),\, P^+(b),\, P^+(c)\bigr).$$
(어느 한 변이라도 $P^+(z) \le R^\theta$이면 즉시 $\log c \le K_\varepsilon R^{\theta + \varepsilon}$!) -/
theorem unconditional_largest_prime_factor_abc_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ ε *
          ((min (largestPrimeFactor a) (min (largestPrimeFactor b) (largestPrimeFactor c)) : ℕ) : ℝ) := by
  obtain ⟨K_unbal, hKu_pos, hKu⟩ := unconditional_unbalanced_abc_exp_eps (ε := ε) (η := 1 / 2) hε (by norm_num) (by norm_num)
  obtain ⟨K_s, hKs1, hKs⟩ := unconditional_smooth_part_abc_bound hε
  refine ⟨max K_unbal (2 * K_s), le_trans (by linarith only [hKs1]) (le_max_right _ _), ?_⟩
  intro a b c ha hb hcop habc
  set R : ℕ := rad (a * b * c)
  set Pmin : ℕ := min (largestPrimeFactor a) (min (largestPrimeFactor b) (largestPrimeFactor c))
  have hc1 : 1 ≤ c := by omega
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  have hPmin_ge1 : (1 : ℝ) ≤ (Pmin : ℝ) := by
    have : 1 ≤ Pmin := le_min (one_le_largestPrimeFactor a)
      (le_min (one_le_largestPrimeFactor b) (one_le_largestPrimeFactor c))
    exact_mod_cast this
  by_cases ha_unbal : (a : ℝ) ≤ (c : ℝ) ^ ((1 : ℝ) - 1 / 2)
  · have h1 := hKu a b c ha hb hcop habc ha_unbal
    have hK_le : K_unbal ≤ max K_unbal (2 * K_s) := le_max_left _ _
    have h2 : K_unbal * (R : ℝ) ^ ε ≤ max K_unbal (2 * K_s) * (R : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_right hK_le (by positivity)
    exact le_trans (le_trans h1 h2) (le_mul_of_one_le_right (by positivity) hPmin_ge1)
  by_cases hb_unbal : (b : ℝ) ≤ (c : ℝ) ^ ((1 : ℝ) - 1 / 2)
  · have h1 := hKu b a c hb ha hcop.symm (by omega) hb_unbal
    rw [show b * a * c = a * b * c by ring] at h1
    have hK_le : K_unbal ≤ max K_unbal (2 * K_s) := le_max_left _ _
    have h2 : K_unbal * (R : ℝ) ^ ε ≤ max K_unbal (2 * K_s) * (R : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_right hK_le (by positivity)
    exact le_trans (le_trans h1 h2) (le_mul_of_one_le_right (by positivity) hPmin_ge1)
  push Not at ha_unbal hb_unbal
  have hlogc_2a : Real.log (c : ℝ) ≤ 2 * Real.log (a : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hc_pos _) ha_unbal
    rw [Real.log_rpow hc_pos] at h1; linarith only [h1]
  have hlogc_2b : Real.log (c : ℝ) ≤ 2 * Real.log (b : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hc_pos _) hb_unbal
    rw [Real.log_rpow hc_pos] at h1; linarith only [h1]
  -- Helper: for any side `z ∈ {a, b, c}`, `log z ≤ K_s * R^ε * P^+(z)`!
  have hside : ∀ z : ℕ, 1 ≤ z → z ∣ a * b * c →
      Real.log (z : ℝ) ≤ K_s * (R : ℝ) ^ ε * (largestPrimeFactor z : ℝ) := fun z hz hzdvd => by
    rw [log_eq_sum_factorization_mul_log hz]
    have hsub : z.primeFactors ⊆ (a * b * c).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ (largestPrimeFactor z : ℝ)) := by
      intro p hp
      refine Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hzdvd (by positivity) hp, ?_⟩
      exact_mod_cast le_largestPrimeFactor_of_mem_primeFactors hp
    have hsum1 : (∑ p ∈ z.primeFactors, (z.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ (a * b * c).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ (largestPrimeFactor z : ℝ)),
          ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) := by
      calc ∑ p ∈ z.primeFactors, (z.factorization p : ℝ) * Real.log (p : ℝ)
          ≤ ∑ p ∈ z.primeFactors, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hle : z.factorization p ≤ (a * b * c).factorization p :=
              (Nat.factorization_le_iff_dvd (by omega : z ≠ 0) (by positivity)).mpr hzdvd p
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle)
              (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
            have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le
            exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp_ge1)
    exact le_trans hsum1 (hKs a b c (largestPrimeFactor z : ℝ) ha hb hcop habc (Nat.cast_nonneg _))
  have hK2 : 2 * K_s ≤ max K_unbal (2 * K_s) := le_max_right _ _
  have hlogc_bd : Real.log (c : ℝ) ≤ 2 * K_s * (R : ℝ) ^ ε * (Pmin : ℝ) := by
    have hPmin_cases : Pmin = largestPrimeFactor a ∨ Pmin = largestPrimeFactor b ∨ Pmin = largestPrimeFactor c := by
      dsimp only [Pmin]
      rcases min_choice (largestPrimeFactor a) (min (largestPrimeFactor b) (largestPrimeFactor c)) with h1 | h1
      · exact Or.inl h1
      · rcases min_choice (largestPrimeFactor b) (largestPrimeFactor c) with h2 | h2
        · exact Or.inr (Or.inl (h1.trans h2))
        · exact Or.inr (Or.inr (h1.trans h2))
    rcases hPmin_cases with hPa | hPb | hPc
    · have ha_bd := hside a ha ⟨b * c, by ring⟩
      rw [hPa]; linarith only [hlogc_2a, ha_bd]
    · have hb_bd := hside b hb ⟨a * c, by ring⟩
      rw [hPb]; linarith only [hlogc_2b, hb_bd]
    · have hc_bd := hside c hc1 ⟨a * b, by ring⟩
      rw [hPc]
      have hnn : 0 ≤ K_s * (R : ℝ) ^ ε * (largestPrimeFactor c : ℝ) := by positivity
      linarith only [hc_bd, hnn]
  have hstep : 2 * K_s * (R : ℝ) ^ ε * (Pmin : ℝ) ≤ max K_unbal (2 * K_s) * (R : ℝ) ^ ε * (Pmin : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 (by positivity)) (Nat.cast_nonneg _)
  exact le_trans hlogc_bd hstep

end PerPrimeBound

/-! ## Section 2: 아지수적 `abc` 추측의 완전 구조 환원 (초균형 소수거듭제곱 집중 정리) -/

section HyperbalancedReduction

/-- **주 정리 50.4 (`unconditional_hyperbalanced_prime_power_reduction`)**:
임의의 $\varepsilon \in (0, 1)$에 대해 상수 $K_\varepsilon \ge 1$이 존재하여,
**모든** 서로소 양의 정수 삼중쌍 $a + b = c$ ($R = \operatorname{rad}(abc)$)는 **둘 중 하나**를 만족한다:
- **(Case A)**: $\log c \le K_\varepsilon \cdot R^\varepsilon$ (아지수적 `abc` 이미 성립!), 또는
- **(Case B — 초균형 거대 소수거듭제곱 집중 삼중쌍)**:
  1. **초균형**: $\log c - \log a \le K_\varepsilon R^{\varepsilon / 4}$ 및 $\log c - \log b \le K_\varepsilon R^{\varepsilon / 4}$,
  2. **소수($\le R^{\varepsilon / 4}$) 평활 부분의 미소성**:
     $$\sum_{\substack{p \mid a b c \\ p \le R^{\varepsilon / 4}}} v_p(a b c) \cdot \log p \le \frac{1}{10} \log c,$$
  3. **거대 소수($> R^{\varepsilon / 4}$)의 상수 개수 상계**:
     $$\#\{p \mid a b c : p > R^{\varepsilon / 4}\} < \frac{4}{\varepsilon},$$
  4. **세 변 모두에 지배 소수거듭제곱 존재**: $z \in \{a, b, c\}$ 각각에 대해
     $p_z \mid z$, $p_z > R^{\varepsilon / 4}$, 그리고
     $$v_{p_z}(z) \cdot \log p_z \ge \frac{\varepsilon}{5} \cdot \log c!$$ -/
theorem unconditional_hyperbalanced_prime_power_reduction {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let R := rad (a * b * c)
        Real.log (c : ℝ) ≤ K * (R : ℝ) ^ ε ∨
        (Real.log (c : ℝ) - Real.log (a : ℝ) ≤ K * (R : ℝ) ^ (ε / 4) ∧
         Real.log (c : ℝ) - Real.log (b : ℝ) ≤ K * (R : ℝ) ^ (ε / 4) ∧
         (∑ p ∈ (a * b * c).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ (R : ℝ) ^ (ε / 4)),
           ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) ≤ (1 / 10) * Real.log (c : ℝ) ∧
         (((a * b * c).primeFactors.filter (fun p : ℕ => (R : ℝ) ^ (ε / 4) < (p : ℝ))).card : ℝ) < 4 / ε ∧
         (∀ z : ℕ, (z = a ∨ z = b ∨ z = c) →
           ∃ p ∈ z.primeFactors, (R : ℝ) ^ (ε / 4) < (p : ℝ) ∧
             (ε / 5) * Real.log (c : ℝ) ≤ (z.factorization p : ℝ) * Real.log (p : ℝ))) := by
  have hε8 : 0 < ε / 8 := by linarith only [hε]
  obtain ⟨K_a, hKa1, hKa⟩ := c_exp_arch_gap_bound hε8
  obtain ⟨C_l, hCl1, hCl⟩ := log_log_c_cube_le_rpow hε8
  obtain ⟨K_s, hKs1, hKs⟩ := unconditional_smooth_part_abc_bound hε8
  obtain ⟨K_u, hKu_pos, hKu⟩ := unconditional_unbalanced_abc_exp_eps (ε := ε) (η := 1 / 10) hε (by norm_num) (by norm_num)
  let K : ℝ := max (max (K_a * C_l) (20 * K_s)) K_u
  have hK1 : 1 ≤ K := le_trans (by linarith only [hKs1]) (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨K, hK1, ?_⟩
  intro a b c ha hb hcop habc
  dsimp only
  set R : ℕ := rad (a * b * c)
  by_cases hA : Real.log (c : ℝ) ≤ K * (R : ℝ) ^ ε
  · exact Or.inl hA
  push Not at hA
  right
  have hc1 : 1 ≤ c := by omega
  have hc2 : 2 ≤ c := by omega
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  have habc_pos : 1 ≤ a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc1
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    exact le_trans hq0.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq0, dvd_mul_of_dvd_right hq0dvd (a * b), by positivity⟩)))
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  have hR1 : (1 : ℝ) ≤ (R : ℝ) ^ (ε / 4) := Real.one_le_rpow (by linarith only [hR_r]) (by linarith only [hε])
  have hcl_bd := hCl a b c ha hb hcop habc
  have hR_8_4 : (R : ℝ) ^ (ε / 8) * (R : ℝ) ^ (ε / 8) = (R : ℝ) ^ (ε / 4) := by
    rw [← Real.rpow_add hR_pos]; congr 1; ring
  have hR_38 : (R : ℝ) ^ (ε / 8) * (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ ε := by
    rw [← Real.rpow_add hR_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hε])
  have hKaCl_le : K_a * C_l ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKu_le : K_u ≤ K := le_max_right _ _
  have h20Ks_le : 20 * K_s ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hlogc_pos : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
  -- From `log c > K * R^ε ≥ K_u * R^ε`, both `a > c^(9/10)` and `b > c^(9/10)`!
  have hloga_910 : (9 / 10 : ℝ) * Real.log (c : ℝ) ≤ Real.log (a : ℝ) := by
    have ha_gt : (c : ℝ) ^ ((1 : ℝ) - 1 / 10) < (a : ℝ) := by
      by_contra hle
      push Not at hle
      have h1 := hKu a b c ha hb hcop habc hle
      have h2 : K_u * (R : ℝ) ^ ε ≤ K * (R : ℝ) ^ ε := mul_le_mul_of_nonneg_right hKu_le (by positivity)
      linarith only [h1, h2, hA]
    have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hc_pos _) ha_gt
    rw [Real.log_rpow hc_pos] at hlog
    linarith only [hlog]
  have hlogb_910 : (9 / 10 : ℝ) * Real.log (c : ℝ) ≤ Real.log (b : ℝ) := by
    have hb_gt : (c : ℝ) ^ ((1 : ℝ) - 1 / 10) < (b : ℝ) := by
      by_contra hle
      push Not at hle
      have h1 := hKu b a c hb ha hcop.symm (by omega) hle
      rw [show b * a * c = a * b * c by ring] at h1
      have h2 : K_u * (R : ℝ) ^ ε ≤ K * (R : ℝ) ^ ε := mul_le_mul_of_nonneg_right hKu_le (by positivity)
      linarith only [h1, h2, hA]
    have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hc_pos _) hb_gt
    rw [Real.log_rpow hc_pos] at hlog
    linarith only [hlog]
  -- (1) Hyper-balance: `log c - log a ≤ K * R^(ε/4)` and `log c - log b ≤ K * R^(ε/4)`
  have hgap_a : Real.log (c : ℝ) - Real.log (a : ℝ) ≤ K * (R : ℝ) ^ (ε / 4) := by
    by_cases hab : a ≤ b
    · have hrad_bc : rad (b * c) ≤ R := rad_le_of_dvd (Nat.mul_pos hb hc1) habc_pos ⟨a, by ring⟩
      have h1 := hKa a b c R ha hb hab hcop habc hR_ge2 hrad_bc
      calc Real.log (c : ℝ) - Real.log (a : ℝ)
          ≤ K_a * (R : ℝ) ^ (ε / 8) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by linarith only [h1]
        _ ≤ K_a * (R : ℝ) ^ (ε / 8) * (C_l * (R : ℝ) ^ (ε / 8)) :=
            mul_le_mul_of_nonneg_left hcl_bd (by positivity)
        _ = (K_a * C_l) * ((R : ℝ) ^ (ε / 8) * (R : ℝ) ^ (ε / 8)) := by ring
        _ = (K_a * C_l) * (R : ℝ) ^ (ε / 4) := by rw [hR_8_4]
        _ ≤ K * (R : ℝ) ^ (ε / 4) := mul_le_mul_of_nonneg_right hKaCl_le (by positivity)
    · push Not at hab
      have h2a : (c : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast (by omega : c ≤ 2 * a)
      have h1 := Real.log_le_log (by exact_mod_cast hc1) h2a
      rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : a ≠ 0))] at h1
      have hlog2 : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
      nlinarith only [h1, hlog2, hK1, hR1]
  have hgap_b : Real.log (c : ℝ) - Real.log (b : ℝ) ≤ K * (R : ℝ) ^ (ε / 4) := by
    by_cases hba : b ≤ a
    · have hrad_ac : rad (a * c) ≤ R := rad_le_of_dvd (Nat.mul_pos ha hc1) habc_pos ⟨b, by ring⟩
      have h1 := hKa b a c R hb ha hba hcop.symm (by omega) hR_ge2 hrad_ac
      calc Real.log (c : ℝ) - Real.log (b : ℝ)
          ≤ K_a * (R : ℝ) ^ (ε / 8) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by linarith only [h1]
        _ ≤ K_a * (R : ℝ) ^ (ε / 8) * (C_l * (R : ℝ) ^ (ε / 8)) :=
            mul_le_mul_of_nonneg_left hcl_bd (by positivity)
        _ = (K_a * C_l) * ((R : ℝ) ^ (ε / 8) * (R : ℝ) ^ (ε / 8)) := by ring
        _ = (K_a * C_l) * (R : ℝ) ^ (ε / 4) := by rw [hR_8_4]
        _ ≤ K * (R : ℝ) ^ (ε / 4) := mul_le_mul_of_nonneg_right hKaCl_le (by positivity)
    · push Not at hba
      have h2b : (c : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (by omega : c ≤ 2 * b)
      have h1 := Real.log_le_log (by exact_mod_cast hc1) h2b
      rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : b ≠ 0))] at h1
      have hlog2 : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
      nlinarith only [h1, hlog2, hK1, hR1]
  -- (2) Small-prime smoothness bound: `≤ (1/10) * log c`
  have hsmooth : (∑ p ∈ (a * b * c).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ (R : ℝ) ^ (ε / 4)),
      ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) ≤ (1 / 10) * Real.log (c : ℝ) := by
    have h1 := hKs a b c ((R : ℝ) ^ (ε / 4)) ha hb hcop habc (by positivity)
    have h2 : K_s * (R : ℝ) ^ (ε / 8) * (R : ℝ) ^ (ε / 4) ≤ K_s * (R : ℝ) ^ ε := by
      calc K_s * (R : ℝ) ^ (ε / 8) * (R : ℝ) ^ (ε / 4)
          = K_s * ((R : ℝ) ^ (ε / 8) * (R : ℝ) ^ (ε / 4)) := by ring
        _ ≤ K_s * (R : ℝ) ^ ε := mul_le_mul_of_nonneg_left hR_38 (by positivity)
    have h3 : K_s * (R : ℝ) ^ ε ≤ (1 / 20) * (K * (R : ℝ) ^ ε) := by
      have hnn : (0 : ℝ) ≤ (R : ℝ) ^ ε := by positivity
      nlinarith only [h20Ks_le, hnn]
    dsimp only [R] at h1 h2 h3 hA ⊢
    linarith only [h1, h2, h3, hA, hlogc_pos]
  -- (3) Number of huge primes `p > R^(ε/4)` dividing `a*b*c` is strictly `< 4 / ε`!
  set Lset := (a * b * c).primeFactors.filter (fun p : ℕ => (R : ℝ) ^ (ε / 4) < (p : ℝ))
  have hLcard : (Lset.card : ℝ) < 4 / ε := by
    by_contra hge
    push Not at hge
    have hprod_gt : ((R : ℝ) ^ (ε / 4)) ^ Lset.card < ∏ p ∈ Lset, (p : ℝ) := by
      by_cases hL0 : Lset = ∅
      · exfalso
        have h0 : (Lset.card : ℝ) = 0 := by simp [hL0]
        have : (0 : ℝ) < 4 / ε := by positivity
        linarith only [hge, h0, this]
      · have hne : Lset.Nonempty := Finset.ne_empty_iff_nonempty.mp hL0
        obtain ⟨p0, hp0⟩ := hne
        rw [← Finset.mul_prod_erase Lset _ hp0, ← Finset.prod_const, ← Finset.mul_prod_erase Lset _ hp0]
        have hlt0 : (R : ℝ) ^ (ε / 4) < (p0 : ℝ) := (Finset.mem_filter.mp hp0).2
        have hle_rest : (∏ p ∈ Lset.erase p0, (R : ℝ) ^ (ε / 4)) ≤ ∏ p ∈ Lset.erase p0, (p : ℝ) := by
          gcongr with p hp
          exact ((Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2).le
        have hpos_rest : 0 < ∏ p ∈ Lset.erase p0, (R : ℝ) ^ (ε / 4) := Finset.prod_pos fun _ _ => by positivity
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt0 hpos_rest)
          (mul_le_mul_of_nonneg_left hle_rest (Nat.cast_nonneg p0))
    have hprod_le_R : (∏ p ∈ Lset, (p : ℝ)) ≤ (R : ℝ) := by
      have hnat : ∏ p ∈ Lset, p ≤ R :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) fun p hp _ =>
          (Nat.prime_of_mem_primeFactors hp).one_lt.le
      simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hpow_ge_R : (R : ℝ) ≤ ((R : ℝ) ^ (ε / 4)) ^ Lset.card := by
      rw [← Real.rpow_natCast ((R : ℝ) ^ (ε / 4)) Lset.card, ← Real.rpow_mul hR_pos.le]
      calc (R : ℝ) = (R : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (R : ℝ) ^ ((ε / 4) * (Lset.card : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by
            have := mul_le_mul_of_nonneg_left hge (by linarith only [hε] : 0 ≤ ε / 4)
            have hcancel : (ε / 4) * (4 / ε) = 1 := by field_simp
            linarith only [this, hcancel])
    linarith only [hprod_gt, hprod_le_R, hpow_ge_R]
  -- (4) Dominant prime power on EVERY side `z ∈ {a, b, c}`!
  have hdom : ∀ z : ℕ, (z = a ∨ z = b ∨ z = c) →
      ∃ p ∈ z.primeFactors, (R : ℝ) ^ (ε / 4) < (p : ℝ) ∧
        (ε / 5) * Real.log (c : ℝ) ≤ (z.factorization p : ℝ) * Real.log (p : ℝ) := fun z hz_cases => by
    have hz1 : 1 ≤ z := by rcases hz_cases with rfl | rfl | rfl <;> omega
    have hzdvd : z ∣ a * b * c := by
      rcases hz_cases with rfl | rfl | rfl
      · exact ⟨b * c, by ring⟩
      · exact ⟨a * c, by ring⟩
      · exact ⟨a * b, by ring⟩
    have hlogz_ge : (9 / 10 : ℝ) * Real.log (c : ℝ) ≤ Real.log (z : ℝ) := by
      rcases hz_cases with rfl | rfl | rfl
      · exact hloga_910
      · exact hlogb_910
      · linarith only [hlogc_pos]
    -- Split `log z = ∑_{p | z, p ≤ R^(ε/4)} + ∑_{p | z, p > R^(ε/4)}`!
    set S_z := z.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ (R : ℝ) ^ (ε / 4))
    set L_z := z.primeFactors.filter (fun p : ℕ => (R : ℝ) ^ (ε / 4) < (p : ℝ))
    have hsplit_z : Real.log (z : ℝ) =
        (∑ p ∈ S_z, (z.factorization p : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ L_z, (z.factorization p : ℝ) * Real.log (p : ℝ)) := by
      rw [log_eq_sum_factorization_mul_log hz1]
      have hL_eq : L_z = z.primeFactors.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ (R : ℝ) ^ (ε / 4))) :=
        Finset.filter_congr fun p _ => not_le.symm
      rw [hL_eq]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hSz_le : (∑ p ∈ S_z, (z.factorization p : ℝ) * Real.log (p : ℝ)) ≤ (1 / 10) * Real.log (c : ℝ) := by
      have hsub : S_z ⊆ (a * b * c).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ (R : ℝ) ^ (ε / 4)) := fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpz, hpR⟩
        exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hzdvd (by positivity) hpz, hpR⟩
      have h1 : (∑ p ∈ S_z, (z.factorization p : ℝ) * Real.log (p : ℝ)) ≤
          ∑ p ∈ (a * b * c).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ (R : ℝ) ^ (ε / 4)),
            ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) := by
        calc ∑ p ∈ S_z, (z.factorization p : ℝ) * Real.log (p : ℝ)
            ≤ ∑ p ∈ S_z, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hle : z.factorization p ≤ (a * b * c).factorization p :=
                (Nat.factorization_le_iff_dvd (by omega : z ≠ 0) (by positivity)).mpr hzdvd p
              have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Real.log_nonneg hp_ge1)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
              have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le
              exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp_ge1)
      exact le_trans h1 hsmooth
    have hLz_ge : (4 / 5 : ℝ) * Real.log (c : ℝ) ≤ ∑ p ∈ L_z, (z.factorization p : ℝ) * Real.log (p : ℝ) := by
      linarith only [hlogz_ge, hsplit_z, hSz_le]
    have hLz_ne : L_z.Nonempty := by
      by_contra hmt
      rw [Finset.not_nonempty_iff_eq_empty] at hmt
      rw [hmt, Finset.sum_empty] at hLz_ge
      linarith only [hLz_ge, hlogc_pos]
    have hLz_card_le : (L_z.card : ℝ) < 4 / ε := by
      have hsub : L_z ⊆ Lset := fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpz, hpR⟩
        exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hzdvd (by positivity) hpz, hpR⟩
      exact lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card hsub) hLcard
    -- By pigeonhole, some `p ∈ L_z` has `v_p(z) log p ≥ (4/5 * log c) / L_z.card ≥ (ε/5) * log c`!
    by_contra hnone
    push Not at hnone
    have hsum_lt : (∑ p ∈ L_z, (z.factorization p : ℝ) * Real.log (p : ℝ)) <
        (L_z.card : ℝ) * ((ε / 5) * Real.log (c : ℝ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_lt_sum_of_nonempty hLz_ne fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpz, hpR⟩
        exact hnone p hpz hpR
    have hcard_mul : (L_z.card : ℝ) * ((ε / 5) * Real.log (c : ℝ)) ≤ (4 / 5) * Real.log (c : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hLz_card_le.le (by positivity : 0 ≤ (ε / 5) * Real.log (c : ℝ))
      have hcancel : (4 / ε) * ((ε / 5) * Real.log (c : ℝ)) = (4 / 5) * Real.log (c : ℝ) := by field_simp
      linarith only [h1, hcancel]
    linarith only [hLz_ge, hsum_lt, hcard_mul]
  exact ⟨hgap_a, hgap_b, hsmooth, hLcard, hdom⟩

end HyperbalancedReduction

/-! ## Section 3: 다변수 Lucas–유한차분 단체 유일결정 정리 (`lucas_simplex_unisolvence`) -/

section LucasSimplexUnisolvence

/-- $d$-차원 다중이항계수 $\binom{\mathbf{x}}{\mathbf{k}} := \prod_{i=1}^d \binom{x_i}{k_i}$. -/
def multiChoose {d : ℕ} (x k : Fin d → ℕ) : ℕ :=
  ∏ i : Fin d, Nat.choose (x i) (k i)

/-- 표준 $d$-차원 정수 단체 $\Delta_d(D) = \{\mathbf{k} \in \mathbb{N}^d : \sum_i k_i \le D\}$. -/
def intSimplex (d D : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (D + 1)).filter
    (fun k => (∑ i : Fin d, k i) ≤ D)

lemma mem_intSimplex {d D : ℕ} {k : Fin d → ℕ} :
    k ∈ intSimplex d D ↔ (∑ i : Fin d, k i) ≤ D := by
  simp only [intSimplex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro hsum i
  have hi : k i ≤ ∑ j : Fin d, k j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma multiChoose_self {d : ℕ} (k : Fin d → ℕ) : multiChoose k k = 1 := by
  simp [multiChoose]

lemma multiChoose_eq_zero_of_exists_lt {d : ℕ} {x k : Fin d → ℕ} (h : ∃ i, x i < k i) :
    multiChoose x k = 0 := by
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)

/-- Lucas 합동식의 단순 따름정리: 소수 $q > k$와 $x \equiv r \pmod q$ ($r < q$)에 대해
$\binom{x}{k} \equiv \binom{r}{k} \pmod q$! -/
lemma choose_modEq_of_lt_prime {q x r k : ℕ} (hq : q.Prime) (hk : k < q)
    (hxr : x % q = r) : Nat.choose x k ≡ Nat.choose r k [MOD q] := by
  have : Fact q.Prime := ⟨hq⟩
  have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := x) (k := k) (p := q)
  rw [hxr, Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk, Nat.choose_zero_right, mul_one] at h1
  exact h1

lemma multiChoose_modEq_of_lt_prime {d D q : ℕ} (hq : q.Prime) (hDq : D < q)
    {x r k : Fin d → ℕ} (hk : k ∈ intSimplex d D)
    (hxr : ∀ i, x i % q = r i) :
    multiChoose x k ≡ multiChoose r k [MOD q] := by
  dsimp only [multiChoose]
  have hprod : ∀ s : Finset (Fin d),
      (∏ i ∈ s, Nat.choose (x i) (k i)) ≡ (∏ i ∈ s, Nat.choose (r i) (k i)) [MOD q] := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hka : k a < q := lt_of_le_of_lt (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
        (mem_intSimplex.mp hk)) hDq
      exact (choose_modEq_of_lt_prime hq hka (hxr a)).mul ih
  exact hprod Finset.univ

/-- **주 정리 50.5 (`lucas_simplex_unisolvence` — 다변수 Lucas–유한차분 단체 유일결정 정리)**:
소수 $q > D$에 대해, 집합 $E \subseteq \mathbb{N}^d$가 법 $q$로 표준 $d$-단체 $\Delta_d(D)$의
모든 잉여류를 덮으면 (즉 모든 $\mathbf{r} \in \Delta_d(D)$에 대해 $\mathbf{n} \in E$가 존재하여
$\forall i,\ n_i \bmod q = r_i$), 총차수 $\le D$인 임의의 유리 이항기저 다항식
$$P(\mathbf{x}) = \sum_{\mathbf{k} \in \Delta_d(D)} c_{\mathbf{k}} \binom{\mathbf{x}}{\mathbf{k}}$$
가 $E$ 위에서 항등적으로 $0$이면 반드시 모든 $c_{\mathbf{k}} = 0$이다! -/
theorem lucas_simplex_unisolvence {d D q : ℕ} (hq : q.Prime) (hDq : D < q)
    (E : Set (Fin d → ℕ))
    (hcover : ∀ r ∈ intSimplex d D, ∃ n ∈ E, ∀ i, n i % q = r i)
    (c : (Fin d → ℕ) → ℚ)
    (hvanish : ∀ n ∈ E, (∑ k ∈ intSimplex d D, c k * (multiChoose n k : ℚ)) = 0) :
    ∀ k ∈ intSimplex d D, c k = 0 := by
  by_contra hne
  push Not at hne
  -- Clear denominators so all coefficients are integers, and factor out maximal power of `q`!
  let denProd : ℕ := ∏ k ∈ intSimplex d D, (c k).den
  have hden_pos : 0 < denProd := Finset.prod_pos fun k _ => (c k).den_pos
  let a : (Fin d → ℕ) → ℤ := fun k => if k ∈ intSimplex d D then (c k * (denProd : ℚ)).num else 0
  have ha_cast : ∀ k ∈ intSimplex d D, (a k : ℚ) = c k * (denProd : ℚ) := fun k hk => by
    dsimp only [a]; simp only [hk, ↓reduceIte]
    have hdvd : (c k).den ∣ denProd := Finset.dvd_prod_of_mem (fun j => (c j).den) hk
    obtain ⟨m, hm⟩ := hdvd
    have heq : c k * (denProd : ℚ) = ((c k).num * (m : ℤ) : ℤ) := by
      have hden_ne : ((c k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c k).den_pos.ne'
      rw [show (denProd : ℚ) = ((c k).den : ℚ) * (m : ℚ) by exact_mod_cast hm]
      rw [← mul_assoc, Rat.mul_den_eq_num]
      push_cast; ring
    rw [heq, Rat.num_intCast]
  have ha_vanish : ∀ n ∈ E, (∑ k ∈ intSimplex d D, a k * (multiChoose n k : ℤ)) = 0 := fun n hn => by
    have hq0 : ((∑ k ∈ intSimplex d D, a k * (multiChoose n k : ℤ) : ℤ) : ℚ) = 0 := by
      push_cast
      calc ∑ k ∈ intSimplex d D, (a k : ℚ) * (multiChoose n k : ℚ)
          = ∑ k ∈ intSimplex d D, (c k * (denProd : ℚ)) * (multiChoose n k : ℚ) :=
            Finset.sum_congr rfl fun k hk => by rw [ha_cast k hk]
        _ = (denProd : ℚ) * (∑ k ∈ intSimplex d D, c k * (multiChoose n k : ℚ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [hvanish n hn, mul_zero]
    exact_mod_cast hq0
  -- Find a nonzero coefficient and minimize `padicValInt q (a k)` over all nonzero `a k`!
  let nz := (intSimplex d D).filter (fun k => a k ≠ 0)
  have hnz_nonempty : nz.Nonempty := by
    obtain ⟨k0, hk0, hck0⟩ := hne
    refine ⟨k0, Finset.mem_filter.mpr ⟨hk0, fun ha0 => hck0 ?_⟩⟩
    have h1 := ha_cast k0 hk0
    rw [ha0, Int.cast_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right (Nat.cast_ne_zero.mpr hden_pos.ne')
  have : Fact q.Prime := ⟨hq⟩
  let v0 : ℕ := (nz.image (fun k => padicValInt q (a k))).min' (Finset.Nonempty.image hnz_nonempty _)
  -- Divide every `a k` by `q^v0`!
  let b : (Fin d → ℕ) → ℤ := fun k => a k / ((q : ℤ) ^ v0)
  have hqv0_dvd : ∀ k ∈ intSimplex d D, ((q : ℤ) ^ v0) ∣ a k := fun k hk => by
    by_cases hak : a k = 0
    · rw [hak]; exact dvd_zero _
    · have hk_nz : k ∈ nz := Finset.mem_filter.mpr ⟨hk, hak⟩
      have hv_le : v0 ≤ padicValInt q (a k) := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hk_nz)
      have h1 : (q : ℤ) ^ padicValInt q (a k) ∣ a k := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
        exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hak)).mpr le_rfl
      exact dvd_trans (pow_dvd_pow (q : ℤ) hv_le) h1
  have hb_mul : ∀ k ∈ intSimplex d D, ((q : ℤ) ^ v0) * b k = a k := fun k hk =>
    Int.mul_ediv_cancel' (hqv0_dvd k hk)
  have hb_vanish : ∀ n ∈ E, (∑ k ∈ intSimplex d D, b k * (multiChoose n k : ℤ)) = 0 := fun n hn => by
    have h1 : ((q : ℤ) ^ v0) * (∑ k ∈ intSimplex d D, b k * (multiChoose n k : ℤ)) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ intSimplex d D, ((q : ℤ) ^ v0) * (b k * (multiChoose n k : ℤ))
          = ∑ k ∈ intSimplex d D, (((q : ℤ) ^ v0) * b k) * (multiChoose n k : ℤ) :=
            Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k ∈ intSimplex d D, a k * (multiChoose n k : ℤ) :=
            Finset.sum_congr rfl fun k hk => by rw [hb_mul k hk]
        _ = 0 := ha_vanish n hn
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero v0 (Nat.cast_ne_zero.mpr hq.ne_zero))
  -- For every `r ∈ intSimplex d D`, `∑ k, b k * multiChoose r k ≡ 0 [ZMOD q]` by Lucas!
  have hb_mod_r : ∀ r ∈ intSimplex d D,
      (q : ℤ) ∣ (∑ k ∈ intSimplex d D, b k * (multiChoose r k : ℤ)) := fun r hr => by
    obtain ⟨n, hnE, hnr⟩ := hcover r hr
    have hsum_eq : (∑ k ∈ intSimplex d D, b k * (multiChoose n k : ℤ)) = 0 := hb_vanish n hnE
    have hdiff : (q : ℤ) ∣ (∑ k ∈ intSimplex d D, b k * ((multiChoose r k : ℤ) - (multiChoose n k : ℤ))) := by
      refine Finset.dvd_sum fun k hk => dvd_mul_of_dvd_right ?_ (b k)
      have hmod := multiChoose_modEq_of_lt_prime hq hDq hk hnr
      have hzmod : (multiChoose n k : ℤ) ≡ (multiChoose r k : ℤ) [ZMOD (q : ℤ)] :=
        Int.natCast_modEq_iff.mpr hmod
      exact Int.ModEq.dvd hzmod
    have hrew : (∑ k ∈ intSimplex d D, b k * (multiChoose r k : ℤ)) =
        (∑ k ∈ intSimplex d D, b k * ((multiChoose r k : ℤ) - (multiChoose n k : ℤ))) +
        (∑ k ∈ intSimplex d D, b k * (multiChoose n k : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew, hsum_eq, add_zero]
    exact hdiff
  -- Strong induction on `s = ∑ i, r i`: prove `(q : ℤ) ∣ b r` for ALL `r ∈ intSimplex d D`!
  have hb_dvd_all : ∀ s : ℕ, ∀ r ∈ intSimplex d D, (∑ i : Fin d, r i) = s → (q : ℤ) ∣ b r := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro r hr hrs
      have htot := hb_mod_r r hr
      -- Split `∑ k ∈ intSimplex d D` into `k = r` and `k ≠ r`!
      rw [← Finset.add_sum_erase _ _ hr, multiChoose_self, Nat.cast_one, mul_one] at htot
      have hrest : (q : ℤ) ∣ (∑ k ∈ (intSimplex d D).erase r, b k * (multiChoose r k : ℤ)) := by
        refine Finset.dvd_sum fun k hk => ?_
        have hk_mem : k ∈ intSimplex d D := Finset.mem_of_mem_erase hk
        have hk_ne : k ≠ r := Finset.ne_of_mem_erase hk
        by_cases hle : ∀ i, k i ≤ r i
        · -- Then `∑ k i < ∑ r i = s`, so IH gives `q ∣ b k`!
          have hlt_sum : (∑ i : Fin d, k i) < s := by
            rw [← hrs]
            refine Finset.sum_lt_sum (fun i _ => hle i) ?_
            by_contra hall
            push Not at hall
            exact hk_ne (funext fun i => le_antisymm (hle i) (hall i (Finset.mem_univ i)))
          exact dvd_mul_of_dvd_left (ih _ hlt_sum k hk_mem rfl) _
        · -- Otherwise `∃ i, r i < k i`, so `multiChoose r k = 0`!
          push Not at hle
          rw [multiChoose_eq_zero_of_exists_lt hle, Nat.cast_zero, mul_zero]
          exact dvd_zero _
      exact (dvd_add_left hrest).mp htot
  -- Contradiction: at the minimizer `k_min ∈ nz` of `padicValInt q (a k)`, `¬ (q : ℤ) ∣ b k_min`!
  have hv0_mem : v0 ∈ nz.image (fun k => padicValInt q (a k)) := Finset.min'_mem _ _
  obtain ⟨k_min, hk_min_nz, hk_min_v⟩ := Finset.mem_image.mp hv0_mem
  have hk_min_mem : k_min ∈ intSimplex d D := (Finset.mem_filter.mp hk_min_nz).1
  have hk_min_ne : a k_min ≠ 0 := (Finset.mem_filter.mp hk_min_nz).2
  have hqdvd_b : (q : ℤ) ∣ b k_min := hb_dvd_all _ k_min hk_min_mem rfl
  have hqsucc_dvd : ((q : ℤ) ^ (v0 + 1)) ∣ a k_min := by
    rw [pow_succ, ← hb_mul k_min hk_min_mem]
    exact mul_dvd_mul_left _ hqdvd_b
  have hle_succ : v0 + 1 ≤ padicValInt q (a k_min) := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast] at hqsucc_dvd
    exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hk_min_ne)).mp hqsucc_dvd
  omega

end LucasSimplexUnisolvence

end AbcResearch
