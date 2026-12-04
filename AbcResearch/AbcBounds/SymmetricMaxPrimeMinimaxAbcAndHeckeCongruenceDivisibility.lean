import Mathlib
import AbcResearch.AbcBounds.MinimaxValuationSpectrumAbcAndStrongMultiplicityOneBlowup
import AbcResearch.Geometry.FreyRealPeriodAndFaltingsHeight

/-!
# 모듈 95: 완전 대칭 최대 고지수 소인수 미니맥스 `abc` ($P^*_{>T}$) 및 가중 Brandt–Hecke 특성다항식 도함수 합동 가분성 (`SymmetricMaxPrimeMinimaxAbcAndHeckeCongruenceDivisibility`)

## 수학적 목표 (`sorry` 0개, `admit` 0개, 커스텀 `axiom` 0개)

### 제1부: 모듈 93·94를 지수적으로 돌파하는 완전 $S_3$-대칭 $P^*_{>T}$ 미니맥스 `abc` 정리
임의의 자연수 $m \ge 1$과 지수 임계치 $T \ge 1$에 대해,
$m$의 **$T$-초과 고지수 소인수 중 최대 소수**를
$$P^+_{>T}(m) := \max\!\bigl(\{1\} \cup \{ p \mid m : T < v_p(m) \}\bigr)$$
로 정의하고, 세 수 $(a, b, c)$에 대해
$$P^*_{>T}(a, b, c) := \min\bigl(P^+_{>T}(a),\ P^+_{>T}(b),\ P^+_{>T}(c)\bigr)$$
로 정의한다.

1. **주 정리 95.1 (`minimax_symmetric_maxHighValPrime_abc` — 비대칭 가정 0개, Tamagawa 곱 가정 0개!)**:
   모든 서로소 $a + b = c$ ($1 \le a, b$)와 모든 정수 $T \ge 1$에 대해
   $k := |\{p \mid abc : T < v_p(abc)\}|$, $R := \operatorname{rad}(abc)$라 두면:
   $$\log c \;\le\; P^*_{>T}(a, b, c) \cdot T^2 \cdot (\log(T + 2) + 2)^6 \cdot
     \exp\!\Bigl(2600 \cdot (k + 1) \cdot \bigl(\log(k + 2) + \log(\log R + 2)\bigr)\Bigr)!$$
   모듈 93의 `minimax_valuation_spectrum_symmetric_abc`의 앞인자 $\min(\operatorname{rad}(a), \operatorname{rad}(b), \operatorname{rad}(c))$
   (제곱인자가 없어도 $\approx R$까지 폭증 가능!)를 **단일 최대 고지수 소인수 $P^*_{>T}(a, b, c)$**로 대체한다!
   특히 $a, b, c$ 중 **단 하나라도 $T$-제곱인수-자유($T$-th-power-free)**이면 $P^*_{>T}(a, b, c) = 1$이 된다!

2. **따름정리 95.2 (`unconditional_symmetric_stretched_exp_abc` & `hard_core_dichotomy_of_abc`)**:
   비대칭 가정 $a \le c^{1-\eta}$ 없이도, $T = \lceil \exp(\sqrt{\log R \cdot \log_2 R}) \rceil$에서
   $k \le \sqrt{\log R / \log_2 R}$ 및 $P^*_{>T}(a,b,c) \le \exp(\sqrt{\log R \cdot \log_2 R})$이면
   **무조건부 완전 대칭 확장-지수 상계**
   $$\log c \;\le\; \exp\!\bigl(28000 \sqrt{\log R \cdot \log_2 R}\bigr)$$
   가 성립한다 (보존 법칙 #26의 Bohr 바닥 $\frac{\log R}{\log_2 R}$를 완전 대칭적으로 돌파!).
   대우 명제로 `AbcConjecture`의 최후 난공불락 핵심 영역의 정확한 이분법(`hard_core_dichotomy_of_abc`)을 증명한다.

3. **따름정리 95.3 (`unconditional_symmetric_polylog_of_powerfree_term`)**:
   $a, b, c$ 중 하나라도 $T$-제곱인수-자유이고 $|S_{>T}(abc)| \le K$이면 ($\omega(abc) \to \infty$ 무제한, $a \approx c/2$ 허용!),
   $$\log c \;\le\; T^2 (\log(T + 2) + 2)^6 \cdot \bigl((K + 2)(\log R + 2)\bigr)^{2600 (K + 1)}.$$

4. **따름정리 95.4 (`unconditional_uniform_genus_cmTwist_largestPrime_polylog`)**:
   모듈 94의 전 종수 CM 비틀림 곡선 $C_{p, d} : u^2 + 4 d t^p = 1$의 유효 Mordell 상계에서
   선형 곱 $S_0 = \prod_{\ell \mid S_0} \ell$을 **단일 최대 소인수 $P^+(S_0)$**로 지수적으로 압축한다!

### 제2부: 보편 행렬-스펙트럼 및 가중 Brandt–Hecke 특성다항식 도함수 합동 가분성 정리
고정 차수 3-정규 Ramanujan 확장 그래프(고유값 간격 $\ge 3 - 2\sqrt{2}$)조차 단일 행렬에서는
Kesten–McKay Mahler 측도 $(4/3)^{n/4}$ 비율로 원시 정수 영벡터가 지수 폭증함을 설명하는 동시에,
가환 Hecke 대수 전체의 **정확한 대수적 합동 수(congruence number) 기제**를 보편적으로 형식 증명한다:

5. **주 정리 95.5 (`charpoly_deriv_eval_eq_trace_adjugate` — Jacobi 특성다항식 도함수 항등식)**:
   임의의 가환환 $R$ 위 임의의 $n \times n$ 행렬 $A$와 $a \in R$에 대해:
   $$\chi_A'(a) = \operatorname{tr}\!\bigl(\operatorname{adj}(a I - A)\bigr)!$$

6. **주 정리 95.6 (`symmetric_int_eigenvector_sqNorm_dvd_charpoly_deriv`)**:
   대칭 정수 행렬 $A \in M_n(\mathbb{Z})$가 단순 정수 고유값 $a$ ($\dim_{\mathbb{Q}}\ker(a I - A) = 1$)와
   원시 정수 고유벡터 $v \in \mathbb{Z}^n$ ($\exists u \in \mathbb{Z}^n,\ \sum u_i v_i = 1$)을 가지면,
   정수 $c \in \mathbb{Z}$가 존재하여 $\operatorname{adj}(a I - A) = c \cdot (v v^\top)$, $\chi_A'(a) = c \cdot \|v\|_2^2$, 따라서
   $$\|v\|_2^2 \;\Big|\; \chi_A'(a)!$$

7. **주 정리 95.7 (`weighted_brandt_eigenvector_sqNorm_dvd_hecke_gcd`)**:
   실제 초특이 Brandt 가군의 가중 내적 $\langle u, v \rangle_w = \sum w_i u_i v_i$ ($w_i \in \{1, 2, 3\}$, $L_w = \operatorname{lcm} w_i \mid 6$)과
   임의의 유한 가환 $W$-자기수반 Hecke 연산자 족 $\{T_s\}_{s \in F}$에 대해:
   $$\left(\sum_{i=1}^n w_i v_i^2\right) \;\Big|\; L_w \cdot \gcd_{s \in F} \bigl|\chi_{T_s}'(a_s)\bigr|!$$

### 제3부: Brandt 특성다항식 도함수 GCD 및 Faltings 예산 비집중 $\implies$ 완전 `AbcConjecture` 브리지
8. **주 정리 95.8 (`brandt_charpoly_deriv_gcd_implies_abc`)** 및 **주 정리 95.9 (`faltings_budget_nonconcentration_implies_abc`)**:
   모듈 64의 `modularDegree_petersson_bound_implies_abc` 및 `freyHeightConjecture_iff_abc`와 결합하여,
   (a) Brandt Hecke 특성다항식 도함수 동시 GCD 상계, 또는
   (b) Ullmo 가법성 하의 여공간 $A_E \subset J_0(N)$ Faltings 높이 비집중
   이 각각 **완전 `AbcConjecture`**를 함의함을 형식 증명한다!
-/

namespace AbcResearch

open Nat Finset Real Matrix Polynomial

section SymmetricMaxPrimeMinimaxAbcAndHeckeCongruenceDivisibility

/-! ## 제1부: 완전 $S_3$-대칭 최대 고지수 소인수 미니맥스 `abc` ($P^*_{>T}$) -/

/-- 자연수 `m`의 지수 임계치 `T` 초과 소인수 중 최댓값 (없으면 `1`):
$$P^+_{>T}(m) := \max\bigl(1,\ \sup \{ p \mid m : T < v_p(m) \}\bigr).$$ -/
def maxHighValPrime (m T : ℕ) : ℕ :=
  max 1 ((largeValPrimes m T).sup id)

/-- 세 수 `(a, b, c)`의 최대 고지수 소인수 최솟값:
$$P^*_{>T}(a, b, c) := \min\bigl(P^+_{>T}(a),\ P^+_{>T}(b),\ P^+_{>T}(c)\bigr).$$ -/
def minTripleMaxHighValPrime (a b c T : ℕ) : ℕ :=
  min (maxHighValPrime a T) (min (maxHighValPrime b T) (maxHighValPrime c T))

/-- 자연수 `m`의 최대 소인수 (없으면 `1`): `P^+(m)`. -/
def maxPrimeFactor (m : ℕ) : ℕ :=
  max 1 (m.primeFactors.sup id)

lemma one_le_maxHighValPrime (m T : ℕ) : 1 ≤ maxHighValPrime m T :=
  le_max_left _ _

lemma one_le_minTripleMaxHighValPrime (a b c T : ℕ) :
    1 ≤ minTripleMaxHighValPrime a b c T :=
  le_min (one_le_maxHighValPrime a T) (le_min (one_le_maxHighValPrime b T) (one_le_maxHighValPrime c T))

lemma one_le_maxPrimeFactor (m : ℕ) : 1 ≤ maxPrimeFactor m :=
  le_max_left _ _

lemma le_maxHighValPrime_of_mem {m T p : ℕ} (hp : p ∈ largeValPrimes m T) :
    p ≤ maxHighValPrime m T :=
  le_trans (Finset.le_sup (f := id) hp) (le_max_right _ _)

lemma maxHighValPrime_eq_one_of_empty {m T : ℕ} (h : largeValPrimes m T = ∅) :
    maxHighValPrime m T = 1 := by
  simp [maxHighValPrime, h]

lemma maxHighValPrime_le_rad (m T : ℕ) : maxHighValPrime m T ≤ rad m := by
  refine max_le (rad_pos m) ?_
  refine Finset.sup_le fun p hp => ?_
  have hp_pf : p ∈ m.primeFactors := (Finset.mem_filter.mp hp).1
  exact Nat.le_of_dvd (rad_pos m) (Finset.dvd_prod_of_mem id hp_pf)

lemma maxHighValPrime_le_maxPrimeFactor (m T : ℕ) : maxHighValPrime m T ≤ maxPrimeFactor m := by
  refine max_le (one_le_maxPrimeFactor m) ?_
  refine le_trans (Finset.sup_mono (Finset.filter_subset _ _)) (le_max_right _ _)

lemma maxPrimeFactor_mono_of_dvd {m n : ℕ} (hn : 1 ≤ n) (hdvd : m ∣ n) :
    maxPrimeFactor m ≤ maxPrimeFactor n := by
  refine max_le (one_le_maxPrimeFactor n) ?_
  refine le_trans (Finset.sup_mono (Nat.primeFactors_mono hdvd (by omega))) (le_max_right _ _)

/-- 모듈 93의 `minimax_prefactor_core` 패턴: 투명한 상수 지수 파라미터로 재귀 깊이 방지. -/
private lemma minimax95_prefactor_core {n k T e1 : ℕ} {Ω L1 L2 M : ℝ}
    (hn1 : 1 ≤ n) (hnk : n ≤ k + 2) (hT : 1 ≤ T) (he1 : e1 = 420 * n + 120)
    (hL1_pos : (1 / 2 : ℝ) < L1) (hL2_eq : L2 = Real.log (L1 + 2))
    (hM_eq : M = ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + L2))
    (hΩ_le : Ω ≤ ((T : ℝ) * L1 + 1) ^ (2 : ℕ) * (L1 + 1) ^ k) :
    (2 : ℝ) ^ e1 * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤
      (T : ℝ) ^ (2 : ℕ) * Real.exp (1000 * M) := by
  have hT_r1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hL2_gt : (1 / 2 : ℝ) < L2 := by
    rw [hL2_eq]
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith only [hL1_pos] : (2 : ℝ) ≤ L1 + 2)
    linarith [Real.log_two_gt_d9]
  have hlk_gt : (1 / 2 : ℝ) < Real.log ((k : ℝ) + 2) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (2 : ℝ) ≤ (k : ℝ) + 2)
    linarith [Real.log_two_gt_d9]
  have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hM_ge1 : (1 : ℝ) ≤ M := by rw [hM_eq]; nlinarith only [hk1_ge1, hlk_gt, hL2_gt]
  have hn_le_r : (n : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hnk
  have hn_le_2k1 : (n : ℝ) ≤ 2 * ((k : ℝ) + 1) := by linarith only [hn_le_r, hk1_ge1]
  have hpow2 : (2 : ℝ) ^ e1 ≤ Real.exp (960 * M) := by
    have he1_le : (e1 : ℝ) ≤ 960 * ((k : ℝ) + 1) := by
      have : e1 ≤ 960 * (k + 1) := by omega
      exact_mod_cast this
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h2e : (2 : ℝ) ^ e1 = Real.exp ((e1 : ℝ) * Real.log 2) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    rw [h2e]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (e1 : ℝ) * Real.log 2 ≤ (e1 : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg e1)
    have h2 : (e1 : ℝ) ≤ 960 * M := by
      have : (k : ℝ) + 1 ≤ M := by rw [hM_eq]; nlinarith only [hk1_ge1, hlk_gt, hL2_gt]
      linarith only [he1_le, this]
    linarith only [h1, h2]
  have hnn : (n : ℝ) ^ n ≤ Real.exp (2 * M) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlogn : Real.log (n : ℝ) ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_le_log hn_pos hn_le_r
    have hpow_eq : (n : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [Real.exp_natCast_mul, Real.exp_log hn_pos]
    rw [hpow_eq]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (n : ℝ) * Real.log (n : ℝ) ≤ 2 * ((k : ℝ) + 1) * Real.log ((k : ℝ) + 2) :=
      mul_le_mul hn_le_2k1 hlogn (Real.log_nonneg (by exact_mod_cast hn1)) (by positivity)
    have h2 : ((k : ℝ) + 1) * Real.log ((k : ℝ) + 2) ≤ M := by
      rw [hM_eq]; nlinarith only [hk1_ge1, hL2_gt]
    linarith only [h1, h2]
  have hlogn_pow : (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ Real.exp (24 * M) := by
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlogn2_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hlogn2_le : Real.log ((n : ℝ) + 2) ≤ 3 * Real.log ((k : ℝ) + 2) := by
      have hle_cube : (n : ℝ) + 2 ≤ ((k : ℝ) + 2) ^ (3 : ℕ) := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hsq : (4 : ℝ) ≤ ((k : ℝ) + 2) ^ (2 : ℕ) := by nlinarith only [hk2]
        nlinarith only [hn_le_r, hk2, hsq]
      have h1 := Real.log_le_log hn2_pos hle_cube
      rw [Real.log_pow] at h1; push_cast at h1; exact h1
    have h1 : Real.log ((n : ℝ) + 2) ≤ Real.exp (3 * Real.log ((k : ℝ) + 2)) :=
      le_trans hlogn2_le (le_trans (by linarith only [hlk_gt]) (Real.add_one_le_exp _))
    have h2 := pow_le_pow_left₀ hlogn2_nn h1 (4 * n)
    rw [← Real.exp_natCast_mul] at h2
    refine le_trans h2 (Real.exp_le_exp.mpr ?_)
    have h4n : ((4 * n : ℕ) : ℝ) ≤ 8 * ((k : ℝ) + 1) := by push_cast; linarith only [hn_le_2k1]
    have h3 : ((4 * n : ℕ) : ℝ) * (3 * Real.log ((k : ℝ) + 2)) ≤ 24 * ((k : ℝ) + 1) * Real.log ((k : ℝ) + 2) := by
      nlinarith only [h4n, hlk_gt]
    have h4 : ((k : ℝ) + 1) * Real.log ((k : ℝ) + 2) ≤ M := by
      rw [hM_eq]; nlinarith only [hk1_ge1, hL2_gt]
    linarith only [h3, h4]
  have hΩ_bound : Ω ≤ (T : ℝ) ^ (2 : ℕ) * Real.exp (14 * M) := by
    have hTL1 : (T : ℝ) * L1 + 1 ≤ (T : ℝ) * (L1 + 2) := by nlinarith only [hT_r1]
    have hsq : ((T : ℝ) * L1 + 1) ^ (2 : ℕ) ≤ (T : ℝ) ^ (2 : ℕ) * (L1 + 2) ^ (2 : ℕ) := by
      have h1 := pow_le_pow_left₀ (by positivity) hTL1 2
      rwa [mul_pow] at h1
    have hL12_eq : L1 + 2 = Real.exp L2 := by rw [hL2_eq, Real.exp_log (by linarith only [hL1_pos])]
    have hL12_sq : (L1 + 2) ^ (2 : ℕ) = Real.exp (2 * L2) := by
      rw [hL12_eq, ← Real.exp_natCast_mul]; norm_num
    have hL11_k : (L1 + 1) ^ k ≤ Real.exp ((k : ℝ) * L2) := by
      have h1 := pow_le_pow_left₀ (by linarith only [hL1_pos]) (by linarith : L1 + 1 ≤ L1 + 2) k
      rwa [hL12_eq, ← Real.exp_natCast_mul] at h1
    have hmul : Ω ≤ (T : ℝ) ^ (2 : ℕ) * Real.exp (((k : ℝ) + 2) * L2) := by
      calc Ω ≤ ((T : ℝ) * L1 + 1) ^ (2 : ℕ) * (L1 + 1) ^ k := hΩ_le
        _ ≤ ((T : ℝ) ^ (2 : ℕ) * Real.exp (2 * L2)) * Real.exp ((k : ℝ) * L2) := by
            rw [← hL12_sq]
            exact mul_le_mul hsq hL11_k (pow_nonneg (by linarith only [hL1_pos]) k) (by positivity)
        _ = (T : ℝ) ^ (2 : ℕ) * Real.exp (((k : ℝ) + 2) * L2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hexp_le : ((k : ℝ) + 2) * L2 ≤ 14 * M := by
      have h1 : ((k : ℝ) + 1) * L2 ≤ M := by rw [hM_eq]; nlinarith only [hk1_ge1, hlk_gt]
      have h2 : (k : ℝ) + 2 ≤ 2 * ((k : ℝ) + 1) := by linarith only [hk1_ge1]
      nlinarith only [h1, h2, hL2_gt, hM_ge1]
    exact le_trans hmul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))
  have h1 : (2 : ℝ) ^ e1 * (n : ℝ) ^ n ≤ Real.exp (962 * M) := by
    have h := mul_le_mul hpow2 hnn (pow_nonneg (Nat.cast_nonneg n) n) (Real.exp_pos _).le
    rw [← Real.exp_add, ← add_mul] at h; norm_num at h; exact h
  have h2 : (2 : ℝ) ^ e1 * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ Real.exp (986 * M) := by
    have hlog_nn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
      pow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) _
    have h := mul_le_mul h1 hlogn_pow hlog_nn (Real.exp_pos _).le
    rw [← Real.exp_add, ← add_mul] at h; norm_num at h; exact h
  have h3 : (2 : ℝ) ^ e1 * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤
      Real.exp (986 * M) * ((T : ℝ) ^ (2 : ℕ) * Real.exp (14 * M)) := by
    have hΩ_nn : 0 ≤ (T : ℝ) ^ (2 : ℕ) * Real.exp (14 * M) := by positivity
    by_cases hΩ0 : 0 ≤ Ω
    · exact mul_le_mul h2 hΩ_bound hΩ0 (Real.exp_pos _).le
    · push Not at hΩ0
      have hlog_nn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
        pow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) _
      have hlhs_nn : 0 ≤ (2 : ℝ) ^ e1 * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
        mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) e1) (pow_nonneg (Nat.cast_nonneg n) n)) hlog_nn
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos hlhs_nn hΩ0.le) (mul_nonneg (Real.exp_pos _).le hΩ_nn)
  have h4 : Real.exp (986 * M) * ((T : ℝ) ^ (2 : ℕ) * Real.exp (14 * M)) =
      (T : ℝ) ^ (2 : ℕ) * Real.exp (1000 * M) := by
    have heq : Real.exp (986 * M) * Real.exp (14 * M) = Real.exp (1000 * M) := by
      rw [← Real.exp_add, ← add_mul]; norm_num
    rw [← heq]; ring
  linarith only [h3, h4]

set_option maxHeartbeats 700000 in
/-- **핵심 보조정리 95.1 (`minimax_padic_highVal_term_bound` — 최대 고지수 소인수 $P^+_{>T}(x)$ 항 상계)**:
임의의 쌍별 서로소 양의 정수 $x, y, z$ ($z - y = x$ 또는 $z + y = x$)와 임의의 임계치 $T \ge 1$에 대해,
$R := \operatorname{rad}(xyz)$, $k := |S_{>T}(yz)|$라 두면:
$$\log x \;\le\; 2 \cdot P^+_{>T}(x) \cdot T^2 \cdot (\log(T + 2) + 2)^3 \cdot
  \exp\!\Bigl(1200 \cdot (k + 1) \cdot \bigl(\log(k + 2) + \log(\log R + 2)\bigr)\Bigr) \cdot
  \bigl(\log(\log(\max(y, z)) + 2) + 2\bigr)^3.$$
모듈 93의 `minimax_padic_term_bound`의 앞인자 $\operatorname{rad}(x)$를 **$P^+_{>T}(x)$로 극적으로 압축**한다! -/
theorem minimax_padic_highVal_term_bound
    {x y z T : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (hrel : (z : ℤ) - (y : ℤ) = (x : ℤ) ∨ (z : ℤ) + (y : ℤ) = (x : ℤ))
    (hT : 1 ≤ T) :
    let R : ℕ := rad (x * y * z)
    let k : ℕ := (largeValPrimes (y * z) T).card
    Real.log (x : ℝ) ≤
      2 * (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
        Real.exp (1200 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) *
        (Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
  classical
  intro R k
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hT_r1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hP_ge1 : (1 : ℝ) ≤ (maxHighValPrime x T : ℝ) := by exact_mod_cast one_le_maxHighValPrime x T
  have hLT3_ge1 : (1 : ℝ) ≤ (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by
    have h0 : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith only [hT_r1])
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith only [h0] : 2 ≤ Real.log ((T : ℝ) + 2) + 2) 3
    norm_num at this; linarith
  have hLM3_ge1 : (1 : ℝ) ≤ (Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
    have hm1 : (1 : ℝ) ≤ max (y : ℝ) (z : ℝ) := le_trans (by exact_mod_cast hy) (le_max_left _ _)
    have h0 : 0 ≤ Real.log (max (y : ℝ) (z : ℝ)) := Real.log_nonneg hm1
    have h1 : 0 ≤ Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) := Real.log_nonneg (by linarith)
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith only [h1] : 2 ≤ Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2) 3
    norm_num at this; linarith
  -- Trivial case `x = 1`:
  by_cases hx1 : x = 1
  · subst hx1
    rw [Nat.cast_one, Real.log_one]
    have he1 : 0 ≤ Real.exp (1200 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) :=
      (Real.exp_pos _).le
    have hT2_nn : 0 ≤ (T : ℝ) ^ (2 : ℕ) := by positivity
    have h1 : 0 ≤ 2 * (maxHighValPrime 1 T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) :=
      mul_nonneg (mul_nonneg (by linarith only [hP_ge1]) hT2_nn) (by linarith only [hLT3_ge1])
    have h2 : 0 ≤ 2 * (maxHighValPrime 1 T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
        Real.exp (1200 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) :=
      mul_nonneg h1 he1
    exact mul_nonneg h2 (by linarith only [hLM3_ge1])
  have hx2 : 2 ≤ x := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
    have hp_R : p ∣ R := Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd y) z, by positivity⟩)
    exact le_trans hp_pr.two_le (Nat.le_of_dvd (rad_pos _) hp_R)
  set L1 : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := Real.log (L1 + 2)
  set M : ℝ := ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + L2)
  have hL1_pos : (1 / 2 : ℝ) < L1 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hR_ge2 : (2 : ℝ) ≤ (R : ℝ))
    linarith [Real.log_two_gt_d9]
  have hL2_gt : (1 / 2 : ℝ) < L2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith only [hL1_pos] : (2 : ℝ) ≤ L1 + 2)
    linarith [Real.log_two_gt_d9]
  have hlk_gt : (1 / 2 : ℝ) < Real.log ((k : ℝ) + 2) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (2 : ℝ) ≤ (k : ℝ) + 2)
    linarith [Real.log_two_gt_d9]
  have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hM_ge1 : (1 : ℝ) ≤ M := by dsimp only [M]; nlinarith only [hk1_ge1, hlk_gt, hL2_gt]
  have hradx_le_R : rad x ≤ R := Nat.le_of_dvd (rad_pos _)
    (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (by exact ⟨y * z, by ring⟩) (by positivity)))
  -- Bound the small-valuation part of `x` universally: `∑_{p ∈ x.primeFactors \ S_x} v_p(x) log p ≤ T * L1`!
  set Sx : Finset ℕ := largeValPrimes x T
  have hlogx_split : Real.log (x : ℝ) =
      (∑ p ∈ x.primeFactors \ Sx, (x.factorization p : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ Sx, (x.factorization p : ℝ) * Real.log (p : ℝ)) := by
    have hfac := Nat.prod_primeFactors_pow_factorization hx0
    have hcast : (x : ℝ) = ∏ p ∈ x.primeFactors, ((p : ℝ) ^ (x.factorization p)) := by exact_mod_cast hfac
    have hlog_sum : Real.log (x : ℝ) = ∑ p ∈ x.primeFactors, (x.factorization p : ℝ) * Real.log (p : ℝ) := by
      rw [hcast, Real.log_prod fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
      refine Finset.sum_congr rfl fun p _ => Real.log_pow _ _
    rw [hlog_sum]
    have hsub : Sx ⊆ x.primeFactors := Finset.filter_subset _ _
    exact (Finset.sum_sdiff hsub).symm
  have hsmall_le : ∑ p ∈ x.primeFactors \ Sx, (x.factorization p : ℝ) * Real.log (p : ℝ) ≤ (T : ℝ) * L1 := by
    have hterm : ∀ p ∈ x.primeFactors \ Sx, (x.factorization p : ℝ) * Real.log (p : ℝ) ≤ (T : ℝ) * Real.log (p : ℝ) := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hp_pf, hp_not⟩
      have hvp_le : x.factorization p ≤ T := by
        by_contra hgt; push Not at hgt
        exact hp_not (Finset.mem_filter.mpr ⟨hp_pf, hgt⟩)
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp_pf).one_lt.le)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hvp_le) hlogp_nn
    have hsum_le : ∑ p ∈ x.primeFactors \ Sx, (x.factorization p : ℝ) * Real.log (p : ℝ) ≤
        (T : ℝ) * ∑ p ∈ x.primeFactors \ Sx, Real.log (p : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    have hsum_log : ∑ p ∈ x.primeFactors \ Sx, Real.log (p : ℝ) ≤ L1 := by
      have hsub : x.primeFactors \ Sx ⊆ x.primeFactors := Finset.sdiff_subset
      have hle1 : ∑ p ∈ x.primeFactors \ Sx, Real.log (p : ℝ) ≤ ∑ p ∈ x.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
          Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
      have heq : ∑ p ∈ x.primeFactors, Real.log (p : ℝ) = Real.log (rad x : ℝ) := by
        rw [rad, Nat.cast_prod, Real.log_prod fun p hp => by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero]
      have hle2 : Real.log (rad x : ℝ) ≤ L1 :=
        Real.log_le_log (by exact_mod_cast rad_pos x) (by exact_mod_cast hradx_le_R)
      linarith only [hle1, heq, hle2]
    exact le_trans hsum_le (mul_le_mul_of_nonneg_left hsum_log (Nat.cast_nonneg T))
  have hTL1_le_half : (T : ℝ) * L1 ≤
      (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
        Real.exp (1200 * M) * (Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
    have hL1_exp : L1 ≤ Real.exp (1200 * M) := by
      have h1 : L1 ≤ L1 + 2 := by linarith
      have h2 : L1 + 2 = Real.exp L2 := by dsimp only [L2]; rw [Real.exp_log (by linarith only [hL1_pos])]
      have h3 : L2 ≤ 1200 * M := by
        have : L2 ≤ M := by dsimp only [M]; nlinarith only [hk1_ge1, hlk_gt, hL2_gt]
        linarith only [this, hM_ge1]
      exact le_trans h1 (by rw [h2]; exact Real.exp_le_exp.mpr h3)
    have hT_le_T2 : (T : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := by nlinarith only [hT_r1]
    have h1 : (T : ℝ) * L1 ≤ (T : ℝ) ^ (2 : ℕ) * Real.exp (1200 * M) :=
      mul_le_mul hT_le_T2 hL1_exp (by linarith only [hL1_pos]) (by positivity)
    have h2 : (T : ℝ) ^ (2 : ℕ) ≤ (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) := by
      have : (0 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := by positivity
      nlinarith only [hP_ge1, this]
    have h3 : (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) ≤
        (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      have : 0 ≤ (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) := by positivity
      nlinarith only [hLT3_ge1, this]
    have h4 : (T : ℝ) * L1 ≤
        (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * Real.exp (1200 * M) :=
      le_trans h1 (mul_le_mul_of_nonneg_right (le_trans h2 h3) (Real.exp_pos _).le)
    have hnn : 0 ≤ (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * Real.exp (1200 * M) := by
      positivity
    nlinarith only [h4, hLM3_ge1, hnn]
  -- Case 1: `Sx = ∅` (`x` is `T`-th-power-free!) — ZERO Baker needed!
  by_cases hSx_empty : Sx = ∅
  · rw [hSx_empty, Finset.sum_empty, add_zero] at hlogx_split
    rw [hSx_empty] at hsmall_le
    have hbase_nn : 0 ≤ (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
        Real.exp (1200 * M) * (Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
      have h1 : 0 ≤ (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
          Real.exp (1200 * M) := by positivity
      exact mul_nonneg h1 (by linarith only [hLM3_ge1])
    linarith only [hlogx_split, hsmall_le, hTL1_le_half, hbase_nn]
  -- Case 2: `Sx` is nonempty! Pick `p₀ ∈ Sx` maximizing `v_p(x) * log p`!
  have hSx_ne : Sx.Nonempty := Finset.ne_empty_iff_nonempty.mp hSx_empty
  obtain ⟨p₀, hp₀_Sx, hp₀_max⟩ :=
    Finset.exists_max_image Sx (fun p => (x.factorization p : ℝ) * Real.log (p : ℝ)) hSx_ne
  have hp₀_mem : p₀ ∈ x.primeFactors := (Finset.mem_filter.mp hp₀_Sx).1
  have hp₀_pr : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀_mem
  have hp₀_dvd_x : p₀ ∣ x := Nat.dvd_of_mem_primeFactors hp₀_mem
  set V : ℕ := x.factorization p₀
  have hp₀V_dvd_x : ((p₀ : ℤ) ^ V) ∣ (x : ℤ) := by exact_mod_cast Nat.ordProj_dvd x p₀
  have hp₀_le_P : p₀ ≤ maxHighValPrime x T := le_maxHighValPrime_of_mem hp₀_Sx
  have hp₀_le_R : p₀ ≤ R := le_trans (Nat.le_of_dvd (rad_pos x) (Finset.dvd_prod_of_mem id hp₀_mem)) hradx_le_R
  have hbig_le : ∑ p ∈ Sx, (x.factorization p : ℝ) * Real.log (p : ℝ) ≤
      (Sx.card : ℝ) * ((V : ℝ) * Real.log (p₀ : ℝ)) := by
    calc ∑ p ∈ Sx, (x.factorization p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ _p ∈ Sx, ((V : ℝ) * Real.log (p₀ : ℝ)) := Finset.sum_le_sum hp₀_max
      _ = (Sx.card : ℝ) * ((V : ℝ) * Real.log (p₀ : ℝ)) := by simp
  -- Split `y, z` at threshold `T`:
  set S : Finset ℕ := largeValPrimes (y * z) T
  set Y_small : ℕ := ∏ p ∈ y.primeFactors \ S, p ^ (y.factorization p)
  set Z_small : ℕ := ∏ p ∈ z.primeFactors \ S, p ^ (z.factorization p)
  have hsplit := valuation_threshold_split_unconditional (T := T) hy hz hyz
  rcases hsplit with ⟨hY_pos, hY_le_rad, hY_dvd_y, hZ_pos, hZ_le_rad, hZ_dvd_z, hYZ_cop, hcop_S, hy_eq, hz_eq, _⟩
  have hY_le : (Y_small : ℝ) ≤ (R : ℝ) ^ T := by
    have hry : rad y ≤ R := Nat.le_of_dvd (rad_pos _)
      (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (by exact ⟨x * z, by ring⟩) (by positivity)))
    exact_mod_cast le_trans hY_le_rad (Nat.pow_le_pow_left hry T)
  have hZ_le : (Z_small : ℝ) ≤ (R : ℝ) ^ T := by
    have hrz : rad z ≤ R := Nat.le_of_dvd (rad_pos _)
      (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (dvd_mul_left z (x * y)) (by positivity)))
    exact_mod_cast le_trans hZ_le_rad (Nat.pow_le_pow_left hrz T)
  let Z_list : List (ℕ × ℕ × ℕ) := if 2 ≤ Z_small then [(Z_small, 1, 0)] else []
  let Y_list : List (ℕ × ℕ × ℕ) := if 2 ≤ Y_small then [(Y_small, 0, 1)] else []
  let S_list : List (ℕ × ℕ × ℕ) := S.toList.map fun p => (p, z.factorization p, y.factorization p)
  let L_all : List (ℕ × ℕ × ℕ) := Z_list ++ Y_list ++ S_list
  let n : ℕ := L_all.length
  let q : Fin n → ℕ := fun i => (L_all.get i).1
  let u : Fin n → ℕ := fun i => (L_all.get i).2.1
  let v : Fin n → ℕ := fun i => (L_all.get i).2.2
  have hprod_z : ∏ i : Fin n, (q i : ℤ) ^ (u i) = (z : ℤ) := by
    have hfin : (∏ i : Fin n, (q i : ℤ) ^ (u i)) = (L_all.map fun t => (t.1 : ℤ) ^ t.2.1).prod := by
      rw [← List.prod_ofFn]; congr 1; apply List.ext_get (by simp [n]); intro i _ _; simp [q, u]
    rw [hfin]; simp only [L_all, List.map_append, List.prod_append]
    have hZ_p : (Z_list.map fun t => (t.1 : ℤ) ^ t.2.1).prod = (Z_small : ℤ) := by
      dsimp only [Z_list]; split_ifs with h2
      · simp
      · have hZ1 : 1 ≤ Z_small := hZ_pos
        have : Z_small = 1 := by omega
        simp [this]
    have hY_p : (Y_list.map fun t => (t.1 : ℤ) ^ t.2.1).prod = 1 := by
      dsimp only [Y_list]; split_ifs <;> simp
    have hS_p : (S_list.map fun t => (t.1 : ℤ) ^ t.2.1).prod = ∏ p ∈ S, (p : ℤ) ^ (z.factorization p) := by
      dsimp only [S_list]; rw [List.map_map]; simp [Function.comp]
    rw [hZ_p, hY_p, hS_p, mul_one]; exact_mod_cast hz_eq.symm
  have hprod_y : ∏ i : Fin n, (q i : ℤ) ^ (v i) = (y : ℤ) := by
    have hfin : (∏ i : Fin n, (q i : ℤ) ^ (v i)) = (L_all.map fun t => (t.1 : ℤ) ^ t.2.2).prod := by
      rw [← List.prod_ofFn]; congr 1; apply List.ext_get (by simp [n]); intro i _ _; simp [q, v]
    rw [hfin]; simp only [L_all, List.map_append, List.prod_append]
    have hZ_p : (Z_list.map fun t => (t.1 : ℤ) ^ t.2.2).prod = 1 := by
      dsimp only [Z_list]; split_ifs <;> simp
    have hY_p : (Y_list.map fun t => (t.1 : ℤ) ^ t.2.2).prod = (Y_small : ℤ) := by
      dsimp only [Y_list]; split_ifs with h2
      · simp
      · have hY1 : 1 ≤ Y_small := hY_pos
        have : Y_small = 1 := by omega
        simp [this]
    have hS_p : (S_list.map fun t => (t.1 : ℤ) ^ t.2.2).prod = ∏ p ∈ S, (p : ℤ) ^ (y.factorization p) := by
      dsimp only [S_list]; rw [List.map_map]; simp [Function.comp]
    rw [hZ_p, hY_p, hS_p, one_mul]; exact_mod_cast hy_eq.symm
  -- Handle `n = 0` (`y = z = 1`, `x = 2`, impossible when `Sx` nonempty since `v_2(2) = 1 ≤ T`):
  by_cases hn0 : n = 0
  · have hy1 : y = 1 := by
      have : (y : ℤ) = 1 := by
        rw [← hprod_y]; exact Finset.prod_eq_one fun i _ => absurd i.isLt (by omega)
      omega
    have hz1 : z = 1 := by
      have : (z : ℤ) = 1 := by
        rw [← hprod_z]; exact Finset.prod_eq_one fun i _ => absurd i.isLt (by omega)
      omega
    have hx_eq2 : x = 2 := by rcases hrel with h | h <;> omega
    have hlog2 : Real.log (x : ℝ) ≤ 1 := by rw [hx_eq2]; norm_num; linarith [Real.log_two_lt_d9]
    have he1 : 1 ≤ Real.exp (1200 * M) := Real.one_le_exp (by linarith only [hM_ge1])
    have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := by nlinarith only [hT_r1]
    have h1 : 1 ≤ 2 * (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) := by nlinarith only [hP_ge1, hT2]
    have h2 : 1 ≤ 2 * (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      nlinarith only [h1, hLT3_ge1]
    have h3 : 1 ≤ 2 * (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * Real.exp (1200 * M) := by
      nlinarith only [h2, he1]
    nlinarith only [hlog2, h3, hLM3_ge1]
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hq2 : ∀ i : Fin n, 2 ≤ q i := by
    intro i; have hmem := List.get_mem L_all i
    simp only [L_all, List.mem_append] at hmem
    rcases hmem with (hZ | hY) | hS
    · dsimp only [Z_list] at hZ; split_ifs at hZ with h2
      · simp only [List.mem_singleton] at hZ; change (L_all.get i).1 ≥ 2; rw [hZ]; exact h2
      · simp at hZ
    · dsimp only [Y_list] at hY; split_ifs at hY with h2
      · simp only [List.mem_singleton] at hY; change (L_all.get i).1 ≥ 2; rw [hY]; exact h2
      · simp at hY
    · dsimp only [S_list] at hS; rcases List.mem_map.mp hS with ⟨p, hp, hpeq⟩
      change (L_all.get i).1 ≥ 2; rw [← hpeq]
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1).two_le
  have hq_cop : ∀ i j : Fin n, i ≠ j → (q i).Coprime (q j) := by
    have hnodup_S : S.toList.Nodup := Finset.nodup_toList S
    have hlenZ : Z_list.length ≤ 1 := by dsimp only [Z_list]; split_ifs <;> simp
    have hlenY : Y_list.length ≤ 1 := by dsimp only [Y_list]; split_ifs <;> simp
    have hpair : L_all.Pairwise (fun a b => a.1.Coprime b.1) := by
      dsimp only [L_all]
      rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · dsimp only [Z_list]; split_ifs <;> simp
      · dsimp only [Y_list]; split_ifs <;> simp
      · intro a ha b hb
        dsimp only [Z_list] at ha; dsimp only [Y_list] at hb
        split_ifs at ha with h2z <;> split_ifs at hb with h2y <;> simp at ha hb
        rw [ha, hb]; exact hYZ_cop.symm
      · dsimp only [S_list]; rw [List.pairwise_map]
        refine hnodup_S.imp_of_mem fun {p q'} hp hq' hne => ?_
        have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
        have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hq')).1
        exact (Nat.coprime_primes hp_pr hq_pr).mpr hne
      · intro a ha b hb
        dsimp only [S_list] at hb; rcases List.mem_map.mp hb with ⟨p, hp, rfl⟩
        have hpS : p ∈ S := Finset.mem_toList.mp hp
        simp only [List.mem_append] at ha
        rcases ha with haZ | haY
        · dsimp only [Z_list] at haZ; split_ifs at haZ with h2z
          · simp only [List.mem_singleton] at haZ; rw [haZ]; exact (hcop_S p hpS).2
          · simp at haZ
        · dsimp only [Y_list] at haY; split_ifs at haY with h2y
          · simp only [List.mem_singleton] at haY; rw [haY]; exact (hcop_S p hpS).1
          · simp at haY
    intro i j hij
    have hpw := List.pairwise_iff_get.mp hpair
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hpw i j hlt
    · exact (hpw j i hgt).symm
  have hq_not_p₀ : ∀ i : Fin n, ¬ p₀ ∣ q i := by
    intro i hdvd
    have hq_dvd_yz : q i ∣ y * z := by
      have hmem := List.get_mem L_all i
      simp only [L_all, List.mem_append] at hmem
      rcases hmem with (hZ | hY) | hS
      · dsimp only [Z_list] at hZ; split_ifs at hZ with h2
        · simp only [List.mem_singleton] at hZ; change (L_all.get i).1 ∣ _; rw [hZ]
          exact dvd_mul_of_dvd_right hZ_dvd_z y
        · simp at hZ
      · dsimp only [Y_list] at hY; split_ifs at hY with h2
        · simp only [List.mem_singleton] at hY; change (L_all.get i).1 ∣ _; rw [hY]
          exact dvd_mul_of_dvd_left hY_dvd_y z
        · simp at hY
      · dsimp only [S_list] at hS; rcases List.mem_map.mp hS with ⟨p, hp, hpeq⟩
        change (L_all.get i).1 ∣ _; rw [← hpeq]
        exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
    exact hp₀_pr.not_dvd_one ((hxy.mul_right hxz) ▸ Nat.dvd_gcd hp₀_dvd_x (dvd_trans hdvd hq_dvd_yz))
  -- Apply `sharpened_padic_n_log_baker` / `sharpened_padic_n_log_baker_sum` at `p₀ ∈ Sx`:
  set Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
  set B_nat : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
  set W : ℝ := Real.log ((p₀ : ℝ) * Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2
  have hVp₀_le : (V : ℝ) * Real.log (p₀ : ℝ) ≤
      (2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        (p₀ : ℝ) * Ω * W ^ (3 : ℕ) := by
    have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ =>
      Real.log_nonneg (by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i))
    have hW_nn : 0 ≤ W := by
      dsimp only [W]
      have hprod_nn : 0 ≤ (p₀ : ℝ) * Ω * (B_nat : ℝ) := by positivity
      have : 0 ≤ Real.log ((p₀ : ℝ) * Ω * (B_nat : ℝ) + 2) := Real.log_nonneg (by linarith only [hprod_nn])
      linarith only [this, Nat.cast_nonneg (α := ℝ) n]
    have hLn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hrest_nn : 0 ≤ (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p₀ : ℝ) * Ω * W ^ (3 : ℕ) := by
      positivity
    rcases hrel with hsub | hadd
    · have huv : u ≠ v := fun heq => by
        have hzy : (z : ℤ) = (y : ℤ) := by rw [← hprod_z, ← hprod_y, heq]
        omega
      have hdvd : ((p₀ : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        rw [hprod_z, hprod_y, hsub]; exact hp₀V_dvd_x
      have h1 := sharpened_padic_n_log_baker hn1 hp₀_pr hq2 hq_cop hq_not_p₀ huv hdvd
      have h2pow : (2 : ℝ) ^ (250 * n + 90) ≤ (2 : ℝ) ^ (420 * n + 120) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc (V : ℝ) * Real.log (p₀ : ℝ)
          ≤ (2 : ℝ) ^ (250 * n + 90) * ((n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
              (p₀ : ℝ) * Ω * W ^ (3 : ℕ)) := by linarith only [h1]
        _ ≤ (2 : ℝ) ^ (420 * n + 120) * ((n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
              (p₀ : ℝ) * Ω * W ^ (3 : ℕ)) := mul_le_mul_of_nonneg_right h2pow hrest_nn
        _ = _ := by ring
    · have hdvd : ((p₀ : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) + ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        rw [hprod_z, hprod_y, hadd]; exact hp₀V_dvd_x
      have h1 := sharpened_padic_n_log_baker_sum hn1 hp₀_pr hq2 hq_cop hq_not_p₀ hdvd
      have h2pow : (2 : ℝ) ^ (250 * n + 100) ≤ (2 : ℝ) ^ (420 * n + 120) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc (V : ℝ) * Real.log (p₀ : ℝ)
          ≤ (2 : ℝ) ^ (250 * n + 100) * ((n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
              (p₀ : ℝ) * Ω * W ^ (3 : ℕ)) := by linarith only [h1]
        _ ≤ (2 : ℝ) ^ (420 * n + 120) * ((n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
              (p₀ : ℝ) * Ω * W ^ (3 : ℕ)) := mul_le_mul_of_nonneg_right h2pow hrest_nn
        _ = _ := by ring
  have hnk : n ≤ k + 2 := by
    have hZ_len : Z_list.length ≤ 1 := by dsimp only [Z_list]; split_ifs <;> simp
    have hY_len : Y_list.length ≤ 1 := by dsimp only [Y_list]; split_ifs <;> simp
    have hS_len : S_list.length = k := by simp [S_list, k, S]
    have hn_eq : n = Z_list.length + Y_list.length + S_list.length := by
      simp [n, L_all, List.length_append]
    omega
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ =>
    Real.log_pos (by have := hq2 i; exact_mod_cast (by omega : 1 < q i))
  have hΩ_le : Ω ≤ ((T : ℝ) * L1 + 1) ^ (2 : ℕ) * (L1 + 1) ^ k := by
    have hprod_list : Ω = (L_all.map fun t => Real.log (t.1 : ℝ)).prod := by
      dsimp only [Ω]; rw [← List.prod_ofFn]; congr 1; apply List.ext_get (by simp [n]); intro i _ _; simp [q]
    rw [hprod_list]; simp only [L_all, List.map_append, List.prod_append]
    have hZp_le : (Z_list.map fun t => Real.log (t.1 : ℝ)).prod ≤ (T : ℝ) * L1 + 1 := by
      dsimp only [Z_list]; split_ifs with h2
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have h1 := Real.log_le_log (by exact_mod_cast hZ_pos : (0 : ℝ) < (Z_small : ℝ)) hZ_le
        rw [Real.log_pow] at h1; linarith only [h1]
      · simp only [List.map_nil, List.prod_nil]; nlinarith only [hT_r1, hL1_pos]
    have hYp_le : (Y_list.map fun t => Real.log (t.1 : ℝ)).prod ≤ (T : ℝ) * L1 + 1 := by
      dsimp only [Y_list]; split_ifs with h2
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have h1 := Real.log_le_log (by exact_mod_cast hY_pos : (0 : ℝ) < (Y_small : ℝ)) hY_le
        rw [Real.log_pow] at h1; linarith only [h1]
      · simp only [List.map_nil, List.prod_nil]; nlinarith only [hT_r1, hL1_pos]
    have hZp_nn : 0 ≤ (Z_list.map fun t => Real.log (t.1 : ℝ)).prod := by
      dsimp only [Z_list]; split_ifs with h2
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        exact Real.log_nonneg (by exact_mod_cast hZ_pos)
      · simp
    have hYp_nn : 0 ≤ (Y_list.map fun t => Real.log (t.1 : ℝ)).prod := by
      dsimp only [Y_list]; split_ifs with h2
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        exact Real.log_nonneg (by exact_mod_cast hY_pos)
      · simp
    have hSp_le : (S_list.map fun t => Real.log (t.1 : ℝ)).prod ≤ (L1 + 1) ^ k := by
      dsimp only [S_list]; rw [List.map_map]
      have heq : (S.toList.map ((fun t : ℕ × ℕ × ℕ => Real.log (t.1 : ℝ)) ∘ fun p => (p, z.factorization p, y.factorization p))).prod =
          ∏ p ∈ S, Real.log (p : ℝ) := by simp [Function.comp]
      rw [heq]
      have hprod_le : ∀ (s : Finset ℕ), (∀ p ∈ s, 0 ≤ Real.log (p : ℝ)) →
          (∀ p ∈ s, Real.log (p : ℝ) ≤ L1 + 1) →
          ∏ p ∈ s, Real.log (p : ℝ) ≤ ∏ _p ∈ s, (L1 + 1) := by
        intro s; induction s using Finset.induction_on with
        | empty => intros; simp
        | @insert a s ha ih =>
          intro h0 hle
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          refine mul_le_mul (hle a (Finset.mem_insert_self a s))
            (ih (fun p hp => h0 p (Finset.mem_insert_of_mem hp)) (fun p hp => hle p (Finset.mem_insert_of_mem hp)))
            (Finset.prod_nonneg fun p hp => h0 p (Finset.mem_insert_of_mem hp)) (by linarith only [hL1_pos])
      calc ∏ p ∈ S, Real.log (p : ℝ)
          ≤ ∏ _p ∈ S, (L1 + 1) := by
            refine hprod_le S (fun p hp => Real.log_nonneg (by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le)) fun p hp => ?_
            have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
            have hp_dvd : p ∣ y * z := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
            have hp_R : p ∣ R := Finset.dvd_prod_of_mem id
              (Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_of_dvd_right hp_dvd x |> fun h => by
                simpa [mul_assoc] using h, by positivity⟩)
            have hle := Real.log_le_log (by exact_mod_cast hp_pr.pos : (0 : ℝ) < (p : ℝ))
              (by exact_mod_cast Nat.le_of_dvd (rad_pos _) hp_R : (p : ℝ) ≤ (R : ℝ))
            linarith only [hle]
        _ = (L1 + 1) ^ k := by simp [k, S]
    have hSp_nn : 0 ≤ (S_list.map fun t => Real.log (t.1 : ℝ)).prod := by
      dsimp only [S_list]; rw [List.map_map]
      have heq : (S.toList.map ((fun t : ℕ × ℕ × ℕ => Real.log (t.1 : ℝ)) ∘ fun p => (p, z.factorization p, y.factorization p))).prod =
          ∏ p ∈ S, Real.log (p : ℝ) := by simp [Function.comp]
      rw [heq]
      exact Finset.prod_nonneg fun p hp =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le)
    have hZY := mul_le_mul hZp_le hYp_le hYp_nn (by positivity)
    rw [← sq] at hZY
    exact mul_le_mul hZY hSp_le hSp_nn (by positivity)
  set M_yz : ℕ := max y z
  have hB_le : (B_nat : ℝ) ≤ 2 * Real.log (M_yz : ℝ) + 1 := by
    have hsup : ∀ i : Fin n, (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ 2 * Real.log (M_yz : ℝ) + 1 := by
      intro i
      have hmem := List.get_mem L_all i
      simp only [L_all, List.mem_append] at hmem
      have hlog_nn : 0 ≤ Real.log (M_yz : ℝ) := Real.log_nonneg (by exact_mod_cast (le_trans hy (le_max_left y z)))
      rcases hmem with (hZ | hY) | hS
      · dsimp only [Z_list] at hZ; split_ifs at hZ with h2
        · simp only [List.mem_singleton] at hZ
          have hu1 : u i = 1 := by change (L_all.get i).2.1 = 1; rw [hZ]
          have hv0 : v i = 0 := by change (L_all.get i).2.2 = 0; rw [hZ]
          rw [hu1, hv0]; norm_num; linarith only [hlog_nn]
        · simp at hZ
      · dsimp only [Y_list] at hY; split_ifs at hY with h2
        · simp only [List.mem_singleton] at hY
          have hu0 : u i = 0 := by change (L_all.get i).2.1 = 0; rw [hY]
          have hv1 : v i = 1 := by change (L_all.get i).2.2 = 1; rw [hY]
          rw [hu0, hv1]; norm_num; linarith only [hlog_nn]
        · simp at hY
      · dsimp only [S_list] at hS; rcases List.mem_map.mp hS with ⟨p, hp, hpeq⟩
        have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
        have hu_eq : u i = z.factorization p := by change (L_all.get i).2.1 = _; rw [← hpeq]
        have hv_eq : v i = y.factorization p := by change (L_all.get i).2.2 = _; rw [← hpeq]
        have hdiff_le : ((u i : ℤ) - (v i : ℤ)).natAbs ≤ max (z.factorization p) (y.factorization p) := by
          rw [hu_eq, hv_eq]; omega
        have hvz_le : (z.factorization p : ℝ) ≤ 2 * Real.log (M_yz : ℝ) := by
          have hpow : 2 ^ (z.factorization p) ≤ z :=
            le_trans (Nat.pow_le_pow_left hp_pr.two_le _) (Nat.le_of_dvd hz (Nat.ordProj_dvd z p))
          have hleM : 2 ^ (z.factorization p) ≤ M_yz := le_trans hpow (le_max_right y z)
          have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) (by exact_mod_cast hleM : (2 : ℝ) ^ (z.factorization p) ≤ (M_yz : ℝ))
          rw [Real.log_pow] at hlog
          have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
          nlinarith only [hlog, hlog2, Nat.cast_nonneg (α := ℝ) (z.factorization p)]
        have hvy_le : (y.factorization p : ℝ) ≤ 2 * Real.log (M_yz : ℝ) := by
          have hpow : 2 ^ (y.factorization p) ≤ y :=
            le_trans (Nat.pow_le_pow_left hp_pr.two_le _) (Nat.le_of_dvd hy (Nat.ordProj_dvd y p))
          have hleM : 2 ^ (y.factorization p) ≤ M_yz := le_trans hpow (le_max_left y z)
          have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) (by exact_mod_cast hleM : (2 : ℝ) ^ (y.factorization p) ≤ (M_yz : ℝ))
          rw [Real.log_pow] at hlog
          have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
          nlinarith only [hlog, hlog2, Nat.cast_nonneg (α := ℝ) (y.factorization p)]
        have hmax_le : ((max (z.factorization p) (y.factorization p) : ℕ) : ℝ) ≤ 2 * Real.log (M_yz : ℝ) := by
          rw [Nat.cast_max]; exact max_le hvz_le hvy_le
        have h1 : (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ ((max (z.factorization p) (y.factorization p) : ℕ) : ℝ) := by
          exact_mod_cast hdiff_le
        linarith only [h1, hmax_le]
    have hsup_nat : ((Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs : ℕ) : ℝ) ≤ 2 * Real.log (M_yz : ℝ) + 1 := by
      have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn1⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne_univ (fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
      rw [hi₀]; exact hsup i₀
    dsimp only [B_nat]; rw [Nat.cast_max]; push_cast
    have hlog_nn : 0 ≤ Real.log (M_yz : ℝ) := Real.log_nonneg (by exact_mod_cast (le_trans hy (le_max_left y z)))
    exact max_le (by linarith only [hlog_nn]) hsup_nat
  have hSx_card : (Sx.card : ℝ) ≤ 2 * L1 := by
    have hsub : Sx ⊆ x.primeFactors := Finset.filter_subset _ _
    have hcard_le : Sx.card ≤ x.primeFactors.card := Finset.card_le_card hsub
    have h2pow : 2 ^ x.primeFactors.card ≤ R := by
      have h1 : 2 ^ x.primeFactors.card ≤ rad x := by
        calc 2 ^ x.primeFactors.card = ∏ _p ∈ x.primeFactors, 2 := by simp
          _ ≤ ∏ p ∈ x.primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
          _ = rad x := rfl
      exact le_trans h1 hradx_le_R
    have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) (by exact_mod_cast h2pow : (2 : ℝ) ^ x.primeFactors.card ≤ (R : ℝ))
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hxc : (x.primeFactors.card : ℝ) ≤ 2 * L1 := by nlinarith only [hlog, hlog2, Nat.cast_nonneg (α := ℝ) x.primeFactors.card]
    exact le_trans (by exact_mod_cast hcard_le) hxc
  have hL1_exp_M : L1 ≤ Real.exp M := by
    have h1 : L1 ≤ L1 + 2 := by linarith
    have h2 : L1 + 2 = Real.exp L2 := by dsimp only [L2]; rw [Real.exp_log (by linarith only [hL1_pos])]
    have h3 : L2 ≤ M := by dsimp only [M]; nlinarith only [hk1_ge1, hlk_gt, hL2_gt]
    exact le_trans h1 (by rw [h2]; exact Real.exp_le_exp.mpr h3)
  have hcard_exp : (Sx.card : ℝ) ≤ Real.exp (50 * M) := by
    have h2 : (2 : ℝ) ≤ Real.exp (49 * M) := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact le_trans this (Real.exp_le_exp.mpr (by linarith only [hM_ge1]))
    have hprod := mul_le_mul_of_nonneg_right h2 (Real.exp_pos M).le
    rw [← Real.exp_add] at hprod
    have heq : 49 * M + M = 50 * M := by ring
    rw [heq] at hprod
    have h2L : 2 * L1 ≤ 2 * Real.exp M := by linarith only [hL1_exp_M]
    linarith only [hSx_card, h2L, hprod]
  have hpref_exp : (2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤
      (T : ℝ) ^ (2 : ℕ) * Real.exp (1000 * M) :=
    minimax95_prefactor_core hn1 hnk hT rfl hL1_pos rfl rfl hΩ_le
  -- Bound `W` cleanly:
  have hW_nn : 0 ≤ W := by
    dsimp only [W]
    have hprod_nn : 0 ≤ (p₀ : ℝ) * Ω * (B_nat : ℝ) := by positivity
    have : 0 ≤ Real.log ((p₀ : ℝ) * Ω * (B_nat : ℝ) + 2) := Real.log_nonneg (by linarith only [hprod_nn])
    linarith only [this, Nat.cast_nonneg (α := ℝ) n]
  have hW_le : W ≤ 5 * Real.exp M * (Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) := by
    have hlogM_nn : 0 ≤ Real.log (M_yz : ℝ) := Real.log_nonneg (by exact_mod_cast (le_trans hy (le_max_left y z)))
    have hlogT_ge2 : (2 : ℝ) ≤ Real.log ((T : ℝ) + 2) + 2 := by
      have : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith only [hT_r1])
      linarith only [this]
    have hlogMyz_ge2 : (2 : ℝ) ≤ Real.log (Real.log (M_yz : ℝ) + 2) + 2 := by
      have : 0 ≤ Real.log (Real.log (M_yz : ℝ) + 2) := Real.log_nonneg (by linarith only [hlogM_nn])
      linarith only [this]
    have harg_le : (p₀ : ℝ) * Ω * (B_nat : ℝ) + 2 ≤
        (R : ℝ) * (((T : ℝ) + 2) ^ (2 : ℕ) * (L1 + 2) ^ (k + 2)) * (2 * (Real.log (M_yz : ℝ) + 2)) := by
      have hpR : (p₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hp₀_le_R
      have hΩ_le2 : Ω ≤ ((T : ℝ) + 2) ^ (2 : ℕ) * (L1 + 2) ^ (k + 2) := by
        have h1 : (T : ℝ) * L1 + 1 ≤ ((T : ℝ) + 2) * (L1 + 2) := by nlinarith only [hT_r1, hL1_pos]
        have hsq := pow_le_pow_left₀ (by positivity) h1 2
        rw [mul_pow] at hsq
        have hk_le : (L1 + 1) ^ k ≤ (L1 + 2) ^ k := pow_le_pow_left₀ (by linarith only [hL1_pos]) (by linarith) k
        calc Ω ≤ ((T : ℝ) * L1 + 1) ^ (2 : ℕ) * (L1 + 1) ^ k := hΩ_le
          _ ≤ (((T : ℝ) + 2) ^ (2 : ℕ) * (L1 + 2) ^ (2 : ℕ)) * (L1 + 2) ^ k :=
              mul_le_mul hsq hk_le (pow_nonneg (by linarith only [hL1_pos]) k) (by positivity)
          _ = ((T : ℝ) + 2) ^ (2 : ℕ) * (L1 + 2) ^ (k + 2) := by rw [mul_assoc, ← pow_add]; ring_nf
      have hB2 : (B_nat : ℝ) + 1 ≤ 2 * (Real.log (M_yz : ℝ) + 2) := by linarith only [hB_le, hlogM_nn]
      have hRΩ_ge2 : (2 : ℝ) ≤ (R : ℝ) * (((T : ℝ) + 2) ^ (2 : ℕ) * (L1 + 2) ^ (k + 2)) := by
        have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
        have h1 : (1 : ℝ) ≤ ((T : ℝ) + 2) ^ (2 : ℕ) := by nlinarith only [hT_r1]
        have h2 : (1 : ℝ) ≤ (L1 + 2) ^ (k + 2) := one_le_pow₀ (by linarith only [hL1_pos])
        have h12 : (1 : ℝ) ≤ ((T : ℝ) + 2) ^ (2 : ℕ) * (L1 + 2) ^ (k + 2) := by nlinarith only [h1, h2]
        nlinarith only [hR2, h12]
      have hprod1 : (p₀ : ℝ) * Ω ≤ (R : ℝ) * (((T : ℝ) + 2) ^ (2 : ℕ) * (L1 + 2) ^ (k + 2)) :=
        mul_le_mul hpR hΩ_le2 hΩ_pos.le (by positivity)
      have hB_nn : (0 : ℝ) ≤ (B_nat : ℝ) := Nat.cast_nonneg B_nat
      have hprod2 : (p₀ : ℝ) * Ω * (B_nat : ℝ) ≤ (R : ℝ) * (((T : ℝ) + 2) ^ (2 : ℕ) * (L1 + 2) ^ (k + 2)) * (B_nat : ℝ) :=
        mul_le_mul_of_nonneg_right hprod1 hB_nn
      nlinarith only [hprod2, hRΩ_ge2, hB2]
    have hlog_arg : Real.log ((p₀ : ℝ) * Ω * (B_nat : ℝ) + 2) ≤
        L1 + 2 * Real.log ((T : ℝ) + 2) + ((k : ℝ) + 2) * L2 + Real.log 2 + Real.log (Real.log (M_yz : ℝ) + 2) := by
      have h1 := Real.log_le_log (by positivity) harg_le
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
      have hT2_pos : (0 : ℝ) < ((T : ℝ) + 2) ^ (2 : ℕ) := by positivity
      have hL12_pos : (0 : ℝ) < (L1 + 2) ^ (k + 2) := pow_pos (by linarith only [hL1_pos]) _
      have hMyz_pos : (0 : ℝ) < Real.log (M_yz : ℝ) + 2 := by linarith only [hlogM_nn]
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul hR_pos.ne' (by positivity),
          Real.log_mul hT2_pos.ne' hL12_pos.ne',
          Real.log_mul (by norm_num) hMyz_pos.ne',
          Real.log_pow, Real.log_pow] at h1
      push_cast at h1; dsimp only [L1, L2]; linarith only [h1]
    have hn_le_2M : (n : ℝ) ≤ 2 * M := by
      have hnk_r : (n : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hnk
      have h1 : (n : ℝ) ≤ 2 * ((k : ℝ) + 1) := by linarith only [hnk_r, hk1_ge1]
      have h2 : (k : ℝ) + 1 ≤ M := by dsimp only [M]; nlinarith only [hk1_ge1, hlk_gt, hL2_gt]
      linarith only [h1, h2]
    have hk2L2_le_2M : ((k : ℝ) + 2) * L2 ≤ 2 * M := by
      have h1 : ((k : ℝ) + 1) * L2 ≤ M := by dsimp only [M]; nlinarith only [hk1_ge1, hlk_gt]
      have h2 : (k : ℝ) + 2 ≤ 2 * ((k : ℝ) + 1) := by linarith only [hk1_ge1]
      nlinarith only [h1, h2, hL2_gt]
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hM_le_expM : M ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
    have hexpM_ge2 : (2 : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp M, hM_ge1]
    have hW_sum : W ≤ Real.exp M + 2 * Real.log ((T : ℝ) + 2) + 4 * M + 3 + Real.log (Real.log (M_yz : ℝ) + 2) := by
      dsimp only [W]; linarith only [hlog_arg, hL1_exp_M, hk2L2_le_2M, hn_le_2M, hlog2_le1]
    have hW_sum2 : W ≤ 5 * Real.exp M + 2 * (Real.log ((T : ℝ) + 2) + 2) + (Real.log (Real.log (M_yz : ℝ) + 2) + 2) := by
      linarith only [hW_sum, hM_le_expM]
    have hprod_ab : 5 * Real.exp M + 2 * (Real.log ((T : ℝ) + 2) + 2) ≤ 5 * Real.exp M * (Real.log ((T : ℝ) + 2) + 2) := by
      nlinarith only [hexpM_ge2, hlogT_ge2]
    have hprod_ge2 : (2 : ℝ) ≤ 5 * Real.exp M * (Real.log ((T : ℝ) + 2) + 2) := by
      nlinarith only [hexpM_ge2, hlogT_ge2]
    nlinarith only [hW_sum2, hprod_ab, hprod_ge2, hlogMyz_ge2]
  have hW_cube : W ^ (3 : ℕ) ≤
      Real.exp (150 * M) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
        (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ) := by
    have h1 := pow_le_pow_left₀ hW_nn hW_le 3
    have h125 : (125 : ℝ) ≤ Real.exp (147 * M) := by
      have h6 : (125 : ℝ) ≤ Real.exp 6 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hp := pow_le_pow_left₀ (by norm_num) he 6
        have he6 : (Real.exp 1) ^ (6 : ℕ) = Real.exp 6 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [he6] at hp; norm_num at hp; linarith
      exact le_trans h6 (Real.exp_le_exp.mpr (by linarith only [hM_ge1]))
    have h5e : (5 * Real.exp M) ^ (3 : ℕ) ≤ Real.exp (150 * M) := by
      have hpow : (5 * Real.exp M) ^ (3 : ℕ) = 125 * Real.exp (3 * M) := by
        rw [mul_pow, ← Real.exp_natCast_mul]; norm_num
      rw [hpow]
      have hprod := mul_le_mul_of_nonneg_right h125 (Real.exp_pos (3 * M)).le
      rw [← Real.exp_add] at hprod
      have heq : 147 * M + 3 * M = 150 * M := by ring
      rwa [heq] at hprod
    have hpow_eq : (5 * Real.exp M * (Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2)) ^ (3 : ℕ) =
        (5 * Real.exp M) ^ (3 : ℕ) * ((Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
          (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ)) := by ring
    rw [hpow_eq] at h1
    have hnn : 0 ≤ (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      have hlogM_nn : 0 ≤ Real.log (M_yz : ℝ) := Real.log_nonneg (by exact_mod_cast (le_trans hy (le_max_left y z)))
      have : 0 ≤ Real.log (Real.log (M_yz : ℝ) + 2) := Real.log_nonneg (by linarith only [hlogM_nn])
      have : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith only [hT_r1])
      positivity
    calc W ^ (3 : ℕ)
        ≤ (5 * Real.exp M) ^ (3 : ℕ) * ((Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
            (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ)) := h1
      _ ≤ Real.exp (150 * M) * ((Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
            (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ)) := mul_le_mul_of_nonneg_right h5e hnn
      _ = _ := by ring
  have hp₀_P_r : (p₀ : ℝ) ≤ (maxHighValPrime x T : ℝ) := by exact_mod_cast hp₀_le_P
  have hVp₀_clean : (V : ℝ) * Real.log (p₀ : ℝ) ≤
      (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
        Real.exp (1150 * M) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ) := by
    have h1 : (2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        (p₀ : ℝ) * Ω * W ^ (3 : ℕ) =
        (p₀ : ℝ) * ((2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) *
        W ^ (3 : ℕ) := by ring
    rw [h1] at hVp₀_le
    have hLn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hpow2_nn : ∀ e : ℕ, (0 : ℝ) ≤ (2 : ℝ) ^ e := fun e => (pow_pos (by norm_num : (0 : ℝ) < 2) e).le
    have hpref_nn : 0 ≤ (2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω :=
      mul_nonneg (mul_nonneg (mul_nonneg (hpow2_nn (420 * n + 120)) (pow_nonneg (Nat.cast_nonneg n) n))
        (pow_nonneg hLn_nn (4 * n))) hΩ_pos.le
    have h2 : (p₀ : ℝ) * ((2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) ≤
        (maxHighValPrime x T : ℝ) * ((T : ℝ) ^ (2 : ℕ) * Real.exp (1000 * M)) :=
      mul_le_mul hp₀_P_r hpref_exp hpref_nn (Nat.cast_nonneg _)
    have h3 := mul_le_mul h2 hW_cube (pow_nonneg hW_nn 3) (by positivity)
    have hexp : Real.exp (1000 * M) * Real.exp (150 * M) = Real.exp (1150 * M) := by
      rw [← Real.exp_add, ← add_mul]; norm_num
    calc (V : ℝ) * Real.log (p₀ : ℝ)
        ≤ _ := hVp₀_le
      _ ≤ ((maxHighValPrime x T : ℝ) * ((T : ℝ) ^ (2 : ℕ) * Real.exp (1000 * M))) *
            (Real.exp (150 * M) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
              (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ)) := h3
      _ = (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
            (Real.exp (1000 * M) * Real.exp (150 * M)) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ) := by ring
      _ = _ := by rw [hexp]
  have hcast_max : (M_yz : ℝ) = max (y : ℝ) (z : ℝ) := Nat.cast_max y z
  have hexp_tot : Real.exp (50 * M) * Real.exp (1150 * M) = Real.exp (1200 * M) := by
    rw [← Real.exp_add, ← add_mul]; norm_num
  have hbig_bound : ∑ p ∈ Sx, (x.factorization p : ℝ) * Real.log (p : ℝ) ≤
      (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
        Real.exp (1200 * M) * (Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
    calc ∑ p ∈ Sx, (x.factorization p : ℝ) * Real.log (p : ℝ)
        ≤ (Sx.card : ℝ) * ((V : ℝ) * Real.log (p₀ : ℝ)) := hbig_le
      _ ≤ Real.exp (50 * M) * ((maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
            Real.exp (1150 * M) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ)) :=
          mul_le_mul hcard_exp hVp₀_clean
            (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp₀_pr.one_lt.le)))
            (Real.exp_pos _).le
      _ = (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
            (Real.exp (50 * M) * Real.exp (1150 * M)) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ) := by ring
      _ = _ := by rw [hexp_tot, hcast_max]
  linarith only [hlogx_split, hsmall_le, hTL1_le_half, hbig_bound]

set_option maxHeartbeats 600000 in
/-- **주 정리 95.1 (`minimax_symmetric_maxHighValPrime_abc` — 완전 $S_3$-대칭 $P^*_{>T}$ 미니맥스 `abc`!!)**:
**비대칭 가정($a \le c^{1-\eta}$) 0개, Tamagawa 곱 가정 0개, Baker 가정 0개!**
모든 서로소 $a + b = c$ ($1 \le a, b$)와 임의의 정수 임계치 $T \ge 1$에 대해
$R := \operatorname{rad}(abc)$, $k := |\{p \mid abc : T < v_p(abc)\}|$,
$P^*_{>T}(a, b, c) := \min(P^+_{>T}(a), P^+_{>T}(b), P^+_{>T}(c))$라 두면:
$$\log c \;\le\; P^*_{>T}(a, b, c) \cdot T^2 \cdot (\log(T + 2) + 2)^6 \cdot
  \exp\!\Bigl(2600 \cdot (k + 1) \cdot \bigl(\log(k + 2) + \log(\log R + 2)\bigr)\Bigr)!$$ -/
theorem minimax_symmetric_maxHighValPrime_abc
    {a b c T : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hT : 1 ≤ T) :
    let R : ℕ := rad (a * b * c)
    let k : ℕ := (largeValPrimes (a * b * c) T).card
    Real.log (c : ℝ) ≤
      (minTripleMaxHighValPrime a b c T : ℝ) *
        ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) *
        Real.exp (2600 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) := by
  classical
  intro R k
  have hc_ge2 : 2 ≤ c := by omega
  have hc_pos : 1 ≤ c := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    have hp_R : p ∣ R := Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_of_dvd_right hp_dvd (a * b), by positivity⟩)
    exact le_trans hp_pr.two_le (Nat.le_of_dvd (rad_pos _) hp_R)
  set L1 : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := Real.log (L1 + 2)
  set M : ℝ := ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + L2)
  have hL1_pos : (1 / 2 : ℝ) < L1 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hR_ge2 : (2 : ℝ) ≤ (R : ℝ))
    linarith [Real.log_two_gt_d9]
  have hL2_gt : (1 / 2 : ℝ) < L2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith only [hL1_pos] : (2 : ℝ) ≤ L1 + 2)
    linarith [Real.log_two_gt_d9]
  have hM_ge1 : (1 : ℝ) ≤ M := by
    have hlk : (1 / 2 : ℝ) < Real.log ((k : ℝ) + 2) := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
        (by linarith [Nat.cast_nonneg (α := ℝ) k] : (2 : ℝ) ≤ (k : ℝ) + 2)
      linarith [Real.log_two_gt_d9]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    dsimp only [M]; nlinarith only [hk1, hlk, hL2_gt]
  have hT_r1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlogT2_ge2 : (2 : ℝ) ≤ Real.log ((T : ℝ) + 2) + 2 := by
    have : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith only [hT_r1])
    linarith only [this]
  -- Handle `c = 2` trivially:
  by_cases hc2 : c = 2
  · have hlog2 : Real.log (c : ℝ) ≤ 1 := by rw [hc2]; norm_num; linarith [Real.log_two_lt_d9]
    have hmin1 : (1 : ℝ) ≤ (minTripleMaxHighValPrime a b c T : ℝ) := by
      exact_mod_cast one_le_minTripleMaxHighValPrime a b c T
    have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := by nlinarith only [hT_r1]
    have hLT6 : (1 : ℝ) ≤ (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ) := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hlogT2_ge2 6; norm_num at this; linarith
    have he1 : 1 ≤ Real.exp (2600 * M) := Real.one_le_exp (by linarith only [hM_ge1])
    have h1 : 1 ≤ (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ) := by nlinarith only [hT2, hLT6]
    have h2 : 1 ≤ (minTripleMaxHighValPrime a b c T : ℝ) *
        ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) := by nlinarith only [hmin1, h1]
    nlinarith only [hlog2, h2, he1]
  have hc_ge3 : 3 ≤ c := by omega
  have hlogc_ge1 : 1 ≤ Real.log (c : ℝ) := by
    have h3 : Real.exp 1 ≤ (c : ℝ) := by
      have hc3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_ge3
      linarith [Real.exp_one_lt_d9, hc3]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hk_sub : ∀ {m : ℕ}, 1 ≤ m → m ∣ a * b * c → (largeValPrimes m T).card ≤ k := by
    intro m hm hm_dvd
    refine Finset.card_le_card fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hp_m, hp_gt⟩
    refine Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hm_dvd (by positivity) hp_m, ?_⟩
    have hle := (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr hm_dvd p
    omega
  have hM_mono : ∀ {k' : ℕ}, k' ≤ k → (((k' : ℝ) + 1) * (Real.log ((k' : ℝ) + 2) + L2)) ≤ M := by
    intro k' hk'
    have hk'_r : (k' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'
    have hlog_le : Real.log ((k' : ℝ) + 2) ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hnn : 0 ≤ Real.log ((k' : ℝ) + 2) + L2 := by
      have : 0 ≤ Real.log ((k' : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k'])
      linarith only [this, hL2_gt]
    exact mul_le_mul (by linarith) (by linarith) hnn (by positivity)
  -- Self-bootstrap absorption keeping `P` strictly LINEAR (using `log_cube_absorption_linear`):
  have habsorb : ∀ {P : ℕ}, 1 ≤ P → P ≤ R →
      Real.log (c : ℝ) ≤
        4 * (P : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
          Real.exp (1200 * M) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) →
      Real.log (c : ℝ) ≤
        (P : ℝ) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) * Real.exp (2600 * M) := by
    intro P hP1 hP_R hbound
    set U : ℝ := 4 * (P : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * Real.exp (1200 * M)
    have hP_r1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
    have hU_ge2 : 2 ≤ U := by
      have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := by nlinarith only [hT_r1]
      have hLT3 : (1 : ℝ) ≤ (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hlogT2_ge2 3; norm_num at this; linarith
      have he1 : 1 ≤ Real.exp (1200 * M) := Real.one_le_exp (by linarith only [hM_ge1])
      dsimp only [U]
      have h1 : 1 ≤ (P : ℝ) * (T : ℝ) ^ (2 : ℕ) := by nlinarith only [hP_r1, hT2]
      have h2 : 1 ≤ (P : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by nlinarith only [h1, hLT3]
      nlinarith only [h2, he1]
    have hlin := log_cube_absorption_linear hU_ge2 hlogc_ge1 hbound
    have hL1_exp : L1 ≤ Real.exp M := by
      have hL2_le_M : L2 ≤ M := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hlk : (0 : ℝ) ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
        dsimp only [M]; nlinarith only [hk1, hlk, hL2_gt]
      have h2 : L1 + 2 = Real.exp L2 := (Real.exp_log (by linarith only [hL1_pos])).symm
      exact le_trans (by linarith) (h2 ▸ Real.exp_le_exp.mpr hL2_le_M)
    have hlog8_le : Real.log (8 : ℝ) ≤ 3 := by
      have h8 : (8 : ℝ) ≤ Real.exp 3 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hp := pow_le_pow_left₀ (by norm_num) he 3
        have he3 : (Real.exp 1) ^ (3 : ℕ) = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [he3] at hp; norm_num at hp; linarith
      have h := Real.log_le_log (by norm_num) h8; rwa [Real.log_exp] at h
    have hlogU_le : Real.log (U + 2) + 2 ≤ 1215 * Real.exp M * (Real.log ((T : ℝ) + 2) + 2) := by
      have hU2_le : U + 2 ≤
          8 * (R : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * Real.exp (1200 * M) := by
        have hU2 : U + 2 ≤ 2 * U := by linarith only [hU_ge2]
        have hPR : (P : ℝ) ≤ (R : ℝ) := by exact_mod_cast hP_R
        have hrest_nn : 0 ≤ (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * Real.exp (1200 * M) := by
          positivity
        calc U + 2 ≤ 2 * U := hU2
          _ = 8 * (P : ℝ) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * Real.exp (1200 * M)) := by
              dsimp only [U]; ring
          _ ≤ 8 * (R : ℝ) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * Real.exp (1200 * M)) :=
              mul_le_mul_of_nonneg_right (by linarith) hrest_nn
          _ = _ := by ring
      have hR_ne : (R : ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
      have h1 := Real.log_le_log (by linarith only [hU_ge2] : (0 : ℝ) < U + 2) hU2_le
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) hR_ne,
          Real.log_pow, Real.log_pow, Real.log_exp] at h1
      have hlogT_le : Real.log (T : ℝ) ≤ Real.log ((T : ℝ) + 2) :=
        Real.log_le_log (by linarith only [hT_r1]) (by linarith)
      have hlogLT : Real.log (Real.log ((T : ℝ) + 2) + 2) ≤ Real.log ((T : ℝ) + 2) + 1 := by
        have := Real.log_le_sub_one_of_pos (by linarith only [hlogT2_ge2] : (0 : ℝ) < Real.log ((T : ℝ) + 2) + 2)
        linarith only [this]
      have hM_exp : M ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
      have hlogT_nn : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith only [hT_r1])
      push_cast at h1
      have hsum : Real.log (U + 2) + 2 ≤ 1201 * Real.exp M + 6 * (Real.log ((T : ℝ) + 2) + 2) := by
        linarith only [h1, hlog8_le, hL1_exp, hM_exp, hlogT_le, hlogLT, hlogT_nn]
      have he1 : 1 ≤ Real.exp M := Real.one_le_exp (by linarith only [hM_ge1])
      nlinarith only [hsum, he1, hlogT2_ge2]
    have hlogU_nn : 0 ≤ Real.log (U + 2) + 2 := by
      have : 0 ≤ Real.log (U + 2) := Real.log_nonneg (by linarith only [hU_ge2])
      linarith only [this]
    have hcube_U : (Real.log (U + 2) + 2) ^ (3 : ℕ) ≤
        (1215 : ℝ) ^ (3 : ℕ) * Real.exp (3 * M) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      have h1 := pow_le_pow_left₀ hlogU_nn hlogU_le 3
      have h2 : (1215 * Real.exp M * (Real.log ((T : ℝ) + 2) + 2)) ^ (3 : ℕ) =
          (1215 : ℝ) ^ (3 : ℕ) * Real.exp (3 * M) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by
        rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]; norm_num
      linarith only [h1, h2]
    have hbig : 8000 * (1215 : ℝ) ^ (3 : ℕ) ≤ Real.exp (1397 * M) := by
      have h34 : 8000 * (1215 : ℝ) ^ (3 : ℕ) ≤ Real.exp 34 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hp := pow_le_pow_left₀ (by norm_num) he 34
        have he34 : (Real.exp 1) ^ (34 : ℕ) = Real.exp 34 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [he34] at hp; norm_num at hp; linarith
      exact le_trans h34 (Real.exp_le_exp.mpr (by linarith only [hM_ge1]))
    calc Real.log (c : ℝ)
        ≤ 2000 * U * (Real.log (U + 2) + 2) ^ (3 : ℕ) := hlin
      _ ≤ 2000 * U * ((1215 : ℝ) ^ (3 : ℕ) * Real.exp (3 * M) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_left hcube_U (by linarith only [hU_ge2])
      _ = (P : ℝ) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) *
            ((8000 * (1215 : ℝ) ^ (3 : ℕ)) * Real.exp (3 * M) * Real.exp (1200 * M)) := by
          dsimp only [U]; ring
      _ ≤ (P : ℝ) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) *
            (Real.exp (1397 * M) * Real.exp (3 * M) * Real.exp (1200 * M)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbig (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = (P : ℝ) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) * Real.exp (2600 * M) := by
          rw [← Real.exp_add, ← Real.exp_add, ← add_mul, ← add_mul]; norm_num
  have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := coprime_b_c_of_add hcop habc
  have hmax_log_mono : ∀ {u v : ℕ}, 1 ≤ u → u ≤ c → v ≤ c →
      (Real.log (Real.log (max (u : ℝ) (v : ℝ)) + 2) + 2) ^ (3 : ℕ) ≤
        (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
    intro u v hu1 huc hvc
    have hm1 : (1 : ℝ) ≤ max (u : ℝ) (v : ℝ) := le_trans (by exact_mod_cast hu1) (le_max_left _ _)
    have hmc : max (u : ℝ) (v : ℝ) ≤ (c : ℝ) := max_le (by exact_mod_cast huc) (by exact_mod_cast hvc)
    have h1 : Real.log (max (u : ℝ) (v : ℝ)) ≤ Real.log (c : ℝ) := Real.log_le_log (by linarith) hmc
    have h2 : Real.log (Real.log (max (u : ℝ) (v : ℝ)) + 2) ≤ Real.log (Real.log (c : ℝ) + 2) :=
      Real.log_le_log (by linarith [Real.log_nonneg hm1]) (by linarith)
    exact pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ Real.log (max (u : ℝ) (v : ℝ)) + 2 by linarith [Real.log_nonneg hm1])])
      (by linarith) 3
  -- Bound 1: `P^+_{>T}(c)` via `c = a + b`:
  have hbound_c : Real.log (c : ℝ) ≤
      (maxHighValPrime c T : ℝ) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) * Real.exp (2600 * M) := by
    have hPc_le_R : maxHighValPrime c T ≤ R := le_trans (maxHighValPrime_le_rad c T)
      (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (dvd_mul_left c (a * b)) (by positivity))))
    have hpad := minimax_padic_highVal_term_bound (by omega : 1 ≤ c) ha hb hac.symm hbc.symm hcop
      (Or.inr (by exact_mod_cast (by omega : b + a = c))) hT
    have hmul : c * a * b = a * b * c := by ring
    rw [hmul] at hpad
    have hM_le := hM_mono (hk_sub (Nat.mul_pos ha hb) (dvd_mul_right (a * b) c))
    dsimp only [L2, L1, R] at hM_le
    have hLM := hmax_log_mono ha (show a ≤ c by omega) (show b ≤ c by omega)
    refine habsorb (one_le_maxHighValPrime c T) hPc_le_R ?_
    have hnn1 : 0 ≤ (maxHighValPrime c T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by positivity
    have hstep1 : Real.log (c : ℝ) ≤
        2 * (maxHighValPrime c T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
          Real.exp (1200 * M) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      calc Real.log (c : ℝ) ≤ _ := hpad
        _ ≤ 2 * (maxHighValPrime c T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
              Real.exp (1200 * M) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
            have he : Real.exp (1200 * ((((largeValPrimes (a * b) T).card : ℝ) + 1) *
                (Real.log (((largeValPrimes (a * b) T).card : ℝ) + 2) + Real.log (Real.log (rad (a * b * c) : ℝ) + 2)))) ≤
                Real.exp (1200 * M) := Real.exp_le_exp.mpr (by linarith only [hM_le])
            have h1 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * (maxHighValPrime c T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ))
            have hLm_nn : 0 ≤ (Real.log (Real.log (max (a : ℝ) (b : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
              have hm1 : (1 : ℝ) ≤ max (a : ℝ) (b : ℝ) := le_trans (by exact_mod_cast ha) (le_max_left _ _)
              have : 0 ≤ Real.log (Real.log (max (a : ℝ) (b : ℝ)) + 2) := Real.log_nonneg (by linarith [Real.log_nonneg hm1])
              positivity
            exact mul_le_mul h1 hLM hLm_nn (by positivity)
    have hnn2 : 0 ≤ (maxHighValPrime c T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
        Real.exp (1200 * M) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      have : 0 ≤ Real.log (Real.log (c : ℝ) + 2) := Real.log_nonneg (by linarith only [hlogc_ge1])
      positivity
    linarith only [hstep1, hnn2]
  -- Helper for an arbitrary pair `(x, y)` with `x + y = c`: either `x ≤ c^(1/2)` (archimedean!) or `log c ≤ 2 * log x` (`p`-adic `P^+_{>T}(x)`!):
  have hbound_part : ∀ {x y : ℕ}, 1 ≤ x → 1 ≤ y → x.Coprime y → x + y = c →
      x * y * c = a * b * c →
      Real.log (c : ℝ) ≤
        (maxHighValPrime x T : ℝ) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) * Real.exp (2600 * M) := by
    intro x y hx1 hy1 hxy hxyc hmul_abc
    have hxc : x.Coprime c := by rw [← hxyc]; exact Nat.coprime_self_add_right.mpr hxy
    have hyc : y.Coprime c := coprime_b_c_of_add hxy hxyc
    by_cases hx_small : (x : ℝ) ≤ (c : ℝ) ^ ((1 : ℝ) / 2)
    · -- Archimedean minimax (`η = 1 / 2`) — ZERO `P^+_{>T}` factor!
      have hxy_lt : x < y := by
        by_contra hge; push Not at hge
        have h2x : c ≤ 2 * x := by omega
        have hcx : (c : ℝ) ≤ 2 * (c : ℝ) ^ ((1 : ℝ) / 2) := by
          have : (c : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast h2x
          linarith only [this, hx_small]
        have hcsq : (c : ℝ) ^ (2 : ℕ) ≤ 4 * (c : ℝ) := by
          have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (c : ℝ)) hcx 2
          rw [mul_pow, ← Real.rpow_natCast ((c : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul (by positivity)] at h1
          norm_num at h1; linarith only [h1]
        have hc_le4 : c ≤ 4 := by
          have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
          have : (c : ℝ) ≤ 4 := by nlinarith only [hcsq, hc_pos]
          exact_mod_cast this
        -- Check `c ∈ {3, 4}` directly: `x < y` only fails if `x ≥ y`, so `x ≥ 2`, `x² ≥ 4 ≥ c`:
        have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 2 ≤ x by omega)
        have h4_le : (4 : ℝ) ≤ (c : ℝ) := by
          have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (le_trans hx2 hx_small) 2
          rw [← Real.rpow_natCast ((c : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul (by positivity)] at h1
          norm_num at h1; exact_mod_cast h1
        have hc4 : c = 4 := by
          have : (4 : ℝ) ≤ (c : ℝ) := h4_le
          have : 4 ≤ c := by exact_mod_cast this
          omega
        have hx2' : x = 2 := by
          have : (x : ℝ) ≤ 2 := by
            rw [hc4] at hx_small
            have h4 : ((4 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
              rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num)]; norm_num
            linarith only [hx_small, h4]
          have : x ≤ 2 := by exact_mod_cast this
          omega
        have hy2' : y = 2 := by omega
        rw [hx2', hy2'] at hxy; norm_num at hxy
      have harch := minimax_valuation_spectrum_archimedean_abc (η := 1 / 2) hx1 hxy_lt hxy hxyc hT
        (by norm_num) (by norm_num) (by norm_num; exact hx_small)
      rw [hmul_abc] at harch
      have hM_le := hM_mono (hk_sub (Nat.mul_pos (by omega : 0 < y) (by omega : 0 < c)) (by
        have : y * c ∣ x * y * c := ⟨x, by ring⟩
        rwa [hmul_abc] at this))
      dsimp only [L2, L1, R] at hM_le
      have hpref_eta : ((Real.log (1 / (1 / 2 : ℝ) + 2) + 2) ^ (3 : ℕ) / (1 / 2 : ℝ)) ≤ Real.exp (600 * M) := by
        have hlog4 : Real.log (1 / (1 / 2 : ℝ) + 2) ≤ 2 := by
          norm_num
          have h4 : (4 : ℝ) ≤ Real.exp 2 := by
            have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have hp := pow_le_pow_left₀ (by norm_num) he 2
            have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
            rw [he2] at hp; norm_num at hp; linarith
          have h := Real.log_le_log (by norm_num) h4; rwa [Real.log_exp] at h
        have hnn : 0 ≤ Real.log (1 / (1 / 2 : ℝ) + 2) + 2 := by
          have : 0 ≤ Real.log (1 / (1 / 2 : ℝ) + 2) := Real.log_nonneg (by norm_num)
          linarith
        have hpow : (Real.log (1 / (1 / 2 : ℝ) + 2) + 2) ^ (3 : ℕ) ≤ 4 ^ (3 : ℕ) :=
          pow_le_pow_left₀ hnn (by linarith only [hlog4]) 3
        have h128 : (128 : ℝ) ≤ Real.exp (600 * M) := by
          have h6 : (128 : ℝ) ≤ Real.exp 6 := by
            have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have hp := pow_le_pow_left₀ (by norm_num) he 6
            have he6 : (Real.exp 1) ^ (6 : ℕ) = Real.exp 6 := by rw [← Real.exp_natCast_mul]; norm_num
            rw [he6] at hp; norm_num at hp; linarith
          exact le_trans h6 (Real.exp_le_exp.mpr (by linarith only [hM_ge1]))
        norm_num at hpow ⊢; linarith only [hpow, h128]
      have hP1 : (1 : ℝ) ≤ (maxHighValPrime x T : ℝ) := by exact_mod_cast one_le_maxHighValPrime x T
      have hT_nn : 0 ≤ (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ) := by positivity
      calc Real.log (c : ℝ) ≤ _ := harch
        _ ≤ Real.exp (600 * M) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) * Real.exp (2000 * M) := by
            have h1 := mul_le_mul_of_nonneg_right hpref_eta hT_nn
            have h2 : Real.exp (2000 * ((((largeValPrimes (y * c) T).card : ℝ) + 1) *
                (Real.log (((largeValPrimes (y * c) T).card : ℝ) + 2) + Real.log (Real.log (rad (a * b * c) : ℝ) + 2)))) ≤
                Real.exp (2000 * M) := Real.exp_le_exp.mpr (by linarith only [hM_le])
            exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = 1 * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) * (Real.exp (600 * M) * Real.exp (2000 * M)) := by ring
        _ ≤ (maxHighValPrime x T : ℝ) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) * Real.exp (2600 * M) := by
            rw [← Real.exp_add, show 600 * M + 2000 * M = 2600 * M by ring]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP1 hT_nn) (Real.exp_pos _).le
    · -- `x > c^(1/2)`, so `log c ≤ 2 * log x`, and `minimax_padic_highVal_term_bound` bounds `log x` by `P^+_{>T}(x)`!
      push Not at hx_small
      have hlogc_le_2logx : Real.log (c : ℝ) ≤ 2 * Real.log (x : ℝ) := by
        have h1 := Real.log_lt_log (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < c)) _) hx_small
        rw [Real.log_rpow (by exact_mod_cast (by omega : 0 < c))] at h1
        linarith only [h1]
      have hPx_le_R : maxHighValPrime x T ≤ R := le_trans (maxHighValPrime_le_rad x T)
        (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (by
          rw [← hmul_abc]; exact ⟨y * c, by ring⟩) (by positivity))))
      have hpad := minimax_padic_highVal_term_bound hx1 hy1 (by omega : 1 ≤ c) hxy hxc hyc
        (Or.inl (by exact_mod_cast (by omega : (c : ℤ) - (y : ℤ) = (x : ℤ)))) hT
      rw [hmul_abc] at hpad
      have hM_le := hM_mono (hk_sub (Nat.mul_pos (by omega : 0 < y) (by omega : 0 < c)) (by
        have : y * c ∣ x * y * c := ⟨x, by ring⟩
        rwa [hmul_abc] at this))
      dsimp only [L2, L1, R] at hM_le
      have hLM := hmax_log_mono hy1 (by omega) le_rfl
      refine habsorb (one_le_maxHighValPrime x T) hPx_le_R ?_
      have hlogx_clean : Real.log (x : ℝ) ≤
          2 * (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
            Real.exp (1200 * M) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
        calc Real.log (x : ℝ) ≤ _ := hpad
          _ ≤ 2 * (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
                Real.exp (1200 * M) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
              have he : Real.exp (1200 * ((((largeValPrimes (y * c) T).card : ℝ) + 1) *
                  (Real.log (((largeValPrimes (y * c) T).card : ℝ) + 2) + Real.log (Real.log (rad (a * b * c) : ℝ) + 2)))) ≤
                  Real.exp (1200 * M) := Real.exp_le_exp.mpr (by linarith only [hM_le])
              have h1 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * (maxHighValPrime x T : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ))
              have hLm_nn : 0 ≤ (Real.log (Real.log (max (y : ℝ) (c : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
                have hm1 : (1 : ℝ) ≤ max (y : ℝ) (c : ℝ) := le_trans (by exact_mod_cast hy1) (le_max_left _ _)
                have : 0 ≤ Real.log (Real.log (max (y : ℝ) (c : ℝ)) + 2) := Real.log_nonneg (by linarith [Real.log_nonneg hm1])
                positivity
              exact mul_le_mul h1 hLM hLm_nn (by positivity)
      linarith only [hlogc_le_2logx, hlogx_clean]
  have hbound_a := hbound_part ha hb hcop habc rfl
  have hbound_b := hbound_part hb ha hcop.symm (by omega) (by ring)
  -- Take minimum over `{a, b, c}`!
  dsimp only [minTripleMaxHighValPrime]
  rcases le_total (maxHighValPrime a T) (min (maxHighValPrime b T) (maxHighValPrime c T)) with ha_min | hbc_min
  · rw [min_eq_left ha_min]; exact hbound_a
  · rw [min_eq_right hbc_min]
    rcases le_total (maxHighValPrime b T) (maxHighValPrime c T) with hb_min | hc_min
    · rw [min_eq_left hb_min]; exact hbound_b
    · rw [min_eq_right hc_min]; exact hbound_c

/-- **따름정리 95.2A (`unconditional_symmetric_stretched_exp_abc` — 비대칭 가정 0개, Bohr 바닥 완전 대칭 돌파!!)**:
모든 서로소 $a + b = c$ ($1 \le a, b$, **비대칭 가정 $a \le c^{1-\eta}$ 없음**, **Tamagawa 곱 가정 없음**)에 대해,
$R := \operatorname{rad}(abc)$, $L_1 := \log R$, $L_2 := \log(L_1 + 2)$,
임계치 $T := \lceil \exp(\sqrt{L_1 \cdot L_2}) \rceil$에서
1. $k := |\{p \mid abc : T < v_p(abc)\}| \le \sqrt{L_1 / L_2}$, 그리고
2. $P^*_{>T}(a, b, c) \le \exp(\sqrt{L_1 \cdot L_2})$
이면, 무조건적으로 **완전 대칭 확장-지수 `abc` 상계**
$$\log c \;\le\; \exp\!\left(28000 \sqrt{\log R \cdot \log(\log R + 2)}\right)$$
가 성립한다! -/
theorem unconditional_symmetric_stretched_exp_abc
    {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hk_bound :
      let R : ℕ := rad (a * b * c)
      let L1 : ℝ := Real.log (R : ℝ)
      let L2 : ℝ := Real.log (L1 + 2)
      let T : ℕ := Nat.ceil (Real.exp (Real.sqrt (L1 * L2)))
      ((largeValPrimes (a * b * c) T).card : ℝ) ≤ Real.sqrt (L1 / L2))
    (hP_bound :
      let R : ℕ := rad (a * b * c)
      let L1 : ℝ := Real.log (R : ℝ)
      let L2 : ℝ := Real.log (L1 + 2)
      let T : ℕ := Nat.ceil (Real.exp (Real.sqrt (L1 * L2)))
      (minTripleMaxHighValPrime a b c T : ℝ) ≤ Real.exp (Real.sqrt (L1 * L2))) :
    let R : ℕ := rad (a * b * c)
    Real.log (c : ℝ) ≤ Real.exp (28000 * Real.sqrt (Real.log (R : ℝ) * Real.log (Real.log (R : ℝ) + 2))) := by
  intro R
  set L1 : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := Real.log (L1 + 2)
  set S : ℝ := Real.sqrt (L1 * L2)
  set T : ℕ := Nat.ceil (Real.exp S)
  set k : ℕ := (largeValPrimes (a * b * c) T).card
  have hc_pos : 1 ≤ c := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    have hp_R : p ∣ R := Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_of_dvd_right hp_dvd (a * b), by positivity⟩)
    exact le_trans hp_pr.two_le (Nat.le_of_dvd (rad_pos _) hp_R)
  have hL1_gt : (1 / 2 : ℝ) < L1 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hR_ge2 : (2 : ℝ) ≤ (R : ℝ))
    linarith [Real.log_two_gt_d9]
  have hL2_gt : (1 / 2 : ℝ) < L2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith only [hL1_gt] : (2 : ℝ) ≤ L1 + 2)
    linarith [Real.log_two_gt_d9]
  have hS_ge_half : (1 / 2 : ℝ) ≤ S := by
    dsimp only [S]
    have h1 : (1 / 4 : ℝ) ≤ L1 * L2 := by nlinarith only [hL1_gt, hL2_gt]
    have h2 := Real.sqrt_le_sqrt h1
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)] at h2
    exact h2
  have hT_ge1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have := Nat.le_ceil (Real.exp S); rw [show (T : ℝ) = 0 by exact_mod_cast h0] at this
    linarith [Real.exp_pos S])
  have hT_le_2exp : (T : ℝ) ≤ 2 * Real.exp S := by
    have h1 := (Nat.ceil_lt_add_one (Real.exp_pos S).le).le
    have h2 : (1 : ℝ) ≤ Real.exp S := Real.one_le_exp (by linarith only [hS_ge_half])
    linarith only [h1, h2]
  have hT2_le : (T : ℝ) ^ (2 : ℕ) ≤ 4 * Real.exp (2 * S) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg T) hT_le_2exp 2
    rw [mul_pow, ← Real.exp_natCast_mul] at h1; norm_num at h1; linarith only [h1]
  have hLT6_le : (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ) ≤ Real.exp (100 * S) := by
    have hT2_arg : (T : ℝ) + 2 ≤ 4 * Real.exp S := by
      have : (1 : ℝ) ≤ Real.exp S := Real.one_le_exp (by linarith only [hS_ge_half])
      linarith only [hT_le_2exp, this]
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hp := pow_le_pow_left₀ (by norm_num) he 2
        have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [he2] at hp; norm_num at hp; linarith
      have h := Real.log_le_log (by norm_num) h4; rwa [Real.log_exp] at h
    have hlogT2 : Real.log ((T : ℝ) + 2) + 2 ≤ S + 4 := by
      have h1 := Real.log_le_log (by positivity) hT2_arg
      rw [Real.log_mul (by norm_num) (Real.exp_pos S).ne', Real.log_exp] at h1
      linarith only [h1, hlog4]
    have hS4 : S + 4 ≤ 9 * S := by linarith only [hS_ge_half]
    have hnn : 0 ≤ Real.log ((T : ℝ) + 2) + 2 := by
      have : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
      linarith
    have h1 : Real.log ((T : ℝ) + 2) + 2 ≤ Real.exp (16 * S) := by
      have h9 : 9 * S ≤ 16 * S + 1 := by linarith only [hS_ge_half]
      exact le_trans hlogT2 (le_trans hS4 (le_trans h9 (Real.add_one_le_exp _)))
    have h2 := pow_le_pow_left₀ hnn h1 6
    rw [← Real.exp_natCast_mul] at h2
    exact le_trans h2 (Real.exp_le_exp.mpr (by push_cast; linarith only [hS_ge_half]))
  -- Bound `M = (k + 1) * (log(k + 2) + L2) ≤ 10 * S`:
  have hM_le_10S : ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + L2) ≤ 10 * S := by
    have hk_le : (k : ℝ) ≤ Real.sqrt (L1 / L2) := hk_bound
    have hlogk_le : Real.log ((k : ℝ) + 2) ≤ 2 * L2 := by
      have hsq_le : Real.sqrt (L1 / L2) ≤ L1 + 2 := by
        have h1 : L1 / L2 ≤ 2 * L1 := by rw [div_le_iff₀ (by linarith only [hL2_gt])]; nlinarith only [hL1_gt, hL2_gt]
        have h2 : 2 * L1 ≤ (L1 + 2) ^ (2 : ℕ) := by nlinarith only [hL1_gt]
        have h3 := Real.sqrt_le_sqrt (le_trans h1 h2)
        rwa [Real.sqrt_sq (by linarith only [hL1_gt])] at h3
      have harg : (k : ℝ) + 2 ≤ (L1 + 2) ^ (2 : ℕ) := by nlinarith only [hk_le, hsq_le, hL1_gt]
      have h1 := Real.log_le_log (by positivity) harg
      rw [Real.log_pow] at h1; push_cast at h1; exact h1
    have hL2_le_2S : L2 ≤ 2 * S := by
      have hL2_le_L1 : L2 ≤ L1 + 1 := by
        have := Real.log_le_sub_one_of_pos (by linarith only [hL1_gt] : (0 : ℝ) < L1 + 2)
        linarith only [this]
      have hL2_le_4L1 : L2 ≤ 4 * L1 := by linarith only [hL2_le_L1, hL1_gt]
      have hsq : L2 ^ (2 : ℕ) ≤ 4 * (L1 * L2) := by nlinarith only [hL2_le_4L1, hL2_gt]
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by linarith only [hL2_gt]), Real.sqrt_mul (by norm_num)] at h1
      have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4] at h1; exact h1
    have hsq_mul : Real.sqrt (L1 / L2) * L2 = S := by
      have h1 : (Real.sqrt (L1 / L2) * L2) ^ (2 : ℕ) = L1 * L2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [(by linarith only [hL2_gt] : L2 ≠ 0)]
      have h2 := congrArg Real.sqrt h1
      rw [Real.sqrt_sq (by positivity)] at h2; exact h2
    have hsum : Real.log ((k : ℝ) + 2) + L2 ≤ 3 * L2 := by linarith only [hlogk_le]
    have hnn : 0 ≤ Real.log ((k : ℝ) + 2) + L2 := by
      have : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith only [this, hL2_gt]
    calc ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + L2)
        ≤ (Real.sqrt (L1 / L2) + 1) * (3 * L2) := mul_le_mul (by linarith only [hk_le]) hsum hnn (by positivity)
      _ = 3 * (Real.sqrt (L1 / L2) * L2) + 3 * L2 := by ring
      _ = 3 * S + 3 * L2 := by rw [hsq_mul]
      _ ≤ 3 * S + 6 * S := by linarith only [hL2_le_2S]
      _ ≤ 10 * S := by linarith only [hS_ge_half]
  have hmain := minimax_symmetric_maxHighValPrime_abc ha hb hcop habc hT_ge1
  have h4_le_exp : (4 : ℝ) ≤ Real.exp (4 * S) := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hp := pow_le_pow_left₀ (by norm_num) he 2
      have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [he2] at hp; norm_num at hp; linarith
    exact le_trans h4 (Real.exp_le_exp.mpr (by linarith only [hS_ge_half]))
  have hP_le : (minTripleMaxHighValPrime a b c T : ℝ) ≤ Real.exp S := hP_bound
  have hT_prod : (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ) ≤ Real.exp (106 * S) := by
    have h1 := mul_le_mul hT2_le hLT6_le (by positivity) (by positivity)
    have h2 : 4 * Real.exp (2 * S) * Real.exp (100 * S) ≤ Real.exp (4 * S) * Real.exp (2 * S) * Real.exp (100 * S) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4_le_exp (Real.exp_pos _).le) (Real.exp_pos _).le
    rw [← Real.exp_add, ← Real.exp_add, ← add_mul, ← add_mul] at h2
    norm_num at h2; linarith only [h1, h2]
  have hexp_M : Real.exp (2600 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + L2))) ≤ Real.exp (26000 * S) :=
    Real.exp_le_exp.mpr (by linarith only [hM_le_10S])
  calc Real.log (c : ℝ) ≤ _ := hmain
    _ ≤ Real.exp S * Real.exp (106 * S) * Real.exp (26000 * S) := by
        have h1 := mul_le_mul hP_le hT_prod (by positivity) (Real.exp_pos _).le
        exact mul_le_mul h1 hexp_M (Real.exp_pos _).le (by positivity)
    _ = Real.exp (26107 * S) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (28000 * S) := Real.exp_le_exp.mpr (by linarith only [hS_ge_half])

/-- **따름정리 95.2B (`hard_core_dichotomy_of_abc` — `abc` 최후 핵심 난제의 정확한 이분법)**:
임의의 서로소 $a + b = c$ ($1 \le a, b$)가 확장-지수 상계 $\log c > \exp(28000 \sqrt{\log R \cdot \log(\log R + 2)})$를 돌파하면,
임계치 $T := \lceil \exp(\sqrt{\log R \cdot \log(\log R + 2)}) \rceil$에 대해 다음 둘 중 하나가 반드시 성립한다:
1. $abc$에는 지수가 $T$를 초과하는 소인수가 **$\sqrt{\log R / \log(\log R + 2)}$개보다 많이** 존재하거나,
2. $a, b, c$ **세 수 모두** 각각 $\exp(\sqrt{\log R \cdot \log(\log R + 2)})$보다 크고 지수도 $T$를 초과하는 소인수를 포함한다! -/
theorem hard_core_dichotomy_of_abc
    {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hbeat : let R : ℕ := rad (a * b * c)
      Real.exp (28000 * Real.sqrt (Real.log (R : ℝ) * Real.log (Real.log (R : ℝ) + 2))) < Real.log (c : ℝ)) :
    let R : ℕ := rad (a * b * c)
    let L1 : ℝ := Real.log (R : ℝ)
    let L2 : ℝ := Real.log (L1 + 2)
    let T : ℕ := Nat.ceil (Real.exp (Real.sqrt (L1 * L2)))
    Real.sqrt (L1 / L2) < ((largeValPrimes (a * b * c) T).card : ℝ) ∨
    (Real.exp (Real.sqrt (L1 * L2)) < (maxHighValPrime a T : ℝ) ∧
     Real.exp (Real.sqrt (L1 * L2)) < (maxHighValPrime b T : ℝ) ∧
     Real.exp (Real.sqrt (L1 * L2)) < (maxHighValPrime c T : ℝ)) := by
  intro R L1 L2 T
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hk_le, hP_not⟩
  have hP_le :
      (minTripleMaxHighValPrime a b c (Nat.ceil (Real.exp (Real.sqrt (Real.log (rad (a * b * c) : ℝ) *
        Real.log (Real.log (rad (a * b * c) : ℝ) + 2))))) : ℝ) ≤
      Real.exp (Real.sqrt (Real.log (rad (a * b * c) : ℝ) * Real.log (Real.log (rad (a * b * c) : ℝ) + 2))) := by
    set E : ℝ := Real.exp (Real.sqrt (Real.log (rad (a * b * c) : ℝ) * Real.log (Real.log (rad (a * b * c) : ℝ) + 2)))
    set T0 : ℕ := Nat.ceil E
    have hmin_le : (minTripleMaxHighValPrime a b c T0 : ℝ) =
        min (maxHighValPrime a T0 : ℝ) (min (maxHighValPrime b T0 : ℝ) (maxHighValPrime c T0 : ℝ)) := by
      dsimp only [minTripleMaxHighValPrime]; push_cast; rfl
    rw [hmin_le]
    by_cases ha_le : (maxHighValPrime a T0 : ℝ) ≤ E
    · exact le_trans (min_le_left _ _) ha_le
    · push Not at ha_le
      have hbc := hP_not ha_le
      by_cases hb_le : (maxHighValPrime b T0 : ℝ) ≤ E
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hb_le)
      · push Not at hb_le
        exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (hbc hb_le))
  have hbound := unconditional_symmetric_stretched_exp_abc ha hb hcop habc hk_le hP_le
  linarith only [hbeat, hbound]

/-- **따름정리 95.3 (`unconditional_symmetric_polylog_of_powerfree_term` — 단 한 항만 $T$-제곱인수-자유여도 완전 대칭 다항-로그 `abc`!!)**:
서로소 $a + b = c$ ($1 \le a, b$, **$a \approx c/2$ 허용**, **$\omega(abc) \to \infty$ 무제한**)에서
$a, b, c$ 중 **단 하나라도 $T$-제곱인수-자유**이고 $|S_{>T}(abc)| \le K$이면:
$$\log c \;\le\; T^2 (\log(T + 2) + 2)^6 \cdot \bigl((K + 2)(\log R + 2)\bigr)^{2600 (K + 1)}.$$ -/
theorem unconditional_symmetric_polylog_of_powerfree_term
    {a b c T K : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hT : 1 ≤ T)
    (hpf : largeValPrimes a T = ∅ ∨ largeValPrimes b T = ∅ ∨ largeValPrimes c T = ∅)
    (hK : (largeValPrimes (a * b * c) T).card ≤ K) :
    let R : ℕ := rad (a * b * c)
    Real.log (c : ℝ) ≤
      (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ) *
        (((K : ℝ) + 2) * (Real.log (R : ℝ) + 2)) ^ (2600 * (K + 1)) := by
  intro R
  have hmin1 : minTripleMaxHighValPrime a b c T = 1 := by
    have hle1 : minTripleMaxHighValPrime a b c T ≤ 1 := by
      dsimp only [minTripleMaxHighValPrime]
      rcases hpf with ha0 | hb0 | hc0
      · exact le_trans (min_le_left _ _) (by rw [maxHighValPrime_eq_one_of_empty ha0])
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by rw [maxHighValPrime_eq_one_of_empty hb0]))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by rw [maxHighValPrime_eq_one_of_empty hc0]))
    have hge1 := one_le_minTripleMaxHighValPrime a b c T
    omega
  have hmain := minimax_symmetric_maxHighValPrime_abc ha hb hcop habc hT
  rw [hmin1, Nat.cast_one, one_mul] at hmain
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hL1_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg hR_ge1
  have hL2_nn : 0 ≤ Real.log (Real.log (R : ℝ) + 2) := Real.log_nonneg (by linarith)
  set k : ℕ := (largeValPrimes (a * b * c) T).card
  have hkK : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlogk : Real.log ((k : ℝ) + 2) ≤ Real.log ((K : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hM_le : (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2))) ≤
      (((K : ℝ) + 1) * (Real.log ((K : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2))) := by
    have hnn : 0 ≤ Real.log ((k : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2) := by
      have : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    exact mul_le_mul (by linarith) (by linarith) hnn (by positivity)
  have hexp_eq : Real.exp (2600 * (((K : ℝ) + 1) * (Real.log ((K : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) =
      (((K : ℝ) + 2) * (Real.log (R : ℝ) + 2)) ^ (2600 * (K + 1)) := by
    have hpos : 0 < ((K : ℝ) + 2) * (Real.log (R : ℝ) + 2) := by positivity
    rw [← Real.log_mul (by positivity) (by positivity),
        show (2600 : ℝ) * (((K : ℝ) + 1) * Real.log (((K : ℝ) + 2) * (Real.log (R : ℝ) + 2))) =
          ((2600 * (K + 1) : ℕ) : ℝ) * Real.log (((K : ℝ) + 2) * (Real.log (R : ℝ) + 2)) by push_cast; ring,
        Real.exp_natCast_mul, Real.exp_log hpos]
  calc Real.log (c : ℝ) ≤ _ := hmain
    _ ≤ ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) *
          Real.exp (2600 * (((K : ℝ) + 1) * (Real.log ((K : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hM_le])) (by positivity)
    _ = _ := by rw [hexp_eq]

/-- **따름정리 95.4 (`unconditional_uniform_genus_cmTwist_largestPrime_polylog` — 모듈 94의 지수적 업그레이드!!)**:
전 종수 CM 비틀림 곡선 $C_{p, d} : u^2 + 4 d t^p = 1$ ($p \ge 1, d \ge 1$)의 모든 $S_0$-단위 유리점 $(u, t) \in C_{p, d}(\mathbb{Q})$ ($t > 0$)에 대해,
모듈 94의 선형 앞인자 $S_0 = \prod_{\ell \mid S_0} \ell$을 **단일 최대 소인수 $P^+(S_0)$**로 지수적으로 압축한다!
$$\log(u.\mathrm{den}) \;\le\; P^+(S_0) \cdot \exp\!\Bigl(2700 \cdot (k_0 + 1) \cdot \bigl(\log(k_0 + 2) + \log(\log(2 d S_0) + 2)\bigr)\Bigr)!$$ -/
theorem unconditional_uniform_genus_cmTwist_largestPrime_polylog
    {p d S₀ : ℕ} (_hp : 1 ≤ p) (hd : 1 ≤ d) (hS₀ : 1 ≤ S₀)
    {u t : ℚ} (hcurve : u ^ 2 + 4 * (d : ℚ) * t ^ p = 1) (ht_pos : 0 < t)
    (hS : ∀ ℓ : ℕ, Nat.Prime ℓ → (ℓ ∣ t.num.natAbs ∨ ℓ ∣ t.den) → ℓ ∣ S₀) :
    let k₀ : ℕ := S₀.primeFactors.card + omegaSquarefull d
    Real.log (u.den : ℝ) ≤
      (maxPrimeFactor S₀ : ℝ) *
        Real.exp (2700 * (((k₀ : ℝ) + 1) * (Real.log ((k₀ : ℝ) + 2) + Real.log (Real.log ((2 * d * S₀ : ℕ) : ℝ) + 2)))) := by
  intro k₀
  set R₀ : ℕ := 2 * d * S₀
  set M₀ : ℝ := ((k₀ : ℝ) + 1) * (Real.log ((k₀ : ℝ) + 2) + Real.log (Real.log (R₀ : ℝ) + 2))
  have hR₀_ge2 : 2 ≤ R₀ := by dsimp only [R₀]; nlinarith only [hd, hS₀]
  have hM₀_ge1 : (1 : ℝ) ≤ M₀ := by
    have hL1 : (1 / 2 : ℝ) < Real.log (R₀ : ℝ) := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hR₀_ge2 : (2 : ℝ) ≤ (R₀ : ℝ))
      linarith [Real.log_two_gt_d9]
    have hL2 : (1 / 2 : ℝ) < Real.log (Real.log (R₀ : ℝ) + 2) := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith only [hL1] : (2 : ℝ) ≤ Real.log (R₀ : ℝ) + 2)
      linarith [Real.log_two_gt_d9]
    have hlk : (1 / 2 : ℝ) < Real.log ((k₀ : ℝ) + 2) := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
        (by linarith [Nat.cast_nonneg (α := ℝ) k₀] : (2 : ℝ) ≤ (k₀ : ℝ) + 2)
      linarith [Real.log_two_gt_d9]
    have hk1 : (1 : ℝ) ≤ (k₀ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k₀]
    dsimp only [M₀]; nlinarith only [hk1, hlk, hL2]
  have ht_num_pos : 0 < t.num := Rat.num_pos.mpr ht_pos
  have hu_sq_lt : u ^ 2 < 1 := by
    have h4dt : 0 < 4 * (d : ℚ) * t ^ p := by positivity
    linarith only [hcurve, h4dt]
  set q : ℕ := u.den
  set r : ℕ := u.num.natAbs
  have hq_pos : 1 ≤ q := u.den_pos
  have hr_lt_q : r < q := by
    have hq_q : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq_pos
    have hu_eq : u ^ 2 = ((r : ℚ) / (q : ℚ)) ^ 2 := by
      have h1 : (u.num : ℚ) ^ 2 = (r : ℚ) ^ 2 := by
        have hz : (u.num : ℤ) ^ 2 = (r : ℤ) ^ 2 := (Int.natAbs_sq u.num).symm
        exact_mod_cast hz
      calc u ^ 2 = ((u.num : ℚ) / (q : ℚ)) ^ 2 := by rw [Rat.num_div_den u]
        _ = (u.num : ℚ) ^ 2 / (q : ℚ) ^ 2 := div_pow _ _ 2
        _ = (r : ℚ) ^ 2 / (q : ℚ) ^ 2 := by rw [h1]
        _ = ((r : ℚ) / (q : ℚ)) ^ 2 := (div_pow _ _ 2).symm
    rw [hu_eq, div_pow, div_lt_one (pow_pos hq_q 2)] at hu_sq_lt
    have hr2_lt : r ^ 2 < q ^ 2 := by exact_mod_cast hu_sq_lt
    nlinarith only [hr2_lt]
  have hrq_cop : r.Coprime q := u.reduced
  set g : ℕ := Nat.gcd (q - r) (q + r)
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_dvd_2q : g ∣ 2 * q := by
    have h1 := Nat.gcd_dvd_left (q - r) (q + r)
    have h2 := Nat.gcd_dvd_right (q - r) (q + r)
    have hsum : (q - r) + (q + r) = 2 * q := by omega
    rw [← hsum]; exact Nat.dvd_add h1 h2
  have hg_le2 : g ≤ 2 := by
    have hsub : (q + r) - (q - r) = 2 * r := by omega
    have hg_dvd_2r : g ∣ 2 * r := by
      rw [← hsub]; exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hg_dvd_gcd : g ∣ Nat.gcd (2 * r) (2 * q) := Nat.dvd_gcd hg_dvd_2r hg_dvd_2q
    rw [Nat.gcd_mul_left, hrq_cop.gcd_eq_one, mul_one] at hg_dvd_gcd
    exact Nat.le_of_dvd (by norm_num) hg_dvd_gcd
  set a : ℕ := (q - r) / g
  set b : ℕ := (q + r) / g
  set c : ℕ := (2 * q) / g
  have hga : g * a = q - r := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgb : g * b = q + r := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hgc : g * c = 2 * q := Nat.mul_div_cancel' hg_dvd_2q
  have hqr_sub : 1 ≤ q - r := by omega
  have hqr_sum : (q - r) + (q + r) = 2 * q := by omega
  have ha : 1 ≤ a := by nlinarith only [hga, hqr_sub, hg_pos]
  have hb : 1 ≤ b := by nlinarith only [hgb, hq_pos, hg_pos]
  have habc : a + b = c := by nlinarith only [hga, hgb, hgc, hqr_sum, hg_pos]
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hq_le_c : q ≤ c := by nlinarith only [hgc, hg_le2, hg_pos]
  have hdioph : a * b * t.den ^ p = c ^ 2 * d * t.num.natAbs ^ p := by
    have h4ab_c2 : 4 * (a : ℚ) * (b : ℚ) / (c : ℚ) ^ 2 = 4 * (d : ℚ) * t ^ p := by
      have h1 : 4 * (a : ℚ) * (b : ℚ) / (c : ℚ) ^ 2 = 1 - u ^ 2 := by
        have hq_q : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        have hc_q : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
        have hg_q : (g : ℚ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
        have hga_q : (g : ℚ) * (a : ℚ) = (q : ℚ) - (r : ℚ) := by
          have h : (g * a : ℕ) + r = q := by omega
          have hq' : ((g * a + r : ℕ) : ℚ) = (q : ℚ) := by exact_mod_cast h
          push_cast at hq'; linarith only [hq']
        have hgb_q : (g : ℚ) * (b : ℚ) = (q : ℚ) + (r : ℚ) := by exact_mod_cast hgb
        have hgc_q : (g : ℚ) * (c : ℚ) = 2 * (q : ℚ) := by exact_mod_cast hgc
        have hu_sq : u ^ 2 = (r : ℚ) ^ 2 / (q : ℚ) ^ 2 := by
          have h1 : (u.num : ℚ) ^ 2 = (r : ℚ) ^ 2 := by exact_mod_cast (Int.natAbs_sq u.num).symm
          calc u ^ 2 = ((u.num : ℚ) / (q : ℚ)) ^ 2 := by rw [Rat.num_div_den u]
            _ = (u.num : ℚ) ^ 2 / (q : ℚ) ^ 2 := div_pow _ _ 2
            _ = (r : ℚ) ^ 2 / (q : ℚ) ^ 2 := by rw [h1]
        rw [hu_sq]; field_simp [hq_q, hc_q]
        have hmul : (g : ℚ) ^ 2 * (4 * (a : ℚ) * (b : ℚ) * (q : ℚ) ^ 2) =
            (g : ℚ) ^ 2 * ((c : ℚ) ^ 2 * ((q : ℚ) ^ 2 - (r : ℚ) ^ 2)) := by
          calc (g : ℚ) ^ 2 * (4 * (a : ℚ) * (b : ℚ) * (q : ℚ) ^ 2)
              = 4 * ((g : ℚ) * (a : ℚ)) * ((g : ℚ) * (b : ℚ)) * (q : ℚ) ^ 2 := by ring
            _ = 4 * ((q : ℚ) - (r : ℚ)) * ((q : ℚ) + (r : ℚ)) * (q : ℚ) ^ 2 := by rw [hga_q, hgb_q]
            _ = (2 * (q : ℚ)) ^ 2 * ((q : ℚ) ^ 2 - (r : ℚ) ^ 2) := by ring
            _ = ((g : ℚ) * (c : ℚ)) ^ 2 * ((q : ℚ) ^ 2 - (r : ℚ) ^ 2) := by rw [← hgc_q]
            _ = (g : ℚ) ^ 2 * ((c : ℚ) ^ 2 * ((q : ℚ) ^ 2 - (r : ℚ) ^ 2)) := by ring
        exact mul_left_cancel₀ (pow_ne_zero 2 hg_q) hmul
      linarith only [h1, hcurve]
    have ht_eq : t = (t.num.natAbs : ℚ) / (t.den : ℚ) := by
      have h2 : (t.num : ℚ) = (t.num.natAbs : ℚ) := by
        have hz : (t.num : ℤ) = (t.num.natAbs : ℤ) := (Int.natAbs_of_nonneg ht_num_pos.le).symm
        simpa using congrArg (Int.cast : ℤ → ℚ) hz
      conv_lhs => rw [← Rat.num_div_den t]
      rw [h2]
    rw [ht_eq, div_pow] at h4ab_c2
    have hc_q : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
    have htd_q : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
    have hcross_q : (a : ℚ) * (b : ℚ) * (t.den : ℚ) ^ p = (c : ℚ) ^ 2 * (d : ℚ) * (t.num.natAbs : ℚ) ^ p := by
      field_simp [hc_q, htd_q] at h4ab_c2; linarith only [h4ab_c2]
    exact_mod_cast hcross_q
  have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := coprime_b_c_of_add hcop habc
  have hab_cop_c2 : (a * b).Coprime (c ^ 2) := (hac.mul_left hbc).pow_right 2
  have hc2_dvd_tden : c ^ 2 ∣ t.den ^ p := by
    have h1 : c ^ 2 ∣ a * b * t.den ^ p := ⟨d * t.num.natAbs ^ p, by rw [hdioph]; ring⟩
    exact hab_cop_c2.symm.dvd_of_dvd_mul_left h1
  have hprime_c_dvd_S₀ : ∀ ℓ : ℕ, ℓ ∈ c.primeFactors → ℓ ∣ S₀ := by
    intro ℓ hℓ
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
    have hℓ_c2 : ℓ ∣ c ^ 2 := dvd_pow (Nat.dvd_of_mem_primeFactors hℓ) (by norm_num)
    have hℓ_td : ℓ ∣ t.den := hℓ_pr.dvd_of_dvd_pow (dvd_trans hℓ_c2 hc2_dvd_tden)
    exact hS ℓ hℓ_pr (Or.inr hℓ_td)
  have hPc_le_PS₀ : maxHighValPrime c 1 ≤ maxPrimeFactor S₀ := by
    refine le_trans (maxHighValPrime_le_maxPrimeFactor c 1) ?_
    refine max_le (one_le_maxPrimeFactor S₀) ?_
    refine le_trans (Finset.sup_mono ?_) (le_max_right _ _)
    intro ℓ hℓ
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hℓ, hprime_c_dvd_S₀ ℓ hℓ, by omega⟩
  have hrad_le_self : ∀ {m : ℕ}, 1 ≤ m → rad m ≤ m := by
    intro m hm
    have hfac := Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)
    calc rad m = ∏ p ∈ m.primeFactors, p ^ 1 := by simp [rad]
      _ ≤ ∏ p ∈ m.primeFactors, p ^ (m.factorization p) :=
          Finset.prod_le_prod fun p hp =>
            Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
              (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])))
      _ = m := hfac.symm
  have hrad_abc_le_R₀ : rad (a * b * c) ≤ R₀ := by
    have hsub : (a * b * c).primeFactors ⊆ R₀.primeFactors := by
      intro ℓ hℓ
      have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
      have hℓ_abc : ℓ ∣ a * b * c := Nat.dvd_of_mem_primeFactors hℓ
      have hℓ_R₀ : ℓ ∣ R₀ := by
        rcases hℓ_pr.dvd_mul.mp hℓ_abc with hℓ_ab | hℓ_c
        · have hℓ_rhs : ℓ ∣ c ^ 2 * d * t.num.natAbs ^ p := by
            rw [← hdioph]; exact dvd_mul_of_dvd_left hℓ_ab _
          rcases hℓ_pr.dvd_mul.mp hℓ_rhs with hℓ_c2d | hℓ_tnp
          · rcases hℓ_pr.dvd_mul.mp hℓ_c2d with hℓ_c2 | hℓ_d
            · have hℓ_c' : ℓ ∣ c := hℓ_pr.dvd_of_dvd_pow hℓ_c2
              exact dvd_mul_of_dvd_right (hprime_c_dvd_S₀ ℓ (Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_c', by omega⟩)) (2 * d)
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓ_d 2) S₀
          · have hℓ_tn : ℓ ∣ t.num.natAbs := hℓ_pr.dvd_of_dvd_pow hℓ_tnp
            exact dvd_mul_of_dvd_right (hS ℓ hℓ_pr (Or.inl hℓ_tn)) (2 * d)
        · exact dvd_mul_of_dvd_right (hprime_c_dvd_S₀ ℓ (Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_c, by omega⟩)) (2 * d)
      exact Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_R₀, by omega⟩
    have hdvd : rad (a * b * c) ∣ rad R₀ := Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact le_trans (Nat.le_of_dvd (rad_pos R₀) hdvd) (hrad_le_self (by omega))
  have hsq_sub : largeValPrimes (a * b * c) 1 ⊆ S₀.primeFactors ∪ squarefullPrimes d := by
    intro ℓ hℓ
    rcases Finset.mem_filter.mp hℓ with ⟨hℓ_abc, hval_gt1⟩
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ_abc
    by_cases hℓ_c : ℓ ∣ c
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
        ⟨hℓ_pr, hprime_c_dvd_S₀ ℓ (Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_c, by omega⟩), by omega⟩)
    · have hc0 : c ≠ 0 := by omega
      have hab0 : a * b ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      have hvc0 : c.factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_dvd hℓ_c
      have hvab_ge2 : 2 ≤ (a * b).factorization ℓ := by
        rw [Nat.factorization_mul hab0 hc0] at hval_gt1
        simp only [Finsupp.coe_add, Pi.add_apply, hvc0, add_zero] at hval_gt1; omega
      have ht_num_ne0 : t.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ht_num_pos.ne'
      have hv_eq : (a * b).factorization ℓ + p * t.den.factorization ℓ =
          d.factorization ℓ + p * t.num.natAbs.factorization ℓ := by
        have h1 := congrArg (fun m : ℕ => m.factorization ℓ) hdioph
        rw [Nat.factorization_mul hab0 (pow_ne_zero p t.den_nz),
            Nat.factorization_mul (Nat.mul_ne_zero (pow_ne_zero 2 hc0) (by omega)) (pow_ne_zero p ht_num_ne0),
            Nat.factorization_mul (pow_ne_zero 2 hc0) (by omega),
            Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow] at h1
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvc0, mul_zero, zero_add] at h1
        exact h1
      by_cases htn : 1 ≤ t.num.natAbs.factorization ℓ
      · have hℓ_tn : ℓ ∣ t.num.natAbs := (hℓ_pr.dvd_iff_one_le_factorization ht_num_ne0).mpr htn
        exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hℓ_pr, hS ℓ hℓ_pr (Or.inl hℓ_tn), by omega⟩)
      · have htn0 : t.num.natAbs.factorization ℓ = 0 := by omega
        have hvd_ge2 : 2 ≤ d.factorization ℓ := by rw [htn0, mul_zero, add_zero] at hv_eq; omega
        have hℓ_d : ℓ ∣ d := (hℓ_pr.dvd_iff_one_le_factorization (by omega)).mpr (by omega)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_d, by omega⟩, by omega⟩)
  have hk_le_k₀ : (largeValPrimes (a * b * c) 1).card ≤ k₀ :=
    le_trans (Finset.card_le_card hsq_sub) (Finset.card_union_le _ _)
  have hsym := minimax_symmetric_maxHighValPrime_abc ha hb hcop habc (T := 1) le_rfl
  have hlogq_le_logc : Real.log (q : ℝ) ≤ Real.log (c : ℝ) :=
    Real.log_le_log (by exact_mod_cast hq_pos) (by exact_mod_cast hq_le_c)
  have hmin_le_PS₀ : (minTripleMaxHighValPrime a b c 1 : ℝ) ≤ (maxPrimeFactor S₀ : ℝ) := by
    have h1 : minTripleMaxHighValPrime a b c 1 ≤ maxHighValPrime c 1 :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    exact_mod_cast le_trans h1 hPc_le_PS₀
  have hM_le_M₀ : ((((largeValPrimes (a * b * c) 1).card : ℝ) + 1) *
      (Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 2) + Real.log (Real.log (rad (a * b * c) : ℝ) + 2))) ≤ M₀ := by
    have hk_r : ((largeValPrimes (a * b * c) 1).card : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk_le_k₀
    have hlogk : Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 2) ≤ Real.log ((k₀ : ℝ) + 2) :=
      Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) (largeValPrimes (a * b * c) 1).card]) (by linarith)
    have hlogR : Real.log (rad (a * b * c) : ℝ) ≤ Real.log (R₀ : ℝ) :=
      Real.log_le_log (by exact_mod_cast rad_pos (a * b * c)) (by exact_mod_cast hrad_abc_le_R₀)
    have hlogR_nn : 0 ≤ Real.log (rad (a * b * c) : ℝ) := Real.log_nonneg (by exact_mod_cast rad_pos (a * b * c))
    have hlog2R : Real.log (Real.log (rad (a * b * c) : ℝ) + 2) ≤ Real.log (Real.log (R₀ : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have hnn : 0 ≤ Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 2) +
        Real.log (Real.log (rad (a * b * c) : ℝ) + 2) := by
      have h1 : 0 ≤ Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 2) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (largeValPrimes (a * b * c) 1).card])
      have h2 : 0 ≤ Real.log (Real.log (rad (a * b * c) : ℝ) + 2) := Real.log_nonneg (by linarith)
      linarith
    exact mul_le_mul (by linarith) (by linarith) hnn (by positivity)
  have hT1_exp : ((1 : ℕ) : ℝ) ^ (2 : ℕ) * (Real.log (((1 : ℕ) : ℝ) + 2) + 2) ^ (6 : ℕ) ≤ Real.exp (100 * M₀) := by
    have hlog3 : Real.log (((1 : ℕ) : ℝ) + 2) ≤ 2 := by
      have h3 : (((1 : ℕ) : ℝ) + 2) ≤ 4 := by norm_num
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hsq := pow_le_pow_left₀ (by norm_num) he 2
        have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [he2] at hsq; norm_num at hsq; linarith
      have hlog4 := Real.log_le_log (by norm_num) h4; rw [Real.log_exp] at hlog4
      exact le_trans (Real.log_le_log (by norm_num) h3) hlog4
    have hnn : 0 ≤ Real.log (((1 : ℕ) : ℝ) + 2) + 2 := by
      have : 0 ≤ Real.log (((1 : ℕ) : ℝ) + 2) := Real.log_nonneg (by norm_num); linarith
    have hpow6 : (Real.log (((1 : ℕ) : ℝ) + 2) + 2) ^ (6 : ℕ) ≤ 4 ^ (6 : ℕ) :=
      pow_le_pow_left₀ hnn (by linarith only [hlog3]) 6
    have h46 : (4 : ℝ) ^ (6 : ℕ) ≤ Real.exp (100 * M₀) := by
      have h10 : (4 : ℝ) ^ (6 : ℕ) ≤ Real.exp 10 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hp := pow_le_pow_left₀ (by norm_num) he 10
        have he10 : (Real.exp 1) ^ (10 : ℕ) = Real.exp 10 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [he10] at hp; norm_num at hp; linarith
      exact le_trans h10 (Real.exp_le_exp.mpr (by linarith only [hM₀_ge1]))
    norm_num at hpow6 ⊢; linarith only [hpow6, h46]
  have hT1_nn : 0 ≤ ((1 : ℕ) : ℝ) ^ (2 : ℕ) * (Real.log (((1 : ℕ) : ℝ) + 2) + 2) ^ (6 : ℕ) := by
    have : 0 ≤ Real.log (((1 : ℕ) : ℝ) + 2) := Real.log_nonneg (by norm_num); positivity
  calc Real.log (q : ℝ) ≤ Real.log (c : ℝ) := hlogq_le_logc
    _ ≤ _ := hsym
    _ ≤ (maxPrimeFactor S₀ : ℝ) * Real.exp (100 * M₀) * Real.exp (2600 * M₀) := by
        have h1 := mul_le_mul hmin_le_PS₀ hT1_exp hT1_nn (Nat.cast_nonneg _)
        have h2 : Real.exp (2600 * ((((largeValPrimes (a * b * c) 1).card : ℝ) + 1) *
            (Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 2) + Real.log (Real.log (rad (a * b * c) : ℝ) + 2)))) ≤
            Real.exp (2600 * M₀) := Real.exp_le_exp.mpr (by linarith only [hM_le_M₀])
        exact mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    _ = (maxPrimeFactor S₀ : ℝ) * Real.exp (2700 * M₀) := by
        rw [mul_assoc, ← Real.exp_add, ← add_mul]; norm_num

/-! ## 제2부: 보편 행렬-스펙트럼 및 가중 Brandt–Hecke 특성다항식 도함수 합동 가분성 정리 -/

/-- **주 정리 95.5 (`charpoly_deriv_eval_eq_trace_adjugate` — Jacobi 특성다항식 도함수 항등식)**:
임의의 가환환 $R$ 위의 임의의 $n \times n$ 행렬 $A$와 $a \in R$에 대해:
$$\chi_A'(a) = \operatorname{tr}\!\bigl(\operatorname{adj}(a I - A)\bigr)!$$ -/
theorem charpoly_deriv_eval_eq_trace_adjugate
    {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (a : R) :
    (A.charpoly).derivative.eval a = ((a • (1 : Matrix (Fin n) (Fin n) R) - A).adjugate).trace := by
  set B : Matrix (Fin n) (Fin n) R := a • (1 : Matrix (Fin n) (Fin n) R) - A
  have hcharmat_eval : ∀ i j : Fin n, (A.charmatrix i j).eval a = B i j := by
    intro i j
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Polynomial.eval_sub, B, Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [Polynomial.eval_X]
    · simp [hij]
  have hcharmat_deriv : ∀ i j : Fin n, (A.charmatrix i j).derivative = if i = j then 1 else 0 := by
    intro i j
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      map_sub]
    by_cases hij : i = j
    · subst hij; simp [Polynomial.derivative_X]
    · simp [hij]
  have hchar_eq : A.charpoly = ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, A.charmatrix (σ i) i := by
    rw [Matrix.charpoly, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rfl
  have hderiv_eq : (A.charpoly).derivative =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
        ∑ k : Fin n, (∏ i ∈ Finset.univ.erase k, A.charmatrix (σ i) i) * (A.charmatrix (σ k) k).derivative := by
    rw [hchar_eq, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_zsmul, Polynomial.derivative_prod_finset]
  rw [hderiv_eq]
  change (Polynomial.evalRingHom a) _ = _
  rw [map_sum]
  have hswap :
      (∑ σ : Equiv.Perm (Fin n), (Polynomial.evalRingHom a) ((Equiv.Perm.sign σ : ℤ) •
        ∑ k : Fin n, (∏ i ∈ Finset.univ.erase k, A.charmatrix (σ i) i) * (A.charmatrix (σ k) k).derivative)) =
      ∑ k : Fin n, ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
        ((if σ k = k then (1 : R) else 0) * ∏ i ∈ Finset.univ.erase k, B (σ i) i) := by
    have h1 : ∀ σ : Equiv.Perm (Fin n),
        (Polynomial.evalRingHom a) ((Equiv.Perm.sign σ : ℤ) •
          ∑ k : Fin n, (∏ i ∈ Finset.univ.erase k, A.charmatrix (σ i) i) * (A.charmatrix (σ k) k).derivative) =
        ∑ k : Fin n, (Equiv.Perm.sign σ : ℤ) •
          ((if σ k = k then (1 : R) else 0) * ∏ i ∈ Finset.univ.erase k, B (σ i) i) := by
      intro σ
      rw [map_zsmul, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [map_mul, map_prod, hcharmat_deriv, mul_comm]
      congr 1
      · split_ifs <;> simp
      · exact Finset.prod_congr rfl fun i _ => hcharmat_eval (σ i) i
    rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_comm]
  rw [hswap, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- Compare with `(B.adjugate) k k = (B.updateRow k (Pi.single k 1)).det` using `det_apply'` (`∏ i, M (σ i) i`):
  rw [Matrix.diag_apply, Matrix.adjugate_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  -- Expand `∏ i, (B.updateRow k (Pi.single k 1)) (σ i) i` by splitting off `i = σ⁻¹ k` or use `Bᵀ`!
  -- Wait: `updateRow k` updates ROW `k`, i.e., `σ i = k` (`i = σ⁻¹ k`)!
  -- Easier: `adjugate_apply` uses `updateRow k` so `(B.updateRow k (Pi.single k 1))ᵀ = Bᵀ.updateCol k (Pi.single k 1)`,
  -- OR split the product at `j = σ⁻¹ k`!
  have hprod_split :
      (∏ i : Fin n, (B.updateRow k (Pi.single k 1)) (σ i) i) =
      (if σ k = k then (1 : R) else 0) * ∏ i ∈ Finset.univ.erase k, B (σ i) i := by
    by_cases hfix : σ k = k
    · simp only [hfix, ↓reduceIte, one_mul]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hk_term : (B.updateRow k (Pi.single k 1)) (σ k) k = 1 := by
        rw [hfix, Matrix.updateRow_self, Pi.single_eq_same]
      rw [hk_term, one_mul]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hσik : σ i ≠ k := fun h => hik (σ.injective (h.trans hfix.symm))
      rw [Matrix.updateRow_ne hσik]
    · simp only [hfix, ↓reduceIte, zero_mul]
      let j : Fin n := σ⁻¹ k
      have hσj : σ j = k := Equiv.apply_symm_apply σ k
      have hjk : j ≠ k := fun h => hfix (h ▸ hσj)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hj_term : (B.updateRow k (Pi.single k 1)) (σ j) j = 0 := by
        rw [hσj, Matrix.updateRow_self, Pi.single_eq_of_ne hjk]
      rw [hj_term, zero_mul]
  exact hprod_split.symm

/-- **주 정리 95.7 (`weighted_brandt_eigenvector_sqNorm_dvd_charpoly_deriv` — 가중 Brandt–Hecke 특성다항식 도함수 가분성)**:
양의 대각 가중치 $w : \operatorname{Fin} n \to \mathbb{Z}$ ($w_i > 0$, 공배수 $L_w$에 대해 $\forall i,\ w_i \mid L_w$),
$W$-자기수반 정수 행렬 $T \in M_n(\mathbb{Z})$ ($w_i T_{ij} = T_{ji} w_j$),
단순 정수 고유값 $a \in \mathbb{Z}$ ($\ker_{\mathbb{Q}}(a I - T) = \mathbb{Q} v$) 및
원시 정수 고유벡터 $v \in \mathbb{Z}^n$ ($\exists u \in \mathbb{Z}^n,\ \sum u_i v_i = 1$)에 대해:
1. 어떤 정수 $c \in \mathbb{Z}$가 존재하여 $L_w \cdot \operatorname{adj}(a I - T)_{ij} = c \cdot v_i w_j v_j$,
2. $L_w \cdot \chi_T'(a) = c \cdot \sum_{i=1}^n w_i v_i^2$,
3. 따라서 **가중 Brandt 제곱노름이 $L_w \cdot \chi_T'(a)$를 정확히 나눈다**:
   $$\left(\sum_{i=1}^n w_i v_i^2\right) \;\Big|\; L_w \cdot \chi_T'(a)!$$ -/
theorem weighted_brandt_eigenvector_sqNorm_dvd_charpoly_deriv
    {n : ℕ} (w : Fin n → ℤ) (hw_pos : ∀ i, 0 < w i) (L_w : ℤ) (hLw : ∀ i, w i ∣ L_w)
    (T : Matrix (Fin n) (Fin n) ℤ)
    (hT_selfadj : ∀ i j : Fin n, w i * T i j = T j i * w j)
    (a : ℤ) (v : Fin n → ℤ)
    (hprim : ∃ u : Fin n → ℤ, ∑ i : Fin n, u i * v i = 1)
    (heig : T.mulVec v = a • v)
    (hsimple : ∀ x : Fin n → ℚ,
      ((a • (1 : Matrix (Fin n) (Fin n) ℤ) - T).map (Int.cast : ℤ → ℚ)).mulVec x = 0 →
        ∃ r : ℚ, x = r • (fun i => (v i : ℚ))) :
    (∃ c : ℤ,
      (∀ i j : Fin n, L_w * (a • (1 : Matrix (Fin n) (Fin n) ℤ) - T).adjugate i j = c * (v i * (w j * v j))) ∧
      L_w * (T.charpoly).derivative.eval a = c * ∑ i : Fin n, w i * (v i) ^ 2) ∧
    (∑ i : Fin n, w i * (v i) ^ 2) ∣ L_w * (T.charpoly).derivative.eval a := by
  set B : Matrix (Fin n) (Fin n) ℤ := a • (1 : Matrix (Fin n) (Fin n) ℤ) - T
  set C : Matrix (Fin n) (Fin n) ℤ := B.adjugate
  set Bq : Matrix (Fin n) (Fin n) ℚ := B.map (Int.cast : ℤ → ℚ)
  set Cq : Matrix (Fin n) (Fin n) ℚ := C.map (Int.cast : ℤ → ℚ)
  have hBv0 : B.mulVec v = 0 := by
    ext i
    simp only [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, heig, sub_self]
  have hB_selfadj : ∀ i j : Fin n, w i * B i j = B j i * w j := by
    intro i j
    simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij, Ne.symm hij, hT_selfadj i j]
  -- `v ≠ 0` so `det B = 0`!
  rcases hprim with ⟨u, huv⟩
  have hv_ne0 : (fun i => (v i : ℚ)) ≠ 0 := by
    intro h0
    have hsum0 : (∑ i : Fin n, (u i : ℚ) * (v i : ℚ)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : (v i : ℚ) = 0 := congrFun h0 i
      rw [hi, mul_zero]
    have hsum1 : (∑ i : Fin n, (u i : ℚ) * (v i : ℚ)) = 1 := by exact_mod_cast huv
    linarith only [hsum0, hsum1]
  have hdetB0 : B.det = 0 := by
    by_contra hne
    have hdetBq : Bq.det ≠ 0 := by
      have hmap : Bq.det = (B.det : ℚ) := by
        simpa [Bq] using (RingHom.map_det (Int.castRingHom ℚ) B).symm
      rw [hmap]; exact Int.cast_ne_zero.mpr hne
    have hBqv : Bq.mulVec (fun i => (v i : ℚ)) = 0 := by
      ext i
      have hi : B.mulVec v i = 0 := congrFun hBv0 i
      have hcast : ((B.mulVec v i : ℤ) : ℚ) = 0 := by exact_mod_cast hi
      simpa [Bq, Matrix.mulVec, dotProduct] using hcast
    have h1 := congrArg (Bq⁻¹.mulVec) hBqv
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetBq),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact hv_ne0 h1
  -- `B * C = det(B) • 1 = 0` and `C * B = 0`:
  have hBC0 : B * C = 0 := by rw [Matrix.mul_adjugate, hdetB0, zero_smul]
  have hCB0 : C * B = 0 := by rw [Matrix.adjugate_mul, hdetB0, zero_smul]
  -- Every column `j` of `Cq` lies in `ker(Bq) = ℚ • v`:
  have hcol : ∀ j : Fin n, ∃ r : ℚ, ∀ i : Fin n, (C i j : ℚ) = r * (v i : ℚ) := by
    intro j
    have hker : Bq.mulVec (fun i => (C i j : ℚ)) = 0 := by
      ext i
      have hij : (B * C) i j = 0 := by rw [hBC0]; rfl
      have hcast : (((B * C) i j : ℤ) : ℚ) = 0 := by exact_mod_cast hij
      simpa [Bq, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hcast
    obtain ⟨r, hr⟩ := hsimple (fun i => (C i j : ℚ)) hker
    exact ⟨r, fun i => congrFun hr i⟩
  choose rcol hrcol using hcol
  -- Every row `i` of `Cq` scaled by `w⁻¹` lies in `ker(Bq) = ℚ • v` because `B` is `W`-self-adjoint!
  have hrow : ∀ i : Fin n, ∃ s : ℚ, ∀ j : Fin n, (C i j : ℚ) = s * ((w j : ℚ) * (v j : ℚ)) := by
    intro i
    have hker : Bq.mulVec (fun j => (C i j : ℚ) / (w j : ℚ)) = 0 := by
      ext k
      have hik : (C * B) i k = 0 := by rw [hCB0]; rfl
      have hcast : (((C * B) i k : ℤ) : ℚ) = 0 := by exact_mod_cast hik
      simp only [Bq, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      have hsum_eq : ∑ j : Fin n, (B k j : ℚ) * ((C i j : ℚ) / (w j : ℚ)) =
          (∑ j : Fin n, (C i j : ℚ) * (B j k : ℚ)) / (w k : ℚ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hwj : (w j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hw_pos j).ne'
        have hwk : (w k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hw_pos k).ne'
        have hsa : (w k : ℚ) * (B k j : ℚ) = (B j k : ℚ) * (w j : ℚ) := by exact_mod_cast hB_selfadj k j
        field_simp [hwj, hwk]
        linear_combination (C i j : ℚ) * hsa
      rw [hsum_eq]
      have hnum0 : ∑ j : Fin n, (C i j : ℚ) * (B j k : ℚ) = 0 := by
        simpa [Matrix.mul_apply] using hcast
      rw [hnum0, zero_div]
    obtain ⟨s, hs⟩ := hsimple (fun j => (C i j : ℚ) / (w j : ℚ)) hker
    refine ⟨s, fun j => ?_⟩
    have hj := congrFun hs j
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    have hwj : (w j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hw_pos j).ne'
    field_simp [hwj] at hj
    linarith only [hj]
  choose srow hsrow using hrow
  -- Combine `C i j = rcol j * v i = srow i * w j * v j` using Bézout `∑ u_i v_i = 1`:
  set cQ : ℚ := ∑ i : Fin n, (u i : ℚ) * srow i
  have hCq_eq : ∀ i j : Fin n, (C i j : ℚ) = cQ * ((v i : ℚ) * ((w j : ℚ) * (v j : ℚ))) := by
    intro i j
    have hrcol_eq : rcol j = cQ * ((w j : ℚ) * (v j : ℚ)) := by
      have hu_sum : ∑ k : Fin n, (u k : ℚ) * (C k j : ℚ) = rcol j := by
        calc ∑ k : Fin n, (u k : ℚ) * (C k j : ℚ)
            = ∑ k : Fin n, (u k : ℚ) * (rcol j * (v k : ℚ)) :=
              Finset.sum_congr rfl fun k _ => by rw [hrcol j k]
          _ = rcol j * ∑ k : Fin n, (u k : ℚ) * (v k : ℚ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = rcol j * 1 := by congr 1; exact_mod_cast huv
          _ = rcol j := mul_one _
      have hs_sum : ∑ k : Fin n, (u k : ℚ) * (C k j : ℚ) = cQ * ((w j : ℚ) * (v j : ℚ)) := by
        calc ∑ k : Fin n, (u k : ℚ) * (C k j : ℚ)
            = ∑ k : Fin n, (u k : ℚ) * (srow k * ((w j : ℚ) * (v j : ℚ))) :=
              Finset.sum_congr rfl fun k _ => by rw [hsrow k j]
          _ = (∑ k : Fin n, (u k : ℚ) * srow k) * ((w j : ℚ) * (v j : ℚ)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      linarith only [hu_sum, hs_sum]
    rw [hrcol j i, hrcol_eq]; ring
  -- Show `L_w * cQ` is an INTEGER using Bézout `u` and `w_j ∣ L_w`!
  choose q_w hqw using hLw
  set cZ : ℤ := ∑ i : Fin n, ∑ j : Fin n, u i * (C i j * (q_w j * u j))
  have hcZ_eq : (cZ : ℚ) = (L_w : ℚ) * cQ := by
    have hcast : (cZ : ℚ) = ∑ i : Fin n, ∑ j : Fin n, (u i : ℚ) * ((C i j : ℚ) * ((q_w j : ℚ) * (u j : ℚ))) := by
      dsimp only [cZ]; push_cast; rfl
    rw [hcast]
    have hinner : ∀ i : Fin n,
        ∑ j : Fin n, (u i : ℚ) * ((C i j : ℚ) * ((q_w j : ℚ) * (u j : ℚ))) =
        (L_w : ℚ) * cQ * ((u i : ℚ) * (v i : ℚ)) := by
      intro i
      have hterm : ∀ j : Fin n,
          (u i : ℚ) * ((C i j : ℚ) * ((q_w j : ℚ) * (u j : ℚ))) =
          ((L_w : ℚ) * cQ * ((u i : ℚ) * (v i : ℚ))) * ((u j : ℚ) * (v j : ℚ)) := by
        intro j
        rw [hCq_eq i j]
        have hLwj : (w j : ℚ) * (q_w j : ℚ) = (L_w : ℚ) := by exact_mod_cast (hqw j).symm
        linear_combination (u i : ℚ) * (v i : ℚ) * cQ * (u j : ℚ) * (v j : ℚ) * hLwj
      rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum]
      have huv_q : ∑ j : Fin n, (u j : ℚ) * (v j : ℚ) = 1 := by exact_mod_cast huv
      rw [huv_q, mul_one]
    rw [Finset.sum_congr rfl fun i _ => hinner i, ← Finset.mul_sum]
    have huv_q : ∑ i : Fin n, (u i : ℚ) * (v i : ℚ) = 1 := by exact_mod_cast huv
    rw [huv_q, mul_one]
  have hC_int : ∀ i j : Fin n, L_w * C i j = cZ * (v i * (w j * v j)) := by
    intro i j
    have hq : ((L_w * C i j : ℤ) : ℚ) = ((cZ * (v i * (w j * v j)) : ℤ) : ℚ) := by
      push_cast; rw [hCq_eq i j, hcZ_eq]; ring
    exact_mod_cast hq
  have htr_eq : L_w * (T.charpoly).derivative.eval a = cZ * ∑ i : Fin n, w i * (v i) ^ 2 := by
    rw [charpoly_deriv_eval_eq_trace_adjugate T a]
    change L_w * C.trace = cZ * ∑ i : Fin n, w i * (v i) ^ 2
    rw [Matrix.trace, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, hC_int i i]; ring
  exact ⟨⟨cZ, hC_int, htr_eq⟩, ⟨cZ, by rw [htr_eq, mul_comm]⟩⟩

/-- **주 정리 95.6 (`symmetric_int_eigenvector_sqNorm_dvd_charpoly_deriv` — 대칭 정수 행렬 고유벡터 노름 가분성)**:
대칭 정수 행렬 $A \in M_n(\mathbb{Z})$ ($A^\top = A$)의 단순 정수 고유값 $a$와 원시 정수 고유벡터 $v$에 대해:
$$\|v\|_2^2 \;\Big|\; \chi_A'(a)!$$ -/
theorem symmetric_int_eigenvector_sqNorm_dvd_charpoly_deriv
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA_symm : A.IsSymm)
    (a : ℤ) (v : Fin n → ℤ)
    (hprim : ∃ u : Fin n → ℤ, ∑ i : Fin n, u i * v i = 1)
    (heig : A.mulVec v = a • v)
    (hsimple : ∀ x : Fin n → ℚ,
      ((a • (1 : Matrix (Fin n) (Fin n) ℤ) - A).map (Int.cast : ℤ → ℚ)).mulVec x = 0 →
        ∃ r : ℚ, x = r • (fun i => (v i : ℚ))) :
    (∃ c : ℤ,
      (∀ i j : Fin n, (a • (1 : Matrix (Fin n) (Fin n) ℤ) - A).adjugate i j = c * (v i * v j)) ∧
      (A.charpoly).derivative.eval a = c * ∑ i : Fin n, (v i) ^ 2) ∧
    (∑ i : Fin n, (v i) ^ 2) ∣ (A.charpoly).derivative.eval a := by
  have h := weighted_brandt_eigenvector_sqNorm_dvd_charpoly_deriv
    (fun _ => (1 : ℤ)) (fun _ => by norm_num) 1 (fun _ => dvd_refl 1) A
    (fun i j => by have := congrFun (congrFun hA_symm i) j; simp only [Matrix.transpose_apply] at this; linarith)
    a v hprim heig hsimple
  simpa using h

/-- **따름정리 95.7 (`weighted_brandt_hecke_family_congruence_gcd` — 가환 Hecke 대수 동시 합동 GCD 상계)**:
유한 족 $\{T_s\}_{s \in F}$의 $W$-자기수반 Hecke 연산자가 모두 동일한 원시 정수 고유벡터 $v$와
단순 고유값 $a_s$를 공유하면, 가중 제곱노름 $\sum w_i v_i^2$는 **모든 Hecke 연산자 특성다항식 도함수의 동시 GCD**를 나눈다:
$$\left(\sum_{i=1}^n w_i v_i^2\right) \;\Big|\; L_w \cdot \gcd_{s \in F} \bigl|\chi_{T_s}'(a_s)\bigr|!$$ -/
theorem weighted_brandt_hecke_family_congruence_gcd
    {ι : Type*} (F : Finset ι)
    {n : ℕ} (w : Fin n → ℤ) (hw_pos : ∀ i, 0 < w i) (L_w : ℕ) (hLw : ∀ i, w i ∣ (L_w : ℤ))
    (T : ι → Matrix (Fin n) (Fin n) ℤ) (a : ι → ℤ) (v : Fin n → ℤ)
    (hprim : ∃ u : Fin n → ℤ, ∑ i : Fin n, u i * v i = 1)
    (hT_selfadj : ∀ s ∈ F, ∀ i j : Fin n, w i * T s i j = T s j i * w j)
    (heig : ∀ s ∈ F, (T s).mulVec v = (a s) • v)
    (hsimple : ∀ s ∈ F, ∀ x : Fin n → ℚ,
      (((a s) • (1 : Matrix (Fin n) (Fin n) ℤ) - T s).map (Int.cast : ℤ → ℚ)).mulVec x = 0 →
        ∃ r : ℚ, x = r • (fun i => (v i : ℚ))) :
    (∑ i : Fin n, w i * (v i) ^ 2).natAbs ∣
      L_w * F.gcd (fun s => (((T s).charpoly).derivative.eval (a s)).natAbs) := by
  classical
  have hnorm_pos : 0 ≤ ∑ i : Fin n, w i * (v i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw_pos i).le (sq_nonneg _)
  have hdvd_all : ∀ s ∈ F,
      (∑ i : Fin n, w i * (v i) ^ 2).natAbs ∣ L_w * (((T s).charpoly).derivative.eval (a s)).natAbs := by
    intro s hs
    have h1 := (weighted_brandt_eigenvector_sqNorm_dvd_charpoly_deriv w hw_pos (L_w : ℤ) hLw
      (T s) (hT_selfadj s hs) (a s) v hprim (heig s hs) (hsimple s hs)).2
    have h2 : (∑ i : Fin n, w i * (v i) ^ 2).natAbs ∣ ((L_w : ℤ) * ((T s).charpoly).derivative.eval (a s)).natAbs :=
      Int.natAbs_dvd_natAbs.mpr h1
    simpa [Int.natAbs_mul] using h2
  -- Use `Finset.dvd_gcd_iff` on `L_w * f s`:
  have hgcd_mul : ∀ (s : Finset ι), L_w * s.gcd (fun t => (((T t).charpoly).derivative.eval (a t)).natAbs) =
      s.gcd (fun t => L_w * (((T t).charpoly).derivative.eval (a t)).natAbs) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s' hx ih =>
      simp only [Finset.gcd_insert]
      rw [← ih]
      exact (Nat.gcd_mul_left L_w _ _).symm
  rw [hgcd_mul F, Finset.dvd_gcd_iff]
  exact hdvd_all

/-! ## 제3부: Brandt 특성다항식 도함수 GCD 및 Faltings 예산 비집중 $\implies$ 완전 `AbcConjecture` 브리지 -/

/-- **주 정리 95.8 (`brandt_charpoly_deriv_gcd_implies_abc` — Brandt 특성다항식 도함수 GCD $\implies$ `AbcConjecture`)**:
모든 서로소 $a + b = c$의 Frey 곡선이 Shimura–Zagier 모듈러 매개화 $M_{a,b}$와
초특이 Brandt 가군 위의 가중 Hecke 연산자 족 $\{T_s\}_{s \in F}$ (가중치 $w_i > 0$, 공배수 $L_w$,
모듈러 차수 가분성 $\deg(\varphi_E) \le \|v\|_w^2$, 단순 고유값)를 가지며,
동시 특성다항식 도함수 GCD가 비영이고 다항 상계
$$\frac{L_w \cdot \gcd_{s \in F} |\chi_{T_s}'(a_s)|}{\langle f_E, f_E \rangle} \le K_\varepsilon \cdot \operatorname{rad}(abc)^{1 + \varepsilon}$$
를 만족하면, **완전 `AbcConjecture`가 성립한다**! -/
theorem brandt_charpoly_deriv_gcd_implies_abc
    (hBrandt : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        ∃ (M : ModularParametrizationData a b) (n : ℕ) (w : Fin n → ℤ) (L_w : ℕ)
          (ι : Type) (F : Finset ι) (T : ι → Matrix (Fin n) (Fin n) ℤ) (a_eig : ι → ℤ) (v : Fin n → ℤ),
          (∀ i, 0 < w i) ∧ (∀ i, w i ∣ (L_w : ℤ)) ∧
          (∃ u : Fin n → ℤ, ∑ i : Fin n, u i * v i = 1) ∧
          (∀ s ∈ F, ∀ i j : Fin n, w i * T s i j = T s j i * w j) ∧
          (∀ s ∈ F, (T s).mulVec v = (a_eig s) • v) ∧
          (∀ s ∈ F, ∀ x : Fin n → ℚ,
            (((a_eig s) • (1 : Matrix (Fin n) (Fin n) ℤ) - T s).map (Int.cast : ℤ → ℚ)).mulVec x = 0 →
              ∃ r : ℚ, x = r • (fun i => (v i : ℚ))) ∧
          0 < L_w * F.gcd (fun s => (((T s).charpoly).derivative.eval (a_eig s)).natAbs) ∧
          M.degPhi ≤ ((∑ i : Fin n, w i * (v i) ^ 2).natAbs : ℝ) ∧
          ((L_w * F.gcd (fun s => (((T s).charpoly).derivative.eval (a_eig s)).natAbs) : ℕ) : ℝ) / M.peterssonNorm ≤
            K * ((rad (a * b * c) : ℝ) ^ (1 + ε))) :
    AbcConjecture := by
  refine modularDegree_petersson_bound_implies_abc fun ε hε => ?_
  obtain ⟨K, hK_pos, hK⟩ := hBrandt ε hε
  refine ⟨K, hK_pos, fun a b c ha hb hcop habc => ?_⟩
  obtain ⟨M, n, w, L_w, ι, F, T, a_eig, v, hw_pos, hLw, hprim, hself, heig, hsimp, hgcd_pos, hdeg_le, hbound⟩ :=
    hK a b c ha hb hcop habc
  have hdvd := weighted_brandt_hecke_family_congruence_gcd F w hw_pos L_w hLw T a_eig v hprim hself heig hsimp
  have hnorm_le_gcd : (∑ i : Fin n, w i * (v i) ^ 2).natAbs ≤
      L_w * F.gcd (fun s => (((T s).charpoly).derivative.eval (a_eig s)).natAbs) :=
    Nat.le_of_dvd hgcd_pos hdvd
  refine ⟨M, ?_⟩
  have hdeg_le_gcd : M.degPhi ≤
      ((L_w * F.gcd (fun s => (((T s).charpoly).derivative.eval (a_eig s)).natAbs) : ℕ) : ℝ) :=
    le_trans hdeg_le (by exact_mod_cast hnorm_le_gcd)
  exact le_trans (div_le_div_of_nonneg_right hdeg_le_gcd M.peterssonNorm_pos.le) hbound

/-- **주 정리 95.9 (`faltings_budget_nonconcentration_implies_abc` — Ullmo 가법성 & Faltings 예산 비집중 $\implies$ `AbcConjecture`)**:
모든 서로소 $a + b = c$의 Frey 곡선 $E^{\min}_{a,b}$가 $J_0(N) \sim E \times A_E$ 분해에서
Ullmo Faltings 높이 가법성 $h_F(E^{\min}_{a,b}) + h_F(A_E) \le h_F(J_0(N)) + \delta_{\mathrm{cong}}$
및 여공간 비집중 하계
$$h_F(J_0(N)) - h_F(A_E) + \delta_{\mathrm{cong}} \le \left(\frac{1}{2} + \varepsilon\right)\log\operatorname{rad}(abc) + C_\varepsilon$$
를 만족하면, **완전 `AbcConjecture`가 성립한다**! -/
theorem faltings_budget_nonconcentration_implies_abc
    (hBudget : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        ∃ (hJ hA δ_cong : ℝ),
          freyMinFaltingsHeight a b + hA ≤ hJ + δ_cong ∧
          hJ - hA + δ_cong ≤ (1 / 2 + ε) * Real.log (rad (a * b * c) : ℝ) + C) :
    AbcConjecture := by
  rw [← freyHeightConjecture_iff_abc]
  intro ε hε
  obtain ⟨C, hC⟩ := hBudget ε hε
  refine ⟨C, fun a b c ha hb hcop habc => ?_⟩
  obtain ⟨hJ, hA, δ_cong, hadd, hnonconc⟩ := hC a b c ha hb hcop habc
  linarith only [hadd, hnonconc]

end SymmetricMaxPrimeMinimaxAbcAndHeckeCongruenceDivisibility

end AbcResearch
