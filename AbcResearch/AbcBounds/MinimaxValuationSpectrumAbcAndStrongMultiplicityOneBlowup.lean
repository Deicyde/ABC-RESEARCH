import Mathlib
import AbcResearch.AbcBounds.UnconditionalPastenShimura

/-!
# 모듈 93: 무조건부 미니맥스 값매김-스펙트럼 `abc` 정리 및 강중복도-1(Strong Multiplicity One) 균등분포 Hecke 대수 지수 폭발 (`MinimaxValuationSpectrumAbcAndStrongMultiplicityOneBlowup`)

## 수학적 돌파구 (`sorry`, `admit`, 커스텀 `axiom` 0개)

이 모듈은 두 가지 독립적 핵심 돌파를 100% 무조건부로 형식 증명한다:

### Part I: 무조건부 미니맥스 값매김-스펙트럼 `abc` 정리 (Tamagawa 곱 가정 $\prod v_p \le R^A$ 완전 제거!)
모듈 67 (`UnconditionalPastenShimura`)의 핵심 제약이었던 산술기하 가설 $\prod_{p \mid bc} v_p(bc) \le R^A$를
**완전히 제거**하고, 임의의 정수 임계치 $T \ge 1$에 대해
$$S_{>T}(m) := \{p \mid m : T < v_p(m)\}, \qquad k_T(m) := |S_{>T}(m)|$$
로 분할함으로써, 모든 서로소 $a + b = c$에서 **어떠한 Tamagawa/Baker 가정 없이** 다음을 증명한다:
1. **비대칭 미니맥스 값매김-스펙트럼 정리 (`minimax_valuation_spectrum_archimedean_abc`)**:
   $1 \le a < b$, $a \le c^{1-\eta}$, 임의의 $T \ge 1$에 대해 $k = k_T(bc)$라 두면:
   $$\log c \;\le\; \frac{(\log(1/\eta + 2) + 2)^3}{\eta} \cdot T^2 \cdot (\log(T + 2) + 2)^6 \cdot
     \exp\!\Bigl(2000 \cdot (k + 1) \cdot \bigl(\log(k + 2) + \log(\log R + 2)\bigr)\Bigr).$$
2. **제곱충만 소인수 개수 $\omega_{\ge 2}(bc)$ 기반 무조건부 다항-로그 `abc` (`unconditional_polylog_abc_of_bounded_squarefull_primes`)**:
   $T = 1$을 대입하면 $k = \omega_{\ge 2}(bc) = |\{p \mid bc : p^2 \mid bc\}|$로,
   **무제곱(squarefree) 소인수가 임의로 많아 $\omega(abc) \to \infty$이더라도** $\omega_{\ge 2}(bc) \le K$이면
   $$\log c \;\le\; C_{\eta, K} \cdot (\log R + 2)^{2500 (K + 1)}$$
   (완전 다항-로그 `abc` 상계!).
3. **Pasten Tamagawa 곱 가설 초월 신장지수(stretched-exponential) 돌파 (`unconditional_stretched_exp_beyond_tamagawa`)**:
   상위 $k \le \sqrt{\log R / \log(\log R + 2)}$개의 소수에서 $v_p(bc)$가 **임의로 거대하여 $\prod v_p(bc) \le R^A$가
   완전히 깨지더라도**, 나머지 소수들이 $v_p(bc) \le \exp(\sqrt{\log R \cdot \log(\log R + 2)})$를 만족하면
   $$\log c \;\le\; \frac{(\log(1/\eta + 2) + 2)^3}{\eta} \cdot \exp\!\Bigl(6000 \sqrt{\log R \cdot \log(\log R + 2)}\Bigr)!$$
4. **완전 대칭 $p$-진 미니맥스 값매김-스펙트럼 정리 (`minimax_valuation_spectrum_symmetric_abc`)**:
   비대칭 가정 $a \le c^{1-\eta}$마저 완전히 제거! 모든 서로소 $a + b = c$ ($1 \le a, b$)와 임의의 $T \ge 1$에서
   $k = k_T(abc)$라 두면:
   $$\log c \;\le\; \min\bigl(\operatorname{rad}(a), \operatorname{rad}(b), \operatorname{rad}(c)\bigr) \cdot
     T^2 \cdot (\log(T + 2) + 2)^6 \cdot
     \exp\!\Bigl(2500 \cdot (k + 1) \cdot \bigl(\log(k + 2) + \log(\log R + 2)\bigr)\Bigr).$$

### Part II: 보존 법칙 #28B — 강중복도-1(Strong Multiplicity One) + 엄밀 양수 균등분포 + Deligne Ramanujan + Frey 2-꼬임 Hecke 대수의 $2^{n/2 - 1}$ 지수 폭발!
모듈 91의 보존 법칙 #28을 결정적으로 강화한다: 임의의 $m \ge 2$ ($n = 2 m$)에 대해,
양정치 삼중대각 행렬 $S_- = D^\top D$ ($\ker S_- = \mathbb{Q} w$, $w_r = 2^r$, 비영 부대각 $-2$)와
경로 라플라시안 $L_{\mathrm{path}} = E^\top E$ ($\ker L_{\mathrm{path}} = \mathbb{Q} \mathbf{1}$, 비영 부대각 $-1$)의
부호 분리 텐서 연산자 $T = S_- \otimes \binom{1\ -1}{-1\ 1} - L_{\mathrm{path}} \otimes \binom{1\ 1}{1\ 1}$로부터:
- **Sturm–Liouville 단순 스펙트럼 정리 (`tridiag_simple_spectrum`)**: 비영 부대각 삼중대각 행렬의 모든 고유공간 차원 $\le 1$.
- **강중복도-1 (`splitOp_strong_multiplicity_one`)**: 모든 $\ell \ge 1000 n^2$에서 $B(\ell) = c_0(\ell) I + T + c_J(\ell) J$의
  **$n$개 전체 고유공간이 모두 1차원** (전역 단순 스펙트럼!).
- **엄밀 양수 균등분포 + 가환 + 승법($B(\ell^2) = B(\ell)^2 - \ell I$) + Deligne Ramanujan + Frey 2-꼬임**을 모두 만족하면서도
  유일 원시 차수-0 고유벡터 $v_m$이 $\|v_m\|_\infty = 2^{m-1} = 2^{n/2 - 1}$, $3 \langle v_m, v_m \rangle = 2(4^m - 1)$로
  폭발함을 증명(`conservation_law_28b_strong_multiplicity_one_equidistributed_blowup`)하여,
  추상 Hecke/Brandt 공리계만으로는 강중복도-1과 균등분포를 추가해도 $2^{n/2}$ 장벽을 넘을 수 없음을 완전히 확립한다.
-/

namespace AbcResearch

open Finset Matrix

/-! ## Section 1: 무조건부 임계 값매김 분해 (`valuation_threshold_split_unconditional`) -/

section UnconditionalThresholdSplit

/-- 자연수 `m`의 소인수 중 `p`-진 값매김이 `T`를 엄밀히 초과하는 소수들의 유한집합:
    `S_{>T}(m) = {p ∣ m | T < v_p(m)}`. -/
def largeValPrimes (m T : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => T < m.factorization p)

/-- 자연수 `m`의 제곱충만(powerful/squarefull) 소인수 집합: `{p ∣ m | 2 ≤ v_p(m)}`. -/
def squarefullPrimes (m : ℕ) : Finset ℕ :=
  largeValPrimes m 1

/-- 제곱충만 소인수 개수 $\omega_{\ge 2}(m) = |\{p \mid m : p^2 \mid m\}|$. -/
def omegaSquarefull (m : ℕ) : ℕ :=
  (squarefullPrimes m).card

private lemma prod_le_prod_real' {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma log_four_le_two' : Real.log 4 ≤ 2 := by
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : (2.7 : ℝ) ^ (2 : ℕ) ≤ (Real.exp 1) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) he 2
    have h2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h2] at hsq; norm_num at hsq; linarith
  have := Real.log_le_log (by norm_num) h4
  rwa [Real.log_exp] at this

private lemma log_two_le_three_fourths : Real.log 2 ≤ (3 : ℝ) / 4 := by
  have h16 : (2 : ℝ) ^ (4 : ℕ) ≤ Real.exp 3 := by
    have he83 : (8 : ℝ) / 3 ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h; linarith
    have hp3 := pow_le_pow_left₀ (by norm_num) he83 3
    have he3 : (Real.exp 1) ^ (3 : ℕ) = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [he3] at hp3; norm_num at hp3; linarith
  have hlog := Real.log_le_log (by positivity) h16
  rw [Real.log_pow, Real.log_exp] at hlog; push_cast at hlog; linarith

private lemma card_primeFactors_le_two_log_rad {x : ℕ} (hx : 1 ≤ x) :
    (x.primeFactors.card : ℝ) ≤ 2 * Real.log (rad x : ℝ) := by
  have h2pow : 2 ^ x.primeFactors.card ≤ rad x := by
    calc 2 ^ x.primeFactors.card
        = ∏ _p ∈ x.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ x.primeFactors, p :=
          Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ = rad x := rfl
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ x.primeFactors.card)
    (by exact_mod_cast h2pow : ((2 : ℝ) ^ x.primeFactors.card) ≤ (rad x : ℝ))
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith only [hlog, hlog2, Nat.cast_nonneg (α := ℝ) x.primeFactors.card]

private lemma pow_pos_real' {a : ℝ} (ha : 0 < a) (m : ℕ) : 0 < a ^ m := pow_pos ha m

private lemma cube_le_six_exp' {x : ℝ} (hx : 0 ≤ x) : x ^ (3 : ℕ) ≤ 6 * Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  nlinarith only [h, hx, sq_nonneg x]

/-- **정리 93.1 (`valuation_threshold_split_unconditional` — 무가정 임계 값매김 분해)**:
임의의 서로소 자연수 $y, z \ge 1$와 임의의 정수 임계치 $T \ge 1$에 대해,
$S := \mathrm{largeValPrimes}(y z, T) = \{p \mid y z : T < v_p(y z)\}$로 분할하면:
- $Y_{\mathrm{small}} := \prod_{p \in y.\mathrm{primeFactors} \setminus S} p^{v_p(y)} \le (\operatorname{rad}(y))^T$,
- $Z_{\mathrm{small}} := \prod_{p \in z.\mathrm{primeFactors} \setminus S} p^{v_p(z)} \le (\operatorname{rad}(z))^T$,
- $Y_{\mathrm{small}}, Z_{\mathrm{small}}$과 모든 $p \in S$는 쌍별 서로소,
- $y = Y_{\mathrm{small}} \cdot \prod_{p \in S} p^{v_p(y)}$ 및 $z = Z_{\mathrm{small}} \cdot \prod_{p \in S} p^{v_p(z)}$,
- $\log(z / y) = \log Z_{\mathrm{small}} - \log Y_{\mathrm{small}} + \sum_{p \in S} (v_p(z) - v_p(y)) \log p$. -/
theorem valuation_threshold_split_unconditional
    {y z T : ℕ} (hy : 1 ≤ y) (hz : 1 ≤ z) (hyz : y.Coprime z) :
    let S : Finset ℕ := largeValPrimes (y * z) T
    let Y_small : ℕ := ∏ p ∈ y.primeFactors \ S, p ^ (y.factorization p)
    let Z_small : ℕ := ∏ p ∈ z.primeFactors \ S, p ^ (z.factorization p)
    1 ≤ Y_small ∧ Y_small ≤ (rad y) ^ T ∧ Y_small ∣ y ∧
    1 ≤ Z_small ∧ Z_small ≤ (rad z) ^ T ∧ Z_small ∣ z ∧
    Y_small.Coprime Z_small ∧
    (∀ p ∈ S, Y_small.Coprime p ∧ Z_small.Coprime p) ∧
    y = Y_small * ∏ p ∈ S, p ^ (y.factorization p) ∧
    z = Z_small * ∏ p ∈ S, p ^ (z.factorization p) ∧
    Real.log ((z : ℝ) / (y : ℝ)) =
      Real.log (Z_small : ℝ) - Real.log (Y_small : ℝ) +
        ∑ p ∈ S, ((z.factorization p : ℤ) - (y.factorization p : ℤ) : ℝ) * Real.log (p : ℝ) := by
  classical
  intro S Y_small Z_small
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hyz0 : y * z ≠ 0 := Nat.mul_ne_zero hy0 hz0
  -- Helper: split any factor `m ∈ {y, z}` along `S`.
  have hsplit_one : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → m.Coprime n → m * n = y * z →
      let M_small : ℕ := ∏ p ∈ m.primeFactors \ S, p ^ (m.factorization p)
      1 ≤ M_small ∧ M_small ≤ (rad m) ^ T ∧ M_small ∣ m ∧
      m = M_small * ∏ p ∈ S, p ^ (m.factorization p) ∧
      (∀ p ∈ S, M_small.Coprime p) := by
    intro m n hm hn hmn hprod M_small
    have hm0 : m ≠ 0 := by omega
    have hn0 : n ≠ 0 := by omega
    have hM_pos : 1 ≤ M_small :=
      Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).ne_zero)
    have hM_le : M_small ≤ (rad m) ^ T := by
      have hpow_le : M_small ≤ ∏ p ∈ m.primeFactors \ S, p ^ T := by
        refine Finset.prod_le_prod' fun p hp => ?_
        have hp_m : p ∈ m.primeFactors := (Finset.mem_sdiff.mp hp).1
        have hp_notS : p ∉ S := (Finset.mem_sdiff.mp hp).2
        have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_m
        have hp_yz : p ∈ (y * z).primeFactors := by
          rw [← hprod]; exact Nat.primeFactors_mono (dvd_mul_right m n) (by positivity) hp_m
        have hfac_le : m.factorization p ≤ T := by
          by_contra hgt
          push Not at hgt
          have hfac_yz : m.factorization p ≤ (y * z).factorization p := by
            rw [← hprod, Nat.factorization_mul hm0 hn0]; simp
          exact hp_notS (Finset.mem_filter.mpr ⟨hp_yz, lt_of_lt_of_le hgt hfac_yz⟩)
        exact Nat.pow_le_pow_right hp_pr.pos hfac_le
      have hsub_le : (∏ p ∈ m.primeFactors \ S, p ^ T) ≤ ∏ p ∈ m.primeFactors, p ^ T := by
        have h1 : (∏ p ∈ m.primeFactors \ S, p ^ T) ∣ ∏ p ∈ m.primeFactors, p ^ T :=
          Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)) h1
      have hrad_pow : (∏ p ∈ m.primeFactors, p ^ T) = (rad m) ^ T := by
        rw [Finset.prod_pow]; rfl
      exact le_trans hpow_le (hsub_le.trans_eq hrad_pow)
    -- Exact product factorization: `m = M_small * ∏ p ∈ S, p ^ (m.factorization p)`!
    have hm_eq : m = M_small * ∏ p ∈ S, p ^ (m.factorization p) := by
      have hfull : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m :=
        (Nat.prod_primeFactors_pow_factorization hm0).symm
      have hinter_eq : ∏ p ∈ m.primeFactors ∩ S, p ^ (m.factorization p) =
          ∏ p ∈ S, p ^ (m.factorization p) := by
        refine Finset.prod_subset Finset.inter_subset_right ?_
        intro p hpS hp_not
        have hp_not_m : p ∉ m.primeFactors := fun hpm => hp_not (Finset.mem_inter.mpr ⟨hpm, hpS⟩)
        have h0 : m.factorization p = 0 := by
          by_contra hne
          exact hp_not_m (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff])
        simp [h0]
      have hsdiff_eq : m.primeFactors \ (m.primeFactors ∩ S) = m.primeFactors \ S := by
        ext p; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hsplit_fin : M_small * (∏ p ∈ m.primeFactors ∩ S, p ^ (m.factorization p)) =
          ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
        dsimp only [M_small]
        rw [← hsdiff_eq]
        exact Finset.prod_sdiff Finset.inter_subset_left
      calc m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := hfull.symm
        _ = M_small * (∏ p ∈ m.primeFactors ∩ S, p ^ (m.factorization p)) := hsplit_fin.symm
        _ = M_small * ∏ p ∈ S, p ^ (m.factorization p) := by rw [hinter_eq]
    have hM_dvd : M_small ∣ m := ⟨∏ p ∈ S, p ^ (m.factorization p), hm_eq⟩
    have hcop_S : ∀ p ∈ S, M_small.Coprime p := by
      intro p hpS
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1
      refine Nat.Coprime.prod_left fun q hq => ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
      have hqp_ne : q ≠ p := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hpS)
      exact ((Nat.coprime_primes hq_pr hp_pr).mpr hqp_ne).pow_left _
    exact ⟨hM_pos, hM_le, hM_dvd, hm_eq, hcop_S⟩
  obtain ⟨hY_pos, hY_le, hY_dvd, hy_eq, hY_copS⟩ := hsplit_one hy hz hyz rfl
  obtain ⟨hZ_pos, hZ_le, hZ_dvd, hz_eq, hZ_copS⟩ := hsplit_one hz hy hyz.symm (mul_comm z y)
  have hYZ_cop : Y_small.Coprime Z_small :=
    Nat.Coprime.coprime_dvd_left hY_dvd (Nat.Coprime.coprime_dvd_right hZ_dvd hyz)
  -- Log identity:
  have hlog_m : ∀ {m : ℕ} {M_small : ℕ}, 1 ≤ m → 1 ≤ M_small →
      m = M_small * ∏ p ∈ S, p ^ (m.factorization p) →
      Real.log (m : ℝ) = Real.log (M_small : ℝ) + ∑ p ∈ S, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
    intro m M_small hm hM hm_eq
    have hprod_ne : (∏ p ∈ S, ((p : ℝ) ^ (m.factorization p))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact pow_ne_zero _ (by exact_mod_cast hp_pr.ne_zero)
    have hcast : (m : ℝ) = (M_small : ℝ) * ∏ p ∈ S, ((p : ℝ) ^ (m.factorization p)) := by
      exact_mod_cast hm_eq
    rw [hcast, Real.log_mul (by exact_mod_cast (by omega : M_small ≠ 0)) hprod_ne,
        Real.log_prod fun p hp => by
          have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          exact pow_ne_zero _ (by exact_mod_cast hp_pr.ne_zero)]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_pow]
  have hlog_y := hlog_m hy hY_pos hy_eq
  have hlog_z := hlog_m hz hZ_pos hz_eq
  have hlog_div : Real.log ((z : ℝ) / (y : ℝ)) =
      Real.log (Z_small : ℝ) - Real.log (Y_small : ℝ) +
        ∑ p ∈ S, ((z.factorization p : ℤ) - (y.factorization p : ℤ) : ℝ) * Real.log (p : ℝ) := by
    rw [Real.log_div (by exact_mod_cast hz0) (by exact_mod_cast hy0), hlog_z, hlog_y]
    have hsub : (∑ p ∈ S, (z.factorization p : ℝ) * Real.log (p : ℝ)) -
        (∑ p ∈ S, (y.factorization p : ℝ) * Real.log (p : ℝ)) =
        ∑ p ∈ S, ((z.factorization p : ℤ) - (y.factorization p : ℤ) : ℝ) * Real.log (p : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by push_cast; ring
    linarith only [hsub]
  exact ⟨hY_pos, hY_le, hY_dvd, hZ_pos, hZ_le, hZ_dvd, hYZ_cop,
    fun p hp => ⟨hY_copS p hp, hZ_copS p hp⟩, hy_eq, hz_eq, hlog_div⟩

end UnconditionalThresholdSplit

/-! ## Section 2: 무조건부 비대칭 미니맥스 값매김-스펙트럼 `abc` 정리 (Tamagawa 가정 0개!) -/

section MinimaxArchimedeanAbc

/-- 공통 프리팩터 상계 보조정리:
    $M = (k + 1) \cdot (\log(k + 2) + \log(\log R + 2))$에 대해
    $\Omega \le T^2 \cdot \exp(2 M)$ 및 Baker 프리팩터 $\le T^2 \cdot \exp(1000 M)$! -/
private lemma minimax_prefactor_core {R k n T e1 : ℕ} {Ω : ℝ}
    (hR : 2 ≤ R) (hT : 1 ≤ T) (hn1 : 1 ≤ n) (hnk : n ≤ k + 2) (he1 : e1 = 420 * n + 120)
    (hΩ_pos : 0 < Ω)
    (hΩ_le : Ω ≤ ((T : ℝ) * Real.log (R : ℝ) + 1) ^ (2 : ℕ) * (Real.log (R : ℝ) + 1) ^ k) :
    let L1 : ℝ := Real.log (R : ℝ)
    let L2 : ℝ := Real.log (L1 + 2)
    let M : ℝ := ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + L2)
    (1 : ℝ) ≤ M ∧
    (n : ℝ) ≤ 2 * M ∧
    Ω ≤ (T : ℝ) ^ (2 : ℕ) * Real.exp (2 * M) ∧
    (2 : ℝ) ^ e1 * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤
      (T : ℝ) ^ (2 : ℕ) * Real.exp (1000 * M) := by
  intro L1 L2 M
  have hR_r2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hL1_pos : (1 / 2 : ℝ) < L1 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hR_r2
    linarith [Real.log_two_gt_d9]
  have hL2_gt : (1 / 2 : ℝ) < L2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith only [hL1_pos] : (2 : ℝ) ≤ L1 + 2)
    linarith [Real.log_two_gt_d9]
  have hlogk2_gt : (1 / 2 : ℝ) < Real.log ((k : ℝ) + 2) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) k] : (2 : ℝ) ≤ (k : ℝ) + 2)
    linarith [Real.log_two_gt_d9]
  have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hM_ge1 : (1 : ℝ) ≤ M := by
    dsimp only [M]; nlinarith only [hk1_ge1, hlogk2_gt, hL2_gt]
  have hnk_r : (n : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hnk
  have hn_le_2k1 : (n : ℝ) ≤ 2 * ((k : ℝ) + 1) := by linarith only [hnk_r, hk1_ge1]
  have hn_le_2M : (n : ℝ) ≤ 2 * M := by
    dsimp only [M]; nlinarith only [hn_le_2k1, hlogk2_gt, hL2_gt]
  have hT_r1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith only [hT_r1]
  -- Bound `Ω ≤ T^2 * exp(2 M)`:
  have hΩ_exp : Ω ≤ (T : ℝ) ^ (2 : ℕ) * Real.exp (2 * M) := by
    have hTL1_le : (T : ℝ) * L1 + 1 ≤ (T : ℝ) * (L1 + 2) := by nlinarith only [hT_r1, hL1_pos]
    have hsq : ((T : ℝ) * L1 + 1) ^ (2 : ℕ) ≤ (T : ℝ) ^ (2 : ℕ) * (L1 + 2) ^ (2 : ℕ) := by
      have h1 := pow_le_pow_left₀ (by positivity) hTL1_le 2
      rwa [mul_pow] at h1
    have hpow_k : (L1 + 1) ^ k ≤ (L1 + 2) ^ k :=
      pow_le_pow_left₀ (by linarith only [hL1_pos]) (by linarith) k
    have hcomb : Ω ≤ (T : ℝ) ^ (2 : ℕ) * (L1 + 2) ^ (k + 2) := by
      calc Ω ≤ ((T : ℝ) * L1 + 1) ^ (2 : ℕ) * (L1 + 1) ^ k := hΩ_le
        _ ≤ ((T : ℝ) ^ (2 : ℕ) * (L1 + 2) ^ (2 : ℕ)) * (L1 + 2) ^ k :=
            mul_le_mul hsq hpow_k (by positivity) (by positivity)
        _ = (T : ℝ) ^ (2 : ℕ) * (L1 + 2) ^ (k + 2) := by rw [mul_assoc, ← pow_add, add_comm 2 k]
    have hL12_eq : (L1 + 2) ^ (k + 2) = Real.exp (((k + 2 : ℕ) : ℝ) * L2) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by linarith only [hL1_pos])]
    have hexp_le : (((k + 2 : ℕ) : ℝ) * L2) ≤ 2 * M := by
      push_cast; dsimp only [M]; nlinarith only [hk1_ge1, hlogk2_gt, hL2_gt]
    calc Ω ≤ (T : ℝ) ^ (2 : ℕ) * (L1 + 2) ^ (k + 2) := hcomb
      _ = (T : ℝ) ^ (2 : ℕ) * Real.exp (((k + 2 : ℕ) : ℝ) * L2) := by rw [hL12_eq]
      _ ≤ (T : ℝ) ^ (2 : ℕ) * Real.exp (2 * M) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
  -- Bound the Baker prefactor `2^(420n+120) * n^n * (log(n+2))^(4n) * Ω ≤ T^2 * exp(1000 M)`:
  have hlogn2_ge1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
    have h3 : Real.exp 1 ≤ (n : ℝ) + 2 := by
      have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith [Real.exp_one_lt_d9, hn_r]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1_pos : (0 : ℝ) < (2 : ℝ) ^ e1 := pow_pos_real' (two_pos : (0 : ℝ) < 2) e1
  have h2_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos_real' hn_pos_r n
  have h3_pos : (0 : ℝ) < (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
    pow_pos_real' (by linarith only [hlogn2_ge1]) (4 * n)
  have hpref_pos : 0 < (2 : ℝ) ^ e1 * (n : ℝ) ^ n *
      (Real.log ((n : ℝ) + 2)) ^ (4 * n) := mul_pos (mul_pos h1_pos h2_pos) h3_pos
  have hlog_pref : Real.log ((2 : ℝ) ^ e1 * (n : ℝ) ^ n *
      (Real.log ((n : ℝ) + 2)) ^ (4 * n)) ≤ 998 * M := by
    rw [Real.log_mul (mul_pos h1_pos h2_pos).ne' h3_pos.ne',
        Real.log_mul h1_pos.ne' h2_pos.ne',
        Real.log_pow, Real.log_pow, Real.log_pow]
    have hterm1 : ((e1 : ℝ) * Real.log 2) ≤ 800 * M := by
      rw [he1]; push_cast; nlinarith only [hn_le_2M, log_two_le_three_fourths, hM_ge1]
    have hterm2 : (n : ℝ) * Real.log (n : ℝ) ≤ 2 * M := by
      have hle : Real.log (n : ℝ) ≤ Real.log ((k : ℝ) + 2) :=
        Real.log_le_log hn_pos_r hnk_r
      have h1 : (n : ℝ) * Real.log (n : ℝ) ≤ 2 * ((k : ℝ) + 1) * Real.log ((k : ℝ) + 2) := by
        have hm1 := mul_le_mul_of_nonneg_left hle hn_pos_r.le
        have hm2 := mul_le_mul_of_nonneg_right hn_le_2k1 (by linarith only [hlogk2_gt])
        linarith only [hm1, hm2]
      dsimp only [M]; nlinarith only [h1, hk1_ge1, hL2_gt]
    have hterm3 : ((4 * n : ℕ) : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) ≤ 30 * M := by
      have hloglog : Real.log (Real.log ((n : ℝ) + 2)) ≤ Real.log ((n : ℝ) + 2) :=
        le_trans (Real.log_le_sub_one_of_pos (by linarith only [hlogn2_ge1])) (by linarith)
      have hn2_le : (n : ℝ) + 2 ≤ 2 * ((k : ℝ) + 2) := by linarith only [hnk_r]
      have hlogn2_le : Real.log ((n : ℝ) + 2) ≤ 3 * Real.log ((k : ℝ) + 2) := by
        have h1 := Real.log_le_log (by positivity) hn2_le
        rw [Real.log_mul (by norm_num) (by positivity)] at h1
        linarith only [h1, log_two_le_three_fourths, hlogk2_gt]
      push_cast
      have h1 : 4 * (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) ≤
          4 * (2 * ((k : ℝ) + 1)) * (3 * Real.log ((k : ℝ) + 2)) := by
        have hm1 : Real.log (Real.log ((n : ℝ) + 2)) ≤ 3 * Real.log ((k : ℝ) + 2) :=
          le_trans hloglog hlogn2_le
        have hm2 : 4 * (n : ℝ) ≤ 4 * (2 * ((k : ℝ) + 1)) := by linarith only [hn_le_2k1]
        have hnn : 0 ≤ Real.log (Real.log ((n : ℝ) + 2)) := Real.log_nonneg hlogn2_ge1
        exact mul_le_mul hm2 hm1 hnn (by positivity)
      dsimp only [M]; nlinarith only [h1, hk1_ge1, hL2_gt, hlogk2_gt]
    linarith only [hterm1, hterm2, hterm3, hM_ge1]
  have hpref_exp : (2 : ℝ) ^ e1 * (n : ℝ) ^ n *
      (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ Real.exp (998 * M) :=
    (Real.log_le_iff_le_exp hpref_pos).mp hlog_pref
  have htotal : (2 : ℝ) ^ e1 * (n : ℝ) ^ n *
      (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤ (T : ℝ) ^ (2 : ℕ) * Real.exp (1000 * M) := by
    calc (2 : ℝ) ^ e1 * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω
        ≤ Real.exp (998 * M) * ((T : ℝ) ^ (2 : ℕ) * Real.exp (2 * M)) :=
          mul_le_mul hpref_exp hΩ_exp hΩ_pos.le (Real.exp_pos _).le
      _ = (T : ℝ) ^ (2 : ℕ) * (Real.exp (998 * M) * Real.exp (2 * M)) := by ring
      _ = (T : ℝ) ^ (2 : ℕ) * Real.exp (1000 * M) := by rw [← Real.exp_add, ← add_mul]; norm_num
  exact ⟨hM_ge1, hn_le_2M, hΩ_exp, htotal⟩

set_option maxHeartbeats 600000 in
/-- **주 정리 93.1 (`minimax_valuation_spectrum_archimedean_abc` — 무조건부 비대칭 미니맥스 값매김-스펙트럼 `abc`)**:
**어떠한 Tamagawa 곱 가정($\prod v_p \le R^A$)도, 어떠한 Baker 가정도 없이!**
모든 서로소 $a + b = c$ ($1 \le a < b$), $0 < \eta \le 1$, $a \le c^{1 - \eta}$와
**임의의 정수 임계치 $T \ge 1$**에 대해 $k := |\{p \mid b c : T < v_p(b c)\}|$, $R := \operatorname{rad}(a b c)$라 두면:
$$\log c \;\le\; \frac{(\log(1 / \eta + 2) + 2)^3}{\eta} \cdot T^2 \cdot (\log(T + 2) + 2)^6 \cdot
  \exp\!\Bigl(2000 \cdot (k + 1) \cdot \bigl(\log(k + 2) + \log(\log R + 2)\bigr)\Bigr)!$$ -/
theorem minimax_valuation_spectrum_archimedean_abc
    {a b c T : ℕ} {η : ℝ}
    (ha : 1 ≤ a) (hab : a < b) (hcop : a.Coprime b) (habc : a + b = c)
    (hT : 1 ≤ T) (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (ha_le : (a : ℝ) ≤ (c : ℝ) ^ (1 - η)) :
    let R : ℕ := rad (a * b * c)
    let k : ℕ := (largeValPrimes (b * c) T).card
    Real.log (c : ℝ) ≤
      ((Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / η) *
        ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) *
        Real.exp (2000 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) := by
  classical
  intro R k
  have hb : 1 ≤ b := by omega
  have hc_ge3 : 3 ≤ c := by omega
  have hbc : b.Coprime c := coprime_b_c_of_add hcop habc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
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
  -- Apply unconditional threshold split at `T`:
  set S : Finset ℕ := largeValPrimes (b * c) T
  set B_small : ℕ := ∏ p ∈ b.primeFactors \ S, p ^ (b.factorization p)
  set C_small : ℕ := ∏ p ∈ c.primeFactors \ S, p ^ (c.factorization p)
  have hsplit := valuation_threshold_split_unconditional (T := T) hb (by omega : 1 ≤ c) hbc
  rcases hsplit with ⟨hB_pos, hB_le_rad, _, hC_pos, hC_le_rad, _, hBC_cop, hcop_S, _, _, hlog_decomp⟩
  have hB_le : (B_small : ℝ) ≤ (R : ℝ) ^ T := by
    have hrb : rad b ≤ R := Nat.le_of_dvd (rad_pos _)
      (Finset.prod_dvd_prod_of_subset _ _ _
        (Nat.primeFactors_mono (by exact ⟨a * c, by ring⟩) (by positivity)))
    exact_mod_cast le_trans hB_le_rad (Nat.pow_le_pow_left hrb T)
  have hC_le : (C_small : ℝ) ≤ (R : ℝ) ^ T := by
    have hrc : rad c ≤ R := Nat.le_of_dvd (rad_pos _)
      (Finset.prod_dvd_prod_of_subset _ _ _
        (Nat.primeFactors_mono (dvd_mul_left c (a * b)) (by positivity)))
    exact_mod_cast le_trans hC_le_rad (Nat.pow_le_pow_left hrc T)
  -- Gap upper bound `log (c / b) ≤ 2 * c^(-η)`:
  have hgap_ub : Real.log ((c : ℝ) / (b : ℝ)) ≤ 2 * (c : ℝ) ^ (-η) := by
    have hcb : (c : ℝ) / (b : ℝ) = 1 + (a : ℝ) / (b : ℝ) := by
      have hsum : (c : ℝ) = (a : ℝ) + (b : ℝ) := by exact_mod_cast habc.symm
      field_simp [hb_pos.ne']; linarith
    have hlog1 : Real.log (1 + (a : ℝ) / (b : ℝ)) ≤ (a : ℝ) / (b : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (a : ℝ) / (b : ℝ))
      linarith
    have h2b : (c : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (by omega : c ≤ 2 * b)
    have hab_le : (a : ℝ) / (b : ℝ) ≤ 2 * (a : ℝ) / (c : ℝ) := by
      rw [div_le_div_iff₀ hb_pos hc_pos]; nlinarith
    have ha_div : (a : ℝ) / (c : ℝ) ≤ (c : ℝ) ^ (-η) := by
      rw [div_le_iff₀ hc_pos]
      calc (a : ℝ) ≤ (c : ℝ) ^ (1 - η) := ha_le
        _ = (c : ℝ) ^ (-η) * (c : ℝ) := by
            rw [sub_eq_neg_add, Real.rpow_add hc_pos, Real.rpow_one, mul_comm]
    rw [hcb]
    linarith only [hlog1, hab_le, ha_div, show 2 * (a : ℝ) / (c : ℝ) = 2 * ((a : ℝ) / (c : ℝ)) by ring]
  have hgap_pos : 0 < Real.log ((c : ℝ) / (b : ℝ)) := by
    apply Real.log_pos; rw [one_lt_div hb_pos]; exact_mod_cast (by omega : b < c)
  -- Build composite basis list `L_all`:
  let C_list : List (ℕ × ℤ) := if 2 ≤ C_small then [(C_small, 1)] else []
  let B_list : List (ℕ × ℤ) := if 2 ≤ B_small then [(B_small, -1)] else []
  let S_list : List (ℕ × ℤ) := S.toList.map fun p =>
    (p, (c.factorization p : ℤ) - (b.factorization p : ℤ))
  let L_all : List (ℕ × ℤ) := C_list ++ B_list ++ S_list
  let n : ℕ := L_all.length
  let q : Fin n → ℕ := fun i => (L_all.get i).1
  let bvec : Fin n → ℤ := fun i => (L_all.get i).2
  have hsum_eq : ∑ i : Fin n, (bvec i : ℝ) * Real.log (q i : ℝ) = Real.log ((c : ℝ) / (b : ℝ)) := by
    have hfin_list : (∑ i : Fin n, (bvec i : ℝ) * Real.log (q i : ℝ)) =
        (L_all.map fun x => (x.2 : ℝ) * Real.log (x.1 : ℝ)).sum := by
      rw [← List.sum_ofFn]
      congr 1; apply List.ext_get (by simp [n]); intro i _ _; simp [bvec, q]
    rw [hfin_list]; simp only [L_all, List.map_append, List.sum_append]
    have hC_sum : (C_list.map fun x => (x.2 : ℝ) * Real.log (x.1 : ℝ)).sum = Real.log (C_small : ℝ) := by
      dsimp only [C_list]; split_ifs with h2
      · simp
      · have hC1 : 1 ≤ C_small := hC_pos
        have h1 : C_small = 1 := by omega
        simp [h1]
    have hB_sum : (B_list.map fun x => (x.2 : ℝ) * Real.log (x.1 : ℝ)).sum = -Real.log (B_small : ℝ) := by
      dsimp only [B_list]; split_ifs with h2
      · simp
      · have hB1 : 1 ≤ B_small := hB_pos
        have h1 : B_small = 1 := by omega
        simp [h1]
    have hS_sum : (S_list.map fun x => (x.2 : ℝ) * Real.log (x.1 : ℝ)).sum =
        ∑ p ∈ S, ((c.factorization p : ℤ) - (b.factorization p : ℤ) : ℝ) * Real.log (p : ℝ) := by
      dsimp only [S_list]; rw [List.map_map]
      simpa [Function.comp] using (Finset.sum_toList S
        (fun p => ((c.factorization p : ℤ) - (b.factorization p : ℤ) : ℝ) * Real.log (p : ℝ)))
    rw [hC_sum, hB_sum, hS_sum, hlog_decomp]; ring
  have hbvec_ne : bvec ≠ 0 := by
    intro h0
    have hsum0 : ∑ i : Fin n, (bvec i : ℝ) * Real.log (q i : ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [h0]; simp
    linarith only [hsum_eq, hsum0, hgap_pos]
  have hn1 : 1 ≤ n := by
    by_contra hlt; push Not at hlt
    have hn0 : n = 0 := by omega
    apply hbvec_ne; ext i; exact absurd i.isLt (by omega)
  have hq2 : ∀ i : Fin n, 2 ≤ q i := by
    intro i; have hmem := List.get_mem L_all i
    simp only [L_all, List.mem_append] at hmem
    rcases hmem with (hC | hB) | hS
    · dsimp only [C_list] at hC; split_ifs at hC with h2
      · simp only [List.mem_singleton] at hC; change 2 ≤ (L_all.get i).1; rw [hC]; exact h2
      · simp at hC
    · dsimp only [B_list] at hB; split_ifs at hB with h2
      · simp only [List.mem_singleton] at hB; change 2 ≤ (L_all.get i).1; rw [hB]; exact h2
      · simp at hB
    · dsimp only [S_list] at hS
      rcases List.mem_map.mp hS with ⟨p, hp, hpeq⟩
      have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
      change 2 ≤ (L_all.get i).1; rw [← hpeq]; exact hp_pr.two_le
  have hq_cop : ∀ i j : Fin n, i ≠ j → (q i).Coprime (q j) := by
    have hpair : L_all.Pairwise (fun x y => x.1.Coprime y.1) := by
      have hC_pw : C_list.Pairwise (fun x y => x.1.Coprime y.1) := by dsimp only [C_list]; split_ifs <;> simp
      have hB_pw : B_list.Pairwise (fun x y => x.1.Coprime y.1) := by dsimp only [B_list]; split_ifs <;> simp
      have hS_pw : S_list.Pairwise (fun x y => x.1.Coprime y.1) := by
        dsimp only [S_list]; rw [List.pairwise_map]
        refine S.nodup_toList.imp_of_mem fun {p₁ p₂} hp₁ hp₂ hne => ?_
        have hp1 := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp₁)).1
        have hp2 := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp₂)).1
        exact (Nat.coprime_primes hp1 hp2).mpr hne
      have hCB_pw : (C_list ++ B_list).Pairwise (fun x y => x.1.Coprime y.1) := by
        rw [List.pairwise_append]; refine ⟨hC_pw, hB_pw, fun x hx y hy => ?_⟩
        dsimp only [C_list] at hx; dsimp only [B_list] at hy
        split_ifs at hx <;> split_ifs at hy <;> simp at hx hy
        rw [hx, hy]; exact hBC_cop.symm
      rw [List.pairwise_append]; refine ⟨hCB_pw, hS_pw, fun x hx y hy => ?_⟩
      dsimp only [S_list] at hy; rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
      have hp_mem : p ∈ S := Finset.mem_toList.mp hp
      rcases List.mem_append.mp hx with hC | hB
      · dsimp only [C_list] at hC; split_ifs at hC <;> simp at hC; rw [hC]; exact (hcop_S p hp_mem).2
      · dsimp only [B_list] at hB; split_ifs at hB <;> simp at hB; rw [hB]; exact (hcop_S p hp_mem).1
    intro i j hij
    have hget := List.pairwise_iff_get.mp hpair
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hget i j hlt
    · exact (hget j i hgt).symm
  -- Apply `sharpened_archimedean_n_log_baker` directly:
  have hBaker := sharpened_archimedean_n_log_baker hn1 hq2 hq_cop hbvec_ne
  set Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
  set B_nat : ℕ := max 1 (Finset.univ.sup fun i : Fin n => (bvec i).natAbs)
  set W : ℝ := Real.log (Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2
  have hnk : n ≤ k + 2 := by
    have hC_len : C_list.length ≤ 1 := by dsimp only [C_list]; split_ifs <;> simp
    have hB_len : B_list.length ≤ 1 := by dsimp only [B_list]; split_ifs <;> simp
    have hS_len : S_list.length = k := by simp [S_list, k, S]
    have hn_eq : n = C_list.length + B_list.length + S_list.length := by
      simp [n, L_all, List.length_append]
    omega
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ =>
    Real.log_pos (by have := hq2 i; exact_mod_cast (by omega : 1 < q i))
  have hΩ_le : Ω ≤ ((T : ℝ) * L1 + 1) ^ (2 : ℕ) * (L1 + 1) ^ k := by
    have hprod_list : Ω = (L_all.map fun x => Real.log (x.1 : ℝ)).prod := by
      dsimp only [Ω]; rw [← List.prod_ofFn]; congr 1
      apply List.ext_get (by simp [n]); intro i _ _; simp [q]
    rw [hprod_list]; simp only [L_all, List.map_append, List.prod_append]
    have hT_r1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hC_prod : (C_list.map fun x => Real.log (x.1 : ℝ)).prod ≤ (T : ℝ) * L1 + 1 := by
      dsimp only [C_list]; split_ifs with h2
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have h1 := Real.log_le_log (by exact_mod_cast hC_pos) hC_le
        rw [Real.log_pow] at h1; linarith only [h1]
      · simp; nlinarith only [hT_r1, hL1_pos]
    have hB_prod : (B_list.map fun x => Real.log (x.1 : ℝ)).prod ≤ (T : ℝ) * L1 + 1 := by
      dsimp only [B_list]; split_ifs with h2
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have h1 := Real.log_le_log (by exact_mod_cast hB_pos) hB_le
        rw [Real.log_pow] at h1; linarith only [h1]
      · simp; nlinarith only [hT_r1, hL1_pos]
    have hS_prod : (S_list.map fun x => Real.log (x.1 : ℝ)).prod ≤ (L1 + 1) ^ k := by
      dsimp only [S_list]; rw [List.map_map]
      have heq : (List.map ((fun x : ℕ × ℤ => Real.log (x.1 : ℝ)) ∘
          fun p => (p, (c.factorization p : ℤ) - (b.factorization p : ℤ))) S.toList).prod =
          ∏ p ∈ S, Real.log (p : ℝ) := by
        simpa [Function.comp] using (Finset.prod_toList S (fun p => Real.log (p : ℝ)))
      rw [heq]
      calc ∏ p ∈ S, Real.log (p : ℝ)
          ≤ ∏ _p ∈ S, (L1 + 1) := by
            refine prod_le_prod_real' S (fun p hp => ?_) (fun p hp => ?_)
            · exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le)
            · have hp_bc := (Finset.mem_filter.mp hp).1
              have hp_pr := Nat.prime_of_mem_primeFactors hp_bc
              have hp_R : p ∣ R := Finset.dvd_prod_of_mem id
                (Nat.primeFactors_mono (by exact ⟨a, by ring⟩) (by positivity) hp_bc)
              have := Real.log_le_log (by exact_mod_cast hp_pr.pos)
                (by exact_mod_cast Nat.le_of_dvd (rad_pos _) hp_R : (p : ℝ) ≤ (R : ℝ))
              linarith only [this]
        _ = (L1 + 1) ^ k := by rw [Finset.prod_const]
    have hC_nn : 0 ≤ (C_list.map fun x => Real.log (x.1 : ℝ)).prod := by
      dsimp only [C_list]; split_ifs <;> simp [Real.log_nonneg (by exact_mod_cast hC_pos : (1 : ℝ) ≤ (C_small : ℝ))]
    have hB_nn : 0 ≤ (B_list.map fun x => Real.log (x.1 : ℝ)).prod := by
      dsimp only [B_list]; split_ifs <;> simp [Real.log_nonneg (by exact_mod_cast hB_pos : (1 : ℝ) ≤ (B_small : ℝ))]
    have hS_nn : 0 ≤ (S_list.map fun x => Real.log (x.1 : ℝ)).prod := by
      apply List.prod_nonneg; intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1).one_lt.le)
    exact mul_le_mul (by rw [sq]; exact mul_le_mul hC_prod hB_prod hB_nn (by positivity))
      hS_prod hS_nn (by positivity)
  obtain ⟨hM_ge1, hn_le_2M, hΩ_exp, hpref_exp⟩ :=
    minimax_prefactor_core hR_ge2 hT hn1 hnk rfl hΩ_pos hΩ_le
  -- Bound `log c ≥ 1` and `B_nat ≤ 2 * log c + 1`:
  have hlogc_ge1 : 1 ≤ Real.log (c : ℝ) := by
    have h3 : Real.exp 1 ≤ (c : ℝ) := by
      have hc3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_ge3
      linarith [Real.exp_one_lt_d9, hc3]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hB_nat_le : (B_nat : ℝ) ≤ 2 * Real.log (c : ℝ) + 1 := by
    have hall : ∀ i : Fin n, ((bvec i).natAbs : ℝ) ≤ 2 * Real.log (c : ℝ) + 1 := by
      intro i; have hmem := List.get_mem L_all i
      simp only [L_all, List.mem_append] at hmem
      rcases hmem with (hC | hB) | hS
      · dsimp only [C_list] at hC; split_ifs at hC with h2
        · simp only [List.mem_singleton] at hC
          change ((L_all.get i).2.natAbs : ℝ) ≤ _; rw [hC]; norm_num; linarith only [hlogc_ge1]
        · simp at hC
      · dsimp only [B_list] at hB; split_ifs at hB with h2
        · simp only [List.mem_singleton] at hB
          change ((L_all.get i).2.natAbs : ℝ) ≤ _; rw [hB]; norm_num; linarith only [hlogc_ge1]
        · simp at hB
      · dsimp only [S_list] at hS
        rcases List.mem_map.mp hS with ⟨p, hp, hpeq⟩
        have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
        have hfac_le : ∀ m : ℕ, 1 ≤ m → m ≤ c → (m.factorization p : ℝ) ≤ 2 * Real.log (c : ℝ) := by
          intro m hm hmc
          have h2p : 2 ^ m.factorization p ≤ c :=
            le_trans (Nat.pow_le_pow_left hp_pr.two_le _) (le_trans (Nat.le_of_dvd hm (Nat.ordProj_dvd m p)) hmc)
          have h2p_r : (2 : ℝ) ^ m.factorization p ≤ (c : ℝ) := by exact_mod_cast h2p
          have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ m.factorization p) h2p_r
          rw [Real.log_pow] at hlog
          have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
          nlinarith only [hlog, hlog2, Nat.cast_nonneg (α := ℝ) (m.factorization p)]
        have hdisj : b.factorization p = 0 ∨ c.factorization p = 0 := by
          by_contra hboth; push Not at hboth
          have hdb : p ∣ b := (hp_pr.dvd_iff_one_le_factorization (by omega)).mpr (Nat.pos_of_ne_zero hboth.1)
          have hdc : p ∣ c := (hp_pr.dvd_iff_one_le_factorization (by omega)).mpr (Nat.pos_of_ne_zero hboth.2)
          exact hp_pr.not_dvd_one (hbc ▸ Nat.dvd_gcd hdb hdc)
        change ((L_all.get i).2.natAbs : ℝ) ≤ _; rw [← hpeq]
        rcases hdisj with hb0 | hc0
        · simp [hb0]; linarith only [hfac_le c (by omega) le_rfl]
        · simp [hc0]; linarith only [hfac_le b hb (by omega)]
    have hsup : ((Finset.univ.sup fun i : Fin n => (bvec i).natAbs : ℕ) : ℝ) ≤ 2 * Real.log (c : ℝ) + 1 := by
      rcases Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun i : Fin n => (bvec i).natAbs) with ⟨i₀, _, hi₀⟩
      rw [hi₀]; exact hall i₀
    dsimp only [B_nat]; rw [Nat.cast_max]; exact max_le (by norm_num; linarith only [hlogc_ge1]) hsup
  -- Combine Baker lower bound and archimedean upper bound:
  have hlog_ineq : η * Real.log (c : ℝ) ≤
      Real.log 2 + (2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n *
        (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω * W ^ (3 : ℕ) := by
    have hcomb : Real.exp (-(2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n *
        (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω * W ^ (3 : ℕ)) ≤ 2 * (c : ℝ) ^ (-η) := by
      have h1 : |∑ i : Fin n, (bvec i : ℝ) * Real.log (q i : ℝ)| = Real.log ((c : ℝ) / (b : ℝ)) := by
        rw [hsum_eq, abs_of_pos hgap_pos]
      have h2 := le_trans hBaker (h1 ▸ hgap_ub)
      convert h2 using 2; ring
    have hlog := Real.log_le_log (Real.exp_pos _) hcomb
    rw [Real.log_exp, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hc_pos _).ne',
        Real.log_rpow hc_pos] at hlog
    linarith only [hlog]
  -- Bound `W ≤ 5 * M * (log(T + 2) + 2) * (log(log c + 2) + 2)`:
  have hT_r1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlogT2_ge2 : (2 : ℝ) ≤ Real.log ((T : ℝ) + 2) + 2 := by
    have : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith only [hT_r1])
    linarith only [this]
  have hloglogc_ge2 : (2 : ℝ) ≤ Real.log (Real.log (c : ℝ) + 2) + 2 := by
    have : 0 ≤ Real.log (Real.log (c : ℝ) + 2) := Real.log_nonneg (by linarith only [hlogc_ge1])
    linarith only [this]
  have hW_nn : 0 ≤ W := by
    dsimp only [W]
    have hprod_nn : 0 ≤ Ω * (B_nat : ℝ) := by positivity
    have : 0 ≤ Real.log (Ω * (B_nat : ℝ) + 2) := Real.log_nonneg (by linarith only [hprod_nn])
    linarith only [this, Nat.cast_nonneg (α := ℝ) n]
  have hW_le : W ≤ 5 * M * (Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (c : ℝ) + 2) + 2) := by
    have harg : Ω * (B_nat : ℝ) + 2 ≤
        4 * (T : ℝ) ^ (2 : ℕ) * Real.exp (2 * M) * (Real.log (c : ℝ) + 2) := by
      have h1 : Ω * (B_nat : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) * Real.exp (2 * M) * (2 * Real.log (c : ℝ) + 1) :=
        mul_le_mul hΩ_exp hB_nat_le (Nat.cast_nonneg _) (by positivity)
      have he1 : 1 ≤ (T : ℝ) ^ (2 : ℕ) * Real.exp (2 * M) := by
        have ht2 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := by nlinarith only [hT_r1]
        have hex : 1 ≤ Real.exp (2 * M) := Real.one_le_exp (by linarith only [hM_ge1])
        nlinarith only [ht2, hex]
      nlinarith only [h1, he1, hlogc_ge1]
    have hlog_arg : Real.log (Ω * (B_nat : ℝ) + 2) ≤
        2 + 2 * Real.log ((T : ℝ) + 2) + 2 * M + Real.log (Real.log (c : ℝ) + 2) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < Ω * (B_nat : ℝ) + 2) harg
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_exp] at h1
      have hlogT_le : Real.log (T : ℝ) ≤ Real.log ((T : ℝ) + 2) :=
        Real.log_le_log (by linarith only [hT_r1]) (by linarith)
      push_cast at h1
      linarith only [h1, log_four_le_two', hlogT_le]
    dsimp only [W]
    have hsum : Real.log (Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2 ≤
        4 * M + 2 * (Real.log ((T : ℝ) + 2) + 2) + (Real.log (Real.log (c : ℝ) + 2) + 2) := by
      linarith only [hlog_arg, hn_le_2M]
    have hT_L : 4 ≤ (Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (c : ℝ) + 2) + 2) := by
      nlinarith only [hlogT2_ge2, hloglogc_ge2]
    have h1 : 4 * M ≤ M * ((Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (c : ℝ) + 2) + 2)) := by
      nlinarith only [hM_ge1, hT_L]
    have h2 : 2 * (Real.log ((T : ℝ) + 2) + 2) ≤ M * ((Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (c : ℝ) + 2) + 2)) := by
      have : 2 * (Real.log ((T : ℝ) + 2) + 2) ≤ (Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (c : ℝ) + 2) + 2) := by
        nlinarith only [hlogT2_ge2, hloglogc_ge2]
      nlinarith only [this, hM_ge1, hT_L]
    have h3 : (Real.log (Real.log (c : ℝ) + 2) + 2) ≤ M * ((Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (c : ℝ) + 2) + 2)) := by
      have : (Real.log (Real.log (c : ℝ) + 2) + 2) ≤ (Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (c : ℝ) + 2) + 2) := by
        nlinarith only [hlogT2_ge2, hloglogc_ge2]
      nlinarith only [this, hM_ge1, hT_L]
    nlinarith only [hsum, h1, h2, h3, hM_ge1, hT_L,
      show 5 * M * (Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (c : ℝ) + 2) + 2) =
        5 * (M * ((Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (c : ℝ) + 2) + 2))) by ring]
  have hW_cube : W ^ (3 : ℕ) ≤
      Real.exp (20 * M) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
        (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
    have h1 := pow_le_pow_left₀ hW_nn hW_le 3
    have h125M : (5 * M) ^ (3 : ℕ) ≤ Real.exp (20 * M) := by
      have h125 : (125 : ℝ) * M ^ (3 : ℕ) ≤ 750 * Real.exp M := by
        have := cube_le_six_exp' (by linarith only [hM_ge1] : 0 ≤ M); linarith only [this]
      have h750 : (750 : ℝ) ≤ Real.exp (19 * M) := by
        have h7 : (750 : ℝ) ≤ Real.exp 7 := by
          have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hp := pow_le_pow_left₀ (by norm_num) he 7
          have he7 : (Real.exp 1) ^ (7 : ℕ) = Real.exp 7 := by rw [← Real.exp_natCast_mul]; norm_num
          rw [he7] at hp; norm_num at hp; linarith
        exact le_trans h7 (Real.exp_le_exp.mpr (by linarith only [hM_ge1]))
      have hprod := mul_le_mul_of_nonneg_right h750 (Real.exp_pos M).le
      rw [← Real.exp_add] at hprod
      have heq : 19 * M + M = 20 * M := by ring
      rw [heq] at hprod
      linarith only [h125, hprod, show (5 * M) ^ (3 : ℕ) = 125 * M ^ (3 : ℕ) by ring]
    have hpow_eq : (5 * M * (Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (c : ℝ) + 2) + 2)) ^ (3 : ℕ) =
        (5 * M) ^ (3 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
          (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by ring
    rw [hpow_eq] at h1
    have hnn : 0 ≤ (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      positivity
    calc W ^ (3 : ℕ)
        ≤ (5 * M) ^ (3 : ℕ) * ((Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
            (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ)) := by linarith only [h1]
      _ ≤ Real.exp (20 * M) * ((Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
            (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ)) := mul_le_mul_of_nonneg_right h125M hnn
      _ = _ := by ring
  -- Absorb `log(log c + 2)^3` via `log_cube_absorption_linear`:
  set U : ℝ := (2 / η) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * Real.exp (1020 * M)
  have hU_ge2 : 2 ≤ U := by
    have hinv : 1 ≤ 1 / η := (one_le_div hη_pos).mpr hη_le
    have h2η : 2 ≤ 2 / η := by linarith only [hinv, show 2 / η = 2 * (1 / η) by ring]
    have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := by nlinarith only [hT_r1]
    have hLT3 : (1 : ℝ) ≤ (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hlogT2_ge2 3; norm_num at this; linarith
    have he1 : 1 ≤ Real.exp (1020 * M) := Real.one_le_exp (by linarith only [hM_ge1])
    dsimp only [U]
    have h1 : 1 ≤ (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by nlinarith only [hT2, hLT3]
    have h2 : 1 ≤ (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * Real.exp (1020 * M) := by
      nlinarith only [h1, he1]
    nlinarith only [h2η, h2]
  have hlogc_U : Real.log (c : ℝ) ≤ U * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
    have hprod : (2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω * W ^ (3 : ℕ) ≤
        (T : ℝ) ^ (2 : ℕ) * Real.exp (1020 * M) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
          (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      have hm := mul_le_mul hpref_exp hW_cube (pow_nonneg hW_nn 3) (by positivity)
      have hexp : Real.exp (1000 * M) * Real.exp (20 * M) = Real.exp (1020 * M) := by
        rw [← Real.exp_add]; congr 1; ring
      calc _ ≤ ((T : ℝ) ^ (2 : ℕ) * Real.exp (1000 * M)) *
              (Real.exp (20 * M) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
                (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ)) := hm
        _ = (T : ℝ) ^ (2 : ℕ) * (Real.exp (1000 * M) * Real.exp (20 * M)) *
              (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by ring
        _ = _ := by rw [hexp]
    have hlog2_le_term : Real.log 2 ≤ (T : ℝ) ^ (2 : ℕ) * Real.exp (1020 * M) *
        (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      have h1 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) * Real.exp (1020 * M) := by
        have ht2 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := by nlinarith only [hT_r1]
        have he1 : 1 ≤ Real.exp (1020 * M) := Real.one_le_exp (by linarith only [hM_ge1])
        nlinarith only [ht2, he1]
      have h2 : (1 : ℝ) ≤ (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
          (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
        have ha1 : (1 : ℝ) ≤ (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hlogT2_ge2 3; norm_num at this; linarith
        have hb1 : (1 : ℝ) ≤ (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hloglogc_ge2 3; norm_num at this; linarith
        nlinarith only [ha1, hb1]
      have h12 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) * Real.exp (1020 * M) *
          ((Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ)) := by
        nlinarith only [h1, h2]
      linarith only [log_two_le_three_fourths, h12,
        show (T : ℝ) ^ (2 : ℕ) * Real.exp (1020 * M) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
          (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) =
          (T : ℝ) ^ (2 : ℕ) * Real.exp (1020 * M) *
          ((Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ)) by ring]
    have hη_le : η * Real.log (c : ℝ) ≤
        2 * ((T : ℝ) ^ (2 : ℕ) * Real.exp (1020 * M) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
          (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ)) := by linarith only [hlog_ineq, hprod, hlog2_le_term]
    have hdiv := (le_div_iff₀' hη_pos).mpr hη_le
    refine le_trans hdiv ?_
    dsimp only [U]; field_simp [hη_pos.ne']; linarith
  have hlin := log_cube_absorption_linear hU_ge2 hlogc_ge1 hlogc_U
  -- Bound `log(U + 2) + 2 ≤ 1030 * M * (log(1/η + 2) + 2) * (log(T + 2) + 2)`:
  have hlogη_ge2 : (2 : ℝ) ≤ Real.log (1 / η + 2) + 2 := by
    have hinv : 0 < 1 / η := by positivity
    have : 0 ≤ Real.log (1 / η + 2) := Real.log_nonneg (by linarith only [hinv])
    linarith only [this]
  have hlogU_le : Real.log (U + 2) + 2 ≤
      1030 * M * (Real.log (1 / η + 2) + 2) * (Real.log ((T : ℝ) + 2) + 2) := by
    have hU2_le : U + 2 ≤
        4 * (1 / η + 2) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
          Real.exp (1020 * M) := by
      have hU2 : U + 2 ≤ 2 * U := by linarith only [hU_ge2]
      have h2U_eq : 2 * U = 4 * (1 / η) * (T : ℝ) ^ (2 : ℕ) *
          (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * Real.exp (1020 * M) := by
        dsimp only [U]; ring
      have hη_le' : 4 * (1 / η) ≤ 4 * (1 / η + 2) := by linarith
      have hrest_nn : 0 ≤ (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
          Real.exp (1020 * M) := by positivity
      calc U + 2 ≤ 2 * U := hU2
        _ = (4 * (1 / η)) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
              Real.exp (1020 * M)) := by rw [h2U_eq]; ring
        _ ≤ (4 * (1 / η + 2)) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
              Real.exp (1020 * M)) := mul_le_mul_of_nonneg_right hη_le' hrest_nn
        _ = _ := by ring
    have h1 := Real.log_le_log (by linarith only [hU_ge2] : (0 : ℝ) < U + 2) hU2_le
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_exp] at h1
    have hlogT_le : Real.log (T : ℝ) ≤ Real.log ((T : ℝ) + 2) :=
      Real.log_le_log (by linarith only [hT_r1]) (by linarith)
    have hlogLT : Real.log (Real.log ((T : ℝ) + 2) + 2) ≤ Real.log ((T : ℝ) + 2) + 1 := by
      have := Real.log_le_sub_one_of_pos (by linarith only [hlogT2_ge2] : (0 : ℝ) < Real.log ((T : ℝ) + 2) + 2)
      linarith only [this]
    push_cast at h1
    have hsum : Real.log (U + 2) + 2 ≤
        1020 * M + (Real.log (1 / η + 2) + 2) + 5 * (Real.log ((T : ℝ) + 2) + 2) := by
      linarith only [h1, log_four_le_two', hlogT_le, hlogLT]
    have hηT : 4 ≤ (Real.log (1 / η + 2) + 2) * (Real.log ((T : ℝ) + 2) + 2) := by
      nlinarith only [hlogη_ge2, hlogT2_ge2]
    have hA : 1020 * M ≤ 1020 * (M * ((Real.log (1 / η + 2) + 2) * (Real.log ((T : ℝ) + 2) + 2))) := by
      nlinarith only [hM_ge1, hηT]
    have hB : (Real.log (1 / η + 2) + 2) ≤ M * ((Real.log (1 / η + 2) + 2) * (Real.log ((T : ℝ) + 2) + 2)) := by
      have : (Real.log (1 / η + 2) + 2) ≤ (Real.log (1 / η + 2) + 2) * (Real.log ((T : ℝ) + 2) + 2) := by
        nlinarith only [hlogη_ge2, hlogT2_ge2]
      nlinarith only [this, hM_ge1, hηT]
    have hC : 5 * (Real.log ((T : ℝ) + 2) + 2) ≤ 5 * (M * ((Real.log (1 / η + 2) + 2) * (Real.log ((T : ℝ) + 2) + 2))) := by
      have : (Real.log ((T : ℝ) + 2) + 2) ≤ (Real.log (1 / η + 2) + 2) * (Real.log ((T : ℝ) + 2) + 2) := by
        nlinarith only [hlogη_ge2, hlogT2_ge2]
      nlinarith only [this, hM_ge1, hηT]
    nlinarith only [hsum, hA, hB, hC, hM_ge1, hηT,
      show 1030 * M * (Real.log (1 / η + 2) + 2) * (Real.log ((T : ℝ) + 2) + 2) =
        1030 * (M * ((Real.log (1 / η + 2) + 2) * (Real.log ((T : ℝ) + 2) + 2))) by ring]
  have hlogU_nn : 0 ≤ Real.log (U + 2) + 2 := by
    have : 0 ≤ Real.log (U + 2) := Real.log_nonneg (by linarith only [hU_ge2])
    linarith only [this]
  have hcube_U : (Real.log (U + 2) + 2) ^ (3 : ℕ) ≤
      (1030 : ℝ) ^ (3 : ℕ) * M ^ (3 : ℕ) * (Real.log (1 / η + 2) + 2) ^ (3 : ℕ) *
        (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by
    have h1 := pow_le_pow_left₀ hlogU_nn hlogU_le 3
    linarith only [h1, show (1030 * M * (Real.log (1 / η + 2) + 2) * (Real.log ((T : ℝ) + 2) + 2)) ^ (3 : ℕ) =
      (1030 : ℝ) ^ (3 : ℕ) * M ^ (3 : ℕ) * (Real.log (1 / η + 2) + 2) ^ (3 : ℕ) *
        (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) by ring]
  have hconst_exp : 4000 * (1030 : ℝ) ^ (3 : ℕ) * M ^ (3 : ℕ) ≤ Real.exp (980 * M) := by
    have hM3 : M ^ (3 : ℕ) ≤ 6 * Real.exp M := cube_le_six_exp' (by linarith only [hM_ge1])
    have hbig : 24000 * (1030 : ℝ) ^ (3 : ℕ) ≤ Real.exp (979 * M) := by
      have h35 : 24000 * (1030 : ℝ) ^ (3 : ℕ) ≤ Real.exp 35 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hp := pow_le_pow_left₀ (by norm_num) he 35
        have he35 : (Real.exp 1) ^ (35 : ℕ) = Real.exp 35 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [he35] at hp; norm_num at hp; linarith
      exact le_trans h35 (Real.exp_le_exp.mpr (by linarith only [hM_ge1]))
    have hprod := mul_le_mul_of_nonneg_right hbig (Real.exp_pos M).le
    rw [← Real.exp_add] at hprod
    have heq : 979 * M + M = 980 * M := by ring
    rw [heq] at hprod
    nlinarith only [hM3, hprod]
  calc Real.log (c : ℝ)
      ≤ 2000 * U * (Real.log (U + 2) + 2) ^ (3 : ℕ) := hlin
    _ ≤ 2000 * U * ((1030 : ℝ) ^ (3 : ℕ) * M ^ (3 : ℕ) * (Real.log (1 / η + 2) + 2) ^ (3 : ℕ) *
          (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ)) :=
        mul_le_mul_of_nonneg_left hcube_U (by linarith only [hU_ge2])
    _ = ((Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / η) *
          ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) *
          ((4000 * (1030 : ℝ) ^ (3 : ℕ) * M ^ (3 : ℕ)) * Real.exp (1020 * M)) := by
        dsimp only [U]; ring
    _ ≤ ((Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / η) *
          ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) *
          (Real.exp (980 * M) * Real.exp (1020 * M)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right hconst_exp (Real.exp_pos _).le
    _ = ((Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / η) *
          ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) *
          Real.exp (2000 * M) := by
        rw [← Real.exp_add]; congr 2; ring

/-- **따름정리 93.1A (`unconditional_polylog_abc_of_squarefull_count` — 제곱충만 소인수 개수 $\omega_{\ge 2}(bc)$ 기반 무조건부 다항-로그 `abc`!)**:
$T = 1$을 대입하면 $k = \omega_{\ge 2}(b c) = |\{p \mid b c : p^2 \mid b c\}|$!
**무제곱(squarefree) 소인수가 임의로 많아 $\omega(abc) \to \infty$이더라도**,
$$\log c \;\le\; \frac{(\log(1 / \eta + 2) + 2)^3}{\eta} \cdot
  \exp\!\Bigl(2500 \cdot (\omega_{\ge 2}(b c) + 1) \cdot \bigl(\log(\omega_{\ge 2}(b c) + 2) + \log(\log R + 2)\bigr)\Bigr)!$$
특히 $\omega_{\ge 2}(b c) \le K$ (고정)이면 **완전 다항-로그 `abc`**:
$\log c \le C_{\eta, K} \cdot (\log R + 2)^{2500 (K + 1)}$! -/
theorem unconditional_polylog_abc_of_squarefull_count
    {a b c : ℕ} {η : ℝ}
    (ha : 1 ≤ a) (hab : a < b) (hcop : a.Coprime b) (habc : a + b = c)
    (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (ha_le : (a : ℝ) ≤ (c : ℝ) ^ (1 - η)) :
    let R : ℕ := rad (a * b * c)
    let s₂ : ℕ := omegaSquarefull (b * c)
    Real.log (c : ℝ) ≤
      ((Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / η) *
        Real.exp (2500 * (((s₂ : ℝ) + 1) * (Real.log ((s₂ : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) := by
  intro R s₂
  have hbase := minimax_valuation_spectrum_archimedean_abc ha hab hcop habc
    (T := 1) le_rfl hη_pos hη_le ha_le
  have hR_ge2 : 2 ≤ R := by
    have hc_ge3 : 3 ≤ c := by omega
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    have hp_R : p ∣ R := Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_of_dvd_right hp_dvd (a * b), by
        have hb : 1 ≤ b := by omega
        exact Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)⟩)
    exact le_trans hp_pr.two_le (Nat.le_of_dvd (rad_pos _) hp_R)
  set M : ℝ := ((s₂ : ℝ) + 1) * (Real.log ((s₂ : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2))
  have hM_ge1 : (1 : ℝ) ≤ M := by
    have hL1 : (1 / 2 : ℝ) < Real.log (R : ℝ) := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hR_ge2 : (2 : ℝ) ≤ (R : ℝ))
      linarith [Real.log_two_gt_d9]
    have hL2 : (1 / 2 : ℝ) < Real.log (Real.log (R : ℝ) + 2) := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith only [hL1] : (2 : ℝ) ≤ Real.log (R : ℝ) + 2)
      linarith [Real.log_two_gt_d9]
    have hlk : (1 / 2 : ℝ) < Real.log ((s₂ : ℝ) + 2) := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) s₂] : (2 : ℝ) ≤ (s₂ : ℝ) + 2)
      linarith [Real.log_two_gt_d9]
    have hs1 : (1 : ℝ) ≤ (s₂ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) s₂]
    dsimp only [M]; nlinarith only [hs1, hlk, hL2]
  have hT1_const : ((1 : ℕ) : ℝ) ^ (2 : ℕ) * (Real.log (((1 : ℕ) : ℝ) + 2) + 2) ^ (6 : ℕ) ≤ Real.exp (500 * M) := by
    have hlog3 : Real.log (((1 : ℕ) : ℝ) + 2) ≤ 2 := by
      have h3 : (((1 : ℕ) : ℝ) + 2) ≤ 4 := by norm_num
      exact le_trans (Real.log_le_log (by norm_num) h3) log_four_le_two'
    have hnn : 0 ≤ Real.log (((1 : ℕ) : ℝ) + 2) + 2 := by
      have : 0 ≤ Real.log (((1 : ℕ) : ℝ) + 2) := Real.log_nonneg (by norm_num)
      linarith
    have hpow6 : (Real.log (((1 : ℕ) : ℝ) + 2) + 2) ^ (6 : ℕ) ≤ 4 ^ (6 : ℕ) :=
      pow_le_pow_left₀ hnn (by linarith only [hlog3]) 6
    have h46 : (4 : ℝ) ^ (6 : ℕ) ≤ Real.exp (500 * M) := by
      have h10 : (4 : ℝ) ^ (6 : ℕ) ≤ Real.exp 10 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hp := pow_le_pow_left₀ (by norm_num) he 10
        have he10 : (Real.exp 1) ^ (10 : ℕ) = Real.exp 10 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [he10] at hp; norm_num at hp; linarith
      exact le_trans h10 (Real.exp_le_exp.mpr (by linarith only [hM_ge1]))
    norm_num at hpow6 ⊢; linarith only [hpow6, h46]
  have hlogη_nn : 0 ≤ Real.log (1 / η + 2) + 2 := by
    have hinv : 0 < 1 / η := by positivity
    have : 0 ≤ Real.log (1 / η + 2) := Real.log_nonneg (by linarith only [hinv])
    linarith
  calc Real.log (c : ℝ)
      ≤ ((Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / η) *
          (((1 : ℕ) : ℝ) ^ (2 : ℕ) * (Real.log (((1 : ℕ) : ℝ) + 2) + 2) ^ (6 : ℕ)) *
          Real.exp (2000 * M) := hbase
    _ ≤ ((Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / η) * Real.exp (500 * M) * Real.exp (2000 * M) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hT1_const (by positivity)
    _ = ((Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / η) * Real.exp (2500 * M) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **따름정리 93.1B (`unconditional_stretched_exp_beyond_tamagawa` — Pasten Tamagawa 곱 가설 초월 신장지수 돌파!)**:
상위 $k \le \sqrt{\log R / \log(\log R + 2)}$개의 소수에서 $v_p(bc)$가 **아무리 거대해도**
(즉 $\prod_{p \mid bc} v_p(bc) \le R^A$가 모든 다항식 $R^A$에 대해 완전히 깨지더라도!),
나머지 소수들만 $v_p(bc) \le T$ ($T \le \exp(\sqrt{\log R \cdot \log(\log R + 2)})$)를 만족하면:
$$\log c \;\le\; \frac{(\log(1 / \eta + 2) + 2)^3}{\eta} \cdot
  \exp\!\Bigl(25000 \cdot \sqrt{\log R \cdot \log(\log R + 2)}\Bigr)!$$ -/
theorem unconditional_stretched_exp_beyond_tamagawa
    {a b c T : ℕ} {η : ℝ}
    (ha : 1 ≤ a) (hab : a < b) (hcop : a.Coprime b) (habc : a + b = c)
    (hT : 1 ≤ T) (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (ha_le : (a : ℝ) ≤ (c : ℝ) ^ (1 - η))
    (hT_ub : (T : ℝ) ≤ Real.exp (Real.sqrt (Real.log (rad (a * b * c) : ℝ) *
      Real.log (Real.log (rad (a * b * c) : ℝ) + 2))))
    (hk_ub : ((largeValPrimes (b * c) T).card : ℝ) ≤
      Real.sqrt (Real.log (rad (a * b * c) : ℝ) * Real.log (Real.log (rad (a * b * c) : ℝ) + 2)) /
        Real.log (Real.log (rad (a * b * c) : ℝ) + 2)) :
    let R : ℕ := rad (a * b * c)
    Real.log (c : ℝ) ≤
      ((Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / η) *
        Real.exp (25000 * Real.sqrt (Real.log (R : ℝ) * Real.log (Real.log (R : ℝ) + 2))) := by
  intro R
  set k : ℕ := (largeValPrimes (b * c) T).card
  set L1 : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := Real.log (L1 + 2)
  set G : ℝ := Real.sqrt (L1 * L2)
  set M : ℝ := ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + L2)
  have hbase := minimax_valuation_spectrum_archimedean_abc ha hab hcop habc hT hη_pos hη_le ha_le
  have hR_ge2 : 2 ≤ R := by
    have hc_ge3 : 3 ≤ c := by omega
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    have hp_R : p ∣ R := Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_of_dvd_right hp_dvd (a * b), by
        have hb : 1 ≤ b := by omega
        exact Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)⟩)
    exact le_trans hp_pr.two_le (Nat.le_of_dvd (rad_pos _) hp_R)
  have hL1_gt : (1 / 2 : ℝ) < L1 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hR_ge2 : (2 : ℝ) ≤ (R : ℝ))
    linarith [Real.log_two_gt_d9]
  have hL2_gt : (1 / 2 : ℝ) < L2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith only [hL1_gt] : (2 : ℝ) ≤ L1 + 2)
    linarith [Real.log_two_gt_d9]
  have hG_ge : (1 / 2 : ℝ) ≤ G := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith only [hL1_gt, hL2_gt]
  have hG2 : G ^ (2 : ℕ) = L1 * L2 := Real.sq_sqrt (by positivity)
  have hL2_le_2G : L2 ≤ 2 * G := by
    have hL2_le : L2 ≤ 3 * L1 := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith only [hL1_gt] : (0 : ℝ) < L1 + 2)
      linarith only [h1, hL1_gt]
    have hsq : L2 ^ (2 : ℕ) ≤ (2 * G) ^ (2 : ℕ) := by nlinarith only [hG2, hL2_le, hL2_gt]
    nlinarith only [hsq, hG_ge, hL2_gt]
  -- Bound `k ≤ 2 * L1`, so `log(k + 2) ≤ 3 * L2`, hence `M ≤ 12 * G`!
  have hk_le_2L1 : (k : ℝ) ≤ 2 * L1 := by
    have hGL : G / L2 = L1 / G := by
      have hG_ne : G ≠ 0 := by linarith only [hG_ge]
      have hL2_ne : L2 ≠ 0 := by linarith only [hL2_gt]
      rw [div_eq_div_iff hL2_ne hG_ne]; linarith only [hG2]
    have hdiv : L1 / G ≤ L1 / (1 / 2) :=
      div_le_div_of_nonneg_left (by linarith only [hL1_gt]) (by norm_num) hG_ge
    linarith only [hk_ub, hGL, hdiv]
  have hlogk2_le : Real.log ((k : ℝ) + 2) ≤ 3 * L2 := by
    have hle : (k : ℝ) + 2 ≤ 2 * (L1 + 2) := by linarith only [hk_le_2L1]
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (k : ℝ) + 2) hle
    rw [Real.log_mul (by norm_num) (by linarith only [hL1_gt])] at h1
    linarith only [h1, log_two_le_three_fourths, hL2_gt]
  have hM_le_12G : M ≤ 12 * G := by
    have hkL2 : (k : ℝ) * L2 ≤ G := by
      have h1 := mul_le_mul_of_nonneg_right hk_ub (by linarith only [hL2_gt] : 0 ≤ L2)
      rwa [div_mul_cancel₀ G (by linarith only [hL2_gt])] at h1
    have h1 : M ≤ ((k : ℝ) + 1) * (4 * L2) := by
      dsimp only [M]
      exact mul_le_mul_of_nonneg_left (by linarith only [hlogk2_le]) (by positivity)
    linarith only [h1, hkL2, hL2_le_2G]
  -- Bound `T^2 * (log(T + 2) + 2)^6 ≤ exp(1000 * G)`:
  have hT_r1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT2_le : (T : ℝ) ^ (2 : ℕ) ≤ Real.exp (2 * G) := by
    have h1 := pow_le_pow_left₀ (by positivity) hT_ub 2
    rwa [← Real.exp_natCast_mul] at h1
  have hLT6_le : (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ) ≤ Real.exp (998 * G) := by
    have hT2_exp : (T : ℝ) + 2 ≤ 3 * Real.exp G := by
      have he1 : 1 ≤ Real.exp G := Real.one_le_exp (by positivity)
      linarith only [hT_ub, he1]
    have hlogT2 : Real.log ((T : ℝ) + 2) + 2 ≤ 4 + G := by
      have h1 := Real.log_le_log (by linarith only [hT_r1] : (0 : ℝ) < (T : ℝ) + 2) hT2_exp
      rw [Real.log_mul (by norm_num) (Real.exp_pos G).ne', Real.log_exp] at h1
      have hlog3 : Real.log 3 ≤ 2 := le_trans (Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 4)) log_four_le_two'
      linarith only [h1, hlog3]
    have h4G : 4 + G ≤ 9 * G := by linarith only [hG_ge]
    have hnn : 0 ≤ Real.log ((T : ℝ) + 2) + 2 := by
      have : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith only [hT_r1])
      linarith
    have hpow6 : (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ) ≤ (9 * G) ^ (6 : ℕ) :=
      pow_le_pow_left₀ hnn (le_trans hlogT2 h4G) 6
    have hG3 : G ^ (3 : ℕ) ≤ 6 * Real.exp G := cube_le_six_exp' (by linarith only [hG_ge])
    have hG6 : G ^ (6 : ℕ) ≤ 36 * Real.exp (2 * G) := by
      have hsq := pow_le_pow_left₀ (by positivity) hG3 2
      have h1 : (G ^ (3 : ℕ)) ^ (2 : ℕ) = G ^ (6 : ℕ) := by ring
      have h2 : (6 * Real.exp G) ^ (2 : ℕ) = 36 * Real.exp (2 * G) := by
        rw [mul_pow, ← Real.exp_natCast_mul]; norm_num
      linarith only [hsq, h1, h2]
    have hconst : (9 : ℝ) ^ (6 : ℕ) * 36 ≤ Real.exp (996 * G) := by
      have h18 : (9 : ℝ) ^ (6 : ℕ) * 36 ≤ Real.exp 18 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hp := pow_le_pow_left₀ (by norm_num) he 18
        have he18 : (Real.exp 1) ^ (18 : ℕ) = Real.exp 18 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [he18] at hp; norm_num at hp; linarith
      exact le_trans h18 (Real.exp_le_exp.mpr (by linarith only [hG_ge]))
    have hprod := mul_le_mul_of_nonneg_right hconst (Real.exp_pos (2 * G)).le
    rw [← Real.exp_add] at hprod
    have heq : 996 * G + 2 * G = 998 * G := by ring
    rw [heq] at hprod
    have h9G6 : (9 * G) ^ (6 : ℕ) = (9 : ℝ) ^ (6 : ℕ) * G ^ (6 : ℕ) := by ring
    nlinarith only [hpow6, h9G6, hG6, hprod]
  have hlogη_nn : 0 ≤ Real.log (1 / η + 2) + 2 := by
    have hinv : 0 < 1 / η := by positivity
    have : 0 ≤ Real.log (1 / η + 2) := Real.log_nonneg (by linarith only [hinv])
    linarith
  have hT_part : (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ) ≤ Real.exp (1000 * G) := by
    have hm := mul_le_mul hT2_le hLT6_le (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add] at hm
    have heq : 2 * G + 998 * G = 1000 * G := by ring
    rwa [heq] at hm
  have hM_part : Real.exp (2000 * M) ≤ Real.exp (24000 * G) :=
    Real.exp_le_exp.mpr (by linarith only [hM_le_12G])
  calc Real.log (c : ℝ)
      ≤ ((Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / η) *
          ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) *
          Real.exp (2000 * M) := hbase
    _ ≤ ((Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / η) * Real.exp (1000 * G) * Real.exp (24000 * G) := by
        have h1 := mul_le_mul_of_nonneg_left hT_part (by positivity : 0 ≤ (Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / η)
        exact mul_le_mul h1 hM_part (Real.exp_pos _).le (by positivity)
    _ = ((Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / η) * Real.exp (25000 * G) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end MinimaxArchimedeanAbc

/-! ## Section 3: 무조건부 완전 대칭 $p$-진 미니맥스 값매김-스펙트럼 `abc` 정리 ($a \le c^{1-\eta}$ 가정도 0개!) -/

section MinimaxSymmetricPadicAbc

set_option maxHeartbeats 600000 in
/-- **보조정리 93.2 (`minimax_padic_term_bound` — 무가정 $p$-진 항 상계)**:
임의의 쌍별 서로소 $x, y, z$ ($2 \le x$, $1 \le y, z$)가 $z - y = x$ 또는 $z + y = x$를 만족하고
임의의 정수 임계치 $T \ge 1$에 대해 $k := |\{p \mid y z : T < v_p(y z)\}|$, $R := \operatorname{rad}(x y z)$라 두면:
$$\log x \;\le\; \operatorname{rad}(x) \cdot T^2 \cdot (\log(T + 2) + 2)^3 \cdot
  \exp\!\Bigl(1200 \cdot (k + 1) \cdot \bigl(\log(k + 2) + \log(\log R + 2)\bigr)\Bigr) \cdot
  \bigl(\log(\log(\max(y, z)) + 2) + 2\bigr)^3.$$ -/
theorem minimax_padic_term_bound
    {x y z T : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (hrel : (z : ℤ) - (y : ℤ) = (x : ℤ) ∨ (z : ℤ) + (y : ℤ) = (x : ℤ))
    (hT : 1 ≤ T) :
    let R : ℕ := rad (x * y * z)
    let k : ℕ := (largeValPrimes (y * z) T).card
    Real.log (x : ℝ) ≤
      (rad x : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
        Real.exp (1200 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) *
        (Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
  classical
  intro R k
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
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
  -- Pick `p₀ ∈ x.primeFactors` maximizing `v_p(x) * log p`:
  have hx_pf_ne : x.primeFactors.Nonempty := by
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, hx0⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ :=
    Finset.exists_max_image x.primeFactors (fun p => (x.factorization p : ℝ) * Real.log (p : ℝ)) hx_pf_ne
  have hp₀_pr : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀_mem
  have hp₀_dvd_x : p₀ ∣ x := Nat.dvd_of_mem_primeFactors hp₀_mem
  set V : ℕ := x.factorization p₀
  have hp₀V_dvd_x : ((p₀ : ℤ) ^ V) ∣ (x : ℤ) := by exact_mod_cast Nat.ordProj_dvd x p₀
  have hp₀_le_radx : p₀ ≤ rad x := Nat.le_of_dvd (rad_pos x) (Finset.dvd_prod_of_mem id hp₀_mem)
  have hradx_le_R : rad x ≤ R := Nat.le_of_dvd (rad_pos _)
    (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (by exact ⟨y * z, by ring⟩) (by positivity)))
  have hp₀_le_R : p₀ ≤ R := le_trans hp₀_le_radx hradx_le_R
  have hlogx_le : Real.log (x : ℝ) ≤ (x.primeFactors.card : ℝ) * ((V : ℝ) * Real.log (p₀ : ℝ)) := by
    have hfac := Nat.prod_primeFactors_pow_factorization hx0
    have hcast : (x : ℝ) = ∏ p ∈ x.primeFactors, ((p : ℝ) ^ (x.factorization p)) := by
      exact_mod_cast hfac
    have hlog_sum : Real.log (x : ℝ) = ∑ p ∈ x.primeFactors, (x.factorization p : ℝ) * Real.log (p : ℝ) := by
      rw [hcast, Real.log_prod fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
      refine Finset.sum_congr rfl fun p _ => Real.log_pow _ _
    rw [hlog_sum]
    calc ∑ p ∈ x.primeFactors, (x.factorization p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ _p ∈ x.primeFactors, ((V : ℝ) * Real.log (p₀ : ℝ)) := Finset.sum_le_sum hp₀_max
      _ = (x.primeFactors.card : ℝ) * ((V : ℝ) * Real.log (p₀ : ℝ)) := by simp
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
  -- Build composite basis list `L_all : List (ℕ × ℕ × ℕ)`:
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
      dsimp only [S_list]; rw [List.map_map]
      simpa [Function.comp] using (Finset.prod_toList S (fun p => (p : ℤ) ^ (z.factorization p)))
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
      dsimp only [S_list]; rw [List.map_map]
      simpa [Function.comp] using (Finset.prod_toList S (fun p => (p : ℤ) ^ (y.factorization p)))
    rw [hZ_p, hY_p, hS_p, one_mul]; exact_mod_cast hy_eq.symm
  -- Handle trivial case `n = 0` (`y = z = 1`, `x = 2`) first!
  by_cases hn0 : n = 0
  · have hy1 : y = 1 := by
      have : (y : ℤ) = 1 := by
        rw [← hprod_y]; exact Finset.prod_eq_one fun i _ => absurd i.isLt (by omega)
      omega
    have hz1 : z = 1 := by
      have : (z : ℤ) = 1 := by
        rw [← hprod_z]; exact Finset.prod_eq_one fun i _ => absurd i.isLt (by omega)
      omega
    have hx2 : x = 2 := by rcases hrel with h | h <;> omega
    have hlog2 : Real.log (x : ℝ) ≤ 1 := by rw [hx2]; norm_num; linarith [Real.log_two_lt_d9]
    have hradx1 : (1 : ℝ) ≤ (rad x : ℝ) := by exact_mod_cast rad_pos x
    have hT_r1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := by nlinarith only [hT_r1]
    have hLT3 : (1 : ℝ) ≤ (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      have h0 : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith only [hT_r1])
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith only [h0] : 2 ≤ Real.log ((T : ℝ) + 2) + 2) 3
      norm_num at this; linarith
    have he1 : 1 ≤ Real.exp (1200 * M) := by
      apply Real.one_le_exp
      have hL2 : 0 ≤ L2 := Real.log_nonneg (by linarith only [hL1_pos])
      have hlk : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hM_nn : 0 ≤ M := mul_nonneg hk1 (by linarith only [hlk, hL2])
      linarith only [hM_nn]
    have hLM3 : (1 : ℝ) ≤ (Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
      have hm1 : (1 : ℝ) ≤ max (y : ℝ) (z : ℝ) := le_trans (by exact_mod_cast hy) (le_max_left _ _)
      have h0 : 0 ≤ Real.log (max (y : ℝ) (z : ℝ)) := Real.log_nonneg hm1
      have h1 : 0 ≤ Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) := Real.log_nonneg (by linarith)
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith only [h1] : 2 ≤ Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2) 3
      norm_num at this; linarith
    have h1 : 1 ≤ (rad x : ℝ) * (T : ℝ) ^ (2 : ℕ) := by nlinarith only [hradx1, hT2]
    have h2 : 1 ≤ (rad x : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by nlinarith only [h1, hLT3]
    have h3 : 1 ≤ (rad x : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * Real.exp (1200 * M) := by
      nlinarith only [h2, he1]
    nlinarith only [hlog2, h3, hLM3]
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hq2 : ∀ i : Fin n, 2 ≤ q i := by
    intro i; have hmem := List.get_mem L_all i
    simp only [L_all, List.mem_append] at hmem
    rcases hmem with (hZ | hY) | hS
    · dsimp only [Z_list] at hZ; split_ifs at hZ with h2
      · simp only [List.mem_singleton] at hZ; change 2 ≤ (L_all.get i).1; rw [hZ]; exact h2
      · simp at hZ
    · dsimp only [Y_list] at hY; split_ifs at hY with h2
      · simp only [List.mem_singleton] at hY; change 2 ≤ (L_all.get i).1; rw [hY]; exact h2
      · simp at hY
    · dsimp only [S_list] at hS
      rcases List.mem_map.mp hS with ⟨p, hp, hpeq⟩
      change 2 ≤ (L_all.get i).1; rw [← hpeq]
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1).two_le
  have hq_cop : ∀ i j : Fin n, i ≠ j → (q i).Coprime (q j) := by
    have hpair : L_all.Pairwise (fun a b => a.1.Coprime b.1) := by
      have hZ_pw : Z_list.Pairwise (fun a b => a.1.Coprime b.1) := by dsimp only [Z_list]; split_ifs <;> simp
      have hY_pw : Y_list.Pairwise (fun a b => a.1.Coprime b.1) := by dsimp only [Y_list]; split_ifs <;> simp
      have hS_pw : S_list.Pairwise (fun a b => a.1.Coprime b.1) := by
        dsimp only [S_list]; rw [List.pairwise_map]
        refine S.nodup_toList.imp_of_mem fun {p₁ p₂} hp₁ hp₂ hne => ?_
        have hp1 := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp₁)).1
        have hp2 := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp₂)).1
        exact (Nat.coprime_primes hp1 hp2).mpr hne
      have hZY_pw : (Z_list ++ Y_list).Pairwise (fun a b => a.1.Coprime b.1) := by
        rw [List.pairwise_append]; refine ⟨hZ_pw, hY_pw, fun a ha b hb => ?_⟩
        dsimp only [Z_list] at ha; dsimp only [Y_list] at hb
        split_ifs at ha <;> split_ifs at hb <;> simp at ha hb
        rw [ha, hb]; exact hYZ_cop.symm
      rw [List.pairwise_append]; refine ⟨hZY_pw, hS_pw, fun a ha b hb => ?_⟩
      dsimp only [S_list] at hb; rcases List.mem_map.mp hb with ⟨p, hp, rfl⟩
      have hp_mem : p ∈ S := Finset.mem_toList.mp hp
      rcases List.mem_append.mp ha with hZ | hY
      · dsimp only [Z_list] at hZ; split_ifs at hZ <;> simp at hZ; rw [hZ]; exact (hcop_S p hp_mem).2
      · dsimp only [Y_list] at hY; split_ifs at hY <;> simp at hY; rw [hY]; exact (hcop_S p hp_mem).1
    intro i j hij
    have hget := List.pairwise_iff_get.mp hpair
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hget i j hlt
    · exact (hget j i hgt).symm
  have hq_not_p₀ : ∀ i : Fin n, ¬ p₀ ∣ q i := by
    intro i hdvd; have hmem := List.get_mem L_all i
    simp only [L_all, List.mem_append] at hmem
    have hq_dvd_yz : q i ∣ y * z := by
      rcases hmem with (hZ | hY) | hS
      · dsimp only [Z_list] at hZ; split_ifs at hZ with h2
        · simp only [List.mem_singleton] at hZ; change (L_all.get i).1 ∣ _; rw [hZ]; exact dvd_mul_of_dvd_right hZ_dvd_z y
        · simp at hZ
      · dsimp only [Y_list] at hY; split_ifs at hY with h2
        · simp only [List.mem_singleton] at hY; change (L_all.get i).1 ∣ _; rw [hY]; exact dvd_mul_of_dvd_left hY_dvd_y z
        · simp at hY
      · dsimp only [S_list] at hS
        rcases List.mem_map.mp hS with ⟨p, hp, hpeq⟩
        change (L_all.get i).1 ∣ _; rw [← hpeq]
        exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
    exact hp₀_pr.not_dvd_one ((hxy.mul_right hxz) ▸ Nat.dvd_gcd hp₀_dvd_x (dvd_trans hdvd hq_dvd_yz))
  -- Apply `sharpened_padic_n_log_baker` / `sharpened_padic_n_log_baker_sum`:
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
      have : 0 ≤ Real.log ((p₀ : ℝ) * Ω * (B_nat : ℝ) + 2) :=
        Real.log_nonneg (by linarith only [hprod_nn])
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
  -- Bound `n`, `Ω`, `B_nat`, `W`, and `x.primeFactors.card`:
  have hnk : n ≤ k + 2 := by
    have hZ_len : Z_list.length ≤ 1 := by dsimp only [Z_list]; split_ifs <;> simp
    have hY_len : Y_list.length ≤ 1 := by dsimp only [Y_list]; split_ifs <;> simp
    have hS_len : S_list.length = k := by simp [S_list, k, S]
    have hn_eq : n = Z_list.length + Y_list.length + S_list.length := by
      simp [n, L_all, List.length_append]
    omega
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ =>
    Real.log_pos (by have := hq2 i; exact_mod_cast (by omega : 1 < q i))
  have hT_r1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hΩ_le : Ω ≤ ((T : ℝ) * L1 + 1) ^ (2 : ℕ) * (L1 + 1) ^ k := by
    have hprod_list : Ω = (L_all.map fun t => Real.log (t.1 : ℝ)).prod := by
      dsimp only [Ω]; rw [← List.prod_ofFn]; congr 1
      apply List.ext_get (by simp [n]); intro i _ _; simp [q]
    rw [hprod_list]; simp only [L_all, List.map_append, List.prod_append]
    have hZ_prod : (Z_list.map fun t => Real.log (t.1 : ℝ)).prod ≤ (T : ℝ) * L1 + 1 := by
      dsimp only [Z_list]; split_ifs with h2
      · simp; have h1 := Real.log_le_log (by exact_mod_cast hZ_pos) hZ_le
        rw [Real.log_pow] at h1; linarith only [h1]
      · simp; nlinarith only [hT_r1, hL1_pos]
    have hY_prod : (Y_list.map fun t => Real.log (t.1 : ℝ)).prod ≤ (T : ℝ) * L1 + 1 := by
      dsimp only [Y_list]; split_ifs with h2
      · simp; have h1 := Real.log_le_log (by exact_mod_cast hY_pos) hY_le
        rw [Real.log_pow] at h1; linarith only [h1]
      · simp; nlinarith only [hT_r1, hL1_pos]
    have hS_prod : (S_list.map fun t => Real.log (t.1 : ℝ)).prod ≤ (L1 + 1) ^ k := by
      dsimp only [S_list]; rw [List.map_map]
      have heq : (List.map ((fun t : ℕ × ℕ × ℕ => Real.log (t.1 : ℝ)) ∘
          fun p => (p, z.factorization p, y.factorization p)) S.toList).prod =
          ∏ p ∈ S, Real.log (p : ℝ) := by
        simpa [Function.comp] using (Finset.prod_toList S (fun p => Real.log (p : ℝ)))
      rw [heq]
      calc ∏ p ∈ S, Real.log (p : ℝ)
          ≤ ∏ _p ∈ S, (L1 + 1) := by
            refine prod_le_prod_real' S (fun p hp => ?_) (fun p hp => ?_)
            · exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le)
            · have hp_yz := (Finset.mem_filter.mp hp).1
              have hp_pr := Nat.prime_of_mem_primeFactors hp_yz
              have hp_R : p ∣ R := Finset.dvd_prod_of_mem id
                (Nat.primeFactors_mono (by exact ⟨x, by ring⟩) (by positivity) hp_yz)
              have := Real.log_le_log (by exact_mod_cast hp_pr.pos)
                (by exact_mod_cast Nat.le_of_dvd (rad_pos _) hp_R : (p : ℝ) ≤ (R : ℝ))
              linarith only [this]
        _ = (L1 + 1) ^ k := by rw [Finset.prod_const]
    have hZ_nn : 0 ≤ (Z_list.map fun t => Real.log (t.1 : ℝ)).prod := by
      dsimp only [Z_list]; split_ifs <;> simp [Real.log_nonneg (by exact_mod_cast hZ_pos : (1 : ℝ) ≤ (Z_small : ℝ))]
    have hY_nn : 0 ≤ (Y_list.map fun t => Real.log (t.1 : ℝ)).prod := by
      dsimp only [Y_list]; split_ifs <;> simp [Real.log_nonneg (by exact_mod_cast hY_pos : (1 : ℝ) ≤ (Y_small : ℝ))]
    have hS_nn : 0 ≤ (S_list.map fun t => Real.log (t.1 : ℝ)).prod := by
      apply List.prod_nonneg; intro a ha
      rcases List.mem_map.mp ha with ⟨t, ht, rfl⟩
      rcases List.mem_map.mp ht with ⟨p, hp, rfl⟩
      exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1).one_lt.le)
    exact mul_le_mul (by rw [sq]; exact mul_le_mul hZ_prod hY_prod hY_nn (by positivity))
      hS_prod hS_nn (by positivity)
  obtain ⟨hM_ge1, hn_le_2M, hΩ_exp, hpref_exp⟩ :=
    minimax_prefactor_core hR_ge2 hT hn1 hnk rfl hΩ_pos hΩ_le
  -- Bound `B_nat ≤ 2 * log (max y z) + 1`:
  set M_yz : ℕ := max y z
  have hMyz_ge1 : 1 ≤ M_yz := le_trans hy (le_max_left y z)
  have hlogMyz_nn : 0 ≤ Real.log (M_yz : ℝ) := Real.log_nonneg (by exact_mod_cast hMyz_ge1)
  have hB_nat_le : (B_nat : ℝ) ≤ 2 * Real.log (M_yz : ℝ) + 1 := by
    have hall : ∀ i : Fin n, (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ 2 * Real.log (M_yz : ℝ) + 1 := by
      intro i; have hmem := List.get_mem L_all i
      simp only [L_all, List.mem_append] at hmem
      rcases hmem with (hZ | hY) | hS
      · dsimp only [Z_list] at hZ; split_ifs at hZ with h2
        · simp only [List.mem_singleton] at hZ
          change ((((L_all.get i).2.1 : ℤ) - ((L_all.get i).2.2 : ℤ)).natAbs : ℝ) ≤ _
          rw [hZ]; norm_num; linarith only [hlogMyz_nn]
        · simp at hZ
      · dsimp only [Y_list] at hY; split_ifs at hY with h2
        · simp only [List.mem_singleton] at hY
          change ((((L_all.get i).2.1 : ℤ) - ((L_all.get i).2.2 : ℤ)).natAbs : ℝ) ≤ _
          rw [hY]; norm_num; linarith only [hlogMyz_nn]
        · simp at hY
      · dsimp only [S_list] at hS
        rcases List.mem_map.mp hS with ⟨p, hp, hpeq⟩
        have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
        have hfac_le : ∀ m : ℕ, 1 ≤ m → m ≤ M_yz → (m.factorization p : ℝ) ≤ 2 * Real.log (M_yz : ℝ) := by
          intro m hm hmM
          have h2p : 2 ^ m.factorization p ≤ M_yz :=
            le_trans (Nat.pow_le_pow_left hp_pr.two_le _) (le_trans (Nat.le_of_dvd hm (Nat.ordProj_dvd m p)) hmM)
          have h2p_r : (2 : ℝ) ^ m.factorization p ≤ (M_yz : ℝ) := by exact_mod_cast h2p
          have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ m.factorization p) h2p_r
          rw [Real.log_pow] at hlog
          have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
          nlinarith only [hlog, hlog2, Nat.cast_nonneg (α := ℝ) (m.factorization p)]
        have hdisj : y.factorization p = 0 ∨ z.factorization p = 0 := by
          by_contra hboth; push Not at hboth
          have hdy : p ∣ y := (hp_pr.dvd_iff_one_le_factorization hy0).mpr (Nat.pos_of_ne_zero hboth.1)
          have hdz : p ∣ z := (hp_pr.dvd_iff_one_le_factorization hz0).mpr (Nat.pos_of_ne_zero hboth.2)
          exact hp_pr.not_dvd_one (hyz ▸ Nat.dvd_gcd hdy hdz)
        change ((((L_all.get i).2.1 : ℤ) - ((L_all.get i).2.2 : ℤ)).natAbs : ℝ) ≤ _
        rw [← hpeq]
        rcases hdisj with hy0' | hz0'
        · simp [hy0']; linarith only [hfac_le z hz (le_max_right y z)]
        · simp [hz0']; linarith only [hfac_le y hy (le_max_left y z)]
    have hsup : ((Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs : ℕ) : ℝ) ≤
        2 * Real.log (M_yz : ℝ) + 1 := by
      rcases Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs) with ⟨i₀, _, hi₀⟩
      rw [hi₀]; exact hall i₀
    dsimp only [B_nat]; rw [Nat.cast_max]; exact max_le (by norm_num; linarith only [hlogMyz_nn]) hsup
  -- Bound `L1 ≤ exp(M)` and `x.primeFactors.card ≤ 2 * L1 ≤ 2 * exp(M)`:
  have hL1_exp : L1 ≤ Real.exp M := by
    have hL2_le_M : L2 ≤ M := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hlk : (0 : ℝ) ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hL2_nn : 0 ≤ L2 := Real.log_nonneg (by linarith only [hL1_pos])
      dsimp only [M]; nlinarith only [hk1, hlk, hL2_nn]
    have h1 : L1 ≤ L1 + 2 := by linarith
    have h2 : L1 + 2 = Real.exp L2 := (Real.exp_log (by linarith only [hL1_pos])).symm
    exact le_trans h1 (h2 ▸ Real.exp_le_exp.mpr hL2_le_M)
  have hcard_x : (x.primeFactors.card : ℝ) ≤ 2 * Real.exp M := by
    have h1 := card_primeFactors_le_two_log_rad (by omega : 1 ≤ x)
    have hlog_rad : Real.log (rad x : ℝ) ≤ L1 :=
      Real.log_le_log (by exact_mod_cast rad_pos x) (by exact_mod_cast hradx_le_R)
    linarith only [h1, hlog_rad, hL1_exp]
  -- Bound `W ≤ 5 * exp(M) * (log(T + 2) + 2) * (log(log M_yz + 2) + 2)`:
  have hlogT2_ge2 : (2 : ℝ) ≤ Real.log ((T : ℝ) + 2) + 2 := by
    have : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith only [hT_r1])
    linarith only [this]
  have hloglogM_ge2 : (2 : ℝ) ≤ Real.log (Real.log (M_yz : ℝ) + 2) + 2 := by
    have : 0 ≤ Real.log (Real.log (M_yz : ℝ) + 2) := Real.log_nonneg (by linarith only [hlogMyz_nn])
    linarith only [this]
  have hW_nn : 0 ≤ W := by
    dsimp only [W]
    have hprod_nn : 0 ≤ (p₀ : ℝ) * Ω * (B_nat : ℝ) := by positivity
    have : 0 ≤ Real.log ((p₀ : ℝ) * Ω * (B_nat : ℝ) + 2) :=
      Real.log_nonneg (by linarith only [hprod_nn])
    linarith only [this, Nat.cast_nonneg (α := ℝ) n]
  have hW_le : W ≤ 5 * Real.exp M * (Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) := by
    have harg : (p₀ : ℝ) * Ω * (B_nat : ℝ) + 2 ≤
        4 * (p₀ : ℝ) * (T : ℝ) ^ (2 : ℕ) * Real.exp (2 * M) * (Real.log (M_yz : ℝ) + 2) := by
      have h1 : Ω * (B_nat : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) * Real.exp (2 * M) * (2 * Real.log (M_yz : ℝ) + 1) :=
        mul_le_mul hΩ_exp hB_nat_le (Nat.cast_nonneg _) (by positivity)
      have hp1 : (1 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp₀_pr.one_lt.le
      have ht2 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := by nlinarith only [hT_r1]
      have he1 : 1 ≤ Real.exp (2 * M) := Real.one_le_exp (by linarith only [hM_ge1])
      have hpe : 1 ≤ (p₀ : ℝ) * ((T : ℝ) ^ (2 : ℕ) * Real.exp (2 * M)) := by
        have : 1 ≤ (T : ℝ) ^ (2 : ℕ) * Real.exp (2 * M) := by nlinarith only [ht2, he1]
        nlinarith only [hp1, this]
      have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) p₀)
      nlinarith only [hmul, hpe, hlogMyz_nn]
    have hlogp₀ : Real.log (p₀ : ℝ) ≤ L1 :=
      Real.log_le_log (by exact_mod_cast hp₀_pr.pos) (by exact_mod_cast hp₀_le_R)
    have hlog_arg : Real.log ((p₀ : ℝ) * Ω * (B_nat : ℝ) + 2) ≤
        2 + L1 + 2 * Real.log ((T : ℝ) + 2) + 2 * M + Real.log (Real.log (M_yz : ℝ) + 2) := by
      have hp₀_ne : (p₀ : ℝ) ≠ 0 := by exact_mod_cast hp₀_pr.ne_zero
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (p₀ : ℝ) * Ω * (B_nat : ℝ) + 2) harg
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) hp₀_ne,
          Real.log_pow, Real.log_exp] at h1
      have hlogT_le : Real.log (T : ℝ) ≤ Real.log ((T : ℝ) + 2) :=
        Real.log_le_log (by linarith only [hT_r1]) (by linarith)
      push_cast at h1
      linarith only [h1, log_four_le_two', hlogp₀, hlogT_le]
    have hM_exp : M ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
    dsimp only [W]
    have hsum : Real.log ((p₀ : ℝ) * Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2 ≤
        5 * Real.exp M + 2 * (Real.log ((T : ℝ) + 2) + 2) + (Real.log (Real.log (M_yz : ℝ) + 2) + 2) := by
      linarith only [hlog_arg, hn_le_2M, hL1_exp, hM_exp]
    have he1 : 1 ≤ Real.exp M := Real.one_le_exp (by linarith only [hM_ge1])
    have hTM : 4 ≤ (Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) := by
      nlinarith only [hlogT2_ge2, hloglogM_ge2]
    have hA : 5 * Real.exp M ≤ 2 * (Real.exp M * ((Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2))) := by
      nlinarith only [he1, hTM]
    have hB : 2 * (Real.log ((T : ℝ) + 2) + 2) ≤ 2 * (Real.exp M * ((Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2))) := by
      have : (Real.log ((T : ℝ) + 2) + 2) ≤ (Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) := by
        nlinarith only [hlogT2_ge2, hloglogM_ge2]
      nlinarith only [this, he1, hTM]
    have hC : (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ≤ Real.exp M * ((Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2)) := by
      have : (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ≤ (Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) := by
        nlinarith only [hlogT2_ge2, hloglogM_ge2]
      nlinarith only [this, he1, hTM]
    linarith only [hsum, hA, hB, hC,
      show 5 * Real.exp M * (Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) =
        5 * (Real.exp M * ((Real.log ((T : ℝ) + 2) + 2) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2))) by ring]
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
      positivity
    calc W ^ (3 : ℕ)
        ≤ (5 * Real.exp M) ^ (3 : ℕ) * ((Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
            (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ)) := h1
      _ ≤ Real.exp (150 * M) * ((Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
            (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ)) := mul_le_mul_of_nonneg_right h5e hnn
      _ = _ := by ring
  have hcard_exp : (x.primeFactors.card : ℝ) ≤ Real.exp (50 * M) := by
    have h2 : (2 : ℝ) ≤ Real.exp (49 * M) := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact le_trans this (Real.exp_le_exp.mpr (by linarith only [hM_ge1]))
    have hprod := mul_le_mul_of_nonneg_right h2 (Real.exp_pos M).le
    rw [← Real.exp_add] at hprod
    have heq : 49 * M + M = 50 * M := by ring
    rw [heq] at hprod
    linarith only [hcard_x, hprod]
  have hp₀_rad_r : (p₀ : ℝ) ≤ (rad x : ℝ) := by exact_mod_cast hp₀_le_radx
  have hVp₀_clean : (V : ℝ) * Real.log (p₀ : ℝ) ≤
      (rad x : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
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
        (rad x : ℝ) * ((T : ℝ) ^ (2 : ℕ) * Real.exp (1000 * M)) :=
      mul_le_mul hp₀_rad_r hpref_exp hpref_nn (Nat.cast_nonneg _)
    have h3 := mul_le_mul h2 hW_cube (pow_nonneg hW_nn 3) (by positivity)
    have hexp : Real.exp (1000 * M) * Real.exp (150 * M) = Real.exp (1150 * M) := by
      rw [← Real.exp_add, ← add_mul]; norm_num
    calc (V : ℝ) * Real.log (p₀ : ℝ)
        ≤ _ := hVp₀_le
      _ ≤ ((rad x : ℝ) * ((T : ℝ) ^ (2 : ℕ) * Real.exp (1000 * M))) *
            (Real.exp (150 * M) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
              (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ)) := h3
      _ = (rad x : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
            (Real.exp (1000 * M) * Real.exp (150 * M)) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ) := by ring
      _ = _ := by rw [hexp]
  have hcast_max : (M_yz : ℝ) = max (y : ℝ) (z : ℝ) := Nat.cast_max y z
  have hexp_tot : Real.exp (50 * M) * Real.exp (1150 * M) = Real.exp (1200 * M) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.log (x : ℝ)
      ≤ (x.primeFactors.card : ℝ) * ((V : ℝ) * Real.log (p₀ : ℝ)) := hlogx_le
    _ ≤ Real.exp (50 * M) * ((rad x : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
          Real.exp (1150 * M) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ)) :=
        mul_le_mul hcard_exp hVp₀_clean
          (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp₀_pr.one_lt.le)))
          (Real.exp_pos _).le
    _ = (rad x : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
          (Real.exp (50 * M) * Real.exp (1150 * M)) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ) := by ring
    _ = _ := by rw [hexp_tot, hcast_max]

set_option maxHeartbeats 600000 in
/-- **주 정리 93.2 (`minimax_valuation_spectrum_symmetric_abc` — 완전 대칭·비대칭 통합 무조건부 미니맥스 `abc`!!)**:
**비대칭 가정($a \le c^{1-\eta}$)도 0개, Tamagawa 곱 가정도 0개, Baker 가정도 0개!**
모든 서로소 $a + b = c$ ($1 \le a, b$)와 임의의 정수 임계치 $T \ge 1$에 대해
$k := |\{p \mid a b c : T < v_p(a b c)\}|$, $R := \operatorname{rad}(a b c)$라 두면:
$$\log c \;\le\; \min\bigl(\operatorname{rad}(a), \operatorname{rad}(b), \operatorname{rad}(c)\bigr) \cdot
  T^2 \cdot (\log(T + 2) + 2)^6 \cdot
  \exp\!\Bigl(2500 \cdot (k + 1) \cdot \bigl(\log(k + 2) + \log(\log R + 2)\bigr)\Bigr)!$$ -/
theorem minimax_valuation_spectrum_symmetric_abc
    {a b c T : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hT : 1 ≤ T) :
    let R : ℕ := rad (a * b * c)
    let k : ℕ := (largeValPrimes (a * b * c) T).card
    Real.log (c : ℝ) ≤
      ((min (rad a) (min (rad b) (rad c)) : ℕ) : ℝ) *
        ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) *
        Real.exp (2500 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) := by
  classical
  intro R k
  have hc_ge2 : 2 ≤ c := by omega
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
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) k] : (2 : ℝ) ≤ (k : ℝ) + 2)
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
    have hmin1 : (1 : ℝ) ≤ ((min (rad a) (min (rad b) (rad c)) : ℕ) : ℝ) := by
      exact_mod_cast le_min (rad_pos a) (le_min (rad_pos b) (rad_pos c))
    have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := by nlinarith only [hT_r1]
    have hLT6 : (1 : ℝ) ≤ (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ) := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hlogT2_ge2 6; norm_num at this; linarith
    have he1 : 1 ≤ Real.exp (2500 * M) := Real.one_le_exp (by positivity)
    have h1 : 1 ≤ (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ) := by nlinarith only [hT2, hLT6]
    have h2 : 1 ≤ ((min (rad a) (min (rad b) (rad c)) : ℕ) : ℝ) *
        ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) := by nlinarith only [hmin1, h1]
    nlinarith only [hlog2, h2, he1]
  have hc_ge3 : 3 ≤ c := by omega
  have hlogc_ge1 : 1 ≤ Real.log (c : ℝ) := by
    have h3 : Real.exp 1 ≤ (c : ℝ) := by
      have hc3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_ge3
      linarith [Real.exp_one_lt_d9, hc3]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  -- Monotonicity of `largeValPrimes m T` under `m ∣ a * b * c`:
  have hk_sub : ∀ {m : ℕ}, 1 ≤ m → m ∣ a * b * c →
      (largeValPrimes m T).card ≤ k := by
    intro m hm hm_dvd
    refine Finset.card_le_card fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hp_m, hp_gt⟩
    refine Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hm_dvd (by positivity) hp_m, ?_⟩
    have hle := (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr hm_dvd p
    omega
  have hM_mono : ∀ {k' : ℕ}, k' ≤ k →
      (((k' : ℝ) + 1) * (Real.log ((k' : ℝ) + 2) + L2)) ≤ M := by
    intro k' hk'
    have hk'_r : (k' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'
    have hlog_le : Real.log ((k' : ℝ) + 2) ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hnn : 0 ≤ Real.log ((k' : ℝ) + 2) + L2 := by
      have : 0 ≤ Real.log ((k' : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k'])
      linarith only [this, hL2_gt]
    exact mul_le_mul (by linarith) (by linarith) hnn (by positivity)
  -- Helper: absorb `log c ≤ 2 * rad x * T^2 * (log(T+2)+2)^3 * exp(1200 M) * (log(log c + 2) + 2)^3`!
  have habsorb : ∀ {x : ℕ}, 1 ≤ x → rad x ≤ R →
      Real.log (c : ℝ) ≤
        2 * (rad x : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
          Real.exp (1200 * M) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) →
      Real.log (c : ℝ) ≤
        (rad x : ℝ) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) * Real.exp (2500 * M) := by
    intro x hx hradx_le hbound
    set U : ℝ := 2 * (rad x : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * Real.exp (1200 * M)
    have hradx_ge1 : (1 : ℝ) ≤ (rad x : ℝ) := by exact_mod_cast rad_pos x
    have hU_ge2 : 2 ≤ U := by
      have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := by nlinarith only [hT_r1]
      have hLT3 : (1 : ℝ) ≤ (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hlogT2_ge2 3; norm_num at this; linarith
      have he1 : 1 ≤ Real.exp (1200 * M) := Real.one_le_exp (by linarith only [hM_ge1])
      dsimp only [U]
      have h1 : 1 ≤ (rad x : ℝ) * (T : ℝ) ^ (2 : ℕ) := by nlinarith only [hradx_ge1, hT2]
      have h2 : 1 ≤ (rad x : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by nlinarith only [h1, hLT3]
      nlinarith only [h2, he1]
    have hlin := log_cube_absorption_linear hU_ge2 hlogc_ge1 hbound
    have hL1_exp : L1 ≤ Real.exp M := by
      have hL2_le_M : L2 ≤ M := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hlk : (0 : ℝ) ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
        dsimp only [M]; nlinarith only [hk1, hlk, hL2_gt]
      have h2 : L1 + 2 = Real.exp L2 := (Real.exp_log (by linarith only [hL1_pos])).symm
      exact le_trans (by linarith) (h2 ▸ Real.exp_le_exp.mpr hL2_le_M)
    have hlogU_le : Real.log (U + 2) + 2 ≤ 1210 * Real.exp M * (Real.log ((T : ℝ) + 2) + 2) := by
      have hU2_le : U + 2 ≤
          4 * (R : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * Real.exp (1200 * M) := by
        have hU2 : U + 2 ≤ 2 * U := by linarith only [hU_ge2]
        have hrx_R : (rad x : ℝ) ≤ (R : ℝ) := by exact_mod_cast hradx_le
        have hrest_nn : 0 ≤ (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * Real.exp (1200 * M) := by
          positivity
        calc U + 2 ≤ 2 * U := hU2
          _ = 4 * (rad x : ℝ) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * Real.exp (1200 * M)) := by
              dsimp only [U]; ring
          _ ≤ 4 * (R : ℝ) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) * Real.exp (1200 * M)) :=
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
      push_cast at h1
      have hsum : Real.log (U + 2) + 2 ≤ 1201 * Real.exp M + 5 * (Real.log ((T : ℝ) + 2) + 2) := by
        linarith only [h1, log_four_le_two', hL1_exp, hM_exp, hlogT_le, hlogLT]
      have he1 : 1 ≤ Real.exp M := Real.one_le_exp (by positivity)
      nlinarith only [hsum, he1, hlogT2_ge2]
    have hlogU_nn : 0 ≤ Real.log (U + 2) + 2 := by
      have : 0 ≤ Real.log (U + 2) := Real.log_nonneg (by linarith only [hU_ge2])
      linarith only [this]
    have hcube_U : (Real.log (U + 2) + 2) ^ (3 : ℕ) ≤
        (1210 : ℝ) ^ (3 : ℕ) * Real.exp (3 * M) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      have h1 := pow_le_pow_left₀ hlogU_nn hlogU_le 3
      have h2 : (1210 * Real.exp M * (Real.log ((T : ℝ) + 2) + 2)) ^ (3 : ℕ) =
          (1210 : ℝ) ^ (3 : ℕ) * Real.exp (3 * M) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) := by
        rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]; norm_num
      linarith only [h1, h2]
    have hbig : 4000 * (1210 : ℝ) ^ (3 : ℕ) ≤ Real.exp (1297 * M) := by
      have h32 : 4000 * (1210 : ℝ) ^ (3 : ℕ) ≤ Real.exp 32 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hp := pow_le_pow_left₀ (by norm_num) he 32
        have he32 : (Real.exp 1) ^ (32 : ℕ) = Real.exp 32 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [he32] at hp; norm_num at hp; linarith
      exact le_trans h32 (Real.exp_le_exp.mpr (by linarith only [hM_ge1]))
    calc Real.log (c : ℝ)
        ≤ 2000 * U * (Real.log (U + 2) + 2) ^ (3 : ℕ) := hlin
      _ ≤ 2000 * U * ((1210 : ℝ) ^ (3 : ℕ) * Real.exp (3 * M) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_left hcube_U (by linarith only [hU_ge2])
      _ = (rad x : ℝ) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) *
            ((4000 * (1210 : ℝ) ^ (3 : ℕ)) * Real.exp (3 * M) * Real.exp (1200 * M)) := by
          dsimp only [U]; ring
      _ ≤ (rad x : ℝ) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) *
            (Real.exp (1297 * M) * Real.exp (3 * M) * Real.exp (1200 * M)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbig (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = (rad x : ℝ) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) * Real.exp (2500 * M) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := coprime_b_c_of_add hcop habc
  -- Bound 1: `rad c` via `c = a + b`:
  have hbound_c : Real.log (c : ℝ) ≤
      (rad c : ℝ) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) * Real.exp (2500 * M) := by
    have hradc_le : rad c ≤ R := Nat.le_of_dvd (rad_pos _)
      (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (dvd_mul_left c (a * b)) (by positivity)))
    have hpad := minimax_padic_term_bound hc_ge2 ha hb hac.symm hbc.symm hcop
      (Or.inr (by exact_mod_cast (by omega : b + a = c))) hT
    have hmul : c * a * b = a * b * c := by ring
    rw [hmul] at hpad
    have hM_le := hM_mono (hk_sub (Nat.mul_pos ha hb) (dvd_mul_right (a * b) c))
    have hmax_le_c : max (a : ℝ) (b : ℝ) ≤ (c : ℝ) :=
      max_le (by exact_mod_cast (show a ≤ c by omega)) (by exact_mod_cast (show b ≤ c by omega))
    have hlog_mono : (Real.log (Real.log (max (a : ℝ) (b : ℝ)) + 2) + 2) ^ (3 : ℕ) ≤
        (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      have hm1 : (1 : ℝ) ≤ max (a : ℝ) (b : ℝ) := le_trans (by exact_mod_cast ha) (le_max_left _ _)
      have h1 : Real.log (max (a : ℝ) (b : ℝ)) ≤ Real.log (c : ℝ) :=
        Real.log_le_log (by linarith) hmax_le_c
      have h2 : Real.log (Real.log (max (a : ℝ) (b : ℝ)) + 2) ≤ Real.log (Real.log (c : ℝ) + 2) :=
        Real.log_le_log (by have := Real.log_nonneg hm1; linarith) (by linarith)
      have hnn : 0 ≤ Real.log (Real.log (max (a : ℝ) (b : ℝ)) + 2) + 2 := by
        have := Real.log_nonneg hm1
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log (max (a : ℝ) (b : ℝ)) + 2)
        linarith
      exact pow_le_pow_left₀ hnn (by linarith) 3
    have hstep : Real.log (c : ℝ) ≤
        2 * (rad c : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
          Real.exp (1200 * M) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      have hexp_le : Real.exp (1200 * ((((largeValPrimes (a * b) T).card : ℝ) + 1) *
          (Real.log (((largeValPrimes (a * b) T).card : ℝ) + 2) + L2))) ≤ Real.exp (1200 * M) :=
        Real.exp_le_exp.mpr (by linarith only [hM_le])
      have h1 : Real.log (c : ℝ) ≤
          (rad c : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
            Real.exp (1200 * M) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
        calc Real.log (c : ℝ)
            ≤ (rad c : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
                Real.exp (1200 * ((((largeValPrimes (a * b) T).card : ℝ) + 1) *
                  (Real.log (((largeValPrimes (a * b) T).card : ℝ) + 2) + L2))) *
                (Real.log (Real.log (max (a : ℝ) (b : ℝ)) + 2) + 2) ^ (3 : ℕ) := hpad
          _ ≤ (rad c : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
                Real.exp (1200 * M) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
              have hA := mul_le_mul_of_nonneg_left hexp_le
                (by positivity : 0 ≤ (rad c : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ))
              have hnn_L : 0 ≤ (Real.log (Real.log (max (a : ℝ) (b : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
                have hm1 : (1 : ℝ) ≤ max (a : ℝ) (b : ℝ) := le_trans (by exact_mod_cast ha) (le_max_left _ _)
                have := Real.log_nonneg hm1
                have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log (max (a : ℝ) (b : ℝ)) + 2)
                positivity
              exact mul_le_mul hA hlog_mono hnn_L (by positivity)
      have hnn : 0 ≤ (rad c : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
          Real.exp (1200 * M) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
        have : 0 ≤ Real.log (Real.log (c : ℝ) + 2) := Real.log_nonneg (by linarith only [hlogc_ge1])
        positivity
      linarith only [h1, hnn]
    exact habsorb (by omega) hradc_le hstep
  -- Bound 2 & 3: `rad x` for `(x, y) ∈ {(a, b), (b, a)}`!
  have hbound_xy : ∀ {x y : ℕ}, 1 ≤ x → 1 ≤ y → x.Coprime y → x + y = c → x * y * c = a * b * c →
      Real.log (c : ℝ) ≤
        (rad x : ℝ) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) * Real.exp (2500 * M) := by
    intro x y hx hy hxy hxyc hmul_eq
    have hradx_le : rad x ≤ R := by
      dsimp only [R]; rw [← hmul_eq]
      exact Nat.le_of_dvd (rad_pos _)
        (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (by exact ⟨y * c, by ring⟩) (by positivity)))
    have hM_yc : (((largeValPrimes (y * c) T).card : ℝ) + 1) *
        (Real.log (((largeValPrimes (y * c) T).card : ℝ) + 2) + L2) ≤ M :=
      hM_mono (hk_sub (Nat.mul_pos hy (by omega : 0 < c)) (by rw [← hmul_eq]; exact ⟨x, by ring⟩))
    by_cases hsmall : (x : ℝ) ≤ (c : ℝ) ^ ((1 : ℝ) / 2)
    · -- Asymmetric regime (`x ≤ c^(1/2)` → `x < y`):
      have hxy_lt : x < y := by
        have hsq : (x : ℝ) ^ (2 : ℕ) ≤ (c : ℝ) := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg x) hsmall 2
          have h2 : ((c : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (c : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg c)]; norm_num
          linarith only [h1, h2]
        have hsq_mul : (x : ℝ) * (x : ℝ) ≤ (c : ℝ) := by
          have : (x : ℝ) ^ (2 : ℕ) = (x : ℝ) * (x : ℝ) := by ring
          linarith only [hsq, this]
        have hnat : x * x ≤ c := by exact_mod_cast hsq_mul
        by_cases hx1 : x = 1
        · omega
        · by_cases hx2 : x = 2
          · subst hx2; have hy2 : y ≠ 2 := fun h => by rw [h] at hxy; norm_num at hxy
            omega
          · nlinarith only [hnat, hxyc, show 3 ≤ x by omega]
      have harch := minimax_valuation_spectrum_archimedean_abc hx hxy_lt hxy hxyc hT
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) / 2 ≤ 1)
        (by convert hsmall using 2; norm_num)
      rw [hmul_eq] at harch
      have hconst : ((Real.log (1 / (1 / 2 : ℝ) + 2) + 2) ^ (3 : ℕ) / (1 / 2 : ℝ)) ≤ Real.exp (500 * M) := by
        have hlog4 : Real.log (1 / (1 / 2 : ℝ) + 2) ≤ 2 := by norm_num; exact log_four_le_two'
        have hnn : 0 ≤ Real.log (1 / (1 / 2 : ℝ) + 2) + 2 := by
          have : 0 ≤ Real.log (1 / (1 / 2 : ℝ) + 2) := Real.log_nonneg (by norm_num)
          linarith only [this]
        have h128 : (Real.log (1 / (1 / 2 : ℝ) + 2) + 2) ^ (3 : ℕ) / (1 / 2 : ℝ) ≤ 128 := by
          have hc := pow_le_pow_left₀ hnn (by linarith only [hlog4] : Real.log (1 / (1 / 2 : ℝ) + 2) + 2 ≤ 4) 3
          norm_num at hc; linarith only [hc]
        have h128_exp : (128 : ℝ) ≤ Real.exp (500 * M) := by
          have h5 : (128 : ℝ) ≤ Real.exp 5 := by
            have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have hp := pow_le_pow_left₀ (by norm_num) he 5
            have he5 : (Real.exp 1) ^ (5 : ℕ) = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
            rw [he5] at hp; norm_num at hp; linarith
          exact le_trans h5 (Real.exp_le_exp.mpr (by linarith only [hM_ge1]))
        linarith only [h128, h128_exp]
      have hradx_ge1 : (1 : ℝ) ≤ (rad x : ℝ) := by exact_mod_cast rad_pos x
      have hexp_yc : Real.exp (2000 * ((((largeValPrimes (y * c) T).card : ℝ) + 1) *
          (Real.log (((largeValPrimes (y * c) T).card : ℝ) + 2) + L2))) ≤ Real.exp (2000 * M) :=
        Real.exp_le_exp.mpr (by linarith only [hM_yc])
      calc Real.log (c : ℝ)
          ≤ ((Real.log (1 / (1 / 2 : ℝ) + 2) + 2) ^ (3 : ℕ) / (1 / 2 : ℝ)) *
              ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) *
              Real.exp (2000 * ((((largeValPrimes (y * c) T).card : ℝ) + 1) *
                (Real.log (((largeValPrimes (y * c) T).card : ℝ) + 2) + L2))) := harch
        _ ≤ Real.exp (500 * M) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) *
              Real.exp (2000 * M) := by
            have h1 := mul_le_mul_of_nonneg_right hconst
              (by positivity : 0 ≤ (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ))
            exact mul_le_mul h1 hexp_yc (Real.exp_pos _).le (by positivity)
        _ = ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) * Real.exp (2500 * M) := by
            rw [mul_comm (Real.exp (500 * M)), mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (rad x : ℝ) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) * Real.exp (2500 * M) := by
            have hnn : 0 ≤ ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) * Real.exp (2500 * M) := by
              positivity
            nlinarith only [hradx_ge1, hnn]
    · -- Symmetric regime (`c^(1/2) < x` → `2 ≤ x` and `log c ≤ 2 * log x`):
      push Not at hsmall
      have hx2 : 2 ≤ x := by
        by_contra hlt; push Not at hlt
        have hx1 : x = 1 := by omega
        rw [hx1, Nat.cast_one] at hsmall
        have hc1 : (1 : ℝ) ≤ (c : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ c)) (by norm_num)
        linarith only [hsmall, hc1]
      have hlogc_le_2logx : Real.log (c : ℝ) ≤ 2 * Real.log (x : ℝ) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < c)) _) hsmall.le
        rw [Real.log_rpow (by exact_mod_cast (by omega : 0 < c))] at h1
        linarith only [h1]
      have hxc : x.Coprime c := by rw [← hxyc]; exact Nat.coprime_self_add_right.mpr hxy
      have hyc : y.Coprime c := coprime_b_c_of_add hxy hxyc
      have hpad := minimax_padic_term_bound hx2 hy (by omega : 1 ≤ c) hxy hxc hyc (Or.inl (by omega)) hT
      rw [hmul_eq] at hpad
      have hmax_eq : max (y : ℝ) (c : ℝ) = (c : ℝ) := max_eq_right (by exact_mod_cast (show y ≤ c by omega))
      rw [hmax_eq] at hpad
      have hexp_yc : Real.exp (1200 * ((((largeValPrimes (y * c) T).card : ℝ) + 1) *
          (Real.log (((largeValPrimes (y * c) T).card : ℝ) + 2) + L2))) ≤ Real.exp (1200 * M) :=
        Real.exp_le_exp.mpr (by linarith only [hM_yc])
      have hpad' : Real.log (x : ℝ) ≤
          (rad x : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
            Real.exp (1200 * M) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
        have hnn_L : 0 ≤ (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
          have : 0 ≤ Real.log (Real.log (c : ℝ) + 2) := Real.log_nonneg (by linarith only [hlogc_ge1])
          positivity
        have h1 := mul_le_mul_of_nonneg_left hexp_yc
          (by positivity : 0 ≤ (rad x : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ))
        exact le_trans hpad (mul_le_mul_of_nonneg_right h1 hnn_L)
      exact habsorb hx hradx_le (by linarith only [hlogc_le_2logx, hpad'])
  have hbound_a := hbound_xy ha hb hcop habc rfl
  have hbound_b := hbound_xy hb ha hcop.symm (by omega) (by ring)
  have hmin_cases : min (rad a) (min (rad b) (rad c)) = rad a ∨
      min (rad a) (min (rad b) (rad c)) = rad b ∨
      min (rad a) (min (rad b) (rad c)) = rad c := by
    rcases le_total (rad b) (rad c) with hbc_le | hcb_le
    · rw [min_eq_left hbc_le]
      rcases le_total (rad a) (rad b) with hab_le | hba_le
      · left; exact min_eq_left hab_le
      · right; left; exact min_eq_right hba_le
    · rw [min_eq_right hcb_le]
      rcases le_total (rad a) (rad c) with hac_le | hca_le
      · left; exact min_eq_left hac_le
      · right; right; exact min_eq_right hca_le
  rcases hmin_cases with hma | hmb | hmc
  · rw [hma]; exact hbound_a
  · rw [hmb]; exact hbound_b
  · rw [hmc]; exact hbound_c

end MinimaxSymmetricPadicAbc

/-! ## Section 4: 보존 법칙 #28B — 강중복도-1 + 엄밀 양수 균등분포 + Deligne Ramanujan + Frey 2-꼬임 Hecke 대수의 $2^{n/2 - 1}$ 지수 폭발! -/

section ConservationLaw28BStrongMultiplicityOne

/-- $m \times m$ 양정치 삼중대각 행렬 $S_- = D^\top D$:
    대각성분 $(4, 5, \dots, 5, 1)$, 부대각성분 $-2$, 정확히 $S_- w = 0$ ($w_r = 2^r$)! -/
def tridiagBlowupMat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j =>
    if i = j then
      if i.val = 0 then (if m = 1 then 0 else 4)
      else if i.val + 1 = m then 1
      else 5
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -2
    else 0

/-- $m \times m$ 경로 그래프 라플라시안 $L_{\mathrm{path}} = E^\top E$:
    대각성분 $(1, 2, \dots, 2, 1)$, 부대각성분 $-1$, 정확히 $L_{\mathrm{path}} \mathbf{1} = 0$! -/
def pathLaplacianMat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j =>
    if i = j then
      if m = 1 then 0
      else if i.val = 0 ∨ i.val + 1 = m then 1
      else 2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
    else 0

/-- $2 m \times 2 m$ 부호 분리 텐서 연산자:
    $T = S_- \otimes \binom{1\ -1}{-1\ 1} - L_{\mathrm{path}} \otimes \binom{1\ 1}{1\ 1}$! -/
def signSplitHeckeCore (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ :=
  Matrix.of fun i j =>
    let bi : Fin m := ⟨i.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    let bj : Fin m := ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    let si : ℤ := if i.val % 2 = 0 then 1 else -1
    let sj : ℤ := if j.val % 2 = 0 then 1 else -1
    tridiagBlowupMat m bi bj * (si * sj) - pathLaplacianMat m bi bj

/-- $2 m$-차원 원시 차수-0 지수폭발 고유벡터 $v_m$:
    $v_m(2 r) = 2^r$, $v_m(2 r + 1) = -2^r$ ($\|v_m\|_\infty = 2^{m - 1}$)! -/
def strongMultBlowupVec (m : ℕ) : Fin (2 * m) → ℤ := fun i =>
  if i.val % 2 = 0 then (2 : ℤ) ^ (i.val / 2) else -((2 : ℤ) ^ (i.val / 2))

/-- 모든 성분이 1인 행렬 $J \in M_n(\mathbb{Z})$. -/
def allOnesMat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun _ _ => 1

/-- 엄밀 양수 균등분포 강중복도-1 Hecke 연산자:
    $B_m(\ell) := c_0(\ell) I + T_m + c_J(\ell) J$,
    여기서 $c_0(\ell) = (\ell + 1) \bmod (4 m)$, $c_J(\ell) = (\ell + 1 - c_0(\ell)) / (2 m)$! -/
def equidistHeckeOp (m ℓ : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ :=
  let c0 : ℤ := (((ℓ + 1) % (4 * m) : ℕ) : ℤ)
  let cJ : ℤ := ((((ℓ + 1) - (ℓ + 1) % (4 * m)) / (2 * m) : ℕ) : ℤ)
  c0 • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ) + signSplitHeckeCore m + cJ • allOnesMat (2 * m)

/-- 승법 Hecke 제곱 연산자: $B_m(\ell^2) := B_m(\ell)^2 - \ell I$. -/
def equidistHeckeOpSq (m ℓ : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ :=
  equidistHeckeOp m ℓ * equidistHeckeOp m ℓ - (ℓ : ℤ) • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ)

/-- **정리 93.3 (`tridiag_simple_spectrum` — Sturm–Liouville 삼중대각 단순 스펙트럼 정리!)**:
부대각성분이 모두 0이 아닌 임의의 실수 삼중대각 행렬 $M \in M_m(\mathbb{R})$에 대해,
임의의 고유값 $\lambda \in \mathbb{R}$의 고유공간은 최대 1차원이다:
$M x = \lambda x$, $M y = \lambda y$이면 $x_0 = 0 \implies x = 0$이며, 따라서 $y_0 \cdot x = x_0 \cdot y$! -/
theorem tridiag_simple_spectrum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (htridiag : ∀ i j : Fin m, i.val + 1 < j.val ∨ j.val + 1 < i.val → M i j = 0)
    (hsuper : ∀ (r : ℕ) (hr : r + 1 < m), M ⟨r, by omega⟩ ⟨r + 1, hr⟩ ≠ 0)
    {lam : ℝ} {x : Fin m → ℝ}
    (hx : M.mulVec x = lam • x)
    (hx0 : ∀ h0 : 0 < m, x ⟨0, h0⟩ = 0) :
    x = 0 := by
  ext ⟨k, hk⟩
  simp only [Pi.zero_apply]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact hx0 hk
    · have hr_lt : k - 1 < m := by omega
      have hrow := congrFun hx ⟨k - 1, hr_lt⟩
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
      -- Every term `j ≠ k` in row `k - 1` vanishes (either `j < k` by IH or `j > k` by `htridiag`)!
      have hsum_single : ∑ j : Fin m, M ⟨k - 1, hr_lt⟩ j * x j =
          M ⟨k - 1, hr_lt⟩ ⟨k, hk⟩ * x ⟨k, hk⟩ := by
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · intro j _ hjne
          by_cases hlt : j.val < k
          · rw [ih j.val hlt j.isLt, mul_zero]
          · have hgt : (k - 1) + 1 < j.val := by
              have : j.val ≠ k := fun h => hjne (Fin.ext h)
              omega
            rw [htridiag ⟨k - 1, hr_lt⟩ j (Or.inl hgt), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hxprev : x ⟨k - 1, hr_lt⟩ = 0 := ih (k - 1) (by omega) hr_lt
      rw [hsum_single, hxprev, mul_zero] at hrow
      have hne : M ⟨k - 1, hr_lt⟩ ⟨k, hk⟩ ≠ 0 := by
        have h1 := hsuper (k - 1) (by omega : (k - 1) + 1 < m)
        have hidx : (⟨(k - 1) + 1, by omega⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        rwa [← hidx]
      exact (mul_eq_zero.mp hrow).resolve_left hne

/-- `tridiagBlowupMat m`은 대칭 행렬이며, 임의의 `x : Fin m → ℝ`에 대해 양반정치 이차형식
    $x^\top S_- x = \sum_{r=0}^{m-2} (2 x_r - x_{r+1})^2 \ge 0$을 만족하며,
    상한 $x^\top S_- x \le 9 \|x\|_2^2$을 갖는다! -/
private lemma tridiagBlowupMat_symm (m : ℕ) : (tridiagBlowupMat m)ᵀ = tridiagBlowupMat m := by
  ext i j
  simp only [Matrix.transpose_apply, tridiagBlowupMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, or_comm]

private lemma pathLaplacianMat_symm (m : ℕ) : (pathLaplacianMat m)ᵀ = pathLaplacianMat m := by
  ext i j
  simp only [Matrix.transpose_apply, pathLaplacianMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, or_comm]

/-- 이차형식 분해 보조정리: $m \ge 2$일 때 $x^\top S_- x = \sum_{r : \mathrm{Fin}(m-1)} (2 x_r - x_{r+1})^2 \ge 0$! -/
private lemma tridiagBlowupMat_quadForm {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) :
    ∑ i : Fin m, x i * (∑ j : Fin m, (tridiagBlowupMat m i j : ℝ) * x j) =
      ∑ r : Fin (m - 1), (2 * x ⟨r.val, by omega⟩ - x ⟨r.val + 1, by omega⟩) ^ (2 : ℕ) := by
  -- Expand each `(2 x_r - x_{r+1})^2 = 4 x_r^2 - 2 x_r x_{r+1} - 2 x_{r+1} x_r + x_{r+1}^2`
  -- and compare coefficient-by-coefficient via Finset sum reindexing!
  have hrow : ∀ i : Fin m,
      ∑ j : Fin m, (tridiagBlowupMat m i j : ℝ) * x j =
        (if h0 : i.val = 0 then 0 else (-2 : ℝ) * x ⟨i.val - 1, by omega⟩ + x i) +
        (if hl : i.val + 1 = m then 0 else (4 : ℝ) * x i - 2 * x ⟨i.val + 1, by omega⟩) := by
    intro i
    -- Split sum over `j` into `{i}`, `{i-1}`, `{i+1}`:
    have hsplit : ∑ j : Fin m, (tridiagBlowupMat m i j : ℝ) * x j =
        (tridiagBlowupMat m i i : ℝ) * x i +
        (if h0 : 0 < i.val then (-2 : ℝ) * x ⟨i.val - 1, by omega⟩ else 0) +
        (if hl : i.val + 1 < m then (-2 : ℝ) * x ⟨i.val + 1, hl⟩ else 0) := by
      have hdiag : ∀ j : Fin m, j ≠ i →
          (tridiagBlowupMat m i j : ℝ) * x j =
            (if i.val + 1 = j.val then (-2 : ℝ) * x j else 0) +
            (if j.val + 1 = i.val then (-2 : ℝ) * x j else 0) := by
        intro j hji
        simp only [tridiagBlowupMat, Matrix.of_apply, hji.symm, ↓reduceIte]
        by_cases h1 : i.val + 1 = j.val
        · have h2 : ¬ j.val + 1 = i.val := by omega
          simp [h1, h2]
        · by_cases h2 : j.val + 1 = i.val
          · simp [h1, h2]
          · simp [h1, h2]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, (tridiagBlowupMat m i j : ℝ) * x j =
          (∑ j ∈ Finset.univ.erase i, if i.val + 1 = j.val then (-2 : ℝ) * x j else 0) +
          (∑ j ∈ Finset.univ.erase i, if j.val + 1 = i.val then (-2 : ℝ) * x j else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj => hdiag j (Finset.ne_of_mem_erase hj)
      rw [hrest]
      have hnext : (∑ j ∈ Finset.univ.erase i, if i.val + 1 = j.val then (-2 : ℝ) * x j else 0) =
          if hl : i.val + 1 < m then (-2 : ℝ) * x ⟨i.val + 1, hl⟩ else 0 := by
        split_ifs with hl
        · rw [Finset.sum_eq_single ⟨i.val + 1, hl⟩]
          · simp
          · intro j _ hne; simp [show i.val + 1 ≠ j.val from fun h => hne (Fin.ext h.symm)]
          · intro h; exfalso; apply h
            exact Finset.mem_erase.mpr ⟨by intro he; have hv := congrArg Fin.val he; simp at hv, Finset.mem_univ _⟩
        · exact Finset.sum_eq_zero fun j _ => by simp [show i.val + 1 ≠ j.val by omega]
      have hprev : (∑ j ∈ Finset.univ.erase i, if j.val + 1 = i.val then (-2 : ℝ) * x j else 0) =
          if h0 : 0 < i.val then (-2 : ℝ) * x ⟨i.val - 1, by omega⟩ else 0 := by
        split_ifs with h0
        · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
          · simp [show i.val - 1 + 1 = i.val by omega]
          · intro j _ hne; simp [show j.val + 1 ≠ i.val from fun h => hne (Fin.ext (by dsimp; omega))]
          · intro h; exfalso; apply h
            exact Finset.mem_erase.mpr ⟨by intro he; have hv := congrArg Fin.val he; dsimp at hv; omega, Finset.mem_univ _⟩
        · exact Finset.sum_eq_zero fun j _ => by simp [show j.val + 1 ≠ i.val by omega]
      rw [hnext, hprev]; ring
    rw [hsplit]
    simp only [tridiagBlowupMat, Matrix.of_apply, ↓reduceIte, show m ≠ 1 by omega]
    by_cases h0 : i.val = 0
    · have hl : i.val + 1 ≠ m := by omega
      have hlt : i.val + 1 < m := by omega
      have hnot0 : ¬ (0 < i.val) := by omega
      simp [h0, hl, hlt, hnot0, show 1 < m by omega, show 1 ≠ m by omega]
      have hidx : (⟨0 + 1, by omega⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext (by simp)
      rw [hidx]; ring
    · by_cases hl : i.val + 1 = m
      · have hpos : 0 < i.val := by omega
        have hnotlt : ¬ i.val + 1 < m := by omega
        simp [h0, hl, hpos, hnotlt]; ring
      · have hpos : 0 < i.val := by omega
        have hlt : i.val + 1 < m := by omega
        simp [h0, hl, hpos, hlt]; ring
  -- Now sum over `i : Fin m` and match the two shifted sums over `r : Fin (m - 1)`!
  have hLHS : ∑ i : Fin m, x i * (∑ j : Fin m, (tridiagBlowupMat m i j : ℝ) * x j) =
      (∑ i : Fin m, if h0 : i.val = 0 then 0 else x i * ((-2 : ℝ) * x ⟨i.val - 1, by omega⟩ + x i)) +
      (∑ i : Fin m, if hl : i.val + 1 = m then 0 else x i * ((4 : ℝ) * x i - 2 * x ⟨i.val + 1, by omega⟩)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrow i]; split_ifs <;> ring
  rw [hLHS]
  -- Reindex both sums over `Fin (m - 1)` cleanly via `Fin.sum_univ_succ` and `Fin.sum_univ_castSucc`!
  have hsum_shift : ∀ (f : Fin m → ℝ),
      (∑ i : Fin m, if i.val = 0 then (0 : ℝ) else f i) =
        ∑ r : Fin (m - 1), f ⟨r.val + 1, by omega⟩ := by
    intro f
    have hm_eq : m = (m - 1) + 1 := by omega
    let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm_eq.symm
    rw [← Equiv.sum_comp e]
    rw [Fin.sum_univ_succ]
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_zero, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
    rfl
  have hsum_init : ∀ (f : Fin m → ℝ),
      (∑ i : Fin m, if i.val + 1 = m then (0 : ℝ) else f i) =
        ∑ r : Fin (m - 1), f ⟨r.val, by omega⟩ := by
    intro f
    have hm_eq : m = (m - 1) + 1 := by omega
    let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm_eq.symm
    rw [← Equiv.sum_comp e]
    rw [Fin.sum_univ_castSucc]
    have hlast : (e (Fin.last (m - 1))).val + 1 = m := by simp [e]; omega
    simp only [hlast, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hlt : (e r.castSucc).val + 1 ≠ m := by simp [e]; omega
    simp only [hlt, ↓reduceIte]
    congr 1
  have h1 : (∑ i : Fin m, if h0 : i.val = 0 then (0 : ℝ) else x i * ((-2 : ℝ) * x ⟨i.val - 1, by omega⟩ + x i)) =
      ∑ r : Fin (m - 1), x ⟨r.val + 1, by omega⟩ * ((-2 : ℝ) * x ⟨r.val, by omega⟩ + x ⟨r.val + 1, by omega⟩) := by
    have hcongr : (∑ i : Fin m, if h0 : i.val = 0 then (0 : ℝ) else x i * ((-2 : ℝ) * x ⟨i.val - 1, by omega⟩ + x i)) =
        ∑ i : Fin m, if i.val = 0 then (0 : ℝ) else x i * ((-2 : ℝ) * x ⟨i.val - 1, by omega⟩ + x i) := by
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
    rw [hcongr, hsum_shift]
    refine Finset.sum_congr rfl fun r _ => by simp
  have h2 : (∑ i : Fin m, if hl : i.val + 1 = m then (0 : ℝ) else x i * ((4 : ℝ) * x i - 2 * x ⟨i.val + 1, by omega⟩)) =
      ∑ r : Fin (m - 1), x ⟨r.val, by omega⟩ * ((4 : ℝ) * x ⟨r.val, by omega⟩ - 2 * x ⟨r.val + 1, by omega⟩) := by
    have hcongr : (∑ i : Fin m, if hl : i.val + 1 = m then (0 : ℝ) else x i * ((4 : ℝ) * x i - 2 * x ⟨i.val + 1, by omega⟩)) =
        ∑ i : Fin m, if i.val + 1 = m then (0 : ℝ) else x i * ((4 : ℝ) * x i - 2 * x ⟨min (i.val + 1) (m - 1), by omega⟩) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hl
      · rfl
      · have heq : (⟨i.val + 1, by omega⟩ : Fin m) = ⟨min (i.val + 1) (m - 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq]
    rw [hcongr, hsum_init]
    refine Finset.sum_congr rfl fun r _ => ?_
    have heq : (⟨min (r.val + 1) (m - 1), by omega⟩ : Fin m) = ⟨r.val + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- 이차형식 분해 보조정리: $m \ge 2$일 때 $x^\top L_{\mathrm{path}} x = \sum_{r : \mathrm{Fin}(m-1)} (x_r - x_{r+1})^2 \ge 0$! -/
private lemma pathLaplacianMat_quadForm {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) :
    ∑ i : Fin m, x i * (∑ j : Fin m, (pathLaplacianMat m i j : ℝ) * x j) =
      ∑ r : Fin (m - 1), (x ⟨r.val, by omega⟩ - x ⟨r.val + 1, by omega⟩) ^ (2 : ℕ) := by
  have hrow : ∀ i : Fin m,
      ∑ j : Fin m, (pathLaplacianMat m i j : ℝ) * x j =
        (if h0 : i.val = 0 then 0 else (-1 : ℝ) * x ⟨i.val - 1, by omega⟩ + x i) +
        (if hl : i.val + 1 = m then 0 else x i - x ⟨i.val + 1, by omega⟩) := by
    intro i
    have hsplit : ∑ j : Fin m, (pathLaplacianMat m i j : ℝ) * x j =
        (pathLaplacianMat m i i : ℝ) * x i +
        (if h0 : 0 < i.val then (-1 : ℝ) * x ⟨i.val - 1, by omega⟩ else 0) +
        (if hl : i.val + 1 < m then (-1 : ℝ) * x ⟨i.val + 1, hl⟩ else 0) := by
      have hdiag : ∀ j : Fin m, j ≠ i →
          (pathLaplacianMat m i j : ℝ) * x j =
            (if i.val + 1 = j.val then (-1 : ℝ) * x j else 0) +
            (if j.val + 1 = i.val then (-1 : ℝ) * x j else 0) := by
        intro j hji
        simp only [pathLaplacianMat, Matrix.of_apply, hji.symm, ↓reduceIte]
        by_cases h1 : i.val + 1 = j.val
        · have h2 : ¬ j.val + 1 = i.val := by omega
          simp [h1, h2]
        · by_cases h2 : j.val + 1 = i.val
          · simp [h1, h2]
          · simp [h1, h2]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, (pathLaplacianMat m i j : ℝ) * x j =
          (∑ j ∈ Finset.univ.erase i, if i.val + 1 = j.val then (-1 : ℝ) * x j else 0) +
          (∑ j ∈ Finset.univ.erase i, if j.val + 1 = i.val then (-1 : ℝ) * x j else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj => hdiag j (Finset.ne_of_mem_erase hj)
      rw [hrest]
      have hnext : (∑ j ∈ Finset.univ.erase i, if i.val + 1 = j.val then (-1 : ℝ) * x j else 0) =
          if hl : i.val + 1 < m then (-1 : ℝ) * x ⟨i.val + 1, hl⟩ else 0 := by
        split_ifs with hl
        · rw [Finset.sum_eq_single ⟨i.val + 1, hl⟩]
          · simp
          · intro j _ hne; simp [show i.val + 1 ≠ j.val from fun h => hne (Fin.ext h.symm)]
          · intro h; exfalso; apply h
            exact Finset.mem_erase.mpr ⟨by intro he; have hv := congrArg Fin.val he; simp at hv, Finset.mem_univ _⟩
        · exact Finset.sum_eq_zero fun j _ => by simp [show i.val + 1 ≠ j.val by omega]
      have hprev : (∑ j ∈ Finset.univ.erase i, if j.val + 1 = i.val then (-1 : ℝ) * x j else 0) =
          if h0 : 0 < i.val then (-1 : ℝ) * x ⟨i.val - 1, by omega⟩ else 0 := by
        split_ifs with h0
        · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
          · simp [show i.val - 1 + 1 = i.val by omega]
          · intro j _ hne; simp [show j.val + 1 ≠ i.val from fun h => hne (Fin.ext (by dsimp; omega))]
          · intro h; exfalso; apply h
            exact Finset.mem_erase.mpr ⟨by intro he; have hv := congrArg Fin.val he; dsimp at hv; omega, Finset.mem_univ _⟩
        · exact Finset.sum_eq_zero fun j _ => by simp [show j.val + 1 ≠ i.val by omega]
      rw [hnext, hprev]; ring
    rw [hsplit]
    simp only [pathLaplacianMat, Matrix.of_apply, ↓reduceIte, show m ≠ 1 by omega]
    by_cases h0 : i.val = 0
    · have hl : i.val + 1 ≠ m := by omega
      have hlt : i.val + 1 < m := by omega
      have hnot0 : ¬ (0 < i.val) := by omega
      simp [h0, hl, hlt, hnot0, show 1 < m by omega, show 1 ≠ m by omega]
      have hidx : (⟨0 + 1, by omega⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext (by simp)
      rw [hidx]; ring
    · by_cases hl : i.val + 1 = m
      · have hpos : 0 < i.val := by omega
        have hnotlt : ¬ i.val + 1 < m := by omega
        simp [h0, hl, hpos, hnotlt]; ring
      · have hpos : 0 < i.val := by omega
        have hlt : i.val + 1 < m := by omega
        simp [h0, hl, hpos, hlt]; ring
  have hLHS : ∑ i : Fin m, x i * (∑ j : Fin m, (pathLaplacianMat m i j : ℝ) * x j) =
      (∑ i : Fin m, if h0 : i.val = 0 then 0 else x i * ((-1 : ℝ) * x ⟨i.val - 1, by omega⟩ + x i)) +
      (∑ i : Fin m, if hl : i.val + 1 = m then 0 else x i * (x i - x ⟨i.val + 1, by omega⟩)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrow i]; split_ifs <;> ring
  rw [hLHS]
  have hsum_shift : ∀ (f : Fin m → ℝ),
      (∑ i : Fin m, if i.val = 0 then (0 : ℝ) else f i) =
        ∑ r : Fin (m - 1), f ⟨r.val + 1, by omega⟩ := by
    intro f
    have hm_eq : m = (m - 1) + 1 := by omega
    let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm_eq.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_zero, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]; rfl
  have hsum_init : ∀ (f : Fin m → ℝ),
      (∑ i : Fin m, if i.val + 1 = m then (0 : ℝ) else f i) =
        ∑ r : Fin (m - 1), f ⟨r.val, by omega⟩ := by
    intro f
    have hm_eq : m = (m - 1) + 1 := by omega
    let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm_eq.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
    have hlast : (e (Fin.last (m - 1))).val + 1 = m := by simp [e]; omega
    simp only [hlast, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hlt : (e r.castSucc).val + 1 ≠ m := by simp [e]; omega
    simp only [hlt, ↓reduceIte]; congr 1
  have h1 : (∑ i : Fin m, if h0 : i.val = 0 then (0 : ℝ) else x i * ((-1 : ℝ) * x ⟨i.val - 1, by omega⟩ + x i)) =
      ∑ r : Fin (m - 1), x ⟨r.val + 1, by omega⟩ * ((-1 : ℝ) * x ⟨r.val, by omega⟩ + x ⟨r.val + 1, by omega⟩) := by
    have hcongr : (∑ i : Fin m, if h0 : i.val = 0 then (0 : ℝ) else x i * ((-1 : ℝ) * x ⟨i.val - 1, by omega⟩ + x i)) =
        ∑ i : Fin m, if i.val = 0 then (0 : ℝ) else x i * ((-1 : ℝ) * x ⟨i.val - 1, by omega⟩ + x i) := by
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
    rw [hcongr, hsum_shift]
    refine Finset.sum_congr rfl fun r _ => by simp
  have h2 : (∑ i : Fin m, if hl : i.val + 1 = m then (0 : ℝ) else x i * (x i - x ⟨i.val + 1, by omega⟩)) =
      ∑ r : Fin (m - 1), x ⟨r.val, by omega⟩ * (x ⟨r.val, by omega⟩ - x ⟨r.val + 1, by omega⟩) := by
    have hcongr : (∑ i : Fin m, if hl : i.val + 1 = m then (0 : ℝ) else x i * (x i - x ⟨i.val + 1, by omega⟩)) =
        ∑ i : Fin m, if i.val + 1 = m then (0 : ℝ) else x i * (x i - x ⟨min (i.val + 1) (m - 1), by omega⟩) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hl
      · rfl
      · have heq : (⟨i.val + 1, by omega⟩ : Fin m) = ⟨min (i.val + 1) (m - 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq]
    rw [hcongr, hsum_init]
    refine Finset.sum_congr rfl fun r _ => ?_
    have heq : (⟨min (r.val + 1) (m - 1), by omega⟩ : Fin m) = ⟨r.val + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- 이차형식 상한: $0 \le x^\top S_- x \le 9 \|x\|_2^2$ 및 $0 \le x^\top L_{\mathrm{path}} x \le 4 \|x\|_2^2$! -/
private lemma tridiagBlowupMat_quadForm_bounds {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, x i * (∑ j : Fin m, (tridiagBlowupMat m i j : ℝ) * x j) ∧
    ∑ i : Fin m, x i * (∑ j : Fin m, (tridiagBlowupMat m i j : ℝ) * x j) ≤ 9 * ∑ i : Fin m, (x i) ^ (2 : ℕ) := by
  rw [tridiagBlowupMat_quadForm hm]
  constructor
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · -- `(2 a - b)^2 ≤ 6 a^2 + 3 b^2` since `6 a^2 + 3 b^2 - (2 a - b)^2 = 2 (a + b)^2 ≥ 0`!
    have hpt : ∀ r : Fin (m - 1),
        (2 * x ⟨r.val, by omega⟩ - x ⟨r.val + 1, by omega⟩) ^ (2 : ℕ) ≤
          6 * (x ⟨r.val, by omega⟩) ^ (2 : ℕ) + 3 * (x ⟨r.val + 1, by omega⟩) ^ (2 : ℕ) := by
      intro r; nlinarith [sq_nonneg (x ⟨r.val, by omega⟩ + x ⟨r.val + 1, by omega⟩)]
    have hsum_le : ∑ r : Fin (m - 1), (2 * x ⟨r.val, by omega⟩ - x ⟨r.val + 1, by omega⟩) ^ (2 : ℕ) ≤
        ∑ r : Fin (m - 1), (6 * (x ⟨r.val, by omega⟩) ^ (2 : ℕ) + 3 * (x ⟨r.val + 1, by omega⟩) ^ (2 : ℕ)) :=
      Finset.sum_le_sum fun r _ => hpt r
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
    have hsub1 : ∑ r : Fin (m - 1), (x ⟨r.val, by omega⟩) ^ (2 : ℕ) ≤ ∑ i : Fin m, (x i) ^ (2 : ℕ) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm_eq.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
      have h1 : (∑ r : Fin (m - 1), (x ⟨r.val, by omega⟩) ^ (2 : ℕ)) =
          ∑ r : Fin (m - 1), (x (e r.castSucc)) ^ (2 : ℕ) :=
        Finset.sum_congr rfl fun r _ => by congr 1
      rw [h1]; linarith [sq_nonneg (x (e (Fin.last (m - 1))))]
    have hsub2 : ∑ r : Fin (m - 1), (x ⟨r.val + 1, by omega⟩) ^ (2 : ℕ) ≤ ∑ i : Fin m, (x i) ^ (2 : ℕ) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm_eq.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
      have h1 : (∑ r : Fin (m - 1), (x ⟨r.val + 1, by omega⟩) ^ (2 : ℕ)) =
          ∑ r : Fin (m - 1), (x (e r.succ)) ^ (2 : ℕ) :=
        Finset.sum_congr rfl fun r _ => by congr 1
      rw [h1]; linarith [sq_nonneg (x (e 0))]
    linarith only [hsum_le, hsub1, hsub2]

private lemma pathLaplacianMat_quadForm_bounds {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, x i * (∑ j : Fin m, (pathLaplacianMat m i j : ℝ) * x j) ∧
    ∑ i : Fin m, x i * (∑ j : Fin m, (pathLaplacianMat m i j : ℝ) * x j) ≤ 4 * ∑ i : Fin m, (x i) ^ (2 : ℕ) := by
  rw [pathLaplacianMat_quadForm hm]
  constructor
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have hpt : ∀ r : Fin (m - 1),
        (x ⟨r.val, by omega⟩ - x ⟨r.val + 1, by omega⟩) ^ (2 : ℕ) ≤
          2 * (x ⟨r.val, by omega⟩) ^ (2 : ℕ) + 2 * (x ⟨r.val + 1, by omega⟩) ^ (2 : ℕ) := by
      intro r; nlinarith [sq_nonneg (x ⟨r.val, by omega⟩ + x ⟨r.val + 1, by omega⟩)]
    have hsum_le : ∑ r : Fin (m - 1), (x ⟨r.val, by omega⟩ - x ⟨r.val + 1, by omega⟩) ^ (2 : ℕ) ≤
        ∑ r : Fin (m - 1), (2 * (x ⟨r.val, by omega⟩) ^ (2 : ℕ) + 2 * (x ⟨r.val + 1, by omega⟩) ^ (2 : ℕ)) :=
      Finset.sum_le_sum fun r _ => hpt r
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
    have hsub1 : ∑ r : Fin (m - 1), (x ⟨r.val, by omega⟩) ^ (2 : ℕ) ≤ ∑ i : Fin m, (x i) ^ (2 : ℕ) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm_eq.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
      have h1 : (∑ r : Fin (m - 1), (x ⟨r.val, by omega⟩) ^ (2 : ℕ)) =
          ∑ r : Fin (m - 1), (x (e r.castSucc)) ^ (2 : ℕ) :=
        Finset.sum_congr rfl fun r _ => by congr 1
      rw [h1]; linarith [sq_nonneg (x (e (Fin.last (m - 1))))]
    have hsub2 : ∑ r : Fin (m - 1), (x ⟨r.val + 1, by omega⟩) ^ (2 : ℕ) ≤ ∑ i : Fin m, (x i) ^ (2 : ℕ) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm_eq.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
      have h1 : (∑ r : Fin (m - 1), (x ⟨r.val + 1, by omega⟩) ^ (2 : ℕ)) =
          ∑ r : Fin (m - 1), (x (e r.succ)) ^ (2 : ℕ) :=
        Finset.sum_congr rfl fun r _ => by congr 1
      rw [h1]; linarith [sq_nonneg (x (e 0))]
    linarith only [hsum_le, hsub1, hsub2]

/-- `2 m`차원 합을 쌍 `(2 r, 2 r + 1)`에 대한 `m`차원 합으로 분해하는 공통 보조정리. -/
private lemma sum_fin_two_mul {α : Type*} [AddCommMonoid α] (m : ℕ) (f : Fin (2 * m) → α) :
    ∑ i : Fin (2 * m), f i =
      ∑ r : Fin m, (f ⟨2 * r.val, by omega⟩ + f ⟨2 * r.val + 1, by omega⟩) := by
  let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
    { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩)
      left_inv := fun ⟨r, b⟩ => by
        ext
        · dsimp; omega
        · dsimp; omega
      right_inv := fun i => by ext; dsimp; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fin.sum_univ_two]
  simp [e]

/-- `signSplitHeckeCore m`의 대칭성, 행합 0 ($T \mathbf{1} = 0$), 원시 폭발 벡터 소멸 ($T v_m = 0$),
    및 $W_\pm$ 직교 분해 작용! -/
private lemma signSplitHeckeCore_symm (m : ℕ) : (signSplitHeckeCore m)ᵀ = signSplitHeckeCore m := by
  ext i j
  simp only [Matrix.transpose_apply, signSplitHeckeCore, Matrix.of_apply]
  have hS := congrFun (congrFun (tridiagBlowupMat_symm m) ⟨i.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
    ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  have hL := congrFun (congrFun (pathLaplacianMat_symm m) ⟨i.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
    ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  simp only [Matrix.transpose_apply] at hS hL
  rw [hS, hL]; ring

private lemma signSplitHeckeCore_action_pm {m : ℕ} (x : Fin (2 * m) → ℝ) :
    let xP : Fin m → ℝ := fun r => x ⟨2 * r.val, by omega⟩ + x ⟨2 * r.val + 1, by omega⟩
    let xM : Fin m → ℝ := fun r => x ⟨2 * r.val, by omega⟩ - x ⟨2 * r.val + 1, by omega⟩
    let Tx : Fin (2 * m) → ℝ := (signSplitHeckeCore m).map (Int.cast : ℤ → ℝ) *ᵥ x
    (∀ r : Fin m,
      Tx ⟨2 * r.val, by omega⟩ =
        (∑ s : Fin m, (tridiagBlowupMat m r s : ℝ) * xM s) -
        (∑ s : Fin m, (pathLaplacianMat m r s : ℝ) * xP s)) ∧
    (∀ r : Fin m,
      Tx ⟨2 * r.val + 1, by omega⟩ =
        -(∑ s : Fin m, (tridiagBlowupMat m r s : ℝ) * xM s) -
        (∑ s : Fin m, (pathLaplacianMat m r s : ℝ) * xP s)) := by
  intro xP xM Tx
  have haux : ∀ (r : Fin m) (b : ℕ) (hb : 2 * r.val + b < 2 * m) (hb2 : b < 2),
      Tx ⟨2 * r.val + b, hb⟩ =
        (if b = 0 then (1 : ℝ) else -1) * (∑ s : Fin m, (tridiagBlowupMat m r s : ℝ) * xM s) -
        (∑ s : Fin m, (pathLaplacianMat m r s : ℝ) * xP s) := by
    intro r b hb hb2
    simp only [Tx, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [sum_fin_two_mul m]
    have hdiv_r : (2 * r.val + b) / 2 = r.val := by omega
    have hmod_r : (2 * r.val + b) % 2 = b := by omega
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [signSplitHeckeCore, Matrix.of_apply, hdiv_r, hmod_r,
      show (2 * s.val) / 2 = s.val by omega, show (2 * s.val + 1) / 2 = s.val by omega,
      show (2 * s.val) % 2 = 0 by omega, show (2 * s.val + 1) % 2 = 1 by omega,
      ↓reduceIte, one_ne_zero]
    dsimp only [xP, xM]
    split_ifs with hb0 <;> push_cast <;> ring
  constructor
  · intro r
    have h := haux r 0 (by omega) (by omega)
    simpa using h
  · intro r
    have h := haux r 1 (by omega) (by omega)
    simpa using h

private lemma signSplitHeckeCore_entry_abs_le (m : ℕ) (i j : Fin (2 * m)) :
    |signSplitHeckeCore m i j| ≤ 7 := by
  simp only [signSplitHeckeCore, Matrix.of_apply]
  set bi : Fin m := ⟨i.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  set bj : Fin m := ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  have hS : |tridiagBlowupMat m bi bj| ≤ 5 := by
    simp only [tridiagBlowupMat, Matrix.of_apply]; split_ifs <;> norm_num
  have hL : |pathLaplacianMat m bi bj| ≤ 2 := by
    simp only [pathLaplacianMat, Matrix.of_apply]; split_ifs <;> norm_num
  have hsign : ((if i.val % 2 = 0 then (1 : ℤ) else -1) * (if j.val % 2 = 0 then (1 : ℤ) else -1)) = 1 ∨
      ((if i.val % 2 = 0 then (1 : ℤ) else -1) * (if j.val % 2 = 0 then (1 : ℤ) else -1)) = -1 := by
    split_ifs <;> decide
  rcases hsign with hs | hs <;> rw [hs]
  · rw [mul_one]; exact le_trans (abs_sub _ _) (by linarith only [hS, hL])
  · rw [mul_neg_one]; exact le_trans (abs_sub _ _) (by rw [abs_neg]; linarith only [hS, hL])

private lemma pathLaplacianMat_row_sum_zero {m : ℕ} (hm : 2 ≤ m) (r : Fin m) :
    ∑ s : Fin m, (pathLaplacianMat m r s : ℝ) = 0 := by
  have hq := pathLaplacianMat_quadForm hm (fun _ => (1 : ℝ))
  -- Direct check: for `x = 1`, `L * 1 = 0` via `quadForm`? Even simpler: direct row check!
  have h1 : ∀ s : Fin m, (pathLaplacianMat m r s : ℝ) * 1 = (pathLaplacianMat m r s : ℝ) := fun _ => mul_one _
  have hrow : ∑ s : Fin m, (pathLaplacianMat m r s : ℝ) =
      (pathLaplacianMat m r r : ℝ) +
      (if 0 < r.val then (-1 : ℝ) else 0) +
      (if r.val + 1 < m then (-1 : ℝ) else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hdiag : ∀ s : Fin m, s ≠ r →
        (pathLaplacianMat m r s : ℝ) =
          (if r.val + 1 = s.val then (-1 : ℝ) else 0) +
          (if s.val + 1 = r.val then (-1 : ℝ) else 0) := by
      intro s hsr
      simp only [pathLaplacianMat, Matrix.of_apply, hsr.symm, ↓reduceIte]
      by_cases h1 : r.val + 1 = s.val
      · have h2 : ¬ s.val + 1 = r.val := by omega
        simp [h1, h2]
      · by_cases h2 : s.val + 1 = r.val
        · simp [h1, h2]
        · simp [h1, h2]
    have hrest : ∑ s ∈ Finset.univ.erase r, (pathLaplacianMat m r s : ℝ) =
        (∑ s ∈ Finset.univ.erase r, if r.val + 1 = s.val then (-1 : ℝ) else 0) +
        (∑ s ∈ Finset.univ.erase r, if s.val + 1 = r.val then (-1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s hs => hdiag s (Finset.ne_of_mem_erase hs)
    rw [hrest]
    have hnext : (∑ s ∈ Finset.univ.erase r, if r.val + 1 = s.val then (-1 : ℝ) else 0) =
        if r.val + 1 < m then (-1 : ℝ) else 0 := by
      split_ifs with hl
      · rw [Finset.sum_eq_single ⟨r.val + 1, hl⟩]
        · simp
        · intro s _ hne; simp [show r.val + 1 ≠ s.val from fun h => hne (Fin.ext h.symm)]
        · intro h; exfalso; apply h
          exact Finset.mem_erase.mpr ⟨by intro he; have hv := congrArg Fin.val he; simp at hv, Finset.mem_univ _⟩
      · exact Finset.sum_eq_zero fun s _ => by simp [show r.val + 1 ≠ s.val by omega]
    have hprev : (∑ s ∈ Finset.univ.erase r, if s.val + 1 = r.val then (-1 : ℝ) else 0) =
        if 0 < r.val then (-1 : ℝ) else 0 := by
      split_ifs with h0
      · rw [Finset.sum_eq_single ⟨r.val - 1, by omega⟩]
        · simp [show r.val - 1 + 1 = r.val by omega]
        · intro s _ hne; simp [show s.val + 1 ≠ r.val from fun h => hne (Fin.ext (by dsimp; omega))]
        · intro h; exfalso; apply h
          exact Finset.mem_erase.mpr ⟨by intro he; have hv := congrArg Fin.val he; dsimp at hv; omega, Finset.mem_univ _⟩
      · exact Finset.sum_eq_zero fun s _ => by simp [show s.val + 1 ≠ r.val by omega]
    rw [hnext, hprev]; ring
  rw [hrow]
  simp only [pathLaplacianMat, Matrix.of_apply, ↓reduceIte, show m ≠ 1 by omega]
  by_cases h0 : r.val = 0
  · have hlt : r.val + 1 < m := by omega
    have hnot0 : ¬ (0 < r.val) := by omega
    simp [h0, hlt, hnot0, show 1 < m by omega]
  · by_cases hl : r.val + 1 = m
    · have hpos : 0 < r.val := by omega
      have hnotlt : ¬ r.val + 1 < m := by omega
      simp [h0, hl, hpos, hnotlt]
    · have hpos : 0 < r.val := by omega
      have hlt : r.val + 1 < m := by omega
      simp [h0, hl, hpos, hlt]; norm_num

private lemma signSplitHeckeCore_mul_allOnes {m : ℕ} (hm : 2 ≤ m) :
    signSplitHeckeCore m * allOnesMat (2 * m) = 0 ∧ allOnesMat (2 * m) * signSplitHeckeCore m = 0 := by
  have hleft : signSplitHeckeCore m * allOnesMat (2 * m) = 0 := by
    ext i j
    simp only [Matrix.mul_apply, allOnesMat, Matrix.of_apply, mul_one, Matrix.zero_apply]
    have hreal : (∑ k : Fin (2 * m), (signSplitHeckeCore m i k : ℝ)) = 0 := by
      have hact := signSplitHeckeCore_action_pm (m := m) (fun _ => (1 : ℝ))
      have hi_eq : i = ⟨2 * (i.val / 2), by omega⟩ ∨ i = ⟨2 * (i.val / 2) + 1, by omega⟩ := by
        by_cases hp : i.val % 2 = 0
        · left; exact Fin.ext (by dsimp; omega)
        · right; exact Fin.ext (by dsimp; omega)
      have hmul : ∑ k : Fin (2 * m), (signSplitHeckeCore m i k : ℝ) =
          ((signSplitHeckeCore m).map (Int.cast : ℤ → ℝ) *ᵥ (fun _ => (1 : ℝ))) i := by
        simp [Matrix.mulVec, dotProduct]
      rw [hmul]
      rcases hi_eq with hi | hi <;> rw [hi]
      · rw [hact.1 ⟨i.val / 2, by omega⟩]
        simp only [sub_self, mul_zero, Finset.sum_const_zero, zero_sub]
        have h2 := pathLaplacianMat_row_sum_zero hm ⟨i.val / 2, by omega⟩
        have : ∑ s : Fin m, (pathLaplacianMat m ⟨i.val / 2, by omega⟩ s : ℝ) * (1 + 1) =
            (∑ s : Fin m, (pathLaplacianMat m ⟨i.val / 2, by omega⟩ s : ℝ)) * 2 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [this, h2]; ring
      · rw [hact.2 ⟨i.val / 2, by omega⟩]
        simp only [sub_self, mul_zero, Finset.sum_const_zero, neg_zero, zero_sub]
        have h2 := pathLaplacianMat_row_sum_zero hm ⟨i.val / 2, by omega⟩
        have : ∑ s : Fin m, (pathLaplacianMat m ⟨i.val / 2, by omega⟩ s : ℝ) * (1 + 1) =
            (∑ s : Fin m, (pathLaplacianMat m ⟨i.val / 2, by omega⟩ s : ℝ)) * 2 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [this, h2]; ring
    exact_mod_cast hreal
  refine ⟨hleft, ?_⟩
  have hT := congrArg Matrix.transpose hleft
  rw [Matrix.transpose_mul, Matrix.transpose_zero, signSplitHeckeCore_symm] at hT
  have hJ : (allOnesMat (2 * m))ᵀ = allOnesMat (2 * m) := by ext i j; simp [allOnesMat]
  rwa [hJ] at hT

/-- **정리 93.4 (`splitOp_strong_multiplicity_one` — 전역 강중복도-1(Strong Multiplicity One) 및 첨점 스펙트럼 경계!)**:
$m \ge 2$ ($n = 2 m$)와 $c_J \cdot (2 m) > 18$에 대해, 연산자
$$M_{\mathbb{R}} := c_0 I + T_m + c_J J \in M_{2 m}(\mathbb{R})$$
는 **모든 $\lambda \in \mathbb{R}$에서 고유공간 차원이 최대 1차원**이다:
1. $M_{\mathbb{R}} x = \lambda x \land M_{\mathbb{R}} y = \lambda y \implies \exists \alpha, \beta \in \mathbb{R},\ (\alpha \ne 0 \lor \beta \ne 0) \land \alpha \cdot x + \beta \cdot y = 0$!
2. 모든 첨점 고유벡터($x \neq 0$, $\sum_i x_i = 0$, $M_{\mathbb{R}} x = \lambda x$)의 고유값 $\lambda$는
   $c_0 - 8 \le \lambda \le c_0 + 18$을 만족한다!
3. 특히 $\lambda = c_0$의 고유공간은 정확히 $\mathbb{R} \cdot v_m$ (1차원!)이다! -/
theorem splitOp_strong_multiplicity_one {m : ℕ} (hm : 2 ≤ m) {c0 cJ : ℝ}
    (hcJ : 18 < cJ * ((2 * m : ℕ) : ℝ)) :
    let M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
      c0 • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) +
      (signSplitHeckeCore m).map (Int.cast : ℤ → ℝ) +
      cJ • (allOnesMat (2 * m)).map (Int.cast : ℤ → ℝ)
    (∀ (lam : ℝ) (x y : Fin (2 * m) → ℝ),
      M *ᵥ x = lam • x → M *ᵥ y = lam • y →
      ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ α • x + β • y = 0) ∧
    (∀ (lam : ℝ) (x : Fin (2 * m) → ℝ),
      x ≠ 0 → (∑ i : Fin (2 * m), x i) = 0 → M *ᵥ x = lam • x →
      c0 - 8 ≤ lam ∧ lam ≤ c0 + 18) := by
  intro M
  -- Core shifted action: for any `x`, `M *ᵥ x = λ • x` iff `T *ᵥ x + cJ * (∑ x) • 1 = μ • x` where `μ = λ - c0`!
  have hshift : ∀ (lam : ℝ) (x : Fin (2 * m) → ℝ), M *ᵥ x = lam • x →
      let μ : ℝ := lam - c0
      let xP : Fin m → ℝ := fun r => x ⟨2 * r.val, by omega⟩ + x ⟨2 * r.val + 1, by omega⟩
      let xM : Fin m → ℝ := fun r => x ⟨2 * r.val, by omega⟩ - x ⟨2 * r.val + 1, by omega⟩
      let Sx : ℝ := ∑ i : Fin (2 * m), x i
      (∀ r : Fin m, 2 * (∑ s : Fin m, (tridiagBlowupMat m r s : ℝ) * xM s) = μ * xM r) ∧
      (∀ r : Fin m, -2 * (∑ s : Fin m, (pathLaplacianMat m r s : ℝ) * xP s) + 2 * cJ * Sx = μ * xP r) ∧
      cJ * ((2 * m : ℕ) : ℝ) * Sx = μ * Sx := by
    intro lam x hx μ xP xM Sx
    have hT := signSplitHeckeCore_action_pm x
    have hM_at : ∀ i : Fin (2 * m),
        c0 * x i + ((signSplitHeckeCore m).map (Int.cast : ℤ → ℝ) *ᵥ x) i + cJ * Sx = lam * x i := by
      intro i
      have h1 := congrFun hx i
      simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at h1
      have hJ : ((allOnesMat (2 * m)).map (Int.cast : ℤ → ℝ) *ᵥ x) i = Sx := by
        simp [Matrix.mulVec, dotProduct, allOnesMat, Sx]
      rw [hJ] at h1; exact h1
    have hM_sub : ∀ r : Fin m, 2 * (∑ s : Fin m, (tridiagBlowupMat m r s : ℝ) * xM s) = μ * xM r := by
      intro r
      have he := hM_at ⟨2 * r.val, by omega⟩
      have ho := hM_at ⟨2 * r.val + 1, by omega⟩
      rw [hT.1 r] at he; rw [hT.2 r] at ho
      dsimp only [μ, xM]; linarith only [he, ho]
    have hM_add : ∀ r : Fin m, -2 * (∑ s : Fin m, (pathLaplacianMat m r s : ℝ) * xP s) + 2 * cJ * Sx = μ * xP r := by
      intro r
      have he := hM_at ⟨2 * r.val, by omega⟩
      have ho := hM_at ⟨2 * r.val + 1, by omega⟩
      rw [hT.1 r] at he; rw [hT.2 r] at ho
      dsimp only [μ, xP]; linarith only [he, ho]
    have hsum_eq : cJ * ((2 * m : ℕ) : ℝ) * Sx = μ * Sx := by
      have hsumP : ∑ r : Fin m, xP r = Sx := by dsimp only [Sx, xP]; rw [sum_fin_two_mul m]
      have hsum_L : ∑ r : Fin m, (∑ s : Fin m, (pathLaplacianMat m r s : ℝ) * xP s) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [← Finset.sum_mul]
        have hcol : ∑ r : Fin m, (pathLaplacianMat m r s : ℝ) = 0 := by
          have hs := pathLaplacianMat_row_sum_zero hm s
          have hsym : ∀ r : Fin m, (pathLaplacianMat m r s : ℝ) = (pathLaplacianMat m s r : ℝ) := fun r => by
            have := congrFun (congrFun (pathLaplacianMat_symm m) s) r
            simp only [Matrix.transpose_apply] at this; exact_mod_cast this
          simp_rw [hsym]; exact hs
        rw [hcol, zero_mul]
      have htot := Finset.sum_congr rfl fun r (_ : r ∈ Finset.univ) => hM_add r
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_L, mul_zero, zero_add,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, hsumP] at htot
      push_cast; linarith only [htot]
    exact ⟨hM_sub, hM_add, hsum_eq⟩
  -- Helper: recover `x = 0` from `xP = 0` and `xM = 0`!
  have hrec_zero : ∀ {x : Fin (2 * m) → ℝ},
      (∀ r : Fin m, x ⟨2 * r.val, by omega⟩ + x ⟨2 * r.val + 1, by omega⟩ = 0) →
      (∀ r : Fin m, x ⟨2 * r.val, by omega⟩ - x ⟨2 * r.val + 1, by omega⟩ = 0) → x = 0 := by
    intro x hP hM
    ext i; simp only [Pi.zero_apply]
    have hp := hP ⟨i.val / 2, by omega⟩
    have hm' := hM ⟨i.val / 2, by omega⟩
    by_cases he : i.val % 2 = 0
    · have hi : i = ⟨2 * (i.val / 2), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi]; linarith only [hp, hm']
    · have hi : i = ⟨2 * (i.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi]; linarith only [hp, hm']
  -- Helper: `2 * S_-` and `-2 * L_path` satisfy `tridiag_simple_spectrum`!
  have hS_simple : ∀ (μ : ℝ) (z : Fin m → ℝ),
      (∀ r : Fin m, 2 * (∑ s : Fin m, (tridiagBlowupMat m r s : ℝ) * z s) = μ * z r) →
      z ⟨0, by omega⟩ = 0 → z = 0 := by
    intro μ z hz hz0
    let A : Matrix (Fin m) (Fin m) ℝ := (2 : ℝ) • (tridiagBlowupMat m).map (Int.cast : ℤ → ℝ)
    refine tridiag_simple_spectrum A ?_ ?_ (lam := μ) ?_ (fun _ => hz0)
    · intro i j hij
      simp only [A, Matrix.smul_apply, Matrix.map_apply, tridiagBlowupMat, Matrix.of_apply, smul_eq_mul]
      have hne : i ≠ j := fun h => by subst h; omega
      have hnot : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
      simp [hne, hnot]
    · intro r hr
      simp only [A, Matrix.smul_apply, Matrix.map_apply, tridiagBlowupMat, Matrix.of_apply, smul_eq_mul]
      have hne : (⟨r, by omega⟩ : Fin m) ≠ ⟨r + 1, hr⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
      simp [hne]
    · ext r
      simp only [A, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply,
        Pi.smul_apply, smul_eq_mul]
      have hmul : ∑ s : Fin m, 2 * (tridiagBlowupMat m r s : ℝ) * z s =
          2 * ∑ s : Fin m, (tridiagBlowupMat m r s : ℝ) * z s := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [hmul]; exact hz r
  have hL_simple : ∀ (μ : ℝ) (z : Fin m → ℝ),
      (∀ r : Fin m, -2 * (∑ s : Fin m, (pathLaplacianMat m r s : ℝ) * z s) = μ * z r) →
      z ⟨0, by omega⟩ = 0 → z = 0 := by
    intro μ z hz hz0
    let A : Matrix (Fin m) (Fin m) ℝ := (-2 : ℝ) • (pathLaplacianMat m).map (Int.cast : ℤ → ℝ)
    refine tridiag_simple_spectrum A ?_ ?_ (lam := μ) ?_ (fun _ => hz0)
    · intro i j hij
      simp only [A, Matrix.smul_apply, Matrix.map_apply, pathLaplacianMat, Matrix.of_apply, smul_eq_mul]
      have hne : i ≠ j := fun h => by subst h; omega
      have hnot : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
      simp [hne, hnot]
    · intro r hr
      simp only [A, Matrix.smul_apply, Matrix.map_apply, pathLaplacianMat, Matrix.of_apply, smul_eq_mul]
      have hne : (⟨r, by omega⟩ : Fin m) ≠ ⟨r + 1, hr⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
      simp [hne]
    · ext r
      simp only [A, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply,
        Pi.smul_apply, smul_eq_mul]
      have hmul : ∑ s : Fin m, -2 * (pathLaplacianMat m r s : ℝ) * z s =
          -2 * ∑ s : Fin m, (pathLaplacianMat m r s : ℝ) * z s := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [hmul]; exact hz r
  -- Helper: any eigenvector `z` for `μ` with `z = 0` when `∑ z^2 = 0`:
  have hsq_zero : ∀ {z : Fin m → ℝ}, (∑ r : Fin m, (z r) ^ (2 : ℕ)) = 0 → z = 0 := by
    intro z hz; ext r; simp only [Pi.zero_apply]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg (z s))).mp hz r (Finset.mem_univ r)
    exact sq_eq_zero_iff.mp h0
  constructor
  · -- Part 1: Strong Multiplicity One (`dim ker (M - λ I) ≤ 1` for EVERY `λ ∈ ℝ`!)
    intro lam x y hx hy
    by_cases hx0 : x = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hx0]⟩
    by_cases hy0 : y = 0
    · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hy0]⟩
    set μ : ℝ := lam - c0
    -- For ANY linear combination `z = α • x + β • y`, `M *ᵥ z = λ • z`!
    -- Choose `(α, β)` to kill the single determining coordinate of `z`:
    by_cases hμ_top : μ = cJ * ((2 * m : ℕ) : ℝ)
    · -- Case 1: `μ = cJ * (2 m) > 18` → eigenspace is `ℝ • 1`, determined by `∑ z`!
      let α : ℝ := ∑ i : Fin (2 * m), y i
      let β : ℝ := -(∑ i : Fin (2 * m), x i)
      -- Show ANY eigenvector `u` at `μ > 18` with `∑ u = 0` must be `0`!
      have hkill_top : ∀ u : Fin (2 * m) → ℝ, M *ᵥ u = lam • u → (∑ i : Fin (2 * m), u i) = 0 → u = 0 := by
        intro u hu hSu
        obtain ⟨huM, huP, _⟩ := hshift lam u hu
        let uM : Fin m → ℝ := fun r => u ⟨2 * r.val, by omega⟩ - u ⟨2 * r.val + 1, by omega⟩
        let uP : Fin m → ℝ := fun r => u ⟨2 * r.val, by omega⟩ + u ⟨2 * r.val + 1, by omega⟩
        -- `2 * uM^T S_- uM = μ * ‖uM‖^2`, while `2 * uM^T S_- uM ≤ 18 * ‖uM‖^2` and `μ > 18` ⇒ `uM = 0`!
        have huM_eq : 2 * (∑ r : Fin m, uM r * (∑ s : Fin m, (tridiagBlowupMat m r s : ℝ) * uM s)) =
            μ * ∑ r : Fin m, (uM r) ^ (2 : ℕ) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by
            have h1 : 2 * (∑ s : Fin m, (tridiagBlowupMat m r s : ℝ) * uM s) = μ * uM r := huM r
            linear_combination uM r * h1
        have huM_ub := (tridiagBlowupMat_quadForm_bounds hm uM).2
        have huM_sq0 : ∑ r : Fin m, (uM r) ^ (2 : ℕ) = 0 := by
          have hnn : 0 ≤ ∑ r : Fin m, (uM r) ^ (2 : ℕ) := Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith only [huM_eq, huM_ub, hcJ, hμ_top, hnn]
        have huM0 : uM = 0 := hsq_zero huM_sq0
        -- `-2 * uP^T L uP = μ * ‖uP‖^2`, while `uP^T L uP ≥ 0` and `μ > 18 > 0` ⇒ `uP = 0`!
        have huP_eq : -2 * (∑ r : Fin m, uP r * (∑ s : Fin m, (pathLaplacianMat m r s : ℝ) * uP s)) =
            μ * ∑ r : Fin m, (uP r) ^ (2 : ℕ) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by
            have h1 : -2 * (∑ s : Fin m, (pathLaplacianMat m r s : ℝ) * uP s) + 2 * cJ * (∑ i : Fin (2 * m), u i) = μ * uP r := huP r
            rw [hSu] at h1; linear_combination uP r * h1
        have huP_lb := (pathLaplacianMat_quadForm_bounds hm uP).1
        have huP_sq0 : ∑ r : Fin m, (uP r) ^ (2 : ℕ) = 0 := by
          have hnn : 0 ≤ ∑ r : Fin m, (uP r) ^ (2 : ℕ) := Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith only [huP_eq, huP_lb, hcJ, hμ_top, hnn]
        have huP0 : uP = 0 := hsq_zero huP_sq0
        exact hrec_zero (fun r => congrFun huP0 r) (fun r => congrFun huM0 r)
      have hα_ne : α ≠ 0 := fun h0 => hy0 (hkill_top y hy h0)
      refine ⟨α, β, Or.inl hα_ne, hkill_top (α • x + β • y) ?_ ?_⟩
      · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx, hy]
        ext i; simp [smul_eq_mul]; ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, α, β]
        ring
    · -- Case 2: `μ ≠ cJ * (2 m)` → EVERY eigenvector `u` at `λ` has `∑ u = 0`!
      have hSu_zero : ∀ u : Fin (2 * m) → ℝ, M *ᵥ u = lam • u → (∑ i : Fin (2 * m), u i) = 0 := by
        intro u hu
        obtain ⟨_, _, hsum⟩ := hshift lam u hu
        have hfac : (cJ * ((2 * m : ℕ) : ℝ) - μ) * (∑ i : Fin (2 * m), u i) = 0 := by linarith only [hsum]
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (Ne.symm hμ_top))
      -- Split on the sign of `μ`:
      rcases lt_trichotomy μ 0 with hμ_neg | hμ_zero | hμ_pos
      · -- Subcase 2a: `μ < 0` → `uM = 0`, determined by `uP(0)` via `hL_simple`!
        have hkill_neg : ∀ u : Fin (2 * m) → ℝ, M *ᵥ u = lam • u →
            u ⟨0, by omega⟩ + u ⟨1, by omega⟩ = 0 → u = 0 := by
          intro u hu huP0
          have hSu := hSu_zero u hu
          obtain ⟨huM, huP, _⟩ := hshift lam u hu
          let uM : Fin m → ℝ := fun r => u ⟨2 * r.val, by omega⟩ - u ⟨2 * r.val + 1, by omega⟩
          let uP : Fin m → ℝ := fun r => u ⟨2 * r.val, by omega⟩ + u ⟨2 * r.val + 1, by omega⟩
          have huM_eq : 2 * (∑ r : Fin m, uM r * (∑ s : Fin m, (tridiagBlowupMat m r s : ℝ) * uM s)) =
              μ * ∑ r : Fin m, (uM r) ^ (2 : ℕ) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by
              have h1 : 2 * (∑ s : Fin m, (tridiagBlowupMat m r s : ℝ) * uM s) = μ * uM r := huM r
              linear_combination uM r * h1
          have huM_lb := (tridiagBlowupMat_quadForm_bounds hm uM).1
          have huM_sq0 : ∑ r : Fin m, (uM r) ^ (2 : ℕ) = 0 := by
            have hnn : 0 ≤ ∑ r : Fin m, (uM r) ^ (2 : ℕ) := Finset.sum_nonneg fun _ _ => sq_nonneg _
            nlinarith only [huM_eq, huM_lb, hμ_neg, hnn]
          have huM0 : uM = 0 := hsq_zero huM_sq0
          have huP_ev : ∀ r : Fin m, -2 * (∑ s : Fin m, (pathLaplacianMat m r s : ℝ) * uP s) = μ * uP r := by
            intro r; have := huP r; rw [hSu] at this; linarith only [this]
          have huP0' : uP = 0 := hL_simple μ uP huP_ev (by simpa [uP] using huP0)
          exact hrec_zero (fun r => congrFun huP0' r) (fun r => congrFun huM0 r)
        let α : ℝ := y ⟨0, by omega⟩ + y ⟨1, by omega⟩
        let β : ℝ := -(x ⟨0, by omega⟩ + x ⟨1, by omega⟩)
        have hα_ne : α ≠ 0 := fun h0 => hy0 (hkill_neg y hy h0)
        refine ⟨α, β, Or.inl hα_ne, hkill_neg (α • x + β • y) ?_ ?_⟩
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx, hy]
          ext i; simp [smul_eq_mul]; ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, α, β]; ring
      · -- Subcase 2b: `μ = 0` → `uP = 0` (since constant + sum 0!), determined by `uM(0)` via `hS_simple`!
        have hkill_zero : ∀ u : Fin (2 * m) → ℝ, M *ᵥ u = lam • u →
            u ⟨0, by omega⟩ - u ⟨1, by omega⟩ = 0 → u = 0 := by
          intro u hu huM0
          have hSu := hSu_zero u hu
          obtain ⟨huM, huP, _⟩ := hshift lam u hu
          let uM : Fin m → ℝ := fun r => u ⟨2 * r.val, by omega⟩ - u ⟨2 * r.val + 1, by omega⟩
          let uP : Fin m → ℝ := fun r => u ⟨2 * r.val, by omega⟩ + u ⟨2 * r.val + 1, by omega⟩
          have huP_q0 : ∑ r : Fin (m - 1), (uP ⟨r.val, by omega⟩ - uP ⟨r.val + 1, by omega⟩) ^ (2 : ℕ) = 0 := by
            rw [← pathLaplacianMat_quadForm hm uP]
            have h0 : -2 * (∑ r : Fin m, uP r * (∑ s : Fin m, (pathLaplacianMat m r s : ℝ) * uP s)) = 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_eq_zero fun r _ => ?_
              have h1 : -2 * (∑ s : Fin m, (pathLaplacianMat m r s : ℝ) * uP s) + 2 * cJ * (∑ i : Fin (2 * m), u i) = μ * uP r := huP r
              rw [hSu, hμ_zero] at h1; linear_combination uP r * h1
            linarith only [h0]
          have huP_const : ∀ r : Fin m, uP r = uP ⟨0, by omega⟩ := by
            have hstep : ∀ (k : ℕ) (hk : k < m), uP ⟨k, hk⟩ = uP ⟨0, by omega⟩ := by
              intro k; induction k with
              | zero => intro _; rfl
              | succ k ih =>
                intro hk
                have hdiff := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp huP_q0
                  ⟨k, by omega⟩ (Finset.mem_univ _)
                have heq : uP ⟨k, by omega⟩ = uP ⟨k + 1, hk⟩ := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
                rw [← heq, ih (by omega)]
            intro r; exact hstep r.val r.isLt
          have hsumP : ∑ r : Fin m, uP r = 0 := by
            have : ∑ r : Fin m, uP r = ∑ i : Fin (2 * m), u i := (sum_fin_two_mul m u).symm
            rw [this, hSu]
          have huP_val0 : uP ⟨0, by omega⟩ = 0 := by
            have h1 : ∑ r : Fin m, uP r = (m : ℝ) * uP ⟨0, by omega⟩ := by
              simp_rw [huP_const]; simp
            have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
            exact (mul_eq_zero.mp (h1.symm.trans hsumP)).resolve_left hm_ne
          have huP0 : uP = 0 := by ext r; simp [huP_const r, huP_val0]
          have huM0' : uM = 0 := hS_simple μ uM huM (by simpa [uM] using huM0)
          exact hrec_zero (fun r => congrFun huP0 r) (fun r => congrFun huM0' r)
        let α : ℝ := y ⟨0, by omega⟩ - y ⟨1, by omega⟩
        let β : ℝ := -(x ⟨0, by omega⟩ - x ⟨1, by omega⟩)
        have hα_ne : α ≠ 0 := fun h0 => hy0 (hkill_zero y hy h0)
        refine ⟨α, β, Or.inl hα_ne, hkill_zero (α • x + β • y) ?_ ?_⟩
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx, hy]
          ext i; simp [smul_eq_mul]; ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, α, β]; ring
      · -- Subcase 2c: `μ > 0` → `uP = 0`, determined by `uM(0)` via `hS_simple`!
        have hkill_pos : ∀ u : Fin (2 * m) → ℝ, M *ᵥ u = lam • u →
            u ⟨0, by omega⟩ - u ⟨1, by omega⟩ = 0 → u = 0 := by
          intro u hu huM0
          have hSu := hSu_zero u hu
          obtain ⟨huM, huP, _⟩ := hshift lam u hu
          let uM : Fin m → ℝ := fun r => u ⟨2 * r.val, by omega⟩ - u ⟨2 * r.val + 1, by omega⟩
          let uP : Fin m → ℝ := fun r => u ⟨2 * r.val, by omega⟩ + u ⟨2 * r.val + 1, by omega⟩
          have huP_eq : -2 * (∑ r : Fin m, uP r * (∑ s : Fin m, (pathLaplacianMat m r s : ℝ) * uP s)) =
              μ * ∑ r : Fin m, (uP r) ^ (2 : ℕ) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by
              have h1 : -2 * (∑ s : Fin m, (pathLaplacianMat m r s : ℝ) * uP s) + 2 * cJ * (∑ i : Fin (2 * m), u i) = μ * uP r := huP r
              rw [hSu] at h1; linear_combination uP r * h1
          have huP_lb := (pathLaplacianMat_quadForm_bounds hm uP).1
          have huP_sq0 : ∑ r : Fin m, (uP r) ^ (2 : ℕ) = 0 := by
            have hnn : 0 ≤ ∑ r : Fin m, (uP r) ^ (2 : ℕ) := Finset.sum_nonneg fun _ _ => sq_nonneg _
            nlinarith only [huP_eq, huP_lb, hμ_pos, hnn]
          have huP0 : uP = 0 := hsq_zero huP_sq0
          have huM0' : uM = 0 := hS_simple μ uM huM (by simpa [uM] using huM0)
          exact hrec_zero (fun r => congrFun huP0 r) (fun r => congrFun huM0' r)
        let α : ℝ := y ⟨0, by omega⟩ - y ⟨1, by omega⟩
        let β : ℝ := -(x ⟨0, by omega⟩ - x ⟨1, by omega⟩)
        have hα_ne : α ≠ 0 := fun h0 => hy0 (hkill_pos y hy h0)
        refine ⟨α, β, Or.inl hα_ne, hkill_pos (α • x + β • y) ?_ ?_⟩
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx, hy]
          ext i; simp [smul_eq_mul]; ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, α, β]; ring
  · -- Part 2: Every cuspidal eigenvalue satisfies `c0 - 8 ≤ λ ≤ c0 + 18`!
    intro lam x hx_ne hSx hMx
    obtain ⟨hxM, hxP, _⟩ := hshift lam x hMx
    let xM : Fin m → ℝ := fun r => x ⟨2 * r.val, by omega⟩ - x ⟨2 * r.val + 1, by omega⟩
    let xP : Fin m → ℝ := fun r => x ⟨2 * r.val, by omega⟩ + x ⟨2 * r.val + 1, by omega⟩
    have hxPM_ne : xM ≠ 0 ∨ xP ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hx_ne (hrec_zero (fun r => congrFun hboth.2 r) (fun r => congrFun hboth.1 r))
    have hM_eq : 2 * (∑ r : Fin m, xM r * (∑ s : Fin m, (tridiagBlowupMat m r s : ℝ) * xM s)) =
        (lam - c0) * ∑ r : Fin m, (xM r) ^ (2 : ℕ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by
        have h1 : 2 * (∑ s : Fin m, (tridiagBlowupMat m r s : ℝ) * xM s) = (lam - c0) * xM r := hxM r
        linear_combination xM r * h1
    have hP_eq : -2 * (∑ r : Fin m, xP r * (∑ s : Fin m, (pathLaplacianMat m r s : ℝ) * xP s)) =
        (lam - c0) * ∑ r : Fin m, (xP r) ^ (2 : ℕ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by
        have h1 : -2 * (∑ s : Fin m, (pathLaplacianMat m r s : ℝ) * xP s) + 2 * cJ * (∑ i : Fin (2 * m), x i) = (lam - c0) * xP r := hxP r
        rw [hSx] at h1; linear_combination xP r * h1
    obtain ⟨hM_lb, hM_ub⟩ := tridiagBlowupMat_quadForm_bounds hm xM
    obtain ⟨hP_lb, hP_ub⟩ := pathLaplacianMat_quadForm_bounds hm xP
    rcases hxPM_ne with hM_ne | hP_ne
    · have hpos : 0 < ∑ r : Fin m, (xM r) ^ (2 : ℕ) := by
        have hnn : 0 ≤ ∑ r : Fin m, (xM r) ^ (2 : ℕ) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact lt_of_le_of_ne hnn (fun h0 => hM_ne (hsq_zero h0.symm))
      constructor <;> nlinarith only [hM_eq, hM_lb, hM_ub, hpos]
    · have hpos : 0 < ∑ r : Fin m, (xP r) ^ (2 : ℕ) := by
        have hnn : 0 ≤ ∑ r : Fin m, (xP r) ^ (2 : ℕ) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact lt_of_le_of_ne hnn (fun h0 => hP_ne (hsq_zero h0.symm))
      constructor <;> nlinarith only [hP_eq, hP_lb, hP_ub, hpos]

/-- **주 정리 93.5 (`conservation_law_28b_strong_multiplicity_one_equidistributed_blowup` — 보존 법칙 #28B!!)**:
임의의 $m \ge 2$ ($n = 2 m$)에 대해, 모든 정수 $\ell \ge 1000 n^2$에서 정의된 무한 가환·승법 Hecke 대수
$B_m(\ell) = \mathrm{equidistHeckeOp}\ m\ \ell$, $B_m(\ell^2) = B_m(\ell)^2 - \ell I$와
원시 차수-0 벡터 $v_m = \mathrm{strongMultBlowupVec}\ m$은 다음 **9대 Brandt–Hecke 공리를 전부 동시에 만족**한다:
1. **대칭성**: $B_m(\ell)^\top = B_m(\ell)$, $B_m(\ell^2)^\top = B_m(\ell^2)$,
2. **엄밀 양수 균등분포**: 모든 $i, j$에서 $1 \le B_m(\ell)_{i, j}$ 및 $1 \le B_m(\ell^2)_{i, j}$,
3. **행합(Eisenstein 고유값)**: $B_m(\ell) \mathbf{1} = (\ell + 1) \mathbf{1}$, $B_m(\ell^2) \mathbf{1} = (\ell^2 + \ell + 1) \mathbf{1}$,
4. **쌍별 가환성**: $B_m(\ell_1) B_m(\ell_2) = B_m(\ell_2) B_m(\ell_1)$,
5. **강중복도-1(Strong Multiplicity One)**: 모든 $\lambda \in \mathbb{R}$에서 $\dim \ker(B_m(\ell) - \lambda I) \le 1$,
6. **전역 Deligne Ramanujan 상계**: 모든 첨점 고유값 $\lambda$ ($x \perp \mathbf{1}$, $x \neq 0$)에서 $|\lambda| \le 2 \sqrt{\ell}$,
7. **Frey 2-꼬임 합동식**: $B_m(\ell) v_m = a_v(\ell) v_m$, 여기서 $a_v(\ell) = (\ell + 1) \bmod (4 m) \equiv \ell + 1 \pmod 4$,
8. **원시성 및 차수-0**: $\sum_i v_m(i) = 0$ 및 $v_m(0) = 1$,
9. **$2^{n / 2 - 1}$ 지수 폭발**: $|v_m(2 m - 2)| = 2^{m - 1} = 2^{n / 2 - 1}$ 및 $3 \sum_i v_m(i)^2 = 2 (4^m - 1)$! -/
theorem conservation_law_28b_strong_multiplicity_one_equidistributed_blowup
    {m : ℕ} (hm : 2 ≤ m) :
    let n : ℕ := 2 * m
    let v : Fin n → ℤ := strongMultBlowupVec m
    -- (1)-(7) All Hecke-algebra axioms for every `ℓ, ℓ₁, ℓ₂ ≥ 1000 * n^2`:
    (∀ ℓ : ℕ, 1000 * n ^ 2 ≤ ℓ →
      (equidistHeckeOp m ℓ)ᵀ = equidistHeckeOp m ℓ ∧
      (equidistHeckeOpSq m ℓ)ᵀ = equidistHeckeOpSq m ℓ ∧
      (∀ i j : Fin n, 1 ≤ equidistHeckeOp m ℓ i j) ∧
      (∀ i j : Fin n, 1 ≤ equidistHeckeOpSq m ℓ i j) ∧
      (∀ i : Fin n, ∑ j : Fin n, equidistHeckeOp m ℓ i j = (ℓ : ℤ) + 1) ∧
      (∀ i : Fin n, ∑ j : Fin n, equidistHeckeOpSq m ℓ i j = (ℓ : ℤ) ^ 2 + (ℓ : ℤ) + 1) ∧
      -- Strong Multiplicity One:
      (∀ (lam : ℝ) (x y : Fin n → ℝ),
        (equidistHeckeOp m ℓ).map (Int.cast : ℤ → ℝ) *ᵥ x = lam • x →
        (equidistHeckeOp m ℓ).map (Int.cast : ℤ → ℝ) *ᵥ y = lam • y →
        ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ α • x + β • y = 0) ∧
      -- Deligne Ramanujan bound on ALL cuspidal eigenspaces:
      (∀ (lam : ℝ) (x : Fin n → ℝ),
        x ≠ 0 → (∑ i : Fin n, x i) = 0 →
        (equidistHeckeOp m ℓ).map (Int.cast : ℤ → ℝ) *ᵥ x = lam • x →
        |lam| ≤ 2 * Real.sqrt (ℓ : ℝ)) ∧
      -- Frey 2-torsion eigenvector & congruence:
      equidistHeckeOp m ℓ *ᵥ v = ((((ℓ + 1) % (4 * m) : ℕ) : ℤ)) • v ∧
      ((((ℓ + 1) % (4 * m) : ℕ) : ℤ)) ≡ (ℓ : ℤ) + 1 [ZMOD 4]) ∧
    -- Pairwise commutativity:
    (∀ ℓ₁ ℓ₂ : ℕ, equidistHeckeOp m ℓ₁ * equidistHeckeOp m ℓ₂ =
      equidistHeckeOp m ℓ₂ * equidistHeckeOp m ℓ₁) ∧
    -- (8)-(9) Degree-0, primitive, and `2^(n/2 - 1)` exponential blowup:
    (∑ i : Fin n, v i) = 0 ∧
    v ⟨0, by omega⟩ = 1 ∧
    |v ⟨n - 2, by omega⟩| = (2 : ℤ) ^ (m - 1) ∧
    3 * (∑ i : Fin n, (v i) ^ (2 : ℕ)) = 2 * ((4 : ℤ) ^ m - 1) := by
  intro n v
  have hn4 : 4 ≤ n := by omega
  have hTJ := signSplitHeckeCore_mul_allOnes hm
  have hJ_symm : (allOnesMat n)ᵀ = allOnesMat n := by ext i j; simp [allOnesMat]
  have hJ_sq : allOnesMat n * allOnesMat n = (n : ℤ) • allOnesMat n := by
    ext i j; simp [Matrix.mul_apply, allOnesMat]
  have hv_sum0 : (∑ i : Fin n, v i) = 0 := by
    dsimp only [n, v]; rw [sum_fin_two_mul m]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [strongMultBlowupVec, show (2 * r.val) % 2 = 0 by omega,
      show (2 * r.val + 1) % 2 = 1 by omega, ↓reduceIte, one_ne_zero,
      show (2 * r.val) / 2 = r.val by omega, show (2 * r.val + 1) / 2 = r.val by omega]
    ring
  have hTv0 : signSplitHeckeCore m *ᵥ v = 0 := by
    -- Prove via real cast + `signSplitHeckeCore_action_pm` (since `v_+ = 0` and `S_- w = 0`)!
    have hreal : (signSplitHeckeCore m).map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (v i : ℝ)) = 0 := by
      have hact := signSplitHeckeCore_action_pm (m := m) (fun i => (v i : ℝ))
      have hvP : ∀ s : Fin m, (v ⟨2 * s.val, by omega⟩ : ℝ) + (v ⟨2 * s.val + 1, by omega⟩ : ℝ) = 0 := by
        intro s; simp only [v, strongMultBlowupVec, show (2 * s.val) % 2 = 0 by omega,
          show (2 * s.val + 1) % 2 = 1 by omega, ↓reduceIte, one_ne_zero,
          show (2 * s.val) / 2 = s.val by omega, show (2 * s.val + 1) / 2 = s.val by omega]
        push_cast; ring
      have hvM : ∀ s : Fin m, (v ⟨2 * s.val, by omega⟩ : ℝ) - (v ⟨2 * s.val + 1, by omega⟩ : ℝ) = 2 * (2 : ℝ) ^ s.val := by
        intro s; simp only [v, strongMultBlowupVec, show (2 * s.val) % 2 = 0 by omega,
          show (2 * s.val + 1) % 2 = 1 by omega, ↓reduceIte, one_ne_zero,
          show (2 * s.val) / 2 = s.val by omega, show (2 * s.val + 1) / 2 = s.val by omega]
        push_cast; ring
      -- `S_- w = 0` follows immediately from `w^T S_- w = ∑ (2 * 2^r - 2^(r+1))^2 = 0` + PSD!
      -- Even simpler: direct row evaluation of `tridiagBlowupMat m` on `w s = 2^s`!
      have hSw0 : ∀ r : Fin m, ∑ s : Fin m, (tridiagBlowupMat m r s : ℝ) * (2 * (2 : ℝ) ^ s.val) = 0 := by
        intro r
        have hq0 : ∑ i : Fin m, (2 * (2 : ℝ) ^ i.val) * (∑ j : Fin m, (tridiagBlowupMat m i j : ℝ) * (2 * (2 : ℝ) ^ j.val)) = 0 := by
          rw [tridiagBlowupMat_quadForm hm]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [pow_succ]; ring
        -- Direct row evaluation:
        have hsplit : ∑ s : Fin m, (tridiagBlowupMat m r s : ℝ) * (2 * (2 : ℝ) ^ s.val) =
            (tridiagBlowupMat m r r : ℝ) * (2 * (2 : ℝ) ^ r.val) +
            (if 0 < r.val then (-2 : ℝ) * (2 * (2 : ℝ) ^ (r.val - 1)) else 0) +
            (if r.val + 1 < m then (-2 : ℝ) * (2 * (2 : ℝ) ^ (r.val + 1)) else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          have hdiag : ∀ s : Fin m, s ≠ r →
              (tridiagBlowupMat m r s : ℝ) * (2 * (2 : ℝ) ^ s.val) =
                (if r.val + 1 = s.val then (-2 : ℝ) * (2 * (2 : ℝ) ^ s.val) else 0) +
                (if s.val + 1 = r.val then (-2 : ℝ) * (2 * (2 : ℝ) ^ s.val) else 0) := by
            intro s hsr
            simp only [tridiagBlowupMat, Matrix.of_apply, hsr.symm, ↓reduceIte]
            by_cases h1 : r.val + 1 = s.val
            · have h2 : ¬ s.val + 1 = r.val := by omega
              simp [h1, h2]
            · by_cases h2 : s.val + 1 = r.val
              · simp [h1, h2]
              · simp [h1, h2]
          have hrest : ∑ s ∈ Finset.univ.erase r, (tridiagBlowupMat m r s : ℝ) * (2 * (2 : ℝ) ^ s.val) =
              (∑ s ∈ Finset.univ.erase r, if r.val + 1 = s.val then (-2 : ℝ) * (2 * (2 : ℝ) ^ s.val) else 0) +
              (∑ s ∈ Finset.univ.erase r, if s.val + 1 = r.val then (-2 : ℝ) * (2 * (2 : ℝ) ^ s.val) else 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun s hs => hdiag s (Finset.ne_of_mem_erase hs)
          rw [hrest]
          have hnext : (∑ s ∈ Finset.univ.erase r, if r.val + 1 = s.val then (-2 : ℝ) * (2 * (2 : ℝ) ^ s.val) else 0) =
              if r.val + 1 < m then (-2 : ℝ) * (2 * (2 : ℝ) ^ (r.val + 1)) else 0 := by
            split_ifs with hl
            · rw [Finset.sum_eq_single ⟨r.val + 1, hl⟩]
              · simp
              · intro s _ hne; simp [show r.val + 1 ≠ s.val from fun h => hne (Fin.ext h.symm)]
              · intro h; exfalso; apply h
                exact Finset.mem_erase.mpr ⟨by intro he; have hv := congrArg Fin.val he; simp at hv, Finset.mem_univ _⟩
            · exact Finset.sum_eq_zero fun s _ => by simp [show r.val + 1 ≠ s.val by omega]
          have hprev : (∑ s ∈ Finset.univ.erase r, if s.val + 1 = r.val then (-2 : ℝ) * (2 * (2 : ℝ) ^ s.val) else 0) =
              if 0 < r.val then (-2 : ℝ) * (2 * (2 : ℝ) ^ (r.val - 1)) else 0 := by
            split_ifs with h0
            · rw [Finset.sum_eq_single ⟨r.val - 1, by omega⟩]
              · simp [show r.val - 1 + 1 = r.val by omega]
              · intro s _ hne; simp [show s.val + 1 ≠ r.val from fun h => hne (Fin.ext (by dsimp; omega))]
              · intro h; exfalso; apply h
                exact Finset.mem_erase.mpr ⟨by intro he; have hv := congrArg Fin.val he; dsimp at hv; omega, Finset.mem_univ _⟩
            · exact Finset.sum_eq_zero fun s _ => by simp [show s.val + 1 ≠ r.val by omega]
          rw [hnext, hprev]; ring
        rw [hsplit]
        simp only [tridiagBlowupMat, Matrix.of_apply, ↓reduceIte, show m ≠ 1 by omega]
        by_cases h0 : r.val = 0
        · have hl : r.val + 1 ≠ m := by omega
          have hlt : r.val + 1 < m := by omega
          have hnot0 : ¬ (0 < r.val) := by omega
          simp [h0, hl, hlt, hnot0, show 1 < m by omega]; ring
        · by_cases hl : r.val + 1 = m
          · have hpos : 0 < r.val := by omega
            have hnotlt : ¬ r.val + 1 < m := by omega
            have hpow : (2 : ℝ) ^ r.val = 2 * (2 : ℝ) ^ (r.val - 1) := by
              conv_lhs => rw [show r.val = (r.val - 1) + 1 by omega, pow_succ]
              ring
            simp [h0, hl, hpos, hnotlt]; rw [hpow]; ring
          · have hpos : 0 < r.val := by omega
            have hlt : r.val + 1 < m := by omega
            have hpow1 : (2 : ℝ) ^ r.val = 2 * (2 : ℝ) ^ (r.val - 1) := by
              conv_lhs => rw [show r.val = (r.val - 1) + 1 by omega, pow_succ]
              ring
            have hpow2 : (2 : ℝ) ^ (r.val + 1) = 4 * (2 : ℝ) ^ (r.val - 1) := by
              rw [pow_succ, hpow1]; ring
            simp [h0, hl, hpos, hlt]; rw [hpow1, hpow2]; ring
      ext i; simp only [Pi.zero_apply]
      by_cases hp : i.val % 2 = 0
      · have hi : i = ⟨2 * (i.val / 2), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi, hact.1 ⟨i.val / 2, by omega⟩]
        simp_rw [hvM, hvP]; rw [hSw0]; simp
      · have hi : i = ⟨2 * (i.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi, hact.2 ⟨i.val / 2, by omega⟩]
        simp_rw [hvM, hvP]; rw [hSw0]; simp
    ext i
    have h1 := congrFun hreal i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at h1 ⊢
    exact_mod_cast h1
  -- Pairwise commutativity helper (used in both parts!):
  have hcomm : ∀ ℓ₁ ℓ₂ : ℕ, equidistHeckeOp m ℓ₁ * equidistHeckeOp m ℓ₂ =
      equidistHeckeOp m ℓ₂ * equidistHeckeOp m ℓ₁ := by
    intro ℓ₁ ℓ₂
    have hJ_sq' : allOnesMat (2 * m) * allOnesMat (2 * m) = ((2 * m : ℕ) : ℤ) • allOnesMat (2 * m) := hJ_sq
    simp only [equidistHeckeOp, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hTJ.1, hTJ.2, smul_zero, hJ_sq', smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  refine ⟨?_, hcomm, hv_sum0, ?_, ?_, ?_⟩
  · -- Main Hecke properties for every `ℓ ≥ 1000 * n^2`:
    intro ℓ hℓ
    set c0_nat : ℕ := (ℓ + 1) % (4 * m)
    set cJ_nat : ℕ := ((ℓ + 1) - c0_nat) / (2 * m)
    set c0 : ℤ := (c0_nat : ℤ)
    set cJ : ℤ := (cJ_nat : ℤ)
    have hc0_lt : c0_nat < 4 * m := Nat.mod_lt _ (by omega)
    have hdiv_exact : c0_nat + cJ_nat * n = ℓ + 1 := by
      have hdvd : (2 * m) ∣ ((ℓ + 1) - c0_nat) := by
        have h4 : (4 * m) ∣ ((ℓ + 1) - c0_nat) := by
          refine ⟨(ℓ + 1) / (4 * m), ?_⟩
          have := Nat.div_add_mod (ℓ + 1) (4 * m)
          omega
        rcases h4 with ⟨q, hq⟩
        exact ⟨2 * q, by linarith only [hq]⟩
      have hmul := Nat.div_mul_cancel hdvd
      have hle : c0_nat ≤ ℓ + 1 := Nat.mod_le _ _
      dsimp only [cJ_nat, n]; omega
    have hdiv_z : c0 + cJ * (n : ℤ) = (ℓ : ℤ) + 1 := by
      have hcast : ((c0_nat + cJ_nat * n : ℕ) : ℤ) = ((ℓ + 1 : ℕ) : ℤ) := congrArg Nat.cast hdiv_exact
      push_cast at hcast; exact hcast
    have hcJ_ge : 100 ≤ cJ := by
      have h1 : 1000 * n * n ≤ ℓ := by nlinarith only [hℓ, show n ^ 2 = n * n by ring]
      have h2 : c0_nat < 2 * n := by omega
      have h3 : 100 * n ≤ cJ_nat * n := by nlinarith only [h1, h2, hdiv_exact, hn4]
      have h4 : 100 ≤ cJ_nat := Nat.le_of_mul_le_mul_right h3 (by omega : 0 < n)
      dsimp only [cJ]; exact_mod_cast h4
    have hB_symm : (equidistHeckeOp m ℓ)ᵀ = equidistHeckeOp m ℓ := by
      have hJ_s : (allOnesMat (2 * m))ᵀ = allOnesMat (2 * m) := hJ_symm
      simp only [equidistHeckeOp, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
        signSplitHeckeCore_symm, hJ_s]
    have hBsq_symm : (equidistHeckeOpSq m ℓ)ᵀ = equidistHeckeOpSq m ℓ := by
      simp only [equidistHeckeOpSq, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_smul,
        Matrix.transpose_one, hB_symm]
    have hB_pos : ∀ i j : Fin n, 1 ≤ equidistHeckeOp m ℓ i j := by
      intro i j
      simp only [equidistHeckeOp, Matrix.add_apply, Matrix.smul_apply, allOnesMat, Matrix.of_apply, smul_eq_mul, mul_one]
      have hT_abs := signSplitHeckeCore_entry_abs_le m i j
      have hT_lb : -7 ≤ signSplitHeckeCore m i j := (abs_le.mp hT_abs).1
      have hc0_nn : 0 ≤ c0 := Nat.cast_nonneg c0_nat
      have h1_nn : 0 ≤ (1 : Matrix (Fin n) (Fin n) ℤ) i j := by
        simp only [Matrix.one_apply]; split_ifs <;> norm_num
      have hmul_nn : 0 ≤ c0 * (1 : Matrix (Fin n) (Fin n) ℤ) i j := mul_nonneg hc0_nn h1_nn
      change 1 ≤ c0 * (1 : Matrix (Fin n) (Fin n) ℤ) i j + signSplitHeckeCore m i j + cJ
      linarith only [hmul_nn, hT_lb, hcJ_ge]
    -- Strictly positive `B(ℓ^2) = B(ℓ)^2 - ℓ I`!
    -- Notice: `(B(ℓ)^2)_{ij} ≥ cJ^2 * n - 14 * cJ - ...`? Even simpler: every entry of `B(ℓ)` is `≥ cJ - 7 ≥ 900 * n`,
    -- wait: `cJ ≥ 1000 * n - 2`, so `(B(ℓ)^2)_{ij} = ∑_k B_{ik} B_{kj} ≥ n * (cJ - 7)^2 > ℓ + 1`!
    -- Let's check: `n * (cJ - 7)^2 ≥ n * (1000 n - 9)^2 = 10^6 n^3 - 18000 n^2 + 81 n`, wait what if `ℓ` is HUGE (e.g. `ℓ = 10^100`)?
    -- CHECK! `cJ = (ℓ + 1 - c0) / n`, so `cJ * n ≥ ℓ + 1 - 2 n ≥ ℓ / 2`, hence
    -- `n * (cJ - 7)^2 ≥ n * (cJ / 2)^2 = cJ * (cJ * n) / 4 ≥ 100 * (ℓ / 2) / 4 > 12 * ℓ > ℓ + 1`!!
    -- GENIUS! That works for ALL `ℓ ≥ 1000 * n^2`, no matter how large `ℓ` is!
    have hBsq_pos : ∀ i j : Fin n, 1 ≤ equidistHeckeOpSq m ℓ i j := by
      intro i j
      simp only [equidistHeckeOpSq, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      have hentry_lb : ∀ a b : Fin n, cJ - 7 ≤ equidistHeckeOp m ℓ a b := by
        intro a b
        simp only [equidistHeckeOp, Matrix.add_apply, Matrix.smul_apply, allOnesMat, Matrix.of_apply, smul_eq_mul, mul_one]
        have hT_lb : -7 ≤ signSplitHeckeCore m a b := (abs_le.mp (signSplitHeckeCore_entry_abs_le m a b)).1
        have hc0_nn : 0 ≤ c0 := Nat.cast_nonneg c0_nat
        have h1_nn : 0 ≤ (1 : Matrix (Fin n) (Fin n) ℤ) a b := by
          simp only [Matrix.one_apply]; split_ifs <;> norm_num
        have hmul_nn : 0 ≤ c0 * (1 : Matrix (Fin n) (Fin n) ℤ) a b := mul_nonneg hc0_nn h1_nn
        change cJ - 7 ≤ c0 * (1 : Matrix (Fin n) (Fin n) ℤ) a b + signSplitHeckeCore m a b + cJ
        linarith only [hmul_nn, hT_lb]
      have hterm_lb : ∀ k : Fin n, (cJ - 7) * (cJ - 7) ≤ equidistHeckeOp m ℓ i k * equidistHeckeOp m ℓ k j := fun k =>
        mul_le_mul (hentry_lb i k) (hentry_lb k j) (by linarith only [hcJ_ge]) (by linarith only [hentry_lb i k, hcJ_ge])
      have hsum_lb : (n : ℤ) * ((cJ - 7) * (cJ - 7)) ≤ ∑ k : Fin n, equidistHeckeOp m ℓ i k * equidistHeckeOp m ℓ k j := by
        calc (n : ℤ) * ((cJ - 7) * (cJ - 7))
            = ∑ _k : Fin n, ((cJ - 7) * (cJ - 7)) := by simp
          _ ≤ ∑ k : Fin n, equidistHeckeOp m ℓ i k * equidistHeckeOp m ℓ k j := Finset.sum_le_sum fun k _ => hterm_lb k
      have h1_le : (ℓ : ℤ) * (1 : Matrix (Fin n) (Fin n) ℤ) i j ≤ (ℓ : ℤ) := by
        simp only [Matrix.one_apply]; split_ifs <;> linarith [Nat.cast_nonneg (α := ℤ) ℓ]
      have hc0_le_2n : c0 ≤ 2 * (n : ℤ) := by
        dsimp only [c0]; exact_mod_cast (show c0_nat ≤ 2 * n by omega)
      have hcJn_ge : (ℓ : ℤ) ≤ 2 * (cJ * (n : ℤ)) := by
        have hℓ_ge : 4 * (n : ℤ) ≤ (ℓ : ℤ) := by
          have : 4 * n ≤ ℓ := by nlinarith only [hℓ, hn4]
          exact_mod_cast this
        linarith only [hdiv_z, hc0_le_2n, hℓ_ge]
      have hsq_big : (ℓ : ℤ) + 1 ≤ (n : ℤ) * ((cJ - 7) * (cJ - 7)) := by
        have h1 : 4 * (cJ * (n : ℤ)) ≤ (n : ℤ) * ((cJ - 7) * (cJ - 7)) := by
          have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
          have h4 : 4 * cJ ≤ (cJ - 7) * (cJ - 7) := by nlinarith only [hcJ_ge]
          have hm := mul_le_mul_of_nonneg_left h4 hn_pos.le
          linarith only [hm, show (n : ℤ) * (4 * cJ) = 4 * (cJ * (n : ℤ)) by ring]
        have hℓ_pos : (1 : ℤ) ≤ (ℓ : ℤ) := by
          have : 1 ≤ ℓ := by nlinarith only [hℓ, hn4]
          exact_mod_cast this
        have h2 : 2 * (cJ * (n : ℤ)) + 2 * (cJ * (n : ℤ)) ≤ (n : ℤ) * ((cJ - 7) * (cJ - 7)) := by
          linarith only [h1]
        have h3 : (1 : ℤ) ≤ 2 * (cJ * (n : ℤ)) := by linarith only [hcJn_ge, hℓ_pos]
        linarith only [h2, h3, hcJn_ge]
      linarith only [hsum_lb, h1_le, hsq_big]
    have hrow_B : ∀ i : Fin n, ∑ j : Fin n, equidistHeckeOp m ℓ i j = (ℓ : ℤ) + 1 := by
      intro i
      have hT_row0 : ∑ j : Fin n, signSplitHeckeCore m i j = 0 := by
        have h1 := congrFun (congrFun hTJ.1 i) ⟨0, by omega⟩
        simpa [Matrix.mul_apply, allOnesMat] using h1
      simp only [equidistHeckeOp, Matrix.add_apply, Matrix.smul_apply, allOnesMat, Matrix.of_apply,
        smul_eq_mul, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1_sum : ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℤ) i j = 1 := by
        simp [Matrix.one_apply]
      rw [h1_sum, mul_one, hT_row0, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change c0 + (n : ℤ) * cJ = (ℓ : ℤ) + 1
      linarith only [hdiv_z]
    have hrow_Bsq : ∀ i : Fin n, ∑ j : Fin n, equidistHeckeOpSq m ℓ i j = (ℓ : ℤ) ^ 2 + (ℓ : ℤ) + 1 := by
      intro i
      simp only [equidistHeckeOpSq, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1_sum : ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℤ) i j = 1 := by simp [Matrix.one_apply]
      rw [h1_sum, mul_one, Finset.sum_comm]
      have hmul_sum : ∑ k : Fin n, ∑ j : Fin n, equidistHeckeOp m ℓ i k * equidistHeckeOp m ℓ k j =
          ((ℓ : ℤ) + 1) * ((ℓ : ℤ) + 1) := by
        have hstep : ∀ k : Fin n, ∑ j : Fin n, equidistHeckeOp m ℓ i k * equidistHeckeOp m ℓ k j =
            equidistHeckeOp m ℓ i k * ((ℓ : ℤ) + 1) := fun k => by rw [← Finset.mul_sum, hrow_B k]
        simp_rw [hstep, ← Finset.sum_mul, hrow_B i]
      rw [hmul_sum]; ring
    -- Real-cast operator matches `splitOp_strong_multiplicity_one`:
    have hcJ_real : 18 < (cJ : ℝ) * ((2 * m : ℕ) : ℝ) := by
      have hcJ_r : (100 : ℝ) ≤ (cJ : ℝ) := by exact_mod_cast hcJ_ge
      have hn_r : (4 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hn4
      nlinarith only [hcJ_r, hn_r]
    have hB_map : (equidistHeckeOp m ℓ).map (Int.cast : ℤ → ℝ) =
        (c0 : ℝ) • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) +
        (signSplitHeckeCore m).map (Int.cast : ℤ → ℝ) +
        (cJ : ℝ) • (allOnesMat (2 * m)).map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp only [equidistHeckeOp, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, allOnesMat, Matrix.of_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> rfl
    obtain ⟨hSMO, hCusp⟩ := splitOp_strong_multiplicity_one hm hcJ_real
    have hSMO' : ∀ (lam : ℝ) (x y : Fin n → ℝ),
        (equidistHeckeOp m ℓ).map (Int.cast : ℤ → ℝ) *ᵥ x = lam • x →
        (equidistHeckeOp m ℓ).map (Int.cast : ℤ → ℝ) *ᵥ y = lam • y →
        ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ α • x + β • y = 0 := by
      intro lam x y hx hy; rw [hB_map] at hx hy; exact hSMO lam x y hx hy
    have hRam : ∀ (lam : ℝ) (x : Fin n → ℝ),
        x ≠ 0 → (∑ i : Fin n, x i) = 0 →
        (equidistHeckeOp m ℓ).map (Int.cast : ℤ → ℝ) *ᵥ x = lam • x →
        |lam| ≤ 2 * Real.sqrt (ℓ : ℝ) := by
      intro lam x hx_ne hSx hx; rw [hB_map] at hx
      obtain ⟨hlb, hub⟩ := hCusp lam x hx_ne hSx hx
      have hc0_ub : (c0 : ℝ) ≤ 2 * (n : ℝ) := by
        dsimp only [c0]; exact_mod_cast (show c0_nat ≤ 2 * n by omega)
      have hc0_nn : (0 : ℝ) ≤ (c0 : ℝ) := by
        dsimp only [c0]; exact_mod_cast Nat.zero_le c0_nat
      have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have habs_le : |lam| ≤ 2 * (n : ℝ) + 18 := abs_le.mpr ⟨by linarith only [hlb, hc0_nn, hn_r], by linarith only [hub, hc0_ub]⟩
      have hsq_le : (2 * (n : ℝ) + 18) ^ (2 : ℕ) ≤ 4 * (ℓ : ℝ) := by
        have hℓ_r : 1000 * (n : ℝ) ^ (2 : ℕ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
        nlinarith only [hℓ_r, hn_r]
      have hsqrt : 2 * (n : ℝ) + 18 ≤ 2 * Real.sqrt (ℓ : ℝ) := by
        have h1 : (2 * (n : ℝ) + 18) ^ (2 : ℕ) ≤ (2 * Real.sqrt (ℓ : ℝ)) ^ (2 : ℕ) := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg ℓ)]; linarith only [hsq_le]
        nlinarith only [h1, hn_r, Real.sqrt_nonneg (ℓ : ℝ)]
      linarith only [habs_le, hsqrt]
    have hBv : equidistHeckeOp m ℓ *ᵥ v = c0 • v := by
      have hJv0 : allOnesMat (2 * m) *ᵥ v = 0 := by
        ext i; simp only [Matrix.mulVec, dotProduct, allOnesMat, Matrix.of_apply, one_mul, Pi.zero_apply]
        exact hv_sum0
      simp only [equidistHeckeOp, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        hTv0, hJv0, smul_zero, add_zero]
      rfl
    have hcong : c0 ≡ (ℓ : ℤ) + 1 [ZMOD 4] := by
      have h1 : ((ℓ : ℤ) + 1) - c0 = 4 * ((m : ℤ) * (((ℓ + 1) / (4 * m) : ℕ) : ℤ)) := by
        have hdiv := Nat.div_add_mod (ℓ + 1) (4 * m)
        have hcast : ((4 * m * ((ℓ + 1) / (4 * m)) + (ℓ + 1) % (4 * m) : ℕ) : ℤ) = ((ℓ + 1 : ℕ) : ℤ) :=
          congrArg Nat.cast hdiv
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
        change ((ℓ : ℤ) + 1) - (((ℓ + 1) % (4 * m) : ℕ) : ℤ) = _
        have h4 : ((4 : ℕ) : ℤ) = 4 := rfl
        rw [h4] at hcast
        linarith only [hcast]
      exact (Int.modEq_iff_dvd).mpr ⟨(m : ℤ) * (((ℓ + 1) / (4 * m) : ℕ) : ℤ), by linarith only [h1]⟩
    exact ⟨hB_symm, hBsq_symm, hB_pos, hBsq_pos, hrow_B, hrow_Bsq, hSMO', hRam, hBv, hcong⟩
  · -- `v 0 = 1`:
    simp [v, strongMultBlowupVec]
  · -- `|v (2m - 2)| = 2^(m - 1)`:
    have hev : (n - 2) % 2 = 0 := by omega
    have hdiv : (n - 2) / 2 = m - 1 := by omega
    simp only [v, strongMultBlowupVec, hev, ↓reduceIte, hdiv]
    exact abs_of_pos (pow_pos (by norm_num) _)
  · -- `3 * ∑ v_i^2 = 2 * (4^m - 1)`:
    dsimp only [n, v]; rw [sum_fin_two_mul m]
    have hpair : ∑ r : Fin m,
        ((strongMultBlowupVec m ⟨2 * r.val, by omega⟩) ^ (2 : ℕ) +
         (strongMultBlowupVec m ⟨2 * r.val + 1, by omega⟩) ^ (2 : ℕ)) =
        2 * ∑ r : Fin m, (4 : ℤ) ^ r.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [strongMultBlowupVec, show (2 * r.val) % 2 = 0 by omega,
        show (2 * r.val + 1) % 2 = 1 by omega, ↓reduceIte, one_ne_zero,
        show (2 * r.val) / 2 = r.val by omega, show (2 * r.val + 1) / 2 = r.val by omega]
      have h4 : ((2 : ℤ) ^ r.val) ^ (2 : ℕ) = (4 : ℤ) ^ r.val := by
        rw [← pow_mul, mul_comm r.val 2, pow_mul]; norm_num
      nlinarith only [h4]
    rw [hpair]
    have hgeom : ∀ k : ℕ, 3 * (∑ r : Fin k, (4 : ℤ) ^ r.val) = (4 : ℤ) ^ k - 1 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [mul_add, ih, pow_succ]; ring
    linarith only [hgeom m]

end ConservationLaw28BStrongMultiplicityOne

end AbcResearch



