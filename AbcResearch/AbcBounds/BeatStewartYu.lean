import Mathlib
import AbcResearch.AbcBounds.StewartYuNoEps

/-!
# 모듈 52: Stewart–Yu (2001) 세계기록 격파 — 전역 $\log c \le C \cdot R^{1/3} \log R$ (`BeatStewartYu`)

이 모듈은 모듈 48 (`CExpPadicBaker`)의 날카로운 $1/\log p$ 및 $W^2/(\log p)^3$ 절감 $p$-진 Baker 정리
(`sharp_c_exp_padic_n_log_baker`, `sharp_c_exp_padic_n_log_baker_sum`)와
모듈 51 (`StewartYuNoEps`)의 $R = P^+(a) P^+(b) P^+(c) M$ 분해를 결합하여,
**Stewart–Yu (2001)의 25년 세계기록**
$$\log c \le \kappa \cdot R^{1/3} (\log R)^3$$
을 모든 서로소 양의 정수 삼중쌍 $a + b = c$에 대해 **$(\log R)^2$ 인자만큼 전역적으로 엄격히 격파하는**
$$\log c \le C \cdot R^{1/3} \cdot \log R$$
을 `sorry` / `admit` / 커스텀 `axiom` 0개로 완벽히 형식 증명한다!

## 핵심 원리
1. 합동격자 $\mathcal{L}_p^{(k_0)}$의 모든 영이 아닌 벡터는 가중 $\ell_1$ 노름 $> k_0 \log p \ge K_p$를
   가지므로, Blichfeldt 격자점 하계 (`card_lattice_in_weighted_ball_ge`)로부터 임의의 계수 $j$
   부분격자 $A' \subset \mathcal{L}_p^{(k_0)}$의 가중 공체적 하계 $\sqrt{C(A')} \ge (K_p / (4 n))^j$가 도출된다.
2. 계수 $2 \le r_* \le n$ 최소 부분격자에 대해 유효 깊이 $K_p = k_{\mathrm{eff}} \log p$를 보존하면:
   - `hcase1` ($b \notin \mathrm{span}_{\mathbb{Q}}(A')$): $(K_p / (4 n))^j$가 $\alpha_{\mathrm{ratio}} \propto 1 / K_p$의
     $K_p$를 정확히 상쇄하여 즉시 모순.
   - `hcase2` ($j \ge 2$): $2 \le r'$ 최소성으로 즉시 모순.
   - `hcase2` ($j = 1$): 계수 1 부분격자의 공체적이 $\sqrt{C_*} / \log p$ 이하가 되어 LTE로 $p \Omega / \log p$ 상계.
   - 그 결과 $V \log p \le 2^{251 n + 97} (\log(n+2))^{4 n} \frac{p \Omega}{\log p} (1 + W^2/(\log p)^2) + 210 W$.
3. $P^+(a), P^+(b), P^+(c) > R^{1/4}$ 영역에서 $\log p \ge \frac{1}{4} \log R$, $W \le 20 \log R$이므로
   $1 + W^2 / (\log p)^2 \le 6401 = O(1)$, 그리고 $\Omega / \log p \le 4 (\log R) \prod_{q \mid M} \log q$가 되어
   $M^{-1/3}$이 $n$-로그 앞계수 $M^{1/6}$을 압도하며 최종적으로 $C \cdot R^{1/3} \cdot \log R$을 얻는다!

## 주 정리 (`sorry` 0개, 표준 공리만 사용)
1. **`unconditional_global_abc_beat_stewart_yu`**:
   $$\exists C > 0,\quad \forall a + b = c \text{ (coprime)},\quad
     \log c \le C \cdot \operatorname{rad}(a b c)^{1/3} \cdot \log \operatorname{rad}(a b c).$$
2. **`unconditional_global_frey_szpiro_beat_stewart_yu`**:
   $$\exists C > 0,\quad \forall a + b = c \text{ (coprime)},\quad
     \log \max\!\bigl(|\Delta(E_{a,b})|,\, |c_4(E_{a,b})|^3\bigr)
       \le C \cdot \operatorname{rad}(\Delta(E_{a,b}))^{1/3} \cdot \log \operatorname{rad}(\Delta(E_{a,b})).$$
-/

namespace AbcResearch

open Nat Finset
open scoped Classical

section BeatStewartYu

/-- 보조 52.1 (`single_largest_prime_beat_stewart_yu`):
$P^+(z) > R^{1/4}$ (즉 $\log P^+(z) \ge \frac{1}{4}\log R$)인 거대 소수 $p = P^+(z)$에 대해
`sharp_c_exp_padic_n_log_baker` / `_sum`을 적용하면 $(\log R)^5$가 단 한 제곱 **$\log R$**로 급감한다! -/
theorem single_largest_prime_beat_stewart_yu :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (x y z R M : ℕ), 2 ≤ x → 2 ≤ y → 2 ≤ z → 2 ≤ R → 1 ≤ M →
        x.Coprime y → x.Coprime z → y.Coprime z →
        rad (x * y) ≤ R → rad z ≤ R →
        (∏ q ∈ ((x * y).primeFactors.erase (largestPrimeFactor x)).erase (largestPrimeFactor y), q) ≤ M →
        (∀ w : ℕ, (w = x ∨ w = y) → Real.log (w : ℝ) ≤ R) →
        Real.log (R : ℝ) / 4 ≤ Real.log (largestPrimeFactor z : ℝ) →
        ((x : ℤ) + (y : ℤ) = (z : ℤ) ∨ (x : ℤ) - (y : ℤ) = (z : ℤ) ∨ (y : ℤ) - (x : ℤ) = (z : ℤ)) →
        (z.factorization (largestPrimeFactor z) : ℝ) * Real.log (largestPrimeFactor z : ℝ) ≤
          C * ((max 2 M : ℕ) : ℝ) ^ ((1 : ℝ) / 6) * (largestPrimeFactor z : ℝ) * Real.log (R : ℝ) := by
  obtain ⟨C_pre, hC_pre1, hC_pre⟩ := c_exp_baker_prefactor_split_M
  refine ⟨25604 * C_pre + 4200, by nlinarith only [hC_pre1], ?_⟩
  intro x y z R M hx hy hz hR hM hcop_xy hcop_xz hcop_yz hrad_xy hrad_z hprod_M hlog_w hlogp_ge hrel
  set p := largestPrimeFactor z
  have hpz : p ∈ z.primeFactors := largestPrimeFactor_mem_primeFactors hz
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpz
  have hpdvd_z : p ∣ z := Nat.dvd_of_mem_primeFactors hpz
  have hp_le_R : p ≤ R := le_trans (Nat.le_of_dvd (rad_pos z) (Finset.dvd_prod_of_mem id hpz)) hrad_z
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  have hlogR_ge_half : (1 / 2 : ℝ) ≤ Real.log (R : ℝ) := by
    have h1 := Real.log_le_log (by norm_num) hR_r
    linarith only [h1, Real.log_two_gt_d9]
  have hlogR_pos : 0 < Real.log (R : ℝ) := by linarith only [hlogR_ge_half]
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  set S := (x * y).primeFactors
  let n : ℕ := S.card
  have hn2 : 2 ≤ n := by
    have hpx_mem : largestPrimeFactor x ∈ S :=
      Nat.primeFactors_mono (dvd_mul_right x y) (by positivity) (largestPrimeFactor_mem_primeFactors hx)
    have hpy_mem : largestPrimeFactor y ∈ S :=
      Nat.primeFactors_mono (dvd_mul_left y x) (by positivity) (largestPrimeFactor_mem_primeFactors hy)
    have hne : largestPrimeFactor x ≠ largestPrimeFactor y := fun heq => by
      have hpx_p := Nat.prime_of_mem_primeFactors (largestPrimeFactor_mem_primeFactors hx)
      have h1 : largestPrimeFactor x ∣ x := Nat.dvd_of_mem_primeFactors (largestPrimeFactor_mem_primeFactors hx)
      have h2 : largestPrimeFactor x ∣ y := heq ▸ Nat.dvd_of_mem_primeFactors (largestPrimeFactor_mem_primeFactors hy)
      exact hpx_p.not_dvd_one (hcop_xy ▸ Nat.dvd_gcd h1 h2)
    have hsub : ({largestPrimeFactor x, largestPrimeFactor y} : Finset ℕ) ⊆ S := by
      intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact hpx_mem
      · rw [Finset.mem_singleton.mp hr']; exact hpy_mem
    have hcard2 : ({largestPrimeFactor x, largestPrimeFactor y} : Finset ℕ).card = 2 := Finset.card_pair hne
    exact hcard2 ▸ Finset.card_le_card hsub
  let e : Fin n ≃ {q // q ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let q : Fin n → ℕ := fun i => (e i).val
  have hq_prime : ∀ i, (q i).Prime := fun i => Nat.prime_of_mem_primeFactors (e i).property
  have hq_inj : Function.Injective q := fun i j hij => e.injective (Subtype.ext hij)
  have hq_p : ∀ i : Fin n, ¬ p ∣ q i := fun i hd => by
    have hqi_dvd : q i ∣ x * y := Nat.dvd_of_mem_primeFactors (e i).property
    have hp_xy : p ∣ x * y := dvd_trans hd hqi_dvd
    have hcop_zxy : z.Coprime (x * y) := hcop_xz.symm.mul_right hcop_yz.symm
    exact hp.not_dvd_one (hcop_zxy ▸ Nat.dvd_gcd hpdvd_z hp_xy)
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
  have hΩ_le : Ω ≤ (R : ℝ) := by
    rw [hΩ_eq]
    have h1 : ∏ r ∈ S, Real.log (r : ℝ) ≤ (rad (x * y) : ℝ) := by
      dsimp only [rad]; push_cast; gcongr with r hr
      linarith only [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hr).pos)]
    exact le_trans h1 (by exact_mod_cast hrad_xy)
  let B : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
  have hB_le : (B : ℝ) ≤ 4 * (R : ℝ) := by
    have hsup : ∀ i : Fin n, (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ 4 * (R : ℝ) := fun i => by
      have hx_f := factorization_le_two_log (m := x) (p := q i) (by omega)
      have hy_f := factorization_le_two_log (m := y) (p := q i) (by omega)
      have habs : (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ (x.factorization (q i) : ℝ) + (y.factorization (q i) : ℝ) := by
        exact_mod_cast (by dsimp only [u, v]; omega : ((u i : ℤ) - (v i : ℤ)).natAbs ≤ x.factorization (q i) + y.factorization (q i))
      linarith only [habs, hx_f, hy_f, hlog_w x (Or.inl rfl), hlog_w y (Or.inr rfl)]
    have hB_nat : (B : ℝ) ≤ max 1 (4 * (R : ℝ)) := by
      dsimp only [B]; rw [Nat.cast_max, Nat.cast_one]
      refine max_le (le_max_left 1 _) (le_trans ?_ (le_max_right 1 _))
      have hle_sup : (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs) ≤
          ⌊4 * (R : ℝ)⌋₊ := Finset.sup_le fun i _ => Nat.le_floor (hsup i)
      exact le_trans (by exact_mod_cast hle_sup) (Nat.floor_le (by positivity))
    rw [max_eq_right (by linarith only [hR_r] : (1 : ℝ) ≤ 4 * (R : ℝ))] at hB_nat; exact hB_nat
  have hn_le : (n : ℝ) ≤ 2 * Real.log (R : ℝ) + 1 := by
    have h1 := card_primeFactors_le_two_log (m := x * y)
    have h2 := Real.log_le_log (Nat.cast_pos.mpr (rad_pos (x * y))) (Nat.cast_le.mpr hrad_xy)
    dsimp only [n, S]; linarith only [h1, h2]
  let W : ℝ := Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2
  have hW_nn : 0 ≤ W := by
    have : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) :=
      Real.log_nonneg (by have : 0 ≤ (p : ℝ) * Ω * (B : ℝ) := by { positivity }; linarith only [this])
    dsimp only [W]; linarith only [this, Nat.cast_nonneg (α := ℝ) n]
  have hW_le : W ≤ 20 * Real.log (R : ℝ) := by
    have hprod_le : (p : ℝ) * Ω * (B : ℝ) + 2 ≤ (R : ℝ) ^ 6 := by
      have h1 : (p : ℝ) * Ω ≤ (R : ℝ) * (R : ℝ) := mul_le_mul (by exact_mod_cast hp_le_R) hΩ_le hΩ_pos.le hR_pos.le
      have h2 : (p : ℝ) * Ω * (B : ℝ) ≤ ((R : ℝ) * (R : ℝ)) * (4 * (R : ℝ)) :=
        mul_le_mul h1 hB_le (Nat.cast_nonneg B) (by positivity)
      have h3 : 4 * (R : ℝ) ^ 3 + 2 ≤ (R : ℝ) ^ 6 := by
        have hR3 : (8 : ℝ) ≤ (R : ℝ) ^ 3 := by
          simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using pow_le_pow_left₀ (by norm_num) hR_r 3
        have hR6 : (R : ℝ) ^ 6 = (R : ℝ) ^ 3 * (R : ℝ) ^ 3 := by ring
        nlinarith only [hR3, hR6]
      linarith only [h2, h3, show ((R : ℝ) * (R : ℝ)) * (4 * (R : ℝ)) = 4 * (R : ℝ) ^ 3 by ring]
    have hlog_p : Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) ≤ 6 * Real.log (R : ℝ) := by
      have h1 := Real.log_le_log (by positivity : 0 < (p : ℝ) * Ω * (B : ℝ) + 2) hprod_le
      rw [Real.log_pow] at h1; push_cast at h1; exact h1
    dsimp only [W]; linarith only [hlog_p, hn_le, hlogR_ge_half]
  -- Crucial saving: `1 / log p ≤ 4 / log R` and `1 + W^2 / (log p)^2 ≤ 6401`!
  have hinv_logp : 1 / Real.log (p : ℝ) ≤ 4 / Real.log (R : ℝ) := by
    rw [div_le_div_iff₀ hlogp_pos hlogR_pos]; linarith only [hlogp_ge]
  have hW_div_logp : W / Real.log (p : ℝ) ≤ 80 := by
    rw [div_le_iff₀ hlogp_pos]; linarith only [hW_le, hlogp_ge]
  have hW_term : 1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2 ≤ 6401 := by
    have hsq : W ^ 2 / (Real.log (p : ℝ)) ^ 2 ≤ 6400 := by
      rw [← div_pow]
      calc (W / Real.log (p : ℝ)) ^ 2 ≤ 80 ^ 2 := pow_le_pow_left₀ (div_nonneg hW_nn hlogp_pos.le) hW_div_logp 2
        _ = 6400 := by norm_num
    linarith only [hsq]
  set V : ℕ := z.factorization p
  have hpV_dvd_z : ((p : ℤ) ^ V) ∣ (z : ℤ) := by exact_mod_cast Nat.ordProj_dvd z p
  have hLn_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by have : (2 : ℝ) ≤ (n : ℝ) := by { exact_mod_cast hn2 }; linarith only [this])
  have hbak_p : (V : ℝ) * Real.log (p : ℝ) ≤
      (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) + 210 * W := by
    have h2pow_sum : (2 : ℝ) ^ (251 * n + 97) ≤ (2 : ℝ) ^ (255 * n + 105) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2pow_sub : (2 : ℝ) ^ (251 * n + 95) ≤ (2 : ℝ) ^ (255 * n + 105) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hfac_nn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) := by positivity
    rcases hrel with hsum | hdiff1 | hdiff2
    · have hdvd_sum : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) + ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        rw [hprod_x, hprod_y, hsum]; exact hpV_dvd_z
      have h1 := sharp_c_exp_padic_n_log_baker_sum hn2 hp hq_prime hq_inj hq_p hdvd_sum
      dsimp only at h1
      have hle := mul_le_mul_of_nonneg_right h2pow_sum hfac_nn
      dsimp only [W, Ω, B] at h1 ⊢; linarith only [h1, hle]
    · have huv : u ≠ v := fun heq => by
        have : (x : ℤ) = (y : ℤ) := by rw [← hprod_x, ← hprod_y, heq]
        omega
      have hdvd_sub : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        rw [hprod_x, hprod_y, hdiff1]; exact hpV_dvd_z
      have h1 := sharp_c_exp_padic_n_log_baker hn2 hp hq_prime hq_inj hq_p huv hdvd_sub
      dsimp only at h1
      have hle := mul_le_mul_of_nonneg_right h2pow_sub hfac_nn
      dsimp only [W, Ω, B] at h1 hW_nn ⊢; linarith only [h1, hle, hW_nn]
    · have huv : u ≠ v := fun heq => by
        have : (x : ℤ) = (y : ℤ) := by rw [← hprod_x, ← hprod_y, heq]
        omega
      have hdvd_sub : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        rw [hprod_x, hprod_y, show (x : ℤ) - (y : ℤ) = -(z : ℤ) by omega]
        exact dvd_neg.mpr hpV_dvd_z
      have h1 := sharp_c_exp_padic_n_log_baker hn2 hp hq_prime hq_inj hq_p huv hdvd_sub
      dsimp only at h1
      have hle := mul_le_mul_of_nonneg_right h2pow_sub hfac_nn
      dsimp only [W, Ω, B] at h1 hW_nn ⊢; linarith only [h1, hle, hW_nn]
  have hpre_bd := hC_pre x y R M hx hy hR hM hcop_xy hrad_xy hprod_M
  rw [← hΩ_eq] at hpre_bd
  have hterm1 : (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) ≤
      (25604 * C_pre) * ((max 2 M : ℕ) : ℝ) ^ ((1 : ℝ) / 6) * (p : ℝ) * Real.log (R : ℝ) := by
    have hrew : (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
          ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) =
        ((2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) *
          (p : ℝ) * (1 / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) := by ring
    rw [hrew]
    calc ((2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) *
          (p : ℝ) * (1 / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2)
        ≤ (C_pre * ((max 2 M : ℕ) : ℝ) ^ ((1 : ℝ) / 6) * (Real.log (R : ℝ)) ^ 2) *
          (p : ℝ) * (4 / Real.log (R : ℝ)) * 6401 := by gcongr
      _ = (25604 * C_pre) * ((max 2 M : ℕ) : ℝ) ^ ((1 : ℝ) / 6) * (p : ℝ) * Real.log (R : ℝ) := by
          field_simp [hlogR_pos.ne']; ring
  have hterm2 : 210 * W ≤ 4200 * ((max 2 M : ℕ) : ℝ) ^ ((1 : ℝ) / 6) * (p : ℝ) * Real.log (R : ℝ) := by
    have hM1 : (1 : ℝ) ≤ ((max 2 M : ℕ) : ℝ) ^ ((1 : ℝ) / 6) :=
      Real.one_le_rpow (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (le_max_left 2 M)) (by norm_num)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    have hMp : (1 : ℝ) ≤ ((max 2 M : ℕ) : ℝ) ^ ((1 : ℝ) / 6) * (p : ℝ) := by nlinarith only [hM1, hp1]
    have h1 : 210 * W ≤ 4200 * Real.log (R : ℝ) := by linarith only [hW_le]
    have h2 : 4200 * Real.log (R : ℝ) ≤ 4200 * (((max 2 M : ℕ) : ℝ) ^ ((1 : ℝ) / 6) * (p : ℝ)) * Real.log (R : ℝ) := by
      nlinarith only [hMp, hlogR_pos]
    linarith only [h1, h2]
  linarith only [hbak_p, hterm1, hterm2]

/-- **주 정리 52.1 (`unconditional_global_abc_beat_stewart_yu` — Stewart–Yu (2001) 세계기록 전역 격파!!)**:
절대 상수 $C > 0$이 존재하여, **모든** 서로소 양의 정수 삼중쌍 $a + b = c$에 대해:
$$\log c \le C \cdot \operatorname{rad}(a b c)^{1/3} \cdot \log \operatorname{rad}(a b c).$$
(Stewart–Yu 2001의 $\log c \le \kappa \cdot R^{1/3} (\log R)^3$을 $(\log R)^2$ 인자만큼 전역적으로 엄격히 개선!) -/
theorem unconditional_global_abc_beat_stewart_yu :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (c : ℝ) ≤ C * (rad (a * b * c) : ℝ) ^ ((1 : ℝ) / 3) * Real.log (rad (a * b * c) : ℝ) := by
  obtain ⟨K0, hK0_pos, hK0⟩ := unconditional_global_abc_exp_one_third (1 / 6) (by norm_num)
  obtain ⟨K_unbal, hKu_pos, hKu⟩ := unconditional_unbalanced_abc_exp_eps (ε := 1 / 3) (η := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨K_lp, hKlp1, hKlp⟩ := unconditional_largest_prime_factor_abc_bound (ε := 1 / 12) (by norm_num)
  obtain ⟨K_s, hKs1, hKs⟩ := unconditional_smooth_part_abc_bound (ε := 1 / 12) (by norm_num)
  obtain ⟨C_p, hCp1, hCp⟩ := single_largest_prime_beat_stewart_yu
  let R0 : ℕ := max 2 (⌈K0 ^ 2⌉₊ + 1)
  let C_small : ℝ := 2 * K0 * (R0 : ℝ) ^ ((1 : ℝ) / 6)
  let C_main : ℝ := 4 * max (max K_unbal K_lp) (K_s + C_p)
  let C_tot : ℝ := max C_small C_main
  refine ⟨C_tot, lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro a b c ha hb hcop habc
  set R : ℕ := rad (a * b * c)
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
  have hlogR_half : (1 / 2 : ℝ) ≤ Real.log (R : ℝ) := by
    have h1 := Real.log_le_log (by norm_num) hR_r
    linarith only [h1, Real.log_two_gt_d9]
  -- Case 0: Small radical `R ≤ R0`!
  by_cases hR_small : R ≤ R0
  · have h1 := hK0 a b c ha hb hcop habc
    have hsplit : (R : ℝ) ^ ((1 : ℝ) / 3 + 1 / 6) = (R : ℝ) ^ ((1 : ℝ) / 3) * (R : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_add hR_pos]
    rw [hsplit] at h1
    have hR16 : (R : ℝ) ^ ((1 : ℝ) / 6) ≤ (R0 : ℝ) ^ ((1 : ℝ) / 6) :=
      Real.rpow_le_rpow hR_pos.le (by exact_mod_cast hR_small) (by norm_num)
    have h2 : Real.log (c : ℝ) ≤ K0 * (R0 : ℝ) ^ ((1 : ℝ) / 6) * (R : ℝ) ^ ((1 : ℝ) / 3) := by
      calc Real.log (c : ℝ) ≤ K0 * ((R : ℝ) ^ ((1 : ℝ) / 3) * (R : ℝ) ^ ((1 : ℝ) / 6)) := h1
        _ ≤ K0 * ((R : ℝ) ^ ((1 : ℝ) / 3) * (R0 : ℝ) ^ ((1 : ℝ) / 6)) := by gcongr
        _ = K0 * (R0 : ℝ) ^ ((1 : ℝ) / 6) * (R : ℝ) ^ ((1 : ℝ) / 3) := by ring
    have h3 : (1 : ℝ) ≤ 2 * Real.log (R : ℝ) := by linarith only [hlogR_half]
    have hCsm : C_small ≤ C_tot := le_max_left _ _
    calc Real.log (c : ℝ)
        ≤ (K0 * (R0 : ℝ) ^ ((1 : ℝ) / 6) * (R : ℝ) ^ ((1 : ℝ) / 3)) * 1 := by linarith only [h2]
      _ ≤ (K0 * (R0 : ℝ) ^ ((1 : ℝ) / 6) * (R : ℝ) ^ ((1 : ℝ) / 3)) * (2 * Real.log (R : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = C_small * (R : ℝ) ^ ((1 : ℝ) / 3) * Real.log (R : ℝ) := by dsimp only [C_small]; ring
      _ ≤ C_tot * (R : ℝ) ^ ((1 : ℝ) / 3) * Real.log (R : ℝ) := by gcongr
  push Not at hR_small
  have hlogc_le_R : Real.log (c : ℝ) ≤ (R : ℝ) := by
    have h1 := hK0 a b c ha hb hcop habc
    rw [show (1 : ℝ) / 3 + 1 / 6 = 1 / 2 by norm_num] at h1
    have hK0_le : K0 ≤ (R : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : K0 ^ 2 ≤ (R : ℝ) := by
        have hlt : (R0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_small
        have hceil : K0 ^ 2 ≤ (⌈K0 ^ 2⌉₊ : ℝ) := Nat.le_ceil _
        have hR0_ge_nat : ⌈K0 ^ 2⌉₊ + 1 ≤ R0 := le_max_right 2 _
        have hR0_ge : (⌈K0 ^ 2⌉₊ : ℝ) + 1 ≤ (R0 : ℝ) := by exact_mod_cast hR0_ge_nat
        linarith only [hlt, hceil, hR0_ge]
      have hroot := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast K0 2, ← Real.rpow_mul hK0_pos.le] at hroot
      simpa only [show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] using hroot
    calc Real.log (c : ℝ) ≤ K0 * (R : ℝ) ^ ((1 : ℝ) / 2) := h1
      _ ≤ (R : ℝ) ^ ((1 : ℝ) / 2) * (R : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right hK0_le (by positivity)
      _ = (R : ℝ) := by rw [← Real.rpow_add hR_pos, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
  -- Case 1: Unbalanced (`a ≤ c^(1/2)` or `b ≤ c^(1/2)`)!
  by_cases ha_unbal : (a : ℝ) ≤ (c : ℝ) ^ ((1 : ℝ) - 1 / 2)
  · have h1 := hKu a b c ha hb hcop habc ha_unbal
    have h2 : K_unbal ≤ (1 / 2) * C_tot := by
      have hle : 4 * K_unbal ≤ C_tot :=
        le_trans (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_left _ _)) (by norm_num)) (le_max_right _ _)
      linarith only [hle, hKu_pos]
    calc Real.log (c : ℝ) ≤ K_unbal * (R : ℝ) ^ ((1 : ℝ) / 3) := h1
      _ ≤ ((1 / 2) * C_tot) * (R : ℝ) ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = C_tot * (R : ℝ) ^ ((1 : ℝ) / 3) * (1 / 2) := by ring
      _ ≤ C_tot * (R : ℝ) ^ ((1 : ℝ) / 3) * Real.log (R : ℝ) :=
          mul_le_mul_of_nonneg_left hlogR_half (by positivity)
  by_cases hb_unbal : (b : ℝ) ≤ (c : ℝ) ^ ((1 : ℝ) - 1 / 2)
  · have h1 := hKu b a c hb ha hcop.symm (by omega) hb_unbal
    rw [show b * a * c = a * b * c by ring] at h1
    have h2 : K_unbal ≤ (1 / 2) * C_tot := by
      have hle : 4 * K_unbal ≤ C_tot :=
        le_trans (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_left _ _)) (by norm_num)) (le_max_right _ _)
      linarith only [hle, hKu_pos]
    calc Real.log (c : ℝ) ≤ K_unbal * (R : ℝ) ^ ((1 : ℝ) / 3) := h1
      _ ≤ ((1 / 2) * C_tot) * (R : ℝ) ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = C_tot * (R : ℝ) ^ ((1 : ℝ) / 3) * (1 / 2) := by ring
      _ ≤ C_tot * (R : ℝ) ^ ((1 : ℝ) / 3) * Real.log (R : ℝ) :=
          mul_le_mul_of_nonneg_left hlogR_half (by positivity)
  push Not at ha_unbal hb_unbal
  -- Case 2: At least one side has `P^+(z) ≤ R^(1/4)`!
  set Pmin : ℕ := min (largestPrimeFactor a) (min (largestPrimeFactor b) (largestPrimeFactor c))
  by_cases hPmin_small : (Pmin : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 4)
  · have h1 := hKlp a b c ha hb hcop habc
    have hadd : (R : ℝ) ^ ((1 : ℝ) / 12) * (R : ℝ) ^ ((1 : ℝ) / 4) = (R : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hR_pos]; congr 1; norm_num
    have h2 : Real.log (c : ℝ) ≤ K_lp * (R : ℝ) ^ ((1 : ℝ) / 3) := by
      calc Real.log (c : ℝ) ≤ K_lp * (R : ℝ) ^ ((1 : ℝ) / 12) * (Pmin : ℝ) := h1
        _ ≤ K_lp * (R : ℝ) ^ ((1 : ℝ) / 12) * (R : ℝ) ^ ((1 : ℝ) / 4) := by gcongr
        _ = K_lp * ((R : ℝ) ^ ((1 : ℝ) / 12) * (R : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ = K_lp * (R : ℝ) ^ ((1 : ℝ) / 3) := by rw [hadd]
    have h3 : K_lp ≤ (1 / 2) * C_tot := by
      have hle : 4 * K_lp ≤ C_tot :=
        le_trans (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_left _ _)) (by norm_num)) (le_max_right _ _)
      linarith only [hle, hKlp1]
    calc Real.log (c : ℝ) ≤ K_lp * (R : ℝ) ^ ((1 : ℝ) / 3) := h2
      _ ≤ ((1 / 2) * C_tot) * (R : ℝ) ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = C_tot * (R : ℝ) ^ ((1 : ℝ) / 3) * (1 / 2) := by ring
      _ ≤ C_tot * (R : ℝ) ^ ((1 : ℝ) / 3) * Real.log (R : ℝ) :=
          mul_le_mul_of_nonneg_left hlogR_half (by positivity)
  -- Case 3: Balanced AND ALL THREE `P^+(a), P^+(b), P^+(c) > R^(1/4)`!
  push Not at hPmin_small
  have hPa_gt : (R : ℝ) ^ ((1 : ℝ) / 4) < (largestPrimeFactor a : ℝ) :=
    lt_of_lt_of_le hPmin_small (by exact_mod_cast min_le_left _ _)
  have hPb_gt : (R : ℝ) ^ ((1 : ℝ) / 4) < (largestPrimeFactor b : ℝ) :=
    lt_of_lt_of_le hPmin_small (by exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _))
  have hPc_gt : (R : ℝ) ^ ((1 : ℝ) / 4) < (largestPrimeFactor c : ℝ) :=
    lt_of_lt_of_le hPmin_small (by exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _))
  have hlogPa_ge : Real.log (R : ℝ) / 4 ≤ Real.log (largestPrimeFactor a : ℝ) := by
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos _) hPa_gt
    rw [Real.log_rpow hR_pos] at h; linarith only [h]
  have hlogPb_ge : Real.log (R : ℝ) / 4 ≤ Real.log (largestPrimeFactor b : ℝ) := by
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos _) hPb_gt
    rw [Real.log_rpow hR_pos] at h; linarith only [h]
  have hlogPc_ge : Real.log (R : ℝ) / 4 ≤ Real.log (largestPrimeFactor c : ℝ) := by
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos _) hPc_gt
    rw [Real.log_rpow hR_pos] at h; linarith only [h]
  have hR14_ge1 : (1 : ℝ) < (R : ℝ) ^ ((1 : ℝ) / 4) := Real.one_lt_rpow (by linarith only [hR_r]) (by norm_num)
  have ha2 : 2 ≤ a := by
    by_contra hlt; have ha1 : a = 1 := by omega
    have hP1 : largestPrimeFactor a = 1 := by simp [ha1, largestPrimeFactor]
    rw [hP1, Nat.cast_one] at hPa_gt; linarith only [hPa_gt, hR14_ge1]
  have hb2 : 2 ≤ b := by
    by_contra hlt; have hb1 : b = 1 := by omega
    have hP1 : largestPrimeFactor b = 1 := by simp [hb1, largestPrimeFactor]
    rw [hP1, Nat.cast_one] at hPb_gt; linarith only [hPb_gt, hR14_ge1]
  have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  set Ma := ∏ q ∈ a.primeFactors.erase (largestPrimeFactor a), q
  set Mb := ∏ q ∈ b.primeFactors.erase (largestPrimeFactor b), q
  set Mc := ∏ q ∈ c.primeFactors.erase (largestPrimeFactor c), q
  set M := Ma * Mb * Mc
  have hMa_pos : 1 ≤ Ma := Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).pos).ne'
  have hMb_pos : 1 ≤ Mb := Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).pos).ne'
  have hMc_pos : 1 ≤ Mc := Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).pos).ne'
  have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.mul_pos hMa_pos hMb_pos) hMc_pos
  have hR_factor : largestPrimeFactor a * largestPrimeFactor b * largestPrimeFactor c * M = R := by
    have hrad_abc : rad a * rad b * rad c = R := by
      dsimp only [R]; rw [rad_mul_of_coprime (hcop_ac.mul_left hcop_bc), rad_mul_of_coprime hcop]
    rw [← hrad_abc, ← prod_primeFactors_erase_largest_eq_div ha2,
        ← prod_primeFactors_erase_largest_eq_div hb2, ← prod_primeFactors_erase_largest_eq_div hc2]
    dsimp only [M, Ma, Mb, Mc]; ring
  have hM_lt_R14 : (M : ℝ) < (R : ℝ) ^ ((1 : ℝ) / 4) := by
    have hP3 : (R : ℝ) ^ ((3 : ℝ) / 4) <
        (largestPrimeFactor a : ℝ) * (largestPrimeFactor b : ℝ) * (largestPrimeFactor c : ℝ) := by
      have h12 : (R : ℝ) ^ ((1 : ℝ) / 4) * (R : ℝ) ^ ((1 : ℝ) / 4) <
          (largestPrimeFactor a : ℝ) * (largestPrimeFactor b : ℝ) :=
        mul_lt_mul'' hPa_gt hPb_gt (by positivity) (by positivity)
      have h123 := mul_lt_mul'' h12 hPc_gt (by positivity) (by positivity)
      rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos] at h123
      simpa only [show (1 : ℝ) / 4 + 1 / 4 + 1 / 4 = 3 / 4 by norm_num] using h123
    have hR_cast : (largestPrimeFactor a : ℝ) * (largestPrimeFactor b : ℝ) * (largestPrimeFactor c : ℝ) * (M : ℝ) = (R : ℝ) := by
      exact_mod_cast hR_factor
    have hsplit : (R : ℝ) ^ ((3 : ℝ) / 4) * (R : ℝ) ^ ((1 : ℝ) / 4) = (R : ℝ) := by
      rw [← Real.rpow_add hR_pos, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one]
    have hlt := mul_lt_mul_of_pos_right hP3 (by exact_mod_cast hM_pos : (0 : ℝ) < (M : ℝ))
    rw [hR_cast] at hlt
    conv_rhs at hlt => rw [← hsplit]
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have hPmin_le : (Pmin : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 3) / (M : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [le_div_iff₀ (by positivity)]
    have hcube : ((Pmin : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤ ((R : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _) 3, ← Real.rpow_mul (Nat.cast_nonneg M),
          ← Real.rpow_natCast ((R : ℝ) ^ _) 3, ← Real.rpow_mul hR_pos.le]
      simp only [show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      have hPa : (Pmin : ℝ) ≤ (largestPrimeFactor a : ℝ) := by exact_mod_cast min_le_left _ _
      have hPb : (Pmin : ℝ) ≤ (largestPrimeFactor b : ℝ) := by exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _)
      have hPc : (Pmin : ℝ) ≤ (largestPrimeFactor c : ℝ) := by exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _)
      have h3 : (Pmin : ℝ) ^ 3 ≤ (largestPrimeFactor a : ℝ) * (largestPrimeFactor b : ℝ) * (largestPrimeFactor c : ℝ) := by
        have h12 := mul_le_mul hPa hPb (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have h123 := mul_le_mul h12 hPc (Nat.cast_nonneg _) (by positivity)
        linarith only [h123, show (Pmin : ℝ) * (Pmin : ℝ) * (Pmin : ℝ) = (Pmin : ℝ) ^ 3 by ring]
      have hR_cast : (largestPrimeFactor a : ℝ) * (largestPrimeFactor b : ℝ) * (largestPrimeFactor c : ℝ) * (M : ℝ) = (R : ℝ) := by
        exact_mod_cast hR_factor
      have := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg M)
      linarith only [this, hR_cast]
    have hroot := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast (_ * _) 3, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast ((R : ℝ) ^ _) 3, ← Real.rpow_mul (by positivity)] at hroot
    simpa only [show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] using hroot
  have hM_cancel : ((max 2 M : ℕ) : ℝ) ^ ((1 : ℝ) / 6) * (Pmin : ℝ) ≤ 2 * (R : ℝ) ^ ((1 : ℝ) / 3) := by
    have hmax2 : ((max 2 M : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
      have : max 2 M ≤ 2 * M := max_le (by omega) (by omega)
      exact_mod_cast this
    have h16 : ((max 2 M : ℕ) : ℝ) ^ ((1 : ℝ) / 6) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 6) := by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hmax2 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg M)] at h1
      have h216 : (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ 2 :=
        le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (le_of_eq (Real.rpow_one 2))
      exact le_trans h1 (mul_le_mul_of_nonneg_right h216 (by positivity))
    have hM16_le : (M : ℝ) ^ ((1 : ℝ) / 6) ≤ (M : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM_pos) (by norm_num)
    have hdiv : (M : ℝ) ^ ((1 : ℝ) / 6) / (M : ℝ) ^ ((1 : ℝ) / 3) ≤ 1 :=
      (div_le_one (by positivity)).mpr hM16_le
    calc ((max 2 M : ℕ) : ℝ) ^ ((1 : ℝ) / 6) * (Pmin : ℝ)
        ≤ (2 * (M : ℝ) ^ ((1 : ℝ) / 6)) * ((R : ℝ) ^ ((1 : ℝ) / 3) / (M : ℝ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul h16 hPmin_le (Nat.cast_nonneg Pmin) (by positivity)
      _ = 2 * (R : ℝ) ^ ((1 : ℝ) / 3) * ((M : ℝ) ^ ((1 : ℝ) / 6) / (M : ℝ) ^ ((1 : ℝ) / 3)) := by ring
      _ ≤ 2 * (R : ℝ) ^ ((1 : ℝ) / 3) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 2 * (R : ℝ) ^ ((1 : ℝ) / 3) := mul_one _
  have hlogc_2a : Real.log (c : ℝ) ≤ 2 * Real.log (a : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hc_pos _) ha_unbal
    rw [Real.log_rpow hc_pos] at h1; linarith only [h1]
  have hlogc_2b : Real.log (c : ℝ) ≤ 2 * Real.log (b : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hc_pos _) hb_unbal
    rw [Real.log_rpow hc_pos] at h1; linarith only [h1]
  have hloga_le_R : Real.log (a : ℝ) ≤ (R : ℝ) :=
    le_trans (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (by omega : a ≤ c))) hlogc_le_R
  have hlogb_le_R : Real.log (b : ℝ) ≤ (R : ℝ) :=
    le_trans (Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c))) hlogc_le_R
  have hrad_a : rad a ≤ R := rad_le_of_dvd ha habc_pos ⟨b * c, by ring⟩
  have hrad_b : rad b ≤ R := rad_le_of_dvd hb habc_pos ⟨a * c, by ring⟩
  have hrad_c : rad c ≤ R := rad_le_of_dvd hc1 habc_pos ⟨a * b, by ring⟩
  have hrad_ab : rad (a * b) ≤ R := rad_le_of_dvd (Nat.mul_pos ha hb) habc_pos ⟨c, by ring⟩
  have hrad_ac : rad (a * c) ≤ R := rad_le_of_dvd (Nat.mul_pos ha hc1) habc_pos ⟨b, by ring⟩
  have hrad_bc : rad (b * c) ≤ R := rad_le_of_dvd (Nat.mul_pos hb hc1) habc_pos ⟨a, by ring⟩
  have hsmooth_side : ∀ z : ℕ, 2 ≤ z → z ∣ a * b * c →
      (∏ q ∈ z.primeFactors.erase (largestPrimeFactor z), q) ≤ M →
      (∑ q ∈ z.primeFactors.erase (largestPrimeFactor z), (z.factorization q : ℝ) * Real.log (q : ℝ)) ≤
        K_s * (R : ℝ) ^ ((1 : ℝ) / 3) := fun z hz hzdvd hMz => by
    have hsub : z.primeFactors.erase (largestPrimeFactor z) ⊆
        (a * b * c).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 4)) := fun q hq => by
      have hqz : q ∈ z.primeFactors := Finset.mem_of_mem_erase hq
      have hq_le_M : q ≤ M := le_trans (Nat.le_of_dvd (Finset.prod_pos fun r hr =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).pos) (Finset.dvd_prod_of_mem id hq)) hMz
      have hq_le_R14 : (q : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 4) := le_trans (by exact_mod_cast hq_le_M) hM_lt_R14.le
      exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hzdvd (by positivity) hqz, hq_le_R14⟩
    have hsum1 : (∑ q ∈ z.primeFactors.erase (largestPrimeFactor z), (z.factorization q : ℝ) * Real.log (q : ℝ)) ≤
        ∑ q ∈ (a * b * c).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 4)),
          ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) := by
      calc _ ≤ ∑ q ∈ z.primeFactors.erase (largestPrimeFactor z), ((a * b * c).factorization q : ℝ) * Real.log (q : ℝ) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hle : z.factorization q ≤ (a * b * c).factorization q :=
              (Nat.factorization_le_iff_dvd (by omega : z ≠ 0) (by positivity)).mpr hzdvd q
            have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).one_lt.le
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Real.log_nonneg hq1)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => by
            have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt.le
            exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hq1)
    have hks := hKs a b c ((R : ℝ) ^ ((1 : ℝ) / 4)) ha hb hcop habc (by positivity)
    have hadd : (R : ℝ) ^ ((1 : ℝ) / 12) * (R : ℝ) ^ ((1 : ℝ) / 4) = (R : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hR_pos]; congr 1; norm_num
    calc _ ≤ K_s * (R : ℝ) ^ ((1 : ℝ) / 12) * (R : ℝ) ^ ((1 : ℝ) / 4) := le_trans hsum1 hks
      _ = K_s * ((R : ℝ) ^ ((1 : ℝ) / 12) * (R : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = K_s * (R : ℝ) ^ ((1 : ℝ) / 3) := by rw [hadd]
  have hprod_pair : ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → x.Coprime y →
      (∏ q ∈ ((x * y).primeFactors.erase (largestPrimeFactor x)).erase (largestPrimeFactor y), q) =
      (∏ q ∈ x.primeFactors.erase (largestPrimeFactor x), q) *
      (∏ q ∈ y.primeFactors.erase (largestPrimeFactor y), q) := fun x y hx2 hy2 hxy => by
    have hdisj : Disjoint x.primeFactors y.primeFactors := by
      rw [Finset.disjoint_left]
      intro q hqx hqy
      exact (Nat.prime_of_mem_primeFactors hqx).not_dvd_one
        (hxy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqx) (Nat.dvd_of_mem_primeFactors hqy))
    have hset : ((x * y).primeFactors.erase (largestPrimeFactor x)).erase (largestPrimeFactor y) =
        (x.primeFactors.erase (largestPrimeFactor x)) ∪ (y.primeFactors.erase (largestPrimeFactor y)) := by
      ext q
      rw [Nat.primeFactors_mul (by omega) (by omega)]
      simp only [Finset.mem_erase, Finset.mem_union]
      have hpx_not_y : largestPrimeFactor x ∉ y.primeFactors :=
        Finset.disjoint_left.mp hdisj (largestPrimeFactor_mem_primeFactors hx2)
      have hpy_not_x : largestPrimeFactor y ∉ x.primeFactors :=
        Finset.disjoint_right.mp hdisj (largestPrimeFactor_mem_primeFactors hy2)
      constructor
      · rintro ⟨hqy, hqx, hmem | hmem⟩
        · exact Or.inl ⟨hqx, hmem⟩
        · exact Or.inr ⟨hqy, hmem⟩
      · rintro (⟨hqx, hmem⟩ | ⟨hqy, hmem⟩)
        · exact ⟨fun h => hpy_not_x (h ▸ hmem), hqx, Or.inl hmem⟩
        · exact ⟨hqy, fun h => hpx_not_y (h ▸ hmem), Or.inr hmem⟩
    rw [hset, Finset.prod_union (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))]
  have hPmin_cases : Pmin = largestPrimeFactor a ∨ Pmin = largestPrimeFactor b ∨ Pmin = largestPrimeFactor c := by
    dsimp only [Pmin]
    rcases min_choice (largestPrimeFactor a) (min (largestPrimeFactor b) (largestPrimeFactor c)) with h1 | h1
    · exact Or.inl h1
    · rcases min_choice (largestPrimeFactor b) (largestPrimeFactor c) with h2 | h2
      · exact Or.inr (Or.inl (h1.trans h2))
      · exact Or.inr (Or.inr (h1.trans h2))
  have hfinish_from_z : ∀ z : ℕ, 2 ≤ z → Real.log (c : ℝ) ≤ 2 * Real.log (z : ℝ) →
      Pmin = largestPrimeFactor z →
      (∑ q ∈ z.primeFactors.erase (largestPrimeFactor z), (z.factorization q : ℝ) * Real.log (q : ℝ)) ≤
        K_s * (R : ℝ) ^ ((1 : ℝ) / 3) →
      (z.factorization (largestPrimeFactor z) : ℝ) * Real.log (largestPrimeFactor z : ℝ) ≤
        C_p * ((max 2 M : ℕ) : ℝ) ^ ((1 : ℝ) / 6) * (largestPrimeFactor z : ℝ) * Real.log (R : ℝ) →
      Real.log (c : ℝ) ≤ C_tot * (R : ℝ) ^ ((1 : ℝ) / 3) * Real.log (R : ℝ) := fun z hz hcz hPz hsm hp_bd => by
    have hlogz : Real.log (z : ℝ) =
        (z.factorization (largestPrimeFactor z) : ℝ) * Real.log (largestPrimeFactor z : ℝ) +
        (∑ q ∈ z.primeFactors.erase (largestPrimeFactor z), (z.factorization q : ℝ) * Real.log (q : ℝ)) := by
      rw [log_eq_sum_factorization_mul_log (by omega)]
      exact (Finset.add_sum_erase _ _ (largestPrimeFactor_mem_primeFactors hz)).symm
    have hp_bd2 : (z.factorization (largestPrimeFactor z) : ℝ) * Real.log (largestPrimeFactor z : ℝ) ≤
        (2 * C_p) * (R : ℝ) ^ ((1 : ℝ) / 3) * Real.log (R : ℝ) := by
      rw [← hPz] at hp_bd ⊢
      calc _ ≤ C_p * (((max 2 M : ℕ) : ℝ) ^ ((1 : ℝ) / 6) * (Pmin : ℝ)) * Real.log (R : ℝ) := by linarith only [hp_bd]
        _ ≤ C_p * (2 * (R : ℝ) ^ ((1 : ℝ) / 3)) * Real.log (R : ℝ) := by gcongr
        _ = (2 * C_p) * (R : ℝ) ^ ((1 : ℝ) / 3) * Real.log (R : ℝ) := by ring
    have hsm2 : K_s * (R : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 * K_s) * (R : ℝ) ^ ((1 : ℝ) / 3) * Real.log (R : ℝ) := by
      have h1 : (1 : ℝ) ≤ 2 * Real.log (R : ℝ) := by linarith only [hlogR_half]
      calc K_s * (R : ℝ) ^ ((1 : ℝ) / 3) = K_s * (R : ℝ) ^ ((1 : ℝ) / 3) * 1 := (mul_one _).symm
        _ ≤ K_s * (R : ℝ) ^ ((1 : ℝ) / 3) * (2 * Real.log (R : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * K_s) * (R : ℝ) ^ ((1 : ℝ) / 3) * Real.log (R : ℝ) := by ring
    have hcoef : 2 * (2 * K_s + 2 * C_p) ≤ C_tot := by
      have h1 : K_s + C_p ≤ max (max K_unbal K_lp) (K_s + C_p) := le_max_right _ _
      have h2 : 4 * (K_s + C_p) ≤ C_tot :=
        le_trans (mul_le_mul_of_nonneg_left h1 (by norm_num)) (le_max_right _ _)
      linarith only [h2]
    have hcomb : Real.log (c : ℝ) ≤ (2 * (2 * K_s + 2 * C_p)) * (R : ℝ) ^ ((1 : ℝ) / 3) * Real.log (R : ℝ) := by
      linarith only [hcz, hlogz, hp_bd2, hsm, hsm2]
    exact le_trans hcomb (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by linarith only [hlogR_half]))
  rcases hPmin_cases with hPa | hPb | hPc
  · refine hfinish_from_z a ha2 hlogc_2a hPa
      (hsmooth_side a ha2 ⟨b * c, by ring⟩ (by dsimp only [M]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hMb_pos hMc_pos) |>.trans (by rw [mul_assoc])))
      (hCp b c a R M hb2 hc2 ha2 hR_ge2 hM_pos hcop_bc hcop.symm hcop_ac.symm hrad_bc hrad_a ?_ ?_ hlogPa_ge (Or.inr (Or.inr (by omega))))
    · rw [hprod_pair b c hb2 hc2 hcop_bc]
      dsimp only [M, Mb, Mc]; rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hMa_pos
    · rintro w (rfl | rfl); exacts [hlogb_le_R, hlogc_le_R]
  · refine hfinish_from_z b hb2 hlogc_2b hPb
      (hsmooth_side b hb2 ⟨a * c, by ring⟩ (by dsimp only [M]; exact le_trans (Nat.le_mul_of_pos_left _ hMa_pos) (Nat.le_mul_of_pos_right _ hMc_pos)))
      (hCp a c b R M ha2 hc2 hb2 hR_ge2 hM_pos hcop_ac hcop hcop_bc.symm hrad_ac hrad_b ?_ ?_ hlogPb_ge (Or.inr (Or.inr (by omega))))
    · rw [hprod_pair a c ha2 hc2 hcop_ac]
      dsimp only [M, Ma, Mc]; rw [show Ma * Mb * Mc = (Ma * Mc) * Mb by ring]; exact Nat.le_mul_of_pos_right _ hMb_pos
    · rintro w (rfl | rfl); exacts [hloga_le_R, hlogc_le_R]
  · refine hfinish_from_z c hc2 (by linarith only [Real.log_nonneg (by exact_mod_cast hc1 : (1 : ℝ) ≤ (c : ℝ))]) hPc
      (hsmooth_side c hc2 ⟨a * b, by ring⟩ (by dsimp only [M]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hMa_pos hMb_pos)))
      (hCp a b c R M ha2 hb2 hc2 hR_ge2 hM_pos hcop hcop_ac hcop_bc hrad_ab hrad_c ?_ ?_ hlogPc_ge (Or.inl (by exact_mod_cast habc)))
    · rw [hprod_pair a b ha2 hb2 hcop]
      dsimp only [M, Ma, Mb]; exact Nat.le_mul_of_pos_right _ hMc_pos
    · rintro w (rfl | rfl); exacts [hloga_le_R, hlogb_le_R]

/-- **주 정리 52.2 (`unconditional_global_frey_szpiro_beat_stewart_yu`)**:
절대 상수 $C > 0$이 존재하여, 모든 서로소 양의 정수 삼중쌍 $a + b = c$의
Frey–Hellegouarch 타원곡선 $E_{a,b}$에 대해:
$$\log \max\!\bigl(|\Delta(E_{a,b})|,\, |c_4(E_{a,b})|^3\bigr)
  \le C \cdot \operatorname{rad}(\Delta(E_{a,b}))^{1/3} \cdot \log \operatorname{rad}(\Delta(E_{a,b})).$$ -/
theorem unconditional_global_frey_szpiro_beat_stewart_yu :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) ≤
          C * ((rad (freyCurve a b).Δ.natAbs : ℝ) ^ ((1 : ℝ) / 3)) *
            Real.log (rad (freyCurve a b).Δ.natAbs : ℝ) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := unconditional_global_abc_beat_stewart_yu
  refine ⟨6 * C0 + 28, by positivity, ?_⟩
  intro a b c ha hb hcop habc
  have hmain := hC0 a b c ha hb hcop habc
  rw [freyCurve_rad_Δ_eq ha hb hcop habc]
  set R : ℕ := rad (a * b * c)
  have hc2 : 2 ≤ c := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    exact le_trans hq0.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq0, dvd_mul_of_dvd_right hq0dvd (a * b), by positivity⟩)))
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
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
    have hc1 : 1 ≤ c := by omega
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
  have hR1 : (1 : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by linarith only [hR_r]) (by norm_num)
  have hlogR_half : (1 / 2 : ℝ) ≤ Real.log (R : ℝ) := by
    have h1 := Real.log_le_log (by norm_num) hR_r
    linarith only [h1, Real.log_two_gt_d9]
  have h14_le : (14 : ℝ) ≤ 28 * (R : ℝ) ^ ((1 : ℝ) / 3) * Real.log (R : ℝ) := by
    have h1 : (1 / 2 : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 3) * Real.log (R : ℝ) := by nlinarith only [hR1, hlogR_half]
    linarith only [h1]
  dsimp only [R] at h14_le
  linarith only [hlog_max, hlog110k, hmain, h14_le]

end BeatStewartYu

end AbcResearch
