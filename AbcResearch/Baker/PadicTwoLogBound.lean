import AbcResearch.Core.ZeroEstimateGaGm
import AbcResearch.Pade.MahlerDetEngine
import AbcResearch.Baker.GlobalOneLogBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# 모듈 20: 무조건부 `p`-진 두 로그 선형형식 및 전역 가변-코어 `ω(ab) ≤ 2` abc 정리 (`PadicTwoLogBound.lean`)

외부 공리·`sorry`·`Padic` 해석학 없이,
- 모듈 18 (`ZeroEstimateGaGm`: `𝔾_a × 𝔾_m` 영점 추정 및 비영 행렬식 부분행렬 추출)과
- 모듈 19 (`MahlerDetEngine`: 순수 정수 말러 기저 행렬식 가분성 엔진 + 단일 밑 리프트)
를 결합하여 다음의 **전역 가변-코어 핵심 정리**를 100% 자체 완결적으로 증명한다:

## 주요 정리
1. `padic_two_log_bound_diff` & `padic_two_log_bound_sum` :
   임의의 소수 `p` (홀수 및 `p = 2`), `p ∤ q₁, p ∤ q₂`인 서로소 `q₁, q₂ ≥ 2`, 임의의 `1 ≤ b₁, b₂ ≤ B`에 대해
   `p^M ∣ q₁^b₁ ± q₂^b₂` ⇒
   `M ≤ C * (p^2 * log q₁ * log q₂ / (log p)^2) * (log(B+2) + log(p*log q₁+2) + log(p*log q₂+2) + 5)^3`!
2. `padic_two_log_bound_prod_sub_one` & `padic_two_log_bound_prod_add_one` :
   임의의 `p^M ∣ q₁^b₁ * q₂^b₂ ± 1`에 대한 동일한 명시적 무조건부 상계!
3. **`global_varying_core_two_prime_sum_abc`** :
   서로 다른 임의의 가변 소수 `p₁ ≠ p₂`, 임의의 지수 `u₁, u₂ ≥ 1`, 임의의 `c = p₁^u₁ + p₂^u₂`에 대해
   모든 `ε > 0`마다 `p₁, p₂, u₁, u₂, c`에 무관한 상수 `K > 0`이 존재하여
   `log c ≤ K * rad(p₁^u₁ * p₂^u₂ * c)^(2 + ε)`!
4. **`global_varying_core_omega2_abc`** :
   `a + b = c`, `gcd(a, b) = 1`, `ω(a * b) ≤ 2`인 **모든** 서로소 abc 삼중쌍(가변 소수, 가변 지수, 가변 코어!)에 대해
   모든 `ε > 0`마다 전역 상수 `K > 0`이 존재하여
   `log c ≤ K * rad(a * b * c)^(2 + ε)`!
-/

open Nat Finset Matrix Real

namespace AbcResearch

/-! ## 1. 보조 산술·로그 및 곱셈형 단일 밑 리프트 -/

/-- 페르마·오일러 정규화 지수: `p = 2`이면 `2`, 홀수 소수 `p`이면 `p - 1`. -/
def normExp (p : ℕ) : ℕ := if p = 2 then 2 else p - 1

lemma normExp_pos {p : ℕ} (hp : p.Prime) : 0 < normExp p := by
  unfold normExp
  split_ifs with h
  · omega
  · have := hp.two_le; omega

lemma normExp_le {p : ℕ} (hp : p.Prime) : normExp p ≤ p := by
  unfold normExp
  split_ifs with h
  · omega
  · omega

/-- `p ∤ q`이면 `q ^ normExp p ≡ 1 (mod p)`이고 `p = 2`일 때는 `mod 4`. -/
lemma pow_normExp_sub_one_dvd {p q : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ q) :
    ((p : ℤ) ∣ (q ^ normExp p : ℤ) - 1) ∧ (p = 2 → (4 : ℤ) ∣ (q ^ normExp p : ℤ) - 1) := by
  unfold normExp
  rcases hp.eq_two_or_odd' with rfl | hodd
  · simp only [ite_true]
    have hq_odd : q % 2 = 1 := by omega
    have h4 : (4 : ℤ) ∣ (q : ℤ) ^ 2 - 1 := by
      have hk : (q : ℤ) = 2 * ((q / 2 : ℕ) : ℤ) + 1 := by omega
      refine ⟨((q / 2 : ℕ) : ℤ) ^ 2 + ((q / 2 : ℕ) : ℤ), ?_⟩
      rw [hk]; ring
    exact ⟨dvd_trans (by norm_num : (2 : ℤ) ∣ 4) h4, fun _ => h4⟩
  · have hne2 : p ≠ 2 := by intro h; rw [h] at hodd; exact absurd hodd (by decide)
    simp only [hne2, ite_false]
    haveI : Fact p.Prime := ⟨hp⟩
    have hcop : IsCoprime (q : ℤ) (p : ℤ) :=
      ((hp.coprime_iff_not_dvd.mpr hnd).symm).isCoprime
    have hflt : (p : ℤ) ∣ (q : ℤ) ^ (p - 1) - 1 := Int.prime_dvd_pow_sub_one hp hcop
    exact ⟨hflt, fun h => False.elim h⟩

/-- 모든 소수 `p`와 `2 ≤ q`, `p ∤ q`에 대해 `p < q ^ normExp p`! -/
lemma lt_pow_normExp {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) (hnd : ¬ p ∣ q) :
    p < q ^ normExp p := by
  unfold normExp
  rcases hp.eq_two_or_odd' with rfl | hodd
  · simp only [ite_true]
    have hq3 : 3 ≤ q := by omega
    nlinarith
  · have hne2 : p ≠ 2 := by intro h; rw [h] at hodd; exact absurd hodd (by decide)
    simp only [hne2, ite_false]
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have h2pow : ∀ n : ℕ, 3 ≤ n → n < 2 ^ (n - 1) := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm3 : 3 ≤ m
        · have h1 := ih hm3
          have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
          rw [hsub, pow_succ]
          omega
        · have hm2 : m = 2 := by omega
          subst hm2; norm_num
    calc
      p < 2 ^ (p - 1) := h2pow p hp3
      _ ≤ q ^ (p - 1) := Nat.pow_le_pow_left hq _

private lemma int_sub_dvd_pow_sub_pow' (a b : ℤ) (n : ℕ) : a - b ∣ a ^ n - b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrew : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_mul_right _ _)

/-- 곱셈형 단일 밑 리프트 (`α₁^b₁ * α₂^b₂ ≡ 1 (mod p^M)` 버전):
`γ ≡ 1 (mod p)`, `γ^b₂ ≡ α₁ (mod p^M)`, `γ^b₁ * α₂ ≡ 1 (mod p^M)`! -/
theorem exists_common_base_mod_pow_prod {p M b₁ b₂ : ℕ} (hp : p.Prime)
    {α₁ α₂ : ℕ}
    (hα₁ : (p : ℤ) ∣ (α₁ : ℤ) - 1) (hα₁2 : p = 2 → (4 : ℤ) ∣ (α₁ : ℤ) - 1)
    (hα₂ : (p : ℤ) ∣ (α₂ : ℤ) - 1) (hα₂2 : p = 2 → (4 : ℤ) ∣ (α₂ : ℤ) - 1)
    (hb₂ : ¬ p ∣ b₂)
    (hcong : (p : ℤ) ^ M ∣ (α₁ : ℤ) ^ b₁ * (α₂ : ℤ) ^ b₂ - 1) :
    ∃ γ : ℕ, (p : ℤ) ∣ (γ : ℤ) - 1 ∧
      (p : ℤ) ^ M ∣ (γ : ℤ) ^ b₂ - (α₁ : ℤ) ∧
      (p : ℤ) ^ M ∣ (γ : ℤ) ^ b₁ * (α₂ : ℤ) - 1 := by
  have hcop : b₂.Coprime (p ^ M) := (hp.coprime_iff_not_dvd.mpr hb₂).symm.pow_right M
  rcases hcop.isCoprime with ⟨u₀, v₀, huv⟩
  have hpM_pos : 0 < p ^ M := pow_pos hp.pos M
  set r₀ : ℤ := u₀ % ((p ^ M : ℕ) : ℤ)
  have hr₀_nn : 0 ≤ r₀ := Int.emod_nonneg u₀ (by positivity)
  set u : ℕ := r₀.toNat + p ^ M
  have hu_pos : 0 < u := by omega
  have hb₂_pos : 0 < b₂ := Nat.pos_of_ne_zero (fun h => hb₂ (h ▸ dvd_zero p))
  have hub_ge1 : 1 ≤ u * b₂ := Nat.mul_pos hu_pos hb₂_pos
  have hub_mod : ((p ^ M : ℕ) : ℤ) ∣ (u : ℤ) * (b₂ : ℤ) - 1 := by
    have hr₀_eq : (r₀.toNat : ℤ) = r₀ := Int.toNat_of_nonneg hr₀_nn
    have hdiv_r : ((p ^ M : ℕ) : ℤ) ∣ r₀ - u₀ := by
      refine ⟨-(u₀ / ((p ^ M : ℕ) : ℤ)), ?_⟩
      have h := Int.mul_ediv_add_emod u₀ ((p ^ M : ℕ) : ℤ)
      change u₀ % ((p ^ M : ℕ) : ℤ) - u₀ = ((p ^ M : ℕ) : ℤ) * -(u₀ / ((p ^ M : ℕ) : ℤ))
      linarith
    have hu_sub : (u : ℤ) - u₀ = (r₀ - u₀) + ((p ^ M : ℕ) : ℤ) := by
      dsimp [u]; rw [hr₀_eq]; ring
    have hdvd_u : ((p ^ M : ℕ) : ℤ) ∣ (u : ℤ) - u₀ := by
      rw [hu_sub]; exact dvd_add hdiv_r (dvd_refl _)
    have hrew : (u : ℤ) * (b₂ : ℤ) - 1 = ((u : ℤ) - u₀) * (b₂ : ℤ) - v₀ * ((p ^ M : ℕ) : ℤ) := by
      calc
        (u : ℤ) * (b₂ : ℤ) - 1 = (u : ℤ) * (b₂ : ℤ) - (u₀ * (b₂ : ℤ) + v₀ * ((p ^ M : ℕ) : ℤ)) := by
          rw [huv]
        _ = ((u : ℤ) - u₀) * (b₂ : ℤ) - v₀ * ((p ^ M : ℕ) : ℤ) := by ring
    rw [hrew]
    exact dvd_sub (dvd_mul_of_dvd_left hdvd_u _) (dvd_mul_left _ _)
  have hub_nat : p ^ M ∣ u * b₂ - 1 := by
    rw [← Int.ofNat_dvd, Int.ofNat_sub hub_ge1]
    simpa [Nat.cast_mul, Nat.cast_pow] using hub_mod
  rcases hub_nat with ⟨t, ht⟩
  have hub_eq : u * b₂ = 1 + p ^ M * t := by omega
  have hpow_ub : ∀ x : ℤ, ((p : ℤ) ∣ x - 1) → (p = 2 → (4 : ℤ) ∣ x - 1) →
      (p : ℤ) ^ M ∣ x ^ (u * b₂) - x := by
    intro x hx hx2
    have hxM : (p : ℤ) ^ M ∣ x ^ (p ^ M) - 1 :=
      (pow_dvd_pow (p : ℤ) (by omega : M ≤ M + 1)).trans (pow_prime_pow_sub_one_dvd hp hx hx2 M)
    have hxt : (p : ℤ) ^ M ∣ (x ^ (p ^ M)) ^ t - 1 := by
      have hsub := int_sub_dvd_pow_sub_pow' (x ^ (p ^ M)) 1 t
      rw [one_pow] at hsub
      exact hxM.trans hsub
    rw [hub_eq, pow_add, pow_one, pow_mul]
    have hrew : x * (x ^ p ^ M) ^ t - x = x * ((x ^ p ^ M) ^ t - 1) := by ring
    rw [hrew]
    exact dvd_mul_of_dvd_right hxt x
  refine ⟨α₁ ^ u, ?_, ?_, ?_⟩
  · rw [Nat.cast_pow]
    have hsub := int_sub_dvd_pow_sub_pow' (α₁ : ℤ) 1 u
    rw [one_pow] at hsub
    exact hα₁.trans hsub
  · rw [Nat.cast_pow, ← pow_mul]
    exact hpow_ub (α₁ : ℤ) hα₁ hα₁2
  · -- x = γ^b₁ * α₂ ≡ 1 (mod p / mod 4) 이므로 x^(u*b₂) ≡ x (mod p^M) 이고
    -- x^(u*b₂) = ((α₁^(u*b₂))^b₁ * α₂^b₂)^u ≡ (α₁^b₁ * α₂^b₂)^u ≡ 1 (mod p^M)!
    set X : ℤ := ((α₁ ^ u : ℕ) : ℤ) ^ b₁ * (α₂ : ℤ)
    have hX1 : (p : ℤ) ∣ X - 1 := by
      have h1 : (p : ℤ) ∣ ((α₁ ^ u : ℕ) : ℤ) ^ b₁ - 1 := by
        rw [Nat.cast_pow, ← pow_mul]
        have hsub := int_sub_dvd_pow_sub_pow' (α₁ : ℤ) 1 (u * b₁)
        rw [one_pow] at hsub; exact hα₁.trans hsub
      have hrew : X - 1 = (((α₁ ^ u : ℕ) : ℤ) ^ b₁ - 1) * (α₂ : ℤ) + ((α₂ : ℤ) - 1) := by
        dsimp [X]; ring
      rw [hrew]; exact dvd_add (dvd_mul_of_dvd_left h1 _) hα₂
    have hX2 : p = 2 → (4 : ℤ) ∣ X - 1 := by
      intro hp2
      have h1 : (4 : ℤ) ∣ ((α₁ ^ u : ℕ) : ℤ) ^ b₁ - 1 := by
        rw [Nat.cast_pow, ← pow_mul]
        have hsub := int_sub_dvd_pow_sub_pow' (α₁ : ℤ) 1 (u * b₁)
        rw [one_pow] at hsub; exact (hα₁2 hp2).trans hsub
      have hrew : X - 1 = (((α₁ ^ u : ℕ) : ℤ) ^ b₁ - 1) * (α₂ : ℤ) + ((α₂ : ℤ) - 1) := by
        dsimp [X]; ring
      rw [hrew]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (hα₂2 hp2)
    have hX_ub : (p : ℤ) ^ M ∣ X ^ (u * b₂) - X := hpow_ub X hX1 hX2
    have h3 : (p : ℤ) ^ M ∣ ((α₁ : ℤ) ^ (u * b₂)) ^ b₁ - (α₁ : ℤ) ^ b₁ :=
      (hpow_ub (α₁ : ℤ) hα₁ hα₁2).trans (int_sub_dvd_pow_sub_pow' _ _ b₁)
    have h4 : (p : ℤ) ^ M ∣ ((α₁ : ℤ) ^ (u * b₂)) ^ b₁ * (α₂ : ℤ) ^ b₂ - 1 := by
      have hrew : ((α₁ : ℤ) ^ (u * b₂)) ^ b₁ * (α₂ : ℤ) ^ b₂ - 1 =
          (((α₁ : ℤ) ^ (u * b₂)) ^ b₁ - (α₁ : ℤ) ^ b₁) * (α₂ : ℤ) ^ b₂ +
          ((α₁ : ℤ) ^ b₁ * (α₂ : ℤ) ^ b₂ - 1) := by ring
      rw [hrew]; exact dvd_add (dvd_mul_of_dvd_left h3 _) hcong
    have h5 : (p : ℤ) ^ M ∣ (((α₁ : ℤ) ^ (u * b₂)) ^ b₁ * (α₂ : ℤ) ^ b₂) ^ u - 1 := by
      have hsub := int_sub_dvd_pow_sub_pow' (((α₁ : ℤ) ^ (u * b₂)) ^ b₁ * (α₂ : ℤ) ^ b₂) 1 u
      rw [one_pow] at hsub
      exact h4.trans hsub
    have hXpow : X ^ (u * b₂) = (((α₁ : ℤ) ^ (u * b₂)) ^ b₁ * (α₂ : ℤ) ^ b₂) ^ u := by
      dsimp [X]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      · congr 1; ring
      · congr 1; ring
    rw [← hXpow] at h5
    have hfinal : X - 1 = -(X ^ (u * b₂) - X) + (X ^ (u * b₂) - 1) := by ring
    rw [hfinal]
    exact dvd_add (dvd_neg.mpr hX_ub) h5

/-- 모든 `δ > 0, x > 0`에 대해 `log x ≤ x^δ / δ`. -/
lemma real_log_le_rpow_div {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    Real.log x ≤ x ^ δ / δ := by
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hδ]
  linarith

/-- 초등 상계: `log 2 > 1 / 2`. -/
lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- 초등 상계: `∀ x > 0, 2 * log x ≤ x`. -/
lemma two_mul_log_le (x : ℝ) (hx : 0 < x) : 2 * Real.log x ≤ x := by
  have h := Real.log_le_sub_one_of_pos (by linarith : 0 < x / 2)
  rw [Real.log_div hx.ne' (by norm_num)] at h
  have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  linarith

/-- 초등 상계: `∀ n : ℕ, log (n! : ℝ) ≤ n * log n`. -/
lemma log_factorial_le_mul_log (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have hfac_le : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h1 : Real.log (n.factorial : ℝ) ≤ Real.log ((n ^ n : ℕ) : ℝ) :=
    Real.log_le_log hfac_pos (by exact_mod_cast hfac_le)
  rw [Nat.cast_pow, Real.log_pow] at h1
  exact h1

/-! ## 2. 2-로그 보조 파라미터 묶음 (`TwoLogParams`) 및 부등식 일괄 검증 -/

/-- `(p, q₁, q₂, B)`에 대한 명시적 파라미터 `(L, R, K, S)`. -/
structure TwoLogParams (p q₁ q₂ B : ℕ) where
  L : ℕ
  R : ℕ
  K : ℕ
  S : ℕ
  hK_ge : 12 ≤ K
  hL_ge : 12 ≤ L
  hS_pos : 1 ≤ S
  hR_gt : L ^ 2 < R
  hgrid : 2 * K * L < (R - L ^ 2) * S
  hRA1 : (R : ℝ) * Real.log ((q₁ ^ normExp p : ℕ) : ℝ) ≤ (K : ℝ) * Real.log (p : ℝ) / 4
  hSA2 : (S : ℝ) * Real.log ((q₂ ^ normExp p : ℕ) : ℝ) ≤ (K : ℝ) * Real.log (p : ℝ) / 4
  hdet_gap :
    Real.log (((K * L).factorial : ℕ) : ℝ) +
      ((K * (K - 1) / 2 * L : ℕ) : ℝ) * Real.log (((R + S) * B + 1 : ℕ) : ℝ) +
      ((K * (L * (L - 1) / 2) : ℕ) : ℝ) *
        ((R : ℝ) * Real.log ((q₁ ^ normExp p : ℕ) : ℝ) +
          (S : ℝ) * Real.log ((q₂ ^ normExp p : ℕ) : ℝ)) <
      (((K * L) * (K * L - 1) / 2 - (K * (K - 1) / 2) * L : ℕ) : ℝ) * Real.log (p : ℝ)
  hKL_ub :
    ((K * L : ℕ) : ℝ) ≤
      (1200000 : ℝ) *
        ((p : ℝ) ^ 2 * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) / (Real.log (p : ℝ)) ^ 2) *
        (Real.log ((B : ℝ) + 2) +
          Real.log ((p : ℝ) * Real.log (q₁ : ℝ) + 2) +
          Real.log ((p : ℝ) * Real.log (q₂ : ℝ) + 2) + 5) ^ 3

/-- 보조정리 (2) 분리: `lp, A₁, A₂, X`를 일반 실수로 취급해 컴파일 고속화. -/
private lemma twoLogParams_ht2_aux {B K L R S : ℕ} {lp A₁ A₂ X : ℝ}
    (hB : 1 ≤ B) (hK_ge : 12 ≤ K) (hL_ge : 12 ≤ L) (hR_ge1 : 1 ≤ R)
    (hlp_gt_half : (1 / 2 : ℝ) < lp)
    (hA₁_gt_lp : lp < A₁) (hA₂_gt_lp : lp < A₂)
    (hX_eq : X = Real.log ((B : ℝ) + 2) + Real.log (A₁ + 2) + Real.log (A₂ + 2) + 5)
    (hL_real_lb : 24 * X / lp + 12 ≤ (L : ℝ))
    (hL_le_38X : (L : ℝ) ≤ 38 * X)
    (hR_ub : (R : ℝ) ≤ 2 * (L : ℝ) ^ 2 + 24 * (L : ℝ) * A₂ / lp + 3)
    (hK_real_ub : (K : ℝ) ≤ 4 * (R : ℝ) * A₁ / lp + 13)
    (hSA2 : (S : ℝ) * A₂ ≤ (K : ℝ) * lp / 4) :
    (K : ℝ) * ((K : ℝ) - 1) * (L : ℝ) / 2 * Real.log (((R + S) * B + 1 : ℕ) : ℝ) <
      ((K : ℝ) * (K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2 * lp) / 4 := by
  have hlp_pos : 0 < lp := by linarith
  have hA₁_pos : 0 < A₁ := lt_trans hlp_pos hA₁_gt_lp
  have hA₂_pos : 0 < A₂ := lt_trans hlp_pos hA₂_gt_lp
  have hX_ge5 : 5 ≤ X := by
    have h1 : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
    have h2 : 0 ≤ Real.log (A₁ + 2) := Real.log_nonneg (by linarith)
    have h3 : 0 ≤ Real.log (A₂ + 2) := Real.log_nonneg (by linarith)
    linarith
  have hX_pos : 0 < X := by linarith
  have hK12 : (12 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
  have hL12 : (12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
  have hlog_RSB : 4 * Real.log (((R + S) * B + 1 : ℕ) : ℝ) < ((L : ℝ) - 1) * lp := by
    have hS_le : (S : ℝ) ≤ 2 * (R : ℝ) * A₁ + 4 := by
      have hK' : (K : ℝ) * lp ≤ 4 * (R : ℝ) * A₁ + 13 * lp := by
        have hmul := mul_le_mul_of_nonneg_right hK_real_ub hlp_pos.le
        have hrw : (4 * (R : ℝ) * A₁ / lp + 13) * lp = 4 * (R : ℝ) * A₁ + 13 * lp := by
          field_simp
        linarith
      have hRA1_nn : 0 ≤ (R : ℝ) * A₁ := by positivity
      have hA2_half : (1 / 2 : ℝ) < A₂ := lt_trans hlp_gt_half hA₂_gt_lp
      have h1 : (S : ℝ) * A₂ ≤ (R : ℝ) * A₁ + 13 * lp / 4 := by linarith
      have h2 : (R : ℝ) * A₁ ≤ 2 * (R : ℝ) * A₁ * A₂ := by nlinarith
      have h3 : 13 * lp / 4 ≤ 4 * A₂ := by linarith
      nlinarith
    have hR_ge1_r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
    have hB_ge1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hRSB_le : (((R + S) * B + 1 : ℕ) : ℝ) ≤ 4 * (R : ℝ) * (A₁ + 2) * ((B : ℝ) + 2) := by
      push_cast
      have hRS : (R : ℝ) + (S : ℝ) ≤ (R : ℝ) * (2 * A₁ + 5) := by nlinarith
      have hprod : ((R : ℝ) + (S : ℝ)) * (B : ℝ) ≤ (R : ℝ) * (2 * A₁ + 5) * (B : ℝ) :=
        mul_le_mul_of_nonneg_right hRS (by linarith)
      have h1 : (R : ℝ) * (2 * A₁ + 5) * (B : ℝ) + 1 ≤ 4 * (R : ℝ) * (A₁ + 2) * ((B : ℝ) + 2) := by
        have hRA : 0 ≤ (R : ℝ) * A₁ := by positivity
        nlinarith
      linarith
    have hR_le : (R : ℝ) ≤ 53 * (L : ℝ) ^ 2 * (A₂ + 2) := by
      have hdiv : 24 * (L : ℝ) * A₂ / lp ≤ 48 * (L : ℝ) * A₂ := by
        have hLA2_pos : 0 < (L : ℝ) * A₂ := by positivity
        rw [div_le_iff₀ hlp_pos]; nlinarith
      have hLsq : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
      have hLA2 : 48 * (L : ℝ) * A₂ ≤ 48 * (L : ℝ) ^ 2 * (A₂ + 2) := by nlinarith
      have h2L : 2 * (L : ℝ) ^ 2 + 3 ≤ 5 * (L : ℝ) ^ 2 * (A₂ + 2) := by nlinarith
      linarith
    have hRSB_le2 : (((R + S) * B + 1 : ℕ) : ℝ) ≤
        212 * (L : ℝ) ^ 2 * (A₂ + 2) * (A₁ + 2) * ((B : ℝ) + 2) := by
      have hpos1 : 0 ≤ 4 * (A₁ + 2) * ((B : ℝ) + 2) := by positivity
      calc
        (((R + S) * B + 1 : ℕ) : ℝ) ≤ 4 * (R : ℝ) * (A₁ + 2) * ((B : ℝ) + 2) := hRSB_le
        _ = (R : ℝ) * (4 * (A₁ + 2) * ((B : ℝ) + 2)) := by ring
        _ ≤ (53 * (L : ℝ) ^ 2 * (A₂ + 2)) * (4 * (A₁ + 2) * ((B : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_right hR_le hpos1
        _ = 212 * (L : ℝ) ^ 2 * (A₂ + 2) * (A₁ + 2) * ((B : ℝ) + 2) := by ring
    have hlog1 : Real.log (((R + S) * B + 1 : ℕ) : ℝ) ≤
        Real.log (212 : ℝ) + 2 * Real.log (L : ℝ) +
          Real.log (A₂ + 2) + Real.log (A₁ + 2) + Real.log ((B : ℝ) + 2) := by
      have hpos_lhs : (0 : ℝ) < (((R + S) * B + 1 : ℕ) : ℝ) := by positivity
      have hl := Real.log_le_log hpos_lhs hRSB_le2
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow] at hl
      push_cast at hl ⊢
      linarith
    have hlog212 : Real.log (212 : ℝ) < 6 := by
      have h := Real.log_lt_log (by norm_num) (by norm_num : (212 : ℝ) < (2 : ℝ) ^ (8 : ℕ))
      rw [Real.log_pow] at h
      push_cast at h
      linarith [Real.log_two_lt_d9]
    have hlogL : 2 * Real.log (L : ℝ) < 8 + X := by
      have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
      have hl1 : Real.log (L : ℝ) ≤ Real.log (38 * X) := Real.log_le_log hL_pos hL_le_38X
      rw [Real.log_mul (by norm_num) hX_pos.ne'] at hl1
      have h2log38 : 2 * Real.log (38 : ℝ) < 8 := by
        have h := Real.log_lt_log (by norm_num) (by norm_num : (38 : ℝ) ^ (2 : ℕ) < (2 : ℝ) ^ (11 : ℕ))
        rw [Real.log_pow, Real.log_pow] at h
        push_cast at h
        linarith [Real.log_two_lt_d9]
      have h2logX := two_mul_log_le X hX_pos
      linarith
    have hlog_lt_4X : Real.log (((R + S) * B + 1 : ℕ) : ℝ) < 4 * X := by linarith
    have hLlp : 24 * X ≤ ((L : ℝ) - 1) * lp := by
      have h1 : 24 * X / lp ≤ (L : ℝ) - 1 := by linarith
      exact (div_le_iff₀ hlp_pos).mp h1
    linarith
  have hlog_nn : 0 ≤ Real.log (((R + S) * B + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (R + S) * B + 1))
  have hK2L_pos : 0 < (K : ℝ) * (K : ℝ) * (L : ℝ) / 2 := by positivity
  calc
    (K : ℝ) * ((K : ℝ) - 1) * (L : ℝ) / 2 * Real.log (((R + S) * B + 1 : ℕ) : ℝ)
        ≤ (K : ℝ) * (K : ℝ) * (L : ℝ) / 2 * Real.log (((R + S) * B + 1 : ℕ) : ℝ) := by
          have h1 : (K : ℝ) * ((K : ℝ) - 1) * (L : ℝ) / 2 ≤ (K : ℝ) * (K : ℝ) * (L : ℝ) / 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right h1 hlog_nn
    _ < (K : ℝ) * (K : ℝ) * (L : ℝ) / 2 * (((L : ℝ) - 1) * lp / 4) := by
          exact mul_lt_mul_of_pos_left (by linarith) hK2L_pos
    _ = ((K : ℝ) * (K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2 * lp) / 4 := by ring

/-- 행렬식 간극 보조정리 (파라미터 `K, L, R, S` 및 실수 `lp, A₁, A₂, X`를 일반 변수로 분리). -/
private lemma twoLogParams_det_gap_aux {B K L R S : ℕ} {lp A₁ A₂ X : ℝ}
    (hB : 1 ≤ B) (hK_ge : 12 ≤ K) (hL_ge : 12 ≤ L) (hR_ge1 : 1 ≤ R)
    (hlp_gt_half : (1 / 2 : ℝ) < lp)
    (hA₁_gt_lp : lp < A₁) (hA₂_gt_lp : lp < A₂)
    (hX_eq : X = Real.log ((B : ℝ) + 2) + Real.log (A₁ + 2) + Real.log (A₂ + 2) + 5)
    (hL_real_lb : 24 * X / lp + 12 ≤ (L : ℝ))
    (hL_le_38X : (L : ℝ) ≤ 38 * X)
    (hR_ub : (R : ℝ) ≤ 2 * (L : ℝ) ^ 2 + 24 * (L : ℝ) * A₂ / lp + 3)
    (hK_real_ub : (K : ℝ) ≤ 4 * (R : ℝ) * A₁ / lp + 13)
    (hRA1 : (R : ℝ) * A₁ ≤ (K : ℝ) * lp / 4)
    (hSA2 : (S : ℝ) * A₂ ≤ (K : ℝ) * lp / 4) :
    Real.log (((K * L).factorial : ℕ) : ℝ) +
      ((K * (K - 1) / 2 * L : ℕ) : ℝ) * Real.log (((R + S) * B + 1 : ℕ) : ℝ) +
      ((K * (L * (L - 1) / 2) : ℕ) : ℝ) * ((R : ℝ) * A₁ + (S : ℝ) * A₂) <
      (((K * L) * (K * L - 1) / 2 - (K * (K - 1) / 2) * L : ℕ) : ℝ) * lp := by
  have hE_eq : (K * L) * (K * L - 1) / 2 - (K * (K - 1) / 2) * L = K * K * L * (L - 1) / 2 := by
    rcases Nat.even_mul_pred_self (K * L) with ⟨a, ha⟩
    rcases Nat.even_mul_pred_self K with ⟨b, hb⟩
    rcases Nat.even_mul_pred_self L with ⟨c, hc⟩
    have hKL1 : 1 ≤ K * L := by nlinarith
    have hK1 : 1 ≤ K := by omega
    have hL1 : 1 ≤ L := by omega
    have h1 : (K * L) * (K * L - 1) / 2 = a := by omega
    have h2 : K * (K - 1) / 2 = b := by omega
    have h3 : K * K * L * (L - 1) / 2 = K * K * c := by
      have heq : K * K * L * (L - 1) = (K * K * c) * 2 := by
        calc
          K * K * L * (L - 1) = K * K * (L * (L - 1)) := by ring
          _ = K * K * (c + c) := by rw [hc]
          _ = (K * K * c) * 2 := by ring
      rw [heq, Nat.mul_div_cancel _ (by norm_num)]
    have hident : (K * L) * (K * L - 1) = K * (K - 1) * L + K * K * (L * (L - 1)) := by
      zify [hKL1, hK1, hL1]; ring
    rw [ha, hb, hc] at hident
    have hident2 : 2 * a = 2 * (b * L) + 2 * (K * K * c) := by linarith
    rw [h1, h2, h3]
    omega
  have hE_real : (((K * L) * (K * L - 1) / 2 - (K * (K - 1) / 2) * L : ℕ) : ℝ) =
      (K : ℝ) * (K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2 := by
    rw [hE_eq]
    rcases Nat.even_mul_pred_self L with ⟨m, hm⟩
    have hL1 : 1 ≤ L := by omega
    have hdiv : K * K * L * (L - 1) / 2 = K * K * m := by
      have heq : K * K * L * (L - 1) = (K * K * m) * 2 := by
        calc
          K * K * L * (L - 1) = K * K * (L * (L - 1)) := by ring
          _ = K * K * (m + m) := by rw [hm]
          _ = (K * K * m) * 2 := by ring
      rw [heq, Nat.mul_div_cancel _ (by norm_num)]
    rw [hdiv]
    have hm_real : (m : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
      have hm' : (L : ℝ) * ((L : ℝ) - 1) = (m : ℝ) + (m : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_sub hL1]; exact_mod_cast hm
      linarith
    push_cast; rw [hm_real]; ring
  have hKK_real : ((K * (K - 1) / 2 * L : ℕ) : ℝ) = (K : ℝ) * ((K : ℝ) - 1) * (L : ℝ) / 2 := by
    rcases Nat.even_mul_pred_self K with ⟨m, hm⟩
    have hK1 : 1 ≤ K := by omega
    have hdiv : K * (K - 1) / 2 = m := by omega
    rw [hdiv]
    have hm_real : (m : ℝ) = (K : ℝ) * ((K : ℝ) - 1) / 2 := by
      have hm' : (K : ℝ) * ((K : ℝ) - 1) = (m : ℝ) + (m : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_sub hK1]; exact_mod_cast hm
      linarith
    push_cast; rw [hm_real]; ring
  have hLL_real : ((K * (L * (L - 1) / 2) : ℕ) : ℝ) = (K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2 := by
    rcases Nat.even_mul_pred_self L with ⟨m, hm⟩
    have hL1 : 1 ≤ L := by omega
    have hdiv : L * (L - 1) / 2 = m := by omega
    rw [hdiv]
    have hm_real : (m : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
      have hm' : (L : ℝ) * ((L : ℝ) - 1) = (m : ℝ) + (m : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_sub hL1]; exact_mod_cast hm
      linarith
    push_cast; rw [hm_real]; ring
  rw [hE_real, hKK_real, hLL_real]
  set E_val : ℝ := (K : ℝ) * (K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2 * lp
  have hK12 : (12 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
  have hL12 : (12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
  -- (1) log((K*L)!) < (1/4) * E_val
  have ht1 : Real.log (((K * L).factorial : ℕ) : ℝ) < E_val / 4 := by
    have hfac := log_factorial_le_mul_log (K * L)
    have hlog100 : Real.log (100 : ℝ) < 5 := by
      have hl1 : Real.log (100 : ℝ) < Real.log ((2 : ℝ) ^ (7 : ℕ)) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at hl1
      push_cast at hl1
      linarith [Real.log_two_lt_d9]
    have hlogKL : Real.log ((K * L : ℕ) : ℝ) < 5 + ((K * L : ℕ) : ℝ) / 100 := by
      have hKL_pos : (0 : ℝ) < ((K * L : ℕ) : ℝ) := by positivity
      have hsplit : ((K * L : ℕ) : ℝ) = 100 * (((K * L : ℕ) : ℝ) / 100) := by ring
      conv_lhs => rw [hsplit]
      rw [Real.log_mul (by norm_num) (by positivity)]
      have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < ((K * L : ℕ) : ℝ) / 100)
      linarith
    have h8 : 8 * Real.log ((K * L : ℕ) : ℝ) < (K : ℝ) * ((L : ℝ) - 1) * lp := by
      have hKL_pos2 : 0 < (K : ℝ) * ((L : ℝ) - 1) := by nlinarith
      have hlp' : (K : ℝ) * ((L : ℝ) - 1) / 2 < (K : ℝ) * ((L : ℝ) - 1) * lp := by nlinarith
      push_cast at hlogKL
      have h5 : 8 * (5 + (K : ℝ) * (L : ℝ) / 100) < (K : ℝ) * ((L : ℝ) - 1) / 2 := by nlinarith
      push_cast
      linarith
    have hmul : ((K * L : ℕ) : ℝ) * Real.log ((K * L : ℕ) : ℝ) < E_val / 4 := by
      dsimp [E_val]
      have hKL_pos : (0 : ℝ) < ((K * L : ℕ) : ℝ) := by positivity
      have hmul8 := mul_lt_mul_of_pos_left h8 hKL_pos
      push_cast at hmul8 ⊢
      linarith
    exact lt_of_le_of_lt hfac hmul
  -- (2) (K*(K-1)*L/2) * log((R+S)*B + 1) < (1/4) * E_val
  have ht2 : (K : ℝ) * ((K : ℝ) - 1) * (L : ℝ) / 2 * Real.log (((R + S) * B + 1 : ℕ) : ℝ) <
      E_val / 4 :=
    twoLogParams_ht2_aux hB hK_ge hL_ge hR_ge1 hlp_gt_half hA₁_gt_lp hA₂_gt_lp hX_eq
      hL_real_lb hL_le_38X hR_ub hK_real_ub hSA2
  -- (3) (K*L*(L-1)/2) * (R*A₁ + S*A₂) ≤ (1/2) * E_val
  have ht3 : (K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2 * ((R : ℝ) * A₁ + (S : ℝ) * A₂) ≤
      E_val / 2 := by
    have hfac_nn : 0 ≤ (K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2 := by nlinarith
    dsimp [E_val]
    nlinarith [hRA1, hSA2]
  linarith

/-- `K * L` 상계 보조정리 (파라미터 `K, L, R`를 일반 변수로 분리). -/
private lemma twoLogParams_KL_ub_aux {p q₁ q₂ B K L R : ℕ}
    (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hL_ge : 12 ≤ L)
    (hlp_pos : 0 < Real.log (p : ℝ))
    (hA₁_gt_lp : Real.log (p : ℝ) < Real.log ((q₁ ^ normExp p : ℕ) : ℝ))
    (hA₂_gt_lp : Real.log (p : ℝ) < Real.log ((q₂ ^ normExp p : ℕ) : ℝ))
    (hA₁_le_p : Real.log ((q₁ ^ normExp p : ℕ) : ℝ) ≤ (p : ℝ) * Real.log (q₁ : ℝ))
    (hA₂_le_p : Real.log ((q₂ ^ normExp p : ℕ) : ℝ) ≤ (p : ℝ) * Real.log (q₂ : ℝ))
    (hL_le_38X : (L : ℝ) ≤ 38 * (Real.log ((B : ℝ) + 2) +
        Real.log (Real.log ((q₁ ^ normExp p : ℕ) : ℝ) + 2) +
        Real.log (Real.log ((q₂ ^ normExp p : ℕ) : ℝ) + 2) + 5))
    (hR_ub : (R : ℝ) ≤ 2 * (L : ℝ) ^ 2 +
        24 * (L : ℝ) * Real.log ((q₂ ^ normExp p : ℕ) : ℝ) / Real.log (p : ℝ) + 3)
    (hK_real_ub : (K : ℝ) ≤ 4 * (R : ℝ) * Real.log ((q₁ ^ normExp p : ℕ) : ℝ) / Real.log (p : ℝ) + 13) :
    ((K * L : ℕ) : ℝ) ≤
      (1200000 : ℝ) *
        ((p : ℝ) ^ 2 * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) / (Real.log (p : ℝ)) ^ 2) *
        (Real.log ((B : ℝ) + 2) +
          Real.log ((p : ℝ) * Real.log (q₁ : ℝ) + 2) +
          Real.log ((p : ℝ) * Real.log (q₂ : ℝ) + 2) + 5) ^ 3 := by
  set lp : ℝ := Real.log (p : ℝ)
  set A₁ : ℝ := Real.log ((q₁ ^ normExp p : ℕ) : ℝ)
  set A₂ : ℝ := Real.log ((q₂ ^ normExp p : ℕ) : ℝ)
  set X : ℝ := Real.log ((B : ℝ) + 2) + Real.log (A₁ + 2) + Real.log (A₂ + 2) + 5
  have hA₁_pos : 0 < A₁ := lt_trans hlp_pos hA₁_gt_lp
  have hA₂_pos : 0 < A₂ := lt_trans hlp_pos hA₂_gt_lp
  have hL12 : (12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
  have hA₁_ratio : 1 ≤ A₁ / lp := (one_le_div hlp_pos).mpr hA₁_gt_lp.le
  have hA₂_ratio : 1 ≤ A₂ / lp := (one_le_div hlp_pos).mpr hA₂_gt_lp.le
  have hR_le_5 : (R : ℝ) ≤ 5 * (L : ℝ) ^ 2 * (A₂ / lp) := by
    have h1 : 24 * (L : ℝ) * A₂ / lp = 24 * (L : ℝ) * (A₂ / lp) := by ring
    rw [h1] at hR_ub
    have ha : 2 * (L : ℝ) ^ 2 ≤ 2 * (L : ℝ) ^ 2 * (A₂ / lp) := by nlinarith
    have hb : 24 * (L : ℝ) * (A₂ / lp) ≤ 2 * (L : ℝ) ^ 2 * (A₂ / lp) := by
      have h24 : 24 * (L : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h24 (by linarith)
    have hc : (3 : ℝ) ≤ (L : ℝ) ^ 2 * (A₂ / lp) := by
      have hLsq : (144 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hK_le_21 : (K : ℝ) ≤ 21 * (L : ℝ) ^ 2 * (A₁ / lp) * (A₂ / lp) := by
    have h1 : 4 * (R : ℝ) * A₁ / lp = 4 * (R : ℝ) * (A₁ / lp) := by ring
    rw [h1] at hK_real_ub
    have hmul : 4 * (R : ℝ) * (A₁ / lp) ≤ 20 * (L : ℝ) ^ 2 * (A₁ / lp) * (A₂ / lp) := by
      have hpos : 0 ≤ 4 * (A₁ / lp) := by positivity
      nlinarith
    have h13 : (13 : ℝ) ≤ (L : ℝ) ^ 2 * (A₁ / lp) * (A₂ / lp) := by
      have hLsq : (144 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hKL_le_21 : ((K * L : ℕ) : ℝ) ≤ 21 * (L : ℝ) ^ 3 * ((A₁ / lp) * (A₂ / lp)) := by
    push_cast
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := by positivity
    calc
      (K : ℝ) * (L : ℝ) ≤ (21 * (L : ℝ) ^ 2 * (A₁ / lp) * (A₂ / lp)) * (L : ℝ) :=
        mul_le_mul_of_nonneg_right hK_le_21 hL_nn
      _ = 21 * (L : ℝ) ^ 3 * ((A₁ / lp) * (A₂ / lp)) := by ring
  have hA_prod : (A₁ / lp) * (A₂ / lp) ≤
      (p : ℝ) ^ 2 * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) / lp ^ 2 := by
    have hmul : A₁ * A₂ ≤ (p : ℝ) ^ 2 * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) := by
      have h1 := mul_le_mul hA₁_le_p hA₂_le_p hA₂_pos.le (by positivity)
      calc
        A₁ * A₂ ≤ ((p : ℝ) * Real.log (q₁ : ℝ)) * ((p : ℝ) * Real.log (q₂ : ℝ)) := h1
        _ = (p : ℝ) ^ 2 * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) := by ring
    calc
      (A₁ / lp) * (A₂ / lp) = (A₁ * A₂) / lp ^ 2 := by ring
      _ ≤ ((p : ℝ) ^ 2 * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ)) / lp ^ 2 :=
          div_le_div_of_nonneg_right hmul (by positivity)
  set X_big : ℝ := Real.log ((B : ℝ) + 2) +
    Real.log ((p : ℝ) * Real.log (q₁ : ℝ) + 2) +
    Real.log ((p : ℝ) * Real.log (q₂ : ℝ) + 2) + 5
  have hX_le_big : X ≤ X_big := by
    have h1 : Real.log (A₁ + 2) ≤ Real.log ((p : ℝ) * Real.log (q₁ : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (A₂ + 2) ≤ Real.log ((p : ℝ) * Real.log (q₂ : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    dsimp [X, X_big]; linarith
  have hL_cube : (L : ℝ) ^ 3 ≤ (38 : ℝ) ^ 3 * X_big ^ 3 := by
    have hL_le : (L : ℝ) ≤ 38 * X_big := le_trans hL_le_38X (by linarith)
    have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (L : ℝ)) hL_le 3
    calc
      (L : ℝ) ^ 3 ≤ (38 * X_big) ^ 3 := hpow
      _ = (38 : ℝ) ^ 3 * X_big ^ 3 := by ring
  have h21_38 : (21 : ℝ) * (38 : ℝ) ^ 3 ≤ 1200000 := by norm_num
  have hq1_l : 0 ≤ Real.log (q₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₁))
  have hq2_l : 0 ≤ Real.log (q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₂))
  have hXb_nn : 0 ≤ X_big := by
    have h1 : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
    have h2 : 0 ≤ Real.log ((p : ℝ) * Real.log (q₁ : ℝ) + 2) := Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) p])
    have h3 : 0 ≤ Real.log ((p : ℝ) * Real.log (q₂ : ℝ) + 2) := Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) p])
    dsimp [X_big]; linarith
  calc
    ((K * L : ℕ) : ℝ)
        ≤ 21 * (L : ℝ) ^ 3 * ((A₁ / lp) * (A₂ / lp)) := hKL_le_21
    _ ≤ 21 * ((38 : ℝ) ^ 3 * X_big ^ 3) *
          ((p : ℝ) ^ 2 * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) / lp ^ 2) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hL_cube (by norm_num)) hA_prod
          (by positivity) (by positivity)
    _ = (21 * (38 : ℝ) ^ 3) *
          (((p : ℝ) ^ 2 * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) / lp ^ 2) * X_big ^ 3) := by ring
    _ ≤ 1200000 *
          (((p : ℝ) ^ 2 * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) / lp ^ 2) * X_big ^ 3) := by
        have hpos : 0 ≤ ((p : ℝ) ^ 2 * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) / lp ^ 2) * X_big ^ 3 := by
          positivity
        exact mul_le_mul_of_nonneg_right h21_38 hpos
    _ = 1200000 *
          ((p : ℝ) ^ 2 * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) / lp ^ 2) * X_big ^ 3 := by ring

/-- 임의의 소수 `p`, `p ∤ q₁, p ∤ q₂`인 `q₁, q₂ ≥ 2`, `1 ≤ B`에 대해
모든 조건을 만족하는 `TwoLogParams p q₁ q₂ B`의 명시적 구성! -/
noncomputable def mkTwoLogParams {p q₁ q₂ B : ℕ} (hp : p.Prime)
    (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hnd₁ : ¬ p ∣ q₁) (hnd₂ : ¬ p ∣ q₂) (hB : 1 ≤ B) :
    TwoLogParams p q₁ q₂ B := by
  set lp : ℝ := Real.log (p : ℝ)
  set A₁ : ℝ := Real.log ((q₁ ^ normExp p : ℕ) : ℝ)
  set A₂ : ℝ := Real.log ((q₂ ^ normExp p : ℕ) : ℝ)
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hlp_gt_half : (1 / 2 : ℝ) < lp :=
    lt_of_lt_of_le log_two_gt_half (Real.log_le_log (by norm_num) hp_ge2)
  have hlp_pos : 0 < lp := by linarith
  have hA₁_gt_lp : lp < A₁ :=
    Real.log_lt_log (by exact_mod_cast hp.pos) (by exact_mod_cast lt_pow_normExp hp hq₁ hnd₁)
  have hA₂_gt_lp : lp < A₂ :=
    Real.log_lt_log (by exact_mod_cast hp.pos) (by exact_mod_cast lt_pow_normExp hp hq₂ hnd₂)
  have hA₁_pos : 0 < A₁ := lt_trans hlp_pos hA₁_gt_lp
  have hA₂_pos : 0 < A₂ := lt_trans hlp_pos hA₂_gt_lp
  have hA₁_le_p : A₁ ≤ (p : ℝ) * Real.log (q₁ : ℝ) := by
    have hA₁_eq : A₁ = (normExp p : ℝ) * Real.log (q₁ : ℝ) := by
      dsimp [A₁]; rw [Nat.cast_pow, Real.log_pow]
    rw [hA₁_eq]
    have hq1_log : 0 ≤ Real.log (q₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₁))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast normExp_le hp) hq1_log
  have hA₂_le_p : A₂ ≤ (p : ℝ) * Real.log (q₂ : ℝ) := by
    have hA₂_eq : A₂ = (normExp p : ℝ) * Real.log (q₂ : ℝ) := by
      dsimp [A₂]; rw [Nat.cast_pow, Real.log_pow]
    rw [hA₂_eq]
    have hq2_log : 0 ≤ Real.log (q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₂))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast normExp_le hp) hq2_log
  set X : ℝ := Real.log ((B : ℝ) + 2) + Real.log (A₁ + 2) + Real.log (A₂ + 2) + 5
  have hX_ge5 : 5 ≤ X := by
    have h1 : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
    have h2 : 0 ≤ Real.log (A₁ + 2) := Real.log_nonneg (by linarith)
    have h3 : 0 ≤ Real.log (A₂ + 2) := Real.log_nonneg (by linarith)
    dsimp [X]; linarith
  have hX_pos : 0 < X := by linarith
  let L : ℕ := Nat.ceil (24 * X / lp) + 12
  let R : ℕ := max (2 * L ^ 2) (Nat.ceil (24 * (L : ℝ) * A₂ / lp)) + 2
  let K : ℕ := Nat.ceil (4 * (R : ℝ) * A₁ / lp) + 12
  let S : ℕ := Nat.floor ((K : ℝ) * lp / (4 * A₂))
  have hL_ge : 12 ≤ L := by dsimp [L]; omega
  have hK_ge : 12 ≤ K := by dsimp [K]; omega
  have hL_real_lb : 24 * X / lp + 12 ≤ (L : ℝ) := by
    have h := Nat.le_ceil (24 * X / lp)
    dsimp [L]; push_cast; linarith
  have hL_real_ub : (L : ℝ) ≤ 24 * X / lp + 13 := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 24 * X / lp)).le
    dsimp [L]; push_cast; linarith
  have hL_le_38X : (L : ℝ) ≤ 38 * X := by
    have h24 : 24 * X / lp ≤ 35 * X := by
      have hl2 : (0.693 : ℝ) < lp := lt_of_lt_of_le (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log (by norm_num) hp_ge2)
      rw [div_le_iff₀ hlp_pos]; nlinarith
    linarith
  have hR_ge_2L2 : 2 * L ^ 2 + 2 ≤ R := by dsimp [R]; exact Nat.add_le_add_right (le_max_left _ _) 2
  have hR_gt : L ^ 2 < R := by nlinarith
  have hR_ge_A2 : 24 * (L : ℝ) * A₂ / lp + 2 ≤ (R : ℝ) := by
    have h1 : Nat.ceil (24 * (L : ℝ) * A₂ / lp) + 2 ≤ R :=
      Nat.add_le_add_right (le_max_right _ _) 2
    have h2 := Nat.le_ceil (24 * (L : ℝ) * A₂ / lp)
    have h1' : (Nat.ceil (24 * (L : ℝ) * A₂ / lp) : ℝ) + 2 ≤ (R : ℝ) := by exact_mod_cast h1
    linarith
  have hR_ub : (R : ℝ) ≤ 2 * (L : ℝ) ^ 2 + 24 * (L : ℝ) * A₂ / lp + 3 := by
    have hceil : (Nat.ceil (24 * (L : ℝ) * A₂ / lp) : ℝ) ≤ 24 * (L : ℝ) * A₂ / lp + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmax : max (2 * (L : ℝ) ^ 2) (Nat.ceil (24 * (L : ℝ) * A₂ / lp) : ℝ) ≤
        2 * (L : ℝ) ^ 2 + (Nat.ceil (24 * (L : ℝ) * A₂ / lp) : ℝ) :=
      max_le (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (24 * (L : ℝ) * A₂ / lp))])
        (by linarith [sq_nonneg (L : ℝ)])
    have hR_cast : (R : ℝ) = max (2 * (L : ℝ) ^ 2) (Nat.ceil (24 * (L : ℝ) * A₂ / lp) : ℝ) + 2 := by
      dsimp [R]; push_cast; rfl
    linarith
  have hK_real_lb : 4 * (R : ℝ) * A₁ / lp + 12 ≤ (K : ℝ) := by
    have h := Nat.le_ceil (4 * (R : ℝ) * A₁ / lp)
    dsimp [K]; push_cast; linarith
  have hK_real_ub : (K : ℝ) ≤ 4 * (R : ℝ) * A₁ / lp + 13 := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (R : ℝ) * A₁ / lp)).le
    dsimp [K]; push_cast; linarith
  have hRA1 : (R : ℝ) * A₁ ≤ (K : ℝ) * lp / 4 := by
    have h1 : 4 * (R : ℝ) * A₁ / lp ≤ (K : ℝ) := by linarith
    rw [div_le_iff₀ hlp_pos] at h1
    linarith
  have hSA2 : (S : ℝ) * A₂ ≤ (K : ℝ) * lp / 4 := by
    have h1 : (S : ℝ) ≤ (K : ℝ) * lp / (4 * A₂) := Nat.floor_le (by positivity)
    have h2 : (S : ℝ) * (4 * A₂) ≤ (K : ℝ) * lp := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hKlp_div_ge : (3 : ℝ) ≤ (K : ℝ) * lp / (4 * A₂) := by
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hK_ge_4RA1 : 4 * (R : ℝ) * A₁ ≤ (K : ℝ) * lp := by linarith
    have hR_ge_24 : 24 * (L : ℝ) * A₂ ≤ (R : ℝ) * lp := by
      have : 24 * (L : ℝ) * A₂ / lp ≤ (R : ℝ) := by linarith
      exact (div_le_iff₀ hlp_pos).mp this
    have hL12 : (12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    rw [le_div_iff₀ (by positivity : 0 < 4 * A₂)]
    have hmul1 : 24 * (L : ℝ) * A₂ ≤ (R : ℝ) * A₁ := by
      calc
        24 * (L : ℝ) * A₂ ≤ (R : ℝ) * lp := hR_ge_24
        _ ≤ (R : ℝ) * A₁ := mul_le_mul_of_nonneg_left hA₁_gt_lp.le hR_pos.le
    nlinarith
  have hS_pos : 1 ≤ S := by
    dsimp [S]
    exact Nat.le_floor (by linarith : (1 : ℝ) ≤ (K : ℝ) * lp / (4 * A₂))
  have hS_lb : (K : ℝ) * lp / (6 * A₂) ≤ (S : ℝ) := by
    have hfl : (K : ℝ) * lp / (4 * A₂) - 1 < (S : ℝ) := Nat.sub_one_lt_floor _
    have hdiv_ge : (1 : ℝ) ≤ (K : ℝ) * lp / (12 * A₂) := by
      have : (K : ℝ) * lp / (12 * A₂) = ((K : ℝ) * lp / (4 * A₂)) / 3 := by ring
      rw [this]; linarith
    have hdiff : (K : ℝ) * lp / (6 * A₂) = (K : ℝ) * lp / (4 * A₂) - (K : ℝ) * lp / (12 * A₂) := by
      field_simp; ring
    linarith
  have hgrid : 2 * K * L < (R - L ^ 2) * S := by
    have hRL2 : (R : ℝ) / 2 ≤ ((R - L ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hR_gt.le, Nat.cast_pow]
      have h2L2 : 2 * (L : ℝ) ^ 2 + 2 ≤ (R : ℝ) := by exact_mod_cast hR_ge_2L2
      linarith
    have hreal : (2 * (K : ℝ) * (L : ℝ)) < ((R - L ^ 2 : ℕ) : ℝ) * (S : ℝ) := by
      have hR_gt_24 : 24 * (L : ℝ) * A₂ < (R : ℝ) * lp := by
        have h1 : 24 * (L : ℝ) * A₂ / lp < (R : ℝ) := by linarith
        exact (div_lt_iff₀ hlp_pos).mp h1
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      calc
        2 * (K : ℝ) * (L : ℝ)
            = (K : ℝ) * (24 * (L : ℝ) * A₂) / (12 * A₂) := by field_simp; ring
        _ < (K : ℝ) * ((R : ℝ) * lp) / (12 * A₂) := by gcongr
        _ = ((R : ℝ) / 2) * ((K : ℝ) * lp / (6 * A₂)) := by ring
        _ ≤ ((R - L ^ 2 : ℕ) : ℝ) * (S : ℝ) :=
            mul_le_mul hRL2 hS_lb (by positivity) (by exact_mod_cast Nat.zero_le _)
    exact_mod_cast hreal
  exact
    { L := L, R := R, K := K, S := S,
      hK_ge := hK_ge, hL_ge := hL_ge, hS_pos := hS_pos,
      hR_gt := hR_gt, hgrid := hgrid,
      hRA1 := hRA1, hSA2 := hSA2,
      hdet_gap := twoLogParams_det_gap_aux hB hK_ge hL_ge (by omega) hlp_gt_half hA₁_gt_lp hA₂_gt_lp
        rfl hL_real_lb hL_le_38X hR_ub hK_real_ub hRA1 hSA2,
      hKL_ub := twoLogParams_KL_ub_aux hq₁ hq₂ hL_ge hlp_pos hA₁_gt_lp hA₂_gt_lp
        hA₁_le_p hA₂_le_p hL_le_38X hR_ub hK_real_ub }

/-! ## 3. 서로소 지수 핵심 `p`-진 2-로그 정리 (차형 및 곱형) -/

/-- 행렬식의 `p`-진 가분성과 라이프니츠 상계 사이의 모순 유도 보조정리. -/
private lemma det_contradiction_of_bounds {p q₁ q₂ B : ℕ} (hp : p.Prime)
    (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (P : TwoLogParams p q₁ q₂ B)
    (A : Matrix (Fin P.K × Fin P.L) (Fin P.K × Fin P.L) ℤ)
    (hdet_ne : A.det ≠ 0)
    (hdvd : (p : ℤ) ^ ((P.K * P.L) * (P.K * P.L - 1) / 2 - (P.K * (P.K - 1) / 2) * P.L) ∣ A.det)
    (hB_row : ∀ (kl j : Fin P.K × Fin P.L),
      |A kl j| ≤ ((((P.R + P.S) * B + 1 : ℕ) : ℤ) ^ kl.1.val) *
        ((((q₁ ^ normExp p) ^ P.R * (q₂ ^ normExp p) ^ P.S : ℕ) : ℤ) ^ kl.2.val)) :
    False := by
  set α₁ : ℕ := q₁ ^ normExp p
  set α₂ : ℕ := q₂ ^ normExp p
  set E : ℕ := (P.K * P.L) * (P.K * P.L - 1) / 2 - (P.K * (P.K - 1) / 2) * P.L
  have hα₁_pos : (0 : ℝ) < (α₁ : ℝ) := by
    dsimp [α₁]; exact_mod_cast pow_pos (by omega : 0 < q₁) (normExp p)
  have hα₂_pos : (0 : ℝ) < (α₂ : ℝ) := by
    dsimp [α₂]; exact_mod_cast pow_pos (by omega : 0 < q₂) (normExp p)
  -- 1) 하계: p^E ≤ |A.det|
  have hdvd_abs : (p : ℤ) ^ E ∣ |A.det| := by
    rcases le_or_gt 0 A.det with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
  have hlb_int : ((p : ℤ) ^ E) ≤ |A.det| := Int.le_of_dvd (abs_pos.mpr hdet_ne) hdvd_abs
  have hlb_real : ((p : ℝ) ^ E) ≤ (|A.det| : ℝ) := by exact_mod_cast hlb_int
  -- 2) 상계: |A.det| ≤ (K*L)! * ∏_{kl} B_row kl
  set C1 : ℤ := (((P.R + P.S) * B + 1 : ℕ) : ℤ)
  set C2 : ℤ := ((α₁ ^ P.R * α₂ ^ P.S : ℕ) : ℤ)
  let Brow : Fin P.K × Fin P.L → ℤ := fun kl => C1 ^ kl.1.val * C2 ^ kl.2.val
  have hub_int := abs_det_le_factorial_mul_prod A Brow hB_row
  have hcard : Fintype.card (Fin P.K × Fin P.L) = P.K * P.L := by simp
  rw [hcard] at hub_int
  have hprod_Brow : ∏ kl : Fin P.K × Fin P.L, Brow kl =
      C1 ^ (P.K * (P.K - 1) / 2 * P.L) * C2 ^ (P.K * (P.L * (P.L - 1) / 2)) := by
    dsimp [Brow]
    rw [Finset.prod_mul_distrib, Fintype.prod_prod_type, Fintype.prod_prod_type]
    have h1 : ∏ k : Fin P.K, ∏ _l : Fin P.L, C1 ^ k.val = C1 ^ (P.K * (P.K - 1) / 2 * P.L) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_pow, Finset.prod_pow_eq_pow_sum, ← pow_mul]
      congr 1
      have hsum : ∑ k : Fin P.K, k.val = P.K * (P.K - 1) / 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun x => x) P.K]
        exact Finset.sum_range_id P.K
      rw [hsum]
    have h2 : ∏ _k : Fin P.K, ∏ l : Fin P.L, C2 ^ l.val = C2 ^ (P.K * (P.L * (P.L - 1) / 2)) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
      congr 1
      have hsum : ∑ l : Fin P.L, l.val = P.L * (P.L - 1) / 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun x => x) P.L]
        exact Finset.sum_range_id P.L
      rw [hsum, mul_comm]
    rw [h1, h2]
  rw [hprod_Brow] at hub_int
  have hub_real : (|A.det| : ℝ) ≤
      (((P.K * P.L).factorial : ℕ) : ℝ) *
        ((((P.R + P.S) * B + 1 : ℕ) : ℝ) ^ (P.K * (P.K - 1) / 2 * P.L)) *
        ((((α₁ : ℝ) ^ P.R * (α₂ : ℝ) ^ P.S)) ^ (P.K * (P.L * (P.L - 1) / 2))) := by
    have h := (Int.cast_le (R := ℝ)).mpr hub_int
    simp only [C1, C2, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow] at h
    simpa [mul_assoc] using h
  -- 3) 양변에 log 취해 P.hdet_gap 과 모순!
  have hpE_pos : (0 : ℝ) < (p : ℝ) ^ E := pow_pos (by exact_mod_cast hp.pos) E
  have hlog_le := Real.log_le_log hpE_pos (le_trans hlb_real hub_real)
  rw [Real.log_pow] at hlog_le
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by exact_mod_cast (Nat.factorial_pos _).ne') (by positivity),
      Real.log_pow, Real.log_pow,
      Real.log_mul (pow_pos hα₁_pos _).ne' (pow_pos hα₂_pos _).ne',
      Real.log_pow, Real.log_pow] at hlog_le
  have hgap := P.hdet_gap
  linarith

/-- `Fin K × Fin L` 위의 차수 합 `∑ kl, kl.1.val = (K * (K - 1) / 2) * L`. -/
private lemma sum_deg_fin_prod (K L : ℕ) :
    ∑ kl : Fin K × Fin L, kl.1.val = (K * (K - 1) / 2) * L := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun x => x) K, Finset.sum_range_id K, mul_comm]

/-- **정리 20.1 (서로소 지수 차형 `p`-진 2-로그 핵심 정리)**:
`b₁.Coprime b₂`, `p ∤ b₂`, `p^M ∣ α₁^b₁ - α₂^b₂` (`α₁^b₁ ≠ α₂^b₂`)이면
`M < P.K * P.L`! -/
theorem padic_two_log_coprime_diff {p q₁ q₂ b₁ b₂ B M : ℕ} (hp : p.Prime)
    (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hnd₁ : ¬ p ∣ q₁) (hnd₂ : ¬ p ∣ q₂)
    (hb₁_pos : 0 < b₁) (hb₂_pos : 0 < b₂) (hcop : b₁.Coprime b₂) (hnd_b₂ : ¬ p ∣ b₂)
    (hb₁_le : b₁ ≤ B) (hb₂_le : b₂ ≤ B)
    (hne : (q₁ ^ normExp p) ^ b₁ ≠ (q₂ ^ normExp p) ^ b₂)
    (hcong : (p : ℤ) ^ M ∣ ((q₁ ^ normExp p : ℕ) : ℤ) ^ b₁ - ((q₂ ^ normExp p : ℕ) : ℤ) ^ b₂) :
    M < (mkTwoLogParams hp hq₁ hq₂ hnd₁ hnd₂ (by omega : 1 ≤ B)).K *
        (mkTwoLogParams hp hq₁ hq₂ hnd₁ hnd₂ (by omega : 1 ≤ B)).L := by
  set P := mkTwoLogParams hp hq₁ hq₂ hnd₁ hnd₂ (by omega : 1 ≤ B)
  set α₁ : ℕ := q₁ ^ normExp p
  set α₂ : ℕ := q₂ ^ normExp p
  -- 경우 1: 작은 지수 (b₁ < P.R ∧ b₂ < P.S) ⇒ 직접 크기 비교!
  by_cases hsmall : b₁ < P.R ∧ b₂ < P.S
  · have hdiff_pos : 0 < |((α₁ : ℤ) ^ b₁ - (α₂ : ℤ) ^ b₂)| := by
      rw [abs_pos, sub_ne_zero]
      exact_mod_cast hne
    have hcong_abs : (p : ℤ) ^ M ∣ |((α₁ : ℤ) ^ b₁ - (α₂ : ℤ) ^ b₂)| := by
      rcases le_or_gt 0 ((α₁ : ℤ) ^ b₁ - (α₂ : ℤ) ^ b₂) with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_neg h]; exact dvd_neg.mpr hcong
    have hpM_le : (p : ℤ) ^ M ≤ |((α₁ : ℤ) ^ b₁ - (α₂ : ℤ) ^ b₂)| :=
      Int.le_of_dvd hdiff_pos hcong_abs
    have hα₁_ge1 : 1 ≤ α₁ := pow_pos (by omega : 0 < q₁) _
    have hα₂_ge1 : 1 ≤ α₂ := pow_pos (by omega : 0 < q₂) _
    have habs_le : |((α₁ : ℤ) ^ b₁ - (α₂ : ℤ) ^ b₂)| ≤ (α₁ : ℤ) ^ P.R * (α₂ : ℤ) ^ P.S := by
      have h1 : (α₁ : ℤ) ^ b₁ ≤ (α₁ : ℤ) ^ P.R :=
        pow_le_pow_right₀ (by exact_mod_cast hα₁_ge1) hsmall.1.le
      have h2 : (α₂ : ℤ) ^ b₂ ≤ (α₂ : ℤ) ^ P.S :=
        pow_le_pow_right₀ (by exact_mod_cast hα₂_ge1) hsmall.2.le
      have h3 : (1 : ℤ) ≤ (α₁ : ℤ) ^ P.R := one_le_pow₀ (by exact_mod_cast hα₁_ge1)
      have h4 : (1 : ℤ) ≤ (α₂ : ℤ) ^ P.S := one_le_pow₀ (by exact_mod_cast hα₂_ge1)
      have h1_nn : (0 : ℤ) ≤ (α₁ : ℤ) ^ b₁ := by positivity
      have h2_nn : (0 : ℤ) ≤ (α₂ : ℤ) ^ b₂ := by positivity
      rw [abs_le]
      constructor <;> nlinarith
    have hreal : ((p : ℝ) ^ M) ≤ (α₁ : ℝ) ^ P.R * (α₂ : ℝ) ^ P.S := by
      exact_mod_cast le_trans hpM_le habs_le
    have hlog := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) M) hreal
    rw [Real.log_pow, Real.log_mul (pow_pos (by exact_mod_cast hα₁_ge1) _).ne'
      (pow_pos (by exact_mod_cast hα₂_ge1) _).ne', Real.log_pow, Real.log_pow] at hlog
    have hlp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hM_lt : (M : ℝ) < (P.K : ℝ) * (P.L : ℝ) := by
      have h1 : (M : ℝ) * Real.log (p : ℝ) ≤ (P.K : ℝ) * Real.log (p : ℝ) / 2 := by
        linarith [P.hRA1, P.hSA2]
      have hK_pos : (0 : ℝ) < (P.K : ℝ) := by exact_mod_cast (by have := P.hK_ge; omega : 0 < P.K)
      have hL12 : (12 : ℝ) ≤ (P.L : ℝ) := by exact_mod_cast P.hL_ge
      have hM_le_K : (M : ℝ) ≤ (P.K : ℝ) / 2 := by nlinarith
      nlinarith
    exact_mod_cast hM_lt
  · -- 경우 2: P.R ≤ b₁ ∨ P.S ≤ b₂ ⇒ 영점 추정 + 말러 엔진 모순!
    by_contra hge
    push Not at hge
    have hRS : P.R ≤ b₁ ∨ P.S ≤ b₂ := by omega
    have hα₁_gt1 : (1 : ℚ) < (α₁ : ℚ) := by
      have : 1 < α₁ := lt_of_lt_of_le (by have := hp.two_le; omega : 1 < p) (lt_pow_normExp hp hq₁ hnd₁).le
      exact_mod_cast this
    have hα₂_pos_q : (0 : ℚ) < (α₂ : ℚ) := by
      exact_mod_cast pow_pos (by omega : 0 < q₂) (normExp p)
    -- 영점 추정으로부터 비영 행렬식 부분행렬 추출!
    rcases exists_nonzero_det_submatrix_ga_gm hα₁_gt1 hα₂_pos_q hb₁_pos hb₂_pos hcop
      (by have := P.hK_ge; omega) (by have := P.hL_ge; omega) hRS P.hR_gt P.hgrid with ⟨pts, hdet_q⟩
    -- 정수 행렬 A 구성
    let A : Matrix (Fin P.K × Fin P.L) (Fin P.K × Fin P.L) ℤ :=
      Matrix.of fun kl j =>
        ((((pts j).1.val * b₂ + (pts j).2.val * b₁ : ℕ) : ℤ) ^ kl.1.val) *
          ((α₁ : ℤ) ^ (kl.2.val * (pts j).1.val)) * ((α₂ : ℤ) ^ (kl.2.val * (pts j).2.val))
    have hdet_ne : A.det ≠ 0 := by
      intro h0
      apply hdet_q
      have hcast : ((A.det : ℤ) : ℚ) = (Matrix.of fun (kl : Fin P.K × Fin P.L) (j : Fin P.K × Fin P.L) =>
        ((((pts j).1.val * b₂ + (pts j).2.val * b₁ : ℕ) : ℚ) ^ kl.1.val) *
          ((α₁ : ℚ) ^ (kl.2.val * (pts j).1.val)) * ((α₂ : ℚ) ^ (kl.2.val * (pts j).2.val))).det := by
        change (Int.castRingHom ℚ) A.det = _
        rw [RingHom.map_det]
        congr 1; ext kl j; simp [A]
      rw [← hcast, h0, Int.cast_zero]
    -- 단일 밑 γ 리프트!
    have hα₁_c := pow_normExp_sub_one_dvd hp hnd₁
    have hα₂_c := pow_normExp_sub_one_dvd hp hnd₂
    rcases exists_common_base_mod_pow hp hα₁_c.1 hα₁_c.2 hα₂_c.1 hα₂_c.2 hnd_b₂ hcong
      with ⟨γ, hγ1, hγ_α₁, hγ_α₂⟩
    -- 각 l 에 대해 γ^l = 1 + p * d_l
    have hd_ex : ∀ l : Fin P.L, ∃ d : ℤ, (γ : ℤ) ^ l.val = 1 + (p : ℤ) * d := by
      intro l
      have hsub := int_sub_dvd_pow_sub_pow' (γ : ℤ) 1 l.val
      rw [one_pow] at hsub
      rcases hγ1.trans hsub with ⟨d, hd⟩
      exact ⟨d, by linarith⟩
    choose d hd using hd_ex
    -- A kl j ≡ z_j^{kl.1} * (1 + p * d_{kl.2})^{z_j} (mod p^M)!
    have hA_cong : ∀ kl j : Fin P.K × Fin P.L,
        (p : ℤ) ^ M ∣ A kl j -
          ((((pts j).1.val * b₂ + (pts j).2.val * b₁ : ℕ) : ℤ) ^ kl.1.val) *
            (1 + (p : ℤ) * d kl.2) ^ ((pts j).1.val * b₂ + (pts j).2.val * b₁) := by
      intro kl j
      set r := (pts j).1.val
      set s := (pts j).2.val
      set z := r * b₂ + s * b₁
      -- (1 + p * d kl.2)^z = (γ^kl.2)^(r*b₂ + s*b₁) = (γ^b₂)^(kl.2 * r) * (γ^b₁)^(kl.2 * s)
      have hpow_eq : (1 + (p : ℤ) * d kl.2) ^ z =
          ((γ : ℤ) ^ b₂) ^ (kl.2.val * r) * ((γ : ℤ) ^ b₁) ^ (kl.2.val * s) := by
        rw [← hd kl.2, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1; dsimp [z]; ring
      have hγ_α₁' : (p : ℤ) ^ M ∣ (α₁ : ℤ) - (γ : ℤ) ^ b₂ := by
        rcases hγ_α₁ with ⟨k, hk⟩; exact ⟨-k, by linarith⟩
      have hγ_α₂' : (p : ℤ) ^ M ∣ (α₂ : ℤ) - (γ : ℤ) ^ b₁ := by
        rcases hγ_α₂ with ⟨k, hk⟩; exact ⟨-k, by linarith⟩
      have h1 : (p : ℤ) ^ M ∣ (α₁ : ℤ) ^ (kl.2.val * r) - ((γ : ℤ) ^ b₂) ^ (kl.2.val * r) :=
        hγ_α₁'.trans (int_sub_dvd_pow_sub_pow' _ _ _)
      have h2 : (p : ℤ) ^ M ∣ (α₂ : ℤ) ^ (kl.2.val * s) - ((γ : ℤ) ^ b₁) ^ (kl.2.val * s) :=
        hγ_α₂'.trans (int_sub_dvd_pow_sub_pow' _ _ _)
      have hprod : (p : ℤ) ^ M ∣
          (α₁ : ℤ) ^ (kl.2.val * r) * (α₂ : ℤ) ^ (kl.2.val * s) -
          ((γ : ℤ) ^ b₂) ^ (kl.2.val * r) * ((γ : ℤ) ^ b₁) ^ (kl.2.val * s) := by
        have hrew : (α₁ : ℤ) ^ (kl.2.val * r) * (α₂ : ℤ) ^ (kl.2.val * s) -
            ((γ : ℤ) ^ b₂) ^ (kl.2.val * r) * ((γ : ℤ) ^ b₁) ^ (kl.2.val * s) =
            ((α₁ : ℤ) ^ (kl.2.val * r) - ((γ : ℤ) ^ b₂) ^ (kl.2.val * r)) *
              (α₂ : ℤ) ^ (kl.2.val * s) +
            ((γ : ℤ) ^ b₂) ^ (kl.2.val * r) *
              ((α₂ : ℤ) ^ (kl.2.val * s) - ((γ : ℤ) ^ b₁) ^ (kl.2.val * s)) := by ring
        rw [hrew]
        exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
      have hrewA : A kl j - (z : ℤ) ^ kl.1.val * (1 + (p : ℤ) * d kl.2) ^ z =
          (z : ℤ) ^ kl.1.val *
            ((α₁ : ℤ) ^ (kl.2.val * r) * (α₂ : ℤ) ^ (kl.2.val * s) -
             ((γ : ℤ) ^ b₂) ^ (kl.2.val * r) * ((γ : ℤ) ^ b₁) ^ (kl.2.val * s)) := by
        dsimp [A, r, s, z]; rw [hpow_eq]; ring
      rw [hrewA]
      exact dvd_mul_of_dvd_right hprod _
    -- 말러 1D 엔진 적용!
    have hcard_le : Fintype.card (Fin P.K × Fin P.L) ≤ M := by simp [hge]
    have hdvd_raw := mahler_1d_det_dvd p M hcard_le
      (fun j => (pts j).1.val * b₂ + (pts j).2.val * b₁)
      (fun kl => kl.1.val) (fun kl => d kl.2) A hA_cong
    have hcard_eq : Fintype.card (Fin P.K × Fin P.L) = P.K * P.L := by simp
    rw [hcard_eq, sum_deg_fin_prod] at hdvd_raw
    -- 행별 원소 크기 상계
    have hB_row : ∀ kl j : Fin P.K × Fin P.L,
        |A kl j| ≤ ((((P.R + P.S) * B + 1 : ℕ) : ℤ) ^ kl.1.val) *
          (((α₁ ^ P.R * α₂ ^ P.S : ℕ) : ℤ) ^ kl.2.val) := by
      intro kl j
      have hnonneg : (0 : ℤ) ≤ A kl j := by dsimp [A]; positivity
      rw [abs_of_nonneg hnonneg]
      dsimp [A]
      rw [mul_assoc]
      have hz_le : (pts j).1.val * b₂ + (pts j).2.val * b₁ ≤ (P.R + P.S) * B + 1 := by
        have h1 : (pts j).1.val ≤ P.R := (pts j).1.isLt.le
        have h2 : (pts j).2.val ≤ P.S := (pts j).2.isLt.le
        nlinarith
      have hpow1 : ((((pts j).1.val * b₂ + (pts j).2.val * b₁ : ℕ) : ℤ) ^ kl.1.val) ≤
          ((((P.R + P.S) * B + 1 : ℕ) : ℤ) ^ kl.1.val) :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hz_le) _
      have hα₁_ge1 : (1 : ℤ) ≤ (α₁ : ℤ) := by exact_mod_cast pow_pos (by omega : 0 < q₁) _
      have hα₂_ge1 : (1 : ℤ) ≤ (α₂ : ℤ) := by exact_mod_cast pow_pos (by omega : 0 < q₂) _
      have hpow2 : (α₁ : ℤ) ^ (kl.2.val * (pts j).1.val) * (α₂ : ℤ) ^ (kl.2.val * (pts j).2.val) ≤
          (((α₁ ^ P.R * α₂ ^ P.S : ℕ) : ℤ) ^ kl.2.val) := by
        push_cast
        rw [mul_pow, ← pow_mul, ← pow_mul]
        have h1 : (α₁ : ℤ) ^ (kl.2.val * (pts j).1.val) ≤ (α₁ : ℤ) ^ (P.R * kl.2.val) :=
          pow_le_pow_right₀ hα₁_ge1 (by nlinarith [(pts j).1.isLt])
        have h2 : (α₂ : ℤ) ^ (kl.2.val * (pts j).2.val) ≤ (α₂ : ℤ) ^ (P.S * kl.2.val) :=
          pow_le_pow_right₀ hα₂_ge1 (by nlinarith [(pts j).2.isLt])
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      exact mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
    exact det_contradiction_of_bounds hp hq₁ hq₂ P A hdet_ne hdvd_raw hB_row

/-- **정리 20.2 (서로소 지수 곱형 `p`-진 2-로그 핵심 정리)**:
`b₁.Coprime b₂`, `p ∤ b₂`, `p^M ∣ α₁^b₁ * α₂^b₂ - 1`이면 `M < P.K * P.L`! -/
theorem padic_two_log_coprime_prod {p q₁ q₂ b₁ b₂ B M : ℕ} (hp : p.Prime)
    (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hnd₁ : ¬ p ∣ q₁) (hnd₂ : ¬ p ∣ q₂)
    (hb₁_pos : 0 < b₁) (hb₂_pos : 0 < b₂) (hcop : b₁.Coprime b₂) (hnd_b₂ : ¬ p ∣ b₂)
    (hb₁_le : b₁ ≤ B) (hb₂_le : b₂ ≤ B)
    (hcong : (p : ℤ) ^ M ∣ ((q₁ ^ normExp p : ℕ) : ℤ) ^ b₁ * ((q₂ ^ normExp p : ℕ) : ℤ) ^ b₂ - 1) :
    M < (mkTwoLogParams hp hq₁ hq₂ hnd₁ hnd₂ (by omega : 1 ≤ B)).K *
        (mkTwoLogParams hp hq₁ hq₂ hnd₁ hnd₂ (by omega : 1 ≤ B)).L := by
  set P := mkTwoLogParams hp hq₁ hq₂ hnd₁ hnd₂ (by omega : 1 ≤ B)
  set α₁ : ℕ := q₁ ^ normExp p
  set α₂ : ℕ := q₂ ^ normExp p
  have hα₁_ge2 : 2 ≤ α₁ := le_trans (by omega : 2 ≤ q₁) (Nat.le_self_pow (normExp_pos hp).ne' q₁)
  have hα₂_ge2 : 2 ≤ α₂ := le_trans (by omega : 2 ≤ q₂) (Nat.le_self_pow (normExp_pos hp).ne' q₂)
  -- 경우 1: 작은 지수 (b₁ < P.R ∧ b₂ < P.S) ⇒ 직접 크기 비교!
  by_cases hsmall : b₁ < P.R ∧ b₂ < P.S
  · have hprod_gt1 : 1 < α₁ ^ b₁ * α₂ ^ b₂ := by
      have h1 : 2 ≤ α₁ ^ b₁ := le_trans hα₁_ge2 (Nat.le_self_pow hb₁_pos.ne' α₁)
      have h2 : 2 ≤ α₂ ^ b₂ := le_trans hα₂_ge2 (Nat.le_self_pow hb₂_pos.ne' α₂)
      nlinarith
    have hdiff_pos : (0 : ℤ) < (α₁ : ℤ) ^ b₁ * (α₂ : ℤ) ^ b₂ - 1 := by
      have : (1 : ℤ) < (α₁ : ℤ) ^ b₁ * (α₂ : ℤ) ^ b₂ := by exact_mod_cast hprod_gt1
      linarith
    have hpM_le : (p : ℤ) ^ M ≤ (α₁ : ℤ) ^ b₁ * (α₂ : ℤ) ^ b₂ - 1 :=
      Int.le_of_dvd hdiff_pos hcong
    have hle_RS : (α₁ : ℤ) ^ b₁ * (α₂ : ℤ) ^ b₂ - 1 ≤ (α₁ : ℤ) ^ P.R * (α₂ : ℤ) ^ P.S := by
      have h1 : (α₁ : ℤ) ^ b₁ ≤ (α₁ : ℤ) ^ P.R :=
        pow_le_pow_right₀ (by omega) hsmall.1.le
      have h2 : (α₂ : ℤ) ^ b₂ ≤ (α₂ : ℤ) ^ P.S :=
        pow_le_pow_right₀ (by omega) hsmall.2.le
      have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    have hreal : ((p : ℝ) ^ M) ≤ (α₁ : ℝ) ^ P.R * (α₂ : ℝ) ^ P.S := by
      exact_mod_cast le_trans hpM_le hle_RS
    have hlog := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) M) hreal
    rw [Real.log_pow, Real.log_mul (pow_pos (by exact_mod_cast (by omega : 0 < α₁)) _).ne'
      (pow_pos (by exact_mod_cast (by omega : 0 < α₂)) _).ne', Real.log_pow, Real.log_pow] at hlog
    have hlp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hM_lt : (M : ℝ) < (P.K : ℝ) * (P.L : ℝ) := by
      have h1 : (M : ℝ) * Real.log (p : ℝ) ≤ (P.K : ℝ) * Real.log (p : ℝ) / 2 := by
        linarith [P.hRA1, P.hSA2]
      have hK_pos : (0 : ℝ) < (P.K : ℝ) := by exact_mod_cast (by have := P.hK_ge; omega : 0 < P.K)
      have hL12 : (12 : ℝ) ≤ (P.L : ℝ) := by exact_mod_cast P.hL_ge
      have hM_le_K : (M : ℝ) ≤ (P.K : ℝ) / 2 := by nlinarith
      nlinarith
    exact_mod_cast hM_lt
  · -- 경우 2: P.R ≤ b₁ ∨ P.S ≤ b₂ ⇒ (α₁, α₂⁻¹) 에 영점 추정 + 반전 좌표 s' = S - 1 - s!
    by_contra hge
    push Not at hge
    have hRS : P.R ≤ b₁ ∨ P.S ≤ b₂ := by omega
    have hα₁_gt1 : (1 : ℚ) < (α₁ : ℚ) := by exact_mod_cast (by omega : 1 < α₁)
    have hα₂_inv_pos : (0 : ℚ) < ((α₂ : ℚ))⁻¹ := inv_pos.mpr (by exact_mod_cast (by omega : 0 < α₂))
    rcases exists_nonzero_det_submatrix_ga_gm hα₁_gt1 hα₂_inv_pos hb₁_pos hb₂_pos hcop
      (by have := P.hK_ge; omega) (by have := P.hL_ge; omega) hRS P.hR_gt P.hgrid with ⟨pts, hdet_q⟩
    -- 정수 행렬 A: y_{r,s} = α₁^r * α₂^(S - 1 - s)!
    let A : Matrix (Fin P.K × Fin P.L) (Fin P.K × Fin P.L) ℤ :=
      Matrix.of fun kl j =>
        ((((pts j).1.val * b₂ + (pts j).2.val * b₁ : ℕ) : ℤ) ^ kl.1.val) *
          ((α₁ : ℤ) ^ (kl.2.val * (pts j).1.val)) *
          ((α₂ : ℤ) ^ (kl.2.val * (P.S - 1 - (pts j).2.val)))
    have hdet_ne : A.det ≠ 0 := by
      intro h0
      apply hdet_q
      -- A_ℚ = diag(α₂^{l*(S-1)}) * M_q 이므로 A.det = 0 ⇒ M_q.det = 0!
      set Mq : Matrix (Fin P.K × Fin P.L) (Fin P.K × Fin P.L) ℚ :=
        Matrix.of fun kl j =>
          ((((pts j).1.val * b₂ + (pts j).2.val * b₁ : ℕ) : ℚ) ^ kl.1.val) *
            ((α₁ : ℚ) ^ (kl.2.val * (pts j).1.val)) *
            (((α₂ : ℚ))⁻¹ ^ (kl.2.val * (pts j).2.val))
      let w : Fin P.K × Fin P.L → ℚ := fun kl => (α₂ : ℚ) ^ (kl.2.val * (P.S - 1))
      have hAq : (Int.castRingHom ℚ).mapMatrix A = Matrix.diagonal w * Mq := by
        ext kl j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
          Matrix.diagonal_mul, A, Mq, w, Matrix.of_apply]
        push_cast
        have hα₂_ne : (α₂ : ℚ) ≠ 0 := by exact_mod_cast (by omega : α₂ ≠ 0)
        have hsub : kl.2.val * (P.S - 1 - (pts j).2.val) + kl.2.val * (pts j).2.val =
            kl.2.val * (P.S - 1) := by
          have hs_le : (pts j).2.val ≤ P.S - 1 := Nat.le_sub_one_of_lt (pts j).2.isLt
          rw [← Nat.mul_add, Nat.sub_add_cancel hs_le]
        rw [inv_pow]
        have hcancel : (α₂ : ℚ) ^ (kl.2.val * (P.S - 1)) * ((α₂ : ℚ) ^ (kl.2.val * (pts j).2.val))⁻¹ =
            (α₂ : ℚ) ^ (kl.2.val * (P.S - 1 - (pts j).2.val)) := by
          rw [← hsub, pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ hα₂_ne)]
        calc
          (((pts j).1.val : ℚ) * (b₂ : ℚ) + ((pts j).2.val : ℚ) * (b₁ : ℚ)) ^ kl.1.val *
              (α₁ : ℚ) ^ (kl.2.val * (pts j).1.val) *
              (α₂ : ℚ) ^ (kl.2.val * (P.S - 1 - (pts j).2.val))
              = (((pts j).1.val : ℚ) * (b₂ : ℚ) + ((pts j).2.val : ℚ) * (b₁ : ℚ)) ^ kl.1.val *
                (α₁ : ℚ) ^ (kl.2.val * (pts j).1.val) *
                ((α₂ : ℚ) ^ (kl.2.val * (P.S - 1)) * ((α₂ : ℚ) ^ (kl.2.val * (pts j).2.val))⁻¹) := by
                  rw [hcancel]
          _ = (α₂ : ℚ) ^ (kl.2.val * (P.S - 1)) *
                ((((pts j).1.val : ℚ) * (b₂ : ℚ) + ((pts j).2.val : ℚ) * (b₁ : ℚ)) ^ kl.1.val *
                  (α₁ : ℚ) ^ (kl.2.val * (pts j).1.val) *
                  ((α₂ : ℚ) ^ (kl.2.val * (pts j).2.val))⁻¹) := by ring
      have hdet_eq : ((A.det : ℤ) : ℚ) = (∏ kl : Fin P.K × Fin P.L, w kl) * Mq.det := by
        change (Int.castRingHom ℚ) A.det = _
        rw [RingHom.map_det, hAq, Matrix.det_mul, Matrix.det_diagonal]
      rw [h0, Int.cast_zero] at hdet_eq
      have hprod_ne : ∏ kl : Fin P.K × Fin P.L, w kl ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun kl _ => pow_ne_zero _ (by exact_mod_cast (by omega : α₂ ≠ 0))
      exact (mul_eq_zero.mp hdet_eq.symm).resolve_left hprod_ne
    -- 곱셈형 단일 밑 γ 리프트!
    have hα₁_c := pow_normExp_sub_one_dvd hp hnd₁
    have hα₂_c := pow_normExp_sub_one_dvd hp hnd₂
    rcases exists_common_base_mod_pow_prod hp hα₁_c.1 hα₁_c.2 hα₂_c.1 hα₂_c.2 hnd_b₂ hcong
      with ⟨γ, hγ1, hγ_α₁, hγ_α₂⟩
    -- 행 스케일링 행렬 A' = diag(γ^{l * b₁ * (S - 1)}) * A!
    let scale : Fin P.K × Fin P.L → ℤ := fun kl => (γ : ℤ) ^ (kl.2.val * b₁ * (P.S - 1))
    let A' : Matrix (Fin P.K × Fin P.L) (Fin P.K × Fin P.L) ℤ := Matrix.diagonal scale * A
    have hd_ex : ∀ l : Fin P.L, ∃ d : ℤ, (γ : ℤ) ^ l.val = 1 + (p : ℤ) * d := by
      intro l
      have hsub := int_sub_dvd_pow_sub_pow' (γ : ℤ) 1 l.val
      rw [one_pow] at hsub
      rcases hγ1.trans hsub with ⟨d, hd⟩
      exact ⟨d, by linarith⟩
    choose d hd using hd_ex
    -- A' kl j ≡ z_j^{kl.1} * (1 + p * d_{kl.2})^{z_j} (mod p^M)!
    have hA'_cong : ∀ kl j : Fin P.K × Fin P.L,
        (p : ℤ) ^ M ∣ A' kl j -
          ((((pts j).1.val * b₂ + (pts j).2.val * b₁ : ℕ) : ℤ) ^ kl.1.val) *
            (1 + (p : ℤ) * d kl.2) ^ ((pts j).1.val * b₂ + (pts j).2.val * b₁) := by
      intro kl j
      set r := (pts j).1.val
      set s := (pts j).2.val
      set s' := P.S - 1 - s
      set z := r * b₂ + s * b₁
      have hs_eq : s' + s = P.S - 1 := Nat.sub_add_cancel (Nat.le_sub_one_of_lt (pts j).2.isLt)
      -- scale kl * (α₁^(l*r) * α₂^(l*s')) = (α₁^(l*r)) * ((γ^b₁ * α₂)^(l*s')) * (γ^(l*b₁*s))
      -- ≡ (γ^b₂)^(l*r) * 1 * (γ^b₁)^(l*s) = (γ^l)^z = (1 + p * d kl.2)^z (mod p^M)!
      have hA'_val : A' kl j = (z : ℤ) ^ kl.1.val *
          ((α₁ : ℤ) ^ (kl.2.val * r) * (((γ : ℤ) ^ b₁ * (α₂ : ℤ)) ^ (kl.2.val * s')) *
            ((γ : ℤ) ^ (kl.2.val * b₁ * s))) := by
        simp only [A', Matrix.diagonal_mul, scale, A, Matrix.of_apply]
        have hsplit : kl.2.val * b₁ * (P.S - 1) = kl.2.val * b₁ * s' + kl.2.val * b₁ * s := by
          rw [← Nat.mul_add, hs_eq]
        rw [hsplit, pow_add, mul_pow, ← pow_mul]
        have heq1 : b₁ * (kl.2.val * s') = kl.2.val * b₁ * s' := by ring
        rw [heq1]; dsimp [z, r, s, s']; ring
      have hpow_eq : (1 + (p : ℤ) * d kl.2) ^ z =
          ((γ : ℤ) ^ b₂) ^ (kl.2.val * r) * (1 : ℤ) * ((γ : ℤ) ^ (kl.2.val * b₁ * s)) := by
        rw [← hd kl.2, mul_one, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1; dsimp [z]; ring
      have hγ_α₁' : (p : ℤ) ^ M ∣ (α₁ : ℤ) - (γ : ℤ) ^ b₂ := by
        rcases hγ_α₁ with ⟨k, hk⟩; exact ⟨-k, by linarith⟩
      have h1 : (p : ℤ) ^ M ∣ (α₁ : ℤ) ^ (kl.2.val * r) - ((γ : ℤ) ^ b₂) ^ (kl.2.val * r) :=
        hγ_α₁'.trans (int_sub_dvd_pow_sub_pow' _ _ _)
      have h2 : (p : ℤ) ^ M ∣ ((γ : ℤ) ^ b₁ * (α₂ : ℤ)) ^ (kl.2.val * s') - 1 := by
        have hsub := int_sub_dvd_pow_sub_pow' ((γ : ℤ) ^ b₁ * (α₂ : ℤ)) 1 (kl.2.val * s')
        rw [one_pow] at hsub
        exact hγ_α₂.trans hsub
      have hprod : (p : ℤ) ^ M ∣
          (α₁ : ℤ) ^ (kl.2.val * r) * ((γ : ℤ) ^ b₁ * (α₂ : ℤ)) ^ (kl.2.val * s') -
          ((γ : ℤ) ^ b₂) ^ (kl.2.val * r) * 1 := by
        have hrew : (α₁ : ℤ) ^ (kl.2.val * r) * ((γ : ℤ) ^ b₁ * (α₂ : ℤ)) ^ (kl.2.val * s') -
            ((γ : ℤ) ^ b₂) ^ (kl.2.val * r) * 1 =
            ((α₁ : ℤ) ^ (kl.2.val * r) - ((γ : ℤ) ^ b₂) ^ (kl.2.val * r)) *
              ((γ : ℤ) ^ b₁ * (α₂ : ℤ)) ^ (kl.2.val * s') +
            ((γ : ℤ) ^ b₂) ^ (kl.2.val * r) *
              (((γ : ℤ) ^ b₁ * (α₂ : ℤ)) ^ (kl.2.val * s') - 1) := by ring
        rw [hrew]
        exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
      rw [hA'_val, hpow_eq]
      have hrew : (z : ℤ) ^ kl.1.val *
            ((α₁ : ℤ) ^ (kl.2.val * r) * ((γ : ℤ) ^ b₁ * (α₂ : ℤ)) ^ (kl.2.val * s') *
              (γ : ℤ) ^ (kl.2.val * b₁ * s)) -
            (z : ℤ) ^ kl.1.val *
            (((γ : ℤ) ^ b₂) ^ (kl.2.val * r) * 1 * (γ : ℤ) ^ (kl.2.val * b₁ * s)) =
          ((z : ℤ) ^ kl.1.val * (γ : ℤ) ^ (kl.2.val * b₁ * s)) *
            ((α₁ : ℤ) ^ (kl.2.val * r) * ((γ : ℤ) ^ b₁ * (α₂ : ℤ)) ^ (kl.2.val * s') -
              ((γ : ℤ) ^ b₂) ^ (kl.2.val * r) * 1) := by ring
      rw [hrew]
      exact dvd_mul_of_dvd_right hprod _
    have hcard_le : Fintype.card (Fin P.K × Fin P.L) ≤ M := by simp [hge]
    have hdvd_A' := mahler_1d_det_dvd p M hcard_le
      (fun j => (pts j).1.val * b₂ + (pts j).2.val * b₁)
      (fun kl => kl.1.val) (fun kl => d kl.2) A' hA'_cong
    have hcard_eq : Fintype.card (Fin P.K × Fin P.L) = P.K * P.L := by simp
    rw [hcard_eq, sum_deg_fin_prod] at hdvd_A'
    -- A'.det = (∏ scale) * A.det 이고 gcd(p, γ) = 1 이므로 p^E ∣ A.det!
    have hdvd_A : (p : ℤ) ^ ((P.K * P.L) * (P.K * P.L - 1) / 2 - (P.K * (P.K - 1) / 2) * P.L) ∣ A.det := by
      have hdet_A' : A'.det = (∏ kl : Fin P.K × Fin P.L, scale kl) * A.det := by
        dsimp [A']; rw [Matrix.det_mul, Matrix.det_diagonal]
      rw [hdet_A'] at hdvd_A'
      have hcop_pγ : IsCoprime (p : ℤ) (γ : ℤ) := by
        rcases hγ1 with ⟨t, ht⟩
        exact ⟨-t, 1, by linarith⟩
      have hcop_prod : IsCoprime ((p : ℤ) ^ ((P.K * P.L) * (P.K * P.L - 1) / 2 - (P.K * (P.K - 1) / 2) * P.L))
          (∏ kl : Fin P.K × Fin P.L, scale kl) :=
        IsCoprime.pow_left (IsCoprime.prod_right fun kl _ => hcop_pγ.pow_right)
      exact hcop_prod.dvd_of_dvd_mul_left hdvd_A'
    have hB_row : ∀ kl j : Fin P.K × Fin P.L,
        |A kl j| ≤ ((((P.R + P.S) * B + 1 : ℕ) : ℤ) ^ kl.1.val) *
          (((α₁ ^ P.R * α₂ ^ P.S : ℕ) : ℤ) ^ kl.2.val) := by
      intro kl j
      have hnonneg : (0 : ℤ) ≤ A kl j := by dsimp [A]; positivity
      rw [abs_of_nonneg hnonneg]
      dsimp [A]
      rw [mul_assoc]
      have hz_le : (pts j).1.val * b₂ + (pts j).2.val * b₁ ≤ (P.R + P.S) * B + 1 := by
        have h1 : (pts j).1.val ≤ P.R := (pts j).1.isLt.le
        have h2 : (pts j).2.val ≤ P.S := (pts j).2.isLt.le
        nlinarith
      have hpow1 : ((((pts j).1.val * b₂ + (pts j).2.val * b₁ : ℕ) : ℤ) ^ kl.1.val) ≤
          ((((P.R + P.S) * B + 1 : ℕ) : ℤ) ^ kl.1.val) :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hz_le) _
      have hpow2 : (α₁ : ℤ) ^ (kl.2.val * (pts j).1.val) *
            (α₂ : ℤ) ^ (kl.2.val * (P.S - 1 - (pts j).2.val)) ≤
          (((α₁ ^ P.R * α₂ ^ P.S : ℕ) : ℤ) ^ kl.2.val) := by
        push_cast
        rw [mul_pow, ← pow_mul, ← pow_mul]
        have h1 : (α₁ : ℤ) ^ (kl.2.val * (pts j).1.val) ≤ (α₁ : ℤ) ^ (P.R * kl.2.val) :=
          pow_le_pow_right₀ (by omega) (by nlinarith [(pts j).1.isLt])
        have h2 : (α₂ : ℤ) ^ (kl.2.val * (P.S - 1 - (pts j).2.val)) ≤ (α₂ : ℤ) ^ (P.S * kl.2.val) :=
          pow_le_pow_right₀ (by omega) (by
            have hle : P.S - 1 - (pts j).2.val ≤ P.S := by omega
            calc
              kl.2.val * (P.S - 1 - (pts j).2.val) ≤ kl.2.val * P.S := Nat.mul_le_mul_left _ hle
              _ = P.S * kl.2.val := mul_comm _ _)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      exact mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
    exact det_contradiction_of_bounds hp hq₁ hq₂ P A hdet_ne hdvd_A hB_row

/-! ## 4. 일반 임의 지수 무조건부 `p`-진 2-로그 정리 (차 · 합 · 곱±1 모두!) -/

/-- `x ≡ y ≡ 1 (mod p / mod 4)`인 `y < x`와 `g ≥ 1`에 대해
`(x^g - y^g).factorization p ≤ (x - y).factorization p + g.factorization p + 1` (LTE). -/
private lemma factorization_pow_sub_pow_le_of_congr {p x y g : ℕ} (hp : p.Prime)
    (hyx : y < x) (hg : 0 < g) (hnd_x : ¬ p ∣ x)
    (hxy : p ∣ x - y) (hxy4 : p = 2 → 4 ∣ x - y) :
    (x ^ g - y ^ g).factorization p ≤ (x - y).factorization p + g.factorization p + 1 := by
  have hD_pos : 0 < x ^ g - y ^ g := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hyx hg.ne')
  have hxy_pos : 0 < x - y := Nat.sub_pos_of_lt hyx
  rcases hp.eq_two_or_odd' with rfl | hodd
  · -- p = 2: x^g - y^g ∣ x^(2g) - y^(2g), 4 ∣ x - y 및 2 ∤ x ⇒ v_2(x + y) = 1!
    have h4 : 4 ∣ x - y := hxy4 rfl
    have h2 : 2 ∣ x - y := dvd_trans (by norm_num) h4
    have hdvd2 : x ^ g - y ^ g ∣ x ^ (2 * g) - y ^ (2 * g) := by
      have hrew : x ^ (2 * g) - y ^ (2 * g) = (x ^ g) ^ 2 - (y ^ g) ^ 2 := by
        rw [mul_comm, pow_mul, pow_mul]
      rw [hrew]; exact Nat.sub_dvd_pow_sub_pow (x ^ g) (y ^ g) 2
    have hD2_pos : 0 < x ^ (2 * g) - y ^ (2 * g) :=
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hyx (by omega))
    have hfac_le : (x ^ g - y ^ g).factorization 2 ≤ (x ^ (2 * g) - y ^ (2 * g)).factorization 2 :=
      (Nat.factorization_le_iff_dvd hD_pos.ne' hD2_pos.ne').mpr hdvd2 2
    have hlte := Nat.multiplicity_pow_two_sub_pow hyx h2 hnd_x (show 2 * g ≠ 0 by omega)
      (even_two_mul g)
    have hmul_2g : multiplicity 2 (2 * g) = multiplicity 2 g + 1 := by
      rw [Nat.multiplicity_eq_factorization Nat.prime_two,
          Nat.multiplicity_eq_factorization Nat.prime_two,
          Nat.factorization_mul (by norm_num) hg.ne', Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two, add_comm]
    have hfac_eq : (x ^ (2 * g) - y ^ (2 * g)).factorization 2 =
        (x + y).factorization 2 + (x - y).factorization 2 + g.factorization 2 := by
      rw [Nat.factorization_def _ Nat.prime_two,
          Nat.factorization_def _ Nat.prime_two,
          Nat.factorization_def _ Nat.prime_two,
          Nat.factorization_def _ Nat.prime_two]
      omega
    -- x ≡ y (mod 4) 이고 x 홀수 ⇒ x + y ≡ 2 (mod 4) ⇒ (x + y).factorization 2 = 1!
    have hxy_add_not4 : ¬ (4 ∣ x + y) := by
      have hx_odd : x % 2 = 1 := by omega
      have hmod4 : x % 4 = y % 4 := by omega
      omega
    have hadd_fac : (x + y).factorization 2 ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h4_dvd : 2 ^ 2 ∣ x + y :=
        (Nat.pow_dvd_pow 2 hgt).trans (Nat.ordProj_dvd (x + y) 2)
      exact hxy_add_not4 (by simpa using h4_dvd)
    omega
  · -- 홀수 소수 p: 직접 Nat.multiplicity_pow_sub_pow 적용!
    haveI : Fact p.Prime := ⟨hp⟩
    have hlte := Nat.multiplicity_pow_sub_pow hodd hyx hxy hnd_x hg.ne'
    have hfac_eq : (x ^ g - y ^ g).factorization p =
        (x - y).factorization p + g.factorization p := by
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      omega
    omega

/-- `p^M ∣ x^g - y^g`에서 지수 `g`의 `p`-진 기여를 분리: `x ≠ y`이고 `x ≡ y ≡ 1 (mod p/4)`이면
`p^(M - g.factorization p - 1) ∣ x - y`! -/
private lemma dvd_sub_of_pow_dvd_pow_sub_pow_int {p x y g M : ℕ} (hp : p.Prime)
    (hne : x ≠ y) (hg : 0 < g) (hnd_x : ¬ p ∣ x) (hnd_y : ¬ p ∣ y)
    (hx1 : (p : ℤ) ∣ (x : ℤ) - 1) (hx4 : p = 2 → (4 : ℤ) ∣ (x : ℤ) - 1)
    (hy1 : (p : ℤ) ∣ (y : ℤ) - 1) (hy4 : p = 2 → (4 : ℤ) ∣ (y : ℤ) - 1)
    (hdvd : (p : ℤ) ^ M ∣ (x : ℤ) ^ g - (y : ℤ) ^ g) :
    (p : ℤ) ^ (M - g.factorization p - 1) ∣ (x : ℤ) - (y : ℤ) := by
  -- 대칭성으로 y < x 인 경우로 환원!
  suffices hlt : ∀ a b : ℕ, b < a → ¬ p ∣ a →
      ((p : ℤ) ∣ (a : ℤ) - 1) → (p = 2 → (4 : ℤ) ∣ (a : ℤ) - 1) →
      ((p : ℤ) ∣ (b : ℤ) - 1) → (p = 2 → (4 : ℤ) ∣ (b : ℤ) - 1) →
      (p : ℤ) ^ M ∣ (a : ℤ) ^ g - (b : ℤ) ^ g →
      (p : ℤ) ^ (M - g.factorization p - 1) ∣ (a : ℤ) - (b : ℤ) by
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · have hdvd' : (p : ℤ) ^ M ∣ (y : ℤ) ^ g - (x : ℤ) ^ g := by
        simpa [neg_sub] using dvd_neg.mpr hdvd
      have hres := hlt y x hxy hnd_y hy1 hy4 hx1 hx4 hdvd'
      simpa [neg_sub] using dvd_neg.mpr hres
    · exact hlt x y hyx hnd_x hx1 hx4 hy1 hy4 hdvd
  intro a b hba hnda ha1 ha4 hb1 hb4 hdvd_ab
  have hab_p : p ∣ a - b := by
    rw [← Int.ofNat_dvd, Int.ofNat_sub hba.le]
    have hrew : (a : ℤ) - (b : ℤ) = ((a : ℤ) - 1) - ((b : ℤ) - 1) := by ring
    rw [hrew]; exact dvd_sub ha1 hb1
  have hab_4 : p = 2 → 4 ∣ a - b := by
    intro hp2
    rw [← Int.ofNat_dvd, Int.ofNat_sub hba.le]
    have hrew : (a : ℤ) - (b : ℤ) = ((a : ℤ) - 1) - ((b : ℤ) - 1) := by ring
    rw [hrew]; exact dvd_sub (ha4 hp2) (hb4 hp2)
  have hnat_dvd : p ^ M ∣ a ^ g - b ^ g := by
    rw [← Int.ofNat_dvd, Int.ofNat_sub (Nat.pow_le_pow_left hba.le g)]
    simpa [Nat.cast_pow] using hdvd_ab
  have hD_pos : 0 < a ^ g - b ^ g := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hba hg.ne')
  have hM_le : M ≤ (a ^ g - b ^ g).factorization p := by
    have h1 := (Nat.factorization_le_iff_dvd (pow_pos hp.pos M).ne' hD_pos.ne').mpr hnat_dvd p
    rwa [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self hp, mul_one] at h1
  have hlte := factorization_pow_sub_pow_le_of_congr hp hba hg hnda hab_p hab_4
  have hle_ab : M - g.factorization p - 1 ≤ (a - b).factorization p := by omega
  have hpow_dvd : p ^ (M - g.factorization p - 1) ∣ a - b :=
    (Nat.pow_dvd_pow p hle_ab).trans (Nat.ordProj_dvd (a - b) p)
  rw [← Int.ofNat_dvd, Int.ofNat_sub hba.le] at hpow_dvd
  simpa [Nat.cast_pow] using hpow_dvd

/-- `p`-진 두 로그 선형형식의 공통 우변 상수식. -/
noncomputable def twoLogBoundExpr (p q₁ q₂ B : ℕ) : ℝ :=
  (1200010 : ℝ) *
    ((p : ℝ) ^ 2 * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) / (Real.log (p : ℝ)) ^ 2) *
    (Real.log ((B : ℝ) + 2) +
      Real.log ((p : ℝ) * Real.log (q₁ : ℝ) + 2) +
      Real.log ((p : ℝ) * Real.log (q₂ : ℝ) + 2) + 5) ^ 3

/-- `twoLogBoundExpr`는 `(q₁, q₂)`에 대해 대칭이다! -/
lemma twoLogBoundExpr_comm (p q₁ q₂ B : ℕ) :
    twoLogBoundExpr p q₁ q₂ B = twoLogBoundExpr p q₂ q₁ B := by
  unfold twoLogBoundExpr
  ring

/-- 보조 부등식: `M' < K * L`이고 `g ≤ B`이면 `M ≤ twoLogBoundExpr p q₁ q₂ B`! -/
private lemma combine_KL_and_gcd {p q₁ q₂ B g M : ℕ} (hp : p.Prime)
    (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hnd₁ : ¬ p ∣ q₁) (hnd₂ : ¬ p ∣ q₂)
    (hB : 1 ≤ B) (hg_pos : 0 < g) (hg_le : g ≤ B)
    (hM_lt : M - g.factorization p - 1 <
      (mkTwoLogParams hp hq₁ hq₂ hnd₁ hnd₂ hB).K *
      (mkTwoLogParams hp hq₁ hq₂ hnd₁ hnd₂ hB).L) :
    (M : ℝ) ≤ twoLogBoundExpr p q₁ q₂ B := by
  set P := mkTwoLogParams hp hq₁ hq₂ hnd₁ hnd₂ hB
  -- g.factorization p + 1 ≤ 2 * log(B + 2) + 1 ≤ 2 * X_big
  have hfac_le : (g.factorization p : ℝ) ≤ 2 * Real.log ((B : ℝ) + 2) := by
    have hpow : 2 ^ g.factorization p ≤ B := by
      calc
        2 ^ g.factorization p ≤ p ^ g.factorization p := Nat.pow_le_pow_left hp.two_le _
        _ ≤ g := Nat.ordProj_le p hg_pos.ne'
        _ ≤ B := hg_le
    have hreal : (2 : ℝ) ^ g.factorization p ≤ (B : ℝ) + 2 := by
      have : ((2 ^ g.factorization p : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hpow
      push_cast at this; linarith
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ g.factorization p) hreal
    rw [Real.log_pow] at hlog
    nlinarith [log_two_gt_half, Nat.cast_nonneg (α := ℝ) (g.factorization p)]
  set X_big : ℝ := Real.log ((B : ℝ) + 2) +
    Real.log ((p : ℝ) * Real.log (q₁ : ℝ) + 2) +
    Real.log ((p : ℝ) * Real.log (q₂ : ℝ) + 2) + 5
  have hq1_l : 0 ≤ Real.log (q₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₁))
  have hq2_l : 0 ≤ Real.log (q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₂))
  have hX_ge5 : 5 ≤ X_big := by
    have h1 : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
    have h2 : 0 ≤ Real.log ((p : ℝ) * Real.log (q₁ : ℝ) + 2) := Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) p])
    have h3 : 0 ≤ Real.log ((p : ℝ) * Real.log (q₂ : ℝ) + 2) := Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) p])
    dsimp [X_big]; linarith
  have hlp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hratio_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
    have hA1 : Real.log (p : ℝ) ≤ (p : ℝ) * Real.log (q₁ : ℝ) := by
      have hlt := lt_pow_normExp hp hq₁ hnd₁
      have hl : Real.log (p : ℝ) ≤ Real.log ((q₁ ^ normExp p : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hlt.le)
      rw [Nat.cast_pow, Real.log_pow] at hl
      exact le_trans hl (mul_le_mul_of_nonneg_right (by exact_mod_cast normExp_le hp) hq1_l)
    have hA2 : Real.log (p : ℝ) ≤ (p : ℝ) * Real.log (q₂ : ℝ) := by
      have hlt := lt_pow_normExp hp hq₂ hnd₂
      have hl : Real.log (p : ℝ) ≤ Real.log ((q₂ ^ normExp p : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hlt.le)
      rw [Nat.cast_pow, Real.log_pow] at hl
      exact le_trans hl (mul_le_mul_of_nonneg_right (by exact_mod_cast normExp_le hp) hq2_l)
    rw [one_le_div (by positivity)]
    have hmul := mul_le_mul hA1 hA2 hlp_pos.le (by positivity)
    nlinarith
  have hM_le_nat : M ≤ P.K * P.L + g.factorization p + 1 := by omega
  have hM_real : (M : ℝ) ≤ ((P.K * P.L : ℕ) : ℝ) + (g.factorization p : ℝ) + 1 := by
    exact_mod_cast hM_le_nat
  have hextra : (g.factorization p : ℝ) + 1 ≤
      10 * ((p : ℝ) ^ 2 * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) / (Real.log (p : ℝ)) ^ 2) * X_big ^ 3 := by
    have hlogB_le : Real.log ((B : ℝ) + 2) ≤ X_big := by
      have h2 : 0 ≤ Real.log ((p : ℝ) * Real.log (q₁ : ℝ) + 2) := Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) p])
      have h3 : 0 ≤ Real.log ((p : ℝ) * Real.log (q₂ : ℝ) + 2) := Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) p])
      dsimp [X_big]; linarith
    have hX_le_cube : 2 * X_big + 1 ≤ 10 * X_big ^ 3 := by
      have hX2 : 25 ≤ X_big ^ 2 := by nlinarith
      nlinarith
    have h1 : (g.factorization p : ℝ) + 1 ≤ 10 * X_big ^ 3 := by linarith
    have hX3_nn : 0 ≤ 10 * X_big ^ 3 := by positivity
    calc
      (g.factorization p : ℝ) + 1 ≤ 1 * (10 * X_big ^ 3) := by linarith
      _ ≤ ((p : ℝ) ^ 2 * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) / (Real.log (p : ℝ)) ^ 2) *
            (10 * X_big ^ 3) := mul_le_mul_of_nonneg_right hratio_ge1 hX3_nn
      _ = 10 * ((p : ℝ) ^ 2 * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) / (Real.log (p : ℝ)) ^ 2) *
            X_big ^ 3 := by ring
  unfold twoLogBoundExpr
  have hKL := P.hKL_ub
  linarith

/-- **정리 20.3 (무조건부 `p`-진 두 로그 선형형식 — 차형 `q₁^b₁ - q₂^b₂`)**:
임의의 소수 `p`, `p ∤ q₁, p ∤ q₂`인 서로소 `q₁, q₂ ≥ 2`, 임의의 `1 ≤ b₁, b₂ ≤ B`에 대해
`p^M ∣ q₁^b₁ - q₂^b₂` ⇒ `M ≤ twoLogBoundExpr p q₁ q₂ B`! -/
theorem padic_two_log_bound_diff {p q₁ q₂ b₁ b₂ B M : ℕ} (hp : p.Prime)
    (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hcop_q : q₁.Coprime q₂)
    (hnd₁ : ¬ p ∣ q₁) (hnd₂ : ¬ p ∣ q₂)
    (hb₁_pos : 0 < b₁) (hb₂_pos : 0 < b₂) (hb₁_le : b₁ ≤ B) (hb₂_le : b₂ ≤ B)
    (hcong : (p : ℤ) ^ M ∣ (q₁ : ℤ) ^ b₁ - (q₂ : ℤ) ^ b₂) :
    (M : ℝ) ≤ twoLogBoundExpr p q₁ q₂ B := by
  have hB : 1 ≤ B := le_trans hb₁_pos hb₁_le
  -- α₁ = q₁^(normExp p), α₂ = q₂^(normExp p) 로 올려서 (q₁^b₁ - q₂^b₂) ∣ (α₁^b₁ - α₂^b₂)!
  set α₁ : ℕ := q₁ ^ normExp p
  set α₂ : ℕ := q₂ ^ normExp p
  have hcong_α : (p : ℤ) ^ M ∣ (α₁ : ℤ) ^ b₁ - (α₂ : ℤ) ^ b₂ := by
    have hdiv : (q₁ : ℤ) ^ b₁ - (q₂ : ℤ) ^ b₂ ∣ (α₁ : ℤ) ^ b₁ - (α₂ : ℤ) ^ b₂ := by
      have h1 : (α₁ : ℤ) ^ b₁ = ((q₁ : ℤ) ^ b₁) ^ normExp p := by
        dsimp [α₁]; rw [← pow_mul, ← pow_mul, mul_comm]
      have h2 : (α₂ : ℤ) ^ b₂ = ((q₂ : ℤ) ^ b₂) ^ normExp p := by
        dsimp [α₂]; rw [← pow_mul, ← pow_mul, mul_comm]
      rw [h1, h2]
      exact int_sub_dvd_pow_sub_pow' _ _ (normExp p)
    exact hcong.trans hdiv
  -- g = gcd(b₁, b₂) 로 나누어 서로소 (b₁', b₂') 추출!
  set g : ℕ := b₁.gcd b₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b₂ hb₁_pos
  have hg_le : g ≤ B := le_trans (Nat.gcd_le_left b₂ hb₁_pos) hb₁_le
  set b₁' : ℕ := b₁ / g
  set b₂' : ℕ := b₂ / g
  have hb₁_eq : b₁ = b₁' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left b₁ b₂)).symm
  have hb₂_eq : b₂ = b₂' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right b₁ b₂)).symm
  have hb₁'_pos : 0 < b₁' := Nat.div_pos (Nat.le_of_dvd hb₁_pos (Nat.gcd_dvd_left b₁ b₂)) hg_pos
  have hb₂'_pos : 0 < b₂' := Nat.div_pos (Nat.le_of_dvd hb₂_pos (Nat.gcd_dvd_right b₁ b₂)) hg_pos
  have hb₁'_le : b₁' ≤ B := le_trans (Nat.div_le_self b₁ g) hb₁_le
  have hb₂'_le : b₂' ≤ B := le_trans (Nat.div_le_self b₂ g) hb₂_le
  have hcop_b : b₁'.Coprime b₂' := Nat.coprime_div_gcd_div_gcd hg_pos
  -- x = α₁^b₁', y = α₂^b₂' 은 서로소이고 ≥ 2 이므로 x ≠ y!
  set x : ℕ := α₁ ^ b₁'
  set y : ℕ := α₂ ^ b₂'
  have hcop_xy : x.Coprime y := ((hcop_q.pow (normExp p) (normExp p)).pow b₁' b₂')
  have hx_ge2 : 2 ≤ x :=
    le_trans hq₁ (le_trans (Nat.le_self_pow (normExp_pos hp).ne' q₁) (Nat.le_self_pow hb₁'_pos.ne' α₁))
  have hxy_ne : x ≠ y := by
    intro heq
    rw [heq] at hcop_xy
    have hy1 : y = 1 := by simpa [Nat.Coprime] using hcop_xy
    omega
  have hnd_x : ¬ p ∣ x := fun h => hnd₁ (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h))
  have hnd_y : ¬ p ∣ y := fun h => hnd₂ (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h))
  have hα₁_c := pow_normExp_sub_one_dvd hp hnd₁
  have hα₂_c := pow_normExp_sub_one_dvd hp hnd₂
  have hx1 : (p : ℤ) ∣ (x : ℤ) - 1 := by
    dsimp [x]; rw [Nat.cast_pow]
    have hsub := int_sub_dvd_pow_sub_pow' (α₁ : ℤ) 1 b₁'; rw [one_pow] at hsub
    exact hα₁_c.1.trans hsub
  have hx4 : p = 2 → (4 : ℤ) ∣ (x : ℤ) - 1 := by
    intro hp2; dsimp [x]; rw [Nat.cast_pow]
    have hsub := int_sub_dvd_pow_sub_pow' (α₁ : ℤ) 1 b₁'; rw [one_pow] at hsub
    exact (hα₁_c.2 hp2).trans hsub
  have hy1 : (p : ℤ) ∣ (y : ℤ) - 1 := by
    dsimp [y]; rw [Nat.cast_pow]
    have hsub := int_sub_dvd_pow_sub_pow' (α₂ : ℤ) 1 b₂'; rw [one_pow] at hsub
    exact hα₂_c.1.trans hsub
  have hy4 : p = 2 → (4 : ℤ) ∣ (y : ℤ) - 1 := by
    intro hp2; dsimp [y]; rw [Nat.cast_pow]
    have hsub := int_sub_dvd_pow_sub_pow' (α₂ : ℤ) 1 b₂'; rw [one_pow] at hsub
    exact (hα₂_c.2 hp2).trans hsub
  have hcong_g : (p : ℤ) ^ M ∣ (x : ℤ) ^ g - (y : ℤ) ^ g := by
    dsimp [x, y]; push_cast; rw [← pow_mul, ← pow_mul, ← hb₁_eq, ← hb₂_eq]; exact hcong_α
  have hcong' := dvd_sub_of_pow_dvd_pow_sub_pow_int hp hxy_ne hg_pos hnd_x hnd_y hx1 hx4 hy1 hy4 hcong_g
  -- b₁'.Coprime b₂' 이므로 ¬ p ∣ b₂' 또는 ¬ p ∣ b₁'!
  by_cases hnd_b₂' : ¬ p ∣ b₂'
  · have hlt := padic_two_log_coprime_diff hp hq₁ hq₂ hnd₁ hnd₂ hb₁'_pos hb₂'_pos hcop_b hnd_b₂'
      hb₁'_le hb₂'_le hxy_ne (by simpa [x, y, α₁, α₂] using hcong')
    exact combine_KL_and_gcd hp hq₁ hq₂ hnd₁ hnd₂ hB hg_pos hg_le hlt
  · push Not at hnd_b₂'
    have hnd_b₁' : ¬ p ∣ b₁' := by
      intro h1
      have hdvd_gcd : p ∣ b₁'.gcd b₂' := Nat.dvd_gcd h1 hnd_b₂'
      rw [hcop_b.gcd_eq_one] at hdvd_gcd
      exact hp.not_dvd_one hdvd_gcd
    have hcong_swap : (p : ℤ) ^ (M - g.factorization p - 1) ∣
        ((q₂ ^ normExp p : ℕ) : ℤ) ^ b₂' - ((q₁ ^ normExp p : ℕ) : ℤ) ^ b₁' := by
      have hneg := dvd_neg.mpr hcong'
      simpa [x, y, α₁, α₂, neg_sub] using hneg
    have hlt := padic_two_log_coprime_diff hp hq₂ hq₁ hnd₂ hnd₁ hb₂'_pos hb₁'_pos hcop_b.symm hnd_b₁'
      hb₂'_le hb₁'_le hxy_ne.symm hcong_swap
    rw [twoLogBoundExpr_comm]
    exact combine_KL_and_gcd hp hq₂ hq₁ hnd₂ hnd₁ hB hg_pos hg_le hlt

/-- **정리 20.4 (무조건부 `p`-진 두 로그 선형형식 — 합형 `q₁^b₁ + q₂^b₂`)**:
`(q₁^b₁ + q₂^b₂) ∣ (q₁^(2*b₁) - q₂^(2*b₂))`를 통한 즉각 따름정리! -/
theorem padic_two_log_bound_sum {p q₁ q₂ b₁ b₂ B M : ℕ} (hp : p.Prime)
    (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hcop_q : q₁.Coprime q₂)
    (hnd₁ : ¬ p ∣ q₁) (hnd₂ : ¬ p ∣ q₂)
    (hb₁_pos : 0 < b₁) (hb₂_pos : 0 < b₂) (hb₁_le : b₁ ≤ B) (hb₂_le : b₂ ≤ B)
    (hcong : (p : ℤ) ^ M ∣ (q₁ : ℤ) ^ b₁ + (q₂ : ℤ) ^ b₂) :
    (M : ℝ) ≤ twoLogBoundExpr p q₁ q₂ (2 * B) := by
  have hdiv : (q₁ : ℤ) ^ b₁ + (q₂ : ℤ) ^ b₂ ∣ (q₁ : ℤ) ^ (2 * b₁) - (q₂ : ℤ) ^ (2 * b₂) := by
    refine ⟨(q₁ : ℤ) ^ b₁ - (q₂ : ℤ) ^ b₂, ?_⟩
    rw [mul_comm 2 b₁, mul_comm 2 b₂, pow_mul, pow_mul]; ring
  exact padic_two_log_bound_diff hp hq₁ hq₂ hcop_q hnd₁ hnd₂
    (by omega) (by omega) (by omega) (by omega) (hcong.trans hdiv)

/-- **정리 20.5 (무조건부 `p`-진 두 로그 선형형식 — 곱형 `q₁^b₁ * q₂^b₂ - 1`)**! -/
theorem padic_two_log_bound_prod_sub_one {p q₁ q₂ b₁ b₂ B M : ℕ} (hp : p.Prime)
    (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂)
    (hnd₁ : ¬ p ∣ q₁) (hnd₂ : ¬ p ∣ q₂)
    (hb₁_pos : 0 < b₁) (hb₂_pos : 0 < b₂) (hb₁_le : b₁ ≤ B) (hb₂_le : b₂ ≤ B)
    (hcong : (p : ℤ) ^ M ∣ (q₁ : ℤ) ^ b₁ * (q₂ : ℤ) ^ b₂ - 1) :
    (M : ℝ) ≤ twoLogBoundExpr p q₁ q₂ B := by
  have hB : 1 ≤ B := le_trans hb₁_pos hb₁_le
  set α₁ : ℕ := q₁ ^ normExp p
  set α₂ : ℕ := q₂ ^ normExp p
  have hcong_α : (p : ℤ) ^ M ∣ (α₁ : ℤ) ^ b₁ * (α₂ : ℤ) ^ b₂ - 1 := by
    have hdiv : (q₁ : ℤ) ^ b₁ * (q₂ : ℤ) ^ b₂ - 1 ∣ (α₁ : ℤ) ^ b₁ * (α₂ : ℤ) ^ b₂ - 1 := by
      have h1 : (α₁ : ℤ) ^ b₁ * (α₂ : ℤ) ^ b₂ = ((q₁ : ℤ) ^ b₁ * (q₂ : ℤ) ^ b₂) ^ normExp p := by
        dsimp [α₁, α₂]; rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        congr 1 <;> congr 1 <;> ring
      rw [h1]
      have hsub := int_sub_dvd_pow_sub_pow' ((q₁ : ℤ) ^ b₁ * (q₂ : ℤ) ^ b₂) 1 (normExp p)
      rwa [one_pow] at hsub
    exact hcong.trans hdiv
  set g : ℕ := b₁.gcd b₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b₂ hb₁_pos
  have hg_le : g ≤ B := le_trans (Nat.gcd_le_left b₂ hb₁_pos) hb₁_le
  set b₁' : ℕ := b₁ / g
  set b₂' : ℕ := b₂ / g
  have hb₁_eq : b₁ = b₁' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left b₁ b₂)).symm
  have hb₂_eq : b₂ = b₂' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right b₁ b₂)).symm
  have hb₁'_pos : 0 < b₁' := Nat.div_pos (Nat.le_of_dvd hb₁_pos (Nat.gcd_dvd_left b₁ b₂)) hg_pos
  have hb₂'_pos : 0 < b₂' := Nat.div_pos (Nat.le_of_dvd hb₂_pos (Nat.gcd_dvd_right b₁ b₂)) hg_pos
  have hb₁'_le : b₁' ≤ B := le_trans (Nat.div_le_self b₁ g) hb₁_le
  have hb₂'_le : b₂' ≤ B := le_trans (Nat.div_le_self b₂ g) hb₂_le
  have hcop_b : b₁'.Coprime b₂' := Nat.coprime_div_gcd_div_gcd hg_pos
  set x : ℕ := α₁ ^ b₁' * α₂ ^ b₂'
  have hx_gt1 : 1 < x := by
    have h1 : 2 ≤ α₁ ^ b₁' :=
      le_trans hq₁ (le_trans (Nat.le_self_pow (normExp_pos hp).ne' q₁) (Nat.le_self_pow hb₁'_pos.ne' α₁))
    have h2 : 2 ≤ α₂ ^ b₂' :=
      le_trans hq₂ (le_trans (Nat.le_self_pow (normExp_pos hp).ne' q₂) (Nat.le_self_pow hb₂'_pos.ne' α₂))
    dsimp [x]; nlinarith
  have hnd_x : ¬ p ∣ x := by
    intro h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hnd₁ (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h1))
    · exact hnd₂ (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h2))
  have hα₁_c := pow_normExp_sub_one_dvd hp hnd₁
  have hα₂_c := pow_normExp_sub_one_dvd hp hnd₂
  have hx1 : (p : ℤ) ∣ (x : ℤ) - 1 := by
    dsimp [x]; push_cast
    have h1 : (p : ℤ) ∣ (α₁ : ℤ) ^ b₁' - 1 := by
      have hsub := int_sub_dvd_pow_sub_pow' (α₁ : ℤ) 1 b₁'; rw [one_pow] at hsub
      exact hα₁_c.1.trans hsub
    have h2 : (p : ℤ) ∣ (α₂ : ℤ) ^ b₂' - 1 := by
      have hsub := int_sub_dvd_pow_sub_pow' (α₂ : ℤ) 1 b₂'; rw [one_pow] at hsub
      exact hα₂_c.1.trans hsub
    have hrew : (α₁ : ℤ) ^ b₁' * (α₂ : ℤ) ^ b₂' - 1 =
        ((α₁ : ℤ) ^ b₁' - 1) * (α₂ : ℤ) ^ b₂' + ((α₂ : ℤ) ^ b₂' - 1) := by ring
    rw [hrew]; exact dvd_add (dvd_mul_of_dvd_left h1 _) h2
  have hx4 : p = 2 → (4 : ℤ) ∣ (x : ℤ) - 1 := by
    intro hp2; dsimp [x]; push_cast
    have h1 : (4 : ℤ) ∣ (α₁ : ℤ) ^ b₁' - 1 := by
      have hsub := int_sub_dvd_pow_sub_pow' (α₁ : ℤ) 1 b₁'; rw [one_pow] at hsub
      exact (hα₁_c.2 hp2).trans hsub
    have h2 : (4 : ℤ) ∣ (α₂ : ℤ) ^ b₂' - 1 := by
      have hsub := int_sub_dvd_pow_sub_pow' (α₂ : ℤ) 1 b₂'; rw [one_pow] at hsub
      exact (hα₂_c.2 hp2).trans hsub
    have hrew : (α₁ : ℤ) ^ b₁' * (α₂ : ℤ) ^ b₂' - 1 =
        ((α₁ : ℤ) ^ b₁' - 1) * (α₂ : ℤ) ^ b₂' + ((α₂ : ℤ) ^ b₂' - 1) := by ring
    rw [hrew]; exact dvd_add (dvd_mul_of_dvd_left h1 _) h2
  have hcong_g : (p : ℤ) ^ M ∣ (x : ℤ) ^ g - (1 : ℕ) ^ g := by
    dsimp [x]; push_cast; rw [one_pow, mul_pow, ← pow_mul, ← pow_mul, ← hb₁_eq, ← hb₂_eq]; exact hcong_α
  have hcong' := dvd_sub_of_pow_dvd_pow_sub_pow_int hp (by omega : x ≠ 1) hg_pos hnd_x hp.not_dvd_one
    hx1 hx4 (by simp) (fun _ => by simp) hcong_g
  by_cases hnd_b₂' : ¬ p ∣ b₂'
  · have hlt := padic_two_log_coprime_prod hp hq₁ hq₂ hnd₁ hnd₂ hb₁'_pos hb₂'_pos hcop_b hnd_b₂'
      hb₁'_le hb₂'_le (by simpa [x, α₁, α₂] using hcong')
    exact combine_KL_and_gcd hp hq₁ hq₂ hnd₁ hnd₂ hB hg_pos hg_le hlt
  · push Not at hnd_b₂'
    have hnd_b₁' : ¬ p ∣ b₁' := by
      intro h1
      have hdvd_gcd : p ∣ b₁'.gcd b₂' := Nat.dvd_gcd h1 hnd_b₂'
      rw [hcop_b.gcd_eq_one] at hdvd_gcd
      exact hp.not_dvd_one hdvd_gcd
    have hcong_swap : (p : ℤ) ^ (M - g.factorization p - 1) ∣
        ((q₂ ^ normExp p : ℕ) : ℤ) ^ b₂' * ((q₁ ^ normExp p : ℕ) : ℤ) ^ b₁' - 1 := by
      simpa [x, α₁, α₂, mul_comm] using hcong'
    have hlt := padic_two_log_coprime_prod hp hq₂ hq₁ hnd₂ hnd₁ hb₂'_pos hb₁'_pos hcop_b.symm hnd_b₁'
      hb₂'_le hb₁'_le hcong_swap
    rw [twoLogBoundExpr_comm]
    exact combine_KL_and_gcd hp hq₂ hq₁ hnd₂ hnd₁ hB hg_pos hg_le hlt

/-- **정리 20.6 (무조건부 `p`-진 두 로그 선형형식 — 곱합형 `q₁^b₁ * q₂^b₂ + 1`)**! -/
theorem padic_two_log_bound_prod_add_one {p q₁ q₂ b₁ b₂ B M : ℕ} (hp : p.Prime)
    (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂)
    (hnd₁ : ¬ p ∣ q₁) (hnd₂ : ¬ p ∣ q₂)
    (hb₁_pos : 0 < b₁) (hb₂_pos : 0 < b₂) (hb₁_le : b₁ ≤ B) (hb₂_le : b₂ ≤ B)
    (hcong : (p : ℤ) ^ M ∣ (q₁ : ℤ) ^ b₁ * (q₂ : ℤ) ^ b₂ + 1) :
    (M : ℝ) ≤ twoLogBoundExpr p q₁ q₂ (2 * B) := by
  have hdiv : (q₁ : ℤ) ^ b₁ * (q₂ : ℤ) ^ b₂ + 1 ∣
      (q₁ : ℤ) ^ (2 * b₁) * (q₂ : ℤ) ^ (2 * b₂) - 1 := by
    refine ⟨(q₁ : ℤ) ^ b₁ * (q₂ : ℤ) ^ b₂ - 1, ?_⟩
    rw [mul_comm 2 b₁, mul_comm 2 b₂, pow_mul, pow_mul]; ring
  exact padic_two_log_bound_prod_sub_one hp hq₁ hq₂ hnd₁ hnd₂
    (by omega) (by omega) (by omega) (by omega) (hcong.trans hdiv)

/-! ## 5. 무조건부 전역 가변-코어 `ω(ab) ≤ 2` abc 정리! -/

/-- `log n = ∑_{p ∈ n.primeFactors} (n.factorization p) * log p`. -/
private lemma log_eq_sum_factorization_mul_log {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn
    simpa [Finsupp.prod, Nat.support_factorization] using h
  conv_lhs => rw [← hprod]
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have hp_prime := (Nat.mem_primeFactors.mp hp).1
    exact_mod_cast (pow_pos hp_prime.pos _).ne'

/-- `∑ p ∈ s, p^2 ≤ (∑ p ∈ s, p)^2`. -/
private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsq : (f a + ∑ i ∈ s, f i) ^ 2 = f a ^ 2 + 2 * f a * (∑ i ∈ s, f i) + (∑ i ∈ s, f i) ^ 2 := by
      ring
    linarith [Nat.zero_le (2 * f a * ∑ i ∈ s, f i)]

/-- 부트스트랩 보조정리:
`Y ≤ C * R^2 * (log R + 2)^2 * (log(Y + 4) + log R + 4)^3` (`C ≥ 1, R ≥ 2, Y > 0`)이면
임의의 `ε > 0`에 대해 `(C, ε)`에만 의존하는 상수 `K > 0`이 존재하여 `Y ≤ K * R^(2 + ε)`! -/
private lemma bootstrap_log_rad_bound {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R Y : ℝ), 2 ≤ R → 0 < Y →
      Y ≤ C * R ^ 2 * (Real.log R + 2) ^ 2 * (Real.log (Y + 4) + Real.log R + 4) ^ 3 →
      Y ≤ K * R ^ (2 + ε) := by
  -- δ = ε / 5 > 0 에 대해 log R + 2 ≤ M₁ * R^δ (R ≥ 2)
  set δ : ℝ := ε / 5
  have hδ : 0 < δ := by positivity
  -- 2-케이스 부트스트랩: (1) Y ≤ R^3, (2) Y > R^3 (⇒ Y ≤ C_abs!)
  -- Case 1: Y ≤ R^3 ⇒ log(Y + 4) + log R + 4 ≤ 4 * log R + 6 ≤ 6 * (log R + 2),
  --   Y ≤ C * 216 * R^2 * (log R + 2)^5 ≤ C * 216 * (1/δ + 2)^5 * R^(2 + 5δ) = K₁ * R^(2 + ε)!
  set K₁ : ℝ := C * 216 * (1 / δ + 2) ^ 5
  -- Case 2: Y > R^3 ≥ 8 ⇒ R ≤ Y^(1/3), log R ≤ log Y, log(Y + 4) + log R + 4 ≤ 6 * log Y ≤ 6 * 18 * Y^(1/18)
  --   ⇒ Y ≤ C * Y^(2/3) * (3 * 18 * Y^(1/18))^2 * (108 * Y^(1/18))^3 ≤ (C * 108^5) * Y^(17/18)
  --   ⇒ Y^(1/18) ≤ C * 108^5 ⇒ Y ≤ (C * 108^5)^18!
  set K₂ : ℝ := (C * (150 : ℝ) ^ 5) ^ (18 : ℕ)
  refine ⟨max K₁ K₂, lt_of_lt_of_le (by positivity : 0 < K₁) (le_max_left _ _), fun R Y hR hY hineq => ?_⟩
  have hR_pos : 0 < R := by linarith
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  by_cases hY_le : Y ≤ R ^ (3 : ℕ)
  · -- Case 1: Y ≤ R^3
    have hlogY : Real.log (Y + 4) ≤ 3 * Real.log R + 2 := by
      have hY4 : Y + 4 ≤ 2 * R ^ (3 : ℕ) := by nlinarith
      have h1 := Real.log_le_log (by linarith : 0 < Y + 4) hY4
      rw [Real.log_mul (by norm_num) (pow_pos hR_pos 3).ne', Real.log_pow] at h1
      have hl2 : Real.log 2 < 2 := by linarith [Real.log_two_lt_d9]
      push_cast at h1; linarith
    have hsum_le : Real.log (Y + 4) + Real.log R + 4 ≤ 6 * (Real.log R + 2) := by linarith
    have hcube : (Real.log (Y + 4) + Real.log R + 4) ^ 3 ≤ 216 * (Real.log R + 2) ^ 3 := by
      have hnn : 0 ≤ Real.log (Y + 4) + Real.log R + 4 := by
        have : 0 ≤ Real.log (Y + 4) := Real.log_nonneg (by linarith)
        linarith
      have h3 := pow_le_pow_left₀ hnn hsum_le 3
      calc
        (Real.log (Y + 4) + Real.log R + 4) ^ 3 ≤ (6 * (Real.log R + 2)) ^ 3 := h3
        _ = 216 * (Real.log R + 2) ^ 3 := by ring
    have hlog_rpow : Real.log R + 2 ≤ (1 / δ + 2) * R ^ δ := by
      have h1 := real_log_le_rpow_div hδ hR_pos
      have hRδ_ge1 : (1 : ℝ) ≤ R ^ δ := Real.one_le_rpow (by linarith) hδ.le
      calc
        Real.log R + 2 ≤ R ^ δ / δ + 2 * R ^ δ := by linarith
        _ = (1 / δ + 2) * R ^ δ := by ring
    have h5 : (Real.log R + 2) ^ 5 ≤ (1 / δ + 2) ^ 5 * R ^ ε := by
      have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log R + 2) hlog_rpow 5
      have hrp : (R ^ δ) ^ (5 : ℕ) = R ^ ε := by
        rw [← Real.rpow_natCast (R ^ δ) 5, ← Real.rpow_mul hR_pos.le]
        congr 1; dsimp [δ]; ring
      calc
        (Real.log R + 2) ^ 5 ≤ ((1 / δ + 2) * R ^ δ) ^ 5 := hpow
        _ = (1 / δ + 2) ^ 5 * (R ^ δ) ^ (5 : ℕ) := by ring
        _ = (1 / δ + 2) ^ 5 * R ^ ε := by rw [hrp]
    have hR_add : R ^ (2 : ℕ) * R ^ ε = R ^ (2 + ε) := by
      rw [Real.rpow_add hR_pos, Real.rpow_two]
    calc
      Y ≤ C * R ^ 2 * (Real.log R + 2) ^ 2 * (216 * (Real.log R + 2) ^ 3) :=
          le_trans hineq (mul_le_mul_of_nonneg_left hcube (by positivity))
      _ = C * 216 * R ^ 2 * (Real.log R + 2) ^ 5 := by ring
      _ ≤ C * 216 * R ^ 2 * ((1 / δ + 2) ^ 5 * R ^ ε) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = K₁ * (R ^ (2 : ℕ) * R ^ ε) := by dsimp [K₁]; ring
      _ = K₁ * R ^ (2 + ε) := by rw [hR_add]
      _ ≤ max K₁ K₂ * R ^ (2 + ε) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hR_pos _).le
  · -- Case 2: Y > R^3 ≥ 8 ⇒ Y ≤ K₂ ≤ max K₁ K₂ * R^(2 + ε)!
    push Not at hY_le
    have hY_gt8 : (8 : ℝ) < Y := lt_of_le_of_lt (by nlinarith : (8 : ℝ) ≤ R ^ (3 : ℕ)) hY_le
    have hR_le_Y13 : R ≤ Y ^ ((1 : ℝ) / 3) := by
      have h1 : R ^ (3 : ℕ) ≤ (Y ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast (Y ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hY.le]
        norm_num; exact hY_le.le
      by_contra hlt
      push Not at hlt
      have h3 : (Y ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) < R ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hlt (Real.rpow_pos_of_pos hY _).le (by norm_num)
      linarith
    have hR2_le : R ^ 2 ≤ Y ^ ((2 : ℝ) / 3) := by
      have h1 := pow_le_pow_left₀ hR_pos.le hR_le_Y13 2
      rw [← Real.rpow_natCast (Y ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hY.le] at h1
      rw [show ((1 : ℝ) / 3) * ((2 : ℕ) : ℝ) = (2 : ℝ) / 3 by norm_num] at h1
      exact h1
    have hlogY_gt : (1 : ℝ) < Real.log Y := by
      have h23 : (2 : ℝ) ^ (3 : ℕ) < Y := by norm_num; linarith
      have hl := Real.log_lt_log (by norm_num) h23
      rw [Real.log_pow] at hl
      push_cast at hl
      linarith [log_two_gt_half]
    have hlogR_le : Real.log R ≤ Real.log Y :=
      Real.log_le_log hR_pos (le_trans (by nlinarith : R ≤ R ^ (3 : ℕ)) hY_le.le)
    have hlogY4_le : Real.log (Y + 4) ≤ 2 * Real.log Y := by
      have h1 := Real.log_le_log (by linarith : 0 < Y + 4) (by linarith : Y + 4 ≤ 2 * Y)
      rw [Real.log_mul (by norm_num) hY.ne'] at h1
      have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hlogY_rpow : Real.log Y ≤ 18 * Y ^ ((1 : ℝ) / 18) := by
      have h1 := real_log_le_rpow_div (by norm_num : (0 : ℝ) < (1 : ℝ) / 18) hY
      linarith
    have hf1 : Real.log R + 2 ≤ 150 * Y ^ ((1 : ℝ) / 18) := by linarith
    have hf2 : Real.log (Y + 4) + Real.log R + 4 ≤ 150 * Y ^ ((1 : ℝ) / 18) := by linarith
    have hY_le_pow : Y ≤ (C * (150 : ℝ) ^ 5) * Y ^ ((17 : ℝ) / 18) := by
      have hsq : (Real.log R + 2) ^ 2 ≤ (150 * Y ^ ((1 : ℝ) / 18)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hf1 2
      have hcb : (Real.log (Y + 4) + Real.log R + 4) ^ 3 ≤ (150 * Y ^ ((1 : ℝ) / 18)) ^ 3 :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Y + 4)]) hf2 3
      have hpow_comb : Y ^ ((2 : ℝ) / 3) * (Y ^ ((1 : ℝ) / 18)) ^ (5 : ℕ) = Y ^ ((17 : ℝ) / 18) := by
        rw [← Real.rpow_natCast (Y ^ ((1 : ℝ) / 18)) 5, ← Real.rpow_mul hY.le,
            ← Real.rpow_add hY]
        congr 1; norm_num
      have hC_nn : 0 ≤ C := by linarith
      calc
        Y ≤ C * R ^ 2 * (Real.log R + 2) ^ 2 * (Real.log (Y + 4) + Real.log R + 4) ^ 3 := hineq
        _ ≤ C * Y ^ ((2 : ℝ) / 3) * (150 * Y ^ ((1 : ℝ) / 18)) ^ 2 *
              (150 * Y ^ ((1 : ℝ) / 18)) ^ 3 := by
            have h1 : C * R ^ 2 ≤ C * Y ^ ((2 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_left hR2_le hC_nn
            have h2 := mul_le_mul h1 hsq (by positivity) (by positivity)
            have hcb_nn : 0 ≤ (Real.log (Y + 4) + Real.log R + 4) ^ 3 :=
              pow_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Y + 4)]) 3
            exact mul_le_mul h2 hcb hcb_nn (by positivity)
        _ = (C * (150 : ℝ) ^ 5) * (Y ^ ((2 : ℝ) / 3) * (Y ^ ((1 : ℝ) / 18)) ^ (5 : ℕ)) := by ring
        _ = (C * (150 : ℝ) ^ 5) * Y ^ ((17 : ℝ) / 18) := by rw [hpow_comb]
    have hY18_le : Y ^ ((1 : ℝ) / 18) ≤ C * (150 : ℝ) ^ 5 := by
      have hsplit : Y = Y ^ ((1 : ℝ) / 18) * Y ^ ((17 : ℝ) / 18) := by
        rw [← Real.rpow_add hY]; norm_num
      have hpos17 : 0 < Y ^ ((17 : ℝ) / 18) := Real.rpow_pos_of_pos hY _
      nlinarith
    have hY_le_K2 : Y ≤ K₂ := by
      have hpow := pow_le_pow_left₀ (Real.rpow_pos_of_pos hY _).le hY18_le 18
      rw [← Real.rpow_natCast (Y ^ ((1 : ℝ) / 18)) 18, ← Real.rpow_mul hY.le] at hpow
      simpa [K₂] using hpow
    have hR_ge1 : (1 : ℝ) ≤ R ^ (2 + ε) := Real.one_le_rpow (by linarith) (by positivity)
    have hK1_nn : 0 ≤ K₁ := by
      dsimp [K₁]
      have hC0 : 0 ≤ C := by linarith
      positivity
    calc
      Y ≤ K₂ := hY_le_K2
      _ ≤ max K₁ K₂ := le_max_right _ _
      _ = max K₁ K₂ * 1 := by ring
      _ ≤ max K₁ K₂ * R ^ (2 + ε) :=
          mul_le_mul_of_nonneg_left hR_ge1 (le_trans hK1_nn (le_max_left K₁ K₂))

/-- 공통 `c` 소인수 합산 보조정리:
각 소수 `p ∣ c`에 대해 `v_p(c) ≤ twoLogBoundExpr p p₁ p₂ (2 * B)`이면
`log c ≤ C * R^2 * (log R + 2)^2 * (log(log c + 4) + log R + 4)^3`! -/
private lemma sum_two_log_over_primeFactors {c p₁ p₂ B R : ℕ}
    (hc : 2 ≤ c) (hp₁ : 2 ≤ p₁) (hp₂ : 2 ≤ p₂)
    (hp₁_le : p₁ ≤ R) (hp₂_le : p₂ ≤ R) (hrad_le : rad c ≤ R)
    (hB_le : (B : ℝ) ≤ 2 * Real.log (c : ℝ) + 1)
    (hbound : ∀ p ∈ c.primeFactors, (c.factorization p : ℝ) ≤ twoLogBoundExpr p p₁ p₂ (2 * B)) :
    Real.log (c : ℝ) ≤ (200000000 : ℝ) * (R : ℝ) ^ 2 * (Real.log (R : ℝ) + 2) ^ 2 *
      (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ 3 := by
  have hc_ne : c ≠ 0 := by omega
  have hR_ge2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_trans hp₁ hp₁_le
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by linarith)
  have hlogc_nn : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))
  conv_lhs => rw [log_eq_sum_factorization_mul_log hc_ne]
  -- 각 p ∈ c.primeFactors 에 대해 v_p(c) * log p 를 p^2 * (상수식) 으로 상계!
  have hterm : ∀ p ∈ c.primeFactors,
      (c.factorization p : ℝ) * Real.log (p : ℝ) ≤
        ((p : ℝ) ^ 2) *
          ((200000000 : ℝ) * (Real.log (R : ℝ) + 2) ^ 2 *
            (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ 3) := by
    intro p hp_mem
    have hp := (Nat.mem_primeFactors.mp hp_mem).1
    have hp_dvd : p ∣ c := (Nat.mem_primeFactors.mp hp_mem).2.1
    have hp_le_rad : p ≤ rad c := by
      have h1 : p ≤ ∑ q ∈ c.primeFactors, q :=
        Finset.single_le_sum (f := fun q => q) (fun _ _ => Nat.zero_le _) hp_mem
      exact le_trans h1 (sum_primeFactors_le_rad c)
    have hp_le_R : (p : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_trans hp_le_rad hrad_le
    have hlp_gt_half : (1 / 2 : ℝ) < Real.log (p : ℝ) :=
      lt_of_lt_of_le log_two_gt_half (Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le))
    have hlp_pos : 0 < Real.log (p : ℝ) := by linarith
    have hvp := hbound p hp_mem
    unfold twoLogBoundExpr at hvp
    have hmul := mul_le_mul_of_nonneg_right hvp hlp_pos.le
    -- (p^2 * log p₁ * log p₂ / (log p)^2) * log p = p^2 * log p₁ * log p₂ / log p ≤ 2 * p^2 * (log R + 2)^2
    have hlog_p₁ : Real.log (p₁ : ℝ) ≤ Real.log (R : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < p₁)) (by exact_mod_cast hp₁_le)
    have hlog_p₂ : Real.log (p₂ : ℝ) ≤ Real.log (R : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < p₂)) (by exact_mod_cast hp₂_le)
    have hlog_p₁_nn : 0 ≤ Real.log (p₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p₁))
    have hlog_p₂_nn : 0 ≤ Real.log (p₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p₂))
    have hinv_lp : 1 / Real.log (p : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hlp_pos]; linarith
    have hcoef_le : (p : ℝ) ^ 2 * Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) / (Real.log (p : ℝ)) ^ 2 *
        Real.log (p : ℝ) ≤ 2 * (p : ℝ) ^ 2 * (Real.log (R : ℝ) + 2) ^ 2 := by
      have hrew : (p : ℝ) ^ 2 * Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) / (Real.log (p : ℝ)) ^ 2 *
          Real.log (p : ℝ) =
          (p : ℝ) ^ 2 * (Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ)) * (1 / Real.log (p : ℝ)) := by
        field_simp
      rw [hrew]
      have hprod_log : Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) ≤ (Real.log (R : ℝ) + 2) ^ 2 := by
        nlinarith
      calc
        (p : ℝ) ^ 2 * (Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ)) * (1 / Real.log (p : ℝ))
            ≤ (p : ℝ) ^ 2 * (Real.log (R : ℝ) + 2) ^ 2 * 2 := by
              have h1 := mul_le_mul_of_nonneg_left hprod_log (by positivity : 0 ≤ (p : ℝ) ^ 2)
              exact mul_le_mul h1 hinv_lp (by positivity) (by positivity)
        _ = 2 * (p : ℝ) ^ 2 * (Real.log (R : ℝ) + 2) ^ 2 := by ring
    -- 로그 항 상계: log(2B + 2) + log(p*log p₁ + 2) + log(p*log p₂ + 2) + 5 ≤ 4 * (log(log c + 4) + log R + 4)
    have hlog2B : Real.log (((2 * B : ℕ) : ℝ) + 2) ≤ Real.log (Real.log (c : ℝ) + 4) + 2 := by
      have hle : ((2 * B : ℕ) : ℝ) + 2 ≤ 4 * (Real.log (c : ℝ) + 4) := by push_cast; linarith
      have hl := Real.log_le_log (by positivity : (0 : ℝ) < ((2 * B : ℕ) : ℝ) + 2) hle
      rw [Real.log_mul (by norm_num) (by linarith)] at hl
      have hlog4 : Real.log (4 : ℝ) < 2 := by
        have h : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [h, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
      linarith
    have hlog_pR : ∀ q : ℕ, 2 ≤ q → q ≤ R →
        Real.log ((p : ℝ) * Real.log (q : ℝ) + 2) ≤ 2 * Real.log (R : ℝ) + 2 := by
      intro q hq hqR
      have hql : Real.log (q : ℝ) ≤ (R : ℝ) := by
        have h1 : Real.log (q : ℝ) ≤ Real.log (R : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast hqR)
        have h2 : Real.log (R : ℝ) ≤ (R : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
        linarith
      have hle : (p : ℝ) * Real.log (q : ℝ) + 2 ≤ 2 * (R : ℝ) ^ (2 : ℕ) := by nlinarith
      have hl := Real.log_le_log (by
        have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
        positivity) hle
      rw [Real.log_mul (by norm_num) (pow_pos (by linarith : (0 : ℝ) < (R : ℝ)) 2).ne', Real.log_pow] at hl
      have hl2 : Real.log 2 < 2 := by linarith [Real.log_two_lt_d9]
      push_cast at hl; linarith
    have hX_le : Real.log (((2 * B : ℕ) : ℝ) + 2) +
        Real.log ((p : ℝ) * Real.log (p₁ : ℝ) + 2) +
        Real.log ((p : ℝ) * Real.log (p₂ : ℝ) + 2) + 5 ≤
        4 * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) := by
      have h1 := hlog_pR p₁ hp₁ hp₁_le
      have h2 := hlog_pR p₂ hp₂ hp₂_le
      have h3 : 0 ≤ Real.log (Real.log (c : ℝ) + 4) := Real.log_nonneg (by linarith)
      linarith
    have hX_cube : (Real.log (((2 * B : ℕ) : ℝ) + 2) +
        Real.log ((p : ℝ) * Real.log (p₁ : ℝ) + 2) +
        Real.log ((p : ℝ) * Real.log (p₂ : ℝ) + 2) + 5) ^ 3 ≤
        64 * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ 3 := by
      have hnn : 0 ≤ Real.log (((2 * B : ℕ) : ℝ) + 2) +
          Real.log ((p : ℝ) * Real.log (p₁ : ℝ) + 2) +
          Real.log ((p : ℝ) * Real.log (p₂ : ℝ) + 2) + 5 := by
        have h1 : 0 ≤ Real.log (((2 * B : ℕ) : ℝ) + 2) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (2 * B)])
        have h2 : 0 ≤ Real.log ((p : ℝ) * Real.log (p₁ : ℝ) + 2) :=
          Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) p])
        have h3 : 0 ≤ Real.log ((p : ℝ) * Real.log (p₂ : ℝ) + 2) :=
          Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) p])
        linarith
      have h3 := pow_le_pow_left₀ hnn hX_le 3
      calc
        _ ≤ (4 * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4)) ^ 3 := h3
        _ = 64 * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ 3 := by ring
    -- 1200010 * 2 * 64 = 153601280 ≤ 200000000!
    have hconst : (1200010 : ℝ) * 2 * 64 ≤ 200000000 := by norm_num
    have hpos_rhs : 0 ≤ (p : ℝ) ^ 2 * (Real.log (R : ℝ) + 2) ^ 2 *
        (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ 3 := by
      have : 0 ≤ Real.log (Real.log (c : ℝ) + 4) := Real.log_nonneg (by linarith)
      positivity
    calc
      (c.factorization p : ℝ) * Real.log (p : ℝ)
          ≤ 1200010 *
              ((p : ℝ) ^ 2 * Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) / (Real.log (p : ℝ)) ^ 2 *
                Real.log (p : ℝ)) *
              (Real.log (((2 * B : ℕ) : ℝ) + 2) +
                Real.log ((p : ℝ) * Real.log (p₁ : ℝ) + 2) +
                Real.log ((p : ℝ) * Real.log (p₂ : ℝ) + 2) + 5) ^ 3 := by
            simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
      _ ≤ 1200010 * (2 * (p : ℝ) ^ 2 * (Real.log (R : ℝ) + 2) ^ 2) *
            (64 * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ 3) := by
          have h1 := mul_le_mul_of_nonneg_left hcoef_le (by norm_num : (0 : ℝ) ≤ 1200010)
          have hnn_log3 : 0 ≤ (Real.log (((2 * B : ℕ) : ℝ) + 2) +
              Real.log ((p : ℝ) * Real.log (p₁ : ℝ) + 2) +
              Real.log ((p : ℝ) * Real.log (p₂ : ℝ) + 2) + 5) ^ 3 := by
            have ha : 0 ≤ Real.log (((2 * B : ℕ) : ℝ) + 2) :=
              Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (2 * B)])
            have hb : 0 ≤ Real.log ((p : ℝ) * Real.log (p₁ : ℝ) + 2) :=
              Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) p])
            have hc : 0 ≤ Real.log ((p : ℝ) * Real.log (p₂ : ℝ) + 2) :=
              Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) p])
            positivity
          exact mul_le_mul h1 hX_cube hnn_log3 (by positivity)
      _ = (1200010 * 2 * 64) *
            ((p : ℝ) ^ 2 * (Real.log (R : ℝ) + 2) ^ 2 *
              (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ 3) := by ring
      _ ≤ 200000000 *
            ((p : ℝ) ^ 2 * (Real.log (R : ℝ) + 2) ^ 2 *
              (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ 3) :=
          mul_le_mul_of_nonneg_right hconst hpos_rhs
      _ = ((p : ℝ) ^ 2) *
            ((200000000 : ℝ) * (Real.log (R : ℝ) + 2) ^ 2 *
              (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ 3) := by ring
  -- 이제 p ∈ c.primeFactors 에 대해 합산: ∑ p^2 ≤ (∑ p)^2 ≤ rad(c)^2 ≤ R^2!
  have hsum_sq : (∑ p ∈ c.primeFactors, (p : ℝ) ^ 2) ≤ (R : ℝ) ^ 2 := by
    have hnat : ∑ p ∈ c.primeFactors, p ^ 2 ≤ R ^ 2 := by
      calc
        ∑ p ∈ c.primeFactors, p ^ 2 ≤ (∑ p ∈ c.primeFactors, p) ^ 2 := sum_sq_le_sq_sum _ _
        _ ≤ (rad c) ^ 2 := Nat.pow_le_pow_left (sum_primeFactors_le_rad c) 2
        _ ≤ R ^ 2 := Nat.pow_le_pow_left hrad_le 2
    exact_mod_cast hnat
  calc
    ∑ p ∈ c.primeFactors, (c.factorization p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ c.primeFactors, ((p : ℝ) ^ 2) *
            ((200000000 : ℝ) * (Real.log (R : ℝ) + 2) ^ 2 *
              (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ 3) :=
          Finset.sum_le_sum hterm
    _ = (∑ p ∈ c.primeFactors, (p : ℝ) ^ 2) *
          ((200000000 : ℝ) * (Real.log (R : ℝ) + 2) ^ 2 *
            (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ 3) :=
          (Finset.sum_mul _ _ _).symm
    _ ≤ (R : ℝ) ^ 2 *
          ((200000000 : ℝ) * (Real.log (R : ℝ) + 2) ^ 2 *
            (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ 3) :=
          mul_le_mul_of_nonneg_right hsum_sq (by
            have : 0 ≤ Real.log (Real.log (c : ℝ) + 4) := Real.log_nonneg (by linarith)
            positivity)
    _ = (200000000 : ℝ) * (R : ℝ) ^ 2 * (Real.log (R : ℝ) + 2) ^ 2 *
          (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ 3 := by ring

/-- `a ∣ b`이고 `b ≠ 0`이면 `rad a ≤ rad b`. -/
private lemma rad_le_rad_of_dvd {a b : ℕ} (hdvd : a ∣ b) (hb : b ≠ 0) : rad a ≤ rad b := by
  unfold rad
  exact Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono hdvd hb)
    (fun p hp _ => (Nat.mem_primeFactors.mp hp).1.one_lt.le)

/-- `p ∣ n`인 소수에 대해 `p ≤ rad n`. -/
private lemma prime_le_rad_of_dvd {p n : ℕ} (hp : p.Prime) (hdvd : p ∣ n) (hn : n ≠ 0) :
    p ≤ rad n := by
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩
  have h1 : p ≤ ∑ q ∈ n.primeFactors, q :=
    Finset.single_le_sum (f := fun q => q) (fun _ _ => Nat.zero_le _) hmem
  exact le_trans h1 (sum_primeFactors_le_rad n)

/-- **정리 20.7 (무조건부 전역 가변-코어 두-소수 합 abc 정리)**:
임의의 `ε > 0`에 대해 **전역 상수 `K > 0`**이 존재하여,
**모든** 서로 다른 가변 소수 `p₁ ≠ p₂`, **모든** 지수 `u₁, u₂ ≥ 1`, 그리고 `c = p₁^u₁ + p₂^u₂`에 대해:
  `Real.log (c : ℝ) ≤ K * (rad (p₁ ^ u₁ * p₂ ^ u₂ * c) : ℝ) ^ (2 + ε)`! -/
theorem global_varying_core_two_prime_sum_abc (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p₁ p₂ u₁ u₂ : ℕ),
      p₁.Prime → p₂.Prime → p₁ ≠ p₂ → 1 ≤ u₁ → 1 ≤ u₂ →
      Real.log ((p₁ ^ u₁ + p₂ ^ u₂ : ℕ) : ℝ) ≤
        K * (rad (p₁ ^ u₁ * p₂ ^ u₂ * (p₁ ^ u₁ + p₂ ^ u₂)) : ℝ) ^ (2 + ε) := by
  rcases bootstrap_log_rad_bound (by norm_num : (1 : ℝ) ≤ 200000000) hε with ⟨K, hK_pos, hboot⟩
  refine ⟨K, hK_pos, fun p₁ p₂ u₁ u₂ hp₁ hp₂ hne hu₁ hu₂ => ?_⟩
  set c := p₁ ^ u₁ + p₂ ^ u₂
  set R := rad (p₁ ^ u₁ * p₂ ^ u₂ * c)
  have hc_ge4 : 4 ≤ c := by
    have h1 : 2 ≤ p₁ ^ u₁ := le_trans hp₁.two_le (Nat.le_self_pow (by omega) p₁)
    have h2 : 2 ≤ p₂ ^ u₂ := le_trans hp₂.two_le (Nat.le_self_pow (by omega) p₂)
    dsimp [c]; omega
  have hprod_ne : p₁ ^ u₁ * p₂ ^ u₂ * c ≠ 0 := by
    have h1 := pow_pos hp₁.pos u₁
    have h2 := pow_pos hp₂.pos u₂
    positivity
  have hp₁_le_R : p₁ ≤ R := prime_le_rad_of_dvd hp₁
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p₁ (by omega)) _) _) hprod_ne
  have hp₂_le_R : p₂ ≤ R := prime_le_rad_of_dvd hp₂
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p₂ (by omega)) _) _) hprod_ne
  have hrad_c_le : rad c ≤ R := rad_le_rad_of_dvd (dvd_mul_left c _) hprod_ne
  have hcop_q : p₁.Coprime p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  -- B := max u₁ u₂ ≤ 2 * log c + 1!
  set B := max u₁ u₂
  have hB_le : (B : ℝ) ≤ 2 * Real.log (c : ℝ) + 1 := by
    have h2B : 2 ^ B ≤ c := by
      dsimp [B]
      rcases max_choice u₁ u₂ with h | h
      · rw [h]
        calc
          2 ^ u₁ ≤ p₁ ^ u₁ := Nat.pow_le_pow_left hp₁.two_le u₁
          _ ≤ c := Nat.le_add_right _ _
      · rw [h]
        calc
          2 ^ u₂ ≤ p₂ ^ u₂ := Nat.pow_le_pow_left hp₂.two_le u₂
          _ ≤ c := Nat.le_add_left _ _
    have h2B_r : (2 : ℝ) ^ B ≤ (c : ℝ) := by exact_mod_cast h2B
    have hl := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ B) h2B_r
    rw [Real.log_pow] at hl
    nlinarith [log_two_gt_half, Nat.cast_nonneg (α := ℝ) B]
  have hineq := sum_two_log_over_primeFactors (by omega : 2 ≤ c) hp₁.two_le hp₂.two_le
    hp₁_le_R hp₂_le_R hrad_c_le hB_le (fun p hp_mem => by
      have hp := (Nat.mem_primeFactors.mp hp_mem).1
      have hp_dvd : p ∣ c := (Nat.mem_primeFactors.mp hp_mem).2.1
      have hnd₁ : ¬ p ∣ p₁ := by
        intro h1
        have h1' : p ∣ p₁ ^ u₁ := dvd_pow h1 (by omega)
        have h2' : p ∣ p₂ ^ u₂ := by
          have : p₂ ^ u₂ = c - p₁ ^ u₁ := by dsimp [c]; omega
          rw [this]; exact Nat.dvd_sub hp_dvd h1'
        have h2 : p ∣ p₂ := hp.dvd_of_dvd_pow h2'
        have : p ∣ p₁.gcd p₂ := Nat.dvd_gcd h1 h2
        rw [hcop_q.gcd_eq_one] at this
        exact hp.not_dvd_one this
      have hnd₂ : ¬ p ∣ p₂ := by
        intro h2
        have h2' : p ∣ p₂ ^ u₂ := dvd_pow h2 (by omega)
        have h1' : p ∣ p₁ ^ u₁ := by
          have : p₁ ^ u₁ = c - p₂ ^ u₂ := by dsimp [c]; omega
          rw [this]; exact Nat.dvd_sub hp_dvd h2'
        have h1 : p ∣ p₁ := hp.dvd_of_dvd_pow h1'
        have : p ∣ p₁.gcd p₂ := Nat.dvd_gcd h1 h2
        rw [hcop_q.gcd_eq_one] at this
        exact hp.not_dvd_one this
      have hcong : (p : ℤ) ^ c.factorization p ∣ (p₁ : ℤ) ^ u₁ + (p₂ : ℤ) ^ u₂ := by
        have hnat : p ^ c.factorization p ∣ p₁ ^ u₁ + p₂ ^ u₂ := Nat.ordProj_dvd c p
        exact_mod_cast hnat
      exact padic_two_log_bound_sum hp hp₁.two_le hp₂.two_le hcop_q hnd₁ hnd₂
        (by omega) (by omega) (le_max_left _ _) (le_max_right _ _) hcong)
  exact hboot (R : ℝ) (Real.log (c : ℝ)) (by exact_mod_cast le_trans hp₁.two_le hp₁_le_R)
    (Real.log_pos (by exact_mod_cast (by omega : 1 < c))) hineq

/-- **정리 20.8 (무조건부 전역 가변-코어 `ω(ab) ≤ 2` 완전 abc 정리)**:
임의의 `ε > 0`에 대해 **전역 상수 `K > 0`**이 존재하여,
`a + b = c`, `gcd(a, b) = 1`, `1 ≤ a`, `1 ≤ b`, 그리고 **`(a * b).primeFactors.card ≤ 2`**를 만족하는
**모든** 서로소 abc 삼중쌍(임의의 가변 소수, 임의의 지수, 임의의 가변 `c`!)에 대해:
  `Real.log (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (2 + ε)`! -/
theorem global_varying_core_omega2_abc (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b c : ℕ),
      1 ≤ a → 1 ≤ b → a + b = c → a.Coprime b →
      (a * b).primeFactors.card ≤ 2 →
      Real.log (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (2 + ε) := by
  rcases bootstrap_log_rad_bound (by norm_num : (1 : ℝ) ≤ 200000000) hε with ⟨K₀, hK₀_pos, hboot⟩
  refine ⟨max K₀ 10, lt_of_lt_of_le hK₀_pos (le_max_left _ _), fun a b c ha hb hab hcop homega => ?_⟩
  set R := rad (a * b * c)
  have hc_ge2 : 2 ≤ c := by omega
  have habc_ne : a * b * c ≠ 0 := by positivity
  have hrad_c_le : rad c ≤ R := rad_le_rad_of_dvd (dvd_mul_left c _) habc_ne
  have hR_ge2 : 2 ≤ R := by
    have h2 : 2 ≤ rad c := by
      rcases Nat.exists_prime_and_dvd (by omega : c ≠ 1) with ⟨p, hp, hpc⟩
      exact le_trans hp.two_le (prime_le_rad_of_dvd hp hpc (by omega))
    exact le_trans h2 hrad_c_le
  -- 보조: 한 소수 거듭제곱 + 1 = c 인 경우 (GlobalOneLogBound.ordProj_pow_sub_pow_le 직접 적용!)
  have hone_prime : ∀ (p₁ u₁ : ℕ), p₁.Prime → 1 ≤ u₁ → p₁ ^ u₁ + 1 = c →
      p₁ ≤ R → Real.log (c : ℝ) ≤ max K₀ 10 * (R : ℝ) ^ (2 + ε) := by
    intro p₁ u₁ hp₁ hu₁ hceq hp₁_le
    have hlogc : Real.log (c : ℝ) ≤ (200000000 : ℝ) * (R : ℝ) ^ 2 * (Real.log (R : ℝ) + 2) ^ 2 *
        (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4) ^ 3 := by
      conv_lhs => rw [log_eq_sum_factorization_mul_log (by omega : c ≠ 0)]
      have h2u : 2 ^ u₁ ≤ c := le_trans (Nat.pow_le_pow_left hp₁.two_le u₁) (by omega)
      have hu_le : (u₁ : ℝ) ≤ 2 * Real.log (c : ℝ) := by
        have h2u_r : (2 : ℝ) ^ u₁ ≤ (c : ℝ) := by exact_mod_cast h2u
        have hl := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ u₁) h2u_r
        rw [Real.log_pow] at hl
        nlinarith [log_two_gt_half, Nat.cast_nonneg (α := ℝ) u₁]
      have hterm : ∀ p ∈ c.primeFactors,
          (c.factorization p : ℝ) * Real.log (p : ℝ) ≤
            (p : ℝ) * Real.log (R : ℝ) + Real.log (4 * Real.log (c : ℝ) + 2) := by
        intro p hp_mem
        have hp := (Nat.mem_primeFactors.mp hp_mem).1
        have hp_dvd : p ∣ c := (Nat.mem_primeFactors.mp hp_mem).2.1
        -- c ∣ p₁^(2*u₁) - 1^(2*u₁) 이므로 ordProj_pow_sub_pow_le 적용!
        have hc_dvd : c ∣ p₁ ^ (2 * u₁) - 1 ^ (2 * u₁) := by
          rw [one_pow, mul_comm 2 u₁, pow_mul]
          refine ⟨p₁ ^ u₁ - 1, ?_⟩
          have h1 : 1 ≤ p₁ ^ u₁ := pow_pos hp₁.pos u₁
          have h2 : (p₁ ^ u₁) ^ 2 - 1 = (p₁ ^ u₁ + 1) * (p₁ ^ u₁ - 1) := by
            zify [h1, show 1 ≤ (p₁ ^ u₁) ^ 2 by nlinarith]; ring
          rw [h2, hceq]
        have hD_pos : 0 < p₁ ^ (2 * u₁) - 1 ^ (2 * u₁) := by
          rw [one_pow]
          have : 2 ≤ p₁ ^ (2 * u₁) := le_trans hp₁.two_le (Nat.le_self_pow (by omega) p₁)
          omega
        have hfac_le : c.factorization p ≤ (p₁ ^ (2 * u₁) - 1 ^ (2 * u₁)).factorization p :=
          (Nat.factorization_le_iff_dvd (by omega) hD_pos.ne').mpr hc_dvd p
        have hord := ordProj_pow_sub_pow_le hp (Nat.coprime_one_right p₁) hp₁.one_lt (by omega : 0 < 2 * u₁)
        have hpow_le : p ^ c.factorization p ≤ p₁ ^ p * (2 * u₁) :=
          le_trans (Nat.pow_le_pow_right hp.pos hfac_le) hord
        have hpow_pos_r : (0 : ℝ) < ((p ^ c.factorization p : ℕ) : ℝ) := by
          exact_mod_cast pow_pos hp.pos (c.factorization p)
        have hpow_le_r : ((p ^ c.factorization p : ℕ) : ℝ) ≤ ((p₁ ^ p * (2 * u₁) : ℕ) : ℝ) := by
          exact_mod_cast hpow_le
        have hl := Real.log_le_log hpow_pos_r hpow_le_r
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_pow,
            Real.log_mul (by exact_mod_cast (pow_pos hp₁.pos p).ne') (by exact_mod_cast (by omega : 2 * u₁ ≠ 0)),
            Real.log_pow] at hl
        have hl_p1 : Real.log (p₁ : ℝ) ≤ Real.log (R : ℝ) :=
          Real.log_le_log (by exact_mod_cast hp₁.pos) (by exact_mod_cast hp₁_le)
        have hl_2u : Real.log ((2 * u₁ : ℕ) : ℝ) ≤ Real.log (4 * Real.log (c : ℝ) + 2) := by
          refine Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * u₁)) ?_
          push_cast; linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) p]
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at hsum
      have hsum_p : (∑ p ∈ c.primeFactors, (p : ℝ)) ≤ (R : ℝ) := by
        have hnat : ∑ p ∈ c.primeFactors, p ≤ R := le_trans (sum_primeFactors_le_rad c) hrad_c_le
        rw [← Nat.cast_sum]
        exact_mod_cast hnat
      have hcard_le : (c.primeFactors.card : ℝ) ≤ (R : ℝ) := by
        have h1 : c.primeFactors.card ≤ ∑ p ∈ c.primeFactors, p := by
          calc
            c.primeFactors.card = ∑ _p ∈ c.primeFactors, 1 := by simp
            _ ≤ ∑ p ∈ c.primeFactors, p := Finset.sum_le_sum fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
        exact_mod_cast le_trans h1 (le_trans (sum_primeFactors_le_rad c) hrad_c_le)
      have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R))
      have hlog4_le : Real.log (4 * Real.log (c : ℝ) + 2) ≤ Real.log (Real.log (c : ℝ) + 4) + 2 := by
        have hle : 4 * Real.log (c : ℝ) + 2 ≤ 4 * (Real.log (c : ℝ) + 4) := by linarith
        have hl := Real.log_le_log (by
          have : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))
          linarith) hle
        rw [Real.log_mul (by norm_num) (by
          have : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))
          linarith)] at hl
        have hlog4 : Real.log (4 : ℝ) < 2 := by
          have h : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [h, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
        linarith
      have hlog4_nn : 0 ≤ Real.log (4 * Real.log (c : ℝ) + 2) := by
        have : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))
        exact Real.log_nonneg (by linarith)
      have hR_ge2_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
      set Xc : ℝ := Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 4
      have hX_ge4 : (4 : ℝ) ≤ Xc := by
        have : 0 ≤ Real.log (Real.log (c : ℝ) + 4) :=
          Real.log_nonneg (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c) : (1 : ℝ) ≤ (c : ℝ))])
        dsimp [Xc]; linarith
      have hbound1 : (R : ℝ) * Real.log (R : ℝ) + (R : ℝ) * (Real.log (Real.log (c : ℝ) + 4) + 2) ≤
          (200000000 : ℝ) * (R : ℝ) ^ 2 * (Real.log (R : ℝ) + 2) ^ 2 * Xc ^ 3 := by
        have hlin : (R : ℝ) * Real.log (R : ℝ) + (R : ℝ) * (Real.log (Real.log (c : ℝ) + 4) + 2) ≤
            (R : ℝ) * Xc := by dsimp [Xc]; nlinarith
        have hR2 : (R : ℝ) ≤ (200000000 : ℝ) * (R : ℝ) ^ 2 * (Real.log (R : ℝ) + 2) ^ 2 := by
          have h1 : (1 : ℝ) ≤ (Real.log (R : ℝ) + 2) ^ 2 := by nlinarith
          have h2 : (R : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith
          nlinarith
        have hX3 : Xc ≤ Xc ^ 3 := by
          have hX2 : (16 : ℝ) ≤ Xc ^ 2 := by nlinarith
          nlinarith
        exact le_trans hlin (mul_le_mul hR2 hX3 (by linarith) (by positivity))
      have h1 : (∑ p ∈ c.primeFactors, (p : ℝ)) * Real.log (R : ℝ) ≤ (R : ℝ) * Real.log (R : ℝ) :=
        mul_le_mul_of_nonneg_right hsum_p hlogR_nn
      have h2 : (c.primeFactors.card : ℝ) * Real.log (4 * Real.log (c : ℝ) + 2) ≤
          (R : ℝ) * (Real.log (Real.log (c : ℝ) + 4) + 2) :=
        mul_le_mul hcard_le hlog4_le hlog4_nn (by positivity)
      linarith
    have hres := hboot (R : ℝ) (Real.log (c : ℝ)) (by exact_mod_cast hR_ge2)
      (Real.log_pos (by exact_mod_cast (by omega : 1 < c))) hlogc
    exact le_trans hres (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < R)) _).le)
  -- 보조: 두 소수 곱 + 1 = c 인 경우 (padic_two_log_bound_prod_add_one 적용!)
  have htwo_prod : ∀ (p₁ p₂ u₁ u₂ : ℕ), p₁.Prime → p₂.Prime → p₁ ≠ p₂ → 1 ≤ u₁ → 1 ≤ u₂ →
      p₁ ^ u₁ * p₂ ^ u₂ + 1 = c → p₁ ≤ R → p₂ ≤ R →
      Real.log (c : ℝ) ≤ max K₀ 10 * (R : ℝ) ^ (2 + ε) := by
    intro p₁ p₂ u₁ u₂ hp₁ hp₂ hne hu₁ hu₂ hceq hp₁_le hp₂_le
    set B := max u₁ u₂
    have hB_le : (B : ℝ) ≤ 2 * Real.log (c : ℝ) + 1 := by
      have h2B : 2 ^ B ≤ c := by
        have h1 : 2 ^ u₁ ≤ p₁ ^ u₁ := Nat.pow_le_pow_left hp₁.two_le u₁
        have h2 : 2 ^ u₂ ≤ p₂ ^ u₂ := Nat.pow_le_pow_left hp₂.two_le u₂
        have hp1_pos : 1 ≤ p₁ ^ u₁ := pow_pos hp₁.pos u₁
        have hp2_pos : 1 ≤ p₂ ^ u₂ := pow_pos hp₂.pos u₂
        dsimp [B]
        rcases max_choice u₁ u₂ with h | h <;> rw [h] <;> nlinarith
      have h2B_r : (2 : ℝ) ^ B ≤ (c : ℝ) := by exact_mod_cast h2B
      have hl := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ B) h2B_r
      rw [Real.log_pow] at hl
      nlinarith [log_two_gt_half, Nat.cast_nonneg (α := ℝ) B]
    have hineq := sum_two_log_over_primeFactors hc_ge2 hp₁.two_le hp₂.two_le
      hp₁_le hp₂_le hrad_c_le hB_le (fun p hp_mem => by
        have hp := (Nat.mem_primeFactors.mp hp_mem).1
        have hp_dvd : p ∣ c := (Nat.mem_primeFactors.mp hp_mem).2.1
        have hnd₁ : ¬ p ∣ p₁ := by
          intro h1
          have h1' : p ∣ p₁ ^ u₁ * p₂ ^ u₂ := dvd_mul_of_dvd_left (dvd_pow h1 (by omega)) _
          have h1_dvd : p ∣ 1 := by
            have : 1 = c - p₁ ^ u₁ * p₂ ^ u₂ := by omega
            rw [this]; exact Nat.dvd_sub hp_dvd h1'
          exact hp.not_dvd_one h1_dvd
        have hnd₂ : ¬ p ∣ p₂ := by
          intro h2
          have h2' : p ∣ p₁ ^ u₁ * p₂ ^ u₂ := dvd_mul_of_dvd_right (dvd_pow h2 (by omega)) _
          have h1_dvd : p ∣ 1 := by
            have : 1 = c - p₁ ^ u₁ * p₂ ^ u₂ := by omega
            rw [this]; exact Nat.dvd_sub hp_dvd h2'
          exact hp.not_dvd_one h1_dvd
        have hcong : (p : ℤ) ^ c.factorization p ∣ (p₁ : ℤ) ^ u₁ * (p₂ : ℤ) ^ u₂ + 1 := by
          have hnat : p ^ c.factorization p ∣ p₁ ^ u₁ * p₂ ^ u₂ + 1 := by
            rw [hceq]; exact Nat.ordProj_dvd c p
          exact_mod_cast hnat
        exact padic_two_log_bound_prod_add_one hp hp₁.two_le hp₂.two_le hnd₁ hnd₂
          (by omega) (by omega) (le_max_left _ _) (le_max_right _ _) hcong)
    have hres := hboot (R : ℝ) (Real.log (c : ℝ)) (by exact_mod_cast hR_ge2)
      (Real.log_pos (by exact_mod_cast (by omega : 1 < c))) hineq
    exact le_trans hres (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < R)) _).le)
  -- 이제 (a * b).primeFactors.card ≤ 2 를 경우 분류: 0, 1, 2!
  have hab_pf_card : a.primeFactors.card + b.primeFactors.card = (a * b).primeFactors.card := by
    rw [Nat.primeFactors_mul (by omega) (by omega), Finset.card_union_of_disjoint hcop.disjoint_primeFactors]
  -- n 의 소인수 집합이 공집합이면 n = 1; 원소 1개면 n = p^u; 원소 2개면 n = p₁^u₁ * p₂^u₂!
  have hpf0 : ∀ n : ℕ, 1 ≤ n → n.primeFactors.card = 0 → n = 1 := by
    intro n hn h0
    by_contra hne1
    rcases Nat.exists_prime_and_dvd hne1 with ⟨p, hp, hpn⟩
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
    have := Finset.card_pos.mpr ⟨p, hmem⟩
    omega
  have hpf1 : ∀ n : ℕ, 1 ≤ n → n.primeFactors.card = 1 →
      ∃ p u, p.Prime ∧ 1 ≤ u ∧ n = p ^ u := by
    intro n hn h1
    rcases Finset.card_eq_one.mp h1 with ⟨p, hp_eq⟩
    have hmem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hp := (Nat.mem_primeFactors.mp hmem).1
    have hprod : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
      have h := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
      simpa [Finsupp.prod, Nat.support_factorization] using h
    rw [hp_eq, Finset.prod_singleton] at hprod
    have hu : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hmem))
    exact ⟨p, n.factorization p, hp, hu, hprod.symm⟩
  have hpf2 : ∀ n : ℕ, 1 ≤ n → n.primeFactors.card = 2 →
      ∃ p₁ p₂ u₁ u₂, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 1 ≤ u₁ ∧ 1 ≤ u₂ ∧ n = p₁ ^ u₁ * p₂ ^ u₂ := by
    intro n hn h2
    rcases Finset.card_eq_two.mp h2 with ⟨p₁, p₂, hne, hp_eq⟩
    have hm1 : p₁ ∈ n.primeFactors := by rw [hp_eq]; simp
    have hm2 : p₂ ∈ n.primeFactors := by rw [hp_eq]; simp
    have hp₁ := (Nat.mem_primeFactors.mp hm1).1
    have hp₂ := (Nat.mem_primeFactors.mp hm2).1
    have hprod : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
      have h := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
      simpa [Finsupp.prod, Nat.support_factorization] using h
    rw [hp_eq, Finset.prod_pair hne] at hprod
    have hu₁ : 1 ≤ n.factorization p₁ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hm1))
    have hu₂ : 1 ≤ n.factorization p₂ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hm2))
    exact ⟨p₁, p₂, n.factorization p₁, n.factorization p₂, hp₁, hp₂, hne, hu₁, hu₂, hprod.symm⟩
  -- (a.primeFactors.card, b.primeFactors.card) 의 가능한 6가지 조합 모두 분기!
  have hcases : (a.primeFactors.card = 0 ∧ b.primeFactors.card = 0) ∨
      (a.primeFactors.card = 1 ∧ b.primeFactors.card = 0) ∨
      (a.primeFactors.card = 0 ∧ b.primeFactors.card = 1) ∨
      (a.primeFactors.card = 1 ∧ b.primeFactors.card = 1) ∨
      (a.primeFactors.card = 2 ∧ b.primeFactors.card = 0) ∨
      (a.primeFactors.card = 0 ∧ b.primeFactors.card = 2) := by omega
  rcases hcases with ⟨ha0, hb0⟩ | ⟨ha1, hb0⟩ | ⟨ha0, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha2, hb0⟩ | ⟨ha0, hb2⟩
  · -- (0, 0): a = 1, b = 1, c = 2!
    have ha' := hpf0 a ha ha0
    have hb' := hpf0 b hb hb0
    have hc2 : c = 2 := by omega
    rw [hc2]
    have hR1 : (1 : ℝ) ≤ (R : ℝ) ^ (2 + ε) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ R)) (by positivity)
    have hl2 : Real.log 2 < 10 := by linarith [Real.log_two_lt_d9]
    have h10 : (10 : ℝ) ≤ max K₀ 10 := le_max_right _ _
    push_cast
    nlinarith
  · -- (1, 0): a = p₁^u₁, b = 1
    rcases hpf1 a ha ha1 with ⟨p₁, u₁, hp₁, hu₁, rfl⟩
    have hb' := hpf0 b hb hb0; subst hb'
    exact hone_prime p₁ u₁ hp₁ hu₁ hab
      (prime_le_rad_of_dvd hp₁ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p₁ (by omega)) _) _) habc_ne)
  · -- (0, 1): a = 1, b = p₁^u₁
    have ha' := hpf0 a ha ha0; subst ha'
    rcases hpf1 b hb hb1 with ⟨p₁, u₁, hp₁, hu₁, rfl⟩
    exact hone_prime p₁ u₁ hp₁ hu₁ (by omega)
      (prime_le_rad_of_dvd hp₁ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p₁ (by omega)) _) _) habc_ne)
  · -- (1, 1): a = p₁^u₁, b = p₂^u₂ (정리 20.7 직접 적용!)
    rcases hpf1 a ha ha1 with ⟨p₁, u₁, hp₁, hu₁, rfl⟩
    rcases hpf1 b hb hb1 with ⟨p₂, u₂, hp₂, hu₂, rfl⟩
    have hne : p₁ ≠ p₂ := by
      intro heq; subst heq
      have h1 : p₁ ∣ p₁ ^ u₁ := dvd_pow_self p₁ (by omega)
      have h2 : p₁ ∣ p₁ ^ u₂ := dvd_pow_self p₁ (by omega)
      have := Nat.dvd_gcd h1 h2
      rw [hcop.gcd_eq_one] at this
      exact hp₁.not_dvd_one this
    have hp₁_le : p₁ ≤ R := prime_le_rad_of_dvd hp₁
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p₁ (by omega)) _) _) habc_ne
    have hp₂_le : p₂ ≤ R := prime_le_rad_of_dvd hp₂
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p₂ (by omega)) _) _) habc_ne
    have hcop_q : p₁.Coprime p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
    set B := max u₁ u₂
    have hB_le : (B : ℝ) ≤ 2 * Real.log (c : ℝ) + 1 := by
      have h2B : 2 ^ B ≤ c := by
        dsimp [B]
        rcases max_choice u₁ u₂ with h | h <;> rw [h]
        · exact le_trans (Nat.pow_le_pow_left hp₁.two_le u₁) (by omega)
        · exact le_trans (Nat.pow_le_pow_left hp₂.two_le u₂) (by omega)
      have h2B_r : (2 : ℝ) ^ B ≤ (c : ℝ) := by exact_mod_cast h2B
      have hl := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ B) h2B_r
      rw [Real.log_pow] at hl
      nlinarith [log_two_gt_half, Nat.cast_nonneg (α := ℝ) B]
    have hineq := sum_two_log_over_primeFactors hc_ge2 hp₁.two_le hp₂.two_le
      hp₁_le hp₂_le hrad_c_le hB_le (fun p hp_mem => by
        have hp := (Nat.mem_primeFactors.mp hp_mem).1
        have hp_dvd : p ∣ c := (Nat.mem_primeFactors.mp hp_mem).2.1
        have hnd₁ : ¬ p ∣ p₁ := by
          intro h1
          have h1' : p ∣ p₁ ^ u₁ := dvd_pow h1 (by omega)
          have h2' : p ∣ p₂ ^ u₂ := by
            have : p₂ ^ u₂ = c - p₁ ^ u₁ := by omega
            rw [this]; exact Nat.dvd_sub hp_dvd h1'
          have h2 : p ∣ p₂ := hp.dvd_of_dvd_pow h2'
          have : p ∣ p₁.gcd p₂ := Nat.dvd_gcd h1 h2
          rw [hcop_q.gcd_eq_one] at this
          exact hp.not_dvd_one this
        have hnd₂ : ¬ p ∣ p₂ := by
          intro h2
          have h2' : p ∣ p₂ ^ u₂ := dvd_pow h2 (by omega)
          have h1' : p ∣ p₁ ^ u₁ := by
            have : p₁ ^ u₁ = c - p₂ ^ u₂ := by omega
            rw [this]; exact Nat.dvd_sub hp_dvd h2'
          have h1 : p ∣ p₁ := hp.dvd_of_dvd_pow h1'
          have : p ∣ p₁.gcd p₂ := Nat.dvd_gcd h1 h2
          rw [hcop_q.gcd_eq_one] at this
          exact hp.not_dvd_one this
        have hcong : (p : ℤ) ^ c.factorization p ∣ (p₁ : ℤ) ^ u₁ + (p₂ : ℤ) ^ u₂ := by
          have hnat : p ^ c.factorization p ∣ p₁ ^ u₁ + p₂ ^ u₂ := by
            rw [hab]; exact Nat.ordProj_dvd c p
          exact_mod_cast hnat
        exact padic_two_log_bound_sum hp hp₁.two_le hp₂.two_le hcop_q hnd₁ hnd₂
          (by omega) (by omega) (le_max_left _ _) (le_max_right _ _) hcong)
    have hres := hboot (R : ℝ) (Real.log (c : ℝ)) (by exact_mod_cast hR_ge2)
      (Real.log_pos (by exact_mod_cast (by omega : 1 < c))) hineq
    exact le_trans hres (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < R)) _).le)
  · -- (2, 0): a = p₁^u₁ * p₂^u₂, b = 1
    rcases hpf2 a ha ha2 with ⟨p₁, p₂, u₁, u₂, hp₁, hp₂, hne, hu₁, hu₂, rfl⟩
    have hb' := hpf0 b hb hb0; subst hb'
    exact htwo_prod p₁ p₂ u₁ u₂ hp₁ hp₂ hne hu₁ hu₂ hab
      (prime_le_rad_of_dvd hp₁ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p₁ (by omega)) _) _) _) habc_ne)
      (prime_le_rad_of_dvd hp₂ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p₂ (by omega)) _) _) _) habc_ne)
  · -- (0, 2): a = 1, b = p₁^u₁ * p₂^u₂
    have ha' := hpf0 a ha ha0; subst ha'
    rcases hpf2 b hb hb2 with ⟨p₁, p₂, u₁, u₂, hp₁, hp₂, hne, hu₁, hu₂, rfl⟩
    exact htwo_prod p₁ p₂ u₁ u₂ hp₁ hp₂ hne hu₁ hu₂ (by omega)
      (prime_le_rad_of_dvd hp₁ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self p₁ (by omega)) _) _) _) habc_ne)
      (prime_le_rad_of_dvd hp₂ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self p₂ (by omega)) _) _) _) habc_ne)

end AbcResearch

