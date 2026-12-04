import Mathlib
import AbcResearch.Core.Reductions
import AbcResearch.AbcBounds.SharpenedGlobalAbc
import AbcResearch.Geometry.FreySzpiroBridge
import AbcResearch.Baker.ZeroLogBNPadicBaker

/-!
# 모듈 42: 무조건부 전역 아선형 `abc` 상계 ($\frac{3}{4} + \varepsilon$) 및 Frey–Szpiro 상계 (`SublinearAbc`)

## 수학적 성과 (`sorry` 0개, 표준 공리만 사용)
모듈 40의 **무-$(\log B)^n$ 전역 $p$-진 Baker 정리**(`sharpened_padic_n_log_baker`, `sharpened_padic_n_log_baker_sum`)와
**초임계 평활/대형 소수 분할** ($T = \exp(\sqrt{\log R})$) 및 **$(X)^3 (Y)^3 (Z)^2$ 대칭 소거법**을 결합하여,
$\omega(a), \omega(b), \omega(c)$에 어떠한 제한도 없는 **모든** 서로소 양의 정수 삼중쌍 $a + b = c$에 대해
**전역 선형 장벽 $1 + \varepsilon$ 을 최초로 돌파**하는 무조건부 아선형 상계를 증명한다:

1. **초임계 평활/대형 소수 분할 ($T = \exp(\sqrt{\log R})$)**:
   - `smoothPart m T * largePart m T = rad m`
   - `sum_prime_le_largePart_rpow`: $\sum_{p \mid m} p \le K_\delta \cdot R^\delta \cdot \operatorname{largePart}(m, T)$
   - `baker_prefactor_le_smoothPart_rpow`:
     $2^{250 n + 100} \cdot n^n \cdot (\log(n+2))^{4 n} \cdot \prod_{p \mid m} \log p \le K_\delta \cdot R^\delta \cdot \operatorname{smoothPart}(m, T)$
     (핵심 돌파구: 평활 소수 개수 $s \le 2 \log R$, 대형 소수 개수 $\ell \le \sqrt{\log R}$이므로
     $s^\ell \le (2 \log R)^{\sqrt{\log R}} = R^{o(1)}$!)
2. **순수 $p$-진 5대 상계 $(X), (Y), (W_a), (Z_1), (Z_2)$ 및 $(X)^3 (Y)^3 (Z)^2$ 소거**:
   - `unconditional_global_abc_exp_three_quarters`:
     $$\forall \varepsilon > 0,\ \exists K > 0,\ \forall a, b, c \in \mathbb{N},\ 1 \le a \to 1 \le b \to \gcd(a, b) = 1 \to a + b = c \implies
       \log c \le K \cdot \operatorname{rad}(a b c)^{3/4 + \varepsilon}.$$
3. **무조건부 전역 Frey–Szpiro 아선형 상계 (`unconditional_global_frey_szpiro_exp_three_quarters`)**:
   $$\log \max\!\big(|\Delta(E_{a,b})|,\ |c_4(E_{a,b})|^3\big) \le K_\varepsilon \cdot \operatorname{rad}(|\Delta(E_{a,b})|)^{3/4 + \varepsilon}.$$
-/

namespace AbcResearch

open Nat Finset
open scoped Classical

/-! ## Section 1: 초임계 평활/대형 소수 분할 (`smoothPart`, `largePart`) 및 해석적 흡수 -/

section SmoothLargeSplit

/-- 임계값 `T` 이하의 소인수들의 곱 (평활 부분). -/
noncomputable def smoothPart (m : ℕ) (T : ℝ) : ℕ :=
  ∏ p ∈ Finset.filter (fun p : ℕ => (p : ℝ) ≤ T) m.primeFactors, p

/-- 임계값 `T` 초과의 소인수들의 곱 (대형 부분). -/
noncomputable def largePart (m : ℕ) (T : ℝ) : ℕ :=
  ∏ p ∈ Finset.filter (fun p : ℕ => T < (p : ℝ)) m.primeFactors, p

lemma smoothPart_pos (m : ℕ) (T : ℝ) : 1 ≤ smoothPart m T := by
  dsimp only [smoothPart]
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)

lemma largePart_pos (m : ℕ) (T : ℝ) : 1 ≤ largePart m T := by
  dsimp only [largePart]
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)

lemma smoothPart_mul_largePart (m : ℕ) (T : ℝ) :
    smoothPart m T * largePart m T = rad m := by
  dsimp only [smoothPart, largePart, rad]
  have hnot : Finset.filter (fun p : ℕ => T < (p : ℝ)) m.primeFactors =
      Finset.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ T)) m.primeFactors := by
    ext p; simp only [Finset.mem_filter, not_le]
  rw [hnot]
  exact Finset.prod_filter_mul_prod_filter_not m.primeFactors (fun p : ℕ => (p : ℝ) ≤ T) id

lemma smoothPart_le_rad (m : ℕ) (T : ℝ) : smoothPart m T ≤ rad m := by
  rw [← smoothPart_mul_largePart m T]
  exact Nat.le_mul_of_pos_right _ (largePart_pos m T)

lemma largePart_le_rad (m : ℕ) (T : ℝ) : largePart m T ≤ rad m := by
  rw [← smoothPart_mul_largePart m T]
  exact Nat.le_mul_of_pos_left _ (smoothPart_pos m T)

lemma smoothPart_mul_of_coprime {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) (T : ℝ) :
    smoothPart (x * y) T = smoothPart x T * smoothPart y T := by
  dsimp only [smoothPart]
  have hpf : (x * y).primeFactors = x.primeFactors ∪ y.primeFactors :=
    Nat.primeFactors_mul (by omega) (by omega)
  have hdisj : Disjoint x.primeFactors y.primeFactors := hcop.disjoint_primeFactors
  rw [hpf, Finset.filter_union, Finset.prod_union (Finset.disjoint_filter_filter hdisj)]

lemma rad_dvd_self {m : ℕ} (_hm : 1 ≤ m) : rad m ∣ m := by
  dsimp only [rad]
  exact Nat.prod_primeFactors_dvd m

lemma rad_le_of_dvd {m n : ℕ} (_hm : 1 ≤ m) (hn : 1 ≤ n) (hdvd : m ∣ n) : rad m ≤ rad n := by
  dsimp only [rad]
  have hsub : m.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hdvd (by omega)
  exact Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
    (Nat.prime_of_mem_primeFactors hp).one_lt.le

/-- `2` 이상인 자연수들의 유한집합에서는 합 ≤ 곱! -/
lemma sum_le_prod_of_ge_two {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) :
    ∑ p ∈ S, p ≤ ∏ p ∈ S, p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha2 : 2 ≤ a := hS a (Finset.mem_insert_self a t)
    have ht := ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
    by_cases ht_empty : t = ∅
    · subst ht_empty; simp
    · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr ht_empty
      have hb2 : 2 ≤ b := hS b (Finset.mem_insert_of_mem hb)
      have hprod_ge2 : 2 ≤ ∏ p ∈ t, p :=
        le_trans hb2 (Finset.single_le_prod' (f := id)
          (fun p hp => le_trans (by norm_num : 1 ≤ 2) (hS p (Finset.mem_insert_of_mem hp))) hb)
      nlinarith only [ha2, ht, hprod_ge2]

/-- 서로 다른 소수들의 유한집합 `S`에 대해 `(S.card)! ≤ ∏ p ∈ S, p`! -/
lemma card_fact_le_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    S.card.factorial ≤ ∏ p ∈ S, p := by
  let emb : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  have himg : Finset.univ.map emb.toEmbedding = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨i, rfl⟩; exact S.orderEmbOfFin_mem rfl i
    · intro hx
      have hrange : Set.range emb = (S : Set ℕ) := S.range_orderEmbOfFin rfl
      have : x ∈ Set.range emb := hrange.symm ▸ hx
      exact this
  have hprod_eq : ∏ p ∈ S, p = ∏ i : Fin S.card, emb i := by
    conv_lhs => rw [← himg]
    rw [Finset.prod_map]; rfl
  rw [hprod_eq]
  have hge : ∀ i : Fin S.card, i.val + 1 ≤ emb i := by
    intro i
    induction h : i.val generalizing i with
    | zero =>
      have hp := hS (emb i) (S.orderEmbOfFin_mem rfl i)
      have := hp.two_le; omega
    | succ k ih =>
      let prev : Fin S.card := ⟨k, by omega⟩
      have hlt : emb prev < emb i := emb.strictMono (by change prev.val < i.val; dsimp only [prev]; omega)
      have hprev := ih prev rfl
      omega
  have hfact : S.card.factorial = ∏ i : Fin S.card, (i.val + 1) := by
    induction S.card with
    | zero => simp
    | succ k ihk =>
      rw [Nat.factorial_succ, Fin.prod_univ_castSucc, ihk]
      simp [mul_comm]
  rw [hfact]
  exact Finset.prod_le_prod' fun i _ => hge i

/-- `ω(m) ≤ 2 * log (rad m)`! -/
lemma card_primeFactors_le_two_log {m : ℕ} :
    (m.primeFactors.card : ℝ) ≤ 2 * Real.log (rad m : ℝ) := by
  have h2pow : 2 ^ m.primeFactors.card ≤ rad m := by
    dsimp only [rad]
    calc 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ m.primeFactors, p :=
          Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2r : (2 : ℝ) ^ m.primeFactors.card ≤ (rad m : ℝ) := by exact_mod_cast h2pow
  have hlog := Real.log_le_log (by positivity) h2r
  rw [Real.log_pow] at hlog
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hexp05 : Real.exp (0.5 : ℝ) ≤ 2 := by
      have hsq : Real.exp (0.5 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      have he3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      nlinarith only [hsq, he3, Real.exp_pos (0.5 : ℝ)]
    have := Real.log_le_log (Real.exp_pos 0.5) hexp05
    rw [Real.log_exp] at this; linarith only [this]
  have hnn : (0 : ℝ) ≤ (m.primeFactors.card : ℝ) := Nat.cast_nonneg _
  nlinarith only [hlog, hlog2, hnn]

/-- `T = exp(√(log R))` 초과 소인수 개수 `ℓ ≤ √(log R)`! -/
lemma card_large_primeFactors_le_sqrt_log {m R : ℕ} (hR : 2 ≤ R) (hle : rad m ≤ R) :
    let T := Real.exp (Real.sqrt (Real.log (R : ℝ)))
    ((Finset.filter (fun p : ℕ => T < (p : ℝ)) m.primeFactors).card : ℝ) ≤ Real.sqrt (Real.log (R : ℝ)) := by
  intro T
  set Lset := Finset.filter (fun p : ℕ => T < (p : ℝ)) m.primeFactors
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hsqrt_pos : 0 < Real.sqrt (Real.log (R : ℝ)) := Real.sqrt_pos.mpr hlogR_pos
  have hT_pow : T ^ Lset.card ≤ (R : ℝ) := by
    calc T ^ Lset.card = ∏ _p ∈ Lset, T := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ Lset, (p : ℝ) := by
          gcongr with p hp
          exact le_of_lt (Finset.mem_filter.mp hp).2
      _ = (largePart m T : ℝ) := by dsimp only [largePart, Lset]; push_cast; rfl
      _ ≤ (rad m : ℝ) := by exact_mod_cast largePart_le_rad m T
      _ ≤ (R : ℝ) := by exact_mod_cast hle
  have hlog := Real.log_le_log (pow_pos (Real.exp_pos _) _) hT_pow
  rw [Real.log_pow, Real.log_exp] at hlog
  have hsq : Real.sqrt (Real.log (R : ℝ)) * Real.sqrt (Real.log (R : ℝ)) = Real.log (R : ℝ) :=
    Real.mul_self_sqrt hlogR_pos.le
  nlinarith only [hlog, hsq, hsqrt_pos]

/-- 초등 흡수 1: `exp(C * √(log R) * log(4 * log R + 4)) ≤ K * R ^ δ` (`rpow` 없이 순수 이차 완성)! -/
lemma exp_sqrt_log_mul_log_le_rpow {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ R : ℝ, 2 ≤ R →
      Real.exp (C * Real.sqrt (Real.log R) * Real.log (4 * Real.log R + 4)) ≤ K * R ^ δ := by
  let A : ℝ := max 1 (4 * C / δ)
  have hA_ge1 : 1 ≤ A := le_max_left 1 _
  have hA_pos : 0 < A := by linarith only [hA_ge1]
  let M : ℝ := C * (Real.log 8 + 2 * Real.log A)
  have hM_nn : 0 ≤ M := by
    have h1 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log A := Real.log_nonneg hA_ge1
    dsimp only [M]; nlinarith only [hC, h1, h2]
  let K_exp : ℝ := max (C * Real.log 8) (M ^ 2 / (2 * δ))
  have hK_nn : 0 ≤ K_exp := le_trans (by positivity) (le_max_right _ _)
  refine ⟨Real.exp K_exp, Real.one_le_exp hK_nn, ?_⟩
  intro R hR
  have hR_pos : 0 < R := by linarith only [hR]
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith only [hR])
  set t : ℝ := Real.sqrt (Real.log R)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hlogR_pos
  have ht_sq : t ^ 2 = Real.log R := Real.sq_sqrt hlogR_pos.le
  have hmain_exp : C * t * Real.log (4 * Real.log R + 4) ≤ K_exp + δ * Real.log R := by
    by_cases ht1 : t ≤ 1
    · have hlogR1 : Real.log R ≤ 1 := by nlinarith only [ht1, ht_pos, ht_sq]
      have harg : 4 * Real.log R + 4 ≤ 8 := by linarith only [hlogR1]
      have hlog_le : Real.log (4 * Real.log R + 4) ≤ Real.log 8 :=
        Real.log_le_log (by linarith only [hlogR_pos]) harg
      have h1 : C * t * Real.log (4 * Real.log R + 4) ≤ C * Real.log 8 := by
        have hct : C * t ≤ C := by nlinarith only [hC, ht1]
        have h8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
        have hpos : 0 ≤ Real.log (4 * Real.log R + 4) := Real.log_nonneg (by linarith only [hlogR_pos])
        have hmul := mul_le_mul hct hlog_le hpos hC
        exact hmul
      have h2 : C * Real.log 8 ≤ K_exp := le_max_left _ _
      have h3 : 0 ≤ δ * Real.log R := by positivity
      linarith only [h1, h2, h3]
    · push Not at ht1
      have harg : 4 * Real.log R + 4 ≤ 8 * t ^ 2 := by nlinarith only [ht1, ht_sq]
      have hlog_le : Real.log (4 * Real.log R + 4) ≤ Real.log 8 + 2 * Real.log t := by
        have h1 := Real.log_le_log (by linarith only [hlogR_pos]) harg
        rw [Real.log_mul (by norm_num) (pow_pos ht_pos 2).ne', Real.log_pow, Nat.cast_ofNat] at h1
        exact h1
      have hlogt : Real.log t ≤ t / A + Real.log A := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos ht_pos hA_pos)
        rw [Real.log_div ht_pos.ne' hA_pos.ne'] at h1
        linarith only [h1]
      have h2C_A : 2 * C / A ≤ δ / 2 := by
        rw [div_le_iff₀ hA_pos]
        have hA2 : 4 * C / δ ≤ A := le_max_right 1 _
        have hmul := mul_le_mul_of_nonneg_left hA2 (by linarith only [hδ] : 0 ≤ δ / 2)
        have hrew : δ / 2 * (4 * C / δ) = 2 * C := by field_simp [hδ.ne']; ring
        linarith only [hmul, hrew]
      have hct_mul : C * t * (2 * (t / A)) ≤ (δ / 2) * t ^ 2 := by
        have hrew : C * t * (2 * (t / A)) = (2 * C / A) * t ^ 2 := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right h2C_A (sq_nonneg t)
      have hquad : M * t ≤ M ^ 2 / (2 * δ) + (δ / 2) * t ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt δ * t - M / Real.sqrt δ) ^ 2 := sq_nonneg _
        have hrew : (Real.sqrt δ * t - M / Real.sqrt δ) ^ 2 =
            δ * t ^ 2 - 2 * M * t + M ^ 2 / δ := by
          have hs_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
          rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt hδ.le]
          field_simp [hs_ne]
        have hhalf : M ^ 2 / (2 * δ) = (M ^ 2 / δ) / 2 := by ring
        linarith only [hsq, hrew, hhalf]
      have hstep : C * t * Real.log (4 * Real.log R + 4) ≤ M * t + C * t * (2 * (t / A)) := by
        have h1 : Real.log (4 * Real.log R + 4) ≤ (Real.log 8 + 2 * Real.log A) + 2 * (t / A) := by
          linarith only [hlog_le, hlogt]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C * t)
        dsimp only [M]; linarith only [h2]
      have hK2 : M ^ 2 / (2 * δ) ≤ K_exp := le_max_right _ _
      conv_rhs => rw [← ht_sq]
      linarith only [hstep, hquad, hct_mul, hK2]
  calc Real.exp (C * t * Real.log (4 * Real.log R + 4))
      ≤ Real.exp (K_exp + δ * Real.log R) := Real.exp_le_exp.mpr hmain_exp
    _ = Real.exp K_exp * Real.exp (δ * Real.log R) := Real.exp_add _ _
    _ = Real.exp K_exp * R ^ δ := by
        rw [Real.rpow_def_of_pos hR_pos, mul_comm (Real.log R) δ]

/-- 초등 흡수 2: `log x ≤ x ^ η / η` (`η > 0`, `x > 0`). -/
lemma log_le_rpow_div_sub {η x : ℝ} (hη : 0 < η) (hx : 0 < x) :
    Real.log x ≤ x ^ η / η := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hη]
  linarith only [h1]

/-- **정리 42.1 (`sum_prime_le_largePart_rpow`)**:
`T = exp(√(log R))`에서 모든 소인수 합은 `K * R ^ δ * largePart m T` 이하! -/
theorem sum_prime_le_largePart_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (m R : ℕ), 2 ≤ R → rad m ≤ R →
      ∑ p ∈ m.primeFactors, (p : ℝ) ≤
        K * (R : ℝ) ^ δ * (largePart m (Real.exp (Real.sqrt (Real.log (R : ℝ)))) : ℝ) := by
  obtain ⟨K0, hK0, hbd0⟩ := exp_sqrt_log_mul_log_le_rpow (C := 1) (δ := δ / 2) (by norm_num) (by linarith only [hδ])
  refine ⟨K0 * (4 / δ) + 1, by
    have : 0 < K0 * (4 / δ) := by positivity
    linarith only [this], ?_⟩
  intro m R hR hle
  set T : ℝ := Real.exp (Real.sqrt (Real.log (R : ℝ)))
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR_r])
  have hsplit : ∑ p ∈ m.primeFactors, (p : ℝ) =
      (∑ p ∈ Finset.filter (fun p : ℕ => (p : ℝ) ≤ T) m.primeFactors, (p : ℝ)) +
      (∑ p ∈ Finset.filter (fun p : ℕ => T < (p : ℝ)) m.primeFactors, (p : ℝ)) := by
    have hnot : Finset.filter (fun p : ℕ => T < (p : ℝ)) m.primeFactors =
        Finset.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ T)) m.primeFactors := by
      ext p; simp only [Finset.mem_filter, not_le]
    rw [hnot, Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  have hsmooth_sum : ∑ p ∈ Finset.filter (fun p : ℕ => (p : ℝ) ≤ T) m.primeFactors, (p : ℝ) ≤
      (K0 * (4 / δ)) * (R : ℝ) ^ δ := by
    have h1 : ∑ p ∈ Finset.filter (fun p : ℕ => (p : ℝ) ≤ T) m.primeFactors, (p : ℝ) ≤
        (m.primeFactors.card : ℝ) * T := by
      calc ∑ p ∈ Finset.filter (fun p : ℕ => (p : ℝ) ≤ T) m.primeFactors, (p : ℝ)
          ≤ ∑ _p ∈ Finset.filter (fun p : ℕ => (p : ℝ) ≤ T) m.primeFactors, T :=
            Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
        _ = ((Finset.filter (fun p : ℕ => (p : ℝ) ≤ T) m.primeFactors).card : ℝ) * T := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m.primeFactors.card : ℝ) * T := by
            gcongr; exact Finset.filter_subset _ _
    have hcard : (m.primeFactors.card : ℝ) ≤ 2 * Real.log (R : ℝ) := by
      have h1 := card_primeFactors_le_two_log (m := m)
      have h2 := Real.log_le_log (Nat.cast_pos.mpr (rad_pos m)) (Nat.cast_le.mpr hle)
      linarith only [h1, h2]
    have hlog_bd : 2 * Real.log (R : ℝ) ≤ (4 / δ) * (R : ℝ) ^ (δ / 2) := by
      have h := log_le_rpow_div_sub (η := δ / 2) (x := (R : ℝ)) (by linarith only [hδ]) hR_pos
      have hrew : 2 * ((R : ℝ) ^ (δ / 2) / (δ / 2)) = (4 / δ) * (R : ℝ) ^ (δ / 2) := by ring
      linarith only [h, hrew]
    have hT_le : T ≤ K0 * (R : ℝ) ^ (δ / 2) := by
      have hlog4_ge1 : 1 ≤ Real.log (4 * Real.log (R : ℝ) + 4) := by
        have h4 : Real.exp 1 ≤ 4 * Real.log (R : ℝ) + 4 := by linarith only [hlogR_pos, Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) h4
        rwa [Real.log_exp] at this
      have hexp_le : T ≤ Real.exp (1 * Real.sqrt (Real.log (R : ℝ)) * Real.log (4 * Real.log (R : ℝ) + 4)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq_nn : 0 ≤ Real.sqrt (Real.log (R : ℝ)) := Real.sqrt_nonneg _
        nlinarith only [hlog4_ge1, hsq_nn]
      exact le_trans hexp_le (hbd0 (R : ℝ) hR_r)
    have hprod_le : (2 * Real.log (R : ℝ)) * T ≤ (K0 * (4 / δ)) * (R : ℝ) ^ δ := by
      have hmul := mul_le_mul hlog_bd hT_le (Real.exp_pos _).le (by positivity)
      have hadd : (R : ℝ) ^ (δ / 2) * (R : ℝ) ^ (δ / 2) = (R : ℝ) ^ δ := by
        rw [← Real.rpow_add hR_pos]; congr 1; ring
      calc (2 * Real.log (R : ℝ)) * T
          ≤ ((4 / δ) * (R : ℝ) ^ (δ / 2)) * (K0 * (R : ℝ) ^ (δ / 2)) := hmul
        _ = (K0 * (4 / δ)) * ((R : ℝ) ^ (δ / 2) * (R : ℝ) ^ (δ / 2)) := by ring
        _ = (K0 * (4 / δ)) * (R : ℝ) ^ δ := by rw [hadd]
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le) hprod_le)
  have hlarge_sum : ∑ p ∈ Finset.filter (fun p : ℕ => T < (p : ℝ)) m.primeFactors, (p : ℝ) ≤
      (largePart m T : ℝ) := by
    have hnat : ∑ p ∈ Finset.filter (fun p : ℕ => T < (p : ℝ)) m.primeFactors, p ≤ largePart m T :=
      sum_le_prod_of_ge_two fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
    simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hL1 : (1 : ℝ) ≤ (largePart m T : ℝ) := by exact_mod_cast largePart_pos m T
  have hRδ1 : (1 : ℝ) ≤ (R : ℝ) ^ δ := Real.one_le_rpow (by linarith only [hR_r]) hδ.le
  have h1 : (K0 * (4 / δ)) * (R : ℝ) ^ δ ≤ (K0 * (4 / δ)) * (R : ℝ) ^ δ * (largePart m T : ℝ) :=
    le_mul_of_one_le_right (by positivity) hL1
  have h2 : (largePart m T : ℝ) ≤ 1 * (R : ℝ) ^ δ * (largePart m T : ℝ) := by
    rw [one_mul]; exact le_mul_of_one_le_left (by positivity) hRδ1
  linarith only [hsmooth_sum, hlarge_sum, h1, h2]

/-- 보조: `k ^ k ≤ exp k * k!` (1줄 `Real.pow_div_factorial_le_exp`). -/
lemma nat_pow_self_le_exp_mul_fact (k : ℕ) :
    (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ) := by
  have h1 := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  exact (div_le_iff₀ hfac_pos).mp h1

/-- 불투명 상수 (`2 ^ 250` 전개 방지용 — `irreducible_def`로 `maxRecDepth` 완전 차단!). -/
private noncomputable irreducible_def bakerCBase (η : ℝ) : ℝ :=
  max 2 ((2 : ℝ) ^ 250 * (1 / η) * (12 / η) ^ 4 * 4 * Real.exp 2)

private lemma bakerCBase_ge_two (η : ℝ) : 2 ≤ bakerCBase η := by
  rw [bakerCBase_def]; exact le_max_left 2 _

private lemma bakerCBase_ge_rhs (η : ℝ) :
    (2 : ℝ) ^ 250 * (1 / η) * (12 / η) ^ 4 * 4 * Real.exp 2 ≤ bakerCBase η := by
  rw [bakerCBase_def]; exact le_max_right 2 _

/-- **정리 42.2 (`baker_prefactor_le_smoothPart_rpow`)**:
`T = exp(√(log R))`에서 `n = ω(m) + r` (`r ≤ 1`)에 대한 모듈 40 Baker 앞계수 전체가
`K * R ^ δ * smoothPart m T` 이하로 깔끔히 흡수된다! (`s^ℓ ≤ (2 log R)^{√(log R)} = R^{o(1)}` 핵심!) -/
theorem baker_prefactor_le_smoothPart_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (m R r : ℕ), 2 ≤ R → rad m ≤ R → r ≤ 1 →
      let n := m.primeFactors.card + r
      (2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        (∏ p ∈ m.primeFactors, Real.log (p : ℝ)) ≤
        K * (R : ℝ) ^ δ * (smoothPart m (Real.exp (Real.sqrt (Real.log (R : ℝ)))) : ℝ) := by
  let η : ℝ := min (δ / 12) (1 / 4)
  have hη_pos : 0 < η := lt_min (by linarith only [hδ]) (by norm_num)
  have hη_le_δ : 12 * η ≤ δ := by
    have := min_le_left (δ / 12) (1 / 4); linarith only [this]
  have hη_le14 : η ≤ 1 / 4 := min_le_right _ _
  have hC_ge2 : 2 ≤ bakerCBase η := bakerCBase_ge_two η
  have hC_ge1 : 1 ≤ bakerCBase η := by linarith only [hC_ge2]
  have hC_pos : 0 < bakerCBase η := by linarith only [hC_ge1]
  obtain ⟨K_fact, hK_fact1, hK_fact⟩ := const_pow_le_const_mul_factorial_rpow hC_ge1 hη_pos
  obtain ⟨K_C, hK_C1, hK_C⟩ :=
    exp_sqrt_log_mul_log_le_rpow (C := Real.log (bakerCBase η)) (δ := η) (Real.log_nonneg hC_ge1) hη_pos
  obtain ⟨K_sub, hK_sub1, hK_sub⟩ :=
    exp_sqrt_log_mul_log_le_rpow (C := 12) (δ := η) (by norm_num) hη_pos
  let K_tot : ℝ := (2 : ℝ) ^ 100 * bakerCBase η * K_fact * K_C * K_sub
  refine ⟨K_tot, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 100 := by norm_num
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ 100 * bakerCBase η := by nlinarith only [h1, hC_ge1]
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ 100 * bakerCBase η * K_fact := by nlinarith only [h2, hK_fact1]
    have h4 : (1 : ℝ) ≤ (2 : ℝ) ^ 100 * bakerCBase η * K_fact * K_C := by nlinarith only [h3, hK_C1]
    dsimp only [K_tot]; nlinarith only [h4, hK_sub1]
  intro m R r hR hle hr n
  set T : ℝ := Real.exp (Real.sqrt (Real.log (R : ℝ)))
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR_r])
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hexp05 : Real.exp (0.5 : ℝ) ≤ 2 := by
      have hsq : Real.exp (0.5 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      have he3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      nlinarith only [hsq, he3, Real.exp_pos (0.5 : ℝ)]
    have := Real.log_le_log (Real.exp_pos 0.5) hexp05
    rw [Real.log_exp] at this; linarith only [this]
  have hlogR_ge : (1 : ℝ) / 2 ≤ Real.log (R : ℝ) := le_trans hlog2_ge (Real.log_le_log (by norm_num) hR_r)
  have hsqrtR_ge : (1 : ℝ) / 2 ≤ Real.sqrt (Real.log (R : ℝ)) := by
    have h1 : ((1 : ℝ) / 2) ^ 2 ≤ Real.log (R : ℝ) := by linarith only [hlogR_ge]
    calc (1 : ℝ) / 2 = Real.sqrt (((1 : ℝ) / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (Real.log (R : ℝ)) := Real.sqrt_le_sqrt h1
  have hlog4_ge1 : 1 ≤ Real.log (4 * Real.log (R : ℝ) + 4) := by
    have h4 : Real.exp 1 ≤ 4 * Real.log (R : ℝ) + 4 := by linarith only [hlogR_pos, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
  -- Factor 1: `∏_{p ∣ m} log p ≤ (1 / η)^n * R^η`!
  have hΩ_le : (∏ p ∈ m.primeFactors, Real.log (p : ℝ)) ≤ (1 / η) ^ n * (R : ℝ) ^ η := by
    have h1 : (∏ p ∈ m.primeFactors, Real.log (p : ℝ)) ≤
        ∏ p ∈ m.primeFactors, ((1 / η) * (p : ℝ) ^ η) := by
      gcongr with p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
      have h := log_le_rpow_div_sub hη_pos hp_pos
      linarith only [h, show (p : ℝ) ^ η / η = (1 / η) * (p : ℝ) ^ η by ring]
    have hprod_rpow : ∀ s : Finset ℕ, (∏ p ∈ s, (p : ℝ) ^ η) = (∏ p ∈ s, (p : ℝ)) ^ η := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
            Real.mul_rpow (Nat.cast_nonneg a) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, hprod_rpow] at h1
    have hrad_r : (∏ p ∈ m.primeFactors, (p : ℝ)) = (rad m : ℝ) := by dsimp only [rad]; push_cast; rfl
    rw [hrad_r] at h1
    have h1η_ge1 : (1 : ℝ) ≤ 1 / η := (one_le_div hη_pos).mpr (by linarith only [hη_le14])
    have hpow_le : (1 / η) ^ m.primeFactors.card ≤ (1 / η) ^ n :=
      pow_le_pow_right₀ h1η_ge1 (Nat.le_add_right _ r)
    have hrad_le : (rad m : ℝ) ^ η ≤ (R : ℝ) ^ η :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle) hη_pos.le
    exact le_trans h1 (mul_le_mul hpow_le hrad_le (by positivity) (by positivity))
  -- Factor 2: `(log(n + 2))^(4 * n) ≤ (12 / η)^(4 * n) * (n : ℝ)^(η * n)`!
  have hlogn_le : (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤
      (12 / η) ^ (4 * n) * ((n : ℝ) ^ n) ^ η := by
    by_cases hn0 : n = 0
    · simp [hn0]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn1]
      have hbase : Real.log ((n : ℝ) + 2) ≤ (12 / η) * (n : ℝ) ^ (η / 4) := by
        have h1 := log_le_rpow_div_sub (η := η / 4) (x := (n : ℝ) + 2) (by linarith only [hη_pos]) (by linarith only [hn1])
        have h2 : ((n : ℝ) + 2) ^ (η / 4) ≤ (3 * (n : ℝ)) ^ (η / 4) :=
          Real.rpow_le_rpow (by linarith only [hn1]) (by linarith only [hn1]) (by linarith only [hη_pos])
        rw [Real.mul_rpow (by norm_num) hn_pos.le] at h2
        have h3 : (3 : ℝ) ^ (η / 4) ≤ 3 := by
          calc (3 : ℝ) ^ (η / 4) ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hη_le14])
            _ = 3 := Real.rpow_one 3
        have h4 : ((n : ℝ) + 2) ^ (η / 4) / (η / 4) ≤ (12 / η) * (n : ℝ) ^ (η / 4) := by
          have hstep : ((n : ℝ) + 2) ^ (η / 4) ≤ 3 * (n : ℝ) ^ (η / 4) := by
            have := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hn_pos.le (η / 4))
            linarith only [h2, this]
          have hdiv := div_le_div_of_nonneg_right hstep (by linarith only [hη_pos] : 0 ≤ η / 4)
          linarith only [hdiv, show 3 * (n : ℝ) ^ (η / 4) / (η / 4) = (12 / η) * (n : ℝ) ^ (η / 4) by ring]
        linarith only [h1, h4]
      have hpow := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hn1])) hbase (4 * n)
      rw [mul_pow] at hpow
      have hrpow_eq : ((n : ℝ) ^ (η / 4)) ^ (4 * n) = ((n : ℝ) ^ n) ^ η := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (η / 4)) (4 * n), ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_natCast (n : ℝ) n, ← Real.rpow_mul hn_pos.le]
        congr 1; push_cast; ring
      rwa [hrpow_eq] at hpow
  -- Split `m.primeFactors` into smooth (`s`) and large (`ℓ`)!
  set Sset := Finset.filter (fun p : ℕ => (p : ℝ) ≤ T) m.primeFactors
  set Lset := Finset.filter (fun p : ℕ => T < (p : ℝ)) m.primeFactors
  let s : ℕ := Sset.card
  let ℓ : ℕ := Lset.card
  have hsum_card : s + ℓ = m.primeFactors.card := by
    have hnot : Lset = Finset.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ T)) m.primeFactors := by
      ext p; simp only [Lset, Finset.mem_filter, not_le]
    dsimp only [s, ℓ]; rw [hnot]
    have h := Finset.sum_filter_add_sum_filter_not m.primeFactors (fun p : ℕ => (p : ℝ) ≤ T) (fun _ => (1 : ℕ))
    simpa [Sset] using h
  have hn_eq : n = s + ℓ + r := by dsimp only [n]; omega
  have hs_fact : s.factorial ≤ smoothPart m T :=
    card_fact_le_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hs_le_logR : (s : ℝ) ≤ 2 * Real.log (R : ℝ) := by
    have h1 : s ≤ m.primeFactors.card := by omega
    have h2 := card_primeFactors_le_two_log (m := m)
    have h3 := Real.log_le_log (Nat.cast_pos.mpr (rad_pos m)) (Nat.cast_le.mpr hle)
    have h1r : (s : ℝ) ≤ (m.primeFactors.card : ℝ) := by exact_mod_cast h1
    linarith only [h1r, h2, h3]
  have hℓ_le_sqrt : (ℓ : ℝ) ≤ Real.sqrt (Real.log (R : ℝ)) :=
    card_large_primeFactors_le_sqrt_log hR hle
  -- Bound `bakerCBase η ^ n ≤ bakerCBase η * K_fact * K_C * R ^ (2 * η)`!
  have hC_pow_le : (bakerCBase η) ^ n ≤ bakerCBase η * K_fact * K_C * (R : ℝ) ^ (2 * η) := by
    rw [hn_eq, pow_add, pow_add]
    have hCr : (bakerCBase η) ^ r ≤ bakerCBase η := by
      calc (bakerCBase η) ^ r ≤ (bakerCBase η) ^ 1 := pow_le_pow_right₀ hC_ge1 hr
        _ = bakerCBase η := pow_one _
    have hCs : (bakerCBase η) ^ s ≤ K_fact * (R : ℝ) ^ η := by
      have h1 := hK_fact s
      have h2 : (s.factorial : ℝ) ^ η ≤ (R : ℝ) ^ η := by
        refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hη_pos.le
        exact_mod_cast le_trans hs_fact (le_trans (smoothPart_le_rad m T) hle)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hCℓ : (bakerCBase η) ^ ℓ ≤ K_C * (R : ℝ) ^ η := by
      have h1 : (bakerCBase η) ^ ℓ = Real.exp ((ℓ : ℝ) * Real.log (bakerCBase η)) := by
        rw [← Real.exp_log (pow_pos hC_pos ℓ), Real.log_pow]
      rw [h1]
      have h2 : (ℓ : ℝ) * Real.log (bakerCBase η) ≤ Real.log (bakerCBase η) * Real.sqrt (Real.log (R : ℝ)) *
          Real.log (4 * Real.log (R : ℝ) + 4) := by
        have hlogC_nn : 0 ≤ Real.log (bakerCBase η) := Real.log_nonneg hC_ge1
        have ha : (ℓ : ℝ) * Real.log (bakerCBase η) ≤ Real.log (bakerCBase η) * Real.sqrt (Real.log (R : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hℓ_le_sqrt hlogC_nn; linarith only [this]
        exact le_trans ha (le_mul_of_one_le_right (by positivity) hlog4_ge1)
      exact le_trans (Real.exp_le_exp.mpr h2) (hK_C (R : ℝ) hR_r)
    have hmul := mul_le_mul (mul_le_mul hCs hCℓ (by positivity) (by positivity)) hCr (by positivity) (by positivity)
    have hadd : (R : ℝ) ^ η * (R : ℝ) ^ η = (R : ℝ) ^ (2 * η) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    calc (bakerCBase η) ^ s * (bakerCBase η) ^ ℓ * (bakerCBase η) ^ r
        ≤ K_fact * (R : ℝ) ^ η * (K_C * (R : ℝ) ^ η) * bakerCBase η := hmul
      _ = bakerCBase η * K_fact * K_C * ((R : ℝ) ^ η * (R : ℝ) ^ η) := by ring
      _ = bakerCBase η * K_fact * K_C * (R : ℝ) ^ (2 * η) := by rw [hadd]
  -- Core breakthrough: bound `(n : ℝ) ^ n * ((n : ℝ) ^ n) ^ η ≤ 4^n * (Real.exp 2)^n * K_sub * R^(2 * η) * smoothPart m T`!
  have hnn_le : (n : ℝ) ^ n * ((n : ℝ) ^ n) ^ η ≤
      (4 * Real.exp 2) ^ n * K_sub * (R : ℝ) ^ (2 * η) * (smoothPart m T : ℝ) := by
    by_cases hsl : s ≤ ℓ + 1
    · -- Small-smooth case: `n ≤ 2 * (ℓ + 1) ≤ 6 * √(log R)`, completely `R^{o(1)}`!
      by_cases hn0 : n = 0
      · simp only [hn0, CharP.cast_eq_zero, pow_zero, Real.one_rpow, mul_one]
        have h1 : (1 : ℝ) ≤ (R : ℝ) ^ (2 * η) := Real.one_le_rpow (by linarith only [hR_r]) (by positivity)
        have h2 : (1 : ℝ) ≤ (smoothPart m T : ℝ) := by exact_mod_cast smoothPart_pos m T
        have h3 : (1 : ℝ) ≤ K_sub * (R : ℝ) ^ (2 * η) := by nlinarith only [hK_sub1, h1]
        nlinarith only [h3, h2]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_le_sqrt : (n : ℝ) ≤ 6 * Real.sqrt (Real.log (R : ℝ)) := by
          have h1 : n ≤ 2 * ℓ + 2 := by omega
          have h1r : (n : ℝ) ≤ 2 * (ℓ : ℝ) + 2 := by exact_mod_cast h1
          linarith only [h1r, hℓ_le_sqrt, hsqrtR_ge]
        have hn_le_arg : (n : ℝ) ≤ 4 * Real.log (R : ℝ) + 4 := by
          have h1 : n ≤ 2 * ℓ + 2 := by omega
          have h1r : (n : ℝ) ≤ 2 * (ℓ : ℝ) + 2 := by exact_mod_cast h1
          have hsq_le : 2 * Real.sqrt (Real.log (R : ℝ)) ≤ Real.log (R : ℝ) + 1 := by
            have h := sq_nonneg (Real.sqrt (Real.log (R : ℝ)) - 1)
            rw [sub_sq, Real.sq_sqrt hlogR_pos.le] at h
            linarith only [h]
          linarith only [h1r, hℓ_le_sqrt, hsq_le, hlogR_pos]
        have hpow_exp : (n : ℝ) ^ n * ((n : ℝ) ^ n) ^ η ≤
            Real.exp (12 * Real.sqrt (Real.log (R : ℝ)) * Real.log (4 * Real.log (R : ℝ) + 4)) := by
          have heq : (n : ℝ) ^ n * ((n : ℝ) ^ n) ^ η =
              Real.exp ((1 + η) * (n : ℝ) * Real.log (n : ℝ)) := by
            rw [← Real.exp_log (mul_pos (pow_pos hn_pos n) (Real.rpow_pos_of_pos (pow_pos hn_pos n) η)),
                Real.log_mul (pow_pos hn_pos n).ne' (Real.rpow_pos_of_pos (pow_pos hn_pos n) η).ne',
                Real.log_rpow (pow_pos hn_pos n), Real.log_pow]
            congr 1; ring
          rw [heq]
          refine Real.exp_le_exp.mpr ?_
          have hlogn : Real.log (n : ℝ) ≤ Real.log (4 * Real.log (R : ℝ) + 4) :=
            Real.log_le_log hn_pos hn_le_arg
          have h1ηn : (1 + η) * (n : ℝ) ≤ 12 * Real.sqrt (Real.log (R : ℝ)) := by
            have : 1 + η ≤ 2 := by linarith only [hη_le14]
            have h1 : (1 + η) * (n : ℝ) ≤ 2 * (n : ℝ) := mul_le_mul_of_nonneg_right this hn_pos.le
            linarith only [h1, hn_le_sqrt]
          have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
          exact mul_le_mul h1ηn hlogn hlogn_nn (by positivity)
        have h1 := le_trans hpow_exp (hK_sub (R : ℝ) hR_r)
        have hRη : (R : ℝ) ^ η ≤ (R : ℝ) ^ (2 * η) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hη_pos])
        have h4e : (1 : ℝ) ≤ (4 * Real.exp 2) ^ n := one_le_pow₀ (by have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2); linarith only [this])
        have hSm1 : (1 : ℝ) ≤ (smoothPart m T : ℝ) := by exact_mod_cast smoothPart_pos m T
        have hstep1 : K_sub * (R : ℝ) ^ η ≤ K_sub * (R : ℝ) ^ (2 * η) :=
          mul_le_mul_of_nonneg_left hRη (by positivity)
        have hstep2 : K_sub * (R : ℝ) ^ (2 * η) ≤ (4 * Real.exp 2) ^ n * (K_sub * (R : ℝ) ^ (2 * η)) :=
          le_mul_of_one_le_left (by positivity) h4e
        have hstep3 : (4 * Real.exp 2) ^ n * K_sub * (R : ℝ) ^ (2 * η) ≤
            (4 * Real.exp 2) ^ n * K_sub * (R : ℝ) ^ (2 * η) * (smoothPart m T : ℝ) :=
          le_mul_of_one_le_right (by positivity) hSm1
        linarith only [h1, hstep1, hstep2, hstep3]
    · -- Smooth-dominated case `ℓ + 1 < s`: `n ≤ 2 * s`, split into `s^s`, `s^{η s}`, and `s^{(1+η)(ℓ+1)}`!
      push Not at hsl
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
      have hn_le_2s : (n : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * s)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow_2s : (n : ℝ) ^ n * ((n : ℝ) ^ n) ^ η ≤
          (4 : ℝ) ^ n * ((s : ℝ) ^ s * ((s : ℝ) ^ s) ^ η * (s : ℝ) ^ (2 * (ℓ + 1))) := by
        have h1 : (n : ℝ) ^ n ≤ (2 * (s : ℝ)) ^ n := pow_le_pow_left₀ hn_pos.le hn_le_2s n
        have h2 : ((n : ℝ) ^ n) ^ η ≤ ((2 * (s : ℝ)) ^ n) ^ η :=
          Real.rpow_le_rpow (by positivity) h1 hη_pos.le
        have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
        rw [mul_pow, Real.mul_rpow (by positivity) (by positivity)] at h3
        have h2pow : (2 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ η ≤ (4 : ℝ) ^ n := by
          have hle1 : ((2 : ℝ) ^ n) ^ η ≤ (2 : ℝ) ^ n := by
            calc ((2 : ℝ) ^ n) ^ η ≤ ((2 : ℝ) ^ n) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith only [hη_le14])
              _ = (2 : ℝ) ^ n := Real.rpow_one _
          have hmul := mul_le_mul_of_nonneg_left hle1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
          have h4eq : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
          linarith only [hmul, h4eq]
        have hspow : (s : ℝ) ^ n * ((s : ℝ) ^ n) ^ η ≤
            (s : ℝ) ^ s * ((s : ℝ) ^ s) ^ η * (s : ℝ) ^ (2 * (ℓ + 1)) := by
          have hn_le_sp : n ≤ s + (ℓ + 1) := by omega
          have ha : (s : ℝ) ^ n ≤ (s : ℝ) ^ (s + (ℓ + 1)) := pow_le_pow_right₀ hs1 hn_le_sp
          have hb : ((s : ℝ) ^ n) ^ η ≤ ((s : ℝ) ^ (s + (ℓ + 1))) ^ η :=
            Real.rpow_le_rpow (by positivity) ha hη_pos.le
          have hmul := mul_le_mul ha hb (by positivity) (by positivity)
          rw [show (s : ℝ) ^ (s + (ℓ + 1)) = (s : ℝ) ^ s * (s : ℝ) ^ (ℓ + 1) from pow_add _ _ _,
              Real.mul_rpow (by positivity) (by positivity)] at hmul
          have hc : ((s : ℝ) ^ (ℓ + 1)) ^ η ≤ (s : ℝ) ^ (ℓ + 1) := by
            calc ((s : ℝ) ^ (ℓ + 1)) ^ η ≤ ((s : ℝ) ^ (ℓ + 1)) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hs1) (by linarith only [hη_le14])
              _ = (s : ℝ) ^ (ℓ + 1) := Real.rpow_one _
          have hd : (s : ℝ) ^ (ℓ + 1) * ((s : ℝ) ^ (ℓ + 1)) ^ η ≤ (s : ℝ) ^ (2 * (ℓ + 1)) := by
            have := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ (s : ℝ) ^ (ℓ + 1))
            have heq : (s : ℝ) ^ (ℓ + 1) * (s : ℝ) ^ (ℓ + 1) = (s : ℝ) ^ (2 * (ℓ + 1)) := by
              rw [← pow_add]; congr 1; ring
            linarith only [this, heq]
          calc (s : ℝ) ^ n * ((s : ℝ) ^ n) ^ η
              ≤ (s : ℝ) ^ s * (s : ℝ) ^ (ℓ + 1) * (((s : ℝ) ^ s) ^ η * ((s : ℝ) ^ (ℓ + 1)) ^ η) := hmul
            _ = (s : ℝ) ^ s * ((s : ℝ) ^ s) ^ η * ((s : ℝ) ^ (ℓ + 1) * ((s : ℝ) ^ (ℓ + 1)) ^ η) := by ring
            _ ≤ (s : ℝ) ^ s * ((s : ℝ) ^ s) ^ η * (s : ℝ) ^ (2 * (ℓ + 1)) :=
                mul_le_mul_of_nonneg_left hd (by positivity)
        calc (n : ℝ) ^ n * ((n : ℝ) ^ n) ^ η
            ≤ (2 : ℝ) ^ n * (s : ℝ) ^ n * (((2 : ℝ) ^ n) ^ η * ((s : ℝ) ^ n) ^ η) := h3
          _ = ((2 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ η) * ((s : ℝ) ^ n * ((s : ℝ) ^ n) ^ η) := by ring
          _ ≤ (4 : ℝ) ^ n * ((s : ℝ) ^ s * ((s : ℝ) ^ s) ^ η * (s : ℝ) ^ (2 * (ℓ + 1))) :=
              mul_le_mul h2pow hspow (by positivity) (by positivity)
      -- Now bound `s^s ≤ exp s * smoothPart`, `(s^s)^η ≤ exp s * R^η`, and `s^{2(ℓ+1)} ≤ K_sub * R^η`!
      have hss : (s : ℝ) ^ s ≤ Real.exp (s : ℝ) * (smoothPart m T : ℝ) :=
        le_trans (nat_pow_self_le_exp_mul_fact s)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hs_fact) (Real.exp_pos _).le)
      have hss_η : ((s : ℝ) ^ s) ^ η ≤ Real.exp (s : ℝ) * (R : ℝ) ^ η := by
        have h1 : ((s : ℝ) ^ s) ^ η ≤ (Real.exp (s : ℝ) * (smoothPart m T : ℝ)) ^ η :=
          Real.rpow_le_rpow (by positivity) hss hη_pos.le
        rw [Real.mul_rpow (Real.exp_pos _).le (Nat.cast_nonneg _)] at h1
        have he : (Real.exp (s : ℝ)) ^ η ≤ Real.exp (s : ℝ) := by
          calc (Real.exp (s : ℝ)) ^ η ≤ (Real.exp (s : ℝ)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (Nat.cast_nonneg s)) (by linarith only [hη_le14])
            _ = Real.exp (s : ℝ) := Real.rpow_one _
        have hsm : (smoothPart m T : ℝ) ^ η ≤ (R : ℝ) ^ η :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast le_trans (smoothPart_le_rad m T) hle) hη_pos.le
        exact le_trans h1 (mul_le_mul he hsm (by positivity) (Real.exp_pos _).le)
      have hs_ell : (s : ℝ) ^ (2 * (ℓ + 1)) ≤ K_sub * (R : ℝ) ^ η := by
        have h1 : (s : ℝ) ^ (2 * (ℓ + 1)) = Real.exp (((2 * (ℓ + 1) : ℕ) : ℝ) * Real.log (s : ℝ)) := by
          rw [← Real.exp_log (pow_pos hs_pos _), Real.log_pow]
        rw [h1]
        have hexp_le : ((2 * (ℓ + 1) : ℕ) : ℝ) * Real.log (s : ℝ) ≤
            12 * Real.sqrt (Real.log (R : ℝ)) * Real.log (4 * Real.log (R : ℝ) + 4) := by
          have ha : ((2 * (ℓ + 1) : ℕ) : ℝ) ≤ 12 * Real.sqrt (Real.log (R : ℝ)) := by
            push_cast; linarith only [hℓ_le_sqrt, hsqrtR_ge]
          have hb : Real.log (s : ℝ) ≤ Real.log (4 * Real.log (R : ℝ) + 4) :=
            Real.log_le_log hs_pos (by linarith only [hs_le_logR, hlogR_pos])
          exact mul_le_mul ha hb (Real.log_nonneg hs1) (by positivity)
        exact le_trans (Real.exp_le_exp.mpr hexp_le) (hK_sub (R : ℝ) hR_r)
      have hexp2s : Real.exp (s : ℝ) * Real.exp (s : ℝ) ≤ (Real.exp 2) ^ n := by
        rw [← Real.exp_add, ← Real.exp_natCast_mul]
        refine Real.exp_le_exp.mpr ?_
        have hsn : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : s ≤ n)
        linarith only [hsn]
      have hadd : (R : ℝ) ^ η * (R : ℝ) ^ η = (R : ℝ) ^ (2 * η) := by
        rw [← Real.rpow_add hR_pos]; congr 1; ring
      have hmid : (s : ℝ) ^ s * ((s : ℝ) ^ s) ^ η * (s : ℝ) ^ (2 * (ℓ + 1)) ≤
          (Real.exp 2) ^ n * K_sub * (R : ℝ) ^ (2 * η) * (smoothPart m T : ℝ) := by
        have hm1 := mul_le_mul hss hss_η (by positivity) (by positivity)
        have hm2 := mul_le_mul hm1 hs_ell (by positivity) (by positivity)
        have hm3 := mul_le_mul_of_nonneg_right hexp2s (by positivity : 0 ≤ K_sub * (R : ℝ) ^ (2 * η) * (smoothPart m T : ℝ))
        calc (s : ℝ) ^ s * ((s : ℝ) ^ s) ^ η * (s : ℝ) ^ (2 * (ℓ + 1))
            ≤ Real.exp (s : ℝ) * (smoothPart m T : ℝ) * (Real.exp (s : ℝ) * (R : ℝ) ^ η) * (K_sub * (R : ℝ) ^ η) := hm2
          _ = (Real.exp (s : ℝ) * Real.exp (s : ℝ)) * (K_sub * ((R : ℝ) ^ η * (R : ℝ) ^ η) * (smoothPart m T : ℝ)) := by ring
          _ = (Real.exp (s : ℝ) * Real.exp (s : ℝ)) * (K_sub * (R : ℝ) ^ (2 * η) * (smoothPart m T : ℝ)) := by rw [hadd]
          _ ≤ (Real.exp 2) ^ n * (K_sub * (R : ℝ) ^ (2 * η) * (smoothPart m T : ℝ)) := hm3
          _ = (Real.exp 2) ^ n * K_sub * (R : ℝ) ^ (2 * η) * (smoothPart m T : ℝ) := by ring
      calc (n : ℝ) ^ n * ((n : ℝ) ^ n) ^ η
          ≤ (4 : ℝ) ^ n * ((s : ℝ) ^ s * ((s : ℝ) ^ s) ^ η * (s : ℝ) ^ (2 * (ℓ + 1))) := hpow_2s
        _ ≤ (4 : ℝ) ^ n * ((Real.exp 2) ^ n * K_sub * (R : ℝ) ^ (2 * η) * (smoothPart m T : ℝ)) :=
            mul_le_mul_of_nonneg_left hmid (by positivity)
        _ = (4 * Real.exp 2) ^ n * K_sub * (R : ℝ) ^ (2 * η) * (smoothPart m T : ℝ) := by rw [mul_pow]; ring
  -- Combine ALL factors!
  have hCbase_comb : (2 : ℝ) ^ (250 * n) * (12 / η) ^ (4 * n) * (1 / η) ^ n * (4 * Real.exp 2) ^ n ≤ (bakerCBase η) ^ n := by
    have hpow_rew : (2 : ℝ) ^ (250 * n) * (12 / η) ^ (4 * n) * (1 / η) ^ n * (4 * Real.exp 2) ^ n =
        ((2 : ℝ) ^ 250 * (1 / η) * (12 / η) ^ 4 * 4 * Real.exp 2) ^ n := by
      conv_rhs => rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      conv_lhs => rw [mul_pow]
      ring
    rw [hpow_rew]
    exact pow_le_pow_left₀ (by positivity) (bakerCBase_ge_rhs η) n
  have hR_5η : (R : ℝ) ^ η * (R : ℝ) ^ (2 * η) * (R : ℝ) ^ (2 * η) ≤ (R : ℝ) ^ δ := by
    rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hη_le_δ, hη_pos])
  calc (2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        (∏ p ∈ m.primeFactors, Real.log (p : ℝ))
      = (2 : ℝ) ^ 100 * (2 : ℝ) ^ (250 * n) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
          (∏ p ∈ m.primeFactors, Real.log (p : ℝ)) := by rw [pow_add]; ring
    _ ≤ (2 : ℝ) ^ 100 * (2 : ℝ) ^ (250 * n) * (n : ℝ) ^ n *
          ((12 / η) ^ (4 * n) * ((n : ℝ) ^ n) ^ η) * ((1 / η) ^ n * (R : ℝ) ^ η) := by
          have hm1 := mul_le_mul_of_nonneg_left hlogn_le (by positivity : 0 ≤ (2 : ℝ) ^ 100 * (2 : ℝ) ^ (250 * n) * (n : ℝ) ^ n)
          exact mul_le_mul hm1 hΩ_le (Finset.prod_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)) (by positivity)
    _ = (2 : ℝ) ^ 100 * (2 : ℝ) ^ (250 * n) * (12 / η) ^ (4 * n) * (1 / η) ^ n *
          ((n : ℝ) ^ n * ((n : ℝ) ^ n) ^ η) * (R : ℝ) ^ η := by ring
    _ ≤ (2 : ℝ) ^ 100 * (2 : ℝ) ^ (250 * n) * (12 / η) ^ (4 * n) * (1 / η) ^ n *
          ((4 * Real.exp 2) ^ n * K_sub * (R : ℝ) ^ (2 * η) * (smoothPart m T : ℝ)) * (R : ℝ) ^ η := by
          have hm1 := mul_le_mul_of_nonneg_left hnn_le (by positivity : 0 ≤ (2 : ℝ) ^ 100 * (2 : ℝ) ^ (250 * n) * (12 / η) ^ (4 * n) * (1 / η) ^ n)
          exact mul_le_mul_of_nonneg_right hm1 (by positivity)
    _ = (2 : ℝ) ^ 100 * ((2 : ℝ) ^ (250 * n) * (12 / η) ^ (4 * n) * (1 / η) ^ n * (4 * Real.exp 2) ^ n) *
          K_sub * (R : ℝ) ^ η * (R : ℝ) ^ (2 * η) * (smoothPart m T : ℝ) := by ring
    _ ≤ (2 : ℝ) ^ 100 * (bakerCBase η) ^ n * K_sub * (R : ℝ) ^ η * (R : ℝ) ^ (2 * η) * (smoothPart m T : ℝ) := by
          gcongr
    _ ≤ (2 : ℝ) ^ 100 * (bakerCBase η * K_fact * K_C * (R : ℝ) ^ (2 * η)) *
          K_sub * (R : ℝ) ^ η * (R : ℝ) ^ (2 * η) * (smoothPart m T : ℝ) := by
          gcongr
    _ = K_tot * ((R : ℝ) ^ η * (R : ℝ) ^ (2 * η) * (R : ℝ) ^ (2 * η)) * (smoothPart m T : ℝ) := by
          dsimp only [K_tot]; ring
    _ ≤ K_tot * (R : ℝ) ^ δ * (smoothPart m T : ℝ) := by
          have hm1 := mul_le_mul_of_nonneg_left hR_5η (by positivity : 0 ≤ K_tot)
          exact mul_le_mul_of_nonneg_right hm1 (Nat.cast_nonneg _)

end SmoothLargeSplit

/-! ## Section 2: 순수 소인수 및 단일 합성기저 `p`-진 Baker 포장 정리 -/

section SublinearBakerWrappers

/-- 보조: `log m = ∑ p ∈ m.primeFactors, m.factorization p * log p` (`1 ≤ m`). -/
lemma log_eq_sum_factorization_mul_log {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m : ℝ) = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self (show m ≠ 0 by omega)
  have hprod_r : (∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.factorization p)) = (m : ℝ) := by
    exact_mod_cast hprod
  rw [← hprod_r, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) (m.factorization p)
  · intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)

/-- 보조: `m ≥ 1`의 소인수 지수 `m.factorization p ≤ 2 * log m`! -/
lemma factorization_le_two_log {m p : ℕ} (hm : 1 ≤ m) :
    (m.factorization p : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  by_cases hp : p ∈ m.primeFactors
  · have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpow_le : 2 ^ m.factorization p ≤ m := by
      have h1 : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
      have h2 : p ^ m.factorization p ≤ m := Nat.le_of_dvd (by omega) h1
      exact le_trans (Nat.pow_le_pow_left hp2 _) h2
    have hpow_r : (2 : ℝ) ^ m.factorization p ≤ (m : ℝ) := by exact_mod_cast hpow_le
    have hlog := Real.log_le_log (by positivity) hpow_r
    rw [Real.log_pow] at hlog
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have hexp05 : Real.exp (0.5 : ℝ) ≤ 2 := by
        have hsq : Real.exp (0.5 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        have he3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
        nlinarith only [hsq, he3, Real.exp_pos (0.5 : ℝ)]
      have := Real.log_le_log (Real.exp_pos 0.5) hexp05
      rw [Real.log_exp] at this; linarith only [this]
    have hnn : (0 : ℝ) ≤ (m.factorization p : ℝ) := Nat.cast_nonneg _
    nlinarith only [hlog, hlog2, hnn]
  · have h0 : m.factorization p = 0 := by
      by_contra hne
      have hmem : p ∈ m.factorization.support := Finsupp.mem_support_iff.mpr hne
      rw [Nat.support_factorization] at hmem
      exact hp hmem
    rw [h0, Nat.cast_zero]
    have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    linarith only [this]

/-- 보조: `x.primeFactors ⊆ S`이고 `1 ≤ x`이면 `∏ p ∈ S, p ^ (x.factorization p) = x`. -/
lemma prod_pow_factorization_of_subset {x : ℕ} (hx : 1 ≤ x) {S : Finset ℕ}
    (hsub : x.primeFactors ⊆ S) :
    ∏ p ∈ S, p ^ (x.factorization p) = x := by
  rw [← Finset.prod_subset hsub]
  · exact Nat.prod_factorization_pow_eq_self (show x ≠ 0 by omega)
  · intro p _ hp
    have h0 : x.factorization p = 0 := by
      by_contra hne
      have hmem : p ∈ x.factorization.support := Finsupp.mem_support_iff.mpr hne
      rw [Nat.support_factorization] at hmem
      exact hp hmem
    rw [h0, pow_zero]

/-- 보조: `W = log(p * Ω * B + 2) + n + 2 ≤ C * (log(R * (log M_bd + 2) + 2) + log R)` 정리용 상계! -/
lemma baker_W_cube_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (R : ℕ) (M_bd : ℝ) (p : ℕ) (Ω : ℝ) (B n : ℕ),
      2 ≤ R → 2 ≤ M_bd → p ≤ R → 0 < Ω → Ω ≤ (R : ℝ) * M_bd →
      (B : ℝ) ≤ 4 * M_bd → (n : ℝ) ≤ 2 * Real.log (R : ℝ) + 1 →
      (Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 ≤
        K * (R : ℝ) ^ δ * (Real.log (M_bd + 2)) ^ 3 := by
  let η : ℝ := δ / 3
  have hη : 0 < η := by dsimp only [η]; linarith only [hδ]
  let K_R : ℝ := 10 / η + 10
  refine ⟨K_R ^ 3, one_le_pow₀ (by
    dsimp only [K_R]
    have hpos : 0 < 10 / η := by positivity
    linarith only [hpos]), ?_⟩
  intro R M_bd p Ω B n hR hM hpR hΩ_pos hΩ_le hB_le hn_le
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR_r])
  have hlogM_ge1 : 1 ≤ Real.log (M_bd + 2) := by
    have h4 : Real.exp 1 ≤ M_bd + 2 := by linarith only [hM, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
  have harg : (p : ℝ) * Ω * (B : ℝ) + 2 ≤ 8 * (R : ℝ) ^ 2 * (M_bd + 2) ^ 2 := by
    have hp_r : (p : ℝ) ≤ (R : ℝ) := by exact_mod_cast hpR
    have h1 : (p : ℝ) * Ω ≤ (R : ℝ) * ((R : ℝ) * M_bd) :=
      mul_le_mul hp_r hΩ_le hΩ_pos.le (Nat.cast_nonneg R)
    have h2 : (p : ℝ) * Ω * (B : ℝ) ≤ (R : ℝ) ^ 2 * M_bd * (4 * M_bd) := by
      have hm := mul_le_mul h1 hB_le (Nat.cast_nonneg B) (by positivity)
      linarith only [hm, show (R : ℝ) * ((R : ℝ) * M_bd) * (4 * M_bd) = (R : ℝ) ^ 2 * M_bd * (4 * M_bd) by ring]
    have hM2 : M_bd ^ 2 ≤ (M_bd + 2) ^ 2 := by nlinarith only [hM]
    have hR2 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith only [hR_r]
    have hRM : (2 : ℝ) ≤ 4 * (R : ℝ) ^ 2 * (M_bd + 2) ^ 2 := by
      have : (4 : ℝ) ≤ (M_bd + 2) ^ 2 := by nlinarith only [hM]
      nlinarith only [hR2, this]
    nlinarith only [h2, hM2, hR2, hRM]
  have hlog_arg : Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) ≤ 3 + 2 * Real.log (R : ℝ) + 2 * Real.log (M_bd + 2) := by
    have h1 := Real.log_le_log (by
      have hnn : (0 : ℝ) ≤ (p : ℝ) * Ω * (B : ℝ) := by positivity
      linarith only [hnn]) harg
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_pow] at h1
    have hlog8 : Real.log (8 : ℝ) ≤ 3 := by
      have : (8 : ℝ) ≤ Real.exp 3 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
        simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
      have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
    push_cast at h1; linarith only [h1, hlog8]
  have hW_lin : Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2 ≤
      K_R * (R : ℝ) ^ η * Real.log (M_bd + 2) := by
    have hlogR_rpow : Real.log (R : ℝ) ≤ (1 / η) * (R : ℝ) ^ η := by
      have := log_le_rpow_div_sub hη hR_pos
      linarith only [this, show (R : ℝ) ^ η / η = (1 / η) * (R : ℝ) ^ η by ring]
    have hRη1 : (1 : ℝ) ≤ (R : ℝ) ^ η := Real.one_le_rpow (by linarith only [hR_r]) hη.le
    have h1 : Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2 ≤
        (6 + 4 * Real.log (R : ℝ) + 2 * Real.log (M_bd + 2)) := by
      linarith only [hlog_arg, hn_le]
    have h2 : 6 + 4 * Real.log (R : ℝ) + 2 * Real.log (M_bd + 2) ≤
        (8 + 4 / η) * (R : ℝ) ^ η * Real.log (M_bd + 2) := by
      have ha : 6 ≤ 6 * (R : ℝ) ^ η * Real.log (M_bd + 2) := by nlinarith only [hRη1, hlogM_ge1]
      have hb : 4 * Real.log (R : ℝ) ≤ (4 / η) * (R : ℝ) ^ η * Real.log (M_bd + 2) := by
        have h1' : 4 * Real.log (R : ℝ) ≤ (4 / η) * (R : ℝ) ^ η := by
          linarith only [hlogR_rpow, show 4 * ((1 / η) * (R : ℝ) ^ η) = (4 / η) * (R : ℝ) ^ η by ring]
        exact le_trans h1' (le_mul_of_one_le_right (by positivity) hlogM_ge1)
      have hc : 2 * Real.log (M_bd + 2) ≤ 2 * (R : ℝ) ^ η * Real.log (M_bd + 2) := by
        nlinarith only [hRη1, hlogM_ge1]
      linarith only [ha, hb, hc]
    have h3 : 8 + 4 / η ≤ K_R := by
      dsimp only [K_R]
      have hdiv : 4 / η ≤ 10 / η := div_le_div_of_nonneg_right (by norm_num) hη.le
      linarith only [hdiv]
    have h4 : (8 + 4 / η) * (R : ℝ) ^ η * Real.log (M_bd + 2) ≤ K_R * (R : ℝ) ^ η * Real.log (M_bd + 2) := by
      have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (R : ℝ) ^ η * Real.log (M_bd + 2))
      linarith only [this]
    linarith only [h1, h2, h4]
  have hW_nn : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2 := by
    have h1 : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) := by
      refine Real.log_nonneg ?_
      have hnn : (0 : ℝ) ≤ (p : ℝ) * Ω * (B : ℝ) := by positivity
      linarith only [hnn]
    have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith only [h1, h2]
  have hcube := pow_le_pow_left₀ hW_nn hW_lin 3
  rw [mul_pow, mul_pow] at hcube
  have hR_cube : ((R : ℝ) ^ η) ^ 3 = (R : ℝ) ^ δ := by
    rw [← Real.rpow_natCast ((R : ℝ) ^ η) 3, ← Real.rpow_mul hR_pos.le]
    congr 1; dsimp only [η]; push_cast; ring
  rwa [hR_cube] at hcube

/-- **정리 42.3 (`log_bound_pure_primes`)**:
서로소 `x, y, z ≥ 1`이 `(x : ℤ) + (y : ℤ) = (z : ℤ)` 또는 `(x : ℤ) - (y : ℤ) = (z : ℤ)` 또는 `(y : ℤ) - (x : ℤ) = (z : ℤ)`를 만족할 때:
$$\log z \le K_\delta \cdot R^\delta \cdot \operatorname{smoothPart}(x y, T) \cdot \operatorname{largePart}(z, T) \cdot (\log(\max(2, \log M) + 2))^3.$$ -/
theorem log_bound_pure_primes {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (x y z R M : ℕ),
      1 ≤ x → 1 ≤ y → 1 ≤ z → 2 ≤ R → 2 ≤ M →
      x.Coprime y → x.Coprime z → y.Coprime z →
      rad (x * y) ≤ R → rad z ≤ R → x ≤ M → y ≤ M →
      ((x : ℤ) + (y : ℤ) = (z : ℤ) ∨ (x : ℤ) - (y : ℤ) = (z : ℤ) ∨ (y : ℤ) - (x : ℤ) = (z : ℤ)) →
      let T := Real.exp (Real.sqrt (Real.log (R : ℝ)))
      Real.log (z : ℝ) ≤
        K * (R : ℝ) ^ δ * (smoothPart (x * y) T : ℝ) * (largePart z T : ℝ) *
          (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3 := by
  obtain ⟨K_sum, hK_sum1, hK_sum⟩ := sum_prime_le_largePart_rpow (δ := δ / 3) (by linarith only [hδ])
  obtain ⟨K_pre, hK_pre1, hK_pre⟩ := baker_prefactor_le_smoothPart_rpow (δ := δ / 3) (by linarith only [hδ])
  obtain ⟨K_W, hK_W1, hK_W⟩ := baker_W_cube_le (δ := δ / 3) (by linarith only [hδ])
  refine ⟨K_sum * K_pre * K_W + 1, by
    have : 0 < K_sum * K_pre * K_W := by positivity
    linarith only [this], ?_⟩
  intro x y z R M hx hy hz hR hM hcop_xy hcop_xz hcop_yz hrad_xy hrad_z hxM hyM hrel T
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  have hM_bd : 2 ≤ max 2 (Real.log (M : ℝ)) := le_max_left 2 _
  have hlogM_ge1 : 1 ≤ Real.log (max 2 (Real.log (M : ℝ)) + 2) := by
    have h4 : Real.exp 1 ≤ max 2 (Real.log (M : ℝ)) + 2 := by linarith only [hM_bd, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
  set S := (x * y).primeFactors
  let n : ℕ := S.card
  by_cases hn0 : n = 0
  · -- `x * y = 1 ⇒ x = 1, y = 1 ⇒ z ≤ 2 ⇒ log z ≤ 1`!
    have hxy1 : x * y = 1 := by
      by_contra hne
      have hpos : 1 ≤ x * y := Nat.mul_pos hx hy
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : x * y ≠ 1)
      have hmem : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by positivity⟩
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    have hx1 : x = 1 := by nlinarith only [hx, hy, hxy1]
    have hy1 : y = 1 := by nlinarith only [hx, hy, hxy1]
    have hz2 : z ≤ 2 := by omega
    have hlogz : Real.log (z : ℝ) ≤ 1 := by
      have hz_r : (z : ℝ) ≤ Real.exp 1 := by
        have : (z : ℝ) ≤ 2 := by exact_mod_cast hz2
        linarith only [this, Real.add_one_le_exp (1 : ℝ)]
      have := Real.log_le_log (by exact_mod_cast hz) hz_r
      rwa [Real.log_exp] at this
    have hR1 : (1 : ℝ) ≤ (R : ℝ) ^ δ := Real.one_le_rpow (by linarith only [hR_r]) hδ.le
    have hS1 : (1 : ℝ) ≤ (smoothPart (x * y) T : ℝ) := by exact_mod_cast smoothPart_pos (x * y) T
    have hL1 : (1 : ℝ) ≤ (largePart z T : ℝ) := by exact_mod_cast largePart_pos z T
    have hW1 : (1 : ℝ) ≤ (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3 := one_le_pow₀ hlogM_ge1
    have hK1 : (1 : ℝ) ≤ K_sum * K_pre * K_W + 1 := by
      have : 0 < K_sum * K_pre * K_W := by positivity
      linarith only [this]
    have hRHS_ge1 : 1 ≤ (K_sum * K_pre * K_W + 1) * (R : ℝ) ^ δ *
        (smoothPart (x * y) T : ℝ) * (largePart z T : ℝ) *
        (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3 := by
      have h1 : 1 ≤ (K_sum * K_pre * K_W + 1) * (R : ℝ) ^ δ := by nlinarith only [hK1, hR1]
      have h2 : 1 ≤ (K_sum * K_pre * K_W + 1) * (R : ℝ) ^ δ * (smoothPart (x * y) T : ℝ) := by nlinarith only [h1, hS1]
      have h3 : 1 ≤ (K_sum * K_pre * K_W + 1) * (R : ℝ) ^ δ * (smoothPart (x * y) T : ℝ) * (largePart z T : ℝ) := by nlinarith only [h2, hL1]
      nlinarith only [h3, hW1]
    linarith only [hlogz, hRHS_ge1]
  · -- `1 ≤ n`: enumerate `S = (x * y).primeFactors` and apply `sharpened_padic_n_log_baker` / `_sum` for each `p ∈ z.primeFactors`!
    have hn1 : 1 ≤ n := by omega
    let e : Fin n ≃ {p // p ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let q : Fin n → ℕ := fun i => (e i).val
    have hq_prime : ∀ i, (q i).Prime := fun i => Nat.prime_of_mem_primeFactors (e i).property
    have hq2 : ∀ i, 2 ≤ q i := fun i => (hq_prime i).two_le
    have hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j) := fun i j hij => by
      have hne : q i ≠ q j := fun heq => hij (e.injective (Subtype.ext heq))
      exact (Nat.coprime_primes (hq_prime i) (hq_prime j)).mpr hne
    let u : Fin n → ℕ := fun i => x.factorization (q i)
    let v : Fin n → ℕ := fun i => y.factorization (q i)
    have hprod_u : ∏ i : Fin n, q i ^ u i = x := by
      have hsub : x.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_right x y) (by positivity)
      calc ∏ i : Fin n, q i ^ u i = ∏ p : {p // p ∈ S}, p.val ^ (x.factorization p.val) :=
            Fintype.prod_equiv e _ _ fun _ => rfl
        _ = ∏ p ∈ S, p ^ (x.factorization p) := Finset.prod_coe_sort S (fun p => p ^ (x.factorization p))
        _ = x := prod_pow_factorization_of_subset hx hsub
    have hprod_v : ∏ i : Fin n, q i ^ v i = y := by
      have hsub : y.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_left y x) (by positivity)
      calc ∏ i : Fin n, q i ^ v i = ∏ p : {p // p ∈ S}, p.val ^ (y.factorization p.val) :=
            Fintype.prod_equiv e _ _ fun _ => rfl
        _ = ∏ p ∈ S, p ^ (y.factorization p) := Finset.prod_coe_sort S (fun p => p ^ (y.factorization p))
        _ = y := prod_pow_factorization_of_subset hy hsub
    let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
    have hΩ_eq : Ω = ∏ p ∈ S, Real.log (p : ℝ) := by
      dsimp only [Ω]
      calc ∏ i : Fin n, Real.log ((e i).val : ℝ) = ∏ p : {p // p ∈ S}, Real.log (p.val : ℝ) :=
            Fintype.prod_equiv e _ _ fun _ => rfl
        _ = ∏ p ∈ S, Real.log (p : ℝ) := Finset.prod_coe_sort S (fun p => Real.log (p : ℝ))
    have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ => Real.log_pos (by exact_mod_cast (hq_prime i).one_lt)
    have hΩ_le : Ω ≤ (R : ℝ) * max 2 (Real.log (M : ℝ)) := by
      rw [hΩ_eq]
      have h1 : ∏ p ∈ S, Real.log (p : ℝ) ≤ (rad (x * y) : ℝ) := by
        dsimp only [rad]; push_cast
        gcongr with p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
        linarith only [Real.log_le_sub_one_of_pos hp_pos]
      have h2 : (rad (x * y) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrad_xy
      nlinarith only [h1, h2, hM_bd, hR_pos]
    let B : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
    have hB_le : (B : ℝ) ≤ 4 * max 2 (Real.log (M : ℝ)) := by
      have hsup : ∀ i : Fin n, (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ 4 * max 2 (Real.log (M : ℝ)) := fun i => by
        have hu := factorization_le_two_log (m := x) (p := q i) hx
        have hv := factorization_le_two_log (m := y) (p := q i) hy
        have hx_log : Real.log (x : ℝ) ≤ Real.log (M : ℝ) :=
          Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hxM)
        have hy_log : Real.log (y : ℝ) ≤ Real.log (M : ℝ) :=
          Real.log_le_log (by exact_mod_cast hy) (by exact_mod_cast hyM)
        have habs : (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ (u i : ℝ) + (v i : ℝ) := by
          have : ((u i : ℤ) - (v i : ℤ)).natAbs ≤ u i + v i := by omega
          exact_mod_cast this
        have hM_le : Real.log (M : ℝ) ≤ max 2 (Real.log (M : ℝ)) := le_max_right 2 _
        linarith only [habs, hu, hv, hx_log, hy_log, hM_le]
      have hB_nat : (B : ℝ) ≤ max 1 (4 * max 2 (Real.log (M : ℝ))) := by
        dsimp only [B]
        rw [Nat.cast_max, Nat.cast_one]
        refine max_le (le_max_left 1 _) (le_trans ?_ (le_max_right 1 _))
        have hle_sup : (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs) ≤
            ⌊4 * max 2 (Real.log (M : ℝ))⌋₊ := by
          refine Finset.sup_le fun i _ => Nat.le_floor (hsup i)
        exact le_trans (by exact_mod_cast hle_sup) (Nat.floor_le (by positivity))
      have h1 : (1 : ℝ) ≤ 4 * max 2 (Real.log (M : ℝ)) := by linarith only [hM_bd]
      rw [max_eq_right h1] at hB_nat; exact hB_nat
    have hn_le : (n : ℝ) ≤ 2 * Real.log (R : ℝ) + 1 := by
      have h1 := card_primeFactors_le_two_log (m := x * y)
      have h2 := Real.log_le_log (Nat.cast_pos.mpr (rad_pos (x * y))) (Nat.cast_le.mpr hrad_xy)
      dsimp only [n, S]; linarith only [h1, h2]
    -- Apply Baker at each `p ∈ z.primeFactors`!
    have hterm_bd : ∀ p ∈ z.primeFactors,
        (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
          ((2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) *
            (K_W * (R : ℝ) ^ (δ / 3) * (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3) * (p : ℝ) := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdvd_z : p ∣ z := Nat.dvd_of_mem_primeFactors hp
      have hp_le_R : p ≤ R := by
        have h1 : p ∣ rad z := Finset.dvd_prod_of_mem id hp
        exact le_trans (Nat.le_of_dvd (rad_pos z) h1) hrad_z
      have hq_p : ∀ i : Fin n, ¬ p ∣ q i := fun i hdiv => by
        have hqi_dvd : q i ∣ x * y := Nat.dvd_of_mem_primeFactors (e i).property
        have hp_xy : p ∣ x * y := dvd_trans hdiv hqi_dvd
        have hcop_zxy : z.Coprime (x * y) := hcop_xz.symm.mul_right hcop_yz.symm
        exact hp_prime.not_dvd_one (hcop_zxy.gcd_eq_one ▸ Nat.dvd_gcd hpdvd_z hp_xy)
      have hpow_z : ((p : ℤ) ^ z.factorization p) ∣ (z : ℤ) := by
        exact_mod_cast Nat.ordProj_dvd z p
      have hprod_u_z : ∏ i : Fin n, (q i : ℤ) ^ u i = (x : ℤ) := by exact_mod_cast hprod_u
      have hprod_v_z : ∏ i : Fin n, (q i : ℤ) ^ v i = (y : ℤ) := by exact_mod_cast hprod_v
      have hbaker : (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
          (2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
            (p : ℝ) * Ω * (Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 := by
        rcases hrel with hadd | hsub1 | hsub2
        · have hdvd_sum : ((p : ℤ) ^ z.factorization p) ∣
              (∏ i : Fin n, (q i : ℤ) ^ u i + ∏ i : Fin n, (q i : ℤ) ^ v i) := by
            rw [hprod_u_z, hprod_v_z, hadd]; exact hpow_z
          exact sharpened_padic_n_log_baker_sum hn1 hp_prime hq2 hq_cop hq_p hdvd_sum
        · have huv : u ≠ v := by
            intro heq; have : x = y := by rw [← hprod_u, ← hprod_v, heq]
            omega
          have hdvd_sub : ((p : ℤ) ^ z.factorization p) ∣
              (∏ i : Fin n, (q i : ℤ) ^ u i - ∏ i : Fin n, (q i : ℤ) ^ v i) := by
            rw [hprod_u_z, hprod_v_z, hsub1]; exact hpow_z
          have h1 := sharpened_padic_n_log_baker hn1 hp_prime hq2 hq_cop hq_p huv hdvd_sub
          have h2pow : (2 : ℝ) ^ (250 * n + 90) ≤ (2 : ℝ) ^ (250 * n + 100) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hW_nn : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2 := by
            have h1' : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) := by
              refine Real.log_nonneg ?_
              have hnn : (0 : ℝ) ≤ (p : ℝ) * Ω * (B : ℝ) := by positivity
              linarith only [hnn]
            have h2' : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            linarith only [h1', h2']
          have hLn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
          exact le_trans h1 (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2pow (by positivity)) (pow_nonneg hLn_nn _))
              (Nat.cast_nonneg p)) hΩ_pos.le) (pow_nonneg hW_nn 3))
        · have huv : u ≠ v := by
            intro heq; have : x = y := by rw [← hprod_u, ← hprod_v, heq]
            omega
          have hdvd_sub : ((p : ℤ) ^ z.factorization p) ∣
              (∏ i : Fin n, (q i : ℤ) ^ u i - ∏ i : Fin n, (q i : ℤ) ^ v i) := by
            rw [hprod_u_z, hprod_v_z, show (x : ℤ) - (y : ℤ) = -((y : ℤ) - (x : ℤ)) by ring, hsub2]
            exact dvd_neg.mpr hpow_z
          have h1 := sharpened_padic_n_log_baker hn1 hp_prime hq2 hq_cop hq_p huv hdvd_sub
          have h2pow : (2 : ℝ) ^ (250 * n + 90) ≤ (2 : ℝ) ^ (250 * n + 100) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hW_nn : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2 := by
            have h1' : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) := by
              refine Real.log_nonneg ?_
              have hnn : (0 : ℝ) ≤ (p : ℝ) * Ω * (B : ℝ) := by positivity
              linarith only [hnn]
            have h2' : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            linarith only [h1', h2']
          have hLn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
          exact le_trans h1 (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2pow (by positivity)) (pow_nonneg hLn_nn _))
              (Nat.cast_nonneg p)) hΩ_pos.le) (pow_nonneg hW_nn 3))
      have hW_bd := hK_W R (max 2 (Real.log (M : ℝ))) p Ω B n hR hM_bd hp_le_R hΩ_pos hΩ_le hB_le hn_le
      have hLn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hpre_nn : 0 ≤ (2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω := by
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (pow_nonneg hLn_nn _)) (Nat.cast_nonneg p)) hΩ_pos.le
      calc (z.factorization p : ℝ) * Real.log (p : ℝ)
          ≤ (2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
              (p : ℝ) * Ω * (K_W * (R : ℝ) ^ (δ / 3) * (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3) :=
            le_trans hbaker (mul_le_mul_of_nonneg_left hW_bd hpre_nn)
        _ = ((2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) *
              (K_W * (R : ℝ) ^ (δ / 3) * (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3) * (p : ℝ) := by ring
    -- Sum over `p ∈ z.primeFactors`!
    rw [log_eq_sum_factorization_mul_log hz]
    have hsum1 := Finset.sum_le_sum hterm_bd
    rw [← Finset.mul_sum] at hsum1
    have hpre_bd := hK_pre (x * y) R 0 hR hrad_xy (by norm_num)
    simp only [Nat.add_zero] at hpre_bd
    rw [← hΩ_eq] at hpre_bd
    have hsum_p_bd := hK_sum z R hR hrad_z
    have hR3 : (R : ℝ) ^ (δ / 3) * (R : ℝ) ^ (δ / 3) * (R : ℝ) ^ (δ / 3) = (R : ℝ) ^ δ := by
      rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; ring
    have hmul_all :
        ((2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) *
          (K_W * (R : ℝ) ^ (δ / 3) * (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3) *
          (∑ p ∈ z.primeFactors, (p : ℝ)) ≤
        (K_sum * K_pre * K_W) * (R : ℝ) ^ δ * (smoothPart (x * y) T : ℝ) * (largePart z T : ℝ) *
          (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_right hpre_bd
        (by positivity : 0 ≤ K_W * (R : ℝ) ^ (δ / 3) * (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3)
      have h2 := mul_le_mul h1 hsum_p_bd
        (Finset.sum_nonneg fun p _ => Nat.cast_nonneg p) (by positivity)
      calc _ ≤ (K_pre * (R : ℝ) ^ (δ / 3) * (smoothPart (x * y) T : ℝ)) *
              (K_W * (R : ℝ) ^ (δ / 3) * (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3) *
              (K_sum * (R : ℝ) ^ (δ / 3) * (largePart z T : ℝ)) := h2
        _ = (K_sum * K_pre * K_W) * ((R : ℝ) ^ (δ / 3) * (R : ℝ) ^ (δ / 3) * (R : ℝ) ^ (δ / 3)) *
              (smoothPart (x * y) T : ℝ) * (largePart z T : ℝ) *
              (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3 := by ring
        _ = _ := by rw [hR3]
    have hadd1 : (K_sum * K_pre * K_W) * (R : ℝ) ^ δ * (smoothPart (x * y) T : ℝ) * (largePart z T : ℝ) *
          (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3 ≤
        (K_sum * K_pre * K_W + 1) * (R : ℝ) ^ δ * (smoothPart (x * y) T : ℝ) * (largePart z T : ℝ) *
          (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3 := by
      have hnn : 0 ≤ (R : ℝ) ^ δ * (smoothPart (x * y) T : ℝ) * (largePart z T : ℝ) *
          (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3 := by positivity
      linarith only [hnn]
    exact le_trans hsum1 (le_trans hmul_all hadd1)

/-- **정리 42.4 (`log_bound_composite_base`)**:
단일 합성 기저 `a ≥ 2` + `y`의 소인수들로 `z`의 로그를 상계한다 (`(Z_1)`, `(Z_2)` 용)!
$$\log z \le K_\delta \cdot R^\delta \cdot (\log a) \cdot \operatorname{smoothPart}(y, T) \cdot \operatorname{largePart}(z, T) \cdot (\log(\max(2, \log M) + 2))^3.$$ -/
theorem log_bound_composite_base {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (a y z R M : ℕ),
      2 ≤ a → 1 ≤ y → 1 ≤ z → 2 ≤ R → 2 ≤ M →
      a.Coprime y → a.Coprime z → y.Coprime z →
      rad y ≤ R → rad z ≤ R → a ≤ M → y ≤ M →
      ((a : ℤ) + (y : ℤ) = (z : ℤ) ∨ (y : ℤ) - (a : ℤ) = (z : ℤ)) →
      let T := Real.exp (Real.sqrt (Real.log (R : ℝ)))
      Real.log (z : ℝ) ≤
        K * (R : ℝ) ^ δ * Real.log (a : ℝ) * (smoothPart y T : ℝ) * (largePart z T : ℝ) *
          (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3 := by
  obtain ⟨K_sum, hK_sum1, hK_sum⟩ := sum_prime_le_largePart_rpow (δ := δ / 3) (by linarith only [hδ])
  obtain ⟨K_pre, hK_pre1, hK_pre⟩ := baker_prefactor_le_smoothPart_rpow (δ := δ / 3) (by linarith only [hδ])
  obtain ⟨K_W, hK_W1, hK_W⟩ := baker_W_cube_le (δ := δ / 3) (by linarith only [hδ])
  refine ⟨K_sum * K_pre * K_W, by
    have h1 : 1 ≤ K_sum * K_pre := by nlinarith only [hK_sum1, hK_pre1]
    nlinarith only [h1, hK_W1], ?_⟩
  intro a y z R M ha hy hz hR hM hcop_ay hcop_az hcop_yz hrad_y hrad_z haM hyM hrel T
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  have hM_bd : 2 ≤ max 2 (Real.log (M : ℝ)) := le_max_left 2 _
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  set S := y.primeFactors
  let m : ℕ := S.card
  let n : ℕ := m + 1
  have hn1 : 1 ≤ n := by omega
  let e : Fin m ≃ {p // p ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let q : Fin (m + 1) → ℕ := Fin.cons a (fun i => (e i).val)
  have hq2 : ∀ k : Fin (m + 1), 2 ≤ q k := fun k => by
    refine Fin.cases ha (fun i => (Nat.prime_of_mem_primeFactors (e i).property).two_le) k
  have hq_cop : ∀ i j : Fin (m + 1), i ≠ j → (q i).Coprime (q j) := by
    intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro j
      refine Fin.cases (fun h => absurd rfl h) (fun j' _ => ?_) j
      exact hcop_ay.coprime_dvd_right (Nat.dvd_of_mem_primeFactors (e j').property)
    · intro j
      refine Fin.cases (fun _ => ?_) (fun j' hne => ?_) j
      · exact (hcop_ay.coprime_dvd_right (Nat.dvd_of_mem_primeFactors (e i').property)).symm
      · have hne' : i' ≠ j' := fun h => hne (congrArg Fin.succ h)
        have hval_ne : (e i').val ≠ (e j').val := fun h => hne' (e.injective (Subtype.ext h))
        exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (e i').property)
          (Nat.prime_of_mem_primeFactors (e j').property)).mpr hval_ne
  let u : Fin (m + 1) → ℕ := Fin.cons 1 (fun _ => 0)
  let v : Fin (m + 1) → ℕ := Fin.cons 0 (fun i => y.factorization (e i).val)
  have huv : u ≠ v := fun h => by
    have h0 := congrFun h 0; simp [u, v] at h0
  have hprod_u : ∏ k : Fin (m + 1), q k ^ u k = a := by
    rw [Fin.prod_univ_succ]; simp [q, u]
  have hprod_v : ∏ k : Fin (m + 1), q k ^ v k = y := by
    rw [Fin.prod_univ_succ]; simp only [q, v, Fin.cons_zero, pow_zero, one_mul, Fin.cons_succ]
    calc ∏ i : Fin m, (e i).val ^ y.factorization (e i).val
        = ∏ p : {p // p ∈ S}, p.val ^ y.factorization p.val := Fintype.prod_equiv e _ _ fun _ => rfl
      _ = ∏ p ∈ S, p ^ y.factorization p := Finset.prod_coe_sort S (fun p => p ^ y.factorization p)
      _ = y := prod_pow_factorization_of_subset hy (Subset.refl _)
  let Ω : ℝ := ∏ k : Fin (m + 1), Real.log (q k : ℝ)
  have hΩ_eq : Ω = Real.log (a : ℝ) * ∏ p ∈ S, Real.log (p : ℝ) := by
    dsimp only [Ω]
    rw [Fin.prod_univ_succ]; simp only [q, Fin.cons_zero, Fin.cons_succ]
    congr 1
    calc ∏ i : Fin m, Real.log ((e i).val : ℝ) = ∏ p : {p // p ∈ S}, Real.log (p.val : ℝ) :=
          Fintype.prod_equiv e _ _ fun _ => rfl
      _ = ∏ p ∈ S, Real.log (p : ℝ) := Finset.prod_coe_sort S (fun p => Real.log (p : ℝ))
  have hΩ_pos : 0 < Ω := by
    rw [hΩ_eq]
    exact mul_pos hloga_pos (Finset.prod_pos fun p hp => Real.log_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt))
  have hΩ_le : Ω ≤ (R : ℝ) * max 2 (Real.log (M : ℝ)) := by
    rw [hΩ_eq]
    have h1 : ∏ p ∈ S, Real.log (p : ℝ) ≤ (rad y : ℝ) := by
      dsimp only [rad]; push_cast
      gcongr with p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
      linarith only [Real.log_le_sub_one_of_pos hp_pos]
    have h2 : (rad y : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrad_y
    have h3 : Real.log (a : ℝ) ≤ max 2 (Real.log (M : ℝ)) :=
      le_trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast haM)) (le_max_right 2 _)
    have hprod_nn : 0 ≤ ∏ p ∈ S, Real.log (p : ℝ) :=
      Finset.prod_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    have hm := mul_le_mul h3 (le_trans h1 h2) hprod_nn (by linarith only [hM_bd])
    linarith only [hm]
  let B : ℕ := max 1 (Finset.univ.sup fun k : Fin (m + 1) => ((u k : ℤ) - (v k : ℤ)).natAbs)
  have hB_le : (B : ℝ) ≤ 4 * max 2 (Real.log (M : ℝ)) := by
    have hsup : ∀ k : Fin (m + 1), (((u k : ℤ) - (v k : ℤ)).natAbs : ℝ) ≤ 4 * max 2 (Real.log (M : ℝ)) := fun k => by
      refine Fin.cases ?_ (fun i => ?_) k
      · simp only [u, v, Fin.cons_zero]; norm_num; linarith only [hM_bd]
      · simp only [u, v, Fin.cons_succ, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
        have hv := factorization_le_two_log (m := y) (p := (e i).val) hy
        have hy_log : Real.log (y : ℝ) ≤ Real.log (M : ℝ) :=
          Real.log_le_log (by exact_mod_cast hy) (by exact_mod_cast hyM)
        have hM_le : Real.log (M : ℝ) ≤ max 2 (Real.log (M : ℝ)) := le_max_right 2 _
        linarith only [hv, hy_log, hM_le, hM_bd]
    have hB_nat : (B : ℝ) ≤ max 1 (4 * max 2 (Real.log (M : ℝ))) := by
      dsimp only [B]; rw [Nat.cast_max, Nat.cast_one]
      refine max_le (le_max_left 1 _) (le_trans ?_ (le_max_right 1 _))
      have hle_sup : (Finset.univ.sup fun k : Fin (m + 1) => ((u k : ℤ) - (v k : ℤ)).natAbs) ≤
          ⌊4 * max 2 (Real.log (M : ℝ))⌋₊ := Finset.sup_le fun k _ => Nat.le_floor (hsup k)
      exact le_trans (by exact_mod_cast hle_sup) (Nat.floor_le (by positivity))
    have h1 : (1 : ℝ) ≤ 4 * max 2 (Real.log (M : ℝ)) := by linarith only [hM_bd]
    rw [max_eq_right h1] at hB_nat; exact hB_nat
  have hn_le : (n : ℝ) ≤ 2 * Real.log (R : ℝ) + 1 := by
    have h1 := card_primeFactors_le_two_log (m := y)
    have h2 := Real.log_le_log (Nat.cast_pos.mpr (rad_pos y)) (Nat.cast_le.mpr hrad_y)
    dsimp only [n, m, S]; push_cast; linarith only [h1, h2]
  have hterm_bd : ∀ p ∈ z.primeFactors,
      (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
        ((2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) *
          (K_W * (R : ℝ) ^ (δ / 3) * (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3) * (p : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd_z : p ∣ z := Nat.dvd_of_mem_primeFactors hp
    have hp_le_R : p ≤ R := by
      have h1 : p ∣ rad z := Finset.dvd_prod_of_mem id hp
      exact le_trans (Nat.le_of_dvd (rad_pos z) h1) hrad_z
    have hq_p : ∀ k : Fin (m + 1), ¬ p ∣ q k := fun k hdiv => by
      refine Fin.cases (fun hd => hp_prime.not_dvd_one (hcop_az.gcd_eq_one ▸ Nat.dvd_gcd hd hpdvd_z))
        (fun i hd => hp_prime.not_dvd_one (hcop_yz.gcd_eq_one ▸ Nat.dvd_gcd
          (dvd_trans hd (Nat.dvd_of_mem_primeFactors (e i).property)) hpdvd_z)) k hdiv
    have hpow_z : ((p : ℤ) ^ z.factorization p) ∣ (z : ℤ) := by exact_mod_cast Nat.ordProj_dvd z p
    have hprod_u_z : ∏ k : Fin (m + 1), (q k : ℤ) ^ u k = (a : ℤ) := by exact_mod_cast hprod_u
    have hprod_v_z : ∏ k : Fin (m + 1), (q k : ℤ) ^ v k = (y : ℤ) := by exact_mod_cast hprod_v
    have hbaker : (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
        (2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
          (p : ℝ) * Ω * (Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 := by
      rcases hrel with hadd | hsub
      · have hdvd_sum : ((p : ℤ) ^ z.factorization p) ∣
            (∏ k : Fin (m + 1), (q k : ℤ) ^ u k + ∏ k : Fin (m + 1), (q k : ℤ) ^ v k) := by
          rw [hprod_u_z, hprod_v_z, hadd]; exact hpow_z
        exact sharpened_padic_n_log_baker_sum hn1 hp_prime hq2 hq_cop hq_p hdvd_sum
      · have hdvd_sub : ((p : ℤ) ^ z.factorization p) ∣
            (∏ k : Fin (m + 1), (q k : ℤ) ^ u k - ∏ k : Fin (m + 1), (q k : ℤ) ^ v k) := by
          rw [hprod_u_z, hprod_v_z, show (a : ℤ) - (y : ℤ) = -((y : ℤ) - (a : ℤ)) by ring, hsub]
          exact dvd_neg.mpr hpow_z
        have h1 := sharpened_padic_n_log_baker hn1 hp_prime hq2 hq_cop hq_p huv hdvd_sub
        have h2pow : (2 : ℝ) ^ (250 * n + 90) ≤ (2 : ℝ) ^ (250 * n + 100) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hW_nn : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2 := by
          have h1' : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) := by
            refine Real.log_nonneg ?_
            have hnn : (0 : ℝ) ≤ (p : ℝ) * Ω * (B : ℝ) := by positivity
            linarith only [hnn]
          have h2' : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith only [h1', h2']
        have hLn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact le_trans h1 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2pow (by positivity)) (pow_nonneg hLn_nn _))
            (Nat.cast_nonneg p)) hΩ_pos.le) (pow_nonneg hW_nn 3))
    have hW_bd := hK_W R (max 2 (Real.log (M : ℝ))) p Ω B n hR hM_bd hp_le_R hΩ_pos hΩ_le hB_le hn_le
    have hLn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hpre_nn : 0 ≤ (2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (pow_nonneg hLn_nn _)) (Nat.cast_nonneg p)) hΩ_pos.le
    calc (z.factorization p : ℝ) * Real.log (p : ℝ)
        ≤ (2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
            (p : ℝ) * Ω * (K_W * (R : ℝ) ^ (δ / 3) * (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3) :=
          le_trans hbaker (mul_le_mul_of_nonneg_left hW_bd hpre_nn)
      _ = ((2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) *
            (K_W * (R : ℝ) ^ (δ / 3) * (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3) * (p : ℝ) := by ring
  rw [log_eq_sum_factorization_mul_log hz]
  have hsum1 := Finset.sum_le_sum hterm_bd
  rw [← Finset.mul_sum] at hsum1
  have hpre_bd := hK_pre y R 1 hR hrad_y le_rfl
  have hpre_bd' : (2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤
      K_pre * (R : ℝ) ^ (δ / 3) * Real.log (a : ℝ) * (smoothPart y T : ℝ) := by
    rw [hΩ_eq]
    have hm := mul_le_mul_of_nonneg_right hpre_bd hloga_pos.le
    linarith only [hm]
  have hsum_p_bd := hK_sum z R hR hrad_z
  have hR3 : (R : ℝ) ^ (δ / 3) * (R : ℝ) ^ (δ / 3) * (R : ℝ) ^ (δ / 3) = (R : ℝ) ^ δ := by
    rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; ring
  have hlogM_nn : 0 ≤ Real.log (max 2 (Real.log (M : ℝ)) + 2) :=
    Real.log_nonneg (by linarith only [hM_bd])
  have h1 := mul_le_mul_of_nonneg_right hpre_bd'
    (by positivity : 0 ≤ K_W * (R : ℝ) ^ (δ / 3) * (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3)
  have h2 := mul_le_mul h1 hsum_p_bd (Finset.sum_nonneg fun p _ => Nat.cast_nonneg p) (by positivity)
  calc ∑ p ∈ z.primeFactors, (z.factorization p : ℝ) * Real.log (p : ℝ)
      ≤ ((2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) *
          (K_W * (R : ℝ) ^ (δ / 3) * (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3) *
          ∑ p ∈ z.primeFactors, (p : ℝ) := hsum1
    _ ≤ (K_pre * (R : ℝ) ^ (δ / 3) * Real.log (a : ℝ) * (smoothPart y T : ℝ)) *
          (K_W * (R : ℝ) ^ (δ / 3) * (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3) *
          (K_sum * (R : ℝ) ^ (δ / 3) * (largePart z T : ℝ)) := h2
    _ = (K_sum * K_pre * K_W) * ((R : ℝ) ^ (δ / 3) * (R : ℝ) ^ (δ / 3) * (R : ℝ) ^ (δ / 3)) *
          Real.log (a : ℝ) * (smoothPart y T : ℝ) * (largePart z T : ℝ) *
          (Real.log (max 2 (Real.log (M : ℝ)) + 2)) ^ 3 := by ring
    _ = _ := by rw [hR3]

end SublinearBakerWrappers

/-! ## Section 3: 주 정리 — 무조건부 전역 `3/4 + ε` `abc` 및 Frey–Szpiro 상계 -/

section GlobalSublinearAbc

/-- **주 정리 42.5 (`unconditional_global_abc_exp_three_quarters`)**:
$\omega(a), \omega(b), \omega(c)$에 어떠한 제한도 없는 **모든** 서로소 양의 정수 삼중쌍 $a + b = c$에 대해:
$$\forall \varepsilon > 0,\ \exists K > 0,\quad \log c \le K \cdot \operatorname{rad}(a b c)^{\frac{3}{4} + \varepsilon}.$$
($(X)^3 (Y)^3 (Z)^2$ 순수 $p$-진 대칭 소거법으로 전역 선형 장벽 $1 + \varepsilon$ 돌파!) -/
theorem unconditional_global_abc_exp_three_quarters (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (c : ℝ) ≤ K * ((rad (a * b * c) : ℝ) ^ ((3 : ℝ) / 4 + ε)) := by
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  let δ : ℝ := ε' / 10
  have hδ : 0 < δ := by dsimp only [δ]; linarith only [hε'_pos]
  have hδ_le : δ ≤ 1 / 10 := by dsimp only [δ]; linarith only [hε'_le1]
  obtain ⟨K_p, hK_p1, hK_p⟩ := log_bound_pure_primes (δ := δ) hδ
  obtain ⟨K_c, hK_c1, hK_c⟩ := log_bound_composite_base (δ := δ) hδ
  -- Absorbing `(log (max 2 (log c) + 2)) ^ 30 ≤ K_log * (log c) ^ (30 * η)` for `log c ≥ 2`:
  let η_c : ℝ := δ / 30
  have hηc_pos : 0 < η_c := by dsimp only [η_c]; linarith only [hδ]
  let K_log : ℝ := (4 / η_c) ^ 30
  have hK_log1 : 1 ≤ K_log := one_le_pow₀ (by
    have : (1 : ℝ) ≤ 4 / η_c := (one_le_div hηc_pos).mpr (by dsimp only [η_c]; linarith only [hδ_le])
    exact this)
  let K_core : ℝ := (16 * K_p ^ 8 * K_c ^ 2 * K_log) ^ ((1 : ℝ) / (8 - δ))
  let K_tot : ℝ := max 4 (max (2 * K_p ^ 2 * K_log) K_core)
  refine ⟨K_tot, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_left 4 _), ?_⟩
  -- Prove for `a ≤ b`, then use symmetry `a + b = b + a`!
  suffices hsym : ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a ≤ b → a.Coprime b → a + b = c →
      Real.log (c : ℝ) ≤ K_tot * ((rad (a * b * c) : ℝ) ^ ((3 : ℝ) / 4 + ε')) by
    intro a b c ha hb hcop habc
    have hR_ge2 : 2 ≤ rad (a * b * c) := by
      have hc2 : 2 ≤ c := by omega
      have h2dvd : 2 ∣ a * b * c := by
        rcases Nat.even_or_odd a with ⟨ka, hka⟩ | ⟨ka, hka⟩
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨ka, by omega⟩ b) c
        · rcases Nat.even_or_odd b with ⟨kb, hkb⟩ | ⟨kb, hkb⟩
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨kb, by omega⟩ a) c
          · exact dvd_mul_of_dvd_right ⟨ka + kb + 1, by omega⟩ (a * b)
      have hmem : 2 ∈ (a * b * c).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, by positivity⟩
      have hdvd : 2 ∣ rad (a * b * c) := Finset.dvd_prod_of_mem id hmem
      exact Nat.le_of_dvd (rad_pos (a * b * c)) hdvd
    have hR1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) := by exact_mod_cast (by omega : 1 ≤ rad (a * b * c))
    have hexp_le : (rad (a * b * c) : ℝ) ^ ((3 : ℝ) / 4 + ε') ≤ (rad (a * b * c) : ℝ) ^ ((3 : ℝ) / 4 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by linarith only [hε'_le])
    have hK_pos : 0 ≤ K_tot := le_trans (by norm_num) (le_max_left 4 _)
    by_cases hab : a ≤ b
    · exact le_trans (hsym a b c ha hb hab hcop habc) (mul_le_mul_of_nonneg_left hexp_le hK_pos)
    · have hba : b ≤ a := by omega
      have h1 := hsym b a c hb ha hba hcop.symm (by omega)
      have heq : b * a * c = a * b * c := by ring
      rw [heq] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hexp_le hK_pos)
  intro a b c ha hb hab hcop habc
  have hc2 : 2 ≤ c := by omega
  set R : ℕ := rad (a * b * c)
  have hR_ge2 : 2 ≤ R := by
    have h2dvd : 2 ∣ a * b * c := by
      rcases Nat.even_or_odd a with ⟨ka, hka⟩ | ⟨ka, hka⟩
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨ka, by omega⟩ b) c
      · rcases Nat.even_or_odd b with ⟨kb, hkb⟩ | ⟨kb, hkb⟩
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨kb, by omega⟩ a) c
        · exact dvd_mul_of_dvd_right ⟨ka + kb + 1, by omega⟩ (a * b)
    have hmem : 2 ∈ (a * b * c).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, by positivity⟩
    exact Nat.le_of_dvd (rad_pos (a * b * c)) (Finset.dvd_prod_of_mem id hmem)
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  -- If `log c ≤ 2`, trivial since `K_tot ≥ 4` and `R^(3/4 + ε') ≥ 1`!
  by_cases hlogc_small : Real.log (c : ℝ) ≤ 2
  · have hR1 : (1 : ℝ) ≤ (R : ℝ) ^ ((3 : ℝ) / 4 + ε') := Real.one_le_rpow (by linarith only [hR_r]) (by positivity)
    have hK4 : 4 ≤ K_tot := le_max_left 4 _
    nlinarith only [hlogc_small, hR1, hK4]
  push Not at hlogc_small
  have hlogc_pos : 0 < Real.log (c : ℝ) := by linarith only [hlogc_small]
  -- Pairwise coprimality of `a, b, c` and `rad` factorization!
  have hcop_ac : a.Coprime c := by
    rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by
    rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hab_ge1 : 1 ≤ a * b := Nat.mul_pos ha hb
  have hac_ge1 : 1 ≤ a * c := Nat.mul_pos ha (by omega)
  have hbc_ge1 : 1 ≤ b * c := Nat.mul_pos hb (by omega)
  have habc_ge1 : 1 ≤ a * b * c := Nat.mul_pos hab_ge1 (by omega)
  have hrad_a : rad a ≤ R := rad_le_of_dvd ha habc_ge1 (dvd_mul_of_dvd_left (dvd_mul_right a b) c)
  have hrad_b : rad b ≤ R := rad_le_of_dvd hb habc_ge1 (dvd_mul_of_dvd_left (dvd_mul_left b a) c)
  have hrad_c : rad c ≤ R := rad_le_of_dvd (by omega) habc_ge1 (dvd_mul_left c (a * b))
  have hrad_ab : rad (a * b) ≤ R := rad_le_of_dvd hab_ge1 habc_ge1 (dvd_mul_right (a * b) c)
  have hrad_ac : rad (a * c) ≤ R := by
    have hd : a * c ∣ a * b * c := ⟨b, by ring⟩
    exact rad_le_of_dvd hac_ge1 habc_ge1 hd
  have hrad_bc : rad (b * c) ≤ R := by
    have hd : b * c ∣ a * b * c := ⟨a, by ring⟩
    exact rad_le_of_dvd hbc_ge1 habc_ge1 hd
  set T : ℝ := Real.exp (Real.sqrt (Real.log (R : ℝ)))
  set Sa : ℝ := (smoothPart a T : ℝ)
  set La : ℝ := (largePart a T : ℝ)
  set Sb : ℝ := (smoothPart b T : ℝ)
  set Lb : ℝ := (largePart b T : ℝ)
  set Sc : ℝ := (smoothPart c T : ℝ)
  set Lc : ℝ := (largePart c T : ℝ)
  have hSa_ge1 : 1 ≤ Sa := by dsimp only [Sa]; exact_mod_cast smoothPart_pos a T
  have hLa_ge1 : 1 ≤ La := by dsimp only [La]; exact_mod_cast largePart_pos a T
  have hSb_ge1 : 1 ≤ Sb := by dsimp only [Sb]; exact_mod_cast smoothPart_pos b T
  have hLb_ge1 : 1 ≤ Lb := by dsimp only [Lb]; exact_mod_cast largePart_pos b T
  have hSc_ge1 : 1 ≤ Sc := by dsimp only [Sc]; exact_mod_cast smoothPart_pos c T
  have hLc_ge1 : 1 ≤ Lc := by dsimp only [Lc]; exact_mod_cast largePart_pos c T
  have hR_prod : Sa * La * Sb * Lb * Sc * Lc = (R : ℝ) := by
    have hnat : smoothPart a T * largePart a T * (smoothPart b T * largePart b T) *
        (smoothPart c T * largePart c T) = R := by
      rw [smoothPart_mul_largePart, smoothPart_mul_largePart, smoothPart_mul_largePart]
      dsimp only [R]
      rw [rad_mul_of_coprime (hcop_ac.mul_left hcop_bc), rad_mul_of_coprime hcop]
    have hr : ((smoothPart a T * largePart a T * (smoothPart b T * largePart b T) *
        (smoothPart c T * largePart c T) : ℕ) : ℝ) = (R : ℝ) := by exact_mod_cast hnat
    push_cast at hr; dsimp only [Sa, La, Sb, Lb, Sc, Lc]; linarith only [hr]
  -- Since `a ≤ b` and `a + b = c`, `c ≤ 2 * b`, hence `log c ≤ 2 * log b` (since `log c > 2 > 2 * log 2`)!
  have hlogc_le_2logb : Real.log (c : ℝ) ≤ 2 * Real.log (b : ℝ) := by
    have hc2b : (c : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (by omega : c ≤ 2 * b)
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < c)) hc2b
    rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega : b ≠ 0))] at h1
    have hlog2_lt1 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
    linarith only [h1, hlog2_lt1, hlogc_small]
  set M_log : ℝ := (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3
  have hM_log_ge1 : 1 ≤ M_log := by
    refine one_le_pow₀ ?_
    have h4 : Real.exp 1 ≤ max 2 (Real.log (c : ℝ)) + 2 := by
      linarith only [le_max_left 2 (Real.log (c : ℝ)), Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
  -- Absorb `M_log ^ 10 ≤ K_log * (log c) ^ δ`!
  have hMlog10 : M_log ^ 10 ≤ K_log * (Real.log (c : ℝ)) ^ δ := by
    have hmax_eq : max 2 (Real.log (c : ℝ)) = Real.log (c : ℝ) := max_eq_right hlogc_small.le
    have hbase : Real.log (max 2 (Real.log (c : ℝ)) + 2) ≤ (4 / η_c) * (Real.log (c : ℝ)) ^ η_c := by
      rw [hmax_eq]
      have h1 := log_le_rpow_div_sub hηc_pos (by linarith only [hlogc_pos] : 0 < Real.log (c : ℝ) + 2)
      have h2 : (Real.log (c : ℝ) + 2) ^ η_c ≤ (2 * Real.log (c : ℝ)) ^ η_c :=
        Real.rpow_le_rpow (by linarith only [hlogc_pos]) (by linarith only [hlogc_small]) hηc_pos.le
      rw [Real.mul_rpow (by norm_num) hlogc_pos.le] at h2
      have h2η : (2 : ℝ) ^ η_c ≤ 2 := by
        calc (2 : ℝ) ^ η_c ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [η_c]; linarith only [hδ_le])
          _ = 2 := Real.rpow_one 2
      have hstep : (Real.log (c : ℝ) + 2) ^ η_c ≤ 2 * (Real.log (c : ℝ)) ^ η_c := by
        have := mul_le_mul_of_nonneg_right h2η (Real.rpow_nonneg hlogc_pos.le η_c)
        linarith only [h2, this]
      have hdiv := div_le_div_of_nonneg_right hstep hηc_pos.le
      have h4 : 2 * (Real.log (c : ℝ)) ^ η_c / η_c ≤ (4 / η_c) * (Real.log (c : ℝ)) ^ η_c := by
        have : 0 ≤ (Real.log (c : ℝ)) ^ η_c / η_c := by positivity
        linarith only [this, show 2 * (Real.log (c : ℝ)) ^ η_c / η_c = 2 * ((Real.log (c : ℝ)) ^ η_c / η_c) by ring,
          show (4 / η_c) * (Real.log (c : ℝ)) ^ η_c = 4 * ((Real.log (c : ℝ)) ^ η_c / η_c) by ring]
      linarith only [h1, hdiv, h4]
    have hpow := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [le_max_left 2 (Real.log (c : ℝ))])) hbase 30
    rw [mul_pow] at hpow
    have h30 : ((Real.log (c : ℝ)) ^ η_c) ^ 30 = (Real.log (c : ℝ)) ^ δ := by
      rw [← Real.rpow_natCast ((Real.log (c : ℝ)) ^ η_c) 30, ← Real.rpow_mul hlogc_pos.le]
      congr 1; dsimp only [η_c]; push_cast; ring
    have hM30 : M_log ^ 10 = (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 30 := by
      dsimp only [M_log]; rw [← pow_mul]
    rw [hM30]; rw [h30] at hpow; exact hpow
  -- Bounds (X) and (Y) apply in ALL cases!
  have hX : Real.log (c : ℝ) ≤ K_p * (R : ℝ) ^ δ * Sa * Sb * Lc * M_log := by
    have h1 := hK_p a b c R c ha hb (by omega) hR_ge2 hc2 hcop hcop_ac hcop_bc hrad_ab hrad_c
      (by omega) (by omega) (Or.inl (by exact_mod_cast habc))
    dsimp only at h1
    rw [smoothPart_mul_of_coprime ha hb hcop] at h1
    push_cast at h1; dsimp only [Sa, Sb, Lc, M_log, T]; linarith only [h1]
  have hY : Real.log (c : ℝ) ≤ 2 * K_p * (R : ℝ) ^ δ * Sa * Sc * Lb * M_log := by
    have h1 := hK_p a c b R c ha (by omega) hb hR_ge2 hc2 hcop_ac hcop hcop_bc.symm hrad_ac hrad_b
      (by omega) le_rfl (Or.inr (Or.inr (by omega)))
    dsimp only at h1
    rw [smoothPart_mul_of_coprime ha (by omega) hcop_ac] at h1
    push_cast at h1; dsimp only [Sa, Sc, Lb, M_log, T]; linarith only [h1, hlogc_le_2logb]
  by_cases ha1 : a = 1
  · -- Case `a = 1`: `Sa = La = 1`, so `(X) * (Y)` immediately gives `log c ≤ K * R^(1/2 + ε')`!
    have hSa1 : Sa = 1 := by simp [Sa, ha1, smoothPart, Nat.primeFactors_one]
    have hLa1 : La = 1 := by simp [La, ha1, largePart, Nat.primeFactors_one]
    have hXY : (Real.log (c : ℝ)) ^ 2 ≤ 2 * K_p ^ 2 * (R : ℝ) ^ (1 + 2 * δ) * M_log ^ 2 := by
      have hm := mul_le_mul hX hY hlogc_pos.le (by positivity)
      rw [hSa1] at hm
      have hSbLbScLc : Sb * Lb * Sc * Lc = (R : ℝ) := by
        rw [hSa1, hLa1, one_mul, one_mul] at hR_prod; exact hR_prod
      have hR_exp : (R : ℝ) ^ δ * (R : ℝ) ^ δ * (R : ℝ) = (R : ℝ) ^ (1 + 2 * δ) := by
        have h1 : (R : ℝ) ^ δ * (R : ℝ) ^ δ * (R : ℝ) = (R : ℝ) ^ δ * (R : ℝ) ^ δ * (R : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        rw [h1, ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; ring
      calc (Real.log (c : ℝ)) ^ 2 = Real.log (c : ℝ) * Real.log (c : ℝ) := sq _
        _ ≤ (K_p * (R : ℝ) ^ δ * 1 * Sb * Lc * M_log) * (2 * K_p * (R : ℝ) ^ δ * 1 * Sc * Lb * M_log) := hm
        _ = 2 * K_p ^ 2 * ((R : ℝ) ^ δ * (R : ℝ) ^ δ * (Sb * Lb * Sc * Lc)) * M_log ^ 2 := by ring
        _ = 2 * K_p ^ 2 * (R : ℝ) ^ (1 + 2 * δ) * M_log ^ 2 := by rw [hSbLbScLc, hR_exp]
    have hM2 : M_log ^ 2 ≤ K_log * (Real.log (c : ℝ)) ^ δ :=
      le_trans (pow_le_pow_right₀ hM_log_ge1 (by norm_num : 2 ≤ 10)) hMlog10
    have hlogc_sq : (Real.log (c : ℝ)) ^ (2 - δ) ≤ 2 * K_p ^ 2 * K_log * (R : ℝ) ^ (1 + 2 * δ) := by
      have h1 : (Real.log (c : ℝ)) ^ 2 ≤ (2 * K_p ^ 2 * K_log * (R : ℝ) ^ (1 + 2 * δ)) * (Real.log (c : ℝ)) ^ δ := by
        have hm := mul_le_mul_of_nonneg_left hM2 (by positivity : 0 ≤ 2 * K_p ^ 2 * (R : ℝ) ^ (1 + 2 * δ))
        linarith only [hXY, hm]
      have hpow_split : (Real.log (c : ℝ)) ^ (2 - δ) * (Real.log (c : ℝ)) ^ δ = (Real.log (c : ℝ)) ^ 2 := by
        rw [← Real.rpow_add hlogc_pos, sub_add_cancel, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [← hpow_split] at h1
      exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hlogc_pos δ)
    have h2δ_pos : 0 < 2 - δ := by linarith only [hδ_le]
    have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hlogc_pos.le _) hlogc_sq (by positivity : 0 ≤ 1 / (2 - δ))
    rw [← Real.rpow_mul hlogc_pos.le, mul_one_div_cancel h2δ_pos.ne', Real.rpow_one,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR_pos.le] at hroot
    have hK_le : (2 * K_p ^ 2 * K_log) ^ (1 / (2 - δ)) ≤ K_tot := by
      have hge1 : 1 ≤ 2 * K_p ^ 2 * K_log := by
        have h1 : 1 ≤ K_p ^ 2 := one_le_pow₀ hK_p1
        nlinarith only [h1, hK_log1]
      have hle1 : 1 / (2 - δ) ≤ 1 := (div_le_one h2δ_pos).mpr (by linarith only [hδ_le])
      have h1 : (2 * K_p ^ 2 * K_log) ^ (1 / (2 - δ)) ≤ 2 * K_p ^ 2 * K_log := by
        calc _ ≤ (2 * K_p ^ 2 * K_log) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 hle1
          _ = 2 * K_p ^ 2 * K_log := Real.rpow_one _
      exact le_trans h1 (le_trans (le_max_left _ _) (le_max_right 4 _))
    have hexp_le : (1 + 2 * δ) * (1 / (2 - δ)) ≤ (3 : ℝ) / 4 + ε' := by
      rw [mul_one_div, div_le_iff₀ h2δ_pos]
      dsimp only [δ]; nlinarith only [hε'_pos, hε'_le1]
    have hR_le : (R : ℝ) ^ ((1 + 2 * δ) * (1 / (2 - δ))) ≤ (R : ℝ) ^ ((3 : ℝ) / 4 + ε') :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) hexp_le
    exact le_trans hroot (mul_le_mul hK_le hR_le (by positivity) (le_trans (by norm_num) (le_max_left 4 _)))
  · -- Main case `2 ≤ a`: combine `(X)^3 * (Y)^3 * ((Z_1) * (Z_2) with (W_a)^2)`!
    have ha2 : 2 ≤ a := by omega
    have hWa : Real.log (a : ℝ) ≤ K_p * (R : ℝ) ^ δ * Sb * Sc * La * M_log := by
      have h1 := hK_p b c a R c hb (by omega) ha hR_ge2 hc2 hcop_bc hcop.symm hcop_ac.symm hrad_bc hrad_a
        (by omega) le_rfl (Or.inr (Or.inr (by omega)))
      dsimp only at h1
      rw [smoothPart_mul_of_coprime hb (by omega) hcop_bc] at h1
      push_cast at h1; dsimp only [Sb, Sc, La, M_log, T]; linarith only [h1]
    have hZ1 : Real.log (c : ℝ) ≤ K_c * (R : ℝ) ^ δ * Real.log (a : ℝ) * Sb * Lc * M_log := by
      have h1 := hK_c a b c R c ha2 hb (by omega) hR_ge2 hc2 hcop hcop_ac hcop_bc hrad_b hrad_c
        (by omega) (by omega) (Or.inl (by exact_mod_cast habc))
      dsimp only [Sb, Lc, M_log]; exact h1
    have hZ2 : Real.log (c : ℝ) ≤ 2 * K_c * (R : ℝ) ^ δ * Real.log (a : ℝ) * Sc * Lb * M_log := by
      have h1 := hK_c a c b R c ha2 (by omega) hb hR_ge2 hc2 hcop_ac hcop hcop_bc.symm hrad_c hrad_b
        (by omega) le_rfl (Or.inr (by omega))
      dsimp only [Sc, Lb, M_log]; linarith only [h1, hlogc_le_2logb]
    -- Multiply `(Z_1) * (Z_2)` and substitute `(W_a)^2`:
    have hZ_sq : (Real.log (c : ℝ)) ^ 2 ≤
        2 * K_c ^ 2 * K_p ^ 2 * (R : ℝ) ^ (4 * δ) * Sb ^ 3 * Sc ^ 3 * La ^ 2 * Lb * Lc * M_log ^ 4 := by
      have hm1 := mul_le_mul hZ1 hZ2 hlogc_pos.le (by positivity)
      have hloga_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha)
      have hWa2 := pow_le_pow_left₀ hloga_nn hWa 2
      have hR4 : (R : ℝ) ^ δ * (R : ℝ) ^ δ * ((R : ℝ) ^ δ) ^ 2 = (R : ℝ) ^ (4 * δ) := by
        rw [← Real.rpow_natCast ((R : ℝ) ^ δ) 2, ← Real.rpow_mul hR_pos.le,
            ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
        congr 1; push_cast; ring
      have hstep : (K_c * (R : ℝ) ^ δ * Real.log (a : ℝ) * Sb * Lc * M_log) *
          (2 * K_c * (R : ℝ) ^ δ * Real.log (a : ℝ) * Sc * Lb * M_log) =
          (2 * K_c ^ 2 * (R : ℝ) ^ δ * (R : ℝ) ^ δ * Sb * Sc * Lb * Lc * M_log ^ 2) * (Real.log (a : ℝ)) ^ 2 := by ring
      rw [hstep] at hm1
      have hm2 := mul_le_mul_of_nonneg_left hWa2
        (by positivity : 0 ≤ 2 * K_c ^ 2 * (R : ℝ) ^ δ * (R : ℝ) ^ δ * Sb * Sc * Lb * Lc * M_log ^ 2)
      calc (Real.log (c : ℝ)) ^ 2 = Real.log (c : ℝ) * Real.log (c : ℝ) := sq _
        _ ≤ (2 * K_c ^ 2 * (R : ℝ) ^ δ * (R : ℝ) ^ δ * Sb * Sc * Lb * Lc * M_log ^ 2) *
              (K_p * (R : ℝ) ^ δ * Sb * Sc * La * M_log) ^ 2 := le_trans hm1 hm2
        _ = 2 * K_c ^ 2 * K_p ^ 2 * ((R : ℝ) ^ δ * (R : ℝ) ^ δ * ((R : ℝ) ^ δ) ^ 2) *
              Sb ^ 3 * Sc ^ 3 * La ^ 2 * Lb * Lc * M_log ^ 4 := by ring
        _ = 2 * K_c ^ 2 * K_p ^ 2 * (R : ℝ) ^ (4 * δ) * Sb ^ 3 * Sc ^ 3 * La ^ 2 * Lb * Lc * M_log ^ 4 := by rw [hR4]
    -- Multiply `(X)^3 * (Y)^3 * (hZ_sq)`! Wait: `(X)^3 * (Y)^3 * (Z)^2` has `(log c)^8`!
    -- Notice: `(X)^3` has `K_p^3 * Sa^3 * Sb^3 * Lc^3 * M_log^3`
    --         `(Y)^3` has `8 * K_p^3 * Sa^3 * Sc^3 * Lb^3 * M_log^3`
    --         `(Z_sq)` has `2 * K_c^2 * K_p^2 * Sb^3 * Sc^3 * La^2 * Lb * Lc * M_log^4`
    -- Product: `16 * K_p^8 * K_c^2 * R^{10 δ} * Sa^6 * Sb^6 * Sc^6 * La^2 * Lb^4 * Lc^4 * M_log^{10}`!
    -- Wait: let's check `K_core`: we wrote `4 * K_p^6 * K_c^4` above, let's match `16 * K_p^8 * K_c^2` cleanly!
    have hX3 := pow_le_pow_left₀ hlogc_pos.le hX 3
    have hY3 := pow_le_pow_left₀ hlogc_pos.le hY 3
    have hpow8 : (Real.log (c : ℝ)) ^ 8 ≤
        16 * K_p ^ 8 * K_c ^ 2 * (R : ℝ) ^ (6 + 10 * δ) * M_log ^ 10 := by
      have hm1 := mul_le_mul hX3 hY3 (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 hZ_sq (by positivity) (by positivity)
      have hrad6 : Sa ^ 6 * Sb ^ 6 * Sc ^ 6 * La ^ 2 * Lb ^ 4 * Lc ^ 4 ≤ (R : ℝ) ^ 6 := by
        rw [← hR_prod]
        have hLa4 : La ^ 2 ≤ La ^ 6 := pow_le_pow_right₀ hLa_ge1 (by norm_num)
        have hLb2 : Lb ^ 4 ≤ Lb ^ 6 := pow_le_pow_right₀ hLb_ge1 (by norm_num)
        have hLc2 : Lc ^ 4 ≤ Lc ^ 6 := pow_le_pow_right₀ hLc_ge1 (by norm_num)
        have h1 : La ^ 2 * Lb ^ 4 * Lc ^ 4 ≤ La ^ 6 * Lb ^ 6 * Lc ^ 6 := by
          have ha := mul_le_mul hLa4 hLb2 (by positivity) (by positivity)
          exact mul_le_mul ha hLc2 (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Sa ^ 6 * Sb ^ 6 * Sc ^ 6)
        have hrew : (Sa * La * Sb * Lb * Sc * Lc) ^ 6 = (Sa ^ 6 * Sb ^ 6 * Sc ^ 6) * (La ^ 6 * Lb ^ 6 * Lc ^ 6) := by ring
        linarith only [h2, hrew]
      have hR10 : ((R : ℝ) ^ δ) ^ 3 * ((R : ℝ) ^ δ) ^ 3 * (R : ℝ) ^ (4 * δ) * (R : ℝ) ^ 6 =
          (R : ℝ) ^ (6 + 10 * δ) := by
        rw [← Real.rpow_natCast ((R : ℝ) ^ δ) 3, ← Real.rpow_mul hR_pos.le,
            ← Real.rpow_natCast (R : ℝ) 6,
            ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
        congr 1; push_cast; ring
      calc (Real.log (c : ℝ)) ^ 8
          = (Real.log (c : ℝ)) ^ 3 * (Real.log (c : ℝ)) ^ 3 * (Real.log (c : ℝ)) ^ 2 := by ring
        _ ≤ (K_p * (R : ℝ) ^ δ * Sa * Sb * Lc * M_log) ^ 3 *
              (2 * K_p * (R : ℝ) ^ δ * Sa * Sc * Lb * M_log) ^ 3 *
              (2 * K_c ^ 2 * K_p ^ 2 * (R : ℝ) ^ (4 * δ) * Sb ^ 3 * Sc ^ 3 * La ^ 2 * Lb * Lc * M_log ^ 4) := hm2
        _ = 16 * K_p ^ 8 * K_c ^ 2 * (((R : ℝ) ^ δ) ^ 3 * ((R : ℝ) ^ δ) ^ 3 * (R : ℝ) ^ (4 * δ)) *
              (Sa ^ 6 * Sb ^ 6 * Sc ^ 6 * La ^ 2 * Lb ^ 4 * Lc ^ 4) * M_log ^ 10 := by ring
        _ ≤ 16 * K_p ^ 8 * K_c ^ 2 * (((R : ℝ) ^ δ) ^ 3 * ((R : ℝ) ^ δ) ^ 3 * (R : ℝ) ^ (4 * δ)) *
              (R : ℝ) ^ 6 * M_log ^ 10 := by
              have h1 := mul_le_mul_of_nonneg_left hrad6
                (by positivity : 0 ≤ 16 * K_p ^ 8 * K_c ^ 2 * (((R : ℝ) ^ δ) ^ 3 * ((R : ℝ) ^ δ) ^ 3 * (R : ℝ) ^ (4 * δ)))
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 16 * K_p ^ 8 * K_c ^ 2 * (R : ℝ) ^ (6 + 10 * δ) * M_log ^ 10 := by
              rw [← hR10]; ring
    -- Absorb `M_log ^ 10 ≤ K_log * (log c) ^ δ` and take `1 / (8 - δ)`-th root!
    have h8δ_pos : 0 < 8 - δ := by linarith only [hδ_le]
    have hpow8_red : (Real.log (c : ℝ)) ^ (8 - δ) ≤ 16 * K_p ^ 8 * K_c ^ 2 * K_log * (R : ℝ) ^ (6 + 10 * δ) := by
      have h1 := le_trans hpow8 (mul_le_mul_of_nonneg_left hMlog10
        (by positivity : 0 ≤ 16 * K_p ^ 8 * K_c ^ 2 * (R : ℝ) ^ (6 + 10 * δ)))
      have hpow_split : (Real.log (c : ℝ)) ^ (8 - δ) * (Real.log (c : ℝ)) ^ δ = (Real.log (c : ℝ)) ^ 8 := by
        rw [← Real.rpow_add hlogc_pos, sub_add_cancel, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [← hpow_split] at h1
      have hrew : 16 * K_p ^ 8 * K_c ^ 2 * (R : ℝ) ^ (6 + 10 * δ) * (K_log * (Real.log (c : ℝ)) ^ δ) =
          (16 * K_p ^ 8 * K_c ^ 2 * K_log * (R : ℝ) ^ (6 + 10 * δ)) * (Real.log (c : ℝ)) ^ δ := by ring
      rw [hrew] at h1
      exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hlogc_pos δ)
    have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hlogc_pos.le _) hpow8_red (by positivity : 0 ≤ 1 / (8 - δ))
    rw [← Real.rpow_mul hlogc_pos.le, mul_one_div_cancel h8δ_pos.ne', Real.rpow_one,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR_pos.le] at hroot
    have hexp_le : (6 + 10 * δ) * (1 / (8 - δ)) ≤ (3 : ℝ) / 4 + ε' := by
      rw [mul_one_div, div_le_iff₀ h8δ_pos]
      dsimp only [δ]; nlinarith only [hε'_pos, hε'_le1]
    have hR_le : (R : ℝ) ^ ((6 + 10 * δ) * (1 / (8 - δ))) ≤ (R : ℝ) ^ ((3 : ℝ) / 4 + ε') :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) hexp_le
    have hK_le : (16 * K_p ^ 8 * K_c ^ 2 * K_log) ^ (1 / (8 - δ)) ≤ K_tot :=
      le_trans (le_max_right _ _) (le_max_right 4 _)
    exact le_trans hroot (mul_le_mul hK_le hR_le (by positivity) (le_trans (by norm_num) (le_max_left 4 _)))

/-- **주 정리 42.6 (`unconditional_global_frey_szpiro_exp_three_quarters`)**:
모든 서로소 양의 정수 삼중쌍 $a + b = c$에 대응하는 Frey–Hellegouarch 타원곡선 $E_{a,b}$의
판별식 $\Delta(E_{a,b})$ 및 불변량 $c_4(E_{a,b})^3$에 대한 무조건부 전역 **$\frac{3}{4} + \varepsilon$** 상계! -/
theorem unconditional_global_frey_szpiro_exp_three_quarters (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) ≤
          K * ((rad (freyCurve a b).Δ.natAbs : ℝ) ^ ((3 : ℝ) / 4 + ε)) := by
  obtain ⟨K0, hK0pos, hK0⟩ := unconditional_global_abc_exp_three_quarters ε hε
  refine ⟨6 * K0 + 14, by positivity, ?_⟩
  intro a b c ha hb hcop habc
  have hmain := hK0 a b c ha hb hcop habc
  rw [freyCurve_rad_Δ_eq ha hb hcop habc]
  have hΔ_le : ((freyCurve a b).Δ.natAbs : ℝ) ≤ 16 * (c : ℝ) ^ (6 : ℕ) := by
    have hΔ_eq : (freyCurve a b).Δ.natAbs = 16 * (a * b * c) ^ 2 := by
      rw [freyCurve_Δ habc]
      have hEq : (16 * ((a : ℤ) * (b : ℤ) * (c : ℤ)) ^ 2) = ((16 * (a * b * c) ^ 2 : ℕ) : ℤ) := by
        push_cast; ring
      rw [hEq, Int.natAbs_natCast]
    rw [hΔ_eq]; push_cast
    have ha_le : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : a ≤ c)
    have hb_le : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : b ≤ c)
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have h1 : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ (c : ℝ) ^ 3 := by
      have hab_le := mul_le_mul ha_le hb_le (Nat.cast_nonneg b) hc_nn
      have habc_le := mul_le_mul_of_nonneg_right hab_le hc_nn
      linarith only [habc_le, show (c : ℝ) * (c : ℝ) * (c : ℝ) = (c : ℝ) ^ 3 by ring]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith only [h2, show ((c : ℝ) ^ 3) ^ 2 = (c : ℝ) ^ 6 by ring]
  have hc4_le : (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) ≤ 110592 * (c : ℝ) ^ (6 : ℕ) := by
    have hc4_eq : (freyCurve a b).c₄.natAbs = 16 * (a ^ 2 + a * b + b ^ 2) := by
      rw [freyCurve_c4]
      have hEq : (16 * ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2)) =
          ((16 * (a ^ 2 + a * b + b ^ 2) : ℕ) : ℤ) := by push_cast; ring
      rw [hEq, Int.natAbs_natCast]
    rw [hc4_eq]; push_cast
    have hquad : (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 ≤ 3 * (c : ℝ) ^ 2 := by
      have ha_le : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : a ≤ c)
      have hb_le : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : b ≤ c)
      have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have h1 : (a : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := pow_le_pow_left₀ ha_nn ha_le 2
      have h2 : (b : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := pow_le_pow_left₀ hb_nn hb_le 2
      have h3 : (a : ℝ) * (b : ℝ) ≤ (c : ℝ) ^ 2 := by
        have := mul_le_mul ha_le hb_le hb_nn hc_nn
        linarith only [this, show (c : ℝ) * (c : ℝ) = (c : ℝ) ^ 2 by ring]
      linarith only [h1, h2, h3]
    have hbase : 16 * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) ≤ 48 * (c : ℝ) ^ 2 := by
      linarith only [hquad]
    have h3 := pow_le_pow_left₀ (by positivity) hbase 3
    linarith only [h3, show (48 * (c : ℝ) ^ 2) ^ 3 = 110592 * (c : ℝ) ^ 6 by ring]
  have hmax_le : max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) ≤
      110592 * (c : ℝ) ^ (6 : ℕ) := by
    have hΔ_le' : ((freyCurve a b).Δ.natAbs : ℝ) ≤ 110592 * (c : ℝ) ^ (6 : ℕ) := by
      have hnn : (0 : ℝ) ≤ (c : ℝ) ^ (6 : ℕ) := by positivity
      linarith only [hΔ_le, hnn]
    exact max_le hΔ_le' hc4_le
  have hmax_pos : 0 < max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [freyCurve_Δ habc]
    have hne : (16 * ((a : ℤ) * (b : ℤ) * (c : ℤ)) ^ 2).natAbs ≠ 0 := by
      have hc1 : 1 ≤ c := by omega
      positivity
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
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
  have hR1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) ^ ((3 : ℝ) / 4 + ε) :=
    Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (rad_pos (a * b * c)).ne') (by positivity)
  linarith only [hlog_max, hlog110k, hmain, hR1]

end GlobalSublinearAbc

end AbcResearch