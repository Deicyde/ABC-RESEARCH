import Mathlib
import AbcResearch.Core.InvAut
import AbcResearch.Core.MultivariatePadicEngine
import AbcResearch.Baker.SingleExpPadicBaker

/-!
# 모듈 29: 무조건부 전역 Stewart–Tijdeman abc 정리 — ω(a), ω(b), ω(c) 제한 0개! (`GlobalStewartTijdeman`)

## 역사적 이정표 (100% 무조건부, `sorry` 0개, 표준 공리만 사용)
모듈 28A(`CoprimeRootBesicovitch`) + 모듈 28B(`SingleExpPadicBaker`, 단일-지수 $p$-진 $n$-로그 Baker 정리)를 결합하고,
테일러 부등식 $x^n / n! \le e^x$ (`Real.pow_div_factorial_le_exp`)을 이용해
- $n^n \le n! \cdot e^n \le R^3$,
- $(\log(R+4))^n \le n! \cdot (R+4) \le 2 R^2$,
- $W^n \le 8^n \cdot n! \cdot e^{W/8} \le R^4 \cdot e^{W/8}$
을 1줄씩 도출함으로써, **소인수 개수 $\omega(a), \omega(b), \omega(c)$에 어떠한 제한도 없는**
**무조건부 전역 Stewart–Tijdeman abc 정리**를 증명한다:

$$\exists K > 0,\ \forall a, b, c \in \mathbb{N},\ 1 \le a \to 1 \le b \to \operatorname{Nat.Coprime}\ a\ b \to a + b = c \implies
  \log c \le K \cdot \operatorname{rad}(abc)^{162}!$$

즉, 모든 서로소 $a + b = c$에 대해 $c \le \exp\!\left(K \cdot \operatorname{rad}(abc)^{162}\right)$가 무조건 성립한다!
-/

namespace AbcResearch

open Finset

/-! ## 1. 초등 팩토리얼 하계 및 `x^n / n! ≤ e^x` 단일-지수 흡수 엔진 -/

/-- 보조: 서로 다른 소수 `n`개의 곱은 `(n + 1)!` 이상이고 `2^n` 이상이다. -/
private lemma prod_distinct_primes_ge_factorial {n : ℕ} {q : Fin n → ℕ}
    (hmono : StrictMono q) (hprime : ∀ i, (q i).Prime) :
    n.factorial ≤ ∏ i : Fin n, q i ∧ 2 ^ n ≤ ∏ i : Fin n, q i := by
  have hge : ∀ i : Fin n, i.val + 2 ≤ q i := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact (hprime ⟨0, hk⟩).two_le
    | succ k ih =>
      have hlt : q ⟨k, by omega⟩ < q ⟨k + 1, hk⟩ := hmono (by simp [Fin.lt_def])
      have hk_le : k + 2 ≤ q ⟨k, by omega⟩ := ih (by omega)
      change k + 1 + 2 ≤ q ⟨k + 1, hk⟩
      omega
  constructor
  · have h1 : n.factorial ≤ ∏ i : Fin n, (i.val + 1) := by
      have hprod : ∀ m : ℕ, ∏ i : Fin m, (i.val + 1) = m.factorial := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Fin.prod_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.factorial_succ]
          ring
      exact (hprod n).ge
    refine le_trans h1 (Finset.prod_le_prod' fun i _ => by have := hge i; omega)
  · calc 2 ^ n = ∏ _i : Fin n, 2 := by simp
      _ ≤ ∏ i : Fin n, q i := Finset.prod_le_prod' fun i _ => (hprime i).two_le

/-- 보조: `x ≥ 0`이고 `(n! : ℝ) ≤ R`이면 `x ^ n ≤ R * Real.exp x` (`Real.pow_div_factorial_le_exp` 1줄!). -/
private lemma pow_le_mul_exp_of_factorial_le {x R : ℝ} {n : ℕ}
    (hx : 0 ≤ x) (hfac : (n.factorial : ℝ) ≤ R) :
    x ^ n ≤ R * Real.exp x := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h := (div_le_iff₀ hfac_pos).mp (Real.pow_div_factorial_le_exp x hx n)
  calc x ^ n ≤ Real.exp x * (n.factorial : ℝ) := h
    _ = (n.factorial : ℝ) * Real.exp x := mul_comm _ _
    _ ≤ R * Real.exp x := mul_le_mul_of_nonneg_right hfac (Real.exp_pos x).le

/-- 보조: `a * b`의 근기와 `c`의 근기는 모두 `rad (a * b * c)` 이하이다. -/
private lemma rad_parts_le_rad_abc {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    rad (a * b) ≤ rad (a * b * c) ∧ rad c ≤ rad (a * b * c) := by
  have hab_ne : a * b ≠ 0 := by positivity
  have hc_ne : c ≠ 0 := by omega
  have habc_ne : a * b * c ≠ 0 := by positivity
  have hsub1 : (a * b).primeFactors ⊆ (a * b * c).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_right (a * b) c) habc_ne
  have hsub2 : c.primeFactors ⊆ (a * b * c).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_left c (a * b)) habc_ne
  constructor
  · dsimp only [rad]
    exact Finset.prod_le_prod_of_subset_of_one_le' hsub1 fun p hp _ =>
      (Nat.prime_of_mem_primeFactors hp).one_lt.le
  · dsimp only [rad]
    exact Finset.prod_le_prod_of_subset_of_one_le' hsub2 fun p hp _ =>
      (Nat.prime_of_mem_primeFactors hp).one_lt.le

/-- 보조: `log c = ∑ p ∈ c.primeFactors, (multiplicity p c : ℝ) * log p`. -/
private lemma log_eq_sum_mult_log {c : ℕ} (hc : 1 ≤ c) :
    Real.log (c : ℝ) = ∑ p ∈ c.primeFactors, (multiplicity p c : ℝ) * Real.log (p : ℝ) := by
  have hc0 : c ≠ 0 := by omega
  have hfac : c = ∏ p ∈ c.primeFactors, p ^ (c.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hc0).symm
  conv_lhs => rw [hfac]
  push_cast
  rw [Real.log_prod fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Real.log_pow, Nat.factorization_def c (Nat.prime_of_mem_primeFactors hp)]

/-! ## 2. 무조건부 전역 Stewart–Tijdeman abc 정리 (`global_stewart_tijdeman_abc`) -/

/-- **정리 29.1 (`global_stewart_tijdeman_abc`, 무조건부 전역 Stewart–Tijdeman abc 정리)**:
$\omega(a), \omega(b), \omega(c)$에 **어떠한 제한도 없는** 모든 서로소 삼중쌍 $a + b = c$ ($1 \le a, b$)에 대해,
절대 상수 $K > 0$이 존재하여:
$$\log c \le K \cdot \operatorname{rad}(abc)^{162}!$$ -/
theorem global_stewart_tijdeman_abc :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → Nat.Coprime a b → a + b = c →
        Real.log (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (162 : ℕ) := by
  -- ω(ab) ≤ 1 인 경우는 기존 MultivariatePadicEngine (ε = 1) 로 즉시 처리!
  obtain ⟨K_small, hK_small_pos, hsmall_abc⟩ :=
    global_varying_core_omega1_abc (ε := 1) (by norm_num)
  -- ω(ab) ≥ 2 인 경우의 절대 상수 C₀ = 2^52 * 4 * 32^8 * exp 4, K_big = 2 * C₀^2 + 4
  set C₀ : ℝ := (2 : ℝ) ^ 52 * 4 * (32 : ℝ) ^ 8 * Real.exp 4
  have hC₀_pos : 0 < C₀ := by positivity
  set K : ℝ := max K_small (2 * C₀ ^ 2 + 4)
  refine ⟨K, lt_of_lt_of_le hK_small_pos (le_max_left _ _), ?_⟩
  intro a b c ha hb hcop habc
  have hc_ge2 : 2 ≤ c := by omega
  have hc_pos : 1 ≤ c := by omega
  set R : ℕ := rad (a * b * c)
  have hR_ge2 : 2 ≤ R := by
    have ⟨p, hp, hpc⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    have hp_mem : p ∈ (a * b * c).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right hpc (a * b), by positivity⟩
    have hp_dvd : p ∣ R := Finset.dvd_prod_of_mem id hp_mem
    exact le_trans hp.two_le (Nat.le_of_dvd (rad_pos _) hp_dvd)
  have hRr_ge2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  set n : ℕ := (a * b).primeFactors.card
  by_cases hn2 : n < 2
  · -- Case 1: ω(ab) ≤ 1
    have hsmall := hsmall_abc a b c ha hb habc hcop (by omega : (a * b).primeFactors.card ≤ 1)
    have hrpow : (R : ℝ) ^ ((1 : ℝ) + 1) ≤ (R : ℝ) ^ (162 : ℕ) := by
      rw [← Real.rpow_natCast (R : ℝ) 162]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hRr_ge2]) (by norm_num)
    calc Real.log (c : ℝ)
        ≤ K_small * (R : ℝ) ^ ((1 : ℝ) + 1) := hsmall
      _ ≤ K * (R : ℝ) ^ (162 : ℕ) :=
          mul_le_mul (le_max_left _ _) hrpow (Real.rpow_nonneg (by linarith only [hRr_ge2]) _)
            (le_trans hK_small_pos.le (le_max_left _ _))
  · -- Case 2: ω(ab) = n ≥ 2 (무제한!)
    have hn_ge2 : 2 ≤ n := by omega
    -- 1) (a * b).primeFactors 를 단조 증가 함수 q : Fin n → ℕ 으로 열거!
    let emb : Fin n ↪o ℕ := (a * b).primeFactors.orderEmbOfFin rfl
    let q : Fin n → ℕ := fun i => emb i
    have hq_mono : StrictMono q := emb.strictMono
    have hq_inj : Function.Injective q := emb.injective
    have hq_mem : ∀ i : Fin n, q i ∈ (a * b).primeFactors := fun i =>
      Finset.orderEmbOfFin_mem (a * b).primeFactors rfl i
    have hq_prime : ∀ i : Fin n, (q i).Prime := fun i =>
      Nat.prime_of_mem_primeFactors (hq_mem i)
    -- rad(a * b) = ∏ q_i ≥ max(n!, 2^n) 및 R ≥ rad(a * b)
    have hrad_ab_eq : rad (a * b) = ∏ i : Fin n, q i := by
      dsimp only [rad, q]
      symm
      refine Finset.prod_nbij (fun i => emb i) (fun i _ => hq_mem i)
        (fun _ _ _ _ h => hq_inj h) ?_ (fun _ _ => rfl)
      intro r hr
      have hr' : r ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]; exact hr
      obtain ⟨i, hi⟩ := hr'
      exact ⟨i, Finset.mem_univ i, hi⟩
    have ⟨hfac_le_ab, h2n_le_ab⟩ := prod_distinct_primes_ge_factorial hq_mono hq_prime
    have ⟨hrab_le_R, hrc_le_R⟩ := rad_parts_le_rad_abc ha hb hc_pos
    have hfac_le_R : (n.factorial : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast le_trans hfac_le_ab (by rwa [← hrad_ab_eq])
    have h2n_le_R : (2 : ℝ) ^ n ≤ (R : ℝ) := by
      have h : 2 ^ n ≤ R := le_trans h2n_le_ab (by rwa [← hrad_ab_eq])
      exact_mod_cast h
    have hR_ge6 : (6 : ℝ) ≤ (R : ℝ) := by
      have h6 : 6 ≤ ∏ i : Fin n, q i := by
        have hq0 : 2 ≤ q ⟨0, by omega⟩ := (hq_prime _).two_le
        have hq1 : 3 ≤ q ⟨1, by omega⟩ := by
          have hlt := hq_mono (show (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ by simp [Fin.lt_def])
          omega
        have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hprod2 : ∏ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)), q i ≤ ∏ i : Fin n, q i :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub fun i _ _ => (hq_prime i).one_lt.le
        rw [Finset.prod_pair (by intro h; simp [Fin.ext_iff] at h)] at hprod2
        nlinarith
      exact_mod_cast le_trans h6 (by rwa [← hrad_ab_eq])
    -- 2) a = ∏ q_i^{u_i}, b = ∏ q_i^{v_i} 표현
    let u : Fin n → ℕ := fun i => a.factorization (q i)
    let v : Fin n → ℕ := fun i => b.factorization (q i)
    have ha_prod : a = ∏ i : Fin n, q i ^ (u i) := by
      have ha_fac : a = ∏ r ∈ a.primeFactors, r ^ (a.factorization r) :=
        (Nat.prod_factorization_pow_eq_self (by omega)).symm
      rw [ha_fac]
      have hsub : a.primeFactors ⊆ (a * b).primeFactors :=
        Nat.primeFactors_mono (dvd_mul_right a b) (by positivity)
      have hzero_out : ∀ r ∈ (a * b).primeFactors, r ∉ a.primeFactors → r ^ (a.factorization r) = 1 := by
        intro r _ hnot
        have : a.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (by assumption), hd, by omega⟩)
        rw [this, pow_zero]
      have h1 : ∏ r ∈ a.primeFactors, r ^ (a.factorization r) =
          ∏ r ∈ (a * b).primeFactors, r ^ (a.factorization r) :=
        Finset.prod_subset hsub fun r hr hnot => hzero_out r hr hnot
      rw [h1]
      symm
      refine Finset.prod_nbij (fun i => emb i) (fun i _ => hq_mem i)
        (fun _ _ _ _ h => hq_inj h) ?_ (fun _ _ => rfl)
      intro r hr
      have hr' : r ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hr
      obtain ⟨i, hi⟩ := hr'
      exact ⟨i, Finset.mem_univ i, hi⟩
    have hb_prod : b = ∏ i : Fin n, q i ^ (v i) := by
      have hb_fac : b = ∏ r ∈ b.primeFactors, r ^ (b.factorization r) :=
        (Nat.prod_factorization_pow_eq_self (by omega)).symm
      rw [hb_fac]
      have hsub : b.primeFactors ⊆ (a * b).primeFactors :=
        Nat.primeFactors_mono (dvd_mul_left b a) (by positivity)
      have hzero_out : ∀ r ∈ (a * b).primeFactors, r ∉ b.primeFactors → r ^ (b.factorization r) = 1 := by
        intro r _ hnot
        have : b.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (by assumption), hd, by omega⟩)
        rw [this, pow_zero]
      have h1 : ∏ r ∈ b.primeFactors, r ^ (b.factorization r) =
          ∏ r ∈ (a * b).primeFactors, r ^ (b.factorization r) :=
        Finset.prod_subset hsub fun r hr hnot => hzero_out r hr hnot
      rw [h1]
      symm
      refine Finset.prod_nbij (fun i => emb i) (fun i _ => hq_mem i)
        (fun _ _ _ _ h => hq_inj h) ?_ (fun _ _ => rfl)
      intro r hr
      have hr' : r ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hr
      obtain ⟨i, hi⟩ := hr'
      exact ⟨i, Finset.mem_univ i, hi⟩
    -- 3) 지수 상계 B = ceil(log c / log 2) + 2
    set Y : ℝ := Real.log (c : ℝ)
    have hY_pos : 0 < Y := Real.log_pos (by exact_mod_cast hc_ge2)
    set B : ℕ := Nat.ceil (Y / Real.log 2) + 2
    have hB_ge2 : 2 ≤ B := by omega
    have hu_le : ∀ i : Fin n, u i ≤ B := fun i => by
      have hpow : 2 ^ u i ≤ c := by
        calc 2 ^ u i ≤ q i ^ u i := Nat.pow_le_pow_left (hq_prime i).two_le _
          _ ≤ a := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a (q i))
          _ ≤ c := by omega
      have hlog : (u i : ℝ) * Real.log 2 ≤ Y := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ u i : ℕ) : ℝ))
          (by exact_mod_cast hpow : ((2 ^ u i : ℕ) : ℝ) ≤ (c : ℝ))
        push_cast at h; rwa [Real.log_pow] at h
      have hdiv : (u i : ℝ) ≤ Y / Real.log 2 := (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
      have hceil : u i ≤ Nat.ceil (Y / Real.log 2) := by exact_mod_cast le_trans hdiv (Nat.le_ceil _)
      omega
    have hv_le : ∀ i : Fin n, v i ≤ B := fun i => by
      have hpow : 2 ^ v i ≤ c := by
        calc 2 ^ v i ≤ q i ^ v i := Nat.pow_le_pow_left (hq_prime i).two_le _
          _ ≤ b := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd b (q i))
          _ ≤ c := by omega
      have hlog : (v i : ℝ) * Real.log 2 ≤ Y := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ v i : ℕ) : ℝ))
          (by exact_mod_cast hpow : ((2 ^ v i : ℕ) : ℝ) ≤ (c : ℝ))
        push_cast at h; rwa [Real.log_pow] at h
      have hdiv : (v i : ℝ) ≤ Y / Real.log 2 := (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
      have hceil : v i ≤ Nat.ceil (Y / Real.log 2) := by exact_mod_cast le_trans hdiv (Nat.le_ceil _)
      omega
    have hR_pos_r : (0 : ℝ) < (R : ℝ) := by linarith only [hRr_ge2]
    -- 4) 모든 p ∈ c.primeFactors 에 대해 single_exp_padic_n_log_baker_sum 을 적용해 균일 R^80 * (Y + 4)^(1/2) 상계!
    have hmult_bound : ∀ p ∈ c.primeFactors,
        (multiplicity p c : ℝ) ≤ C₀ * (R : ℝ) ^ (80 : ℕ) * Real.sqrt (Y + 4) := by
      intro p hp_mem
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hp_dvd_c : p ∣ c := Nat.dvd_of_mem_primeFactors hp_mem
      have hp_le_R : (p : ℝ) ≤ (R : ℝ) := by
        have hmem_abc : p ∈ (a * b * c).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right hp_dvd_c (a * b), by positivity⟩
        exact_mod_cast Nat.le_of_dvd (rad_pos _) (Finset.dvd_prod_of_mem id hmem_abc)
      have hp_ndvd_q : ∀ i : Fin n, ¬ p ∣ q i := fun i hd => by
        have hq_eq : p = q i := (Nat.prime_dvd_prime_iff_eq hp (hq_prime i)).mp hd
        have hp_dvd_ab : p ∣ a * b := hq_eq ▸ Nat.dvd_of_mem_primeFactors (hq_mem i)
        rcases hp.dvd_mul.mp hp_dvd_ab with hpa | hpb
        · have hpb' : p ∣ b := by
            have : b = c - a := by omega
            rw [this]; exact Nat.dvd_sub hp_dvd_c hpa
          exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb')
        · have hpa' : p ∣ a := by
            have : a = c - b := by omega
            rw [this]; exact Nat.dvd_sub hp_dvd_c hpb
          exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa' hpb)
      have hbak := single_exp_padic_n_log_baker_sum hn_ge2 hp hq_inj hq_prime hp_ndvd_q hB_ge2 hu_le hv_le
      rw [← ha_prod, ← hb_prod, habc] at hbak
      -- 이제 singleExpPadicBakerExpr p q (2 * B) ≤ C₀ * R^80 * sqrt(Y + 4) 증명!
      dsimp only [singleExpPadicBakerExpr] at hbak
      set Omega : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
      set W : ℝ := Real.log (((2 * B : ℕ) : ℝ) + 2) + Real.log (Omega + 2) + Real.log ((p : ℝ) + 2) + 4
      -- (f1) 2^(32*n + 52) ≤ 2^52 * R^32
      have hf1 : (2 : ℝ) ^ (32 * n + 52) ≤ (2 : ℝ) ^ 52 * (R : ℝ) ^ (32 : ℕ) := by
        rw [pow_add, mul_comm ((2 : ℝ) ^ (32 * n)), mul_comm 32 n, pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2n_le_R 32) (by positivity)
      -- (f2) coprimePrimeBound p ^ n ≤ 4 * R^11
      have hcpb_nn : 0 ≤ coprimePrimeBound p := by
        dsimp only [coprimePrimeBound]
        have ha1 : 0 ≤ Real.log ((p : ℝ) + 2) := Real.log_nonneg (by linarith only [hp2r])
        have ha2 : 0 ≤ Real.log (Real.log ((p : ℝ) + 4) + 2) :=
          Real.log_nonneg (by linarith [Real.log_nonneg (by linarith only [hp2r] : (1 : ℝ) ≤ (p : ℝ) + 4)])
        nlinarith only [ha1, ha2]
      have hf2 : (coprimePrimeBound p) ^ n ≤ 4 * (R : ℝ) ^ (11 : ℕ) := by
        have hlogR4_ge2 : (2 : ℝ) ≤ Real.log ((R : ℝ) + 4) := by
          have h10 : Real.exp 2 ≤ (R : ℝ) + 4 := by
            have he : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
            have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
            have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            nlinarith only [he, he_pos, h2, hR_ge6]
          have h := Real.log_le_log (Real.exp_pos 2) h10
          rwa [Real.log_exp] at h
        have hcpb : coprimePrimeBound p ≤ 128 * (Real.log ((R : ℝ) + 4)) ^ 2 := by
          dsimp only [coprimePrimeBound]
          have h1 : Real.log ((p : ℝ) + 2) ≤ Real.log ((R : ℝ) + 4) :=
            Real.log_le_log (by linarith only [hp2r]) (by linarith only [hp_le_R])
          have h2 : Real.log (Real.log ((p : ℝ) + 4) + 2) ≤ Real.log ((R : ℝ) + 4) + 2 := by
            have ha' : Real.log ((p : ℝ) + 4) ≤ Real.log ((R : ℝ) + 4) :=
              Real.log_le_log (by linarith only [hp2r]) (by linarith only [hp_le_R])
            have hlogp4_nn : 0 ≤ Real.log ((p : ℝ) + 4) := Real.log_nonneg (by linarith only [hp2r])
            have hpos : 0 < Real.log ((p : ℝ) + 4) + 2 := by linarith only [hlogp4_nn]
            linarith [Real.log_le_sub_one_of_pos hpos, ha']
          have h1_nn : 0 ≤ Real.log ((p : ℝ) + 2) := Real.log_nonneg (by linarith only [hp2r])
          nlinarith only [h1, h2, h1_nn, hlogR4_ge2]
        have hlogn : (Real.log ((R : ℝ) + 4)) ^ n ≤ 2 * (R : ℝ) ^ (2 : ℕ) := by
          have h := pow_le_mul_exp_of_factorial_le (by linarith only [hlogR4_ge2] : (0 : ℝ) ≤ Real.log ((R : ℝ) + 4)) hfac_le_R
          rw [Real.exp_log (by linarith only [hRr_ge2] : (0 : ℝ) < (R : ℝ) + 4)] at h
          have hR_ge4 : (4 : ℝ) ≤ (R : ℝ) := by
            have h4 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn_ge2
            linarith only [h4, h2n_le_R]
          nlinarith only [h, hR_ge4]
        have h128n : (128 : ℝ) ^ n ≤ (R : ℝ) ^ (7 : ℕ) := by
          have h128 : (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
          rw [h128, ← pow_mul, mul_comm 7 n, pow_mul]
          exact pow_le_pow_left₀ (by positivity) h2n_le_R 7
        calc (coprimePrimeBound p) ^ n
            ≤ (128 * (Real.log ((R : ℝ) + 4)) ^ 2) ^ n :=
              pow_le_pow_left₀ hcpb_nn hcpb n
          _ = (128 : ℝ) ^ n * ((Real.log ((R : ℝ) + 4)) ^ n) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm 2 n, pow_mul]
          _ ≤ (R : ℝ) ^ (7 : ℕ) * (2 * (R : ℝ) ^ (2 : ℕ)) ^ 2 :=
              mul_le_mul h128n (pow_le_pow_left₀ (pow_nonneg (by linarith only [hlogR4_ge2]) n) hlogn 2)
                (pow_nonneg (pow_nonneg (by linarith only [hlogR4_ge2]) n) 2)
                (pow_nonneg hR_pos_r.le 7)
          _ = 4 * (R : ℝ) ^ (11 : ℕ) := by ring
      -- (f3) n^(4*n + 12) ≤ R^24
      have hf3 : (n : ℝ) ^ (4 * n + 12) ≤ (R : ℝ) ^ (24 : ℕ) := by
        have hnn : (n : ℝ) ^ n ≤ (R : ℝ) ^ (3 : ℕ) := by
          have h := pow_le_mul_exp_of_factorial_le (Nat.cast_nonneg n) hfac_le_R
          have hexp_le : Real.exp (n : ℝ) ≤ (R : ℝ) ^ (2 : ℕ) := by
            have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
            calc Real.exp (n : ℝ) = (Real.exp 1) ^ n := by rw [← Real.exp_natCast_mul, mul_one]
              _ ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos 1).le he4 n
              _ = ((2 : ℝ) ^ n) ^ 2 := by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul]
              _ ≤ (R : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) h2n_le_R 2
          calc (n : ℝ) ^ n ≤ (R : ℝ) * Real.exp (n : ℝ) := h
            _ ≤ (R : ℝ) * (R : ℝ) ^ (2 : ℕ) := mul_le_mul_of_nonneg_left hexp_le hR_pos_r.le
            _ = (R : ℝ) ^ (3 : ℕ) := by ring
        have hn_le_R : (n : ℝ) ≤ (R : ℝ) := by
          have h2 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
          exact le_trans (by exact_mod_cast h2) h2n_le_R
        calc (n : ℝ) ^ (4 * n + 12) = ((n : ℝ) ^ n) ^ 4 * (n : ℝ) ^ (12 : ℕ) := by
              rw [pow_add, mul_comm 4 n, pow_mul]
          _ ≤ ((R : ℝ) ^ (3 : ℕ)) ^ 4 * (R : ℝ) ^ (12 : ℕ) :=
              mul_le_mul (pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg n) n) hnn 4)
                (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_R 12)
                (pow_nonneg (Nat.cast_nonneg n) 12)
                (pow_nonneg (pow_nonneg hR_pos_r.le 3) 4)
          _ = (R : ℝ) ^ (24 : ℕ) := by ring
      -- (f4) p^3 ≤ R^3
      have hf4 : (p : ℝ) ^ (3 : ℕ) ≤ (R : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le_R 3
      -- (f5) Omega ≤ R
      have hOm_nn : 0 ≤ Omega := Finset.prod_nonneg fun i _ =>
        Real.log_nonneg (by exact_mod_cast (hq_prime i).one_lt.le)
      have hf5 : Omega ≤ (R : ℝ) := by
        have hstep : ∀ s : Finset (Fin n), (∏ i ∈ s, Real.log (q i : ℝ)) ≤ ∏ i ∈ s, (q i : ℝ) := fun s => by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert x s hxs ih =>
            rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
            exact mul_le_mul (by linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast (hq_prime x).pos : (0 : ℝ) < (q x : ℝ))])
              ih (Finset.prod_nonneg fun i _ => Real.log_nonneg (by exact_mod_cast (hq_prime i).one_lt.le))
              (Nat.cast_nonneg _)
        calc Omega ≤ ∏ i : Fin n, (q i : ℝ) := hstep Finset.univ
          _ = ((∏ i : Fin n, q i : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (R : ℝ) := by exact_mod_cast (by rwa [← hrad_ab_eq] : (∏ i : Fin n, q i) ≤ R)
      -- (f6) W^(2*n + 8) ≤ 32^8 * exp 4 * R^9 * sqrt(Y + 4)
      have hW_nn : 0 ≤ W := by
        dsimp only [W]
        have : 0 ≤ Real.log (((2 * B : ℕ) : ℝ) + 2) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (2 * B)])
        have : 0 ≤ Real.log (Omega + 2) := Real.log_nonneg (by linarith only [hOm_nn])
        have : 0 ≤ Real.log ((p : ℝ) + 2) := Real.log_nonneg (by linarith only [hp2r])
        linarith
      have hW_le : W ≤ Real.log (Y + 4) + 2 * Real.log (R : ℝ) + 8 := by
        have hB_le : (((2 * B : ℕ) : ℝ) + 2) ≤ 4 * (Y + 4) := by
          have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
          have hdiv_le : Y / Real.log 2 ≤ 2 * Y := by
            rw [div_le_iff₀ (by linarith only [hlog2] : (0 : ℝ) < Real.log 2)]
            nlinarith only [hlog2, hY_pos]
          have hceil : (Nat.ceil (Y / Real.log 2) : ℝ) < 2 * Y + 1 :=
            lt_of_lt_of_le (Nat.ceil_lt_add_one (div_nonneg hY_pos.le (by linarith only [hlog2]))) (by linarith only [hdiv_le])
          dsimp only [B]; push_cast; linarith only [hceil]
        have hlogB : Real.log (((2 * B : ℕ) : ℝ) + 2) ≤ Real.log (Y + 4) + 2 := by
          have h := Real.log_le_log (by positivity) hB_le
          rw [Real.log_mul (by norm_num) (by linarith only [hY_pos])] at h
          have h4 : Real.log 4 ≤ 2 := by
            have : Real.log 4 = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
            linarith [Real.log_two_lt_d9]
          linarith only [h, h4]
        have hlogOm : Real.log (Omega + 2) ≤ Real.log (R : ℝ) + 1 := by
          have h := Real.log_le_log (by linarith only [hOm_nn] : (0 : ℝ) < Omega + 2)
            (by linarith only [hf5, hRr_ge2] : Omega + 2 ≤ 2 * (R : ℝ))
          rw [Real.log_mul (by norm_num) hR_pos_r.ne'] at h
          linarith [Real.log_two_lt_d9]
        have hlogp : Real.log ((p : ℝ) + 2) ≤ Real.log (R : ℝ) + 1 := by
          have h := Real.log_le_log (by linarith only [hp2r] : (0 : ℝ) < (p : ℝ) + 2)
            (by linarith only [hp_le_R, hRr_ge2] : (p : ℝ) + 2 ≤ 2 * (R : ℝ))
          rw [Real.log_mul (by norm_num) hR_pos_r.ne'] at h
          linarith [Real.log_two_lt_d9]
        dsimp only [W]; linarith only [hlogB, hlogOm, hlogp]
      have hf6 : W ^ (2 * n + 8) ≤ (32 : ℝ) ^ 8 * Real.exp 4 * (R : ℝ) ^ (9 : ℕ) * Real.sqrt (Y + 4) := by
        have hWn : W ^ n ≤ (R : ℝ) ^ (4 : ℕ) * Real.exp (W / 8) := by
          have h := pow_le_mul_exp_of_factorial_le (by linarith only [hW_nn] : (0 : ℝ) ≤ W / 8) hfac_le_R
          rw [div_pow] at h
          have hmul : W ^ n ≤ (8 : ℝ) ^ n * ((R : ℝ) * Real.exp (W / 8)) := by
            have := (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 8) n)).mp h
            linarith only [this]
          have h8n : (8 : ℝ) ^ n ≤ (R : ℝ) ^ (3 : ℕ) := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul, mul_comm 3 n, pow_mul]
            exact pow_le_pow_left₀ (by positivity) h2n_le_R 3
          calc W ^ n ≤ (8 : ℝ) ^ n * ((R : ℝ) * Real.exp (W / 8)) := hmul
            _ ≤ (R : ℝ) ^ (3 : ℕ) * ((R : ℝ) * Real.exp (W / 8)) :=
                mul_le_mul_of_nonneg_right h8n (mul_nonneg hR_pos_r.le (Real.exp_pos _).le)
            _ = (R : ℝ) ^ (4 : ℕ) * Real.exp (W / 8) := by ring
        have hW2n : W ^ (2 * n) ≤ (R : ℝ) ^ (8 : ℕ) * Real.exp (W / 4) := by
          calc W ^ (2 * n) = (W ^ n) ^ 2 := by rw [mul_comm 2 n, pow_mul]
            _ ≤ ((R : ℝ) ^ (4 : ℕ) * Real.exp (W / 8)) ^ 2 := pow_le_pow_left₀ (pow_nonneg hW_nn n) hWn 2
            _ = (R : ℝ) ^ (8 : ℕ) * Real.exp (W / 4) := by
                rw [mul_pow, ← pow_mul, ← Real.exp_natCast_mul, show (4 : ℕ) * 2 = 8 by norm_num]
                exact congrArg (fun t => (R : ℝ) ^ 8 * Real.exp t) (by push_cast; ring)
        have hW8 : W ^ (8 : ℕ) ≤ (32 : ℝ) ^ 8 * Real.exp (W / 4) := by
          have h1 : W / 32 ≤ Real.exp (W / 32) := by linarith [Real.add_one_le_exp (W / 32)]
          have h2 : W ≤ 32 * Real.exp (W / 32) := by linarith only [h1]
          calc W ^ (8 : ℕ) ≤ (32 * Real.exp (W / 32)) ^ 8 := pow_le_pow_left₀ hW_nn h2 8
            _ = (32 : ℝ) ^ 8 * Real.exp (W / 4) := by
                rw [mul_pow, ← Real.exp_natCast_mul]
                exact congrArg (fun t => (32 : ℝ) ^ 8 * Real.exp t) (by push_cast; ring)
        have hexp_W2 : Real.exp (W / 2) ≤ Real.exp 4 * (R : ℝ) * Real.sqrt (Y + 4) := by
          calc Real.exp (W / 2)
              ≤ Real.exp ((Real.log (Y + 4) + 2 * Real.log (R : ℝ) + 8) / 2) :=
                Real.exp_le_exp.mpr (by linarith only [hW_le])
            _ = Real.exp (Real.log (Y + 4) / 2) * Real.exp (Real.log (R : ℝ)) * Real.exp 4 := by
                rw [← Real.exp_add, ← Real.exp_add]; exact congrArg Real.exp (by ring)
            _ = Real.sqrt (Y + 4) * (R : ℝ) * Real.exp 4 := by
                rw [Real.exp_log hR_pos_r]
                have hs : Real.exp (Real.log (Y + 4) / 2) = Real.sqrt (Y + 4) := by
                  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith only [hY_pos] : (0 : ℝ) < Y + 4)]
                  exact congrArg Real.exp (by ring)
                rw [hs]
            _ = Real.exp 4 * (R : ℝ) * Real.sqrt (Y + 4) := by ring
        calc W ^ (2 * n + 8) = W ^ (2 * n) * W ^ (8 : ℕ) := pow_add W (2 * n) 8
          _ ≤ ((R : ℝ) ^ (8 : ℕ) * Real.exp (W / 4)) * ((32 : ℝ) ^ 8 * Real.exp (W / 4)) :=
              mul_le_mul hW2n hW8 (pow_nonneg hW_nn 8) (mul_nonneg (pow_nonneg hR_pos_r.le 8) (Real.exp_pos _).le)
          _ = (32 : ℝ) ^ 8 * (R : ℝ) ^ (8 : ℕ) * Real.exp (W / 2) := by
              have he : Real.exp (W / 4) * Real.exp (W / 4) = Real.exp (W / 2) := by
                rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
              calc _ = (32 : ℝ) ^ 8 * (R : ℝ) ^ (8 : ℕ) * (Real.exp (W / 4) * Real.exp (W / 4)) := by ring
                _ = _ := by rw [he]
          _ ≤ (32 : ℝ) ^ 8 * (R : ℝ) ^ (8 : ℕ) * (Real.exp 4 * (R : ℝ) * Real.sqrt (Y + 4)) :=
              mul_le_mul_of_nonneg_left hexp_W2 (by positivity)
          _ = (32 : ℝ) ^ 8 * Real.exp 4 * (R : ℝ) ^ (9 : ℕ) * Real.sqrt (Y + 4) := by ring
      -- 6개 인수 곱셈 결합!
      have hm1 := mul_le_mul hf1 hf2 (pow_nonneg hcpb_nn n) (by positivity)
      have hm2 := mul_le_mul hm1 hf3 (pow_nonneg (Nat.cast_nonneg n) _) (by positivity)
      have hm3 := mul_le_mul hm2 hf4 (pow_nonneg (Nat.cast_nonneg p) 3) (by positivity)
      have hm4 := mul_le_mul hm3 hf5 hOm_nn (by positivity)
      have hm5 := mul_le_mul hm4 hf6 (pow_nonneg hW_nn _) (by positivity)
      have hprod_eq :
          (2 : ℝ) ^ 52 * (R : ℝ) ^ (32 : ℕ) * (4 * (R : ℝ) ^ (11 : ℕ)) * (R : ℝ) ^ (24 : ℕ) *
            (R : ℝ) ^ (3 : ℕ) * (R : ℝ) *
            ((32 : ℝ) ^ 8 * Real.exp 4 * (R : ℝ) ^ (9 : ℕ) * Real.sqrt (Y + 4)) =
          C₀ * (R : ℝ) ^ (80 : ℕ) * Real.sqrt (Y + 4) := by
        dsimp only [C₀]; ring
      linarith only [hbak, hm5, hprod_eq]
    -- 5) c 의 모든 소인수 p 에 대해 합산: Y ≤ C₀ * R^81 * sqrt(Y + 4)!
    have hY_ineq : Y ≤ C₀ * (R : ℝ) ^ (81 : ℕ) * Real.sqrt (Y + 4) := by
      have hsum_log : ∑ p ∈ c.primeFactors, Real.log (p : ℝ) ≤ (R : ℝ) := by
        have h1 : ∑ p ∈ c.primeFactors, Real.log (p : ℝ) = Real.log (rad c : ℝ) := by
          dsimp only [rad]; push_cast
          rw [Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero]
        rw [h1]
        have hrc_r : (rad c : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrc_le_R
        calc Real.log (rad c : ℝ) ≤ (rad c : ℝ) :=
              by linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast rad_pos c : (0 : ℝ) < (rad c : ℝ))]
          _ ≤ (R : ℝ) := hrc_r
      calc Y = ∑ p ∈ c.primeFactors, (multiplicity p c : ℝ) * Real.log (p : ℝ) := log_eq_sum_mult_log hc_pos
        _ ≤ ∑ p ∈ c.primeFactors, (C₀ * (R : ℝ) ^ (80 : ℕ) * Real.sqrt (Y + 4)) * Real.log (p : ℝ) :=
            Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hmult_bound p hp)
              (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
        _ = (C₀ * (R : ℝ) ^ (80 : ℕ) * Real.sqrt (Y + 4)) * ∑ p ∈ c.primeFactors, Real.log (p : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (C₀ * (R : ℝ) ^ (80 : ℕ) * Real.sqrt (Y + 4)) * (R : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_log (by positivity)
        _ = C₀ * (R : ℝ) ^ (81 : ℕ) * Real.sqrt (Y + 4) := by ring
    -- 6) 4줄 제곱근 부트스트랩 마감: Y ≤ (2 * C₀^2 + 4) * R^162 ≤ K * R^162!
    have hY_final : Y ≤ (2 * C₀ ^ 2 + 4) * (R : ℝ) ^ (162 : ℕ) := by
      by_cases hY4 : Y ≤ 4
      · have hR162 : (1 : ℝ) ≤ (R : ℝ) ^ (162 : ℕ) := one_le_pow₀ (by linarith only [hRr_ge2])
        have hC0sq : (0 : ℝ) ≤ C₀ ^ 2 := sq_nonneg C₀
        nlinarith only [hY4, hR162, hC0sq]
      · push Not at hY4
        have hsq : Y ^ 2 ≤ (C₀ * (R : ℝ) ^ (81 : ℕ)) ^ 2 * (2 * Y) := by
          have h1 : Y ^ 2 ≤ (C₀ * (R : ℝ) ^ (81 : ℕ) * Real.sqrt (Y + 4)) ^ 2 :=
            pow_le_pow_left₀ hY_pos.le hY_ineq 2
          rw [mul_pow, Real.sq_sqrt (by linarith only [hY_pos])] at h1
          have hY2 : Y + 4 ≤ 2 * Y := by linarith only [hY4]
          exact le_trans h1 (mul_le_mul_of_nonneg_left hY2 (sq_nonneg _))
        have hY_le : Y ≤ 2 * C₀ ^ 2 * (R : ℝ) ^ (162 : ℕ) := by
          have h1 : Y * Y ≤ (2 * C₀ ^ 2 * (R : ℝ) ^ (162 : ℕ)) * Y := by
            have hrew : (C₀ * (R : ℝ) ^ (81 : ℕ)) ^ 2 * (2 * Y) =
                (2 * C₀ ^ 2 * (R : ℝ) ^ (162 : ℕ)) * Y := by ring
            nlinarith only [hsq, hrew]
          exact le_of_mul_le_mul_right h1 hY_pos
        have hR162_nn : (0 : ℝ) ≤ (R : ℝ) ^ (162 : ℕ) := pow_nonneg hR_pos_r.le 162
        nlinarith only [hY_le, hR162_nn]
    exact le_trans hY_final (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hR_pos_r.le 162))

/-- **따름정리 29.2 (`global_stewart_tijdeman_abc_exp`, 지수 형태 무조건부 전역 Stewart–Tijdeman 정리)**:
모든 서로소 $a + b = c$ ($1 \le a, b$)에 대해 ($\omega(a), \omega(b), \omega(c)$ 제한 0개!):
$$c \le \exp\!\left(K \cdot \operatorname{rad}(abc)^{162}\right)!$$ -/
theorem global_stewart_tijdeman_abc_exp :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → Nat.Coprime a b → a + b = c →
        (c : ℝ) ≤ Real.exp (K * (rad (a * b * c) : ℝ) ^ (162 : ℕ)) := by
  obtain ⟨K, hK_pos, hK⟩ := global_stewart_tijdeman_abc
  refine ⟨K, hK_pos, fun a b c ha hb hcop habc => ?_⟩
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  rw [← Real.exp_log hc_pos]
  exact Real.exp_le_exp.mpr (hK a b c ha hb hcop habc)

end AbcResearch
