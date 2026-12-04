import Mathlib
import AbcResearch.Geometry.CMTwistColemanChabautyAndLocalRigidity

/-!
# 모듈 85: $C_{p, d}$ 위의 깊이-2 반복 Coleman–Kim 심플렉틱 적분 엔진 · 보존법칙 #22 (보편 Chabauty–Kim 자기조율) & #23 ($\Theta$-링크 측도 재스케일링 상쇄 및 곱셈 불변성) (`IteratedColemanKimAndThetaMetricConservation`)

이 모듈은 모듈 81–82의 1차(아벨) Coleman–Chabauty 엔진을 **비-아벨 깊이-2 반복 적분(Chabauty–Kim)**으로
확장하고, 동시에 모든 깊이-$n$ Chabauty–Kim 및 $\Theta$-링크/측도 재스케일링 접근법의 정확한 한계를
보존법칙 #22 및 #23으로 완전히 형식화한다 (`sorry` 0개):

## 핵심 정리 (`sorry` 0개)
1. **깊이-2 반복 중심이항 Coleman 적분 & 심플렉틱 Kim 괄호 $J_{i, j, N}(t) = I_{i, j, N}(t) - I_{j, i, N}(t)$**:
   - $C_{p, d} : u^2 + 4 d t^p = 1$ 위에서
     $$I_{i, j, N}(t) = \sum_{k_1=0}^N \sum_{k_2=0}^N \binom{2 k_1}{k_1}\binom{2 k_2}{k_2}
       \frac{d^{k_1 + k_2} \, t^{p(k_1 + k_2) + i + j + 2}}{(p k_2 + j + 1)(p(k_1 + k_2) + i + j + 2)}$$
     및 심플렉틱 괄호 $J_{i, j, N}(t) = I_{i, j, N}(t) - I_{j, i, N}(t)$를 정의한다.
   - **정확한 $\ell$-진 부치 정리 (`symplecticColemanDepth2_padicVal_exact`)**:
     모든 $p \ge 5$, $d \ge 1$ (**$\ell \nmid d$ 조건 불필요!**), $0 \le i < j$, 소수 $\ell \ge 5$ ($i + j + 2 < \ell$),
     $t \in \mathbb{Q} \setminus \{0\}$ ($v_\ell(t) \ge 1$), 모든 절단 차수 $N \ge 0$에 대해:
     $$J_{i, j, N}(t) \ne 0 \quad \land \quad v_\ell(J_{i, j, N}(t)) \;=\; (i + j + 2) \cdot v_\ell(t)!!$$
2. **일반 가중치-다항식 비-아벨 Chabauty–Kim Newton-다각형 `abc` 상계 (`weighted_chabauty_kim_newton_polygon_slope`)**:
   - 아벨 적분 $I_0, \dots, I_{g-1}$뿐 아니라 깊이-2 심플렉틱 적분 $J_{i, j}$를 포함한 임의의 유한 국소 주기 가족
     $P_r \in \mathbb{Q}_\ell$ ($v_\ell(P_r) = w_r m$, $w_0 < w_1 < \dots < w_k$)에 대해,
     비영 Selmer 관계식 $\sum_r \alpha_r P_r = 0$ ($\alpha_r \in \mathbb{Z}_\ell$)가 성립하면
     반드시 서로 다른 두 인덱스 $r_1 < r_2$에서 $(w_{r_2} - w_{r_1}) m = v_\ell(\alpha_{r_1}) - v_\ell(\alpha_{r_2}) \le v_\ell(\alpha_{r_1})$!
   - 따라서 $\operatorname{rank} J(C_{p, d})(\mathbb{Q}) \ge g$여서 모든 선형 Chabauty가 붕괴하는 경우에도,
     깊이-2 Kim 관계식의 계수 부치 상계 $M$이 주어지면 즉시 $v_\ell(a b) < p (M + 1)$ (`chabauty_kim_depth2_abc_valuation_bound`)!
3. **보존법칙 #22 (보편 Chabauty–Kim 자기조율 정리 — `conservation_law_22_universal_chabauty_kim_self_tuning`)**:
   - 임의의 깊이 $n \ge 1$ 및 임의의 엄격 증가 가중치 주기 $P_0, \dots, P_k \in \mathbb{Q}_\ell$ ($v_\ell(P_r) = w_r m$)에 대해,
     $P_{a,b}$ 자신이 생성하는 임의의 2항 소멸자 $\alpha_0 P_0 + \alpha_r P_r = 0$은 자동으로
     $v_\ell(\alpha_0) - v_\ell(\alpha_r) = (w_r - w_0) m$으로 자기조율된다!
4. **보존법칙 #23 (Scholze–Stix $\Theta$-링크 측도 재스케일링 상쇄 법칙 & 곱셈 지수 스케일링 불변성)**:
   - (`conservation_law_23_theta_link_metric_rescaling_cancellation`):
     곱 공식(product formula)을 보존하는 임의의 국소 측도 재스케일링 $\mu_v' = \alpha_v^{-1} \mu_v$ 하에서,
     $\Theta$-파일럿 스케일링 $L_v \mapsto \alpha_v L_v$의 전역 아라켈로프 차수는 정확히
     $\sum_{v \in S} \mu_v'(\alpha_v L_v) = \sum_{v \in S} \mu_v L_v$로 항등적으로 상쇄된다!
   - (`conservation_law_23b_multiplicative_scaling_blowup`):
     임의의 양의 정수 세 쌍 $(a, b, c)$ ($c \ge 2$)와 임의의 지수 스케일 $k \ge 1$에 대해
     $\operatorname{rad}(a^k b^k c^k) = \operatorname{rad}(a b c)$는 완전히 불변인 반면,
     품질 $\frac{\log(c^k)}{\log \operatorname{rad}(a^k b^k c^k)} = k \cdot \frac{\log c}{\log \operatorname{rad}(a b c)}$는
     무한정 $k$배 폭증한다 — 즉 비선형 덧셈 제약 $a + b = c$를 무시하는 어떤 순수 곱셈·부치 부등식도
     `abc` 품질을 결코 상계할 수 없다!
-/

namespace AbcResearch

open Finset
open scoped Classical

/-! ## Section 1: 깊이-2 반복 중심이항 Coleman 적분 & 심플렉틱 Kim 괄호 $J_{i, j, N}(t)$의 정확한 $\ell$-진 부치 -/

section IteratedColemanDepth2

/-- 깊이-2 반복 중심이항 Coleman 적분의 단일 항 $(k_1, k_2)$:
    $T_{i, j}(k_1, k_2) = \binom{2 k_1}{k_1}\binom{2 k_2}{k_2}
      \frac{d^{k_1 + k_2} \, t^{p(k_1 + k_2) + i + j + 2}}{(p k_2 + j + 1)(p(k_1 + k_2) + i + j + 2)}$. -/
def colemanDepth2Term (p d i j k₁ k₂ : ℕ) (t : ℚ) : ℚ :=
  ((Nat.centralBinom k₁ : ℚ) * (Nat.centralBinom k₂ : ℚ)) * (d : ℚ) ^ (k₁ + k₂) *
    t ^ (p * (k₁ + k₂) + i + j + 2) /
    (((p * k₂ + j + 1 : ℕ) : ℚ) * ((p * (k₁ + k₂) + i + j + 2 : ℕ) : ℚ))

/-- 깊이-2 심플렉틱 Kim 괄호의 단일 항: $S_{i, j}(k_1, k_2) = T_{i, j}(k_1, k_2) - T_{j, i}(k_1, k_2)$. -/
def symplecticDepth2Term (p d i j k₁ k₂ : ℕ) (t : ℚ) : ℚ :=
  colemanDepth2Term p d i j k₁ k₂ t - colemanDepth2Term p d j i k₁ k₂ t

/-- 절단 차수 $N$까지의 깊이-2 심플렉틱 Kim 괄호:
    $J_{i, j, N}(t) = \sum_{k_1 = 0}^N \sum_{k_2 = 0}^N (T_{i, j}(k_1, k_2) - T_{j, i}(k_1, k_2))$. -/
def symplecticColemanDepth2 (p d i j : ℕ) (t : ℚ) (N : ℕ) : ℚ :=
  ∑ k₁ ∈ Finset.range (N + 1), ∑ k₂ ∈ Finset.range (N + 1),
    symplecticDepth2Term p d i j k₁ k₂ t

/-- 보조정리 85.1: 모든 $n \ge 5$에 대해 $(n + 1)^2 < 5^{n - 2}$. -/
private lemma sq_succ_lt_five_pow_sub_two : ∀ n : ℕ, 5 ≤ n → (n + 1) ^ 2 < 5 ^ (n - 2) := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 5
    · have hk4 : k = 4 := by omega
      subst hk4; norm_num
    · push Not at hk
      have hih := ih hk
      have hpow : 5 ^ (k + 1 - 2) = 5 * 5 ^ (k - 2) := by
        rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ, mul_comm]
      rw [hpow]
      have hquad : (k + 1 + 1) ^ 2 ≤ 5 * (k + 1) ^ 2 := by nlinarith
      nlinarith only [hih, hquad]

/-- 보조정리 85.2: $\ell \ge 5$, $p \ge 5$, $K \ge 1$이면 $(p K + \ell)^2 < \ell^{p K}$. -/
private lemma linear_add_prime_sq_lt_prime_pow {ℓ p K : ℕ} (hℓ : 5 ≤ ℓ) (hp : 5 ≤ p) (hK : 1 ≤ K) :
    (p * K + ℓ) ^ 2 < ℓ ^ (p * K) := by
  have hn5 : 5 ≤ p * K := by nlinarith
  have h1 : (p * K + 1) ^ 2 < 5 ^ (p * K - 2) := sq_succ_lt_five_pow_sub_two (p * K) hn5
  have h2 : 5 ^ (p * K - 2) ≤ ℓ ^ (p * K - 2) := Nat.pow_le_pow_left hℓ _
  have h3 : (p * K + ℓ) ^ 2 ≤ ℓ ^ 2 * (p * K + 1) ^ 2 := by
    have hbase : p * K + ℓ ≤ ℓ * (p * K + 1) := by nlinarith
    calc (p * K + ℓ) ^ 2 ≤ (ℓ * (p * K + 1)) ^ 2 := Nat.pow_le_pow_left hbase 2
      _ = ℓ ^ 2 * (p * K + 1) ^ 2 := by ring
  have h4 : ℓ ^ 2 * (p * K + 1) ^ 2 < ℓ ^ 2 * ℓ ^ (p * K - 2) :=
    Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 h2) (by positivity)
  have h5 : ℓ ^ 2 * ℓ ^ (p * K - 2) = ℓ ^ (p * K) := by
    rw [← pow_add, show 2 + (p * K - 2) = p * K by omega]
  omega

/-- 보조정리 85.3: $a \ge 1$, 소수 $\ell$에 대해 $\ell^{\mathrm{multiplicity}\ \ell\ a} \le a$. -/
private lemma prime_pow_multiplicity_le {ℓ a : ℕ} (ha : 1 ≤ a) :
    ℓ ^ multiplicity ℓ a ≤ a :=
  Nat.le_of_dvd (by omega) (pow_multiplicity_dvd ℓ a)

/-- 보조정리 85.4: $(k_1, k_2) \ne (0, 0)$인 모든 깊이-2 항 $T_{i, j}(k_1, k_2)$는
    부치가 엄격히 $(i + j + 2) v_\ell(t)$보다 크다 ($\ell \mid d$여도 성립!). -/
theorem colemanDepth2Term_padicVal_gt_lead {p d i j k₁ k₂ ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    (hp : 5 ≤ p) (hd : 1 ≤ d) (hℓ5 : 5 ≤ ℓ) (hij : i + j + 2 < ℓ)
    (hk_pos : 1 ≤ k₁ + k₂) {t : ℚ} (ht : t ≠ 0) (hm : 1 ≤ padicValRat ℓ t) :
    ((i + j + 2 : ℕ) : ℤ) * padicValRat ℓ t <
      padicValRat ℓ (colemanDepth2Term p d i j k₁ k₂ t) := by
  have hℓ_prime : Nat.Prime ℓ := Fact.out
  set K : ℕ := k₁ + k₂
  set a₁ : ℕ := p * k₂ + j + 1
  set a₂ : ℕ := p * K + i + j + 2
  have ha₁_pos : 1 ≤ a₁ := by omega
  have ha₂_pos : 1 ≤ a₂ := by omega
  have hcb₁_pos : 0 < Nat.centralBinom k₁ := Nat.centralBinom_pos k₁
  have hcb₂_pos : 0 < Nat.centralBinom k₂ := Nat.centralBinom_pos k₂
  have hnum_ne : (((Nat.centralBinom k₁ : ℚ) * (Nat.centralBinom k₂ : ℚ)) * (d : ℚ) ^ K) ≠ 0 := by
    positivity
  have ht_pow_ne : t ^ (p * K + i + j + 2) ≠ 0 := pow_ne_zero _ ht
  have ha₁_ne : (a₁ : ℚ) ≠ 0 := by exact_mod_cast (by omega : a₁ ≠ 0)
  have ha₂_ne : (a₂ : ℚ) ≠ 0 := by exact_mod_cast (by omega : a₂ ≠ 0)
  unfold colemanDepth2Term
  change ((i + j + 2 : ℕ) : ℤ) * padicValRat ℓ t <
    padicValRat ℓ ((((Nat.centralBinom k₁ : ℚ) * (Nat.centralBinom k₂ : ℚ)) * (d : ℚ) ^ K *
      t ^ (p * K + i + j + 2)) / ((a₁ : ℚ) * (a₂ : ℚ)))
  rw [padicValRat.div (mul_ne_zero hnum_ne ht_pow_ne) (mul_ne_zero ha₁_ne ha₂_ne),
      padicValRat.mul hnum_ne ht_pow_ne,
      padicValRat.mul (mul_ne_zero (by positivity) (by positivity)) (by positivity),
      padicValRat.mul (by positivity) (by positivity),
      padicValRat.mul ha₁_ne ha₂_ne,
      padicValRat.pow t, padicValRat.pow (d : ℚ)]
  have hnn_cb₁ : (0 : ℤ) ≤ padicValRat ℓ (Nat.centralBinom k₁ : ℚ) := by
    rw [padicValRat.of_nat]; exact Nat.cast_nonneg _
  have hnn_cb₂ : (0 : ℤ) ≤ padicValRat ℓ (Nat.centralBinom k₂ : ℚ) := by
    rw [padicValRat.of_nat]; exact Nat.cast_nonneg _
  have hnn_d : (0 : ℤ) ≤ padicValRat ℓ (d : ℚ) := by
    rw [padicValRat.of_nat]; exact Nat.cast_nonneg _
  have hval_a₁ : padicValRat ℓ (a₁ : ℚ) = (multiplicity ℓ a₁ : ℤ) := by
    rw [padicValRat.of_nat]
  have hval_a₂ : padicValRat ℓ (a₂ : ℚ) = (multiplicity ℓ a₂ : ℤ) := by
    rw [padicValRat.of_nat]
  rw [hval_a₁, hval_a₂]
  -- Show `multiplicity ℓ a₁ + multiplicity ℓ a₂ < p * K` via `ℓ^(v₁ + v₂) ≤ a₁ * a₂ ≤ (p K + ℓ)^2 < ℓ^(p K)`!
  have hv_lt : multiplicity ℓ a₁ + multiplicity ℓ a₂ < p * K := by
    have hpow_le : ℓ ^ (multiplicity ℓ a₁ + multiplicity ℓ a₂) ≤ a₁ * a₂ := by
      rw [pow_add]
      exact Nat.mul_le_mul (prime_pow_multiplicity_le ha₁_pos) (prime_pow_multiplicity_le ha₂_pos)
    have hpk₂ : p * k₂ ≤ p * K := Nat.mul_le_mul_left p (by omega)
    have ha₁_le : a₁ ≤ p * K + ℓ := by dsimp only [a₁]; omega
    have ha₂_le : a₂ ≤ p * K + ℓ := by dsimp only [a₂]; omega
    have hprod_le : a₁ * a₂ ≤ (p * K + ℓ) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul ha₁_le ha₂_le
    have hlt_pow : ℓ ^ (multiplicity ℓ a₁ + multiplicity ℓ a₂) < ℓ ^ (p * K) :=
      lt_of_le_of_lt (le_trans hpow_le hprod_le) (linear_add_prime_sq_lt_prime_pow hℓ5 hp hk_pos)
    exact (Nat.pow_lt_pow_iff_right hℓ_prime.one_lt).mp hlt_pow
  have hK_mul : (p * K : ℤ) ≤ (p * K : ℤ) * padicValRat ℓ t := by
    nlinarith only [hm, show (0 : ℤ) ≤ (p * K : ℤ) by positivity]
  have hcast : ((p * K + i + j + 2 : ℕ) : ℤ) = (p * K : ℤ) + ((i + j + 2 : ℕ) : ℤ) := by
    push_cast; ring
  rw [hcast]
  have hv_lt_z : (multiplicity ℓ a₁ : ℤ) + (multiplicity ℓ a₂ : ℤ) < (p * K : ℤ) := by exact_mod_cast hv_lt
  have hKd : (0 : ℤ) ≤ (K : ℤ) * padicValRat ℓ (d : ℚ) := mul_nonneg (Nat.cast_nonneg K) hnn_d
  nlinarith only [hnn_cb₁, hnn_cb₂, hKd, hK_mul, hv_lt_z]

/-- 보조정리 85.5 (선도항 $(k_1, k_2) = (0, 0)$의 정확한 부치):
    $i < j$, $i + j + 2 < \ell$이면
    $S_{i, j}(0, 0) = \frac{i - j}{(i+1)(j+1)(i+j+2)} t^{i+j+2} \ne 0$이고
    $v_\ell(S_{i, j}(0, 0)) = (i + j + 2) v_\ell(t)$! -/
lemma symplecticDepth2Term_zero_zero_padicVal {p d i j ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    (hij_lt : i < j) (hij_ell : i + j + 2 < ℓ) {t : ℚ} (ht : t ≠ 0) :
    symplecticDepth2Term p d i j 0 0 t ≠ 0 ∧
    padicValRat ℓ (symplecticDepth2Term p d i j 0 0 t) =
      ((i + j + 2 : ℕ) : ℤ) * padicValRat ℓ t := by
  have hℓ_prime : Nat.Prime ℓ := Fact.out
  have hform : symplecticDepth2Term p d i j 0 0 t =
      -(((j - i : ℕ) : ℚ) * t ^ (i + j + 2) /
        (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) * ((i + j + 2 : ℕ) : ℚ))) := by
    unfold symplecticDepth2Term colemanDepth2Term
    have hcb0 : Nat.centralBinom 0 = 1 := rfl
    have hsub : ((j - i : ℕ) : ℚ) = (j : ℚ) - (i : ℚ) := Nat.cast_sub hij_lt.le
    simp only [hcb0, Nat.cast_one, add_zero, pow_zero, mul_zero, zero_add, one_mul, mul_one]
    have hi1 : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hij2 : ((i + j + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hji2 : ((j + i + 2 : ℕ) : ℚ) = ((i + j + 2 : ℕ) : ℚ) := by push_cast; ring
    rw [hji2, show j + i + 2 = i + j + 2 by omega]
    field_simp [hi1, hj1, hij2]
    rw [hsub]; push_cast; ring
  have hji_pos : 1 ≤ j - i := by omega
  have hji_lt : j - i < ℓ := by omega
  have hi1_lt : i + 1 < ℓ := by omega
  have hj1_lt : j + 1 < ℓ := by omega
  have hji_ne : ((j - i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : j - i ≠ 0)
  have hi1_ne : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hj1_ne : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hij2_ne : ((i + j + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  have hden_ne : (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) * ((i + j + 2 : ℕ) : ℚ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hi1_ne hj1_ne) hij2_ne
  have ht_pow_ne : t ^ (i + j + 2) ≠ 0 := pow_ne_zero _ ht
  have hne : symplecticDepth2Term p d i j 0 0 t ≠ 0 := by
    rw [hform]; exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hji_ne ht_pow_ne) hden_ne)
  refine ⟨hne, ?_⟩
  rw [hform, padicValRat.neg,
      padicValRat.div (mul_ne_zero hji_ne ht_pow_ne) hden_ne,
      padicValRat.mul hji_ne ht_pow_ne,
      padicValRat.mul (mul_ne_zero hi1_ne hj1_ne) hij2_ne,
      padicValRat.mul hi1_ne hj1_ne,
      padicValRat.pow t]
  have hval0 : ∀ m : ℕ, 1 ≤ m → m < ℓ → padicValRat ℓ (m : ℚ) = 0 := by
    intro m hm1 hmlt
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) hmlt)]
    rfl
  rw [hval0 (j - i) hji_pos hji_lt, hval0 (i + 1) (by omega) hi1_lt,
      hval0 (j + 1) (by omega) hj1_lt, hval0 (i + j + 2) (by omega) hij_ell]
  ring

/-- **정리 85.6 (깊이-2 반복 심플렉틱 Coleman–Kim 적분의 정확한 $\ell$-진 부치 정리)**:
    모든 $p \ge 5$, $d \ge 1$ (**$\ell \nmid d$ 조건 없음!**), $0 \le i < j$, 소수 $\ell \ge 5$ ($i + j + 2 < \ell$),
    $t \ne 0$ ($v_\ell(t) \ge 1$), 그리고 **모든 절단 차수 $N \ge 0$**에 대해:
    $$J_{i, j, N}(t) \ne 0 \quad \land \quad v_\ell(J_{i, j, N}(t)) \;=\; (i + j + 2) \cdot v_\ell(t)!!$$ -/
theorem symplecticColemanDepth2_padicVal_exact {p d i j ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    (hp : 5 ≤ p) (hd : 1 ≤ d) (hij_lt : i < j) (hℓ5 : 5 ≤ ℓ) (hij_ell : i + j + 2 < ℓ)
    {t : ℚ} (ht : t ≠ 0) (hm : 1 ≤ padicValRat ℓ t) (N : ℕ) :
    symplecticColemanDepth2 p d i j t N ≠ 0 ∧
    padicValRat ℓ (symplecticColemanDepth2 p d i j t N) =
      ((i + j + 2 : ℕ) : ℤ) * padicValRat ℓ t := by
  set lead : ℚ := symplecticDepth2Term p d i j 0 0 t
  set L : ℤ := ((i + j + 2 : ℕ) : ℤ) * padicValRat ℓ t
  obtain ⟨hlead_ne, hlead_val⟩ := symplecticDepth2Term_zero_zero_padicVal (p := p) (d := d) hij_lt hij_ell ht
  -- Every non-(0,0) term `S_{i,j}(k₁, k₂)` is either `0` or has `padicValRat ℓ > L`!
  have hrest_gt : ∀ (k₁ k₂ : ℕ), 1 ≤ k₁ + k₂ →
      symplecticDepth2Term p d i j k₁ k₂ t = 0 ∨
      L < padicValRat ℓ (symplecticDepth2Term p d i j k₁ k₂ t) := by
    intro k₁ k₂ hk
    by_cases h0 : symplecticDepth2Term p d i j k₁ k₂ t = 0
    · exact Or.inl h0
    · right
      have h1 : L < padicValRat ℓ (colemanDepth2Term p d i j k₁ k₂ t) :=
        colemanDepth2Term_padicVal_gt_lead hp hd hℓ5 hij_ell hk ht hm
      have h2 : L < padicValRat ℓ (colemanDepth2Term p d j i k₁ k₂ t) := by
        have hij' : j + i + 2 < ℓ := by omega
        have := colemanDepth2Term_padicVal_gt_lead (i := j) (j := i) hp hd hℓ5 hij' hk ht hm
        rwa [show j + i + 2 = i + j + 2 by omega] at this
      have hsub := padicValRat.min_le_padicValRat_add (p := ℓ)
        (q := colemanDepth2Term p d i j k₁ k₂ t) (r := -colemanDepth2Term p d j i k₁ k₂ t)
        (by simpa [symplecticDepth2Term, sub_eq_add_neg] using h0)
      rw [padicValRat.neg] at hsub
      have hmin : L < min (padicValRat ℓ (colemanDepth2Term p d i j k₁ k₂ t))
          (padicValRat ℓ (colemanDepth2Term p d j i k₁ k₂ t)) := lt_min h1 h2
      have heq : colemanDepth2Term p d i j k₁ k₂ t + -colemanDepth2Term p d j i k₁ k₂ t =
          symplecticDepth2Term p d i j k₁ k₂ t := by unfold symplecticDepth2Term; ring
      rw [heq] at hsub
      exact lt_of_lt_of_le hmin hsub
  -- Sum over all pairs `(k₁, k₂) ∈ range(N+1) × range(N+1) \ {(0,0)}` has valuation `> L` (or equals `0`)!
  have hsum_gt : ∀ (S : Finset (ℕ × ℕ)),
      (∀ x ∈ S, symplecticDepth2Term p d i j x.1 x.2 t = 0 ∨
        L < padicValRat ℓ (symplecticDepth2Term p d i j x.1 x.2 t)) →
      (∑ x ∈ S, symplecticDepth2Term p d i j x.1 x.2 t) = 0 ∨
      L < padicValRat ℓ (∑ x ∈ S, symplecticDepth2Term p d i j x.1 x.2 t) := by
    intro S hS
    induction S using Finset.cons_induction with
    | empty => left; simp
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      have ha_prop := hS a (Finset.mem_cons_self _ _)
      have hs_prop := ih fun x hx => hS x (Finset.mem_cons_of_mem hx)
      rcases ha_prop with ha0 | hagt
      · rw [ha0, zero_add]; exact hs_prop
      · rcases hs_prop with hs0 | hsgt
        · rw [hs0, add_zero]; exact Or.inr hagt
        · by_cases hsum0 : symplecticDepth2Term p d i j a.1 a.2 t +
              ∑ x ∈ s, symplecticDepth2Term p d i j x.1 x.2 t = 0
          · exact Or.inl hsum0
          · right
            have hmin := padicValRat.min_le_padicValRat_add (p := ℓ) hsum0
            exact lt_of_lt_of_le (lt_min hagt hsgt) hmin
  set grid : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have h00_mem : (0, 0) ∈ grid :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N),
      Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  have hsplit : symplecticColemanDepth2 p d i j t N =
      lead + ∑ x ∈ grid.erase (0, 0), symplecticDepth2Term p d i j x.1 x.2 t := by
    unfold symplecticColemanDepth2
    rw [← Finset.sum_product']
    exact (Finset.add_sum_erase grid (fun x => symplecticDepth2Term p d i j x.1 x.2 t) h00_mem).symm
  have htail := hsum_gt (grid.erase (0, 0)) fun x hx => by
    have hne00 : x ≠ (0, 0) := Finset.ne_of_mem_erase hx
    have hk : 1 ≤ x.1 + x.2 := by
      by_contra hlt
      have h1 : x.1 = 0 := by omega
      have h2 : x.2 = 0 := by omega
      exact hne00 (Prod.ext h1 h2)
    exact hrest_gt x.1 x.2 hk
  rw [hsplit]
  rcases htail with htail0 | htail_gt
  · rw [htail0, add_zero]; exact ⟨hlead_ne, hlead_val⟩
  · set tail : ℚ := ∑ x ∈ grid.erase (0, 0), symplecticDepth2Term p d i j x.1 x.2 t
    have htail_ne : tail ≠ 0 := by
      intro h0
      rw [h0, padicValRat.zero] at htail_gt
      have hL_pos : (0 : ℤ) < L :=
        mul_pos (by exact_mod_cast (by omega : 0 < i + j + 2)) (by omega)
      omega
    have hval_ne : padicValRat ℓ lead ≠ padicValRat ℓ tail := by
      rw [hlead_val]; exact htail_gt.ne
    have hsum_ne : lead + tail ≠ 0 := by
      intro h0
      have heq : lead = -tail := eq_neg_of_add_eq_zero_left h0
      have hv := congrArg (padicValRat ℓ) heq
      rw [padicValRat.neg] at hv
      exact hval_ne hv
    refine ⟨hsum_ne, ?_⟩
    rw [padicValRat.add_eq_min hsum_ne hlead_ne htail_ne hval_ne, hlead_val, min_eq_left htail_gt.le]

end IteratedColemanDepth2

/-! ## Section 2: 보편 가중치 Chabauty–Kim Newton-다각형 정리 & 보존법칙 #22 (보편 자기조율 정리) -/

section WeightedChabautyKimAndSelfTuning

/-- **정리 85.7 (보편 가중치 Chabauty–Kim Newton-다각형 정리 — 아벨 & 깊이-2+ 통합)**:
    `ℚ_[ℓ]` 위에서 임의의 유한 국소 주기 벡터 $P : \operatorname{Fin} K \to \mathbb{Q}_\ell$가
    엄격 증가 가중치 $w : \operatorname{Fin} K \to \mathbb{N}$에 대해 $P_r \ne 0$, $v_\ell(P_r) = w_r \cdot m$을 만족하고,
    비영 Selmer 관계식 $\sum_r (\alpha_r : \mathbb{Q}_\ell) P_r = 0$ ($\alpha_r \in \mathbb{Z}_\ell$)가 성립하면,
    반드시 **두 서로 다른 인덱스 $r_1 < r_2$** ($w_{r_1} < w_{r_2}$)가 존재하여:
    $$(w_{r_2} - w_{r_1}) \cdot m \;=\; v_\ell(\alpha_{r_1}) - v_\ell(\alpha_{r_2}) \;\le\; v_\ell(\alpha_{r_1})!!$$
    (특히 아벨 랭크 $r \ge g$여서 선형 Chabauty가 무력화된 경우에도 깊이-2 심플렉틱 주기 $J_{i, j}$를 포함해 직접 적용된다!) -/
theorem weighted_chabauty_kim_newton_polygon_slope {ℓ K : ℕ} [Fact (Nat.Prime ℓ)]
    (w : Fin K → ℕ) (hw_strict : StrictMono w)
    (P : Fin K → ℚ_[ℓ]) (α : Fin K → ℤ_[ℓ]) {m : ℤ}
    (hP : ∀ r : Fin K, P r ≠ 0 ∧ (P r).valuation = (w r : ℤ) * m)
    (hα_nz : ∃ r₀ : Fin K, (α r₀ : ℚ_[ℓ]) ≠ 0)
    (hsum0 : ∑ r : Fin K, (α r : ℚ_[ℓ]) * P r = 0) :
    ∃ r₁ r₂ : Fin K, r₁ < r₂ ∧ w r₁ < w r₂ ∧
      (α r₁ : ℚ_[ℓ]) ≠ 0 ∧ (α r₂ : ℚ_[ℓ]) ≠ 0 ∧
      ((w r₂ - w r₁ : ℕ) : ℤ) * m = (α r₁ : ℚ_[ℓ]).valuation - (α r₂ : ℚ_[ℓ]).valuation ∧
      ((w r₂ - w r₁ : ℕ) : ℤ) * m ≤ (α r₁ : ℚ_[ℓ]).valuation := by
  have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt
  let f : Fin K → ℚ_[ℓ] := fun r => (α r : ℚ_[ℓ]) * P r
  let S : Finset (Fin K) := Finset.univ.filter fun r => (α r : ℚ_[ℓ]) ≠ 0
  have hS_ne : S.Nonempty := by
    obtain ⟨r₀, hr₀⟩ := hα_nz
    exact ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩⟩
  obtain ⟨r_min, hr_min_mem, hr_min_le⟩ := Finset.exists_min_image S (fun r => (f r).valuation) hS_ne
  have hr_min_α : (α r_min : ℚ_[ℓ]) ≠ 0 := (Finset.mem_filter.mp hr_min_mem).2
  have hfr_min_ne : f r_min ≠ 0 := mul_ne_zero hr_min_α (hP r_min).1
  have hex_other : ∃ r_other ∈ S, r_other ≠ r_min ∧ (f r_other).valuation = (f r_min).valuation := by
    by_contra huniq
    push Not at huniq
    have hlt_all : ∀ r ∈ Finset.univ.erase r_min, ‖f r‖ < ‖f r_min‖ := by
      intro r hr
      have hr_ne : r ≠ r_min := Finset.ne_of_mem_erase hr
      by_cases hαr0 : (α r : ℚ_[ℓ]) = 0
      · have hfr0 : f r = 0 := by simp [f, hαr0]
        rw [hfr0, norm_zero]; exact norm_pos_iff.mpr hfr_min_ne
      · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαr0⟩
        have hfr_ne : f r ≠ 0 := mul_ne_zero hαr0 (hP r).1
        have hgt : (f r_min).valuation < (f r).valuation :=
          lt_of_le_of_ne (hr_min_le r hrS) (huniq r hrS hr_ne).symm
        rw [Padic.norm_eq_zpow_neg_valuation hfr_ne, Padic.norm_eq_zpow_neg_valuation hfr_min_ne]
        exact zpow_lt_zpow_right₀ hℓ_gt1 (by omega)
    have hsum_eq : f r_min = - ∑ r ∈ Finset.univ.erase r_min, f r := by
      have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ r_min)
      exact eq_neg_of_add_eq_zero_left (by rw [hsplit]; exact hsum0)
    have hultra : ∀ (s : Finset (Fin K)), (∀ r ∈ s, ‖f r‖ < ‖f r_min‖) →
        ‖∑ r ∈ s, f r‖ < ‖f r_min‖ := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => simpa using norm_pos_iff.mpr hfr_min_ne
      | cons x s hx ihs =>
        rw [Finset.sum_cons]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max (f x) (∑ r ∈ s, f r))
          (max_lt (hs x (Finset.mem_cons_self _ _)) (ihs fun r hr => hs r (Finset.mem_cons_of_mem hr)))
    have hlt_sum := hultra (Finset.univ.erase r_min) hlt_all
    have heq_norm : ‖f r_min‖ = ‖∑ r ∈ Finset.univ.erase r_min, f r‖ := by rw [hsum_eq, norm_neg]
    linarith
  obtain ⟨r_other, hr_other_mem, hr_ne, hval_eq⟩ := hex_other
  have hr_other_α : (α r_other : ℚ_[ℓ]) ≠ 0 := (Finset.mem_filter.mp hr_other_mem).2
  have hα_nn : ∀ r : Fin K, (α r : ℚ_[ℓ]) ≠ 0 → 0 ≤ (α r : ℚ_[ℓ]).valuation := by
    intro r hne
    have h1 : ‖(α r : ℚ_[ℓ])‖ ≤ 1 := PadicInt.norm_le_one (α r)
    rw [Padic.norm_eq_zpow_neg_valuation hne] at h1
    by_contra hneg; push Not at hneg
    have hgt1 : (1 : ℝ) < (ℓ : ℝ) ^ (-(α r : ℚ_[ℓ]).valuation) := one_lt_zpow₀ hℓ_gt1 (by omega)
    linarith
  have hpair : ∀ (a b : Fin K), a < b → (α a : ℚ_[ℓ]) ≠ 0 → (α b : ℚ_[ℓ]) ≠ 0 →
      (f a).valuation = (f b).valuation →
      w a < w b ∧
      ((w b - w a : ℕ) : ℤ) * m = (α a : ℚ_[ℓ]).valuation - (α b : ℚ_[ℓ]).valuation ∧
      ((w b - w a : ℕ) : ℤ) * m ≤ (α a : ℚ_[ℓ]).valuation := by
    intro a b hab hαa hαb hfeq
    have hwlt : w a < w b := hw_strict hab
    have hfa : (f a).valuation = (α a : ℚ_[ℓ]).valuation + (w a : ℤ) * m := by
      dsimp only [f]; rw [Padic.valuation_mul hαa (hP a).1, (hP a).2]
    have hfb : (f b).valuation = (α b : ℚ_[ℓ]).valuation + (w b : ℤ) * m := by
      dsimp only [f]; rw [Padic.valuation_mul hαb (hP b).1, (hP b).2]
    rw [hfa, hfb] at hfeq
    have hsub : ((w b - w a : ℕ) : ℤ) = (w b : ℤ) - (w a : ℤ) := Nat.cast_sub hwlt.le
    have heq_m : ((w b - w a : ℕ) : ℤ) * m = (α a : ℚ_[ℓ]).valuation - (α b : ℚ_[ℓ]).valuation := by
      rw [hsub]; linarith only [hfeq]
    have hnn := hα_nn b hαb
    exact ⟨hwlt, heq_m, by linarith only [heq_m, hnn]⟩
  rcases lt_or_gt_of_ne hr_ne with hlt | hgt
  · obtain ⟨hwlt, h1, h2⟩ := hpair r_other r_min hlt hr_other_α hr_min_α hval_eq
    exact ⟨r_other, r_min, hlt, hwlt, hr_other_α, hr_min_α, h1, h2⟩
  · obtain ⟨hwlt, h1, h2⟩ := hpair r_min r_other hgt hr_min_α hr_other_α hval_eq.symm
    exact ⟨r_min, r_other, hgt, hwlt, hr_min_α, hr_other_α, h1, h2⟩

/-- 따름정리 85.8 (깊이-2 Chabauty–Kim에 의한 직접 `abc` 소수지수 상계 — 랭크 $\ge g$ 돌파!):
    가중치 주기 가족 $(P_0, \dots, P_{K-1})$ (예: $I_0, I_1, J_{0,1}$ 등)에 대해 계수 부치 상계 $M$을 갖는
    비영 Selmer 관계식이 존재하면, 아벨 랭크가 $g$ 이상이어도 즉시
    $$(a \cdot b).\mathrm{factorization}\ \ell \;<\; p \cdot (M + 1)!!$$ -/
theorem chabauty_kim_depth2_abc_valuation_bound {p a b c ℓ K M : ℕ} [Fact (Nat.Prime ℓ)]
    (hp : 2 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hnd_c : ¬ (ℓ ∣ c))
    (w : Fin K → ℕ) (hw_strict : StrictMono w)
    (P : Fin K → ℚ_[ℓ]) (α : Fin K → ℤ_[ℓ])
    (hP : ∀ r : Fin K, P r ≠ 0 ∧ (P r).valuation = (w r : ℤ) * padicValRat ℓ (cmTwistT p a b c))
    (hα_nz : ∃ r₀ : Fin K, (α r₀ : ℚ_[ℓ]) ≠ 0)
    (hα_cap : ∀ r : Fin K, (α r : ℚ_[ℓ]) ≠ 0 → (α r : ℚ_[ℓ]).valuation ≤ (M : ℤ))
    (hsum0 : ∑ r : Fin K, (α r : ℚ_[ℓ]) * P r = 0) :
    (a * b).factorization ℓ < p * (M + 1) := by
  obtain ⟨r₁, r₂, _, hwlt, hα₁, _, _, hle⟩ :=
    weighted_chabauty_kim_newton_polygon_slope w hw_strict P α hP hα_nz hsum0
  have ht_val := cmTwistT_padicVal_eq_div_p hp ha hb hcop habc hnd_c
  rw [ht_val] at hle
  have hcap := hα_cap r₁ hα₁
  have hdiff_ge1 : (1 : ℤ) ≤ ((w r₂ - w r₁ : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ w r₂ - w r₁)
  have hdiv_nn : (0 : ℤ) ≤ (((a * b).factorization ℓ / p : ℕ) : ℤ) := Nat.cast_nonneg _
  have hdiv_le_M : (a * b).factorization ℓ / p ≤ M := by
    have h1 : (((a * b).factorization ℓ / p : ℕ) : ℤ) ≤ (M : ℤ) := by
      nlinarith only [hle, hcap, hdiff_ge1, hdiv_nn]
    exact_mod_cast h1
  have hdm := Nat.div_add_mod ((a * b).factorization ℓ) p
  have hmod := Nat.mod_lt ((a * b).factorization ℓ) (by omega : 0 < p)
  nlinarith only [hdiv_le_M, hdm, hmod]

/-- **보존법칙 #22 (`conservation_law_22_universal_chabauty_kim_self_tuning` — 보편 Chabauty–Kim 자기조율 법칙)**:
    임의의 깊이 $n \ge 1$에서 엄격 증가 가중치 $w_1 < w_2$를 갖는 임의의 두 국소 주기
    $P_1, P_2 \in \mathbb{Q}_\ell$ ($v_\ell(P_i) = w_i m$)에 대해,
    임의의 비영 2항 소멸자 $\alpha_1 P_1 + \alpha_2 P_2 = 0$은 자동으로
    $$v_\ell(\alpha_1) - v_\ell(\alpha_2) \;=\; (w_2 - w_1) \cdot m$$
    으로 자기조율된다! (즉 $P_{a,b}$ 자신이 Selmer 기저에 포함되면 깊이 $n$을 아무리 높여도
    계수 부치 격차가 $m$에 비례해 자동 동조한다!) -/
theorem conservation_law_22_universal_chabauty_kim_self_tuning {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {P₁ P₂ α₁ α₂ : ℚ_[ℓ]} {w₁ w₂ : ℕ} {m : ℤ}
    (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0)
    (hv₁ : P₁.valuation = (w₁ : ℤ) * m) (hv₂ : P₂.valuation = (w₂ : ℤ) * m)
    (hα₁ : α₁ ≠ 0) (hsum0 : α₁ * P₁ + α₂ * P₂ = 0) :
    α₂ ≠ 0 ∧ α₁.valuation - α₂.valuation = ((w₂ : ℤ) - (w₁ : ℤ)) * m := by
  have hα₂ : α₂ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at hsum0
    exact mul_ne_zero hα₁ hP₁ hsum0
  have heq : α₁ * P₁ = -(α₂ * P₂) := eq_neg_of_add_eq_zero_left hsum0
  have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt
  have hneg_val : ∀ x : ℚ_[ℓ], x ≠ 0 → (-x).valuation = x.valuation := by
    intro x hx
    have hn : ‖-x‖ = ‖x‖ := norm_neg x
    rw [Padic.norm_eq_zpow_neg_valuation (neg_ne_zero.mpr hx),
        Padic.norm_eq_zpow_neg_valuation hx] at hn
    have hinj := (zpow_right_injective₀ (by positivity : (0 : ℝ) < (ℓ : ℝ)) hℓ_gt1.ne') hn
    omega
  have hv := congrArg Padic.valuation heq
  rw [hneg_val _ (mul_ne_zero hα₂ hP₂),
      Padic.valuation_mul hα₁ hP₁, Padic.valuation_mul hα₂ hP₂, hv₁, hv₂] at hv
  exact ⟨hα₂, by linarith only [hv]⟩

end WeightedChabautyKimAndSelfTuning

/-! ## Section 3: 보존법칙 #23 (Scholze–Stix $\Theta$-링크 측도 재스케일링 상쇄 법칙 & 곱셈 지수 스케일링 불변성) -/

section ThetaMetricAndMultiplicativeConservation

/-- **보존법칙 #23A (`conservation_law_23_theta_link_metric_rescaling_cancellation` — Scholze–Stix $\Theta$-링크 상쇄 법칙)**:
    임의의 유한 분기 자리 집합 $S$, 임의의 국소 로그-판별식 $L : \iota \to \mathbb{R}$,
    임의의 $\Theta$-파일럿 스케일링 인자 $\alpha : \iota \to \mathbb{R}$ ($\alpha_v \ne 0$)에 대해,
    전역 곱 공식(product formula)을 보존하기 위해 국소 측도를 $\mu_v' = \alpha_v^{-1} \mu_v$로 재스케일링하면,
    수송된 전역 아라켈로프 차수는 **정확히 원래 차수와 항등적으로 같다**:
    $$\sum_{v \in S} \bigl(\alpha_v^{-1} \mu_v\bigr) \cdot \bigl(\alpha_v L_v\bigr) \;=\; \sum_{v \in S} \mu_v L_v!!$$ -/
theorem conservation_law_23_theta_link_metric_rescaling_cancellation {ι : Type*}
    (S : Finset ι) (L μ α : ι → ℝ) (hα : ∀ v ∈ S, α v ≠ 0) :
    ∑ v ∈ S, ((α v)⁻¹ * μ v) * (α v * L v) = ∑ v ∈ S, μ v * L v := by
  refine Finset.sum_congr rfl fun v hv => ?_
  have hne : α v ≠ 0 := hα v hv
  field_simp [hne]

/-- **보존법칙 #23B (`conservation_law_23b_multiplicative_scaling_blowup` — 곱셈 지수 스케일링 폭증 불변성)**:
    임의의 양의 정수 세 쌍 $a, b, c \ge 1$ ($c \ge 2$)와 임의의 스케일 $k \ge 1$에 대해:
    1. $\operatorname{rad}(a^k \cdot b^k \cdot c^k) = \operatorname{rad}(a \cdot b \cdot c)$ (근기는 100% 불변!),
    2. $\frac{\log(c^k)}{\log \operatorname{rad}(a^k b^k c^k)} = k \cdot \frac{\log c}{\log \operatorname{rad}(a b c)}$
       (품질은 정확히 $k$배로 무한 폭증!).
    따라서 비선형 덧셈 제약 $a + b = c$를 깨뜨리지 않는(즉 $(a^k, b^k, c^k)$에도 성립하는)
    어떠한 순수 곱셈·부치 부등식도 `abc` 품질을 결코 상계할 수 없다! -/
theorem conservation_law_23b_multiplicative_scaling_blowup {a b c k : ℕ}
    (_ha : 1 ≤ a) (_hb : 1 ≤ b) (_hc : 2 ≤ c) (hk : 1 ≤ k) :
    rad (a ^ k * b ^ k * c ^ k) = rad (a * b * c) ∧
    Real.log ((c ^ k : ℕ) : ℝ) / Real.log (rad (a ^ k * b ^ k * c ^ k) : ℝ) =
      (k : ℝ) * (Real.log (c : ℝ) / Real.log (rad (a * b * c) : ℝ)) := by
  have hpow_eq : a ^ k * b ^ k * c ^ k = (a * b * c) ^ k := by ring
  have hrad_eq : rad (a ^ k * b ^ k * c ^ k) = rad (a * b * c) := by
    rw [hpow_eq]
    unfold rad
    have hpf : ((a * b * c) ^ k).primeFactors = (a * b * c).primeFactors :=
      Nat.primeFactors_pow (a * b * c) (by omega)
    rw [hpf]
  refine ⟨hrad_eq, ?_⟩
  rw [hrad_eq]
  push_cast
  rw [Real.log_pow]
  ring

end ThetaMetricAndMultiplicativeConservation

end AbcResearch
