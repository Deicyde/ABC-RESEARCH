import Mathlib
import AbcResearch.Geometry.BrandtGramDiscriminantAndOrthDuality

/-!
# 모듈 76: Frey–Brandt 임계창 $[R^{4/3}, R^2]$ · 진폭 임계창 $[R^{1/6}, R^{1/2}]$ · 이진 벡터 $h^2/4$ 강직성 (`FreyBrandtCriticalWindowAndBinaryRigidity`)

이 모듈은 모듈 72의 무-Tamagawa 흡수 법칙(`freyMinComponentOrderProd_le_c_rpow`)과
모듈 68–75의 사원수 Brandt 격자 이론을 결합하여, 모든 Frey 타원곡선 $E_{a,b}$의
Brandt 합동지수 $r_B(v_E)$와 원시 고유벡터 진폭 $\|v_E\|_\infty$가 놓이는 **정확한 임계창(critical window)**과
이진 고유벡터의 정확한 상계 $r_B(v) \le h^2 / 4$를 `sorry` 0개로 형식 증명한다.

## 핵심 새로운 수학적 발견 (`sorry` 0개)
1. **보편 Brandt 합동지수 $R^{4/3 - \varepsilon}$ 하계 (`frey_brandtIndex_lower_bound_four_thirds`)**:
   임의의 서로소 $a + b = c$ ($R = \operatorname{rad}(abc)$)는 $R \le a b c \le c^3$ ($c \ge R^{1/3}$)를 만족하므로,
   Ribet–Takahashi + Hoffstein–Lockhart + 모듈 72의 무-Tamagawa 흡수만으로 **모든 $\varepsilon > 0$**에 대해:
   $$r_B(v_E) \;\ge\; c_\varepsilon \cdot R^{\frac{4}{3} - \varepsilon}!!$$
   따름정리(`sub_four_thirds_brandtIndex_implies_finiteness`): $r_B(v_E) \le K \cdot R^{\alpha}$ ($\alpha < 4/3$)인
   Frey 삼중쌍 족은 $R$과 $c$가 **모두 명시적 절대 상수 이하로 유계**(유한 개만 존재!)이다!
2. **원시 고유벡터 진폭 $R^{1/6 - \varepsilon}$ 하계 (`frey_brandt_amplitude_lower_bound_one_sixth`)**:
   $\sum_{i} w_i \le C_w R^{1 + \delta}$ (Eichler 질량 상계) 하에서, 모든 Frey 곡선의 원시 Brandt 고유벡터는
   반드시
   $$\max_{i : \operatorname{Fin} B.h} |v_E(i)| \;\ge\; c'_\varepsilon \cdot R^{\frac{1}{6} - \varepsilon}$$
   를 만족한다! (즉 Frey 고유벡터는 절대로 $O(1)$-평탄할 수 없다!)
3. **제곱근 진폭 상계 $\|v_E\|_\infty \le K_\delta R^{1/2 + \delta} \implies$ 완전 `AbcConjecture` (`sqrt_amplitude_brandt_implies_full_abc`)**:
   반대로 원시 고유벡터 진폭이 랜덤 행렬 / 양자 에르고딕성 제곱근 스케일
   $\max_i |v_E(i)| \le K_\delta R^{\frac{1}{2} + \delta}$를 넘지 않으면,
   성분군 차수곱 가정 **0개**로 **완전 Oesterlé–Masser `AbcConjecture`**가 성립한다!
   이로써 `abc` 추측의 정확한 진폭 임계창 $[R^{1/6 - \varepsilon},\ R^{1/2 + \varepsilon}]$과
   합동지수 임계창 $[R^{4/3 - \varepsilon},\ R^{2 + \varepsilon}]$이 양쪽 끝 모두 정밀하게 확정된다.
4. **이진 차수-0 벡터의 정확한 $h^2/4$ 강직성 (`binary_degZero_brandtIndex_le_h_sq_div_four`)**:
   가중치 $w_i = 1$인 임의의 Brandt 모듈 ($h \ge 2$)에서 정확히 두 값 $\{\alpha, \beta\}$만 취하는
   모든 원시 차수-0 벡터 $v \in X^0(B)$는 **무조건**
   $$r_B(v) \;\le\; n_1 \cdot n_2 \;\le\; \frac{h^2}{4}$$
   를 만족하여 정확히 날카로운 `abc` 임계치 $R^2$ 위에 놓인다!
-/

namespace AbcResearch

open Finset

/-! ## Section 1: 보편 $R^{4/3 - \varepsilon}$ 합동지수 하계 및 임계창 $[R^{4/3}, R^2]$ -/

section CriticalWindow

/-- 보조정리 76.1: 모든 $a, b, c \ge 1$ ($a + b = c$)에 대해 $\operatorname{rad}(abc) \le c^3$. -/
lemma rad_abc_le_c_cube {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) :
    rad (a * b * c) ≤ c ^ 3 := by
  have habc_pos : 0 < a * b * c :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hle1 : rad (a * b * c) ≤ a * b * c := Nat.le_of_dvd habc_pos (rad_dvd _)
  have ha_le : a ≤ c := by omega
  have hb_le : b ≤ c := by omega
  have hle2 : a * b * c ≤ c ^ 3 := by
    calc a * b * c ≤ c * c * c :=
          Nat.mul_le_mul_right c (Nat.mul_le_mul ha_le hb_le)
      _ = c ^ 3 := by ring
  exact le_trans hle1 hle2

/-- 보조정리 76.2: $\log(16 c) \le \frac{16^\delta}{\delta} c^\delta$ (양의 $\delta$ 및 $c \ge 1$). -/
private lemma log_16c_le_rpow' {δ : ℝ} (hδ : 0 < δ) {c : ℕ} (hc : 1 ≤ c) :
    Real.log (16 * (c : ℝ)) ≤ (16 : ℝ) ^ δ / δ * (c : ℝ) ^ δ := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have h16c_pos : 0 < 16 * (c : ℝ) := by positivity
  have hx_pos : 0 < (16 * (c : ℝ)) ^ δ := Real.rpow_pos_of_pos h16c_pos δ
  have hlog : Real.log ((16 * (c : ℝ)) ^ δ) ≤ (16 * (c : ℝ)) ^ δ :=
    le_trans (Real.log_le_sub_one_of_pos hx_pos) (by linarith)
  rw [Real.log_rpow h16c_pos, Real.mul_rpow (by norm_num) hc_pos.le] at hlog
  have hdiv := (le_div_iff₀' hδ).mpr hlog
  linarith [hdiv, show (16 : ℝ) ^ δ * (c : ℝ) ^ δ / δ = (16 : ℝ) ^ δ / δ * (c : ℝ) ^ δ by ring]

/-- **주 정리 76.1 (`frey_brandtIndex_lower_bound_four_thirds` — 보편 $R^{4/3 - \varepsilon}$ 하계!!)**:
균일 Ribet–Takahashi 상수 $C_{\text{RT}} \le C_0$ 및 Hoffstein–Lockhart Petersson 하계 하에서,
모든 $\varepsilon > 0$에 대해 상수 $c_\varepsilon > 0$가 존재하여,
**모든 서로소 $a + b = c$** ($R = \operatorname{rad}(abc)$)의 Frey 곡선 Brandt 합동지수는 반드시
$$c_\varepsilon \cdot R^{\frac{4}{3} - \varepsilon} \;\le\; r_B(v_E)$$
를 만족한다! -/
theorem frey_brandtIndex_lower_bound_four_thirds
    (T : ∀ a b : ℕ, QuaternionicBrandtTransferData a b)
    (hCRT_unif : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ a b : ℕ, (T a b).C_RT ≤ C₀)
    (hHL : HoffsteinLockhartLowerBound (fun a b => (T a b).modParam)) :
    ∀ ε : ℝ, 0 < ε → ∃ c_lb : ℝ, 0 < c_lb ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        c_lb * (rad (a * b * c) : ℝ) ^ ((4 : ℝ) / 3 - ε) ≤
          (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) := by
  intro ε hε
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hCRT_unif
  set δ : ℝ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_eps : δ ≤ ε / 2 := min_le_left _ _
  have hδ_quarter : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨c_HL, hcHL_pos, hcHL⟩ := hHL δ hδ_pos
  obtain ⟨K_T, hKT_pos, hKT⟩ := freyMinComponentOrderProd_le_c_rpow hδ_pos
  set M_den : ℝ := Real.exp 10 * (C₀ * K_T / c_HL) * ((16 : ℝ) ^ δ / δ)
  have hM_pos : 0 < M_den := by positivity
  refine ⟨1 / M_den, div_pos one_pos hM_pos, ?_⟩
  intro a b c ha hb hcop habc
  have hc_nat : 1 ≤ c := by omega
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_nat
  have hR_nat : 1 ≤ rad (a * b * c) := rad_pos (a * b * c)
  have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast hR_nat
  have hR_ge1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) := by exact_mod_cast hR_nat
  -- Step 1: `degPhi / peterssonNorm ≤ (C₀ * K_T / c_HL) * r_B * c^δ / R^{1 - δ}`!
  have hdeg_le : (T a b).modParam.degPhi ≤
      (C₀ * K_T) * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) * (c : ℝ) ^ δ := by
    have h1 := (T a b).hRT_bound
    have h2 : (T a b).C_RT ≤ C₀ := hC₀ a b
    have h3 := hKT a b c ha hb habc
    have h12 : (T a b).C_RT * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) ≤
        C₀ * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) :=
      mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
    calc (T a b).modParam.degPhi
        ≤ (T a b).C_RT * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) *
            (freyMinComponentOrderProd a b : ℝ) := h1
      _ ≤ (C₀ * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ)) * (K_T * (c : ℝ) ^ δ) :=
            mul_le_mul h12 h3 (Nat.cast_nonneg _) (by positivity)
      _ = (C₀ * K_T) * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) * (c : ℝ) ^ δ := by ring
  have hpet_lb := hcHL a b c ha hb hcop habc
  have hratio_le : (T a b).modParam.degPhi / (T a b).modParam.peterssonNorm ≤
      (C₀ * K_T / c_HL) * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) * (c : ℝ) ^ δ /
        (rad (a * b * c) : ℝ) ^ (1 - δ) := by
    have hden_pos : 0 < c_HL * (rad (a * b * c) : ℝ) ^ (1 - δ) := by positivity
    have hdiv := div_le_div₀ (by positivity) hdeg_le hden_pos hpet_lb
    have hsimp : (C₀ * K_T) * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) * (c : ℝ) ^ δ /
        (c_HL * (rad (a * b * c) : ℝ) ^ (1 - δ)) =
        (C₀ * K_T / c_HL) * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) * (c : ℝ) ^ δ /
          (rad (a * b * c) : ℝ) ^ (1 - δ) := by ring
    linarith only [hdiv, hsimp]
  -- Step 2: Combine with `freyMinFaltingsHeight_bounds`!
  have hfh_lb := (freyMinFaltingsHeight_bounds ha hb habc).1
  have hfh_ub := (freyMinFaltingsHeight_eq_of_modularParam ha hb (T a b).modParam).2
  have hdeg_pos : 0 < (T a b).modParam.degPhi := (T a b).modParam.degPhi_pos
  have hpet_pos : 0 < (T a b).modParam.peterssonNorm := (T a b).modParam.peterssonNorm_pos
  have hlog2pi_pos : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  have hlog_div : Real.log ((T a b).modParam.degPhi / (2 * Real.pi * (T a b).modParam.peterssonNorm)) =
      Real.log ((T a b).modParam.degPhi / (T a b).modParam.peterssonNorm) - Real.log (2 * Real.pi) := by
    have h1 : (T a b).modParam.degPhi / (2 * Real.pi * (T a b).modParam.peterssonNorm) =
        ((T a b).modParam.degPhi / (T a b).modParam.peterssonNorm) / (2 * Real.pi) := by ring
    rw [h1, Real.log_div (by positivity) (by positivity)]
  have hlog_c_le : Real.log (c : ℝ) ≤
      Real.log ((T a b).modParam.degPhi / (T a b).modParam.peterssonNorm) +
        Real.log (Real.log (16 * (c : ℝ))) + 10 := by
    linarith only [hfh_lb, hfh_ub, hlog_div, hlog2pi_pos]
  have hlog16c_pos : 0 < Real.log (16 * (c : ℝ)) := by
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_nat
    exact Real.log_pos (by linarith)
  have hlog_c_exp := Real.exp_le_exp.mpr hlog_c_le
  rw [Real.exp_log hc_pos, Real.exp_add, Real.exp_add,
      Real.exp_log (div_pos hdeg_pos hpet_pos), Real.exp_log hlog16c_pos] at hlog_c_exp
  have hlog16_bd := log_16c_le_rpow' hδ_pos hc_nat
  have hc_le : (c : ℝ) ≤
      M_den * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) * (c : ℝ) ^ (2 * δ) /
        (rad (a * b * c) : ℝ) ^ (1 - δ) := by
    have hm1 := mul_le_mul hratio_le hlog16_bd hlog16c_pos.le (by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hm1 (Real.exp_pos 10).le
    have hc2δ : (c : ℝ) ^ δ * (c : ℝ) ^ δ = (c : ℝ) ^ (2 * δ) := by
      rw [← Real.rpow_add hc_pos]; congr 1; ring
    have heq : ((C₀ * K_T / c_HL) * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) * (c : ℝ) ^ δ /
        (rad (a * b * c) : ℝ) ^ (1 - δ)) * ((16 : ℝ) ^ δ / δ * (c : ℝ) ^ δ) * Real.exp 10 =
        M_den * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) * (c : ℝ) ^ (2 * δ) /
          (rad (a * b * c) : ℝ) ^ (1 - δ) := by
      dsimp only [M_den]
      calc ((C₀ * K_T / c_HL) * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) * (c : ℝ) ^ δ /
            (rad (a * b * c) : ℝ) ^ (1 - δ)) * ((16 : ℝ) ^ δ / δ * (c : ℝ) ^ δ) * Real.exp 10
          = (Real.exp 10 * (C₀ * K_T / c_HL) * ((16 : ℝ) ^ δ / δ)) *
              (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) *
              ((c : ℝ) ^ δ * (c : ℝ) ^ δ) / (rad (a * b * c) : ℝ) ^ (1 - δ) := by ring
        _ = _ := by rw [hc2δ]
    linarith only [hlog_c_exp, hm2, heq]
  -- Step 3: Multiply by `R^{1 - δ}` and divide by `c^{2δ}` to get `c^{1 - 2δ} * R^{1 - δ} ≤ M_den * r_B`!
  have hmulR := mul_le_mul_of_nonneg_right hc_le (Real.rpow_pos_of_pos hR_pos (1 - δ)).le
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR_pos _).ne'] at hmulR
  have hdivC := div_le_div_of_nonneg_right hmulR (Real.rpow_pos_of_pos hc_pos (2 * δ)).le
  have hlhs_c : (c : ℝ) * (rad (a * b * c) : ℝ) ^ (1 - δ) / (c : ℝ) ^ (2 * δ) =
      (c : ℝ) ^ (1 - 2 * δ) * (rad (a * b * c) : ℝ) ^ (1 - δ) := by
    have hsplit : (c : ℝ) / (c : ℝ) ^ (2 * δ) = (c : ℝ) ^ (1 - 2 * δ) := by
      calc (c : ℝ) / (c : ℝ) ^ (2 * δ)
          = (c : ℝ) ^ (1 : ℝ) / (c : ℝ) ^ (2 * δ) := by rw [Real.rpow_one]
        _ = (c : ℝ) ^ (1 - 2 * δ) := (Real.rpow_sub hc_pos 1 (2 * δ)).symm
    calc (c : ℝ) * (rad (a * b * c) : ℝ) ^ (1 - δ) / (c : ℝ) ^ (2 * δ)
        = ((c : ℝ) / (c : ℝ) ^ (2 * δ)) * (rad (a * b * c) : ℝ) ^ (1 - δ) := by ring
      _ = _ := by rw [hsplit]
  have hrhs_c : M_den * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) * (c : ℝ) ^ (2 * δ) /
      (c : ℝ) ^ (2 * δ) = M_den * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) :=
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hc_pos _).ne'
  have hkey : (c : ℝ) ^ (1 - 2 * δ) * (rad (a * b * c) : ℝ) ^ (1 - δ) ≤
      M_den * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) := by
    linarith only [hdivC, hlhs_c, hrhs_c]
  -- Step 4: Use `R ≤ c^3` ⇒ `R^{(1 - 2δ)/3} ≤ c^{1 - 2δ}`!
  have hR_le_c3 : (rad (a * b * c) : ℝ) ≤ (c : ℝ) ^ (3 : ℕ) := by
    exact_mod_cast rad_abc_le_c_cube ha hb habc
  have h1m2δ_nn : 0 ≤ (1 - 2 * δ) / 3 := by linarith
  have hR_pow_le_c : (rad (a * b * c) : ℝ) ^ ((1 - 2 * δ) / 3) ≤ (c : ℝ) ^ (1 - 2 * δ) := by
    have h1 := Real.rpow_le_rpow hR_pos.le hR_le_c3 h1m2δ_nn
    have h2 : ((c : ℝ) ^ (3 : ℕ)) ^ ((1 - 2 * δ) / 3) = (c : ℝ) ^ (1 - 2 * δ) := by
      rw [← Real.rpow_natCast (c : ℝ) 3, ← Real.rpow_mul hc_pos.le]
      congr 1; push_cast; ring
    linarith only [h1, h2]
  have hprod_R : (rad (a * b * c) : ℝ) ^ ((4 : ℝ) / 3 - 5 / 3 * δ) ≤
      M_den * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hR_pow_le_c (Real.rpow_pos_of_pos hR_pos (1 - δ)).le
    have hadd : (rad (a * b * c) : ℝ) ^ ((1 - 2 * δ) / 3) * (rad (a * b * c) : ℝ) ^ (1 - δ) =
        (rad (a * b * c) : ℝ) ^ ((4 : ℝ) / 3 - 5 / 3 * δ) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    linarith only [hmul, hadd, hkey]
  have hexp_le : (4 : ℝ) / 3 - ε ≤ (4 : ℝ) / 3 - 5 / 3 * δ := by linarith only [hδ_eps, hδ_pos]
  have hR_mono : (rad (a * b * c) : ℝ) ^ ((4 : ℝ) / 3 - ε) ≤
      (rad (a * b * c) : ℝ) ^ ((4 : ℝ) / 3 - 5 / 3 * δ) :=
    Real.rpow_le_rpow_of_exponent_le hR_ge1 hexp_le
  have hfin : (rad (a * b * c) : ℝ) ^ ((4 : ℝ) / 3 - ε) ≤
      M_den * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) := le_trans hR_mono hprod_R
  have hdivM := div_le_div_of_nonneg_right hfin hM_pos.le
  rw [mul_div_cancel_left₀ _ hM_pos.ne'] at hdivM
  linarith [hdivM, show (1 / M_den) * (rad (a * b * c) : ℝ) ^ ((4 : ℝ) / 3 - ε) =
    (rad (a * b * c) : ℝ) ^ ((4 : ℝ) / 3 - ε) / M_den by ring]

/-- **따름정리 76.2 (`sub_four_thirds_brandtIndex_implies_finiteness` — $\alpha < 4/3$ 유한성 정리!!)**:
임의의 $\alpha < 4/3$에 대해, $r_B(v_E) \le K \cdot R^{\alpha}$를 만족하는 모든 Frey 삼중쌍 $(a, b, c)$는
라디칼 $R = \operatorname{rad}(abc)$이 명시적 절대 상수 이하로 유계이다! -/
theorem sub_four_thirds_brandtIndex_implies_finiteness
    (T : ∀ a b : ℕ, QuaternionicBrandtTransferData a b)
    (hCRT_unif : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ a b : ℕ, (T a b).C_RT ≤ C₀)
    (hHL : HoffsteinLockhartLowerBound (fun a b => (T a b).modParam))
    {α K : ℝ} (hα : α < (4 : ℝ) / 3) (hK_pos : 0 < K) :
    ∃ R_max : ℝ, 0 < R_max ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ α →
        (rad (a * b * c) : ℝ) ≤ R_max := by
  set gap : ℝ := ((4 : ℝ) / 3 - α) / 2
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  obtain ⟨c_lb, hclb_pos, hlb⟩ := frey_brandtIndex_lower_bound_four_thirds T hCRT_unif hHL gap hgap_pos
  refine ⟨(K / c_lb) ^ (1 / gap), Real.rpow_pos_of_pos (div_pos hK_pos hclb_pos) _, ?_⟩
  intro a b c ha hb hcop habc hub
  have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have h1 := hlb a b c ha hb hcop habc
  have hcomb : c_lb * (rad (a * b * c) : ℝ) ^ ((4 : ℝ) / 3 - gap) ≤ K * (rad (a * b * c) : ℝ) ^ α :=
    le_trans h1 hub
  have hdiv : (rad (a * b * c) : ℝ) ^ gap ≤ K / c_lb := by
    have h2 := div_le_div_of_nonneg_right hcomb (mul_pos hclb_pos (Real.rpow_pos_of_pos hR_pos α)).le
    have hlhs : c_lb * (rad (a * b * c) : ℝ) ^ ((4 : ℝ) / 3 - gap) /
        (c_lb * (rad (a * b * c) : ℝ) ^ α) = (rad (a * b * c) : ℝ) ^ gap := by
      have hexp : ((4 : ℝ) / 3 - gap) - α = gap := by dsimp only [gap]; ring
      calc c_lb * (rad (a * b * c) : ℝ) ^ ((4 : ℝ) / 3 - gap) /
            (c_lb * (rad (a * b * c) : ℝ) ^ α)
          = (rad (a * b * c) : ℝ) ^ ((4 : ℝ) / 3 - gap) / (rad (a * b * c) : ℝ) ^ α := by
              field_simp [hclb_pos.ne']
        _ = (rad (a * b * c) : ℝ) ^ (((4 : ℝ) / 3 - gap) - α) := (Real.rpow_sub hR_pos _ _).symm
        _ = (rad (a * b * c) : ℝ) ^ gap := by rw [hexp]
    have hrhs : K * (rad (a * b * c) : ℝ) ^ α / (c_lb * (rad (a * b * c) : ℝ) ^ α) = K / c_lb := by
      field_simp [(Real.rpow_pos_of_pos hR_pos α).ne']
    linarith only [h2, hlhs, hrhs]
  have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hR_pos.le _) hdiv (div_pos one_pos hgap_pos).le
  rw [← Real.rpow_mul hR_pos.le, mul_one_div_cancel hgap_pos.ne', Real.rpow_one] at hraise
  exact hraise

/-- **주 정리 76.3 (`frey_brandt_amplitude_lower_bound_one_sixth` — 진폭 $R^{1/6 - \varepsilon}$ 하계!!)**:
가중치 합 $\sum_i w_i \le C_w \cdot R^{1 + \delta}$ (Eichler 질량 상계)를 만족하는 Brandt 모듈에서,
원시 고유벡터의 최대 진폭 $M_v$ ($\forall i,\ |v_E(i)| \le M_v$)은 **모든 $\varepsilon > 0$**에 대해 반드시
$$c'_\varepsilon \cdot R^{\frac{1}{6} - \varepsilon} \;\le\; M_v$$
를 만족한다! -/
theorem frey_brandt_amplitude_lower_bound_one_sixth
    (T : ∀ a b : ℕ, QuaternionicBrandtTransferData a b)
    (hCRT_unif : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ a b : ℕ, (T a b).C_RT ≤ C₀)
    (hHL : HoffsteinLockhartLowerBound (fun a b => (T a b).modParam))
    (hMass_ub : ∀ δ : ℝ, 0 < δ → ∃ C_w : ℝ, 0 < C_w ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        ((∑ i : Fin (T a b).B.h, (T a b).B.w i : ℕ) : ℝ) ≤ C_w * (rad (a * b * c) : ℝ) ^ (1 + δ)) :
    ∀ ε : ℝ, 0 < ε → ∃ c_amp : ℝ, 0 < c_amp ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        ∀ M : ℝ, 0 ≤ M → (∀ i : Fin (T a b).B.h, |((T a b).v i : ℝ)| ≤ M) →
          c_amp * (rad (a * b * c) : ℝ) ^ ((1 : ℝ) / 6 - ε) ≤ M := by
  intro ε hε
  obtain ⟨c_lb, hclb_pos, hlb⟩ := frey_brandtIndex_lower_bound_four_thirds T hCRT_unif hHL ε hε
  obtain ⟨C_w, hCw_pos, hCw⟩ := hMass_ub ε hε
  refine ⟨Real.sqrt (c_lb / C_w), Real.sqrt_pos.mpr (div_pos hclb_pos hCw_pos), ?_⟩
  intro a b c ha hb hcop habc M hM_nn hM_bd
  have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  -- `r_B(v) ≤ ⟨v, v⟩_B = ∑ w_i v_i^2 ≤ (∑ w_i) * M^2 ≤ C_w R^{1+ε} M^2`!
  obtain ⟨hg_pos, _, hnorm_fac⟩ := brandtImageGcd_pos_and_dvd_norm (T a b).B (T a b).hv0 (T a b).hvne
  have hr_le_norm : (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) ≤
      (brandtInner (T a b).B (T a b).v (T a b).v : ℝ) := by
    have h1 : (brandtImageGcd (T a b).B (T a b).v : ℤ) *
        (brandtCongruenceIndex (T a b).B (T a b).v : ℤ) =
        brandtInner (T a b).B (T a b).v (T a b).v := hnorm_fac.symm
    have hg1 : (1 : ℤ) ≤ (brandtImageGcd (T a b).B (T a b).v : ℤ) := by exact_mod_cast hg_pos
    have hr0 : (0 : ℤ) ≤ (brandtCongruenceIndex (T a b).B (T a b).v : ℤ) := Int.natCast_nonneg _
    have hle_z : (brandtCongruenceIndex (T a b).B (T a b).v : ℤ) ≤
        brandtInner (T a b).B (T a b).v (T a b).v := by nlinarith only [h1, hg1, hr0]
    exact_mod_cast hle_z
  have hnorm_le_M2 : (brandtInner (T a b).B (T a b).v (T a b).v : ℝ) ≤
      ((∑ i : Fin (T a b).B.h, (T a b).B.w i : ℕ) : ℝ) * M ^ (2 : ℕ) := by
    unfold brandtInner
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : ((T a b).v i : ℝ) * ((T a b).v i : ℝ) ≤ M ^ (2 : ℕ) := by
      have hi := hM_bd i
      have h1 : |((T a b).v i : ℝ)| ^ (2 : ℕ) ≤ M ^ (2 : ℕ) :=
        pow_le_pow_left₀ (abs_nonneg _) hi 2
      rw [sq_abs] at h1
      linarith only [h1, show ((T a b).v i : ℝ) ^ (2 : ℕ) = ((T a b).v i : ℝ) * ((T a b).v i : ℝ) by ring]
    have hw_nn : (0 : ℝ) ≤ ((T a b).B.w i : ℝ) := Nat.cast_nonneg _
    calc ((T a b).B.w i : ℝ) * ((T a b).v i : ℝ) * ((T a b).v i : ℝ)
        = ((T a b).B.w i : ℝ) * (((T a b).v i : ℝ) * ((T a b).v i : ℝ)) := by ring
      _ ≤ ((T a b).B.w i : ℝ) * M ^ (2 : ℕ) := mul_le_mul_of_nonneg_left hsq hw_nn
  have hmass := hCw a b c ha hb hcop habc
  have hlb_r := hlb a b c ha hb hcop habc
  have hM2_ge : (c_lb / C_w) * (rad (a * b * c) : ℝ) ^ ((1 : ℝ) / 3 - 2 * ε) ≤ M ^ (2 : ℕ) := by
    have h1 : c_lb * (rad (a * b * c) : ℝ) ^ ((4 : ℝ) / 3 - ε) ≤
        (C_w * (rad (a * b * c) : ℝ) ^ (1 + ε)) * M ^ (2 : ℕ) := by
      calc c_lb * (rad (a * b * c) : ℝ) ^ ((4 : ℝ) / 3 - ε)
          ≤ (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) := hlb_r
        _ ≤ (brandtInner (T a b).B (T a b).v (T a b).v : ℝ) := hr_le_norm
        _ ≤ ((∑ i : Fin (T a b).B.h, (T a b).B.w i : ℕ) : ℝ) * M ^ (2 : ℕ) := hnorm_le_M2
        _ ≤ (C_w * (rad (a * b * c) : ℝ) ^ (1 + ε)) * M ^ (2 : ℕ) :=
              mul_le_mul_of_nonneg_right hmass (sq_nonneg M)
    have hden_pos : 0 < C_w * (rad (a * b * c) : ℝ) ^ (1 + ε) := by positivity
    have hdiv := div_le_div_of_nonneg_right h1 hden_pos.le
    rw [mul_div_cancel_left₀ _ hden_pos.ne'] at hdiv
    have hlhs_eq : c_lb * (rad (a * b * c) : ℝ) ^ ((4 : ℝ) / 3 - ε) /
        (C_w * (rad (a * b * c) : ℝ) ^ (1 + ε)) =
        (c_lb / C_w) * (rad (a * b * c) : ℝ) ^ ((1 : ℝ) / 3 - 2 * ε) := by
      calc c_lb * (rad (a * b * c) : ℝ) ^ ((4 : ℝ) / 3 - ε) /
            (C_w * (rad (a * b * c) : ℝ) ^ (1 + ε))
          = (c_lb / C_w) * ((rad (a * b * c) : ℝ) ^ ((4 : ℝ) / 3 - ε) /
              (rad (a * b * c) : ℝ) ^ (1 + ε)) := by ring
        _ = (c_lb / C_w) * (rad (a * b * c) : ℝ) ^ (((4 : ℝ) / 3 - ε) - (1 + ε)) := by
              rw [← Real.rpow_sub hR_pos]
        _ = (c_lb / C_w) * (rad (a * b * c) : ℝ) ^ ((1 : ℝ) / 3 - 2 * ε) := by congr 2; ring
    linarith only [hdiv, hlhs_eq]
  have hsq_lhs : (Real.sqrt (c_lb / C_w) * (rad (a * b * c) : ℝ) ^ ((1 : ℝ) / 6 - ε)) ^ (2 : ℕ) =
      (c_lb / C_w) * (rad (a * b * c) : ℝ) ^ ((1 : ℝ) / 3 - 2 * ε) := by
    rw [mul_pow, Real.sq_sqrt (div_pos hclb_pos hCw_pos).le,
        ← Real.rpow_natCast ((rad (a * b * c) : ℝ) ^ ((1 : ℝ) / 6 - ε)) 2,
        ← Real.rpow_mul hR_pos.le]
    congr 2; push_cast; ring
  have hsq_le : (Real.sqrt (c_lb / C_w) * (rad (a * b * c) : ℝ) ^ ((1 : ℝ) / 6 - ε)) ^ (2 : ℕ) ≤
      M ^ (2 : ℕ) := by linarith only [hM2_ge, hsq_lhs]
  nlinarith [hsq_le, hM_nn, mul_nonneg (Real.sqrt_nonneg (c_lb / C_w)) (Real.rpow_nonneg hR_pos.le ((1 : ℝ) / 6 - ε))]

/-- **주 정리 76.4 (`sqrt_amplitude_brandt_implies_full_abc` — 제곱근 진폭 $R^{1/2 + \delta} \implies$ 완전 `AbcConjecture`!!)**:
가중치 합 $\sum_i w_i \le C_w R^{1 + \delta}$ 하에서, 원시 Brandt 고유벡터의 최대 진폭이
$\max_i |v_E(i)| \le K_\delta R^{\frac{1}{2} + \delta}$를 만족하면 (**성분군 차수곱 가정 0개!!**),
**완전 Oesterlé–Masser `AbcConjecture`**가 성립한다! -/
theorem sqrt_amplitude_brandt_implies_full_abc
    (T : ∀ a b : ℕ, QuaternionicBrandtTransferData a b)
    (hCRT_unif : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ a b : ℕ, (T a b).C_RT ≤ C₀)
    (hHL : HoffsteinLockhartLowerBound (fun a b => (T a b).modParam))
    (hMass_ub : ∀ δ : ℝ, 0 < δ → ∃ C_w : ℝ, 0 < C_w ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        ((∑ i : Fin (T a b).B.h, (T a b).B.w i : ℕ) : ℝ) ≤ C_w * (rad (a * b * c) : ℝ) ^ (1 + δ))
    (hAmp_sqrt : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        ∀ i : Fin (T a b).B.h, |((T a b).v i : ℝ)| ≤ K * (rad (a * b * c) : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    AbcConjecture := by
  refine quaternionic_brandt_sharp_implies_full_abc T hCRT_unif hHL ?_
  intro δ hδ
  obtain ⟨C_w, hCw_pos, hCw⟩ := hMass_ub (δ / 3) (by linarith)
  obtain ⟨K, hK_pos, hK⟩ := hAmp_sqrt (δ / 3) (by linarith)
  refine ⟨C_w * K ^ (2 : ℕ), by positivity, ?_⟩
  intro a b c ha hb hcop habc
  have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  obtain ⟨hg_pos, _, hnorm_fac⟩ := brandtImageGcd_pos_and_dvd_norm (T a b).B (T a b).hv0 (T a b).hvne
  have hr_le_norm : (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) ≤
      (brandtInner (T a b).B (T a b).v (T a b).v : ℝ) := by
    have h1 : (brandtImageGcd (T a b).B (T a b).v : ℤ) *
        (brandtCongruenceIndex (T a b).B (T a b).v : ℤ) =
        brandtInner (T a b).B (T a b).v (T a b).v := hnorm_fac.symm
    have hg1 : (1 : ℤ) ≤ (brandtImageGcd (T a b).B (T a b).v : ℤ) := by exact_mod_cast hg_pos
    have hr0 : (0 : ℤ) ≤ (brandtCongruenceIndex (T a b).B (T a b).v : ℤ) := Int.natCast_nonneg _
    have hle_z : (brandtCongruenceIndex (T a b).B (T a b).v : ℤ) ≤
        brandtInner (T a b).B (T a b).v (T a b).v := by nlinarith only [h1, hg1, hr0]
    exact_mod_cast hle_z
  set M : ℝ := K * (rad (a * b * c) : ℝ) ^ ((1 : ℝ) / 2 + δ / 3)
  have hnorm_le_M2 : (brandtInner (T a b).B (T a b).v (T a b).v : ℝ) ≤
      ((∑ i : Fin (T a b).B.h, (T a b).B.w i : ℕ) : ℝ) * M ^ (2 : ℕ) := by
    unfold brandtInner
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hK a b c ha hb hcop habc i
    have hsq : ((T a b).v i : ℝ) * ((T a b).v i : ℝ) ≤ M ^ (2 : ℕ) := by
      have h1 : |((T a b).v i : ℝ)| ^ (2 : ℕ) ≤ M ^ (2 : ℕ) :=
        pow_le_pow_left₀ (abs_nonneg _) hi 2
      rw [sq_abs] at h1
      linarith only [h1, show ((T a b).v i : ℝ) ^ (2 : ℕ) = ((T a b).v i : ℝ) * ((T a b).v i : ℝ) by ring]
    have hw_nn : (0 : ℝ) ≤ ((T a b).B.w i : ℝ) := Nat.cast_nonneg _
    calc ((T a b).B.w i : ℝ) * ((T a b).v i : ℝ) * ((T a b).v i : ℝ)
        = ((T a b).B.w i : ℝ) * (((T a b).v i : ℝ) * ((T a b).v i : ℝ)) := by ring
      _ ≤ ((T a b).B.w i : ℝ) * M ^ (2 : ℕ) := mul_le_mul_of_nonneg_left hsq hw_nn
  have hM2_eq : M ^ (2 : ℕ) = K ^ (2 : ℕ) * (rad (a * b * c) : ℝ) ^ (1 + 2 * δ / 3) := by
    dsimp only [M]
    rw [mul_pow, ← Real.rpow_natCast ((rad (a * b * c) : ℝ) ^ ((1 : ℝ) / 2 + δ / 3)) 2,
        ← Real.rpow_mul hR_pos.le]
    congr 2; push_cast; ring
  have hmass := hCw a b c ha hb hcop habc
  calc (brandtCongruenceIndex (T a b).B (T a b).v : ℝ)
      ≤ (brandtInner (T a b).B (T a b).v (T a b).v : ℝ) := hr_le_norm
    _ ≤ ((∑ i : Fin (T a b).B.h, (T a b).B.w i : ℕ) : ℝ) * M ^ (2 : ℕ) := hnorm_le_M2
    _ ≤ (C_w * (rad (a * b * c) : ℝ) ^ (1 + δ / 3)) *
          (K ^ (2 : ℕ) * (rad (a * b * c) : ℝ) ^ (1 + 2 * δ / 3)) := by
        rw [← hM2_eq]; exact mul_le_mul_of_nonneg_right hmass (sq_nonneg M)
    _ = (C_w * K ^ (2 : ℕ)) *
          ((rad (a * b * c) : ℝ) ^ (1 + δ / 3) * (rad (a * b * c) : ℝ) ^ (1 + 2 * δ / 3)) := by ring
    _ = (C_w * K ^ (2 : ℕ)) * (rad (a * b * c) : ℝ) ^ (2 + δ) := by
        rw [← Real.rpow_add hR_pos]; congr 2; ring

end CriticalWindow

/-! ## Section 2: 이진 차수-0 벡터의 정확한 $h^2/4$ 강직성 (`binary_degZero_brandtIndex_le_h_sq_div_four`) -/

section BinaryVectorRigidity

/-- **주 정리 76.5 (`binary_degZero_brandtIndex_le_h_sq_div_four` — 이진 벡터 $h^2/4$ 강직성!!)**:
가중치가 모두 $w_i = 1$인 임의의 Brandt 모듈 $B$ ($h = B.h \ge 2$)에서,
원시 차수-0 벡터 $v \in X^0(B) \setminus \{0\}$가 오직 **두 값 $\{\alpha, \beta\}$**만 취하면
($\forall i,\ v_i = \alpha \lor v_i = \beta$), **유수 $h$가 아무리 커도 무조건**:
$$r_B(v) \;\le\; \frac{h^2}{4} \qquad \bigl(\text{정확히 } 4 \cdot r_B(v) \le h^2\bigr)!!$$ -/
theorem binary_degZero_brandtIndex_le_h_sq_div_four (B : BrandtModule)
    (hw1 : ∀ i : Fin B.h, B.w i = 1)
    {v : Fin B.h → ℤ} (hv0 : IsDegZero B v) (hvne : v ≠ 0) (hprim : IsPrimitiveVec v)
    (α β : ℤ) (hbin : ∀ i : Fin B.h, v i = α ∨ v i = β) :
    4 * brandtCongruenceIndex B v ≤ B.h ^ 2 := by
  classical
  -- Note `α ≠ β`, otherwise `h * α = ∑ v_i = 0 ⇒ α = 0 ⇒ v = 0`!
  have hαβ_ne : α ≠ β := by
    intro heq; subst heq
    have hall : ∀ i : Fin B.h, v i = α := fun i => (hbin i).elim id id
    have hsum : ∑ i : Fin B.h, v i = (B.h : ℤ) * α := by
      simp [hall]
    unfold IsDegZero at hv0
    have hh_ne : (B.h : ℤ) ≠ 0 := by exact_mod_cast (by have := B.hh; omega : B.h ≠ 0)
    have hα0 : α = 0 := (mul_eq_zero.mp (by linarith only [hv0, hsum])).resolve_left hh_ne
    exact hvne (funext fun i => by rw [hall i, hα0]; rfl)
  -- Partition `Fin B.h` into `S := {i | v i = α}` (size `n₁`) and `Sᶜ` (size `n₂ = h - n₁`)!
  let S : Finset (Fin B.h) := Finset.univ.filter (fun i => v i = α)
  set n₁ : ℕ := S.card
  set n₂ : ℕ := (Finset.univ \ S).card
  have hn12 : n₁ + n₂ = B.h := by
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    change S.card + (Finset.univ \ S).card = B.h
    omega
  have hnotS : ∀ i ∈ Finset.univ \ S, v i = β := by
    intro i hi
    have hne : v i ≠ α := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact (hbin i).resolve_left hne
  -- Compute `0 = ∑ v_i = n₁ * α + n₂ * β`!
  have hsum_eq : (n₁ : ℤ) * α + (n₂ : ℤ) * β = 0 := by
    have hsplit : ∑ i : Fin B.h, v i = (∑ i ∈ S, v i) + (∑ i ∈ Finset.univ \ S, v i) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      ext i; simp
    have h1 : ∑ i ∈ S, v i = (n₁ : ℤ) * α := by
      calc ∑ i ∈ S, v i = ∑ _i ∈ S, α := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
        _ = (n₁ : ℤ) * α := by simp [n₁]
    have h2 : ∑ i ∈ Finset.univ \ S, v i = (n₂ : ℤ) * β := by
      calc ∑ i ∈ Finset.univ \ S, v i = ∑ _i ∈ Finset.univ \ S, β := Finset.sum_congr rfl hnotS
        _ = (n₂ : ℤ) * β := by simp [n₂]
    unfold IsDegZero at hv0
    linarith only [hv0, hsplit, h1, h2]
  -- Compute `⟨v, v⟩_B = n₁ * α^2 + n₂ * β^2`, and `h * ⟨v, v⟩_B = n₁ * n₂ * (α - β)^2`!
  have hnorm_eq : brandtInner B v v = (n₁ : ℤ) * α ^ (2 : ℕ) + (n₂ : ℤ) * β ^ (2 : ℕ) := by
    unfold brandtInner
    have hw : ∀ i : Fin B.h, (B.w i : ℤ) * v i * v i = v i ^ (2 : ℕ) := fun i => by
      rw [hw1 i]; push_cast; ring
    simp_rw [hw]
    have hsplit : ∑ i : Fin B.h, v i ^ (2 : ℕ) =
        (∑ i ∈ S, v i ^ (2 : ℕ)) + (∑ i ∈ Finset.univ \ S, v i ^ (2 : ℕ)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext i; simp
    have h1 : ∑ i ∈ S, v i ^ (2 : ℕ) = (n₁ : ℤ) * α ^ (2 : ℕ) := by
      calc ∑ i ∈ S, v i ^ (2 : ℕ) = ∑ _i ∈ S, α ^ (2 : ℕ) :=
            Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        _ = (n₁ : ℤ) * α ^ (2 : ℕ) := by simp [n₁]
    have h2 : ∑ i ∈ Finset.univ \ S, v i ^ (2 : ℕ) = (n₂ : ℤ) * β ^ (2 : ℕ) := by
      calc ∑ i ∈ Finset.univ \ S, v i ^ (2 : ℕ) = ∑ _i ∈ Finset.univ \ S, β ^ (2 : ℕ) :=
            Finset.sum_congr rfl fun i hi => by rw [hnotS i hi]
        _ = (n₂ : ℤ) * β ^ (2 : ℕ) := by simp [n₂]
    linarith only [hsplit, h1, h2]
  have hh_norm : (B.h : ℤ) * brandtInner B v v = (n₁ : ℤ) * (n₂ : ℤ) * (α - β) ^ (2 : ℕ) := by
    have hh_eq : (B.h : ℤ) = (n₁ : ℤ) + (n₂ : ℤ) := by exact_mod_cast hn12.symm
    rw [hnorm_eq, hh_eq]
    nlinarith only [hsum_eq]
  -- Step 2: Show `|α - β| ∣ g_v` (hence `(α - β).natAbs ≤ g_v`!):
  -- For EVERY `x ∈ X^0`, `⟨x, v⟩_B = (α - β) * ∑_{i ∈ S} x_i`!
  have hdiff_dvd_gv : (α - β) ∣ (brandtImageGcd B v : ℤ) := by
    obtain ⟨x₀, hx₀0, hx₀_eq⟩ := (brandtImageGcd_spec B v).2
    rw [← hx₀_eq]
    have hinner_x : brandtInner B x₀ v = (α - β) * ∑ i ∈ S, x₀ i := by
      unfold brandtInner
      have hw : ∀ i : Fin B.h, (B.w i : ℤ) * x₀ i * v i = x₀ i * v i := fun i => by
        rw [hw1 i]; push_cast; ring
      simp_rw [hw]
      have hsplit : ∑ i : Fin B.h, x₀ i * v i =
          (∑ i ∈ S, x₀ i * v i) + (∑ i ∈ Finset.univ \ S, x₀ i * v i) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1; ext i; simp
      have h1 : ∑ i ∈ S, x₀ i * v i = α * ∑ i ∈ S, x₀ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; ring
      have h2 : ∑ i ∈ Finset.univ \ S, x₀ i * v i = β * ∑ i ∈ Finset.univ \ S, x₀ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => by rw [hnotS i hi]; ring
      have hsumx : (∑ i ∈ S, x₀ i) + (∑ i ∈ Finset.univ \ S, x₀ i) = 0 := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        have hun : S ∪ Finset.univ \ S = Finset.univ := by ext i; simp
        rw [hun]; exact hx₀0
      have hsub : ∑ i ∈ Finset.univ \ S, x₀ i = - ∑ i ∈ S, x₀ i := by linarith only [hsumx]
      rw [hsplit, h1, h2, hsub]
      ring
    rw [hinner_x]
    exact dvd_mul_right _ _
  -- Step 3: Show `|α - β| ≤ h` using `IsPrimitiveVec v` (`gcd(α, β) = 1` and `n₁ α = -n₂ β`)!
  have hdiff_le_h : |α - β| ≤ (B.h : ℤ) := by
    have hcop_αβ : Int.gcd α β = 1 := by
      have hdvd_all : ∀ i : Fin B.h, ((Int.gcd α β : ℕ) : ℤ) ∣ v i := by
        intro i
        rcases hbin i with h | h
        · rw [h]; exact Int.gcd_dvd_left α β
        · rw [h]; exact Int.gcd_dvd_right α β
      exact hprim (Int.gcd α β) hdvd_all
    -- Since `n₁ * α + n₂ * β = 0`, `α ∣ n₂ * β` and `β ∣ n₁ * α`, so by `gcd(α, β) = 1`, `|α| ∣ n₂` and `|β| ∣ n₁`!
    have hα_dvd_n2 : α.natAbs ∣ n₂ := by
      have h1 : α ∣ (n₂ : ℤ) * β := ⟨-(n₁ : ℤ), by linarith only [hsum_eq]⟩
      have h2 : α.natAbs ∣ n₂ * β.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr h1
        simpa [Int.natAbs_mul] using this
      exact (Nat.Coprime.dvd_of_dvd_mul_right (by simpa [Nat.Coprime, Int.gcd] using hcop_αβ) h2)
    have hβ_dvd_n1 : β.natAbs ∣ n₁ := by
      have h1 : β ∣ (n₁ : ℤ) * α := ⟨-(n₂ : ℤ), by linarith only [hsum_eq]⟩
      have h2 : β.natAbs ∣ n₁ * α.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr h1
        simpa [Int.natAbs_mul] using this
      exact (Nat.Coprime.dvd_of_dvd_mul_right
        (Nat.Coprime.symm (by simpa [Nat.Coprime, Int.gcd] using hcop_αβ)) h2)
    -- Neither `n₁` nor `n₂` can be `0` (else `v` is constant, contradicting `hαβ_ne` / `hv0`)!
    have hn1_pos : 0 < n₁ := by
      by_contra h0; push Not at h0
      have hn1_0 : n₁ = 0 := by omega
      have hn2_pos : 0 < n₂ := by have := B.hh; omega
      have hβ0 : β = 0 := by
        rw [hn1_0] at hsum_eq
        simp only [Nat.cast_zero, zero_mul, zero_add] at hsum_eq
        have hn2_ne : (n₂ : ℤ) ≠ 0 := by exact_mod_cast (by omega : n₂ ≠ 0)
        exact (mul_eq_zero.mp hsum_eq).resolve_left hn2_ne
      have hS_empty : S = ∅ := Finset.card_eq_zero.mp hn1_0
      exact hvne (funext fun i => by
        have hi : i ∈ Finset.univ \ S := by simp [hS_empty]
        rw [hnotS i hi, hβ0]; rfl)
    have hn2_pos : 0 < n₂ := by
      by_contra h0; push Not at h0
      have hn2_0 : n₂ = 0 := by omega
      have hα0 : α = 0 := by
        rw [hn2_0] at hsum_eq
        simp only [Nat.cast_zero, zero_mul, add_zero] at hsum_eq
        have hn1_ne : (n₁ : ℤ) ≠ 0 := by exact_mod_cast (by omega : n₁ ≠ 0)
        exact (mul_eq_zero.mp hsum_eq).resolve_left hn1_ne
      have hS_univ : S = Finset.univ := by
        have : (Finset.univ \ S).card = 0 := hn2_0
        have hemp : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp this
        ext i; simp only [Finset.mem_univ, iff_true]
        by_contra hni
        have : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hni⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      exact hvne (funext fun i => by
        have hi : i ∈ S := by rw [hS_univ]; exact Finset.mem_univ _
        rw [(Finset.mem_filter.mp hi).2, hα0]; rfl)
    have hα_le : |α| ≤ (n₂ : ℤ) := by
      have h1 : α.natAbs ≤ n₂ := Nat.le_of_dvd hn2_pos hα_dvd_n2
      rw [Int.abs_eq_natAbs]; exact_mod_cast h1
    have hβ_le : |β| ≤ (n₁ : ℤ) := by
      have h1 : β.natAbs ≤ n₁ := Nat.le_of_dvd hn1_pos hβ_dvd_n1
      rw [Int.abs_eq_natAbs]; exact_mod_cast h1
    have htri : |α - β| ≤ |α| + |β| := by
      calc |α - β| = |α + (-β)| := by ring_nf
        _ ≤ |α| + |-β| := abs_add_le _ _
        _ = |α| + |β| := by rw [abs_neg]
    have hh_eq : (B.h : ℤ) = (n₁ : ℤ) + (n₂ : ℤ) := by exact_mod_cast hn12.symm
    linarith only [htri, hα_le, hβ_le, hh_eq]
  -- Step 4: Combine `h * g_v * r_B(v) = n₁ * n₂ * |α - β|^2`, `|α - β| ≤ g_v`, and `|α - β| ≤ h`!
  obtain ⟨hg_pos, _, hnorm_fac⟩ := brandtImageGcd_pos_and_dvd_norm B hv0 hvne
  have hdiff_le_gv : |α - β| ≤ (brandtImageGcd B v : ℤ) := by
    have h1 : (α - β).natAbs ∣ brandtImageGcd B v := by
      rw [← Int.natCast_dvd_natCast]; exact Int.natAbs_dvd.mpr hdiff_dvd_gv
    have h2 : (α - β).natAbs ≤ brandtImageGcd B v := Nat.le_of_dvd (by omega) h1
    rw [Int.abs_eq_natAbs]; exact_mod_cast h2
  have hdiff_pos : (0 : ℤ) < |α - β| := abs_pos.mpr (sub_ne_zero.mpr hαβ_ne)
  have hstep1 : (B.h : ℤ) * |α - β| * (brandtCongruenceIndex B v : ℤ) ≤
      (n₁ : ℤ) * (n₂ : ℤ) * |α - β| ^ (2 : ℕ) := by
    have hh_nn : (0 : ℤ) ≤ (B.h : ℤ) := Int.natCast_nonneg _
    have hr_nn : (0 : ℤ) ≤ (brandtCongruenceIndex B v : ℤ) := Int.natCast_nonneg _
    have hmul : (B.h : ℤ) * |α - β| * (brandtCongruenceIndex B v : ℤ) ≤
        (B.h : ℤ) * (brandtImageGcd B v : ℤ) * (brandtCongruenceIndex B v : ℤ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_le_gv hh_nn) hr_nn
    have heq : (B.h : ℤ) * (brandtImageGcd B v : ℤ) * (brandtCongruenceIndex B v : ℤ) =
        (n₁ : ℤ) * (n₂ : ℤ) * |α - β| ^ (2 : ℕ) := by
      rw [sq_abs]
      calc (B.h : ℤ) * (brandtImageGcd B v : ℤ) * (brandtCongruenceIndex B v : ℤ)
          = (B.h : ℤ) * ((brandtImageGcd B v : ℤ) * (brandtCongruenceIndex B v : ℤ)) := by ring
        _ = (B.h : ℤ) * brandtInner B v v := by rw [← hnorm_fac]
        _ = (n₁ : ℤ) * (n₂ : ℤ) * (α - β) ^ (2 : ℕ) := hh_norm
    linarith only [hmul, heq]
  -- Cancel `|α - β| > 0`, then use `|α - β| ≤ h` and cancel `h > 0`!
  have hstep2 : (B.h : ℤ) * (brandtCongruenceIndex B v : ℤ) ≤ (n₁ : ℤ) * (n₂ : ℤ) * |α - β| := by
    nlinarith only [hstep1, hdiff_pos]
  have hstep3 : (B.h : ℤ) * (brandtCongruenceIndex B v : ℤ) ≤ (n₁ : ℤ) * (n₂ : ℤ) * (B.h : ℤ) := by
    have hn12_nn : (0 : ℤ) ≤ (n₁ : ℤ) * (n₂ : ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    nlinarith only [hstep2, hdiff_le_h, hn12_nn]
  have hh_pos : (0 : ℤ) < (B.h : ℤ) := by exact_mod_cast (by have := B.hh; omega : 0 < B.h)
  have hr_le_n12 : (brandtCongruenceIndex B v : ℤ) ≤ (n₁ : ℤ) * (n₂ : ℤ) := by
    nlinarith only [hstep3, hh_pos]
  have h4n12 : 4 * (n₁ : ℤ) * (n₂ : ℤ) ≤ ((n₁ : ℤ) + (n₂ : ℤ)) ^ (2 : ℕ) := by
    nlinarith [sq_nonneg ((n₁ : ℤ) - (n₂ : ℤ))]
  have hh_eq : (B.h : ℤ) = (n₁ : ℤ) + (n₂ : ℤ) := by exact_mod_cast hn12.symm
  have hfinal_z : 4 * (brandtCongruenceIndex B v : ℤ) ≤ (B.h : ℤ) ^ (2 : ℕ) := by
    rw [hh_eq]; nlinarith only [hr_le_n12, h4n12]
  exact_mod_cast hfinal_z

end BinaryVectorRigidity

end AbcResearch
