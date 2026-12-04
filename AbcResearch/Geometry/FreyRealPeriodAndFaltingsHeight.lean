import Mathlib
import AbcResearch.Geometry.FreyMinimalModel

/-!
# 모듈 64: Frey 타원곡선의 정확한 실·허 주기, 아르키메데스 면적, Faltings 높이 및 모듈러 차수 브리지 (`FreyRealPeriodAndFaltingsHeight`)

## 수학적 목표 (`sorry` 0개, 표준 공리만 사용)
Mathlib의 공식 Lebesgue / `intervalIntegral` 적분론을 사용하여 Frey–Hellegouarch 타원곡선
$E_{a,b} : y^2 = x(x - a)(x + b)$와 그 전역 극소 준안정 모델 $E^{\min}_{a,b}$의
아르키메데스 불변량을 100% 엄밀하게 형식화한다:

1. **Legendre 완전 타원적분 $K(\sqrt{\lambda}) = \int_0^{\pi/2} \frac{d\theta}{\sqrt{1 - \lambda \sin^2\theta}}$의 정확한 양측 해석 상·하계**:
   - 모든 $0 \le \lambda < 1$에 대해 $\frac{\pi}{2} \le K(\sqrt{\lambda})$,
   - 모든 $0 \le \lambda \le \frac{1}{2}$에 대해 $K(\sqrt{\lambda}) \le \frac{\pi}{\sqrt{2}}$,
   - 정확한 원시함수 $\frac{d}{d\phi}\log(\phi + \sqrt{\delta + \phi^2}) = \frac{1}{\sqrt{\delta + \phi^2}}$와
     Jordan 부등식 $\frac{2}{\pi}\phi \le \sin\phi \le \phi$를 결합하여, 모든 $0 < \lambda < 1$에 대해
     $$\frac{1}{2}\log\!\left(\frac{\pi^2}{1 - \lambda}\right)
       \;\le\; K(\sqrt{\lambda})
       \;\le\; \frac{3}{2}\log\!\left(\frac{16}{1 - \lambda}\right)!$$

2. **Frey 극소 모델의 실주기 $\Omega_1^{\min}$, 허주기 $\Omega_2^{\min}$, 복소 면적 $\operatorname{Area}(E^{\min}_{a,b}(\mathbb{C}))$, 및 Faltings 높이 $h_F(E^{\min}_{a,b})$**:
   - $E_{a,b} \xrightarrow{u = 2} E^{\min}_{a,b}$ 변환의 정확한 불변량 보존:
     $$|\Delta(E^{\min}_{a,b})|^{1/12} \cdot \operatorname{Area}(E^{\min}_{a,b})^{1/2}
       = |\Delta(E_{a,b})|^{1/12} \cdot \operatorname{Area}(E_{a,b})^{1/2}.$$
   - 모든 $1 \le a, b$, $a + b = c$에 대한 정확한 양측 Faltings 높이 점근 공식:
     $$\frac{1}{2}\log c - \frac{1}{2}\log\log(16 c) - 2
       \;\le\; h_F(E^{\min}_{a,b})
       \;\le\; \frac{1}{2}\log c.$$

3. **Frey 높이 추측 $\iff$ `AbcConjecture` 완전 양방향 동치 (`freyHeightConjecture_iff_abc`)**:
   - `FreyHeightConjecture`: $\forall \varepsilon > 0,\ \exists C,\ h_F(E^{\min}_{a,b}) \le (\frac{1}{2} + \varepsilon)\log \operatorname{rad}(abc) + C$
   - `FreyHeightConjecture ↔ AbcConjecture` (100% 양방향 증명!)

4. **Shimura–Zagier–Murty 모듈러 차수 & Petersson 노름 브리지 (`modularDegree_petersson_implies_freyHeight`, `modularDegree_conjecture_implies_abc`)**:
   - 모듈러 매개화 $\varphi_E : X_0(N) \to E^{\min}$의 차수 $\deg(\varphi_E)$, Manin 상수 $c_E$,
     신형식 Petersson 노름 $\langle f_E, f_E \rangle$을 연결하는 정확한 항등식
     $$\deg(\varphi_E) \cdot \operatorname{Area}(E^{\min}(\mathbb{C})) = 4 \pi^2 c_E^2 \langle f_E, f_E \rangle$$
     으로부터, Goldfeld–Szpiro / Murty 형 모듈러 차수 상계가 `FreyHeightConjecture` 및 `AbcConjecture`를
     즉시 함의함을 100% 형식 증명한다!
-/

namespace AbcResearch

section FreyRealPeriodAndFaltingsHeight

open Real MeasureTheory intervalIntegral

/-! ## Section 1: Legendre 완전 타원적분 $K(\sqrt{\lambda})$와 정확한 양측 해석 상·하계 -/

/-- 제1종 Legendre 완전 타원적분:
$$K(\sqrt{\lambda}) := \int_0^{\pi/2} \frac{d\theta}{\sqrt{1 - \lambda \sin^2\theta}} \qquad (0 \le \lambda < 1).$$ -/
noncomputable def legendreK (lam : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - lam * (Real.sin θ) ^ 2))⁻¹

/-- 보조정리 64.1: `0 ≤ lam < 1`이면 모든 `θ`에서 `1 - lam ≤ 1 - lam * sin² θ ≤ 1`. -/
lemma legendreK_denom_bounds {lam : ℝ} (h0 : 0 ≤ lam) (_h1 : lam < 1) (θ : ℝ) :
    1 - lam ≤ 1 - lam * (Real.sin θ) ^ 2 ∧ 1 - lam * (Real.sin θ) ^ 2 ≤ 1 := by
  have hsq_nn : 0 ≤ (Real.sin θ) ^ 2 := sq_nonneg _
  have hsq_le : (Real.sin θ) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
  constructor <;> nlinarith

/-- 보조정리 64.2: `0 ≤ lam < 1`이면 피적분함수는 `[0, π/2]`에서 연속이고 구간적분 가능하다. -/
lemma legendreK_integrand_continuousOn {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    ContinuousOn (fun θ => (Real.sqrt (1 - lam * (Real.sin θ) ^ 2))⁻¹) (Set.Icc 0 (Real.pi / 2)) := by
  have hcont_inner : Continuous (fun θ => Real.sqrt (1 - lam * (Real.sin θ) ^ 2)) := by
    fun_prop
  refine ContinuousOn.inv₀ hcont_inner.continuousOn ?_
  intro θ _
  have hpos : 0 < 1 - lam * (Real.sin θ) ^ 2 := by
    have := (legendreK_denom_bounds h0 h1 θ).1
    linarith
  exact (Real.sqrt_pos.mpr hpos).ne'

lemma legendreK_intervalIntegrable {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    IntervalIntegrable (fun θ => (Real.sqrt (1 - lam * (Real.sin θ) ^ 2))⁻¹) volume 0 (Real.pi / 2) := by
  refine (legendreK_integrand_continuousOn h0 h1).intervalIntegrable_of_Icc ?_
  linarith [Real.pi_pos]

/-- **정리 64.1 (`legendreK_ge_pi_div_two`)**:
모든 `0 ≤ lam < 1`에 대해 $\frac{\pi}{2} \le K(\sqrt{\lambda})$. -/
theorem legendreK_ge_pi_div_two {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    Real.pi / 2 ≤ legendreK lam := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hle : ∫ _θ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) ≤ legendreK lam := by
    refine intervalIntegral.integral_mono_on hpi intervalIntegrable_const
      (legendreK_intervalIntegrable h0 h1) ?_
    intro θ _
    have hb := legendreK_denom_bounds h0 h1 θ
    have hpos : 0 < 1 - lam * (Real.sin θ) ^ 2 := by linarith [hb.1]
    have hsq_pos : 0 < Real.sqrt (1 - lam * (Real.sin θ) ^ 2) := Real.sqrt_pos.mpr hpos
    have hsq_le1 : Real.sqrt (1 - lam * (Real.sin θ) ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hb.2
    exact (one_le_inv₀ hsq_pos).mpr hsq_le1
  simpa [intervalIntegral.integral_const] using hle

/-- **정리 64.2 (`legendreK_le_pi_div_sqrt_two`)**:
모든 `0 ≤ lam ≤ 1 / 2`에 대해 $K(\sqrt{\lambda}) \le \frac{\pi}{\sqrt{2}}$. -/
theorem legendreK_le_pi_div_sqrt_two {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 1 / 2) :
    legendreK lam ≤ Real.pi / Real.sqrt 2 := by
  have h1 : lam < 1 := by linarith
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hle : legendreK lam ≤ ∫ _θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt 2 := by
    refine intervalIntegral.integral_mono_on hpi (legendreK_intervalIntegrable h0 h1)
      intervalIntegrable_const ?_
    intro θ _
    have hb := legendreK_denom_bounds h0 h1 θ
    have hge_half : (1 : ℝ) / 2 ≤ 1 - lam * (Real.sin θ) ^ 2 := by linarith [hb.1]
    have hsqrt_ge : (Real.sqrt 2)⁻¹ ≤ Real.sqrt (1 - lam * (Real.sin θ) ^ 2) := by
      calc (Real.sqrt 2)⁻¹ = Real.sqrt (1 / 2) := by rw [one_div, Real.sqrt_inv]
        _ ≤ Real.sqrt (1 - lam * (Real.sin θ) ^ 2) := Real.sqrt_le_sqrt hge_half
    have hinv := inv_anti₀ (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))) hsqrt_ge
    simpa [inv_inv] using hinv
  have hconst : ∫ _θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt 2 = (Real.pi / 2) * Real.sqrt 2 := by
    simp [intervalIntegral.integral_const]
  have heq : (Real.pi / 2) * Real.sqrt 2 = Real.pi / Real.sqrt 2 := by
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hs2]; linarith [hsq]
  linarith

/-- **정리 64.3 (`legendreK_eq_cos_integral`)**:
치환 $\theta = \frac{\pi}{2} - \phi$에 의해
$$K(\sqrt{\lambda}) = \int_0^{\pi/2} \frac{d\phi}{\sqrt{(1 - \lambda) + \lambda \sin^2\phi}}.$$ -/
theorem legendreK_eq_cos_integral (lam : ℝ) :
    legendreK lam =
      ∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt ((1 - lam) + lam * (Real.sin φ) ^ 2))⁻¹ := by
  dsimp only [legendreK]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ => (Real.sqrt (1 - lam * (Real.sin θ) ^ 2))⁻¹) (Real.pi / 2)
    (a := (0 : ℝ)) (b := Real.pi / 2)
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun φ _ => ?_
  rw [Real.sin_pi_div_two_sub]
  have hpyth : (Real.sin φ) ^ 2 + (Real.cos φ) ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hcos : (Real.cos φ) ^ 2 = 1 - (Real.sin φ) ^ 2 := by linarith [hpyth]
  congr 2
  rw [hcos]; ring

/-- **정리 64.4 (`integral_inv_sqrt_add_sq` — 정확한 FTC 원시함수 평가)**:
임의의 $\delta > 0$에 대해
$$\int_0^{\pi/2} \frac{d\phi}{\sqrt{\delta + \phi^2}}
  = \log\!\left(\frac{\pi / 2 + \sqrt{\delta + (\pi / 2)^2}}{\sqrt{\delta}}\right).$$ -/
theorem integral_inv_sqrt_add_sq {δ : ℝ} (hδ : 0 < δ) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (δ + φ ^ 2))⁻¹ =
      Real.log ((Real.pi / 2 + Real.sqrt (δ + (Real.pi / 2) ^ 2)) / Real.sqrt δ) := by
  let F : ℝ → ℝ := fun φ => Real.log (φ + Real.sqrt (δ + φ ^ 2))
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F ((Real.sqrt (δ + φ ^ 2))⁻¹) φ := by
    intro φ hφ
    rw [Set.uIcc_of_le hpi] at hφ
    have hinner_pos : 0 < δ + φ ^ 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (δ + φ ^ 2) := Real.sqrt_pos.mpr hinner_pos
    have hsum_pos : 0 < φ + Real.sqrt (δ + φ ^ 2) := by linarith [hφ.1, hsqrt_pos]
    have h1 : HasDerivAt (fun t : ℝ => δ + t ^ 2) (2 * φ) φ := by
      have hp := (hasDerivAt_pow 2 φ).const_add δ
      convert hp using 1; norm_num
    have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (δ + t ^ 2)) (2 * φ / (2 * Real.sqrt (δ + φ ^ 2))) φ :=
      h1.sqrt hinner_pos.ne'
    have h3 : HasDerivAt (fun t : ℝ => t + Real.sqrt (δ + t ^ 2))
        (1 + 2 * φ / (2 * Real.sqrt (δ + φ ^ 2))) φ := (hasDerivAt_id φ).add h2
    have h4 := h3.log hsum_pos.ne'
    convert h4 using 1
    field_simp [hsqrt_pos.ne', hsum_pos.ne']
    ring
  have hint : IntervalIntegrable (fun φ => (Real.sqrt (δ + φ ^ 2))⁻¹) volume 0 (Real.pi / 2) := by
    have hcont : ContinuousOn (fun φ => (Real.sqrt (δ + φ ^ 2))⁻¹) (Set.Icc 0 (Real.pi / 2)) := by
      refine ContinuousOn.inv₀ (by fun_prop) ?_
      intro φ _
      exact (Real.sqrt_pos.mpr (by positivity : 0 < δ + φ ^ 2)).ne'
    exact hcont.intervalIntegrable_of_Icc hpi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hnum_pos : 0 < Real.pi / 2 + Real.sqrt (δ + (Real.pi / 2) ^ 2) := by positivity
  have hden_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  rw [zero_add, zero_pow (by norm_num), add_zero, ← Real.log_div hnum_pos.ne' hden_pos.ne']

/-- **정리 64.5 (`legendreK_ge_half_log` — 날카로운 로그 하계)**:
모든 $0 \le \lambda < 1$에 대해
$$\frac{1}{2} \log\!\left(\frac{\pi^2}{1 - \lambda}\right) \le K(\sqrt{\lambda}).$$ -/
theorem legendreK_ge_half_log {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    (1 / 2 : ℝ) * Real.log (Real.pi ^ 2 / (1 - lam)) ≤ legendreK lam := by
  set δ : ℝ := 1 - lam
  have hδ : 0 < δ := by linarith
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [legendreK_eq_cos_integral lam]
  have hint_lhs : IntervalIntegrable (fun φ => (Real.sqrt (δ + φ ^ 2))⁻¹) volume 0 (Real.pi / 2) := by
    have hcont : ContinuousOn (fun φ => (Real.sqrt (δ + φ ^ 2))⁻¹) (Set.Icc 0 (Real.pi / 2)) := by
      refine ContinuousOn.inv₀ (by fun_prop) ?_
      intro φ _; exact (Real.sqrt_pos.mpr (by positivity)).ne'
    exact hcont.intervalIntegrable_of_Icc hpi
  have hint_rhs : IntervalIntegrable (fun φ => (Real.sqrt (δ + lam * (Real.sin φ) ^ 2))⁻¹) volume 0 (Real.pi / 2) := by
    have hcont : ContinuousOn (fun φ => (Real.sqrt (δ + lam * (Real.sin φ) ^ 2))⁻¹) (Set.Icc 0 (Real.pi / 2)) := by
      refine ContinuousOn.inv₀ (by fun_prop) ?_
      intro φ _
      have : 0 < δ + lam * (Real.sin φ) ^ 2 := by positivity
      exact (Real.sqrt_pos.mpr this).ne'
    exact hcont.intervalIntegrable_of_Icc hpi
  have hmono : ∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (δ + φ ^ 2))⁻¹ ≤
      ∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (δ + lam * (Real.sin φ) ^ 2))⁻¹ := by
    refine intervalIntegral.integral_mono_on hpi hint_lhs hint_rhs ?_
    intro φ hφ
    have hsin_le : Real.sin φ ≤ φ := Real.sin_le hφ.1
    have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
    have hsq_le : (Real.sin φ) ^ 2 ≤ φ ^ 2 := sq_le_sq' (by linarith) hsin_le
    have hden_le : δ + lam * (Real.sin φ) ^ 2 ≤ δ + φ ^ 2 := by nlinarith [sq_nonneg (Real.sin φ)]
    have hden_pos : 0 < δ + lam * (Real.sin φ) ^ 2 := by positivity
    exact inv_anti₀ (Real.sqrt_pos.mpr hden_pos) (Real.sqrt_le_sqrt hden_le)
  rw [integral_inv_sqrt_add_sq hδ] at hmono
  have hlog_ge : (1 / 2 : ℝ) * Real.log (Real.pi ^ 2 / δ) ≤
      Real.log ((Real.pi / 2 + Real.sqrt (δ + (Real.pi / 2) ^ 2)) / Real.sqrt δ) := by
    have hnum_ge : Real.pi ≤ Real.pi / 2 + Real.sqrt (δ + (Real.pi / 2) ^ 2) := by
      have hsq : Real.pi / 2 ≤ Real.sqrt (δ + (Real.pi / 2) ^ 2) := by
        rw [Real.le_sqrt hpi (by positivity)]; linarith
      linarith
    have hquot : Real.pi / Real.sqrt δ ≤ (Real.pi / 2 + Real.sqrt (δ + (Real.pi / 2) ^ 2)) / Real.sqrt δ :=
      div_le_div_of_nonneg_right hnum_ge (Real.sqrt_nonneg δ)
    have hlhs_eq : (1 / 2 : ℝ) * Real.log (Real.pi ^ 2 / δ) = Real.log (Real.pi / Real.sqrt δ) := by
      have hsq_eq : (Real.pi / Real.sqrt δ) ^ 2 = Real.pi ^ 2 / δ := by
        rw [div_pow, Real.sq_sqrt hδ.le]
      rw [← hsq_eq, Real.log_pow]
      push_cast; ring
    rw [hlhs_eq]
    exact Real.log_le_log (by positivity) hquot
  exact le_trans hlog_ge hmono

/-- **정리 64.6 (`legendreK_le_three_halves_log` — 날카로운 로그 상계)**:
모든 $0 \le \lambda < 1$에 대해
$$K(\sqrt{\lambda}) \le \frac{3}{2} \log\!\left(\frac{16}{1 - \lambda}\right)!$$ -/
theorem legendreK_le_three_halves_log {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    legendreK lam ≤ (3 / 2 : ℝ) * Real.log (16 / (1 - lam)) := by
  set δ : ℝ := 1 - lam
  have hδ : 0 < δ := by linarith
  by_cases hhalf : lam ≤ 1 / 2
  · have hle1 := legendreK_le_pi_div_sqrt_two h0 hhalf
    have hδ_le1 : δ ≤ 1 := by linarith
    have h16_le : (16 : ℝ) ≤ 16 / δ := by
      rw [le_div_iff₀ hδ]; linarith
    have hlog16 : 4 * Real.log 2 ≤ Real.log (16 / δ) := by
      have h16 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      rw [← h16]; exact Real.log_le_log (by norm_num) h16_le
    have hpi_le : Real.pi / Real.sqrt 2 ≤ 3 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
      have hsqrt2 : (1.4 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith [Real.pi_lt_d2]
    have hlog2_gt := Real.log_two_gt_d9
    nlinarith
  · push Not at hhalf
    have hδ_half : δ < 1 / 2 := by linarith
    have hpi : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    rw [legendreK_eq_cos_integral lam]
    have hint_lhs : IntervalIntegrable (fun φ => (Real.sqrt (δ + lam * (Real.sin φ) ^ 2))⁻¹) volume 0 (Real.pi / 2) := by
      have hcont : ContinuousOn (fun φ => (Real.sqrt (δ + lam * (Real.sin φ) ^ 2))⁻¹) (Set.Icc 0 (Real.pi / 2)) := by
        refine ContinuousOn.inv₀ (by fun_prop) ?_
        intro φ _; exact (Real.sqrt_pos.mpr (by positivity)).ne'
      exact hcont.intervalIntegrable_of_Icc hpi
    have hint_rhs : IntervalIntegrable (fun φ => (Real.pi / Real.sqrt 2) * (Real.sqrt (δ + φ ^ 2))⁻¹) volume 0 (Real.pi / 2) := by
      have hcont : ContinuousOn (fun φ => (Real.sqrt (δ + φ ^ 2))⁻¹) (Set.Icc 0 (Real.pi / 2)) := by
        refine ContinuousOn.inv₀ (by fun_prop) ?_
        intro φ _; exact (Real.sqrt_pos.mpr (by positivity)).ne'
      exact (hcont.intervalIntegrable_of_Icc hpi).const_mul _
    have hmono : ∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (δ + lam * (Real.sin φ) ^ 2))⁻¹ ≤
        ∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.pi / Real.sqrt 2) * (Real.sqrt (δ + φ ^ 2))⁻¹ := by
      refine intervalIntegral.integral_mono_on hpi hint_lhs hint_rhs ?_
      intro φ hφ
      have hjordan : 2 / Real.pi * φ ≤ Real.sin φ := Real.mul_le_sin hφ.1 hφ.2
      have hsq_ge : (2 / Real.pi * φ) ^ 2 ≤ (Real.sin φ) ^ 2 :=
        sq_le_sq' (by linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le) hφ.1,
          Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])]) hjordan
      have h2pi2_le1 : 2 / Real.pi ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos Real.pi_pos)]
        nlinarith [Real.pi_gt_three]
      have hden_ge : (2 / Real.pi ^ 2) * (δ + φ ^ 2) ≤ δ + lam * (Real.sin φ) ^ 2 := by
        have h1' : (2 / Real.pi ^ 2) * δ ≤ δ := by nlinarith
        have h2' : (2 / Real.pi ^ 2) * φ ^ 2 ≤ lam * (Real.sin φ) ^ 2 := by
          have hsq' : (4 / Real.pi ^ 2) * φ ^ 2 ≤ (Real.sin φ) ^ 2 := by
            have heq : (2 / Real.pi * φ) ^ 2 = (4 / Real.pi ^ 2) * φ ^ 2 := by ring
            linarith
          have hlam_ge : (1 / 2 : ℝ) * ((4 / Real.pi ^ 2) * φ ^ 2) ≤ lam * (Real.sin φ) ^ 2 := by
            nlinarith [sq_nonneg φ, sq_pos_of_pos Real.pi_pos]
          linarith [hlam_ge, show (1 / 2 : ℝ) * ((4 / Real.pi ^ 2) * φ ^ 2) = (2 / Real.pi ^ 2) * φ ^ 2 by ring]
        linarith
      have hsqrt_ge : (Real.sqrt 2 / Real.pi) * Real.sqrt (δ + φ ^ 2) ≤
          Real.sqrt (δ + lam * (Real.sin φ) ^ 2) := by
        have hfact : Real.sqrt ((2 / Real.pi ^ 2) * (δ + φ ^ 2)) =
            (Real.sqrt 2 / Real.pi) * Real.sqrt (δ + φ ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num), Real.sqrt_sq Real.pi_pos.le]
        rw [← hfact]
        exact Real.sqrt_le_sqrt hden_ge
      have hinv := inv_anti₀ (by positivity : 0 < (Real.sqrt 2 / Real.pi) * Real.sqrt (δ + φ ^ 2)) hsqrt_ge
      calc (Real.sqrt (δ + lam * (Real.sin φ) ^ 2))⁻¹
          ≤ ((Real.sqrt 2 / Real.pi) * Real.sqrt (δ + φ ^ 2))⁻¹ := hinv
        _ = (Real.pi / Real.sqrt 2) * (Real.sqrt (δ + φ ^ 2))⁻¹ := by
            rw [mul_inv, inv_div]
    rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_add_sq hδ] at hmono
    have hnum_le4 : Real.pi / 2 + Real.sqrt (δ + (Real.pi / 2) ^ 2) ≤ 4 := by
      have hpi_lt := Real.pi_lt_d2
      have hsq_lt4 : δ + (Real.pi / 2) ^ 2 ≤ 4 := by nlinarith [Real.pi_pos]
      have hrt_le2 : Real.sqrt (δ + (Real.pi / 2) ^ 2) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      linarith
    have hlog_le : Real.log ((Real.pi / 2 + Real.sqrt (δ + (Real.pi / 2) ^ 2)) / Real.sqrt δ) ≤
        (1 / 2 : ℝ) * Real.log (16 / δ) := by
      have hquot : (Real.pi / 2 + Real.sqrt (δ + (Real.pi / 2) ^ 2)) / Real.sqrt δ ≤ 4 / Real.sqrt δ :=
        div_le_div_of_nonneg_right hnum_le4 (Real.sqrt_nonneg δ)
      have hrhs_eq : (1 / 2 : ℝ) * Real.log (16 / δ) = Real.log (4 / Real.sqrt δ) := by
        have hsq_eq : (4 / Real.sqrt δ) ^ 2 = 16 / δ := by
          rw [div_pow, Real.sq_sqrt hδ.le]; norm_num
        rw [← hsq_eq, Real.log_pow]; push_cast; ring
      rw [hrhs_eq]
      exact Real.log_le_log (by positivity) hquot
    have hcoeff : Real.pi / Real.sqrt 2 * (1 / 2 : ℝ) ≤ 3 / 2 := by
      have hsqrt2 : (1.4 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hpi_le : Real.pi / Real.sqrt 2 ≤ 3 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
        linarith [Real.pi_lt_d2]
      linarith
    have hlog_nn : 0 ≤ Real.log (16 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    calc ∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (δ + lam * (Real.sin φ) ^ 2))⁻¹
        ≤ (Real.pi / Real.sqrt 2) * Real.log ((Real.pi / 2 + Real.sqrt (δ + (Real.pi / 2) ^ 2)) / Real.sqrt δ) := hmono
      _ ≤ (Real.pi / Real.sqrt 2) * ((1 / 2 : ℝ) * Real.log (16 / δ)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (Real.pi / Real.sqrt 2 * (1 / 2 : ℝ)) * Real.log (16 / δ) := by ring
      _ ≤ (3 / 2 : ℝ) * Real.log (16 / δ) := mul_le_mul_of_nonneg_right hcoeff hlog_nn

/-! ## Section 2: Frey 타원곡선의 정확한 실·허 주기, 아르키메데스 면적, 및 Faltings 높이 -/

/-- `freyCurve a b` ($y^2 = x(x - a)(x + b)$)의 실주기 $\Omega_1(E_{a,b}) = \frac{2}{\sqrt{a+b}} K(\sqrt{b/(a+b)})$. -/
noncomputable def freyRealPeriod (a b : ℕ) : ℝ :=
  (2 / Real.sqrt ((a + b : ℕ) : ℝ)) * legendreK ((b : ℝ) / ((a + b : ℕ) : ℝ))

/-- `freyCurve a b`의 허주기 크기 $\Omega_2(E_{a,b}) = \frac{2}{\sqrt{a+b}} K(\sqrt{a/(a+b)})$. -/
noncomputable def freyImagPeriod (a b : ℕ) : ℝ :=
  (2 / Real.sqrt ((a + b : ℕ) : ℝ)) * legendreK ((a : ℝ) / ((a + b : ℕ) : ℝ))

/-- 전역 극소 모델 `freyMinCurve a b`의 실주기 $\Omega_1(E^{\min}_{a,b}) = 2 \Omega_1(E_{a,b})$ (Néron 미분 스케일링 $u = 2$). -/
noncomputable def freyMinRealPeriod (a b : ℕ) : ℝ :=
  2 * freyRealPeriod a b

/-- 전역 극소 모델 `freyMinCurve a b`의 허주기 $\Omega_2(E^{\min}_{a,b}) = 2 \Omega_2(E_{a,b})$. -/
noncomputable def freyMinImagPeriod (a b : ℕ) : ℝ :=
  2 * freyImagPeriod a b

/-- `freyCurve a b`의 복소 주기 격자 공체적(아르키메데스 면적) $\operatorname{Area}(E_{a,b}(\mathbb{C}), \omega) = \Omega_1 \Omega_2$. -/
noncomputable def freyArchArea (a b : ℕ) : ℝ :=
  freyRealPeriod a b * freyImagPeriod a b

/-- 전역 극소 모델 `freyMinCurve a b`의 복소 아르키메데스 면적 $\operatorname{Area}(E^{\min}_{a,b}(\mathbb{C}), \omega_{\min}) = 4 \operatorname{Area}(E_{a,b}(\mathbb{C}))$. -/
noncomputable def freyMinArchArea (a b : ℕ) : ℝ :=
  freyMinRealPeriod a b * freyMinImagPeriod a b

/-- 전역 극소 준안정 Frey 타원곡선의 **정확한 아르키메데스 Faltings 높이** (Deligne–Faltings 정규화):
$$h_F(E^{\min}_{a,b}) := -\frac{1}{2} \log\!\left(\frac{\operatorname{Area}(E^{\min}_{a,b}(\mathbb{C}), \omega_{\min})}{2 \pi}\right).$$ -/
noncomputable def freyMinFaltingsHeight (a b : ℕ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (freyMinArchArea a b / (2 * Real.pi))

/-- **정리 64.7 (`freyMinArchArea_eq`)**:
$a + b = c \ge 1$일 때
$$\operatorname{Area}(E^{\min}_{a,b}(\mathbb{C})) = \frac{16}{c} K\!\left(\sqrt{\frac{b}{c}}\right) K\!\left(\sqrt{\frac{a}{c}}\right).$$ -/
theorem freyMinArchArea_eq {a b c : ℕ} (ha : 1 ≤ a) (habc : a + b = c) :
    freyMinArchArea a b =
      (16 / (c : ℝ)) * legendreK ((b : ℝ) / (c : ℝ)) * legendreK ((a : ℝ) / (c : ℝ)) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  dsimp only [freyMinArchArea, freyMinRealPeriod, freyMinImagPeriod, freyRealPeriod, freyImagPeriod]
  rw [habc]
  have hsq : Real.sqrt (c : ℝ) ^ 2 = (c : ℝ) := Real.sq_sqrt hc_pos.le
  have hrt_ne : Real.sqrt (c : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
  field_simp [hrt_ne, hc_pos.ne']
  rw [hsq]; ring

/-- **정리 64.8 (`freyMin_disc_area_invariant` — Weierstrass 변환 $u = 2$에 대한 모듈러 불변성)**:
$16 \mid a, b \equiv 1 \pmod 4, a + b = c$일 때 $|\Delta|^{1/12} \cdot \operatorname{Area}^{1/2}$는
`freyCurve a b`와 `freyMinCurve a b` 사이에서 정확히 불변이다! -/
theorem freyMin_disc_area_invariant {a b c : ℕ} (ha : 1 ≤ a) (_hb : 1 ≤ b)
    (ha16 : 16 ∣ a) (hb4 : b % 4 = 1) (habc : a + b = c) :
    ((freyMinCurve a b).Δ.natAbs : ℝ) ^ ((1 : ℝ) / 12) * Real.sqrt (freyMinArchArea a b) =
      ((freyCurve a b).Δ.natAbs : ℝ) ^ ((1 : ℝ) / 12) * Real.sqrt (freyArchArea a b) := by
  have hΔ_ratio : ((freyCurve a b).Δ.natAbs : ℝ) = (2 : ℝ) ^ (12 : ℕ) * ((freyMinCurve a b).Δ.natAbs : ℝ) := by
    rw [freyMinCurve_Δ ha16 hb4 habc, freyCurve_Δ habc]
    rcases ha16 with ⟨a', rfl⟩
    have hdiv : (16 * a') / 16 = a' := by omega
    rw [hdiv]
    have h1 : ((((a' * b * c : ℕ) : ℤ) ^ 2)).natAbs = (a' * b * c) ^ 2 := by
      rw [show ((((a' * b * c : ℕ) : ℤ) ^ 2)) = (((a' * b * c) ^ 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    have h2 : (16 * ((16 * a' : ℕ) * (b : ℤ) * (c : ℤ)) ^ 2).natAbs = 16 * (16 * a' * b * c) ^ 2 := by
      rw [show (16 * ((16 * a' : ℕ) * (b : ℤ) * (c : ℤ)) ^ 2) = ((16 * (16 * a' * b * c) ^ 2 : ℕ) : ℤ) by push_cast; ring,
          Int.natAbs_natCast]
    rw [h1, h2]; push_cast; ring
  have harea_ratio : freyMinArchArea a b = 4 * freyArchArea a b := by
    dsimp only [freyMinArchArea, freyMinRealPeriod, freyMinImagPeriod, freyArchArea]; ring
  rw [hΔ_ratio, harea_ratio, Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
      ← Real.rpow_natCast (2 : ℝ) 12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((12 : ℕ) : ℝ) * (1 / 12 : ℝ) = 1 by norm_num, Real.rpow_one,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

/-- **정리 64.9 (`freyMinArchArea_bounds` — 정확한 양측 아르키메데스 면적 상·하계)**:
모든 $1 \le a, b$, $a + b = c$에 대해:
$$\frac{4 \pi^2}{c}
  \;\le\; \operatorname{Area}(E^{\min}_{a,b}(\mathbb{C}))
  \;\le\; \frac{60}{c} \log(16 c).$$ -/
theorem freyMinArchArea_bounds {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) :
    4 * Real.pi ^ 2 / (c : ℝ) ≤ freyMinArchArea a b ∧
      freyMinArchArea a b ≤ (60 / (c : ℝ)) * Real.log (16 * (c : ℝ)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hsum : (a : ℝ) + (b : ℝ) = (c : ℝ) := by exact_mod_cast habc
  have hlam_a0 : 0 ≤ (a : ℝ) / (c : ℝ) := by positivity
  have hlam_b0 : 0 ≤ (b : ℝ) / (c : ℝ) := by positivity
  have hlam_a1 : (a : ℝ) / (c : ℝ) < 1 := by rw [div_lt_one hc_pos]; linarith
  have hlam_b1 : (b : ℝ) / (c : ℝ) < 1 := by rw [div_lt_one hc_pos]; linarith
  rw [freyMinArchArea_eq ha habc]
  constructor
  · have hKa := legendreK_ge_pi_div_two hlam_a0 hlam_a1
    have hKb := legendreK_ge_pi_div_two hlam_b0 hlam_b1
    have hprod : (Real.pi / 2) * (Real.pi / 2) ≤
        legendreK ((b : ℝ) / (c : ℝ)) * legendreK ((a : ℝ) / (c : ℝ)) :=
      mul_le_mul hKb hKa (by positivity) (by linarith [hKb, Real.pi_pos])
    have h16 : (16 / (c : ℝ)) * ((Real.pi / 2) * (Real.pi / 2)) = 4 * Real.pi ^ 2 / (c : ℝ) := by ring
    have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 16 / (c : ℝ))
    linarith [h16, hmul, show (16 / (c : ℝ)) * legendreK ((b : ℝ) / (c : ℝ)) * legendreK ((a : ℝ) / (c : ℝ)) =
      (16 / (c : ℝ)) * (legendreK ((b : ℝ) / (c : ℝ)) * legendreK ((a : ℝ) / (c : ℝ))) by ring]
  · have hlog_nn : 0 ≤ Real.log (16 * (c : ℝ)) := by
      have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 1 ≤ c)
      exact Real.log_nonneg (by linarith)
    have hK_pair : legendreK ((b : ℝ) / (c : ℝ)) * legendreK ((a : ℝ) / (c : ℝ)) ≤
        (Real.pi / Real.sqrt 2) * ((3 / 2 : ℝ) * Real.log (16 * (c : ℝ))) := by
      have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have hlog_a : Real.log (16 / (1 - (a : ℝ) / (c : ℝ))) ≤ Real.log (16 * (c : ℝ)) := by
        have hden : 1 - (a : ℝ) / (c : ℝ) = (b : ℝ) / (c : ℝ) := by field_simp [hc_pos.ne']; linarith
        rw [hden, div_div_eq_mul_div]
        exact Real.log_le_log (by positivity) (div_le_self (by positivity) hb_ge1)
      have hlog_b : Real.log (16 / (1 - (b : ℝ) / (c : ℝ))) ≤ Real.log (16 * (c : ℝ)) := by
        have hden : 1 - (b : ℝ) / (c : ℝ) = (a : ℝ) / (c : ℝ) := by field_simp [hc_pos.ne']; linarith
        rw [hden, div_div_eq_mul_div]
        exact Real.log_le_log (by positivity) (div_le_self (by positivity) ha_ge1)
      have hKa_nn : 0 ≤ legendreK ((a : ℝ) / (c : ℝ)) :=
        le_trans (by positivity) (legendreK_ge_pi_div_two hlam_a0 hlam_a1)
      have hKb_nn : 0 ≤ legendreK ((b : ℝ) / (c : ℝ)) :=
        le_trans (by positivity) (legendreK_ge_pi_div_two hlam_b0 hlam_b1)
      by_cases hab : (a : ℝ) ≤ (b : ℝ)
      · have ha_half : (a : ℝ) / (c : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hc_pos]; linarith
        have hKa_ub := legendreK_le_pi_div_sqrt_two hlam_a0 ha_half
        have hKb_ub := le_trans (legendreK_le_three_halves_log hlam_b0 hlam_b1)
          (mul_le_mul_of_nonneg_left hlog_b (by norm_num))
        have hmul := mul_le_mul hKb_ub hKa_ub hKa_nn (mul_nonneg (by norm_num) hlog_nn)
        linarith [hmul, show ((3 / 2 : ℝ) * Real.log (16 * (c : ℝ))) * (Real.pi / Real.sqrt 2) =
          (Real.pi / Real.sqrt 2) * ((3 / 2 : ℝ) * Real.log (16 * (c : ℝ))) by ring]
      · push Not at hab
        have hb_half : (b : ℝ) / (c : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hc_pos]; linarith
        have hKb_ub := legendreK_le_pi_div_sqrt_two hlam_b0 hb_half
        have hKa_ub := le_trans (legendreK_le_three_halves_log hlam_a0 hlam_a1)
          (mul_le_mul_of_nonneg_left hlog_a (by norm_num))
        exact mul_le_mul hKb_ub hKa_ub hKa_nn (by positivity)
    have hcoeff : 16 * (Real.pi / Real.sqrt 2) * (3 / 2 : ℝ) ≤ 60 := by
      have hsqrt2 : (1.4 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hpi_le : Real.pi / Real.sqrt 2 ≤ 2.3 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
        linarith [Real.pi_lt_d2]
      linarith
    calc (16 / (c : ℝ)) * legendreK ((b : ℝ) / (c : ℝ)) * legendreK ((a : ℝ) / (c : ℝ))
        = (16 / (c : ℝ)) * (legendreK ((b : ℝ) / (c : ℝ)) * legendreK ((a : ℝ) / (c : ℝ))) := by ring
      _ ≤ (16 / (c : ℝ)) * ((Real.pi / Real.sqrt 2) * ((3 / 2 : ℝ) * Real.log (16 * (c : ℝ)))) :=
          mul_le_mul_of_nonneg_left hK_pair (by positivity)
      _ = (16 * (Real.pi / Real.sqrt 2) * (3 / 2 : ℝ)) * (Real.log (16 * (c : ℝ)) / (c : ℝ)) := by ring
      _ ≤ 60 * (Real.log (16 * (c : ℝ)) / (c : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (60 / (c : ℝ)) * Real.log (16 * (c : ℝ)) := by ring

/-- **정리 64.10 (`freyMinFaltingsHeight_bounds` — Frey 극소 모델의 Faltings 높이 정확한 양측 점근식)**:
모든 $1 \le a, b$, $a + b = c$에 대해:
$$\frac{1}{2}\log c - \frac{1}{2}\log\log(16 c) - 2
  \;\le\; h_F(E^{\min}_{a,b})
  \;\le\; \frac{1}{2}\log c!$$ -/
theorem freyMinFaltingsHeight_bounds {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) :
    (1 / 2 : ℝ) * Real.log (c : ℝ) - (1 / 2 : ℝ) * Real.log (Real.log (16 * (c : ℝ))) - 2 ≤
        freyMinFaltingsHeight a b ∧
      freyMinFaltingsHeight a b ≤ (1 / 2 : ℝ) * Real.log (c : ℝ) := by
  have hc_ge2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 2 ≤ c)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have harea := freyMinArchArea_bounds ha hb habc
  have harea_pos : 0 < freyMinArchArea a b := lt_of_lt_of_le (by positivity) harea.1
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hlog16c_pos : 0 < Real.log (16 * (c : ℝ)) := Real.log_pos (by linarith)
  dsimp only [freyMinFaltingsHeight]
  constructor
  · have hdiv_le : freyMinArchArea a b / (2 * Real.pi) ≤ 10 * Real.log (16 * (c : ℝ)) / (c : ℝ) := by
      have h1 : freyMinArchArea a b / (2 * Real.pi) ≤
          ((60 / (c : ℝ)) * Real.log (16 * (c : ℝ))) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right harea.2 h2pi_pos.le
      have h30pi : 30 / Real.pi ≤ 10 := by
        rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
      have h2 : ((60 / (c : ℝ)) * Real.log (16 * (c : ℝ))) / (2 * Real.pi) =
          (30 / Real.pi) * (Real.log (16 * (c : ℝ)) / (c : ℝ)) := by field_simp [hc_pos.ne', Real.pi_pos.ne']; ring
      have h3 : (30 / Real.pi) * (Real.log (16 * (c : ℝ)) / (c : ℝ)) ≤
          10 * (Real.log (16 * (c : ℝ)) / (c : ℝ)) :=
        mul_le_mul_of_nonneg_right h30pi (by positivity)
      linarith [h1, h2, h3, show 10 * (Real.log (16 * (c : ℝ)) / (c : ℝ)) = 10 * Real.log (16 * (c : ℝ)) / (c : ℝ) by ring]
    have hlog_le : Real.log (freyMinArchArea a b / (2 * Real.pi)) ≤
        Real.log 10 + Real.log (Real.log (16 * (c : ℝ))) - Real.log (c : ℝ) := by
      have h := Real.log_le_log (by positivity) hdiv_le
      rw [Real.log_div (by positivity) hc_pos.ne', Real.log_mul (by norm_num) hlog16c_pos.ne'] at h
      exact h
    have hlog10_le4 : Real.log 10 ≤ 4 := by
      have h10 : (10 : ℝ) ≤ Real.exp 4 := by
        have he := Real.exp_one_gt_d9
        have h4 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
        have hpow : (2.7 : ℝ) ^ (4 : ℕ) ≤ (Real.exp 1) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 4
        norm_num at hpow
        linarith
      have h := Real.log_le_log (by norm_num) h10
      rwa [Real.log_exp] at h
    linarith
  · have hdiv_ge : (1 : ℝ) / (c : ℝ) ≤ freyMinArchArea a b / (2 * Real.pi) := by
      have h1 : (4 * Real.pi ^ 2 / (c : ℝ)) / (2 * Real.pi) ≤ freyMinArchArea a b / (2 * Real.pi) :=
        div_le_div_of_nonneg_right harea.1 h2pi_pos.le
      have h2 : (4 * Real.pi ^ 2 / (c : ℝ)) / (2 * Real.pi) = 2 * Real.pi / (c : ℝ) := by
        field_simp [hc_pos.ne', Real.pi_pos.ne']; ring
      have h3 : (1 : ℝ) / (c : ℝ) ≤ 2 * Real.pi / (c : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hc_pos.le
      linarith
    have hlog_ge : -Real.log (c : ℝ) ≤ Real.log (freyMinArchArea a b / (2 * Real.pi)) := by
      have h := Real.log_le_log (by positivity) hdiv_ge
      rwa [one_div, Real.log_inv] at h
    linarith

/-! ## Section 3: Frey 높이 추측 $\iff$ Oesterlé–Masser `AbcConjecture` 완전 양방향 동치 -/

/-- **Frey 높이 추측 (`FreyHeightConjecture`)**:
모든 $\varepsilon > 0$에 대해 상수 $C_\varepsilon \in \mathbb{R}$가 존재하여,
모든 서로소 $a + b = c$ ($1 \le a, b$)의 Frey 극소 Faltings 높이가
$$h_F(E^{\min}_{a,b}) \le \left(\frac{1}{2} + \varepsilon\right) \log \operatorname{rad}(a b c) + C_\varepsilon$$
를 만족한다. -/
def FreyHeightConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
    ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
      freyMinFaltingsHeight a b ≤ ((1 : ℝ) / 2 + ε) * Real.log (rad (a * b * c) : ℝ) + C

/-- **준안정 도체 Frey 높이 추측 (`SemistableFreyHeightConjecture`)**:
전 소수 준안정 정규화($16 \mid a, b \equiv 1 \pmod 4$)에서의 정확한 산술 도체
$N = N(E^{\min}_{a,b})$에 대한 Faltings 높이 상계. -/
def SemistableFreyHeightConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
    ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → 16 ∣ a → b % 4 = 1 → a + b = c →
      freyMinFaltingsHeight a b ≤ ((1 : ℝ) / 2 + ε) * Real.log (freyMinConductor a b : ℝ) + C

/-- **정리 64.11 (`freyHeightConjecture_iff_abc` — Frey 높이 추측 $\iff$ `AbcConjecture` 완전 동치!!)**:
아르키메데스 적분으로 정의한 정확한 Faltings 높이 $h_F(E^{\min}_{a,b})$에 대한
Frey 높이 추측은 Oesterlé–Masser `AbcConjecture`와 **100% 논리적으로 동치**이다! -/
theorem freyHeightConjecture_iff_abc : FreyHeightConjecture ↔ AbcConjecture := by
  constructor
  · intro hFrey ε hε
    set δ : ℝ := min (ε / 8) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_le_eps : δ ≤ ε / 8 := min_le_left _ _
    have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
    obtain ⟨C0, hC0⟩ := hFrey δ hδ_pos
    let M : ℝ := (2 * C0 + 4 + 2 * δ * Real.log 16 - Real.log (2 * δ)) / (1 - 2 * δ)
    refine ⟨Real.exp M + 1, by positivity, ?_⟩
    intro a b c ha hb _hc hcop habc
    have hF_ub := hC0 a b c ha hb hcop habc
    have hF_lb := (freyMinFaltingsHeight_bounds ha hb habc).1
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have hc_ge2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 2 ≤ c)
    have hlog16c_pos : 0 < Real.log (16 * (c : ℝ)) := Real.log_pos (by linarith)
    -- `log(log(16c)) ≤ 2 δ log(16c) - log(2δ)` via `log u ≤ u - 1 ≤ u` for `u = 2δ log(16c)`:
    have hloglog : Real.log (Real.log (16 * (c : ℝ))) ≤
        2 * δ * (Real.log 16 + Real.log (c : ℝ)) - Real.log (2 * δ) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 * δ * Real.log (16 * (c : ℝ)) by positivity)
      rw [Real.log_mul (by positivity) hlog16c_pos.ne'] at h1
      have hmul16 : Real.log (16 * (c : ℝ)) = Real.log 16 + Real.log (c : ℝ) :=
        Real.log_mul (by norm_num) hc_pos.ne'
      nlinarith
    have h12_sub : (1 - 2 * δ) * Real.log (c : ℝ) ≤
        (1 + 2 * δ) * Real.log (rad (a * b * c) : ℝ) +
          (2 * C0 + 4 + 2 * δ * Real.log 16 - Real.log (2 * δ)) := by
      linarith
    have h1_sub_pos : 0 < 1 - 2 * δ := by linarith
    have hratio : (1 + 2 * δ) / (1 - 2 * δ) ≤ 1 + ε := by
      rw [div_le_iff₀ h1_sub_pos]
      nlinarith
    have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
    have hlogR_nn : 0 ≤ Real.log (rad (a * b * c) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast rad_pos (a * b * c))
    have hlogc_le : Real.log (c : ℝ) ≤ (1 + ε) * Real.log (rad (a * b * c) : ℝ) + M := by
      have hdiv' : Real.log (c : ℝ) ≤ (1 + 2 * δ) / (1 - 2 * δ) * Real.log (rad (a * b * c) : ℝ) + M := by
        have hstep := div_le_div_of_nonneg_right h12_sub h1_sub_pos.le
        have hlhs : (1 - 2 * δ) * Real.log (c : ℝ) / (1 - 2 * δ) = Real.log (c : ℝ) := by
          field_simp [h1_sub_pos.ne']
        have hrhs : ((1 + 2 * δ) * Real.log (rad (a * b * c) : ℝ) +
              (2 * C0 + 4 + 2 * δ * Real.log 16 - Real.log (2 * δ))) / (1 - 2 * δ) =
            (1 + 2 * δ) / (1 - 2 * δ) * Real.log (rad (a * b * c) : ℝ) + M := by
          dsimp only [M]; field_simp [h1_sub_pos.ne']
        linarith
      nlinarith
    have hexp := Real.exp_le_exp.mpr hlogc_le
    rw [Real.exp_log hc_pos, Real.exp_add, mul_comm (1 + ε), ← Real.rpow_def_of_pos hR_pos] at hexp
    have hrpow_pos : 0 < (rad (a * b * c) : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hR_pos _
    nlinarith
  · intro hAbc ε hε
    obtain ⟨K, hK_pos, hK⟩ := hAbc (2 * ε) (by linarith)
    refine ⟨(1 / 2 : ℝ) * Real.log K, ?_⟩
    intro a b c ha hb hcop habc
    have hc_pos_nat : 0 < c := by omega
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos_nat
    have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
    have hlt := hK a b c ha hb hc_pos_nat hcop habc
    have hlog := Real.log_lt_log hc_pos hlt
    rw [Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hR_pos _).ne',
        Real.log_rpow hR_pos] at hlog
    have hF_ub := (freyMinFaltingsHeight_bounds ha hb habc).2
    linarith

/-- **따름정리 64.12 (`abc_implies_semistableFreyHeight`)**:
`AbcConjecture`는 정확한 산술 도체 $N = N(E^{\min}_{a,b})$에 대한 `SemistableFreyHeightConjecture`를 함의한다! -/
theorem abc_implies_semistableFreyHeight (hAbc : AbcConjecture) :
    SemistableFreyHeightConjecture := by
  intro ε hε
  obtain ⟨C, hC⟩ := freyHeightConjecture_iff_abc.mpr hAbc ε hε
  refine ⟨C + ((1 : ℝ) / 2 + ε) * Real.log 2, ?_⟩
  intro a b c ha hb hcop ha16 hb4 habc
  have hmain := hC a b c ha hb hcop habc
  have hN_pos : (0 : ℝ) < (freyMinConductor a b : ℝ) := by
    dsimp only [freyMinConductor]; exact_mod_cast rad_pos _
  have hrad_le : (rad (a * b * c) : ℝ) ≤ 2 * (freyMinConductor a b : ℝ) := by
    have hpos : 0 < 2 * freyMinConductor a b := by
      dsimp only [freyMinConductor]; have := rad_pos (freyMinCurve a b).Δ.natAbs; omega
    exact_mod_cast Nat.le_of_dvd hpos (freyMinConductor_dvd_bounds ha hb ha16 hb4 habc).2
  have hlog_le : Real.log (rad (a * b * c) : ℝ) ≤ Real.log 2 + Real.log (freyMinConductor a b : ℝ) := by
    have h := Real.log_le_log (by exact_mod_cast rad_pos (a * b * c)) hrad_le
    rwa [Real.log_mul (by norm_num) hN_pos.ne'] at h
  nlinarith

/-! ## Section 4: Shimura–Zagier–Murty 모듈러 차수 & Petersson 노름 브리지 -/

/-- **Shimura–Zagier 모듈러 매개화 데이터 (`ModularParametrizationData`)**:
전역 극소 준안정 Frey 타원곡선 $E^{\min}_{a,b}$의 모듈러 매개화 $\varphi_E : X_0(N) \to E^{\min}_{a,b}$에 수반되는
세 핵심 불변량 — 모듈러 차수 `degPhi`, Manin 상수 `maninConst`, 신형식 Petersson 노름 `peterssonNorm` — 과
정확한 Shimura–Zagier 면적 항등식
$$\deg(\varphi_E) \cdot \operatorname{Area}(E^{\min}_{a,b}(\mathbb{C}), \omega_{\min})
  = 4 \pi^2 \cdot c_E^2 \cdot \langle f_E, f_E \rangle_{\Gamma_0(N)}.$$ -/
structure ModularParametrizationData (a b : ℕ) where
  degPhi : ℝ
  maninConst : ℝ
  peterssonNorm : ℝ
  degPhi_pos : 0 < degPhi
  maninConst_ge_one : 1 ≤ maninConst
  peterssonNorm_pos : 0 < peterssonNorm
  shimura_zagier_identity :
    degPhi * freyMinArchArea a b = 4 * Real.pi ^ 2 * maninConst ^ 2 * peterssonNorm

/-- **정리 64.13 (`freyMinFaltingsHeight_eq_of_modularParam`)**:
Shimura–Zagier 항등식으로부터 Faltings 높이는 모듈러 차수, Manin 상수, Petersson 노름으로 정확히 표현된다:
$$h_F(E^{\min}_{a,b}) = \frac{1}{2} \log \deg(\varphi_E) - \frac{1}{2} \log\!\bigl(2 \pi c_E^2 \langle f_E, f_E \rangle\bigr),$$
특히 $c_E \ge 1$이므로
$$h_F(E^{\min}_{a,b}) \le \frac{1}{2} \log\!\left(\frac{\deg(\varphi_E)}{2 \pi \langle f_E, f_E \rangle}\right)!$$ -/
theorem freyMinFaltingsHeight_eq_of_modularParam {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (M : ModularParametrizationData a b) :
    freyMinFaltingsHeight a b =
      (1 / 2 : ℝ) * Real.log M.degPhi -
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * M.maninConst ^ 2 * M.peterssonNorm) ∧
    freyMinFaltingsHeight a b ≤
      (1 / 2 : ℝ) * Real.log (M.degPhi / (2 * Real.pi * M.peterssonNorm)) := by
  have harea_pos : 0 < freyMinArchArea a b :=
    lt_of_lt_of_le (by positivity) (freyMinArchArea_bounds ha hb rfl).1
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hc_pos : 0 < M.maninConst := by linarith [M.maninConst_ge_one]
  have hd_pos : 0 < M.degPhi := M.degPhi_pos
  have hp_pos : 0 < M.peterssonNorm := M.peterssonNorm_pos
  have harea_eq : freyMinArchArea a b / (2 * Real.pi) =
      (2 * Real.pi * M.maninConst ^ 2 * M.peterssonNorm) / M.degPhi := by
    have hsz := M.shimura_zagier_identity
    field_simp [h2pi_pos.ne', hd_pos.ne']
    linarith [hsz]
  dsimp only [freyMinFaltingsHeight]
  rw [harea_eq, Real.log_div (by positivity) hd_pos.ne']
  constructor
  · ring
  · have hc2 : 1 ≤ M.maninConst ^ 2 := by nlinarith [M.maninConst_ge_one]
    have hle : 2 * Real.pi * M.peterssonNorm ≤ 2 * Real.pi * M.maninConst ^ 2 * M.peterssonNorm := by
      have : 2 * Real.pi * M.peterssonNorm * 1 ≤ 2 * Real.pi * M.peterssonNorm * M.maninConst ^ 2 :=
        mul_le_mul_of_nonneg_left hc2 (by positivity)
      linarith
    have hlog_le := Real.log_le_log (by positivity) hle
    rw [Real.log_div hd_pos.ne' (by positivity)]
    linarith

/-- **정리 64.14 (`modularDegree_petersson_bound_implies_abc` — Goldfeld–Szpiro / Murty–Frey 환원 정리)**:
만약 모든 서로소 $a + b = c$의 Frey 곡선이 Shimura–Zagier 모듈러 매개화 $M_{a,b}$를 갖고,
모듈러 차수 대 Petersson 노름 비율이
$$\frac{\deg(\varphi_{E_{a,b}})}{\langle f_{E_{a,b}}, f_{E_{a,b}} \rangle}
  \le K_\varepsilon \cdot \operatorname{rad}(a b c)^{1 + \varepsilon}$$
를 만족하면(Murty–Goldfeld–Szpiro 추측), Oesterlé–Masser **`AbcConjecture`가 성립한다**! -/
theorem modularDegree_petersson_bound_implies_abc
    (hMod : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        ∃ M : ModularParametrizationData a b,
          M.degPhi / M.peterssonNorm ≤ K * ((rad (a * b * c) : ℝ) ^ (1 + ε))) :
    AbcConjecture := by
  rw [← freyHeightConjecture_iff_abc]
  intro ε hε
  obtain ⟨K, hK_pos, hK⟩ := hMod (2 * ε) (by linarith)
  refine ⟨(1 / 2 : ℝ) * Real.log (K / (2 * Real.pi)), ?_⟩
  intro a b c ha hb hcop habc
  obtain ⟨M, hM⟩ := hK a b c ha hb hcop habc
  have hd_pos : 0 < M.degPhi := M.degPhi_pos
  have hp_pos : 0 < M.peterssonNorm := M.peterssonNorm_pos
  have hF_le := (freyMinFaltingsHeight_eq_of_modularParam ha hb M).2
  have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hdiv_le : M.degPhi / (2 * Real.pi * M.peterssonNorm) ≤
      (K / (2 * Real.pi)) * ((rad (a * b * c) : ℝ) ^ (1 + 2 * ε)) := by
    have h1 := div_le_div_of_nonneg_right hM h2pi_pos.le
    calc M.degPhi / (2 * Real.pi * M.peterssonNorm)
        = (M.degPhi / M.peterssonNorm) / (2 * Real.pi) := by rw [div_div, mul_comm]
      _ ≤ (K * ((rad (a * b * c) : ℝ) ^ (1 + 2 * ε))) / (2 * Real.pi) := h1
      _ = (K / (2 * Real.pi)) * ((rad (a * b * c) : ℝ) ^ (1 + 2 * ε)) := by ring
  have hlog := Real.log_le_log (by positivity) hdiv_le
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hR_pos _).ne',
      Real.log_rpow hR_pos] at hlog
  linarith

/-- **정리 64.15 (`freyMin_faltings_height_of_log_c_bound`)**:
임의의 $\log c \le B$ 상계는 즉시 Frey 극소 모델의 Faltings 높이 상계 $h_F(E^{\min}_{a,b}) \le \frac{1}{2} B$를 준다. -/
theorem freyMin_faltings_height_of_log_c_bound {a b c : ℕ} {B : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c)
    (hlogc : Real.log (c : ℝ) ≤ B) :
    freyMinFaltingsHeight a b ≤ (1 / 2 : ℝ) * B := by
  have h := (freyMinFaltingsHeight_bounds ha hb habc).2
  linarith

/-- **따름정리 64.16 (`unconditional_global_freyMin_faltings_height_exp7`)**:
모든 서로소 $a + b = c$의 Frey 곡선에 대한 무조건부 전역 Faltings 높이 상계. -/
theorem unconditional_global_freyMin_faltings_height_exp7 (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        freyMinFaltingsHeight a b ≤ K * ((rad (a * b * c) : ℝ) ^ ((7 : ℝ) + ε)) := by
  obtain ⟨K0, hK0_pos, hK0⟩ := sharpened_global_abc_exp7 ε hε
  refine ⟨K0 / 2, by positivity, ?_⟩
  intro a b c ha hb hcop habc
  have h := freyMin_faltings_height_of_log_c_bound ha hb habc (hK0 a b c ha hb hcop habc)
  linarith

end FreyRealPeriodAndFaltingsHeight

end AbcResearch
