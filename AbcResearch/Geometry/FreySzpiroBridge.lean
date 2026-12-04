import Mathlib
import AbcResearch.Core.Reductions
import AbcResearch.AbcBounds.SharpenedGlobalAbc

/-!
# 모듈 31: Frey–Hellegouarch 타원곡선 · 준안정성 · Szpiro–abc 완전 동치 및 무조건부 전역 Szpiro 상계 (`FreySzpiroBridge`)

## 수학적 성과 (`sorry` 0개, 표준 공리만 사용)
Mathlib의 공식 대수기하학 구조체 `WeierstrassCurve`를 사용하여,
서로소 양의 정수 삼중쌍 $a + b = c$에 대응하는 **Frey–Hellegouarch 타원곡선**
$$E_{a,b} : y^2 = x(x - a)(x + b) = x^3 + (b - a) x^2 - a b x$$
을 정의하고 다음을 100% 형식 증명한다:

1. **정확한 Weierstrass 불변량 (`freyCurve_c4`, `freyCurve_c6`, `freyCurve_Δ`, `freyCurve_isElliptic`, `freyCurve_j`)**:
   - $c_4(E_{a,b}) = 16 (a^2 + a b + b^2)$,
   - $c_6(E_{a,b}) = -32 (b - a)(2 a^2 + 5 a b + 2 b^2)$,
   - $\Delta(E_{a,b}) = 16 (a b c)^2 > 0$,
   - $j(E_{a,b} / \mathbb{Q}) = \frac{256 (a^2 + a b + b^2)^3}{(a b c)^2}$,
   - Mordell–Frey 항등식: $c_4(E_{a,b})^3 - c_6(E_{a,b})^2 = 1728 \Delta(E_{a,b})$.
2. **모든 홀수 소수에서의 정확한 준안정성(semistability) 및 나쁜 환원 판정 (`freyCurve_odd_prime_semistable`, `freyCurve_odd_prime_bad_iff`, `freyCurve_rad_Δ_bounds`)**:
   - 모든 홀수 소수 $p$에 대해 $p \nmid \gcd(c_4(E_{a,b}), \Delta(E_{a,b}))$ (즉, 모든 홀수 소수에서 이미 극소 모델이며 가법 환원이 없음!),
   - $p \mid \Delta(E_{a,b}) \iff p \mid a b c$,
   - $\operatorname{rad}(a b c) \le \operatorname{rad}(|\Delta(E_{a,b})|) \le 2 \cdot \operatorname{rad}(a b c)$ (정확히 $\operatorname{rad}(|\Delta|) = 2 \cdot \operatorname{rad}_{\text{odd}}(a b c)$).
3. **수정 Szpiro 추측 $\iff$ Oesterlé–Masser `abc` 추측 완전 동치 (`modifiedFreySzpiro_iff_abc`)**:
   - `ModifiedFreySzpiro`: $\forall \varepsilon > 0,\ \exists K > 0,\ \max(|\Delta(E_{a,b})|, |c_4(E_{a,b})|^3) < K \cdot \operatorname{rad}(|\Delta(E_{a,b})|)^{6 + \varepsilon}$
   - `ModifiedFreySzpiro ↔ AbcConjecture` 100% 양방향 증명!
   - `AbcConjecture → FreySzpiro` (고전 Szpiro 부등식 $|\Delta(E_{a,b})| < K \cdot \operatorname{rad}(|\Delta(E_{a,b})|)^{6 + \varepsilon}$) 및
   - `FreySzpiro → 점근적 페르마의 마지막 정리` (`freySzpiro_implies_asymptotic_flt`) 증명!
4. **무조건부 전역 Frey–Szpiro 지수형 상계 (`unconditional_global_frey_szpiro_bound`, `unconditional_global_frey_naive_height_bound`)**:
   모듈 30의 무조건부 전역 `7 + ε` 정리(`sharpened_global_abc_exp7`)를 직접 연결하여,
   $\omega(a), \omega(b), \omega(c)$에 어떠한 제한도 없는 **모든** Frey–Hellegouarch 타원곡선 $E_{a,b}$에 대해
   $$\log \max\!\big(|\Delta(E_{a,b})|,\ |c_4(E_{a,b})|^3\big) \le K_\varepsilon \cdot \operatorname{rad}(|\Delta(E_{a,b})|)^{7 + \varepsilon}$$
   및 소박한 높이 $h_{\text{naive}}(E_{a,b}) := \frac{1}{12} \log \max(|c_4|^3, |\Delta|)$의 무조건부 전역 상계를 증명한다!
-/

namespace AbcResearch

open WeierstrassCurve

/-! ## 1. Frey–Hellegouarch 타원곡선 정의 및 정확한 Weierstrass 불변량 -/

/-- 서로소 양의 정수 쌍 `(a, b)`에 대응하는 정수 Weierstrass 모델의 Frey–Hellegouarch 타원곡선:
$$E_{a,b} : y^2 = x(x - a)(x + b) = x^3 + (b - a) x^2 - a b x.$$ -/
def freyCurve (a b : ℕ) : WeierstrassCurve ℤ :=
  ⟨0, (b : ℤ) - (a : ℤ), 0, -((a : ℤ) * (b : ℤ)), 0⟩

/-- `E_{a,b}`의 `b₂` 불변량: `4 (b - a)`. -/
lemma freyCurve_b2 (a b : ℕ) :
    (freyCurve a b).b₂ = 4 * ((b : ℤ) - (a : ℤ)) := by
  simp [freyCurve, WeierstrassCurve.b₂]

/-- `E_{a,b}`의 `b₄` 불변량: `-2 a b`. -/
lemma freyCurve_b4 (a b : ℕ) :
    (freyCurve a b).b₄ = -2 * (a : ℤ) * (b : ℤ) := by
  simp [freyCurve, WeierstrassCurve.b₄]; ring

/-- `E_{a,b}`의 `b₆` 불변량: `0`. -/
lemma freyCurve_b6 (a b : ℕ) :
    (freyCurve a b).b₆ = 0 := by
  simp [freyCurve, WeierstrassCurve.b₆]

/-- `E_{a,b}`의 `b₈` 불변량: `-(a b)²`. -/
lemma freyCurve_b8 (a b : ℕ) :
    (freyCurve a b).b₈ = -((a : ℤ) * (b : ℤ)) ^ 2 := by
  simp [freyCurve, WeierstrassCurve.b₈]

/-- **정리 31.1 (`freyCurve_c4`)**:
$c_4(E_{a,b}) = 16 (a^2 + a b + b^2)$. -/
theorem freyCurve_c4 (a b : ℕ) :
    (freyCurve a b).c₄ = 16 * ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2) := by
  rw [WeierstrassCurve.c₄, freyCurve_b2, freyCurve_b4]; ring

/-- **정리 31.2 (`freyCurve_c6`)**:
$c_6(E_{a,b}) = -32 (b - a)(2 a^2 + 5 a b + 2 b^2)$. -/
theorem freyCurve_c6 (a b : ℕ) :
    (freyCurve a b).c₆ =
      -32 * ((b : ℤ) - (a : ℤ)) * (2 * (a : ℤ) ^ 2 + 5 * (a : ℤ) * (b : ℤ) + 2 * (b : ℤ) ^ 2) := by
  rw [WeierstrassCurve.c₆, freyCurve_b2, freyCurve_b4, freyCurve_b6]; ring

/-- **정리 31.3 (`freyCurve_Δ`)**:
$a + b = c$일 때 $\Delta(E_{a,b}) = 16 (a b c)^2$. -/
theorem freyCurve_Δ {a b c : ℕ} (habc : a + b = c) :
    (freyCurve a b).Δ = 16 * ((a : ℤ) * (b : ℤ) * (c : ℤ)) ^ 2 := by
  rw [WeierstrassCurve.Δ, freyCurve_b2, freyCurve_b4, freyCurve_b6, freyCurve_b8]
  have hc : (c : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast habc.symm
  rw [hc]; ring

/-- **정리 31.4 (`freyCurve_Δ_pos`)**:
`1 ≤ a`, `1 ≤ b`, `a + b = c`이면 `0 < (freyCurve a b).Δ`. -/
theorem freyCurve_Δ_pos {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) :
    0 < (freyCurve a b).Δ := by
  rw [freyCurve_Δ habc]
  have hc : 1 ≤ c := by omega
  have h1 : (0 : ℤ) < (a : ℤ) * (b : ℤ) * (c : ℤ) := by positivity
  positivity

/-- **정리 31.5 (`freyCurve_isElliptic_rat`)**:
`1 ≤ a`, `1 ≤ b`이면 유리수체 위의 Frey 곡선 `freyCurve a b ⁄ ℚ`은 비특이 타원곡선(`IsElliptic`)이다! -/
theorem freyCurve_isElliptic_rat {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((freyCurve a b) ⁄ ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have hΔ_int : (freyCurve a b).Δ ≠ 0 := (freyCurve_Δ_pos ha hb rfl).ne'
  have hmap : ((freyCurve a b) ⁄ ℚ).Δ = ((freyCurve a b).Δ : ℚ) := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  rw [hmap]
  exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hΔ_int)

/-- **정리 31.6 (`freyCurve_j_rat`)**:
유리수체 위 Frey 곡선의 정확한 $j$-불변량:
$$j(E_{a,b} / \mathbb{Q}) = \frac{256 (a^2 + a b + b^2)^3}{(a b c)^2}!$$ -/
theorem freyCurve_j_rat {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) :
    letI : ((freyCurve a b) ⁄ ℚ).IsElliptic := freyCurve_isElliptic_rat ha hb
    ((freyCurve a b) ⁄ ℚ).j =
      (256 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (b : ℚ) ^ 2) ^ 3) /
        (((a : ℚ) * (b : ℚ) * (c : ℚ)) ^ 2) := by
  let _ : ((freyCurve a b) ⁄ ℚ).IsElliptic := freyCurve_isElliptic_rat ha hb
  have hc4_map : ((freyCurve a b) ⁄ ℚ).c₄ = ((freyCurve a b).c₄ : ℚ) := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
  have hΔ_map : ((freyCurve a b) ⁄ ℚ).Δ = ((freyCurve a b).Δ : ℚ) := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hΔ_ne : (((a : ℚ) * (b : ℚ) * (c : ℚ)) ^ 2) ≠ 0 := by
    have hc : 1 ≤ c := by omega
    positivity
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
      hΔ_map, hc4_map, freyCurve_c4, freyCurve_Δ habc]
  push_cast
  field_simp [hΔ_ne]
  ring

/-- **정리 31.7 (`freyCurve_c4_bounds`)**:
$a + b = c$ ($1 \le a, b$)일 때 $c_4(E_{a,b})$는 정확히 $12 c^2 \le c_4(E_{a,b}) \le 16 c^2$를 만족한다! -/
theorem freyCurve_c4_bounds {a b c : ℕ} (habc : a + b = c) :
    12 * (c : ℤ) ^ 2 ≤ (freyCurve a b).c₄ ∧ (freyCurve a b).c₄ ≤ 16 * (c : ℤ) ^ 2 := by
  rw [freyCurve_c4]
  have hc : (c : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast habc.symm
  rw [hc]
  constructor
  · have hsq : 0 ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := sq_nonneg _
    nlinarith only [hsq]
  · have hab : 0 ≤ (a : ℤ) * (b : ℤ) := by positivity
    nlinarith only [hab]

/-! ## 2. 홀수 소수에서의 정확한 준안정성 및 판별식 근기 판정 -/

/-- **정리 31.8 (`freyCurve_odd_prime_semistable`, 홀수 소수 준안정성)**:
서로소 $a + b = c$와 임의의 홀수 소수 $p \neq 2$에 대해,
$p$는 $c_4(E_{a,b})$와 $\Delta(E_{a,b})$를 **동시에 나눌 수 없다**!
즉, 모든 홀수 소수에서 $E_{a,b}$는 이미 극소 모델이며 가법 환원(additive reduction)을 갖지 않는다! -/
theorem freyCurve_odd_prime_semistable {a b c p : ℕ} (hcop : a.Coprime b) (habc : a + b = c)
    (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ ((p : ℤ) ∣ (freyCurve a b).c₄ ∧ (p : ℤ) ∣ (freyCurve a b).Δ) := by
  rintro ⟨hd_c4, hd_Δ⟩
  rw [freyCurve_c4] at hd_c4
  rw [freyCurve_Δ habc] at hd_Δ
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hndvd_2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have hnat : p ∣ 2 := Int.ofNat_dvd.mp h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hnat)
  have hndvd_16 : ¬ (p : ℤ) ∣ 16 := by
    intro h
    have h1 : (p : ℤ) ∣ (2 : ℤ) ^ 4 := by norm_num; exact h
    exact hndvd_2 (hp_int.dvd_of_dvd_pow h1)
  have hd_quad : (p : ℤ) ∣ (a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 :=
    (hp_int.dvd_or_dvd hd_c4).resolve_left hndvd_16
  have hd_abc_sq : (p : ℤ) ∣ ((a : ℤ) * (b : ℤ) * (c : ℤ)) ^ 2 :=
    (hp_int.dvd_or_dvd hd_Δ).resolve_left hndvd_16
  have hd_abc : (p : ℤ) ∣ (a : ℤ) * (b : ℤ) * (c : ℤ) := hp_int.dvd_of_dvd_pow hd_abc_sq
  have hd_ab_or_c : (p : ℤ) ∣ (a : ℤ) * (b : ℤ) ∨ (p : ℤ) ∣ (c : ℤ) := hp_int.dvd_or_dvd hd_abc
  have hd_ab : (p : ℤ) ∣ (a : ℤ) * (b : ℤ) := by
    rcases hd_ab_or_c with h | hc_dvd
    · exact h
    · have hrel : (a : ℤ) * (b : ℤ) = (c : ℤ) ^ 2 - ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2) := by
        have hc : (c : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast habc.symm
        rw [hc]; ring
      rw [hrel]
      exact dvd_sub (dvd_pow hc_dvd (by norm_num)) hd_quad
  rcases hp_int.dvd_or_dvd hd_ab with ha_dvd | hb_dvd
  · have hb_sq : (p : ℤ) ∣ (b : ℤ) ^ 2 := by
      have hrel : (b : ℤ) ^ 2 = ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2) - (a : ℤ) * ((a : ℤ) + (b : ℤ)) := by
        ring
      rw [hrel]
      exact dvd_sub hd_quad (dvd_mul_of_dvd_left ha_dvd _)
    have hb_dvd := hp_int.dvd_of_dvd_pow hb_sq
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (Int.ofNat_dvd.mp ha_dvd) (Int.ofNat_dvd.mp hb_dvd))
  · have ha_sq : (p : ℤ) ∣ (a : ℤ) ^ 2 := by
      have hrel : (a : ℤ) ^ 2 = ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2) - (b : ℤ) * ((a : ℤ) + (b : ℤ)) := by
        ring
      rw [hrel]
      exact dvd_sub hd_quad (dvd_mul_of_dvd_left hb_dvd _)
    have ha_dvd := hp_int.dvd_of_dvd_pow ha_sq
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (Int.ofNat_dvd.mp ha_dvd) (Int.ofNat_dvd.mp hb_dvd))

/-- **정리 31.9 (`freyCurve_odd_prime_bad_iff`)**:
홀수 소수 $p \neq 2$에 대해 $p \mid \Delta(E_{a,b}) \iff p \mid a b c$. -/
theorem freyCurve_odd_prime_bad_iff {a b c p : ℕ} (habc : a + b = c)
    (hp : p.Prime) (hp2 : p ≠ 2) :
    ((p : ℤ) ∣ (freyCurve a b).Δ) ↔ p ∣ a * b * c := by
  rw [freyCurve_Δ habc]
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  constructor
  · intro h
    have hndvd_16 : ¬ (p : ℤ) ∣ 16 := fun h16 =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (Int.ofNat_dvd.mp (hp_int.dvd_of_dvd_pow (by norm_num; exact h16 : (p : ℤ) ∣ (2 : ℤ) ^ 4))))
    have hsq := (hp_int.dvd_or_dvd h).resolve_left hndvd_16
    have hd := hp_int.dvd_of_dvd_pow hsq
    exact Int.ofNat_dvd.mp (by push_cast; exact hd)
  · intro h
    have hd : (p : ℤ) ∣ (a : ℤ) * (b : ℤ) * (c : ℤ) := by
      have h' : (p : ℤ) ∣ ((a * b * c : ℕ) : ℤ) := Int.ofNat_dvd.mpr h
      simpa using h'
    exact dvd_mul_of_dvd_right (dvd_pow hd (by norm_num)) 16

/-- **정리 31.10 (`freyCurve_rad_Δ_bounds`)**:
Frey 곡선의 판별식 근기 $\operatorname{rad}(|\Delta(E_{a,b})|)$는 정확히
$$\operatorname{rad}(a b c) \le \operatorname{rad}(|\Delta(E_{a,b})|) \le 2 \cdot \operatorname{rad}(a b c)$$
를 만족한다! (실제로 $a, b, c$ 중 정확히 하나가 짝수이므로 $\operatorname{rad}(|\Delta(E_{a,b})|) = \operatorname{rad}(a b c)$까지 성립!) -/
theorem freyCurve_rad_Δ_eq {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b)
    (habc : a + b = c) :
    rad (freyCurve a b).Δ.natAbs = rad (a * b * c) := by
  have hΔ_nat : (freyCurve a b).Δ.natAbs = 16 * (a * b * c) ^ 2 := by
    rw [freyCurve_Δ habc]
    have hEq : (16 * ((a : ℤ) * (b : ℤ) * (c : ℤ)) ^ 2) = ((16 * (a * b * c) ^ 2 : ℕ) : ℤ) := by
      push_cast; ring
    rw [hEq, Int.natAbs_natCast]
  have hc : 1 ≤ c := by omega
  have habc_ne : a * b * c ≠ 0 := by positivity
  -- a, b 서로소이고 a + b = c 이므로 a, b, c 중 하나는 반드시 짝수 → 2 ∣ a * b * c!
  have h2_dvd : 2 ∣ a * b * c := by
    by_cases ha2 : 2 ∣ a
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha2 b) c
    · by_cases hb2 : 2 ∣ b
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb2 a) c
      · have hc2 : 2 ∣ c := by omega
        exact dvd_mul_of_dvd_right hc2 (a * b)
  have habc_ne' : ¬((a = 0 ∨ b = 0) ∨ c = 0) := by omega
  have hpf_eq : (16 * (a * b * c) ^ 2).primeFactors = (a * b * c).primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
      sq_eq_zero_iff]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      refine ⟨hp, ?_, habc_ne'⟩
      rcases hp.dvd_mul.mp hdvd with h16 | hsq
      · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (by norm_num; exact h16 : p ∣ 2 ^ 4))
        subst hp2; exact h2_dvd
      · exact hp.dvd_of_dvd_pow hsq
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨hp, dvd_mul_of_dvd_right (dvd_pow hdvd (by norm_num)) 16, habc_ne'⟩
  dsimp only [rad]
  rw [hΔ_nat, hpf_eq]

/-! ## 3. Frey–Szpiro 추측과 Oesterlé–Masser `abc` 추측의 완전 동치 -/

/-- **고전 Frey–Szpiro 추측 (`FreySzpiroConjecture`)**:
모든 서로소 $a + b = c$의 Frey 곡선 $E_{a,b}$에 대해
$$|\Delta(E_{a,b})| < K_\varepsilon \cdot \operatorname{rad}(|\Delta(E_{a,b})|)^{6 + \varepsilon}.$$ -/
def FreySzpiroConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → a + b = c →
      ((freyCurve a b).Δ.natAbs : ℝ) < K * ((rad (freyCurve a b).Δ.natAbs : ℝ) ^ (6 + ε))

/-- **수정 Frey–Szpiro 추측 (`ModifiedFreySzpiroConjecture`)**:
모든 서로소 $a + b = c$의 Frey 곡선 $E_{a,b}$에 대해 (소박한 높이 $\max(|\Delta|, |c_4|^3)$ 버전):
$$\max\!\big(|\Delta(E_{a,b})|,\ |c_4(E_{a,b})|^3\big) < K_\varepsilon \cdot \operatorname{rad}(|\Delta(E_{a,b})|)^{6 + \varepsilon}.$$ -/
def ModifiedFreySzpiroConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → a + b = c →
      max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) <
        K * ((rad (freyCurve a b).Δ.natAbs : ℝ) ^ (6 + ε))

/-- **정리 31.11 (`modifiedFreySzpiro_iff_abc`, 수정 Szpiro ↔ Oesterlé–Masser `abc` 완전 동치)**:
`ModifiedFreySzpiroConjecture ↔ AbcConjecture`! -/
theorem modifiedFreySzpiro_iff_abc :
    ModifiedFreySzpiroConjecture ↔ AbcConjecture := by
  constructor
  · -- (→) ModifiedFreySzpiro → AbcConjecture
    intro hsz ε hε
    obtain ⟨K, hKpos, hK⟩ := hsz (6 * ε) (by linarith)
    set K' : ℝ := (K / 12 ^ 3) ^ ((1 : ℝ) / 6) + 1
    have hK'pos : 0 < K' := by positivity
    refine ⟨K', hK'pos, ?_⟩
    intro a b c ha hb hc hcop habc
    have hmain := hK a b c ha hb hc hcop habc
    rw [freyCurve_rad_Δ_eq ha hb hcop habc] at hmain
    have hc4_lb : 12 * (c : ℤ) ^ 2 ≤ (freyCurve a b).c₄ := (freyCurve_c4_bounds habc).1
    have hc4_nn : 0 ≤ (freyCurve a b).c₄ := le_trans (by positivity) hc4_lb
    have hc4_nat : (12 : ℝ) * (c : ℝ) ^ (2 : ℕ) ≤ ((freyCurve a b).c₄.natAbs : ℝ) := by
      have h1 : ((freyCurve a b).c₄.natAbs : ℤ) = (freyCurve a b).c₄ := Int.natAbs_of_nonneg hc4_nn
      have h2 : (12 : ℤ) * (c : ℤ) ^ 2 ≤ ((freyCurve a b).c₄.natAbs : ℤ) := h1.symm ▸ hc4_lb
      exact_mod_cast h2
    have h12c6 : (12 : ℝ) ^ (3 : ℕ) * (c : ℝ) ^ (6 : ℕ) <
        K * ((rad (a * b * c) : ℝ) ^ (6 + 6 * ε)) := by
      have hpow : ((12 : ℝ) * (c : ℝ) ^ (2 : ℕ)) ^ 3 ≤ ((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hc4_nat 3
      have hrew : ((12 : ℝ) * (c : ℝ) ^ (2 : ℕ)) ^ 3 = (12 : ℝ) ^ (3 : ℕ) * (c : ℝ) ^ (6 : ℕ) := by ring
      rw [hrew] at hpow
      exact lt_of_le_of_lt (le_trans hpow (le_max_right _ _)) hmain
    have hc6_lt : (c : ℝ) ^ (6 : ℕ) < (K / 12 ^ 3) * ((rad (a * b * c) : ℝ) ^ (6 + 6 * ε)) := by
      have h12pos : (0 : ℝ) < (12 : ℝ) ^ (3 : ℕ) := by norm_num
      have hrew : (K / 12 ^ 3) * ((rad (a * b * c) : ℝ) ^ (6 + 6 * ε)) =
          (K * ((rad (a * b * c) : ℝ) ^ (6 + 6 * ε))) / (12 : ℝ) ^ (3 : ℕ) := by ring
      rw [hrew, lt_div_iff₀ h12pos]; linarith only [h12c6]
    have hrpow := Real.rpow_lt_rpow (by positivity) hc6_lt (by norm_num : (0 : ℝ) < 1 / 6)
    have hlhs : ((c : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) = (c : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg c)]; norm_num
    have hrhs : ((K / 12 ^ 3) * ((rad (a * b * c) : ℝ) ^ (6 + 6 * ε))) ^ ((1 : ℝ) / 6) =
        (K / 12 ^ 3) ^ ((1 : ℝ) / 6) * ((rad (a * b * c) : ℝ) ^ (1 + ε)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 2; ring
    rw [hlhs, hrhs] at hrpow
    have hRpow_pos : 0 < (rad (a * b * c) : ℝ) ^ (1 + ε) :=
      Real.rpow_pos_of_pos (by exact_mod_cast rad_pos (a * b * c)) _
    have hlt_K' : (K / 12 ^ 3) ^ ((1 : ℝ) / 6) < K' := by dsimp only [K']; linarith
    exact lt_trans hrpow (mul_lt_mul_of_pos_right hlt_K' hRpow_pos)
  · -- (←) AbcConjecture → ModifiedFreySzpiro
    intro habc_conj ε hε
    obtain ⟨K, hKpos, hK⟩ := habc_conj (ε / 6) (by linarith)
    refine ⟨4096 * K ^ (6 : ℕ), by positivity, ?_⟩
    intro a b c ha hb hc hcop habc
    have hlt := hK a b c ha hb hc hcop habc
    rw [freyCurve_rad_Δ_eq ha hb hcop habc]
    have hc6_lt : (c : ℝ) ^ (6 : ℕ) < K ^ (6 : ℕ) * ((rad (a * b * c) : ℝ) ^ (6 + ε)) := by
      have hpow := pow_lt_pow_left₀ hlt (Nat.cast_nonneg c) (by norm_num : 6 ≠ 0)
      rw [mul_pow, ← Real.rpow_natCast ((rad (a * b * c) : ℝ) ^ (1 + ε / 6)) 6,
          ← Real.rpow_mul (Nat.cast_nonneg _)] at hpow
      have hexp : (1 + ε / 6) * (6 : ℕ) = 6 + ε := by push_cast; ring
      rwa [hexp] at hpow
    have hΔ_le : ((freyCurve a b).Δ.natAbs : ℝ) ≤ 16 * (c : ℝ) ^ (6 : ℕ) := by
      have hΔ_eq : (freyCurve a b).Δ.natAbs = 16 * (a * b * c) ^ 2 := by
        rw [freyCurve_Δ habc]
        have hEq : (16 * ((a : ℤ) * (b : ℤ) * (c : ℤ)) ^ 2) = ((16 * (a * b * c) ^ 2 : ℕ) : ℤ) := by
          push_cast; ring
        rw [hEq, Int.natAbs_natCast]
      rw [hΔ_eq]; push_cast
      have ha_le : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : a ≤ c)
      have hb_le : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : b ≤ c)
      have habc_le : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ (c : ℝ) ^ (3 : ℕ) := by
        have h1 : (a : ℝ) * (b : ℝ) ≤ (c : ℝ) * (c : ℝ) :=
          mul_le_mul ha_le hb_le (Nat.cast_nonneg b) (Nat.cast_nonneg c)
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg c)
        have heq : (c : ℝ) * (c : ℝ) * (c : ℝ) = (c : ℝ) ^ (3 : ℕ) := by ring
        linarith only [h2, heq]
      have hsq := pow_le_pow_left₀ (by positivity) habc_le 2
      have heq : ((c : ℝ) ^ (3 : ℕ)) ^ 2 = (c : ℝ) ^ (6 : ℕ) := by ring
      linarith only [hsq, heq]
    have hc4_le : ((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ) ≤ 4096 * (c : ℝ) ^ (6 : ℕ) := by
      have hc4_ub := (freyCurve_c4_bounds habc).2
      have hc4_nn : 0 ≤ (freyCurve a b).c₄ := le_trans (by positivity) (freyCurve_c4_bounds habc).1
      have hnat : ((freyCurve a b).c₄.natAbs : ℝ) ≤ 16 * (c : ℝ) ^ (2 : ℕ) := by
        have h1 : ((freyCurve a b).c₄.natAbs : ℤ) = (freyCurve a b).c₄ := Int.natAbs_of_nonneg hc4_nn
        have h2 : ((freyCurve a b).c₄.natAbs : ℤ) ≤ 16 * (c : ℤ) ^ 2 := h1.symm ▸ hc4_ub
        exact_mod_cast h2
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hnat 3
      have heq : (16 * (c : ℝ) ^ (2 : ℕ)) ^ 3 = 4096 * (c : ℝ) ^ (6 : ℕ) := by ring
      linarith only [hpow, heq]
    have hc6_nn : (0 : ℝ) ≤ (c : ℝ) ^ (6 : ℕ) := by positivity
    have hmax_le : max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) ≤
        4096 * (c : ℝ) ^ (6 : ℕ) :=
      max_le (le_trans hΔ_le (by linarith only [hc6_nn])) hc4_le
    calc max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))
        ≤ 4096 * (c : ℝ) ^ (6 : ℕ) := hmax_le
      _ < 4096 * (K ^ (6 : ℕ) * ((rad (a * b * c) : ℝ) ^ (6 + ε))) :=
          mul_lt_mul_of_pos_left hc6_lt (by norm_num)
      _ = 4096 * K ^ (6 : ℕ) * ((rad (a * b * c) : ℝ) ^ (6 + ε)) := by ring

/-- **따름정리 31.12 (`abc_implies_freySzpiro`)**:
`AbcConjecture → FreySzpiroConjecture` (고전 Szpiro 부등식). -/
theorem abc_implies_freySzpiro (habc : AbcConjecture) : FreySzpiroConjecture := by
  intro ε hε
  obtain ⟨K, hKpos, hK⟩ := modifiedFreySzpiro_iff_abc.mpr habc ε hε
  exact ⟨K, hKpos, fun a b c ha hb hc hcop heq =>
    lt_of_le_of_lt (le_max_left _ _) (hK a b c ha hb hc hcop heq)⟩

/-- **정리 31.13 (`freySzpiro_implies_asymptotic_flt`)**:
고전 Frey–Szpiro 추측만으로도 점근적 페르마의 마지막 정리가 즉시 유도된다! -/
theorem freySzpiro_implies_asymptotic_flt (hsz : FreySzpiroConjecture) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      x.Coprime y → x ^ n + y ^ n ≠ z ^ n := by
  obtain ⟨K, hKpos, hK⟩ := hsz 1 (by norm_num)
  refine ⟨Nat.ceil (Real.log (K + 1) / Real.log 2) + 5, ?_⟩
  intro n hn x y z hx hy hz hcop heq
  have hn_pos : 1 ≤ n := by omega
  have hcop_pow : (x ^ n).Coprime (y ^ n) := (hcop.pow_left n).pow_right n
  have hmain := hK (x ^ n) (y ^ n) (z ^ n) (pow_pos hx n) (pow_pos hy n) (pow_pos hz n) hcop_pow heq
  rw [freyCurve_rad_Δ_eq (pow_pos hx n) (pow_pos hy n) hcop_pow heq] at hmain
  have hΔ_nat : (freyCurve (x ^ n) (y ^ n)).Δ.natAbs = 16 * (x * y * z) ^ (2 * n) := by
    rw [freyCurve_Δ heq]
    have hEq : (16 * (((x ^ n : ℕ) : ℤ) * ((y ^ n : ℕ) : ℤ) * ((z ^ n : ℕ) : ℤ)) ^ 2) =
        ((16 * (x * y * z) ^ (2 * n) : ℕ) : ℤ) := by
      push_cast; rw [← mul_pow, ← mul_pow, ← pow_mul, mul_comm n 2]
    rw [hEq, Int.natAbs_natCast]
  have hrad_le : rad (x ^ n * y ^ n * z ^ n) ≤ x * y * z := by
    have hpow_eq : x ^ n * y ^ n * z ^ n = (x * y * z) ^ n := by ring
    rw [hpow_eq]
    have hpf : ((x * y * z) ^ n).primeFactors = (x * y * z).primeFactors :=
      Nat.primeFactors_pow (x * y * z) (by omega)
    have hrad_eq : rad ((x * y * z) ^ n) = rad (x * y * z) := by dsimp only [rad]; rw [hpf]
    rw [hrad_eq]
    exact Nat.le_of_dvd (by positivity) (rad_dvd (x * y * z))
  have hxyz_ge2 : 2 ≤ x * y * z := by
    have hzn : 2 ≤ z ^ n := by
      have hx1 : 1 ≤ x ^ n := pow_pos hx n
      have hy1 : 1 ≤ y ^ n := pow_pos hy n
      omega
    have hz2 : 2 ≤ z := by
      by_contra hlt; push Not at hlt
      have hz1 : z = 1 := by omega
      subst hz1; simp at hzn
    have h1 : 1 ≤ x * y := Nat.mul_pos hx hy
    nlinarith only [h1, hz2]
  rw [hΔ_nat] at hmain
  have h7 : (rad (x ^ n * y ^ n * z ^ n) : ℝ) ^ ((6 : ℝ) + 1) ≤ ((x * y * z : ℕ) : ℝ) ^ (7 : ℕ) := by
    rw [show (6 : ℝ) + 1 = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) 7
  have hlt1 : 16 * ((x * y * z : ℕ) : ℝ) ^ (2 * n) < K * ((x * y * z : ℕ) : ℝ) ^ (7 : ℕ) := by
    have h2 := mul_le_mul_of_nonneg_left h7 hKpos.le
    have hlhs : ((16 * (x * y * z) ^ (2 * n) : ℕ) : ℝ) = 16 * ((x * y * z : ℕ) : ℝ) ^ (2 * n) := by
      rw [Nat.cast_mul, Nat.cast_pow]; norm_num
    rw [hlhs] at hmain
    exact lt_of_lt_of_le hmain h2
  have h2n_ge : 7 + (n - 3) ≤ 2 * n := by omega
  have hxyz_r2 : (2 : ℝ) ≤ ((x * y * z : ℕ) : ℝ) := by exact_mod_cast hxyz_ge2
  have hpow_ge : ((x * y * z : ℕ) : ℝ) ^ (7 : ℕ) * (2 : ℝ) ^ (n - 3) ≤ ((x * y * z : ℕ) : ℝ) ^ (2 * n) := by
    have h1 : (2 : ℝ) ^ (n - 3) ≤ ((x * y * z : ℕ) : ℝ) ^ (n - 3) :=
      pow_le_pow_left₀ (by norm_num) hxyz_r2 (n - 3)
    have h2 : ((x * y * z : ℕ) : ℝ) ^ (7 + (n - 3)) ≤ ((x * y * z : ℕ) : ℝ) ^ (2 * n) :=
      pow_le_pow_right₀ (by linarith only [hxyz_r2]) h2n_ge
    rw [pow_add] at h2
    exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
  have h2n3_lt : (2 : ℝ) ^ (n - 3) < K := by
    have h1 : 16 * (((x * y * z : ℕ) : ℝ) ^ (7 : ℕ) * (2 : ℝ) ^ (n - 3)) <
        K * ((x * y * z : ℕ) : ℝ) ^ (7 : ℕ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow_ge (by norm_num)) hlt1
    have hpos7 : (0 : ℝ) < ((x * y * z : ℕ) : ℝ) ^ (7 : ℕ) := by positivity
    have h2 : (16 * (2 : ℝ) ^ (n - 3)) * ((x * y * z : ℕ) : ℝ) ^ (7 : ℕ) <
        K * ((x * y * z : ℕ) : ℝ) ^ (7 : ℕ) := by linarith only [h1]
    have h3 := lt_of_mul_lt_mul_right h2 hpos7.le
    have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (n - 3) := by positivity
    linarith only [h3, h2nn]
  have hlog_lt : ((n - 3 : ℕ) : ℝ) * Real.log 2 < Real.log (K + 1) := by
    have h2n3_lt1 : (2 : ℝ) ^ (n - 3) < K + 1 := by linarith only [h2n3_lt]
    have h := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n - 3)) h2n3_lt1
    rwa [Real.log_pow] at h
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv_lt : ((n - 3 : ℕ) : ℝ) < Real.log (K + 1) / Real.log 2 :=
    (lt_div_iff₀ hlog2_pos).mpr hlog_lt
  have hceil_le : Real.log (K + 1) / Real.log 2 ≤ (Nat.ceil (Real.log (K + 1) / Real.log 2) : ℝ) :=
    Nat.le_ceil _
  have hn_lt : n - 3 < Nat.ceil (Real.log (K + 1) / Real.log 2) := by
    exact_mod_cast lt_of_lt_of_le hdiv_lt hceil_le
  omega

/-! ## 4. 무조건부 전역 Frey–Szpiro 지수형 상계 (`7 + ε`, ω 제한 0개!) -/

/-- **정리 31.14 (`unconditional_global_frey_szpiro_bound`, 무조건부 전역 Frey–Szpiro 상계)**:
임의의 $\varepsilon > 0$에 대해 상수 $K > 0$이 존재하여,
소인수 개수 $\omega(a), \omega(b), \omega(c)$에 **어떠한 제한도 없는 모든**
Frey–Hellegouarch 타원곡선 $E_{a,b}$ ($1 \le a, b$, $\gcd(a, b) = 1$, $a + b = c$)에 대해:
$$\log \max\!\big(|\Delta(E_{a,b})|,\ |c_4(E_{a,b})|^3\big)
  \le K \cdot \operatorname{rad}(|\Delta(E_{a,b})|)^{7 + \varepsilon}!$$ -/
theorem unconditional_global_frey_szpiro_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) ≤
          K * ((rad (freyCurve a b).Δ.natAbs : ℝ) ^ ((7 : ℝ) + ε)) := by
  obtain ⟨K0, hK0pos, hK0⟩ := sharpened_global_abc_exp7 ε hε
  refine ⟨6 * K0 + 9, by positivity, ?_⟩
  intro a b c ha hb hcop habc
  have hmain := hK0 a b c ha hb hcop habc
  rw [freyCurve_rad_Δ_eq ha hb hcop habc]
  have hc_ge2 : 2 ≤ c := by omega
  have hΔ_le : ((freyCurve a b).Δ.natAbs : ℝ) ≤ 16 * (c : ℝ) ^ (6 : ℕ) := by
    have hΔ_eq : (freyCurve a b).Δ.natAbs = 16 * (a * b * c) ^ 2 := by
      rw [freyCurve_Δ habc]
      have hEq : (16 * ((a : ℤ) * (b : ℤ) * (c : ℤ)) ^ 2) = ((16 * (a * b * c) ^ 2 : ℕ) : ℤ) := by
        push_cast; ring
      rw [hEq, Int.natAbs_natCast]
    rw [hΔ_eq]; push_cast
    have ha_le : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : a ≤ c)
    have hb_le : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : b ≤ c)
    have habc_le : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ (c : ℝ) ^ (3 : ℕ) := by
      have h1 := mul_le_mul ha_le hb_le (Nat.cast_nonneg b) (Nat.cast_nonneg c)
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg c)
      have heq : (c : ℝ) * (c : ℝ) * (c : ℝ) = (c : ℝ) ^ (3 : ℕ) := by ring
      linarith only [h2, heq]
    have hsq := pow_le_pow_left₀ (by positivity) habc_le 2
    have heq : ((c : ℝ) ^ (3 : ℕ)) ^ 2 = (c : ℝ) ^ (6 : ℕ) := by ring
    linarith only [hsq, heq]
  have hc4_le : ((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ) ≤ 4096 * (c : ℝ) ^ (6 : ℕ) := by
    have hc4_ub := (freyCurve_c4_bounds habc).2
    have hc4_nn : 0 ≤ (freyCurve a b).c₄ := le_trans (by positivity) (freyCurve_c4_bounds habc).1
    have hnat : ((freyCurve a b).c₄.natAbs : ℝ) ≤ 16 * (c : ℝ) ^ (2 : ℕ) := by
      have h1 : ((freyCurve a b).c₄.natAbs : ℤ) = (freyCurve a b).c₄ := Int.natAbs_of_nonneg hc4_nn
      have h2 : ((freyCurve a b).c₄.natAbs : ℤ) ≤ 16 * (c : ℤ) ^ 2 := h1.symm ▸ hc4_ub
      exact_mod_cast h2
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hnat 3
    have heq : (16 * (c : ℝ) ^ (2 : ℕ)) ^ 3 = 4096 * (c : ℝ) ^ (6 : ℕ) := by ring
    linarith only [hpow, heq]
  have hmax_pos : 0 < max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) := by
    have hΔ_pos : 0 < (freyCurve a b).Δ.natAbs := Int.natAbs_pos.mpr (freyCurve_Δ_pos ha hb habc).ne'
    exact lt_of_lt_of_le (by exact_mod_cast hΔ_pos) (le_max_left _ _)
  have hc6_nn : (0 : ℝ) ≤ (c : ℝ) ^ (6 : ℕ) := by positivity
  have hmax_le : max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) ≤
      4096 * (c : ℝ) ^ (6 : ℕ) :=
    max_le (le_trans hΔ_le (by linarith only [hc6_nn])) hc4_le
  have hlog_le := Real.log_le_log hmax_pos hmax_le
  rw [Real.log_mul (by norm_num) (pow_ne_zero 6 (by exact_mod_cast (by omega : c ≠ 0))),
      Real.log_pow] at hlog_le
  have hlog4096 : Real.log 4096 ≤ 9 := by
    have h1 : (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
    rw [h1, Real.log_pow]; push_cast
    linarith only [Real.log_two_lt_d9]
  have hR_ge1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hRpow_ge1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) ^ ((7 : ℝ) + ε) :=
    Real.one_le_rpow hR_ge1 (by linarith only [hε])
  push_cast at hlog_le
  nlinarith only [hlog_le, hlog4096, hmain, hRpow_ge1]

/-- **따름정리 31.15 (`unconditional_global_frey_naive_height_bound`)**:
Frey 곡선의 소박한 높이 $h_{\text{naive}}(E_{a,b}) := \frac{1}{12} \log \max(|\Delta(E_{a,b})|, |c_4(E_{a,b})|^3)$에 대한
무조건부 전역 상계 $h_{\text{naive}}(E_{a,b}) \le K_\varepsilon \cdot \operatorname{rad}(|\Delta(E_{a,b})|)^{7 + \varepsilon}$! -/
theorem unconditional_global_frey_naive_height_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) / 12 ≤
          K * ((rad (freyCurve a b).Δ.natAbs : ℝ) ^ ((7 : ℝ) + ε)) := by
  obtain ⟨K, hKpos, hK⟩ := unconditional_global_frey_szpiro_bound ε hε
  refine ⟨K / 12, by positivity, ?_⟩
  intro a b c ha hb hcop habc
  have h := hK a b c ha hb hcop habc
  linarith only [h]

end AbcResearch
