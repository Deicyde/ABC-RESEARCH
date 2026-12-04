import AbcResearch.Core.ZeroEstimateGaGm
import AbcResearch.Pade.MahlerDetEngine
import AbcResearch.Baker.PadicTwoLogBound
import AbcResearch.Baker.GlobalOneLogBound
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# ReducedLatticePadicTwoLog: 2차원 가우스 격자 환원을 통한 `p¹` 선형 `p`-진 2-로그 정리

## 핵심 창의적 돌파구 (Module 20의 `p²` → 최적 `p¹` 으로 차수 절반 축소!)
Module 20 (`PadicTwoLogBound.lean`)에서는 `α₁ = q₁^(p-1)`, `α₂ = q₂^(p-1)`로 두 밑을 각각 `(p-1)`제곱하여
높이 곱이 `h(α₁) · h(α₂) = (p-1)² log q₁ log q₂`가 되어 `p²` 의존성이 발생하였다.

본 모듈은 쿠머 확대체나 대수기하를 전혀 쓰지 않고, **단 1회의 원샷 2차원 격자 환원**으로 `p²`를
최적 차수 **`p¹`** (Kunrui Yu / Bugeaud–Laurent 수준의 소수 차수!)으로 즉시 절반 축소한다:
1. 곱셈 커널 격자 `Λ_p = {(u, w) ∈ ℤ² : q₁^u q₂^w ≡ 1 (mod p)}`는 순환군 `(ℤ/pℤ)ˣ`의 커널이므로
   기저 `{(a, -b), (0, o₂)}`와 행렬식(여부피) `g = a · o₂ ≤ p - 1`을 갖는다.
2. 가중 이차형식 `Q(u, w) = (u log q₁)² + (w log q₂)²`의 `Λ_p \ {0}` 위 최솟값 벡터 `v₁`을
   유한집합 최솟값으로 취하고, Bézout 보완 후 단 1회 사영 시프트하여 환원 기저 `(v₁, v₂)`를 얻는다.
   라그랑주 항등식 `Q(v₁) Q(v₂) - ⟨v₁, v₂⟩² = (g log q₁ log q₂)²`로부터 즉시:
     `(|u₁| log q₁ + |w₁| log q₂)(|u₂| log q₁ + |w₂| log q₂) ≤ 3 · g · log q₁ · log q₂ ≤ 3 p log q₁ log q₂`!
3. 합동식 `q₁^(b₁) ≡ ±q₂^(b₂) (mod p^m)`은 `(2 b₁, -2 b₂) ∈ Λ_p`를 강제하므로
   `(2 b₁, -2 b₂) = B₁ v₁ + B₂ v₂`로 전개되고, 유리수 단위 `αᵢ = Nᵢ / Dᵢ ≡ 1 (mod p)`에 대해
   분모 소거 정수 행렬 `A_{kl,j} = (r_j c₂ + s_j c₁)^k (N₁^{r_j} D₁^{R-r_j} N₂^{s_j} D₂^{S-s_j})^l`을
   `ZeroEstimateGaGm` + `MahlerDetEngine`에 투입하면 높이 곱이 `O(p log q₁ log q₂)`로 떨어져:
     `m · log p ≤ C · p · log q₁ · log q₂ · (log(B+2) + log p + log(log q₁+2) + log(log q₂+2) + 6)³`!
4. 즉각적 귀결:
   - `sharp_varying_core_omega2_abc`: 모든 변하는 `ω(ab) ≤ 2` 서로소 삼중쌍에서 `log c ≤ K · rad(abc)^(1+ε)`!
   - (Module 24에서 `ArchimedeanTwoLogBound`와 결합하여 3소수 거듭제곱 삼중쌍 `p₁^u₁ + p₂^u₂ = p₃^u₃`에 대해
     Stewart–Yu의 유명한 **`rad(abc)^(1/3 + ε)`** 지수를 무조건부로 달성한다!)
-/

namespace AbcResearch

open Finset

/-! ## 1. 원샷 초등 2차원 격자 환원 (`exists_reduced_basis_2d`) -/

/-- **정리 23.1 (원샷 2차원 가중 격자 환원 / 초등 2D 민코프스키 제2정리)**:
양의 정수 `a, o₂`, 정수 `b`, 양의 실수 가중치 `L₁, L₂ > 0`에 대해
기저 `{(a, -b), (0, o₂)}`가 생성하는 격자 `Λ ⊆ ℤ²`에는 유니모듈러 변환 `x₁ y₂ - y₁ x₂ = 1`으로
얻어지는 환원 기저 `v₁ = (u₁, w₁)`, `v₂ = (u₂, w₂)`가 존재하여
`(|u₁| L₁ + |w₁| L₂) · (|u₂| L₁ + |w₂| L₂) ≤ 3 · (a · o₂) · L₁ · L₂`를 만족한다! -/
theorem exists_reduced_basis_2d {a o₂ : ℕ} {b : ℤ} {L₁ L₂ : ℝ}
    (ha : 0 < a) (ho₂ : 0 < o₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    ∃ x₁ y₁ x₂ y₂ : ℤ,
      x₁ * y₂ - y₁ * x₂ = 1 ∧
      (|((x₁ * (a : ℤ) : ℤ) : ℝ)| * L₁ + |((-x₁ * b + y₁ * (o₂ : ℤ) : ℤ) : ℝ)| * L₂) *
      (|((x₂ * (a : ℤ) : ℤ) : ℝ)| * L₁ + |((-x₂ * b + y₂ * (o₂ : ℤ) : ℤ) : ℝ)| * L₂) ≤
        3 * ((a * o₂ : ℕ) : ℝ) * L₁ * L₂ := by
  -- 가중 이차형식 Q(x, y) = (x*a*L₁)^2 + ((-x*b + y*o₂)*L₂)^2
  let u_fn : ℤ → ℝ := fun x => (x : ℝ) * (a : ℝ)
  let w_fn : ℤ → ℤ → ℝ := fun x y => -(x : ℝ) * (b : ℝ) + (y : ℝ) * (o₂ : ℝ)
  let Q : ℤ × ℤ → ℝ := fun p => (u_fn p.1 * L₁) ^ 2 + (w_fn p.1 p.2 * L₂) ^ 2
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have ho₂_pos : (0 : ℝ) < (o₂ : ℝ) := by exact_mod_cast ho₂
  -- 유한 탐색 상자: Q(x, y) ≤ Q(0, 1) = (o₂ * L₂)^2 를 만족하는 모든 (x, y) ≠ (0, 0)을 포함
  let Mx : ℤ := (Nat.ceil ((o₂ : ℝ) * L₂ / ((a : ℝ) * L₁)) + 1 : ℕ)
  let My : ℤ := (Nat.ceil ((|(b : ℝ)| * (Mx : ℝ) + (o₂ : ℝ)) / (o₂ : ℝ)) + 1 : ℕ)
  have hMx_ge1 : (1 : ℤ) ≤ Mx := by dsimp [Mx]; omega
  have hMy_ge1 : (1 : ℤ) ≤ My := by dsimp [My]; omega
  let box : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-Mx) Mx) ×ˢ (Finset.Icc (-My) My)).filter fun p => p ≠ (0, 0)
  have h01_mem : ((0 : ℤ), (1 : ℤ)) ∈ box := by
    simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by decide⟩
  -- box 위에서 Q 의 최솟값 (x₁, y₁) 선택!
  rcases Finset.exists_min_image box Q ⟨(0, 1), h01_mem⟩ with ⟨⟨x₁, y₁⟩, hmem₁, hmin_box⟩
  have hne₁ : (x₁, y₁) ≠ (0, 0) := (Finset.mem_filter.mp hmem₁).2
  -- (x₁, y₁) 는 사실 전체 ℤ² \ {(0, 0)} 위에서 Q 를 최소화한다!
  have hmin_all : ∀ x y : ℤ, (x, y) ≠ (0, 0) → Q (x₁, y₁) ≤ Q (x, y) := by
    intro x y hne
    by_cases hle : Q (x, y) ≤ Q (0, 1)
    · have hmem : (x, y) ∈ box := by
        have hQ01 : Q (0, 1) = ((o₂ : ℝ) * L₂) ^ 2 := by
          dsimp [Q, u_fn, w_fn]; ring
        rw [hQ01] at hle
        have hux_sq : (u_fn x * L₁) ^ 2 ≤ ((o₂ : ℝ) * L₂) ^ 2 := by
          have : 0 ≤ (w_fn x y * L₂) ^ 2 := sq_nonneg _
          dsimp [Q] at hle; linarith only [hle, this]
        have hwx_sq : (w_fn x y * L₂) ^ 2 ≤ ((o₂ : ℝ) * L₂) ^ 2 := by
          have : 0 ≤ (u_fn x * L₁) ^ 2 := sq_nonneg _
          dsimp [Q] at hle; linarith only [hle, this]
        have hux : |u_fn x * L₁| ≤ (o₂ : ℝ) * L₂ := by
          have h1 := sq_le_sq.mp hux_sq
          rwa [abs_of_pos (mul_pos ho₂_pos hL₂)] at h1
        have hwx : |w_fn x y * L₂| ≤ (o₂ : ℝ) * L₂ := by
          have h1 := sq_le_sq.mp hwx_sq
          rwa [abs_of_pos (mul_pos ho₂_pos hL₂)] at h1
        have hx_abs : |(x : ℝ)| ≤ (Mx : ℝ) := by
          have h1 : |(x : ℝ)| * ((a : ℝ) * L₁) ≤ (o₂ : ℝ) * L₂ := by
            have heq : |u_fn x * L₁| = |(x : ℝ)| * ((a : ℝ) * L₁) := by
              dsimp [u_fn]; rw [mul_assoc, abs_mul, abs_of_pos (mul_pos ha_pos hL₁)]
            rwa [heq] at hux
          have h2 : |(x : ℝ)| ≤ (o₂ : ℝ) * L₂ / ((a : ℝ) * L₁) :=
            (le_div_iff₀ (mul_pos ha_pos hL₁)).mpr h1
          have h3 : (o₂ : ℝ) * L₂ / ((a : ℝ) * L₁) ≤ (Mx : ℝ) := by
            have hc := Nat.le_ceil ((o₂ : ℝ) * L₂ / ((a : ℝ) * L₁))
            dsimp [Mx]; push_cast; linarith only [hc]
          linarith only [h2, h3]
        have hy_abs : |(y : ℝ)| ≤ (My : ℝ) := by
          have hw1 : |w_fn x y| ≤ (o₂ : ℝ) := by
            rw [abs_mul, abs_of_pos hL₂] at hwx
            exact le_of_mul_le_mul_right hwx hL₂
          have hyo : |(y : ℝ)| * (o₂ : ℝ) ≤ |(b : ℝ)| * (Mx : ℝ) + (o₂ : ℝ) := by
            have htri : |(y : ℝ) * (o₂ : ℝ)| = |w_fn x y + (x : ℝ) * (b : ℝ)| := by
              congr 1; dsimp [w_fn]; ring
            have h1 : |(y : ℝ) * (o₂ : ℝ)| ≤ |w_fn x y| + |(x : ℝ) * (b : ℝ)| := by
              rw [htri]; exact abs_add_le _ _
            rw [abs_mul, abs_of_pos ho₂_pos] at h1
            rw [abs_mul] at h1
            have hbx : |(x : ℝ)| * |(b : ℝ)| ≤ (Mx : ℝ) * |(b : ℝ)| :=
              mul_le_mul_of_nonneg_right hx_abs (abs_nonneg _)
            linarith only [h1, hw1, hbx]
          have h2 : |(y : ℝ)| ≤ (|(b : ℝ)| * (Mx : ℝ) + (o₂ : ℝ)) / (o₂ : ℝ) :=
            (le_div_iff₀ ho₂_pos).mpr hyo
          have h3 : (|(b : ℝ)| * (Mx : ℝ) + (o₂ : ℝ)) / (o₂ : ℝ) ≤ (My : ℝ) := by
            have hc := Nat.le_ceil ((|(b : ℝ)| * (Mx : ℝ) + (o₂ : ℝ)) / (o₂ : ℝ))
            dsimp [My]; push_cast; linarith only [hc]
          linarith only [h2, h3]
        have hx_int : -Mx ≤ x ∧ x ≤ Mx := by
          have h1 : -(Mx : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (Mx : ℝ) := abs_le.mp hx_abs
          exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
        have hy_int : -My ≤ y ∧ y ≤ My := by
          have h1 : -(My : ℝ) ≤ (y : ℝ) ∧ (y : ℝ) ≤ (My : ℝ) := abs_le.mp hy_abs
          exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
        simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨hx_int, hy_int⟩, hne⟩
      exact hmin_box (x, y) hmem
    · push Not at hle
      exact le_trans (hmin_box (0, 1) h01_mem) hle.le
  -- Q(x₁, y₁) > 0 (since (x₁, y₁) ≠ (0, 0) and a, o₂, L₁, L₂ > 0)
  have hQ₁_pos : 0 < Q (x₁, y₁) := by
    by_cases hx0 : x₁ = 0
    · have hy0 : y₁ ≠ 0 := by intro hy; exact hne₁ (Prod.ext hx0 hy)
      have hy_r : (y₁ : ℝ) ≠ 0 := by exact_mod_cast hy0
      have hw_ne : w_fn x₁ y₁ * L₂ ≠ 0 := by
        dsimp [w_fn]; rw [hx0]; simp [mul_ne_zero hy_r ho₂_pos.ne', hL₂.ne']
      have hsq : 0 < (w_fn x₁ y₁ * L₂) ^ 2 := sq_pos_of_ne_zero hw_ne
      have : 0 ≤ (u_fn x₁ * L₁) ^ 2 := sq_nonneg _
      dsimp [Q]; linarith only [hsq, this]
    · have hx_r : (x₁ : ℝ) ≠ 0 := by exact_mod_cast hx0
      have hu_ne : u_fn x₁ * L₁ ≠ 0 := by
        dsimp [u_fn]; exact mul_ne_zero (mul_ne_zero hx_r ha_pos.ne') hL₁.ne'
      have hsq : 0 < (u_fn x₁ * L₁) ^ 2 := sq_pos_of_ne_zero hu_ne
      have : 0 ≤ (w_fn x₁ y₁ * L₂) ^ 2 := sq_nonneg _
      dsimp [Q]; linarith only [hsq, this]
  -- 원시성: Int.gcd x₁ y₁ = 1!
  have hgcd1 : Int.gcd x₁ y₁ = 1 := by
    set d : ℕ := Int.gcd x₁ y₁ with hd_def
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with hd0 | hpos
      · exfalso
        have hx0 : x₁ = 0 := by
          have h := Int.gcd_dvd_left x₁ y₁
          rw [← hd_def, hd0] at h; exact zero_dvd_iff.mp h
        have hy0 : y₁ = 0 := by
          have h := Int.gcd_dvd_right x₁ y₁
          rw [← hd_def, hd0] at h; exact zero_dvd_iff.mp h
        exact hne₁ (Prod.ext hx0 hy0)
      · exact hpos
    by_contra hd_ne1
    have hd_ge2 : 2 ≤ d := by omega
    have hd_dvd_x : (d : ℤ) ∣ x₁ := by rw [hd_def]; exact Int.gcd_dvd_left x₁ y₁
    have hd_dvd_y : (d : ℤ) ∣ y₁ := by rw [hd_def]; exact Int.gcd_dvd_right x₁ y₁
    rcases hd_dvd_x with ⟨x₁', hx₁'⟩
    rcases hd_dvd_y with ⟨y₁', hy₁'⟩
    have hne' : (x₁', y₁') ≠ (0, 0) := by
      intro h0
      have hx0 : x₁' = 0 := congrArg Prod.fst h0
      have hy0 : y₁' = 0 := congrArg Prod.snd h0
      rw [hx0, mul_zero] at hx₁'
      rw [hy0, mul_zero] at hy₁'
      exact hne₁ (Prod.ext hx₁' hy₁')
    have hQ_scale : Q (x₁, y₁) = (d : ℝ) ^ 2 * Q (x₁', y₁') := by
      dsimp [Q, u_fn, w_fn]
      rw [hx₁', hy₁']
      push_cast; ring
    have hmin' := hmin_all x₁' y₁' hne'
    have hd2_gt1 : (1 : ℝ) < (d : ℝ) ^ 2 := by
      have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
      nlinarith only [hd_r]
    have hQ'_pos : 0 < Q (x₁', y₁') := by
      have : (0 : ℝ) < (d : ℝ) ^ 2 := by linarith only [hd2_gt1]
      nlinarith only [hQ_scale, hQ₁_pos, this]
    nlinarith only [hQ_scale, hmin', hd2_gt1, hQ'_pos]
  -- Bézout 보완: x₁ * y₂⁰ - y₁ * x₂⁰ = 1
  set y₂₀ : ℤ := Int.gcdA x₁ y₁
  set x₂₀ : ℤ := -Int.gcdB x₁ y₁
  have hdet₀ : x₁ * y₂₀ - y₁ * x₂₀ = 1 := by
    have hbez := Int.gcd_eq_gcd_ab x₁ y₁
    rw [hgcd1, Nat.cast_one] at hbez
    dsimp [x₂₀, y₂₀]; linarith only [hbez]
  -- 단 1회 사영 시프트 k = ⌊⟨v₁, v₂⁰⟩ / Q(v₁) + 1/2⌋!
  let dotQ : (ℤ × ℤ) → (ℤ × ℤ) → ℝ := fun p q =>
    (u_fn p.1 * L₁) * (u_fn q.1 * L₁) + (w_fn p.1 p.2 * L₂) * (w_fn q.1 q.2 * L₂)
  set μ : ℝ := dotQ (x₁, y₁) (x₂₀, y₂₀) / Q (x₁, y₁)
  set k : ℤ := Int.floor (μ + 1 / 2)
  set x₂ : ℤ := x₂₀ - k * x₁
  set y₂ : ℤ := y₂₀ - k * y₁
  have hdet : x₁ * y₂ - y₁ * x₂ = 1 := by
    dsimp [x₂, y₂]; linarith only [hdet₀]
  have hne₂ : (x₂, y₂) ≠ (0, 0) := by
    intro h0
    have hx0 : x₂ = 0 := congrArg Prod.fst h0
    have hy0 : y₂ = 0 := congrArg Prod.snd h0
    rw [hx0, hy0] at hdet; omega
  have hQ₁_le_Q₂ : Q (x₁, y₁) ≤ Q (x₂, y₂) := hmin_all x₂ y₂ hne₂
  -- |⟨v₁, v₂⟩| ≤ (1/2) * Q(v₁)
  have hdot_eq : dotQ (x₁, y₁) (x₂, y₂) = (μ - (k : ℝ)) * Q (x₁, y₁) := by
    have hμ : dotQ (x₁, y₁) (x₂₀, y₂₀) = μ * Q (x₁, y₁) :=
      (div_mul_cancel₀ _ hQ₁_pos.ne').symm
    have hlin : dotQ (x₁, y₁) (x₂, y₂) = dotQ (x₁, y₁) (x₂₀, y₂₀) - (k : ℝ) * Q (x₁, y₁) := by
      dsimp [dotQ, Q, u_fn, w_fn, x₂, y₂]; push_cast; ring
    linarith only [hlin, hμ]
  have hμk_abs : |μ - (k : ℝ)| ≤ 1 / 2 := by
    have hfl1 : (k : ℝ) ≤ μ + 1 / 2 := Int.floor_le (μ + 1 / 2)
    have hfl2 : μ + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (μ + 1 / 2)
    rw [abs_le]; constructor <;> linarith only [hfl1, hfl2]
  have hdot_sq : (dotQ (x₁, y₁) (x₂, y₂)) ^ 2 ≤ (1 / 4) * Q (x₁, y₁) * Q (x₂, y₂) := by
    have h1 : (μ - (k : ℝ)) ^ 2 ≤ 1 / 4 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hμk_abs 2
      rw [sq_abs] at h; norm_num at h; exact h
    rw [hdot_eq, mul_pow]
    have hQ1_sq : (1 / 4) * Q (x₁, y₁) ^ 2 ≤ (1 / 4) * Q (x₁, y₁) * Q (x₂, y₂) := by
      nlinarith only [hQ₁_pos, hQ₁_le_Q₂]
    have h2 : (μ - (k : ℝ)) ^ 2 * Q (x₁, y₁) ^ 2 ≤ (1 / 4) * Q (x₁, y₁) ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    linarith only [h2, hQ1_sq]
  -- 라그랑주 항등식: Q(v₁) Q(v₂) - ⟨v₁, v₂⟩² = (a * o₂ * L₁ * L₂)²!
  have hlagrange : Q (x₁, y₁) * Q (x₂, y₂) - (dotQ (x₁, y₁) (x₂, y₂)) ^ 2 =
      (((a * o₂ : ℕ) : ℝ) * L₁ * L₂) ^ 2 := by
    have hdet_r : (x₁ : ℝ) * (y₂ : ℝ) - (y₁ : ℝ) * (x₂ : ℝ) = 1 := by exact_mod_cast hdet
    have hcross : (u_fn x₁ * L₁) * (w_fn x₂ y₂ * L₂) - (w_fn x₁ y₁ * L₂) * (u_fn x₂ * L₁) =
        ((a * o₂ : ℕ) : ℝ) * L₁ * L₂ := by
      dsimp [u_fn, w_fn]; push_cast
      have hfactor : (x₁ : ℝ) * (a : ℝ) * L₁ * ((-(x₂ : ℝ) * (b : ℝ) + (y₂ : ℝ) * (o₂ : ℝ)) * L₂) -
          (-(x₁ : ℝ) * (b : ℝ) + (y₁ : ℝ) * (o₂ : ℝ)) * L₂ * ((x₂ : ℝ) * (a : ℝ) * L₁) =
          ((x₁ : ℝ) * (y₂ : ℝ) - (y₁ : ℝ) * (x₂ : ℝ)) * ((a : ℝ) * (o₂ : ℝ) * L₁ * L₂) := by ring
      rw [hfactor, hdet_r, one_mul]
    rw [← hcross]
    dsimp [Q, dotQ]; ring
  -- (3/4) * Q(v₁) Q(v₂) ≤ (a * o₂ * L₁ * L₂)²!
  have hQprod : Q (x₁, y₁) * Q (x₂, y₂) ≤ (4 / 3 : ℝ) * (((a * o₂ : ℕ) : ℝ) * L₁ * L₂) ^ 2 := by
    linarith only [hdot_sq, hlagrange]
  -- 코시-슈바르츠: (|u| L₁ + |w| L₂)² ≤ 2 * Q(u, w)!
  refine ⟨x₁, y₁, x₂, y₂, hdet, ?_⟩
  set W₁ : ℝ := |((x₁ * (a : ℤ) : ℤ) : ℝ)| * L₁ + |((-x₁ * b + y₁ * (o₂ : ℤ) : ℤ) : ℝ)| * L₂
  set W₂ : ℝ := |((x₂ * (a : ℤ) : ℤ) : ℝ)| * L₁ + |((-x₂ * b + y₂ * (o₂ : ℤ) : ℤ) : ℝ)| * L₂
  have hW₁_nn : 0 ≤ W₁ := by dsimp [W₁]; positivity
  have hW₂_nn : 0 ≤ W₂ := by dsimp [W₂]; positivity
  have hW₁_sq : W₁ ^ 2 ≤ 2 * Q (x₁, y₁) := by
    have h1 : (|((x₁ * (a : ℤ) : ℤ) : ℝ)| * L₁) ^ 2 = (u_fn x₁ * L₁) ^ 2 := by
      dsimp [u_fn]; rw [mul_pow, sq_abs]; push_cast; ring
    have h2 : (|((-x₁ * b + y₁ * (o₂ : ℤ) : ℤ) : ℝ)| * L₂) ^ 2 = (w_fn x₁ y₁ * L₂) ^ 2 := by
      dsimp [w_fn]; rw [mul_pow, sq_abs]; push_cast; ring
    have hsq : 0 ≤ (|((x₁ * (a : ℤ) : ℤ) : ℝ)| * L₁ - |((-x₁ * b + y₁ * (o₂ : ℤ) : ℤ) : ℝ)| * L₂) ^ 2 :=
      sq_nonneg _
    have hid : W₁ ^ 2 + (|((x₁ * (a : ℤ) : ℤ) : ℝ)| * L₁ - |((-x₁ * b + y₁ * (o₂ : ℤ) : ℤ) : ℝ)| * L₂) ^ 2 =
        2 * ((|((x₁ * (a : ℤ) : ℤ) : ℝ)| * L₁) ^ 2 + (|((-x₁ * b + y₁ * (o₂ : ℤ) : ℤ) : ℝ)| * L₂) ^ 2) := by
      dsimp [W₁]; ring
    dsimp [Q]; linarith only [hid, h1, h2, hsq]
  have hW₂_sq : W₂ ^ 2 ≤ 2 * Q (x₂, y₂) := by
    have h1 : (|((x₂ * (a : ℤ) : ℤ) : ℝ)| * L₁) ^ 2 = (u_fn x₂ * L₁) ^ 2 := by
      dsimp [u_fn]; rw [mul_pow, sq_abs]; push_cast; ring
    have h2 : (|((-x₂ * b + y₂ * (o₂ : ℤ) : ℤ) : ℝ)| * L₂) ^ 2 = (w_fn x₂ y₂ * L₂) ^ 2 := by
      dsimp [w_fn]; rw [mul_pow, sq_abs]; push_cast; ring
    have hsq : 0 ≤ (|((x₂ * (a : ℤ) : ℤ) : ℝ)| * L₁ - |((-x₂ * b + y₂ * (o₂ : ℤ) : ℤ) : ℝ)| * L₂) ^ 2 :=
      sq_nonneg _
    have hid : W₂ ^ 2 + (|((x₂ * (a : ℤ) : ℤ) : ℝ)| * L₁ - |((-x₂ * b + y₂ * (o₂ : ℤ) : ℤ) : ℝ)| * L₂) ^ 2 =
        2 * ((|((x₂ * (a : ℤ) : ℤ) : ℝ)| * L₁) ^ 2 + (|((-x₂ * b + y₂ * (o₂ : ℤ) : ℤ) : ℝ)| * L₂) ^ 2) := by
      dsimp [W₂]; ring
    dsimp [Q]; linarith only [hid, h1, h2, hsq]
  have hprod_sq : (W₁ * W₂) ^ 2 ≤ (3 * ((a * o₂ : ℕ) : ℝ) * L₁ * L₂) ^ 2 := by
    have hQ₁_nn : 0 ≤ Q (x₁, y₁) := hQ₁_pos.le
    have hQ₂_nn : 0 ≤ Q (x₂, y₂) := le_trans hQ₁_nn hQ₁_le_Q₂
    have hmul := mul_le_mul hW₁_sq hW₂_sq (sq_nonneg W₂) (by linarith only [hQ₁_nn])
    have h3 : 4 * (Q (x₁, y₁) * Q (x₂, y₂)) ≤ (3 * ((a * o₂ : ℕ) : ℝ) * L₁ * L₂) ^ 2 := by
      have hsq_nn : 0 ≤ (((a * o₂ : ℕ) : ℝ) * L₁ * L₂) ^ 2 := sq_nonneg _
      have hr : (3 * ((a * o₂ : ℕ) : ℝ) * L₁ * L₂) ^ 2 = 9 * (((a * o₂ : ℕ) : ℝ) * L₁ * L₂) ^ 2 := by ring
      rw [hr]; linarith only [hQprod, hsq_nn]
    have hrew : (W₁ * W₂) ^ 2 = W₁ ^ 2 * W₂ ^ 2 := by ring
    linarith only [hmul, h3, hrew]
  have hrhs_nn : 0 ≤ 3 * ((a * o₂ : ℕ) : ℝ) * L₁ * L₂ := by positivity
  have habs := sq_le_sq.mp hprod_sq
  rwa [abs_of_nonneg (mul_nonneg hW₁_nn hW₂_nn), abs_of_nonneg hrhs_nn] at habs

/-! ## 2. 곱셈 커널 격자 `Λ_p = ker(ℤ² → (ℤ/pℤ)ˣ)`의 기저와 여부피 `g ≤ p - 1` -/

/-- `(ℤ/pℤ)ˣ`에서 `u₁^u · u₂^w = 1`의 커널 격자 기저 `{(a, -b), (0, o₂)}` 존재성 (`a · o₂ ≤ p - 1`). -/
theorem exists_mod_p_kernel_lattice {p q₁ q₂ : ℕ} (hp : p.Prime)
    (hnd₁ : ¬ p ∣ q₁) (hnd₂ : ¬ p ∣ q₂) :
    ∃ (a o₂ b : ℕ), 0 < a ∧ 0 < o₂ ∧ b < o₂ ∧ a * o₂ ≤ p - 1 ∧
      ((q₂ : ZMod p) ^ o₂ = 1) ∧
      ((q₁ : ZMod p) ^ a = (q₂ : ZMod p) ^ b) ∧
      (∀ u w : ℤ,
        letI : Fact p.Prime := ⟨hp⟩
        (Units.mk0 (q₁ : ZMod p) (by
          intro h0; exact hnd₁ ((ZMod.natCast_eq_zero_iff q₁ p).mp h0))) ^ u *
        (Units.mk0 (q₂ : ZMod p) (by
          intro h0; exact hnd₂ ((ZMod.natCast_eq_zero_iff q₂ p).mp h0))) ^ w = 1 ↔
        ∃ x y : ℤ, u = x * (a : ℤ) ∧ w = -x * (b : ℤ) + y * (o₂ : ℤ)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hq1_ne : (q₁ : ZMod p) ≠ 0 := fun h0 => hnd₁ ((ZMod.natCast_eq_zero_iff q₁ p).mp h0)
  have hq2_ne : (q₂ : ZMod p) ≠ 0 := fun h0 => hnd₂ ((ZMod.natCast_eq_zero_iff q₂ p).mp h0)
  set u₁ : (ZMod p)ˣ := Units.mk0 (q₁ : ZMod p) hq1_ne
  set u₂ : (ZMod p)ˣ := Units.mk0 (q₂ : ZMod p) hq2_ne
  set o₂ : ℕ := orderOf u₂
  have ho₂_pos : 0 < o₂ := orderOf_pos u₂
  -- {k : ℕ | 0 < k ∧ ∃ j < o₂, u₁ ^ k = u₂ ^ j} 가 비어있지 않음 (k = orderOf u₁, j = 0)
  have hex_k : ∃ k : ℕ, 0 < k ∧ ∃ j : ℕ, j < o₂ ∧ u₁ ^ k = u₂ ^ j :=
    ⟨orderOf u₁, orderOf_pos u₁, 0, ho₂_pos, by rw [pow_orderOf_eq_one, pow_zero]⟩
  classical
  set a : ℕ := Nat.find hex_k
  have ha_spec : 0 < a ∧ ∃ j : ℕ, j < o₂ ∧ u₁ ^ a = u₂ ^ j := Nat.find_spec hex_k
  have ha_pos : 0 < a := ha_spec.1
  rcases ha_spec.2 with ⟨b, hb_lt, hab_eq⟩
  -- 단사성: Fin a × Fin o₂ → (ZMod p)ˣ, (r, j) ↦ u₁^r * u₂^j!
  have hinj : Function.Injective (fun rj : Fin a × Fin o₂ => u₁ ^ rj.1.val * u₂ ^ rj.2.val) := by
    intro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ heq
    have hr_eq : r₁.val = r₂.val := by
      by_contra hne
      have hstep : ∀ x y : Fin a, ∀ s t : Fin o₂, x.val < y.val →
          u₁ ^ x.val * u₂ ^ s.val = u₁ ^ y.val * u₂ ^ t.val → False := by
        intro x y s t hlt hxy
        set r : ℕ := y.val - x.val
        have hr_pos : 0 < r := by omega
        have hr_lt : r < a := by have := y.isLt; omega
        -- u₁^r = u₂^(s - t : ℤ) = u₂^((s + o₂ - t) % o₂)
        have hu1_r : u₁ ^ r = u₂ ^ ((s.val + o₂ - t.val) % o₂) := by
          have h1 : u₁ ^ r = u₂ ^ ((s.val : ℤ) - (t.val : ℤ)) := by
            have hx_z : u₁ ^ (x.val : ℤ) * u₂ ^ (s.val : ℤ) = u₁ ^ (y.val : ℤ) * u₂ ^ (t.val : ℤ) := by
              simpa [zpow_natCast] using hxy
            have hr_z : (r : ℤ) = (y.val : ℤ) - (x.val : ℤ) := by
              dsimp [r]; omega
            rw [← zpow_natCast, hr_z, zpow_sub, zpow_sub]
            have h4 : u₁ ^ (y.val : ℤ) * (u₁ ^ (x.val : ℤ))⁻¹ = u₂ ^ (s.val : ℤ) * (u₂ ^ (t.val : ℤ))⁻¹ := by
              calc
                u₁ ^ (y.val : ℤ) * (u₁ ^ (x.val : ℤ))⁻¹
                    = (u₁ ^ (y.val : ℤ) * u₂ ^ (t.val : ℤ)) * (u₂ ^ (t.val : ℤ))⁻¹ * (u₁ ^ (x.val : ℤ))⁻¹ := by
                        rw [mul_inv_cancel_right]
                _ = (u₁ ^ (x.val : ℤ) * u₂ ^ (s.val : ℤ)) * (u₂ ^ (t.val : ℤ))⁻¹ * (u₁ ^ (x.val : ℤ))⁻¹ := by
                        rw [← hx_z]
                _ = u₂ ^ (s.val : ℤ) * (u₂ ^ (t.val : ℤ))⁻¹ * (u₁ ^ (x.val : ℤ) * (u₁ ^ (x.val : ℤ))⁻¹) := by
                        ac_rfl
                _ = u₂ ^ (s.val : ℤ) * (u₂ ^ (t.val : ℤ))⁻¹ := by
                        rw [mul_inv_cancel, mul_one]
            exact h4
          rw [h1]
          have hmod : u₂ ^ ((s.val : ℤ) - (t.val : ℤ)) = u₂ ^ (((s.val + o₂ - t.val) % o₂ : ℕ) : ℤ) := by
            rw [← mul_inv_eq_one, ← zpow_sub, ← orderOf_dvd_iff_zpow_eq_one]
            have hlt_t : t.val < o₂ := t.isLt
            have heq_z : (s.val : ℤ) - (t.val : ℤ) - (((s.val + o₂ - t.val) % o₂ : ℕ) : ℤ) =
                (o₂ : ℤ) * ((((s.val + o₂ - t.val) / o₂ : ℕ) : ℤ) - 1) := by
              have hdiv_z : (o₂ : ℤ) * (((s.val + o₂ - t.val) / o₂ : ℕ) : ℤ) +
                  (((s.val + o₂ - t.val) % o₂ : ℕ) : ℤ) = ((s.val + o₂ - t.val : ℕ) : ℤ) := by
                exact_mod_cast Nat.div_add_mod (s.val + o₂ - t.val) o₂
              have hsub_z : ((s.val + o₂ - t.val : ℕ) : ℤ) = (s.val : ℤ) + (o₂ : ℤ) - (t.val : ℤ) := by
                omega
              linarith
            rw [heq_z]; exact dvd_mul_right _ _
          rw [zpow_natCast] at hmod; exact hmod
        exact Nat.find_min hex_k hr_lt ⟨hr_pos, (s.val + o₂ - t.val) % o₂, Nat.mod_lt _ ho₂_pos, hu1_r⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hstep r₁ r₂ j₁ j₂ hlt heq
      · exact hstep r₂ r₁ j₂ j₁ hgt heq.symm
    have hj_eq : j₁.val = j₂.val := by
      have h2 : u₂ ^ j₁.val = u₂ ^ j₂.val := by
        dsimp at heq; rw [hr_eq] at heq; exact mul_left_cancel heq
      have hmod := pow_inj_mod.mp h2
      change j₁.val % o₂ = j₂.val % o₂ at hmod
      rw [Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hmod
      exact hmod
    exact Prod.ext (Fin.ext hr_eq) (Fin.ext hj_eq)
  have hcard_le : a * o₂ ≤ p - 1 := by
    have h1 := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card_units_eq_totient,
        Nat.totient_prime hp] at h1
    exact h1
  refine ⟨a, o₂, b, ha_pos, ho₂_pos, hb_lt, hcard_le, ?_, ?_, ?_⟩
  · have h := congrArg Units.val (pow_orderOf_eq_one u₂)
    change (u₂ : ZMod p) ^ o₂ = 1 at h
    exact h
  · have h := congrArg Units.val hab_eq
    simpa [u₁, u₂] using h
  · intro u w
    constructor
    · intro hprod
      -- u = q * a + r (0 ≤ r < a)
      set q : ℤ := u / (a : ℤ)
      set r_z : ℤ := u % (a : ℤ)
      have ha_z : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha_pos
      have hr_nn : 0 ≤ r_z := Int.emod_nonneg u ha_z.ne'
      have hr_lt : r_z < (a : ℤ) := Int.emod_lt_of_pos u ha_z
      have hu_eq : u = q * (a : ℤ) + r_z := by
        have h := Int.mul_ediv_add_emod u (a : ℤ)
        dsimp [q, r_z]; linarith only [h]
      set r : ℕ := r_z.toNat
      have hr_cast : (r : ℤ) = r_z := Int.toNat_of_nonneg hr_nn
      have hr_lt_nat : r < a := by omega
      -- u₁^r = u₂^(-(w + q * b))
      have hu1_r_z : u₁ ^ (r : ℤ) = u₂ ^ (-(w + q * (b : ℤ))) := by
        have hab_z : u₁ ^ (a : ℤ) = u₂ ^ (b : ℤ) := by simpa [zpow_natCast] using hab_eq
        have h1 : u₁ ^ (r : ℤ) * (u₁ ^ (a : ℤ)) ^ q * u₂ ^ w = 1 := by
          rw [← zpow_mul, mul_comm (a : ℤ) q, ← zpow_add, add_comm (r : ℤ), hr_cast, ← hu_eq]
          exact hprod
        rw [hab_z, ← zpow_mul, mul_assoc, ← zpow_add] at h1
        have h2 : u₁ ^ (r : ℤ) * u₂ ^ (q * (b : ℤ) + w) = 1 := by
          simpa [mul_comm (b : ℤ) q] using h1
        have h3 := eq_inv_of_mul_eq_one_left h2
        rw [← zpow_neg] at h3
        simpa [add_comm w] using h3
      have hr0 : r = 0 := by
        by_contra hr_ne0
        have hr_pos : 0 < r := by omega
        set rem : ℤ := (-(w + q * (b : ℤ))) % (o₂ : ℤ)
        have ho₂_z : (0 : ℤ) < (o₂ : ℤ) := by exact_mod_cast ho₂_pos
        have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ ho₂_z.ne'
        have hrem_lt : rem < (o₂ : ℤ) := Int.emod_lt_of_pos _ ho₂_z
        set j : ℕ := rem.toNat
        have hj_cast : (j : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
        have hj_lt : j < o₂ := by omega
        have hu1_eq : u₁ ^ r = u₂ ^ j := by
          have hz : u₁ ^ (r : ℤ) = u₂ ^ (j : ℤ) := by
            rw [hu1_r_z]
            rw [← mul_inv_eq_one, ← zpow_sub, ← orderOf_dvd_iff_zpow_eq_one]
            have hdiv := Int.mul_ediv_add_emod (-(w + q * (b : ℤ))) (o₂ : ℤ)
            have hdiff : -(w + q * (b : ℤ)) - (j : ℤ) = (o₂ : ℤ) * ((-(w + q * (b : ℤ))) / (o₂ : ℤ)) := by
              rw [hj_cast]; dsimp [rem]; linarith only [hdiv]
            rw [hdiff]; exact dvd_mul_right _ _
          simpa [zpow_natCast] using hz
        exact Nat.find_min hex_k hr_lt_nat ⟨hr_pos, j, hj_lt, hu1_eq⟩
      have hu_final : u = q * (a : ℤ) := by omega
      have hu2_one : u₂ ^ (w + q * (b : ℤ)) = 1 := by
        have h1 := hu1_r_z
        rw [hr0, Nat.cast_zero, zpow_zero, zpow_neg] at h1
        exact inv_eq_one.mp h1.symm
      have hdvd_o2 : (o₂ : ℤ) ∣ (w + q * (b : ℤ)) := orderOf_dvd_iff_zpow_eq_one.mpr hu2_one
      rcases hdvd_o2 with ⟨y, hy⟩
      exact ⟨q, y, hu_final, by linarith only [hy]⟩
    · rintro ⟨x, y, rfl, rfl⟩
      have hab_z : u₁ ^ (a : ℤ) = u₂ ^ (b : ℤ) := by simpa [zpow_natCast] using hab_eq
      have ho2_z : u₂ ^ (o₂ : ℤ) = 1 := by
        rw [zpow_natCast]; exact pow_orderOf_eq_one u₂
      rw [mul_comm x (a : ℤ), zpow_mul, hab_z, ← zpow_mul, ← zpow_add]
      have hexp : (b : ℤ) * x + (-x * (b : ℤ) + y * (o₂ : ℤ)) = (o₂ : ℤ) * y := by ring
      rw [hexp, zpow_mul, ho2_z, one_zpow]

/-! ## 3. 일반 높이 파라미터 묶음 (`ReducedTwoLogParams`) 및 유리수 밑 `p`-진 2-로그 엔진 -/

/-- 임의의 양의 실수 높이 `H₁, H₂ ≥ log p`에 대한 `p`-진 2-로그 파라미터 묶음. -/
structure ReducedTwoLogParams (p B : ℕ) (H₁ H₂ : ℝ) where
  L : ℕ
  R : ℕ
  K : ℕ
  S : ℕ
  hK_ge : 4 ≤ K
  hL_ge : 12 ≤ L
  hS_pos : 1 ≤ S
  hR_gt : L ^ 2 < R
  hgrid : 2 * K * L < (R - L ^ 2) * S
  hRH1 : (R : ℝ) * H₁ ≤ (K : ℝ) * Real.log (p : ℝ) / 4
  hSH2 : (S : ℝ) * H₂ ≤ (K : ℝ) * Real.log (p : ℝ) / 4
  hdet_gap :
    Real.log (((K * L).factorial : ℕ) : ℝ) +
      ((K * (K - 1) / 2 * L : ℕ) : ℝ) * Real.log (((R + S) * B + 1 : ℕ) : ℝ) +
      ((K * (L * (L - 1) / 2) : ℕ) : ℝ) * ((R : ℝ) * H₁ + (S : ℝ) * H₂) <
    (((K * L) * (K * L - 1) / 2 - (K * (K - 1) / 2) * L : ℕ) : ℝ) * Real.log (p : ℝ)
  hKL_ub : ((K * L : ℕ) : ℝ) * Real.log (p : ℝ) ≤
    (1200000 : ℝ) * (H₁ * H₂ / Real.log (p : ℝ)) *
      (Real.log ((B : ℝ) + 2) + Real.log (H₁ / Real.log (p : ℝ) + 2) +
        Real.log (H₂ / Real.log (p : ℝ) + 2) + 4) ^ 3

/-- 보조정리: `log((K*L)!) + (K*(K-1)/2*L)*log((R+S)*B+1) + K*(L*(L-1)/2)*(R*H₁ + S*H₂) < E * lp`. -/
private lemma reduced_det_gap_aux {B K L R S : ℕ} {lp H₁ H₂ X : ℝ}
    (hB : 1 ≤ B) (hK_ge : 4 ≤ K) (hL_ge : 12 ≤ L) (hR_ge1 : 1 ≤ R)
    (hlp_gt : (1 / 2 : ℝ) < lp) (hH₁_ge : lp ≤ H₁) (hH₂_ge : lp ≤ H₂)
    (hX_eq : X = Real.log ((B : ℝ) + 2) + Real.log (H₁ / lp + 2) + Real.log (H₂ / lp + 2) + 4)
    (hL_lb : 30 * X + 12 ≤ (L : ℝ)) (hL_ub : (L : ℝ) ≤ 38 * X)
    (hR_ub : (R : ℝ) ≤ 2 * (L : ℝ) ^ 2 + 24 * (L : ℝ) * H₂ / lp + 3)
    (hK_ub : (K : ℝ) ≤ 4 * (R : ℝ) * H₁ / lp + 5)
    (hRH1 : (R : ℝ) * H₁ ≤ (K : ℝ) * lp / 4)
    (hSH2 : (S : ℝ) * H₂ ≤ (K : ℝ) * lp / 4) :
    Real.log (((K * L).factorial : ℕ) : ℝ) +
      ((K * (K - 1) / 2 * L : ℕ) : ℝ) * Real.log (((R + S) * B + 1 : ℕ) : ℝ) +
      ((K * (L * (L - 1) / 2) : ℕ) : ℝ) * ((R : ℝ) * H₁ + (S : ℝ) * H₂) <
    (((K * L) * (K * L - 1) / 2 - (K * (K - 1) / 2) * L : ℕ) : ℝ) * lp := by
  have hlp_pos : 0 < lp := by linarith only [hlp_gt]
  have hH₁_pos : 0 < H₁ := by linarith only [hlp_pos, hH₁_ge]
  have hH₂_pos : 0 < H₂ := by linarith only [hlp_pos, hH₂_ge]
  have hK4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
  have hL12 : (12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
  have hX_ge4 : 4 ≤ X := by
    have h1 : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith only [hB1])
    have hH1_nn : 0 ≤ H₁ / lp := by positivity
    have hH2_nn : 0 ≤ H₂ / lp := by positivity
    have h2 : 0 ≤ Real.log (H₁ / lp + 2) := Real.log_nonneg (by linarith only [hH1_nn])
    have h3 : 0 ≤ Real.log (H₂ / lp + 2) := Real.log_nonneg (by linarith only [hH2_nn])
    linarith only [hX_eq, h1, h2, h3]
  have hX_pos : 0 < X := by linarith only [hX_ge4]
  -- E = K^2 * L * (L - 1) / 2
  have hE_eq : (((K * L) * (K * L - 1) / 2 - (K * (K - 1) / 2) * L : ℕ) : ℝ) =
      (K : ℝ) * (K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2 := by
    have hnat : (K * L) * (K * L - 1) / 2 - (K * (K - 1) / 2) * L = K * K * L * (L - 1) / 2 := by
      rcases Nat.even_mul_pred_self (K * L) with ⟨a, ha⟩
      rcases Nat.even_mul_pred_self K with ⟨b, hb⟩
      rcases Nat.even_mul_pred_self L with ⟨c, hc⟩
      have hKL1 : 1 ≤ K * L := by nlinarith only [hK_ge, hL_ge]
      have h1 : (K * L) * (K * L - 1) / 2 = a := by omega
      have h2 : K * (K - 1) / 2 = b := by omega
      have h3 : K * K * L * (L - 1) / 2 = K * K * c := by
        have heq : K * K * L * (L - 1) = (K * K * c) * 2 := by
          calc K * K * L * (L - 1) = K * K * (L * (L - 1)) := by ring
            _ = K * K * (c + c) := by rw [hc]
            _ = (K * K * c) * 2 := by ring
        rw [heq, Nat.mul_div_cancel _ (by norm_num)]
      have hident : (K * L) * (K * L - 1) = K * (K - 1) * L + K * K * (L * (L - 1)) := by
        zify [hKL1, (by omega : 1 ≤ K), (by omega : 1 ≤ L)]; ring
      rw [ha, hb, hc] at hident
      have hident2 : 2 * a = 2 * (b * L) + 2 * (K * K * c) := by linarith
      rw [h1, h2, h3]; omega
    rw [hnat]
    rcases Nat.even_mul_pred_self L with ⟨c, hc⟩
    have hdiv : K * K * L * (L - 1) / 2 = K * K * c := by
      have heq : K * K * L * (L - 1) = (K * K * c) * 2 := by
        calc K * K * L * (L - 1) = K * K * (L * (L - 1)) := by ring
          _ = K * K * (c + c) := by rw [hc]
          _ = (K * K * c) * 2 := by ring
      rw [heq, Nat.mul_div_cancel _ (by norm_num)]
    rw [hdiv]
    have hc_r : (c : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
      have h1 : (L : ℝ) * ((L : ℝ) - 1) = (c : ℝ) + (c : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ L)]; exact_mod_cast hc
      linarith only [h1]
    push_cast; rw [hc_r]; ring
  have hKK_r : ((K * (K - 1) / 2 * L : ℕ) : ℝ) = (K : ℝ) * ((K : ℝ) - 1) * (L : ℝ) / 2 := by
    rcases Nat.even_mul_pred_self K with ⟨b, hb⟩
    have hdiv : K * (K - 1) / 2 = b := by omega
    rw [hdiv]
    have hb_r : (b : ℝ) = (K : ℝ) * ((K : ℝ) - 1) / 2 := by
      have h1 : (K : ℝ) * ((K : ℝ) - 1) = (b : ℝ) + (b : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ K)]; exact_mod_cast hb
      linarith only [h1]
    push_cast; rw [hb_r]; ring
  have hLL_r : ((K * (L * (L - 1) / 2) : ℕ) : ℝ) = (K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2 := by
    rcases Nat.even_mul_pred_self L with ⟨c, hc⟩
    have hdiv : L * (L - 1) / 2 = c := by omega
    rw [hdiv]
    have hc_r : (c : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
      have h1 : (L : ℝ) * ((L : ℝ) - 1) = (c : ℝ) + (c : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ L)]; exact_mod_cast hc
      linarith only [h1]
    push_cast; rw [hc_r]; ring
  -- (3) K*(L*(L-1)/2)*(R*H₁ + S*H₂) ≤ (1/2) * E * lp!
  have hterm3 : ((K * (L * (L - 1) / 2) : ℕ) : ℝ) * ((R : ℝ) * H₁ + (S : ℝ) * H₂) ≤
      (1 / 2) * ((K : ℝ) * (K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2) * lp := by
    rw [hLL_r]
    have h1 : (R : ℝ) * H₁ + (S : ℝ) * H₂ ≤ (K : ℝ) * lp / 2 := by linarith only [hRH1, hSH2]
    have hLL_nn : 0 ≤ (L : ℝ) * ((L : ℝ) - 1) := by nlinarith only [hL12]
    have hpos : 0 ≤ (K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2 := by nlinarith only [hK4, hLL_nn]
    have hmul := mul_le_mul_of_nonneg_left h1 hpos
    linarith only [hmul]
  -- (1) log((K*L)!) ≤ (K*L) * log(K*L) < (1/4) * E * lp!
  have hterm1 : Real.log (((K * L).factorial : ℕ) : ℝ) <
      (1 / 4) * ((K : ℝ) * (K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2) * lp := by
    have hfac := log_factorial_le_mul_log (K * L)
    -- log(K*L) ≤ K*L / 20 + log 20 < K*L / 20 + 3? No, K ≥ 4, L ≥ 12 ⇒ K*(L-1)/2 ≥ 22, lp > 1/2!
    -- Even better: log(K*L) < (1/8) * K * (L - 1) / 2 * 1 = K*(L-1)/16!
    -- Wait: K ≥ 4, L ≥ 132 (since X ≥ 4 ⇒ L ≥ 132)! So L ≥ 132!
    have hL132 : (132 : ℝ) ≤ (L : ℝ) := by linarith only [hL_lb, hX_ge4]
    have hKL_pos : (0 : ℝ) < ((K * L : ℕ) : ℝ) := by
      have : 0 < K * L := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    -- log(K*L) = log 200 + log(K*L / 200) < 6 + K*L / 200
    have hlogKL : Real.log ((K * L : ℕ) : ℝ) < 6 + ((K * L : ℕ) : ℝ) / 200 := by
      have hsplit : ((K * L : ℕ) : ℝ) = 200 * (((K * L : ℕ) : ℝ) / 200) := by ring
      conv_lhs => rw [hsplit]
      have h200_pos : (0 : ℝ) < 200 := by norm_num
      rw [Real.log_mul h200_pos.ne' (div_pos hKL_pos h200_pos).ne']
      have h200 : Real.log (200 : ℝ) < 6 := by
        have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 200) (by norm_num : (200 : ℝ) < 2 ^ 8)
        rw [Real.log_pow] at h; push_cast at h; linarith only [h, Real.log_two_lt_d9]
      have hle := Real.log_le_sub_one_of_pos (div_pos hKL_pos h200_pos)
      linarith only [h200, hle]
    have h6 : (6 : ℝ) + (K : ℝ) * (L : ℝ) / 200 ≤ (1 / 16) * ((K : ℝ) * ((L : ℝ) - 1)) := by
      nlinarith only [hK4, hL132]
    have hmul1 := mul_lt_mul_of_pos_left hlogKL hKL_pos
    have hmul2 := mul_le_mul_of_nonneg_left h6 hKL_pos.le
    push_cast at hfac hmul1 hmul2
    have hlp_mul : (1 / 16) * ((K : ℝ) * (L : ℝ) * ((K : ℝ) * ((L : ℝ) - 1))) ≤
        (1 / 4) * ((K : ℝ) * (K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2) * lp := by
      have hpos : 0 ≤ (K : ℝ) * (K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2 := by
        have h1 : 0 ≤ (K : ℝ) * (K : ℝ) := by positivity
        have h2 : 0 ≤ (L : ℝ) * ((L : ℝ) - 1) := by nlinarith only [hL132]
        nlinarith only [h1, h2]
      have := mul_le_mul_of_nonneg_left hlp_gt.le hpos
      linarith only [this]
    linarith only [hfac, hmul1, hmul2, hlp_mul]
  -- (2) (K*(K-1)/2*L) * log((R+S)*B + 1) < (1/4) * E * lp  (⇐ log((R+S)*B+1) < (1/4)*(L-1)*lp)
  have hterm2 : ((K * (K - 1) / 2 * L : ℕ) : ℝ) * Real.log (((R + S) * B + 1 : ℕ) : ℝ) <
      (1 / 4) * ((K : ℝ) * (K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2) * lp := by
    have hL132 : (132 : ℝ) ≤ (L : ℝ) := by linarith only [hL_lb, hX_ge4]
    have hlogZ : Real.log (((R + S) * B + 1 : ℕ) : ℝ) < (1 / 4) * ((L : ℝ) - 1) * lp := by
      -- S ≤ K * lp / (4 * H₂) ≤ K / 4 ≤ R * (H₁/lp) + 2
      have hS_le : (S : ℝ) ≤ (R : ℝ) * (H₁ / lp) + 2 := by
        have hS1 : (S : ℝ) * lp ≤ (S : ℝ) * H₂ := mul_le_mul_of_nonneg_left hH₂_ge (Nat.cast_nonneg _)
        have hS_K : (S : ℝ) ≤ (K : ℝ) / 4 := by
          have : (S : ℝ) * lp ≤ ((K : ℝ) / 4) * lp := by linarith only [hS1, hSH2]
          exact le_of_mul_le_mul_right this hlp_pos
        have hrew : 4 * (R : ℝ) * H₁ / lp = 4 * (R : ℝ) * (H₁ / lp) := by ring
        linarith only [hS_K, hK_ub, hrew]
      have hH1_div_nn : 0 ≤ H₁ / lp := by positivity
      have hH2_div_nn : 0 ≤ H₂ / lp := by positivity
      -- (R + S) * B + 1 ≤ 4 * R * (H₁/lp + 2) * (B + 2)
      have hRSB1 : (((R + S) * B + 1 : ℕ) : ℝ) ≤ 4 * (R : ℝ) * (H₁ / lp + 2) * ((B : ℝ) + 2) := by
        push_cast
        have hRS : (R : ℝ) + (S : ℝ) ≤ (R : ℝ) * (H₁ / lp + 3) := by nlinarith only [hS_le, hR1]
        have h1 := mul_le_mul_of_nonneg_right hRS (by linarith only [hB1] : 0 ≤ (B : ℝ))
        have h2 : 0 ≤ (R : ℝ) * (H₁ / lp) := by positivity
        nlinarith only [h1, h2, hR1, hB1]
      -- R ≤ 4 * L^2 * (H₂/lp + 2)
      have hR_le : (R : ℝ) ≤ 4 * (L : ℝ) ^ 2 * (H₂ / lp + 2) := by
        have hL2 : 12 * (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL12]
        have h24 : 24 * (L : ℝ) * (H₂ / lp) ≤ 2 * (L : ℝ) ^ 2 * (H₂ / lp) := by
          have := mul_le_mul_of_nonneg_right hL2 (by positivity : 0 ≤ 2 * (H₂ / lp))
          linarith only [this]
        have hL2_ge : (144 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL12]
        have hrew : 24 * (L : ℝ) * H₂ / lp = 24 * (L : ℝ) * (H₂ / lp) := by ring
        have hnn : 0 ≤ (L : ℝ) ^ 2 * (H₂ / lp) := by positivity
        linarith only [hR_ub, h24, hL2_ge, hrew, hnn]
      have hRSB2 : (((R + S) * B + 1 : ℕ) : ℝ) ≤
          16 * (L : ℝ) ^ 2 * (H₂ / lp + 2) * (H₁ / lp + 2) * ((B : ℝ) + 2) := by
        have hpos : 0 ≤ 4 * (H₁ / lp + 2) * ((B : ℝ) + 2) := by positivity
        calc
          (((R + S) * B + 1 : ℕ) : ℝ) ≤ 4 * (R : ℝ) * (H₁ / lp + 2) * ((B : ℝ) + 2) := hRSB1
          _ = (R : ℝ) * (4 * (H₁ / lp + 2) * ((B : ℝ) + 2)) := by ring
          _ ≤ (4 * (L : ℝ) ^ 2 * (H₂ / lp + 2)) * (4 * (H₁ / lp + 2) * ((B : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_right hR_le hpos
          _ = 16 * (L : ℝ) ^ 2 * (H₂ / lp + 2) * (H₁ / lp + 2) * ((B : ℝ) + 2) := by ring
      have hlog1 : Real.log (((R + S) * B + 1 : ℕ) : ℝ) ≤
          Real.log (16 : ℝ) + 2 * Real.log (L : ℝ) +
            Real.log (H₂ / lp + 2) + Real.log (H₁ / lp + 2) + Real.log ((B : ℝ) + 2) := by
        have hZ_pos : (0 : ℝ) < (((R + S) * B + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos ((R + S) * B)
        have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith only [hL12]
        have hA2_pos : 0 < H₂ / lp + 2 := by linarith only [hH2_div_nn]
        have hA1_pos : 0 < H₁ / lp + 2 := by linarith only [hH1_div_nn]
        have hB2_pos : 0 < (B : ℝ) + 2 := by linarith only [hB1]
        have hl := Real.log_le_log hZ_pos hRSB2
        have h16_pos : (0 : ℝ) < 16 := by norm_num
        rw [Real.log_mul (mul_pos (mul_pos (mul_pos h16_pos (pow_pos hL_pos 2)) hA2_pos) hA1_pos).ne' hB2_pos.ne',
            Real.log_mul (mul_pos (mul_pos h16_pos (pow_pos hL_pos 2)) hA2_pos).ne' hA1_pos.ne',
            Real.log_mul (mul_pos h16_pos (pow_pos hL_pos 2)).ne' hA2_pos.ne',
            Real.log_mul h16_pos.ne' (pow_pos hL_pos 2).ne',
            Real.log_pow] at hl
        push_cast at hl ⊢; linarith only [hl]
      have hlog16 : Real.log (16 : ℝ) < 3 := by
        have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 16) (by norm_num : (16 : ℝ) < 2 ^ 4 + 1)
        have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
          have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
          rw [this, Real.log_pow]; push_cast; ring
        linarith only [h16, Real.log_two_lt_d9]
      have hlogL : 2 * Real.log (L : ℝ) < 8 + X := by
        have hl1 : Real.log (L : ℝ) ≤ Real.log (38 * X) := Real.log_le_log (by linarith only [hL12]) hL_ub
        rw [Real.log_mul (by norm_num) hX_pos.ne'] at hl1
        have h2log38 : 2 * Real.log (38 : ℝ) < 8 := by
          have h := Real.log_lt_log (by norm_num : (0 : ℝ) < (38 : ℝ) ^ 2) (by norm_num : (38 : ℝ) ^ 2 < 2 ^ 11)
          rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith only [h, Real.log_two_lt_d9]
        have h2logX : 2 * Real.log X ≤ X := by
          have h := Real.log_le_sub_one_of_pos (by linarith only [hX_pos] : 0 < X / 2)
          rw [Real.log_div hX_pos.ne' (by norm_num)] at h
          have hl2 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
          linarith only [h, hl2]
        linarith only [hl1, h2log38, h2logX]
      -- log Z < 3 + (8 + X) + (X - 4) = 2 * X + 7 < (1/8) * (30 * X + 11) ≤ (1/4) * (L - 1) * lp!
      have hsum_lt : Real.log (((R + S) * B + 1 : ℕ) : ℝ) < (1 / 8) * ((L : ℝ) - 1) := by
        linarith only [hlog1, hlog16, hlogL, hX_eq, hL_lb, hX_ge4]
      have hL1_pos : 0 < (L : ℝ) - 1 := by linarith only [hL132]
      have hlp_step : (1 / 8) * ((L : ℝ) - 1) < (1 / 4) * ((L : ℝ) - 1) * lp := by
        nlinarith only [hlp_gt, hL1_pos]
      linarith only [hsum_lt, hlp_step]
    rw [hKK_r]
    have hlogZ_nn : 0 ≤ Real.log (((R + S) * B + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (R + S) * B + 1))
    have hK2L_pos : 0 < (K : ℝ) * (K : ℝ) * (L : ℝ) / 2 := by positivity
    calc
      (K : ℝ) * ((K : ℝ) - 1) * (L : ℝ) / 2 * Real.log (((R + S) * B + 1 : ℕ) : ℝ)
          ≤ (K : ℝ) * (K : ℝ) * (L : ℝ) / 2 * Real.log (((R + S) * B + 1 : ℕ) : ℝ) := by
            have hKL_nn : (0 : ℝ) ≤ (K : ℝ) * (L : ℝ) / 2 := by positivity
            have h1 : (K : ℝ) * ((K : ℝ) - 1) * (L : ℝ) / 2 ≤ (K : ℝ) * (K : ℝ) * (L : ℝ) / 2 := by
              nlinarith only [hKL_nn]
            exact mul_le_mul_of_nonneg_right h1 hlogZ_nn
      _ < (K : ℝ) * (K : ℝ) * (L : ℝ) / 2 * ((1 / 4) * ((L : ℝ) - 1) * lp) :=
            mul_lt_mul_of_pos_left hlogZ hK2L_pos
      _ = (1 / 4) * ((K : ℝ) * (K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2) * lp := by ring
  rw [hE_eq]
  linarith only [hterm1, hterm2, hterm3]

/-- `K * L * lp ≤ 1200000 * (H₁ * H₂ / lp) * X^3` 상계 보조정리. -/
private lemma reduced_KL_ub_aux {K L R : ℕ} {lp H₁ H₂ X : ℝ}
    (hL_ge : 12 ≤ L) (hlp_pos : 0 < lp) (hH₁_ge : lp ≤ H₁) (hH₂_ge : lp ≤ H₂)
    (hL_ub : (L : ℝ) ≤ 38 * X)
    (hR_ub : (R : ℝ) ≤ 2 * (L : ℝ) ^ 2 + 24 * (L : ℝ) * H₂ / lp + 3)
    (hK_ub : (K : ℝ) ≤ 4 * (R : ℝ) * H₁ / lp + 5) :
    ((K * L : ℕ) : ℝ) * lp ≤ (1200000 : ℝ) * (H₁ * H₂ / lp) * X ^ 3 := by
  have hL12 : (12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
  have h1_le_H1 : (1 : ℝ) ≤ H₁ / lp := (one_le_div hlp_pos).mpr hH₁_ge
  have h1_le_H2 : (1 : ℝ) ≤ H₂ / lp := (one_le_div hlp_pos).mpr hH₂_ge
  have hL2_ge : (144 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL12]
  have hR_le : (R : ℝ) ≤ 5 * (L : ℝ) ^ 2 * (H₂ / lp) := by
    have hL2 : 12 * (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL12]
    have h1 : 2 * (L : ℝ) ^ 2 ≤ 2 * (L : ℝ) ^ 2 * (H₂ / lp) := by
      have := mul_le_mul_of_nonneg_left h1_le_H2 (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ) ^ 2)
      linarith only [this]
    have h2 : 24 * (L : ℝ) * (H₂ / lp) ≤ 2 * (L : ℝ) ^ 2 * (H₂ / lp) := by
      have := mul_le_mul_of_nonneg_right hL2 (by positivity : 0 ≤ 2 * (H₂ / lp))
      linarith only [this]
    have h3 : (3 : ℝ) ≤ (L : ℝ) ^ 2 * (H₂ / lp) := by nlinarith only [hL2_ge, h1_le_H2]
    have hrew : 24 * (L : ℝ) * H₂ / lp = 24 * (L : ℝ) * (H₂ / lp) := by ring
    linarith only [hR_ub, h1, h2, h3, hrew]
  have hK_le : (K : ℝ) ≤ 21 * (L : ℝ) ^ 2 * (H₁ / lp) * (H₂ / lp) := by
    have h1 : 4 * (R : ℝ) * (H₁ / lp) ≤ 20 * (L : ℝ) ^ 2 * (H₁ / lp) * (H₂ / lp) := by
      have := mul_le_mul_of_nonneg_right hR_le (by positivity : 0 ≤ 4 * (H₁ / lp))
      linarith only [this]
    have h2 : (5 : ℝ) ≤ (L : ℝ) ^ 2 * (H₁ / lp) * (H₂ / lp) := by
      have h12 : (1 : ℝ) ≤ (H₁ / lp) * (H₂ / lp) := by nlinarith only [h1_le_H1, h1_le_H2]
      have := mul_le_mul hL2_ge h12 (by norm_num) (by positivity)
      linarith only [this]
    have hrew : 4 * (R : ℝ) * H₁ / lp = 4 * (R : ℝ) * (H₁ / lp) := by ring
    linarith only [hK_ub, h1, h2, hrew]
  have hKL_lp : ((K * L : ℕ) : ℝ) * lp ≤ 21 * (L : ℝ) ^ 3 * (H₁ * H₂ / lp) := by
    push_cast
    have hmul := mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ (L : ℝ) * lp)
    have hrhs : 21 * (L : ℝ) ^ 2 * (H₁ / lp) * (H₂ / lp) * ((L : ℝ) * lp) =
        21 * (L : ℝ) ^ 3 * (H₁ * H₂ / lp) := by field_simp [hlp_pos.ne']
    linarith only [hmul, hrhs]
  have hL3 : (L : ℝ) ^ 3 ≤ (38 : ℝ) ^ 3 * X ^ 3 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (L : ℝ)) hL_ub 3
    calc (L : ℝ) ^ 3 ≤ (38 * X) ^ 3 := h
      _ = (38 : ℝ) ^ 3 * X ^ 3 := by ring
  have hconst : (21 : ℝ) * (38 : ℝ) ^ 3 ≤ 1200000 := by norm_num
  have hHH_nn : 0 ≤ H₁ * H₂ / lp :=
    div_nonneg (mul_nonneg (by linarith only [hlp_pos, hH₁_ge]) (by linarith only [hlp_pos, hH₂_ge])) hlp_pos.le
  have hX_nn : 0 ≤ X ^ 3 := by
    have hX0 : 0 ≤ X := by linarith only [hL12, hL_ub]
    exact pow_nonneg hX0 3
  calc
    ((K * L : ℕ) : ℝ) * lp ≤ 21 * (L : ℝ) ^ 3 * (H₁ * H₂ / lp) := hKL_lp
    _ ≤ 21 * ((38 : ℝ) ^ 3 * X ^ 3) * (H₁ * H₂ / lp) := by
        have h1 := mul_le_mul_of_nonneg_left hL3 (by norm_num : (0 : ℝ) ≤ 21)
        exact mul_le_mul_of_nonneg_right h1 hHH_nn
    _ = (21 * (38 : ℝ) ^ 3) * ((H₁ * H₂ / lp) * X ^ 3) := by ring
    _ ≤ 1200000 * ((H₁ * H₂ / lp) * X ^ 3) :=
        mul_le_mul_of_nonneg_right hconst (mul_nonneg hHH_nn hX_nn)
    _ = 1200000 * (H₁ * H₂ / lp) * X ^ 3 := by ring

/-- `ReducedTwoLogParams p B H₁ H₂`의 명시적 구성! -/
noncomputable def mkReducedTwoLogParams {p B : ℕ} {H₁ H₂ : ℝ} (hp : p.Prime) (hB : 1 ≤ B)
    (hH₁_ge : Real.log (p : ℝ) ≤ H₁) (hH₂_ge : Real.log (p : ℝ) ≤ H₂) :
    ReducedTwoLogParams p B H₁ H₂ := by
  let lp : ℝ := Real.log (p : ℝ)
  have hlp_gt : (1 / 2 : ℝ) < lp := by
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    exact lt_of_lt_of_le (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2)
      (Real.log_le_log (by norm_num) h2)
  have hlp_pos : 0 < lp := by linarith only [hlp_gt]
  have hH₁_pos : 0 < H₁ := by linarith only [hlp_pos, hH₁_ge]
  have hH₂_pos : 0 < H₂ := by linarith only [hlp_pos, hH₂_ge]
  let X : ℝ := Real.log ((B : ℝ) + 2) + Real.log (H₁ / lp + 2) + Real.log (H₂ / lp + 2) + 4
  have hX_ge4 : 4 ≤ X := by
    have h1 : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
    have hH1_nn : 0 ≤ H₁ / lp := by positivity
    have hH2_nn : 0 ≤ H₂ / lp := by positivity
    have h2 : 0 ≤ Real.log (H₁ / lp + 2) := Real.log_nonneg (by linarith only [hH1_nn])
    have h3 : 0 ≤ Real.log (H₂ / lp + 2) := Real.log_nonneg (by linarith only [hH2_nn])
    dsimp [X]; linarith only [h1, h2, h3]
  let L : ℕ := Nat.ceil (30 * X) + 12
  let R : ℕ := max (2 * L ^ 2) (Nat.ceil (24 * (L : ℝ) * H₂ / lp)) + 2
  let K : ℕ := Nat.ceil (4 * (R : ℝ) * H₁ / lp) + 4
  let S : ℕ := Nat.floor ((K : ℝ) * lp / (4 * H₂))
  have hL_ge : 12 ≤ L := Nat.le_add_left 12 _
  have hK_ge : 4 ≤ K := Nat.le_add_left 4 _
  have hL_lb : 30 * X + 12 ≤ (L : ℝ) := by
    have h := Nat.le_ceil (30 * X)
    change 30 * X + 12 ≤ ((Nat.ceil (30 * X) + 12 : ℕ) : ℝ)
    push_cast; linarith only [h]
  have hL_ub : (L : ℝ) ≤ 38 * X := by
    have h := (Nat.ceil_lt_add_one (by linarith only [hX_ge4] : 0 ≤ 30 * X)).le
    change ((Nat.ceil (30 * X) + 12 : ℕ) : ℝ) ≤ 38 * X
    push_cast; linarith only [h, hX_ge4]
  have hR_ge_2L2 : 2 * L ^ 2 + 2 ≤ R := Nat.add_le_add_right (le_max_left _ _) 2
  have hR_gt : L ^ 2 < R := by
    have : 0 < L ^ 2 := pow_pos (by omega) 2
    omega
  have hR_ge_H2 : 24 * (L : ℝ) * H₂ / lp + 2 ≤ (R : ℝ) := by
    have h1 : Nat.ceil (24 * (L : ℝ) * H₂ / lp) + 2 ≤ R := Nat.add_le_add_right (le_max_right _ _) 2
    have h2 := Nat.le_ceil (24 * (L : ℝ) * H₂ / lp)
    have h1' : (Nat.ceil (24 * (L : ℝ) * H₂ / lp) : ℝ) + 2 ≤ (R : ℝ) := by exact_mod_cast h1
    linarith only [h1', h2]
  have hR_ub : (R : ℝ) ≤ 2 * (L : ℝ) ^ 2 + 24 * (L : ℝ) * H₂ / lp + 3 := by
    have hceil : (Nat.ceil (24 * (L : ℝ) * H₂ / lp) : ℝ) ≤ 24 * (L : ℝ) * H₂ / lp + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmax : max (2 * (L : ℝ) ^ 2) (Nat.ceil (24 * (L : ℝ) * H₂ / lp) : ℝ) ≤
        2 * (L : ℝ) ^ 2 + (Nat.ceil (24 * (L : ℝ) * H₂ / lp) : ℝ) :=
      max_le (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (24 * (L : ℝ) * H₂ / lp))])
        (by linarith [sq_nonneg (L : ℝ)])
    have hR_cast : (R : ℝ) = max (2 * (L : ℝ) ^ 2) (Nat.ceil (24 * (L : ℝ) * H₂ / lp) : ℝ) + 2 := by
      change ((max (2 * L ^ 2) (Nat.ceil (24 * (L : ℝ) * H₂ / lp)) + 2 : ℕ) : ℝ) = _
      push_cast; rfl
    linarith only [hR_cast, hmax, hceil]
  have hK_lb : 4 * (R : ℝ) * H₁ / lp + 4 ≤ (K : ℝ) := by
    have h := Nat.le_ceil (4 * (R : ℝ) * H₁ / lp)
    change 4 * (R : ℝ) * H₁ / lp + 4 ≤ ((Nat.ceil (4 * (R : ℝ) * H₁ / lp) + 4 : ℕ) : ℝ)
    push_cast; linarith only [h]
  have hK_ub : (K : ℝ) ≤ 4 * (R : ℝ) * H₁ / lp + 5 := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (R : ℝ) * H₁ / lp)).le
    change ((Nat.ceil (4 * (R : ℝ) * H₁ / lp) + 4 : ℕ) : ℝ) ≤ 4 * (R : ℝ) * H₁ / lp + 5
    push_cast; linarith only [h]
  have hRH1 : (R : ℝ) * H₁ ≤ (K : ℝ) * lp / 4 := by
    have h1 : 4 * (R : ℝ) * H₁ / lp ≤ (K : ℝ) := by linarith only [hK_lb]
    have h2 : 4 * (R : ℝ) * H₁ ≤ (K : ℝ) * lp := (div_le_iff₀ hlp_pos).mp h1
    linarith only [h2]
  have hSH2 : (S : ℝ) * H₂ ≤ (K : ℝ) * lp / 4 := by
    have h1 : (S : ℝ) ≤ (K : ℝ) * lp / (4 * H₂) := Nat.floor_le (by positivity)
    have h2 : (S : ℝ) * (4 * H₂) ≤ (K : ℝ) * lp := (le_div_iff₀ (by positivity)).mp h1
    linarith only [h2]
  have hKdiv_ge3 : (3 : ℝ) ≤ (K : ℝ) * lp / (4 * H₂) := by
    rw [le_div_iff₀ (by positivity : 0 < 4 * H₂)]
    have hR_lp : 24 * (L : ℝ) * H₂ ≤ (R : ℝ) * lp := by
      have h1 : 24 * (L : ℝ) * H₂ / lp ≤ (R : ℝ) := by linarith only [hR_ge_H2]
      exact (div_le_iff₀ hlp_pos).mp h1
    have hL12 : (12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    have h1 : 288 * H₂ ≤ 24 * (L : ℝ) * H₂ := by
      have := mul_le_mul_of_nonneg_right hL12 (by positivity : 0 ≤ 24 * H₂)
      linarith only [this]
    have h2 : (R : ℝ) * lp ≤ (R : ℝ) * H₁ := mul_le_mul_of_nonneg_left hH₁_ge (Nat.cast_nonneg _)
    linarith only [h1, hR_lp, h2, hRH1, hH₂_pos]
  have hS_pos : 1 ≤ S := Nat.le_floor (by push_cast; linarith only [hKdiv_ge3])
  have hS_lb : (K : ℝ) * lp / (6 * H₂) ≤ (S : ℝ) := by
    have hfl : (K : ℝ) * lp / (4 * H₂) - 1 < (S : ℝ) := Nat.sub_one_lt_floor _
    have hdiv : (1 : ℝ) ≤ (K : ℝ) * lp / (12 * H₂) := by
      have : (K : ℝ) * lp / (12 * H₂) = ((K : ℝ) * lp / (4 * H₂)) / 3 := by ring
      rw [this]; linarith only [hKdiv_ge3]
    have hdiff : (K : ℝ) * lp / (6 * H₂) = (K : ℝ) * lp / (4 * H₂) - (K : ℝ) * lp / (12 * H₂) := by
      field_simp; ring
    linarith only [hfl, hdiv, hdiff]
  have hgrid : 2 * K * L < (R - L ^ 2) * S := by
    have hRL2 : (R : ℝ) / 2 ≤ ((R - L ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hR_gt.le, Nat.cast_pow]
      have h2L2 : 2 * (L : ℝ) ^ 2 + 2 ≤ (R : ℝ) := by exact_mod_cast hR_ge_2L2
      linarith only [h2L2]
    have hreal : 2 * (K : ℝ) * (L : ℝ) < ((R - L ^ 2 : ℕ) : ℝ) * (S : ℝ) := by
      have hR_gt_24 : 24 * (L : ℝ) * H₂ < (R : ℝ) * lp := by
        have h1 : 24 * (L : ℝ) * H₂ / lp < (R : ℝ) := by linarith only [hR_ge_H2]
        exact (div_lt_iff₀ hlp_pos).mp h1
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      calc
        2 * (K : ℝ) * (L : ℝ) = (K : ℝ) * (24 * (L : ℝ) * H₂) / (12 * H₂) := by field_simp; ring
        _ < (K : ℝ) * ((R : ℝ) * lp) / (12 * H₂) := by gcongr
        _ = ((R : ℝ) / 2) * ((K : ℝ) * lp / (6 * H₂)) := by ring
        _ ≤ ((R - L ^ 2 : ℕ) : ℝ) * (S : ℝ) :=
            mul_le_mul hRL2 hS_lb (by positivity) (by exact_mod_cast Nat.zero_le _)
    exact_mod_cast hreal
  exact
    { L := L, R := R, K := K, S := S,
      hK_ge := hK_ge, hL_ge := hL_ge, hS_pos := hS_pos,
      hR_gt := hR_gt, hgrid := hgrid,
      hRH1 := hRH1, hSH2 := hSH2,
      hdet_gap := reduced_det_gap_aux hB hK_ge hL_ge (by omega : 1 ≤ R) hlp_gt hH₁_ge hH₂_ge
        rfl hL_lb hL_ub hR_ub hK_ub hRH1 hSH2,
      hKL_ub := reduced_KL_ub_aux hL_ge hlp_pos hH₁_ge hH₂_ge hL_ub hR_ub hK_ub }

/-- 보조정리: `p^M ∣ a - b` 이고 `p^M ∣ c - d` 이면 `p^M ∣ a*c - b*d`. -/
private lemma pow_dvd_mul_sub_mul_int {p M : ℕ} {a b c d : ℤ}
    (h1 : (p : ℤ) ^ M ∣ a - b) (h2 : (p : ℤ) ^ M ∣ c - d) :
    (p : ℤ) ^ M ∣ a * c - b * d := by
  have heq : a * c - b * d = (a - b) * c + b * (c - d) := by ring
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_left h1 c) (dvd_mul_of_dvd_right h2 b)

/-- 보조정리: `p^M ∣ a - b` 이면 `p^M ∣ a^k - b^k`. -/
private lemma pow_dvd_pow_sub_pow_int {p M k : ℕ} {a b : ℤ}
    (h : (p : ℤ) ^ M ∣ a - b) : (p : ℤ) ^ M ∣ a ^ k - b ^ k :=
  h.trans (sub_dvd_pow_sub_pow a b k)

/-- 일반 파라미터 묶음 `P : ReducedTwoLogParams p B H₁ H₂`에 대한 유리수 단위 밑 `p`-진 2-로그 핵심 정리. -/
theorem reduced_padic_two_log_coprime_of_params {p N₁ D₁ N₂ D₂ c₁ c₂ B M : ℕ}
    (hp : p.Prime) (hp_odd : p ≠ 2)
    (hN₁_pos : 0 < N₁) (hD₁_pos : 0 < D₁) (hN₂_pos : 0 < N₂) (hD₂_pos : 0 < D₂)
    (hnd_N₁ : ¬ p ∣ N₁) (hnd_D₁ : ¬ p ∣ D₁) (hnd_N₂ : ¬ p ∣ N₂) (hnd_D₂ : ¬ p ∣ D₂)
    (hcong₁ : (p : ℤ) ∣ (N₁ : ℤ) - (D₁ : ℤ))
    (hcong₂ : (p : ℤ) ∣ (N₂ : ℤ) - (D₂ : ℤ))
    (hgt₁ : D₁ < N₁)
    (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂) (hcop : c₁.Coprime c₂) (hnd_c₂ : ¬ p ∣ c₂)
    (hc₁_le : c₁ ≤ B) (hc₂_le : c₂ ≤ B)
    (hne : N₁ ^ c₁ * D₂ ^ c₂ ≠ D₁ ^ c₁ * N₂ ^ c₂)
    (hcong : (p : ℤ) ^ M ∣ (N₁ : ℤ) ^ c₁ * (D₂ : ℤ) ^ c₂ - (D₁ : ℤ) ^ c₁ * (N₂ : ℤ) ^ c₂)
    (P : ReducedTwoLogParams p B
      (max (max (Real.log (N₁ : ℝ)) (Real.log (D₁ : ℝ))) (Real.log (p : ℝ)))
      (max (max (Real.log (N₂ : ℝ)) (Real.log (D₂ : ℝ))) (Real.log (p : ℝ)))) :
    M < P.K * P.L := by
  let H₁ := max (max (Real.log (N₁ : ℝ)) (Real.log (D₁ : ℝ))) (Real.log (p : ℝ))
  let H₂ := max (max (Real.log (N₂ : ℝ)) (Real.log (D₂ : ℝ))) (Real.log (p : ℝ))
  have hlp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hmax1_le : Real.log ((max N₁ D₁ : ℕ) : ℝ) ≤ H₁ := by
    rcases le_total N₁ D₁ with h | h
    · rw [max_eq_right h]; exact le_trans (le_max_right _ _) (le_max_left _ _)
    · rw [max_eq_left h]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hmax2_le : Real.log ((max N₂ D₂ : ℕ) : ℝ) ≤ H₂ := by
    rcases le_total N₂ D₂ with h | h
    · rw [max_eq_right h]; exact le_trans (le_max_right _ _) (le_max_left _ _)
    · rw [max_eq_left h]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  -- 경우 1: 작은 지수 (c₁ < P.R ∧ c₂ < P.S) ⇒ 직접 크기 비교!
  by_cases hsmall : c₁ < P.R ∧ c₂ < P.S
  · have hdiff_pos : 0 < |((N₁ : ℤ) ^ c₁ * (D₂ : ℤ) ^ c₂ - (D₁ : ℤ) ^ c₁ * (N₂ : ℤ) ^ c₂)| := by
      rw [abs_pos, sub_ne_zero]; exact_mod_cast hne
    have hcong_abs : (p : ℤ) ^ M ∣ |((N₁ : ℤ) ^ c₁ * (D₂ : ℤ) ^ c₂ - (D₁ : ℤ) ^ c₁ * (N₂ : ℤ) ^ c₂)| := by
      rcases le_or_gt 0 ((N₁ : ℤ) ^ c₁ * (D₂ : ℤ) ^ c₂ - (D₁ : ℤ) ^ c₁ * (N₂ : ℤ) ^ c₂) with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_neg h]; exact dvd_neg.mpr hcong
    have hpM_le : (p : ℤ) ^ M ≤ |((N₁ : ℤ) ^ c₁ * (D₂ : ℤ) ^ c₂ - (D₁ : ℤ) ^ c₁ * (N₂ : ℤ) ^ c₂)| :=
      Int.le_of_dvd hdiff_pos hcong_abs
    set M₁ : ℕ := max N₁ D₁
    set M₂ : ℕ := max N₂ D₂
    have hM₁_pos : 1 ≤ M₁ := le_trans hN₁_pos (le_max_left _ _)
    have hM₂_pos : 1 ≤ M₂ := le_trans hN₂_pos (le_max_left _ _)
    have habs_le : |((N₁ : ℤ) ^ c₁ * (D₂ : ℤ) ^ c₂ - (D₁ : ℤ) ^ c₁ * (N₂ : ℤ) ^ c₂)| ≤
        (M₁ : ℤ) ^ P.R * (M₂ : ℤ) ^ P.S := by
      have ht1 : (N₁ : ℤ) ^ c₁ * (D₂ : ℤ) ^ c₂ ≤ (M₁ : ℤ) ^ P.R * (M₂ : ℤ) ^ P.S := by
        have h1 : (N₁ : ℤ) ^ c₁ ≤ (M₁ : ℤ) ^ P.R :=
          le_trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast le_max_left N₁ D₁) c₁)
            (pow_le_pow_right₀ (by exact_mod_cast hM₁_pos) hsmall.1.le)
        have h2 : (D₂ : ℤ) ^ c₂ ≤ (M₂ : ℤ) ^ P.S :=
          le_trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast le_max_right N₂ D₂) c₂)
            (pow_le_pow_right₀ (by exact_mod_cast hM₂_pos) hsmall.2.le)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have ht2 : (D₁ : ℤ) ^ c₁ * (N₂ : ℤ) ^ c₂ ≤ (M₁ : ℤ) ^ P.R * (M₂ : ℤ) ^ P.S := by
        have h1 : (D₁ : ℤ) ^ c₁ ≤ (M₁ : ℤ) ^ P.R :=
          le_trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast le_max_right N₁ D₁) c₁)
            (pow_le_pow_right₀ (by exact_mod_cast hM₁_pos) hsmall.1.le)
        have h2 : (N₂ : ℤ) ^ c₂ ≤ (M₂ : ℤ) ^ P.S :=
          le_trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast le_max_left N₂ D₂) c₂)
            (pow_le_pow_right₀ (by exact_mod_cast hM₂_pos) hsmall.2.le)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hnn1 : (0 : ℤ) ≤ (N₁ : ℤ) ^ c₁ * (D₂ : ℤ) ^ c₂ := by positivity
      have hnn2 : (0 : ℤ) ≤ (D₁ : ℤ) ^ c₁ * (N₂ : ℤ) ^ c₂ := by positivity
      rw [abs_le]; constructor <;> linarith only [ht1, ht2, hnn1, hnn2]
    have hreal : ((p : ℝ) ^ M) ≤ (M₁ : ℝ) ^ P.R * (M₂ : ℝ) ^ P.S := by
      exact_mod_cast le_trans hpM_le habs_le
    have hM₁_pos_r : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁_pos
    have hM₂_pos_r : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast hM₂_pos
    have hlog := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) M) hreal
    rw [Real.log_pow, Real.log_mul (pow_pos hM₁_pos_r _).ne' (pow_pos hM₂_pos_r _).ne',
        Real.log_pow, Real.log_pow] at hlog
    have h1 : (P.R : ℝ) * Real.log (M₁ : ℝ) ≤ (P.R : ℝ) * H₁ :=
      mul_le_mul_of_nonneg_left hmax1_le (Nat.cast_nonneg _)
    have h2 : (P.S : ℝ) * Real.log (M₂ : ℝ) ≤ (P.S : ℝ) * H₂ :=
      mul_le_mul_of_nonneg_left hmax2_le (Nat.cast_nonneg _)
    have hM_lp : (M : ℝ) * Real.log (p : ℝ) ≤ (P.K : ℝ) * Real.log (p : ℝ) / 2 := by
      linarith only [hlog, h1, h2, P.hRH1, P.hSH2]
    have hM_le_K : (M : ℝ) ≤ (P.K : ℝ) / 2 := by
      have : (M : ℝ) * Real.log (p : ℝ) ≤ ((P.K : ℝ) / 2) * Real.log (p : ℝ) := by linarith only [hM_lp]
      exact le_of_mul_le_mul_right this hlp_pos
    have hK_pos : (0 : ℝ) < (P.K : ℝ) := by exact_mod_cast (by have := P.hK_ge; omega : 0 < P.K)
    have hL12 : (12 : ℝ) ≤ (P.L : ℝ) := by exact_mod_cast P.hL_ge
    have hM_lt : (M : ℝ) < (P.K : ℝ) * (P.L : ℝ) := by nlinarith only [hM_le_K, hK_pos, hL12]
    exact_mod_cast hM_lt
  · -- 경우 2: P.R ≤ c₁ ∨ P.S ≤ c₂ ⇒ 영점 추정 + 분모 소거 + 말러 엔진 모순!
    by_contra hge
    push Not at hge
    have hRS : P.R ≤ c₁ ∨ P.S ≤ c₂ := by omega
    set α₁_q : ℚ := (N₁ : ℚ) / (D₁ : ℚ)
    set α₂_q : ℚ := (N₂ : ℚ) / (D₂ : ℚ)
    have hD₁_pos_q : (0 : ℚ) < (D₁ : ℚ) := by exact_mod_cast hD₁_pos
    have hD₂_pos_q : (0 : ℚ) < (D₂ : ℚ) := by exact_mod_cast hD₂_pos
    have hN₂_pos_q : (0 : ℚ) < (N₂ : ℚ) := by exact_mod_cast hN₂_pos
    have hα₁_gt1 : (1 : ℚ) < α₁_q := by
      dsimp [α₁_q]; rw [one_lt_div hD₁_pos_q]; exact_mod_cast hgt₁
    have hα₂_pos_q : (0 : ℚ) < α₂_q := div_pos hN₂_pos_q hD₂_pos_q
    -- 1) ZeroEstimateGaGm 으로 비영 행렬식 부분행렬 추출!
    rcases exists_nonzero_det_submatrix_ga_gm hα₁_gt1 hα₂_pos_q hc₁_pos hc₂_pos hcop
      (by have := P.hK_ge; omega) (by have := P.hL_ge; omega) hRS P.hR_gt P.hgrid with ⟨pts, hdet_q⟩
    -- 2) 분모 소거 정수 행렬 A 구성!
    -- A kl j = (r_j * c₂ + s_j * c₁)^k * (N₁^{r_j} * D₁^{R - r_j} * N₂^{s_j} * D₂^{S - s_j})^l
    let A : Matrix (Fin P.K × Fin P.L) (Fin P.K × Fin P.L) ℤ :=
      Matrix.of fun kl j =>
        ((((pts j).1.val * c₂ + (pts j).2.val * c₁ : ℕ) : ℤ) ^ kl.1.val) *
          (((N₁ : ℤ) ^ (pts j).1.val * (D₁ : ℤ) ^ (P.R - (pts j).1.val) *
            (N₂ : ℤ) ^ (pts j).2.val * (D₂ : ℤ) ^ (P.S - (pts j).2.val)) ^ kl.2.val)
    -- A.det ≠ 0 (유리수 행렬에서 각 행 kl 에 (D₁^R * D₂^S)^l 을 곱한 것과 동일!)
    have hdet_ne : A.det ≠ 0 := by
      intro h0
      apply hdet_q
      let w : Fin P.K × Fin P.L → ℚ := fun kl => ((D₁ : ℚ) ^ P.R * (D₂ : ℚ) ^ P.S) ^ kl.2.val
      let Aq : Matrix (Fin P.K × Fin P.L) (Fin P.K × Fin P.L) ℚ :=
        Matrix.of fun kl j =>
          ((((pts j).1.val * c₂ + (pts j).2.val * c₁ : ℕ) : ℚ) ^ kl.1.val) *
            (α₁_q ^ (kl.2.val * (pts j).1.val)) * (α₂_q ^ (kl.2.val * (pts j).2.val))
      have hmat : (Int.castRingHom ℚ).mapMatrix A = Matrix.diagonal w * Aq := by
        ext kl j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
          Matrix.diagonal_mul, A, Aq, w, Matrix.of_apply]
        push_cast
        have hr_le : (pts j).1.val ≤ P.R := (pts j).1.isLt.le
        have hs_le : (pts j).2.val ≤ P.S := (pts j).2.isLt.le
        have hD1_eq : (D₁ : ℚ) ^ P.R = (D₁ : ℚ) ^ (pts j).1.val * (D₁ : ℚ) ^ (P.R - (pts j).1.val) := by
          rw [← pow_add, Nat.add_sub_cancel' hr_le]
        have hD2_eq : (D₂ : ℚ) ^ P.S = (D₂ : ℚ) ^ (pts j).2.val * (D₂ : ℚ) ^ (P.S - (pts j).2.val) := by
          rw [← pow_add, Nat.add_sub_cancel' hs_le]
        have hbase : ((D₁ : ℚ) ^ P.R * (D₂ : ℚ) ^ P.S) * (α₁_q ^ (pts j).1.val * α₂_q ^ (pts j).2.val) =
            (N₁ : ℚ) ^ (pts j).1.val * (D₁ : ℚ) ^ (P.R - (pts j).1.val) *
              (N₂ : ℚ) ^ (pts j).2.val * (D₂ : ℚ) ^ (P.S - (pts j).2.val) := by
          dsimp [α₁_q, α₂_q]
          rw [div_pow, div_pow, hD1_eq, hD2_eq]
          field_simp [hD₁_pos_q.ne', hD₂_pos_q.ne']
        have hpow_eq : ((D₁ : ℚ) ^ P.R * (D₂ : ℚ) ^ P.S) ^ kl.2.val *
            (α₁_q ^ (kl.2.val * (pts j).1.val) * α₂_q ^ (kl.2.val * (pts j).2.val)) =
            ((N₁ : ℚ) ^ (pts j).1.val * (D₁ : ℚ) ^ (P.R - (pts j).1.val) *
              (N₂ : ℚ) ^ (pts j).2.val * (D₂ : ℚ) ^ (P.S - (pts j).2.val)) ^ kl.2.val := by
          rw [← hbase, mul_pow, mul_pow, mul_comm kl.2.val (pts j).1.val,
              mul_comm kl.2.val (pts j).2.val, pow_mul, pow_mul]
          ring
        calc
          ((((pts j).1.val : ℚ) * (c₂ : ℚ) + ((pts j).2.val : ℚ) * (c₁ : ℚ)) ^ kl.1.val) *
              (((N₁ : ℚ) ^ (pts j).1.val * (D₁ : ℚ) ^ (P.R - (pts j).1.val) *
                (N₂ : ℚ) ^ (pts j).2.val * (D₂ : ℚ) ^ (P.S - (pts j).2.val)) ^ kl.2.val)
              = ((((pts j).1.val : ℚ) * (c₂ : ℚ) + ((pts j).2.val : ℚ) * (c₁ : ℚ)) ^ kl.1.val) *
                (((D₁ : ℚ) ^ P.R * (D₂ : ℚ) ^ P.S) ^ kl.2.val *
                  (α₁_q ^ (kl.2.val * (pts j).1.val) * α₂_q ^ (kl.2.val * (pts j).2.val))) := by
                    rw [← hpow_eq]
          _ = ((D₁ : ℚ) ^ P.R * (D₂ : ℚ) ^ P.S) ^ kl.2.val *
                (((((pts j).1.val : ℚ) * (c₂ : ℚ) + ((pts j).2.val : ℚ) * (c₁ : ℚ)) ^ kl.1.val) *
                  α₁_q ^ (kl.2.val * (pts j).1.val) * α₂_q ^ (kl.2.val * (pts j).2.val)) := by ring
      have hdet_map : (Int.castRingHom ℚ) A.det = (∏ kl : Fin P.K × Fin P.L, w kl) * Aq.det := by
        rw [RingHom.map_det, hmat, Matrix.det_mul, Matrix.det_diagonal]
      rw [h0, map_zero] at hdet_map
      have hw_ne : ∏ kl : Fin P.K × Fin P.L, w kl ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun kl _ => ?_
        dsimp [w]; positivity
      exact (mul_eq_zero.mp hdet_map.symm).resolve_left hw_ne
    -- 3) p^M 모듈로 D₁, D₂ 자연수 역원을 취해 β₁ = N₁ * u₁ ≡ 1 (mod p), β₂ = N₂ * u₂ ≡ 1 (mod p) 구성!
    have hcop_D1 : (p ^ M).Coprime D₁ := (hp.coprime_iff_not_dvd.mpr hnd_D₁).pow_left M
    have hcop_D2 : (p ^ M).Coprime D₂ := (hp.coprime_iff_not_dvd.mpr hnd_D₂).pow_left M
    have hex_inv : ∀ D : ℕ, (p ^ M).Coprime D → ∃ u : ℕ, (p : ℤ) ^ M ∣ (D : ℤ) * (u : ℤ) - 1 := by
      intro D hcopD
      have hbez := Nat.gcd_eq_gcd_ab (p ^ M) D
      rw [hcopD.gcd_eq_one] at hbez
      have hpM_pos : (0 : ℤ) < (p : ℤ) ^ M := pow_pos (by exact_mod_cast hp.pos) M
      set r_z : ℤ := (Nat.gcdB (p ^ M) D) % ((p : ℤ) ^ M)
      have hr_nn : 0 ≤ r_z := Int.emod_nonneg _ hpM_pos.ne'
      refine ⟨r_z.toNat, ?_⟩
      rw [Int.toNat_of_nonneg hr_nn]
      have hmod := Int.mul_ediv_add_emod (Nat.gcdB (p ^ M) D) ((p : ℤ) ^ M)
      have h1 : (p : ℤ) ^ M ∣ (D : ℤ) * (Nat.gcdB (p ^ M) D) - 1 := by
        refine ⟨-(Nat.gcdA (p ^ M) D), ?_⟩; push_cast at hbez; linarith only [hbez]
      have h2 : (p : ℤ) ^ M ∣ (D : ℤ) * (Nat.gcdB (p ^ M) D - r_z) := by
        have hdiff : Nat.gcdB (p ^ M) D - r_z = (p : ℤ) ^ M * ((Nat.gcdB (p ^ M) D) / ((p : ℤ) ^ M)) := by
          dsimp [r_z]; linarith only [hmod]
        rw [hdiff]; exact ⟨(D : ℤ) * ((Nat.gcdB (p ^ M) D) / ((p : ℤ) ^ M)), by ring⟩
      have h3 := dvd_sub h1 h2
      have heq : ((D : ℤ) * (Nat.gcdB (p ^ M) D) - 1) - (D : ℤ) * (Nat.gcdB (p ^ M) D - r_z) =
          (D : ℤ) * r_z - 1 := by ring
      rwa [heq] at h3
    rcases hex_inv D₁ hcop_D1 with ⟨u₁_nat, hu₁⟩
    rcases hex_inv D₂ hcop_D2 with ⟨u₂_nat, hu₂⟩
    set u₁ : ℤ := (u₁_nat : ℤ)
    set u₂ : ℤ := (u₂_nat : ℤ)
    set β₁_nat : ℕ := N₁ * u₁_nat
    set β₂_nat : ℕ := N₂ * u₂_nat
    set β₁ : ℤ := (β₁_nat : ℤ)
    set β₂ : ℤ := (β₂_nat : ℤ)
    have hβ₁_eq : β₁ = (N₁ : ℤ) * u₁ := Nat.cast_mul N₁ u₁_nat
    have hβ₂_eq : β₂ = (N₂ : ℤ) * u₂ := Nat.cast_mul N₂ u₂_nat
    have hM_ge1 : 1 ≤ M := by
      have hK4 := P.hK_ge; have hL12 := P.hL_ge
      nlinarith only [hge, hK4, hL12]
    have hp_dvd_pM : (p : ℤ) ∣ (p : ℤ) ^ M := dvd_pow_self (p : ℤ) (by omega)
    have hβ₁_1 : (p : ℤ) ∣ (β₁_nat : ℤ) - 1 := by
      have heq : (β₁_nat : ℤ) - 1 = ((N₁ : ℤ) - (D₁ : ℤ)) * u₁ + ((D₁ : ℤ) * u₁ - 1) := by
        rw [show (β₁_nat : ℤ) = β₁ from rfl, hβ₁_eq]; ring
      rw [heq]; exact dvd_add (dvd_mul_of_dvd_left hcong₁ u₁) (hp_dvd_pM.trans hu₁)
    have hβ₂_1 : (p : ℤ) ∣ (β₂_nat : ℤ) - 1 := by
      have heq : (β₂_nat : ℤ) - 1 = ((N₂ : ℤ) - (D₂ : ℤ)) * u₂ + ((D₂ : ℤ) * u₂ - 1) := by
        rw [show (β₂_nat : ℤ) = β₂ from rfl, hβ₂_eq]; ring
      rw [heq]; exact dvd_add (dvd_mul_of_dvd_left hcong₂ u₂) (hp_dvd_pM.trans hu₂)
    -- p^M ∣ β₁^c₁ - β₂^c₂!
    have hβ_cong : (p : ℤ) ^ M ∣ (β₁_nat : ℤ) ^ c₁ - (β₂_nat : ℤ) ^ c₂ := by
      have h1 : (p : ℤ) ^ M ∣ ((D₁ : ℤ) * u₁) ^ c₁ - 1 ^ c₁ := pow_dvd_pow_sub_pow_int hu₁
      have h2 : (p : ℤ) ^ M ∣ ((D₂ : ℤ) * u₂) ^ c₂ - 1 ^ c₂ := pow_dvd_pow_sub_pow_int hu₂
      rw [one_pow] at h1 h2
      have hmul_cong : (p : ℤ) ^ M ∣
          ((N₁ : ℤ) ^ c₁ * (D₂ : ℤ) ^ c₂ - (D₁ : ℤ) ^ c₁ * (N₂ : ℤ) ^ c₂) * (u₁ ^ c₁ * u₂ ^ c₂) :=
        dvd_mul_of_dvd_left hcong _
      have heq : (β₁_nat : ℤ) ^ c₁ - (β₂_nat : ℤ) ^ c₂ =
          ((N₁ : ℤ) ^ c₁ * (D₂ : ℤ) ^ c₂ - (D₁ : ℤ) ^ c₁ * (N₂ : ℤ) ^ c₂) * (u₁ ^ c₁ * u₂ ^ c₂) -
          (β₁_nat : ℤ) ^ c₁ * (((D₂ : ℤ) * u₂) ^ c₂ - 1) + (β₂_nat : ℤ) ^ c₂ * (((D₁ : ℤ) * u₁) ^ c₁ - 1) := by
        rw [show (β₁_nat : ℤ) = (N₁ : ℤ) * u₁ from hβ₁_eq,
            show (β₂_nat : ℤ) = (N₂ : ℤ) * u₂ from hβ₂_eq]; ring
      rw [heq]
      exact dvd_add (dvd_sub hmul_cong (dvd_mul_of_dvd_right h2 _)) (dvd_mul_of_dvd_right h1 _)
    -- 단일 밑 γ 리프트 (홀수 소수이므로 4 ∣ β-1 불필요!)
    have hβ₁_cond2 : p = 2 → (4 : ℤ) ∣ (β₁_nat : ℤ) - 1 := fun h => absurd h hp_odd
    have hβ₂_cond2 : p = 2 → (4 : ℤ) ∣ (β₂_nat : ℤ) - 1 := fun h => absurd h hp_odd
    rcases exists_common_base_mod_pow hp hβ₁_1 hβ₁_cond2 hβ₂_1 hβ₂_cond2 hnd_c₂ hβ_cong
      with ⟨γ, hγ1, hγ_β₁, hγ_β₂⟩
    have hd_ex : ∀ l : Fin P.L, ∃ d : ℤ, (γ : ℤ) ^ l.val = 1 + (p : ℤ) * d := by
      intro l
      have hsub := sub_dvd_pow_sub_pow (γ : ℤ) 1 l.val
      rw [one_pow] at hsub
      rcases hγ1.trans hsub with ⟨d, hd⟩
      exact ⟨d, by linarith only [hd]⟩
    choose d hd using hd_ex
    -- 행렬 A' = diag( (u₁^R * u₂^S)^l ) * A 에 말러 행렬식 엔진 적용!
    let Urow : Fin P.K × Fin P.L → ℤ := fun kl => (u₁ ^ P.R * u₂ ^ P.S) ^ kl.2.val
    let A' : Matrix (Fin P.K × Fin P.L) (Fin P.K × Fin P.L) ℤ := Matrix.diagonal Urow * A
    have hA'_cong : ∀ kl j : Fin P.K × Fin P.L,
        (p : ℤ) ^ M ∣ A' kl j -
          ((((pts j).1.val * c₂ + (pts j).2.val * c₁ : ℕ) : ℤ) ^ kl.1.val) *
            (1 + (p : ℤ) * d kl.2) ^ ((pts j).1.val * c₂ + (pts j).2.val * c₁) := by
      intro kl j
      simp only [A', Matrix.diagonal_mul, Urow, A, Matrix.of_apply]
      rw [← hd kl.2]
      have hbase_cong : (p : ℤ) ^ M ∣
          (u₁ ^ P.R * u₂ ^ P.S) *
            ((N₁ : ℤ) ^ (pts j).1.val * (D₁ : ℤ) ^ (P.R - (pts j).1.val) *
              (N₂ : ℤ) ^ (pts j).2.val * (D₂ : ℤ) ^ (P.S - (pts j).2.val)) -
          (γ : ℤ) ^ ((pts j).1.val * c₂ + (pts j).2.val * c₁) := by
        have hr_le : (pts j).1.val ≤ P.R := (pts j).1.isLt.le
        have hs_le : (pts j).2.val ≤ P.S := (pts j).2.isLt.le
        have hu1_split : u₁ ^ P.R = u₁ ^ (pts j).1.val * u₁ ^ (P.R - (pts j).1.val) := by
          rw [← pow_add, Nat.add_sub_cancel' hr_le]
        have hu2_split : u₂ ^ P.S = u₂ ^ (pts j).2.val * u₂ ^ (P.S - (pts j).2.val) := by
          rw [← pow_add, Nat.add_sub_cancel' hs_le]
        have hlhs_eq : (u₁ ^ P.R * u₂ ^ P.S) *
            ((N₁ : ℤ) ^ (pts j).1.val * (D₁ : ℤ) ^ (P.R - (pts j).1.val) *
              (N₂ : ℤ) ^ (pts j).2.val * (D₂ : ℤ) ^ (P.S - (pts j).2.val)) =
            (β₁ ^ (pts j).1.val * β₂ ^ (pts j).2.val) *
              (((D₁ : ℤ) * u₁) ^ (P.R - (pts j).1.val) * ((D₂ : ℤ) * u₂) ^ (P.S - (pts j).2.val)) := by
          rw [hu1_split, hu2_split, hβ₁_eq, hβ₂_eq]; ring
        rw [hlhs_eq]
        have hdu1 : (p : ℤ) ^ M ∣ ((D₁ : ℤ) * u₁) ^ (P.R - (pts j).1.val) - 1 := by
          simpa using pow_dvd_pow_sub_pow_int (k := P.R - (pts j).1.val) hu₁
        have hdu2 : (p : ℤ) ^ M ∣ ((D₂ : ℤ) * u₂) ^ (P.S - (pts j).2.val) - 1 := by
          simpa using pow_dvd_pow_sub_pow_int (k := P.S - (pts j).2.val) hu₂
        have hdu12 : (p : ℤ) ^ M ∣
            ((D₁ : ℤ) * u₁) ^ (P.R - (pts j).1.val) * ((D₂ : ℤ) * u₂) ^ (P.S - (pts j).2.val) - 1 := by
          simpa using pow_dvd_mul_sub_mul_int hdu1 hdu2
        have hβ1_g : (p : ℤ) ^ M ∣ β₁ ^ (pts j).1.val - ((γ : ℤ) ^ c₂) ^ (pts j).1.val :=
          pow_dvd_pow_sub_pow_int (dvd_neg.mp (by simpa [neg_sub] using hγ_β₁))
        have hβ2_g : (p : ℤ) ^ M ∣ β₂ ^ (pts j).2.val - ((γ : ℤ) ^ c₁) ^ (pts j).2.val :=
          pow_dvd_pow_sub_pow_int (dvd_neg.mp (by simpa [neg_sub] using hγ_β₂))
        have hβ12_g : (p : ℤ) ^ M ∣
            β₁ ^ (pts j).1.val * β₂ ^ (pts j).2.val - (γ : ℤ) ^ ((pts j).1.val * c₂ + (pts j).2.val * c₁) := by
          have h := pow_dvd_mul_sub_mul_int hβ1_g hβ2_g
          have hr : ((γ : ℤ) ^ c₂) ^ (pts j).1.val * ((γ : ℤ) ^ c₁) ^ (pts j).2.val =
              (γ : ℤ) ^ ((pts j).1.val * c₂ + (pts j).2.val * c₁) := by
            rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm c₂, mul_comm c₁]
          rwa [hr] at h
        have htot := pow_dvd_mul_sub_mul_int hβ12_g hdu12
        simpa [mul_one] using htot
      have hpow_l := pow_dvd_pow_sub_pow_int (k := kl.2.val) hbase_cong
      rw [mul_pow, ← pow_mul] at hpow_l
      have hrew : (u₁ ^ P.R * u₂ ^ P.S) ^ kl.2.val *
            (((((pts j).1.val * c₂ + (pts j).2.val * c₁ : ℕ) : ℤ) ^ kl.1.val) *
              ((N₁ : ℤ) ^ (pts j).1.val * (D₁ : ℤ) ^ (P.R - (pts j).1.val) *
                (N₂ : ℤ) ^ (pts j).2.val * (D₂ : ℤ) ^ (P.S - (pts j).2.val)) ^ kl.2.val) -
          ((((pts j).1.val * c₂ + (pts j).2.val * c₁ : ℕ) : ℤ) ^ kl.1.val) *
            ((γ : ℤ) ^ kl.2.val) ^ ((pts j).1.val * c₂ + (pts j).2.val * c₁) =
          ((((pts j).1.val * c₂ + (pts j).2.val * c₁ : ℕ) : ℤ) ^ kl.1.val) *
            ((u₁ ^ P.R * u₂ ^ P.S) ^ kl.2.val *
              ((N₁ : ℤ) ^ (pts j).1.val * (D₁ : ℤ) ^ (P.R - (pts j).1.val) *
                (N₂ : ℤ) ^ (pts j).2.val * (D₂ : ℤ) ^ (P.S - (pts j).2.val)) ^ kl.2.val -
             (γ : ℤ) ^ (((pts j).1.val * c₂ + (pts j).2.val * c₁) * kl.2.val)) := by
        rw [← pow_mul, mul_comm kl.2.val]; ring
      rw [hrew]
      exact dvd_mul_of_dvd_right hpow_l _
    -- 말러 행렬식 정리 적용 ⇒ p^E ∣ A'.det!
    have hcard_eq : Fintype.card (Fin P.K × Fin P.L) = P.K * P.L := by simp
    have hsum_deg : ∑ kl : Fin P.K × Fin P.L, kl.1.val = (P.K * (P.K - 1) / 2) * P.L := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun x => x) P.K, Finset.sum_range_id P.K, mul_comm]
    have hcard_le : Fintype.card (Fin P.K × Fin P.L) ≤ M := by rw [hcard_eq]; exact hge
    have hdvd_A' := mahler_1d_det_dvd p M hcard_le
      (fun j => (pts j).1.val * c₂ + (pts j).2.val * c₁)
      (fun kl => kl.1.val) (fun kl => d kl.2) A' hA'_cong
    rw [hcard_eq, hsum_deg] at hdvd_A'
    -- A'.det = (∏ Urow) * A.det 이고 gcd(p, ∏ Urow) = 1 이므로 p^E ∣ A.det!
    have hp_nd_u1 : ¬ (p : ℤ) ∣ u₁ := by
      intro hdiv
      have h1 : (p : ℤ) ∣ (D₁ : ℤ) * u₁ - 1 := hp_dvd_pM.trans hu₁
      have h2 : (p : ℤ) ∣ (D₁ : ℤ) * u₁ := dvd_mul_of_dvd_right hdiv _
      have h3 : (p : ℤ) ∣ (1 : ℤ) := by
        have := dvd_sub h2 h1; simpa using this
      have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp h3
      exact hp.not_dvd_one hp1
    have hp_nd_u2 : ¬ (p : ℤ) ∣ u₂ := by
      intro hdiv
      have h1 : (p : ℤ) ∣ (D₂ : ℤ) * u₂ - 1 := hp_dvd_pM.trans hu₂
      have h2 : (p : ℤ) ∣ (D₂ : ℤ) * u₂ := dvd_mul_of_dvd_right hdiv _
      have h3 : (p : ℤ) ∣ (1 : ℤ) := by
        have := dvd_sub h2 h1; simpa using this
      have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp h3
      exact hp.not_dvd_one hp1
    have hp_prime_z : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hcop_prod : IsCoprime ((p : ℤ) ^ ((P.K * P.L) * (P.K * P.L - 1) / 2 - (P.K * (P.K - 1) / 2) * P.L))
        (∏ kl : Fin P.K × Fin P.L, Urow kl) := by
      apply IsCoprime.pow_left
      apply IsCoprime.prod_right
      intro kl _
      dsimp [Urow]
      apply IsCoprime.pow_right
      exact IsCoprime.mul_right
        ((hp_prime_z.coprime_iff_not_dvd.mpr hp_nd_u1).pow_right)
        ((hp_prime_z.coprime_iff_not_dvd.mpr hp_nd_u2).pow_right)
    have hA'_det : A'.det = (∏ kl : Fin P.K × Fin P.L, Urow kl) * A.det := by
      dsimp [A']; rw [Matrix.det_mul, Matrix.det_diagonal]
    rw [hA'_det] at hdvd_A'
    have hdvd_A : (p : ℤ) ^ ((P.K * P.L) * (P.K * P.L - 1) / 2 - (P.K * (P.K - 1) / 2) * P.L) ∣ A.det :=
      hcop_prod.dvd_of_dvd_mul_left hdvd_A'
    -- 4) 라이프니츠 상계와 P.hdet_gap 으로 모순!
    set M₁ : ℕ := max N₁ D₁
    set M₂ : ℕ := max N₂ D₂
    have hM₁_pos : 1 ≤ M₁ := le_trans hN₁_pos (le_max_left _ _)
    have hM₂_pos : 1 ≤ M₂ := le_trans hN₂_pos (le_max_left _ _)
    set E : ℕ := (P.K * P.L) * (P.K * P.L - 1) / 2 - (P.K * (P.K - 1) / 2) * P.L
    have hdvd_abs : (p : ℤ) ^ E ∣ |A.det| := by
      rcases le_or_gt 0 A.det with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd_A
    have hlb_real : ((p : ℝ) ^ E) ≤ (|A.det| : ℝ) := by
      exact_mod_cast Int.le_of_dvd (abs_pos.mpr hdet_ne) hdvd_abs
    set C1 : ℤ := (((P.R + P.S) * B + 1 : ℕ) : ℤ)
    set C2 : ℤ := ((M₁ ^ P.R * M₂ ^ P.S : ℕ) : ℤ)
    let Brow : Fin P.K × Fin P.L → ℤ := fun kl => C1 ^ kl.1.val * C2 ^ kl.2.val
    have hB_row : ∀ kl j : Fin P.K × Fin P.L, |A kl j| ≤ Brow kl := by
      intro kl j
      dsimp [A, Brow, C1, C2]
      have hnn : 0 ≤ ((((pts j).1.val : ℤ) * (c₂ : ℤ) + ((pts j).2.val : ℤ) * (c₁ : ℤ)) ^ kl.1.val) *
          (((N₁ : ℤ) ^ (pts j).1.val * (D₁ : ℤ) ^ (P.R - (pts j).1.val) *
            (N₂ : ℤ) ^ (pts j).2.val * (D₂ : ℤ) ^ (P.S - (pts j).2.val)) ^ kl.2.val) := by positivity
      rw [abs_of_nonneg hnn]
      have h1 : ((pts j).1.val : ℤ) * (c₂ : ℤ) + ((pts j).2.val : ℤ) * (c₁ : ℤ) ≤ (((P.R + P.S) * B + 1 : ℕ) : ℤ) := by
        exact_mod_cast (show (pts j).1.val * c₂ + (pts j).2.val * c₁ ≤ (P.R + P.S) * B + 1 by
          have hr := (pts j).1.isLt.le
          have hs := (pts j).2.isLt.le
          nlinarith only [hr, hs, hc₁_le, hc₂_le])
      have h2 : (N₁ : ℤ) ^ (pts j).1.val * (D₁ : ℤ) ^ (P.R - (pts j).1.val) *
          (N₂ : ℤ) ^ (pts j).2.val * (D₂ : ℤ) ^ (P.S - (pts j).2.val) ≤ ((M₁ ^ P.R * M₂ ^ P.S : ℕ) : ℤ) := by
        have hr_le : (pts j).1.val ≤ P.R := (pts j).1.isLt.le
        have hs_le : (pts j).2.val ≤ P.S := (pts j).2.isLt.le
        have ha1 : (N₁ : ℤ) ^ (pts j).1.val ≤ (M₁ : ℤ) ^ (pts j).1.val :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast le_max_left N₁ D₁) _
        have ha2 : (D₁ : ℤ) ^ (P.R - (pts j).1.val) ≤ (M₁ : ℤ) ^ (P.R - (pts j).1.val) :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast le_max_right N₁ D₁) _
        have hb1 : (N₂ : ℤ) ^ (pts j).2.val ≤ (M₂ : ℤ) ^ (pts j).2.val :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast le_max_left N₂ D₂) _
        have hb2 : (D₂ : ℤ) ^ (P.S - (pts j).2.val) ≤ (M₂ : ℤ) ^ (P.S - (pts j).2.val) :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast le_max_right N₂ D₂) _
        have h1_prod : (N₁ : ℤ) ^ (pts j).1.val * (D₁ : ℤ) ^ (P.R - (pts j).1.val) ≤ (M₁ : ℤ) ^ P.R := by
          calc _ ≤ (M₁ : ℤ) ^ (pts j).1.val * (M₁ : ℤ) ^ (P.R - (pts j).1.val) :=
                mul_le_mul ha1 ha2 (by positivity) (by positivity)
            _ = (M₁ : ℤ) ^ P.R := by rw [← pow_add, Nat.add_sub_cancel' hr_le]
        have h2_prod : (N₂ : ℤ) ^ (pts j).2.val * (D₂ : ℤ) ^ (P.S - (pts j).2.val) ≤ (M₂ : ℤ) ^ P.S := by
          calc _ ≤ (M₂ : ℤ) ^ (pts j).2.val * (M₂ : ℤ) ^ (P.S - (pts j).2.val) :=
                mul_le_mul hb1 hb2 (by positivity) (by positivity)
            _ = (M₂ : ℤ) ^ P.S := by rw [← pow_add, Nat.add_sub_cancel' hs_le]
        push_cast
        calc _ = ((N₁ : ℤ) ^ (pts j).1.val * (D₁ : ℤ) ^ (P.R - (pts j).1.val)) *
                 ((N₂ : ℤ) ^ (pts j).2.val * (D₂ : ℤ) ^ (P.S - (pts j).2.val)) := by ring
          _ ≤ (M₁ : ℤ) ^ P.R * (M₂ : ℤ) ^ P.S := mul_le_mul h1_prod h2_prod (by positivity) (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _)
        (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity)
    have hub_int := abs_det_le_factorial_mul_prod A Brow hB_row
    rw [hcard_eq] at hub_int
    have hprod_Brow : ∏ kl : Fin P.K × Fin P.L, Brow kl =
        C1 ^ (P.K * (P.K - 1) / 2 * P.L) * C2 ^ (P.K * (P.L * (P.L - 1) / 2)) := by
      dsimp [Brow]
      rw [Finset.prod_mul_distrib, Fintype.prod_prod_type, Fintype.prod_prod_type]
      have h1 : ∏ k : Fin P.K, ∏ _l : Fin P.L, C1 ^ k.val = C1 ^ (P.K * (P.K - 1) / 2 * P.L) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [Finset.prod_pow, Finset.prod_pow_eq_pow_sum, ← pow_mul]
        congr 1; rw [Fin.sum_univ_eq_sum_range (fun x => x) P.K, Finset.sum_range_id P.K]
      have h2 : ∏ _k : Fin P.K, ∏ l : Fin P.L, C2 ^ l.val = C2 ^ (P.K * (P.L * (P.L - 1) / 2)) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
        congr 1; rw [Fin.sum_univ_eq_sum_range (fun x => x) P.L, Finset.sum_range_id P.L, mul_comm]
      rw [h1, h2]
    rw [hprod_Brow] at hub_int
    have hM₁_pos_r : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁_pos
    have hM₂_pos_r : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast hM₂_pos
    have hub_real : (|A.det| : ℝ) ≤
        (((P.K * P.L).factorial : ℕ) : ℝ) *
          ((((P.R + P.S) * B + 1 : ℕ) : ℝ) ^ (P.K * (P.K - 1) / 2 * P.L)) *
          (((M₁ : ℝ) ^ P.R * (M₂ : ℝ) ^ P.S) ^ (P.K * (P.L * (P.L - 1) / 2))) := by
      have h := (Int.cast_le (R := ℝ)).mpr hub_int
      simp only [C1, C2, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow] at h
      simpa [mul_assoc] using h
    have hpE_pos : (0 : ℝ) < (p : ℝ) ^ E := pow_pos (by exact_mod_cast hp.pos) E
    have hlog_le := Real.log_le_log hpE_pos (le_trans hlb_real hub_real)
    have hfac_pos : (0 : ℝ) < (((P.K * P.L).factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hC1_pos : (0 : ℝ) < (((P.R + P.S) * B + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    have hC2_pos : (0 : ℝ) < (M₁ : ℝ) ^ P.R * (M₂ : ℝ) ^ P.S := mul_pos (pow_pos hM₁_pos_r _) (pow_pos hM₂_pos_r _)
    rw [Real.log_pow,
        Real.log_mul (mul_pos hfac_pos (pow_pos hC1_pos _)).ne' (pow_pos hC2_pos _).ne',
        Real.log_mul hfac_pos.ne' (pow_pos hC1_pos _).ne',
        Real.log_pow, Real.log_pow,
        Real.log_mul (pow_pos hM₁_pos_r _).ne' (pow_pos hM₂_pos_r _).ne',
        Real.log_pow, Real.log_pow] at hlog_le
    have h1 : (P.R : ℝ) * Real.log (M₁ : ℝ) + (P.S : ℝ) * Real.log (M₂ : ℝ) ≤ (P.R : ℝ) * H₁ + (P.S : ℝ) * H₂ :=
      add_le_add (mul_le_mul_of_nonneg_left hmax1_le (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hmax2_le (Nat.cast_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (P.K * (P.L * (P.L - 1) / 2)))
    have hgap := P.hdet_gap
    linarith only [hlog_le, h2, hgap]

/-- **정리 23.2 (유리수 단위 밑 `p`-진 2-로그 핵심 정리)**:
홀수 소수 `p`와 `N₁/D₁ > 1`, `N₂/D₂ > 0` (`p ∤ Nᵢ Dᵢ`, `p ∣ Nᵢ - Dᵢ`),
서로소 지수 `c₁, c₂ ≥ 1` (`p ∤ c₂`, `c₁, c₂ ≤ B`)에 대해
`p^M ∣ N₁^c₁ D₂^c₂ - D₁^c₁ N₂^c₂` (비영) 이면
`M < P.K * P.L` (단, `Hᵢ = max(log Nᵢ, log Dᵢ, log p)`!) -/
theorem reduced_padic_two_log_coprime {p N₁ D₁ N₂ D₂ c₁ c₂ B M : ℕ}
    (hp : p.Prime) (hp_odd : p ≠ 2)
    (hN₁_pos : 0 < N₁) (hD₁_pos : 0 < D₁) (hN₂_pos : 0 < N₂) (hD₂_pos : 0 < D₂)
    (hnd_N₁ : ¬ p ∣ N₁) (hnd_D₁ : ¬ p ∣ D₁) (hnd_N₂ : ¬ p ∣ N₂) (hnd_D₂ : ¬ p ∣ D₂)
    (hcong₁ : (p : ℤ) ∣ (N₁ : ℤ) - (D₁ : ℤ))
    (hcong₂ : (p : ℤ) ∣ (N₂ : ℤ) - (D₂ : ℤ))
    (hgt₁ : D₁ < N₁)
    (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂) (hcop : c₁.Coprime c₂) (hnd_c₂ : ¬ p ∣ c₂)
    (hc₁_le : c₁ ≤ B) (hc₂_le : c₂ ≤ B)
    (hne : N₁ ^ c₁ * D₂ ^ c₂ ≠ D₁ ^ c₁ * N₂ ^ c₂)
    (hcong : (p : ℤ) ^ M ∣ (N₁ : ℤ) ^ c₁ * (D₂ : ℤ) ^ c₂ - (D₁ : ℤ) ^ c₁ * (N₂ : ℤ) ^ c₂) :
    M < (mkReducedTwoLogParams (H₁ := max (max (Real.log (N₁ : ℝ)) (Real.log (D₁ : ℝ))) (Real.log (p : ℝ)))
          (H₂ := max (max (Real.log (N₂ : ℝ)) (Real.log (D₂ : ℝ))) (Real.log (p : ℝ)))
          hp (by omega : 1 ≤ B) (le_max_right _ _) (le_max_right _ _)).K *
        (mkReducedTwoLogParams (H₁ := max (max (Real.log (N₁ : ℝ)) (Real.log (D₁ : ℝ))) (Real.log (p : ℝ)))
          (H₂ := max (max (Real.log (N₂ : ℝ)) (Real.log (D₂ : ℝ))) (Real.log (p : ℝ)))
          hp (by omega : 1 ≤ B) (le_max_right _ _) (le_max_right _ _)).L :=
  reduced_padic_two_log_coprime_of_params hp hp_odd hN₁_pos hD₁_pos hN₂_pos hD₂_pos
    hnd_N₁ hnd_D₁ hnd_N₂ hnd_D₂ hcong₁ hcong₂ hgt₁ hc₁_pos hc₂_pos hcop hnd_c₂
    hc₁_le hc₂_le hne hcong
    (mkReducedTwoLogParams hp (by omega : 1 ≤ B) (le_max_right _ _) (le_max_right _ _))

/-! ## 4. 선형 `p¹` 무조건부 `p`-진 2-로그 정리 (`reduced_padic_two_log_bound_diff` / `_sum`) -/

/-- 보조정리: 홀수 소수 `p`에 대해 `p ∣ a - b`, `p ∤ a`, `a ≠ b`, `p^m ∣ a^d - b^d`이면
`m * log p ≤ log(max a b) + log d + log p` (LTE!). -/
private lemma odd_lte_log_bound {p a b d m : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hnd_a : ¬ p ∣ a) (hd_pos : 0 < d)
    (hcong1 : (p : ℤ) ∣ (a : ℤ) - (b : ℤ)) (hne : a ≠ b)
    (hcong : (p : ℤ) ^ m ∣ (a : ℤ) ^ d - (b : ℤ) ^ d) :
    (m : ℝ) * Real.log (p : ℝ) ≤
      Real.log ((max a b : ℕ) : ℝ) + Real.log (d : ℝ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  -- |a^d - b^d| = max^d - min^d
  have hsymm : ∀ x y : ℕ, 0 < x → 0 < y → ¬ p ∣ x → y < x →
      (p : ℤ) ∣ (x : ℤ) - (y : ℤ) → (p : ℤ) ^ m ∣ (x : ℤ) ^ d - (y : ℤ) ^ d →
      (m : ℝ) * Real.log (p : ℝ) ≤ Real.log (x : ℝ) + Real.log (d : ℝ) := by
    intro x y hx hy hndx hyx h1 hdvd
    have hndy : ¬ p ∣ y := by
      intro hpy
      have hpx : (p : ℤ) ∣ (x : ℤ) := by
        have := dvd_add h1 (Int.natCast_dvd_natCast.mpr hpy); simpa using this
      exact hndx (Int.natCast_dvd_natCast.mp hpx)
    have hsub1 : p ∣ x - y := by
      have : (p : ℤ) ∣ ((x - y : ℕ) : ℤ) := by rw [Nat.cast_sub hyx.le]; exact h1
      exact Int.natCast_dvd_natCast.mp this
    have hpow_sub : p ^ m ∣ x ^ d - y ^ d := by
      have hle : y ^ d ≤ x ^ d := Nat.pow_le_pow_left hyx.le d
      have : (p : ℤ) ^ m ∣ ((x ^ d - y ^ d : ℕ) : ℤ) := by
        rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]; exact hdvd
      exact Int.natCast_dvd_natCast.mp (by simpa using this)
    have hpow_pos : 0 < x ^ d - y ^ d := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hyx hd_pos.ne')
    have hfac_m : m ≤ (x ^ d - y ^ d).factorization p :=
      (hp.pow_dvd_iff_le_factorization hpow_pos.ne').mp hpow_sub
    have hodd : Odd p := hp.odd_of_ne_two hp_odd
    have hlte := Nat.multiplicity_pow_sub_pow hodd hyx hsub1 hndx hd_pos.ne'
    have hfac_eq : (x ^ d - y ^ d).factorization p =
        (x - y).factorization p + d.factorization p := by
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      omega
    have hle_sum : m ≤ (x - y).factorization p + d.factorization p := by
      omega
    have hpxy : p ^ ((x - y).factorization p) ≤ x :=
      le_trans (Nat.le_of_dvd (Nat.sub_pos_of_lt hyx) (Nat.ordProj_dvd (x - y) p)) (Nat.sub_le x y)
    have hpd : p ^ (d.factorization p) ≤ d :=
      Nat.le_of_dvd hd_pos (Nat.ordProj_dvd d p)
    have hpm : p ^ m ≤ x * d := by
      calc p ^ m ≤ p ^ ((x - y).factorization p + d.factorization p) :=
            Nat.pow_le_pow_right hp.pos hle_sum
        _ = p ^ ((x - y).factorization p) * p ^ (d.factorization p) := pow_add _ _ _
        _ ≤ x * d := Nat.mul_le_mul hpxy hpd
    have hreal : ((p : ℝ) ^ m) ≤ (x : ℝ) * (d : ℝ) := by exact_mod_cast hpm
    have hlog := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) m) hreal
    rw [Real.log_pow, Real.log_mul (by exact_mod_cast hx.ne') (by exact_mod_cast hd_pos.ne')] at hlog
    exact hlog
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [max_eq_right hlt.le]
    have hnd_b : ¬ p ∣ b := by
      intro hpb
      have hpa : (p : ℤ) ∣ (a : ℤ) := by
        have := dvd_add hcong1 (Int.natCast_dvd_natCast.mpr hpb); simpa using this
      exact hnd_a (Int.natCast_dvd_natCast.mp hpa)
    exact hsymm b a hb_pos ha_pos hnd_b hlt (by simpa [neg_sub] using dvd_neg.mpr hcong1)
      (by simpa [neg_sub] using dvd_neg.mpr hcong)
  · rw [max_eq_left hgt.le]
    exact hsymm a b ha_pos hb_pos hnd_a hgt hcong1 hcong

/-- 보조정리: 홀수 소수 `p`에 대해 `p ∣ a - b`, `p ∤ a`, `a ≠ b`, `p^m ∣ a^d - b^d`이면
`m - d.factorization p ≤ (a - b).factorization p` (공약수 `d`를 빼내는 LTE 정리!). -/
private lemma odd_lte_sub_gcd {p a b d m : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hnd_a : ¬ p ∣ a) (hd_pos : 0 < d)
    (hcong1 : (p : ℤ) ∣ (a : ℤ) - (b : ℤ)) (hne : a ≠ b)
    (hcong : (p : ℤ) ^ m ∣ (a : ℤ) ^ d - (b : ℤ) ^ d) :
    (p : ℤ) ^ (m - d.factorization p) ∣ (a : ℤ) - (b : ℤ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hsymm : ∀ x y : ℕ, ¬ p ∣ x → y < x →
      (p : ℤ) ∣ (x : ℤ) - (y : ℤ) → (p : ℤ) ^ m ∣ (x : ℤ) ^ d - (y : ℤ) ^ d →
      (p : ℤ) ^ (m - d.factorization p) ∣ (x : ℤ) - (y : ℤ) := by
    intro x y hndx hyx h1 hdvd
    have hsub1 : p ∣ x - y := by
      have : (p : ℤ) ∣ ((x - y : ℕ) : ℤ) := by rw [Nat.cast_sub hyx.le]; exact h1
      exact Int.natCast_dvd_natCast.mp this
    have hpow_sub : p ^ m ∣ x ^ d - y ^ d := by
      have hle : y ^ d ≤ x ^ d := Nat.pow_le_pow_left hyx.le d
      have : (p : ℤ) ^ m ∣ ((x ^ d - y ^ d : ℕ) : ℤ) := by
        rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]; exact hdvd
      exact Int.natCast_dvd_natCast.mp (by simpa using this)
    have hpow_pos : 0 < x ^ d - y ^ d := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hyx hd_pos.ne')
    have hfac_m : m ≤ (x ^ d - y ^ d).factorization p :=
      (hp.pow_dvd_iff_le_factorization hpow_pos.ne').mp hpow_sub
    have hodd : Odd p := hp.odd_of_ne_two hp_odd
    have hlte := Nat.multiplicity_pow_sub_pow hodd hyx hsub1 hndx hd_pos.ne'
    have hfac_eq : (x ^ d - y ^ d).factorization p =
        (x - y).factorization p + d.factorization p := by
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      omega
    have hle : m - d.factorization p ≤ (x - y).factorization p := by omega
    have hdvd_nat : p ^ (m - d.factorization p) ∣ x - y :=
      (Nat.pow_dvd_pow p hle).trans (Nat.ordProj_dvd (x - y) p)
    have hcast : ((p ^ (m - d.factorization p) : ℕ) : ℤ) ∣ ((x - y : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hdvd_nat
    rw [Nat.cast_pow, Nat.cast_sub hyx.le] at hcast
    exact hcast
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnd_b : ¬ p ∣ b := by
      intro hpb
      have hpa : (p : ℤ) ∣ (a : ℤ) := by
        have := dvd_add hcong1 (Int.natCast_dvd_natCast.mpr hpb); simpa using this
      exact hnd_a (Int.natCast_dvd_natCast.mp hpa)
    have h := hsymm b a hnd_b hlt (by simpa [neg_sub] using dvd_neg.mpr hcong1)
      (by simpa [neg_sub] using dvd_neg.mpr hcong)
    simpa [neg_sub] using dvd_neg.mpr h
  · exact hsymm a b hnd_a hgt hcong1 hcong

set_option maxHeartbeats 800000 in
/-- **정리 23.3 (선형 `p¹` 무조건부 `p`-진 2-로그 정리 — `q₁^b₁ ± q₂^b₂` 통합형)**:
모든 소수 `p` (홀수 및 `p = 2` 포함!), 서로소 `q₁, q₂ ≥ 2` (`p ∤ q₁, p ∤ q₂`),
`1 ≤ b₁, b₂ ≤ B`에 대해 `p^m ∣ q₁^(2*b₁) - q₂^(2*b₂)` (즉 `p^m ∣ q₁^b₁ - q₂^b₂` 또는 `p^m ∣ q₁^b₁ + q₂^b₂`!)
이면:
  `m · log p ≤ 3·10⁸ · p · (log q₁) · (log q₂) · (log(B + 2) + log p + log(log q₁ + 2) + log(log q₂ + 2) + 6)³`!

Module 20의 `p²`를 **최적 차수 `p¹`**으로 절반 축소한 무조건부 정리이다! -/
theorem reduced_padic_two_log_bound_sq {p q₁ q₂ b₁ b₂ B m : ℕ}
    (hp : p.Prime) (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hcop_q : q₁.Coprime q₂)
    (hnd₁ : ¬ p ∣ q₁) (hnd₂ : ¬ p ∣ q₂)
    (hb₁_pos : 0 < b₁) (hb₂_pos : 0 < b₂) (hb₁_le : b₁ ≤ B) (hb₂_le : b₂ ≤ B)
    (hcong : (p : ℤ) ^ m ∣ (q₁ : ℤ) ^ (2 * b₁) - (q₂ : ℤ) ^ (2 * b₂)) :
    (m : ℝ) * Real.log (p : ℝ) ≤
      (300000000 : ℝ) * (p : ℝ) * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) *
        (Real.log ((B : ℝ) + 2) + Real.log (p : ℝ) +
          Real.log (Real.log (q₁ : ℝ) + 2) + Real.log (Real.log (q₂ : ℝ) + 2) + 6) ^ 3 := by
  set L₁ : ℝ := Real.log (q₁ : ℝ)
  set L₂ : ℝ := Real.log (q₂ : ℝ)
  set lp : ℝ := Real.log (p : ℝ)
  set Y : ℝ := Real.log ((B : ℝ) + 2) + lp + Real.log (L₁ + 2) + Real.log (L₂ + 2) + 6
  have hL₁_gt : (1 / 2 : ℝ) < L₁ :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2)
      (Real.log_le_log (by norm_num) (by exact_mod_cast hq₁))
  have hL₂_gt : (1 / 2 : ℝ) < L₂ :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2)
      (Real.log_le_log (by norm_num) (by exact_mod_cast hq₂))
  have hlp_gt : (1 / 2 : ℝ) < lp :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2)
      (Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le))
  have hL₁_pos : 0 < L₁ := by linarith only [hL₁_gt]
  have hL₂_pos : 0 < L₂ := by linarith only [hL₂_gt]
  have hlp_pos : 0 < lp := by linarith only [hlp_gt]
  have hB1 : 1 ≤ B := by omega
  have hY_ge6 : 6 ≤ Y := by
    have h1 : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
    have h2 : 0 ≤ Real.log (L₁ + 2) := Real.log_nonneg (by linarith only [hL₁_pos])
    have h3 : 0 ≤ Real.log (L₂ + 2) := Real.log_nonneg (by linarith only [hL₂_pos])
    dsimp [Y]; linarith only [h1, hlp_pos, h2, h3]
  have hY_pos : 0 < Y := by linarith only [hY_ge6]
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  -- m = 0 은 자명!
  by_cases hm0 : m = 0
  · subst hm0; simp only [Nat.cast_zero, zero_mul]; positivity
  have hm_pos : 0 < m := by omega
  -- p = 2 인 경우: Module 20의 padic_two_log_bound_diff 를 바로 적용 (2^2 = 2 * p)!
  by_cases hp2 : p = 2
  · subst hp2
    have hne : q₁ ^ (2 * b₁) ≠ q₂ ^ (2 * b₂) := by
      intro heq
      have hcop_pow : (q₁ ^ (2 * b₁)).Coprime (q₂ ^ (2 * b₂)) := hcop_q.pow _ _
      rw [heq] at hcop_pow
      have h1 : q₂ ^ (2 * b₂) = 1 := by simpa [Nat.Coprime] using hcop_pow
      have h2 : 2 ≤ q₂ ^ (2 * b₂) := le_trans hq₂ (Nat.le_self_pow (by omega) q₂)
      omega
    have hbound := padic_two_log_bound_diff hp hq₁ hq₂ hcop_q hnd₁ hnd₂
      (by omega : 0 < 2 * b₁) (by omega : 0 < 2 * b₂) (by omega : 2 * b₁ ≤ 2 * B)
      (by omega : 2 * b₂ ≤ 2 * B) hcong
    -- twoLogBoundExpr 2 q₁ q₂ (2*B) * log 2 ≤ 300000000 * 2 * L₁ * L₂ * Y^3!
    unfold twoLogBoundExpr at hbound
    set S_in : ℝ := Real.log (((2 * B : ℕ) : ℝ) + 2) +
      Real.log (((2 : ℕ) : ℝ) * L₁ + 2) +
      Real.log (((2 : ℕ) : ℝ) * L₂ + 2) + 5
    have hbound_lp : (m : ℝ) * lp ≤ (1200010 : ℝ) *
        (((2 : ℕ) : ℝ) ^ 2 * L₁ * L₂ / lp) * S_in ^ 3 := by
      have hmul : (m : ℝ) * lp ≤ (1200010 : ℝ) *
          (((2 : ℕ) : ℝ) ^ 2 * L₁ * L₂ / lp ^ 2) * S_in ^ 3 * lp :=
        mul_le_mul_of_nonneg_right hbound hlp_pos.le
      have hrew : (1200010 : ℝ) * (((2 : ℕ) : ℝ) ^ 2 * L₁ * L₂ / lp ^ 2) * S_in ^ 3 * lp =
          (1200010 : ℝ) * (((2 : ℕ) : ℝ) ^ 2 * L₁ * L₂ / lp) * S_in ^ 3 := by
        field_simp [hlp_pos.ne']
      linarith only [hmul, hrew]
    have hnn_Sin : 0 ≤ S_in := by
      have h1 : 0 ≤ Real.log (((2 * B : ℕ) : ℝ) + 2) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (2 * B)])
      have h2 : 0 ≤ Real.log (((2 : ℕ) : ℝ) * L₁ + 2) :=
        Real.log_nonneg (by push_cast; linarith only [hL₁_pos])
      have h3 : 0 ≤ Real.log (((2 : ℕ) : ℝ) * L₂ + 2) :=
        Real.log_nonneg (by push_cast; linarith only [hL₂_pos])
      dsimp only [S_in]; linarith only [h1, h2, h3]
    have hinner : S_in ≤ 2 * Y := by
      have h1 : Real.log (((2 * B : ℕ) : ℝ) + 2) ≤ Real.log ((B : ℝ) + 2) + 1 := by
        have hle : ((2 * B : ℕ) : ℝ) + 2 ≤ 2 * ((B : ℝ) + 2) := by push_cast; linarith
        have hl := Real.log_le_log (by positivity) hle
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith [Nat.cast_nonneg (α := ℝ) B])] at hl
        linarith only [hl, Real.log_two_lt_d9]
      have h2 : Real.log (((2 : ℕ) : ℝ) * L₁ + 2) ≤ Real.log (L₁ + 2) + 1 := by
        have hle : ((2 : ℕ) : ℝ) * L₁ + 2 ≤ 2 * (L₁ + 2) := by push_cast; linarith
        have hl := Real.log_le_log (by positivity) hle
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith only [hL₁_pos])] at hl
        linarith only [hl, Real.log_two_lt_d9]
      have h3 : Real.log (((2 : ℕ) : ℝ) * L₂ + 2) ≤ Real.log (L₂ + 2) + 1 := by
        have hle : ((2 : ℕ) : ℝ) * L₂ + 2 ≤ 2 * (L₂ + 2) := by push_cast; linarith
        have hl := Real.log_le_log (by positivity) hle
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith only [hL₂_pos])] at hl
        linarith only [hl, Real.log_two_lt_d9]
      have hB_nn : 0 ≤ Real.log ((B : ℝ) + 2) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
      have hL1_nn : 0 ≤ Real.log (L₁ + 2) := Real.log_nonneg (by linarith only [hL₁_pos])
      have hL2_nn : 0 ≤ Real.log (L₂ + 2) := Real.log_nonneg (by linarith only [hL₂_pos])
      dsimp only [S_in, Y]
      linarith only [h1, h2, h3, hB_nn, hL1_nn, hL2_nn, hlp_pos]
    have hcube : S_in ^ 3 ≤ 8 * Y ^ 3 := by
      calc S_in ^ 3 ≤ (2 * Y) ^ 3 := pow_le_pow_left₀ hnn_Sin hinner 3
        _ = 8 * Y ^ 3 := by ring
    have hdiv_le : ((2 : ℕ) : ℝ) ^ 2 * L₁ * L₂ / lp ≤ 4 * ((2 : ℕ) : ℝ) * L₁ * L₂ := by
      rw [div_le_iff₀ hlp_pos]
      have h2lp : (1 : ℝ) ≤ 2 * lp := by linarith only [hlp_gt]
      have := mul_le_mul_of_nonneg_left h2lp (by positivity : 0 ≤ ((2 : ℕ) : ℝ) ^ 2 * L₁ * L₂)
      push_cast at this ⊢; linarith only [this]
    have hmul := mul_le_mul hdiv_le hcube (pow_nonneg hnn_Sin 3) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 1200010)
    have hconst_pos : 0 ≤ ((2 : ℕ) : ℝ) * L₁ * L₂ * Y ^ 3 := by positivity
    have h1_eq : (1200010 : ℝ) * (4 * ((2 : ℕ) : ℝ) * L₁ * L₂ * (8 * Y ^ 3)) =
        38400320 * (((2 : ℕ) : ℝ) * L₁ * L₂ * Y ^ 3) := by ring
    have hstep_le : (1200010 : ℝ) * (((2 : ℕ) : ℝ) ^ 2 * L₁ * L₂ / lp) * S_in ^ 3 ≤
        38400320 * (((2 : ℕ) : ℝ) * L₁ * L₂ * Y ^ 3) := by
      have hassoc : (1200010 : ℝ) * (((2 : ℕ) : ℝ) ^ 2 * L₁ * L₂ / lp) * S_in ^ 3 =
          (1200010 : ℝ) * ((((2 : ℕ) : ℝ) ^ 2 * L₁ * L₂ / lp) * S_in ^ 3) := by ring
      linarith only [hassoc, h1, h1_eq]
    calc (m : ℝ) * lp
        ≤ (1200010 : ℝ) * (((2 : ℕ) : ℝ) ^ 2 * L₁ * L₂ / lp) * S_in ^ 3 := hbound_lp
      _ ≤ 38400320 * (((2 : ℕ) : ℝ) * L₁ * L₂ * Y ^ 3) := hstep_le
      _ ≤ 300000000 * (((2 : ℕ) : ℝ) * L₁ * L₂ * Y ^ 3) :=
          mul_le_mul_of_nonneg_right (by norm_num) hconst_pos
      _ = 300000000 * ((2 : ℕ) : ℝ) * L₁ * L₂ * Y ^ 3 := by ring
  -- 이제 p 는 홀수 소수 (p ≠ 2)!
  -- 1) 커널 격자 Λ_p 의 기저 {(a, -b), (0, o₂)} (a * o₂ ≤ p - 1) 추출
  rcases exists_mod_p_kernel_lattice hp hnd₁ hnd₂ with
    ⟨a, o₂, b_lat, ha_pos, ho₂_pos, hb_lat_lt, hgao_le, ho2_pow, hab_pow, hker_iff⟩
  -- 2) 2D 원샷 가중 격자 환원으로 환원 기저 v₁ = (u₁, w₁), v₂ = (u₂, w₂) 추출!
  rcases exists_reduced_basis_2d (b := (b_lat : ℤ)) ha_pos ho₂_pos hL₁_pos hL₂_pos with
    ⟨x₁, y₁, x₂, y₂, hdet_xy, hW_prod⟩
  set u₁ : ℤ := x₁ * (a : ℤ)
  set w₁ : ℤ := -x₁ * (b_lat : ℤ) + y₁ * (o₂ : ℤ)
  set u₂ : ℤ := x₂ * (a : ℤ)
  set w₂ : ℤ := -x₂ * (b_lat : ℤ) + y₂ * (o₂ : ℤ)
  set W₁ : ℝ := |(u₁ : ℝ)| * L₁ + |(w₁ : ℝ)| * L₂
  set W₂ : ℝ := |(u₂ : ℝ)| * L₁ + |(w₂ : ℝ)| * L₂
  have hW_prod_p : W₁ * W₂ ≤ 3 * (p : ℝ) * L₁ * L₂ := by
    have h1 : ((a * o₂ : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : a * o₂ ≤ p)
    have h2 : 3 * ((a * o₂ : ℕ) : ℝ) * L₁ * L₂ ≤ 3 * (p : ℝ) * L₁ * L₂ := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 3 * L₁ * L₂)
      linarith only [this]
    exact le_trans hW_prod h2
  -- (2*b₁, -2*b₂) ∈ Λ_p 이므로 (2*b₁, -2*b₂) = B₁ * v₁ + B₂ * v₂!
  haveI : Fact p.Prime := ⟨hp⟩
  have hq1_ne : (q₁ : ZMod p) ≠ 0 := fun h0 => hnd₁ ((ZMod.natCast_eq_zero_iff q₁ p).mp h0)
  have hq2_ne : (q₂ : ZMod p) ≠ 0 := fun h0 => hnd₂ ((ZMod.natCast_eq_zero_iff q₂ p).mp h0)
  have hmem_2b : ∃ x y : ℤ, (2 * b₁ : ℤ) = x * (a : ℤ) ∧ -(2 * b₂ : ℤ) = -x * (b_lat : ℤ) + y * (o₂ : ℤ) := by
    apply (hker_iff (2 * b₁ : ℤ) (-(2 * b₂ : ℤ))).mp
    have hp_dvd : (p : ℤ) ∣ (q₁ : ℤ) ^ (2 * b₁) - (q₂ : ℤ) ^ (2 * b₂) :=
      (dvd_pow_self (p : ℤ) hm_pos.ne').trans hcong
    have hmod_eq : ((q₁ : ZMod p) ^ (2 * b₁)) = ((q₂ : ZMod p) ^ (2 * b₂)) := by
      have h0 : (((q₁ : ℤ) ^ (2 * b₁) - (q₂ : ℤ) ^ (2 * b₂) : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd
      push_cast at h0; exact sub_eq_zero.mp h0
    ext
    simp only [Units.val_mul, Units.val_one, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    have h1 : (q₁ : ZMod p) ^ (2 * b₁ : ℤ) = (q₁ : ZMod p) ^ (2 * b₁) := by
      norm_cast
    have h2 : (q₂ : ZMod p) ^ (-(2 * b₂ : ℤ)) = ((q₂ : ZMod p) ^ (2 * b₂))⁻¹ := by
      rw [zpow_neg]; norm_cast
    rw [h1, h2, hmod_eq]
    exact mul_inv_cancel₀ (pow_ne_zero _ hq2_ne)
  rcases hmem_2b with ⟨X0, Y0, hX0, hY0⟩
  -- 유니모듈러 역행렬: (X0, Y0) = B₁ * (x₁, y₁) + B₂ * (x₂, y₂)
  set B₁ : ℤ := X0 * y₂ - Y0 * x₂
  set B₂ : ℤ := -X0 * y₁ + Y0 * x₁
  have hlin_u : (2 * b₁ : ℤ) = B₁ * u₁ + B₂ * u₂ := by
    dsimp [B₁, B₂, u₁, u₂]
    have h : (X0 * y₂ - Y0 * x₂) * (x₁ * (a : ℤ)) + (-X0 * y₁ + Y0 * x₁) * (x₂ * (a : ℤ)) =
        (x₁ * y₂ - y₁ * x₂) * (X0 * (a : ℤ)) := by ring
    rw [h, hdet_xy, one_mul, hX0]
  have hlin_w : -(2 * b₂ : ℤ) = B₁ * w₁ + B₂ * w₂ := by
    dsimp [B₁, B₂, w₁, w₂]
    have h : (X0 * y₂ - Y0 * x₂) * (-x₁ * (b_lat : ℤ) + y₁ * (o₂ : ℤ)) +
        (-X0 * y₁ + Y0 * x₁) * (-x₂ * (b_lat : ℤ) + y₂ * (o₂ : ℤ)) =
        (x₁ * y₂ - y₁ * x₂) * (-X0 * (b_lat : ℤ) + Y0 * (o₂ : ℤ)) := by ring
    rw [h, hdet_xy, one_mul, hY0]
  -- 부호 없는 자연수 쌍 (N_of u w, D_of u w) 정의
  let posPart : ℤ → ℕ := fun z => z.toNat
  let negPart : ℤ → ℕ := fun z => (-z).toNat
  let Nof : ℤ → ℤ → ℕ := fun u w => q₁ ^ posPart u * q₂ ^ posPart w
  let Dof : ℤ → ℤ → ℕ := fun u w => q₁ ^ negPart u * q₂ ^ negPart w
  have hND_pos : ∀ u w : ℤ, 0 < Nof u w ∧ 0 < Dof u w := fun u w =>
    ⟨Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _),
     Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)⟩
  have hND_nd : ∀ u w : ℤ, ¬ p ∣ Nof u w ∧ ¬ p ∣ Dof u w := fun u w =>
    ⟨fun h => (hp.dvd_mul.mp h).elim (fun h1 => hnd₁ (hp.dvd_of_dvd_pow h1)) (fun h2 => hnd₂ (hp.dvd_of_dvd_pow h2)),
     fun h => (hp.dvd_mul.mp h).elim (fun h1 => hnd₁ (hp.dvd_of_dvd_pow h1)) (fun h2 => hnd₂ (hp.dvd_of_dvd_pow h2))⟩
  have hND_ne : ∀ u w : ℤ, (u, w) ≠ (0, 0) → Nof u w ≠ Dof u w := by
    intro u w hne heq
    -- Nof / Dof = q₁^u * q₂^w = 1 ⇒ u = 0 ∧ w = 0 (since gcd(q₁, q₂) = 1)!
    have hsplit : ∀ z : ℤ, (posPart z : ℤ) - (negPart z : ℤ) = z := fun z => by
      dsimp [posPart, negPart]; omega
    have hcop_pow : (q₁ ^ posPart u).Coprime (q₂ ^ negPart w) := hcop_q.pow _ _
    have hcop_pow2 : (q₁ ^ negPart u).Coprime (q₂ ^ posPart w) := hcop_q.pow _ _
    have hdvd1 : q₁ ^ posPart u ∣ q₁ ^ negPart u := by
      have h : q₁ ^ posPart u ∣ q₁ ^ negPart u * q₂ ^ negPart w := by
        change q₁ ^ posPart u ∣ Dof u w
        rw [← heq]; exact dvd_mul_right _ _
      exact (hcop_q.pow _ _).dvd_of_dvd_mul_right h
    have hdvd2 : q₁ ^ negPart u ∣ q₁ ^ posPart u := by
      have h : q₁ ^ negPart u ∣ q₁ ^ posPart u * q₂ ^ posPart w := by
        change q₁ ^ negPart u ∣ Nof u w
        rw [heq]; exact dvd_mul_right _ _
      exact (hcop_q.pow _ _).dvd_of_dvd_mul_right h
    have hu_pow : q₁ ^ posPart u = q₁ ^ negPart u := Nat.dvd_antisymm hdvd1 hdvd2
    have hu_nat : posPart u = negPart u := Nat.pow_right_injective hq₁ hu_pow
    dsimp [Nof, Dof] at heq
    rw [hu_pow] at heq
    have hw_pow : q₂ ^ posPart w = q₂ ^ negPart w :=
      Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) _) heq
    have hw_nat : posPart w = negPart w := Nat.pow_right_injective hq₂ hw_pow
    have hu0 : u = 0 := by have := hsplit u; omega
    have hw0 : w = 0 := by have := hsplit w; omega
    exact hne (Prod.ext hu0 hw0)
  have hND_log : ∀ u w : ℤ, max (Real.log (Nof u w : ℝ)) (Real.log (Dof u w : ℝ)) ≤
      |(u : ℝ)| * L₁ + |(w : ℝ)| * L₂ := by
    intro u w
    have hpos_le : ∀ z : ℤ, (posPart z : ℝ) ≤ |(z : ℝ)| := fun z => by
      have h1 : (posPart z : ℤ) ≤ |z| := by
        dsimp [posPart]
        rcases le_or_gt 0 z with h | h
        · rw [Int.toNat_of_nonneg h, abs_of_nonneg h]
        · rw [Int.toNat_of_nonpos h.le]; exact abs_nonneg z
      exact_mod_cast h1
    have hneg_le : ∀ z : ℤ, (negPart z : ℝ) ≤ |(z : ℝ)| := fun z => by
      have h1 : (negPart z : ℤ) ≤ |z| := by
        dsimp [negPart]
        rcases le_or_gt 0 z with h | h
        · rw [Int.toNat_of_nonpos (by omega)]; exact abs_nonneg z
        · rw [Int.toNat_of_nonneg (by omega), abs_of_neg h]
      exact_mod_cast h1
    have h1 : Real.log (Nof u w : ℝ) ≤ |(u : ℝ)| * L₁ + |(w : ℝ)| * L₂ := by
      dsimp [Nof]; push_cast
      rw [Real.log_mul (pow_pos (by exact_mod_cast (by omega : 0 < q₁)) _).ne'
            (pow_pos (by exact_mod_cast (by omega : 0 < q₂)) _).ne',
          Real.log_pow, Real.log_pow]
      exact add_le_add (mul_le_mul_of_nonneg_right (hpos_le u) hL₁_pos.le)
        (mul_le_mul_of_nonneg_right (hpos_le w) hL₂_pos.le)
    have h2 : Real.log (Dof u w : ℝ) ≤ |(u : ℝ)| * L₁ + |(w : ℝ)| * L₂ := by
      dsimp [Dof]; push_cast
      rw [Real.log_mul (pow_pos (by exact_mod_cast (by omega : 0 < q₁)) _).ne'
            (pow_pos (by exact_mod_cast (by omega : 0 < q₂)) _).ne',
          Real.log_pow, Real.log_pow]
      exact add_le_add (mul_le_mul_of_nonneg_right (hneg_le u) hL₁_pos.le)
        (mul_le_mul_of_nonneg_right (hneg_le w) hL₂_pos.le)
    exact max_le h1 h2
  have hND_cong_p : ∀ x y : ℤ,
      (p : ℤ) ∣ (Nof (x * (a : ℤ)) (-x * (b_lat : ℤ) + y * (o₂ : ℤ)) : ℤ) -
                (Dof (x * (a : ℤ)) (-x * (b_lat : ℤ) + y * (o₂ : ℤ)) : ℤ) := by
    intro x y
    set uu : ℤ := x * (a : ℤ)
    set ww : ℤ := -x * (b_lat : ℤ) + y * (o₂ : ℤ)
    have hunit := (hker_iff uu ww).mpr ⟨x, y, rfl, rfl⟩
    have hval := congrArg Units.val hunit
    simp only [Units.val_mul, Units.val_one, Units.val_zpow_eq_zpow_val, Units.val_mk0] at hval
    have hsplit : ∀ z : ℤ, z = (posPart z : ℤ) - (negPart z : ℤ) := fun z => by
      dsimp [posPart, negPart]; omega
    have hz1 : (q₁ : ZMod p) ^ uu = ((q₁ : ZMod p) ^ posPart uu) * ((q₁ : ZMod p) ^ negPart uu)⁻¹ := by
      conv_lhs => rw [hsplit uu]
      rw [zpow_sub₀ hq1_ne, div_eq_mul_inv, zpow_natCast, zpow_natCast]
    have hz2 : (q₂ : ZMod p) ^ ww = ((q₂ : ZMod p) ^ posPart ww) * ((q₂ : ZMod p) ^ negPart ww)⁻¹ := by
      conv_lhs => rw [hsplit ww]
      rw [zpow_sub₀ hq2_ne, div_eq_mul_inv, zpow_natCast, zpow_natCast]
    rw [hz1, hz2] at hval
    have hD_ne : (Dof uu ww : ZMod p) ≠ 0 := by
      dsimp [Dof]; push_cast
      exact mul_ne_zero (pow_ne_zero _ hq1_ne) (pow_ne_zero _ hq2_ne)
    have hND_eq_mod : (Nof uu ww : ZMod p) = (Dof uu ww : ZMod p) := by
      have hmul := congrArg (fun z => z * ((q₁ : ZMod p) ^ negPart uu * (q₂ : ZMod p) ^ negPart ww)) hval
      simp only [one_mul] at hmul
      have hrew : ((q₁ : ZMod p) ^ posPart uu * ((q₁ : ZMod p) ^ negPart uu)⁻¹ *
          ((q₂ : ZMod p) ^ posPart ww * ((q₂ : ZMod p) ^ negPart ww)⁻¹)) *
          ((q₁ : ZMod p) ^ negPart uu * (q₂ : ZMod p) ^ negPart ww) =
          (q₁ : ZMod p) ^ posPart uu * (q₂ : ZMod p) ^ posPart ww := by
        have h1 := inv_mul_cancel₀ (pow_ne_zero (negPart uu) hq1_ne)
        have h2 := inv_mul_cancel₀ (pow_ne_zero (negPart ww) hq2_ne)
        calc _ = ((q₁ : ZMod p) ^ posPart uu * (q₂ : ZMod p) ^ posPart ww) *
                 ((((q₁ : ZMod p) ^ negPart uu)⁻¹ * (q₁ : ZMod p) ^ negPart uu) *
                  (((q₂ : ZMod p) ^ negPart ww)⁻¹ * (q₂ : ZMod p) ^ negPart ww)) := by ring
          _ = _ := by rw [h1, h2, mul_one, mul_one]
      rw [hrew] at hmul
      simpa [Nof, Dof] using hmul
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast; exact sub_eq_zero.mpr hND_eq_mod
  -- 기저 비영성 및 W₁, W₂ 하계 ≥ 1/2, 상계 ≤ 6 * p * L₁ * L₂!
  have hv1_ne : (u₁, w₁) ≠ (0, 0) := by
    intro h0
    have hu0 : u₁ = 0 := congrArg Prod.fst h0
    have hw0 : w₁ = 0 := congrArg Prod.snd h0
    have hx0 : x₁ = 0 := (mul_eq_zero.mp hu0).resolve_right (by exact_mod_cast ha_pos.ne')
    dsimp [w₁] at hw0; rw [hx0, neg_zero, zero_mul, zero_add] at hw0
    have hy0 : y₁ = 0 := (mul_eq_zero.mp hw0).resolve_right (by exact_mod_cast ho₂_pos.ne')
    rw [hx0, hy0] at hdet_xy; omega
  have hv2_ne : (u₂, w₂) ≠ (0, 0) := by
    intro h0
    have hu0 : u₂ = 0 := congrArg Prod.fst h0
    have hw0 : w₂ = 0 := congrArg Prod.snd h0
    have hx0 : x₂ = 0 := (mul_eq_zero.mp hu0).resolve_right (by exact_mod_cast ha_pos.ne')
    dsimp [w₂] at hw0; rw [hx0, neg_zero, zero_mul, zero_add] at hw0
    have hy0 : y₂ = 0 := (mul_eq_zero.mp hw0).resolve_right (by exact_mod_cast ho₂_pos.ne')
    rw [hx0, hy0] at hdet_xy; omega
  have hW_ge_half : ∀ u w : ℤ, (u, w) ≠ (0, 0) → (1 / 2 : ℝ) ≤ |(u : ℝ)| * L₁ + |(w : ℝ)| * L₂ := by
    intro u w hne
    by_cases hu : u = 0
    · have hw : w ≠ 0 := fun h => hne (Prod.ext hu h)
      have hw1 : (1 : ℝ) ≤ |(w : ℝ)| := by exact_mod_cast Int.one_le_abs hw
      have h1 : (1 / 2 : ℝ) ≤ |(w : ℝ)| * L₂ := by nlinarith only [hw1, hL₂_gt]
      have : 0 ≤ |(u : ℝ)| * L₁ := by positivity
      linarith only [h1, this]
    · have hu1 : (1 : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast Int.one_le_abs hu
      have h1 : (1 / 2 : ℝ) ≤ |(u : ℝ)| * L₁ := by nlinarith only [hu1, hL₁_gt]
      have : 0 ≤ |(w : ℝ)| * L₂ := by positivity
      linarith only [h1, this]
  have hW₁_ge : (1 / 2 : ℝ) ≤ W₁ := hW_ge_half u₁ w₁ hv1_ne
  have hW₂_ge : (1 / 2 : ℝ) ≤ W₂ := hW_ge_half u₂ w₂ hv2_ne
  have hW₁_le : W₁ ≤ 6 * (p : ℝ) * L₁ * L₂ := by
    have h1 : W₁ * (1 / 2 : ℝ) ≤ W₁ * W₂ := mul_le_mul_of_nonneg_left hW₂_ge (by linarith only [hW₁_ge])
    linarith only [h1, hW_prod_p]
  have hW₂_le : W₂ ≤ 6 * (p : ℝ) * L₁ * L₂ := by
    have h1 : (1 / 2 : ℝ) * W₂ ≤ W₁ * W₂ := mul_le_mul_of_nonneg_right hW₁_ge (by linarith only [hW₂_ge])
    linarith only [h1, hW_prod_p]
  -- 계수 크기 상계: |B₁|, |B₂| ≤ 24 * B * p * L₁ * L₂!
  have hdet_uw : u₁ * w₂ - w₁ * u₂ = (a * o₂ : ℕ) := by
    dsimp [u₁, w₁, u₂, w₂]; push_cast
    have h : (x₁ * (a : ℤ)) * (-x₂ * (b_lat : ℤ) + y₂ * (o₂ : ℤ)) -
        (-x₁ * (b_lat : ℤ) + y₁ * (o₂ : ℤ)) * (x₂ * (a : ℤ)) =
        (x₁ * y₂ - y₁ * x₂) * ((a : ℤ) * (o₂ : ℤ)) := by ring
    rw [h, hdet_xy, one_mul]
  have hB1_cramer : ((a * o₂ : ℕ) : ℤ) * B₁ = (2 * b₁ : ℤ) * w₂ + (2 * b₂ : ℤ) * u₂ := by
    have h1 : B₁ * (u₁ * w₂ - w₁ * u₂) = (B₁ * u₁ + B₂ * u₂) * w₂ - (B₁ * w₁ + B₂ * w₂) * u₂ := by ring
    rw [hdet_uw, ← hlin_u, ← hlin_w] at h1; linarith only [h1]
  have hB2_cramer : ((a * o₂ : ℕ) : ℤ) * B₂ = -(2 * b₁ : ℤ) * w₁ - (2 * b₂ : ℤ) * u₁ := by
    have h1 : B₂ * (u₁ * w₂ - w₁ * u₂) = -(B₁ * u₁ + B₂ * u₂) * w₁ + (B₁ * w₁ + B₂ * w₂) * u₁ := by ring
    rw [hdet_uw, ← hlin_u, ← hlin_w] at h1; linarith only [h1]
  have hB_bound_aux : ∀ (Bval u w : ℤ),
      ((a * o₂ : ℕ) : ℤ) * Bval = (2 * b₁ : ℤ) * w + (2 * b₂ : ℤ) * u ∨
      ((a * o₂ : ℕ) : ℤ) * Bval = -(2 * b₁ : ℤ) * w - (2 * b₂ : ℤ) * u →
      |(u : ℝ)| * L₁ + |(w : ℝ)| * L₂ ≤ 6 * (p : ℝ) * L₁ * L₂ →
      |(Bval : ℝ)| ≤ 24 * (B : ℝ) * (p : ℝ) * L₁ * L₂ := by
    intro Bval u w hcr hW
    have hao_ge1 : (1 : ℝ) ≤ ((a * o₂ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos ha_pos ho₂_pos
    have hcr_abs : ((a * o₂ : ℕ) : ℝ) * |(Bval : ℝ)| ≤ 2 * (B : ℝ) * (|(u : ℝ)| + |(w : ℝ)|) := by
      have h1 : |(2 * (b₁ : ℝ)) * (w : ℝ) + (2 * (b₂ : ℝ)) * (u : ℝ)| ≤ 2 * (B : ℝ) * (|(u : ℝ)| + |(w : ℝ)|) := by
        have hb1_r : (b₁ : ℝ) ≤ (B : ℝ) := by exact_mod_cast hb₁_le
        have hb2_r : (b₂ : ℝ) ≤ (B : ℝ) := by exact_mod_cast hb₂_le
        calc _ ≤ |(2 * (b₁ : ℝ)) * (w : ℝ)| + |(2 * (b₂ : ℝ)) * (u : ℝ)| := abs_add_le _ _
          _ = 2 * (b₁ : ℝ) * |(w : ℝ)| + 2 * (b₂ : ℝ) * |(u : ℝ)| := by
                simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                  abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b₁),
                  abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b₂)]
          _ ≤ 2 * (B : ℝ) * |(w : ℝ)| + 2 * (B : ℝ) * |(u : ℝ)| := by nlinarith only [hb1_r, hb2_r, abs_nonneg (w : ℝ), abs_nonneg (u : ℝ)]
          _ = 2 * (B : ℝ) * (|(u : ℝ)| + |(w : ℝ)|) := by ring
      rcases hcr with h | h
      · have hr : ((a * o₂ : ℕ) : ℝ) * (Bval : ℝ) = 2 * (b₁ : ℝ) * (w : ℝ) + 2 * (b₂ : ℝ) * (u : ℝ) := by
          exact_mod_cast h
        rw [← abs_of_pos (by linarith only [hao_ge1] : (0 : ℝ) < ((a * o₂ : ℕ) : ℝ)), ← abs_mul, hr]
        exact h1
      · have hr : ((a * o₂ : ℕ) : ℝ) * (Bval : ℝ) = -(2 * (b₁ : ℝ) * (w : ℝ) + 2 * (b₂ : ℝ) * (u : ℝ)) := by
          have : ((a * o₂ : ℕ) : ℝ) * (Bval : ℝ) = -(2 * (b₁ : ℝ)) * (w : ℝ) - (2 * (b₂ : ℝ)) * (u : ℝ) := by
            exact_mod_cast h
          linarith only [this]
        rw [← abs_of_pos (by linarith only [hao_ge1] : (0 : ℝ) < ((a * o₂ : ℕ) : ℝ)), ← abs_mul, hr, abs_neg]
        exact h1
    have huw : |(u : ℝ)| + |(w : ℝ)| ≤ 12 * (p : ℝ) * L₁ * L₂ := by
      have h1 : (1 / 2 : ℝ) * (|(u : ℝ)| + |(w : ℝ)|) ≤ |(u : ℝ)| * L₁ + |(w : ℝ)| * L₂ := by
        nlinarith only [hL₁_gt, hL₂_gt, abs_nonneg (u : ℝ), abs_nonneg (w : ℝ)]
      linarith only [h1, hW]
    have h2 : 2 * (B : ℝ) * (|(u : ℝ)| + |(w : ℝ)|) ≤ 24 * (B : ℝ) * (p : ℝ) * L₁ * L₂ := by
      have := mul_le_mul_of_nonneg_left huw (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ))
      linarith only [this]
    have h3 : |(Bval : ℝ)| ≤ ((a * o₂ : ℕ) : ℝ) * |(Bval : ℝ)| := by
      nlinarith only [hao_ge1, abs_nonneg (Bval : ℝ)]
    linarith only [h3, hcr_abs, h2]
  have hB1_abs : |(B₁ : ℝ)| ≤ 24 * (B : ℝ) * (p : ℝ) * L₁ * L₂ :=
    hB_bound_aux B₁ u₂ w₂ (Or.inl hB1_cramer) hW₂_le
  have hB2_abs : |(B₂ : ℝ)| ≤ 24 * (B : ℝ) * (p : ℝ) * L₁ * L₂ :=
    hB_bound_aux B₂ u₁ w₁ (Or.inr hB2_cramer) hW₁_le
  -- 3) (B₁, B₂) ≠ (0, 0) 이고, 분기 처리:
  --   Case A: B₂ = 0 (또는 B₁ = 0) ⇒ 1-로그 LTE로 즉시 상계!
  --   Case B: B₁ ≠ 0 ∧ B₂ ≠ 0 ⇒ reduced_padic_two_log_coprime 적용!
  -- 공통 핵심 합동식: (N₁, D₁) = (Nof u₁ w₁, Dof u₁ w₁), (N₂, D₂) = (Nof u₂ w₂, Dof u₂ w₂)
  -- 우선 부호 정리 헬퍼: 임의의 (n₁, d₁, n₂, d₂, c₁, c₂) 에서 c₁, c₂ ≥ 0,
  --   p^m ∣ n₁^c₁ * d₂^c₂ - d₁^c₁ * n₂^c₂ (또는 역) 로 변환!
  -- 실제로 (q₁^(2 b₁) / q₂^(2 b₂)) = (Nof u₁ w₁ / Dof u₁ w₁)^B₁ * (Nof u₂ w₂ / Dof u₂ w₂)^B₂ (in ℚ)!
  have hrat_id : ((q₁ : ℚ) ^ (2 * b₁)) / ((q₂ : ℚ) ^ (2 * b₂)) =
      ((Nof u₁ w₁ : ℚ) / (Dof u₁ w₁ : ℚ)) ^ B₁ * ((Nof u₂ w₂ : ℚ) / (Dof u₂ w₂ : ℚ)) ^ B₂ := by
    have hq1_ne_q : (q₁ : ℚ) ≠ 0 := by exact_mod_cast (by omega : q₁ ≠ 0)
    have hq2_ne_q : (q₂ : ℚ) ≠ 0 := by exact_mod_cast (by omega : q₂ ≠ 0)
    have hND_rat : ∀ u w : ℤ, ((Nof u w : ℚ) / (Dof u w : ℚ)) = (q₁ : ℚ) ^ u * (q₂ : ℚ) ^ w := by
      intro u w
      have hsp : ∀ z : ℤ, z = (posPart z : ℤ) - (negPart z : ℤ) := fun z => by
        dsimp [posPart, negPart]; omega
      dsimp [Nof, Dof]; push_cast
      rw [mul_div_mul_comm]
      congr 1
      · conv_rhs => rw [hsp u]
        rw [zpow_sub₀ hq1_ne_q, zpow_natCast, zpow_natCast]
      · conv_rhs => rw [hsp w]
        rw [zpow_sub₀ hq2_ne_q, zpow_natCast, zpow_natCast]
    rw [hND_rat u₁ w₁, hND_rat u₂ w₂, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul,
        ← zpow_mul, ← zpow_mul]
    have h1 : (q₁ : ℚ) ^ (u₁ * B₁) * (q₂ : ℚ) ^ (w₁ * B₁) * ((q₁ : ℚ) ^ (u₂ * B₂) * (q₂ : ℚ) ^ (w₂ * B₂)) =
        (q₁ : ℚ) ^ (B₁ * u₁ + B₂ * u₂) * (q₂ : ℚ) ^ (B₁ * w₁ + B₂ * w₂) := by
      rw [zpow_add₀ hq1_ne_q, zpow_add₀ hq2_ne_q, mul_comm B₁ u₁, mul_comm B₂ u₂,
          mul_comm B₁ w₁, mul_comm B₂ w₂]; ring
    rw [h1, ← hlin_u, ← hlin_w, zpow_neg, ← div_eq_mul_inv]
    norm_cast
  -- 정수 합동식 변환 보조정리: (a / b : ℚ) = (q₁^(2 b₁) / q₂^(2 b₂)) (단 p ∤ b) 이면 p^m ∣ a - b!
  have hrat_to_cong : ∀ (A_nat B_nat : ℕ), 0 < B_nat → ¬ p ∣ B_nat →
      ((A_nat : ℚ) / (B_nat : ℚ) = ((q₁ : ℚ) ^ (2 * b₁)) / ((q₂ : ℚ) ^ (2 * b₂)) ∨
       (B_nat : ℚ) / (A_nat : ℚ) = ((q₁ : ℚ) ^ (2 * b₁)) / ((q₂ : ℚ) ^ (2 * b₂))) →
      (p : ℤ) ^ m ∣ (A_nat : ℤ) - (B_nat : ℤ) := by
    intro A_nat B_nat hBn_pos hnd_Bn hor
    have hq2_pow_ne : (q₂ : ℚ) ^ (2 * b₂) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : q₂ ≠ 0))
    have hBn_ne : (B_nat : ℚ) ≠ 0 := by exact_mod_cast hBn_pos.ne'
    have hcop_q2 : IsCoprime ((p : ℤ) ^ m) ((q₂ : ℤ) ^ (2 * b₂)) := by
      have hp_z : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hnd2_z : ¬ (p : ℤ) ∣ (q₂ : ℤ) := fun h => hnd₂ (Int.natCast_dvd_natCast.mp h)
      exact (hp_z.coprime_iff_not_dvd.mpr hnd2_z).pow_right.pow_left
    have hcop_q1 : IsCoprime ((p : ℤ) ^ m) ((q₁ : ℤ) ^ (2 * b₁)) := by
      have hp_z : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hnd1_z : ¬ (p : ℤ) ∣ (q₁ : ℤ) := fun h => hnd₁ (Int.natCast_dvd_natCast.mp h)
      exact (hp_z.coprime_iff_not_dvd.mpr hnd1_z).pow_right.pow_left
    rcases hor with h | h
    · have hcross_q : (A_nat : ℚ) * (q₂ : ℚ) ^ (2 * b₂) = (B_nat : ℚ) * (q₁ : ℚ) ^ (2 * b₁) := by
        have := (div_eq_div_iff hBn_ne hq2_pow_ne).mp h; linarith only [this]
      have hcross_z : (A_nat : ℤ) * (q₂ : ℤ) ^ (2 * b₂) = (B_nat : ℤ) * (q₁ : ℤ) ^ (2 * b₁) := by
        exact_mod_cast hcross_q
      have hdvd_mul : (p : ℤ) ^ m ∣ ((A_nat : ℤ) - (B_nat : ℤ)) * (q₂ : ℤ) ^ (2 * b₂) := by
        have heq : ((A_nat : ℤ) - (B_nat : ℤ)) * (q₂ : ℤ) ^ (2 * b₂) =
            (B_nat : ℤ) * ((q₁ : ℤ) ^ (2 * b₁) - (q₂ : ℤ) ^ (2 * b₂)) := by linarith only [hcross_z]
        rw [heq]; exact dvd_mul_of_dvd_right hcong _
      exact hcop_q2.dvd_of_dvd_mul_right hdvd_mul
    · have hAn_ne : (A_nat : ℚ) ≠ 0 := by
        intro h0; rw [h0, div_zero] at h
        have hpos : (0 : ℚ) < ((q₁ : ℚ) ^ (2 * b₁)) / ((q₂ : ℚ) ^ (2 * b₂)) := by
          exact div_pos (pow_pos (by exact_mod_cast (by omega : 0 < q₁)) _)
            (pow_pos (by exact_mod_cast (by omega : 0 < q₂)) _)
        linarith only [h, hpos]
      have hcross_q : (B_nat : ℚ) * (q₂ : ℚ) ^ (2 * b₂) = (A_nat : ℚ) * (q₁ : ℚ) ^ (2 * b₁) := by
        have := (div_eq_div_iff hAn_ne hq2_pow_ne).mp h; linarith only [this]
      have hcross_z : (B_nat : ℤ) * (q₂ : ℤ) ^ (2 * b₂) = (A_nat : ℤ) * (q₁ : ℤ) ^ (2 * b₁) := by
        exact_mod_cast hcross_q
      have hdvd_mul : (p : ℤ) ^ m ∣ ((A_nat : ℤ) - (B_nat : ℤ)) * (q₁ : ℤ) ^ (2 * b₁) := by
        have heq : ((A_nat : ℤ) - (B_nat : ℤ)) * (q₁ : ℤ) ^ (2 * b₁) =
            -(B_nat : ℤ) * ((q₁ : ℤ) ^ (2 * b₁) - (q₂ : ℤ) ^ (2 * b₂)) := by linarith only [hcross_z]
        rw [heq]; exact dvd_mul_of_dvd_right hcong _
      exact hcop_q1.dvd_of_dvd_mul_right hdvd_mul
  -- q₁^(2 b₁) ≠ q₂^(2 b₂) (서로소이므로!)
  have hq_pow_ne : q₁ ^ (2 * b₁) ≠ q₂ ^ (2 * b₂) := by
    intro heq
    have hcop_pow : (q₁ ^ (2 * b₁)).Coprime (q₂ ^ (2 * b₂)) := hcop_q.pow _ _
    rw [heq] at hcop_pow
    have h1 : q₂ ^ (2 * b₂) = 1 := by simpa [Nat.Coprime] using hcop_pow
    have h2 : 2 ≤ q₂ ^ (2 * b₂) := le_trans hq₂ (Nat.le_self_pow (by omega) q₂)
    omega
  -- 로그 상계 헬퍼: log(24 * B * p * L₁ * L₂ + 2) ≤ Y - 2
  have hlog_Bmax : Real.log (24 * (B : ℝ) * (p : ℝ) * L₁ * L₂ + 2) ≤ Y - 2 := by
    have hle : 24 * (B : ℝ) * (p : ℝ) * L₁ * L₂ + 2 ≤
        26 * ((B : ℝ) + 2) * (p : ℝ) * (L₁ + 2) * (L₂ + 2) := by
      have h1 : (B : ℝ) * (p : ℝ) * L₁ * L₂ ≤ ((B : ℝ) + 2) * (p : ℝ) * (L₁ + 2) * (L₂ + 2) := by
        have ha : (B : ℝ) * (p : ℝ) ≤ ((B : ℝ) + 2) * (p : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have hb : L₁ * L₂ ≤ (L₁ + 2) * (L₂ + 2) := by nlinarith only [hL₁_pos, hL₂_pos]
        have hmul := mul_le_mul ha hb (by positivity) (by positivity)
        linarith only [hmul]
      have h2 : (1 : ℝ) ≤ ((B : ℝ) + 2) * (p : ℝ) * (L₁ + 2) * (L₂ + 2) := by
        have ha : (1 : ℝ) ≤ ((B : ℝ) + 2) * (p : ℝ) := by nlinarith only [hp_ge2, Nat.cast_nonneg (α := ℝ) B]
        have hb : (1 : ℝ) ≤ (L₁ + 2) * (L₂ + 2) := by nlinarith only [hL₁_pos, hL₂_pos]
        nlinarith only [ha, hb]
      linarith only [h1, h2]
    have hpos_l : 0 < 24 * (B : ℝ) * (p : ℝ) * L₁ * L₂ + 2 := by positivity
    have hl := Real.log_le_log hpos_l hle
    have hB2 : 0 < (B : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) B]
    have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hL12 : 0 < L₁ + 2 := by linarith only [hL₁_pos]
    have hL22 : 0 < L₂ + 2 := by linarith only [hL₂_pos]
    have h26_pos : (0 : ℝ) < 26 := by norm_num
    rw [Real.log_mul (mul_pos (mul_pos (mul_pos h26_pos hB2) hp_pos_r) hL12).ne' hL22.ne',
        Real.log_mul (mul_pos (mul_pos h26_pos hB2) hp_pos_r).ne' hL12.ne',
        Real.log_mul (mul_pos h26_pos hB2).ne' hp_pos_r.ne',
        Real.log_mul h26_pos.ne' hB2.ne'] at hl
    have hlog26 : Real.log (26 : ℝ) < 4 := by
      have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 26) (by norm_num : (26 : ℝ) < 2 ^ 5)
      rw [Real.log_pow] at h; push_cast at h; linarith only [h, Real.log_two_lt_d9]
    dsimp [Y, lp]; linarith only [hl, hlog26]
  -- 이제 Case A (B₁ = 0 ∨ B₂ = 0) vs Case B (B₁ ≠ 0 ∧ B₂ ≠ 0)!
  by_cases hzero : B₁ = 0 ∨ B₂ = 0
  · -- Case A: 1-로그 LTE!
    have h1log : (m : ℝ) * lp ≤ 6 * (p : ℝ) * L₁ * L₂ + 2 * Y := by
      rcases hzero with hB10 | hB20
      · -- B₁ = 0 ⇒ B₂ ≠ 0
        have hB2_ne : B₂ ≠ 0 := by
          intro h0; rw [hB10, h0] at hlin_u; omega
        set d : ℕ := B₂.natAbs
        have hd_pos : 0 < d := Int.natAbs_pos.mpr hB2_ne
        set N₂ := Nof u₂ w₂
        set D₂ := Dof u₂ w₂
        have hrat2 : ((N₂ : ℚ) / (D₂ : ℚ)) ^ B₂ = ((q₁ : ℚ) ^ (2 * b₁)) / ((q₂ : ℚ) ^ (2 * b₂)) := by
          rw [hB10, zpow_zero, one_mul] at hrat_id; exact hrat_id.symm
        have hcong2 : (p : ℤ) ^ m ∣ (N₂ : ℤ) ^ d - (D₂ : ℤ) ^ d := by
          have hND_d_nd : ¬ p ∣ D₂ ^ d := fun h => (hND_nd u₂ w₂).2 (hp.dvd_of_dvd_pow h)
          have hND_n_nd : ¬ p ∣ N₂ ^ d := fun h => (hND_nd u₂ w₂).1 (hp.dvd_of_dvd_pow h)
          rcases le_or_gt 0 B₂ with hpos | hneg
          · have hB2_eq : B₂ = (d : ℤ) := by dsimp [d]; omega
            rw [hB2_eq, zpow_natCast, div_pow] at hrat2
            have h := hrat_to_cong (N₂ ^ d) (D₂ ^ d) (pow_pos (hND_pos u₂ w₂).2 d) hND_d_nd
              (Or.inl (by push_cast; exact hrat2))
            push_cast at h; exact h
          · have hB2_eq : B₂ = -(d : ℤ) := by dsimp [d]; omega
            rw [hB2_eq, zpow_neg, zpow_natCast, ← inv_pow, inv_div, div_pow] at hrat2
            have h := hrat_to_cong (N₂ ^ d) (D₂ ^ d) (pow_pos (hND_pos u₂ w₂).2 d) hND_d_nd
              (Or.inr (by push_cast; exact hrat2))
            push_cast at h; exact h
        have hlte := odd_lte_log_bound hp hp2 (hND_pos u₂ w₂).1 (hND_pos u₂ w₂).2 (hND_nd u₂ w₂).1
          hd_pos (hND_cong_p x₂ y₂) (hND_ne u₂ w₂ hv2_ne) hcong2
        have hmax_le : Real.log ((max N₂ D₂ : ℕ) : ℝ) ≤ 6 * (p : ℝ) * L₁ * L₂ := by
          have h1 : Real.log ((max N₂ D₂ : ℕ) : ℝ) ≤ W₂ := by
            rcases le_total N₂ D₂ with h | h
            · rw [max_eq_right h]; exact le_trans (le_max_right _ _) (hND_log u₂ w₂)
            · rw [max_eq_left h]; exact le_trans (le_max_left _ _) (hND_log u₂ w₂)
          linarith only [h1, hW₂_le]
        have hd_le : Real.log (d : ℝ) ≤ 2 * Y := by
          have hd_r : (d : ℝ) ≤ 24 * (B : ℝ) * (p : ℝ) * L₁ * L₂ + 2 := by
            have : (d : ℝ) = |(B₂ : ℝ)| := by
              dsimp [d]; rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
            linarith only [this, hB2_abs]
          have h1 := le_trans (Real.log_le_log (by exact_mod_cast hd_pos) hd_r) hlog_Bmax
          linarith only [h1, hY_pos]
        linarith only [hlte, hmax_le, hd_le]
      · -- B₂ = 0 ⇒ B₁ ≠ 0
        have hB1_ne : B₁ ≠ 0 := by
          intro h0; rw [h0, hB20] at hlin_u; omega
        set d : ℕ := B₁.natAbs
        have hd_pos : 0 < d := Int.natAbs_pos.mpr hB1_ne
        set N₁ := Nof u₁ w₁
        set D₁ := Dof u₁ w₁
        have hrat1 : ((N₁ : ℚ) / (D₁ : ℚ)) ^ B₁ = ((q₁ : ℚ) ^ (2 * b₁)) / ((q₂ : ℚ) ^ (2 * b₂)) := by
          rw [hB20, zpow_zero, mul_one] at hrat_id; exact hrat_id.symm
        have hcong1 : (p : ℤ) ^ m ∣ (N₁ : ℤ) ^ d - (D₁ : ℤ) ^ d := by
          have hND_d_nd : ¬ p ∣ D₁ ^ d := fun h => (hND_nd u₁ w₁).2 (hp.dvd_of_dvd_pow h)
          rcases le_or_gt 0 B₁ with hpos | hneg
          · have hB1_eq : B₁ = (d : ℤ) := by dsimp [d]; omega
            rw [hB1_eq, zpow_natCast, div_pow] at hrat1
            have h := hrat_to_cong (N₁ ^ d) (D₁ ^ d) (pow_pos (hND_pos u₁ w₁).2 d) hND_d_nd
              (Or.inl (by push_cast; exact hrat1))
            push_cast at h; exact h
          · have hB1_eq : B₁ = -(d : ℤ) := by dsimp [d]; omega
            rw [hB1_eq, zpow_neg, zpow_natCast, ← inv_pow, inv_div, div_pow] at hrat1
            have h := hrat_to_cong (N₁ ^ d) (D₁ ^ d) (pow_pos (hND_pos u₁ w₁).2 d) hND_d_nd
              (Or.inr (by push_cast; exact hrat1))
            push_cast at h; exact h
        have hlte := odd_lte_log_bound hp hp2 (hND_pos u₁ w₁).1 (hND_pos u₁ w₁).2 (hND_nd u₁ w₁).1
          hd_pos (hND_cong_p x₁ y₁) (hND_ne u₁ w₁ hv1_ne) hcong1
        have hmax_le : Real.log ((max N₁ D₁ : ℕ) : ℝ) ≤ 6 * (p : ℝ) * L₁ * L₂ := by
          have h1 : Real.log ((max N₁ D₁ : ℕ) : ℝ) ≤ W₁ := by
            rcases le_total N₁ D₁ with h | h
            · rw [max_eq_right h]; exact le_trans (le_max_right _ _) (hND_log u₁ w₁)
            · rw [max_eq_left h]; exact le_trans (le_max_left _ _) (hND_log u₁ w₁)
          linarith only [h1, hW₁_le]
        have hd_le : Real.log (d : ℝ) ≤ 2 * Y := by
          have hd_r : (d : ℝ) ≤ 24 * (B : ℝ) * (p : ℝ) * L₁ * L₂ + 2 := by
            have : (d : ℝ) = |(B₁ : ℝ)| := by
              dsimp [d]; rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
            linarith only [this, hB1_abs]
          have h1 := le_trans (Real.log_le_log (by exact_mod_cast hd_pos) hd_r) hlog_Bmax
          linarith only [h1, hY_pos]
        linarith only [hlte, hmax_le, hd_le]
    have hY_term : 2 * Y ≤ 100 * (p : ℝ) * L₁ * L₂ * Y ^ 3 := by
      have hLL : (1 / 4 : ℝ) ≤ L₁ * L₂ := by nlinarith only [hL₁_gt, hL₂_gt]
      have h1 : (1 : ℝ) ≤ 4 * (p : ℝ) * L₁ * L₂ := by nlinarith only [hp_ge2, hLL]
      have h2 : (1 : ℝ) ≤ Y ^ 2 := by nlinarith only [hY_ge6]
      have h3 : (1 : ℝ) ≤ (4 * (p : ℝ) * L₁ * L₂) * Y ^ 2 := by nlinarith only [h1, h2]
      have h4 := mul_le_mul_of_nonneg_left h3 hY_pos.le
      linarith only [h4, hY_pos]
    have hY3_ge1 : (1 : ℝ) ≤ Y ^ 3 := by
      have h2 : (1 : ℝ) ≤ Y ^ 2 := by nlinarith only [hY_ge6]
      nlinarith only [h2, hY_ge6]
    have hpLL_nn : 0 ≤ (p : ℝ) * L₁ * L₂ := by positivity
    have h6 : 6 * (p : ℝ) * L₁ * L₂ ≤ 6 * (p : ℝ) * L₁ * L₂ * Y ^ 3 := by
      have := mul_le_mul_of_nonneg_left hY3_ge1 hpLL_nn; linarith only [this]
    linarith only [h1log, h6, hY_term, hpLL_nn, hY3_ge1]
  · -- Case B: B₁ ≠ 0 ∧ B₂ ≠ 0 ⇒ 환원 기저로 reduced_padic_two_log_coprime 적용!
    push Not at hzero
    rcases hzero with ⟨hB1_ne, hB2_ne⟩
    -- (N1, D1, N2, D2, c1, c2) 정방향 설정:
    -- 각 i 에 대해 B_i 의 부호에 따라 (N_i, D_i) 를 뒤집어 (N1/D1)^c1 / (N2/D2)^c2 = q₁^(2 b₁) / q₂^(2 b₂) 가 되게!
    set c₁ : ℕ := B₁.natAbs
    set c₂ : ℕ := B₂.natAbs
    have hc₁_pos : 0 < c₁ := Int.natAbs_pos.mpr hB1_ne
    have hc₂_pos : 0 < c₂ := Int.natAbs_pos.mpr hB2_ne
    set N₁_0 : ℕ := if 0 < B₁ then Nof u₁ w₁ else Dof u₁ w₁
    set D₁_0 : ℕ := if 0 < B₁ then Dof u₁ w₁ else Nof u₁ w₁
    set N₂_0 : ℕ := if 0 < B₂ then Dof u₂ w₂ else Nof u₂ w₂
    set D₂_0 : ℕ := if 0 < B₂ then Nof u₂ w₂ else Dof u₂ w₂
    have hND1_0 : 0 < N₁_0 ∧ 0 < D₁_0 ∧ ¬ p ∣ N₁_0 ∧ ¬ p ∣ D₁_0 ∧
        (p : ℤ) ∣ (N₁_0 : ℤ) - (D₁_0 : ℤ) ∧ N₁_0 ≠ D₁_0 ∧
        max (Real.log (N₁_0 : ℝ)) (Real.log (D₁_0 : ℝ)) ≤ W₁ := by
      dsimp [N₁_0, D₁_0]
      split_ifs
      · exact ⟨(hND_pos u₁ w₁).1, (hND_pos u₁ w₁).2, (hND_nd u₁ w₁).1, (hND_nd u₁ w₁).2,
               hND_cong_p x₁ y₁, hND_ne u₁ w₁ hv1_ne, hND_log u₁ w₁⟩
      · exact ⟨(hND_pos u₁ w₁).2, (hND_pos u₁ w₁).1, (hND_nd u₁ w₁).2, (hND_nd u₁ w₁).1,
               by have h := dvd_neg.mpr (hND_cong_p x₁ y₁); rwa [neg_sub] at h,
               (hND_ne u₁ w₁ hv1_ne).symm, by rw [max_comm]; exact hND_log u₁ w₁⟩
    have hND2_0 : 0 < N₂_0 ∧ 0 < D₂_0 ∧ ¬ p ∣ N₂_0 ∧ ¬ p ∣ D₂_0 ∧
        (p : ℤ) ∣ (N₂_0 : ℤ) - (D₂_0 : ℤ) ∧ N₂_0 ≠ D₂_0 ∧
        max (Real.log (N₂_0 : ℝ)) (Real.log (D₂_0 : ℝ)) ≤ W₂ := by
      dsimp [N₂_0, D₂_0]
      split_ifs
      · exact ⟨(hND_pos u₂ w₂).2, (hND_pos u₂ w₂).1, (hND_nd u₂ w₂).2, (hND_nd u₂ w₂).1,
               by have h := dvd_neg.mpr (hND_cong_p x₂ y₂); rwa [neg_sub] at h,
               (hND_ne u₂ w₂ hv2_ne).symm, by rw [max_comm]; exact hND_log u₂ w₂⟩
      · exact ⟨(hND_pos u₂ w₂).1, (hND_pos u₂ w₂).2, (hND_nd u₂ w₂).1, (hND_nd u₂ w₂).2,
               hND_cong_p x₂ y₂, hND_ne u₂ w₂ hv2_ne, hND_log u₂ w₂⟩
    have hrat_0 : ((N₁_0 : ℚ) ^ c₁ * (D₂_0 : ℚ) ^ c₂) / ((D₁_0 : ℚ) ^ c₁ * (N₂_0 : ℚ) ^ c₂) =
        ((q₁ : ℚ) ^ (2 * b₁)) / ((q₂ : ℚ) ^ (2 * b₂)) := by
      have h1 : ((N₁_0 : ℚ) / (D₁_0 : ℚ)) ^ c₁ = ((Nof u₁ w₁ : ℚ) / (Dof u₁ w₁ : ℚ)) ^ B₁ := by
        dsimp [N₁_0, D₁_0, c₁]
        split_ifs with hpos
        · have heq : B₁ = (B₁.natAbs : ℤ) := by omega
          conv_rhs => rw [heq, zpow_natCast]
        · have heq : B₁ = -(B₁.natAbs : ℤ) := by omega
          conv_rhs => rw [heq, zpow_neg, zpow_natCast, ← inv_pow, inv_div]
      have h2 : ((D₂_0 : ℚ) / (N₂_0 : ℚ)) ^ c₂ = ((Nof u₂ w₂ : ℚ) / (Dof u₂ w₂ : ℚ)) ^ B₂ := by
        dsimp [N₂_0, D₂_0, c₂]
        split_ifs with hpos
        · have heq : B₂ = (B₂.natAbs : ℤ) := by omega
          conv_rhs => rw [heq, zpow_natCast]
        · have heq : B₂ = -(B₂.natAbs : ℤ) := by omega
          conv_rhs => rw [heq, zpow_neg, zpow_natCast, ← inv_pow, inv_div]
      rw [hrat_id, ← h1, ← h2, div_pow, div_pow, mul_div_mul_comm]
    -- 합동식: p^m ∣ N₁_0^c₁ * D₂_0^c₂ - D₁_0^c₁ * N₂_0^c₂ (비영!)
    have hcong_0 : (p : ℤ) ^ m ∣ (N₁_0 : ℤ) ^ c₁ * (D₂_0 : ℤ) ^ c₂ - (D₁_0 : ℤ) ^ c₁ * (N₂_0 : ℤ) ^ c₂ := by
      have hnd_den : ¬ p ∣ D₁_0 ^ c₁ * N₂_0 ^ c₂ := by
        intro h
        rcases hp.dvd_mul.mp h with h1 | h2
        · exact hND1_0.2.2.2.1 (hp.dvd_of_dvd_pow h1)
        · exact hND2_0.2.2.1 (hp.dvd_of_dvd_pow h2)
      have h := hrat_to_cong (N₁_0 ^ c₁ * D₂_0 ^ c₂) (D₁_0 ^ c₁ * N₂_0 ^ c₂)
        (Nat.mul_pos (pow_pos hND1_0.2.1 _) (pow_pos hND2_0.1 _)) hnd_den
        (Or.inl (by push_cast; exact hrat_0))
      push_cast at h; exact h
    have hne_0 : N₁_0 ^ c₁ * D₂_0 ^ c₂ ≠ D₁_0 ^ c₁ * N₂_0 ^ c₂ := by
      intro heq
      have hq1 : ((N₁_0 : ℚ) ^ c₁ * (D₂_0 : ℚ) ^ c₂) / ((D₁_0 : ℚ) ^ c₁ * (N₂_0 : ℚ) ^ c₂) = 1 := by
        have hpos : (0 : ℚ) < (D₁_0 : ℚ) ^ c₁ * (N₂_0 : ℚ) ^ c₂ :=
          mul_pos (pow_pos (by exact_mod_cast hND1_0.2.1) _) (pow_pos (by exact_mod_cast hND2_0.1) _)
        rw [div_eq_one_iff_eq hpos.ne']; exact_mod_cast heq
      rw [hq1] at hrat_0
      have hq2_pos : (0 : ℚ) < (q₂ : ℚ) ^ (2 * b₂) := pow_pos (by exact_mod_cast (by omega : 0 < q₂)) _
      have heq_q : (q₁ : ℚ) ^ (2 * b₁) = (q₂ : ℚ) ^ (2 * b₂) :=
        (div_eq_one_iff_eq hq2_pos.ne').mp hrat_0.symm
      exact hq_pow_ne (by exact_mod_cast heq_q)
    -- 공약수 d = gcd(c₁, c₂) 제거 (LTE로 m' = m - v_p(d)!)
    set d : ℕ := c₁.gcd c₂
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left c₂ hc₁_pos
    set c₁' : ℕ := c₁ / d
    set c₂' : ℕ := c₂ / d
    have hc₁_eq : c₁ = c₁' * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left c₁ c₂)).symm
    have hc₂_eq : c₂ = c₂' * d := (Nat.div_mul_cancel (Nat.gcd_dvd_right c₁ c₂)).symm
    have hc₁'_pos : 0 < c₁' := Nat.div_pos (Nat.le_of_dvd hc₁_pos (Nat.gcd_dvd_left c₁ c₂)) hd_pos
    have hc₂'_pos : 0 < c₂' := Nat.div_pos (Nat.le_of_dvd hc₂_pos (Nat.gcd_dvd_right c₁ c₂)) hd_pos
    have hcop' : c₁'.Coprime c₂' := Nat.coprime_div_gcd_div_gcd hd_pos
    set X_0 : ℕ := N₁_0 ^ c₁' * D₂_0 ^ c₂'
    set Y_0 : ℕ := D₁_0 ^ c₁' * N₂_0 ^ c₂'
    have hX0_cong_Y0 : (p : ℤ) ∣ (X_0 : ℤ) - (Y_0 : ℤ) := by
      have h1 : (p : ℤ) ^ 1 ∣ (N₁_0 : ℤ) ^ c₁' - (D₁_0 : ℤ) ^ c₁' := by
        simpa using pow_dvd_pow_sub_pow_int (M := 1) (k := c₁') (by simpa using hND1_0.2.2.2.2.1)
      have h2 : (p : ℤ) ^ 1 ∣ (D₂_0 : ℤ) ^ c₂' - (N₂_0 : ℤ) ^ c₂' := by
        simpa using pow_dvd_pow_sub_pow_int (M := 1) (k := c₂')
          (by simpa [neg_sub] using dvd_neg.mpr hND2_0.2.2.2.2.1)
      have h3 := pow_dvd_mul_sub_mul_int h1 h2
      simpa [X_0, Y_0] using h3
    have hX0_nd : ¬ p ∣ X_0 := by
      intro h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact hND1_0.2.2.1 (hp.dvd_of_dvd_pow h1)
      · exact hND2_0.2.2.2.1 (hp.dvd_of_dvd_pow h2)
    have hX0_ne_Y0 : X_0 ≠ Y_0 := by
      intro heq
      apply hne_0
      calc N₁_0 ^ c₁ * D₂_0 ^ c₂ = X_0 ^ d := by
            dsimp [X_0]; rw [hc₁_eq, hc₂_eq, mul_pow, pow_mul, pow_mul]
        _ = Y_0 ^ d := by rw [heq]
        _ = D₁_0 ^ c₁ * N₂_0 ^ c₂ := by dsimp [Y_0]; rw [hc₁_eq, hc₂_eq, mul_pow, pow_mul, pow_mul]
    have hcong_d : (p : ℤ) ^ m ∣ (X_0 : ℤ) ^ d - (Y_0 : ℤ) ^ d := by
      have h1 : (X_0 : ℤ) ^ d = (N₁_0 : ℤ) ^ c₁ * (D₂_0 : ℤ) ^ c₂ := by
        dsimp [X_0]; rw [hc₁_eq, hc₂_eq]; push_cast; rw [mul_pow, pow_mul, pow_mul]
      have h2 : (Y_0 : ℤ) ^ d = (D₁_0 : ℤ) ^ c₁ * (N₂_0 : ℤ) ^ c₂ := by
        dsimp [Y_0]; rw [hc₁_eq, hc₂_eq]; push_cast; rw [mul_pow, pow_mul, pow_mul]
      rw [h1, h2]; exact hcong_0
    set m' : ℕ := m - d.factorization p
    have hcong_m' : (p : ℤ) ^ m' ∣ (N₁_0 : ℤ) ^ c₁' * (D₂_0 : ℤ) ^ c₂' - (D₁_0 : ℤ) ^ c₁' * (N₂_0 : ℤ) ^ c₂' := by
      have h := odd_lte_sub_gcd hp hp2 hX0_nd hd_pos hX0_cong_Y0 hX0_ne_Y0 hcong_d
      simpa [X_0, Y_0] using h
    -- v_p(d) * lp ≤ log d ≤ 2 * Y
    have hvpd_le : (d.factorization p : ℝ) * lp ≤ 2 * Y := by
      have hpd : p ^ (d.factorization p) ≤ d := Nat.le_of_dvd hd_pos (Nat.ordProj_dvd d p)
      have h1 := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) (by exact_mod_cast hpd : ((p : ℝ) ^ (d.factorization p)) ≤ (d : ℝ))
      rw [Real.log_pow] at h1
      have hd_le_c1 : (d : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast Nat.le_of_dvd hc₁_pos (Nat.gcd_dvd_left c₁ c₂)
      have hc1_le_max : (c₁ : ℝ) ≤ 24 * (B : ℝ) * (p : ℝ) * L₁ * L₂ + 2 := by
        have : (c₁ : ℝ) = |(B₁ : ℝ)| := by
          dsimp [c₁]; rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
        linarith only [this, hB1_abs]
      have h2 := Real.log_le_log (by exact_mod_cast hd_pos) (le_trans hd_le_c1 hc1_le_max)
      have h3 := le_trans h1 (le_trans h2 hlog_Bmax)
      linarith only [h3, hY_pos]
    -- B' = max c₁' c₂' ≤ 24 * B * p * L₁ * L₂ + 2!
    set B' : ℕ := max c₁' c₂'
    have hB'_pos : 1 ≤ B' := le_trans hc₁'_pos (le_max_left _ _)
    have hB'_r : (B' : ℝ) ≤ 24 * (B : ℝ) * (p : ℝ) * L₁ * L₂ := by
      have hc1'_le : (c₁' : ℝ) ≤ 24 * (B : ℝ) * (p : ℝ) * L₁ * L₂ := by
        have h1 : (c₁' : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast Nat.div_le_self c₁ d
        have h2 : (c₁ : ℝ) = |(B₁ : ℝ)| := by
          dsimp [c₁]; rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
        linarith only [h1, h2, hB1_abs]
      have hc2'_le : (c₂' : ℝ) ≤ 24 * (B : ℝ) * (p : ℝ) * L₁ * L₂ := by
        have h1 : (c₂' : ℝ) ≤ (c₂ : ℝ) := by exact_mod_cast Nat.div_le_self c₂ d
        have h2 : (c₂ : ℝ) = |(B₂ : ℝ)| := by
          dsimp [c₂]; rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
        linarith only [h1, h2, hB2_abs]
      rcases le_total c₁' c₂' with h | h
      · rw [show B' = c₂' from max_eq_right h]; exact hc2'_le
      · rw [show B' = c₁' from max_eq_left h]; exact hc1'_le
    -- 공통 호출 헬퍼: 임의의 (n1, d1, n2, d2, e1, e2) with p ∤ e2, n1 ≠ d1 (뒤집어서 d1 < n1!)
    -- 에 대해 reduced_padic_two_log_coprime 을 적용하여 m' * lp ≤ 1200000 * (H1 * H2 / lp) * X_H^3!
    have hcall : ∀ (n1 d1 n2 d2 e1 e2 : ℕ) (wA wB : ℝ),
        0 < n1 → 0 < d1 → 0 < n2 → 0 < d2 →
        ¬ p ∣ n1 → ¬ p ∣ d1 → ¬ p ∣ n2 → ¬ p ∣ d2 →
        (p : ℤ) ∣ (n1 : ℤ) - (d1 : ℤ) → (p : ℤ) ∣ (n2 : ℤ) - (d2 : ℤ) →
        n1 ≠ d1 →
        0 < e1 → 0 < e2 → e1.Coprime e2 → ¬ p ∣ e2 → e1 ≤ B' → e2 ≤ B' →
        n1 ^ e1 * d2 ^ e2 ≠ d1 ^ e1 * n2 ^ e2 →
        (p : ℤ) ^ m' ∣ (n1 : ℤ) ^ e1 * (d2 : ℤ) ^ e2 - (d1 : ℤ) ^ e1 * (n2 : ℤ) ^ e2 →
        max (Real.log (n1 : ℝ)) (Real.log (d1 : ℝ)) ≤ wA →
        max (Real.log (n2 : ℝ)) (Real.log (d2 : ℝ)) ≤ wB →
        (1 / 2 : ℝ) ≤ wA → (1 / 2 : ℝ) ≤ wB → wA * wB ≤ 3 * (p : ℝ) * L₁ * L₂ →
        (m' : ℝ) * lp ≤ (250000000 : ℝ) * (p : ℝ) * L₁ * L₂ * Y ^ 3 := by
      intro n1 d1 n2 d2 e1 e2 wA wB hn1 hd1 hn2 hd2 hndn1 hndd1 hndn2 hndd2
        hc1 hc2 hne1 he1 he2 hcop_e hnde2 he1B he2B hne_e hcong_e hwA hwB hwA_lb hwB_lb hwAB
      -- 필요하면 (n1, d1) 과 (n2, d2) 를 동시에 스왑하여 d1 < n1 확보!
      have hstep : ∀ (a1 b1 a2 b2 : ℕ),
          0 < a1 → 0 < b1 → 0 < a2 → 0 < b2 →
          ¬ p ∣ a1 → ¬ p ∣ b1 → ¬ p ∣ a2 → ¬ p ∣ b2 →
          (p : ℤ) ∣ (a1 : ℤ) - (b1 : ℤ) → (p : ℤ) ∣ (a2 : ℤ) - (b2 : ℤ) →
          b1 < a1 →
          a1 ^ e1 * b2 ^ e2 ≠ b1 ^ e1 * a2 ^ e2 →
          (p : ℤ) ^ m' ∣ (a1 : ℤ) ^ e1 * (b2 : ℤ) ^ e2 - (b1 : ℤ) ^ e1 * (a2 : ℤ) ^ e2 →
          max (Real.log (a1 : ℝ)) (Real.log (b1 : ℝ)) ≤ wA →
          max (Real.log (a2 : ℝ)) (Real.log (b2 : ℝ)) ≤ wB →
          (m' : ℝ) * lp ≤ (250000000 : ℝ) * (p : ℝ) * L₁ * L₂ * Y ^ 3 := by
        intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 hnda1 hndb1 hnda2 hndb2 hca hcb hgt
          hne_ab hcong_ab hwa hwb
        set H1 : ℝ := max (max (Real.log (a1 : ℝ)) (Real.log (b1 : ℝ))) lp
        set H2 : ℝ := max (max (Real.log (a2 : ℝ)) (Real.log (b2 : ℝ))) lp
        have hlt_KL := reduced_padic_two_log_coprime hp hp2 ha1 hb1 ha2 hb2
          hnda1 hndb1 hnda2 hndb2 hca hcb hgt he1 he2 hcop_e hnde2 he1B he2B hne_ab hcong_ab
        set P := mkReducedTwoLogParams hp hB'_pos (le_max_right _ _) (le_max_right _ _)
        have hm'_lp : (m' : ℝ) * lp ≤ ((P.K * P.L : ℕ) : ℝ) * lp := by
          have hm'_le : (m' : ℝ) ≤ ((P.K * P.L : ℕ) : ℝ) := by exact_mod_cast hlt_KL.le
          exact mul_le_mul_of_nonneg_right hm'_le hlp_pos.le
        have hKL_ub := P.hKL_ub
        -- 핵심 비율 상계: H1 * H2 / lp ≤ 6 * p * L₁ * L₂!
        have hH1_le : H1 ≤ max wA lp := max_le_max_right lp hwa
        have hH2_le : H2 ≤ max wB lp := max_le_max_right lp hwb
        have hHH_div : H1 * H2 / lp ≤ 6 * (p : ℝ) * L₁ * L₂ := by
          have h1 : H1 * H2 ≤ max wA lp * max wB lp :=
            mul_le_mul hH1_le hH2_le (le_trans hlp_pos.le (le_max_right _ _)) (le_trans hlp_pos.le (le_max_right _ _))
          have h2 : max wA lp * max wB lp / lp ≤ 6 * (p : ℝ) * L₁ * L₂ := by
            rw [div_le_iff₀ hlp_pos]
            rcases le_total wA lp with hA | hA <;> rcases le_total wB lp with hB | hB
            · rw [max_eq_right hA, max_eq_right hB]
              have hlp_le_p : lp ≤ (p : ℝ) := by linarith only [Real.log_le_sub_one_of_pos (by exact_mod_cast hp.pos : (0 : ℝ) < (p : ℝ))]
              have h4LL : (1 : ℝ) ≤ 4 * L₁ * L₂ := by nlinarith only [hL₁_gt, hL₂_gt]
              have hp4 : (p : ℝ) ≤ 4 * (p : ℝ) * L₁ * L₂ := by
                have := mul_le_mul_of_nonneg_left h4LL (by positivity : (0 : ℝ) ≤ (p : ℝ))
                linarith only [this]
              have hmul := mul_le_mul_of_nonneg_right (le_trans hlp_le_p hp4) hlp_pos.le
              have hp_nn : 0 ≤ (p : ℝ) * L₁ * L₂ * lp := by positivity
              linarith only [hmul, hp_nn]
            · rw [max_eq_right hA, max_eq_left hB]
              have hwB_le : wB ≤ 6 * (p : ℝ) * L₁ * L₂ := by
                have h1 : (1 / 2 : ℝ) * wB ≤ wA * wB := mul_le_mul_of_nonneg_right hwA_lb (by linarith only [hwB_lb])
                linarith only [h1, hwAB]
              have := mul_le_mul_of_nonneg_left hwB_le hlp_pos.le
              linarith only [this]
            · rw [max_eq_left hA, max_eq_right hB]
              have hwA_le : wA ≤ 6 * (p : ℝ) * L₁ * L₂ := by
                have h1 : wA * (1 / 2 : ℝ) ≤ wA * wB := mul_le_mul_of_nonneg_left hwB_lb (by linarith only [hwA_lb])
                linarith only [h1, hwAB]
              have := mul_le_mul_of_nonneg_right hwA_le hlp_pos.le
              linarith only [this]
            · rw [max_eq_left hA, max_eq_left hB]
              have h2lp : (1 : ℝ) ≤ 2 * lp := by linarith only [hlp_gt]
              have := mul_le_mul_of_nonneg_left h2lp (by positivity : 0 ≤ 3 * (p : ℝ) * L₁ * L₂)
              linarith only [hwAB, this]
          exact le_trans (div_le_div_of_nonneg_right h1 hlp_pos.le) h2
        -- 로그 인자 상계: log(B'+2) + log(H1/lp + 2) + log(H2/lp + 2) + 4 ≤ 3 * Y!
        have hX_le : Real.log ((B' : ℝ) + 2) + Real.log (H1 / lp + 2) + Real.log (H2 / lp + 2) + 4 ≤ 3 * Y := by
          have hlogB' : Real.log ((B' : ℝ) + 2) ≤ Y - 2 :=
            le_trans (Real.log_le_log (by positivity) (by linarith only [hB'_r])) hlog_Bmax
          -- H_i / lp + 2 ≤ 15 * p * (L₁ + 2) * (L₂ + 2) ⇒ log ≤ Y - 2!
          have hlogHi : ∀ H : ℝ, 0 ≤ H → H ≤ max (6 * (p : ℝ) * L₁ * L₂) lp →
              Real.log (H / lp + 2) ≤ Y - 2 := by
            intro H hH_nn hH
            have hH_div : H / lp + 2 ≤ 15 * (p : ℝ) * (L₁ + 2) * (L₂ + 2) := by
              have h1 : H / lp ≤ 12 * (p : ℝ) * L₁ * L₂ + 1 := by
                rcases max_choice (6 * (p : ℝ) * L₁ * L₂) lp with hm | hm
                · rw [hm] at hH
                  have hdiv : H / lp ≤ 12 * (p : ℝ) * L₁ * L₂ := by
                    rw [div_le_iff₀ hlp_pos]
                    have : 6 * (p : ℝ) * L₁ * L₂ ≤ 12 * (p : ℝ) * L₁ * L₂ * lp := by
                      have h2lp : (1 : ℝ) ≤ 2 * lp := by linarith only [hlp_gt]
                      have := mul_le_mul_of_nonneg_left h2lp (by positivity : 0 ≤ 6 * (p : ℝ) * L₁ * L₂)
                      linarith only [this]
                    linarith only [hH, this]
                  linarith only [hdiv]
                · rw [hm] at hH
                  have hdiv : H / lp ≤ 1 := (div_le_one hlp_pos).mpr hH
                  have : 0 ≤ 12 * (p : ℝ) * L₁ * L₂ := by positivity
                  linarith only [hdiv, this]
              have hLL : L₁ * L₂ ≤ (L₁ + 2) * (L₂ + 2) := by nlinarith only [hL₁_pos, hL₂_pos]
              have hpLL : (p : ℝ) * L₁ * L₂ ≤ (p : ℝ) * (L₁ + 2) * (L₂ + 2) := by
                have := mul_le_mul_of_nonneg_left hLL (by positivity : 0 ≤ (p : ℝ))
                linarith only [this]
              have h3le : (3 : ℝ) ≤ 3 * (p : ℝ) * (L₁ + 2) * (L₂ + 2) := by
                have h12 : (1 : ℝ) ≤ (L₁ + 2) * (L₂ + 2) := by nlinarith only [hL₁_pos, hL₂_pos]
                nlinarith only [hp_ge2, h12]
              linarith only [h1, hpLL, h3le]
            have hpos_l : 0 < H / lp + 2 := by have : 0 ≤ H / lp := div_nonneg hH_nn hlp_pos.le; linarith only [this]
            have hl := Real.log_le_log hpos_l hH_div
            have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
            have hL12 : 0 < L₁ + 2 := by linarith only [hL₁_pos]
            have hL22 : 0 < L₂ + 2 := by linarith only [hL₂_pos]
            have h15_pos : (0 : ℝ) < 15 := by norm_num
            rw [Real.log_mul (mul_pos (mul_pos h15_pos hp_pos_r) hL12).ne' hL22.ne',
                Real.log_mul (mul_pos h15_pos hp_pos_r).ne' hL12.ne',
                Real.log_mul h15_pos.ne' hp_pos_r.ne'] at hl
            have hlog15 : Real.log (15 : ℝ) < 4 := by
              have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 15) (by norm_num : (15 : ℝ) < 2 ^ 4)
              rw [Real.log_pow] at h; push_cast at h; linarith only [h, Real.log_two_lt_d9]
            have hlogB_nn : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
            dsimp [Y, lp]; linarith only [hl, hlog15, hlogB_nn]
          have hwA_le6 : wA ≤ 6 * (p : ℝ) * L₁ * L₂ := by
            have h1 : wA * (1 / 2 : ℝ) ≤ wA * wB := mul_le_mul_of_nonneg_left hwB_lb (by linarith only [hwA_lb])
            linarith only [h1, hwAB]
          have hwB_le6 : wB ≤ 6 * (p : ℝ) * L₁ * L₂ := by
            have h1 : (1 / 2 : ℝ) * wB ≤ wA * wB := mul_le_mul_of_nonneg_right hwA_lb (by linarith only [hwB_lb])
            linarith only [h1, hwAB]
          have h1 := hlogHi H1 (le_trans hlp_pos.le (le_max_right _ _)) (le_trans hH1_le (max_le_max_right lp hwA_le6))
          have h2 := hlogHi H2 (le_trans hlp_pos.le (le_max_right _ _)) (le_trans hH2_le (max_le_max_right lp hwB_le6))
          linarith only [hlogB', h1, h2]
        exact le_trans hm'_lp (le_trans hKL_ub (by
          have hH1_nn : 0 ≤ H1 / lp := div_nonneg (le_trans hlp_pos.le (le_max_right _ _)) hlp_pos.le
          have hH2_nn : 0 ≤ H2 / lp := div_nonneg (le_trans hlp_pos.le (le_max_right _ _)) hlp_pos.le
          have hnn : 0 ≤ Real.log ((B' : ℝ) + 2) + Real.log (H1 / lp + 2) + Real.log (H2 / lp + 2) + 4 := by
            have h1 : 0 ≤ Real.log ((B' : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B'])
            have h2 : 0 ≤ Real.log (H1 / lp + 2) := Real.log_nonneg (by linarith only [hH1_nn])
            have h3 : 0 ≤ Real.log (H2 / lp + 2) := Real.log_nonneg (by linarith only [hH2_nn])
            linarith only [h1, h2, h3]
          have hcube : (Real.log ((B' : ℝ) + 2) + Real.log (H1 / lp + 2) + Real.log (H2 / lp + 2) + 4) ^ 3 ≤
              27 * Y ^ 3 := by
            calc _ ≤ (3 * Y) ^ 3 := pow_le_pow_left₀ hnn hX_le 3
              _ = 27 * Y ^ 3 := by ring
          have hmul := mul_le_mul hHH_div hcube (pow_nonneg hnn 3) (by positivity)
          have h1 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 1200000)
          have hpLY_nn : 0 ≤ (p : ℝ) * L₁ * L₂ * Y ^ 3 := by positivity
          linarith only [h1, hpLY_nn]))
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · -- n1 < d1 ⇒ (n1, d1) 와 (n2, d2) 를 동시에 뒤집기!
        exact hstep d1 n1 d2 n2 hd1 hn1 hd2 hn2 hndd1 hndn1 hndd2 hndn2
          (by simpa [neg_sub] using dvd_neg.mpr hc1) (by simpa [neg_sub] using dvd_neg.mpr hc2)
          hlt (by simpa [mul_comm] using hne_e.symm)
          (by
            have h := dvd_neg.mpr hcong_e
            have heq : -((n1 : ℤ) ^ e1 * (d2 : ℤ) ^ e2 - (d1 : ℤ) ^ e1 * (n2 : ℤ) ^ e2) =
                (d1 : ℤ) ^ e1 * (n2 : ℤ) ^ e2 - (n1 : ℤ) ^ e1 * (d2 : ℤ) ^ e2 := by ring
            rwa [heq] at h)
          (by rw [max_comm]; exact hwA) (by rw [max_comm]; exact hwB)
      · exact hstep n1 d1 n2 d2 hn1 hd1 hn2 hd2 hndn1 hndd1 hndn2 hndd2
          hc1 hc2 hgt hne_e hcong_e hwA hwB
    -- 이제 p ∤ c₂' 이면 바로 hcall, p ∣ c₂' 이면 p ∤ c₁' 이므로 1 ↔ 2 스왑하여 hcall!
    have hm'_bound : (m' : ℝ) * lp ≤ (250000000 : ℝ) * (p : ℝ) * L₁ * L₂ * Y ^ 3 := by
      by_cases hpc2 : p ∣ c₂'
      · have hnd_c1' : ¬ p ∣ c₁' := fun hpc1 =>
          hp.not_dvd_one (hcop'.gcd_eq_one ▸ Nat.dvd_gcd hpc1 hpc2)
        have hne_swap : N₂_0 ^ c₂' * D₁_0 ^ c₁' ≠ D₂_0 ^ c₂' * N₁_0 ^ c₁' := by
          intro h; apply hX0_ne_Y0; dsimp [X_0, Y_0]; linarith only [h]
        have hcong_swap : (p : ℤ) ^ m' ∣
            (N₂_0 : ℤ) ^ c₂' * (D₁_0 : ℤ) ^ c₁' - (D₂_0 : ℤ) ^ c₂' * (N₁_0 : ℤ) ^ c₁' := by
          have h := dvd_neg.mpr hcong_m'
          have heq : -((N₁_0 : ℤ) ^ c₁' * (D₂_0 : ℤ) ^ c₂' - (D₁_0 : ℤ) ^ c₁' * (N₂_0 : ℤ) ^ c₂') =
              (N₂_0 : ℤ) ^ c₂' * (D₁_0 : ℤ) ^ c₁' - (D₂_0 : ℤ) ^ c₂' * (N₁_0 : ℤ) ^ c₁' := by ring
          rwa [heq] at h
        exact hcall N₂_0 D₂_0 N₁_0 D₁_0 c₂' c₁' W₂ W₁
          hND2_0.1 hND2_0.2.1 hND1_0.1 hND1_0.2.1
          hND2_0.2.2.1 hND2_0.2.2.2.1 hND1_0.2.2.1 hND1_0.2.2.2.1
          hND2_0.2.2.2.2.1 hND1_0.2.2.2.2.1 hND2_0.2.2.2.2.2.1
          hc₂'_pos hc₁'_pos hcop'.symm hnd_c1' (le_max_right _ _) (le_max_left _ _)
          hne_swap hcong_swap hND2_0.2.2.2.2.2.2 hND1_0.2.2.2.2.2.2
          hW₂_ge hW₁_ge (by linarith only [hW_prod_p])
      · exact hcall N₁_0 D₁_0 N₂_0 D₂_0 c₁' c₂' W₁ W₂
          hND1_0.1 hND1_0.2.1 hND2_0.1 hND2_0.2.1
          hND1_0.2.2.1 hND1_0.2.2.2.1 hND2_0.2.2.1 hND2_0.2.2.2.1
          hND1_0.2.2.2.2.1 hND2_0.2.2.2.2.1 hND1_0.2.2.2.2.2.1
          hc₁'_pos hc₂'_pos hcop' hpc2 (le_max_left _ _) (le_max_right _ _)
          hX0_ne_Y0 hcong_m' hND1_0.2.2.2.2.2.2 hND2_0.2.2.2.2.2.2
          hW₁_ge hW₂_ge hW_prod_p
    -- m ≤ m' + d.factorization p ⇒ m * lp ≤ m' * lp + v_p(d) * lp ≤ 200000000 * p * L₁ * L₂ * Y^3!
    have hm_le : (m : ℝ) * lp ≤ (m' : ℝ) * lp + (d.factorization p : ℝ) * lp := by
      have hnat : m ≤ m' + d.factorization p := by dsimp [m']; omega
      have hr : (m : ℝ) ≤ (m' : ℝ) + (d.factorization p : ℝ) := by exact_mod_cast hnat
      have := mul_le_mul_of_nonneg_right hr hlp_pos.le
      linarith only [this]
    have hY_term : 2 * Y ≤ 100 * (p : ℝ) * L₁ * L₂ * Y ^ 3 := by
      have hLL : (1 / 4 : ℝ) ≤ L₁ * L₂ := by nlinarith only [hL₁_gt, hL₂_gt]
      have h1 : (1 : ℝ) ≤ 4 * (p : ℝ) * L₁ * L₂ := by nlinarith only [hp_ge2, hLL]
      have h2 : (1 : ℝ) ≤ Y ^ 2 := by nlinarith only [hY_ge6]
      have h3 : (1 : ℝ) ≤ (4 * (p : ℝ) * L₁ * L₂) * Y ^ 2 := by nlinarith only [h1, h2]
      have h4 := mul_le_mul_of_nonneg_left h3 hY_pos.le
      linarith only [h4, hY_pos]
    have hpos_rhs : 0 ≤ (p : ℝ) * L₁ * L₂ * Y ^ 3 := by positivity
    calc (m : ℝ) * lp
        ≤ (m' : ℝ) * lp + (d.factorization p : ℝ) * lp := hm_le
      _ ≤ (250000000 : ℝ) * (p : ℝ) * L₁ * L₂ * Y ^ 3 + 2 * Y := add_le_add hm'_bound hvpd_le
      _ ≤ (250000000 : ℝ) * (p : ℝ) * L₁ * L₂ * Y ^ 3 + 100 * (p : ℝ) * L₁ * L₂ * Y ^ 3 :=
          add_le_add le_rfl hY_term
      _ = 250000100 * ((p : ℝ) * L₁ * L₂ * Y ^ 3) := by ring
      _ ≤ 300000000 * ((p : ℝ) * L₁ * L₂ * Y ^ 3) :=
          mul_le_mul_of_nonneg_right (by norm_num) hpos_rhs
      _ = (300000000 : ℝ) * (p : ℝ) * L₁ * L₂ * Y ^ 3 := by ring

/-- **정리 23.4 (선형 `p¹` 무조건부 `p`-진 2-로그 정리 — 차형 `q₁^b₁ - q₂^b₂`)**. -/
theorem reduced_padic_two_log_bound_diff {p q₁ q₂ b₁ b₂ B m : ℕ}
    (hp : p.Prime) (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hcop_q : q₁.Coprime q₂)
    (hnd₁ : ¬ p ∣ q₁) (hnd₂ : ¬ p ∣ q₂)
    (hb₁_pos : 0 < b₁) (hb₂_pos : 0 < b₂) (hb₁_le : b₁ ≤ B) (hb₂_le : b₂ ≤ B)
    (hcong : (p : ℤ) ^ m ∣ (q₁ : ℤ) ^ b₁ - (q₂ : ℤ) ^ b₂) :
    (m : ℝ) * Real.log (p : ℝ) ≤
      (300000000 : ℝ) * (p : ℝ) * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) *
        (Real.log ((B : ℝ) + 2) + Real.log (p : ℝ) +
          Real.log (Real.log (q₁ : ℝ) + 2) + Real.log (Real.log (q₂ : ℝ) + 2) + 6) ^ 3 := by
  have hsq : (p : ℤ) ^ m ∣ (q₁ : ℤ) ^ (2 * b₁) - (q₂ : ℤ) ^ (2 * b₂) := by
    have heq : (q₁ : ℤ) ^ (2 * b₁) - (q₂ : ℤ) ^ (2 * b₂) =
        ((q₁ : ℤ) ^ b₁ - (q₂ : ℤ) ^ b₂) * ((q₁ : ℤ) ^ b₁ + (q₂ : ℤ) ^ b₂) := by
      rw [mul_comm 2 b₁, mul_comm 2 b₂, pow_mul, pow_mul]; ring
    rw [heq]; exact dvd_mul_of_dvd_left hcong _
  exact reduced_padic_two_log_bound_sq hp hq₁ hq₂ hcop_q hnd₁ hnd₂ hb₁_pos hb₂_pos hb₁_le hb₂_le hsq

/-- **정리 23.5 (선형 `p¹` 무조건부 `p`-진 2-로그 정리 — 합형 `q₁^b₁ + q₂^b₂`)**. -/
theorem reduced_padic_two_log_bound_sum {p q₁ q₂ b₁ b₂ B m : ℕ}
    (hp : p.Prime) (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hcop_q : q₁.Coprime q₂)
    (hnd₁ : ¬ p ∣ q₁) (hnd₂ : ¬ p ∣ q₂)
    (hb₁_pos : 0 < b₁) (hb₂_pos : 0 < b₂) (hb₁_le : b₁ ≤ B) (hb₂_le : b₂ ≤ B)
    (hcong : (p : ℤ) ^ m ∣ (q₁ : ℤ) ^ b₁ + (q₂ : ℤ) ^ b₂) :
    (m : ℝ) * Real.log (p : ℝ) ≤
      (300000000 : ℝ) * (p : ℝ) * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) *
        (Real.log ((B : ℝ) + 2) + Real.log (p : ℝ) +
          Real.log (Real.log (q₁ : ℝ) + 2) + Real.log (Real.log (q₂ : ℝ) + 2) + 6) ^ 3 := by
  have hsq : (p : ℤ) ^ m ∣ (q₁ : ℤ) ^ (2 * b₁) - (q₂ : ℤ) ^ (2 * b₂) := by
    have heq : (q₁ : ℤ) ^ (2 * b₁) - (q₂ : ℤ) ^ (2 * b₂) =
        ((q₁ : ℤ) ^ b₁ + (q₂ : ℤ) ^ b₂) * ((q₁ : ℤ) ^ b₁ - (q₂ : ℤ) ^ b₂) := by
      rw [mul_comm 2 b₁, mul_comm 2 b₂, pow_mul, pow_mul]; ring
    rw [heq]; exact dvd_mul_of_dvd_left hcong _
  exact reduced_padic_two_log_bound_sq hp hq₁ hq₂ hcop_q hnd₁ hnd₂ hb₁_pos hb₂_pos hb₁_le hb₂_le hsq

end AbcResearch
