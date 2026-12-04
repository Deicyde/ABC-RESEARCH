import Mathlib
import AbcResearch.AbcBounds.SymmetricMaxPrimeMinimaxAbcAndHeckeCongruenceDivisibility
import AbcResearch.Geometry.GenusTwoKummerSurfaceDuplicationAndCanonicalHeight
import AbcResearch.Geometry.GenusTwoBiquadraticParallelogramAndLangLowerBound
import AbcResearch.Geometry.GenusTwoSqrtFiveKummerIsogenyAndFiveDescent

/-!
# 모듈 100: 가중 Brandt 격자 정확 합동지수·다변수 Ribet–Hecke 합동이데알 가분성 정리 및
# 종수-2 Kummer 곡면 $\widetilde{\mathcal{K}}_{5, d}(\mathbb{Z}[\phi])$ 위의 황금비 쌍이차 탑과 정확한 $\frac{3}{2}, \frac{7}{2}$ 높이 법칙

본 제100호 마일스톤 모듈은 `AbcConjecture`의 두 핵심 최전선(트랙 B: 초특이 Brandt–Hecke 합동이데알,
트랙 A: 종수-2 실곱셈 Kummer 곡면 $\widetilde{\mathcal{K}}_{5, d}$)을 동시에 돌파한다:

## 제1부 (트랙 B): 정확한 가중 격자 지수 및 다변수 Ribet–Hecke 합동이데알 가분성

모듈 95에서는 단일 Hecke 연산자의 단순 고유값에 대해 $\|v\|_w^2 \mid L_w \cdot \gcd_s |\chi_{T_s}'(a_s)|$을
증명했으나, 이에는 (1) 각 $T_s$의 단순성 가정, (2) 중복도 오염, (3) $L_w = \operatorname{lcm}(w_i)$ 인자가 남아 있었다.
본 모듈에서는 이를 모두 제거하는 **정확한 다변수 Ribet–Hecke 합동이데알 정리**를 증명한다:

1. **정확한 가중 격자 직교여공간 지수 정리** (`weighted_lattice_orthogonal_index_exact`):
   임의의 양의 가중치 $w_i > 0$과 비영 벡터 $v \in \mathbb{Z}^n$에 대해 $g_w(v) := \gcd_i |w_i v_i|$,
   $m_w(v) := \|v\|_w^2 / g_w(v)$라 두면, 직교여공간 $M^\perp = \{y \in \mathbb{Z}^n : \langle y, v \rangle_w = 0\}$에 대해
   $[\mathbb{Z}^n : \mathbb{Z} v \oplus M^\perp] = m_w(v)$가 정확히 성립한다.
2. **단순성 가정 없는 다변수 Hecke 소멸자 가분성** (`multivariate_hecke_annihilator_dvd_weighted_index`):
   임의의 정수 행렬 족 $T_1, \dots, T_k$가 공통 원시 고유벡터 $v$ ($T_r v = a_r v$)를 가질 때,
   $M^\perp$를 소멸시키는 **임의의 다변수 정수 다항식** $P \in \mathbb{Z}[X_1, \dots, X_k]$
   ($P(T_1, \dots, T_k)|_{M^\perp} = 0$, 최소다항식 및 임의의 선형결합 포함!)에 대해:
   $$\frac{\|v\|_w^2}{\gcd_i |w_i v_i|} \;=\; m_w(v) \;\Big|\; P(a_1, \dots, a_k)!$$
3. **정확한 Ribet–Hecke 합동이데알 생성원 $r_{\mathbb{T}}(v)$ & `AbcConjecture` 브리지**
   (`hecke_congruence_ideal_generator_and_abc_bridge`, `explicit_multivariate_collapse_over_single_charpoly`):
   - 합동이데알 $I_{\mathrm{cong}}(T, v) = \{P(a) : P(T)|_{M^\perp} = 0\} \trianglelefteq \mathbb{Z}$의
     정준 생성원 $r_{\mathbb{T}}(v)$가 $m_w(v) \mid r_{\mathbb{T}}(v)$ 및 모든 소멸자 $P$에 대해
     $r_{\mathbb{T}}(v) \mid P(a)$를 만족함을 증명한다.
   - 단 $g_w(v_E) \cdot r_{\mathbb{T}}(v_E) / \langle f_E, f_E \rangle \le K_\varepsilon \operatorname{rad}(abc)^{1+\varepsilon}$이면
     **단일 연산자 단순성 가정 없이** 완전 `AbcConjecture`가 함의된다!
   - 또한 모든 단일 특성다항식 도함수가 $0$으로 붕괴($\chi_{T_1}'(a_1) = \chi_{T_2}'(a_2) = 0$)하는 명시적 가환 행렬 쌍에서도
     다변수 선형결합 소멸자가 $r_{\mathbb{T}}(v)$를 정확히 복원함을 증명한다.

## 제2부 (트랙 A): 종수-2 Kummer 곡면 $\widetilde{\mathcal{K}}_{5, d}(\mathbb{Z}[\phi])$ 위의 황금비 쌍이차 탑과 정확한 $\frac{3}{2}, \frac{7}{2}$ 높이 법칙

모듈 96(추상적 실곱셈), 모듈 98(10개 쌍이차 덧셈 형식), 모듈 99(차수-5 $[\sqrt{5}]$ 자기동형사상)을
**매개변수 없는 정확한 대수 항등식**으로 하나로 결합한다:

4. **황금비–$[\sqrt{5}]$ 정확한 쌍이차 항등식** (`goldenRatio_biquadratic_sqrtFive_exact`):
   $\phi^2 + \phi - 1 = 0$, $\bar\phi = -1 - \phi$, $u^2 + 4 d t^5 = 1$을 만족하는 임의의 가환환 $R$ 위에서
   16개 모든 쌍 $(i, j)$에 대해:
   $$w(P)_i \cdot \widetilde{\mu}_{5, d}(w(P))_j + w(P)_j \cdot \widetilde{\mu}_{5, d}(w(P))_i
     \;=\; d \cdot B_{ij}\bigl(d,\, w(\phi(P)),\, w(\bar\phi(P))\bigr)!$$
5. **닫힌 형식의 제2 황금비 점 $w(\phi^2(P))$ 및 정확한 쌍이차 덧셈 법칙**
   (`goldenRatio_square_kummerPoint_and_biquadratic_exact`):
   $$w(\phi^2(P)) = \bigl(5(1 - \phi) d t^4,\; -1 + (4 - 5\phi) d t^5,\; (1 - \phi) t (1 + d t^5),\;
     -2\phi t^2 + (-5 + 8\phi) d t^7\bigr)$$
   이 $\widetilde{\mathcal{K}}_{5, d}$ 위에 항등적으로 놓이며, 모든 16개 쌍에서
   $$d \cdot \bigl(w(\bar\phi(P))_i \cdot w(\phi^2(P))_j + w(\bar\phi(P))_j \cdot w(\phi^2(P))_i\bigr)
     \;=\; B_{ij}\bigl(d,\, w(\phi(P)),\, w(P)\bigr)$$
   을 만족함을 증명한다.
6. **$\widetilde{\mathcal{K}}_{5, d}$ 위에서의 정확한 $\frac{3}{2}$ 및 $\frac{7}{2}$ Lucas 표준 높이 & 무조건적 $\mathbb{Q}(\sqrt{5})$ 소박 높이 샌드위치**
   (`goldenRatio_realMult_exact_lucas_heights_on_kummer`,
   `unconditional_goldenRatio_quadraticField_naiveHeight_exact_sandwich`):
   - 평행사변형 법칙과 모듈 99의 고유값-5 법칙 $\hat{h}_{5, d}(\widetilde{\mu}_{5, d}(w)) = 5 \hat{h}_{5, d}(w)$을 결합하여
     $H(w(\phi(P))) = \frac{3}{2} \hat{h}_{5, d}(w_{\mathbb{Z}}(P))$, $H(w(\phi^2(P))) = \frac{7}{2} \hat{h}_{5, d}(w_{\mathbb{Z}}(P))$을
     단 3줄로 유도한다.
   - 나아가 수체 $K = \mathbb{Q}(\sqrt{5})$ 위의 구체적인 갈루아-대칭 비틀림-불변 소박 높이 $h^{\mathrm{tw}}_{K, d}$를 정의하고,
     모든 5제곱-인수-자유 $d \ge 1$과 모든 $(u, t) \in C_{5, d}(\mathbb{Q})$ ($t > 0$)에 대해 극한을 취하기 전($n = 0$)부터
     **정확히 황금비 로그 $\log\frac{1+\sqrt{5}}{2} \approx 0.4812$ 이내**로 $\frac{3}{2}$ 법칙이 무조건적으로 성립함을 증명한다:
     $$\frac{3}{2}\, h^{\mathrm{tw}}_d(w_{\mathbb{Z}}(P))
       \;\le\; h^{\mathrm{tw}}_{K, d}\bigl(w_{\mathcal{O}_K}(\phi(P))\bigr)
       \;\le\; \frac{3}{2}\, h^{\mathrm{tw}}_d(w_{\mathbb{Z}}(P)) + \log\!\left(\frac{1 + \sqrt{5}}{2}\right)!$$
-/

namespace AbcResearch.RibetHeckeCongruenceIdealAndGoldenRatioKummerTower

open AbcResearch
open AbcResearch.GenusTwoKummerSurfaceDuplicationAndCanonicalHeight
open AbcResearch.GenusTwoBiquadraticParallelogramAndLangLowerBound
open AbcResearch.GenusTwoSqrtFiveKummerIsogenyAndFiveDescent

/-! ## 제1부 (트랙 B): 정확한 가중 Brandt 격자 지수 및 다변수 Ribet–Hecke 합동이데알 정리 -/

/-- 가중 격자 내적 $\langle x, y \rangle_w := \sum_{i=1}^n w_i x_i y_i$. -/
def weightedInner {n : ℕ} (w x y : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, w i * x i * y i

/-- 가중 제곱노름 $\|v\|_w^2 := \sum_{i=1}^n w_i v_i^2$. -/
def weightedSqNorm {n : ℕ} (w v : Fin n → ℤ) : ℤ :=
  weightedInner w v v

/-- 가중 내용량 $g_w(v) := \gcd_i |w_i v_i| \in \mathbb{N}$. -/
def weightedContent {n : ℕ} (w v : Fin n → ℤ) : ℕ :=
  Finset.univ.gcd (fun i : Fin n => (w i * v i).natAbs)

/-- 정확한 가중 격자 합동지수 $m_w(v) := \|v\|_w^2 / g_w(v) \in \mathbb{N}$. -/
def weightedLatticeIndex {n : ℕ} (w v : Fin n → ℤ) : ℕ :=
  (weightedSqNorm w v).natAbs / weightedContent w v

/-- 유한 집합 위의 정수 Bézout 선형결합 보조정리:
임의의 $f : \mathrm{Fin}\, n \to \mathbb{Z}$와 $s \subseteq \mathrm{Fin}\, n$에 대해
$\sum_{i \in s} f(i) x(i) = \gcd_{i \in s} |f(i)|$인 $x$가 존재한다. -/
lemma exists_finset_gcd_bezout {n : ℕ} (f : Fin n → ℤ) (s : Finset (Fin n)) :
    ∃ x : Fin n → ℤ, (∀ i, i ∉ s → x i = 0) ∧
      ∑ i ∈ s, f i * x i = ((s.gcd (fun i => (f i).natAbs) : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ => rfl, by simp⟩
  | @insert a s' ha ih =>
    rcases ih with ⟨x', hx'_out, hx'_sum⟩
    set g' : ℕ := s'.gcd (fun i => (f i).natAbs)
    have hbez : (Nat.gcd (f a).natAbs g' : ℤ) =
        ((f a).natAbs : ℤ) * Nat.gcdA (f a).natAbs g' +
        (g' : ℤ) * Nat.gcdB (f a).natAbs g' :=
      Nat.gcd_eq_gcd_ab (f a).natAbs g'
    -- Adjust sign so `f a * c_a = (f a).natAbs * gcdA`:
    set sgn : ℤ := if 0 ≤ f a then 1 else -1
    have hsgn : f a * sgn = ((f a).natAbs : ℤ) := by
      dsimp only [sgn]
      split_ifs with h
      · rw [mul_one, Int.natAbs_of_nonneg h]
      · push Not at h
        have hneg : ((f a).natAbs : ℤ) = -f a := by
          have := Int.ofNat_natAbs_of_nonpos h.le; omega
        rw [hneg]; ring
    set ca : ℤ := sgn * Nat.gcdA (f a).natAbs g'
    set cb : ℤ := Nat.gcdB (f a).natAbs g'
    refine ⟨fun i => if i = a then ca else cb * x' i, fun i hi => ?_, ?_⟩
    · have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a s')
      have his : i ∉ s' := fun h => hi (Finset.mem_insert_of_mem h)
      simp [hia, hx'_out i his]
    · have hgi : (insert a s').gcd (fun i => (f i).natAbs) = Nat.gcd (f a).natAbs g' := by
        rw [Finset.gcd_insert]; rfl
      rw [Finset.sum_insert ha, hgi]
      have hfirst : f a * (if a = a then ca else cb * x' a) =
          ((f a).natAbs : ℤ) * Nat.gcdA (f a).natAbs g' := by
        simp only [ite_true, ca, ← mul_assoc, hsgn]
      have hrest : ∑ i ∈ s', f i * (if i = a then ca else cb * x' i) = (g' : ℤ) * cb := by
        have hcongr : ∑ i ∈ s', f i * (if i = a then ca else cb * x' i) =
            cb * ∑ i ∈ s', f i * x' i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          simp only [hia, ite_false]; ring
        rw [hcongr, hx'_sum]; dsimp only [g']; ring
      rw [hfirst, hrest]
      linarith only [hbez]

/-- **주 정리 100.1 (`weighted_lattice_orthogonal_index_exact` — 가중 격자 직교여공간 정확 지수 정리)**:
양의 가중치 $w_i > 0$과 비영 정수 벡터 $v \in \mathbb{Z}^n$에 대해 $g = g_w(v) = \gcd_i |w_i v_i|$,
$m = m_w(v) = \|v\|_w^2 / g$라 두면:
1. $0 < g$, $0 < \|v\|_w^2$, $g \mid \|v\|_w^2$, $1 \le m$, 그리고 $g \cdot m = \|v\|_w^2$.
2. Bézout 증인 $x_0 \in \mathbb{Z}^n$이 존재하여 $\langle x_0, v \rangle_w = g$이고,
   $y_0 := m \cdot x_0 - v$는 정확히 직교여공간 $M^\perp$에 속한다($\langle y_0, v \rangle_w = 0$).
3. 임의의 $x \in \mathbb{Z}^n$에 대해 $m \cdot x \in \mathbb{Z} v + M^\perp$이며,
   정확히 $k \cdot x_0 \in \mathbb{Z} v + M^\perp \iff (m : \mathbb{Z}) \mid k$이다! -/
theorem weighted_lattice_orthogonal_index_exact
    {n : ℕ} (w : Fin n → ℤ) (hw_pos : ∀ i, 0 < w i)
    (v : Fin n → ℤ) (hv_ne : v ≠ 0) :
    let g := weightedContent w v
    let m := weightedLatticeIndex w v
    (0 < g ∧ 0 < weightedSqNorm w v ∧ (g : ℤ) ∣ weightedSqNorm w v ∧ 1 ≤ m ∧
      (g : ℤ) * (m : ℤ) = weightedSqNorm w v) ∧
    (∃ x₀ : Fin n → ℤ,
      weightedInner w x₀ v = (g : ℤ) ∧
      weightedInner w (fun i => (m : ℤ) * x₀ i - v i) v = 0 ∧
      (∀ k : ℤ, (∃ c : ℤ, ∃ y : Fin n → ℤ, weightedInner w y v = 0 ∧
        (fun i => k * x₀ i) = (fun i => c * v i + y i)) ↔ (m : ℤ) ∣ k)) ∧
    (∀ x : Fin n → ℤ, ∃ c : ℤ, ∃ y : Fin n → ℤ, weightedInner w y v = 0 ∧
      (fun i => (m : ℤ) * x i) = (fun i => c * v i + y i)) := by
  intro g m
  have hex_i : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h; push_neg at h; exact hv_ne (funext h)
  rcases hex_i with ⟨i₀, hi₀⟩
  have hsq_pos : 0 < weightedSqNorm w v := by
    have hterm_pos : 0 < w i₀ * v i₀ * v i₀ := by
      have hv2 : 0 < v i₀ * v i₀ := mul_self_pos.mpr hi₀
      have h1 : w i₀ * v i₀ * v i₀ = w i₀ * (v i₀ * v i₀) := by ring
      rw [h1]; exact mul_pos (hw_pos i₀) hv2
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ w i * v i * v i := fun i _ => by
      have : w i * v i * v i = w i * (v i * v i) := by ring
      rw [this]; exact mul_nonneg (hw_pos i).le (mul_self_nonneg _)
    have hle : w i₀ * v i₀ * v i₀ ≤ ∑ i ∈ Finset.univ, w i * v i * v i :=
      Finset.single_le_sum hnn (Finset.mem_univ i₀)
    exact lt_of_lt_of_le hterm_pos hle
  have hg_pos : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro hg0
    have hd := Finset.gcd_dvd (Finset.mem_univ i₀) (f := fun i : Fin n => (w i * v i).natAbs)
    change g ∣ (w i₀ * v i₀).natAbs at hd
    rw [hg0, zero_dvd_iff, Int.natAbs_eq_zero] at hd
    exact mul_ne_zero (hw_pos i₀).ne' hi₀ hd
  have hg_dvd_inner : ∀ x : Fin n → ℤ, (g : ℤ) ∣ weightedInner w x v := by
    intro x
    unfold weightedInner
    refine Finset.dvd_sum fun i _ => ?_
    have hd_nat : g ∣ (w i * v i).natAbs :=
      Finset.gcd_dvd (Finset.mem_univ i) (f := fun j : Fin n => (w j * v j).natAbs)
    have hd_int : (g : ℤ) ∣ w i * v i := Int.natCast_dvd.mpr hd_nat
    have hre : w i * x i * v i = (w i * v i) * x i := by ring
    rw [hre]; exact dvd_mul_of_dvd_left hd_int _
  have hg_dvd_sq : (g : ℤ) ∣ weightedSqNorm w v := hg_dvd_inner v
  have hg_dvd_sq_nat : g ∣ (weightedSqNorm w v).natAbs := Int.natCast_dvd.mp hg_dvd_sq
  have hgm_nat : g * m = (weightedSqNorm w v).natAbs := Nat.mul_div_cancel' hg_dvd_sq_nat
  have hgm_int : (g : ℤ) * (m : ℤ) = weightedSqNorm w v := by
    have hcast : ((g * m : ℕ) : ℤ) = ((weightedSqNorm w v).natAbs : ℤ) := by exact_mod_cast hgm_nat
    rw [Nat.cast_mul, Int.natAbs_of_nonneg hsq_pos.le] at hcast
    exact hcast
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hgm_int; simp at hgm_int; omega
  -- Construct Bézout witness `x₀` with `weightedInner w x₀ v = g`!
  obtain ⟨x₀, _, hx₀_sum⟩ := exists_finset_gcd_bezout (fun i => w i * v i) Finset.univ
  have hx₀_inner : weightedInner w x₀ v = (g : ℤ) := by
    have hrew : weightedInner w x₀ v = ∑ i ∈ Finset.univ, (w i * v i) * x₀ i := by
      unfold weightedInner; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, hx₀_sum]; rfl
  have hy₀_perp : weightedInner w (fun i => (m : ℤ) * x₀ i - v i) v = 0 := by
    have hlin : weightedInner w (fun i => (m : ℤ) * x₀ i - v i) v =
        (m : ℤ) * weightedInner w x₀ v - weightedSqNorm w v := by
      unfold weightedSqNorm weightedInner
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hlin, hx₀_inner, ← hgm_int]; ring
  refine ⟨⟨hg_pos, hsq_pos, hg_dvd_sq, hm_pos, hgm_int⟩, ⟨x₀, hx₀_inner, hy₀_perp, fun k => ?_⟩, fun x => ?_⟩
  · constructor
    · rintro ⟨c, y, hy, hxy⟩
      have hinner : weightedInner w (fun i => k * x₀ i) v =
          c * weightedSqNorm w v + weightedInner w y v := by
        rw [hxy]
        unfold weightedSqNorm weightedInner
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hlhs : weightedInner w (fun i => k * x₀ i) v = k * (g : ℤ) := by
        rw [← hx₀_inner]
        unfold weightedInner; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hlhs, hy, add_zero, ← hgm_int] at hinner
      have hg_ne : (g : ℤ) ≠ 0 := by omega
      have hkm : k = c * (m : ℤ) := by
        have : (g : ℤ) * k = (g : ℤ) * (c * (m : ℤ)) := by linarith only [hinner]
        exact mul_left_cancel₀ hg_ne this
      exact ⟨c, by linarith only [hkm]⟩
    · rintro ⟨c, rfl⟩
      refine ⟨c, fun i => c * ((m : ℤ) * x₀ i - v i), ?_, funext fun i => by ring⟩
      have hlin : weightedInner w (fun i => c * ((m : ℤ) * x₀ i - v i)) v =
          c * weightedInner w (fun i => (m : ℤ) * x₀ i - v i) v := by
        unfold weightedInner; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hlin, hy₀_perp, mul_zero]
  · obtain ⟨c, hc⟩ := hg_dvd_inner x
    refine ⟨c, fun i => (m : ℤ) * x i - c * v i, ?_, funext fun i => by ring⟩
    have hlin : weightedInner w (fun i => (m : ℤ) * x i - c * v i) v =
        (m : ℤ) * weightedInner w x v - c * weightedSqNorm w v := by
      unfold weightedSqNorm weightedInner
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hlin, hc, ← hgm_int]; ring

/-- 유한 행렬 족 $T_0, \dots, T_{k-1}$ 위의 다변수 단항식 행렬곱 $\prod_{r=0}^{k-1} T_r^{d_r}$. -/
def mvMonomialMat {k n : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) ℤ) (d : Fin k →₀ ℕ) :
    Matrix (Fin n) (Fin n) ℤ :=
  ((List.finRange k).map (fun r => (T r) ^ (d r))).prod

/-- 유한 행렬 족 위의 다변수 정수 다항식 평가 $P(T_0, \dots, T_{k-1}) \in M_n(\mathbb{Z})$. -/
noncomputable def mvEvalMat {k n : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) ℤ)
    (P : MvPolynomial (Fin k) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  ∑ d ∈ P.support, (P.coeff d) • mvMonomialMat T d

private lemma mulVec_smul_vec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (c : ℤ) (v : Fin n → ℤ) :
    A.mulVec (c • v) = c • A.mulVec v := by
  ext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma matrix_pow_mulVec_eig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (a : ℤ) (v : Fin n → ℤ)
    (heig : A.mulVec v = a • v) (e : ℕ) :
    (A ^ e).mulVec v = (a ^ e) • v := by
  induction e with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, mulVec_smul_vec, heig, smul_smul, pow_succ', mul_comm]

private lemma list_prod_mulVec_eig {n : ℕ} (v : Fin n → ℤ) :
    ∀ (L : List (Matrix (Fin n) (Fin n) ℤ × ℤ)),
      (∀ p ∈ L, p.1.mulVec v = p.2 • v) →
      (L.map Prod.fst).prod.mulVec v = (L.map Prod.snd).prod • v := by
  intro L hL
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hL hd (List.mem_cons_self ..)
    have htl := ih (fun p hp => hL p (List.mem_cons_of_mem _ hp))
    rw [← Matrix.mulVec_mulVec, htl, mulVec_smul_vec, hhd, smul_smul, mul_comm]

lemma mvEvalMat_mulVec_eig {k n : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) ℤ)
    (a : Fin k → ℤ) (v : Fin n → ℤ) (heig : ∀ r : Fin k, (T r).mulVec v = (a r) • v)
    (P : MvPolynomial (Fin k) ℤ) :
    (mvEvalMat T P).mulVec v = (MvPolynomial.eval a P) • v := by
  have hmon : ∀ d : Fin k →₀ ℕ,
      (mvMonomialMat T d).mulVec v = (∏ r : Fin k, (a r) ^ (d r)) • v := by
    intro d
    set L := (List.finRange k).map (fun r => ((T r) ^ (d r), (a r) ^ (d r)))
    have hL : ∀ p ∈ L, p.1.mulVec v = p.2 • v := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨r, _, rfl⟩
      exact matrix_pow_mulVec_eig (T r) (a r) v (heig r) (d r)
    have h1 := list_prod_mulVec_eig v L hL
    have hfst : L.map Prod.fst = (List.finRange k).map (fun r => (T r) ^ (d r)) := by
      simp [L, List.map_map, Function.comp_def]
    have hsnd : (L.map Prod.snd).prod = ∏ r : Fin k, (a r) ^ (d r) := by
      have : L.map Prod.snd = (List.finRange k).map (fun r => (a r) ^ (d r)) := by
        simp [L, List.map_map, Function.comp_def]
      rw [this, ← Fin.prod_univ_def]
    rw [hfst, hsnd] at h1
    exact h1
  ext i
  unfold mvEvalMat
  simp only [Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have heval : MvPolynomial.eval a P = ∑ d ∈ P.support, P.coeff d * ∏ r : Fin k, (a r) ^ (d r) := by
    rw [MvPolynomial.eval_eq']
  rw [heval, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hd := congrFun (hmon d) i
  simp only [Pi.smul_apply, smul_eq_mul] at hd
  rw [hd]; ring

/-- **주 정리 100.2 (`multivariate_hecke_annihilator_dvd_weighted_index` — 단순성 가정 없는 다변수 Hecke 소멸자 가분성!!)**:
양의 가중치 $w_i > 0$, 원시 정수 벡터 $v \in \mathbb{Z}^n$ ($\exists u, \sum u_i v_i = 1$), 그리고
공통 고유벡터 $v$ ($T_r v = a_r v$)를 갖는 임의의 정수 행렬 족 $T_0, \dots, T_{k-1}$에 대해,
직교여공간 $M^\perp$를 소멸시키는 **임의의 다변수 정수 다항식** $P \in \mathbb{Z}[X_0, \dots, X_{k-1}]$
(단일 연산자 특성다항식 도함수뿐만 아니라 최소다항식, 선형결합, 곱 등 전부 포함!)는
정확한 격자 합동지수 $m_w(v) = \|v\|_w^2 / g_w(v)$로 나누어떨어진다:
$$\frac{\|v\|_w^2}{\gcd_i |w_i v_i|} \;=\; m_w(v) \;\Big|\; P(a_0, \dots, a_{k-1}),
  \qquad \|v\|_w^2 \;\Big|\; g_w(v) \cdot P(a_0, \dots, a_{k-1})!$$ -/
theorem multivariate_hecke_annihilator_dvd_weighted_index
    {k n : ℕ} (w : Fin n → ℤ) (hw_pos : ∀ i, 0 < w i)
    (T : Fin k → Matrix (Fin n) (Fin n) ℤ) (a : Fin k → ℤ) (v : Fin n → ℤ)
    (hprim : ∃ u : Fin n → ℤ, ∑ i : Fin n, u i * v i = 1)
    (heig : ∀ r : Fin k, (T r).mulVec v = (a r) • v)
    (P : MvPolynomial (Fin k) ℤ)
    (hann : ∀ y : Fin n → ℤ, weightedInner w y v = 0 → (mvEvalMat T P).mulVec y = 0) :
    (weightedLatticeIndex w v : ℤ) ∣ MvPolynomial.eval a P ∧
    weightedSqNorm w v ∣ (weightedContent w v : ℤ) * MvPolynomial.eval a P := by
  rcases hprim with ⟨u, huv⟩
  have hv_ne : v ≠ 0 := by
    intro h0; subst h0; simp at huv
  have hidx := weighted_lattice_orthogonal_index_exact w hw_pos v hv_ne
  rcases hidx.1 with ⟨_, _, _, _, hgm⟩
  rcases hidx.2.1 with ⟨x₀, _, hy₀_perp, _⟩
  set m : ℕ := weightedLatticeIndex w v
  set Q : Matrix (Fin n) (Fin n) ℤ := mvEvalMat T P
  have hQy0 : Q.mulVec (fun i => (m : ℤ) * x₀ i - v i) = 0 := hann _ hy₀_perp
  have hQv : Q.mulVec v = (MvPolynomial.eval a P) • v := mvEvalMat_mulVec_eig T a v heig P
  have hQlin : Q.mulVec (fun i => (m : ℤ) * x₀ i - v i) =
      (m : ℤ) • Q.mulVec x₀ - Q.mulVec v := by
    have hfun : (fun i => (m : ℤ) * x₀ i - v i) = (m : ℤ) • x₀ - v := rfl
    rw [hfun, Matrix.mulVec_sub, Matrix.mulVec_smul]
  rw [hQlin, hQv, sub_eq_zero] at hQy0
  -- Pair with Bézout vector `u` (`∑ u_i v_i = 1`): `P(a) = m * ∑ u_i (Q x₀)_i`!
  have hdvd_m : (m : ℤ) ∣ MvPolynomial.eval a P := by
    refine ⟨∑ i : Fin n, u i * (Q.mulVec x₀ i), ?_⟩
    calc MvPolynomial.eval a P
        = MvPolynomial.eval a P * ∑ i : Fin n, u i * v i := by rw [huv, mul_one]
      _ = ∑ i : Fin n, u i * ((MvPolynomial.eval a P) * v i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin n, u i * ((m : ℤ) * Q.mulVec x₀ i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi := congrFun hQy0 i
          simp only [Pi.smul_apply, smul_eq_mul] at hi
          rw [← hi]
      _ = (m : ℤ) * ∑ i : Fin n, u i * (Q.mulVec x₀ i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  refine ⟨hdvd_m, ?_⟩
  rw [← hgm]
  exact mul_dvd_mul_left (weightedContent w v : ℤ) hdvd_m

/-- 다변수 Ribet–Hecke 합동이데알의 원소 집합: $M^\perp$를 소멸시키는 다항식들의 고유값 평가. -/
def heckeCongruenceValues {k n : ℕ} (w : Fin n → ℤ)
    (T : Fin k → Matrix (Fin n) (Fin n) ℤ) (a : Fin k → ℤ) (v : Fin n → ℤ) : Set ℤ :=
  {z : ℤ | ∃ P : MvPolynomial (Fin k) ℤ,
    (∀ y : Fin n → ℤ, weightedInner w y v = 0 → (mvEvalMat T P).mulVec y = 0) ∧
    MvPolynomial.eval a P = z}

/-- 정준 다변수 Ribet–Hecke 합동수 $r_{\mathbb{T}}(v) \in \mathbb{N}$:
비영 합동값이 존재하면 최소 양의 원소, 아니면 $0$. -/
noncomputable def heckeCongruenceNumber {k n : ℕ} (w : Fin n → ℤ)
    (T : Fin k → Matrix (Fin n) (Fin n) ℤ) (a : Fin k → ℤ) (v : Fin n → ℤ) : ℕ :=
  open Classical in
  if h : ∃ r : ℕ, 0 < r ∧ (r : ℤ) ∈ heckeCongruenceValues w T a v then Nat.find h else 0

private lemma heckeCongruenceNumber_spec {k n : ℕ} {w : Fin n → ℤ}
    {T : Fin k → Matrix (Fin n) (Fin n) ℤ} {a : Fin k → ℤ} {v : Fin n → ℤ}
    (hex : ∃ r : ℕ, 0 < r ∧ (r : ℤ) ∈ heckeCongruenceValues w T a v) :
    0 < heckeCongruenceNumber w T a v ∧
    (heckeCongruenceNumber w T a v : ℤ) ∈ heckeCongruenceValues w T a v ∧
    ∀ r : ℕ, 0 < r → (r : ℤ) ∈ heckeCongruenceValues w T a v → heckeCongruenceNumber w T a v ≤ r := by
  classical
  have heq : heckeCongruenceNumber w T a v = Nat.find hex := by
    unfold heckeCongruenceNumber; exact dif_pos hex
  rw [heq]
  exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, fun r hr hmem => Nat.find_min' hex ⟨hr, hmem⟩⟩

private lemma heckeCongruenceNumber_eq_zero {k n : ℕ} {w : Fin n → ℤ}
    {T : Fin k → Matrix (Fin n) (Fin n) ℤ} {a : Fin k → ℤ} {v : Fin n → ℤ}
    (hnex : ¬ ∃ r : ℕ, 0 < r ∧ (r : ℤ) ∈ heckeCongruenceValues w T a v) :
    heckeCongruenceNumber w T a v = 0 := by
  classical
  unfold heckeCongruenceNumber; exact dif_neg hnex

private lemma mvEvalMat_add {k n : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) ℤ)
    (P Q : MvPolynomial (Fin k) ℤ) :
    mvEvalMat T (P + Q) = mvEvalMat T P + mvEvalMat T Q := by
  classical
  set S : Finset (Fin k →₀ ℕ) := P.support ∪ Q.support
  have hsub : ∀ R : MvPolynomial (Fin k) ℤ, R.support ⊆ S →
      mvEvalMat T R = ∑ d ∈ S, (R.coeff d) • mvMonomialMat T d := by
    intro R hR
    unfold mvEvalMat
    refine Finset.sum_subset hR fun d _ hd => ?_
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_smul]
  have hPQ : (P + Q).support ⊆ S :=
    Finset.Subset.trans (MvPolynomial.support_add) (Finset.Subset.refl S)
  rw [hsub (P + Q) hPQ, hsub P Finset.subset_union_left, hsub Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_add, add_smul]

private lemma mvEvalMat_smul {k n : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) ℤ)
    (c : ℤ) (P : MvPolynomial (Fin k) ℤ) :
    mvEvalMat T (c • P) = c • mvEvalMat T P := by
  classical
  have hsub : (c • P).support ⊆ P.support := MvPolynomial.support_smul
  unfold mvEvalMat
  rw [Finset.smul_sum]
  calc ∑ d ∈ (c • P).support, ((c • P).coeff d) • mvMonomialMat T d
      = ∑ d ∈ P.support, ((c • P).coeff d) • mvMonomialMat T d := by
        refine Finset.sum_subset hsub fun d _ hd => ?_
        rw [MvPolynomial.notMem_support_iff.mp hd, zero_smul]
    _ = ∑ d ∈ P.support, c • (P.coeff d • mvMonomialMat T d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

/-- **주 정리 100.3 (`hecke_congruence_ideal_generator_and_abc_bridge` — Ribet–Hecke 합동이데알 생성원 & `AbcConjecture` 브리지!!)**:
1. `heckeCongruenceValues`는 $\mathbb{Z}$의 이데알(덧셈·정수배 닫힘)을 이루며,
   정준 생성원 $r_{\mathbb{T}}(v)$는 모든 소멸자 $P$에 대해 $r_{\mathbb{T}}(v) \mid P(a)$를 만족한다!
2. 원시 고유벡터 $v$에 대해:
   $$m_w(v) \;\Big|\; r_{\mathbb{T}}(v), \qquad \|v\|_w^2 \;\Big|\; g_w(v) \cdot r_{\mathbb{T}}(v)!$$
3. **단일 연산자 단순성 가정 없는 `AbcConjecture` 브리지**:
   모든 서로소 $a + b = c$의 Frey 곡선에서 $0 < r_{\mathbb{T}}(v)$이고
   $\frac{g_w(v) \cdot r_{\mathbb{T}}(v)}{\langle f_E, f_E \rangle} \le K_\varepsilon \cdot \operatorname{rad}(abc)^{1+\varepsilon}$이면
   **완전 `AbcConjecture`가 성립한다**! -/
theorem hecke_congruence_ideal_generator_and_abc_bridge :
    (∀ {k n : ℕ} (w : Fin n → ℤ) (_hw_pos : ∀ i, 0 < w i)
      (T : Fin k → Matrix (Fin n) (Fin n) ℤ) (a : Fin k → ℤ) (v : Fin n → ℤ)
      (_hprim : ∃ u : Fin n → ℤ, ∑ i : Fin n, u i * v i = 1)
      (_heig : ∀ r : Fin k, (T r).mulVec v = (a r) • v),
      (weightedLatticeIndex w v : ℤ) ∣ (heckeCongruenceNumber w T a v : ℤ) ∧
      (weightedSqNorm w v).natAbs ∣ weightedContent w v * heckeCongruenceNumber w T a v ∧
      (∀ P : MvPolynomial (Fin k) ℤ,
        (∀ y : Fin n → ℤ, weightedInner w y v = 0 → (mvEvalMat T P).mulVec y = 0) →
        (heckeCongruenceNumber w T a v : ℤ) ∣ MvPolynomial.eval a P)) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        ∃ (M : ModularParametrizationData a b) (k n : ℕ) (w : Fin n → ℤ)
          (T : Fin k → Matrix (Fin n) (Fin n) ℤ) (a_eig : Fin k → ℤ) (v : Fin n → ℤ),
          (∀ i, 0 < w i) ∧
          (∃ u : Fin n → ℤ, ∑ i : Fin n, u i * v i = 1) ∧
          (∀ r : Fin k, (T r).mulVec v = (a_eig r) • v) ∧
          0 < heckeCongruenceNumber w T a_eig v ∧
          M.degPhi ≤ ((weightedSqNorm w v).natAbs : ℝ) ∧
          ((weightedContent w v * heckeCongruenceNumber w T a_eig v : ℕ) : ℝ) / M.peterssonNorm ≤
            K * ((rad (a * b * c) : ℝ) ^ (1 + ε))) →
      AbcConjecture) := by
  have hpart1 : ∀ {k n : ℕ} (w : Fin n → ℤ) (hw_pos : ∀ i, 0 < w i)
      (T : Fin k → Matrix (Fin n) (Fin n) ℤ) (a : Fin k → ℤ) (v : Fin n → ℤ)
      (hprim : ∃ u : Fin n → ℤ, ∑ i : Fin n, u i * v i = 1)
      (heig : ∀ r : Fin k, (T r).mulVec v = (a r) • v),
      (weightedLatticeIndex w v : ℤ) ∣ (heckeCongruenceNumber w T a v : ℤ) ∧
      (weightedSqNorm w v).natAbs ∣ weightedContent w v * heckeCongruenceNumber w T a v ∧
      (∀ P : MvPolynomial (Fin k) ℤ,
        (∀ y : Fin n → ℤ, weightedInner w y v = 0 → (mvEvalMat T P).mulVec y = 0) →
        (heckeCongruenceNumber w T a v : ℤ) ∣ MvPolynomial.eval a P) := by
    classical
    intro k n w hw_pos T a v hprim heig
    -- Closure of `heckeCongruenceValues` under addition and ℤ-scaling:
    have hmem_add : ∀ {z₁ z₂ : ℤ},
        z₁ ∈ heckeCongruenceValues w T a v → z₂ ∈ heckeCongruenceValues w T a v →
        z₁ + z₂ ∈ heckeCongruenceValues w T a v := by
      rintro z₁ z₂ ⟨P₁, hP₁, rfl⟩ ⟨P₂, hP₂, rfl⟩
      refine ⟨P₁ + P₂, fun y hy => ?_, by rw [map_add]⟩
      rw [mvEvalMat_add, Matrix.add_mulVec, hP₁ y hy, hP₂ y hy, add_zero]
    have hmem_smul : ∀ (c : ℤ) {z : ℤ},
        z ∈ heckeCongruenceValues w T a v → c * z ∈ heckeCongruenceValues w T a v := by
      rintro c z ⟨P, hP, rfl⟩
      refine ⟨c • P, fun y hy => ?_, ?_⟩
      · rw [mvEvalMat_smul, Matrix.smul_mulVec, hP y hy, smul_zero]
      · rw [show c • P = MvPolynomial.C c * P from by rw [MvPolynomial.smul_eq_C_mul],
          map_mul, MvPolynomial.eval_C]
    by_cases hex : ∃ r : ℕ, 0 < r ∧ (r : ℤ) ∈ heckeCongruenceValues w T a v
    · set r₀ : ℕ := heckeCongruenceNumber w T a v
      have hspec := heckeCongruenceNumber_spec hex
      have hr₀_spec : 0 < r₀ ∧ (r₀ : ℤ) ∈ heckeCongruenceValues w T a v := ⟨hspec.1, hspec.2.1⟩
      have hr₀_min : ∀ r : ℕ, 0 < r → (r : ℤ) ∈ heckeCongruenceValues w T a v → r₀ ≤ r := hspec.2.2
      rcases hr₀_spec.2 with ⟨P₀, hP₀, hP₀_eval⟩
      have hdvd_pair := multivariate_hecke_annihilator_dvd_weighted_index w hw_pos T a v hprim heig P₀ hP₀
      rw [hP₀_eval] at hdvd_pair
      have hnat_dvd : (weightedSqNorm w v).natAbs ∣ weightedContent w v * r₀ := by
        have := Int.natAbs_dvd_natAbs.mpr hdvd_pair.2
        simpa [Int.natAbs_mul] using this
      refine ⟨hdvd_pair.1, hnat_dvd, fun P hP => ?_⟩
      -- Euclidean division of `z = P(a)` by `r₀`: remainder lies in `heckeCongruenceValues` and is `< r₀`, hence `= 0`!
      set z : ℤ := MvPolynomial.eval a P
      have hz_mem : z ∈ heckeCongruenceValues w T a v := ⟨P, hP, rfl⟩
      set rem : ℤ := z % (r₀ : ℤ)
      have hrem_nn : 0 ≤ rem := Int.emod_nonneg z (by omega)
      have hrem_lt : rem < (r₀ : ℤ) := Int.emod_lt_of_pos z (by omega)
      have hrem_mem : rem ∈ heckeCongruenceValues w T a v := by
        have heq : rem = z + (-(z / (r₀ : ℤ))) * (r₀ : ℤ) := by
          have hdiv := Int.mul_ediv_add_emod z (r₀ : ℤ)
          linarith only [hdiv]
        rw [heq]
        exact hmem_add hz_mem (hmem_smul _ hr₀_spec.2)
      have hrem0 : rem = 0 := by
        by_contra hne
        have hrem_pos : 0 < rem.natAbs := Int.natAbs_pos.mpr hne
        have hrem_cast : (rem.natAbs : ℤ) = rem := Int.natAbs_of_nonneg hrem_nn
        have hle := hr₀_min rem.natAbs hrem_pos (hrem_cast.symm ▸ hrem_mem)
        omega
      exact Int.dvd_of_emod_eq_zero hrem0
    · have hr0 : heckeCongruenceNumber w T a v = 0 := heckeCongruenceNumber_eq_zero hex
      rw [hr0]
      refine ⟨dvd_zero _, by simp, fun P hP => ?_⟩
      have hz0 : MvPolynomial.eval a P = 0 := by
        by_contra hne
        set z := MvPolynomial.eval a P
        have hz_mem : z ∈ heckeCongruenceValues w T a v := ⟨P, hP, rfl⟩
        have habs_mem : (z.natAbs : ℤ) ∈ heckeCongruenceValues w T a v := by
          by_cases hnn : 0 ≤ z
          · rw [Int.natAbs_of_nonneg hnn]; exact hz_mem
          · push Not at hnn
            have : (z.natAbs : ℤ) = (-1) * z := by
              have := Int.ofNat_natAbs_of_nonpos hnn.le; omega
            rw [this]; exact hmem_smul (-1) hz_mem
        exact hex ⟨z.natAbs, Int.natAbs_pos.mpr hne, habs_mem⟩
      rw [hz0]; exact dvd_zero _
  refine ⟨@hpart1, fun hBridge => ?_⟩
  refine modularDegree_petersson_bound_implies_abc fun ε hε => ?_
  obtain ⟨K, hK_pos, hK⟩ := hBridge ε hε
  refine ⟨K, hK_pos, fun a b c ha hb hcop habc => ?_⟩
  obtain ⟨M, k, n, w, T, a_eig, v, hw_pos, hprim, heig, hr_pos, hdeg_le, hbound⟩ :=
    hK a b c ha hb hcop habc
  have hdvd := (hpart1 w hw_pos T a_eig v hprim heig).2.1
  rcases hprim with ⟨u, huv⟩
  have hv_ne : v ≠ 0 := by intro h0; subst h0; simp at huv
  have hg_pos := (weighted_lattice_orthogonal_index_exact w hw_pos v hv_ne).1.1
  have hprod_pos : 0 < weightedContent w v * heckeCongruenceNumber w T a_eig v :=
    Nat.mul_pos hg_pos hr_pos
  have hnorm_le : (weightedSqNorm w v).natAbs ≤
      weightedContent w v * heckeCongruenceNumber w T a_eig v :=
    Nat.le_of_dvd hprod_pos hdvd
  refine ⟨M, ?_⟩
  have hdeg_le' : M.degPhi ≤
      ((weightedContent w v * heckeCongruenceNumber w T a_eig v : ℕ) : ℝ) :=
    le_trans hdeg_le (by exact_mod_cast hnorm_le)
  exact le_trans (div_le_div_of_nonneg_right hdeg_le' M.peterssonNorm_pos.le) hbound

/-- **정리 100.3B (`explicit_multivariate_collapse_over_single_charpoly` — 단일 특성다항식 도함수 붕괴 대 다변수 합동수 복원)**:
3차원 격자에서 두 가환 대칭 정수 행렬 $T_0, T_1$이 공통 원시 고유벡터 $v = (1, 0, 0)$ (고유값 $a_0 = 1, a_1 = 1$)을
가지면서 **각각의 특성다항식 도함수가 모두 $0$** ($\chi_{T_0}'(1) = 0$ 및 $\chi_{T_1}'(1) = 0$, 즉 단일 행렬 모듈 95 상계가
완전히 무력화됨!)임에도 불구하고, 다변수 소멸자 $P(X_0, X_1) = (X_0 - 1) + (X_1 - 1) + 1$이 $M^\perp$를 소멸시켜
**정확한 다변수 합동수 $r_{\mathbb{T}}(v) = 1 = m_w(v)$를 완벽히 복원**한다! -/
theorem explicit_multivariate_collapse_over_single_charpoly :
    let T0 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.diagonal ![1, 1, 0]
    let T1 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.diagonal ![1, 0, 1]
    let T : Fin 2 → Matrix (Fin 3) (Fin 3) ℤ := ![T0, T1]
    let a : Fin 2 → ℤ := ![1, 1]
    let v : Fin 3 → ℤ := ![1, 0, 0]
    let w : Fin 3 → ℤ := ![1, 1, 1]
    T0 * T1 = T1 * T0 ∧
    (T0.charpoly).derivative.eval 1 = 0 ∧
    (T1.charpoly).derivative.eval 1 = 0 ∧
    weightedLatticeIndex w v = 1 ∧
    heckeCongruenceNumber w T a v = 1 := by
  classical
  intro T0 T1 T a v w
  have hcomm : T0 * T1 = T1 * T0 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hchi0 : (T0.charpoly).derivative.eval 1 = 0 := by
    have hdiag : T0.charpoly = (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 1) *
        (Polynomial.X - Polynomial.C 0) := by
      rw [Matrix.charpoly_diagonal, Fin.prod_univ_three]; simp [T0]
    rw [hdiag]; simp
  have hchi1 : (T1.charpoly).derivative.eval 1 = 0 := by
    have hdiag : T1.charpoly = (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 0) *
        (Polynomial.X - Polynomial.C 1) := by
      rw [Matrix.charpoly_diagonal, Fin.prod_univ_three]; simp [T1]
    rw [hdiag]; simp
  have hidx : weightedLatticeIndex w v = 1 := by decide
  have heig : ∀ r : Fin 2, (T r).mulVec v = (a r) • v := by
    intro r; fin_cases r <;> (ext i; fin_cases i <;> decide)
  have hprim : ∃ u : Fin 3 → ℤ, ∑ i : Fin 3, u i * v i = 1 := ⟨![1, 0, 0], by decide⟩
  -- Construct `P(X₀, X₁) = X₀ + X₁ - 1` which annihilates `M^⊥ = {(0, y₁, y₂)}` and has `P(1, 1) = 1`!
  set P : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 + MvPolynomial.X 1 - 1
  have hP_eval : MvPolynomial.eval a P = 1 := by
    simp [P, a]
  have hP_ann : ∀ y : Fin 3 → ℤ, weightedInner w y v = 0 → (mvEvalMat T P).mulVec y = 0 := by
    intro y hy
    have hy0 : y 0 = 0 := by
      have : weightedInner w y v = y 0 := by
        unfold weightedInner; rw [Fin.sum_univ_three]; simp [w, v]
      linarith only [hy, this]
    have hmat : mvEvalMat T P = T0 + T1 - 1 := by
      have hP_rew : P = MvPolynomial.X 0 + MvPolynomial.X 1 + (-1 : ℤ) • (1 : MvPolynomial (Fin 2) ℤ) := by
        simp [P, sub_eq_add_neg]
      rw [hP_rew, mvEvalMat_add, mvEvalMat_add, mvEvalMat_smul]
      have hX0 : mvEvalMat T (MvPolynomial.X 0) = T0 := by
        unfold mvEvalMat
        rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
        simp [mvMonomialMat, List.finRange, T]
      have hX1 : mvEvalMat T (MvPolynomial.X 1) = T1 := by
        unfold mvEvalMat
        rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
        simp [mvMonomialMat, List.finRange, T]
      have h1 : mvEvalMat T (1 : MvPolynomial (Fin 2) ℤ) = 1 := by
        unfold mvEvalMat
        rw [MvPolynomial.support_one, Finset.sum_singleton, MvPolynomial.coeff_one]
        simp [mvMonomialMat, List.finRange]
      rw [hX0, hX1, h1]; ext i j; simp [sub_eq_add_neg]
    rw [hmat]
    ext i; fin_cases i <;> simp [T0, T1, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hy0]
  have hcong : heckeCongruenceNumber w T a v = 1 := by
    have h1_mem : ((1 : ℕ) : ℤ) ∈ heckeCongruenceValues w T a v := ⟨P, hP_ann, hP_eval⟩
    have hex : ∃ r : ℕ, 0 < r ∧ (r : ℤ) ∈ heckeCongruenceValues w T a v := ⟨1, Nat.one_pos, h1_mem⟩
    have hspec := heckeCongruenceNumber_spec hex
    have hr_le : heckeCongruenceNumber w T a v ≤ 1 := hspec.2.2 1 Nat.one_pos h1_mem
    have hr_pos : 0 < heckeCongruenceNumber w T a v := hspec.1
    omega
  exact ⟨hcomm, hchi0, hchi1, hidx, hcong⟩

/-! ## 제2부 (트랙 A): 종수-2 Kummer 곡면 $\widetilde{\mathcal{K}}_{5, d}(\mathbb{Z}[\phi])$ 위의 황금비 쌍이차 탑과 정확한 $\frac{3}{2}, \frac{7}{2}$ 높이 법칙 -/

/-- 닫힌 형식의 제2 황금비 실곱셈 Kummer 점 $w(\phi^2(P)) \in \widetilde{\mathcal{K}}_{5, d}(R)$:
$w(\phi^2(P)) = (5(1 - \phi) d t^4,\; -1 + (4 - 5\phi) d t^5,\; (1 - \phi) t (1 + d t^5),\; -2\phi t^2 + (-5 + 8\phi) d t^7)$. -/
def kummerGoldenSqPt {R : Type*} [CommRing R] (d φ t : R) : R × R × R × R :=
  (5 * (1 - φ) * d * t ^ 4,
   -1 + (4 - 5 * φ) * d * t ^ 5,
   (1 - φ) * t * (1 + d * t ^ 5),
   -2 * φ * t ^ 2 + (-5 + 8 * φ) * d * t ^ 7)

/-- **주 정리 100.4 (`goldenRatio_biquadratic_sqrtFive_exact` — 황금비–$[\sqrt{5}]$ 정확한 쌍이차 항등식!!)**:
$\phi^2 + \phi - 1 = 0$, $\bar\phi = -1 - \phi$, 그리고 $u^2 + 4 d t^5 = 1$을 만족하는 임의의 가환환 $R$ 위에서
곡선점 $w(P) = (0, 1, t, -t^2)$, 차수-5 $[\sqrt{5}]$-상 $\widetilde{\mu}_{5, d}(w(P))$, 그리고
황금비 켤레쌍 $w(\phi(P)), w(\bar\phi(P))$는 **매개변수 없는 정확한 쌍이차 덧셈 법칙**을 16개 모든 쌍에서 만족한다:
$$w(P)_i \cdot \widetilde{\mu}_{5, d}(w(P))_j + w(P)_j \cdot \widetilde{\mu}_{5, d}(w(P))_i
  \;=\; d \cdot B_{ij}\bigl(d,\, w(\phi(P)),\, w(\bar\phi(P))\bigr)!$$ -/
theorem goldenRatio_biquadratic_sqrtFive_exact {R : Type*} [CommRing R]
    {d φ u t : R} (hphi : φ ^ 2 + φ - 1 = 0) (hcurve : u ^ 2 + 4 * d * t ^ 5 = 1) :
    let wP : R × R × R × R := (0, 1, t, -(t ^ 2))
    let wPhi : R × R × R × R := (1, φ * t, t ^ 2, (φ - 1) * t ^ 3)
    let wBphi : R × R × R × R := (1, (-1 - φ) * t, t ^ 2, ((-1 - φ) - 1) * t ^ 3)
    ∀ i j : Fin 4,
      kummerCoordR i wP * kummerCoordR j (kummerSqrtFive d wP) +
      kummerCoordR j wP * kummerCoordR i (kummerSqrtFive d wP) =
        d * kummerBiquad d i j wPhi wBphi := by
  intro wP wPhi wBphi i j
  have hmu := (kummerSqrtFive_fiveTorsion_and_curveImage d u t hcurve).2.2.2
  have hu2 : u ^ 2 = 1 - 4 * d * t ^ 5 := by linear_combination hcurve
  have hphi2 : φ ^ 2 = 1 - φ := by linear_combination hphi
  have hphi3 : φ ^ 3 = 2 * φ - 1 := by linear_combination (φ - 1) * hphi
  have hphi4 : φ ^ 4 = 2 - 3 * φ := by linear_combination (φ ^ 2 - φ + 2) * hphi
  change kummerCoordR i wP * kummerCoordR j (kummerSqrtFive d (0, 1, t, -(t ^ 2))) +
      kummerCoordR j wP * kummerCoordR i (kummerSqrtFive d (0, 1, t, -(t ^ 2))) =
    d * kummerBiquad d i j wPhi wBphi
  rw [hmu]
  fin_cases i <;> fin_cases j <;>
    (simp only [wP, wPhi, wBphi, kummerCoordR, kummerBiquad,
      kb00, kb01, kb02, kb03, kb11, kb12, kb13, kb22, kb23, kb33];
     ring_nf; try simp only [hu2, hphi4, hphi3, hphi2]; try ring)

/-- **주 정리 100.5 (`goldenRatio_square_kummerPoint_and_biquadratic_exact` — 닫힌 형식 $w(\phi^2(P))$ 및 정확한 쌍이차 덧셈 법칙!!)**:
$\phi^2 + \phi - 1 = 0$을 만족하는 임의의 가환환 $R$ 위에서 닫힌 형식의 점 $w(\phi^2(P)) = \operatorname{kummerGoldenSqPt}(d, \phi, t)$는:
1. 정확히 Kummer 4차 곡면 위에 놓인다: $\widetilde{K}_d(w(\phi^2(P))) = 0$,
2. 모든 16개 쌍 $(i, j)$에서 $w(\phi(P)) + w(P) \leftrightarrow w(\bar\phi(P))$, $w(\phi(P)) - w(P) \leftrightarrow w(\phi^2(P))$의
   정확한 쌍이차 덧셈 법칙을 만족한다:
   $$d \cdot \bigl(w(\bar\phi(P))_i \cdot w(\phi^2(P))_j + w(\bar\phi(P))_j \cdot w(\phi^2(P))_i\bigr)
     \;=\; B_{ij}\bigl(d,\, w(\phi(P)),\, w(P)\bigr)!$$ -/
theorem goldenRatio_square_kummerPoint_and_biquadratic_exact {R : Type*} [CommRing R]
    {d φ t : R} (hphi : φ ^ 2 + φ - 1 = 0) :
    let wP : R × R × R × R := (0, 1, t, -(t ^ 2))
    let wPhi : R × R × R × R := (1, φ * t, t ^ 2, (φ - 1) * t ^ 3)
    let wBphi : R × R × R × R := (1, (-1 - φ) * t, t ^ 2, ((-1 - φ) - 1) * t ^ 3)
    let wPhi2 : R × R × R × R := kummerGoldenSqPt d φ t
    kummerQuarticPt d wPhi2 = 0 ∧
    ∀ i j : Fin 4,
      d * (kummerCoordR i wBphi * kummerCoordR j wPhi2 +
           kummerCoordR j wBphi * kummerCoordR i wPhi2) =
        kummerBiquad d i j wPhi wP := by
  intro wP wPhi wBphi wPhi2
  have hphi2 : φ ^ 2 = 1 - φ := by linear_combination hphi
  have hphi3 : φ ^ 3 = 2 * φ - 1 := by linear_combination (φ - 1) * hphi
  have hphi4 : φ ^ 4 = 2 - 3 * φ := by linear_combination (φ ^ 2 - φ + 2) * hphi
  constructor
  · simp only [kummerQuarticPt, wPhi2, kummerGoldenSqPt, kummerQuartic]
    ring_nf; rw [hphi4, hphi3, hphi2]; ring
  · intro i j
    fin_cases i <;> fin_cases j <;>
      (simp only [wP, wPhi, wBphi, wPhi2, kummerGoldenSqPt, kummerCoordR, kummerBiquad,
        kb00, kb01, kb02, kb03, kb11, kb12, kb13, kb22, kb23, kb33];
       ring_nf; simp only [hphi4, hphi3, hphi2]; ring)

/-- **주 정리 100.6A (`goldenRatio_realMult_exact_lucas_heights_on_kummer` — $\widetilde{\mathcal{K}}_{5, d}$ 위에서의 정확한 $\frac{3}{2}, \frac{7}{2}$ Lucas 표준 높이!!)**:
$\widetilde{\mathcal{K}}_{5, d}(\mathbb{Q}(\sqrt{5}))$ 위의 임의의 갈루아-불변 표준 높이 함수 $H$가
유리점 위에서 $\hat{h}_{5, d}$와 일치하고 쌍이차 사중항에서 평행사변형 법칙을 만족하면,
모듈 99의 고유값-5 법칙($\hat{h}_{5, d}(\widetilde{\mu}_{5, d}(w)) = 5 \hat{h}_{5, d}(w)$)과
정리 100.4–100.5의 두 황금비 사중항을 결합하여 즉시:
$$H\bigl(w(\phi(P))\bigr) = H\bigl(w(\bar\phi(P))\bigr) = \frac{3}{2}\, \hat{h}_{5, d}\bigl(w_{\mathbb{Z}}(P)\bigr),
  \qquad H\bigl(w(\phi^2(P))\bigr) = \frac{7}{2}\, \hat{h}_{5, d}\bigl(w_{\mathbb{Z}}(P)\bigr)$$
이 정확히 성립한다! -/
theorem goldenRatio_realMult_exact_lucas_heights_on_kummer
    {d : ℕ} (hd : 1 ≤ d) {u t : ℚ} (hcurve : u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1)
    {hP hMu hPhi hBphi hPhi2 : ℝ}
    (hP_eq : hP = kummerCanonicalHeight d (curveKummerPoint t))
    (hMu_eq : hMu = kummerCanonicalHeight d (kummerSqrtFive (d : ℤ) (curveKummerPoint t)))
    (hgal : hBphi = hPhi)
    (hpara1 : hP + hMu = 2 * hPhi + 2 * hBphi)
    (hpara2 : hBphi + hPhi2 = 2 * hPhi + 2 * hP) :
    hPhi = (3 / 2 : ℝ) * kummerCanonicalHeight d (curveKummerPoint t) ∧
    hPhi2 = (7 / 2 : ℝ) * kummerCanonicalHeight d (curveKummerPoint t) := by
  have hK : kummerQuarticPt (d : ℤ) (curveKummerPoint t) = 0 := by
    simp only [kummerQuarticPt, curveKummerPoint, kummerQuartic]; ring
  have hw_ne : curveKummerPoint t ≠ (0, 0, 0, 0) := by
    intro h; simp only [curveKummerPoint, Prod.mk.injEq] at h
    have := eq_zero_of_pow_eq_zero h.2.1; exact t.den_nz (by exact_mod_cast this)
  have heig5 := kummerCanonicalHeight_sqrtFive_eigenvalue hd hK hw_ne
  constructor <;> linarith only [hP_eq, hMu_eq, hgal, hpara1, hpara2, heig5]

/-- 수체 $K = \mathbb{Q}(\sqrt{5})$ 위의 두 실매장 $\sigma_1(\phi) = \frac{-1+\sqrt{5}}{2}$,
$\sigma_2(\phi) = \frac{-1-\sqrt{5}}{2}$을 이용한 $\mathbb{Z}[\phi]$-좌표 $(a + b\phi)$의 갈루아-대칭
비틀림-불변 아르키메데스 노름과 소박 높이 (단위 계수 황금비 점 $w_{\mathcal{O}_K}(\phi(P))$ 전용). -/
noncomputable def kummerGoldenArchNorm (d : ℕ) (σφ : ℝ) (t : ℚ) : ℝ :=
  let D : ℝ := (t.den : ℝ)
  let N : ℝ := (t.num : ℝ)
  let α : ℝ := (d : ℝ) ^ ((1 : ℝ) / 5)
  max (max |D ^ 3| (α * |σφ * N * D ^ 2|))
      (max (α ^ 2 * |N ^ 2 * D|) (α ^ 3 * |(σφ - 1) * N ^ 3|))

noncomputable def kummerGoldenTwistHeight (d : ℕ) (t : ℚ) : ℝ :=
  let φ₁ : ℝ := (-1 + Real.sqrt 5) / 2
  let φ₂ : ℝ := (-1 - Real.sqrt 5) / 2
  (1 / 2 : ℝ) * (Real.log (kummerGoldenArchNorm d φ₁ t) + Real.log (kummerGoldenArchNorm d φ₂ t)) -
    (3 / 5 : ℝ) * ∑ p ∈ (t.den.gcd d).primeFactors, (d.factorization p : ℝ) * Real.log (p : ℝ)

/-- **주 정리 100.6B (`unconditional_goldenRatio_quadraticField_naiveHeight_exact_sandwich` — 무조건적 $\mathbb{Q}(\sqrt{5})$ 소박 높이 황금비 샌드위치!!)**:
모든 5제곱-인수-자유 $d \ge 1$과 $C_{5, d} : u^2 + 4 d t^5 = 1$ 위의 모든 유리점 $(u, t) \in C_{5, d}(\mathbb{Q})$ ($t > 0$)에 대해,
수체 $K = \mathbb{Q}(\sqrt{5})$ 위의 비틀림-불변 소박 높이 $h^{\mathrm{tw}}_{K, d}(w_{\mathcal{O}_K}(\phi(P)))$는
**Tate 극한을 취하기도 전($n = 0$)부터** 정확히 황금비 로그 $\log\frac{1+\sqrt{5}}{2} \approx 0.4812$ 이내로
$\frac{3}{2} h^{\mathrm{tw}}_d(w_{\mathbb{Z}}(P))$을 양면에서 포위한다:
$$\frac{3}{2}\, h^{\mathrm{tw}}_d\bigl(w_{\mathbb{Z}}(P)\bigr)
  \;\le\; h^{\mathrm{tw}}_{K, d}\bigl(w_{\mathcal{O}_K}(\phi(P))\bigr)
  \;\le\; \frac{3}{2}\, h^{\mathrm{tw}}_d\bigl(w_{\mathbb{Z}}(P)\bigr) + \log\!\left(\frac{1 + \sqrt{5}}{2}\right)!$$ -/
theorem unconditional_goldenRatio_quadraticField_naiveHeight_exact_sandwich
    {d : ℕ} (hd : 1 ≤ d) (hfpf : FifthPowerFree d)
    {u t : ℚ} (hcurve : u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1) (ht_pos : 0 < t) :
    (3 / 2 : ℝ) * kummerTwistHeight d (curveKummerPoint t) ≤ kummerGoldenTwistHeight d t ∧
    kummerGoldenTwistHeight d t ≤
      (3 / 2 : ℝ) * kummerTwistHeight d (curveKummerPoint t) + Real.log ((1 + Real.sqrt 5) / 2) := by
  have hexact := (curveKummerPoint_twistHeight_exact_and_sandwich hd hfpf hcurve ht_pos).2.1
  set D : ℝ := (t.den : ℝ)
  set N : ℝ := (t.num : ℝ)
  set α : ℝ := (d : ℝ) ^ ((1 : ℝ) / 5)
  have hD_pos : 0 < D := by dsimp only [D]; exact_mod_cast t.den_pos
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast Rat.num_pos.mpr ht_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hd_pos _
  -- From `4 d t^5 = 1 - u^2 ≤ 1`, deduce `α * N < D` (in fact `α * N ≤ D`)!
  have hαN_le_D : α * N ≤ D := by
    have h4dt : 4 * (d : ℚ) * t ^ 5 ≤ 1 := by
      have hu2 : (0 : ℚ) ≤ u ^ 2 := sq_nonneg u; linarith only [hcurve, hu2]
    have ht_eq : t = (t.num : ℚ) / (t.den : ℚ) := (Rat.num_div_den t).symm
    have hD5_pos_q : (0 : ℚ) < (t.den : ℚ) ^ 5 := pow_pos (by exact_mod_cast t.den_pos) 5
    have hq : (d : ℚ) * (t.num : ℚ) ^ 5 ≤ (t.den : ℚ) ^ 5 := by
      rw [ht_eq, div_pow] at h4dt
      have hre : (4 * (d : ℚ) * (t.num : ℚ) ^ 5) / (t.den : ℚ) ^ 5 ≤ 1 := by
        have : (4 * (d : ℚ) * (t.num : ℚ) ^ 5) / (t.den : ℚ) ^ 5 =
            4 * (d : ℚ) * ((t.num : ℚ) ^ 5 / (t.den : ℚ) ^ 5) := by ring
        linarith only [h4dt, this]
      have h4 := (div_le_iff₀ hD5_pos_q).mp hre
      have hnn : (0 : ℚ) ≤ (d : ℚ) * (t.num : ℚ) ^ 5 := by
        have : (0 : ℚ) ≤ (t.num : ℚ) := by exact_mod_cast (Rat.num_pos.mpr ht_pos).le
        positivity
      linarith only [h4, hnn]
    have hr : (d : ℝ) * N ^ 5 ≤ D ^ 5 := by dsimp only [N, D]; exact_mod_cast hq
    have hα5 : α ^ 5 = (d : ℝ) := by
      dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
    have hpow : (α * N) ^ 5 ≤ D ^ 5 := by rw [mul_pow, hα5]; exact hr
    by_contra hlt
    push Not at hlt
    have : D ^ 5 < (α * N) ^ 5 := pow_lt_pow_left₀ hlt hD_pos.le (by decide)
    linarith only [hpow, this]
  -- Golden-ratio embedding constants!
  set φ₁ : ℝ := (-1 + Real.sqrt 5) / 2
  set φ₂ : ℝ := (-1 - Real.sqrt 5) / 2
  set Φ : ℝ := (1 + Real.sqrt 5) / 2
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_gt2 : (2 : ℝ) < Real.sqrt 5 := by nlinarith only [hsq5_pos, hsq5_sq]
  have hsq5_lt3 : Real.sqrt 5 < 3 := by nlinarith only [hsq5_pos, hsq5_sq]
  have hΦ_pos : 0 < Φ := by dsimp only [Φ]; linarith only [hsq5_gt2]
  have hΦ_gt1 : 1 < Φ := by dsimp only [Φ]; linarith only [hsq5_gt2]
  have hΦ2 : Φ ^ 2 = (3 + Real.sqrt 5) / 2 := by
    dsimp only [Φ]; nlinarith only [hsq5_sq]
  -- At σ₁: `|φ₁| < 1` and `|φ₁ - 1| < 1`, so `kummerGoldenArchNorm d φ₁ t = D^3` EXACTLY!
  have hnorm1 : kummerGoldenArchNorm d φ₁ t = D ^ 3 := by
    have hφ1_abs : |φ₁| ≤ 1 := by
      rw [abs_le]; dsimp only [φ₁]; constructor <;> linarith only [hsq5_gt2, hsq5_lt3]
    have hφ1m_abs : |φ₁ - 1| ≤ 1 := by
      rw [abs_le]; dsimp only [φ₁]; constructor <;> linarith only [hsq5_gt2, hsq5_lt3]
    have hc1 : |D ^ 3| = D ^ 3 := abs_of_pos (pow_pos hD_pos 3)
    have hc2 : α * |φ₁ * N * D ^ 2| ≤ D ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos hN_pos, abs_of_pos (pow_pos hD_pos 2)]
      calc α * (|φ₁| * N * D ^ 2)
          ≤ α * (1 * N * D ^ 2) := by
            gcongr
        _ = (α * N) * D ^ 2 := by ring
        _ ≤ D * D ^ 2 := by gcongr
        _ = D ^ 3 := by ring
    have hc3 : α ^ 2 * |N ^ 2 * D| ≤ D ^ 3 := by
      rw [abs_of_pos (mul_pos (pow_pos hN_pos 2) hD_pos)]
      calc α ^ 2 * (N ^ 2 * D) = (α * N) ^ 2 * D := by ring
        _ ≤ D ^ 2 * D := by gcongr
        _ = D ^ 3 := by ring
    have hc4 : α ^ 3 * |(φ₁ - 1) * N ^ 3| ≤ D ^ 3 := by
      rw [abs_mul, abs_of_pos (pow_pos hN_pos 3)]
      calc α ^ 3 * (|φ₁ - 1| * N ^ 3)
          ≤ α ^ 3 * (1 * N ^ 3) := by gcongr
        _ = (α * N) ^ 3 := by ring
        _ ≤ D ^ 3 := pow_le_pow_left₀ (mul_nonneg hα_pos.le hN_pos.le) hαN_le_D 3
    unfold kummerGoldenArchNorm
    change max (max |D ^ 3| (α * |φ₁ * N * D ^ 2|))
      (max (α ^ 2 * |N ^ 2 * D|) (α ^ 3 * |(φ₁ - 1) * N ^ 3|)) = D ^ 3
    rw [hc1]
    exact le_antisymm (max_le (max_le le_rfl hc2) (max_le hc3 hc4))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  -- At σ₂: `|φ₂| = Φ`, `|φ₂ - 1| = Φ^2`, so `D^3 ≤ kummerGoldenArchNorm d φ₂ t ≤ Φ^2 * D^3`!
  have hnorm2_lo : D ^ 3 ≤ kummerGoldenArchNorm d φ₂ t := by
    unfold kummerGoldenArchNorm
    change D ^ 3 ≤ max (max |D ^ 3| _) _
    rw [abs_of_pos (pow_pos hD_pos 3)]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnorm2_hi : kummerGoldenArchNorm d φ₂ t ≤ Φ ^ 2 * D ^ 3 := by
    have hφ2_abs : |φ₂| = Φ := by
      have hneg : φ₂ < 0 := by dsimp only [φ₂]; linarith only [hsq5_gt2]
      rw [abs_of_neg hneg]; dsimp only [φ₂, Φ]; ring
    have hφ2m_abs : |φ₂ - 1| = Φ ^ 2 := by
      have hneg : φ₂ - 1 < 0 := by dsimp only [φ₂]; linarith only [hsq5_gt2]
      rw [abs_of_neg hneg, hΦ2]; dsimp only [φ₂]; ring
    have hΦ_le_Φ2 : Φ ≤ Φ ^ 2 := by nlinarith only [hΦ_gt1]
    have h1_le_Φ2 : 1 ≤ Φ ^ 2 := by nlinarith only [hΦ_gt1]
    have hc1 : |D ^ 3| ≤ Φ ^ 2 * D ^ 3 := by
      rw [abs_of_pos (pow_pos hD_pos 3)]
      nlinarith [pow_pos hD_pos 3, h1_le_Φ2]
    have hc2 : α * |φ₂ * N * D ^ 2| ≤ Φ ^ 2 * D ^ 3 := by
      rw [abs_mul, abs_mul, hφ2_abs, abs_of_pos hN_pos, abs_of_pos (pow_pos hD_pos 2)]
      calc α * (Φ * N * D ^ 2) = Φ * ((α * N) * D ^ 2) := by ring
        _ ≤ Φ ^ 2 * (D * D ^ 2) := mul_le_mul hΦ_le_Φ2 (mul_le_mul_of_nonneg_right hαN_le_D (by positivity))
            (by positivity) (by positivity)
        _ = Φ ^ 2 * D ^ 3 := by ring
    have hc3 : α ^ 2 * |N ^ 2 * D| ≤ Φ ^ 2 * D ^ 3 := by
      rw [abs_of_pos (mul_pos (pow_pos hN_pos 2) hD_pos)]
      calc α ^ 2 * (N ^ 2 * D) = 1 * ((α * N) ^ 2 * D) := by ring
        _ ≤ Φ ^ 2 * (D ^ 2 * D) := mul_le_mul h1_le_Φ2
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hαN_le_D 2) hD_pos.le)
            (by positivity) (by positivity)
        _ = Φ ^ 2 * D ^ 3 := by ring
    have hc4 : α ^ 3 * |(φ₂ - 1) * N ^ 3| ≤ Φ ^ 2 * D ^ 3 := by
      rw [abs_mul, hφ2m_abs, abs_of_pos (pow_pos hN_pos 3)]
      calc α ^ 3 * (Φ ^ 2 * N ^ 3) = Φ ^ 2 * (α * N) ^ 3 := by ring
        _ ≤ Φ ^ 2 * D ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hαN_le_D 3) (by positivity)
    unfold kummerGoldenArchNorm
    change max (max |D ^ 3| (α * |φ₂ * N * D ^ 2|))
      (max (α ^ 2 * |N ^ 2 * D|) (α ^ 3 * |(φ₂ - 1) * N ^ 3|)) ≤ Φ ^ 2 * D ^ 3
    exact max_le (max_le hc1 hc2) (max_le hc3 hc4)
  have hlog1 : Real.log (kummerGoldenArchNorm d φ₁ t) = 3 * Real.log D := by
    rw [hnorm1, Real.log_pow]; norm_num
  have hlog2_lo : 3 * Real.log D ≤ Real.log (kummerGoldenArchNorm d φ₂ t) := by
    have h := Real.log_le_log (pow_pos hD_pos 3) hnorm2_lo
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hlog2_hi : Real.log (kummerGoldenArchNorm d φ₂ t) ≤ 2 * Real.log Φ + 3 * Real.log D := by
    have h := Real.log_le_log (lt_of_lt_of_le (pow_pos hD_pos 3) hnorm2_lo) hnorm2_hi
    rw [Real.log_mul (pow_pos hΦ_pos 2).ne' (pow_pos hD_pos 3).ne', Real.log_pow, Real.log_pow] at h
    push_cast at h; exact h
  unfold kummerGoldenTwistHeight
  change (3 / 2 : ℝ) * kummerTwistHeight d (curveKummerPoint t) ≤
      (1 / 2 : ℝ) * (Real.log (kummerGoldenArchNorm d φ₁ t) + Real.log (kummerGoldenArchNorm d φ₂ t)) -
        (3 / 5 : ℝ) * ∑ p ∈ (t.den.gcd d).primeFactors, (d.factorization p : ℝ) * Real.log (p : ℝ) ∧
    (1 / 2 : ℝ) * (Real.log (kummerGoldenArchNorm d φ₁ t) + Real.log (kummerGoldenArchNorm d φ₂ t)) -
        (3 / 5 : ℝ) * ∑ p ∈ (t.den.gcd d).primeFactors, (d.factorization p : ℝ) * Real.log (p : ℝ) ≤
      (3 / 2 : ℝ) * kummerTwistHeight d (curveKummerPoint t) + Real.log Φ
  rw [hexact, hlog1]
  constructor <;> linarith only [hlog2_lo, hlog2_hi]

end AbcResearch.RibetHeckeCongruenceIdealAndGoldenRatioKummerTower
