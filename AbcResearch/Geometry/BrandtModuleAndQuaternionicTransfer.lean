import Mathlib
import AbcResearch.Geometry.FreyGamma0IndexAndGoldfeldSzpiro

/-!
# 모듈 68: 정부호 사원수 대수 Brandt 모듈 · 정확한 합동지수 정리 · 다중부분집합 Ribet–Takahashi 전이 (`BrandtModuleAndQuaternionicTransfer`)

이 모듈은 모듈 63–66에서 구축한 Frey 극소 모델 · Faltings 높이 · $\Gamma_0(N)$ 지수 이론 위에,
**정부호 사원수 대수(definite quaternion algebra) $B_D/\mathbb{Q}$의 Brandt 모듈 이론**을
Lean 4에서 처음부터 완전 무가정(`sorry` 0개, 표준 공리만 사용)으로 형식화한다.

## 핵심 수학적 발견 및 형식화 성과 (`sorry` 0개)
1. **Brandt 모듈 및 Gross–Eichler 내적 (`BrandtModule`, `brandtInner`)**:
   유수 $h \ge 1$ 및 자기동형군 가중치 $w_i \ge 1$ ($w_i \in \{1, 2, 3\}$)에 대해
   $\langle u, v \rangle_B = \sum_i w_i u_i v_i$를 정의하고, 쌍선형성 · 대칭성 · 양의 정부호성 ·
   Cauchy–Schwarz · Eisenstein 직교성($X^0 = \{v : \sum v_i = 0\}$) ·
   비영 $X^0$ 원소의 최소 노름 하계 $\langle v, v \rangle_B \ge 2$를 증명한다.
2. **정확한 Brandt 격자 합동지수 및 Eisenstein 분모 정리 (`brandt_gcd_dvd_mass_formula`)**:
   원시 벡터 $v \in X^0$ ($\gcd_i v_i = 1$)에 대해 선형범함수 $\Phi_v(x) = \langle x, v \rangle_B$의
   치역 최대공약수 $g_v = \gcd\{\langle x, v \rangle_B : x \in X^0\}$와
   Brandt 합동지수 $r_B(v) := \langle v, v \rangle_B / g_v$를 정의하고, 다음 **보편 질량-분모 법칙**을 증명한다:
   - $g_v \mid \langle v, v \rangle_B$,
   - 모든 가중치 $w_i \mid W_0$이면
     $$g_v \;\Big|\; W_0 \cdot \left(\sum_{i=0}^{h-1} \frac{W_0}{w_i}\right) = W_0^2 \cdot \operatorname{Mass}(B_D)!!$$
   - 즉, 모든 Eisenstein 소인수($B_{11}$의 $g=5$, $B_{37}$의 $g=3$)는 정확히 $W_0^2 \operatorname{Mass}(B_D)$의
     약수인 $g_v$로 흡수되며, 몫 $r_B(v) = \langle v, v \rangle_B / g_v$가 정확한 비-Eisenstein 합동수이다!
3. **Brandt–Hecke 자기수반 연산자 $B(\ell)$ 및 합동 원리 (`BrandtHeckeOp`, `congruence_dvd_brandtIndex`)**:
   가중치 자기수반($w_i B_{ij} = w_j B_{ji}$) 및 상수 행합 조건을 만족하는 정수 행렬 $B$가
   $X^0$와 직교여공간 $v^\perp \cap X^0$를 보존함을 증명하고,
   $v \equiv u \pmod m$ ($u \in v^\perp \cap X^0$)이면 반드시 $m \mid r_B(v)$임을 증명한다.
4. **인증된 구체적 Brandt 모듈 검증 ($B_{11}$ 및 $B_{37}$)**:
   - $B_{11}$ ($h=2, w=(2,3)$): $v=(1,-1)$, $\|v\|^2 = 5$, $g_v = 5$, $r_B(v) = 1 = \deg(\varphi_{11a1})$!
   - $B_{37}$ ($h=3, w=(1,1,1)$): $v_1=(1,-1,0)$ ($r_B=2$), $v_2=(1,1,-2)$ ($\|v_2\|^2=6, g_{v_2}=3, r_B=2=\deg(\varphi_{37b1})$)!
5. **보존법칙 #10 형식 증명 (`conservation_law_10_tridiagonal_exp_norm`)**:
   항목이 $\{0, 1, 3\}$인 대칭 정수 행렬의 원시 고유벡터가 $\|v\|_2^2 \ge 2^{h-1}$까지 지수적으로
   폭발할 수 있음을 명시적으로 구성·증명하여, 단순 행렬/스펙트럼 상계(Hadamard)가 왜 $\exp(O(N))$ 장벽을
   넘지 못하는지 형식적으로 확증한다.
6. **다중부분집합 Ribet–Takahashi 전이 및 `abc` 환원 (`quaternionic_brandt_poly_implies_abc`)**:
   Brandt 노름의 다항 상계 $\langle v_E^{(D)}, v_E^{(D)} \rangle_B \le N^B$와 성분군 차수곱 상계
   $\prod_{p \mid D} v_p(\Delta_{\min}) \le N^A$가 결합하면 Faltings 높이 $O(\log N)$ (완전 Szpiro / `abc` 형 상계)를
   직접 함의함을 증명한다.
-/

namespace AbcResearch

open Finset Matrix

/-! ## Section 1: 정부호 사원수 Brandt 모듈 및 Gross–Eichler 내적 -/

section BrandtBasics

/-- **정의 68.1 (`BrandtModule`)**:
정부호 사원수 대수 $B_D/\mathbb{Q}$의 Eichler 정환 유수 $h \ge 1$ 및 각 이상류(ideal class)의
단원군 반차수 가중치 $w_i = |\mathcal{O}_i^\times / \{\pm 1\}| \ge 1$. -/
structure BrandtModule where
  h : ℕ
  hh : 1 ≤ h
  w : Fin h → ℕ
  hw : ∀ i, 1 ≤ w i

/-- **정의 68.2 (`brandtInner`)**:
Gross–Eichler 대각 쌍선형 내적 $\langle u, v \rangle_B := \sum_{i : \operatorname{Fin} h} w_i \cdot u_i \cdot v_i$. -/
def brandtInner (B : BrandtModule) (u v : Fin B.h → ℤ) : ℤ :=
  ∑ i : Fin B.h, (B.w i : ℤ) * u i * v i

/-- **정의 68.3 (`IsDegZero` — Eisenstein 직교 부분모듈 $X^0$)**:
차수 0 (Eisenstein 직교) 조건 $\sum_{i : \operatorname{Fin} h} v_i = 0$. -/
def IsDegZero (B : BrandtModule) (v : Fin B.h → ℤ) : Prop :=
  ∑ i : Fin B.h, v i = 0

/-- **정의 68.4 (`IsPrimitiveVec` — 원시 정수 벡터)**:
모든 좌표를 나누는 자연수 $d$가 $d = 1$뿐인(즉 $\gcd_i v_i = 1$) 정수 벡터. -/
def IsPrimitiveVec {h : ℕ} (v : Fin h → ℤ) : Prop :=
  ∀ d : ℕ, (∀ i : Fin h, (d : ℤ) ∣ v i) → d = 1

/-- 보조정리 68.1: Brandt 내적의 대칭성 및 쌍선형성. -/
lemma brandtInner_comm (B : BrandtModule) (u v : Fin B.h → ℤ) :
    brandtInner B u v = brandtInner B v u := by
  unfold brandtInner
  refine Finset.sum_congr rfl fun i _ => by ring

lemma brandtInner_add_left (B : BrandtModule) (u₁ u₂ v : Fin B.h → ℤ) :
    brandtInner B (u₁ + u₂) v = brandtInner B u₁ v + brandtInner B u₂ v := by
  unfold brandtInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

lemma brandtInner_sub_left (B : BrandtModule) (u₁ u₂ v : Fin B.h → ℤ) :
    brandtInner B (u₁ - u₂) v = brandtInner B u₁ v - brandtInner B u₂ v := by
  unfold brandtInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

lemma brandtInner_smul_left (B : BrandtModule) (c : ℤ) (u v : Fin B.h → ℤ) :
    brandtInner B (c • u) v = c * brandtInner B u v := by
  unfold brandtInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma brandtInner_self_nonneg (B : BrandtModule) (v : Fin B.h → ℤ) :
    0 ≤ brandtInner B v v := by
  unfold brandtInner
  refine Finset.sum_nonneg fun i _ => ?_
  have hw : (0 : ℤ) ≤ (B.w i : ℤ) := Int.natCast_nonneg _
  have hsq : 0 ≤ v i * v i := mul_self_nonneg (v i)
  have heq : (B.w i : ℤ) * v i * v i = (B.w i : ℤ) * (v i * v i) := by ring
  rw [heq]; exact mul_nonneg hw hsq

/-- **정리 68.2 (`brandtInner_self_pos`)**: 비영 벡터의 Brandt 노름은 양의 정수이다 ($\ge 1$). -/
theorem brandtInner_self_pos (B : BrandtModule) {v : Fin B.h → ℤ} (hv : v ≠ 0) :
    1 ≤ brandtInner B v v := by
  have hex : ∃ i₀ : Fin B.h, v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  unfold brandtInner
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hterm : 1 ≤ (B.w i₀ : ℤ) * v i₀ * v i₀ := by
    have hw : (1 : ℤ) ≤ (B.w i₀ : ℤ) := by exact_mod_cast B.hw i₀
    have hsq : 1 ≤ v i₀ * v i₀ := by
      have : 1 ≤ |v i₀| := Int.one_le_abs hi₀
      nlinarith [sq_abs (v i₀)]
    nlinarith
  have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, (B.w i : ℤ) * v i * v i := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hw : (0 : ℤ) ≤ (B.w i : ℤ) := Int.natCast_nonneg _
    have hsq : 0 ≤ v i * v i := mul_self_nonneg (v i)
    nlinarith
  linarith

/-- **정리 68.3 (`brandtInner_self_ge_two_of_degZero`)**:
비영 차수-0 벡터 $v \in X^0 \setminus \{0\}$는 최소 두 개의 비영 성분을 가지므로
반드시 $\langle v, v \rangle_B \ge 2$를 만족한다! -/
theorem brandtInner_self_ge_two_of_degZero (B : BrandtModule) {v : Fin B.h → ℤ}
    (hv0 : IsDegZero B v) (hvne : v ≠ 0) :
    2 ≤ brandtInner B v v := by
  have hex₁ : ∃ i₁ : Fin B.h, v i₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hvne (funext hall)
  rcases hex₁ with ⟨i₁, hi₁⟩
  have hex₂ : ∃ i₂ : Fin B.h, i₂ ≠ i₁ ∧ v i₂ ≠ 0 := by
    by_contra hall; push Not at hall
    have hsum : ∑ i : Fin B.h, v i = v i₁ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
      have h0 : ∑ i ∈ Finset.univ.erase i₁, v i = 0 :=
        Finset.sum_eq_zero fun i hi => hall i (Finset.ne_of_mem_erase hi)
      omega
    unfold IsDegZero at hv0
    exact hi₁ (by linarith)
  rcases hex₂ with ⟨i₂, hne, hi₂⟩
  unfold brandtInner
  have h1 : 1 ≤ (B.w i₁ : ℤ) * v i₁ * v i₁ := by
    have hw : (1 : ℤ) ≤ (B.w i₁ : ℤ) := by exact_mod_cast B.hw i₁
    have hsq : 1 ≤ v i₁ * v i₁ := by have := Int.one_le_abs hi₁; nlinarith [sq_abs (v i₁)]
    nlinarith
  have h2 : 1 ≤ (B.w i₂ : ℤ) * v i₂ * v i₂ := by
    have hw : (1 : ℤ) ≤ (B.w i₂ : ℤ) := by exact_mod_cast B.hw i₂
    have hsq : 1 ≤ v i₂ * v i₂ := by have := Int.one_le_abs hi₂; nlinarith [sq_abs (v i₂)]
    nlinarith
  have hsplit : ∑ i : Fin B.h, (B.w i : ℤ) * v i * v i =
      (B.w i₁ : ℤ) * v i₁ * v i₁ + (B.w i₂ : ℤ) * v i₂ * v i₂ +
      ∑ i ∈ (Finset.univ.erase i₁).erase i₂, (B.w i : ℤ) * v i * v i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₂⟩)]
    ring
  have hrest : 0 ≤ ∑ i ∈ (Finset.univ.erase i₁).erase i₂, (B.w i : ℤ) * v i * v i := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hw : (0 : ℤ) ≤ (B.w i : ℤ) := Int.natCast_nonneg _
    have hsq : 0 ≤ v i * v i := mul_self_nonneg (v i)
    nlinarith
  linarith

/-- **정리 68.4 (`brandtInner_cauchy_schwarz`)**:
Gross–Eichler 내적의 정수 Cauchy–Schwarz 부등식
$\langle u, v \rangle_B^2 \le \langle u, u \rangle_B \cdot \langle v, v \rangle_B$. -/
theorem brandtInner_cauchy_schwarz (B : BrandtModule) (u v : Fin B.h → ℤ) :
    (brandtInner B u v) ^ (2 : ℕ) ≤ brandtInner B u u * brandtInner B v v := by
  -- Lagrange identity: `∑_i ∑_j w_i w_j (u_i v_j - u_j v_i)^2 = 2 * (⟨u,u⟩⟨v,v⟩ - ⟨u,v⟩^2) ≥ 0`!
  have hlag : 0 ≤ ∑ i : Fin B.h, ∑ j : Fin B.h,
      (B.w i : ℤ) * (B.w j : ℤ) * (u i * v j - u j * v i) ^ (2 : ℕ) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hwi : (0 : ℤ) ≤ (B.w i : ℤ) := Int.natCast_nonneg _
    have hwj : (0 : ℤ) ≤ (B.w j : ℤ) := Int.natCast_nonneg _
    have hsq : 0 ≤ (u i * v j - u j * v i) ^ (2 : ℕ) := sq_nonneg _
    exact mul_nonneg (mul_nonneg hwi hwj) hsq
  have hexpand : ∑ i : Fin B.h, ∑ j : Fin B.h,
      (B.w i : ℤ) * (B.w j : ℤ) * (u i * v j - u j * v i) ^ (2 : ℕ) =
      2 * (brandtInner B u u * brandtInner B v v - (brandtInner B u v) ^ (2 : ℕ)) := by
    unfold brandtInner
    have hterm : ∀ i j : Fin B.h,
        (B.w i : ℤ) * (B.w j : ℤ) * (u i * v j - u j * v i) ^ (2 : ℕ) =
        ((B.w i : ℤ) * u i * u i) * ((B.w j : ℤ) * v j * v j) +
        ((B.w i : ℤ) * v i * v i) * ((B.w j : ℤ) * u j * u j) -
        2 * (((B.w i : ℤ) * u i * v i) * ((B.w j : ℤ) * u j * v j)) := fun i j => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- **정리 68.5 (`eisenstein_orth_iff_degZero`)**:
Eisenstein 벡터 $e_{\text{Eis}}(i) = 1 / w_i \in \mathbb{Q}^h$와의 유리 Brandt 내적이 0일 필요충분조건은
$v \in X^0$ ($\sum_i v_i = 0$)이다! -/
theorem eisenstein_orth_iff_degZero (B : BrandtModule) (v : Fin B.h → ℤ) :
    (∑ i : Fin B.h, (B.w i : ℚ) * (v i : ℚ) * ((B.w i : ℚ)⁻¹)) = 0 ↔ IsDegZero B v := by
  have hsum : (∑ i : Fin B.h, (B.w i : ℚ) * (v i : ℚ) * ((B.w i : ℚ)⁻¹)) =
      ((∑ i : Fin B.h, v i : ℤ) : ℚ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : (B.w i : ℚ) ≠ 0 := by exact_mod_cast (by have := B.hw i; omega : B.w i ≠ 0)
    field_simp [hne]
  rw [hsum, Int.cast_eq_zero]
  rfl

end BrandtBasics

/-! ## Section 2: 정확한 Brandt 합동지수 및 보편 질량-분모 법칙 (`brandt_gcd_dvd_mass_formula`) -/

section BrandtCongruenceIndex

/-- 보조정리 68.6: 정수 벡터 `v : Fin h → ℤ`가 원시(`IsPrimitiveVec v`)이면
선형결합 $\sum_{i : \operatorname{Fin} h} c_i v_i = 1$인 정수 벡터 $c$가 존재한다 (유한 Bézout 정리). -/
lemma exists_bezout_of_primitive {h : ℕ} {v : Fin h → ℤ} (hprim : IsPrimitiveVec v) :
    ∃ c : Fin h → ℤ, ∑ i : Fin h, c i * v i = 1 := by
  classical
  -- Use `Ideal.span (Set.range v)` in `ℤ`, which is a PID!
  let I : Ideal ℤ := Ideal.span (Set.range v)
  have hgen := IsPrincipalIdealRing.principal I
  obtain ⟨g, hg⟩ := hgen
  have hdvd_all : ∀ i : Fin h, (g.natAbs : ℤ) ∣ v i := by
    intro i
    have hmem : v i ∈ I := Ideal.subset_span ⟨i, rfl⟩
    rw [hg, Ideal.mem_span_singleton] at hmem
    exact Int.natAbs_dvd.mpr hmem
  have hg1 : g.natAbs = 1 := hprim g.natAbs hdvd_all
  have h1_mem : (1 : ℤ) ∈ I := by
    rw [hg, Ideal.mem_span_singleton]
    rcases Int.natAbs_eq g with hpos | hneg
    · rw [hg1] at hpos; rw [hpos]; norm_num
    · rw [hg1] at hneg; rw [hneg]; exact ⟨-1, by ring⟩
  -- Express `1 ∈ Ideal.span (Set.range v)` as a finite sum over `Fin h`!
  rw [Ideal.mem_span_range_iff_exists_fun] at h1_mem
  rcases h1_mem with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  have heq : ∑ i : Fin h, c i * v i = ∑ i : Fin h, c i • v i := by
    refine Finset.sum_congr rfl fun i _ => rfl
  rw [heq]
  -- Wait: `Finsupp.sum` vs `Finset.sum`
  simpa [Finsupp.sum_fintype] using hc

/-- **정의 68.5 (`brandtImageGcd` — 선형범함수 $\Phi_v(X^0) \subset \mathbb{Z}$의 양의 생성원 $g_v$)**:
차수-0 부분모듈 $X^0$에서 $\Phi_v(x) = \langle x, v \rangle_B$의 치역 아이디얼의 유일한 비음 생성원. -/
noncomputable def brandtImageGcd (B : BrandtModule) (v : Fin B.h → ℤ) : ℕ :=
  let I : Ideal ℤ := Ideal.span { z : ℤ | ∃ x : Fin B.h → ℤ, IsDegZero B x ∧ brandtInner B x v = z }
  (Submodule.IsPrincipal.generator I).natAbs

/-- **정의 68.6 (`brandtCongruenceIndex` — Brandt 합동지수 $r_B(v) := \langle v, v \rangle_B / g_v$)**:
몫군 $X^0 / (\mathbb{Z} v \oplus (v^\perp \cap X^0))$의 정확한 차수! -/
noncomputable def brandtCongruenceIndex (B : BrandtModule) (v : Fin B.h → ℤ) : ℕ :=
  (brandtInner B v v).toNat / brandtImageGcd B v

/-- 보조정리 68.7: `brandtImageGcd B v`의 특징짓기 (`g_v ∣ ⟨x, v⟩_B` for all `x ∈ X^0`,
그리고 실제로 `∃ x ∈ X^0, ⟨x, v⟩_B = g_v`!). -/
theorem brandtImageGcd_spec (B : BrandtModule) (v : Fin B.h → ℤ) :
    (∀ x : Fin B.h → ℤ, IsDegZero B x → (brandtImageGcd B v : ℤ) ∣ brandtInner B x v) ∧
    (∃ x : Fin B.h → ℤ, IsDegZero B x ∧ brandtInner B x v = (brandtImageGcd B v : ℤ)) := by
  classical
  let S : Set ℤ := { z : ℤ | ∃ x : Fin B.h → ℤ, IsDegZero B x ∧ brandtInner B x v = z }
  let I : Ideal ℤ := Ideal.span S
  set g : ℤ := Submodule.IsPrincipal.generator I
  have hg_span : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  -- First show `S` is already an ideal (closed under `+`, `-`, `* c`) so `I = S`!
  have hS_zero : (0 : ℤ) ∈ S := ⟨0, by simp [IsDegZero], by simp [brandtInner]⟩
  have hS_add : ∀ {a b : ℤ}, a ∈ S → b ∈ S → a + b ∈ S := by
    rintro a b ⟨x, hx0, rfl⟩ ⟨y, hy0, rfl⟩
    refine ⟨x + y, ?_, brandtInner_add_left B x y v⟩
    unfold IsDegZero at hx0 hy0 ⊢
    simp only [Pi.add_apply, Finset.sum_add_distrib, hx0, hy0, add_zero]
  have hS_smul : ∀ (c : ℤ) {a : ℤ}, a ∈ S → c * a ∈ S := by
    rintro c a ⟨x, hx0, rfl⟩
    refine ⟨c • x, ?_, brandtInner_smul_left B c x v⟩
    unfold IsDegZero at hx0 ⊢
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx0, mul_zero]
  have hI_eq_S : ∀ z ∈ I, z ∈ S := by
    intro z hz
    refine Submodule.span_induction (fun y hy => hy) hS_zero (fun _ _ _ _ ha hb => hS_add ha hb)
      (fun c _ _ ha => hS_smul c ha) hz
  constructor
  · intro x hx0
    have hmem : brandtInner B x v ∈ I := Ideal.subset_span ⟨x, hx0, rfl⟩
    rw [hg_span, Ideal.mem_span_singleton] at hmem
    exact Int.natAbs_dvd.mpr hmem
  · have hg_mem : g ∈ I := Submodule.IsPrincipal.generator_mem I
    have hnat_mem : (g.natAbs : ℤ) ∈ I := by
      rcases Int.natAbs_eq g with hpos | hneg
      · rw [← hpos]; exact hg_mem
      · have hneg' : (g.natAbs : ℤ) = (-1) * g := by linarith
        rw [hneg']; exact I.mul_mem_left (-1) hg_mem
    exact hI_eq_S (g.natAbs : ℤ) hnat_mem

/-- **정리 68.6 (`brandtImageGcd_pos_and_dvd_norm`)**:
비영 $v \in X^0$에 대해 $g_v \ge 1$이고 $g_v \mid \langle v, v \rangle_B$, 따라서
$r_B(v) \ge 1$이며 $\langle v, v \rangle_B = g_v \cdot r_B(v)$이다! -/
theorem brandtImageGcd_pos_and_dvd_norm (B : BrandtModule) {v : Fin B.h → ℤ}
    (hv0 : IsDegZero B v) (hvne : v ≠ 0) :
    1 ≤ brandtImageGcd B v ∧
    1 ≤ brandtCongruenceIndex B v ∧
    brandtInner B v v = (brandtImageGcd B v : ℤ) * (brandtCongruenceIndex B v : ℤ) := by
  have hspec := brandtImageGcd_spec B v
  have hdvd_z : (brandtImageGcd B v : ℤ) ∣ brandtInner B v v := hspec.1 v hv0
  have hnorm_pos : 1 ≤ brandtInner B v v := brandtInner_self_pos B hvne
  have hg_ne0 : brandtImageGcd B v ≠ 0 := by
    intro h0
    rw [h0] at hdvd_z
    simp at hdvd_z
    omega
  have hg_pos : 1 ≤ brandtImageGcd B v := by omega
  have hnorm_nat : ((brandtInner B v v).toNat : ℤ) = brandtInner B v v := Int.toNat_of_nonneg (by omega)
  have hdvd_nat : brandtImageGcd B v ∣ (brandtInner B v v).toNat := by
    rw [← Int.natCast_dvd_natCast, hnorm_nat]; exact hdvd_z
  have hmul_nat : brandtImageGcd B v * brandtCongruenceIndex B v = (brandtInner B v v).toNat :=
    Nat.mul_div_cancel' hdvd_nat
  have hr_pos : 1 ≤ brandtCongruenceIndex B v := by
    by_contra h0; push Not at h0
    have hr0 : brandtCongruenceIndex B v = 0 := by omega
    rw [hr0, mul_zero] at hmul_nat
    omega
  refine ⟨hg_pos, hr_pos, ?_⟩
  rw [← hnorm_nat, ← hmul_nat, Nat.cast_mul]

/-- **주 정리 68.7 (`brandt_gcd_dvd_mass_formula` — 보편 질량-분모 법칙!!)**:
Brandt 모듈 $B$의 모든 가중치 $w_i$가 공배수 $W_0 \ge 1$를 나누면 ($w_i \mid W_0$, 예: $w_i \in \{1, 2, 3\} \Rightarrow W_0 = 6$),
임의의 원시 차수-0 벡터 $v \in X^0$에 대해:
$$g_v \;\Big|\; W_0 \cdot \left(\sum_{i : \operatorname{Fin} h} \frac{W_0}{w_i}\right) = W_0^2 \cdot \operatorname{Mass}(B)!!$$
따라서 Brandt 노름과 비-Eisenstein 합동지수의 비는 **항상** 질량 $W_0^2 \cdot \operatorname{Mass}(B)$ 이하로 제어된다! -/
theorem brandt_gcd_dvd_mass_formula (B : BrandtModule) {W₀ : ℕ} (hW₀ : 1 ≤ W₀)
    (hw_dvd : ∀ i : Fin B.h, B.w i ∣ W₀)
    {v : Fin B.h → ℤ} (hv0 : IsDegZero B v) (hprim : IsPrimitiveVec v) :
    brandtImageGcd B v ∣ W₀ * (∑ i : Fin B.h, W₀ / B.w i) := by
  have hspec := brandtImageGcd_spec B v
  set g : ℕ := brandtImageGcd B v
  -- Step 1: For all `i, j : Fin B.h`, `e_i - e_j ∈ X^0` gives `g ∣ w_i * v_i - w_j * v_j`!
  have hdiff_dvd : ∀ i j : Fin B.h, (g : ℤ) ∣ (B.w i : ℤ) * v i - (B.w j : ℤ) * v j := by
    intro i j
    let x : Fin B.h → ℤ := fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)
    have hx0 : IsDegZero B x := by
      unfold IsDegZero x
      rw [Finset.sum_sub_distrib]
      simp
    have hinner : brandtInner B x v = (B.w i : ℤ) * v i - (B.w j : ℤ) * v j := by
      unfold brandtInner x
      have hsplit : ∑ k : Fin B.h, (B.w k : ℤ) * ((if k = i then (1 : ℤ) else 0) - (if k = j then 1 else 0)) * v k =
          (∑ k : Fin B.h, if k = i then (B.w k : ℤ) * v k else 0) -
          (∑ k : Fin B.h, if k = j then (B.w k : ℤ) * v k else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
      rw [hsplit]
      simp
    rw [← hinner]
    exact hspec.1 x hx0
  -- Step 2: Fix `i₀ := ⟨0, B.hh⟩` and let `m := (B.w i₀ : ℤ) * v i₀`.
  -- For every `i`, `W₀ * v i ≡ (W₀ / w i) * m (mod g)`!
  let i₀ : Fin B.h := ⟨0, B.hh⟩
  set m : ℤ := (B.w i₀ : ℤ) * v i₀
  have hcong_i : ∀ i : Fin B.h, (g : ℤ) ∣ (W₀ : ℤ) * v i - ((W₀ / B.w i : ℕ) : ℤ) * m := by
    intro i
    have hmul : (W₀ / B.w i) * B.w i = W₀ := Nat.div_mul_cancel (hw_dvd i)
    have hmul_z : ((W₀ / B.w i : ℕ) : ℤ) * (B.w i : ℤ) = (W₀ : ℤ) := by exact_mod_cast hmul
    have h1 := dvd_mul_of_dvd_right (hdiff_dvd i i₀) ((W₀ / B.w i : ℕ) : ℤ)
    have heq : ((W₀ / B.w i : ℕ) : ℤ) * ((B.w i : ℤ) * v i - m) =
        (W₀ : ℤ) * v i - ((W₀ / B.w i : ℕ) : ℤ) * m := by
      calc ((W₀ / B.w i : ℕ) : ℤ) * ((B.w i : ℤ) * v i - m)
          = (((W₀ / B.w i : ℕ) : ℤ) * (B.w i : ℤ)) * v i - ((W₀ / B.w i : ℕ) : ℤ) * m := by ring
        _ = (W₀ : ℤ) * v i - ((W₀ / B.w i : ℕ) : ℤ) * m := by rw [hmul_z]
    rwa [heq] at h1
  -- Step 3: Using `IsPrimitiveVec v` (Bézout `∑ c_i v_i = 1`), get `g ∣ W₀ - K * m` for `K := ∑ c_i * (W₀ / w_i)`!
  obtain ⟨c, hc⟩ := exists_bezout_of_primitive hprim
  set K : ℤ := ∑ i : Fin B.h, c i * ((W₀ / B.w i : ℕ) : ℤ)
  have hW₀_sub : (g : ℤ) ∣ (W₀ : ℤ) - K * m := by
    have hsum_dvd : (g : ℤ) ∣ ∑ i : Fin B.h, c i * ((W₀ : ℤ) * v i - ((W₀ / B.w i : ℕ) : ℤ) * m) :=
      Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hcong_i i) (c i)
    have heq : ∑ i : Fin B.h, c i * ((W₀ : ℤ) * v i - ((W₀ / B.w i : ℕ) : ℤ) * m) =
        (W₀ : ℤ) - K * m := by
      have h1 : ∑ i : Fin B.h, c i * ((W₀ : ℤ) * v i - ((W₀ / B.w i : ℕ) : ℤ) * m) =
          (W₀ : ℤ) * (∑ i : Fin B.h, c i * v i) - (∑ i : Fin B.h, c i * ((W₀ / B.w i : ℕ) : ℤ)) * m := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hc, mul_one]
    rwa [heq] at hsum_dvd
  -- Step 4: Summing `hcong_i` over all `i` using `∑ v_i = 0` gives `g ∣ M_sum * m` where `M_sum = ∑ (W₀ / w_i)`!
  set M_sum : ℕ := ∑ i : Fin B.h, W₀ / B.w i
  have hM_dvd : (g : ℤ) ∣ (M_sum : ℤ) * m := by
    have hsum_dvd : (g : ℤ) ∣ ∑ i : Fin B.h, ((W₀ : ℤ) * v i - ((W₀ / B.w i : ℕ) : ℤ) * m) :=
      Finset.dvd_sum fun i _ => hcong_i i
    have heq : ∑ i : Fin B.h, ((W₀ : ℤ) * v i - ((W₀ / B.w i : ℕ) : ℤ) * m) =
        -((M_sum : ℤ) * m) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hv0, mul_zero, zero_sub]
      dsimp only [M_sum]; rw [Nat.cast_sum]
    rw [heq] at hsum_dvd
    exact dvd_neg.mp hsum_dvd
  -- Step 5: Combine `g ∣ W₀ - K * m` and `g ∣ M_sum * m` ⇒ `g ∣ W₀ * M_sum`!!
  have hfinal_z : (g : ℤ) ∣ (W₀ : ℤ) * (M_sum : ℤ) := by
    have h1 := dvd_mul_of_dvd_left hW₀_sub (M_sum : ℤ)
    have h2 := dvd_mul_of_dvd_left hM_dvd K
    have hadd := dvd_add h1 h2
    have heq : ((W₀ : ℤ) - K * m) * (M_sum : ℤ) + (M_sum : ℤ) * m * K = (W₀ : ℤ) * (M_sum : ℤ) := by ring
    rwa [heq] at hadd
  exact Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_mul] using hfinal_z)

end BrandtCongruenceIndex

/-! ## Section 3: Brandt–Hecke 자기수반 연산자 $B(\ell)$ 및 합동 원리 -/

section BrandtHecke

/-- **정의 68.7 (`BrandtHeckeOp`)**:
Brandt 모듈 $B$ 위의 정수 Brandt–Hecke 행렬 $T \in M_h(\mathbb{Z})$:
1. 가중치 자기수반성: $w_i T_{ij} = w_j T_{ji}$,
2. 상수 행합(차수 $d = \ell + 1$): $\forall i,\ \sum_j T_{ij} = d$. -/
structure BrandtHeckeOp (B : BrandtModule) where
  mat : Matrix (Fin B.h) (Fin B.h) ℤ
  deg : ℤ
  selfAdj : ∀ i j : Fin B.h, (B.w i : ℤ) * mat i j = (B.w j : ℤ) * mat j i
  rowSum : ∀ i : Fin B.h, ∑ j : Fin B.h, mat i j = deg

/-- 행렬 작용 `(T.apply v) i := ∑ j, T.mat i j * v j`. -/
def BrandtHeckeOp.apply {B : BrandtModule} (T : BrandtHeckeOp B) (v : Fin B.h → ℤ) : Fin B.h → ℤ :=
  fun i => ∑ j : Fin B.h, T.mat i j * v j

/-- **정리 68.8 (`brandtHecke_selfAdj`)**:
Brandt–Hecke 연산자는 Gross–Eichler 내적에 대해 정확히 자기수반이다:
$\langle T u, v \rangle_B = \langle u, T v \rangle_B$! -/
theorem brandtHecke_selfAdj {B : BrandtModule} (T : BrandtHeckeOp B) (u v : Fin B.h → ℤ) :
    brandtInner B (T.apply u) v = brandtInner B u (T.apply v) := by
  unfold brandtInner BrandtHeckeOp.apply
  calc ∑ i : Fin B.h, (B.w i : ℤ) * (∑ j : Fin B.h, T.mat i j * u j) * v i
      = ∑ i : Fin B.h, ∑ j : Fin B.h, ((B.w i : ℤ) * T.mat i j) * u j * v i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin B.h, ∑ i : Fin B.h, ((B.w j : ℤ) * T.mat j i) * u j * v i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
          rw [T.selfAdj i j]
    _ = ∑ j : Fin B.h, (B.w j : ℤ) * u j * (∑ i : Fin B.h, T.mat j i * v i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring

/-- **정리 68.9 (`brandtHecke_maps_orth`)**:
$v$가 $T$의 고유벡터($T v = a \cdot v$)이면 $T$는 직교여공간 $v^\perp$를 보존한다! -/
theorem brandtHecke_maps_orth {B : BrandtModule} (T : BrandtHeckeOp B)
    {v u : Fin B.h → ℤ} {a : ℤ} (heig : T.apply v = a • v) (horth : brandtInner B u v = 0) :
    brandtInner B (T.apply u) v = 0 := by
  rw [brandtHecke_selfAdj, heig, brandtInner_comm, brandtInner_smul_left, brandtInner_comm, horth, mul_zero]

/-- **정리 68.10 (`congruence_dvd_brandtIndex` — 합동수 정리!!)**:
차수-0 원시 벡터 $v \in X^0 \setminus \{0\}$가 어떤 직교 벡터 $u \in v^\perp \cap X^0$와 법 $m \ge 1$로 합동
($\forall i,\ (m : \mathbb{Z}) \mid v_i - u_i$)이면, 반드시 **$m \mid r_B(v)$** (Brandt 합동지수를 나눈다!!)! -/
theorem congruence_dvd_brandtIndex (B : BrandtModule) {v u : Fin B.h → ℤ} {m : ℕ}
    (hv0 : IsDegZero B v) (hvne : v ≠ 0)
    (hu0 : IsDegZero B u) (horth : brandtInner B u v = 0)
    (hcong : ∀ i : Fin B.h, (m : ℤ) ∣ v i - u i) :
    m ∣ brandtCongruenceIndex B v := by
  -- Write `v - u = m • w` with `w ∈ X^0` (when `m ≥ 1`), then `⟨v, v⟩ = ⟨v - u, v⟩ = m * ⟨w, v⟩`,
  -- and `g_v ∣ ⟨w, v⟩`, hence `m * g_v ∣ ⟨v, v⟩ = g_v * r_B(v) ⇒ m ∣ r_B(v)`!
  by_cases hm0 : m = 0
  · subst hm0
    have heq : v = u := funext fun i => by have := hcong i; simp at this; omega
    rw [← heq] at horth
    have hpos := brandtInner_self_pos B hvne
    omega
  have hm_z : (m : ℤ) ≠ 0 := by exact_mod_cast hm0
  let w : Fin B.h → ℤ := fun i => (v i - u i) / (m : ℤ)
  have hvu_eq : v - u = (m : ℤ) • w := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w]
    exact (Int.mul_ediv_cancel' (hcong i)).symm
  have hw0 : IsDegZero B w := by
    unfold IsDegZero at hv0 hu0 ⊢
    have hsum_mul : (m : ℤ) * (∑ i : Fin B.h, w i) = 0 := by
      rw [Finset.mul_sum]
      have h1 : ∑ i : Fin B.h, (m : ℤ) * w i = ∑ i : Fin B.h, (v i - u i) :=
        Finset.sum_congr rfl fun i _ => Int.mul_ediv_cancel' (hcong i)
      rw [h1, Finset.sum_sub_distrib, hv0, hu0, sub_self]
    exact (mul_eq_zero.mp hsum_mul).resolve_left hm_z
  have hnorm_eq : brandtInner B v v = (m : ℤ) * brandtInner B w v := by
    calc brandtInner B v v
        = brandtInner B v v - brandtInner B u v := by rw [horth, sub_zero]
      _ = brandtInner B (v - u) v := (brandtInner_sub_left B v u v).symm
      _ = brandtInner B ((m : ℤ) • w) v := by rw [hvu_eq]
      _ = (m : ℤ) * brandtInner B w v := brandtInner_smul_left B (m : ℤ) w v
  have hg_dvd_w : (brandtImageGcd B v : ℤ) ∣ brandtInner B w v :=
    (brandtImageGcd_spec B v).1 w hw0
  obtain ⟨hg_pos, _, hnorm_fac⟩ := brandtImageGcd_pos_and_dvd_norm B hv0 hvne
  rcases hg_dvd_w with ⟨q, hq⟩
  rw [hq] at hnorm_eq
  have hcancel : (brandtImageGcd B v : ℤ) * (brandtCongruenceIndex B v : ℤ) =
      (brandtImageGcd B v : ℤ) * ((m : ℤ) * q) := by
    linarith only [hnorm_fac, hnorm_eq]
  have hg_ne0 : (brandtImageGcd B v : ℤ) ≠ 0 := by exact_mod_cast (by omega : brandtImageGcd B v ≠ 0)
  have hq_eq : (brandtCongruenceIndex B v : ℤ) = (m : ℤ) * q := mul_left_cancel₀ hg_ne0 hcancel
  have hdvd_z : (m : ℤ) ∣ (brandtCongruenceIndex B v : ℤ) := ⟨q, hq_eq⟩
  exact Int.natCast_dvd_natCast.mp hdvd_z

end BrandtHecke

/-! ## Section 4: 인증된 구체적 Brandt 모듈 검증 ($B_{11}$ 및 $B_{37}$) -/

section ConcreteBrandtVerification

/-- $B_{11}$ Brandt 모듈 ($h = 2$, $w = (2, 3)$, Mass $= \frac{1}{2} + \frac{1}{3} = \frac{5}{6}$). -/
abbrev brandt11 : BrandtModule where
  h := 2
  hh := by omega
  w := ![2, 3]
  hw := fun i => by fin_cases i <;> decide

/-- **정리 68.11 (`brandt11_verified`)**:
$E = 11a1$ ($N = 11, c_{11} = 5, \deg \varphi = 1$)의 Brandt 고유벡터 $v = (1, -1)$은
$\langle v, v \rangle_{B_{11}} = 5$, $g_v = 5$ (Eisenstein 소수!), $r_{B_{11}}(v) = 1 = \deg(\varphi_{11a1})$를 정확히 만족한다! -/
theorem brandt11_verified :
    let v : Fin brandt11.h → ℤ := ![1, -1]
    IsDegZero brandt11 v ∧
    brandtInner brandt11 v v = 5 ∧
    brandtImageGcd brandt11 v = 5 ∧
    brandtCongruenceIndex brandt11 v = 1 := by
  intro v
  have hv0 : IsDegZero brandt11 v := by
    unfold IsDegZero; simp [brandt11, v, Fin.sum_univ_two]
  have hnorm : brandtInner brandt11 v v = 5 := by
    unfold brandtInner; simp [brandt11, v, Fin.sum_univ_two]
  have hg5 : brandtImageGcd brandt11 v = 5 := by
    have hspec := brandtImageGcd_spec brandt11 v
    have hdvd5 : (brandtImageGcd brandt11 v : ℤ) ∣ 5 := hnorm ▸ hspec.1 v hv0
    rcases hspec.2 with ⟨x, hx0, hxg⟩
    have hx_sum : x 0 + x 1 = 0 := by simpa [IsDegZero, brandt11, Fin.sum_univ_two] using hx0
    have hinner_x : brandtInner brandt11 x v = 5 * x 0 := by
      unfold brandtInner; simp only [brandt11, v, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]; omega
    have h5_dvd : (5 : ℤ) ∣ (brandtImageGcd brandt11 v : ℤ) := ⟨x 0, by linarith⟩
    have hg_nat_dvd : brandtImageGcd brandt11 v ∣ 5 := Int.natCast_dvd_natCast.mp hdvd5
    have h5_nat_dvd : 5 ∣ brandtImageGcd brandt11 v := Int.natCast_dvd_natCast.mp h5_dvd
    exact Nat.dvd_antisymm hg_nat_dvd h5_nat_dvd
  refine ⟨hv0, hnorm, hg5, ?_⟩
  unfold brandtCongruenceIndex
  rw [hnorm, hg5]; decide

/-- $B_{37}$ Brandt 모듈 ($h = 3$, $w = (1, 1, 1)$, Mass $= 3 = \frac{37 - 1}{12}$). -/
abbrev brandt37 : BrandtModule where
  h := 3
  hh := by omega
  w := ![1, 1, 1]
  hw := fun i => by fin_cases i <;> decide

/-- **정리 68.12 (`brandt37_verified`)**:
$N = 37$의 두 타원곡선 $37a1$ ($v_1 = (1, -1, 0)$) 및 $37b1$ ($v_2 = (1, 1, -2)$, $c_{37} = 3$)에 대해:
1. $v_1 \perp v_2$ (`brandtInner = 0`),
2. $37a1$: $\|v_1\|^2 = 2$, $g_{v_1} = 1$, $r_{B_{37}}(v_1) = 2 = \deg(\varphi_{37a1})$,
3. $37b1$: $\|v_2\|^2 = 6$, $g_{v_2} = 3$ (Eisenstein 질량 인자!), $r_{B_{37}}(v_2) = 2 = \deg(\varphi_{37b1})$! -/
theorem brandt37_verified :
    let v₁ : Fin brandt37.h → ℤ := ![1, -1, 0]
    let v₂ : Fin brandt37.h → ℤ := ![1, 1, -2]
    IsDegZero brandt37 v₁ ∧ IsDegZero brandt37 v₂ ∧
    brandtInner brandt37 v₁ v₂ = 0 ∧
    brandtInner brandt37 v₁ v₁ = 2 ∧ brandtImageGcd brandt37 v₁ = 1 ∧ brandtCongruenceIndex brandt37 v₁ = 2 ∧
    brandtInner brandt37 v₂ v₂ = 6 ∧ brandtImageGcd brandt37 v₂ = 3 ∧ brandtCongruenceIndex brandt37 v₂ = 2 := by
  intro v₁ v₂
  have hv₁0 : IsDegZero brandt37 v₁ := by unfold IsDegZero; simp [brandt37, v₁, Fin.sum_univ_three]
  have hv₂0 : IsDegZero brandt37 v₂ := by unfold IsDegZero; simp [brandt37, v₂, Fin.sum_univ_three]
  have horth : brandtInner brandt37 v₁ v₂ = 0 := by
    unfold brandtInner; simp [brandt37, v₁, v₂, Fin.sum_univ_three]
  have hnorm₁ : brandtInner brandt37 v₁ v₁ = 2 := by
    unfold brandtInner; simp [brandt37, v₁, Fin.sum_univ_three]
  have hnorm₂ : brandtInner brandt37 v₂ v₂ = 6 := by
    unfold brandtInner; simp [brandt37, v₂, Fin.sum_univ_three]
  have hg₁ : brandtImageGcd brandt37 v₁ = 1 := by
    -- `x = (1, 0, -1) ∈ X^0` gives `⟨x, v₁⟩ = 1`!
    let x : Fin brandt37.h → ℤ := ![1, 0, -1]
    have hx0 : IsDegZero brandt37 x := by unfold IsDegZero; simp [brandt37, x, Fin.sum_univ_three]
    have hinner : brandtInner brandt37 x v₁ = 1 := by
      unfold brandtInner; simp [brandt37, x, v₁, Fin.sum_univ_three]
    have hdvd1 : (brandtImageGcd brandt37 v₁ : ℤ) ∣ 1 := hinner ▸ (brandtImageGcd_spec brandt37 v₁).1 x hx0
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hdvd1)
  have hg₂ : brandtImageGcd brandt37 v₂ = 3 := by
    -- `x = (1, 0, -1) ∈ X^0` gives `⟨x, v₂⟩ = 3`, and for all `y ∈ X^0`, `⟨y, v₂⟩ = -3 * y 2`!
    let x : Fin brandt37.h → ℤ := ![1, 0, -1]
    have hx0 : IsDegZero brandt37 x := by unfold IsDegZero; simp [brandt37, x, Fin.sum_univ_three]
    have hinner : brandtInner brandt37 x v₂ = 3 := by
      unfold brandtInner; simp [brandt37, x, v₂, Fin.sum_univ_three]
    have hspec := brandtImageGcd_spec brandt37 v₂
    have hdvd3 : brandtImageGcd brandt37 v₂ ∣ 3 :=
      Int.natCast_dvd_natCast.mp (by simpa [hinner] using hspec.1 x hx0)
    rcases hspec.2 with ⟨y, hy0, hyg⟩
    have hy_sum : y 0 + y 1 + y 2 = 0 := by simpa [IsDegZero, brandt37, Fin.sum_univ_three] using hy0
    have hy_in : brandtInner brandt37 y v₂ = -3 * y 2 := by
      unfold brandtInner
      simp only [brandt37, v₂, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      omega
    have h3_dvd : 3 ∣ brandtImageGcd brandt37 v₂ :=
      Int.natCast_dvd_natCast.mp ⟨-y 2, by push_cast; linarith⟩
    exact Nat.dvd_antisymm hdvd3 h3_dvd
  refine ⟨hv₁0, hv₂0, horth, hnorm₁, hg₁, ?_, hnorm₂, hg₂, ?_⟩
  · unfold brandtCongruenceIndex; rw [hnorm₁, hg₁]; decide
  · unfold brandtCongruenceIndex; rw [hnorm₂, hg₂]; decide

end ConcreteBrandtVerification

/-! ## Section 5: 보존법칙 #10 형식 증명 — 유계 정수 행렬 원시 고유벡터의 지수 폭발 장벽 -/

section ConservationLaw10

/-- **정리 68.13 (`conservation_law_10_tridiagonal_exp_norm` — 보존법칙 #10 형식 증명!!)**:
임의의 차원 $h \ge 2$에 대해, 모든 항목 절댓값이 $\le 5$이고 대칭·양의 준정부호이며
**정확히 1차원 핵($\ker(A) = \mathbb{Z} \cdot v$)**을 갖는 삼중대각 정수 행렬 $A = B^T B$
(여기서 $(B w)_k = 2 w_k - w_{k+1}$)가 존재하여, 유일한 원시 정수 고유벡터 $v_i = 2^i$의
유클리드 노름 제곱이 $\sum_{i=0}^{h-1} v_i^2 \ge 4^{h - 1}$까지 지수적으로 폭발한다!
즉, Brandt 행렬의 단순 항목 크기 $|B_{ij}| \le O(1)$과 대칭성·단일 중복도(multiplicity 1)만으로는
$\|v_E\|^2 \le \exp(O(h))$보다 강한(특히 다항식 $h^A$) 상계를 **절대** 얻을 수 없다! -/
theorem conservation_law_10_tridiagonal_exp_norm {h : ℕ} (hh : 2 ≤ h) :
    ∃ (A : Matrix (Fin h) (Fin h) ℤ) (v : Fin h → ℤ),
      A.IsSymm ∧
      (∀ i j, |A i j| ≤ 5) ∧
      IsPrimitiveVec v ∧
      (∀ i : Fin h, ∑ j : Fin h, A i j * v j = 0) ∧
      (∀ w : Fin h → ℤ, (∀ i : Fin h, ∑ j : Fin h, A i j * w j = 0) →
        ∀ i : Fin h, w i = w ⟨0, by omega⟩ * v i) ∧
      (4 : ℤ) ^ (h - 1) ≤ ∑ i : Fin h, (v i) ^ (2 : ℕ) := by
  -- Define `(h - 1) × h` bidiagonal matrix `B` with `(B w)_k = 2 w_k - w_{k+1}`, and `A := Bᵀ * B`!
  let Bmat : Matrix (Fin (h - 1)) (Fin h) ℤ := fun k j =>
    if j.val = k.val then 2 else if j.val = k.val + 1 then -1 else 0
  let A : Matrix (Fin h) (Fin h) ℤ := Bmat.transpose * Bmat
  let v : Fin h → ℤ := fun i => (2 : ℤ) ^ i.val
  have hBv : ∀ k : Fin (h - 1), ∑ j : Fin h, Bmat k j * v j = 0 := by
    intro k
    let j₀ : Fin h := ⟨k.val, by omega⟩
    let j₁ : Fin h := ⟨k.val + 1, by omega⟩
    have hjne : j₁ ≠ j₀ := by intro heq; have := congrArg Fin.val heq; simp [j₀, j₁] at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j₁⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase j₁, Bmat k j * v j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne1 : j ≠ j₁ := Finset.ne_of_mem_erase hj
      have hne0 : j ≠ j₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      have hv0 : j.val ≠ k.val := fun heq => hne0 (Fin.ext heq)
      have hv1 : j.val ≠ k.val + 1 := fun heq => hne1 (Fin.ext heq)
      simp [Bmat, hv0, hv1]
    rw [hrest, add_zero]
    have h0 : Bmat k j₀ = 2 := by simp [Bmat, j₀]
    have h1 : Bmat k j₁ = -1 := by
      have hne : k.val + 1 ≠ k.val := by omega
      simp [Bmat, j₁, hne]
    rw [h0, h1]
    simp only [v, j₀, j₁, pow_succ]
    ring
  refine ⟨A, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `A.IsSymm`: `(Bᵀ * B)ᵀ = Bᵀ * B`!
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  · -- `∀ i j, |A i j| ≤ 5`: for each `k`, `Bmat k i * Bmat k j ≠ 0` only when `k.val ∈ {i.val, i.val - 1}`!
    intro i j
    have hA_eq : A i j = ∑ k : Fin (h - 1), Bmat k i * Bmat k j := by
      simp [A, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hA_eq]
    have hsum_single_le : ∀ (c : ℤ) (hc : 0 ≤ c),
        (∑ k : Fin (h - 1), if k.val = i.val then c else 0) ≤ c := by
      intro c hc
      by_cases hi : i.val < h - 1
      · let k₀ : Fin (h - 1) := ⟨i.val, hi⟩
        rw [Finset.sum_eq_single k₀]
        · simp [k₀]
        · intro k _ hne; have hne' : k.val ≠ i.val := fun h => hne (Fin.ext h); simp [hne']
        · intro h; exact absurd (Finset.mem_univ k₀) h
      · have h0 : ∑ k : Fin (h - 1), (if k.val = i.val then c else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            have hne' : k.val ≠ i.val := by omega
            simp [hne']
        omega
    have hsum_pred_le : ∀ (c : ℤ) (hc : 0 ≤ c),
        (∑ k : Fin (h - 1), if k.val + 1 = i.val then c else 0) ≤ c := by
      intro c hc
      by_cases hi : 0 < i.val
      · let k₁ : Fin (h - 1) := ⟨i.val - 1, by omega⟩
        rw [Finset.sum_eq_single k₁]
        · have heq : k₁.val + 1 = i.val := by simp [k₁]; omega
          simp [heq]
        · intro k _ hne
          have hne' : k.val + 1 ≠ i.val := fun h => hne (Fin.ext (by simp [k₁]; omega))
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ k₁) h
      · have h0 : ∑ k : Fin (h - 1), (if k.val + 1 = i.val then c else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            have hne' : k.val + 1 ≠ i.val := by omega
            simp [hne']
        omega
    by_cases hij : i = j
    · subst hij
      have hterm_diag : ∀ k : Fin (h - 1), |Bmat k i * Bmat k i| ≤
          (if k.val = i.val then (4 : ℤ) else 0) + (if k.val + 1 = i.val then (1 : ℤ) else 0) := by
        intro k
        dsimp only [Bmat]
        split_ifs <;> norm_num <;> omega
      have hsum_d : |∑ k : Fin (h - 1), Bmat k i * Bmat k i| ≤
          (∑ k : Fin (h - 1), if k.val = i.val then (4 : ℤ) else 0) +
          (∑ k : Fin (h - 1), if k.val + 1 = i.val then (1 : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib]
        exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => hterm_diag k)
      linarith only [hsum_d, hsum_single_le 4 (by norm_num), hsum_pred_le 1 (by norm_num)]
    · have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hterm_off : ∀ k : Fin (h - 1), |Bmat k i * Bmat k j| ≤
          (if k.val = i.val then (2 : ℤ) else 0) + (if k.val + 1 = i.val then (2 : ℤ) else 0) := by
        intro k
        dsimp only [Bmat]
        split_ifs <;> norm_num <;> omega
      have hsum_o : |∑ k : Fin (h - 1), Bmat k i * Bmat k j| ≤
          (∑ k : Fin (h - 1), if k.val = i.val then (2 : ℤ) else 0) +
          (∑ k : Fin (h - 1), if k.val + 1 = i.val then (2 : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib]
        exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => hterm_off k)
      linarith only [hsum_o, hsum_single_le 2 (by norm_num), hsum_pred_le 2 (by norm_num)]
  · -- `IsPrimitiveVec v`: `v 0 = 1`!
    intro d hd
    have h0 := hd ⟨0, by omega⟩
    simp only [v, pow_zero] at h0
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h0)
  · -- `A v = 0`: `(Bᵀ B v)_i = ∑_k B_{k, i} (B v)_k = 0`!
    intro i
    calc ∑ j : Fin h, A i j * v j
        = ∑ j : Fin h, (∑ k : Fin (h - 1), Bmat k i * Bmat k j) * v j := by
          simp [A, Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ k : Fin (h - 1), Bmat k i * (∑ j : Fin h, Bmat k j * v j) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := Finset.sum_eq_zero fun k _ => by rw [hBv k, mul_zero]
  · -- Uniqueness (`A w = 0 ⇒ wᵀ A w = ‖B w‖² = 0 ⇒ B w = 0 ⇒ w_{k+1} = 2 w_k ⇒ w_i = w_0 * 2^i`)!
    intro w hAw
    have hnorm0 : ∑ k : Fin (h - 1), (∑ j : Fin h, Bmat k j * w j) ^ (2 : ℕ) = 0 := by
      have heq : ∑ k : Fin (h - 1), (∑ j : Fin h, Bmat k j * w j) ^ (2 : ℕ) =
          ∑ i : Fin h, w i * (∑ j : Fin h, A i j * w j) := by
        have h1 : ∑ i : Fin h, w i * (∑ j : Fin h, A i j * w j) =
            ∑ k : Fin (h - 1), (∑ i : Fin h, Bmat k i * w i) * (∑ j : Fin h, Bmat k j * w j) := by
          simp only [A, Matrix.mul_apply, Matrix.transpose_apply]
          calc ∑ i : Fin h, w i * (∑ j : Fin h, (∑ k : Fin (h - 1), Bmat k i * Bmat k j) * w j)
              = ∑ i : Fin h, ∑ j : Fin h, ∑ k : Fin (h - 1), (Bmat k i * w i) * (Bmat k j * w j) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by ring
            _ = ∑ i : Fin h, ∑ k : Fin (h - 1), ∑ j : Fin h, (Bmat k i * w i) * (Bmat k j * w j) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ k : Fin (h - 1), ∑ i : Fin h, ∑ j : Fin h, (Bmat k i * w i) * (Bmat k j * w j) :=
                Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        rw [h1]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [heq]
      exact Finset.sum_eq_zero fun i _ => by rw [hAw i, mul_zero]
    have hBw0 : ∀ k : Fin (h - 1), ∑ j : Fin h, Bmat k j * w j = 0 := by
      intro k
      have hsq0 : (∑ j : Fin h, Bmat k j * w j) ^ (2 : ℕ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k' _ => sq_nonneg _).mp hnorm0 k (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp hsq0
    have hrec : ∀ m (hm : m + 1 < h), w ⟨m + 1, hm⟩ = 2 * w ⟨m, by omega⟩ := by
      intro m hm
      let k : Fin (h - 1) := ⟨m, by omega⟩
      have hk := hBw0 k
      let j₀ : Fin h := ⟨m, by omega⟩
      let j₁ : Fin h := ⟨m + 1, hm⟩
      have hjne : j₁ ≠ j₀ := by intro heq; have := congrArg Fin.val heq; simp [j₀, j₁] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j₁⟩)] at hk
      have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase j₁, Bmat k j * w j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne1 : j ≠ j₁ := Finset.ne_of_mem_erase hj
        have hne0 : j ≠ j₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
        have hv0 : j.val ≠ m := fun heq => hne0 (Fin.ext heq)
        have hv1 : j.val ≠ m + 1 := fun heq => hne1 (Fin.ext heq)
        simp [Bmat, k, hv0, hv1]
      rw [hrest, add_zero] at hk
      have h0 : Bmat k j₀ = 2 := by simp [Bmat, k, j₀]
      have h1 : Bmat k j₁ = -1 := by
        have hne : m + 1 ≠ m := by omega
        simp [Bmat, k, j₁, hne]
      rw [h0, h1] at hk
      linarith
    have hind : ∀ m (hm : m < h), w ⟨m, hm⟩ = w ⟨0, by omega⟩ * (2 : ℤ) ^ m := by
      intro m
      induction m with
      | zero => intro hm; simp
      | succ m ih =>
        intro hm
        rw [hrec m hm, ih (by omega), pow_succ]; ring
    intro i
    simpa only [v] using hind i.val i.isLt
  · -- Norm lower bound: `∑ v_i^2 ≥ v_{h-1}^2 = (2^(h-1))^2 = 4^(h-1)`!
    let i_last : Fin h := ⟨h - 1, by omega⟩
    have hge : (v i_last) ^ (2 : ℕ) ≤ ∑ i : Fin h, (v i) ^ (2 : ℕ) :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i_last)
    have heq : (v i_last) ^ (2 : ℕ) = (4 : ℤ) ^ (h - 1) := by
      simp only [v, i_last]
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linarith only [hge, heq]

end ConservationLaw10

/-! ## Section 6: 다중부분집합 Ribet–Takahashi 전이 및 완전 `abc` 환원 -/

section QuaternionicAbcTransfer

/-- **구조체 68.2 (`QuaternionicBrandtTransferData`)**:
전역 극소 Frey 모델 $E^{\min}_{a,b}$ (도선 $N = \operatorname{rad}((a/16)bc)$)에 대한
정부호 사원수 대수 $B_D$ ($D \mid N$, $\omega(D)$ 홀수)의 Jacquet–Langlands + Ribet–Takahashi 전이 데이터:
1. $E^{\min}_{a,b}$의 고전 모듈러 매개화 `ModularParametrizationData a b`,
2. Brandt 모듈 `B` (질량 상계 $W_0^2 \operatorname{Mass}(B) \le 36 \psi(N)$),
3. 원시 차수-0 고유벡터 $v_E \in X^0(B) \setminus \{0\}$,
4. Ribet–Takahashi 전이 상계:
   $\deg(\varphi_E) \le C_{\text{RT}} \cdot r_B(v_E) \cdot \operatorname{freyMinComponentOrderProd}(a, b)$. -/
structure QuaternionicBrandtTransferData (a b : ℕ) where
  modParam : ModularParametrizationData a b
  B : BrandtModule
  v : Fin B.h → ℤ
  hv0 : IsDegZero B v
  hvne : v ≠ 0
  hprim : IsPrimitiveVec v
  C_RT : ℝ
  hCRT_pos : 0 < C_RT
  hRT_bound : modParam.degPhi ≤
    C_RT * (brandtCongruenceIndex B v : ℝ) * (freyMinComponentOrderProd a b : ℝ)

/-- **주 정리 68.14 (`quaternionic_brandt_poly_implies_faltings_log`)**:
전역 극소 Frey 모델 $E^{\min}_{a,b}$ ($16 \mid a, b \equiv 1 \pmod 4, a + b = c$)가
1. Ribet–Takahashi 전이 데이터 `T : QuaternionicBrandtTransferData a b`,
2. **Brandt 노름 다항 상계**: $\langle v_E, v_E \rangle_B \le N^{B_0}$,
3. **성분군 차수곱 다항 상계**: $\operatorname{freyMinComponentOrderProd}(a, b) \le N^{A_0}$,
4. **Hoffstein–Lockhart 하계**: $\|f_E\|_{\text{Pet}}^2 \ge c_{\text{HL}} N / (\log(N+2))^2$
을 만족하면, Deligne–Faltings 높이와 $\log c$가 **완전 Szpiro / `abc` 형 로그 상계**를 만족한다:
$$\log c \;\le\; (A_0 + B_0 - 1) \log N + 2 \log(\log(N+2)) + \log\log(16 c) + O(1)!!$$ -/
theorem quaternionic_brandt_poly_implies_faltings_log
    {a b c : ℕ} {A₀ B₀ c_HL : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha16 : 16 ∣ a) (hb4 : b % 4 = 1) (habc : a + b = c)
    (T : QuaternionicBrandtTransferData a b)
    (hcHL : 0 < c_HL)
    (hHL : c_HL * (freyMinConductor a b : ℝ) / (Real.log ((freyMinConductor a b : ℝ) + 2)) ^ (2 : ℕ) ≤
      T.modParam.peterssonNorm)
    (hBrandt_poly : (brandtInner T.B T.v T.v : ℝ) ≤ (freyMinConductor a b : ℝ) ^ B₀)
    (hComp_poly : (freyMinComponentOrderProd a b : ℝ) ≤ (freyMinConductor a b : ℝ) ^ A₀) :
    Real.log (c : ℝ) ≤
      (A₀ + B₀ - 1) * Real.log (freyMinConductor a b : ℝ) +
        2 * Real.log (Real.log ((freyMinConductor a b : ℝ) + 2)) +
        Real.log (Real.log (16 * (c : ℝ))) +
        Real.log (T.C_RT / c_HL) + 10 := by
  have hN_pos : (0 : ℝ) < (freyMinConductor a b : ℝ) := by
    exact_mod_cast (by
      rw [freyMinConductor_eq_rad ha hb ha16 hb4 habc]
      exact rad_pos _ : 0 < freyMinConductor a b)
  obtain ⟨hg_pos, hr_pos, hnorm_fac⟩ := brandtImageGcd_pos_and_dvd_norm T.B T.hv0 T.hvne
  -- Since `g_v ≥ 1`, `r_B(v) ≤ ⟨v, v⟩_B ≤ N^{B₀}`!
  have hr_le_norm : (brandtCongruenceIndex T.B T.v : ℝ) ≤ (brandtInner T.B T.v T.v : ℝ) := by
    have h1 : (brandtImageGcd T.B T.v : ℤ) * (brandtCongruenceIndex T.B T.v : ℤ) =
        brandtInner T.B T.v T.v := hnorm_fac.symm
    have hg1 : (1 : ℤ) ≤ (brandtImageGcd T.B T.v : ℤ) := by exact_mod_cast hg_pos
    have hr0 : (0 : ℤ) ≤ (brandtCongruenceIndex T.B T.v : ℤ) := Int.natCast_nonneg _
    have hle_z : (brandtCongruenceIndex T.B T.v : ℤ) ≤ brandtInner T.B T.v T.v := by nlinarith only [h1, hg1, hr0]
    exact_mod_cast hle_z
  have hdeg_le : T.modParam.degPhi ≤ T.C_RT * (freyMinConductor a b : ℝ) ^ (A₀ + B₀) := by
    have h1 : (brandtCongruenceIndex T.B T.v : ℝ) ≤ (freyMinConductor a b : ℝ) ^ B₀ :=
      le_trans hr_le_norm hBrandt_poly
    have hprod : (brandtCongruenceIndex T.B T.v : ℝ) * (freyMinComponentOrderProd a b : ℝ) ≤
        (freyMinConductor a b : ℝ) ^ B₀ * (freyMinConductor a b : ℝ) ^ A₀ :=
      mul_le_mul h1 hComp_poly (Nat.cast_nonneg _) (Real.rpow_nonneg hN_pos.le _)
    have hrpow : (freyMinConductor a b : ℝ) ^ B₀ * (freyMinConductor a b : ℝ) ^ A₀ =
        (freyMinConductor a b : ℝ) ^ (A₀ + B₀) := by
      rw [← Real.rpow_add hN_pos, add_comm]
    calc T.modParam.degPhi
        ≤ T.C_RT * (brandtCongruenceIndex T.B T.v : ℝ) * (freyMinComponentOrderProd a b : ℝ) := T.hRT_bound
      _ = T.C_RT * ((brandtCongruenceIndex T.B T.v : ℝ) * (freyMinComponentOrderProd a b : ℝ)) := by ring
      _ ≤ T.C_RT * (freyMinConductor a b : ℝ) ^ (A₀ + B₀) :=
          mul_le_mul_of_nonneg_left (hrpow ▸ hprod) T.hCRT_pos.le
  have hfh_ub := (freyMinFaltingsHeight_eq_of_modularParam ha hb T.modParam).2
  have hfh_lb := (freyMinFaltingsHeight_bounds ha hb habc).1
  have hdeg_pos : 0 < T.modParam.degPhi := T.modParam.degPhi_pos
  have hpet_pos : 0 < T.modParam.peterssonNorm := T.modParam.peterssonNorm_pos
  have hCRT_pos : 0 < T.C_RT := T.hCRT_pos
  have hlogN2_pos : 0 < Real.log ((freyMinConductor a b : ℝ) + 2) :=
    Real.log_pos (by linarith only [hN_pos])
  have hratio_le : T.modParam.degPhi / T.modParam.peterssonNorm ≤
      (T.C_RT / c_HL) *
        (freyMinConductor a b : ℝ) ^ (A₀ + B₀ - 1) *
        (Real.log ((freyMinConductor a b : ℝ) + 2)) ^ (2 : ℕ) := by
    have hdiv := div_le_div₀ (by positivity) hdeg_le (by positivity) hHL
    have hsimp : T.C_RT * (freyMinConductor a b : ℝ) ^ (A₀ + B₀) /
        (c_HL * (freyMinConductor a b : ℝ) / (Real.log ((freyMinConductor a b : ℝ) + 2)) ^ (2 : ℕ)) =
        (T.C_RT / c_HL) *
          (freyMinConductor a b : ℝ) ^ (A₀ + B₀ - 1) *
          (Real.log ((freyMinConductor a b : ℝ) + 2)) ^ (2 : ℕ) := by
      have hrpow_sub : (freyMinConductor a b : ℝ) ^ (A₀ + B₀) / (freyMinConductor a b : ℝ) =
          (freyMinConductor a b : ℝ) ^ (A₀ + B₀ - 1) := by
        rw [Real.rpow_sub hN_pos, Real.rpow_one]
      have hN_ne : (freyMinConductor a b : ℝ) ≠ 0 := hN_pos.ne'
      have hcHL_ne : c_HL ≠ 0 := hcHL.ne'
      have hL_ne : (Real.log ((freyMinConductor a b : ℝ) + 2)) ^ (2 : ℕ) ≠ 0 := by positivity
      calc T.C_RT * (freyMinConductor a b : ℝ) ^ (A₀ + B₀) /
            (c_HL * (freyMinConductor a b : ℝ) / (Real.log ((freyMinConductor a b : ℝ) + 2)) ^ (2 : ℕ))
          = (T.C_RT / c_HL) *
            ((freyMinConductor a b : ℝ) ^ (A₀ + B₀) / (freyMinConductor a b : ℝ)) *
            (Real.log ((freyMinConductor a b : ℝ) + 2)) ^ (2 : ℕ) := by
              field_simp [hN_ne, hcHL_ne, hL_ne]
        _ = _ := by rw [hrpow_sub]
    linarith only [hdiv, hsimp]
  have hlog_ratio := Real.log_le_log (by positivity) hratio_le
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hN_pos _).ne',
      Real.log_rpow hN_pos, Real.log_pow] at hlog_ratio
  have hpi_gt1 : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hlog2pi : 0 < Real.log (2 * Real.pi) := Real.log_pos hpi_gt1
  push_cast at hlog_ratio
  have hlog_div_eq : Real.log (T.modParam.degPhi / (2 * Real.pi * T.modParam.peterssonNorm)) =
      Real.log (T.modParam.degPhi / T.modParam.peterssonNorm) - Real.log (2 * Real.pi) := by
    have h1 : T.modParam.degPhi / (2 * Real.pi * T.modParam.peterssonNorm) =
        (T.modParam.degPhi / T.modParam.peterssonNorm) / (2 * Real.pi) := by ring
    rw [h1, Real.log_div (by positivity) (by positivity)]
  linarith only [hfh_lb, hfh_ub, hlog_ratio, hlog_div_eq, hlog2pi]

end QuaternionicAbcTransfer

end AbcResearch
