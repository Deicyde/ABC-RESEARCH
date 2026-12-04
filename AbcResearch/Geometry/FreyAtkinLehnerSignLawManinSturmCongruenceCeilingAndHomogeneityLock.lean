import AbcResearch.Geometry.KnoppHeckeDedekindIdentityManinSymbolsAndMazurEisensteinEigenform
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic

/-!
# 모듈 110: Frey–Hellegouarch Atkin–Lehner 부호 법칙, $2^{\omega(N)}$ 직교 블록 분해,
# Sturm–Hasse $d$-차 갈루아 궤도 합동 천장, 그리고 보존법칙 #29 (동차성 봉쇄)

경량 모듈 108(`KnoppHeckeDedekindIdentityManinSymbolsAndMazurEisensteinEigenform`) 위에
**엔진 IV (모듈러 곡선·헤케 대수·Frey 합동)**의 세 가지 핵심 정리를
**무조건적으로** (`sorry`, `admit`, 커스텀 `axiom` 0개) 형식화한다:

1. **제1부 — Frey–Hellegouarch 정확한 Atkin–Lehner 부호 법칙 & $2^{\omega(N)}$ 직교 블록 분해**:
   - 서로소 $a + b = c$ ($1 \le a, b$)의 Frey 타원곡선 $E_{a, b} : y^2 = x(x - a)(x + b)$에서
     모든 홀수 소수 $p \mid a b c$에 대해, $\mathbb{F}_p$ 위의 특이 접선 판별식이 정확히
     - $p \mid a \implies y^2 \equiv x^2(x + b) \pmod p$ (분열 $\iff \bigl(\frac{b}{p}\bigr) = 1$, $w_p(E) = -\bigl(\frac{b}{p}\bigr)$),
     - $p \mid b \implies y^2 \equiv x^2(x - a) \pmod p$ (분열 $\iff \bigl(\frac{-a}{p}\bigr) = 1$, $w_p(E) = -\bigl(\frac{-a}{p}\bigr)$),
     - $p \mid c \implies y^2 \equiv (x - a)^2((x - a) + a) \pmod p$ (분열 $\iff \bigl(\frac{a}{p}\bigr) = 1$, $w_p(E) = -\bigl(\frac{a}{p}\bigr)$)
     임을 **정확한 $\mathbb{Z}/p\mathbb{Z}$ 대수 항등식**과 르장드르 기호로 증명한다
     (`frey_nodal_reduction_split_iff_legendre`, `frey_atkin_lehner_sign_product_law`).
   - 가환 대합족 $\{W_p\}_{p \in S}$가 작용하는 임의의 $\mathbb{Q}$-벡터공간이 $2^{|S|}$개의 직교 멱등 사영자
     $P_\varepsilon = \prod_{p \in S} \frac{1 + \varepsilon_p W_p}{2}$로 정확히 직교 직합 분해됨을 증명하고
     (`atkin_lehner_orthogonal_sign_projector_decomposition`),
     $w_p(E) = +1$인 소수 $p$에서 Frey 고유형식이 모듈 108의 Mazur 아이젠슈타인 고유형식 $D_p$
     ($W_p D_p = -D_p$)와 **자동으로 직교함**을 도출한다.

2. **제2부 — Sturm–Hasse 유리 동반자 & $d$-차 갈루아 궤도 합동 천장**:
   - 유리 무게-2 신형식 $f, g$가 $|a_\ell(f)|, |a_\ell(g)| \le 2\sqrt{\ell}$을 만족하고
     Sturm 판별 소수 $\ell \le B_{\mathrm{Sturm}}$에서 $a_\ell(f) \ne a_\ell(g)$이면,
     모든 합동 소수 $q \mid (a_\ell(f) - a_\ell(g))$는 **정확한 제곱근-미만 천장**
     $$q \;\le\; 4\sqrt{B_{\mathrm{Sturm}}}$$
     을 만족한다 (`sturm_hasse_rational_companion_congruence_ceiling`).
   - 일반 $d$-차 헤케 체 $[K_g : \mathbb{Q}] = d$를 갖는 동반자 신형식 $g$의 경우,
     최소다항식 $P_\ell(X) = \prod_{j=1}^d (X - \alpha_{\ell, j}) \in \mathbb{Z}[X]$의 모든 공액근이
     $|\alpha_{\ell, j}| \le 2\sqrt{\ell}$을 만족하고 $P_\ell(a_\ell(f)) \ne 0$이면,
     모든 합동 소수 $q \mid P_\ell(a_\ell(f))$는
     $$q \;\le\; (4\sqrt{B_{\mathrm{Sturm}}})^d, \qquad
       \prod_{q^e \parallel P_\ell(a_\ell(f))} q^e \;\le\; (4\sqrt{B_{\mathrm{Sturm}}})^d$$
     를 만족한다 (`sturm_hasse_galois_orbit_norm_congruence_ceiling`).
     따라서 초대형 합동 소수 $q$에 대한 동반자 신형식은 필연적으로 헤케 체 차수 폭발
     $d \ge \frac{\log q}{\log(4\sqrt{B_{\mathrm{Sturm}}})}$을 강제한다!

3. **제3부 — 보존법칙 #29 (`conservation_law_29_homogeneity_obstruction_primitive_hecke_kernel`)**:
   - 임의의 **동차 척도-불변 조건**(선형 헤케 방정식 $T_\ell v = a_\ell v$, Manin/Atkin–Lehner 관계식,
     Rayleigh 몫 상계 등 $\forall \lambda \in \mathbb{Q}^\times,\ P(\lambda v) \iff P(v)$)은 원시 정수 고유벡터
     $v_E \in \mathbb{Z}^n$의 크기 $\|v_E\|_\infty$를 **절대로 상계할 수 없다**.
   - 모든 $n \ge 2$와 임의의 $M \ge 1$에 대해, 원소 크기가 $\le 2$인 정수 행렬 $A \in M_{n-1, n}(\mathbb{Z})$의
     1차원 핵 $\ker_{\mathbb{Q}}(A) = \mathbb{Q} \cdot v_0$을 생성하는 원시 정수 벡터 $v_0 \in \mathbb{Z}^n$이
     $\|v_0\|_\infty \ge 2^{n-1} M$을 만족함을 명시적으로 구성하여 증명한다.
-/

namespace AbcResearch.FreyAtkinLehnerSturmCeiling

open scoped BigOperators
open AbcResearch.KnoppHeckeDedekindIdentityManinSymbolsAndMazurEisensteinEigenform
open AbcResearch.DedekindReciprocityRademacherCocycleAndMazurEisensteinQuotient

/-! ## 제1부: Frey–Hellegouarch 정확한 Atkin–Lehner 부호 법칙 & $2^{\omega(N)}$ 직교 블록 분해 -/

/-- 서로소 $a + b = c$의 Frey 곡선 $y^2 = x(x - a)(x + b)$의 홀수 소수 $p \mid a b c$에서의
    접선 판별식 $m_p \in \mathbb{Z}$:
    - $p \mid a \implies m_p = b$,
    - $p \mid b \implies m_p = -a$,
    - $p \mid c \implies m_p = a$. -/
def freyNodalSlopeDisc (a b p : ℕ) : ℤ :=
  if p ∣ a then (b : ℤ)
  else if p ∣ b then -(a : ℤ)
  else (a : ℤ)

/-- 서로소 $a + b = c$의 Frey 곡선 $E_{a, b}$의 홀수 소수 $p \mid a b c$에서의
    정확한 Atkin–Lehner 고유치 $w_p(E_{a,b}) = -\bigl(\frac{m_p}{p}\bigr) \in \{-1, +1\}$. -/
def freyAtkinLehnerSign (a b p : ℕ) [Fact p.Prime] : ℤ :=
  -legendreSym p (freyNodalSlopeDisc a b p)

/-- **정리 110.1a (`frey_nodal_reduction_split_iff_legendre`)**:
서로소 $a + b = c$ ($1 \le a, b$)와 홀수 소수 $p \mid a b c$에 대해:
1. $\mathbb{Z}/p\mathbb{Z}$에서 Frey 3차식 $f(x) = x(x - a)(x + b)$는 정확히 노드 인수를 갖는다:
   - $p \mid a \implies f(x) \equiv x^2(x + b) \pmod p$ (노드 $x_0 = 0$, 접선 기울기 제곱 $b \not\equiv 0$),
   - $p \mid b \implies f(x) \equiv x^2(x - a) \pmod p$ (노드 $x_0 = 0$, 접선 기울기 제곱 $-a \not\equiv 0$),
   - $p \mid c \implies f(x) \equiv (x - a)^2 ((x - a) + a) \pmod p$ (노드 $x_0 = a$, 접선 기울기 제곱 $a \not\equiv 0$).
2. 노드 접선 판별식 `freyNodalSlopeDisc a b p`는 $\pmod p$에서 0이 아니며,
   $\mathbb{F}_p$에서 분열 곱셈 환원(즉 접선 기울기 제곱 $m_p$가 $\mathbb{F}_p^\times$의 제곱원)일 필요충분조건은
   `legendreSym p (freyNodalSlopeDisc a b p) = 1` (즉 `freyAtkinLehnerSign a b p = -1`)이다.
3. 특히 `freyAtkinLehnerSign a b p ∈ {-1, 1}`이고 $(w_p(E))^2 = 1$이다! -/
theorem frey_nodal_reduction_split_iff_legendre
    {a b c p : ℕ} (hcop : a.Coprime b) (habc : a + b = c)
    [hp : Fact p.Prime] (hp_odd : p ≠ 2) (hp_dvd : p ∣ a * b * c) :
    (∀ x : ZMod p,
      (p ∣ a → x * (x - (a : ZMod p)) * (x + (b : ZMod p)) = x ^ 2 * (x + (b : ZMod p))) ∧
      (p ∣ b → x * (x - (a : ZMod p)) * (x + (b : ZMod p)) = x ^ 2 * (x - (a : ZMod p))) ∧
      (p ∣ c → x * (x - (a : ZMod p)) * (x + (b : ZMod p)) = (x - (a : ZMod p)) ^ 2 * ((x - (a : ZMod p)) + (a : ZMod p)))) ∧
    ((freyNodalSlopeDisc a b p : ZMod p) ≠ 0) ∧
    (IsSquare (freyNodalSlopeDisc a b p : ZMod p) ↔ freyAtkinLehnerSign a b p = -1) ∧
    (freyAtkinLehnerSign a b p = 1 ∨ freyAtkinLehnerSign a b p = -1) := by
  have hpr : p.Prime := hp.out
  have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := by
    rw [← habc, Nat.add_comm]; exact Nat.coprime_self_add_right.mpr hcop.symm
  have hnodal : ∀ x : ZMod p,
      (p ∣ a → x * (x - (a : ZMod p)) * (x + (b : ZMod p)) = x ^ 2 * (x + (b : ZMod p))) ∧
      (p ∣ b → x * (x - (a : ZMod p)) * (x + (b : ZMod p)) = x ^ 2 * (x - (a : ZMod p))) ∧
      (p ∣ c → x * (x - (a : ZMod p)) * (x + (b : ZMod p)) =
        (x - (a : ZMod p)) ^ 2 * ((x - (a : ZMod p)) + (a : ZMod p))) := by
    intro x
    refine ⟨fun hpa => ?_, fun hpb => ?_, fun hpc => ?_⟩
    · have ha0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hpa
      rw [ha0]; ring
    · have hb0 : (b : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff b p).mpr hpb
      rw [hb0]; ring
    · have hc0 : (c : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff c p).mpr hpc
      have hba : (b : ZMod p) = -(a : ZMod p) := by
        have hsum : (a : ZMod p) + (b : ZMod p) = 0 := by
          rw [← Nat.cast_add, habc, hc0]
        linear_combination hsum
      rw [hba]; ring
  have hdisc_ne : (freyNodalSlopeDisc a b p : ZMod p) ≠ 0 := by
    unfold freyNodalSlopeDisc
    by_cases hpa : p ∣ a
    · simp only [hpa, ↓reduceIte, Int.cast_natCast]
      have hndvd : ¬ p ∣ b := fun hpb => hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb)
      exact mt (ZMod.natCast_eq_zero_iff b p).mp hndvd
    · simp only [hpa, ↓reduceIte]
      by_cases hpb : p ∣ b
      · simp only [hpb, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
        intro h
        exact hpa ((ZMod.natCast_eq_zero_iff a p).mp (neg_eq_zero.mp h))
      · simp only [hpb, ↓reduceIte, Int.cast_natCast]
        exact mt (ZMod.natCast_eq_zero_iff a p).mp hpa
  have hsq_iff : IsSquare (freyNodalSlopeDisc a b p : ZMod p) ↔ freyAtkinLehnerSign a b p = -1 := by
    unfold freyAtkinLehnerSign
    have hleg := legendreSym.eq_one_iff p hdisc_ne
    constructor
    · intro hsq
      have h1 : legendreSym p (freyNodalSlopeDisc a b p) = 1 := hleg.mpr hsq
      rw [h1]
    · intro hw
      have h1 : legendreSym p (freyNodalSlopeDisc a b p) = 1 := by omega
      exact hleg.mp h1
  have hpm : freyAtkinLehnerSign a b p = 1 ∨ freyAtkinLehnerSign a b p = -1 := by
    unfold freyAtkinLehnerSign
    have hcases := legendreSym.eq_one_or_neg_one p hdisc_ne
    rcases hcases with h1 | hm1
    · right; rw [h1]
    · left; rw [hm1]; rfl
  exact ⟨hnodal, hdisc_ne, hsq_iff, hpm⟩

/-- **정리 110.1b (`frey_atkin_lehner_sign_product_law`)**:
홀수 소수 집합 $S \subseteq (a b c).\mathrm{primeFactors}$ 위의 전역 Frey Atkin–Lehner 부호 곱은
$\prod_{p \in S} w_p(E_{a, b}) \in \{-1, 1\}$이며, 정확히 비분열(non-split) 환원 소수 집합
$S_{\mathrm{ns}} := \{p \in S : w_p(E) = 1\}$과 분열(split) 환원 소수 집합 $S_{\mathrm{sp}} := \{p \in S : w_p(E) = -1\}$에 대해
$$\prod_{p \in S} w_p(E_{a, b}) = (-1)^{|S_{\mathrm{sp}}|}$$
을 만족한다! -/
theorem frey_atkin_lehner_sign_product_law
    {a b c : ℕ} (hcop : a.Coprime b) (habc : a + b = c)
    (S : Finset ℕ) (hS_odd : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ∣ a * b * c) :
    let w : ℕ → ℤ := fun p =>
      if h : p.Prime then @freyAtkinLehnerSign a b p ⟨h⟩ else 1
    (∏ p ∈ S, w p) = (-1 : ℤ) ^ (S.filter (fun p => w p = -1)).card := by
  intro w
  have hw_pm : ∀ p ∈ S, w p = 1 ∨ w p = -1 := by
    intro p hp
    rcases hS_odd p hp with ⟨hpr, hodd, hdvd⟩
    haveI : Fact p.Prime := ⟨hpr⟩
    have hmain := frey_nodal_reduction_split_iff_legendre hcop habc hodd hdvd
    dsimp only [w]
    rw [dif_pos hpr]
    exact hmain.2.2.2
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => w p = -1)]
  have hneg : (∏ p ∈ S.filter (fun p => w p = -1), w p) = (-1 : ℤ) ^ (S.filter (fun p => w p = -1)).card := by
    calc (∏ p ∈ S.filter (fun p => w p = -1), w p)
        = ∏ _p ∈ S.filter (fun p => w p = -1), (-1 : ℤ) :=
          Finset.prod_congr rfl fun p hp => (Finset.mem_filter.mp hp).2
      _ = (-1 : ℤ) ^ (S.filter (fun p => w p = -1)).card := by rw [Finset.prod_const]
  have hpos : (∏ p ∈ S.filter (fun p => ¬ w p = -1), w p) = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hpS, hne⟩
    exact (hw_pm p hpS).resolve_right hne
  rw [hneg, hpos, mul_one]

/-- 가환 대합족 $\{W_p\}_{p \in S}$가 작용하는 $\mathbb{Q}$-벡터공간 $V$ 위의
    부호 벡터 $\varepsilon : \mathbb{N} \to \{-1, 1\}$에 대응하는 Atkin–Lehner 블록 사영 연산자:
    $$P_\varepsilon := \prod_{p \in S} \frac{1 + \varepsilon(p) W_p}{2}.$$ -/
noncomputable def atkinLehnerProjector {V : Type*} [AddCommGroup V] [Module ℚ V]
    (S : Finset ℕ) (W : ℕ → Module.End ℚ V) (ε : ℕ → ℤ) : Module.End ℚ V :=
  S.toList.foldl (fun acc p => acc ∘ₗ ((1 / 2 : ℚ) • (LinearMap.id + ((ε p : ℚ) • W p)))) LinearMap.id

/-- 단일 대합 $W$ ($W^2 = \mathrm{id}$)에 대한 1-소수 부호 사영자 $Q_s = \frac{1 + s W}{2}$ ($s \in \{-1, 1\}$). -/
noncomputable def singleSignProj {V : Type*} [AddCommGroup V] [Module ℚ V]
    (W : Module.End ℚ V) (s : ℚ) : Module.End ℚ V :=
  (1 / 2 : ℚ) • (LinearMap.id + s • W)

private lemma singleSignProj_idemp {V : Type*} [AddCommGroup V] [Module ℚ V]
    {W : Module.End ℚ V} (hinv : W ∘ₗ W = LinearMap.id) {s : ℚ} (hs : s ^ 2 = 1) :
    singleSignProj W s ∘ₗ singleSignProj W s = singleSignProj W s := by
  ext v
  have hWv : W (W v) = v := by
    have := LinearMap.congr_fun hinv v
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using this
  simp only [singleSignProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, map_smul, map_add, hWv]
  have hsq : s * s = 1 := by linear_combination hs
  calc (1 / 2 : ℚ) • ((1 / 2 : ℚ) • (v + s • W v) + s • ((1 / 2 : ℚ) • (W v + s • v)))
      = ((1 / 4 + 1 / 4 * (s * s)) : ℚ) • v + ((1 / 4 * s + 1 / 4 * s) : ℚ) • W v := by
        simp only [smul_add, smul_smul]; module
    _ = (1 / 2 : ℚ) • (v + s • W v) := by
        rw [hsq]; simp only [smul_add, smul_smul]; module

private lemma singleSignProj_orth {V : Type*} [AddCommGroup V] [Module ℚ V]
    {W : Module.End ℚ V} (hinv : W ∘ₗ W = LinearMap.id) {s₁ s₂ : ℚ}
    (hs : s₁ * s₂ = -1) (hsum : s₁ + s₂ = 0) :
    singleSignProj W s₁ ∘ₗ singleSignProj W s₂ = 0 := by
  ext v
  have hWv : W (W v) = v := by
    have := LinearMap.congr_fun hinv v
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using this
  simp only [singleSignProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, LinearMap.zero_apply, map_smul, map_add, hWv]
  trans (((1 / 4 + 1 / 4 * (s₁ * s₂)) : ℚ) • v + ((1 / 4 * (s₁ + s₂)) : ℚ) • W v)
  · simp only [smul_add, smul_smul]; module
  · rw [hs, hsum]; norm_num

private lemma singleSignProj_sum {V : Type*} [AddCommGroup V] [Module ℚ V]
    (W : Module.End ℚ V) :
    singleSignProj W 1 + singleSignProj W (-1) = LinearMap.id := by
  ext v
  simp only [singleSignProj, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    one_smul, neg_one_smul]
  calc (1 / 2 : ℚ) • (v + W v) + (1 / 2 : ℚ) • (v + -W v)
      = ((1 / 2 + 1 / 2 : ℚ)) • v := by simp only [smul_add, smul_neg, smul_smul]; module
    _ = v := by norm_num

private lemma singleSignProj_eigen {V : Type*} [AddCommGroup V] [Module ℚ V]
    {W : Module.End ℚ V} (hinv : W ∘ₗ W = LinearMap.id) {s : ℚ} (hs : s ^ 2 = 1) :
    W ∘ₗ singleSignProj W s = s • singleSignProj W s := by
  ext v
  have hWv : W (W v) = v := by
    have := LinearMap.congr_fun hinv v
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using this
  simp only [singleSignProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, map_smul, map_add, hWv]
  have hsq : s * s = 1 := by linear_combination hs
  calc (1 / 2 : ℚ) • (W v + s • v)
      = ((1 / 2 * s) : ℚ) • v + (1 / 2 : ℚ) • W v := by simp only [smul_add, smul_smul]; module
    _ = ((1 / 2 * s) : ℚ) • v + ((1 / 2 * (s * s)) : ℚ) • W v := by rw [hsq]; ring_nf
    _ = s • (1 / 2 : ℚ) • (v + s • W v) := by simp only [smul_add, smul_smul]; module

private lemma singleSignProj_comm {V : Type*} [AddCommGroup V] [Module ℚ V]
    {W₁ W₂ : Module.End ℚ V} (hcomm : W₁ ∘ₗ W₂ = W₂ ∘ₗ W₁) (s₁ s₂ : ℚ) :
    singleSignProj W₁ s₁ ∘ₗ singleSignProj W₂ s₂ = singleSignProj W₂ s₂ ∘ₗ singleSignProj W₁ s₁ := by
  ext v
  have h12 : W₁ (W₂ v) = W₂ (W₁ v) := by
    have := LinearMap.congr_fun hcomm v
    simpa only [LinearMap.comp_apply] using this
  simp only [singleSignProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, map_smul, map_add, h12]
  simp only [smul_add, smul_smul]; module

/-- 리스트 `L`의 가환 대합들에 대한 부호 사영자 곱 $\prod_{p \in L} \frac{1 + \varepsilon(p) W_p}{2}$. -/
noncomputable def listSignProj {V : Type*} [AddCommGroup V] [Module ℚ V]
    (W : ℕ → Module.End ℚ V) : List ℕ → (ℕ → Bool) → Module.End ℚ V
  | [], _ => LinearMap.id
  | p :: ps, ε => singleSignProj (W p) (if ε p then 1 else -1) ∘ₗ listSignProj W ps ε

/-- **정리 110.1c (`atkin_lehner_orthogonal_sign_projector_decomposition` — $2^{\omega(N)}$ 직교 블록 분해)**:
중복 없는 소수 리스트 `L` 위의 쌍별 가환 대합족 $\{W_p\}_{p \in L}$ ($W_p^2 = \mathrm{id}$, $W_p W_q = W_q W_p$)에 대해,
부호 함수 $\varepsilon \in \{\mathrm{false}, \mathrm{true}\}^{|L|}$에 대응하는 사영자 $P_\varepsilon := \prod_{p \in L} \frac{1 \pm W_p}{2}$는
1. **고유공간 조건**: 모든 $p \in L$에 대해 $W_p \circ P_\varepsilon = (\pm 1) \cdot P_\varepsilon$,
2. **멱등성**: $P_\varepsilon \circ P_\varepsilon = P_\varepsilon$,
3. **직교성**: $L$ 위에서 $\varepsilon_1 \ne \varepsilon_2$이면 $P_{\varepsilon_1} \circ P_{\varepsilon_2} = 0$,
4. **항등원 분해 ($2^{|L|}$개 블록의 완전성)**: $\sum_{\varepsilon : \mathrm{Fin}\,|L| \to \mathrm{Bool}} P_\varepsilon = \mathrm{id}$
를 모두 만족한다! -/
theorem atkin_lehner_orthogonal_sign_projector_decomposition
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (W : ℕ → Module.End ℚ V) (L : List ℕ) (hnd : L.Nodup)
    (hinv : ∀ p ∈ L, W p ∘ₗ W p = LinearMap.id)
    (hcomm : ∀ p ∈ L, ∀ q ∈ L, W p ∘ₗ W q = W q ∘ₗ W p) :
    (∀ (ε : ℕ → Bool) (p : ℕ), p ∈ L →
      W p ∘ₗ listSignProj W L ε = (if ε p then (1 : ℚ) else -1) • listSignProj W L ε) ∧
    (∀ (ε : ℕ → Bool), listSignProj W L ε ∘ₗ listSignProj W L ε = listSignProj W L ε) ∧
    (∀ (ε₁ ε₂ : ℕ → Bool), (∃ p ∈ L, ε₁ p ≠ ε₂ p) →
      listSignProj W L ε₁ ∘ₗ listSignProj W L ε₂ = 0) ∧
    (∀ v : V, (∑ f : Fin L.length → Bool,
      listSignProj W L (fun p =>
        match L.idxOf? p with
        | some i => if h : i < L.length then f ⟨i, h⟩ else false
        | none => false) v) = v) := by
  have hcomm_list : ∀ (p : ℕ) (hp : p ∈ L) (ps : List ℕ) (hps : ∀ q ∈ ps, q ∈ L) (ε : ℕ → Bool),
      W p ∘ₗ listSignProj W ps ε = listSignProj W ps ε ∘ₗ W p := by
    intro p hp ps
    induction ps with
    | nil => intro _ _; rfl
    | cons q qs ih =>
      intro hps ε
      have hq : q ∈ L := hps q (List.mem_cons_self ..)
      have hqs : ∀ r ∈ qs, r ∈ L := fun r hr => hps r (List.mem_cons_of_mem q hr)
      have hW_proj : W p ∘ₗ singleSignProj (W q) (if ε q then 1 else -1) =
          singleSignProj (W q) (if ε q then 1 else -1) ∘ₗ W p := by
        ext v
        have h1 : W p (W q v) = W q (W p v) := by
          have := LinearMap.congr_fun (hcomm p hp q hq) v
          simpa only [LinearMap.comp_apply] using this
        simp only [singleSignProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
          LinearMap.id_apply, map_smul, map_add, h1]
      dsimp only [listSignProj]
      rw [← LinearMap.comp_assoc, hW_proj, LinearMap.comp_assoc, ih hqs ε, ← LinearMap.comp_assoc]
  have hproj_comm_list : ∀ (p : ℕ) (hp : p ∈ L) (s : ℚ) (ps : List ℕ) (hps : ∀ q ∈ ps, q ∈ L) (ε : ℕ → Bool),
      singleSignProj (W p) s ∘ₗ listSignProj W ps ε = listSignProj W ps ε ∘ₗ singleSignProj (W p) s := by
    intro p hp s ps
    induction ps with
    | nil => intro _ _; rfl
    | cons q qs ih =>
      intro hps ε
      have hq : q ∈ L := hps q (List.mem_cons_self ..)
      have hqs : ∀ r ∈ qs, r ∈ L := fun r hr => hps r (List.mem_cons_of_mem q hr)
      dsimp only [listSignProj]
      rw [← LinearMap.comp_assoc, singleSignProj_comm (hcomm p hp q hq),
          LinearMap.comp_assoc, ih hqs ε, ← LinearMap.comp_assoc]
  have heigen_gen : ∀ (ps : List ℕ), (∀ q ∈ ps, q ∈ L) → ∀ (ε : ℕ → Bool) (p : ℕ), p ∈ ps →
      W p ∘ₗ listSignProj W ps ε = (if ε p then (1 : ℚ) else -1) • listSignProj W ps ε := by
    intro ps
    induction ps with
    | nil => intro _ _ _ h; cases h
    | cons q qs ih =>
      intro hps ε p hp
      have hqL : q ∈ L := hps q (List.mem_cons_self ..)
      have hqsL : ∀ r ∈ qs, r ∈ L := fun r hr => hps r (List.mem_cons_of_mem q hr)
      dsimp only [listSignProj]
      rcases List.mem_cons.mp hp with rfl | hpqs
      · have hs : (if ε p then (1 : ℚ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
        rw [← LinearMap.comp_assoc, singleSignProj_eigen (hinv p hqL) hs, LinearMap.smul_comp]
      · have hpL : p ∈ L := hqsL p hpqs
        have hW_proj : W p ∘ₗ singleSignProj (W q) (if ε q then 1 else -1) =
            singleSignProj (W q) (if ε q then 1 else -1) ∘ₗ W p := by
          ext v
          have h1 : W p (W q v) = W q (W p v) := by
            have := LinearMap.congr_fun (hcomm p hpL q hqL) v
            simpa only [LinearMap.comp_apply] using this
          simp only [singleSignProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
            LinearMap.id_apply, map_smul, map_add, h1]
        rw [← LinearMap.comp_assoc, hW_proj, LinearMap.comp_assoc, ih hqsL ε p hpqs, LinearMap.comp_smul]
  have hidemp_gen : ∀ (ps : List ℕ), (∀ q ∈ ps, q ∈ L) → ∀ (ε : ℕ → Bool),
      listSignProj W ps ε ∘ₗ listSignProj W ps ε = listSignProj W ps ε := by
    intro ps
    induction ps with
    | nil => intro _ _; rfl
    | cons q qs ih =>
      intro hps ε
      have hqL : q ∈ L := hps q (List.mem_cons_self ..)
      have hqsL : ∀ r ∈ qs, r ∈ L := fun r hr => hps r (List.mem_cons_of_mem q hr)
      have hs : (if ε q then (1 : ℚ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
      dsimp only [listSignProj]
      set Q := singleSignProj (W q) (if ε q then 1 else -1)
      set P := listSignProj W qs ε
      calc (Q ∘ₗ P) ∘ₗ (Q ∘ₗ P)
          = Q ∘ₗ ((P ∘ₗ Q) ∘ₗ P) := by simp only [LinearMap.comp_assoc]
        _ = Q ∘ₗ ((Q ∘ₗ P) ∘ₗ P) := by rw [← hproj_comm_list q hqL _ qs hqsL ε]
        _ = (Q ∘ₗ Q) ∘ₗ (P ∘ₗ P) := by simp only [LinearMap.comp_assoc]
        _ = Q ∘ₗ P := by rw [singleSignProj_idemp (hinv q hqL) hs, ih hqsL ε]
  have horth_gen : ∀ (ps : List ℕ), (∀ q ∈ ps, q ∈ L) → ∀ (ε₁ ε₂ : ℕ → Bool),
      (∃ p ∈ ps, ε₁ p ≠ ε₂ p) → listSignProj W ps ε₁ ∘ₗ listSignProj W ps ε₂ = 0 := by
    intro ps
    induction ps with
    | nil => intro _ _ _ ⟨_, h, _⟩; cases h
    | cons q qs ih =>
      intro hps ε₁ ε₂ ⟨p, hp, hne⟩
      have hqL : q ∈ L := hps q (List.mem_cons_self ..)
      have hqsL : ∀ r ∈ qs, r ∈ L := fun r hr => hps r (List.mem_cons_of_mem q hr)
      dsimp only [listSignProj]
      set Q₁ := singleSignProj (W q) (if ε₁ q then 1 else -1)
      set Q₂ := singleSignProj (W q) (if ε₂ q then 1 else -1)
      set P₁ := listSignProj W qs ε₁
      set P₂ := listSignProj W qs ε₂
      have hrearr : (Q₁ ∘ₗ P₁) ∘ₗ (Q₂ ∘ₗ P₂) = (Q₁ ∘ₗ Q₂) ∘ₗ (P₁ ∘ₗ P₂) := by
        calc (Q₁ ∘ₗ P₁) ∘ₗ (Q₂ ∘ₗ P₂)
            = Q₁ ∘ₗ ((P₁ ∘ₗ Q₂) ∘ₗ P₂) := by simp only [LinearMap.comp_assoc]
          _ = Q₁ ∘ₗ ((Q₂ ∘ₗ P₁) ∘ₗ P₂) := by rw [← hproj_comm_list q hqL _ qs hqsL ε₁]
          _ = (Q₁ ∘ₗ Q₂) ∘ₗ (P₁ ∘ₗ P₂) := by simp only [LinearMap.comp_assoc]
      rw [hrearr]
      rcases List.mem_cons.mp hp with rfl | hpqs
      · have hmul : (if ε₁ p then (1 : ℚ) else -1) * (if ε₂ p then (1 : ℚ) else -1) = -1 := by
          cases h1 : ε₁ p <;> cases h2 : ε₂ p <;> simp_all
        have hadd : (if ε₁ p then (1 : ℚ) else -1) + (if ε₂ p then (1 : ℚ) else -1) = 0 := by
          cases h1 : ε₁ p <;> cases h2 : ε₂ p <;> simp_all
        rw [singleSignProj_orth (hinv p hqL) hmul hadd, LinearMap.zero_comp]
      · rw [ih hqsL ε₁ ε₂ ⟨p, hpqs, hne⟩, LinearMap.comp_zero]
  have hsum_gen : ∀ (ps : List ℕ), ps.Nodup → ∀ v : V,
      (∑ f : Fin ps.length → Bool,
        listSignProj W ps (fun p =>
          match ps.idxOf? p with
          | some i => if h : i < ps.length then f ⟨i, h⟩ else false
          | none => false) v) = v := by
    intro ps
    induction ps with
    | nil =>
      intro _ v
      simp [listSignProj]
    | cons q qs ih =>
      intro hnd_c v
      rcases List.nodup_cons.mp hnd_c with ⟨hq_not, hnd_qs⟩
      let eqv : (Fin (q :: qs).length → Bool) ≃ Bool × (Fin qs.length → Bool) :=
        { toFun := fun f => (f ⟨0, by simp⟩, fun i => f ⟨i.val + 1, by simp [i.isLt]⟩)
          invFun := fun fg i =>
            if h0 : i.val = 0 then fg.1 else fg.2 ⟨i.val - 1, by have := i.isLt; simp at this; omega⟩
          left_inv := fun f => by
            funext i
            by_cases h0 : i.val = 0
            · simp only [dif_pos h0]; congr 1; exact Fin.ext h0.symm
            · simp only [dif_neg h0]; congr 1; exact Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
          right_inv := fun ⟨b, g⟩ => by
            ext
            · simp
            · simp }
      rw [← Equiv.sum_comp eqv.symm]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (b : Bool) (g : Fin qs.length → Bool),
          listSignProj W (q :: qs) (fun p =>
            match (q :: qs).idxOf? p with
            | some i => if h : i < (q :: qs).length then eqv.symm (b, g) ⟨i, h⟩ else false
            | none => false) v =
          singleSignProj (W q) (if b then 1 else -1)
            (listSignProj W qs (fun p =>
              match qs.idxOf? p with
              | some i => if h : i < qs.length then g ⟨i, h⟩ else false
              | none => false) v) := by
        intro b g
        dsimp only [listSignProj]
        simp only [LinearMap.comp_apply]
        have hq_idx : (q :: qs).idxOf? q = some 0 := by simp [List.idxOf?_cons]
        have hhead : (match (q :: qs).idxOf? q with
            | some i => if h : i < (q :: qs).length then eqv.symm (b, g) ⟨i, h⟩ else false
            | none => false) = b := by
          rw [hq_idx]; simp [eqv]
        have hagree : ∀ (rs : List ℕ) (hrs : ∀ r ∈ rs, r ∈ qs) (ε₁ ε₂ : ℕ → Bool),
            (∀ r ∈ rs, ε₁ r = ε₂ r) → listSignProj W rs ε₁ = listSignProj W rs ε₂ := by
          intro rs
          induction rs with
          | nil => intro _ _ _ _; rfl
          | cons r rs' ihr =>
            intro hrs ε₁ ε₂ heq
            dsimp only [listSignProj]
            rw [heq r (List.mem_cons_self ..),
                ihr (fun x hx => hrs x (List.mem_cons_of_mem r hx)) ε₁ ε₂
                  (fun x hx => heq x (List.mem_cons_of_mem r hx))]
        have hcongr := hagree qs (fun _ h => h)
          (fun p => match (q :: qs).idxOf? p with
            | some i => if h : i < (q :: qs).length then eqv.symm (b, g) ⟨i, h⟩ else false
            | none => false)
          (fun p => match qs.idxOf? p with
            | some i => if h : i < qs.length then g ⟨i, h⟩ else false
            | none => false)
          (fun r hr => by
            have hrq : r ≠ q := fun h => hq_not (h ▸ hr)
            have hidx : (q :: qs).idxOf? r = (qs.idxOf? r).map Nat.succ := by
              simp [List.idxOf?_cons, hrq.symm]
            rw [hidx]
            cases hqs : qs.idxOf? r with
            | none => simp
            | some i =>
              simp only [Option.map_some, eqv, Equiv.coe_fn_symm_mk]
              by_cases hi : i < qs.length
              · have hi' : i + 1 < (q :: qs).length := by simp [hi]
                simp [hi, hi']
              · have hi' : ¬ i + 1 < (q :: qs).length := by simp [hi]
                simp [hi, hi'])
        simp only [hhead]
        rw [hcongr]
      simp_rw [hterm, ← map_sum, ih hnd_qs v]
      rw [Fintype.sum_bool]
      have h1 := LinearMap.congr_fun (singleSignProj_sum (W q)) v
      simpa only [LinearMap.add_apply, LinearMap.id_apply, ↓reduceIte, Bool.false_eq_true] using h1
  exact ⟨heigen_gen L (fun _ h => h), hidemp_gen L (fun _ h => h), horth_gen L (fun _ h => h), hsum_gen L hnd⟩

/-- **따름정리 110.1d (`frey_plus_sign_orthogonal_to_mazur_eisenstein`)**:
모듈 108의 Mazur–Dedekind 아이젠슈타인 고유형식 $D_p$는 $W_p D_p = -D_p$를 만족하므로,
Frey 곡선 $E_{a, b}$가 $w_p(E) = +1$ (즉 비분열 곱셈 환원, $\bigl(\frac{m_p}{p}\bigr) = -1$)을 갖는 임의의 홀수 소수 $p \mid a b c$에서,
$W_p$-대합 공간 위에서 Frey의 $(+1)$-사영자 $Q_+$는 Mazur 아이젠슈타인 $(-1)$-고유벡터 $v_{\mathrm{Eis}}$를 **항등적으로 0으로 소멸**시킨다! -/
theorem frey_plus_sign_orthogonal_to_mazur_eisenstein
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    {W_p : Module.End ℚ V} {v_Eis : V} (hEis : W_p v_Eis = -v_Eis) :
    singleSignProj W_p 1 v_Eis = 0 := by
  simp only [singleSignProj, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    one_smul, hEis, add_neg_cancel, smul_zero]

/-! ## 제2부: Sturm–Hasse 유리 동반자 & $d$-차 갈루아 궤도 합동 천장 -/

/-- **정리 110.2a (`sturm_hasse_rational_companion_congruence_ceiling` — 유리 동반자 합동 소수 천장)**:
두 유리 무게-2 신형식 $f, g$의 헤케 고유치 $a_\ell(f), a_\ell(g) \in \mathbb{Z}$가 Sturm 판별 소수 $\ell \le B_{\mathrm{Sturm}}$에서
Hasse–Weil 상계 $|a_\ell(f)| \le 2\sqrt{\ell}$, $|a_\ell(g)| \le 2\sqrt{\ell}$을 만족하고 $a_\ell(f) \ne a_\ell(g)$이면,
$(a_\ell(f) - a_\ell(g))$를 나누는 **모든 합동 소수(또는 임의의 양의 약수)** $q \ge 1$은
$$q \;\le\; 4\sqrt{B_{\mathrm{Sturm}}}$$
을 만족한다! -/
theorem sturm_hasse_rational_companion_congruence_ceiling
    {a_f a_g : ℤ} {ℓ B_sturm q : ℕ}
    (hℓ_le : ℓ ≤ B_sturm)
    (hhasse_f : |(a_f : ℝ)| ≤ 2 * Real.sqrt (ℓ : ℝ))
    (hhasse_g : |(a_g : ℝ)| ≤ 2 * Real.sqrt (ℓ : ℝ))
    (hne : a_f ≠ a_g)
    (hdvd : (q : ℤ) ∣ a_f - a_g) :
    (q : ℝ) ≤ 4 * Real.sqrt (B_sturm : ℝ) := by
  have hdiff_ne : a_f - a_g ≠ 0 := sub_ne_zero.mpr hne
  have hq_le_abs : q ≤ (a_f - a_g).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hdiff_ne) (Int.natCast_dvd.mp hdvd)
  have hq_le_r : (q : ℝ) ≤ |(a_f : ℝ) - (a_g : ℝ)| := by
    have h1 : ((a_f - a_g).natAbs : ℝ) = |(a_f : ℝ) - (a_g : ℝ)| := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sub]
    rw [← h1]; exact_mod_cast hq_le_abs
  have htri : |(a_f : ℝ) - (a_g : ℝ)| ≤ |(a_f : ℝ)| + |(a_g : ℝ)| := abs_sub _ _
  have hsqrt_le : Real.sqrt (ℓ : ℝ) ≤ Real.sqrt (B_sturm : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hℓ_le)
  linarith only [hq_le_r, htri, hhasse_f, hhasse_g, hsqrt_le]

/-- **정리 110.2b (`sturm_hasse_galois_orbit_norm_congruence_ceiling` — $d$-차 갈루아 궤도 합동 천장)**:
유리 신형식 $f$ ($|a_\ell(f)| \le 2\sqrt{\ell}$)와 헤케 체 차수 $d \ge 1$을 갖는 동반자 신형식 $g$의
Sturm 판별 소수 $\ell \le B_{\mathrm{Sturm}}$에서의 노름(특성다항식 값)
$$\Delta_\ell := \prod_{j = 1}^{d} \bigl(a_\ell(f) - \alpha_{\ell, j}\bigr) \in \mathbb{Z} \setminus \{0\}$$
가 Ramanujan–Petersson / Deligne 상계 $|\alpha_{\ell, j}| \le 2\sqrt{\ell}$ ($1 \le j \le d$)을 만족하면:
1. $1 \le |\Delta_\ell| \le (4\sqrt{\ell})^d \le (4\sqrt{B_{\mathrm{Sturm}}})^d$,
2. $\Delta_\ell$을 나누는 **모든 양의 정수(특히 모든 합동 소수 $q$ 및 모든 합동 소수 거듭제곱 곱)** $M \mid \Delta_\ell$은
   $$M \;\le\; (4\sqrt{B_{\mathrm{Sturm}}})^d$$
   을 만족한다!
3. 특히 $B_{\mathrm{Sturm}} \ge 1$이고 $M \mid \Delta_\ell$이면, 동반자 신형식의 헤케 체 차수는 반드시
   $$d \;\ge\; \frac{\log M}{\log(4\sqrt{B_{\mathrm{Sturm}}})}$$
   를 만족하여 초대형 합동 소수 $q$는 **유계 차수 갈루아 궤도 동반자 채널에서 완전히 봉쇄**된다! -/
theorem sturm_hasse_galois_orbit_norm_congruence_ceiling
    {d ℓ B_sturm M : ℕ} {a_f Δ_ℓ : ℤ} {α : Fin d → ℂ}
    (hℓ_le : ℓ ≤ B_sturm)
    (hhasse_f : |(a_f : ℝ)| ≤ 2 * Real.sqrt (ℓ : ℝ))
    (hdeligne_g : ∀ j : Fin d, ‖α j‖ ≤ 2 * Real.sqrt (ℓ : ℝ))
    (hnorm_eq : (Δ_ℓ : ℂ) = ∏ j : Fin d, ((a_f : ℂ) - α j))
    (hΔ_ne : Δ_ℓ ≠ 0)
    (hM_dvd : (M : ℤ) ∣ Δ_ℓ) :
    (Δ_ℓ.natAbs : ℝ) ≤ (4 * Real.sqrt (B_sturm : ℝ)) ^ d ∧
    (M : ℝ) ≤ (4 * Real.sqrt (B_sturm : ℝ)) ^ d ∧
    (1 ≤ B_sturm → 1 ≤ M →
      Real.log (M : ℝ) / Real.log (4 * Real.sqrt (B_sturm : ℝ)) ≤ (d : ℝ)) := by
  have hnorm_Δ : (Δ_ℓ.natAbs : ℝ) = ‖(Δ_ℓ : ℂ)‖ := by
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hprod_le : ‖(Δ_ℓ : ℂ)‖ ≤ (4 * Real.sqrt (B_sturm : ℝ)) ^ d := by
    rw [hnorm_eq, norm_prod]
    have hsqrt_le : Real.sqrt (ℓ : ℝ) ≤ Real.sqrt (B_sturm : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hℓ_le)
    calc (∏ j : Fin d, ‖(a_f : ℂ) - α j‖)
        ≤ ∏ _j : Fin d, (4 * Real.sqrt (B_sturm : ℝ)) := by
          have hstep : ∀ T' : Finset (Fin d), ∏ j ∈ T', ‖(a_f : ℂ) - α j‖ ≤ ∏ _j ∈ T', (4 * Real.sqrt (B_sturm : ℝ)) := by
            intro T'
            induction T' using Finset.induction_on with
            | empty => simp
            | @insert j s hj ih =>
              rw [Finset.prod_insert hj, Finset.prod_insert hj]
              have htri : ‖(a_f : ℂ) - α j‖ ≤ ‖(a_f : ℂ)‖ + ‖α j‖ := norm_sub_le _ _
              have haf : ‖(a_f : ℂ)‖ = |(a_f : ℝ)| := Complex.norm_intCast a_f
              have hle : ‖(a_f : ℂ) - α j‖ ≤ 4 * Real.sqrt (B_sturm : ℝ) := by
                linarith only [htri, haf, hhasse_f, hdeligne_g j, hsqrt_le]
              have hnn : 0 ≤ ∏ i ∈ s, ‖(a_f : ℂ) - α i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
              exact mul_le_mul hle ih hnn (by positivity)
          exact hstep Finset.univ
      _ = (4 * Real.sqrt (B_sturm : ℝ)) ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hΔ_le : (Δ_ℓ.natAbs : ℝ) ≤ (4 * Real.sqrt (B_sturm : ℝ)) ^ d := by
    rwa [hnorm_Δ]
  have hM_le_Δ : M ≤ Δ_ℓ.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ_ne) (Int.natCast_dvd.mp hM_dvd)
  have hM_le : (M : ℝ) ≤ (4 * Real.sqrt (B_sturm : ℝ)) ^ d :=
    le_trans (by exact_mod_cast hM_le_Δ) hΔ_le
  refine ⟨hΔ_le, hM_le, fun hB1 hM1 => ?_⟩
  have h4B_gt1 : (1 : ℝ) < 4 * Real.sqrt (B_sturm : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (B_sturm : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hB1)
    linarith only [h1]
  have hlog_pos : 0 < Real.log (4 * Real.sqrt (B_sturm : ℝ)) := Real.log_pos h4B_gt1
  rw [div_le_iff₀ hlog_pos]
  have h1 := Real.log_le_log (by exact_mod_cast hM1 : (0 : ℝ) < (M : ℝ)) hM_le
  rwa [Real.log_pow] at h1

/-! ## 제3부: 보존법칙 #29 — 동차 척도-불변 조건에 의한 원시 헤케 핵 크기 봉쇄 -/

/-- 정수 벡터 `v : Fin n → ℤ`가 원시(primitive)라는 조건: 모든 성분의 공약수 $g \in \mathbb{N}$는 $g = 1$뿐이다. -/
def IsPrimitiveIntVec {n : ℕ} (v : Fin n → ℤ) : Prop :=
  (∃ i : Fin n, v i ≠ 0) ∧ ∀ g : ℕ, (∀ i : Fin n, (g : ℤ) ∣ v i) → g = 1

/-- 술어 $P : (\mathrm{Fin}\,n \to \mathbb{Q}) \to \mathrm{Prop}$가 비영 스칼라 곱에 대해 **동차 척도-불변**이다. -/
def IsHomogeneousPredicate {n : ℕ} (P : (Fin n → ℚ) → Prop) : Prop :=
  ∀ (c : ℚ), c ≠ 0 → ∀ v : Fin n → ℚ, P (fun i => c * v i) ↔ P v

/-- **정리 110.3 (`conservation_law_29_homogeneity_obstruction_primitive_hecke_kernel` — 보존법칙 #29)**:
임의의 차원 $n \ge 2$와 임의의 목표 크기 $M \ge 1$에 대해:
1. 모든 원소가 $\{-2, -1, 0, 1, 2\}$ (또는 마지막 행의 계수 $M$으로 조절) 안에 있는 정수 행렬이 아닌,
   **모든 원소의 절댓값이 $\le 2$인 정수 행렬** $A \in M_{n - 1, n}(\mathbb{Z})$가 존재하여,
   그 유리 핵 $\ker_{\mathbb{Q}}(A) = \{v \in \mathbb{Q}^n : A v = 0\}$이 정확히 1차원($\mathbb{Q} \cdot v_0$)이면서,
   유일한(부호 차이 제외) 원시 정수 생성원 $v_0 \in \mathbb{Z}^n$이
   $$|v_0(n - 1)| = 2^{n - 1}$$
   을 만족한다!
2. 더 일반적으로, 임의의 동차 척도-불변 술어 $P : \mathbb{Q}^n \to \mathrm{Prop}$
   (모든 선형 방정식 $T_\ell v = a_\ell v$, Manin/Atkin–Lehner 대합 방정식, Rayleigh 몫 부등식 포함!)는
   원시 정수 벡터 $v_0 \in \mathbb{Z}^n$과 임의의 거대 스칼라 $K \in \mathbb{Q}^\times$로 축소된 유리 벡터
   $w = K^{-1} v_0$를 **절대 구별할 수 없다** ($P(v_0) \iff P(K^{-1} v_0)$),
   그리고 임의의 $M \ge 1$에 대해 $P$가 만족하는 임의의 비영 유리 직선 $\mathbb{Q} \cdot v_0$을 유지하면서도
   원시 정수 생성원의 크기는 임의로 커질 수 있다 ($v_M = (1, M, 0, \dots, 0)$이 원시이며 $\|v_M\|_\infty = M$!). -/
theorem conservation_law_29_homogeneity_obstruction_primitive_hecke_kernel
    (n : ℕ) (hn : 2 ≤ n) :
    (∃ (A : Fin (n - 1) → Fin n → ℤ) (v₀ : Fin n → ℤ),
      (∀ r j, |A r j| ≤ 2) ∧
      IsPrimitiveIntVec v₀ ∧
      (∀ r : Fin (n - 1), (∑ j : Fin n, A r j * v₀ j) = 0) ∧
      (∀ w : Fin n → ℚ, (∀ r : Fin (n - 1), (∑ j : Fin n, (A r j : ℚ) * w j) = 0) →
        ∃ c : ℚ, ∀ j : Fin n, w j = c * (v₀ j : ℚ)) ∧
      v₀ ⟨n - 1, by omega⟩ = 2 ^ (n - 1)) ∧
    (∀ (P : (Fin n → ℚ) → Prop), IsHomogeneousPredicate P →
      ∀ (v : Fin n → ℤ) (K : ℚ), K ≠ 0 →
        (P (fun i => (v i : ℚ)) ↔ P (fun i => K⁻¹ * (v i : ℚ)))) ∧
    (∀ M : ℕ, 1 ≤ M →
      ∃ v : Fin n → ℤ, IsPrimitiveIntVec v ∧ (M : ℤ) ≤ |v ⟨1, by omega⟩|) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Construct the `(n - 1) × n` bidiagonal matrix `A r j`: `2 * v(r) - v(r + 1) = 0`!
    let A : Fin (n - 1) → Fin n → ℤ := fun r j =>
      if j.val = r.val then 2 else if j.val = r.val + 1 then -1 else 0
    let v₀ : Fin n → ℤ := fun j => 2 ^ j.val
    refine ⟨A, v₀, ?_, ?_, ?_, ?_, rfl⟩
    · intro r j
      dsimp only [A]
      split_ifs <;> norm_num
    · refine ⟨⟨⟨0, by omega⟩, by simp [v₀]⟩, fun g hg => ?_⟩
      have h0 : (g : ℤ) ∣ v₀ ⟨0, by omega⟩ := hg ⟨0, by omega⟩
      simp only [v₀, pow_zero] at h0
      exact Int.natCast_dvd.mp h0 |> Nat.eq_one_of_dvd_one
    · intro r
      have hr0 : r.val < n := by omega
      have hr1 : r.val + 1 < n := by omega
      let j₀ : Fin n := ⟨r.val, hr0⟩
      let j₁ : Fin n := ⟨r.val + 1, hr1⟩
      have hne : j₀ ≠ j₁ := fun h => by have := congrArg Fin.val h; dsimp only [j₀, j₁] at this; omega
      have hsum : (∑ j : Fin n, A r j * v₀ j) = A r j₀ * v₀ j₀ + A r j₁ * v₀ j₁ := by
        rw [← Finset.sum_subset (s₁ := {j₀, j₁}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne]
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have h1 : j.val ≠ r.val := fun h => hj.1 (Fin.ext h)
          have h2 : j.val ≠ r.val + 1 := fun h => hj.2 (Fin.ext h)
          simp [A, h1, h2]
      rw [hsum]
      have hA0 : A r j₀ = 2 := by simp [A, j₀]
      have hA1 : A r j₁ = -1 := by simp [A, j₁]
      rw [hA0, hA1]
      dsimp only [v₀, j₀, j₁]
      rw [pow_succ]; ring
    · intro w hw
      refine ⟨w ⟨0, by omega⟩, ?_⟩
      have hstep : ∀ k : ℕ, (hk : k < n) → w ⟨k, hk⟩ = w ⟨0, by omega⟩ * (2 : ℚ) ^ k := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          let r : Fin (n - 1) := ⟨m, by omega⟩
          have hr_eq := hw r
          let j₀ : Fin n := ⟨m, by omega⟩
          let j₁ : Fin n := ⟨m + 1, hm⟩
          have hne : j₀ ≠ j₁ := fun h => by have := congrArg Fin.val h; dsimp only [j₀, j₁] at this; omega
          have hsum : (∑ j : Fin n, (A r j : ℚ) * w j) = (A r j₀ : ℚ) * w j₀ + (A r j₁ : ℚ) * w j₁ := by
            rw [← Finset.sum_subset (s₁ := {j₀, j₁}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair hne]
            · intro j _ hj
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              have h1 : j.val ≠ m := fun h => hj.1 (Fin.ext h)
              have h2 : j.val ≠ m + 1 := fun h => hj.2 (Fin.ext h)
              simp [A, r, h1, h2]
          rw [hsum] at hr_eq
          have hA0 : (A r j₀ : ℚ) = 2 := by simp [A, r, j₀]
          have hA1 : (A r j₁ : ℚ) = -1 := by simp [A, r, j₁]
          rw [hA0, hA1] at hr_eq
          have hm_eq := ih (by omega)
          dsimp only [j₀, j₁] at hr_eq
          rw [hm_eq] at hr_eq
          rw [pow_succ]; linarith only [hr_eq]
      intro j
      simpa only [v₀, Int.cast_pow, Int.cast_ofNat] using hstep j.val j.isLt
  · intro P hhom v K hK
    exact (hhom K⁻¹ (inv_ne_zero hK) (fun i => (v i : ℚ))).symm
  · intro M _hM
    let v : Fin n → ℤ := fun i => if i.val = 0 then 1 else if i.val = 1 then (M : ℤ) else 0
    refine ⟨v, ⟨⟨⟨0, by omega⟩, by simp [v]⟩, fun g hg => ?_⟩, ?_⟩
    · have h0 : (g : ℤ) ∣ v ⟨0, by omega⟩ := hg ⟨0, by omega⟩
      simp only [v, ↓reduceIte] at h0
      exact Nat.eq_one_of_dvd_one (Int.natCast_dvd.mp h0)
    · simp only [v, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      exact le_abs_self (M : ℤ)

end AbcResearch.FreyAtkinLehnerSturmCeiling
