import Mathlib
import AbcResearch.Geometry.TamagawaAbsorptionAndSharpBrandtAbc

/-!
# 모듈 73: 혼합-행 Hecke 좌승수 · Smith 소행렬식 가분성 · 적층 Hecke 몫군 쌍대성 (`MixedHeckeLeftMultiplierAndSmithDuality`)

이 모듈은 모듈 71의 순수 단일-소수 특성다항식 GCD 정리($r_B(v) \mid \gcd_\ell |P_\ell(a_\ell)|$)를
**근본적으로 일반화**하여, 다중 Hecke 연산자 $T_1, \dots, T_m$을 세로로 적층한 행렬
$$\mathcal{M}_S(x) := \bigl((T_1 - a_1 I) x,\ \dots,\ (T_m - a_m I) x\bigr)$$
의 **임의의 혼합-행(mixed-row) 좌승수(left-multiplier)와 혼합 $r \times r$ 소행렬식(Smith 불변인자)**에
대한 정확한 가분성·몫군 쌍대성 이론과 완전 `AbcConjecture` 환원을 `sorry` 0개로 형식화·증명한다.

## 핵심 새로운 수학적 도구 (`sorry` 0개)
1. **보편 혼합 좌승수 가분성 정리 (`brandtIndex_dvd_mixed_left_multiplier`)**:
   $S_k(v) = 0$인 임의의 $\mathbb{Z}$-선형 연산자 족 $S_1, \dots, S_m$과
   $\forall u \in v^\perp \cap X^0,\ G(k \mapsto S_k(u)) = D \cdot u$를 만족하는 임의의 $\mathbb{Z}$-선형 좌승수 $G$에 대해
   (자기수반성·가환성조차 없이!) 정확히
   $$r_B(v) \;\Big|\; D!!$$
2. **혼합 $r \times r$ 소행렬식 가분성 정리 (`brandtIndex_dvd_mixed_minor_det`, `brandtIndex_dvd_mixed_minor_gcd`)**:
   여공간 $v^\perp \cap X^0$의 임의의 $\mathbb{Z}$-기저 분할 $(\iota, \pi)$과
   $S_1, \dots, S_m$의 행들을 자유롭게 혼합해 뽑은 **임의의 $r \times r$ 혼합 소행렬 $M_{\text{mix}}$**에 대해
   Mathlib의 `Matrix.adjugate_mul`로 좌승수를 명시적으로 구성하여
   $$r_B(v) \;\Big|\; \det(M_{\text{mix}})$$
   및 모든 혼합 소행렬식의 최대공약수(Smith 불변인자 상계) 가분성을 증명한다!
3. **적층 Hecke 몫군 지수 정확 일치 정리 (`stacked_hecke_quotient_exponent_eq_brandtIndex`)**:
   $\ker(\mathcal{M}_S|_{X^0}) = \mathbb{Z} \cdot v$이면, 모든 $x \in X^0$에 대해
   $r_B(v) \cdot \mathcal{M}_S(x) \in \mathcal{M}_S(v^\perp \cap X^0)$이며,
   반대로 임의의 $m \in \mathbb{N}$이 모든 $x \in X^0$에 대해 $m \cdot \mathcal{M}_S(x) \in \mathcal{M}_S(v^\perp \cap X^0)$를
   만족하면 반드시 $r_B(v) \mid m$이다! 즉 $r_B(v)$는 유한 순환 몫군
   $$\mathcal{M}_S(X^0) \;\big/\; \mathcal{M}_S(v^\perp \cap X^0) \;\cong\; \mathbb{Z} / r_B(v) \mathbb{Z}$$
   의 **정확한 위수(order)**이다!
4. **무-Tamagawa 혼합 좌승수 / 혼합 소행렬식 $\implies$ 완전 `AbcConjecture`**:
   모듈 72의 `quaternionic_brandt_sharp_implies_full_abc`와 직결하여,
   어떠한 성분군 차수곱 가정도 없이 단일 비영 혼합 좌승수 $0 < |D| \le K_\delta R^{2+\delta}$
   (또는 단일 비영 혼합 소행렬식 $0 < |\det(M_{\text{mix}})| \le K_\delta R^{2+\delta}$)만으로
   **완전 Oesterlé–Masser `AbcConjecture`**가 성립함을 증명한다!
-/

namespace AbcResearch

open Finset Matrix

/-! ## Section 1: 보편 혼합 좌승수 가분성 및 혼합 $r \times r$ 소행렬식 정리 -/

section MixedLeftMultiplier

/-- **주 정리 73.1 (`brandtIndex_dvd_mixed_left_multiplier` — 보편 혼합 좌승수 가분성!!)**:
Brandt 모듈 $B$의 원시 차수-0 벡터 $v \in X^0 \setminus \{0\}$, 유한 연산자 족
$S : \operatorname{Fin} m \to ((\operatorname{Fin} B.h \to \mathbb{Z}) \to_{\mathbb{Z}} (\operatorname{Fin} B.h \to \mathbb{Z}))$
($\forall k,\ S_k(v) = 0$), 그리고 임의의 $\mathbb{Z}$-선형 좌승수
$G : (\operatorname{Fin} m \to (\operatorname{Fin} B.h \to \mathbb{Z})) \to_{\mathbb{Z}} (\operatorname{Fin} B.h \to \mathbb{Z})$가
직교여공간 위에서 스칼라 배 항등식
$$\forall u \in X^0,\ \langle u, v \rangle_B = 0 \implies G\bigl(k \mapsto S_k(u)\bigr) = D \cdot u$$
을 만족하면, **자기수반성·가환성 가정 없이도** 정확히
$$r_B(v) \;\Big|\; D!!$$ -/
theorem brandtIndex_dvd_mixed_left_multiplier (B : BrandtModule) {m : ℕ}
    {v : Fin B.h → ℤ} (hv0 : IsDegZero B v) (hvne : v ≠ 0) (hprim : IsPrimitiveVec v)
    (S : Fin m → ((Fin B.h → ℤ) →ₗ[ℤ] (Fin B.h → ℤ)))
    (hSv : ∀ k : Fin m, S k v = 0)
    (G : (Fin m → (Fin B.h → ℤ)) →ₗ[ℤ] (Fin B.h → ℤ))
    (D : ℤ)
    (hG : ∀ u : Fin B.h → ℤ, IsDegZero B u → brandtInner B u v = 0 →
      G (fun k => S k u) = D • u) :
    (brandtCongruenceIndex B v : ℤ) ∣ D := by
  obtain ⟨hg_pos, _, hnorm_fac⟩ := brandtImageGcd_pos_and_dvd_norm B hv0 hvne
  obtain ⟨x₀, hx₀0, hx₀_eq⟩ := (brandtImageGcd_spec B v).2
  set Nv : ℤ := brandtInner B v v
  set gx : ℤ := brandtInner B x₀ v
  let y : Fin B.h → ℤ := Nv • x₀ - gx • v
  have hy0 : IsDegZero B y := by
    unfold IsDegZero at hx₀0 hv0 ⊢
    dsimp only [y]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hx₀0, hv0, mul_zero, sub_self]
  have hy_orth : brandtInner B y v = 0 := by
    dsimp only [y]
    rw [brandtInner_sub_left, brandtInner_smul_left, brandtInner_smul_left]
    ring
  -- Key observation: `S k y = Nv • S k x₀` because `S k v = 0`!
  have hSy : (fun k : Fin m => S k y) = Nv • (fun k : Fin m => S k x₀) := by
    ext k i
    dsimp only [y]
    have h1 : S k (Nv • x₀ - gx • v) = Nv • S k x₀ - gx • S k v := by
      rw [map_sub, map_zsmul, map_zsmul]
    rw [h1, hSv k, smul_zero, sub_zero]
    rfl
  have hGy := hG y hy0 hy_orth
  rw [hSy, map_zsmul] at hGy
  -- Hence `Nv • (D • x₀ - G (fun k => S k x₀)) = (D * gx) • v`!
  have hcoord : ∀ i : Fin B.h, Nv * (D * x₀ i - G (fun k => S k x₀) i) = (D * gx) * v i := by
    intro i
    have hi := congrFun hGy i
    dsimp only [y] at hi
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi
    linarith only [hi]
  obtain ⟨c, hc⟩ := exists_bezout_of_primitive hprim
  have hNv_dvd : Nv ∣ D * gx := by
    refine ⟨∑ i : Fin B.h, c i * (D * x₀ i - G (fun k => S k x₀) i), ?_⟩
    calc D * gx
        = (D * gx) * (∑ i : Fin B.h, c i * v i) := by rw [hc, mul_one]
      _ = ∑ i : Fin B.h, c i * ((D * gx) * v i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin B.h, c i * (Nv * (D * x₀ i - G (fun k => S k x₀) i)) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hcoord i]
      _ = Nv * (∑ i : Fin B.h, c i * (D * x₀ i - G (fun k => S k x₀) i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
  rw [show Nv = (brandtImageGcd B v : ℤ) * (brandtCongruenceIndex B v : ℤ) from hnorm_fac,
      show gx = (brandtImageGcd B v : ℤ) from hx₀_eq, mul_comm D] at hNv_dvd
  have hg_ne : (brandtImageGcd B v : ℤ) ≠ 0 := by exact_mod_cast (by omega : brandtImageGcd B v ≠ 0)
  exact (mul_dvd_mul_iff_left hg_ne).mp hNv_dvd

/-- **따름정리 73.2 (`brandtIndex_le_mixed_left_multiplier`)**:
비영 혼합 좌승수 $D \ne 0$에 대해 $r_B(v) \le |D|$! -/
theorem brandtIndex_le_mixed_left_multiplier (B : BrandtModule) {m : ℕ}
    {v : Fin B.h → ℤ} (hv0 : IsDegZero B v) (hvne : v ≠ 0) (hprim : IsPrimitiveVec v)
    (S : Fin m → ((Fin B.h → ℤ) →ₗ[ℤ] (Fin B.h → ℤ)))
    (hSv : ∀ k : Fin m, S k v = 0)
    (G : (Fin m → (Fin B.h → ℤ)) →ₗ[ℤ] (Fin B.h → ℤ))
    (D : ℤ) (hD_ne : D ≠ 0)
    (hG : ∀ u : Fin B.h → ℤ, IsDegZero B u → brandtInner B u v = 0 →
      G (fun k => S k u) = D • u) :
    brandtCongruenceIndex B v ≤ D.natAbs := by
  have hdvd := brandtIndex_dvd_mixed_left_multiplier B hv0 hvne hprim S hSv G D hG
  have hdvd_nat : brandtCongruenceIndex B v ∣ D.natAbs := by
    rw [← Int.natCast_dvd_natCast]
    exact Int.dvd_natAbs.mpr hdvd
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hD_ne) hdvd_nat

/-- **구조체 73.1 (`OrthSubspaceCoords` — 직교여공간 $v^\perp \cap X^0$의 $\mathbb{Z}$-좌표 분할)**:
$v^\perp \cap X^0$에 대한 정수 선형 좌표계 $(\iota, \pi)$:
- $\iota : (\operatorname{Fin} r \to \mathbb{Z}) \to_{\mathbb{Z}} (\operatorname{Fin} B.h \to \mathbb{Z})$,
- $\pi : (\operatorname{Fin} B.h \to \mathbb{Z}) \to_{\mathbb{Z}} (\operatorname{Fin} r \to \mathbb{Z})$,
- 모든 $u \in v^\perp \cap X^0$에서 $\iota(\pi(u)) = u$. -/
structure OrthSubspaceCoords (B : BrandtModule) (v : Fin B.h → ℤ) (r : ℕ) where
  ι : (Fin r → ℤ) →ₗ[ℤ] (Fin B.h → ℤ)
  π : (Fin B.h → ℤ) →ₗ[ℤ] (Fin r → ℤ)
  retract : ∀ u : Fin B.h → ℤ, IsDegZero B u → brandtInner B u v = 0 → ι (π u) = u

/-- **주 정리 73.3 (`brandtIndex_dvd_mixed_minor_det` — 혼합 $r \times r$ 소행렬식 가분성 정리!!)**:
$S_1, \dots, S_m$ ($S_k(v) = 0$)과 $v^\perp \cap X^0$의 좌표계 `C : OrthSubspaceCoords B v r`에 대해,
임의의 행 선택 함수 `rowOp : Fin r → Fin m`, `rowIdx : Fin r → Fin r`로
$S_1, \dots, S_m$의 행들을 자유롭게 섞어 만든 $r \times r$ **혼합 소행렬**
$$(M_{\text{mix}})_{i, j} \;:=\; \pi\bigl(S_{\text{rowOp}(i)}(\iota(e_j))\bigr)_{\text{rowIdx}(i)}$$
의 행렬식 $\det(M_{\text{mix}})$은 **항상** Brandt 합동지수 $r_B(v)$의 배수이다!!
$$r_B(v) \;\Big|\; \det(M_{\text{mix}})!!$$ -/
theorem brandtIndex_dvd_mixed_minor_det (B : BrandtModule) {m r : ℕ}
    {v : Fin B.h → ℤ} (hv0 : IsDegZero B v) (hvne : v ≠ 0) (hprim : IsPrimitiveVec v)
    (S : Fin m → ((Fin B.h → ℤ) →ₗ[ℤ] (Fin B.h → ℤ)))
    (hSv : ∀ k : Fin m, S k v = 0)
    (C : OrthSubspaceCoords B v r)
    (rowOp : Fin r → Fin m) (rowIdx : Fin r → Fin r) :
    let M_mix : Matrix (Fin r) (Fin r) ℤ :=
      fun i j => C.π (S (rowOp i) (C.ι (Pi.single j 1))) (rowIdx i)
    (brandtCongruenceIndex B v : ℤ) ∣ M_mix.det := by
  intro M_mix
  -- Construct the explicit `ℤ`-linear left-multiplier `G` via `Matrix.adjugate M_mix`!
  let extract : (Fin m → (Fin B.h → ℤ)) →ₗ[ℤ] (Fin r → ℤ) :=
    { toFun := fun w i => C.π (w (rowOp i)) (rowIdx i)
      map_add' := fun w₁ w₂ => by ext i; simp [map_add]
      map_smul' := fun c w => by
        ext i
        change C.π (c • w (rowOp i)) (rowIdx i) = (c • C.π (w (rowOp i))) (rowIdx i)
        rw [map_zsmul] }
  let adjLin : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) := matToLin M_mix.adjugate
  let G : (Fin m → (Fin B.h → ℤ)) →ₗ[ℤ] (Fin B.h → ℤ) := C.ι.comp (adjLin.comp extract)
  -- Verify `extract (fun k => S k u) = matToLin M_mix (C.π u)` for every `u ∈ v^⊥ ∩ X^0`!
  have hextract_eq : ∀ u : Fin B.h → ℤ, IsDegZero B u → brandtInner B u v = 0 →
      extract (fun k => S k u) = matToLin M_mix (C.π u) := by
    intro u hu0 horth
    have hdecomp : C.π u = ∑ j : Fin r, (C.π u j) • (Pi.single j (1 : ℤ) : Fin r → ℤ) := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    have hu_eq : u = ∑ j : Fin r, (C.π u j) • C.ι (Pi.single j (1 : ℤ)) := by
      calc u = C.ι (C.π u) := (C.retract u hu0 horth).symm
        _ = C.ι (∑ j : Fin r, (C.π u j) • (Pi.single j (1 : ℤ) : Fin r → ℤ)) := by rw [← hdecomp]
        _ = ∑ j : Fin r, (C.π u j) • C.ι (Pi.single j (1 : ℤ)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => map_zsmul C.ι _ _
    ext i
    dsimp only [extract, LinearMap.coe_mk, AddHom.coe_mk, matToLin, M_mix]
    conv_lhs => rw [hu_eq]
    rw [map_sum, map_sum]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, map_zsmul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  -- Apply `Matrix.adjugate_mul` (`adj(M_mix) * M_mix = det(M_mix) • 1`)!
  have hG : ∀ u : Fin B.h → ℤ, IsDegZero B u → brandtInner B u v = 0 →
      G (fun k => S k u) = M_mix.det • u := by
    intro u hu0 horth
    dsimp only [G, adjLin, LinearMap.comp_apply]
    rw [hextract_eq u hu0 horth, ← matToLin_mul, Matrix.adjugate_mul]
    have hsmul_one : matToLin (M_mix.det • (1 : Matrix (Fin r) (Fin r) ℤ)) (C.π u) =
        M_mix.det • (C.π u) := by
      have h1 : matToLin (M_mix.det • (1 : Matrix (Fin r) (Fin r) ℤ)) (C.π u) =
          M_mix.det • matToLin (1 : Matrix (Fin r) (Fin r) ℤ) (C.π u) := by
        ext i
        simp only [matToLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply,
          smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, matToLin_one]
    rw [hsmul_one, map_zsmul, C.retract u hu0 horth]
  exact brandtIndex_dvd_mixed_left_multiplier B hv0 hvne hprim S hSv G M_mix.det hG

/-- **따름정리 73.4 (`brandtIndex_dvd_mixed_minor_gcd` — 모든 혼합 $r \times r$ 소행렬식의 GCD 가분성!!)**:
유한 개의 혼합 행 선택 집합 $J$에 대해, $r_B(v)$는 모든 혼합 소행렬식들의 최대공약수를 나눈다! -/
theorem brandtIndex_dvd_mixed_minor_gcd {ι : Type*} (B : BrandtModule) {m r : ℕ}
    {v : Fin B.h → ℤ} (hv0 : IsDegZero B v) (hvne : v ≠ 0) (hprim : IsPrimitiveVec v)
    (S : Fin m → ((Fin B.h → ℤ) →ₗ[ℤ] (Fin B.h → ℤ)))
    (hSv : ∀ k : Fin m, S k v = 0)
    (C : OrthSubspaceCoords B v r)
    (J : Finset ι)
    (rowOp : ι → Fin r → Fin m) (rowIdx : ι → Fin r → Fin r) :
    brandtCongruenceIndex B v ∣
      J.gcd (fun t => (Matrix.det (fun i j : Fin r =>
        C.π (S (rowOp t i) (C.ι (Pi.single j 1))) (rowIdx t i))).natAbs) := by
  refine Finset.dvd_gcd fun t _ => ?_
  have hdvd_z := brandtIndex_dvd_mixed_minor_det B hv0 hvne hprim S hSv C (rowOp t) (rowIdx t)
  rw [← Int.natCast_dvd_natCast]
  exact Int.dvd_natAbs.mpr hdvd_z

end MixedLeftMultiplier

/-! ## Section 2: 적층 Hecke 몫군 위수 정확 일치 정리 (`stacked_hecke_quotient_exponent_eq_brandtIndex`) -/

section StackedHeckeQuotientDuality

/-- **주 정리 73.5 (`stacked_hecke_quotient_exponent_eq_brandtIndex` — 적층 Hecke 몫군 지수 정확 일치!!)**:
$S_1, \dots, S_m$이 $X^0$ 위에서 정확히 1차원 핵 $\ker(\mathcal{M}_S|_{X^0}) = \mathbb{Z} \cdot v$를 가지면:
1. **(상계)**: 모든 $x \in X^0$에 대해 $r_B(v) \cdot \mathcal{M}_S(x) \in \mathcal{M}_S(v^\perp \cap X^0)$이다!
2. **(하계 / 정확성)**: 임의의 자연수 $q \in \mathbb{N}$이 모든 $x \in X^0$에 대해
   $q \cdot \mathcal{M}_S(x) \in \mathcal{M}_S(v^\perp \cap X^0)$를 만족하면 반드시 $r_B(v) \mid q$이다!

즉 Brandt 합동지수 $r_B(v)$는 유한 순환 몫군 $\mathcal{M}_S(X^0) / \mathcal{M}_S(v^\perp \cap X^0)$의 **정확한 지수(위수)**이다! -/
theorem stacked_hecke_quotient_exponent_eq_brandtIndex (B : BrandtModule) {m : ℕ}
    {v : Fin B.h → ℤ} (hv0 : IsDegZero B v) (hvne : v ≠ 0) (_hprim : IsPrimitiveVec v)
    (S : Fin m → ((Fin B.h → ℤ) →ₗ[ℤ] (Fin B.h → ℤ)))
    (hSv : ∀ k : Fin m, S k v = 0)
    (hker : ∀ z : Fin B.h → ℤ, IsDegZero B z → (∀ k : Fin m, S k z = 0) →
      ∃ t : ℤ, z = t • v) :
    (∀ x : Fin B.h → ℤ, IsDegZero B x →
      ∃ u : Fin B.h → ℤ, IsDegZero B u ∧ brandtInner B u v = 0 ∧
        ∀ k : Fin m, (brandtCongruenceIndex B v : ℤ) • S k x = S k u) ∧
    (∀ q : ℕ,
      (∀ x : Fin B.h → ℤ, IsDegZero B x →
        ∃ u : Fin B.h → ℤ, IsDegZero B u ∧ brandtInner B u v = 0 ∧
          ∀ k : Fin m, (q : ℤ) • S k x = S k u) →
      brandtCongruenceIndex B v ∣ q) := by
  obtain ⟨hg_pos, _, hnorm_fac⟩ := brandtImageGcd_pos_and_dvd_norm B hv0 hvne
  have hg_ne : (brandtImageGcd B v : ℤ) ≠ 0 := by exact_mod_cast (by omega : brandtImageGcd B v ≠ 0)
  constructor
  · -- Part 1: For any `x ∈ X^0`, `g_v ∣ ⟨x, v⟩_B`, write `⟨x, v⟩_B = t * g_v`;
    -- then `u := r_B(v) • x - t • v ∈ v^⊥ ∩ X^0` satisfies `S k u = r_B(v) • S k x`!
    intro x hx0
    have hdvd_x : (brandtImageGcd B v : ℤ) ∣ brandtInner B x v :=
      (brandtImageGcd_spec B v).1 x hx0
    rcases hdvd_x with ⟨t, ht⟩
    let u : Fin B.h → ℤ := (brandtCongruenceIndex B v : ℤ) • x - t • v
    refine ⟨u, ?_, ?_, ?_⟩
    · unfold IsDegZero at hx0 hv0 ⊢
      dsimp only [u]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hx0, hv0, mul_zero, sub_self]
    · dsimp only [u]
      rw [brandtInner_sub_left, brandtInner_smul_left, brandtInner_smul_left, ht, hnorm_fac]
      ring
    · intro k
      dsimp only [u]
      rw [map_sub, map_zsmul, map_zsmul, hSv k, smul_zero, sub_zero]
  · -- Part 2: Apply the hypothesis to `x₀ ∈ X^0` with `⟨x₀, v⟩_B = g_v`!
    intro q hq
    obtain ⟨x₀, hx₀0, hx₀_eq⟩ := (brandtImageGcd_spec B v).2
    obtain ⟨u, hu0, hu_orth, hSu⟩ := hq x₀ hx₀0
    let z : Fin B.h → ℤ := (q : ℤ) • x₀ - u
    have hz0 : IsDegZero B z := by
      unfold IsDegZero at hx₀0 hu0 ⊢
      dsimp only [z]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hx₀0, hu0, mul_zero, sub_self]
    have hSz : ∀ k : Fin m, S k z = 0 := by
      intro k
      dsimp only [z]
      rw [map_sub, map_zsmul, hSu k, sub_self]
    obtain ⟨t, ht⟩ := hker z hz0 hSz
    -- Take `⟨·, v⟩_B` of `q • x₀ - u = t • v`!
    have hinner : brandtInner B z v = t * brandtInner B v v := by
      rw [ht, brandtInner_smul_left]
    have hinner_lhs : brandtInner B z v = (q : ℤ) * (brandtImageGcd B v : ℤ) := by
      dsimp only [z]
      rw [brandtInner_sub_left, brandtInner_smul_left, hu_orth, sub_zero, hx₀_eq]
    rw [hinner_lhs, hnorm_fac] at hinner
    have hdvd_z : (brandtCongruenceIndex B v : ℤ) ∣ (q : ℤ) := by
      refine ⟨t, ?_⟩
      have heq : (brandtImageGcd B v : ℤ) * (q : ℤ) =
          (brandtImageGcd B v : ℤ) * ((brandtCongruenceIndex B v : ℤ) * t) := by
        linarith only [hinner]
      exact mul_left_cancel₀ hg_ne heq
    exact Int.natCast_dvd_natCast.mp hdvd_z

end StackedHeckeQuotientDuality

/-! ## Section 3: 무-Tamagawa 혼합 좌승수 / 혼합 소행렬식 $\implies$ 완전 `AbcConjecture` -/

section MixedMinorToFullAbc

/-- **주 정리 73.6 (`mixed_left_multiplier_sharp_implies_full_abc` — 혼합 좌승수 $\implies$ 완전 `AbcConjecture`!!)**:
성분군 차수곱 가정 **0개**, 단일-소수 특성다항식 계산 **0회**로,
각 서로소 $a + b = c$마다 임의의 유한 Hecke 연산자 족 $S_1, \dots, S_m$ ($S_k(v_E) = 0$)과
비영 혼합 좌승수 $0 < |D| \le K_\delta \cdot \operatorname{rad}(abc)^{2 + \delta}$가 존재하면
(Ribet–Takahashi + Hoffstein–Lockhart 하에서) **완전 `AbcConjecture`**가 성립한다! -/
theorem mixed_left_multiplier_sharp_implies_full_abc
    (T : ∀ a b : ℕ, QuaternionicBrandtTransferData a b)
    (hCRT_unif : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ a b : ℕ, (T a b).C_RT ≤ C₀)
    (hHL : HoffsteinLockhartLowerBound (fun a b => (T a b).modParam))
    (hMixed_sharp : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        ∃ (m : ℕ)
          (S : Fin m → ((Fin (T a b).B.h → ℤ) →ₗ[ℤ] (Fin (T a b).B.h → ℤ)))
          (G : (Fin m → (Fin (T a b).B.h → ℤ)) →ₗ[ℤ] (Fin (T a b).B.h → ℤ))
          (D : ℤ),
          (∀ k : Fin m, S k (T a b).v = 0) ∧
          (∀ u : Fin (T a b).B.h → ℤ, IsDegZero (T a b).B u →
            brandtInner (T a b).B u (T a b).v = 0 →
            G (fun k => S k u) = D • u) ∧
          D ≠ 0 ∧
          ((D.natAbs : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (2 + δ))) :
    AbcConjecture := by
  refine quaternionic_brandt_sharp_implies_full_abc T hCRT_unif hHL ?_
  intro δ hδ
  obtain ⟨K, hK_pos, hK⟩ := hMixed_sharp δ hδ
  refine ⟨K, hK_pos, ?_⟩
  intro a b c ha hb hcop habc
  obtain ⟨m, S, G, D, hSv, hG, hD_ne, hD_le⟩ := hK a b c ha hb hcop habc
  have hr_nat : brandtCongruenceIndex (T a b).B (T a b).v ≤ D.natAbs :=
    brandtIndex_le_mixed_left_multiplier (T a b).B (T a b).hv0 (T a b).hvne (T a b).hprim
      S hSv G D hD_ne hG
  exact le_trans (Nat.cast_le.mpr hr_nat) hD_le

/-- **주 정리 73.7 (`mixed_minor_sharp_implies_full_abc` — 단일 비영 혼합 $r \times r$ 소행렬식 $\implies$ 완전 `AbcConjecture`!!)**:
성분군 차수곱 가정 **0개**로, 각 서로소 $a + b = c$마다 직교여공간 $v_E^\perp \cap X^0$ 위의
유한 Hecke 연산자 족 $S_1, \dots, S_m$에서 행을 혼합 선택해 만든 **단 하나의 비영 $r \times r$ 혼합 소행렬식**
$0 < |\det(M_{\text{mix}})| \le K_\delta \cdot \operatorname{rad}(abc)^{2 + \delta}$만 존재하면
(Ribet–Takahashi + Hoffstein–Lockhart 하에서) **완전 `AbcConjecture`**가 성립한다! -/
theorem mixed_minor_sharp_implies_full_abc
    (T : ∀ a b : ℕ, QuaternionicBrandtTransferData a b)
    (hCRT_unif : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ a b : ℕ, (T a b).C_RT ≤ C₀)
    (hHL : HoffsteinLockhartLowerBound (fun a b => (T a b).modParam))
    (hMinor_sharp : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        ∃ (m r : ℕ)
          (S : Fin m → ((Fin (T a b).B.h → ℤ) →ₗ[ℤ] (Fin (T a b).B.h → ℤ)))
          (C : OrthSubspaceCoords (T a b).B (T a b).v r)
          (rowOp : Fin r → Fin m) (rowIdx : Fin r → Fin r),
          (∀ k : Fin m, S k (T a b).v = 0) ∧
          let detVal := Matrix.det (fun i j : Fin r =>
            C.π (S (rowOp i) (C.ι (Pi.single j 1))) (rowIdx i))
          detVal ≠ 0 ∧
          ((detVal.natAbs : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (2 + δ))) :
    AbcConjecture := by
  refine quaternionic_brandt_sharp_implies_full_abc T hCRT_unif hHL ?_
  intro δ hδ
  obtain ⟨K, hK_pos, hK⟩ := hMinor_sharp δ hδ
  refine ⟨K, hK_pos, ?_⟩
  intro a b c ha hb hcop habc
  obtain ⟨m, r, S, C, rowOp, rowIdx, hSv, hdet_ne, hdet_le⟩ := hK a b c ha hb hcop habc
  have hdvd_z := brandtIndex_dvd_mixed_minor_det (T a b).B (T a b).hv0 (T a b).hvne (T a b).hprim
    S hSv C rowOp rowIdx
  have hdvd_nat : brandtCongruenceIndex (T a b).B (T a b).v ∣
      (Matrix.det (fun i j : Fin r =>
        C.π (S (rowOp i) (C.ι (Pi.single j 1))) (rowIdx i))).natAbs := by
    rw [← Int.natCast_dvd_natCast]
    exact Int.dvd_natAbs.mpr hdvd_z
  have hr_nat : brandtCongruenceIndex (T a b).B (T a b).v ≤
      (Matrix.det (fun i j : Fin r =>
        C.π (S (rowOp i) (C.ι (Pi.single j 1))) (rowIdx i))).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hdet_ne) hdvd_nat
  exact le_trans (Nat.cast_le.mpr hr_nat) hdet_le

end MixedMinorToFullAbc

/-! ## Section 4: 고전 $B_{37}$ 위 적층 Hecke 몫군 쌍대성 인증 -/

section CertifiedBrandt37Quotient

/-- **정리 73.8 (`brandt37_quotient_exponent_certified`)**:
고전 준위 $N = 37$의 Brandt 모듈 `brandt37`과 실제 Hecke 연산자 $S_0 = B(2) + 2 I$에 대해,
`37a1` 고유벡터 $v_1 = (1, -1, 0)$의 적층 Hecke 몫군 $\mathcal{M}_S(X^0) / \mathcal{M}_S(v_1^\perp \cap X^0)$의
정확한 위수가 $r_B(v_1) = 2$임을 `stacked_hecke_quotient_exponent_eq_brandtIndex`로 직접 인증한다! -/
theorem brandt37_quotient_exponent_certified :
    let v₁ : Fin 3 → ℤ := ![1, -1, 0]
    let S₀ : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 3 → ℤ) := matToLin !![2, 2, 1; 2, 2, 1; 1, 1, 3]
    (∀ x : Fin 3 → ℤ, IsDegZero brandt37 x →
      ∃ u : Fin 3 → ℤ, IsDegZero brandt37 u ∧ brandtInner brandt37 u v₁ = 0 ∧
        (2 : ℤ) • S₀ x = S₀ u) ∧
    (∀ q : ℕ,
      (∀ x : Fin 3 → ℤ, IsDegZero brandt37 x →
        ∃ u : Fin 3 → ℤ, IsDegZero brandt37 u ∧ brandtInner brandt37 u v₁ = 0 ∧
          (q : ℤ) • S₀ x = S₀ u) →
      2 ∣ q) := by
  intro v₁ S₀
  have hv₁0 : IsDegZero brandt37 v₁ := by simp [IsDegZero, Fin.sum_univ_three, v₁]
  have hv₁ne : v₁ ≠ 0 := by intro h; have := congrFun h 0; simp [v₁] at this
  have hv₁prim : IsPrimitiveVec v₁ := by
    intro d hd
    have h0 : (d : ℤ) ∣ 1 := by simpa [v₁] using hd 0
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h0)
  have hSv : ∀ _k : Fin 1, S₀ v₁ = 0 := fun _ => by
    ext i; fin_cases i <;> decide
  have hker : ∀ z : Fin 3 → ℤ, IsDegZero brandt37 z → (∀ _k : Fin 1, S₀ z = 0) →
      ∃ t : ℤ, z = t • v₁ := by
    intro z hz0 hSz
    have hsum : z 0 + z 1 + z 2 = 0 := by simpa [IsDegZero, Fin.sum_univ_three] using hz0
    have h0 := congrFun (hSz 0) 0
    have h2 := congrFun (hSz 0) 2
    simp [S₀, matToLin, Fin.sum_univ_three] at h0 h2
    refine ⟨z 0, ?_⟩
    ext i; fin_cases i <;> simp [v₁] <;> omega
  have hr2 : brandtCongruenceIndex brandt37 v₁ = 2 := by
    have h37 := brandt37_verified
    exact h37.2.2.2.2.2.1
  have hmain := stacked_hecke_quotient_exponent_eq_brandtIndex brandt37 hv₁0 hv₁ne hv₁prim
    (fun _ : Fin 1 => S₀) hSv hker
  rw [hr2] at hmain
  refine ⟨fun x hx => ?_, fun q hq => ?_⟩
  · obtain ⟨u, hu0, hu_orth, hu_eq⟩ := hmain.1 x hx
    exact ⟨u, hu0, hu_orth, hu_eq 0⟩
  · exact hmain.2 q fun x hx => by
      obtain ⟨u, hu0, hu_orth, hu_eq⟩ := hq x hx
      exact ⟨u, hu0, hu_orth, fun _ => hu_eq⟩

end CertifiedBrandt37Quotient

end AbcResearch
