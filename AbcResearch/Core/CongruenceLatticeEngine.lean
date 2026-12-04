import Mathlib
import AbcResearch.Baker.GlobalOneLogBound

/-!
# 모듈 38: `p^k`-합동 격자 · 전역 최소 공체적 격자 · Blichfeldt 유클리드 공 격자점 하계 (`CongruenceLatticeEngine.lean`)

선형 장벽(`1 + ε`)을 정면으로 깨고 준선형 영역(`< 1`, 특히 `1/2 + ε` 무조건부 전역 abc 및 Frey–Szpiro)으로
진입하기 위한 첫 번째 핵심 기하-대수 엔진이다 (`sorry` / `admit` / 커스텀 `axiom` 0개).

## 핵심 아이디어 (전역 최소 `p^k`-합동 부분격자 $\Lambda_* \subseteq \mathcal{L}_{p^k}$)
1. **정수 가중치 `intWeight q i = ⌊2 log q_i⌋₊ + 1`**:
   $2 \log q_i < w_i \le 4 \log q_i$, $\prod w_i \le 4^n \Omega$.
   가중치가 정수이므로 임의의 계수 $r$ 정수 부분격자 $\Lambda$의 제곱 공체적
   `weightedCovolSq w A = (det (A_w * A_wᵀ)).natAbs`가 **양의 자연수 $\mathbb{N}_{\ge 1}$**이 된다!
2. **`p^k`-합동 격자 $\mathcal{L}_{p^k} = \{\lambda \in \mathbb{Z}^n : \prod q_i^{\lambda_i} \equiv 1 \pmod{p^k}\}$**:
   - 지수 $[\mathbb{Z}^n : \mathcal{L}_{p^k}] \le p^k$, 공체적 $\operatorname{covol}_w(\mathcal{L}_{p^k}) \le p^k \prod w_i$.
   - $p^k \mid (\prod q_i^{u_i} - \prod q_i^{v_i})$ 이면 지수차 벡터 $b = u - v$가 자동으로 $b \in \mathcal{L}_{p^k}$!
   - $\Lambda_* \subseteq \mathcal{L}_{p^k}$의 모든 원소가 자동으로 $\equiv 1 \pmod{p^k}$이므로 **코셋 필터링 손실이 0 ($C_{\mathrm{coset}} = 1$)**이고,
     미분 1회당 $p$-진 값매김이 $k \log p \ge c_0 n$만큼 증가한다!
3. **전역 최소 공체적 부분격자 `exists_global_min_sublattice` (`Nat.find` 3줄 구성)**:
   $b \in \Lambda \subseteq \mathcal{L}_{p^k}$인 부분격자 중 `weightedCovolSq`가 최소인 $\Lambda_*$ (계수 $1 \le r_* \le n$,
   공체적 제곱 $C_* \le (p^k \prod w_i)^2$)를 선택하면, $\Lambda_*$ 내부의 모든 $b \in \mathbb{Q}\text{-span}(\Lambda')$인
   부분격자 $\Lambda'$에 대해 포화(saturation)를 통해 $C_* \le \operatorname{weightedCovolSq}(w, \Lambda')$가 무조건 성립한다!
   (즉 $n$에 대한 귀납법 없이, $p^2$ 폭발 없이, **단 1회**로 모든 장애 부분군 $H'$을 동시에 격파한다!)
4. **Blichfeldt 다중도 원리 + 유클리드 공 격자점 하계 (`card_lattice_in_weighted_ball_ge`)**:
   - Vaaler의 정육면체 절단 정리도 LLL 기저 축소도 없이,
     $G = A_w A_w^T$의 스펙트럼 제곱근 $M$과 `EuclideanSpace.volume_closedBall` +
     $\Gamma(r/2 + 1) \le (r + 1)^{r/2}$만으로
     $|\Lambda_* \cap B_w(2\sqrt{r+1}\,U)| \ge U^r / \sqrt{C_*}$ 및 $\ell_1$-높이 $\sum w_i |\lambda_i| \le 4 n U$를 증명한다!
5. **계수 1 기저 사례 (`rank_one_padic_val_bound`)**:
   $r_* = 1$이면 LTE(`ordProj_pow_sub_pow_le`)만으로 즉시 $v_p \le O(\sqrt{n} \sqrt{C_*} / \log p + \log B / \log p)$!
-/

open Finset BigOperators Matrix MeasureTheory
open scoped Pointwise

namespace AbcResearch

/-! ## 1. 정수 가중치 `intWeight` -/

/-- 소수 `q i`에 대한 정수 반올림 가중치 `w_i = ⌊2 * log q_i⌋₊ + 1`. -/
noncomputable def intWeight {n : ℕ} (q : Fin n → ℕ) (i : Fin n) : ℕ :=
  ⌊2 * Real.log (q i : ℝ)⌋₊ + 1

lemma intWeight_pos {n : ℕ} (q : Fin n → ℕ) (i : Fin n) : 1 ≤ intWeight q i := by
  unfold intWeight; omega

lemma two_mul_log_lt_intWeight {n : ℕ} (q : Fin n → ℕ) (i : Fin n) :
    2 * Real.log (q i : ℝ) < (intWeight q i : ℝ) := by
  unfold intWeight; push_cast
  exact Nat.lt_floor_add_one (2 * Real.log (q i : ℝ))

lemma intWeight_le_four_mul_log {n : ℕ} {q : Fin n → ℕ} (hprime : ∀ i, (q i).Prime) (i : Fin n) :
    (intWeight q i : ℝ) ≤ 4 * Real.log (q i : ℝ) := by
  unfold intWeight; push_cast
  have hq2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast (hprime i).two_le
  have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogq : (0.5 : ℝ) < Real.log (q i : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hq2)
  have hfl := Nat.floor_le (by linarith only [hlogq] : (0 : ℝ) ≤ 2 * Real.log (q i : ℝ))
  linarith only [hfl, hlogq]

lemma prod_intWeight_le {n : ℕ} {q : Fin n → ℕ} (hprime : ∀ i, (q i).Prime) :
    (∏ i : Fin n, (intWeight q i : ℝ)) ≤ (4 : ℝ) ^ n * (∏ i : Fin n, Real.log (q i : ℝ)) := by
  have h4n : (4 : ℝ) ^ n = ∏ _i : Fin n, (4 : ℝ) := by simp
  rw [h4n, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg (intWeight q i)) (fun i _ => ?_)
  exact intWeight_le_four_mul_log hprime i

/-! ## 2. `p^k`-합동 격자 `congLattice p k q` -/

/-- `p ∤ q i`일 때 `q i`의 `(ZMod (p ^ k))ˣ` 원소. -/
noncomputable def primeUnitModPow (p k q_i : ℕ) (hcop : q_i.Coprime (p ^ k)) : (ZMod (p ^ k))ˣ :=
  ZMod.unitOfCoprime q_i hcop

lemma primeUnitModPow_val (p k q_i : ℕ) (hcop : q_i.Coprime (p ^ k)) :
    ((primeUnitModPow p k q_i hcop : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = (q_i : ZMod (p ^ k)) :=
  ZMod.coe_unitOfCoprime q_i hcop

/-- `λ ↦ ∏ i, (q i : (ZMod (p ^ k))ˣ) ^ (λ i)` 군 준동형사상. -/
noncomputable def congHom {n : ℕ} (p k : ℕ) (q : Fin n → ℕ)
    (hcop : ∀ i, (q i).Coprime (p ^ k)) :
    Multiplicative (Fin n → ℤ) →* (ZMod (p ^ k))ˣ where
  toFun x := ∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ ((Multiplicative.toAdd x) i)
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Pi.add_apply, _root_.zpow_add, Finset.prod_mul_distrib]

/-- `p^k`-합동 격자 `ℒ_{p^k} = {λ ∈ ℤ^n : ∏ q_i^{λ_i} ≡ 1 (mod p^k)}` (`Submodule ℤ (Fin n → ℤ)`). -/
noncomputable def congLattice {n : ℕ} (p k : ℕ) (q : Fin n → ℕ)
    (hcop : ∀ i, (q i).Coprime (p ^ k)) : Submodule ℤ (Fin n → ℤ) where
  carrier := {lam | ∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ (lam i) = 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ (x i + y i) = 1
    simp_rw [_root_.zpow_add, Finset.prod_mul_distrib]
    rw [hx, hy, mul_one]
  smul_mem' c {x} hx := by
    change ∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ (c * x i) = 1
    simp_rw [mul_comm c, _root_.zpow_mul]
    rw [Finset.prod_zpow, hx, _root_.one_zpow]

lemma mem_congLattice_iff {n : ℕ} {p k : ℕ} {q : Fin n → ℕ}
    {hcop : ∀ i, (q i).Coprime (p ^ k)} {lam : Fin n → ℤ} :
    lam ∈ congLattice p k q hcop ↔
      ∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ (lam i) = 1 :=
  Iff.rfl

/-- `p^k ∣ (∏ q_i^{u_i} - ∏ q_i^{v_i})`이면 `u - v ∈ ℒ_{p^k}`! -/
theorem mem_congLattice_of_dvd {n : ℕ} {p k : ℕ} {q : Fin n → ℕ}
    (hcop : ∀ i, (q i).Coprime (p ^ k)) {u v : Fin n → ℕ}
    (hdvd : ((p : ℤ) ^ k) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i))) :
    (fun i => (u i : ℤ) - (v i : ℤ)) ∈ congLattice p k q hcop := by
  rw [mem_congLattice_iff]
  apply Units.ext
  have hcast : ((∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i) : ℤ) :
      ZMod (p ^ k)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [Nat.cast_pow] using hdvd
  have heq : (∏ i : Fin n, (q i : ZMod (p ^ k)) ^ (u i)) =
      ∏ i : Fin n, (q i : ZMod (p ^ k)) ^ (v i) := by
    have h1 : (∏ i : Fin n, (q i : ZMod (p ^ k)) ^ (u i)) -
        ∏ i : Fin n, (q i : ZMod (p ^ k)) ^ (v i) = 0 := by
      simpa using hcast
    exact sub_eq_zero.mp h1
  have hu_eq : ((∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ (u i) : (ZMod (p ^ k))ˣ) :
      ZMod (p ^ k)) = ∏ i : Fin n, (q i : ZMod (p ^ k)) ^ (u i) := by
    push_cast [primeUnitModPow_val]; rfl
  have hv_eq : ((∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ (v i) : (ZMod (p ^ k))ˣ) :
      ZMod (p ^ k)) = ∏ i : Fin n, (q i : ZMod (p ^ k)) ^ (v i) := by
    push_cast [primeUnitModPow_val]; rfl
  have hunit_eq : (∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ (u i)) =
      ∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ (v i) :=
    Units.ext (hu_eq.trans (heq.trans hv_eq.symm))
  have hprod : (∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ ((u i : ℤ) - (v i : ℤ))) =
      (∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ (u i)) *
      (∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ (v i))⁻¹ := by
    simp_rw [_root_.zpow_sub, zpow_natCast, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [hprod, hunit_eq, mul_inv_cancel, Units.val_one]

/-- 역방향: `λ ∈ ℒ_{p^k}`이면 양/음 분해 `λ⁺ = toNat λ`, `λ⁻ = toNat (-λ)`에 대해
`p^k ∣ (∏ q_i^{λ⁺_i} - ∏ q_i^{λ⁻_i})`! -/
theorem pow_sub_pow_dvd_of_mem_congLattice {n : ℕ} {p k : ℕ} {q : Fin n → ℕ}
    {hcop : ∀ i, (q i).Coprime (p ^ k)} {lam : Fin n → ℤ}
    (hmem : lam ∈ congLattice p k q hcop) :
    ((p : ℤ) ^ k) ∣ (∏ i : Fin n, (q i : ℤ) ^ (lam i).toNat -
      ∏ i : Fin n, (q i : ℤ) ^ (-lam i).toNat) := by
  have hcast_dvd : ((p ^ k : ℕ) : ℤ) ∣
      (∏ i : Fin n, (q i : ℤ) ^ (lam i).toNat - ∏ i : Fin n, (q i : ℤ) ^ (-lam i).toNat) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hsplit : ∀ i : Fin n, lam i = ((lam i).toNat : ℤ) - ((-lam i).toNat : ℤ) := fun i => by
      omega
    have h1 : (∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ (lam i).toNat) *
        (∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ (-lam i).toNat)⁻¹ = 1 := by
      have hm : ∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ (lam i) = 1 := hmem
      rw [← hm, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      conv_rhs => rw [hsplit i, _root_.zpow_sub, zpow_natCast, zpow_natCast]
    have h2 : (∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ (lam i).toNat) =
        ∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ (-lam i).toNat :=
      mul_inv_eq_one.mp h1
    have h3 : (∏ i : Fin n, (q i : ZMod (p ^ k)) ^ (lam i).toNat) =
        ∏ i : Fin n, (q i : ZMod (p ^ k)) ^ (-lam i).toNat := by
      have := congrArg (Units.val : (ZMod (p ^ k))ˣ → ZMod (p ^ k)) h2
      simpa [primeUnitModPow_val] using this
    simpa [sub_eq_zero] using h3
  simpa [Nat.cast_pow] using hcast_dvd

/-- `ℒ_{p^k}`의 몫군 크기는 `(ZMod (p^k))ˣ`에 단사 사상되므로 `≤ p^k`! -/
theorem congLattice_quotient_card_le {n : ℕ} {p k : ℕ} (hp : p.Prime)
    {q : Fin n → ℕ} (hcop : ∀ i, (q i).Coprime (p ^ k)) :
    Nat.card ((Fin n → ℤ) ⧸ congLattice p k q hcop) ≤ p ^ k ∧
      0 < Nat.card ((Fin n → ℤ) ⧸ congLattice p k q hcop) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let φ : (Fin n → ℤ) →+ Additive (ZMod (p ^ k))ˣ :=
    { toFun := fun x => Additive.ofMul
        (∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ (x i))
      map_zero' := by simp
      map_add' := fun x y => by
        change Additive.ofMul (∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ (x i + y i)) =
          Additive.ofMul (∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ (x i)) +
          Additive.ofMul (∏ i : Fin n, (primeUnitModPow p k (q i) (hcop i)) ^ (y i))
        simp_rw [_root_.zpow_add, Finset.prod_mul_distrib]; rfl }
  have hker : φ.ker = (congLattice p k q hcop).toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, mem_congLattice_iff, φ]
    exact Iff.rfl
  let f : ((Fin n → ℤ) ⧸ congLattice p k q hcop) → (ZMod (p ^ k))ˣ :=
    fun z => Additive.toMul (QuotientAddGroup.lift (congLattice p k q hcop).toAddSubgroup φ
      (fun x hx => by rwa [← hker] at hx) z)
  have hf_inj : Function.Injective f := by
    intro a b hab
    refine Quotient.inductionOn₂' a b (fun x y hxy => ?_) hab
    have hxy' : φ x = φ y := Additive.toMul.injective (by
      change Additive.toMul (φ x) = Additive.toMul (φ y)
      exact hxy)
    have hsub : x - y ∈ φ.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, hxy', sub_self]
    rw [hker] at hsub
    exact (QuotientAddGroup.eq).mpr (by
      have hneg := (congLattice p k q hcop).neg_mem hsub
      simpa [neg_sub, sub_eq_add_neg, add_comm] using hneg)
  have : Finite ((Fin n → ℤ) ⧸ congLattice p k q hcop) := Finite.of_injective f hf_inj
  have hcard_le : Nat.card ((Fin n → ℤ) ⧸ congLattice p k q hcop) ≤ Nat.card (ZMod (p ^ k))ˣ :=
    Nat.card_le_card_of_injective f hf_inj
  have hcard_units : Nat.card (ZMod (p ^ k))ˣ ≤ p ^ k := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    exact Nat.totient_le (p ^ k)
  exact ⟨le_trans hcard_le hcard_units, Nat.card_pos⟩

/-! ## 3. 가중 그람 행렬 · 제곱 공체적 `weightedCovolSq` · 격자 기저 존재 -/

/-- 가중 행렬 `(weightedMat w A) j i = (w i : ℤ) * A j i`. -/
def weightedMat {r n : ℕ} (w : Fin n → ℕ) (A : Matrix (Fin r) (Fin n) ℤ) :
    Matrix (Fin r) (Fin n) ℤ :=
  Matrix.of fun j i => (w i : ℤ) * A j i

/-- 가중 그람 행렬 `G_w(A) = A_w * A_wᵀ ∈ M_{r × r}(ℤ)`. -/
def weightedGram {r n : ℕ} (w : Fin n → ℕ) (A : Matrix (Fin r) (Fin n) ℤ) :
    Matrix (Fin r) (Fin r) ℤ :=
  weightedMat w A * (weightedMat w A)ᵀ

/-- 가중 제곱 공체적 `weightedCovolSq w A := (det G_w(A)).natAbs : ℕ`. -/
def weightedCovolSq {r n : ℕ} (w : Fin n → ℕ) (A : Matrix (Fin r) (Fin n) ℤ) : ℕ :=
  (weightedGram w A).det.natAbs

/-- 실수 가중 행렬 `(weightedMatReal w A) j i = (w i : ℝ) * (A j i : ℝ)`. -/
def weightedMatReal {r n : ℕ} (w : Fin n → ℕ) (A : Matrix (Fin r) (Fin n) ℤ) :
    Matrix (Fin r) (Fin n) ℝ :=
  Matrix.of fun j i => (w i : ℝ) * (A j i : ℝ)

lemma weightedMatReal_eq_map {r n : ℕ} (w : Fin n → ℕ) (A : Matrix (Fin r) (Fin n) ℤ) :
    weightedMatReal w A = (weightedMat w A).map (Int.cast : ℤ → ℝ) := by
  ext j i; simp [weightedMatReal, weightedMat]

lemma weightedGram_map_real {r n : ℕ} (w : Fin n → ℕ) (A : Matrix (Fin r) (Fin n) ℤ) :
    (weightedGram w A).map (Int.cast : ℤ → ℝ) =
      weightedMatReal w A * (weightedMatReal w A)ᵀ := by
  ext a b
  simp [weightedGram, weightedMat, weightedMatReal, Matrix.mul_apply]

/-- 기저 변환 공식: `G_w(U * A) = U * G_w(A) * Uᵀ`. -/
lemma weightedGram_mul_left {r n : ℕ} (w : Fin n → ℕ)
    (U : Matrix (Fin r) (Fin r) ℤ) (A : Matrix (Fin r) (Fin n) ℤ) :
    weightedGram w (U * A) = U * weightedGram w A * Uᵀ := by
  have h1 : weightedMat w (U * A) = U * weightedMat w A := by
    ext j i
    simp only [weightedMat, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [weightedGram, h1, Matrix.transpose_mul, weightedGram]
  simp only [Matrix.mul_assoc]

lemma weightedCovolSq_mul_left {r n : ℕ} (w : Fin n → ℕ)
    (U : Matrix (Fin r) (Fin r) ℤ) (A : Matrix (Fin r) (Fin n) ℤ) :
    weightedCovolSq w (U * A) = U.det.natAbs ^ 2 * weightedCovolSq w A := by
  unfold weightedCovolSq
  rw [weightedGram_mul_left, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rw [Int.natAbs_mul, Int.natAbs_mul]
  ring

/-- `A`의 행들이 `ℝ` 위에서 선형 독립이고 모든 `w i ≥ 1`이면 `A_w * A_wᵀ`는 양의 정부호! -/
theorem weightedGram_real_posDef {r n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    {A : Matrix (Fin r) (Fin n) ℤ}
    (hind : LinearIndependent ℝ (fun j : Fin r => fun i : Fin n => (A j i : ℝ))) :
    (weightedMatReal w A * (weightedMatReal w A)ᵀ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext a b
    simp [Matrix.mul_apply, mul_comm]
  · have hquad : star x ⬝ᵥ ((weightedMatReal w A * (weightedMatReal w A)ᵀ) *ᵥ x) =
        ∑ i : Fin n, ((w i : ℝ) * ∑ j : Fin r, x j * (A j i : ℝ)) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Matrix.transpose_apply, weightedMatReal, Matrix.of_apply]
      calc ∑ a : Fin r, x a * ∑ b : Fin r, (∑ i : Fin n, (w i : ℝ) * (A a i : ℝ) * ((w i : ℝ) * (A b i : ℝ))) * x b
          = ∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin n,
              ((w i : ℝ) * (x a * (A a i : ℝ))) * ((w i : ℝ) * (x b * (A b i : ℝ))) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ a : Fin r, ∑ i : Fin n, ∑ b : Fin r,
              ((w i : ℝ) * (x a * (A a i : ℝ))) * ((w i : ℝ) * (x b * (A b i : ℝ))) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ a : Fin r, ∑ b : Fin r,
              ((w i : ℝ) * (x a * (A a i : ℝ))) * ((w i : ℝ) * (x b * (A b i : ℝ))) :=
            Finset.sum_comm
        _ = ∑ i : Fin n, ((w i : ℝ) * ∑ j : Fin r, x j * (A j i : ℝ)) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sq, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            exact (Finset.mul_sum _ _ _).symm
    rw [hquad]
    have hne : ∃ i : Fin n, ∑ j : Fin r, x j * (A j i : ℝ) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hlin : ∑ j : Fin r, x j • (fun i : Fin n => (A j i : ℝ)) = 0 := by
        ext i; simp [hall i]
      have hx0 := Fintype.linearIndependent_iff.mp hind x hlin
      exact hx (funext hx0)
    rcases hne with ⟨i₀, hi₀⟩
    have hw0 : (0 : ℝ) < (w i₀ : ℝ) := by exact_mod_cast (hw i₀)
    have hpos0 : 0 < ((w i₀ : ℝ) * ∑ j : Fin r, x j * (A j i₀ : ℝ)) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero hw0.ne' hi₀)
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, hpos0⟩

/-- `A`가 `ℚ`-행 독립이면 `ℝ`-행 독립이다. -/
lemma linearIndependent_real_of_rat {r n : ℕ} {A : Matrix (Fin r) (Fin n) ℤ}
    (hind : LinearIndependent ℚ (fun j : Fin r => fun i : Fin n => (A j i : ℚ))) :
    LinearIndependent ℝ (fun j : Fin r => fun i : Fin n => (A j i : ℝ)) := by
  let A_q : Matrix (Fin r) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
  let A_r : Matrix (Fin r) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let f : (Fin r → ℚ) →ₗ[ℚ] (Fin n → ℚ) := Matrix.mulVecLin A_qᵀ
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hlin : ∑ j : Fin r, x j • (fun i : Fin n => (A j i : ℚ)) = 0 := by
      ext i
      have hi := congrFun hx i
      simp only [f, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        A_q, Matrix.map_apply, Pi.zero_apply] at hi
      simpa [Finset.sum_apply, mul_comm] using hi
    exact funext (Fintype.linearIndependent_iff.mp hind x hlin)
  obtain ⟨g, hgf⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf_inj)
  let B : Matrix (Fin r) (Fin n) ℚ := LinearMap.toMatrix' g
  have hBA : B * A_qᵀ = 1 := by
    ext a b
    have h1 := congrFun (LinearMap.congr_fun hgf (Pi.single b 1)) a
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    have h2 : g (f (Pi.single b 1)) a = (B *ᵥ (A_qᵀ *ᵥ Pi.single b 1)) a := by
      change g (A_qᵀ *ᵥ Pi.single b 1) a = (B *ᵥ (A_qᵀ *ᵥ Pi.single b 1)) a
      rw [LinearMap.toMatrix'_mulVec]
    rw [h2, Matrix.mulVec_mulVec, Matrix.mulVec_single] at h1
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h1
  have hBA_r : (B.map (Rat.cast : ℚ → ℝ)) * A_rᵀ = 1 := by
    ext a b
    have hab := congrFun (congrFun hBA a) b
    have hcast := congrArg (Rat.cast : ℚ → ℝ) hab
    simp only [Matrix.mul_apply, Matrix.one_apply, A_q, A_r, Matrix.transpose_apply,
      Matrix.map_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] at hcast ⊢
    split_ifs at hcast ⊢ <;> simpa using hcast
  rw [Fintype.linearIndependent_iff]
  intro x hx
  have hmul : A_rᵀ *ᵥ x = 0 := by
    ext i
    have hi := congrFun hx i
    simpa [Matrix.mulVec, dotProduct, A_r, mul_comm] using hi
  have hx0 : x = 0 := by
    calc x = (1 : Matrix (Fin r) (Fin r) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = ((B.map (Rat.cast : ℚ → ℝ)) * A_rᵀ) *ᵥ x := by rw [hBA_r]
      _ = (B.map (Rat.cast : ℚ → ℝ)) *ᵥ (A_rᵀ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  intro j; exact congrFun hx0 j

/-- `A`가 `ℚ`-행 독립이고 `w ≥ 1`이면 `det G_w(A) > 0`, 따라서 `1 ≤ weightedCovolSq w A`이고
`(weightedCovolSq w A : ℝ) = det(A_w * A_wᵀ)`. -/
theorem weightedGram_det_pos {r n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    {A : Matrix (Fin r) (Fin n) ℤ}
    (hind : LinearIndependent ℚ (fun j : Fin r => fun i : Fin n => (A j i : ℚ))) :
    0 < (weightedGram w A).det ∧ 1 ≤ weightedCovolSq w A ∧
      (weightedCovolSq w A : ℝ) = (weightedMatReal w A * (weightedMatReal w A)ᵀ).det := by
  have hpd := weightedGram_real_posDef hw (linearIndependent_real_of_rat hind)
  have hdet_pos_r : 0 < (weightedMatReal w A * (weightedMatReal w A)ᵀ).det := hpd.det_pos
  have hdet_eq : ((weightedGram w A).det : ℝ) = (weightedMatReal w A * (weightedMatReal w A)ᵀ).det := by
    rw [← weightedGram_map_real]
    simpa [RingHom.mapMatrix_apply] using RingHom.map_det (Int.castRingHom ℝ) (weightedGram w A)
  have hdet_pos : 0 < (weightedGram w A).det := by
    have : (0 : ℝ) < ((weightedGram w A).det : ℝ) := hdet_eq.symm ▸ hdet_pos_r
    exact_mod_cast this
  have hnatAbs : ((weightedCovolSq w A : ℕ) : ℤ) = (weightedGram w A).det := by
    unfold weightedCovolSq
    exact Int.natAbs_of_nonneg hdet_pos.le
  refine ⟨hdet_pos, by unfold weightedCovolSq; omega, ?_⟩
  have h1 : (weightedCovolSq w A : ℝ) = ((weightedGram w A).det : ℝ) := by exact_mod_cast hnatAbs
  exact h1.trans hdet_eq

private lemma zspan_vadd_aedisjoint {n : ℕ} (b : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    {x y : Fin n → ℝ} (hx : x ∈ Submodule.span ℤ (Set.range b))
    (hy : y ∈ Submodule.span ℤ (Set.range b)) (hne : x ≠ y) :
    AEDisjoint (volume : Measure (Fin n → ℝ))
      (x +ᵥ ZSpan.fundamentalDomain b) (y +ᵥ ZSpan.fundamentalDomain b) := by
  let gx : Submodule.span ℤ (Set.range b) := ⟨x, hx⟩
  let gy : Submodule.span ℤ (Set.range b) := ⟨y, hy⟩
  have hne_sub : gx ≠ gy := fun h => hne (congrArg Subtype.val h)
  have hx_eq : gx +ᵥ ZSpan.fundamentalDomain b = x +ᵥ ZSpan.fundamentalDomain b := by
    ext z; simp [Set.mem_vadd_set, gx]; rfl
  have hy_eq : gy +ᵥ ZSpan.fundamentalDomain b = y +ᵥ ZSpan.fundamentalDomain b := by
    ext z; simp [Set.mem_vadd_set, gy]; rfl
  rw [← hx_eq, ← hy_eq]
  exact (ZSpan.isAddFundamentalDomain b (volume : Measure (Fin n → ℝ))).aedisjoint hne_sub

/-- `ℤ` 위의 유한 생성 자유 부분모듈(PID 위 부분모듈!)로부터 기저 행렬과 공체적 상계를 구성한다:
유한 지수 부분격자 `L ≤ (Fin n → ℤ)` (`Nat.card ((Fin n → ℤ) ⧸ L) = I`)는
`n × n` 정수 행렬 `A`를 기저로 갖고 `weightedCovolSq w A = I^2 * (∏ w_i)^2`! -/
theorem exists_basis_of_finite_index_sublattice {n : ℕ} (L : Submodule ℤ (Fin n → ℤ))
    (hfin : Finite ((Fin n → ℤ) ⧸ L)) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ,
      LinearIndependent ℚ (fun j : Fin n => fun i : Fin n => (A j i : ℚ)) ∧
      (∀ j : Fin n, A j ∈ L) ∧
      (∀ x ∈ L, ∃ c : Fin n → ℤ, x = ∑ j : Fin n, c j • A j) ∧
      A.det.natAbs = Nat.card ((Fin n → ℤ) ⧸ L) := by
  set I : ℕ := Nat.card ((Fin n → ℤ) ⧸ L)
  have hI_pos : 0 < I := Nat.card_pos
  have hI_mem : ∀ x : Fin n → ℤ, (I : ℤ) • x ∈ L := fun x => by
    have h0 : I • (Submodule.Quotient.mk x : (Fin n → ℤ) ⧸ L) = 0 := by
      haveI := Fintype.ofFinite ((Fin n → ℤ) ⧸ L)
      rw [show I = Fintype.card ((Fin n → ℤ) ⧸ L) from Nat.card_eq_fintype_card]
      have hmul : (Multiplicative.ofAdd (Submodule.Quotient.mk x : (Fin n → ℤ) ⧸ L)) ^
          Fintype.card (Multiplicative ((Fin n → ℤ) ⧸ L)) = 1 := pow_card_eq_one
      have hcard_eq : Fintype.card (Multiplicative ((Fin n → ℤ) ⧸ L)) = Fintype.card ((Fin n → ℤ) ⧸ L) :=
        Fintype.card_congr Multiplicative.toAdd
      rw [hcard_eq] at hmul
      exact Multiplicative.ofAdd.injective (by simpa [ofAdd_nsmul] using hmul)
    have h1 : (Submodule.Quotient.mk ((I : ℤ) • x) : (Fin n → ℤ) ⧸ L) = 0 := by
      rw [Submodule.Quotient.mk_smul, natCast_zsmul]
      exact h0
    exact (Submodule.Quotient.mk_eq_zero L).mp h1
  have hrank : Module.finrank ℤ L = n := by
    have hle : Module.finrank ℤ L ≤ n := by
      calc Module.finrank ℤ L ≤ Module.finrank ℤ (Fin n → ℤ) := Submodule.finrank_le L
        _ = n := Module.finrank_fin_fun ℤ
    have hge : n ≤ Module.finrank ℤ L := by
      let f : (Fin n → ℤ) →ₗ[ℤ] L :=
        { toFun := fun x => ⟨(I : ℤ) • x, hI_mem x⟩
          map_add' := fun x y => Subtype.ext (smul_add _ x y)
          map_smul' := fun c x => Subtype.ext (smul_comm (I : ℤ) c x) }
      have hf_inj : Function.Injective f := by
        intro x y hxy
        have h1 : (I : ℤ) • x = (I : ℤ) • y := congrArg Subtype.val hxy
        ext i
        have h2 : (I : ℤ) * x i = (I : ℤ) * y i := congrFun h1 i
        exact mul_left_cancel₀ (by positivity : (I : ℤ) ≠ 0) h2
      calc n = Module.finrank ℤ (Fin n → ℤ) := (Module.finrank_fin_fun ℤ).symm
        _ ≤ Module.finrank ℤ L := LinearMap.finrank_le_finrank_of_injective hf_inj
    exact le_antisymm hle hge
  let b0 := Module.Free.chooseBasis ℤ L
  have hcard_b0 : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hrank]
  let b : Module.Basis (Fin n) ℤ L := b0.reindex (Fintype.equivFinOfCardEq hcard_b0)
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun j i => (b j : Fin n → ℤ) i
  have hA_mem : ∀ j, A j ∈ L := fun j => (b j).2
  have hA_span : ∀ x ∈ L, ∃ c : Fin n → ℤ, x = ∑ j : Fin n, c j • A j := fun x hx => by
    refine ⟨fun j => b.repr ⟨x, hx⟩ j, ?_⟩
    have hsum := b.sum_repr ⟨x, hx⟩
    have hval := congrArg Subtype.val hsum
    rw [Submodule.coe_sum] at hval
    ext i
    have hi := congrFun hval.symm i
    simpa [A, Finset.sum_apply, Submodule.coe_smul_of_tower] using hi
  have hind_q : LinearIndependent ℚ (fun j : Fin n => fun i : Fin n => (A j i : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let D : ℕ := ∏ j : Fin n, (c j).den
    have hD_pos : 0 < D := Finset.prod_pos fun j _ => (c j).pos
    let c_z : Fin n → ℤ := fun j => (c j).num * ((D / (c j).den : ℕ) : ℤ)
    have hcz_eq : ∀ j, (c_z j : ℚ) = (D : ℚ) * c j := fun j => by
      dsimp only [c_z]
      have hdvd : (c j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hmul : ((D / (c j).den : ℕ) : ℚ) * ((c j).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hden_ne : ((c j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c j).den_nz
      have hrat : (c j) * ((c j).den : ℚ) = ((c j).num : ℚ) := Rat.mul_den_eq_num (c j)
      rw [Int.cast_mul, Int.cast_natCast, ← hrat]
      calc c j * ((c j).den : ℚ) * ((D / (c j).den : ℕ) : ℚ)
          = c j * (((D / (c j).den : ℕ) : ℚ) * ((c j).den : ℚ)) := by ring
        _ = (D : ℚ) * c j := by rw [hmul]; ring
    have hsum_z : ∑ j : Fin n, c_z j • b j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      ext i
      have hi := congrFun hc i
      have hi' : ∑ j : Fin n, ((D : ℚ) * c j) * (A j i : ℚ) = 0 := by
        calc ∑ j : Fin n, ((D : ℚ) * c j) * (A j i : ℚ)
            = (D : ℚ) * ∑ j : Fin n, c j * (A j i : ℚ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [show ∑ j : Fin n, c j * (A j i : ℚ) = 0 from by simpa using hi, mul_zero]
      have hi_z : ((∑ j : Fin n, c_z j * A j i : ℤ) : ℚ) = 0 := by
        push_cast
        simpa [hcz_eq] using hi'
      have hi_z0 : ∑ j : Fin n, c_z j * A j i = 0 := Int.cast_eq_zero.mp hi_z
      simpa [A, Finset.sum_apply, Submodule.coe_smul_of_tower] using hi_z0
    have hcz0 := Fintype.linearIndependent_iff.mp b.linearIndependent c_z hsum_z
    intro j
    have h1 : (D : ℚ) * c j = 0 := by rw [← hcz_eq j, hcz0 j, Int.cast_zero]
    exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  -- Prove `A.det.natAbs = I` via fundamental domains in `(Fin n → ℝ)`!
  have hind_r := linearIndependent_real_of_rat hind_q
  let b_r : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
    Module.Basis.mk hind_r (by
      rw [top_le_iff]
      exact Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hind_r, Fintype.card_fin, Module.finrank_fin_fun]))
  have hb_r_apply : ∀ j i, b_r j i = (A j i : ℝ) := fun j i => by simp [b_r]
  let emb : (Fin n → ℤ) →+ (Fin n → ℝ) :=
    { toFun := fun x i => (x i : ℝ)
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp }
  have hemb_inj : Function.Injective emb := fun x y h => by
    ext i; exact Int.cast_injective (congrFun h i)
  have hmem_Z : ∀ v : Fin n → ℝ, v ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) ↔
      ∃ c : Fin n → ℤ, emb c = v := fun v => by
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, by ext i; simp [emb, Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, by ext i; simp [emb, Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]⟩
  have hmem_L : ∀ v : Fin n → ℝ, v ∈ Submodule.span ℤ (Set.range b_r) ↔
      ∃ x ∈ L, emb x = v := fun v => by
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨∑ j : Fin n, c j • A j, L.sum_mem fun j _ => L.smul_mem _ (hA_mem j), ?_⟩
      ext i; simp [emb, hb_r_apply, Finset.sum_apply]
    · rintro ⟨x, hxL, rfl⟩
      rcases hA_span x hxL with ⟨c, rfl⟩
      exact ⟨c, by ext i; simp [emb, hb_r_apply, Finset.sum_apply]⟩
  have hfund_Z := ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin n)) (volume : Measure (Fin n → ℝ))
  have hfund_L := ZSpan.isAddFundamentalDomain b_r (volume : Measure (Fin n → ℝ))
  have hvol_Z : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin n))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have : Matrix.of (Pi.basisFun ℝ (Fin n)) = 1 := by
      ext i j; simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [this, Matrix.det_one, abs_one, ENNReal.ofReal_one]
  have hvol_L : volume (ZSpan.fundamentalDomain b_r) = ENNReal.ofReal |(A.map (Int.cast : ℤ → ℝ)).det| := by
    rw [ZSpan.volume_fundamentalDomain]
    have hmat : Matrix.of b_r = A.map (Int.cast : ℤ → ℝ) := by ext j i; simp [hb_r_apply]
    rw [hmat]
  haveI : Fintype ((Fin n → ℤ) ⧸ L) := Fintype.ofFinite ((Fin n → ℤ) ⧸ L)
  let rep : ((Fin n → ℤ) ⧸ L) → (Fin n → ℤ) := Quotient.out
  have hrep_mk : ∀ q : (Fin n → ℤ) ⧸ L, (Submodule.Quotient.mk (rep q) : (Fin n → ℤ) ⧸ L) = q :=
    fun q => Quotient.out_eq q
  let F_Z := ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin n))
  let F_union : Set (Fin n → ℝ) := ⋃ q : (Fin n → ℤ) ⧸ L, (emb (rep q)) +ᵥ F_Z
  have hfund_union : IsAddFundamentalDomain
      (Submodule.span ℤ (Set.range b_r)) F_union (volume : Measure (Fin n → ℝ)) := by
    refine ⟨?_, ?_, ?_⟩
    · exact NullMeasurableSet.iUnion fun q => hfund_Z.nullMeasurableSet.vadd _
    · filter_upwards [hfund_Z.ae_covers] with x hx
      rcases hx with ⟨⟨g, hg⟩, hgx⟩
      rcases (hmem_Z g).mp hg with ⟨z, rfl⟩
      let q : (Fin n → ℤ) ⧸ L := Submodule.Quotient.mk (-z)
      have hdiff : (-z) - rep q ∈ L := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hrep_mk q, sub_self]
      have hmem_Lz : emb (z + rep q) ∈ Submodule.span ℤ (Set.range b_r) := by
        rw [hmem_L]
        refine ⟨z + rep q, ?_, rfl⟩
        have hneg := L.neg_mem hdiff
        simpa [neg_sub, sub_eq_add_neg, add_comm] using hneg
      refine ⟨⟨emb (z + rep q), hmem_Lz⟩, Set.mem_iUnion.mpr ⟨q, ?_⟩⟩
      change (emb (z + rep q) + x) ∈ emb (rep q) +ᵥ F_Z
      rw [map_add, Set.mem_vadd_set]
      refine ⟨emb z + x, hgx, ?_⟩
      simp [vadd_eq_add, add_comm, add_left_comm]
    · intro g₁ g₂ hne
      rcases (hmem_L g₁.1).mp g₁.2 with ⟨x₁, hx₁, hx₁_eq⟩
      rcases (hmem_L g₂.1).mp g₂.2 with ⟨x₂, hx₂, hx₂_eq⟩
      have h1 : g₁ +ᵥ F_union = ⋃ q : (Fin n → ℤ) ⧸ L, emb (x₁ + rep q) +ᵥ F_Z := by
        ext y
        simp only [F_union, Set.mem_vadd_set, Set.mem_iUnion, map_add]
        constructor
        · rintro ⟨w, ⟨q, u, hu, rfl⟩, rfl⟩
          exact ⟨q, u, hu, by
            change emb x₁ + emb (rep q) + u = g₁.1 + (emb (rep q) + u)
            rw [hx₁_eq]; abel⟩
        · rintro ⟨q, u, hu, rfl⟩
          exact ⟨emb (rep q) + u, ⟨q, u, hu, rfl⟩, by
            change g₁.1 + (emb (rep q) + u) = emb x₁ + emb (rep q) + u
            rw [hx₁_eq]; abel⟩
      have h2 : g₂ +ᵥ F_union = ⋃ q : (Fin n → ℤ) ⧸ L, emb (x₂ + rep q) +ᵥ F_Z := by
        ext y
        simp only [F_union, Set.mem_vadd_set, Set.mem_iUnion, map_add]
        constructor
        · rintro ⟨w, ⟨q, u, hu, rfl⟩, rfl⟩
          exact ⟨q, u, hu, by
            change emb x₂ + emb (rep q) + u = g₂.1 + (emb (rep q) + u)
            rw [hx₂_eq]; abel⟩
        · rintro ⟨q, u, hu, rfl⟩
          exact ⟨emb (rep q) + u, ⟨q, u, hu, rfl⟩, by
            change g₂.1 + (emb (rep q) + u) = emb x₂ + emb (rep q) + u
            rw [hx₂_eq]; abel⟩
      change AEDisjoint volume (g₁ +ᵥ F_union) (g₂ +ᵥ F_union)
      rw [h1, h2]
      show volume ((⋃ q₁, emb (x₁ + rep q₁) +ᵥ F_Z) ∩ (⋃ q₂, emb (x₂ + rep q₂) +ᵥ F_Z)) = 0
      rw [Set.iUnion_inter, measure_iUnion_null_iff]
      intro q₁
      rw [Set.inter_iUnion, measure_iUnion_null_iff]
      intro q₂
      have hne_z : x₁ + rep q₁ ≠ x₂ + rep q₂ := by
        intro heq
        have hq_eq : q₁ = q₂ := by
          have := congrArg (Submodule.Quotient.mk (p := L)) heq
          rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_add,
            (Submodule.Quotient.mk_eq_zero L).mpr hx₁,
            (Submodule.Quotient.mk_eq_zero L).mpr hx₂, zero_add, zero_add,
            hrep_mk, hrep_mk] at this
          exact this
        subst hq_eq
        have hx_eq : x₁ = x₂ := add_right_cancel heq
        exact hne (Subtype.ext (by rw [← hx₁_eq, ← hx₂_eq, hx_eq]))
      have hm1 : emb (x₁ + rep q₁) ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) :=
        (hmem_Z _).mpr ⟨_, rfl⟩
      have hm2 : emb (x₂ + rep q₂) ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) :=
        (hmem_Z _).mpr ⟨_, rfl⟩
      exact zspan_vadd_aedisjoint (Pi.basisFun ℝ (Fin n)) hm1 hm2 (fun h => hne_z (hemb_inj h))
  have hvol_union : volume F_union = (I : ENNReal) * volume F_Z := by
    have hpair : Pairwise (Function.onFun (AEDisjoint (volume : Measure (Fin n → ℝ)))
        (fun q : (Fin n → ℤ) ⧸ L => emb (rep q) +ᵥ F_Z)) := by
      intro q₁ q₂ hq
      have hne_rep : rep q₁ ≠ rep q₂ := fun h => hq (by rw [← hrep_mk q₁, ← hrep_mk q₂, h])
      have hm1 : emb (rep q₁) ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) :=
        (hmem_Z _).mpr ⟨_, rfl⟩
      have hm2 : emb (rep q₂) ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) :=
        (hmem_Z _).mpr ⟨_, rfl⟩
      exact zspan_vadd_aedisjoint (Pi.basisFun ℝ (Fin n)) hm1 hm2 (fun h => hne_rep (hemb_inj h))
    rw [measure_iUnion₀ hpair fun q => hfund_Z.nullMeasurableSet.vadd _]
    have hconst : ∀ q : (Fin n → ℤ) ⧸ L, volume (emb (rep q) +ᵥ F_Z) = volume F_Z := fun q =>
      measure_vadd _ _ _
    simp_rw [hconst]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        show I = Fintype.card ((Fin n → ℤ) ⧸ L) from Nat.card_eq_fintype_card]
  have hvol_eq : volume (ZSpan.fundamentalDomain b_r) = (I : ENNReal) * volume F_Z := by
    haveI : VAddInvariantMeasure (Submodule.span ℤ (Set.range b_r)) (Fin n → ℝ) volume :=
      ⟨fun g s _ => measure_preimage_add volume (g : Fin n → ℝ) s⟩
    have heq := hfund_L.measure_eq hfund_union
    rw [heq, hvol_union]
  rw [hvol_L, hvol_Z, mul_one] at hvol_eq
  have hdet_r : |(A.map (Int.cast : ℤ → ℝ)).det| = (I : ℝ) := by
    have h1 := congrArg ENNReal.toReal hvol_eq
    simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using h1
  have hdet_nat : A.det.natAbs = I := by
    have h2 : (A.det.natAbs : ℝ) = (I : ℝ) := by
      have h3 : ((A.det.natAbs : ℕ) : ℝ) = |(A.det : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [h3]
      have h4 : ((A.det : ℤ) : ℝ) = (A.map (Int.cast : ℤ → ℝ)).det := by
        simpa [RingHom.mapMatrix_apply] using RingHom.map_det (Int.castRingHom ℝ) A
      rw [h4]
      exact hdet_r
    exact_mod_cast h2
  exact ⟨A, hind_q, hA_mem, hA_span, hdet_nat⟩

/-- `A`가 `n × n` 정수 행렬이면 `weightedCovolSq w A = A.det.natAbs^2 * (∏ w_i)^2`! -/
lemma weightedCovolSq_square {n : ℕ} (w : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    weightedCovolSq w A = A.det.natAbs ^ 2 * (∏ i : Fin n, w i) ^ 2 := by
  have hmat : weightedMat w A = A * Matrix.diagonal (fun i => (w i : ℤ)) := by
    ext j i; simp [weightedMat, Matrix.mul_diagonal, mul_comm]
  unfold weightedCovolSq weightedGram
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_diagonal]
  rw [Int.natAbs_mul, Int.natAbs_mul]
  have hprod : (∏ i : Fin n, (w i : ℤ)).natAbs = ∏ i : Fin n, w i := by
    rw [← Nat.cast_prod, Int.natAbs_natCast]
  rw [hprod]; ring

/-! ## 4. 전역 최소 공체적 부분격자 `exists_global_min_sublattice` -/

/-- `Λ`가 `L`의 계수 `r` 부분격자이고 `b`를 `ℤ`-생성하는 조건. -/
def IsSublatticeContaining {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) (b : Fin n → ℤ)
    (r : ℕ) (A : Matrix (Fin r) (Fin n) ℤ) : Prop :=
  1 ≤ r ∧ r ≤ n ∧
  LinearIndependent ℚ (fun j : Fin r => fun i : Fin n => (A j i : ℚ)) ∧
  (∀ j : Fin r, A j ∈ L) ∧
  (∃ c : Fin r → ℤ, b = ∑ j : Fin r, c j • A j)

/-- **포화(Saturation) 정리**:
`A' : Matrix (Fin r') (Fin n) ℤ`가 `L`의 계수 `r'` 부분격자이고 `b ∈ L`가 `A'`의 **`ℚ`-행공간**에 속하면,
`L ∩ (ℚ-rowspan A')`의 기저 `A_sat : Matrix (Fin r') (Fin n) ℤ`가 존재하여:
1. `IsSublatticeContaining L b r' A_sat` (`b`가 `ℤ`-생성에 포함!),
2. `weightedCovolSq w A_sat ≤ weightedCovolSq w A'` (`A' = U * A_sat`, `|det U| ≥ 1`)! -/
theorem exists_saturated_sublattice {n r' : ℕ} {L : Submodule ℤ (Fin n → ℤ)}
    {b : Fin n → ℤ} (hbL : b ∈ L) {w : Fin n → ℕ}
    {A' : Matrix (Fin r') (Fin n) ℤ} (hr' : 1 ≤ r') (hr'n : r' ≤ n)
    (hind' : LinearIndependent ℚ (fun j : Fin r' => fun i : Fin n => (A' j i : ℚ)))
    (hmem' : ∀ j : Fin r', A' j ∈ L)
    (hb_q : ∃ c : Fin r' → ℚ, (fun i => (b i : ℚ)) = ∑ j : Fin r', c j • (fun i => (A' j i : ℚ))) :
    ∃ A_sat : Matrix (Fin r') (Fin n) ℤ,
      IsSublatticeContaining L b r' A_sat ∧
      weightedCovolSq w A_sat ≤ weightedCovolSq w A' := by
  let V : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (Set.range fun j : Fin r' => fun i => (A' j i : ℚ))
  let toQ : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℚ) :=
    { toFun := fun x i => (x i : ℚ)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }
  let M_sat : Submodule ℤ (Fin n → ℤ) :=
    { carrier := {x | x ∈ L ∧ toQ x ∈ V}
      zero_mem' := ⟨L.zero_mem, by rw [map_zero]; exact V.zero_mem⟩
      add_mem' := fun {x y} hx hy => ⟨L.add_mem hx.1 hy.1, by rw [map_add]; exact V.add_mem hx.2 hy.2⟩
      smul_mem' := fun c {x} hx => ⟨L.smul_mem c hx.1, by
        rw [map_smul]
        change (c : ℤ) • toQ x ∈ V
        have : (c : ℤ) • toQ x = (c : ℚ) • toQ x := by
          ext i; simp [zsmul_eq_mul]
        rw [this]; exact V.smul_mem (c : ℚ) hx.2⟩ }
  have hA'_in_M : ∀ j : Fin r', A' j ∈ M_sat := fun j =>
    ⟨hmem' j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hb_in_M : b ∈ M_sat := by
    refine ⟨hbL, ?_⟩
    rcases hb_q with ⟨c, hc⟩
    rw [show toQ b = fun i => (b i : ℚ) from rfl, hc]
    exact V.sum_mem fun j _ => V.smul_mem (c j) (Submodule.subset_span ⟨j, rfl⟩)
  -- `M_sat` is a submodule of `Fin n → ℤ`, hence free of rank `r'`:
  have hrank_M : Module.finrank ℤ M_sat = r' := by
    have hge : r' ≤ Module.finrank ℤ M_sat := by
      let f : (Fin r' → ℤ) →ₗ[ℤ] M_sat :=
        { toFun := fun c => ⟨∑ j : Fin r', c j • A' j,
            M_sat.sum_mem fun j _ => M_sat.smul_mem _ (hA'_in_M j)⟩
          map_add' := fun c d => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
          map_smul' := fun k c => Subtype.ext (by
            simp [Finset.smul_sum, mul_smul]) }
      have hf_inj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro c hc
        have hval : ∑ j : Fin r', c j • A' j = 0 := congrArg Subtype.val hc
        have hq : ∑ j : Fin r', (c j : ℚ) • (fun i => (A' j i : ℚ)) = 0 := by
          ext i
          have hi := congrFun hval i
          have : ((∑ j : Fin r', c j * A' j i : ℤ) : ℚ) = 0 := by
            simpa [Finset.sum_apply] using congrArg (Int.cast : ℤ → ℚ) hi
          simpa using this
        have hc0 := Fintype.linearIndependent_iff.mp hind' (fun j => (c j : ℚ)) hq
        ext j; exact Int.cast_eq_zero.mp (hc0 j)
      calc r' = Module.finrank ℤ (Fin r' → ℤ) := (Module.finrank_fin_fun ℤ).symm
        _ ≤ Module.finrank ℤ M_sat := LinearMap.finrank_le_finrank_of_injective hf_inj
    have hle : Module.finrank ℤ M_sat ≤ r' := by
      let bm := Module.Free.chooseBasis ℤ M_sat
      have hcard_eq : Module.finrank ℤ M_sat = Fintype.card (Module.Free.ChooseBasisIndex ℤ M_sat) :=
        Module.finrank_eq_card_chooseBasisIndex ℤ M_sat
      rw [hcard_eq]
      have hind_V : LinearIndependent ℚ (fun k : Module.Free.ChooseBasisIndex ℤ M_sat =>
          (⟨toQ (bm k : Fin n → ℤ), (bm k).2.2⟩ : V)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        let D : ℕ := ∏ k, (c k).den
        have hD_pos : 0 < D := Finset.prod_pos fun k _ => (c k).pos
        let cz : Module.Free.ChooseBasisIndex ℤ M_sat → ℤ := fun k => (c k).num * ((D / (c k).den : ℕ) : ℤ)
        have hcz_eq : ∀ k, (cz k : ℚ) = (D : ℚ) * c k := fun k => by
          dsimp only [cz]
          have hdvd : (c k).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
          have hmul : ((D / (c k).den : ℕ) : ℚ) * ((c k).den : ℚ) = (D : ℚ) := by
            exact_mod_cast Nat.div_mul_cancel hdvd
          have hrat : (c k) * ((c k).den : ℚ) = ((c k).num : ℚ) := Rat.mul_den_eq_num (c k)
          rw [Int.cast_mul, Int.cast_natCast, ← hrat]
          calc c k * ((c k).den : ℚ) * ((D / (c k).den : ℕ) : ℚ)
              = c k * (((D / (c k).den : ℕ) : ℚ) * ((c k).den : ℚ)) := by ring
            _ = (D : ℚ) * c k := by rw [hmul]; ring
        have hsum0 : ∑ k, cz k • bm k = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
          ext i
          have hi : ∑ k, c k * ((bm k : Fin n → ℤ) i : ℚ) = 0 := by
            have hval := congrArg (fun v : V => v.1 i) hc
            rw [Submodule.coe_sum, ZeroMemClass.coe_zero] at hval
            simpa [toQ, Finset.sum_apply] using hval
          have hiz : ((∑ k, cz k * (bm k : Fin n → ℤ) i : ℤ) : ℚ) = 0 := by
            push_cast; simp_rw [hcz_eq, mul_assoc, ← Finset.mul_sum]; rw [hi, mul_zero]
          simpa [Finset.sum_apply] using Int.cast_eq_zero.mp hiz
        have hcz0 := Fintype.linearIndependent_iff.mp bm.linearIndependent cz hsum0
        intro k
        have h1 : (D : ℚ) * c k = 0 := by rw [← hcz_eq k, hcz0 k, Int.cast_zero]
        exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
      have hdim_V : Module.finrank ℚ V = r' := by
        rw [finrank_span_eq_card hind', Fintype.card_fin]
      simpa [hdim_V] using hind_V.fintype_card_le_finrank
    exact le_antisymm hle hge
  let bs0 := Module.Free.chooseBasis ℤ M_sat
  have hcard_bs0 : Fintype.card (Module.Free.ChooseBasisIndex ℤ M_sat) = r' := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hrank_M]
  let bs : Module.Basis (Fin r') ℤ M_sat := bs0.reindex (Fintype.equivFinOfCardEq hcard_bs0)
  let A_sat : Matrix (Fin r') (Fin n) ℤ := Matrix.of fun j i => (bs j : Fin n → ℤ) i
  let U : Matrix (Fin r') (Fin r') ℤ := Matrix.of fun j l => bs.repr ⟨A' j, hA'_in_M j⟩ l
  have hUA : U * A_sat = A' := by
    ext j i
    have hsum := bs.sum_repr ⟨A' j, hA'_in_M j⟩
    have hval := congrArg Subtype.val hsum
    rw [Submodule.coe_sum] at hval
    simpa [U, A_sat, Matrix.mul_apply, Finset.sum_apply] using congrFun hval i
  have hU_det_ne : U.det ≠ 0 := by
    intro h0
    have h0_q : (U.map (Int.cast : ℤ → ℚ))ᵀ.det = 0 := by
      rw [Matrix.det_transpose, show (U.map (Int.cast : ℤ → ℚ)).det = (U.det : ℚ) from
        (RingHom.map_det (Int.castRingHom ℚ) U).symm, h0, Int.cast_zero]
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0_q
    have hlin : ∑ j : Fin r', v j • (fun i : Fin n => (A' j i : ℚ)) = 0 := by
      ext i
      have h1 : ∑ j : Fin r', v j * (A' j i : ℚ) =
          ∑ l : Fin r', (∑ j : Fin r', (U j l : ℚ) * v j) * (A_sat l i : ℚ) := by
        calc ∑ j : Fin r', v j * (A' j i : ℚ)
            = ∑ j : Fin r', v j * ∑ l : Fin r', (U j l : ℚ) * (A_sat l i : ℚ) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hij := congrFun (congrFun hUA j) i
              simp only [Matrix.mul_apply] at hij
              rw [← hij]; push_cast; rfl
          _ = ∑ j : Fin r', ∑ l : Fin r', ((U j l : ℚ) * v j) * (A_sat l i : ℚ) := by
              refine Finset.sum_congr rfl fun j _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
          _ = ∑ l : Fin r', ∑ j : Fin r', ((U j l : ℚ) * v j) * (A_sat l i : ℚ) := Finset.sum_comm
          _ = ∑ l : Fin r', (∑ j : Fin r', (U j l : ℚ) * v j) * (A_sat l i : ℚ) := by
              refine Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
      have hzero_l : ∀ l : Fin r', ∑ j : Fin r', (U j l : ℚ) * v j = 0 := fun l => by
        simpa [Matrix.mulVec, dotProduct] using congrFun hv0 l
      simpa [Finset.sum_apply, hzero_l] using h1
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hind' v hlin))
  have hind_sat : LinearIndependent ℚ (fun j : Fin r' => fun i : Fin n => (A_sat j i : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let D : ℕ := ∏ j : Fin r', (c j).den
    have hD_pos : 0 < D := Finset.prod_pos fun j _ => (c j).pos
    let cz : Fin r' → ℤ := fun j => (c j).num * ((D / (c j).den : ℕ) : ℤ)
    have hcz_eq : ∀ j, (cz j : ℚ) = (D : ℚ) * c j := fun j => by
      dsimp only [cz]
      have hdvd : (c j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hmul : ((D / (c j).den : ℕ) : ℚ) * ((c j).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hrat : (c j) * ((c j).den : ℚ) = ((c j).num : ℚ) := Rat.mul_den_eq_num (c j)
      rw [Int.cast_mul, Int.cast_natCast, ← hrat]
      calc c j * ((c j).den : ℚ) * ((D / (c j).den : ℕ) : ℚ)
          = c j * (((D / (c j).den : ℕ) : ℚ) * ((c j).den : ℚ)) := by ring
        _ = (D : ℚ) * c j := by rw [hmul]; ring
    have hsum_z : ∑ j : Fin r', cz j • bs j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      ext i
      have hi : ∑ j : Fin r', c j * (A_sat j i : ℚ) = 0 := by simpa using congrFun hc i
      have hiz : ((∑ j : Fin r', cz j * A_sat j i : ℤ) : ℚ) = 0 := by
        push_cast; simp_rw [hcz_eq, mul_assoc, ← Finset.mul_sum]; rw [hi, mul_zero]
      simpa [A_sat, Finset.sum_apply] using Int.cast_eq_zero.mp hiz
    have hcz0 := Fintype.linearIndependent_iff.mp bs.linearIndependent cz hsum_z
    intro j
    have h1 : (D : ℚ) * c j = 0 := by rw [← hcz_eq j, hcz0 j, Int.cast_zero]
    exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  have hb_span : ∃ c : Fin r' → ℤ, b = ∑ j : Fin r', c j • A_sat j := by
    refine ⟨fun j => bs.repr ⟨b, hb_in_M⟩ j, ?_⟩
    have hsum := bs.sum_repr ⟨b, hb_in_M⟩
    have hval := congrArg Subtype.val hsum
    rw [Submodule.coe_sum] at hval
    ext i
    have hi := congrFun hval.symm i
    simpa [A_sat, Finset.sum_apply, Submodule.coe_smul_of_tower] using hi
  have hcov_le : weightedCovolSq w A_sat ≤ weightedCovolSq w A' := by
    rw [← hUA, weightedCovolSq_mul_left]
    have h1 : 1 ≤ U.det.natAbs ^ 2 := by
      have : 1 ≤ U.det.natAbs := Int.natAbs_pos.mpr hU_det_ne
      nlinarith
    exact Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨A_sat, ⟨hr', hr'n, hind_sat, fun j => (bs j).2.1, hb_span⟩, hcov_le⟩

/-- **핵심 정리 38.1 (전역 최소 공체적 `p^k`-합동 부분격자 존재 정리)**:
`p` 소수, `n ≥ 1`, `∀ i, (q i).Coprime (p ^ k)`, `b ∈ ℒ_{p^k}` (`b ≠ 0`), `w ≥ 1`에 대해,
**전역 최소 공체적 부분격자** `(r_*, A_*, C_*)`가 존재하여:
1. `1 ≤ r_* ≤ n`, `IsSublatticeContaining (ℒ_{p^k}) b r_* A_*`,
2. `1 ≤ C_* = weightedCovolSq w A_* ≤ (p ^ k) ^ 2 * (∏ i, w i) ^ 2`,
3. **전역 최소성**: `A_*`의 `ℤ`-행공간 내부(더 나아가 `ℒ_{p^k}` 내부)의 임의의 계수 `1 ≤ r' ≤ n`
   독립 정수 행렬 `A'`가 `b ∈ ℚ-rowspan(A')`를 만족하면 반드시 `C_* ≤ weightedCovolSq w A'`! -/
theorem exists_global_min_sublattice {n p k : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    {q : Fin n → ℕ} (hcop : ∀ i, (q i).Coprime (p ^ k))
    {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    {b : Fin n → ℤ} (hb_mem : b ∈ congLattice p k q hcop) :
    ∃ (r_star : ℕ) (A_star : Matrix (Fin r_star) (Fin n) ℤ) (C_star : ℕ),
      IsSublatticeContaining (congLattice p k q hcop) b r_star A_star ∧
      weightedCovolSq w A_star = C_star ∧
      1 ≤ C_star ∧
      C_star ≤ (p ^ k) ^ 2 * (∏ i : Fin n, w i) ^ 2 ∧
      (∀ (r' : ℕ) (A' : Matrix (Fin r') (Fin n) ℤ),
        1 ≤ r' → r' ≤ n →
        LinearIndependent ℚ (fun j : Fin r' => fun i : Fin n => (A' j i : ℚ)) →
        (∀ j : Fin r', A' j ∈ congLattice p k q hcop) →
        (∃ c : Fin r' → ℚ, (fun i => (b i : ℚ)) = ∑ j : Fin r', c j • (fun i => (A' j i : ℚ))) →
        C_star ≤ weightedCovolSq w A') := by
  classical
  let L := congLattice p k q hcop
  have hcard := congLattice_quotient_card_le hp hcop
  haveI : Finite ((Fin n → ℤ) ⧸ L) := Nat.finite_of_card_ne_zero hcard.2.ne'
  obtain ⟨A0, hind0, hmem0, hspan0, hdet0⟩ := exists_basis_of_finite_index_sublattice L inferInstance
  let P : ℕ → Prop := fun C =>
    ∃ (r : ℕ) (A : Matrix (Fin r) (Fin n) ℤ),
      IsSublatticeContaining L b r A ∧ weightedCovolSq w A = C
  have hP0 : P (weightedCovolSq w A0) :=
    ⟨n, A0, ⟨hn, le_rfl, hind0, hmem0, hspan0 b hb_mem⟩, rfl⟩
  have hex : ∃ C, P C := ⟨weightedCovolSq w A0, hP0⟩
  let C_star : ℕ := Nat.find hex
  obtain ⟨r_star, A_star, hsub_star, hcov_star⟩ := Nat.find_spec hex
  have hC_ge1 : 1 ≤ C_star := by
    have h1 := (weightedGram_det_pos hw hsub_star.2.2.1).2.1
    omega
  have hC_le : C_star ≤ (p ^ k) ^ 2 * (∏ i : Fin n, w i) ^ 2 := by
    have h1 : C_star ≤ weightedCovolSq w A0 := Nat.find_min' hex hP0
    rw [weightedCovolSq_square, hdet0] at h1
    exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard.1 2))
  refine ⟨r_star, A_star, C_star, hsub_star, hcov_star, hC_ge1, hC_le, ?_⟩
  intro r' A' hr' hr'n hind' hmem' hb_q
  obtain ⟨A_sat, hsub_sat, hcov_le⟩ :=
    exists_saturated_sublattice hb_mem hr' hr'n hind' hmem' hb_q
  have hmin : C_star ≤ weightedCovolSq w A_sat :=
    Nat.find_min' hex ⟨r', A_sat, hsub_sat, rfl⟩
  exact le_trans hmin hcov_le

/-! ## 5. 감마 함수 상계 · Blichfeldt 다중도 원리 · 유클리드 공 격자점 하계 -/

/-- 초등 2-스텝 귀납법: 모든 `r : ℕ`에 대해 `Γ(r / 2 + 1) ≤ (r + 1) ^ (r / 2)`. -/
lemma gamma_half_add_one_le (r : ℕ) :
    Real.Gamma ((r : ℝ) / 2 + 1) ≤ ((r + 1 : ℕ) : ℝ) ^ ((r : ℝ) / 2) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 =>
      simp [Real.Gamma_one]
    | 1 =>
      have h1 : ((1 : ℕ) : ℝ) / 2 + 1 = (1 : ℝ) / 2 + 1 := by norm_num
      rw [h1, Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]
      have hsqrt_pi : Real.sqrt Real.pi ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]
        linarith [Real.pi_lt_four]
      have h2r : ((1 + 1 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt 2 := by
        rw [show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num, Nat.cast_one, Real.sqrt_eq_rpow]
      rw [h2r]
      have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith only [hsqrt_pi, h1le]
    | m + 2 =>
      have hm_lt : m < m + 2 := by omega
      have hrec := ih m hm_lt
      have harg : ((m + 2 : ℕ) : ℝ) / 2 + 1 = ((m : ℝ) / 2 + 1) + 1 := by push_cast; ring
      rw [harg, Real.Gamma_add_one (by positivity : (m : ℝ) / 2 + 1 ≠ 0)]
      have hpos_m : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hpos_m2 : (0 : ℝ) < ((m + 2 + 1 : ℕ) : ℝ) := by positivity
      have hmono : ((m + 1 : ℕ) : ℝ) ^ ((m : ℝ) / 2) ≤ ((m + 2 + 1 : ℕ) : ℝ) ^ ((m : ℝ) / 2) :=
        Real.rpow_le_rpow hpos_m.le (by exact_mod_cast (by omega : m + 1 ≤ m + 2 + 1)) (by positivity)
      have hfac : (m : ℝ) / 2 + 1 ≤ ((m + 2 + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hexp : ((m + 2 + 1 : ℕ) : ℝ) * ((m + 2 + 1 : ℕ) : ℝ) ^ ((m : ℝ) / 2) =
          ((m + 2 + 1 : ℕ) : ℝ) ^ (((m + 2 : ℕ) : ℝ) / 2) := by
        conv_lhs => arg 1; rw [← Real.rpow_one ((m + 2 + 1 : ℕ) : ℝ)]
        rw [← Real.rpow_add hpos_m2]
        congr 1; push_cast; ring
      calc ((m : ℝ) / 2 + 1) * Real.Gamma ((m : ℝ) / 2 + 1)
          ≤ ((m : ℝ) / 2 + 1) * ((m + 1 : ℕ) : ℝ) ^ ((m : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hrec (by positivity)
        _ ≤ ((m + 2 + 1 : ℕ) : ℝ) * ((m + 2 + 1 : ℕ) : ℝ) ^ ((m : ℝ) / 2) :=
            mul_le_mul hfac hmono (Real.rpow_nonneg hpos_m.le _) hpos_m2.le
        _ = ((m + 2 + 1 : ℕ) : ℝ) ^ (((m + 2 : ℕ) : ℝ) / 2) := hexp

/-- 반지름 `√(r + 1) * U`인 `r`-차원 유클리드 공의 부피는 `≥ U ^ r` (`r ≥ 1`)! -/
lemma euclidean_ball_volume_ge {r : ℕ} (hr : 1 ≤ r) {U : ℝ} (hU : 0 ≤ U) :
    ENNReal.ofReal (U ^ r) ≤
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) (Real.sqrt ((r + 1 : ℕ) : ℝ) * U)) := by
  haveI : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
  have hsqrt_nn : 0 ≤ Real.sqrt ((r + 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
  rw [← ENNReal.ofReal_pow (mul_nonneg hsqrt_nn hU), ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hsqrt_nn hU) r)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hgam_pos : 0 < Real.Gamma ((r : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hgam_le := gamma_half_add_one_le r
  have hpow_sqrt : (Real.sqrt ((r + 1 : ℕ) : ℝ)) ^ r = ((r + 1 : ℕ) : ℝ) ^ ((r : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; ring
  have hpi_ge1 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
    rw [Real.le_sqrt zero_le_one (by linarith [Real.pi_pos])]
    linarith [Real.pi_gt_three]
  have hpi_pow : (1 : ℝ) ≤ (Real.sqrt Real.pi) ^ r := one_le_pow₀ hpi_ge1
  rw [mul_pow, hpow_sqrt]
  have hfrac : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ ((r : ℝ) / 2) *
      ((Real.sqrt Real.pi) ^ r / Real.Gamma ((r : ℝ) / 2 + 1)) := by
    rw [mul_div_assoc', one_le_div hgam_pos]
    calc Real.Gamma ((r : ℝ) / 2 + 1)
        ≤ ((r + 1 : ℕ) : ℝ) ^ ((r : ℝ) / 2) := hgam_le
      _ = ((r + 1 : ℕ) : ℝ) ^ ((r : ℝ) / 2) * 1 := (mul_one _).symm
      _ ≤ ((r + 1 : ℕ) : ℝ) ^ ((r : ℝ) / 2) * (Real.sqrt Real.pi) ^ r :=
          mul_le_mul_of_nonneg_left hpi_pow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc U ^ r = U ^ r * 1 := (mul_one _).symm
    _ ≤ U ^ r * (((r + 1 : ℕ) : ℝ) ^ ((r : ℝ) / 2) *
        ((Real.sqrt Real.pi) ^ r / Real.Gamma ((r : ℝ) / 2 + 1))) :=
        mul_le_mul_of_nonneg_left hfrac (pow_nonneg hU r)
    _ = ((r + 1 : ℕ) : ℝ) ^ ((r : ℝ) / 2) * U ^ r *
        ((Real.sqrt Real.pi) ^ r / Real.Gamma ((r : ℝ) / 2 + 1)) := by ring

/-- **Blichfeldt 다중도 원리 (유한 격자점 개수 하계)**:
`L`이 `E`의 가산 가법 부분군, `F`가 기본영역, `s`가 가측 집합이고 `m * μ F < μ s`이면,
서로 다른 `m + 1`개의 격자점 `x_0, ..., x_m ∈ L`과 한 점 `y ∈ F`가 존재하여
모든 `j`에 대해 `y ∈ x_j + s`! -/
theorem blichfeldt_multiplicity {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} {L : Type*} [AddGroup L] [Countable L] [AddAction L E]
    [MeasurableConstVAdd L E] [VAddInvariantMeasure L E μ]
    {F s : Set E} (fund : IsAddFundamentalDomain L F μ)
    (hs : MeasurableSet s) {m : ℕ}
    (hvol : (m : ENNReal) * μ F < μ s) :
    ∃ T : Finset L, T.card = m + 1 ∧ ∃ y ∈ F, ∀ x ∈ T, y ∈ x +ᵥ s := by
  have htsum : μ s = ∑' x : L, μ ((x +ᵥ s) ∩ F) := fund.measure_eq_tsum s
  have hlint : ∑' x : L, μ ((x +ᵥ s) ∩ F) =
      ∫⁻ y, (∑' x : L, ((x +ᵥ s) ∩ F).indicator (fun _ => (1 : ENNReal)) y) ∂μ := by
    symm
    rw [lintegral_tsum (fun x => (aemeasurable_indicator_iff₀
      ((hs.const_vadd x).nullMeasurableSet.inter fund.nullMeasurableSet)).mpr aemeasurable_const)]
    refine tsum_congr fun x => ?_
    rw [lintegral_indicator_const₀ ((hs.const_vadd x).nullMeasurableSet.inter fund.nullMeasurableSet), one_mul]
  by_contra hnone
  have hle_ind : ∀ y : E,
      (∑' x : L, ((x +ᵥ s) ∩ F).indicator (fun _ => (1 : ENNReal)) y) ≤
        F.indicator (fun _ => (m : ENNReal)) y := fun y => by
    by_cases hyF : y ∈ F
    · rw [Set.indicator_of_mem hyF]
      have hcard_le : ∀ T : Finset L, (∀ x ∈ T, y ∈ x +ᵥ s) → T.card ≤ m := by
        intro T hT
        by_contra hgt
        push Not at hgt
        obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hgt
        exact hnone ⟨T', hT'card, y, hyF, fun x hx => hT x (hT'sub hx)⟩
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun T => ?_
      classical
      let T_hit := T.filter fun x => y ∈ x +ᵥ s
      calc ∑ x ∈ T, ((x +ᵥ s) ∩ F).indicator (fun _ => (1 : ENNReal)) y
          = ∑ x ∈ T_hit, ((x +ᵥ s) ∩ F).indicator (fun _ => (1 : ENNReal)) y := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs with hx
            · rfl
            · exact Set.indicator_of_notMem (s := (x +ᵥ s) ∩ F) (fun h => hx h.1) _
        _ = ∑ _x ∈ T_hit, (1 : ENNReal) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            exact Set.indicator_of_mem (s := (x +ᵥ s) ∩ F) ⟨(Finset.mem_filter.mp hx).2, hyF⟩ _
        _ = (T_hit.card : ENNReal) := by simp
        _ ≤ (m : ENNReal) := Nat.cast_le.mpr (hcard_le T_hit fun x hx => (Finset.mem_filter.mp hx).2)
    · rw [Set.indicator_of_notMem hyF]
      have hzero : ∀ x : L, ((x +ᵥ s) ∩ F).indicator (fun _ => (1 : ENNReal)) y = 0 := fun x =>
        Set.indicator_of_notMem (s := (x +ᵥ s) ∩ F) (fun h => hyF h.2) _
      simp [hzero]
  have hle_vol : μ s ≤ (m : ENNReal) * μ F := by
    calc μ s = ∫⁻ y, (∑' x : L, ((x +ᵥ s) ∩ F).indicator (fun _ => (1 : ENNReal)) y) ∂μ :=
          htsum.trans hlint
      _ ≤ ∫⁻ y, F.indicator (fun _ => (m : ENNReal)) y ∂μ := lintegral_mono hle_ind
      _ = (m : ENNReal) * μ F := by
          rw [lintegral_indicator_const₀ fund.nullMeasurableSet]
  exact not_lt_of_ge hle_vol hvol

/-- **핵심 정리 38.2 (가중 유클리드 공 격자점 하계 — `card_lattice_in_weighted_ball_ge`)**:
계수 `r ≥ 1`, `ℚ`-행 독립 정수 행렬 `A : Matrix (Fin r) (Fin n) ℤ`, 가중치 `w ≥ 1`, `U > 0`에 대해,
`A`의 `ℤ`-행공간에 속하는 유한집합 `S : Finset (Fin n → ℤ)`가 존재하여:
1. 모든 `λ ∈ S`는 `λ = ∑ j, c j • A j` (`∃ c : Fin r → ℤ`),
2. 모든 `λ ∈ S`는 가중 `ℓ₂` 노름 상계
   `∑ i, (w i : ℝ)^2 * (λ i : ℝ)^2 ≤ (2 * √(r + 1) * U)^2`,
   및 가중 `ℓ₁` 높이 상계
   `∑ i, (w i : ℝ) * |(λ i : ℝ)| ≤ 2 * √n * √(r + 1) * U`를 만족하고,
3. 격자점 개수 하계:
   `U ^ r / √(weightedCovolSq w A : ℝ) ≤ (S.card : ℝ)`! -/
theorem card_lattice_in_weighted_ball_ge {r n : ℕ} (hr : 1 ≤ r)
    {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    {A : Matrix (Fin r) (Fin n) ℤ}
    (hind : LinearIndependent ℚ (fun j : Fin r => fun i : Fin n => (A j i : ℚ)))
    {U : ℝ} (hU : 0 < U) :
    ∃ S : Finset (Fin n → ℤ),
      (∀ lam ∈ S, ∃ c : Fin r → ℤ, lam = ∑ j : Fin r, c j • A j) ∧
      (∀ lam ∈ S, ∑ i : Fin n, ((w i : ℝ) * (lam i : ℝ)) ^ 2 ≤
        (2 * Real.sqrt ((r + 1 : ℕ) : ℝ) * U) ^ 2) ∧
      (∀ lam ∈ S, ∑ i : Fin n, (w i : ℝ) * |(lam i : ℝ)| ≤
        2 * Real.sqrt (n : ℝ) * Real.sqrt ((r + 1 : ℕ) : ℝ) * U) ∧
      U ^ r / Real.sqrt (weightedCovolSq w A : ℝ) ≤ (S.card : ℝ) := by
  classical
  -- Step 1: Spectral square root `M : Matrix (Fin r) (Fin r) ℝ` with `Mᵀ * M = G_real` and `|det M| = √C`!
  let Aw : Matrix (Fin r) (Fin n) ℝ := weightedMatReal w A
  let G : Matrix (Fin r) (Fin r) ℝ := Aw * Awᵀ
  have hG_pd : G.PosDef := weightedGram_real_posDef hw (linearIndependent_real_of_rat hind)
  have hG_herm : G.IsHermitian := hG_pd.isHermitian
  have hC_eq := (weightedGram_det_pos hw hind).2.2
  have hC_ge1 := (weightedGram_det_pos hw hind).2.1
  have hG_det_pos : 0 < G.det := hG_pd.det_pos
  -- Eigenvector unitary matrix `Q := (hG_herm.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)`
  let Q : Matrix (Fin r) (Fin r) ℝ := (hG_herm.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  let ev : Fin r → ℝ := hG_herm.eigenvalues
  have hev_pos : ∀ j : Fin r, 0 < ev j := hG_pd.eigenvalues_pos
  let D_sqrt : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun j => Real.sqrt (ev j))
  let M : Matrix (Fin r) (Fin r) ℝ := D_sqrt * Qᵀ
  have hMTM : Mᵀ * M = G := by
    have hQ_star : Qᵀ = star Q := by ext a b; rfl
    have hspec : G = Q * Matrix.diagonal ev * star Q := by
      simpa [Q, ev, Unitary.conjStarAlgAut_apply] using hG_herm.spectral_theorem
    have hD_sq : D_sqrtᵀ * D_sqrt = Matrix.diagonal ev := by
      ext a b
      simp only [D_sqrt, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs with h
      · exact Real.mul_self_sqrt (hev_pos a).le
      · rfl
    calc Mᵀ * M = (D_sqrt * Qᵀ)ᵀ * (D_sqrt * Qᵀ) := rfl
      _ = Q * (D_sqrtᵀ * D_sqrt) * Qᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal ev * star Q := by rw [hD_sq, hQ_star]
      _ = G := hspec.symm
  have hM_det_sq : M.det ^ 2 = G.det := by
    have h1 := congrArg Matrix.det hMTM
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at h1
    exact h1
  have hM_det_abs : |M.det| = Real.sqrt (weightedCovolSq w A : ℝ) := by
    rw [hC_eq, ← hM_det_sq, Real.sqrt_sq_eq_abs]
  have hM_det_ne : M.det ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hM_det_sq; linarith only [hM_det_sq, hG_det_pos]
  -- Step 2: Build the `ℝ`-basis `bM : Basis (Fin r) ℝ (EuclideanSpace ℝ (Fin r))` from columns of `M`!
  -- Column `j` of `M` is `v_j = WithLp.toLp 2 (fun k => M k j)`.
  -- Then for `c : Fin r → ℝ`, `∑ j, c j • v_j = WithLp.toLp 2 (M *ᵥ c)`, whose squared Euclidean norm is
  -- `‖M *ᵥ c‖² = cᵀ Mᵀ M c = cᵀ G c = ∑ i, (w i * (∑ j, c j * A j i))²`!
  have hnorm_sq : ∀ c : Fin r → ℝ,
      ∑ k : Fin r, (M *ᵥ c) k ^ 2 =
        ∑ i : Fin n, ((w i : ℝ) * ∑ j : Fin r, c j * (A j i : ℝ)) ^ 2 := fun c => by
    have h1 : ∑ k : Fin r, (M *ᵥ c) k ^ 2 = c ⬝ᵥ (G *ᵥ c) := by
      rw [← hMTM]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq]
      calc ∑ k : Fin r, (∑ a : Fin r, M k a * c a) * ∑ b : Fin r, M k b * c b
          = ∑ k : Fin r, ∑ a : Fin r, ∑ b : Fin r, (M k a * c a) * (M k b * c b) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
        _ = ∑ a : Fin r, ∑ k : Fin r, ∑ b : Fin r, (M k a * c a) * (M k b * c b) := Finset.sum_comm
        _ = ∑ a : Fin r, ∑ b : Fin r, ∑ k : Fin r, (M k a * c a) * (M k b * c b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : Fin r, c a * ∑ b : Fin r, (∑ k : Fin r, M k a * M k b) * c b := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    simp only [G, Aw, weightedMatReal, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply]
    calc ∑ a : Fin r, c a * ∑ b : Fin r, (∑ i : Fin n, (w i : ℝ) * (A a i : ℝ) * ((w i : ℝ) * (A b i : ℝ))) * c b
        = ∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin n,
            ((w i : ℝ) * (c a * (A a i : ℝ))) * ((w i : ℝ) * (c b * (A b i : ℝ))) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ a : Fin r, ∑ i : Fin n, ∑ b : Fin r,
            ((w i : ℝ) * (c a * (A a i : ℝ))) * ((w i : ℝ) * (c b * (A b i : ℝ))) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ a : Fin r, ∑ b : Fin r,
            ((w i : ℝ) * (c a * (A a i : ℝ))) * ((w i : ℝ) * (c b * (A b i : ℝ))) :=
          Finset.sum_comm
      _ = ∑ i : Fin n, ((w i : ℝ) * ∑ j : Fin r, c j * (A j i : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          exact (Finset.mul_sum _ _ _).symm
  -- Basis of `EuclideanSpace ℝ (Fin r)` given by columns of `M`:
  let e_eucl : (Fin r → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    (EuclideanSpace.equiv (Fin r) ℝ).symm.toLinearEquiv
  have hM_cols_ind : LinearIndependent ℝ (fun j : Fin r => e_eucl (fun k => M k j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : M *ᵥ c = 0 := by
      have h1 : e_eucl (M *ᵥ c) = 0 := by
        have : ∑ j : Fin r, c j • e_eucl (fun k => M k j) = e_eucl (M *ᵥ c) := by
          simp_rw [← map_smul, ← map_sum]
          congr 1; ext k
          simp [Matrix.mulVec, dotProduct, mul_comm]
        rwa [← this]
      exact e_eucl.injective (h1.trans (map_zero e_eucl).symm)
    exact congrFun (Matrix.mulVec_injective_of_det_ne_zero hM_det_ne (h0.trans (Matrix.mulVec_zero M).symm))
  let bM : Module.Basis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) :=
    Module.Basis.mk hM_cols_ind (by
      rw [top_le_iff]
      exact Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hM_cols_ind, Fintype.card_fin, finrank_euclideanSpace_fin]))
  -- Volume of fundamental domain of `bM` in `EuclideanSpace ℝ (Fin r)`:
  have hfund := ZSpan.isAddFundamentalDomain bM (volume : Measure (EuclideanSpace ℝ (Fin r)))
  have hvol_F : volume (ZSpan.fundamentalDomain bM) = ENNReal.ofReal (Real.sqrt (weightedCovolSq w A : ℝ)) := by
    have hpres := PiLp.volume_preserving_toLp (Fin r)
    let bM_pi : Module.Basis (Fin r) ℝ (Fin r → ℝ) := bM.map e_eucl.symm
    have hpre : (WithLp.toLp 2) ⁻¹' (ZSpan.fundamentalDomain bM) = ZSpan.fundamentalDomain bM_pi := by
      ext x
      simp only [Set.mem_preimage, ZSpan.mem_fundamentalDomain, bM_pi, Module.Basis.map_repr]
      rfl
    have hvol_eq : volume (ZSpan.fundamentalDomain bM) = volume (ZSpan.fundamentalDomain bM_pi) := by
      rw [← hpre]
      exact (hpres.measure_preimage (ZSpan.fundamentalDomain_measurableSet bM).nullMeasurableSet).symm
    rw [hvol_eq, ZSpan.volume_fundamentalDomain]
    have hmat_eq : Matrix.of bM_pi = Mᵀ := by
      ext j k; simp [bM_pi, bM, e_eucl]
    rw [hmat_eq, Matrix.det_transpose, hM_det_abs]
  -- Step 3: Apply Blichfeldt multiplicity to `s = Metric.closedBall 0 (√(r + 1) * U)`!
  set R_half : ℝ := Real.sqrt ((r + 1 : ℕ) : ℝ) * U
  let s : Set (EuclideanSpace ℝ (Fin r)) := Metric.closedBall 0 R_half
  have hC_sqrt_pos : 0 < Real.sqrt (weightedCovolSq w A : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hC_ge1)
  let ratio : ℝ := U ^ r / Real.sqrt (weightedCovolSq w A : ℝ)
  have hratio_pos : 0 < ratio := div_pos (pow_pos hU r) hC_sqrt_pos
  by_cases hrat1 : ratio ≤ 1
  · refine ⟨{0}, ?_, ?_, ?_, ?_⟩
    · intro lam hlam
      rw [Finset.mem_singleton.mp hlam]
      exact ⟨0, by simp⟩
    · intro lam hlam
      rw [Finset.mem_singleton.mp hlam]
      simp; positivity
    · intro lam hlam
      rw [Finset.mem_singleton.mp hlam]
      simp; positivity
    · simpa [ratio] using hrat1
  · push Not at hrat1
    let m : ℕ := ⌈ratio⌉₊ - 1
    have hceil_ge2 : 2 ≤ ⌈ratio⌉₊ := by
      have h1 : 1 < ⌈ratio⌉₊ := by
        by_contra hle; push Not at hle
        have hle1 : ratio ≤ 1 := le_trans (Nat.le_ceil ratio) (by exact_mod_cast hle)
        linarith only [hrat1, hle1]
      omega
    have hm_lt : (m : ℝ) < ratio := by
      by_contra hge; push Not at hge
      have hle : ⌈ratio⌉₊ ≤ m := Nat.ceil_le.mpr hge
      omega
    have hrat_le : ratio ≤ (m + 1 : ℕ) := by
      have h1 : m + 1 = ⌈ratio⌉₊ := by dsimp only [m]; omega
      rw [h1]; exact Nat.le_ceil ratio
    have hvol_lt : (m : ENNReal) * volume (ZSpan.fundamentalDomain bM) < volume s := by
      have h1 : (m : ENNReal) * ENNReal.ofReal (Real.sqrt (weightedCovolSq w A : ℝ)) <
          ENNReal.ofReal (U ^ r) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        refine ENNReal.ofReal_lt_ofReal_iff (pow_pos hU r) |>.mpr ?_
        exact (lt_div_iff₀ hC_sqrt_pos).mp hm_lt
      rw [hvol_F]
      exact lt_of_lt_of_le h1 (euclidean_ball_volume_ge hr hU.le)
    haveI : VAddInvariantMeasure (Submodule.span ℤ (Set.range bM))
        (EuclideanSpace ℝ (Fin r)) volume :=
      ⟨fun g s _ => measure_preimage_add volume (g : EuclideanSpace ℝ (Fin r)) s⟩
    obtain ⟨T, hTcard, y, _, hTy⟩ :=
      blichfeldt_multiplicity hfund Metric.isClosed_closedBall.measurableSet hvol_lt
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hTne
    -- Extract integer coordinate vectors `c x : Fin r → ℤ` for each `x ∈ T` via `bM.repr`!
    -- For every `x ∈ L_bM = span_ℤ(range bM)`, `x = ∑ j, (c x j : ℝ) • bM j`!
    have hex_coord : ∀ x : Submodule.span ℤ (Set.range bM),
        ∃ c : Fin r → ℤ, (x : EuclideanSpace ℝ (Fin r)) = ∑ j : Fin r, (c j : ℝ) • bM j := fun x => by
      have hx := x.2
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      rcases hx with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [← hc]
      refine Finset.sum_congr rfl fun j _ => (Int.cast_smul_eq_zsmul ℝ (c j) (bM j)).symm
    choose c_fn hc_fn using hex_coord
    let toVec : Submodule.span ℤ (Set.range bM) → (Fin n → ℤ) :=
      fun x => ∑ j : Fin r, (c_fn x j - c_fn x₀ j) • A j
    have htoVec_inj : Function.Injective toVec := by
      intro x₁ x₂ h12
      -- `toVec x₁ = toVec x₂` ⇒ `∑ j, (c_fn x₁ j - c_fn x₂ j) • A j = 0` ⇒ `c_fn x₁ = c_fn x₂` ⇒ `x₁ = x₂`!
      have hdiff : ∑ j : Fin r, ((c_fn x₁ j - c_fn x₂ j : ℤ) : ℚ) • (fun i => (A j i : ℚ)) = 0 := by
        ext i
        have hi := congrFun h12 i
        have hi' : ∑ j : Fin r, (c_fn x₁ j - c_fn x₂ j) * A j i = 0 := by
          have hsub : (∑ j : Fin r, (c_fn x₁ j - c_fn x₀ j) * A j i) -
              (∑ j : Fin r, (c_fn x₂ j - c_fn x₀ j) * A j i) = 0 := by
            simpa [toVec, Finset.sum_apply, sub_eq_zero] using hi
          rw [← Finset.sum_sub_distrib] at hsub
          simpa [sub_mul, sub_sub_sub_cancel_right] using hsub
        have : ((∑ j : Fin r, (c_fn x₁ j - c_fn x₂ j) * A j i : ℤ) : ℚ) = 0 := by
          rw [hi', Int.cast_zero]
        simpa using this
      have hc0 := Fintype.linearIndependent_iff.mp hind _ hdiff
      have hceq : c_fn x₁ = c_fn x₂ := funext fun j => by
        have := Int.cast_eq_zero.mp (hc0 j); omega
      apply Subtype.ext
      rw [hc_fn x₁, hc_fn x₂, hceq]
    let S : Finset (Fin n → ℤ) := T.image toVec
    refine ⟨S, ?_, ?_, ?_, ?_⟩
    · intro lam hlam
      rcases Finset.mem_image.mp hlam with ⟨x, _, rfl⟩
      exact ⟨fun j => c_fn x j - c_fn x₀ j, rfl⟩
    · intro lam hlam
      rcases Finset.mem_image.mp hlam with ⟨x, hxT, rfl⟩
      -- Since `y ∈ x + s` and `y ∈ x₀ + s`, `‖x - x₀‖ ≤ 2 * R_half`!
      have h1 : y - (x : EuclideanSpace ℝ (Fin r)) ∈ s := by
        rcases hTy x hxT with ⟨v, hv, hvy⟩
        change (x : EuclideanSpace ℝ (Fin r)) + v = y at hvy
        have : y - (x : EuclideanSpace ℝ (Fin r)) = v := by rw [← hvy]; abel
        rwa [this]
      have h2 : y - (x₀ : EuclideanSpace ℝ (Fin r)) ∈ s := by
        rcases hTy x₀ hx₀ with ⟨v, hv, hvy⟩
        change (x₀ : EuclideanSpace ℝ (Fin r)) + v = y at hvy
        have : y - (x₀ : EuclideanSpace ℝ (Fin r)) = v := by rw [← hvy]; abel
        rwa [this]
      have hn1 : ‖y - (x : EuclideanSpace ℝ (Fin r))‖ ≤ R_half := by
        simpa [s, Metric.mem_closedBall, dist_zero_right] using h1
      have hn2 : ‖y - (x₀ : EuclideanSpace ℝ (Fin r))‖ ≤ R_half := by
        simpa [s, Metric.mem_closedBall, dist_zero_right] using h2
      have hnorm_diff : ‖(x : EuclideanSpace ℝ (Fin r)) - (x₀ : EuclideanSpace ℝ (Fin r))‖ ≤ 2 * R_half := by
        have htri : (x : EuclideanSpace ℝ (Fin r)) - (x₀ : EuclideanSpace ℝ (Fin r)) =
            (y - (x₀ : EuclideanSpace ℝ (Fin r))) - (y - (x : EuclideanSpace ℝ (Fin r))) := by abel
        rw [htri]
        exact le_trans (norm_sub_le _ _) (by linarith only [hn1, hn2])
      -- Relate `‖x - x₀‖²` to `∑ i, (w i * (toVec x i))²` via `hnorm_sq`!
      let c_r : Fin r → ℝ := fun j => ((c_fn x j - c_fn x₀ j : ℤ) : ℝ)
      have hdiff_eq : (x : EuclideanSpace ℝ (Fin r)) - (x₀ : EuclideanSpace ℝ (Fin r)) =
          e_eucl (M *ᵥ c_r) := by
        rw [hc_fn x, hc_fn x₀, ← Finset.sum_sub_distrib]
        calc ∑ j : Fin r, ((c_fn x j : ℝ) • bM j - (c_fn x₀ j : ℝ) • bM j)
            = ∑ j : Fin r, c_r j • e_eucl (fun k => M k j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← sub_smul]; congr 1
              · simp [c_r]
              · simp [bM]
          _ = e_eucl (M *ᵥ c_r) := by
              simp_rw [← map_smul, ← map_sum]
              congr 1; ext k; simp [Matrix.mulVec, dotProduct, mul_comm]
      have hsq_eq : ∑ i : Fin n, ((w i : ℝ) * ((toVec x i : ℤ) : ℝ)) ^ 2 =
          ‖(x : EuclideanSpace ℝ (Fin r)) - (x₀ : EuclideanSpace ℝ (Fin r))‖ ^ 2 := by
        rw [hdiff_eq, EuclideanSpace.norm_sq_eq]
        have hLHS : ∑ i : Fin n, ((w i : ℝ) * ((toVec x i : ℤ) : ℝ)) ^ 2 =
            ∑ i : Fin n, ((w i : ℝ) * ∑ j : Fin r, c_r j * (A j i : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 2; simp [toVec, c_r, Finset.sum_apply]
        rw [hLHS, ← hnorm_sq c_r]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [e_eucl, Real.norm_eq_abs, sq_abs]
      rw [hsq_eq]
      have h2R_eq : 2 * R_half = 2 * Real.sqrt ((r + 1 : ℕ) : ℝ) * U := by
        dsimp only [R_half]; ring
      rw [← h2R_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_diff 2
    · intro lam hlam
      -- Cauchy-Schwarz: `(∑_i |w_i λ_i|)^2 ≤ n * ∑_i (w_i λ_i)^2`!
      rcases Finset.mem_image.mp hlam with ⟨x, hxT, rfl⟩
      have h2_bd : ∑ i : Fin n, ((w i : ℝ) * ((toVec x i : ℤ) : ℝ)) ^ 2 ≤
          (2 * Real.sqrt ((r + 1 : ℕ) : ℝ) * U) ^ 2 := by
        have h1 : y - (x : EuclideanSpace ℝ (Fin r)) ∈ s := by
          rcases hTy x hxT with ⟨v, hv, hvy⟩
          change (x : EuclideanSpace ℝ (Fin r)) + v = y at hvy
          rwa [show y - (x : EuclideanSpace ℝ (Fin r)) = v by rw [← hvy]; abel]
        have h2 : y - (x₀ : EuclideanSpace ℝ (Fin r)) ∈ s := by
          rcases hTy x₀ hx₀ with ⟨v, hv, hvy⟩
          change (x₀ : EuclideanSpace ℝ (Fin r)) + v = y at hvy
          rwa [show y - (x₀ : EuclideanSpace ℝ (Fin r)) = v by rw [← hvy]; abel]
        have hn1 : ‖y - (x : EuclideanSpace ℝ (Fin r))‖ ≤ R_half := by simpa [s, Metric.mem_closedBall, dist_zero_right] using h1
        have hn2 : ‖y - (x₀ : EuclideanSpace ℝ (Fin r))‖ ≤ R_half := by simpa [s, Metric.mem_closedBall, dist_zero_right] using h2
        have hnorm_diff : ‖(x : EuclideanSpace ℝ (Fin r)) - (x₀ : EuclideanSpace ℝ (Fin r))‖ ≤ 2 * R_half := by
          have htri : (x : EuclideanSpace ℝ (Fin r)) - (x₀ : EuclideanSpace ℝ (Fin r)) =
              (y - (x₀ : EuclideanSpace ℝ (Fin r))) - (y - (x : EuclideanSpace ℝ (Fin r))) := by abel
          rw [htri]; exact le_trans (norm_sub_le _ _) (by linarith only [hn1, hn2])
        let c_r : Fin r → ℝ := fun j => ((c_fn x j - c_fn x₀ j : ℤ) : ℝ)
        have hdiff_eq : (x : EuclideanSpace ℝ (Fin r)) - (x₀ : EuclideanSpace ℝ (Fin r)) = e_eucl (M *ᵥ c_r) := by
          rw [hc_fn x, hc_fn x₀, ← Finset.sum_sub_distrib]
          calc ∑ j : Fin r, ((c_fn x j : ℝ) • bM j - (c_fn x₀ j : ℝ) • bM j)
              = ∑ j : Fin r, c_r j • e_eucl (fun k => M k j) := by
                refine Finset.sum_congr rfl fun j _ => by rw [← sub_smul]; congr 1 <;> simp [c_r, bM]
            _ = e_eucl (M *ᵥ c_r) := by
                simp_rw [← map_smul, ← map_sum]
                congr 1; ext k; simp [Matrix.mulVec, dotProduct, mul_comm]
        have hsq_eq : ∑ i : Fin n, ((w i : ℝ) * ((toVec x i : ℤ) : ℝ)) ^ 2 =
            ‖(x : EuclideanSpace ℝ (Fin r)) - (x₀ : EuclideanSpace ℝ (Fin r))‖ ^ 2 := by
          rw [hdiff_eq, EuclideanSpace.norm_sq_eq]
          have hLHS : ∑ i : Fin n, ((w i : ℝ) * ((toVec x i : ℤ) : ℝ)) ^ 2 =
              ∑ i : Fin n, ((w i : ℝ) * ∑ j : Fin r, c_r j * (A j i : ℝ)) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => by congr 2; simp [toVec, c_r, Finset.sum_apply]
          rw [hLHS, ← hnorm_sq c_r]
          refine Finset.sum_congr rfl fun k _ => by simp [e_eucl, Real.norm_eq_abs, sq_abs]
        rw [hsq_eq]
        have h2R_eq : 2 * R_half = 2 * Real.sqrt ((r + 1 : ℕ) : ℝ) * U := by dsimp only [R_half]; ring
        rw [← h2R_eq]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm_diff 2
      have hcs : (∑ i : Fin n, (w i : ℝ) * |((toVec x i : ℤ) : ℝ)|) ^ 2 ≤
          (n : ℝ) * ∑ i : Fin n, ((w i : ℝ) * ((toVec x i : ℤ) : ℝ)) ^ 2 := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun _ => (1 : ℝ)) (fun i => (w i : ℝ) * |((toVec x i : ℤ) : ℝ)|)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at h1
        refine le_trans h1 (le_of_eq ?_)
        congr 1; refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, sq_abs, mul_pow]
      have hsq_le : (∑ i : Fin n, (w i : ℝ) * |((toVec x i : ℤ) : ℝ)|) ^ 2 ≤
          (2 * Real.sqrt (n : ℝ) * Real.sqrt ((r + 1 : ℕ) : ℝ) * U) ^ 2 := by
        calc (∑ i : Fin n, (w i : ℝ) * |((toVec x i : ℤ) : ℝ)|) ^ 2
            ≤ (n : ℝ) * ∑ i : Fin n, ((w i : ℝ) * ((toVec x i : ℤ) : ℝ)) ^ 2 := hcs
          _ ≤ (n : ℝ) * (2 * Real.sqrt ((r + 1 : ℕ) : ℝ) * U) ^ 2 :=
              mul_le_mul_of_nonneg_left h2_bd (Nat.cast_nonneg n)
          _ = (2 * Real.sqrt (n : ℝ) * Real.sqrt ((r + 1 : ℕ) : ℝ) * U) ^ 2 := by
              simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      exact le_of_sq_le_sq hsq_le (by positivity)
    · have hScard : S.card = m + 1 := by
        rw [Finset.card_image_of_injective T htoVec_inj, hTcard]
      rw [hScard]; exact hrat_le

/-! ## 6. 계수 1 기저 사례 (`r_* = 1`): LTE 직접 상계 -/

/-- 계수 1 부분격자 `A : Matrix (Fin 1) (Fin n) ℤ`가 `A 0 ∈ ℒ_{p^k}` (`k ≥ 1`)이고 `b = g • A 0`를
생성할 때, `q_0, ..., q_{n-1}` 서로 다른 소수와 `p ∤ ∏ q_i`에 대해 LTE만으로
`multiplicity p (|∏ q^{u} - ∏ q^{v}|) ≤ (2 * √n * √C + log B) / log p`! -/
theorem rank_one_padic_val_bound {n p k B : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hB : 2 ≤ B)
    {q : Fin n → ℕ} (hq_inj : Function.Injective q) (hq_prime : ∀ i, (q i).Prime)
    (hq_ndvd : ∀ i, ¬ p ∣ q i)
    (hcop_pk : ∀ i, (q i).Coprime (p ^ k))
    {u v : Fin n → ℕ} (hu : ∀ i, u i ≤ B) (hv : ∀ i, v i ≤ B)
    (hdisj : ∀ i, u i = 0 ∨ v i = 0)
    (hne : ∏ i : Fin n, q i ^ (u i) ≠ ∏ i : Fin n, q i ^ (v i))
    {A : Matrix (Fin 1) (Fin n) ℤ} {g : ℤ}
    (hA0_mem : A 0 ∈ congLattice p k q hcop_pk)
    (hb_eq : (fun i => (u i : ℤ) - (v i : ℤ)) = g • A 0) :
    let w := intWeight q
    (multiplicity p (Int.natAbs (∏ i : Fin n, (q i : ℤ) ^ (u i) -
        ∏ i : Fin n, (q i : ℤ) ^ (v i))) : ℝ) ≤
      (2 * Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A : ℝ) + Real.log (B : ℝ)) /
        Real.log (p : ℝ) := by
  intro w
  set X : ℕ := ∏ i : Fin n, q i ^ (u i)
  set Y : ℕ := ∏ i : Fin n, q i ^ (v i)
  have hg_ne : g ≠ 0 := by
    intro h0
    apply hne
    have : ∀ i, u i = v i := fun i => by
      have hi := congrFun hb_eq i
      simp [h0] at hi; omega
    exact Finset.prod_congr rfl fun i _ => by rw [this i]
  let sgn : ℤ := if 0 < g then 1 else -1
  let a : Fin n → ℤ := fun i => sgn * A 0 i
  let g' : ℕ := g.natAbs
  have hg'_pos : 1 ≤ g' := Int.natAbs_pos.mpr hg_ne
  have ha_mem : a ∈ congLattice p k q hcop_pk := by
    show sgn • A 0 ∈ congLattice p k q hcop_pk
    exact (congLattice p k q hcop_pk).smul_mem sgn hA0_mem
  have hb_eq' : ∀ i : Fin n, (u i : ℤ) - (v i : ℤ) = (g' : ℤ) * a i := fun i => by
    have hi := congrFun hb_eq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    dsimp only [a, g', sgn]
    split_ifs with hpos
    · rw [one_mul, Int.natAbs_of_nonneg hpos.le]; exact hi
    · have hle : g ≤ 0 := not_lt.mp hpos
      rw [Int.ofNat_natAbs_of_nonpos hle]; linarith
  have hu_fac : ∀ i, u i = g' * (a i).toNat := fun i => by
    have h1 := hb_eq' i
    rcases hdisj i with hu0 | hv0
    · have hneg : (g' : ℤ) * a i ≤ 0 := by omega
      have ha_le0 : a i ≤ 0 := by nlinarith
      have hto0 : (a i).toNat = 0 := by omega
      rw [hu0, hto0, mul_zero]
    · have hpos : 0 ≤ (g' : ℤ) * a i := by omega
      have ha_ge0 : 0 ≤ a i := by nlinarith
      have hto : ((a i).toNat : ℤ) = a i := Int.toNat_of_nonneg ha_ge0
      have hcast : ((u i : ℕ) : ℤ) = ((g' * (a i).toNat : ℕ) : ℤ) := by
        rw [Nat.cast_mul, hto]; omega
      exact_mod_cast hcast
  have hv_fac : ∀ i, v i = g' * (-a i).toNat := fun i => by
    have h1 := hb_eq' i
    rcases hdisj i with hu0 | hv0
    · have hneg : (g' : ℤ) * a i ≤ 0 := by omega
      have ha_le0 : a i ≤ 0 := by nlinarith
      have hto : ((-a i).toNat : ℤ) = -a i := Int.toNat_of_nonneg (by omega)
      have hcast : ((v i : ℕ) : ℤ) = ((g' * (-a i).toNat : ℕ) : ℤ) := by
        rw [Nat.cast_mul, hto]; nlinarith
      exact_mod_cast hcast
    · have hpos : 0 ≤ (g' : ℤ) * a i := by omega
      have ha_ge0 : 0 ≤ a i := by nlinarith
      have hto0 : (-a i).toNat = 0 := by omega
      rw [hv0, hto0, mul_zero]
  set X₀ : ℕ := ∏ i : Fin n, q i ^ (a i).toNat
  set Y₀ : ℕ := ∏ i : Fin n, q i ^ (-a i).toNat
  have hX_pow : X = X₀ ^ g' := by
    dsimp only [X, X₀]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm, hu_fac i]
  have hY_pow : Y = Y₀ ^ g' := by
    dsimp only [Y, Y₀]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm, hv_fac i]
  have hX₀_ne_Y₀ : X₀ ≠ Y₀ := by
    intro heq; apply hne; rw [hX_pow, hY_pow, heq]
  have hX₀_pos : 0 < X₀ := Finset.prod_pos fun i _ => pow_pos (hq_prime i).pos _
  have hY₀_pos : 0 < Y₀ := Finset.prod_pos fun i _ => pow_pos (hq_prime i).pos _
  have hp_dvd_XY₀ : (p : ℤ) ∣ ((X₀ : ℤ) - (Y₀ : ℤ)) := by
    have hpk := pow_sub_pow_dvd_of_mem_congLattice ha_mem
    have h1 : (p : ℤ) ∣ (p : ℤ) ^ k := dvd_pow_self (p : ℤ) (by omega)
    have h2 := dvd_trans h1 hpk
    simpa [X₀, Y₀] using h2
  have hdiff_eq : Int.natAbs (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) =
      Int.natAbs ((X : ℤ) - (Y : ℤ)) := by
    congr 1; simp [X, Y]
  rw [hdiff_eq]
  have hsub_eq : Int.natAbs ((X : ℤ) - (Y : ℤ)) = if Y ≤ X then X - Y else Y - X := by
    split_ifs with h <;> omega
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hg'_le_B : g' ≤ B := by
    have ha_ne : ∃ i : Fin n, a i ≠ 0 := by
      by_contra hall; push Not at hall
      apply hX₀_ne_Y₀; dsimp only [X₀, Y₀]
      exact Finset.prod_congr rfl fun i _ => by simp [hall i]
    rcases ha_ne with ⟨i₀, hi₀⟩
    have h1 : 1 ≤ (a i₀).natAbs := Int.natAbs_pos.mpr hi₀
    have h2 : g' * (a i₀).natAbs ≤ B := by
      rcases hdisj i₀ with hu0 | hv0
      · have hneg : (g' : ℤ) * a i₀ ≤ 0 := by have := hb_eq' i₀; omega
        have ha_le0 : a i₀ ≤ 0 := by nlinarith
        have hnat : (a i₀).natAbs = (-a i₀).toNat := by omega
        rw [hnat, ← hv_fac i₀]; exact hv i₀
      · have hpos : 0 ≤ (g' : ℤ) * a i₀ := by have := hb_eq' i₀; omega
        have ha_ge0 : 0 ≤ a i₀ := by nlinarith
        have hnat : (a i₀).natAbs = (a i₀).toNat := by omega
        rw [hnat, ← hu_fac i₀]; exact hu i₀
    exact le_trans (Nat.le_mul_of_pos_right g' h1) h2
  have hmax_log : Real.log (max X₀ Y₀ : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A : ℝ) := by
    have hprod_le : (max X₀ Y₀ : ℝ) ≤ Real.exp (∑ i : Fin n, (w i : ℝ) * |(A 0 i : ℝ)|) := by
      have hX₀_le : (X₀ : ℝ) ≤ Real.exp (∑ i : Fin n, (w i : ℝ) * |(A 0 i : ℝ)|) := by
        rw [show (X₀ : ℝ) = ∏ i : Fin n, (q i : ℝ) ^ (a i).toNat by simp [X₀]]
        rw [Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (Nat.cast_nonneg (q i)) _) (fun i _ => ?_)
        have hq_pos : (0 : ℝ) < (q i : ℝ) := by exact_mod_cast (hq_prime i).pos
        rw [← Real.exp_log (pow_pos hq_pos _), Real.log_pow]
        refine Real.exp_le_exp.mpr ?_
        have hwi := two_mul_log_lt_intWeight q i
        have ha_le : ((a i).toNat : ℝ) ≤ |(A 0 i : ℝ)| := by
          have : ((a i).toNat : ℤ) ≤ |A 0 i| := by
            dsimp only [a, sgn]
            rcases le_total 0 (A 0 i) with h | h <;> split_ifs <;>
              simp [abs_of_nonneg, abs_of_nonpos, h] <;> omega
          exact_mod_cast this
        have hlog_nn : 0 ≤ Real.log (q i : ℝ) := Real.log_nonneg (by exact_mod_cast (hq_prime i).one_le)
        nlinarith only [hwi, ha_le, hlog_nn]
      have hY₀_le : (Y₀ : ℝ) ≤ Real.exp (∑ i : Fin n, (w i : ℝ) * |(A 0 i : ℝ)|) := by
        rw [show (Y₀ : ℝ) = ∏ i : Fin n, (q i : ℝ) ^ (-a i).toNat by simp [Y₀]]
        rw [Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (Nat.cast_nonneg (q i)) _) (fun i _ => ?_)
        have hq_pos : (0 : ℝ) < (q i : ℝ) := by exact_mod_cast (hq_prime i).pos
        rw [← Real.exp_log (pow_pos hq_pos _), Real.log_pow]
        refine Real.exp_le_exp.mpr ?_
        have hwi := two_mul_log_lt_intWeight q i
        have ha_le : ((-a i).toNat : ℝ) ≤ |(A 0 i : ℝ)| := by
          have : ((-a i).toNat : ℤ) ≤ |A 0 i| := by
            dsimp only [a, sgn]
            rcases le_total 0 (A 0 i) with h | h <;> split_ifs <;>
              simp [abs_of_nonneg, abs_of_nonpos, h] <;> omega
          exact_mod_cast this
        have hlog_nn : 0 ≤ Real.log (q i : ℝ) := Real.log_nonneg (by exact_mod_cast (hq_prime i).one_le)
        nlinarith only [hwi, ha_le, hlog_nn]
      exact max_le hX₀_le hY₀_le
    have hlog1 : Real.log (max X₀ Y₀ : ℝ) ≤ ∑ i : Fin n, (w i : ℝ) * |(A 0 i : ℝ)| := by
      have hmax_pos : (0 : ℝ) < max (X₀ : ℝ) (Y₀ : ℝ) := lt_of_lt_of_le (by exact_mod_cast hX₀_pos) (le_max_left _ _)
      have h1 := Real.log_le_log hmax_pos hprod_le
      rwa [Real.log_exp] at h1
    have hcov_eq : (weightedCovolSq w A : ℝ) = ∑ i : Fin n, ((w i : ℝ) * (A 0 i : ℝ)) ^ 2 := by
      have hdet : (weightedGram w A).det = ∑ i : Fin n, ((w i : ℤ) * A 0 i) ^ 2 := by
        simp only [weightedGram, weightedMat, Matrix.det_fin_one, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.of_apply, sq]
      have hnn : 0 ≤ (weightedGram w A).det := by
        rw [hdet]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
      have hnat : ((weightedCovolSq w A : ℕ) : ℤ) = (weightedGram w A).det :=
        Int.natAbs_of_nonneg hnn
      have hreal : (weightedCovolSq w A : ℝ) = ((weightedGram w A).det : ℝ) := by exact_mod_cast hnat
      rw [hreal, hdet]; push_cast; rfl
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun i => (w i : ℝ) * |(A 0 i : ℝ)|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hcs2 : (∑ i : Fin n, (w i : ℝ) * |(A 0 i : ℝ)|) ^ 2 ≤
        (Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg _), hcov_eq]
      refine le_trans hcs (le_of_eq ?_)
      congr 1; refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, sq_abs, mul_pow]
    exact le_trans hlog1 (le_of_sq_le_sq hcs2 (by positivity))
  -- Exact LTE bound when `p ∣ P - Q` and `¬ p ∣ P`: `p ^ multiplicity p (P^g' - Q^g') ≤ P^2 * B`!
  have hord_le : ∀ (P Q : ℕ), Q < P → p ∣ (P - Q) → ¬ p ∣ P →
      (multiplicity p (P ^ g' - Q ^ g') : ℝ) ≤
        (2 * Real.log (P : ℝ) + Real.log (B : ℝ)) / Real.log (p : ℝ) := fun P Q hQP hpPQ hpP => by
    have hD_pos : 0 < P ^ g' - Q ^ g' := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hQP (by omega))
    have hpow_le : p ^ multiplicity p (P ^ g' - Q ^ g') ≤ P ^ 2 * B := by
      rcases hp.eq_two_or_odd' with rfl | hodd
      · have hdvd2 : P ^ g' - Q ^ g' ∣ P ^ (2 * g') - Q ^ (2 * g') := by
          have hrew : P ^ (2 * g') - Q ^ (2 * g') = (P ^ g') ^ 2 - (Q ^ g') ^ 2 := by
            rw [mul_comm, pow_mul, pow_mul]
          rw [hrew]; exact Nat.sub_dvd_pow_sub_pow (P ^ g') (Q ^ g') 2
        have hD2_pos : 0 < P ^ (2 * g') - Q ^ (2 * g') :=
          Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hQP (by omega))
        have hfac_le : (P ^ g' - Q ^ g').factorization 2 ≤ (P ^ (2 * g') - Q ^ (2 * g')).factorization 2 :=
          (Nat.factorization_le_iff_dvd hD_pos.ne' hD2_pos.ne').mpr hdvd2 2
        have hlte := Nat.multiplicity_pow_two_sub_pow hQP hpPQ hpP (by omega : 2 * g' ≠ 0) (even_two_mul g')
        have hmul_2g : multiplicity 2 (2 * g') = multiplicity 2 g' + 1 := by
          rw [Nat.multiplicity_eq_factorization Nat.prime_two, Nat.multiplicity_eq_factorization Nat.prime_two,
              Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
              Nat.Prime.factorization_self Nat.prime_two, add_comm]
        have hmul_sq : multiplicity 2 (P ^ 2 - Q ^ 2) = multiplicity 2 (P + Q) + multiplicity 2 (P - Q) := by
          rw [Nat.sq_sub_sq, Nat.multiplicity_eq_factorization Nat.prime_two,
              Nat.multiplicity_eq_factorization Nat.prime_two, Nat.multiplicity_eq_factorization Nat.prime_two,
              Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
        have hmult_le : multiplicity 2 (P ^ g' - Q ^ g') ≤ multiplicity 2 (P ^ 2 - Q ^ 2) + multiplicity 2 g' := by
          rw [Nat.multiplicity_eq_factorization Nat.prime_two]
          have h1 : (P ^ (2 * g') - Q ^ (2 * g')).factorization 2 =
              multiplicity 2 (P ^ 2 - Q ^ 2) + multiplicity 2 g' := by
            rw [← Nat.multiplicity_eq_factorization Nat.prime_two]; omega
          omega
        have hsq_pos : 0 < P ^ 2 - Q ^ 2 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hQP (by norm_num))
        calc 2 ^ multiplicity 2 (P ^ g' - Q ^ g')
            ≤ 2 ^ (multiplicity 2 (P ^ 2 - Q ^ 2) + multiplicity 2 g') := Nat.pow_le_pow_right (by norm_num) hmult_le
          _ = 2 ^ multiplicity 2 (P ^ 2 - Q ^ 2) * 2 ^ multiplicity 2 g' := pow_add _ _ _
          _ ≤ (P ^ 2 - Q ^ 2) * g' := Nat.mul_le_mul
                (Nat.le_of_dvd hsq_pos (pow_multiplicity_dvd 2 _))
                (Nat.le_of_dvd (by omega) (pow_multiplicity_dvd 2 _))
          _ ≤ P ^ 2 * B := Nat.mul_le_mul (Nat.sub_le _ _) hg'_le_B
      · haveI : Fact p.Prime := ⟨hp⟩
        have hlte := Nat.multiplicity_pow_sub_pow (p := p) hodd hQP hpPQ hpP (by omega : g' ≠ 0)
        rw [hlte, pow_add]
        calc p ^ multiplicity p (P - Q) * p ^ multiplicity p g'
            ≤ (P - Q) * g' := Nat.mul_le_mul
                (Nat.le_of_dvd (by omega) (pow_multiplicity_dvd p _))
                (Nat.le_of_dvd (by omega) (pow_multiplicity_dvd p _))
          _ ≤ P * B := Nat.mul_le_mul (Nat.sub_le _ _) hg'_le_B
          _ ≤ P ^ 2 * B := Nat.mul_le_mul_right B (by nlinarith)
    have hpow_r : (p : ℝ) ^ multiplicity p (P ^ g' - Q ^ g') ≤ (P : ℝ) ^ 2 * (B : ℝ) := by
      exact_mod_cast hpow_le
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hlog := Real.log_le_log (pow_pos hp_pos _) hpow_r
    rw [Real.log_pow, Real.log_mul (pow_pos hP_pos 2).ne' hB_pos.ne', Real.log_pow, Nat.cast_ofNat] at hlog
    rw [le_div_iff₀ hlogp_pos]; linarith only [hlog]
  have hp_dvd_prod : ∀ (s : Finset (Fin n)) (f : Fin n → ℕ),
      p ∣ ∏ i ∈ s, f i → ∃ i ∈ s, p ∣ f i := fun s f => by
    induction s using Finset.induction_on with
    | empty => intro hd; simp only [Finset.prod_empty] at hd; exact absurd hd hp.not_dvd_one
    | insert a s ha ih =>
      intro hd
      rw [Finset.prod_insert ha] at hd
      rcases hp.dvd_mul.mp hd with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a s, h1⟩
      · rcases ih h2 with ⟨i, hi, hpi⟩
        exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩
  have hp_ndvd_X₀ : ¬ p ∣ X₀ := fun hd => by
    rcases hp_dvd_prod Finset.univ _ hd with ⟨i, _, hi⟩
    exact hq_ndvd i (hp.dvd_of_dvd_pow hi)
  have hp_ndvd_Y₀ : ¬ p ∣ Y₀ := fun hd => by
    rcases hp_dvd_prod Finset.univ _ hd with ⟨i, _, hi⟩
    exact hq_ndvd i (hp.dvd_of_dvd_pow hi)
  rw [hsub_eq, hX_pow, hY_pow]
  split_ifs with hle
  · have hlt : Y₀ < X₀ := by
      by_contra hge; push Not at hge
      rcases lt_or_eq_of_le hge with h | h
      · have := Nat.pow_lt_pow_left h (by omega : g' ≠ 0); omega
      · exact hX₀_ne_Y₀ h
    have hp_sub : p ∣ X₀ - Y₀ := by
      have : ((p : ℕ) : ℤ) ∣ ((X₀ - Y₀ : ℕ) : ℤ) := by rwa [Int.ofNat_sub hlt.le]
      exact Int.ofNat_dvd.mp this
    have hbd := hord_le X₀ Y₀ hlt hp_sub hp_ndvd_X₀
    have hlogX : Real.log (X₀ : ℝ) ≤ Real.log (max X₀ Y₀ : ℝ) :=
      Real.log_le_log (by exact_mod_cast hX₀_pos) (le_max_left _ _)
    have hnum : 2 * Real.log (X₀ : ℝ) + Real.log (B : ℝ) ≤
        2 * Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A : ℝ) + Real.log (B : ℝ) := by
      linarith only [hlogX, hmax_log]
    exact le_trans hbd (div_le_div_of_nonneg_right hnum hlogp_pos.le)
  · have hlt : X₀ < Y₀ := by
      have h1 : X₀ ^ g' < Y₀ ^ g' := not_le.mp hle
      exact lt_of_pow_lt_pow_left₀ g' (Nat.zero_le _) h1
    have hp_sub : p ∣ Y₀ - X₀ := by
      have : ((p : ℕ) : ℤ) ∣ ((Y₀ - X₀ : ℕ) : ℤ) := by
        rw [Int.ofNat_sub hlt.le]
        simpa [neg_sub] using dvd_neg.mpr hp_dvd_XY₀
      exact Int.ofNat_dvd.mp this
    have hbd := hord_le Y₀ X₀ hlt hp_sub hp_ndvd_Y₀
    have hlogY : Real.log (Y₀ : ℝ) ≤ Real.log (max X₀ Y₀ : ℝ) :=
      Real.log_le_log (by exact_mod_cast hY₀_pos) (le_max_right _ _)
    have hnum : 2 * Real.log (Y₀ : ℝ) + Real.log (B : ℝ) ≤
        2 * Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A : ℝ) + Real.log (B : ℝ) := by
      linarith only [hlogY, hmax_log]
    exact le_trans hbd (div_le_div_of_nonneg_right hnum hlogp_pos.le)

end AbcResearch
