import AbcResearch.AbcBounds.GlobalThresholdAndEvenExcludedRadicalMinimaxAbc

/-!
# 모듈 119: 전역 다중-앵커·평활-포락 제외 근기($R_{>T, \notin \mathcal{E}(\mathcal{L})}$) 및 정확 지수-스펙트럼 미니맥스 `abc`

모듈 118(`GlobalThresholdAndEvenExcludedRadicalMinimaxAbc`)에서 공개한 범용 소인수 부분집합 전단 모순 엔진
`subset_sheared_abc_contradiction`과 모듈 117(`SquarefreeBaseFermatCatalanAndSpectrumAbc`)의
무제곱 기저 $p$-진·아르키메데스 Matveev 엔진을 융합하여, 임의의 서로소 $a + b = c$에서
임계치 $T \ge 1$ 이하의 모든 지수 **뿐 아니라** 임의의 앵커 소인수 집합 $\mathcal{L} \subseteq (abc).\mathrm{primeFactors}$
($K = |\mathcal{L}|$, $Q_{\mathcal{L}} = \max(1, \max_{\ell \in \mathcal{L}} \ell)$)가 달성하는 **모든** 지수 준위
$\mathcal{E}(\mathcal{L}) := \{v_\ell(abc) : \ell \in \mathcal{L}\}$를 동시에 제외하는
**다중-앵커 제외 근기**
$$R_{>T, \notin \mathcal{E}(\mathcal{L})}(abc) :=
  \prod_{\substack{p \mid abc \\ v_p(abc) > T \,\wedge\, v_p(abc) \notin \mathcal{E}(\mathcal{L})}} p$$
에 대한 전역 첨예 부다항식 및 순수 다항로그 상계를 무조건 증명한다!

특히, 모듈 118의 `p ≤ R_rem` 제약을 제거한 **무제약 단일 소인수 $p$-진 상계**
(`c_exp_padic_per_prime_TL_subpoly`, $(a + b)^2 \le 2 a^2 + 2 b^2$ 기법)와
**평활-앵커 무비용 흡수 예산**
$$B_{\mathrm{anc}}(R_{\mathrm{rem}}) := (R_{\mathrm{rem}} + 2)^{\min(1/16,\, (\log_3(R_{\mathrm{rem}} + 2))^3 / \log_2(R_{\mathrm{rem}} + 2))}$$
을 도입함으로써, $Q_{\mathcal{L}} \le B_{\mathrm{anc}}(R_{\mathrm{rem}})$인 모든 평활 앵커 소인수들은
최종 상계에서 **완전히 0비용(계수 1)** 으로 흡수된다!

## 핵심 주정리
1. **`unconditional_polylog_abc_of_bounded_multiAnchor_radical`**:
   임의의 $R_0 \ge 1$에 대해 $K_0 > 0$가 존재하여, $R_{>T, \notin \mathcal{E}(\mathcal{L})}(abc) \le R_0$인 모든
   $(T, \mathcal{L}, a, b, c)$에서:
   $$\log c \le K_0 \cdot Q_{\mathcal{L}} \cdot (\log(Q_{\mathcal{L}} + 2))^3 \cdot
     \exp(4200 (T + K) \log(T + K + 2)) \cdot (\log(R + 2))^{2(T + K) + 4}.$$
2. **`unconditional_exact_valuation_spectrum_minimax_abc`**:
   **임의의** 서로소 $a + b = c$와 임의의 $T \ge 1$에서, 고지수 스펙트럼 크기 $K = |\mathrm{Spec}_{>T}(abc)|$와
   각 고지수 준위의 최소 소인수 최댓값 $Q_{\min}(abc; T) = \max(1, \max_{e > T} \min\{p \mid abc : v_p = e\})$에 대해
   $R_{>T, \notin \mathcal{E}} = 1$을 항등적으로 달성하여 **지수항이 전혀 없는 순수 미니맥스 상계**:
   $$\log c \le C \cdot Q_{\min} \cdot (\log(Q_{\min} + 2))^3 \cdot
     \exp(4200 (T + K) \log(T + K + 2)) \cdot (\log(R + 2))^{2(T + K) + 4}.$$
3. **`unconditional_global_multiAnchor_sharp_subpoly_abc`**:
   절대 상수 $C > 0$가 존재하여, **모든** $T \ge 1$, **모든** 서로소 $a + b = c$, **모든** $\mathcal{L} \subseteq (abc).\mathrm{primeFactors}$에서
   $Q_{\mathrm{ex}} := \max(1, Q_{\mathcal{L}} / B_{\mathrm{anc}}(R_{\mathrm{rem}}))$에 대해:
   $$\log c \le \exp\!\left(C \log(R_{\mathrm{rem}} + 2) \frac{(\log_3(R_{\mathrm{rem}} + 2))^3}{\log_2(R_{\mathrm{rem}} + 2)}\right)
     \cdot Q_{\mathrm{ex}}^{3/2} \cdot \exp(C (T + K) \log(T + K + 2)) \cdot (\log(R + 2))^{3(T + K) + 6}.$$
   ($Q_{\mathcal{L}} \le B_{\mathrm{anc}}(R_{\mathrm{rem}})$이면 $Q_{\mathrm{ex}} = 1$로 $Q_{\mathcal{L}}$가 완전 소멸!)
4. **`unconditional_global_smooth_hull_sharp_subpoly_abc`**:
   임의의 $T \ge 1, Q \ge 2$에 대해 $Q$ 이하의 모든 소인수가 달성하는 지수 준위를 자동 제거하는
   정규 평활-비앵커 근기 $R_{>T, \mathrm{unanc}(Q)}(abc)$의 전역 상계!
5. **`unconditional_global_polylog_abc_of_almost_multiAnchored`**:
   고정 $(T, K, A, B)$에서 $|\mathcal{L}| \le K$, $Q_{\mathcal{L}} \le (\log(R + 2))^B$,
   $R_{>T, \notin \mathcal{E}(\mathcal{L})} \le \exp\!\left(A \frac{\log_2(R+2) \log_3(R+2)}{(\log_4(R+2))^3}\right)$이면
   순수 다항로그 상계 $\log c \le (\log(R + 2))^{C}$!
6. **`unconditional_global_multiAnchor_sharp_subpoly_frey_szpiro`**:
   Frey 타원곡선 $E_{a, b}$의 Szpiro 판별식/불변량 전역 상계!
-/

open scoped BigOperators

namespace AbcResearch

/-! ### 1절: 다중-앵커 제외 근기 및 일반 지수집합 묶음 기저 -/

section MultiAnchorBundling

/-- `m`에서 앵커 집합 `L_anc`의 원소들이 달성하는 지수 준위 집합 $\mathcal{E}(\mathcal{L})$. -/
def anchorLevels (L_anc : Finset ℕ) (m : ℕ) : Finset ℕ :=
  L_anc.image (fun ℓ => m.factorization ℓ)

/-- `m`에서 임계치 `T` 초과이고 지수집합 `E`에 속하지 않는 소인수 집합. -/
def remPrimesTE (T : ℕ) (E : Finset ℕ) (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => T < m.factorization p ∧ m.factorization p ∉ E)

/-- `remPrimesTE T E m`의 곱 (`R_{>T, ∉ E}`). -/
def remRadTE (T : ℕ) (E : Finset ℕ) (m : ℕ) : ℕ :=
  ∏ p ∈ remPrimesTE T E m, p

/-- 앵커 집합 `L_anc`의 최댓값 (`≥ 1` 정규화). -/
def anchorMax (L_anc : Finset ℕ) : ℕ :=
  max 1 (L_anc.sup id)

/-- `T` 이하 또는 `E`에 속하는 양의 지수 준위 집합. -/
def lowLevelsTL (T : ℕ) (E : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 T) ∪ (E.filter (fun e => 1 ≤ e))

/-- `m`의 `(T, E)`-제외 지수 준위 무제곱 묶음들. -/
def lowBundlesTL (T : ℕ) (E : Finset ℕ) (m : ℕ) : Finset ℕ :=
  ((lowLevelsTL T E).filter (fun e => e ∈ valSpectrum m)).image (specBundle m)

/-- `x, y`에 대한 `(T, E)`-묶음 무제곱 기저. -/
def bundledBasisTL (T : ℕ) (E : Finset ℕ) (x y : ℕ) : Finset ℕ :=
  remPrimesTE T E (x * y) ∪ lowBundlesTL T E x ∪ lowBundlesTL T E y

/-- 정규 `Q`-평활 앵커 집합: `m`의 소인수 중 `≤ Q`인 모든 소수. -/
def smoothAnchorSet (Q m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => p ≤ Q)

/-- 정규 `Q`-평활 비앵커 근기 $R_{>T, \mathrm{unanc}(Q)}(m)$. -/
def smoothUnanchoredRad (T Q m : ℕ) : ℕ :=
  remRadTE T (anchorLevels (smoothAnchorSet Q m) m) m

/-- 준위 `e`에 속하는 `m`의 최소 소인수 (없으면 0). -/
def minPrimeOfLevel (m e : ℕ) : ℕ :=
  if h : (m.primeFactors.filter (fun p => m.factorization p = e)).Nonempty then
    (m.primeFactors.filter (fun p => m.factorization p = e)).min' h
  else 0

/-- 임계치 `T` 초과 지수 스펙트럼 $\mathrm{Spec}_{>T}(m)$. -/
def highValSpectrum (T m : ℕ) : Finset ℕ :=
  (valSpectrum m).filter (fun e => T < e)

/-- 각 고지수 준위의 최소 소인수들로 이루어진 정규 미니맥스 앵커 집합. -/
def minAnchorSet (T m : ℕ) : Finset ℕ :=
  (highValSpectrum T m).image (minPrimeOfLevel m)

lemma remRadTE_pos (T : ℕ) (E : Finset ℕ) (m : ℕ) : 1 ≤ remRadTE T E m :=
  Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun _p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne'

lemma remRadTE_dvd_rad (T : ℕ) (E : Finset ℕ) (m : ℕ) : remRadTE T E m ∣ rad m :=
  Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)

lemma remRadTE_le_rad (T : ℕ) (E : Finset ℕ) (m : ℕ) : remRadTE T E m ≤ rad m :=
  Nat.le_of_dvd (rad_pos m) (remRadTE_dvd_rad T E m)

lemma remRadTE_primeFactors (T : ℕ) (E : Finset ℕ) (m : ℕ) :
    (remRadTE T E m).primeFactors = remPrimesTE T E m :=
  primeFactors_prod_primes _ fun _p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

lemma rad_remRadTE (T : ℕ) (E : Finset ℕ) (m : ℕ) : rad (remRadTE T E m) = remRadTE T E m := by
  dsimp only [rad]; rw [remRadTE_primeFactors]; rfl

lemma anchorMax_pos (L_anc : Finset ℕ) : 1 ≤ anchorMax L_anc := le_max_left 1 _

lemma le_anchorMax_of_mem {L_anc : Finset ℕ} {ℓ : ℕ} (hℓ : ℓ ∈ L_anc) :
    ℓ ≤ anchorMax L_anc :=
  le_trans (Finset.le_sup (f := id) hℓ) (le_max_right 1 _)

lemma anchorLevels_card_le (L_anc : Finset ℕ) (m : ℕ) :
    (anchorLevels L_anc m).card ≤ L_anc.card :=
  Finset.card_image_le

lemma remPrimesTE_mul_of_coprime {T : ℕ} {E : Finset ℕ} {u v : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hcop : u.Coprime v) :
    remPrimesTE T E (u * v) = remPrimesTE T E u ∪ remPrimesTE T E v := by
  ext p
  simp only [remPrimesTE, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hT, hne⟩
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ u * v := Nat.dvd_of_mem_primeFactors hp
    rcases hpr.dvd_mul.mp hdvd with hpu | hpv
    · have hnv : ¬ p ∣ v := fun h => hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd hpu h)
      have hfeq : (u * v).factorization p = u.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnv, add_zero]
      rw [hfeq] at hT hne
      exact Or.inl ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpu, by omega⟩, hT, hne⟩
    · have hnu : ¬ p ∣ u := fun h => hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd h hpv)
      have hfeq : (u * v).factorization p = v.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnu, zero_add]
      rw [hfeq] at hT hne
      exact Or.inr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpv, by omega⟩, hT, hne⟩
  · rintro (⟨hp, hT, hne⟩ | ⟨hp, hT, hne⟩)
    · have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpu : p ∣ u := Nat.dvd_of_mem_primeFactors hp
      have hnv : ¬ p ∣ v := fun h => hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd hpu h)
      have hfeq : (u * v).factorization p = u.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnv, add_zero]
      refine ⟨Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_of_dvd_left hpu v, (Nat.mul_pos hu hv).ne'⟩, ?_, ?_⟩
      · rwa [hfeq]
      · rwa [hfeq]
    · have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpv : p ∣ v := Nat.dvd_of_mem_primeFactors hp
      have hnu : ¬ p ∣ u := fun h => hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd h hpv)
      have hfeq : (u * v).factorization p = v.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnu, zero_add]
      refine ⟨Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_of_dvd_right hpv u, (Nat.mul_pos hu hv).ne'⟩, ?_, ?_⟩
      · rwa [hfeq]
      · rwa [hfeq]

lemma remRadTE_le_mul_of_coprime {T : ℕ} {E : Finset ℕ} {u v : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hcop : u.Coprime v) :
    remRadTE T E u ≤ remRadTE T E (u * v) := by
  dsimp only [remRadTE]
  rw [remPrimesTE_mul_of_coprime hu hv hcop]
  exact Nat.le_of_dvd (by rw [← remPrimesTE_mul_of_coprime hu hv hcop]; exact remRadTE_pos T E (u * v))
    (Finset.prod_dvd_prod_of_subset _ _ id Finset.subset_union_left)

lemma lowLevelsTL_card_le (T : ℕ) (E : Finset ℕ) : (lowLevelsTL T E).card ≤ T + E.card := by
  dsimp only [lowLevelsTL]
  have h1 := Finset.card_union_le (Finset.Icc 1 T) (E.filter (fun e => 1 ≤ e))
  have h2 : (Finset.Icc 1 T).card = T := by simp
  have h3 : (E.filter (fun e => 1 ≤ e)).card ≤ E.card := Finset.card_le_card (Finset.filter_subset _ _)
  omega

lemma lowBundlesTL_card_le (T : ℕ) (E : Finset ℕ) (m : ℕ) :
    (lowBundlesTL T E m).card ≤ T + E.card :=
  le_trans Finset.card_image_le (le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (lowLevelsTL_card_le T E))

lemma mem_lowLevelsTL_iff {T : ℕ} {E : Finset ℕ} {e : ℕ} (he : 1 ≤ e) :
    e ∈ lowLevelsTL T E ↔ e ≤ T ∨ e ∈ E := by
  dsimp only [lowLevelsTL]
  rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_filter]
  constructor
  · rintro (⟨_, hT⟩ | ⟨hE, _⟩)
    · exact Or.inl hT
    · exact Or.inr hE
  · rintro (hT | hE)
    · exact Or.inl ⟨he, hT⟩
    · exact Or.inr ⟨hE, he⟩

lemma lowBundlesTL_disjoint_remPrimesTE_self {T : ℕ} {E : Finset ℕ} {m : ℕ} (hm : 1 ≤ m)
    {p q : ℕ} (hp : p ∈ remPrimesTE T E m) (hq : q ∈ lowBundlesTL T E m) :
    p.Coprime q := by
  rcases Finset.mem_image.mp hq with ⟨e, he_filt, rfl⟩
  rcases Finset.mem_filter.mp he_filt with ⟨he_low, he_spec⟩
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  rw [hpr.coprime_iff_not_dvd]
  intro hdvd
  have hp_mem : p ∈ (specBundle m e).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpr, hdvd, (by have := specBundle_ge_two he_spec; omega)⟩
  rw [specBundle_primeFactors] at hp_mem
  have hfe : m.factorization p = e := (Finset.mem_filter.mp hp_mem).2
  have hT := (Finset.mem_filter.mp hp).2.1
  have hne := (Finset.mem_filter.mp hp).2.2
  have he1 : 1 ≤ e := by
    have : 1 ≤ m.factorization p := Nat.Prime.factorization_pos_of_dvd hpr (by omega)
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    omega
  rcases (mem_lowLevelsTL_iff he1).mp he_low with hleT | hmemE
  · omega
  · exact hne (hfe ▸ hmemE)

lemma bundledBasisTL_properties {T : ℕ} {E : Finset ℕ} {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    (∀ q ∈ bundledBasisTL T E x y, 2 ≤ q) ∧
    (∀ q ∈ bundledBasisTL T E x y, Squarefree q) ∧
    (∀ q ∈ bundledBasisTL T E x y, q ∣ x * y) ∧
    (∀ q₁ ∈ bundledBasisTL T E x y, ∀ q₂ ∈ bundledBasisTL T E x y, q₁ ≠ q₂ → q₁.Coprime q₂) ∧
    (bundledBasisTL T E x y).card ≤ (remPrimesTE T E (x * y)).card + 2 * (T + E.card) := by
  have hmem_info : ∀ q ∈ bundledBasisTL T E x y,
      (q ∈ remPrimesTE T E x) ∨ (q ∈ remPrimesTE T E y) ∨
      (q ∈ lowBundlesTL T E x) ∨ (q ∈ lowBundlesTL T E y) := by
    intro q hq
    simp only [bundledBasisTL, Finset.mem_union] at hq
    rcases hq with (hhi | hlx) | hly
    · rw [remPrimesTE_mul_of_coprime hx hy hcop, Finset.mem_union] at hhi
      rcases hhi with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl hlx))
    · exact Or.inr (Or.inr (Or.inr hly))
  have hdvd_x_of_lx : ∀ q ∈ lowBundlesTL T E x, q ∣ x := fun q hq => by
    rcases Finset.mem_image.mp hq with ⟨e, _, rfl⟩; exact specBundle_dvd_self hx
  have hdvd_y_of_ly : ∀ q ∈ lowBundlesTL T E y, q ∣ y := fun q hq => by
    rcases Finset.mem_image.mp hq with ⟨e, _, rfl⟩; exact specBundle_dvd_self hy
  have hge2 : ∀ q ∈ bundledBasisTL T E x y, 2 ≤ q := fun q hq => by
    rcases hmem_info q hq with h | h | h | h
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).two_le
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).two_le
    · rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩; exact specBundle_ge_two (Finset.mem_filter.mp he).2
    · rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩; exact specBundle_ge_two (Finset.mem_filter.mp he).2
  have hsqf : ∀ q ∈ bundledBasisTL T E x y, Squarefree q := fun q hq => by
    rcases hmem_info q hq with h | h | h | h
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).squarefree
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).squarefree
    · rcases Finset.mem_image.mp h with ⟨e, _, rfl⟩; exact specBundle_squarefree x e
    · rcases Finset.mem_image.mp h with ⟨e, _, rfl⟩; exact specBundle_squarefree y e
  have hdvd : ∀ q ∈ bundledBasisTL T E x y, q ∣ x * y := fun q hq => by
    rcases hmem_info q hq with h | h | h | h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1) y
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1) x
    · exact dvd_mul_of_dvd_left (hdvd_x_of_lx q h) y
    · exact dvd_mul_of_dvd_right (hdvd_y_of_ly q h) x
  have hcop_all : ∀ q₁ ∈ bundledBasisTL T E x y, ∀ q₂ ∈ bundledBasisTL T E x y, q₁ ≠ q₂ → q₁.Coprime q₂ := by
    intro q₁ hq₁ q₂ hq₂ hne
    rcases hmem_info q₁ hq₁ with h1 | h1 | h1 | h1 <;> rcases hmem_info q₂ hq₂ with h2 | h2 | h2 | h2
    · exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1)).mpr hne
    · exact hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
        |>.coprime_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h2).1)
    · exact lowBundlesTL_disjoint_remPrimesTE_self hx h1 h2
    · exact hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
        |>.coprime_dvd_right (hdvd_y_of_ly q₂ h2)
    · exact hcop.symm.coprime_dvd_left (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
        |>.coprime_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h2).1)
    · exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1)).mpr hne
    · exact hcop.symm.coprime_dvd_left (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
        |>.coprime_dvd_right (hdvd_x_of_lx q₂ h2)
    · exact lowBundlesTL_disjoint_remPrimesTE_self hy h1 h2
    · exact (lowBundlesTL_disjoint_remPrimesTE_self hx h2 h1).symm
    · exact hcop.coprime_dvd_left (hdvd_x_of_lx q₁ h1)
        |>.coprime_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h2).1)
    · rcases Finset.mem_image.mp h1 with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨e₂, _, rfl⟩
      exact specBundle_coprime_same (fun heq => hne (heq ▸ rfl))
    · exact hcop.coprime_dvd_left (hdvd_x_of_lx q₁ h1) |>.coprime_dvd_right (hdvd_y_of_ly q₂ h2)
    · exact hcop.symm.coprime_dvd_left (hdvd_y_of_ly q₁ h1)
        |>.coprime_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h2).1)
    · exact (lowBundlesTL_disjoint_remPrimesTE_self hy h2 h1).symm
    · exact hcop.symm.coprime_dvd_left (hdvd_y_of_ly q₁ h1) |>.coprime_dvd_right (hdvd_x_of_lx q₂ h2)
    · rcases Finset.mem_image.mp h1 with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨e₂, _, rfl⟩
      exact specBundle_coprime_same (fun heq => hne (heq ▸ rfl))
  have hcard : (bundledBasisTL T E x y).card ≤ (remPrimesTE T E (x * y)).card + 2 * (T + E.card) := by
    dsimp only [bundledBasisTL]
    have h1 := Finset.card_union_le (remPrimesTE T E (x * y) ∪ lowBundlesTL T E x) (lowBundlesTL T E y)
    have h2 := Finset.card_union_le (remPrimesTE T E (x * y)) (lowBundlesTL T E x)
    have h3 := lowBundlesTL_card_le T E x
    have h4 := lowBundlesTL_card_le T E y
    omega
  exact ⟨hge2, hsqf, hdvd, hcop_all, hcard⟩

private lemma bundledBasisTL_prod_left {T : ℕ} {E : Finset ℕ} {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    ∏ q ∈ bundledBasisTL T E x y, q ^ bundledExpTE x q = x := by
  set Bx : Finset ℕ := remPrimesTE T E x ∪ lowBundlesTL T E x
  set By : Finset ℕ := remPrimesTE T E y ∪ lowBundlesTL T E y
  have hB_eq : bundledBasisTL T E x y = Bx ∪ By := by
    dsimp only [bundledBasisTL, Bx, By]
    rw [remPrimesTE_mul_of_coprime hx hy hcop]
    ext q; simp only [Finset.mem_union]; tauto
  have hdisj_xy : Disjoint Bx By := by
    rw [Finset.disjoint_left]; intro q hqx hqy
    have hdx : q ∣ x := by
      rcases Finset.mem_union.mp hqx with h | h
      · exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1
      · rcases Finset.mem_image.mp h with ⟨e, _, rfl⟩; exact specBundle_dvd_self hx
    have hdy : q ∣ y := by
      rcases Finset.mem_union.mp hqy with h | h
      · exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1
      · rcases Finset.mem_image.mp h with ⟨e, _, rfl⟩; exact specBundle_dvd_self hy
    have hq2 : 2 ≤ q := (bundledBasisTL_properties hx hy hcop).1 q (by rw [hB_eq]; exact Finset.mem_union_left _ hqx)
    have := Nat.le_of_dvd (by omega) (hcop ▸ Nat.dvd_gcd hdx hdy); omega
  have hBy_one : ∏ q ∈ By, q ^ bundledExpTE x q = 1 := by
    refine Finset.prod_eq_one fun q hq => ?_
    have hdy : q ∣ y := by
      rcases Finset.mem_union.mp hq with h | h
      · exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1
      · rcases Finset.mem_image.mp h with ⟨e, _, rfl⟩; exact specBundle_dvd_self hy
    have hq2 : 2 ≤ q := (bundledBasisTL_properties hx hy hcop).1 q (by rw [hB_eq]; exact Finset.mem_union_right _ hq)
    have hmf_pr : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hndvd : ¬ q.minFac ∣ x := fun h =>
      hmf_pr.not_dvd_one ((hcop.coprime_dvd_right hdy) ▸ Nat.dvd_gcd h (Nat.minFac_dvd q))
    simp [bundledExpTE, Nat.factorization_eq_zero_of_not_dvd hndvd]
  have hdisj_hi_lo : Disjoint (remPrimesTE T E x) (lowBundlesTL T E x) := by
    rw [Finset.disjoint_left]; intro q hhi hlo
    have hcop_self := lowBundlesTL_disjoint_remPrimesTE_self hx hhi hlo
    have hq2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hhi).1).two_le
    have := Nat.le_of_dvd (by omega) (hcop_self ▸ Nat.dvd_gcd dvd_rfl dvd_rfl); omega
  have hprod_hi : ∏ q ∈ remPrimesTE T E x, q ^ bundledExpTE x q =
      ∏ p ∈ remPrimesTE T E x, p ^ x.factorization p :=
    Finset.prod_congr rfl fun p hp => by
      dsimp only [bundledExpTE]
      rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).minFac_eq]
  have hprod_lo : ∏ q ∈ lowBundlesTL T E x, q ^ bundledExpTE x q =
      ∏ p ∈ x.primeFactors.filter (fun p => ¬ (T < x.factorization p ∧ x.factorization p ∉ E)),
        p ^ x.factorization p := by
    set E_lo := (lowLevelsTL T E).filter (fun e => e ∈ valSpectrum x)
    have hinj : Set.InjOn (specBundle x) (E_lo : Set ℕ) := fun e₁ h1 e₂ h2 heq =>
      specBundle_inj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 heq
    rw [lowBundlesTL, Finset.prod_image hinj]
    have hstep1 : ∏ e ∈ E_lo, (specBundle x e) ^ bundledExpTE x (specBundle x e) =
        ∏ e ∈ E_lo, ∏ p ∈ x.primeFactors.filter (fun p => x.factorization p = e), p ^ x.factorization p := by
      refine Finset.prod_congr rfl fun e he => ?_
      have he_spec : e ∈ valSpectrum x := (Finset.mem_filter.mp he).2
      have hge2 : 2 ≤ specBundle x e := specBundle_ge_two he_spec
      have hmf_mem : (specBundle x e).minFac ∈ (specBundle x e).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
      rw [specBundle_primeFactors] at hmf_mem
      have hexp_eq : bundledExpTE x (specBundle x e) = e := (Finset.mem_filter.mp hmf_mem).2
      rw [hexp_eq, specBundle, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hstep1, ← Finset.prod_biUnion]
    · congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, E_lo]
      constructor
      · rintro ⟨e, ⟨he_low, _⟩, hpx, hfe⟩
        have he1 : 1 ≤ e := by
          have := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hpx) (by omega)
            (Nat.dvd_of_mem_primeFactors hpx)
          omega
        rcases (mem_lowLevelsTL_iff he1).mp he_low with hleT | hmemE
        · exact ⟨hpx, fun ⟨hT, _⟩ => by omega⟩
        · exact ⟨hpx, fun ⟨_, hne⟩ => hne (hfe.symm ▸ hmemE)⟩
      · rintro ⟨hpx, hnot⟩
        set e := x.factorization p
        have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hpx) (by omega)
          (Nat.dvd_of_mem_primeFactors hpx)
        have hcond : e ≤ T ∨ e ∈ E := by
          by_cases hT : e ≤ T
          · exact Or.inl hT
          · right; by_contra hne; exact hnot ⟨by omega, hne⟩
        have he_low : e ∈ lowLevelsTL T E := (mem_lowLevelsTL_iff he1).mpr hcond
        have he_spec : e ∈ valSpectrum x := Finset.mem_image.mpr ⟨p, hpx, rfl⟩
        exact ⟨e, ⟨he_low, he_spec⟩, hpx, rfl⟩
    · intro e₁ _ e₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  rw [hB_eq, Finset.prod_union hdisj_xy, hBy_one, mul_one,
      Finset.prod_union hdisj_hi_lo, hprod_hi, hprod_lo, remPrimesTE,
      Finset.prod_filter_mul_prod_filter_not]
  exact Nat.prod_factorization_pow_eq_self (by omega)

lemma bundledBasisTL_prod_eq {T : ℕ} {E : Finset ℕ} {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    (∏ q ∈ bundledBasisTL T E x y, q ^ bundledExpTE x q = x) ∧
    (∏ q ∈ bundledBasisTL T E x y, q ^ bundledExpTE y q = y) := by
  refine ⟨bundledBasisTL_prod_left hx hy hcop, ?_⟩
  have hsym : bundledBasisTL T E x y = bundledBasisTL T E y x := by
    dsimp only [bundledBasisTL]; rw [mul_comm x y]; ext q; simp only [Finset.mem_union]; tauto
  rw [hsym]; exact bundledBasisTL_prod_left hy hx hcop.symm

lemma bundledBasisTL_prod_log_le {T : ℕ} {E : Finset ℕ} {x y R : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) (hrad_le : rad (x * y) ≤ R) :
    (∏ q ∈ bundledBasisTL T E x y, Real.log (q : ℝ)) ≤
      (Real.log ((R : ℝ) + 2)) ^ (2 * (T + E.card)) *
        (∏ p ∈ remPrimesTE T E (x * y), Real.log (p : ℝ)) := by
  set B_hi := remPrimesTE T E (x * y)
  set B_lo := lowBundlesTL T E x ∪ lowBundlesTL T E y
  have hB_eq : bundledBasisTL T E x y = B_hi ∪ B_lo := by
    dsimp only [bundledBasisTL, B_hi, B_lo]; rw [Finset.union_assoc]
  have hdisj : Disjoint B_hi B_lo := by
    rw [Finset.disjoint_left]; intro q hhi hlo
    dsimp only [B_hi] at hhi
    rw [remPrimesTE_mul_of_coprime hx hy hcop, Finset.mem_union] at hhi
    rcases Finset.mem_union.mp hlo with hlx | hly
    · rcases hhi with hhx | hhy
      · have hc := lowBundlesTL_disjoint_remPrimesTE_self hx hhx hlx
        have hq2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hhx).1).two_le
        have := Nat.le_of_dvd (by omega) (hc ▸ Nat.dvd_gcd dvd_rfl dvd_rfl); omega
      · have hdx : q ∣ x := by rcases Finset.mem_image.mp hlx with ⟨e, _, rfl⟩; exact specBundle_dvd_self hx
        have hdy : q ∣ y := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hhy).1
        have hq2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hhy).1).two_le
        have := Nat.le_of_dvd (by omega) (hcop ▸ Nat.dvd_gcd hdx hdy); omega
    · rcases hhi with hhx | hhy
      · have hdy : q ∣ y := by rcases Finset.mem_image.mp hly with ⟨e, _, rfl⟩; exact specBundle_dvd_self hy
        have hdx : q ∣ x := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hhx).1
        have hq2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hhx).1).two_le
        have := Nat.le_of_dvd (by omega) (hcop ▸ Nat.dvd_gcd hdx hdy); omega
      · have hc := lowBundlesTL_disjoint_remPrimesTE_self hy hhy hly
        have hq2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hhy).1).two_le
        have := Nat.le_of_dvd (by omega) (hc ▸ Nat.dvd_gcd dvd_rfl dvd_rfl); omega
  have hLR_ge1 : 1 ≤ Real.log ((R : ℝ) + 2) := by
    have hR1 : 1 ≤ R := le_trans (rad_pos _) hrad_le
    have h3 : Real.exp 1 ≤ (R : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      linarith only [this, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hBlo_le : ∏ q ∈ B_lo, Real.log (q : ℝ) ≤ (Real.log ((R : ℝ) + 2)) ^ (2 * (T + E.card)) := by
    have hterm : ∀ q ∈ B_lo, 0 ≤ Real.log (q : ℝ) ∧ Real.log (q : ℝ) ≤ Real.log ((R : ℝ) + 2) := by
      intro q hq
      have hq2 : 2 ≤ q := (bundledBasisTL_properties hx hy hcop).1 q (by rw [hB_eq]; exact Finset.mem_union_right _ hq)
      have hq_le_R : q ≤ R := by
        rcases Finset.mem_union.mp hq with hlx | hly
        · rcases Finset.mem_image.mp hlx with ⟨e, _, rfl⟩
          have hd1 : specBundle x e ∣ rad x := specBundle_dvd_rad x e
          have hd2 : rad x ∣ rad (x * y) := Finset.prod_dvd_prod_of_subset _ _ id
            (Nat.primeFactors_mono ⟨y, rfl⟩ (Nat.mul_pos hx hy).ne')
          exact le_trans (Nat.le_of_dvd (rad_pos _) (dvd_trans hd1 hd2)) hrad_le
        · rcases Finset.mem_image.mp hly with ⟨e, _, rfl⟩
          have hd1 : specBundle y e ∣ rad y := specBundle_dvd_rad y e
          have hd2 : rad y ∣ rad (x * y) := Finset.prod_dvd_prod_of_subset _ _ id
            (Nat.primeFactors_mono ⟨x, mul_comm x y⟩ (Nat.mul_pos hx hy).ne')
          exact le_trans (Nat.le_of_dvd (rad_pos _) (dvd_trans hd1 hd2)) hrad_le
      refine ⟨Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q)), ?_⟩
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast (by omega : q ≤ R + 2))
    have h1 : ∏ q ∈ B_lo, Real.log (q : ℝ) ≤ ∏ _q ∈ B_lo, Real.log ((R : ℝ) + 2) :=
      Finset.prod_le_prod₀ (fun q hq => (hterm q hq).1) (fun q hq => (hterm q hq).2)
    rw [Finset.prod_const] at h1
    have hcard : B_lo.card ≤ 2 * (T + E.card) := by
      dsimp only [B_lo]
      have hc := Finset.card_union_le (lowBundlesTL T E x) (lowBundlesTL T E y)
      have h3 := lowBundlesTL_card_le T E x
      have h4 := lowBundlesTL_card_le T E y
      omega
    exact le_trans h1 (pow_le_pow_right₀ hLR_ge1 hcard)
  rw [hB_eq, Finset.prod_union hdisj, mul_comm]
  refine mul_le_mul_of_nonneg_right hBlo_le ?_
  exact Finset.prod_nonneg fun p hp =>
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le)

-- Compact elementary helpers
private lemma one_lt_log_three_m119 : (1 : ℝ) < Real.log 3 := by
  have h : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 := Real.log_lt_log (Real.exp_pos 1) h; rwa [Real.log_exp] at h1

private lemma log_three_ge_one_m119 : (1 : ℝ) ≤ Real.log 3 := one_lt_log_three_m119.le

private lemma log2R_gt_one_m119 (x : ℝ) : 1 < log2R x :=
  lt_of_lt_of_le one_lt_log_three_m119 (Real.log_le_log (by norm_num) (le_max_left 3 _))

private lemma log3R_gt_one_m119 (x : ℝ) : 1 < log3R x :=
  lt_of_lt_of_le one_lt_log_three_m119 (Real.log_le_log (by norm_num) (le_max_left 3 _))

private lemma log_two_lt_one_m119 : Real.log 2 < (1 : ℝ) := by linarith only [Real.log_two_lt_d9]

private lemma log_le_half_self_m119 {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x / 2 by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at h1; linarith only [h1, log_two_lt_one_m119]

private lemma log_le_sqrt_self_m119 {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have h1 := log_le_half_self_m119 (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h1; linarith only [h1]

private lemma log_le_four_rpow_quarter_m119 {u : ℝ} (hu : 0 < u) : Real.log u ≤ 4 * u ^ ((1 : ℝ) / 4) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu ((1 : ℝ) / 4))
  rw [Real.log_rpow hu] at h1; linarith only [h1]

private lemma log_le_four_rpow_sixth_m119 {x : ℝ} (hx : 1 ≤ x) :
    Real.log (x + 2) ≤ 4 * x ^ ((1 : ℝ) / 6) := by
  have hxpos : 0 < x := by linarith
  have h2 := Real.log_le_log (by linarith) (by linarith : x + 2 ≤ 3 * x)
  rw [Real.log_mul (by norm_num) hxpos.ne'] at h2
  have hlog3 : Real.log 3 ≤ 1.2 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.2) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h
    have := Real.log_le_log (by norm_num) (by linarith only [h] : (3 : ℝ) ≤ Real.exp 1.2)
    rwa [Real.log_exp] at this
  have hu_pos : 0 < x ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hxpos _
  have hrpow_ge1 : 1 ≤ x ^ ((1 : ℝ) / 6) := Real.one_le_rpow hx (by norm_num)
  have hsub := Real.log_le_sub_one_of_pos (div_pos hu_pos (Real.exp_pos 1))
  rw [Real.log_div hu_pos.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_rpow hxpos] at hsub
  have he_ge : (2.7 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
  have hdiv_le : x ^ ((1 : ℝ) / 6) / Real.exp 1 ≤ x ^ ((1 : ℝ) / 6) / 2.7 :=
    div_le_div_of_nonneg_left hu_pos.le (by norm_num) he_ge
  have hlogx_le : Real.log x ≤ 2.5 * x ^ ((1 : ℝ) / 6) := by
    have hrew1 : Real.log x * ((1 : ℝ) / 6) = Real.log x / 6 := by ring
    have hrew2 : x ^ ((1 : ℝ) / 6) / (2.7 : ℝ) = (10 / 27 : ℝ) * x ^ ((1 : ℝ) / 6) := by norm_num; ring
    linarith only [hsub, hdiv_le, hrew1, hrew2, hrpow_ge1]
  linarith only [h2, hlog3, hlogx_le, hrpow_ge1]

private lemma log_cube_le_64_sqrt_m119 {x : ℝ} (hx : 1 ≤ x) :
    (Real.log (x + 2)) ^ (3 : ℕ) ≤ 64 * Real.sqrt x := by
  have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (log_le_four_rpow_sixth_m119 hx) 3
  rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 6)) 3, ← Real.rpow_mul (by linarith),
      show ((1 : ℝ) / 6) * ((3 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
  norm_num at h; exact h

private lemma log_sq_le_16_rpow_third_m119 {x : ℝ} (hx : 1 ≤ x) :
    (Real.log (x + 2)) ^ (2 : ℕ) ≤ 16 * x ^ ((1 : ℝ) / 3) := by
  have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (log_le_four_rpow_sixth_m119 hx) 2
  rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 6)) 2, ← Real.rpow_mul (by linarith),
      show ((1 : ℝ) / 6) * ((2 : ℕ) : ℝ) = 1 / 3 by norm_num] at h
  norm_num at h; exact h

private lemma card_primeFactors_le_four_log_div_log2_m119 {m R : ℕ}
    (hL3 : 3 ≤ Real.log (R : ℝ)) (hrad : rad m ≤ R) :
    (m.primeFactors.card : ℝ) ≤ 4 * Real.log (R : ℝ) / log2R (R : ℝ) := by
  set n := m.primeFactors.card
  set L := Real.log (R : ℝ)
  set L2 := log2R (R : ℝ)
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := by
    rw [hL2_eq]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) hL3)
    rwa [Real.log_exp] at this
  let S_hi := m.primeFactors.filter (fun p : ℕ => Real.sqrt L < (p : ℝ))
  let S_lo := m.primeFactors.filter (fun p : ℕ => ¬ Real.sqrt L < (p : ℝ))
  have hcard_split : n = S_lo.card + S_hi.card := by
    dsimp only [n, S_lo, S_hi]; rw [add_comm, Finset.card_filter_add_card_filter_not]
  have hlo_le : (S_lo.card : ℝ) ≤ Real.sqrt L := by
    have hsub : S_lo ⊆ Finset.Icc 1 ⌊Real.sqrt L⌋₊ := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpf, hle⟩; push Not at hle
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpf).pos, Nat.le_floor hle⟩
    have hc : S_lo.card ≤ ⌊Real.sqrt L⌋₊ := le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Icc]; omega)
    exact le_trans (by exact_mod_cast hc) (Nat.floor_le (Real.sqrt_nonneg L))
  have hsqrt_le : Real.sqrt L ≤ 2 * L / L2 := by
    have h1 : L2 ≤ 2 * Real.sqrt L := by
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
      rw [Real.log_sqrt hL_pos.le, ← hL2_eq] at h2; linarith only [h2]
    rw [le_div_iff₀ (by linarith only [hL2_gt1])]
    calc Real.sqrt L * L2 ≤ Real.sqrt L * (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg L)
      _ = 2 * (Real.sqrt L * Real.sqrt L) := by ring
      _ = 2 * L := by rw [Real.mul_self_sqrt hL_pos.le]
  have hhi_le : (S_hi.card : ℝ) ≤ 2 * L / L2 := by
    have hprod_le : ∏ p ∈ S_hi, p ≤ R :=
      le_trans (Nat.le_of_dvd (rad_pos m) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))) hrad
    have hlog_sum : ∑ p ∈ S_hi, Real.log (p : ℝ) ≤ L := by
      rw [← Real.log_prod (fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne')]
      exact Real.log_le_log (Finset.prod_pos fun p hp =>
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
        (by rw [← Nat.cast_prod]; exact_mod_cast hprod_le)
    have hlow : (S_hi.card : ℝ) * (L2 / 2) ≤ ∑ p ∈ S_hi, Real.log (p : ℝ) := by
      calc (S_hi.card : ℝ) * (L2 / 2) = ∑ _p ∈ S_hi, (L2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ S_hi, Real.log (p : ℝ) := Finset.sum_le_sum fun p hp => by
            have h1 := Real.log_lt_log (Real.sqrt_pos.mpr hL_pos) (Finset.mem_filter.mp hp).2
            rw [Real.log_sqrt hL_pos.le, ← hL2_eq] at h1; exact h1.le
    rw [le_div_iff₀ (by linarith only [hL2_gt1])]; linarith only [hlow, hlog_sum]
  have hcast : (n : ℝ) = (S_lo.card : ℝ) + (S_hi.card : ℝ) := by exact_mod_cast hcard_split
  linarith only [hcast, hlo_le, hsqrt_le, hhi_le, show 2 * L / L2 + 2 * L / L2 = 4 * L / L2 by ring]

/-- `(T, E)`-묶음 무제곱 기저의 Baker 전치인자 상계 (`S_TK := T + K ≥ 1`, `E.card ≤ K`):
    `2^(450 n + 130) * (log(n+2))^(4n) * ∏_{q ∈ B} log q`
    `≤ exp(6000 * E_sub(R_rem)) * exp(4000 * (S_TK * log(S_TK + 2))) * (log(R + 2))^(2 * S_TK)`. -/
theorem c_exp_baker_prefactor_TL_subpoly {T K : ℕ} {E : Finset ℕ} {x y R_rem R : ℕ}
    (hT : 1 ≤ T) (hE_card : E.card ≤ K) (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ))
    (hhi_le : remRadTE T E (x * y) ≤ R_rem) (hrad_le : rad (x * y) ≤ R) :
    let n := (bundledBasisTL T E x y).card
    let S_TK := T + K
    (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
      (∏ q ∈ bundledBasisTL T E x y, Real.log (q : ℝ)) ≤
      Real.exp (6000 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        Real.exp (4000 * ((S_TK : ℝ) * Real.log ((S_TK : ℝ) + 2))) *
        (Real.log ((R : ℝ) + 2)) ^ (2 * S_TK) := by
  intro n S_TK
  set L : ℝ := Real.log (R_rem : ℝ)
  set L2 : ℝ := log2R (R_rem : ℝ)
  set L3 : ℝ := log3R (R_rem : ℝ)
  set E_sub : ℝ := L * L3 / L2
  set uTK : ℝ := (S_TK : ℝ) * Real.log ((S_TK : ℝ) + 2)
  have hS_pos : 1 ≤ S_TK := by omega
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := by
    rw [hL2_eq]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) hL3)
    rwa [Real.log_exp] at this
  have hL3_gt1 : 1 < L3 := log3R_gt_one_m119 _
  have hL_div_L2_ge1 : 1 ≤ L / L2 := by
    rw [one_le_div (by linarith only [hL2_gt1])]
    have h1 : L2 ≤ L / 2 := by
      rw [hL2_eq]
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h; linarith only [h, Real.log_two_lt_d9]
    linarith only [h1, hL3]
  have hLdiv_le_E : L / L2 ≤ E_sub := by
    have h1 := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
    linarith only [h1, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  have hE_ge1 : 1 ≤ E_sub := le_trans hL_div_L2_ge1 hLdiv_le_E
  have hS_r : (1 : ℝ) ≤ (S_TK : ℝ) := by exact_mod_cast hS_pos
  have hlogS2_ge1 : 1 ≤ Real.log ((S_TK : ℝ) + 2) :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by linarith only [hS_r]))
  have huTK_ge1 : 1 ≤ uTK := by dsimp only [uTK]; nlinarith only [hS_r, hlogS2_ge1]
  have hS_le_uTK : (S_TK : ℝ) ≤ uTK := by dsimp only [uTK]; nlinarith only [hS_r, hlogS2_ge1]
  set m_hi := (remPrimesTE T E (x * y)).card
  have hm_hi_le : (m_hi : ℝ) ≤ 4 * (L / L2) := by
    have h1 := card_primeFactors_le_four_log_div_log2_m119 (m := remRadTE T E (x * y)) hL3
      (by rwa [rad_remRadTE])
    rw [remRadTE_primeFactors] at h1
    linarith only [h1, show 4 * L / L2 = 4 * (L / L2) by ring]
  have hn_le_nat : n ≤ m_hi + 2 * S_TK := by
    have h1 := (bundledBasisTL_properties (T := T) (E := E) hx hy hcop).2.2.2.2
    omega
  have hn_le_sum : (n : ℝ) ≤ 4 * (L / L2) + 2 * (S_TK : ℝ) := by
    have h1 : (n : ℝ) ≤ (m_hi : ℝ) + 2 * (S_TK : ℝ) := by exact_mod_cast hn_le_nat
    linarith only [h1, hm_hi_le]
  have hlogn_pos : 0 < Real.log ((n : ℝ) + 2) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h12_le : (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤
      Real.exp (4000 * E_sub) * Real.exp (4000 * uTK) := by
    rw [← Real.exp_add, ← Real.log_le_iff_le_exp (mul_pos (by positivity) (pow_pos hlogn_pos _)),
        Real.log_mul (by positivity) (pow_pos hlogn_pos _).ne', Real.log_pow, Real.log_pow]
    push_cast
    have hlog2_le : Real.log 2 ≤ 0.70 := by linarith only [Real.log_two_lt_d9]
    have h1_lin : (450 * (n : ℝ) + 130) * Real.log 2 ≤ 315 * (n : ℝ) + 91 := by
      have := mul_le_mul_of_nonneg_left hlog2_le (show (0 : ℝ) ≤ 450 * (n : ℝ) + 130 by positivity)
      linarith only [this]
    by_cases hcase : 2 * (S_TK : ℝ) ≤ 4 * (L / L2)
    · have hn_le8 : (n : ℝ) ≤ 8 * (L / L2) := by linarith only [hn_le_sum, hcase]
      have hn2_le : (n : ℝ) + 2 ≤ L ^ (3 : ℕ) := by
        have hn8L : (n : ℝ) ≤ 8 * L :=
          le_trans hn_le8 (mul_le_mul_of_nonneg_left (div_le_self hL_pos.le hL2_gt1.le) (by norm_num))
        have hL2_ge9 : 9 ≤ L ^ (2 : ℕ) := by nlinarith only [hL3]
        nlinarith only [hn8L, hL2_ge9, hL3]
      have hlogn_le : Real.log ((n : ℝ) + 2) ≤ 3 * L2 := by
        have h1 := Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) n]) hn2_le
        rw [Real.log_pow, Nat.cast_ofNat, ← hL2_eq] at h1; exact h1
      have hll_le : Real.log (Real.log ((n : ℝ) + 2)) ≤ 2 * L3 := by
        have h1 := Real.log_le_log hlogn_pos hlogn_le
        rw [Real.log_mul (by norm_num) (by linarith only [hL2_gt1])] at h1
        have hlogL2 : Real.log L2 ≤ L3 := by dsimp only [L3, log3R]; exact Real.log_le_log (by linarith only [hL2_gt1]) (le_max_right 3 L2)
        have hlog3_le : Real.log 3 ≤ L3 := by dsimp only [L3, log3R]; exact Real.log_le_log (by norm_num) (le_max_left 3 L2)
        linarith only [h1, hlogL2, hlog3_le]
      have hterm2 : 4 * (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) ≤ 64 * E_sub := by
        by_cases hll : 0 ≤ Real.log (Real.log ((n : ℝ) + 2))
        · calc 4 * (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2))
              ≤ (32 * (L / L2)) * (2 * L3) := mul_le_mul (by linarith only [hn_le8]) hll_le hll (by positivity)
            _ = 64 * E_sub := by dsimp only [E_sub]; ring
        · push Not at hll
          exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hll.le) (by positivity)
      linarith only [h1_lin, hn_le8, hLdiv_le_E, hE_ge1, hterm2, huTK_ge1]
    · push Not at hcase
      have hn_le8S : (n : ℝ) ≤ 8 * (S_TK : ℝ) := by linarith only [hn_le_sum, hcase, hS_r]
      have hn2_le : (n : ℝ) + 2 ≤ ((S_TK : ℝ) + 2) ^ (3 : ℕ) := by
        have hS2 : 0 ≤ (S_TK : ℝ) ^ 2 := sq_nonneg _
        have hS3 : 0 ≤ (S_TK : ℝ) ^ 3 := by positivity
        nlinarith only [hn_le8S, hS_r, hS2, hS3]
      have hlogn_le : Real.log ((n : ℝ) + 2) ≤ 3 * Real.log ((S_TK : ℝ) + 2) := by
        have h1 := Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) n]) hn2_le
        rw [Real.log_pow, Nat.cast_ofNat] at h1; exact h1
      have hll_le : Real.log (Real.log ((n : ℝ) + 2)) ≤ 3 * Real.log ((S_TK : ℝ) + 2) := by
        have h1 := Real.log_le_log hlogn_pos hlogn_le
        rw [Real.log_mul (by norm_num) (by linarith only [hlogS2_ge1])] at h1
        have hlog3 : Real.log 3 ≤ 1.2 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.2) 5
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h
          have := Real.log_le_log (by norm_num) (by linarith only [h] : (3 : ℝ) ≤ Real.exp 1.2)
          rwa [Real.log_exp] at this
        have hloglog : Real.log (Real.log ((S_TK : ℝ) + 2)) ≤ Real.log ((S_TK : ℝ) + 2) := by
          have := Real.log_le_sub_one_of_pos (by linarith only [hlogS2_ge1] : 0 < Real.log ((S_TK : ℝ) + 2))
          linarith only [this]
        linarith only [h1, hlog3, hloglog, hlogS2_ge1]
      have hterm2 : 4 * (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) ≤ 96 * uTK := by
        by_cases hll : 0 ≤ Real.log (Real.log ((n : ℝ) + 2))
        · calc 4 * (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2))
              ≤ (32 * (S_TK : ℝ)) * (3 * Real.log ((S_TK : ℝ) + 2)) :=
                mul_le_mul (by linarith only [hn_le8S]) hll_le hll (by positivity)
            _ = 96 * uTK := by dsimp only [uTK]; ring
        · push Not at hll
          exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hll.le) (by positivity)
      linarith only [h1_lin, hn_le8S, hS_le_uTK, huTK_ge1, hterm2, hE_ge1]
  have hprod_hi_le : (∏ p ∈ remPrimesTE T E (x * y), Real.log (p : ℝ)) ≤ Real.exp (2000 * E_sub) := by
    have hpre := c_exp_baker_prefactor_subpoly (m := remRadTE T E (x * y)) hL3 (by rwa [rad_remRadTE])
    dsimp only at hpre; rw [remRadTE_primeFactors] at hpre
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * m_hi + 130) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (Real.log ((m_hi : ℝ) + 2)) ^ (4 * m_hi) := by
      by_cases hm0 : m_hi = 0
      · simp [hm0]
      · exact one_le_pow₀ (le_trans log_three_ge_one_m119
          (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ m_hi + 2))))
    have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * m_hi + 130) * (Real.log ((m_hi : ℝ) + 2)) ^ (4 * m_hi) := by
      nlinarith only [h1, h2]
    have hprod_nn : 0 ≤ ∏ p ∈ remPrimesTE T E (x * y), Real.log (p : ℝ) :=
      Finset.prod_nonneg fun p hp =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le)
    nlinarith only [hpre, h12, hprod_nn]
  have hLR_ge1 : 1 ≤ Real.log ((R : ℝ) + 2) := by
    have hR1 : 1 ≤ R := le_trans (rad_pos _) hrad_le
    exact le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R + 2)))
  have hprod_B : (∏ q ∈ bundledBasisTL T E x y, Real.log (q : ℝ)) ≤
      (Real.log ((R : ℝ) + 2)) ^ (2 * S_TK) * (∏ p ∈ remPrimesTE T E (x * y), Real.log (p : ℝ)) := by
    have h1 := bundledBasisTL_prod_log_le (T := T) (E := E) hx hy hcop hrad_le
    have hpow : (Real.log ((R : ℝ) + 2)) ^ (2 * (T + E.card)) ≤ (Real.log ((R : ℝ) + 2)) ^ (2 * S_TK) :=
      pow_le_pow_right₀ hLR_ge1 (by omega)
    have hprod_nn : 0 ≤ ∏ p ∈ remPrimesTE T E (x * y), Real.log (p : ℝ) :=
      Finset.prod_nonneg fun p hp =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le)
    exact le_trans h1 (mul_le_mul_of_nonneg_right hpow hprod_nn)
  have hprod_B_nn : 0 ≤ ∏ q ∈ bundledBasisTL T E x y, Real.log (q : ℝ) :=
    Finset.prod_nonneg fun q hq =>
      Real.log_nonneg (by have := (bundledBasisTL_properties hx hy hcop).1 q hq; exact_mod_cast (by omega : 1 ≤ q))
  have hLR_pow_nn : 0 ≤ (Real.log ((R : ℝ) + 2)) ^ (2 * S_TK) := by positivity
  calc (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
          (∏ q ∈ bundledBasisTL T E x y, Real.log (q : ℝ))
      ≤ (Real.exp (4000 * E_sub) * Real.exp (4000 * uTK)) *
          ((Real.log ((R : ℝ) + 2)) ^ (2 * S_TK) * Real.exp (2000 * E_sub)) :=
        mul_le_mul h12_le (le_trans hprod_B (mul_le_mul_of_nonneg_left hprod_hi_le hLR_pow_nn))
          hprod_B_nn (by positivity)
    _ = (Real.exp (4000 * E_sub) * Real.exp (2000 * E_sub)) * Real.exp (4000 * uTK) *
          (Real.log ((R : ℝ) + 2)) ^ (2 * S_TK) := by ring
    _ = Real.exp (6000 * E_sub) * Real.exp (4000 * uTK) * (Real.log ((R : ℝ) + 2)) ^ (2 * S_TK) := by
        rw [← Real.exp_add]; congr 3; ring

end MultiAnchorBundling

/-! ### 2절: 무제약 $p$-진, 아르키메데스 간격, 다중-앵커 전체 합 및 정확 스펙트럼 미니맥스 정리 -/

section MultiAnchorEngines

private lemma log_6010_cube_bound_m119 {E : ℝ} (hE : 1 ≤ E) :
    (64 * 128 : ℝ) * (6010 * E) ^ (3 : ℕ) ≤ Real.exp (120 * E) := by
  have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
  have hc_le : (64 * 128 : ℝ) * 6010 ^ (3 : ℕ) ≤ Real.exp 36 := by
    calc (64 * 128 : ℝ) * 6010 ^ (3 : ℕ) ≤ (2.7 : ℝ) ^ 36 := by norm_num
      _ ≤ (Real.exp 1) ^ 36 := pow_le_pow_left₀ (by norm_num) he27 36
      _ = Real.exp 36 := by rw [← Real.exp_natCast_mul]; norm_num
  have hE3 : E ^ (3 : ℕ) ≤ Real.exp (3 * E) := by
    have h1 : E ≤ Real.exp E := by linarith only [Real.add_one_le_exp E]
    calc E ^ (3 : ℕ) ≤ (Real.exp E) ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith) h1 3
      _ = Real.exp (3 * E) := by rw [← Real.exp_natCast_mul]; norm_num
  calc (64 * 128 : ℝ) * (6010 * E) ^ (3 : ℕ) = ((64 * 128 : ℝ) * 6010 ^ (3 : ℕ)) * E ^ (3 : ℕ) := by ring
    _ ≤ Real.exp 36 * Real.exp (3 * E) := mul_le_mul hc_le hE3 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (36 + 3 * E) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (120 * E) := Real.exp_le_exp.mpr (by linarith only [hE])

private lemma log_4010_cube_bound_m119 {u : ℝ} (hu : 1 ≤ u) :
    (4010 * u) ^ (3 : ℕ) ≤ Real.exp (100 * u) := by
  have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
  have hc_le : (4010 : ℝ) ^ (3 : ℕ) ≤ Real.exp 26 := by
    calc (4010 : ℝ) ^ (3 : ℕ) ≤ (2.7 : ℝ) ^ 26 := by norm_num
      _ ≤ (Real.exp 1) ^ 26 := pow_le_pow_left₀ (by norm_num) he27 26
      _ = Real.exp 26 := by rw [← Real.exp_natCast_mul]; norm_num
  have hu3 : u ^ (3 : ℕ) ≤ Real.exp (3 * u) := by
    have h1 : u ≤ Real.exp u := by linarith only [Real.add_one_le_exp u]
    calc u ^ (3 : ℕ) ≤ (Real.exp u) ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith) h1 3
      _ = Real.exp (3 * u) := by rw [← Real.exp_natCast_mul]; norm_num
  calc (4010 * u) ^ (3 : ℕ) = (4010 : ℝ) ^ (3 : ℕ) * u ^ (3 : ℕ) := by ring
    _ ≤ Real.exp 26 * Real.exp (3 * u) := mul_le_mul hc_le hu3 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (26 + 3 * u) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (100 * u) := Real.exp_le_exp.mpr (by linarith only [hu])

private lemma log_1536k_sq_bound_m119 {E : ℝ} (hE : 1 ≤ E) :
    (6000 * 16 * 16 : ℝ) * (6010 * E) ^ (2 : ℕ) ≤ Real.exp (110 * E) := by
  have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
  have hc_le : (6000 * 16 * 16 : ℝ) * 6010 ^ (2 : ℕ) ≤ Real.exp 34 := by
    calc (6000 * 16 * 16 : ℝ) * 6010 ^ (2 : ℕ) ≤ (2.7 : ℝ) ^ 34 := by norm_num
      _ ≤ (Real.exp 1) ^ 34 := pow_le_pow_left₀ (by norm_num) he27 34
      _ = Real.exp 34 := by rw [← Real.exp_natCast_mul]; norm_num
  have hE2 : E ^ (2 : ℕ) ≤ Real.exp (2 * E) := by
    have h1 : E ≤ Real.exp E := by linarith only [Real.add_one_le_exp E]
    calc E ^ (2 : ℕ) ≤ (Real.exp E) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith) h1 2
      _ = Real.exp (2 * E) := by rw [← Real.exp_natCast_mul]; norm_num
  calc (6000 * 16 * 16 : ℝ) * (6010 * E) ^ (2 : ℕ) = ((6000 * 16 * 16 : ℝ) * 6010 ^ (2 : ℕ)) * E ^ (2 : ℕ) := by ring
    _ ≤ Real.exp 34 * Real.exp (2 * E) := mul_le_mul hc_le hE2 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (34 + 2 * E) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (110 * E) := Real.exp_le_exp.mpr (by linarith only [hE])

private lemma W_bound_TL_m119 {S_TK : ℕ} {E_sub L_R M : ℝ}
    (hS : 1 ≤ S_TK) (hE : 1 ≤ E_sub) (hLR : 1 ≤ L_R) (hM : 2 ≤ M) :
    let uTK : ℝ := (S_TK : ℝ) * Real.log ((S_TK : ℝ) + 2)
    let P_pref : ℝ := Real.exp (6000 * E_sub) * Real.exp (4000 * uTK) * L_R ^ (2 * S_TK)
    let N_bd : ℝ := 4 * E_sub + 2 * (S_TK : ℝ)
    Real.log (P_pref * M + 2) + N_bd + 4 ≤
      4 * (6010 * E_sub) * (4010 * uTK) * Real.log (L_R + 2) * Real.log (M + 2) := by
  intro uTK P_pref N_bd
  have hS_r : (1 : ℝ) ≤ (S_TK : ℝ) := by exact_mod_cast hS
  have hlogS2_ge1 : 1 ≤ Real.log ((S_TK : ℝ) + 2) :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by linarith only [hS_r]))
  have huTK_ge1 : 1 ≤ uTK := by dsimp only [uTK]; nlinarith only [hS_r, hlogS2_ge1]
  have hS_le_uTK : (S_TK : ℝ) ≤ uTK := by dsimp only [uTK]; nlinarith only [hS_r, hlogS2_ge1]
  have hlogLR_ge1 : 1 ≤ Real.log (L_R + 2) :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by linarith only [hLR]))
  have hlogM_ge1 : 1 ≤ Real.log (M + 2) :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by linarith only [hM]))
  have hP_ge2 : 2 ≤ P_pref := by
    dsimp only [P_pref]
    have h1 : (2 : ℝ) ≤ Real.exp (6000 * E_sub) := by linarith only [Real.add_one_le_exp (6000 * E_sub), hE]
    have h2 : (1 : ℝ) ≤ Real.exp (4000 * uTK) := Real.one_le_exp (by linarith only [huTK_ge1])
    have h3 : (1 : ℝ) ≤ L_R ^ (2 * S_TK) := one_le_pow₀ hLR
    have h12 : (2 : ℝ) ≤ Real.exp (6000 * E_sub) * Real.exp (4000 * uTK) := by nlinarith only [h1, h2]
    nlinarith only [h12, h3]
  have hPM2 : P_pref * M + 2 ≤ 2 * P_pref * M := by nlinarith only [hP_ge2, hM]
  have hlog_PM2 : Real.log (P_pref * M + 2) ≤
      Real.log 2 + 6000 * E_sub + 4000 * uTK + (2 * (S_TK : ℝ)) * Real.log (L_R + 2) + Real.log (M + 2) := by
    have h1 := Real.log_le_log (by positivity) hPM2
    rw [Real.log_mul (by positivity) (by linarith only [hM]),
        Real.log_mul (by norm_num) (by linarith only [hP_ge2])] at h1
    have hlogP : Real.log P_pref = 6000 * E_sub + 4000 * uTK + (2 * (S_TK : ℝ)) * Real.log L_R := by
      dsimp only [P_pref]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
          Real.log_exp, Real.log_exp, Real.log_pow]
      push_cast; ring
    have hlogLR_mono : Real.log L_R ≤ Real.log (L_R + 2) := Real.log_le_log (by linarith only [hLR]) (by linarith)
    have hlogM_mono : Real.log M ≤ Real.log (M + 2) := Real.log_le_log (by linarith only [hM]) (by linarith)
    rw [hlogP] at h1
    have hmul := mul_le_mul_of_nonneg_left hlogLR_mono (show (0 : ℝ) ≤ 2 * (S_TK : ℝ) by positivity)
    linarith only [h1, hmul, hlogM_mono]
  set x1 : ℝ := 6010 * E_sub
  set x2 : ℝ := 4010 * uTK
  set x3 : ℝ := Real.log (L_R + 2)
  set x4 : ℝ := Real.log (M + 2)
  have hx1 : 1 ≤ x1 := by dsimp only [x1]; linarith only [hE]
  have hx2 : 1 ≤ x2 := by dsimp only [x2]; linarith only [huTK_ge1]
  have hsum_le : Real.log (P_pref * M + 2) + N_bd + 4 ≤ x1 + x2 + x2 * x3 + x4 := by
    have hlog2_le : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have h2S_le : (2 * (S_TK : ℝ)) * x3 ≤ x2 * x3 :=
      mul_le_mul_of_nonneg_right (by dsimp only [x2]; linarith only [hS_le_uTK, huTK_ge1]) (by linarith only [hlogLR_ge1])
    dsimp only [N_bd, x1, x2, x4]
    linarith only [hlog_PM2, hlog2_le, h2S_le, hE, hS_le_uTK, huTK_ge1]
  have hprod_ge : ∀ a b c d : ℝ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d →
      a + b + b * c + d ≤ 4 * a * b * c * d := by
    intro a b c d ha hb hc hd
    have hbc : 1 ≤ b * c := by nlinarith
    have hcd : 1 ≤ c * d := by nlinarith
    have hab : 1 ≤ a * b := by nlinarith
    have had : 1 ≤ a * d := by nlinarith
    have hbcd : 1 ≤ b * c * d := by nlinarith
    have h1 : a ≤ a * b * c * d := by nlinarith
    have h2 : b ≤ a * b * c * d := by nlinarith
    have h3 : b * c ≤ a * b * c * d := by nlinarith
    have h4 : d ≤ a * b * c * d := by nlinarith
    linarith
  exact le_trans hsum_le (hprod_ge x1 x2 x3 x4 hx1 hx2 hlogLR_ge1 hlogM_ge1)

/-- **`(T, E)`-아르키메데스 간격 상계 (`c_exp_arch_gap_TL_subpoly`)**:
    `S_TK := T + K`, `E.card ≤ K`이면:
    `log c - log u ≤ exp(6120 * E_sub(R_rem)) * exp(4100 * (S_TK * log(S_TK + 2))) * L_R^(2*S_TK + 1) * (log(max 2 (log c) + 2))^3`. -/
theorem c_exp_arch_gap_TL_subpoly {T K : ℕ} {E : Finset ℕ} {u v c R_rem R : ℕ}
    (hT : 1 ≤ T) (hE_card : E.card ≤ K)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (huv : u ≤ v) (hcop : u.Coprime v) (huvc : u + v = c)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ))
    (hhi_le : remRadTE T E (v * c) ≤ R_rem) (hrad_le : rad (v * c) ≤ R) :
    let S_TK := T + K
    Real.log (c : ℝ) - Real.log (u : ℝ) ≤
      Real.exp (6120 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        Real.exp (4100 * ((S_TK : ℝ) * Real.log ((S_TK : ℝ) + 2))) *
        (Real.log ((R : ℝ) + 2)) ^ (2 * S_TK + 1) *
        (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by
  intro S_TK
  set L := Real.log (R_rem : ℝ)
  set L2 := log2R (R_rem : ℝ)
  set L3 := log3R (R_rem : ℝ)
  set E_sub := L * L3 / L2
  set uTK := (S_TK : ℝ) * Real.log ((S_TK : ℝ) + 2)
  set L_R := Real.log ((R : ℝ) + 2)
  set M := max 2 (Real.log (c : ℝ))
  have hS_pos : 1 ≤ S_TK := by omega
  have hcop_vc : v.Coprime c := by rw [← huvc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := by
    rw [hL2_eq]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) hL3)
    rwa [Real.log_exp] at this
  have hL3_gt1 : 1 < L3 := log3R_gt_one_m119 _
  have hL_div_L2_ge1 : 1 ≤ L / L2 := by
    rw [one_le_div (by linarith only [hL2_gt1])]
    have h1 : L2 ≤ L / 2 := by
      rw [hL2_eq]
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h; linarith only [h, Real.log_two_lt_d9]
    linarith only [h1, hL3]
  have hLdiv_le_E : L / L2 ≤ E_sub := by
    have h1 := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
    linarith only [h1, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  have hE_ge1 : 1 ≤ E_sub := le_trans hL_div_L2_ge1 hLdiv_le_E
  have hS_r : (1 : ℝ) ≤ (S_TK : ℝ) := by exact_mod_cast hS_pos
  have hlogS2_ge1 : 1 ≤ Real.log ((S_TK : ℝ) + 2) :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by linarith only [hS_r]))
  have huTK_ge1 : 1 ≤ uTK := by dsimp only [uTK]; nlinarith only [hS_r, hlogS2_ge1]
  have hR_pos : 1 ≤ R := le_trans (rad_pos _) hrad_le
  have hLR_ge1 : 1 ≤ L_R :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R + 2)))
  have hM_ge2 : 2 ≤ M := le_max_left 2 _
  set P_pref : ℝ := Real.exp (6000 * E_sub) * Real.exp (4000 * uTK) * L_R ^ (2 * S_TK)
  set N_bd : ℝ := 4 * E_sub + 2 * (S_TK : ℝ)
  have hP_ge2 : 2 ≤ P_pref := by
    dsimp only [P_pref]
    have h1 : (2 : ℝ) ≤ Real.exp (6000 * E_sub) := by linarith only [Real.add_one_le_exp (6000 * E_sub), hE_ge1]
    have h2 : (1 : ℝ) ≤ Real.exp (4000 * uTK) := Real.one_le_exp (by linarith only [huTK_ge1])
    have h3 : (1 : ℝ) ≤ L_R ^ (2 * S_TK) := one_le_pow₀ hLR_ge1
    have h12 : (2 : ℝ) ≤ Real.exp (6000 * E_sub) * Real.exp (4000 * uTK) := by nlinarith only [h1, h2]
    nlinarith only [h12, h3]
  have hprops := bundledBasisTL_properties (T := T) (E := E) hv (by omega : 1 ≤ c) hcop_vc
  have hprods := bundledBasisTL_prod_eq (T := T) (E := E) hv (by omega : 1 ≤ c) hcop_vc
  have hpref := c_exp_baker_prefactor_TL_subpoly (T := T) (K := K) (E := E) hT hE_card hv (by omega : 1 ≤ c) hcop_vc hL3 hhi_le hrad_le
  have hcard_le : ((bundledBasisTL T E v c).card : ℝ) ≤ N_bd := by
    have h1 : ((bundledBasisTL T E v c).card : ℝ) ≤
        ((remPrimesTE T E (v * c)).card : ℝ) + 2 * (S_TK : ℝ) := by
      have hn : (bundledBasisTL T E v c).card ≤ (remPrimesTE T E (v * c)).card + 2 * S_TK := by
        have := hprops.2.2.2.2; omega
      exact_mod_cast hn
    have h2 := card_primeFactors_le_four_log_div_log2_m119 (m := remRadTE T E (v * c)) hL3
      (by rwa [rad_remRadTE])
    rw [remRadTE_primeFactors] at h2
    dsimp only [N_bd]
    linarith only [h1, h2, hLdiv_le_E, show 4 * L / L2 = 4 * (L / L2) by ring]
  have harch := arch_gap_power_of_squarefree_basis
    (S := bundledBasisTL T E v c) (v := v) (w := c) (a := 1) (b := 1)
    (ev := bundledExpTE v) (ew := bundledExpTE c) (P_pref := P_pref) (N_bd := N_bd) (H_bd := M)
    hv (by omega) le_rfl le_rfl (by simpa using (by omega : v < c)) (by simpa using (by omega : c ≤ 2 * v))
    hprops.1 hprops.2.1 hprops.2.2.2.1 hprods.1 hprods.2 hP_ge2 hpref hcard_le (by dsimp only [N_bd]; positivity)
    hM_ge2 (by rw [pow_one]; exact le_max_right (2 : ℝ) (Real.log (c : ℝ)))
  simp only [pow_one, show c - v = u by omega] at harch
  have hW := W_bound_TL_m119 hS_pos hE_ge1 hLR_ge1 hM_ge2
  have hW_nn : 0 ≤ Real.log (P_pref * M + 2) + N_bd + 4 := by
    have : 0 ≤ Real.log (P_pref * M + 2) := Real.log_nonneg (by nlinarith only [hP_ge2, hM_ge2])
    dsimp only [N_bd]; positivity
  have hW3 := pow_le_pow_left₀ hW_nn hW 3
  have hLR3 : (Real.log (L_R + 2)) ^ (3 : ℕ) ≤ 64 * L_R := by
    have h1 := log_cube_le_64_sqrt_m119 hLR_ge1
    have h2 : Real.sqrt L_R ≤ L_R := by
      have hsq : Real.sqrt L_R * Real.sqrt L_R = L_R := Real.mul_self_sqrt (by linarith only [hLR_ge1])
      have hge1 : 1 ≤ Real.sqrt L_R := by rw [Real.le_sqrt (by norm_num) (by linarith only [hLR_ge1])]; norm_num; exact hLR_ge1
      nlinarith only [hsq, hge1]
    linarith only [h1, h2]
  have hE_bd := log_6010_cube_bound_m119 hE_ge1
  have hu_bd := log_4010_cube_bound_m119 huTK_ge1
  have hlogM_nn : 0 ≤ Real.log (M + 2) := Real.log_nonneg (by linarith only [hM_ge2])
  calc Real.log (c : ℝ) - Real.log (u : ℝ)
      ≤ 2 * P_pref * (Real.log (P_pref * M + 2) + N_bd + 4) ^ (3 : ℕ) := harch
    _ ≤ 2 * P_pref * (4 * (6010 * E_sub) * (4010 * uTK) * Real.log (L_R + 2) * Real.log (M + 2)) ^ (3 : ℕ) :=
        mul_le_mul_of_nonneg_left hW3 (by positivity)
    _ = P_pref * (128 * (6010 * E_sub) ^ (3 : ℕ)) * (4010 * uTK) ^ (3 : ℕ) *
          (Real.log (L_R + 2)) ^ (3 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by ring
    _ ≤ P_pref * (128 * (6010 * E_sub) ^ (3 : ℕ)) * (4010 * uTK) ^ (3 : ℕ) *
          (64 * L_R) * (Real.log (M + 2)) ^ (3 : ℕ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLR3 (by positivity)) (by positivity)
    _ = P_pref * ((64 * 128 : ℝ) * (6010 * E_sub) ^ (3 : ℕ)) * (4010 * uTK) ^ (3 : ℕ) *
          L_R * (Real.log (M + 2)) ^ (3 : ℕ) := by ring
    _ ≤ P_pref * Real.exp (120 * E_sub) * Real.exp (100 * uTK) * L_R * (Real.log (M + 2)) ^ (3 : ℕ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith only [hLR_ge1])) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hE_bd (by positivity)) hu_bd (by positivity) (by positivity)
    _ = (Real.exp (6000 * E_sub) * Real.exp (120 * E_sub)) * (Real.exp (4000 * uTK) * Real.exp (100 * uTK)) *
          (L_R ^ (2 * S_TK) * L_R) * (Real.log (M + 2)) ^ (3 : ℕ) := by dsimp only [P_pref]; ring
    _ = Real.exp (6120 * E_sub) * Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 1) * (Real.log (M + 2)) ^ (3 : ℕ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← pow_succ]; congr 4 <;> ring

/-- **무제약 `(T, E)`-단일 소인수 $p$-진 상계 (`c_exp_padic_per_prime_TL_subpoly`)**:
    `p ≤ R_rem` 제약이 **전혀 없음!** (`p ≤ R`만 필요, 즉 `p ∣ abc`인 **모든** 소수에서 성립!):
    `v_p(z) * log p ≤ exp(6110 * E_sub(R_rem)) * exp(4100 * (S_TK * log(S_TK + 2))) * p * L_R^(2*S_TK + 2) * (log(max 2 (log M_val) + 2))^2`! -/
theorem c_exp_padic_per_prime_TL_subpoly {T K : ℕ} {E : Finset ℕ} {x y z R_rem R M_val p : ℕ}
    (hT : 1 ≤ T) (hE_card : E.card ≤ K)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ))
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hhi_le : remRadTE T E (x * y) ≤ R_rem) (hp_le_R : p ≤ R) (hrad_le : rad (x * y) ≤ R)
    (hx_le : x ≤ M_val) (hy_le : y ≤ M_val)
    (hrel : x + y = z ∨ x = y + z ∨ y = x + z) (hp_mem : p ∈ z.primeFactors) :
    let S_TK := T + K
    (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
      Real.exp (6110 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        Real.exp (4100 * ((S_TK : ℝ) * Real.log ((S_TK : ℝ) + 2))) * (p : ℝ) *
        (Real.log ((R : ℝ) + 2)) ^ (2 * S_TK + 2) *
        (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ (2 : ℕ) := by
  intro S_TK
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd_z : p ∣ z := Nat.dvd_of_mem_primeFactors hp_mem
  set L := Real.log (R_rem : ℝ)
  set L2 := log2R (R_rem : ℝ)
  set L3 := log3R (R_rem : ℝ)
  set E_sub := L * L3 / L2
  set uTK := (S_TK : ℝ) * Real.log ((S_TK : ℝ) + 2)
  set L_R := Real.log ((R : ℝ) + 2)
  set M := max 2 (Real.log (M_val : ℝ))
  have hS_pos : 1 ≤ S_TK := by omega
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := by
    rw [hL2_eq]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) hL3)
    rwa [Real.log_exp] at this
  have hL3_gt1 : 1 < L3 := log3R_gt_one_m119 _
  have hL_div_L2_ge1 : 1 ≤ L / L2 := by
    rw [one_le_div (by linarith only [hL2_gt1])]
    have h1 : L2 ≤ L / 2 := by
      rw [hL2_eq]
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h; linarith only [h, Real.log_two_lt_d9]
    linarith only [h1, hL3]
  have hLdiv_le_E : L / L2 ≤ E_sub := by
    have h1 := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
    linarith only [h1, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  have hE_ge1 : 1 ≤ E_sub := le_trans hL_div_L2_ge1 hLdiv_le_E
  have hS_r : (1 : ℝ) ≤ (S_TK : ℝ) := by exact_mod_cast hS_pos
  have hlogS2_ge1 : 1 ≤ Real.log ((S_TK : ℝ) + 2) :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by linarith only [hS_r]))
  have huTK_ge1 : 1 ≤ uTK := by dsimp only [uTK]; nlinarith only [hS_r, hlogS2_ge1]
  have hR_pos : 1 ≤ R := le_trans (rad_pos _) hrad_le
  have hLR_ge1 : 1 ≤ L_R :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R + 2)))
  have hM_ge2 : 2 ≤ M := le_max_left 2 _
  set P_pref : ℝ := Real.exp (6000 * E_sub) * Real.exp (4000 * uTK) * L_R ^ (2 * S_TK)
  set N_bd : ℝ := 4 * E_sub + 2 * (S_TK : ℝ)
  have hP_ge2 : 2 ≤ P_pref := by
    dsimp only [P_pref]
    have h1 : (2 : ℝ) ≤ Real.exp (6000 * E_sub) := by linarith only [Real.add_one_le_exp (6000 * E_sub), hE_ge1]
    have h2 : (1 : ℝ) ≤ Real.exp (4000 * uTK) := Real.one_le_exp (by linarith only [huTK_ge1])
    have h3 : (1 : ℝ) ≤ L_R ^ (2 * S_TK) := one_le_pow₀ hLR_ge1
    have h12 : (2 : ℝ) ≤ Real.exp (6000 * E_sub) * Real.exp (4000 * uTK) := by nlinarith only [h1, h2]
    nlinarith only [h12, h3]
  have hprops := bundledBasisTL_properties (T := T) (E := E) hx hy hcop_xy
  have hprods := bundledBasisTL_prod_eq (T := T) (E := E) hx hy hcop_xy
  have hpref := c_exp_baker_prefactor_TL_subpoly (T := T) (K := K) (E := E) hT hE_card hx hy hcop_xy hL3 hhi_le hrad_le
  have hcard_le : ((bundledBasisTL T E x y).card : ℝ) ≤ N_bd := by
    have h1 : ((bundledBasisTL T E x y).card : ℝ) ≤
        ((remPrimesTE T E (x * y)).card : ℝ) + 2 * (S_TK : ℝ) := by
      have hn : (bundledBasisTL T E x y).card ≤ (remPrimesTE T E (x * y)).card + 2 * S_TK := by
        have := hprops.2.2.2.2; omega
      exact_mod_cast hn
    have h2 := card_primeFactors_le_four_log_div_log2_m119 (m := remRadTE T E (x * y)) hL3
      (by rwa [rad_remRadTE])
    rw [remRadTE_primeFactors] at h2
    dsimp only [N_bd]; linarith only [h1, h2, hLdiv_le_E, show 4 * L / L2 = 4 * (L / L2) by ring]
  have hS_nd : ∀ q ∈ bundledBasisTL T E x y, ¬ p ∣ q := fun q hq hdvd => by
    have hp_dvd_xy : p ∣ x * y := dvd_trans hdvd (hprops.2.2.1 q hq)
    exact hp.not_dvd_one ((Nat.Coprime.mul_left hcop_xz hcop_yz) ▸ Nat.dvd_gcd hp_dvd_xy hp_dvd_z)
  have hdvd_rel : ((((p : ℤ) ^ z.factorization p) ∣ ((x : ℤ) ^ 1 - (y : ℤ) ^ 1) ∧ x ^ 1 ≠ y ^ 1) ∨
      ((p : ℤ) ^ z.factorization p) ∣ ((x : ℤ) ^ 1 + (y : ℤ) ^ 1)) := by
    have hpow_dvd_z : (p : ℤ) ^ z.factorization p ∣ (z : ℤ) := by exact_mod_cast Nat.ordProj_dvd z p
    rcases hrel with hadd | hsub1 | hsub2
    · right; rw [pow_one, pow_one]; have hz' : (x : ℤ) + (y : ℤ) = (z : ℤ) := by exact_mod_cast hadd
      rw [hz']; exact hpow_dvd_z
    · left; refine ⟨?_, by simp; omega⟩
      rw [pow_one, pow_one]; have hz' : (x : ℤ) - (y : ℤ) = (z : ℤ) := by omega
      rw [hz']; exact hpow_dvd_z
    · left; refine ⟨?_, by simp; omega⟩
      rw [pow_one, pow_one]; have hz' : (x : ℤ) - (y : ℤ) = -(z : ℤ) := by omega
      rw [hz']; exact dvd_neg.mpr hpow_dvd_z
  have hpadic := padic_val_power_sum_diff_of_squarefree_basis
    (S := bundledBasisTL T E x y) (v := x) (w := y) (a := 1) (b := 1) (ℓ := p) (V := z.factorization p)
    (ev := bundledExpTE x) (ew := bundledExpTE y) (P_pref := P_pref) (N_bd := N_bd) (H_bd := M)
    hx hy hcop_xy le_rfl le_rfl hp hprops.1 hprops.2.1 hprops.2.2.2.1 hS_nd hprods.1 hprods.2
    hP_ge2 hpref hcard_le (by dsimp only [N_bd]; positivity) hM_ge2
    (by rw [pow_one]; exact le_trans (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hx_le)) (le_max_right 2 _))
    (by rw [pow_one]; exact le_trans (Real.log_le_log (by exact_mod_cast hy) (by exact_mod_cast hy_le)) (le_max_right 2 _))
    hdvd_rel
  -- Key trick: `(log p + W_0)^2 ≤ 2*(log p)^2 + 2*W_0^2`, so `1000*(p/log p)*(log p + W_0)^2 ≤ 6000*p*L_R*W_0^2`!
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogp_ge_half : (1 : ℝ) / 2 ≤ Real.log (p : ℝ) := by
    have h1 := Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le : (2 : ℝ) ≤ (p : ℝ))
    linarith only [h1, Real.log_two_gt_d9]
  have hlogp_le_LR : Real.log (p : ℝ) ≤ L_R :=
    Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (by omega : p ≤ R + 2))
  have hlog_pPM : Real.log ((p : ℝ) * P_pref * M + 2) ≤ Real.log (p : ℝ) + Real.log (P_pref * M + 2) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have h1 : (p : ℝ) * P_pref * M + 2 ≤ (p : ℝ) * (P_pref * M + 2) := by nlinarith only [hp2]
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_mul (by positivity) (by positivity)] at h2
  have hW0 := W_bound_TL_m119 hS_pos hE_ge1 hLR_ge1 hM_ge2
  set W_rhs : ℝ := 4 * (6010 * E_sub) * (4010 * uTK) * Real.log (L_R + 2) * Real.log (M + 2)
  have hW_rhs_ge1 : 1 ≤ W_rhs := by
    dsimp only [W_rhs]
    have h1 : 1 ≤ Real.log (L_R + 2) := le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by linarith only [hLR_ge1]))
    have h2 : 1 ≤ Real.log (M + 2) := le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by linarith only [hM_ge2]))
    have h12 : 1 ≤ (6010 * E_sub) * (4010 * uTK) := by nlinarith only [hE_ge1, huTK_ge1]
    have h34 : 1 ≤ Real.log (L_R + 2) * Real.log (M + 2) := by nlinarith only [h1, h2]
    nlinarith only [h12, h34]
  have hWp_nn : 0 ≤ Real.log ((p : ℝ) * P_pref * M + 2) + N_bd + 4 := by
    have hnn : 0 ≤ (p : ℝ) * P_pref * M := by positivity
    have : 0 ≤ Real.log ((p : ℝ) * P_pref * M + 2) := Real.log_nonneg (by linarith only [hnn])
    dsimp only [N_bd]; positivity
  have hWp_sq : (Real.log ((p : ℝ) * P_pref * M + 2) + N_bd + 4) ^ (2 : ℕ) ≤
      2 * (Real.log (p : ℝ)) ^ (2 : ℕ) + 2 * W_rhs ^ (2 : ℕ) := by
    have h1 : Real.log ((p : ℝ) * P_pref * M + 2) + N_bd + 4 ≤ Real.log (p : ℝ) + W_rhs := by
      linarith only [hlog_pPM, hW0]
    have h2 := pow_le_pow_left₀ hWp_nn h1 2
    have h3 : (Real.log (p : ℝ) + W_rhs) ^ (2 : ℕ) ≤ 2 * (Real.log (p : ℝ)) ^ (2 : ℕ) + 2 * W_rhs ^ (2 : ℕ) := by
      have : 0 ≤ (Real.log (p : ℝ) - W_rhs) ^ (2 : ℕ) := sq_nonneg _
      linarith only [this, show (Real.log (p : ℝ) + W_rhs) ^ (2 : ℕ) + (Real.log (p : ℝ) - W_rhs) ^ (2 : ℕ) =
        2 * (Real.log (p : ℝ)) ^ (2 : ℕ) + 2 * W_rhs ^ (2 : ℕ) by ring]
    exact le_trans h2 h3
  have hkey_p : 1000 * ((p : ℝ) / Real.log (p : ℝ)) * (Real.log ((p : ℝ) * P_pref * M + 2) + N_bd + 4) ^ (2 : ℕ) ≤
      6000 * (p : ℝ) * L_R * W_rhs ^ (2 : ℕ) := by
    have ht1 : 1000 * ((p : ℝ) / Real.log (p : ℝ)) * (2 * (Real.log (p : ℝ)) ^ (2 : ℕ)) ≤ 2000 * (p : ℝ) * L_R * W_rhs ^ (2 : ℕ) := by
      have heq : 1000 * ((p : ℝ) / Real.log (p : ℝ)) * (2 * (Real.log (p : ℝ)) ^ (2 : ℕ)) = 2000 * (p : ℝ) * Real.log (p : ℝ) := by
        field_simp [hlogp_pos.ne']; ring
      rw [heq]
      have hW2 : 1 ≤ W_rhs ^ (2 : ℕ) := one_le_pow₀ hW_rhs_ge1
      have h1 : 2000 * (p : ℝ) * Real.log (p : ℝ) ≤ 2000 * (p : ℝ) * L_R :=
        mul_le_mul_of_nonneg_left hlogp_le_LR (by positivity)
      exact le_trans h1 (le_mul_of_one_le_right (by positivity) hW2)
    have ht2 : 1000 * ((p : ℝ) / Real.log (p : ℝ)) * (2 * W_rhs ^ (2 : ℕ)) ≤ 4000 * (p : ℝ) * L_R * W_rhs ^ (2 : ℕ) := by
      have h1 : (p : ℝ) / Real.log (p : ℝ) ≤ 2 * (p : ℝ) := by
        have h := div_le_div_of_nonneg_left (Nat.cast_nonneg p) (by norm_num) hlogp_ge_half
        linarith only [h, show (p : ℝ) / (1 / 2) = 2 * (p : ℝ) by ring]
      have h2 : 1000 * ((p : ℝ) / Real.log (p : ℝ)) * (2 * W_rhs ^ (2 : ℕ)) ≤ 4000 * (p : ℝ) * W_rhs ^ (2 : ℕ) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * W_rhs ^ (2 : ℕ) by positivity)) (by norm_num : (0 : ℝ) ≤ 1000)
        linarith only [this, show 1000 * (2 * (p : ℝ) * (2 * W_rhs ^ (2 : ℕ))) = 4000 * (p : ℝ) * W_rhs ^ (2 : ℕ) by ring,
          show 1000 * ((p : ℝ) / Real.log (p : ℝ) * (2 * W_rhs ^ (2 : ℕ))) = 1000 * ((p : ℝ) / Real.log (p : ℝ)) * (2 * W_rhs ^ (2 : ℕ)) by ring]
      have h3 : 4000 * (p : ℝ) * W_rhs ^ (2 : ℕ) ≤ 4000 * (p : ℝ) * L_R * W_rhs ^ (2 : ℕ) := by
        have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (show (0 : ℝ) ≤ 4000 * (p : ℝ) by positivity) hLR_ge1) (sq_nonneg W_rhs)
        exact this
      exact le_trans h2 h3
    calc 1000 * ((p : ℝ) / Real.log (p : ℝ)) * (Real.log ((p : ℝ) * P_pref * M + 2) + N_bd + 4) ^ (2 : ℕ)
        ≤ 1000 * ((p : ℝ) / Real.log (p : ℝ)) * (2 * (Real.log (p : ℝ)) ^ (2 : ℕ) + 2 * W_rhs ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_left hWp_sq (by positivity)
      _ = 1000 * ((p : ℝ) / Real.log (p : ℝ)) * (2 * (Real.log (p : ℝ)) ^ (2 : ℕ)) +
          1000 * ((p : ℝ) / Real.log (p : ℝ)) * (2 * W_rhs ^ (2 : ℕ)) := by ring
      _ ≤ 2000 * (p : ℝ) * L_R * W_rhs ^ (2 : ℕ) + 4000 * (p : ℝ) * L_R * W_rhs ^ (2 : ℕ) := by linarith only [ht1, ht2]
      _ = 6000 * (p : ℝ) * L_R * W_rhs ^ (2 : ℕ) := by ring
  have hLR2 : (Real.log (L_R + 2)) ^ (2 : ℕ) ≤ 16 * L_R := by
    have h1 := log_sq_le_16_rpow_third_m119 hLR_ge1
    have h2 : L_R ^ ((1 : ℝ) / 3) ≤ L_R := by
      conv_rhs => rw [← Real.rpow_one L_R]
      exact Real.rpow_le_rpow_of_exponent_le hLR_ge1 (by norm_num : ((1 : ℝ) / 3) ≤ 1)
    linarith only [h1, h2]
  have hE_bd := log_1536k_sq_bound_m119 hE_ge1
  have hu_bd : (4010 * uTK) ^ (2 : ℕ) ≤ Real.exp (100 * uTK) := by
    have h1 := log_4010_cube_bound_m119 huTK_ge1
    have hge1 : 1 ≤ 4010 * uTK := by linarith only [huTK_ge1]
    exact le_trans (by nlinarith only [hge1] : (4010 * uTK) ^ (2 : ℕ) ≤ (4010 * uTK) ^ (3 : ℕ)) h1
  calc (z.factorization p : ℝ) * Real.log (p : ℝ)
      ≤ 1000 * ((p : ℝ) / Real.log (p : ℝ)) * P_pref * (Real.log ((p : ℝ) * P_pref * M + 2) + N_bd + 4) ^ (2 : ℕ) := hpadic
    _ = P_pref * (1000 * ((p : ℝ) / Real.log (p : ℝ)) * (Real.log ((p : ℝ) * P_pref * M + 2) + N_bd + 4) ^ (2 : ℕ)) := by ring
    _ ≤ P_pref * (6000 * (p : ℝ) * L_R * W_rhs ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left hkey_p (by positivity)
    _ = (p : ℝ) * P_pref * ((6000 * 16 : ℝ) * (6010 * E_sub) ^ (2 : ℕ)) * (4010 * uTK) ^ (2 : ℕ) *
          L_R * (Real.log (L_R + 2)) ^ (2 : ℕ) * (Real.log (M + 2)) ^ (2 : ℕ) := by dsimp only [W_rhs]; ring
    _ ≤ (p : ℝ) * P_pref * ((6000 * 16 : ℝ) * (6010 * E_sub) ^ (2 : ℕ)) * (4010 * uTK) ^ (2 : ℕ) *
          L_R * (16 * L_R) * (Real.log (M + 2)) ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLR2 (by positivity)) (sq_nonneg _)
    _ = (p : ℝ) * P_pref * ((6000 * 16 * 16 : ℝ) * (6010 * E_sub) ^ (2 : ℕ)) * (4010 * uTK) ^ (2 : ℕ) *
          L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (2 : ℕ) := by ring
    _ ≤ (p : ℝ) * P_pref * Real.exp (110 * E_sub) * Real.exp (100 * uTK) * L_R ^ (2 : ℕ) * (Real.log (M + 2)) ^ (2 : ℕ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg L_R)) (sq_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hE_bd (by positivity)) hu_bd (sq_nonneg _) (by positivity)
    _ = (Real.exp (6000 * E_sub) * Real.exp (110 * E_sub)) * (Real.exp (4000 * uTK) * Real.exp (100 * uTK)) *
          (p : ℝ) * (L_R ^ (2 * S_TK) * L_R ^ (2 : ℕ)) * (Real.log (M + 2)) ^ (2 : ℕ) := by dsimp only [P_pref]; ring
    _ = Real.exp (6110 * E_sub) * Real.exp (4100 * uTK) * (p : ℝ) * L_R ^ (2 * S_TK + 2) * (Real.log (M + 2)) ^ (2 : ℕ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← pow_add]; congr 5 <;> ring

/-- 임의의 소수 `p ∈ (a * b * c).primeFactors`에 대한 `(T, E)`-단일 소인수 3-방향 디스패치 상계. -/
theorem c_exp_padic_per_prime_abc_TL_subpoly {T K : ℕ} {E : Finset ℕ} {a b c R_rem p : ℕ}
    (hT : 1 ≤ T) (hE_card : E.card ≤ K)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ))
    (hhi_le : remRadTE T E (a * b * c) ≤ R_rem)
    (hp_mem : p ∈ (a * b * c).primeFactors) :
    let S_TK := T + K
    ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
      Real.exp (6110 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        Real.exp (4100 * ((S_TK : ℝ) * Real.log ((S_TK : ℝ) + 2))) * (p : ℝ) *
        (Real.log ((rad (a * b * c) : ℝ) + 2)) ^ (2 * S_TK + 2) *
        (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (2 : ℕ) := by
  intro S_TK
  set R := rad (a * b * c)
  have hc1 : 1 ≤ c := by omega
  have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_le_R : p ≤ R := Nat.le_of_dvd (rad_pos _) (Finset.dvd_prod_of_mem id hp_mem)
  have hpdvd : p ∣ a * b * c := Nat.dvd_of_mem_primeFactors hp_mem
  rcases hp.dvd_mul.mp hpdvd with hp_ab | hp_c
  · rcases hp.dvd_mul.mp hp_ab with hp_a | hp_b
    · have hp_nb : ¬ p ∣ b := fun h => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_a h)
      have hp_nc : ¬ p ∣ c := fun h => hp.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd hp_a h)
      have hfeq : (a * b * c).factorization p = a.factorization p := by
        rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hp_nb, Nat.factorization_eq_zero_of_not_dvd hp_nc]
      rw [hfeq]
      have hhi_cb : remRadTE T E (c * b) ≤ R_rem := by
        have h1 := remRadTE_le_mul_of_coprime (T := T) (E := E) (Nat.mul_pos hc1 hb) ha
          (Nat.Coprime.mul_left hcop_ac.symm hcop.symm)
        rw [show (c * b) * a = a * b * c by ring] at h1; exact le_trans h1 hhi_le
      exact c_exp_padic_per_prime_TL_subpoly (T := T) (K := K) (E := E) (x := c) (y := b) (z := a) (R_rem := R_rem) (R := R) (M_val := c) (p := p)
        hT hE_card hc1 hb ha hL3 hcop_bc.symm hcop_ac.symm hcop.symm hhi_cb hp_le_R
        (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono ⟨a, by ring⟩ (by positivity))))
        le_rfl (by omega) (Or.inr (Or.inl (by omega))) (Nat.mem_primeFactors.mpr ⟨hp, hp_a, by omega⟩)
    · have hp_na : ¬ p ∣ a := fun h => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h hp_b)
      have hp_nc : ¬ p ∣ c := fun h => hp.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hp_b h)
      have hfeq : (a * b * c).factorization p = b.factorization p := by
        rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nc]
      rw [hfeq]
      have hhi_ca : remRadTE T E (c * a) ≤ R_rem := by
        have h1 := remRadTE_le_mul_of_coprime (T := T) (E := E) (Nat.mul_pos hc1 ha) hb
          (Nat.Coprime.mul_left hcop_bc.symm hcop)
        rw [show (c * a) * b = a * b * c by ring] at h1; exact le_trans h1 hhi_le
      exact c_exp_padic_per_prime_TL_subpoly (T := T) (K := K) (E := E) (x := c) (y := a) (z := b) (R_rem := R_rem) (R := R) (M_val := c) (p := p)
        hT hE_card hc1 ha hb hL3 hcop_ac.symm hcop_bc.symm hcop hhi_ca hp_le_R
        (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono ⟨b, by ring⟩ (by positivity))))
        le_rfl (by omega) (Or.inr (Or.inl (by omega))) (Nat.mem_primeFactors.mpr ⟨hp, hp_b, by omega⟩)
  · have hp_na : ¬ p ∣ a := fun h => hp.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hp_c)
    have hp_nb : ¬ p ∣ b := fun h => hp.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hp_c)
    have hfeq : (a * b * c).factorization p = c.factorization p := by
      rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (by omega), Nat.factorization_mul (by omega) (by omega)]
      simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nb]
    rw [hfeq]
    have hhi_ab : remRadTE T E (a * b) ≤ R_rem :=
      le_trans (remRadTE_le_mul_of_coprime (T := T) (E := E) (Nat.mul_pos ha hb) hc1 (Nat.Coprime.mul_left hcop_ac hcop_bc)) hhi_le
    exact c_exp_padic_per_prime_TL_subpoly (T := T) (K := K) (E := E) (x := a) (y := b) (z := c) (R_rem := R_rem) (R := R) (M_val := c) (p := p)
      hT hE_card ha hb hc1 hL3 hcop hcop_ac hcop_bc hhi_ab hp_le_R
      (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono ⟨c, by ring⟩ (by positivity))))
      (by omega) (by omega) (Or.inl habc) (Nat.mem_primeFactors.mpr ⟨hp, hp_c, by omega⟩)

/-- **`(T, E)`-평활 고지수 소인수 부분합 상계 (`c_exp_smooth_high_part_TL_subpoly`)**. -/
theorem c_exp_smooth_high_part_TL_subpoly {T K : ℕ} {E : Finset ℕ} {a b c R_rem : ℕ} {Q : ℝ}
    (hT : 1 ≤ T) (hE_card : E.card ≤ K)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ)) (hhi_le : remRadTE T E (a * b * c) ≤ R_rem) (hQ : 0 ≤ Q) :
    let S_TK := T + K
    (∑ p ∈ (remPrimesTE T E (a * b * c)).filter (fun p : ℕ => (p : ℝ) ≤ Q),
      ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) ≤
      Real.exp (6120 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        Real.exp (4100 * ((S_TK : ℝ) * Real.log ((S_TK : ℝ) + 2))) * Q *
        (Real.log ((rad (a * b * c) : ℝ) + 2)) ^ (2 * S_TK + 2) *
        (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by
  intro S_TK
  set R := rad (a * b * c)
  set L := Real.log (R_rem : ℝ)
  set L2 := log2R (R_rem : ℝ)
  set L3 := log3R (R_rem : ℝ)
  set E_sub := L * L3 / L2
  set uTK := (S_TK : ℝ) * Real.log ((S_TK : ℝ) + 2)
  set L_R := Real.log ((R : ℝ) + 2)
  set M := max 2 (Real.log (c : ℝ))
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := by
    rw [hL2_eq]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) hL3)
    rwa [Real.log_exp] at this
  have hL3_gt1 : 1 < L3 := log3R_gt_one_m119 _
  have hL_div_L2_ge1 : 1 ≤ L / L2 := by
    rw [one_le_div (by linarith only [hL2_gt1])]
    have h1 : L2 ≤ L / 2 := by
      rw [hL2_eq]
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h; linarith only [h, Real.log_two_lt_d9]
    linarith only [h1, hL3]
  have hE_ge1 : 1 ≤ E_sub := by
    have h1 := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
    linarith only [h1, hL_div_L2_ge1, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  have hlogM_ge1 : 1 ≤ Real.log (M + 2) :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))]))
  have hsq_le_cube : (Real.log (M + 2)) ^ (2 : ℕ) ≤ (Real.log (M + 2)) ^ (3 : ℕ) := by nlinarith only [hlogM_ge1]
  have hLR_nn : 0 ≤ L_R := Real.log_nonneg (by exact_mod_cast (by have := rad_pos (a * b * c); omega : 1 ≤ R + 2))
  set S_sm := (remPrimesTE T E (a * b * c)).filter (fun p : ℕ => (p : ℝ) ≤ Q)
  have hcard_le : (S_sm.card : ℝ) ≤ 4 * E_sub := by
    have h1 : S_sm.card ≤ (remPrimesTE T E (a * b * c)).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 := card_primeFactors_le_four_log_div_log2_m119 (m := remRadTE T E (a * b * c)) hL3 (by rwa [rad_remRadTE])
    rw [remRadTE_primeFactors] at h2
    have h3 : 4 * L / L2 ≤ 4 * E_sub := by
      have := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ 4 * L / L2 by positivity)
      linarith only [this, show 4 * L / L2 * L3 = 4 * E_sub by dsimp only [E_sub]; ring]
    exact le_trans (by exact_mod_cast h1) (le_trans h2 h3)
  have h4E_le : 4 * E_sub ≤ Real.exp (10 * E_sub) := by
    have := Real.add_one_le_exp (10 * E_sub); linarith only [this, hE_ge1]
  calc ∑ p ∈ S_sm, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)
      ≤ ∑ _p ∈ S_sm, (Real.exp (6110 * E_sub) * Real.exp (4100 * uTK) * Q * L_R ^ (2 * S_TK + 2) * (Real.log (M + 2)) ^ (3 : ℕ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have h1 := c_exp_padic_per_prime_abc_TL_subpoly (T := T) (K := K) (E := E) hT hE_card ha hb hcop habc hL3 hhi_le
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        have hpQ : (p : ℝ) ≤ Q := (Finset.mem_filter.mp hp).2
        have h2a : Real.exp (6110 * E_sub) * Real.exp (4100 * uTK) * (p : ℝ) ≤
            Real.exp (6110 * E_sub) * Real.exp (4100 * uTK) * Q :=
          mul_le_mul_of_nonneg_left hpQ (by positivity)
        have h2b : Real.exp (6110 * E_sub) * Real.exp (4100 * uTK) * (p : ℝ) * L_R ^ (2 * S_TK + 2) ≤
            Real.exp (6110 * E_sub) * Real.exp (4100 * uTK) * Q * L_R ^ (2 * S_TK + 2) :=
          mul_le_mul_of_nonneg_right h2a (by positivity)
        exact le_trans h1 (mul_le_mul h2b hsq_le_cube (sq_nonneg _) (by positivity))
    _ = (S_sm.card : ℝ) * (Real.exp (6110 * E_sub) * Real.exp (4100 * uTK) * Q * L_R ^ (2 * S_TK + 2) * (Real.log (M + 2)) ^ (3 : ℕ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (10 * E_sub) * (Real.exp (6110 * E_sub) * Real.exp (4100 * uTK) * Q * L_R ^ (2 * S_TK + 2) * (Real.log (M + 2)) ^ (3 : ℕ)) :=
        mul_le_mul_of_nonneg_right (le_trans hcard_le h4E_le) (by positivity)
    _ = (Real.exp (10 * E_sub) * Real.exp (6110 * E_sub)) * Real.exp (4100 * uTK) * Q * L_R ^ (2 * S_TK + 2) * (Real.log (M + 2)) ^ (3 : ℕ) := by ring
    _ = Real.exp (6120 * E_sub) * Real.exp (4100 * uTK) * Q * L_R ^ (2 * S_TK + 2) * (Real.log (M + 2)) ^ (3 : ℕ) := by
        rw [← Real.exp_add]; congr 5; ring

/-- **다중-앵커 준위 전체 합 상계 (`c_exp_multiAnchor_levels_sum_TL_subpoly`)**:
    임의의 앵커 집합 `L_anc ⊆ (a * b * c).primeFactors` (`K = L_anc.card`, `Q = anchorMax L_anc`,
    `E = anchorLevels L_anc (a * b * c)`)에 속한 **모든** 준위의 **모든** 소인수 합이 단번에 제압된다:
    `∑_{p ∈ primeFactors(abc), v_p ∈ E} v_p(abc) log p`
    `≤ exp(6120 * E_sub(R_rem)) * exp(4100 * (S_TK * log(S_TK + 2))) * Q * L_R^(2*S_TK + 3) * (log(max 2 (log c) + 2))^3`!
    (앞에 `K` 배수조차 붙지 않음!) -/
theorem c_exp_multiAnchor_levels_sum_TL_subpoly {T a b c R_rem : ℕ} {L_anc : Finset ℕ}
    (hT : 1 ≤ T) (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hL_sub : L_anc ⊆ (a * b * c).primeFactors)
    (hL3 : 3 ≤ Real.log (R_rem : ℝ))
    (hhi_le : remRadTE T (anchorLevels L_anc (a * b * c)) (a * b * c) ≤ R_rem) :
    let E := anchorLevels L_anc (a * b * c)
    let S_TK := T + L_anc.card
    let Q := anchorMax L_anc
    (∑ p ∈ (a * b * c).primeFactors.filter (fun p => (a * b * c).factorization p ∈ E),
      ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) ≤
      Real.exp (6120 * (Real.log (R_rem : ℝ) * log3R (R_rem : ℝ) / log2R (R_rem : ℝ))) *
        Real.exp (4100 * ((S_TK : ℝ) * Real.log ((S_TK : ℝ) + 2))) * (Q : ℝ) *
        (Real.log ((rad (a * b * c) : ℝ) + 2)) ^ (2 * S_TK + 3) *
        (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ (3 : ℕ) := by
  intro E S_TK Q
  set R := rad (a * b * c)
  set L := Real.log (R_rem : ℝ)
  set L2 := log2R (R_rem : ℝ)
  set L3 := log3R (R_rem : ℝ)
  set E_sub := L * L3 / L2
  set uTK := (S_TK : ℝ) * Real.log ((S_TK : ℝ) + 2)
  set L_R := Real.log ((R : ℝ) + 2)
  set M := max 2 (Real.log (c : ℝ))
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := by
    rw [hL2_eq]
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) hL3)
    rwa [Real.log_exp] at this
  have hL3_gt1 : 1 < L3 := log3R_gt_one_m119 _
  have hL_div_L2_ge1 : 1 ≤ L / L2 := by
    rw [one_le_div (by linarith only [hL2_gt1])]
    have h1 : L2 ≤ L / 2 := by
      rw [hL2_eq]
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h; linarith only [h, Real.log_two_lt_d9]
    linarith only [h1, hL3]
  have hE_ge1 : 1 ≤ E_sub := by
    have h1 := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
    linarith only [h1, hL_div_L2_ge1, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  have hlogM_ge1 : 1 ≤ Real.log (M + 2) :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by linarith only [le_max_left (2 : ℝ) (Real.log (c : ℝ))]))
  have hsq_le_cube : (Real.log (M + 2)) ^ (2 : ℕ) ≤ (Real.log (M + 2)) ^ (3 : ℕ) := by nlinarith only [hlogM_ge1]
  have hLR_nn : 0 ≤ L_R := Real.log_nonneg (by exact_mod_cast (by have := rad_pos (a * b * c); omega : 1 ≤ R + 2))
  have hE_card : E.card ≤ L_anc.card := anchorLevels_card_le L_anc (a * b * c)
  -- Uniform bound on EVERY `v_p(abc)` with `v_p(abc) ∈ E`!
  set V_max : ℝ := Real.exp (6120 * E_sub) * Real.exp (4100 * uTK) * (Q : ℝ) * L_R ^ (2 * S_TK + 2) * (Real.log (M + 2)) ^ (3 : ℕ)
  have hv_bound : ∀ p ∈ (a * b * c).primeFactors.filter (fun p => (a * b * c).factorization p ∈ E),
      ((a * b * c).factorization p : ℝ) ≤ V_max := by
    intro p hp
    have hmemE : (a * b * c).factorization p ∈ E := (Finset.mem_filter.mp hp).2
    rcases Finset.mem_image.mp hmemE with ⟨ℓ, hℓ_anc, hℓ_eq⟩
    rw [← hℓ_eq]
    have hℓ_pf : ℓ ∈ (a * b * c).primeFactors := hL_sub hℓ_anc
    have hℓ_pr : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ_pf
    have hℓ_le_Q : (ℓ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast le_anchorMax_of_mem hℓ_anc
    have hpad := c_exp_padic_per_prime_abc_TL_subpoly (T := T) (K := L_anc.card) (E := E) hT hE_card ha hb hcop habc hL3 hhi_le hℓ_pf
    have hlogℓ_ge : (1 : ℝ) / 2 ≤ Real.log (ℓ : ℝ) := by
      have h1 := Real.log_le_log (by norm_num) (by exact_mod_cast hℓ_pr.two_le : (2 : ℝ) ≤ (ℓ : ℝ))
      linarith only [h1, Real.log_two_gt_d9]
    have hhalf : ((a * b * c).factorization ℓ : ℝ) * (1 / 2) ≤ ((a * b * c).factorization ℓ : ℝ) * Real.log (ℓ : ℝ) :=
      mul_le_mul_of_nonneg_left hlogℓ_ge (Nat.cast_nonneg _)
    have h2_le : (2 : ℝ) ≤ Real.exp (10 * E_sub) := by linarith only [Real.add_one_le_exp (10 * E_sub), hE_ge1]
    have hQ1 : Real.exp (6110 * E_sub) * Real.exp (4100 * uTK) * (ℓ : ℝ) * L_R ^ (2 * S_TK + 2) ≤
        Real.exp (6110 * E_sub) * Real.exp (4100 * uTK) * (Q : ℝ) * L_R ^ (2 * S_TK + 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_le_Q (by positivity)) (by positivity)
    have hQ2 := mul_le_mul hQ1 hsq_le_cube (sq_nonneg _) (by positivity)
    have hstep : ((a * b * c).factorization ℓ : ℝ) ≤
        2 * (Real.exp (6110 * E_sub) * Real.exp (4100 * uTK) * (Q : ℝ) * L_R ^ (2 * S_TK + 2) * (Real.log (M + 2)) ^ (3 : ℕ)) := by
      linarith only [hhalf, hpad, hQ2]
    calc ((a * b * c).factorization ℓ : ℝ)
        ≤ 2 * (Real.exp (6110 * E_sub) * Real.exp (4100 * uTK) * (Q : ℝ) * L_R ^ (2 * S_TK + 2) * (Real.log (M + 2)) ^ (3 : ℕ)) := hstep
      _ ≤ Real.exp (10 * E_sub) * (Real.exp (6110 * E_sub) * Real.exp (4100 * uTK) * (Q : ℝ) * L_R ^ (2 * S_TK + 2) * (Real.log (M + 2)) ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_right h2_le (by positivity)
      _ = (Real.exp (10 * E_sub) * Real.exp (6110 * E_sub)) * Real.exp (4100 * uTK) * (Q : ℝ) * L_R ^ (2 * S_TK + 2) * (Real.log (M + 2)) ^ (3 : ℕ) := by ring
      _ = V_max := by dsimp only [V_max]; rw [← Real.exp_add]; congr 5; ring
  set S_anc := (a * b * c).primeFactors.filter (fun p => (a * b * c).factorization p ∈ E)
  have hsum_log_le : ∑ p ∈ S_anc, Real.log (p : ℝ) ≤ L_R := by
    rw [← Real.log_prod (fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne')]
    have hprod_le : ∏ p ∈ S_anc, p ≤ R :=
      Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
    exact Real.log_le_log (Finset.prod_pos fun p hp =>
      Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
      (by rw [← Nat.cast_prod]; exact_mod_cast (by omega : ∏ p ∈ S_anc, p ≤ R + 2))
  calc ∑ p ∈ S_anc, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)
      ≤ ∑ p ∈ S_anc, V_max * Real.log (p : ℝ) := Finset.sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_right (hv_bound p hp)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le))
    _ = V_max * ∑ p ∈ S_anc, Real.log (p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ V_max * L_R := mul_le_mul_of_nonneg_left hsum_log_le (by dsimp only [V_max]; positivity)
    _ = Real.exp (6120 * E_sub) * Real.exp (4100 * uTK) * (Q : ℝ) * (L_R ^ (2 * S_TK + 2) * L_R) * (Real.log (M + 2)) ^ (3 : ℕ) := by
        dsimp only [V_max]; ring
    _ = Real.exp (6120 * E_sub) * Real.exp (4100 * uTK) * (Q : ℝ) * L_R ^ (2 * S_TK + 3) * (Real.log (M + 2)) ^ (3 : ℕ) := by
        rw [← pow_succ]

/-- **정리 119.1 (`unconditional_polylog_abc_of_bounded_multiAnchor_radical`)**:
    임의의 상수 $R_0 \ge 1$에 대해 양의 상수 $K_0 > 0$가 존재하여,
    **모든** $T \ge 1$, **모든** 서로소 $a + b = c$, **모든** 앵커 집합 $\mathcal{L} \subseteq (abc).\mathrm{primeFactors}$
    ($K = |\mathcal{L}|$, $Q = \mathrm{anchorMax}(\mathcal{L})$)에서 $R_{>T, \notin \mathcal{E}(\mathcal{L})}(abc) \le R_0$이면:
    $$\log c \le K_0 \cdot Q \cdot (\log(Q + 2))^3 \cdot
      \exp(4200 ((T + K) \log(T + K + 2))) \cdot (\log(R + 2))^{2(T + K) + 4}.$$ -/
theorem unconditional_polylog_abc_of_bounded_multiAnchor_radical (R0 : ℕ) :
    ∃ K0 : ℝ, 0 < K0 ∧
      ∀ (T a b c : ℕ) (L_anc : Finset ℕ), 1 ≤ T → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        L_anc ⊆ (a * b * c).primeFactors →
        remRadTE T (anchorLevels L_anc (a * b * c)) (a * b * c) ≤ R0 →
        let S_TK := T + L_anc.card
        let Q := anchorMax L_anc
        Real.log (c : ℝ) ≤
          K0 * (Q : ℝ) * (Real.log ((Q : ℝ) + 2)) ^ (3 : ℕ) *
            Real.exp (4200 * ((S_TK : ℝ) * Real.log ((S_TK : ℝ) + 2))) *
            (Real.log ((rad (a * b * c) : ℝ) + 2)) ^ (2 * S_TK + 4) := by
  set R_cap : ℕ := max 30 R0
  have hL3 : 3 ≤ Real.log (R_cap : ℝ) := by
    have he3 : Real.exp 3 ≤ (30 : ℝ) := by
      have h1 : Real.exp 1 ≤ 2.8 := by linarith only [Real.exp_one_lt_d9]
      calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ (2.8 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 3
        _ ≤ 30 := by norm_num
    have hle : Real.exp 3 ≤ (R_cap : ℝ) := le_trans he3 (by exact_mod_cast le_max_left 30 R0)
    have := Real.log_le_log (Real.exp_pos 3) hle
    rwa [Real.log_exp] at this
  set E0 : ℝ := Real.log (R_cap : ℝ) * log3R (R_cap : ℝ) / log2R (R_cap : ℝ)
  set C0 : ℝ := 3 * Real.exp (6120 * E0) * (R_cap : ℝ)
  have hE0_nn : 0 ≤ E0 := by
    dsimp only [E0]
    have h1 : 0 < log2R (R_cap : ℝ) := lt_trans (by norm_num) (log2R_gt_one_m119 _)
    have h2 : 0 < log3R (R_cap : ℝ) := lt_trans (by norm_num) (log3R_gt_one_m119 _)
    positivity
  have hC0_ge2 : 2 ≤ C0 := by
    dsimp only [C0]
    have h1 : (1 : ℝ) ≤ Real.exp (6120 * E0) := Real.one_le_exp (by linarith)
    have h2 : (30 : ℝ) ≤ (R_cap : ℝ) := by exact_mod_cast le_max_left 30 R0
    nlinarith only [h1, h2]
  have hlog2C0_ge1 : 1 ≤ Real.log (2 * C0) :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by linarith only [hC0_ge2]))
  set K0 : ℝ := max 2 (8000 * 64 * 64 * C0 * (Real.log (2 * C0)) ^ (3 : ℕ))
  refine ⟨K0, lt_of_lt_of_le (by norm_num) (le_max_left 2 _), ?_⟩
  intro T a b c L_anc hT ha hb hcop habc hL_sub hhi_R0
  dsimp only
  set R := rad (a * b * c)
  set L_R := Real.log ((R : ℝ) + 2)
  set E := anchorLevels L_anc (a * b * c)
  set S_TK := T + L_anc.card
  set uTK := (S_TK : ℝ) * Real.log ((S_TK : ℝ) + 2)
  set Q := anchorMax L_anc
  have hc1 : 1 ≤ c := by omega
  have hS_pos : 1 ≤ S_TK := by omega
  have hS_r : (1 : ℝ) ≤ (S_TK : ℝ) := by exact_mod_cast hS_pos
  have hlogS2_ge1 : 1 ≤ Real.log ((S_TK : ℝ) + 2) :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by linarith only [hS_r]))
  have huTK_ge1 : 1 ≤ uTK := by dsimp only [uTK]; nlinarith only [hS_r, hlogS2_ge1]
  have hS_le_uTK : (S_TK : ℝ) ≤ uTK := by dsimp only [uTK]; nlinarith only [hS_r, hlogS2_ge1]
  have hT_le_uTK : (T : ℝ) ≤ uTK := le_trans (by exact_mod_cast (by omega : T ≤ S_TK)) hS_le_uTK
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast anchorMax_pos L_anc
  have hlogQ2_ge1 : 1 ≤ Real.log ((Q : ℝ) + 2) :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by linarith only [hQ_ge1]))
  have hLR_ge1 : 1 ≤ L_R :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by exact_mod_cast (by have := rad_pos (a * b * c); omega : 3 ≤ R + 2)))
  have hhi_cap : remRadTE T E (a * b * c) ≤ R_cap := le_trans hhi_R0 (le_max_right 30 R0)
  have hE_card : E.card ≤ L_anc.card := anchorLevels_card_le L_anc (a * b * c)
  by_cases hlogc2 : Real.log (c : ℝ) ≤ 2
  · have hK0_2 : (2 : ℝ) ≤ K0 := le_max_left 2 _
    have hQlog3 : (1 : ℝ) ≤ (Q : ℝ) * (Real.log ((Q : ℝ) + 2)) ^ (3 : ℕ) := by
      have h1 : (1 : ℝ) ≤ (Real.log ((Q : ℝ) + 2)) ^ (3 : ℕ) := one_le_pow₀ hlogQ2_ge1
      nlinarith only [hQ_ge1, h1]
    have hexp1 : (1 : ℝ) ≤ Real.exp (4200 * uTK) := Real.one_le_exp (by linarith only [huTK_ge1])
    have hLRp1 : (1 : ℝ) ≤ L_R ^ (2 * S_TK + 4) := one_le_pow₀ hLR_ge1
    have h12 : (2 : ℝ) ≤ K0 * (Q : ℝ) * (Real.log ((Q : ℝ) + 2)) ^ (3 : ℕ) := by
      rw [mul_assoc]; nlinarith only [hK0_2, hQlog3]
    have h123 : (2 : ℝ) ≤ K0 * (Q : ℝ) * (Real.log ((Q : ℝ) + 2)) ^ (3 : ℕ) * Real.exp (4200 * uTK) := by
      nlinarith only [h12, hexp1]
    nlinarith only [hlogc2, h123, hLRp1]
  push Not at hlogc2
  set H : ℝ := Real.log (c : ℝ)
  have hmax_eq : max 2 H = H := max_eq_right hlogc2.le
  have hlogH_ge1 : 1 ≤ Real.log (H + 2) :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by linarith only [hlogc2]))
  -- 3-way disjoint split of `(a * b * c).primeFactors`!
  set S_lo := (a * b * c).primeFactors.filter (fun p => (a * b * c).factorization p ≤ T)
  set S_anc' := (a * b * c).primeFactors.filter (fun p => T < (a * b * c).factorization p ∧ (a * b * c).factorization p ∈ E)
  set S_anc := (a * b * c).primeFactors.filter (fun p => (a * b * c).factorization p ∈ E)
  set S_hi := remPrimesTE T E (a * b * c)
  have hlog_abc_le : Real.log ((a * b * c : ℕ) : ℝ) ≤
      (∑ p ∈ S_lo, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ S_anc, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ S_hi, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) := by
    rw [log_eq_sum_factorization_mul_log (Nat.mul_pos (Nat.mul_pos ha hb) hc1)]
    have hdisj1 : Disjoint S_lo S_anc' := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
    have hdisj2 : Disjoint (S_lo ∪ S_anc') S_hi := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_union.mp h1 with h | h
      · have := (Finset.mem_filter.mp h).2; have := (Finset.mem_filter.mp h2).2.1; omega
      · exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h).2.2
    have heq_u : (a * b * c).primeFactors = (S_lo ∪ S_anc') ∪ S_hi := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, S_lo, S_anc', S_hi, remPrimesTE]
      constructor
      · intro hp
        by_cases h1 : (a * b * c).factorization p ≤ T
        · exact Or.inl (Or.inl ⟨hp, h1⟩)
        · by_cases h2 : (a * b * c).factorization p ∈ E
          · exact Or.inl (Or.inr ⟨hp, by omega, h2⟩)
          · exact Or.inr ⟨hp, by omega, h2⟩
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    have hsub_anc : S_anc' ⊆ S_anc := fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.2⟩
    have hsum_anc_le : ∑ p ∈ S_anc', ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
        ∑ p ∈ S_anc, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_anc fun p hp _ =>
        mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le))
    rw [heq_u, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    linarith only [hsum_anc_le]
  have hSlo_le : ∑ p ∈ S_lo, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤ (T : ℝ) * L_R := by
    have h1 : ∑ p ∈ S_lo, ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤ ∑ p ∈ S_lo, (T : ℝ) * Real.log (p : ℝ) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.mp hp).2)
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le))
    rw [← Finset.mul_sum] at h1
    have hsum_log : ∑ p ∈ S_lo, Real.log (p : ℝ) ≤ L_R := by
      rw [← Real.log_prod (fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne')]
      have hprod_le : ∏ p ∈ S_lo, p ≤ R :=
        Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
      exact Real.log_le_log (Finset.prod_pos fun p hp =>
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
        (by rw [← Nat.cast_prod]; exact_mod_cast (by omega : ∏ p ∈ S_lo, p ≤ R + 2))
    exact le_trans h1 (mul_le_mul_of_nonneg_left hsum_log (Nat.cast_nonneg T))
  have hSanc_le := c_exp_multiAnchor_levels_sum_TL_subpoly hT ha hb hcop habc hL_sub hL3 hhi_cap
  dsimp only at hSanc_le; rw [hmax_eq] at hSanc_le
  have hShi_le := c_exp_smooth_high_part_TL_subpoly (T := T) (K := L_anc.card) (E := E) (Q := (R_cap : ℝ))
    hT hE_card ha hb hcop habc hL3 hhi_cap (Nat.cast_nonneg R_cap)
  dsimp only at hShi_le
  have hfilt : S_hi.filter (fun p : ℕ => (p : ℝ) ≤ (R_cap : ℝ)) = S_hi :=
    Finset.filter_true_of_mem fun p hp => by
      exact_mod_cast le_trans (Nat.le_of_dvd (remRadTE_pos T E _) (Finset.dvd_prod_of_mem id hp)) hhi_cap
  rw [hfilt, hmax_eq] at hShi_le
  set M_anc : ℝ := (Q : ℝ) * Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 3)
  set A : ℝ := C0 * M_anc
  have hManc_ge2 : 2 ≤ M_anc := by
    dsimp only [M_anc]
    have h1 : (2 : ℝ) ≤ Real.exp (4100 * uTK) := by linarith only [Real.add_one_le_exp (4100 * uTK), huTK_ge1]
    have h2 : (1 : ℝ) ≤ L_R ^ (2 * S_TK + 3) := one_le_pow₀ hLR_ge1
    have h12 : (2 : ℝ) ≤ (Q : ℝ) * Real.exp (4100 * uTK) := by nlinarith only [hQ_ge1, h1]
    nlinarith only [h12, h2]
  have hA_ge2 : 2 ≤ A := by dsimp only [A]; nlinarith only [hC0_ge2, hManc_ge2]
  have hH_le_abc : H ≤ Real.log ((a * b * c : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hc1) (by exact_mod_cast Nat.le_mul_of_pos_left c (Nat.mul_pos ha hb))
  have hRcap1 : (1 : ℝ) ≤ (R_cap : ℝ) := by exact_mod_cast le_trans (by omega : 1 ≤ 30) (le_max_left 30 R0)
  have h1_term : (T : ℝ) * L_R ≤ Real.exp (6120 * E0) * (R_cap : ℝ) * M_anc * (Real.log (H + 2)) ^ (3 : ℕ) := by
    have hT_le_exp : (T : ℝ) ≤ Real.exp (4100 * uTK) := by linarith only [Real.add_one_le_exp (4100 * uTK), hT_le_uTK, huTK_ge1]
    have hLR_le_pow : L_R ≤ L_R ^ (2 * S_TK + 3) := le_self_pow₀ hLR_ge1 (by omega)
    have hTL_le : (T : ℝ) * L_R ≤ M_anc := by
      dsimp only [M_anc]
      have h1 : (T : ℝ) * L_R ≤ Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 3) :=
        mul_le_mul hT_le_exp hLR_le_pow (by linarith only [hLR_ge1]) (Real.exp_pos _).le
      have h2 := le_mul_of_one_le_left (by positivity : 0 ≤ Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 3)) hQ_ge1
      linarith only [h1, h2, show (Q : ℝ) * (Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 3)) = (Q : ℝ) * Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 3) by ring]
    have hEcap1 : (1 : ℝ) ≤ Real.exp (6120 * E0) * (R_cap : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.exp (6120 * E0) := Real.one_le_exp (by linarith only [hE0_nn])
      nlinarith only [h1, hRcap1]
    have hH3 : (1 : ℝ) ≤ (Real.log (H + 2)) ^ (3 : ℕ) := one_le_pow₀ hlogH_ge1
    have hstep1 : M_anc ≤ Real.exp (6120 * E0) * (R_cap : ℝ) * M_anc :=
      le_mul_of_one_le_left (by linarith only [hManc_ge2] : 0 ≤ M_anc) hEcap1
    have hstep2 : Real.exp (6120 * E0) * (R_cap : ℝ) * M_anc ≤
        Real.exp (6120 * E0) * (R_cap : ℝ) * M_anc * (Real.log (H + 2)) ^ (3 : ℕ) :=
      le_mul_of_one_le_right (by linarith only [hstep1, hManc_ge2]) hH3
    exact le_trans hTL_le (le_trans hstep1 hstep2)
  have h2_term : Real.exp (6120 * E0) * Real.exp (4100 * uTK) * (Q : ℝ) * L_R ^ (2 * S_TK + 3) * (Real.log (H + 2)) ^ (3 : ℕ) ≤
      Real.exp (6120 * E0) * (R_cap : ℝ) * M_anc * (Real.log (H + 2)) ^ (3 : ℕ) := by
    have h1 := le_mul_of_one_le_right (Real.exp_pos (6120 * E0)).le hRcap1
    dsimp only [M_anc]
    calc _ = Real.exp (6120 * E0) * ((Q : ℝ) * Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 3) * (Real.log (H + 2)) ^ (3 : ℕ)) := by ring
      _ ≤ (Real.exp (6120 * E0) * (R_cap : ℝ)) * ((Q : ℝ) * Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 3) * (Real.log (H + 2)) ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Real.exp (6120 * E0) * (R_cap : ℝ) * ((Q : ℝ) * Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 3)) * (Real.log (H + 2)) ^ (3 : ℕ) := by ring
  have h3_term : Real.exp (6120 * E0) * Real.exp (4100 * uTK) * (R_cap : ℝ) * L_R ^ (2 * S_TK + 2) * (Real.log (H + 2)) ^ (3 : ℕ) ≤
      Real.exp (6120 * E0) * (R_cap : ℝ) * M_anc * (Real.log (H + 2)) ^ (3 : ℕ) := by
    have hpow_le : L_R ^ (2 * S_TK + 2) ≤ L_R ^ (2 * S_TK + 3) := pow_le_pow_right₀ hLR_ge1 (by omega)
    have hQL : L_R ^ (2 * S_TK + 2) ≤ (Q : ℝ) * L_R ^ (2 * S_TK + 3) :=
      le_trans hpow_le (le_mul_of_one_le_left (by positivity) hQ_ge1)
    dsimp only [M_anc]
    calc _ = (Real.exp (6120 * E0) * (R_cap : ℝ) * Real.exp (4100 * uTK)) * L_R ^ (2 * S_TK + 2) * (Real.log (H + 2)) ^ (3 : ℕ) := by ring
      _ ≤ (Real.exp (6120 * E0) * (R_cap : ℝ) * Real.exp (4100 * uTK)) * ((Q : ℝ) * L_R ^ (2 * S_TK + 3)) * (Real.log (H + 2)) ^ (3 : ℕ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQL (by positivity)) (by positivity)
      _ = Real.exp (6120 * E0) * (R_cap : ℝ) * ((Q : ℝ) * Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 3)) * (Real.log (H + 2)) ^ (3 : ℕ) := by ring
  have hH_rec : H ≤ A * (Real.log (H + 2)) ^ (3 : ℕ) := by
    have hsum3 : H ≤ 3 * (Real.exp (6120 * E0) * (R_cap : ℝ) * M_anc * (Real.log (H + 2)) ^ (3 : ℕ)) := by
      linarith only [hH_le_abc, hlog_abc_le, hSlo_le, hSanc_le, hShi_le, h1_term, h2_term, h3_term]
    dsimp only [A, C0]; linarith only [hsum3]
  have hboot := bootstrap_log_cube_m117 (by linarith only [hlogc2] : 0 ≤ H) hA_ge2 hH_rec
  have hlogA_le : Real.log (A + 2) ≤ 4 * Real.log (2 * C0) * Real.log ((Q : ℝ) + 2) * (4100 * uTK) * Real.log (L_R + 2) := by
    have hA2 : A + 2 ≤ 2 * C0 * M_anc := by dsimp only [A]; nlinarith only [hC0_ge2, hManc_ge2]
    have h1 := Real.log_le_log (by positivity) hA2
    rw [Real.log_mul (by positivity) (by linarith only [hManc_ge2])] at h1
    have hlogManc : Real.log M_anc = Real.log (Q : ℝ) + 4100 * uTK + (2 * (S_TK : ℝ) + 3) * Real.log L_R := by
      dsimp only [M_anc]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by linarith only [hQ_ge1]) (Real.exp_pos _).ne',
          Real.log_exp, Real.log_pow]
      push_cast; ring
    rw [hlogManc] at h1
    have hlogQ_mono : Real.log (Q : ℝ) ≤ Real.log ((Q : ℝ) + 2) := Real.log_le_log (by linarith only [hQ_ge1]) (by linarith)
    have hlogLR_ge1 : 1 ≤ Real.log (L_R + 2) :=
      le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by linarith only [hLR_ge1]))
    have hlogLR_mono : Real.log L_R ≤ Real.log (L_R + 2) := Real.log_le_log (by linarith only [hLR_ge1]) (by linarith)
    have h2S3 : (2 * (S_TK : ℝ) + 3) * Real.log L_R ≤ (4100 * uTK) * Real.log (L_R + 2) :=
      mul_le_mul (by linarith only [hS_le_uTK, huTK_ge1]) hlogLR_mono (Real.log_nonneg hLR_ge1) (by linarith only [huTK_ge1])
    set a1 := Real.log (2 * C0)
    set a2 := Real.log ((Q : ℝ) + 2)
    set a3 := 4100 * uTK
    set a4 := Real.log (L_R + 2)
    have ha1 : 1 ≤ a1 := hlog2C0_ge1
    have ha2 : 1 ≤ a2 := hlogQ2_ge1
    have ha3 : 1 ≤ a3 := by dsimp only [a3]; linarith only [huTK_ge1]
    have ha4 : 1 ≤ a4 := hlogLR_ge1
    have h12 : 1 ≤ a1 * a2 := by nlinarith only [ha1, ha2]
    have h34 : 1 ≤ a3 * a4 := by nlinarith only [ha3, ha4]
    have h234 : 1 ≤ a2 * (a3 * a4) := by nlinarith only [ha2, h34]
    have h134 : 1 ≤ a1 * (a3 * a4) := by nlinarith only [ha1, h34]
    have h124 : 1 ≤ (a1 * a2) * a4 := by nlinarith only [h12, ha4]
    have hp1 : a1 ≤ a1 * a2 * a3 * a4 := by
      have := le_mul_of_one_le_right (by linarith only [ha1]) h234; linarith only [this, show a1 * (a2 * (a3 * a4)) = a1 * a2 * a3 * a4 by ring]
    have hp2 : a2 ≤ a1 * a2 * a3 * a4 := by
      have := le_mul_of_one_le_right (by linarith only [ha2]) h134; linarith only [this, show a2 * (a1 * (a3 * a4)) = a1 * a2 * a3 * a4 by ring]
    have hp3 : a3 ≤ a1 * a2 * a3 * a4 := by
      have := le_mul_of_one_le_right (show (0 : ℝ) ≤ a3 by linarith only [ha3]) h124
      linarith only [this, show a3 * (a1 * a2 * a4) = a1 * a2 * a3 * a4 by ring]
    have hp4 : a3 * a4 ≤ a1 * a2 * a3 * a4 := by
      have := le_mul_of_one_le_left (show (0 : ℝ) ≤ a3 * a4 by linarith only [h34]) h12
      linarith only [this, show a1 * a2 * (a3 * a4) = a1 * a2 * a3 * a4 by ring]
    linarith only [h1, hlogQ_mono, h2S3, hp1, hp2, hp3, hp4]
  have hlogA3 := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hA_ge2])) hlogA_le 3
  have h4100_bd : (4100 * uTK) ^ (3 : ℕ) ≤ Real.exp (100 * uTK) := by
    have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
    have hc_le : (4100 : ℝ) ^ (3 : ℕ) ≤ Real.exp 26 := by
      calc (4100 : ℝ) ^ (3 : ℕ) ≤ (2.7 : ℝ) ^ 26 := by norm_num
        _ ≤ (Real.exp 1) ^ 26 := pow_le_pow_left₀ (by norm_num) he27 26
        _ = Real.exp 26 := by rw [← Real.exp_natCast_mul]; norm_num
    have hu3 : uTK ^ (3 : ℕ) ≤ Real.exp (3 * uTK) := by
      have h1 : uTK ≤ Real.exp uTK := by linarith only [Real.add_one_le_exp uTK]
      calc uTK ^ (3 : ℕ) ≤ (Real.exp uTK) ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith only [huTK_ge1]) h1 3
        _ = Real.exp (3 * uTK) := by rw [← Real.exp_natCast_mul]; norm_num
    calc (4100 * uTK) ^ (3 : ℕ) = (4100 : ℝ) ^ (3 : ℕ) * uTK ^ (3 : ℕ) := by ring
      _ ≤ Real.exp 26 * Real.exp (3 * uTK) := mul_le_mul hc_le hu3 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (26 + 3 * uTK) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (100 * uTK) := Real.exp_le_exp.mpr (by linarith only [huTK_ge1])
  have hLR3 : (Real.log (L_R + 2)) ^ (3 : ℕ) ≤ 64 * L_R := by
    have h1 := log_cube_le_64_sqrt_m119 hLR_ge1
    have h2 : Real.sqrt L_R ≤ L_R := by
      have hsq : Real.sqrt L_R * Real.sqrt L_R = L_R := Real.mul_self_sqrt (by linarith only [hLR_ge1])
      have hge1 : 1 ≤ Real.sqrt L_R := by rw [Real.le_sqrt (by norm_num) (by linarith only [hLR_ge1])]; norm_num; exact hLR_ge1
      nlinarith only [hsq, hge1]
    linarith only [h1, h2]
  have hK0_ge : 8000 * 64 * 64 * C0 * (Real.log (2 * C0)) ^ (3 : ℕ) ≤ K0 := le_max_right _ _
  have hlog2C0_nn : 0 ≤ Real.log (2 * C0) := by linarith only [hlog2C0_ge1]
  have hlogQ2_nn : 0 ≤ Real.log ((Q : ℝ) + 2) := by linarith only [hlogQ2_ge1]
  have hlogLR_nn : 0 ≤ Real.log (L_R + 2) := Real.log_nonneg (by linarith only [hLR_ge1])
  have huTK_nn : 0 ≤ uTK := by linarith only [huTK_ge1]
  calc H ≤ 8000 * A * (Real.log (A + 2)) ^ (3 : ℕ) := hboot
    _ ≤ 8000 * A * (4 * Real.log (2 * C0) * Real.log ((Q : ℝ) + 2) * (4100 * uTK) * Real.log (L_R + 2)) ^ (3 : ℕ) :=
        mul_le_mul_of_nonneg_left hlogA3 (by positivity)
    _ = (8000 * 64 * C0 * (Real.log (2 * C0)) ^ (3 : ℕ)) * (Q : ℝ) * (Real.log ((Q : ℝ) + 2)) ^ (3 : ℕ) *
          Real.exp (4100 * uTK) * (4100 * uTK) ^ (3 : ℕ) * L_R ^ (2 * S_TK + 3) * (Real.log (L_R + 2)) ^ (3 : ℕ) := by
          dsimp only [A, M_anc]; ring
    _ ≤ (8000 * 64 * C0 * (Real.log (2 * C0)) ^ (3 : ℕ)) * (Q : ℝ) * (Real.log ((Q : ℝ) + 2)) ^ (3 : ℕ) *
          Real.exp (4100 * uTK) * Real.exp (100 * uTK) * L_R ^ (2 * S_TK + 3) * (64 * L_R) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4100_bd (by positivity)) (by positivity))
          hLR3 (by positivity) (by positivity)
    _ = (8000 * 64 * 64 * C0 * (Real.log (2 * C0)) ^ (3 : ℕ)) * (Q : ℝ) * (Real.log ((Q : ℝ) + 2)) ^ (3 : ℕ) *
          (Real.exp (4100 * uTK) * Real.exp (100 * uTK)) * (L_R ^ (2 * S_TK + 3) * L_R) := by ring
    _ ≤ K0 * (Q : ℝ) * (Real.log ((Q : ℝ) + 2)) ^ (3 : ℕ) *
          (Real.exp (4100 * uTK) * Real.exp (100 * uTK)) * (L_R ^ (2 * S_TK + 3) * L_R) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hK0_ge (by positivity)) (by positivity)) (by positivity)) (by positivity)
    _ = K0 * (Q : ℝ) * (Real.log ((Q : ℝ) + 2)) ^ (3 : ℕ) * Real.exp (4200 * uTK) * L_R ^ (2 * S_TK + 4) := by
        rw [← Real.exp_add, ← pow_succ, show 4100 * uTK + 100 * uTK = 4200 * uTK by ring]

/-- **주 정리 119.2 (`unconditional_exact_valuation_spectrum_minimax_abc` — 지수항 0 전역 미니맥스 `abc`!)**:
    절대 상수 $C > 0$가 존재하여, **모든** $T \ge 1$과 **모든** 서로소 $a + b = c$에서
    $K := |\mathrm{Spec}_{>T}(abc)|$,
    $Q_{\min} := \mathrm{anchorMax}(\mathrm{minAnchorSet}\; T\; (abc))$ (각 고지수 준위의 최소 소인수 최댓값)라 할 때
    **$R$이나 $R_{\mathrm{sq}}$에 대한 지수항이 전혀 없이**:
    $$\log c \le C \cdot Q_{\min} \cdot (\log(Q_{\min} + 2))^3 \cdot
      \exp(4200 ((T + K) \log(T + K + 2))) \cdot (\log(R + 2))^{2(T + K) + 4}$$
    가 무조건 성립한다! -/
theorem unconditional_exact_valuation_spectrum_minimax_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T a b c : ℕ), 1 ≤ T → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let K := (highValSpectrum T (a * b * c)).card
        let Q_min := anchorMax (minAnchorSet T (a * b * c))
        Real.log (c : ℝ) ≤
          C * (Q_min : ℝ) * (Real.log ((Q_min : ℝ) + 2)) ^ (3 : ℕ) *
            Real.exp (4200 * (((T + K : ℕ) : ℝ) * Real.log (((T + K : ℕ) : ℝ) + 2))) *
            (Real.log ((rad (a * b * c) : ℝ) + 2)) ^ (2 * (T + K) + 4) := by
  obtain ⟨K0, hK0_pos, hK0⟩ := unconditional_polylog_abc_of_bounded_multiAnchor_radical 1
  refine ⟨K0, hK0_pos, ?_⟩
  intro T a b c hT ha hb hcop habc
  dsimp only
  set m := a * b * c
  set L_anc := minAnchorSet T m
  set K := (highValSpectrum T m).card
  set Q_min := anchorMax L_anc
  have hL_sub : L_anc ⊆ m.primeFactors := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨e, he, rfl⟩
    have he_spec : e ∈ valSpectrum m := (Finset.mem_filter.mp he).1
    rcases Finset.mem_image.mp he_spec with ⟨p, hpm, rfl⟩
    have hne : (m.primeFactors.filter (fun r => m.factorization r = m.factorization p)).Nonempty :=
      ⟨p, Finset.mem_filter.mpr ⟨hpm, rfl⟩⟩
    dsimp only [minPrimeOfLevel]
    simp only [hne, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
  have hrem_empty : remPrimesTE T (anchorLevels L_anc m) m = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpm, hTp, hnotE⟩
    set e := m.factorization p
    have he_hi : e ∈ highValSpectrum T m :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hpm, rfl⟩, hTp⟩
    have hne : (m.primeFactors.filter (fun r => m.factorization r = e)).Nonempty :=
      ⟨p, Finset.mem_filter.mpr ⟨hpm, rfl⟩⟩
    have hq_mem : minPrimeOfLevel m e ∈ L_anc := Finset.mem_image.mpr ⟨e, he_hi, rfl⟩
    have hq_val : m.factorization (minPrimeOfLevel m e) = e := by
      dsimp only [minPrimeOfLevel]; simp only [hne, ↓reduceDIte]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    exact hnotE (Finset.mem_image.mpr ⟨minPrimeOfLevel m e, hq_mem, hq_val⟩)
  have hrad1 : remRadTE T (anchorLevels L_anc m) m ≤ 1 := by
    dsimp only [remRadTE]; rw [hrem_empty, Finset.prod_empty]
  have h1 := hK0 T a b c L_anc hT ha hb hcop habc hL_sub hrad1
  dsimp only at h1
  have hcard_le : L_anc.card ≤ K := Finset.card_image_le
  have hTK_le : T + L_anc.card ≤ T + K := by omega
  have hLR_ge1 : 1 ≤ Real.log ((rad m : ℝ) + 2) :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by exact_mod_cast (by have := rad_pos m; omega : 3 ≤ rad m + 2)))
  have hu_mono : ((T + L_anc.card : ℕ) : ℝ) * Real.log (((T + L_anc.card : ℕ) : ℝ) + 2) ≤
      ((T + K : ℕ) : ℝ) * Real.log (((T + K : ℕ) : ℝ) + 2) := by
    have hr1 : ((T + L_anc.card : ℕ) : ℝ) ≤ ((T + K : ℕ) : ℝ) := by exact_mod_cast hTK_le
    have hlog : Real.log (((T + L_anc.card : ℕ) : ℝ) + 2) ≤ Real.log (((T + K : ℕ) : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    exact mul_le_mul hr1 hlog (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (T + L_anc.card)])) (Nat.cast_nonneg _)
  have hexp_le : Real.exp (4200 * (((T + L_anc.card : ℕ) : ℝ) * Real.log (((T + L_anc.card : ℕ) : ℝ) + 2))) ≤
      Real.exp (4200 * (((T + K : ℕ) : ℝ) * Real.log (((T + K : ℕ) : ℝ) + 2))) :=
    Real.exp_le_exp.mpr (by linarith only [hu_mono])
  have hpow_le : (Real.log ((rad m : ℝ) + 2)) ^ (2 * (T + L_anc.card) + 4) ≤
      (Real.log ((rad m : ℝ) + 2)) ^ (2 * (T + K) + 4) :=
    pow_le_pow_right₀ hLR_ge1 (by omega)
  have hlogQ_nn : 0 ≤ Real.log ((Q_min : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Q_min])
  exact le_trans h1 (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hpow_le (by positivity) (by positivity))

end MultiAnchorEngines

/-! ### 3절: 평활-앵커 0비용 흡수 전역 다중-앵커 첨예 부다항식 `abc`, 정규 평활 포락 `abc`, 다항로그 및 Frey–Szpiro 주 정리 -/

section GlobalMultiAnchorBreakthroughs

/-- 평활-앵커 무비용 흡수 예산:
    `smoothAnchorBudget R_rem := (R_rem + 2)^(min (1/16) ((log3R(R_rem + 2))^3 / log2R(R_rem + 2)))`.
    이 예산 이하의 모든 앵커 소인수들은 최종 `abc` 상계에서 **계수 1(0비용)** 으로 완전 흡수된다! -/
noncomputable def smoothAnchorBudget (R_rem : ℕ) : ℝ :=
  ((R_rem : ℝ) + 2) ^ (min ((1 : ℝ) / 16) ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)))

/-- 초과 앵커 스케일: `Q ≤ smoothAnchorBudget R_rem`이면 `1`! -/
noncomputable def excessAnchorScale (Q R_rem : ℕ) : ℝ :=
  max 1 ((Q : ℝ) / smoothAnchorBudget R_rem)

lemma smoothAnchorBudget_pos (R_rem : ℕ) : 0 < smoothAnchorBudget R_rem := by
  dsimp only [smoothAnchorBudget]; exact Real.rpow_pos_of_pos (by positivity) _

lemma smoothAnchorBudget_ge_one (R_rem : ℕ) : 1 ≤ smoothAnchorBudget R_rem := by
  dsimp only [smoothAnchorBudget]
  have hL2p : 0 < log2R ((R_rem : ℝ) + 2) := lt_trans (by norm_num) (log2R_gt_one_m119 _)
  have hL3p : 0 < log3R ((R_rem : ℝ) + 2) := lt_trans (by norm_num) (log3R_gt_one_m119 _)
  exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) R_rem]) (le_min (by norm_num) (by positivity))

lemma excessAnchorScale_ge_one (Q R_rem : ℕ) : 1 ≤ excessAnchorScale Q R_rem := le_max_left 1 _

lemma excessAnchorScale_eq_one_of_le {Q R_rem : ℕ} (h : (Q : ℝ) ≤ smoothAnchorBudget R_rem) :
    excessAnchorScale Q R_rem = 1 :=
  max_eq_left ((div_le_one (smoothAnchorBudget_pos R_rem)).mpr h)

lemma excessAnchorScale_le_self (Q R_rem : ℕ) (hQ : 1 ≤ Q) :
    excessAnchorScale Q R_rem ≤ (Q : ℝ) :=
  max_le (by exact_mod_cast hQ) (div_le_self (Nat.cast_nonneg Q) (smoothAnchorBudget_ge_one R_rem))

set_option maxHeartbeats 800000 in
/-- **주 정리 119.3 (`unconditional_global_multiAnchor_sharp_subpoly_abc` — 평활-앵커 0비용 흡수 전역 다중-앵커 `abc`!!)**:
    절대 상수 $C > 0$가 존재하여, **모든** $T \ge 1$, **모든** 서로소 $a + b = c$, **모든** 앵커 집합
    $\mathcal{L} \subseteq (abc).\mathrm{primeFactors}$ ($K = |\mathcal{L}|$, $S = T + K$,
    $R_{\mathrm{rem}} = R_{>T, \notin \mathcal{E}(\mathcal{L})}(abc)$,
    $Q_{\mathrm{ex}} = \mathrm{excessAnchorScale}(\mathrm{anchorMax}(\mathcal{L}), R_{\mathrm{rem}})$)에서:
    $$\log c \le \exp\!\left(C \cdot \log(R_{\mathrm{rem}} + 2) \cdot
      \frac{(\log_3(R_{\mathrm{rem}} + 2))^3}{\log_2(R_{\mathrm{rem}} + 2)}\right) \cdot
      Q_{\mathrm{ex}}^{3/2} \cdot \exp(C \cdot S \log(S + 2)) \cdot (\log(R + 2))^{3 S + 6}.$$
    (특히 $\max_{\ell \in \mathcal{L}} \ell \le \mathrm{smoothAnchorBudget}(R_{\mathrm{rem}})$이면 $Q_{\mathrm{ex}} = 1$로
    $Q_{\mathcal{L}}$에 대한 의존성이 **완전히 0비용으로 소멸**한다!) -/
theorem unconditional_global_multiAnchor_sharp_subpoly_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T a b c : ℕ) (L_anc : Finset ℕ), 1 ≤ T → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        L_anc ⊆ (a * b * c).primeFactors →
        let R : ℕ := rad (a * b * c)
        let R_rem : ℕ := remRadTE T (anchorLevels L_anc (a * b * c)) (a * b * c)
        let S_TK : ℕ := T + L_anc.card
        let Q_ex : ℝ := excessAnchorScale (anchorMax L_anc) R_rem
        Real.log (c : ℝ) ≤
          Real.exp (C * Real.log ((R_rem : ℝ) + 2) *
            ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
            Q_ex ^ ((3 : ℝ) / 2) *
            Real.exp (C * ((S_TK : ℝ) * Real.log ((S_TK : ℝ) + 2))) *
            (Real.log ((R : ℝ) + 2)) ^ (3 * S_TK + 6) := by
  set R0_real : ℝ := Real.exp (Real.exp ((10 : ℝ) ^ 40))
  set R0 : ℕ := max 30 (⌈R0_real⌉₊ + 1)
  obtain ⟨K0, hK0_pos, hK0⟩ := unconditional_polylog_abc_of_bounded_multiAnchor_radical R0
  set K_cap : ℝ := 64 * K0 * ((R0 : ℝ) + 2) ^ ((3 : ℝ) / 2)
  have hKcap_pos : 0 < K_cap := by dsimp only [K_cap]; positivity
  set C_small : ℝ := Real.log (K_cap + 2) * Real.log (max 3 (Real.log ((R0 : ℝ) + 2)))
  set C_tot : ℝ := max 8000000 (C_small + 1)
  have hC_ge8M : (8000000 : ℝ) ≤ C_tot := le_max_left _ _
  refine ⟨C_tot, by linarith only [hC_ge8M], ?_⟩
  intro T a b c_nat L_anc hT ha hb hcop habc hL_sub
  dsimp only
  set R : ℕ := rad (a * b * c_nat)
  set E : Finset ℕ := anchorLevels L_anc (a * b * c_nat)
  set R_rem : ℕ := remRadTE T E (a * b * c_nat)
  set S_TK : ℕ := T + L_anc.card
  set Q : ℕ := anchorMax L_anc
  set Q_ex : ℝ := excessAnchorScale Q R_rem
  set L_R : ℝ := Real.log ((R : ℝ) + 2)
  set uTK : ℝ := (S_TK : ℝ) * Real.log ((S_TK : ℝ) + 2)
  have hc1 : 1 ≤ c_nat := by omega
  have hS_pos : 1 ≤ S_TK := by omega
  have hS_r : (1 : ℝ) ≤ (S_TK : ℝ) := by exact_mod_cast hS_pos
  have hlogS2_ge1 : 1 ≤ Real.log ((S_TK : ℝ) + 2) :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by linarith only [hS_r]))
  have huTK_ge1 : 1 ≤ uTK := by dsimp only [uTK]; nlinarith only [hS_r, hlogS2_ge1]
  have hS_le_uTK : (S_TK : ℝ) ≤ uTK := by dsimp only [uTK]; nlinarith only [hS_r, hlogS2_ge1]
  have hT_le_uTK : (T : ℝ) ≤ uTK := le_trans (by exact_mod_cast (by omega : T ≤ S_TK)) hS_le_uTK
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast anchorMax_pos L_anc
  have hQex_ge1 : 1 ≤ Q_ex := excessAnchorScale_ge_one Q R_rem
  have hR_pos_nat : 1 ≤ R := rad_pos _
  have hRrem_pos_nat : 1 ≤ R_rem := remRadTE_pos T E _
  have hRrem_le_R : R_rem ≤ R := remRadTE_le_rad T E _
  have hE_card : E.card ≤ L_anc.card := anchorLevels_card_le L_anc (a * b * c_nat)
  have hLR_ge1 : 1 ≤ L_R :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R + 2)))
  have hLrem2_ge1 : 1 ≤ Real.log ((R_rem : ℝ) + 2) :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R_rem + 2)))
  have hL2p_gt1 : 1 < log2R ((R_rem : ℝ) + 2) := log2R_gt_one_m119 ((R_rem : ℝ) + 2)
  have hL3p_gt1 : 1 < log3R ((R_rem : ℝ) + 2) := log3R_gt_one_m119 ((R_rem : ℝ) + 2)
  -- Case 1: Bounded `R_rem ≤ R0` → immediate from Theorem 119.1!
  by_cases hRrem_small : R_rem ≤ R0
  · have h1 := hK0 T a b c_nat L_anc hT ha hb hcop habc hL_sub hRrem_small
    dsimp only at h1
    have hQlog3_le : (Q : ℝ) * (Real.log ((Q : ℝ) + 2)) ^ (3 : ℕ) ≤ 64 * (Q : ℝ) ^ ((3 : ℝ) / 2) := by
      have hcube := log_cube_le_64_sqrt_m119 hQ_ge1
      have hpow : (Q : ℝ) * Real.sqrt (Q : ℝ) = (Q : ℝ) ^ ((3 : ℝ) / 2) := by
        calc (Q : ℝ) * Real.sqrt (Q : ℝ)
            = (Q : ℝ) ^ (1 : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
          _ = (Q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2) := (Real.rpow_add (by linarith only [hQ_ge1]) _ _).symm
          _ = (Q : ℝ) ^ ((3 : ℝ) / 2) := by norm_num
      calc (Q : ℝ) * (Real.log ((Q : ℝ) + 2)) ^ (3 : ℕ)
          ≤ (Q : ℝ) * (64 * Real.sqrt (Q : ℝ)) := mul_le_mul_of_nonneg_left hcube (by positivity)
        _ = 64 * ((Q : ℝ) * Real.sqrt (Q : ℝ)) := by ring
        _ = 64 * (Q : ℝ) ^ ((3 : ℝ) / 2) := by rw [hpow]
    have hB_le_R0 : smoothAnchorBudget R_rem ≤ (R0 : ℝ) + 2 := by
      dsimp only [smoothAnchorBudget]
      have hle1 : min ((1 : ℝ) / 16) ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) ≤ 1 :=
        le_trans (min_le_left _ _) (by norm_num)
      have hrp : ((R_rem : ℝ) + 2) ^ (min ((1 : ℝ) / 16) ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) ≤
          ((R_rem : ℝ) + 2) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) R_rem]) hle1
      rw [Real.rpow_one] at hrp
      exact le_trans hrp (by exact_mod_cast Nat.add_le_add_right hRrem_small 2)
    have hQ_le_prod : (Q : ℝ) ≤ ((R0 : ℝ) + 2) * Q_ex := by
      have hdiv : (Q : ℝ) / smoothAnchorBudget R_rem ≤ Q_ex := le_max_right 1 _
      have hmul := (div_le_iff₀ (smoothAnchorBudget_pos R_rem)).mp hdiv
      exact le_trans hmul (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hB_le_R0 (by linarith only [hQex_ge1]))
    have hQ32 : (Q : ℝ) ^ ((3 : ℝ) / 2) ≤ ((R0 : ℝ) + 2) ^ ((3 : ℝ) / 2) * Q_ex ^ ((3 : ℝ) / 2) := by
      have h := Real.rpow_le_rpow (by positivity) hQ_le_prod (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rwa [Real.mul_rpow (by positivity) (by linarith only [hQex_ge1])] at h
    have hL2p_le : log2R ((R_rem : ℝ) + 2) ≤ Real.log (max 3 (Real.log ((R0 : ℝ) + 2))) := by
      dsimp only [log2R]
      refine Real.log_le_log (by norm_num) (max_le (le_max_left _ _) ?_)
      exact le_trans (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hRrem_small 2)) (le_max_right _ _)
    have hcube_ge : 1 / log2R ((R_rem : ℝ) + 2) ≤ (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2) :=
      div_le_div_of_nonneg_right (one_le_pow₀ hL3p_gt1.le) (by linarith only [hL2p_gt1])
    have hexp_ge : Real.log (K_cap + 2) ≤ C_tot * Real.log ((R_rem : ℝ) + 2) *
        ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by
      have hCsm : C_small ≤ C_tot := le_trans (by linarith) (le_max_right _ _)
      have hlogK_nn : 0 ≤ Real.log (K_cap + 2) := Real.log_nonneg (by linarith only [hKcap_pos])
      have hL2p_ne : log2R ((R_rem : ℝ) + 2) ≠ 0 := by linarith only [hL2p_gt1]
      calc Real.log (K_cap + 2)
          ≤ Real.log (K_cap + 2) * Real.log ((R_rem : ℝ) + 2) := le_mul_of_one_le_right hlogK_nn hLrem2_ge1
        _ = (Real.log (K_cap + 2) * log2R ((R_rem : ℝ) + 2)) * (Real.log ((R_rem : ℝ) + 2) * (1 / log2R ((R_rem : ℝ) + 2))) := by
            field_simp [hL2p_ne]
        _ ≤ C_small * (Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hL2p_le hlogK_nn)
              (mul_le_mul_of_nonneg_left hcube_ge (by linarith only [hLrem2_ge1])) (by positivity)
              (mul_nonneg hlogK_nn (Real.log_nonneg (le_trans (by norm_num) (le_max_left 3 _))))
        _ ≤ C_tot * (Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_right hCsm (by positivity)
        _ = C_tot * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by ring
    have hKcap_le_exp : K_cap ≤ Real.exp (C_tot * Real.log ((R_rem : ℝ) + 2) *
        ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) := by
      calc K_cap ≤ K_cap + 2 := by linarith
        _ = Real.exp (Real.log (K_cap + 2)) := (Real.exp_log (by linarith only [hKcap_pos])).symm
        _ ≤ _ := Real.exp_le_exp.mpr hexp_ge
    have hexpT_le : Real.exp (4200 * uTK) ≤ Real.exp (C_tot * uTK) :=
      Real.exp_le_exp.mpr (by nlinarith only [hC_ge8M, huTK_ge1])
    have hLR_pow_le : L_R ^ (2 * S_TK + 4) ≤ L_R ^ (3 * S_TK + 6) :=
      pow_le_pow_right₀ hLR_ge1 (by omega)
    calc Real.log (c_nat : ℝ)
        ≤ K0 * ((Q : ℝ) * (Real.log ((Q : ℝ) + 2)) ^ (3 : ℕ)) * Real.exp (4200 * uTK) * L_R ^ (2 * S_TK + 4) := by
          linarith only [h1, show K0 * (Q : ℝ) * (Real.log ((Q : ℝ) + 2)) ^ (3 : ℕ) * Real.exp (4200 * uTK) * L_R ^ (2 * S_TK + 4) =
            K0 * ((Q : ℝ) * (Real.log ((Q : ℝ) + 2)) ^ (3 : ℕ)) * Real.exp (4200 * uTK) * L_R ^ (2 * S_TK + 4) by ring]
      _ ≤ K0 * (64 * (((R0 : ℝ) + 2) ^ ((3 : ℝ) / 2) * Q_ex ^ ((3 : ℝ) / 2))) * Real.exp (4200 * uTK) * L_R ^ (2 * S_TK + 4) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (le_trans hQlog3_le (mul_le_mul_of_nonneg_left hQ32 (by norm_num))) hK0_pos.le) (Real.exp_pos _).le) (by positivity)
      _ = K_cap * Q_ex ^ ((3 : ℝ) / 2) * Real.exp (4200 * uTK) * L_R ^ (2 * S_TK + 4) := by dsimp only [K_cap]; ring
      _ ≤ Real.exp (C_tot * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
            Q_ex ^ ((3 : ℝ) / 2) * Real.exp (C_tot * uTK) * L_R ^ (3 * S_TK + 6) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hKcap_le_exp (by positivity)) hexpT_le (Real.exp_pos _).le (by positivity))
            hLR_pow_le (by positivity) (by positivity)
  -- Case 2: Large `R_rem > R0` (`L2 ≥ 10^40`) → invoke `subset_sheared_abc_contradiction`!
  push Not at hRrem_small
  have hRrem_gt_real : R0_real < (R_rem : ℝ) := by
    have h1 : (R0 : ℝ) < (R_rem : ℝ) := by exact_mod_cast hRrem_small
    have h2 : R0_real ≤ (⌈R0_real⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈R0_real⌉₊ : ℝ) + 1 ≤ (R0 : ℝ) := by exact_mod_cast le_max_right 30 (⌈R0_real⌉₊ + 1)
    linarith only [h1, h2, h3]
  have hRrem_ge2 : (2 : ℝ) ≤ (R_rem : ℝ) := by exact_mod_cast (by omega : 2 ≤ R_rem)
  have hRrem_pos : (0 : ℝ) < (R_rem : ℝ) := by linarith only [hRrem_ge2]
  set L : ℝ := Real.log (R_rem : ℝ)
  set L2 : ℝ := log2R (R_rem : ℝ)
  set L3 : ℝ := log3R (R_rem : ℝ)
  have hL_ge_exp40 : Real.exp ((10 : ℝ) ^ 40) ≤ L := by
    have h2 := Real.log_le_log (Real.exp_pos _) hRrem_gt_real.le; rwa [Real.log_exp] at h2
  have hL_ge3 : 3 ≤ L := le_trans (by have := Real.add_one_le_exp ((10 : ℝ) ^ 40); linarith only [this]) hL_ge_exp40
  have hL_pos : 0 < L := by linarith only [hL_ge3]
  have hL2_ge : (10 : ℝ) ^ 40 ≤ L2 := by
    have h3 := Real.log_le_log (Real.exp_pos _) hL_ge_exp40; rw [Real.log_exp] at h3
    dsimp only [L2, log2R]; rw [max_eq_right hL_ge3]; exact h3
  have hL2_gt1 : 1 < L2 := log2R_gt_one_m119 (R_rem : ℝ)
  have hL3_gt1 : 1 < L3 := log3R_gt_one_m119 (R_rem : ℝ)
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL_ge3]
  have hL3_eq : L3 = Real.log L2 := by
    dsimp only [L3, log3R]; rw [max_eq_right (by linarith only [hL2_ge] : 3 ≤ L2)]
  set ε : ℝ := 4000000 * (L3 ^ (3 : ℕ) / L2)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 10 := by
    have h1 : L3 ≤ 4 * L2 ^ ((1 : ℝ) / 4) := by rw [hL3_eq]; exact log_le_four_rpow_quarter_m119 (by linarith only [hL2_ge])
    have hcube : L3 ^ (3 : ℕ) ≤ 64 * L2 ^ ((3 : ℝ) / 4) := by
      have h := pow_le_pow_left₀ (by linarith only [hL3_gt1]) h1 3
      rw [mul_pow, ← Real.rpow_natCast (L2 ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul (by linarith only [hL2_ge])] at h
      norm_num at h; exact h
    have h14 : (10 : ℝ) ^ 10 ≤ L2 ^ ((1 : ℝ) / 4) := by
      have h := Real.rpow_le_rpow (by positivity) hL2_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h10 : ((10 : ℝ) ^ 40) ^ ((1 : ℝ) / 4) = (10 : ℝ) ^ 10 := by
        rw [← Real.rpow_natCast (10 : ℝ) 40, ← Real.rpow_mul (by norm_num),
            show ((40 : ℕ) : ℝ) * ((1 : ℝ) / 4) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith only [h, h10]
    have hpow : L2 ^ ((3 : ℝ) / 4) * L2 ^ ((1 : ℝ) / 4) = L2 := by
      rw [← Real.rpow_add (by linarith only [hL2_ge] : 0 < L2)]; norm_num
    have hrat : L3 ^ (3 : ℕ) / L2 ≤ 64 / (10 : ℝ) ^ 10 := by
      rw [div_le_div_iff₀ (by linarith only [hL2_ge]) (by positivity)]
      calc L3 ^ (3 : ℕ) * (10 : ℝ) ^ 10 ≤ (64 * L2 ^ ((3 : ℝ) / 4)) * L2 ^ ((1 : ℝ) / 4) :=
            mul_le_mul hcube h14 (by positivity) (by positivity)
        _ = 64 * (L2 ^ ((3 : ℝ) / 4) * L2 ^ ((1 : ℝ) / 4)) := by ring
        _ = 64 * L2 := by rw [hpow]
    dsimp only [ε]; linarith only [hrat]
  have hε_ge_4M : 4000000 / L2 ≤ ε := by
    have h1 : 1 ≤ L3 ^ (3 : ℕ) := one_le_pow₀ hL3_gt1.le
    dsimp only [ε]
    have h2 := div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ L2 by linarith only [hL2_ge])
    linarith only [h2, show 4000000 / L2 = 4000000 * (1 / L2) by ring]
  set E_sub : ℝ := L * L3 / L2
  have hE_pos : 0 < E_sub := by dsimp only [E_sub]; positivity
  have hE_le_eps : 6200 * E_sub ≤ (ε / 100) * L := by
    have h1 : L3 ≤ L3 ^ (3 : ℕ) := by
      have hsq : L3 ≤ L3 ^ (2 : ℕ) := by nlinarith only [hL3_gt1]
      nlinarith only [hL3_gt1, hsq]
    have h2 : 6200 * (L3 / L2) ≤ 40000 * (L3 ^ (3 : ℕ) / L2) := by
      have hdiv := div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ L2 by linarith only [hL2_ge])
      have hnn : 0 ≤ L3 ^ (3 : ℕ) / L2 := by positivity
      linarith only [hdiv, hnn]
    have h3 := mul_le_mul_of_nonneg_right h2 hL_pos.le
    dsimp only [E_sub, ε]
    linarith only [h3, show 6200 * (L * L3 / L2) = 6200 * (L3 / L2) * L by ring,
      show 4000000 * (L3 ^ (3 : ℕ) / L2) / 100 * L = 40000 * (L3 ^ (3 : ℕ) / L2) * L by ring]
  have hexp_le_R100 : Real.exp (6200 * E_sub) ≤ (R_rem : ℝ) ^ (ε / 100) := by
    rw [Real.rpow_def_of_pos hRrem_pos]
    exact Real.exp_le_exp.mpr (by linarith only [hE_le_eps])
  -- Key: `smoothAnchorBudget R_rem ≤ 2 * R_rem^(ε / 8)` when `R_rem > R0`!
  have hbudget_le : smoothAnchorBudget R_rem ≤ 2 * (R_rem : ℝ) ^ (ε / 8) := by
    dsimp only [smoothAnchorBudget]
    have hL2p_ge : L2 ≤ log2R ((R_rem : ℝ) + 2) := by
      dsimp only [L2, log2R]
      exact Real.log_le_log (by norm_num) (max_le (le_max_left 3 _) (le_trans (Real.log_le_log hRrem_pos (by linarith)) (le_max_right 3 _)))
    have hL2p_le_2 : log2R ((R_rem : ℝ) + 2) ≤ 2 * L2 := by
      have hsq : (R_rem : ℝ) + 2 ≤ (R_rem : ℝ) ^ (2 : ℕ) := by nlinarith only [hRrem_ge2]
      have h1 := Real.log_le_log (by positivity) hsq; rw [Real.log_pow, Nat.cast_ofNat] at h1
      have h2 : log2R ((R_rem : ℝ) + 2) ≤ Real.log (2 * L) := by
        dsimp only [log2R]; exact Real.log_le_log (by norm_num) (max_le (by linarith only [hL_ge3]) h1)
      rw [Real.log_mul (by norm_num) hL_pos.ne', ← hL2_eq] at h2
      linarith only [h2, log_two_lt_one_m119, hL2_ge]
    have hL3p_le_2 : log3R ((R_rem : ℝ) + 2) ≤ 2 * L3 := by
      dsimp only [log3R]
      have hmax : max 3 (log2R ((R_rem : ℝ) + 2)) ≤ 2 * L2 := max_le (by linarith only [hL2_ge]) hL2p_le_2
      have h1 := Real.log_le_log (by norm_num) hmax
      rw [Real.log_mul (by norm_num) (by linarith only [hL2_ge]), ← hL3_eq] at h1
      linarith only [h1, log_two_lt_one_m119, hL3_gt1]
    have hexp_sm : (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2) ≤ ε / 8 := by
      have hcube : (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) ≤ 8 * L3 ^ (3 : ℕ) := by
        have h := pow_le_pow_left₀ (by linarith only [hL3p_gt1]) hL3p_le_2 3
        rw [mul_pow] at h; norm_num at h; exact h
      have hdiv : (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2) ≤ 8 * L3 ^ (3 : ℕ) / L2 :=
        div_le_div₀ (by positivity) hcube (by linarith only [hL2_gt1]) hL2p_ge
      dsimp only [ε]
      have hnn : 0 ≤ L3 ^ (3 : ℕ) / L2 := by positivity
      linarith only [hdiv, hnn, show 8 * L3 ^ (3 : ℕ) / L2 = 8 * (L3 ^ (3 : ℕ) / L2) by ring]
    have hmin_le : min ((1 : ℝ) / 16) ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) ≤ ε / 8 :=
      le_trans (min_le_right _ _) hexp_sm
    have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2] : 1 ≤ (R_rem : ℝ) + 2) hmin_le
    have h2 : ((R_rem : ℝ) + 2) ^ (ε / 8) ≤ (2 * (R_rem : ℝ)) ^ (ε / 8) :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hRrem_ge2]) (by positivity)
    rw [Real.mul_rpow (by norm_num) hRrem_pos.le] at h2
    have h2pow : (2 : ℝ) ^ (ε / 8) ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hε_le])
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right h2pow (by positivity)))
  have hQ_le_Qex_R : (Q : ℝ) ≤ 2 * Q_ex * (R_rem : ℝ) ^ (ε / 8) := by
    have hdiv : (Q : ℝ) / smoothAnchorBudget R_rem ≤ Q_ex := le_max_right 1 _
    have h1 := (div_le_iff₀ (smoothAnchorBudget_pos R_rem)).mp hdiv
    calc (Q : ℝ) ≤ Q_ex * smoothAnchorBudget R_rem := h1
      _ ≤ Q_ex * (2 * (R_rem : ℝ) ^ (ε / 8)) := mul_le_mul_of_nonneg_left hbudget_le (by linarith only [hQex_ge1])
      _ = 2 * Q_ex * (R_rem : ℝ) ^ (ε / 8) := by ring
  -- External scale `L_ext := Real.sqrt Q_ex * Real.exp (2100 * uTK) * L_R ^ (S_TK + 2)`!
  set L_ext : ℝ := Real.sqrt Q_ex * Real.exp (2100 * uTK) * L_R ^ (S_TK + 2)
  have hsqrtQ_ge1 : 1 ≤ Real.sqrt Q_ex := by
    rw [Real.le_sqrt (by norm_num) (by linarith only [hQex_ge1])]; norm_num; exact hQex_ge1
  have hLR_ge_L : L ≤ L_R := Real.log_le_log hRrem_pos (by exact_mod_cast (by omega : R_rem ≤ R + 2))
  have hLext_ge_LR : L_R ≤ L_ext := by
    dsimp only [L_ext]
    have h1 : (1 : ℝ) ≤ Real.exp (2100 * uTK) := Real.one_le_exp (by linarith only [huTK_ge1])
    have h2 : L_R ≤ L_R ^ (S_TK + 2) := le_self_pow₀ hLR_ge1 (by omega)
    have h12 : (1 : ℝ) ≤ Real.sqrt Q_ex * Real.exp (2100 * uTK) := by nlinarith only [hsqrtQ_ge1, h1]
    exact le_trans h2 (le_mul_of_one_le_left (by positivity) h12)
  have hLext_ge_L : L ≤ L_ext := le_trans hLR_ge_L hLext_ge_LR
  have hLext_ge1 : 1 ≤ L_ext := le_trans hLR_ge1 hLext_ge_LR
  have hLext_ge_exp40 : Real.exp ((10 : ℝ) ^ 40) ≤ L_ext := le_trans hL_ge_exp40 hLext_ge_L
  have hBR_sq_le : (Real.log (L_ext + 2)) ^ (2 : ℕ) ≤ L_ext ^ ((1 : ℝ) / 2) := by
    have h1 := log_sq_le_16_rpow_third_m119 hLext_ge1
    have h16_le : (16 : ℝ) ≤ L_ext ^ ((1 : ℝ) / 6) := by
      have h16_6 : (16 : ℝ) ^ (6 : ℕ) ≤ L_ext := by
        have hsum := Real.add_one_le_exp ((10 : ℝ) ^ 40)
        have hnum : (16 : ℝ) ^ (6 : ℕ) ≤ (10 : ℝ) ^ 40 + 1 := by norm_num
        linarith only [hsum, hnum, hLext_ge_exp40]
      have h := Real.rpow_le_rpow (by positivity) h16_6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_natCast (16 : ℝ) 6, ← Real.rpow_mul (by norm_num),
          show ((6 : ℕ) : ℝ) * ((1 : ℝ) / 6) = 1 by norm_num, Real.rpow_one] at h
      exact h
    have hpow : L_ext ^ ((1 : ℝ) / 6) * L_ext ^ ((1 : ℝ) / 3) = L_ext ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add (by linarith only [hLext_ge1])]; norm_num
    calc (Real.log (L_ext + 2)) ^ (2 : ℕ) ≤ 16 * L_ext ^ ((1 : ℝ) / 3) := h1
      _ ≤ L_ext ^ ((1 : ℝ) / 6) * L_ext ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right h16_le (by positivity)
      _ = L_ext ^ ((1 : ℝ) / 2) := hpow
  have hLext_sq : L_ext ^ (2 : ℕ) = Q_ex * Real.exp (4200 * uTK) * L_R ^ (2 * S_TK + 4) := by
    dsimp only [L_ext]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hQex_ge1]), ← Real.exp_natCast_mul, ← pow_mul]
    congr 1
    · congr 1; congr 1; push_cast; ring
    · congr 1; omega
  have hLext_cube : L_ext ^ (3 : ℕ) = Q_ex ^ ((3 : ℝ) / 2) * Real.exp (6300 * uTK) * L_R ^ (3 * S_TK + 6) := by
    dsimp only [L_ext]
    have hsq3 : (Real.sqrt Q_ex) ^ (3 : ℕ) = Q_ex ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Q_ex ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul (by linarith only [hQex_ge1])]
      norm_num
    rw [mul_pow, mul_pow, hsq3, ← Real.exp_natCast_mul, ← pow_mul]
    congr 1
    · congr 1; congr 1; push_cast; ring
    · congr 1; omega
  have hM3_le_sq : 2 * Q_ex * Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 3) ≤ L_ext ^ (2 : ℕ) := by
    rw [hLext_sq]
    have h2exp : 2 * Real.exp (4100 * uTK) ≤ Real.exp (4200 * uTK) := by
      have h2 : (2 : ℝ) ≤ Real.exp (100 * uTK) := by linarith only [Real.add_one_le_exp (100 * uTK), huTK_ge1]
      calc 2 * Real.exp (4100 * uTK) ≤ Real.exp (100 * uTK) * Real.exp (4100 * uTK) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = Real.exp (4200 * uTK) := by rw [← Real.exp_add]; congr 1; ring
    have hLRp : L_R ^ (2 * S_TK + 3) ≤ L_R ^ (2 * S_TK + 4) := pow_le_pow_right₀ hLR_ge1 (by omega)
    calc 2 * Q_ex * Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 3)
        = Q_ex * (2 * Real.exp (4100 * uTK)) * L_R ^ (2 * S_TK + 3) := by ring
      _ ≤ Q_ex * Real.exp (4200 * uTK) * L_R ^ (2 * S_TK + 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2exp (by linarith only [hQex_ge1])) hLRp (by positivity) (by positivity)
  have hM2_le_sq : Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 2) ≤ L_ext ^ (2 : ℕ) := by
    have h1 : L_R ^ (2 * S_TK + 2) ≤ L_R ^ (2 * S_TK + 3) := pow_le_pow_right₀ hLR_ge1 (by omega)
    have h2 : (1 : ℝ) ≤ 2 * Q_ex := by linarith only [hQex_ge1]
    have h3 : Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 2) ≤ (2 * Q_ex) * (Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 3)) :=
      le_trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (le_mul_of_one_le_left (by positivity) h2)
    linarith only [h3, hM3_le_sq, show (2 * Q_ex) * (Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 3)) =
      2 * Q_ex * Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 3) by ring]
  have hM1_le_sq : Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 1) ≤ L_ext ^ (2 : ℕ) :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLR_ge1 (by omega)) (Real.exp_pos _).le) hM2_le_sq
  -- Contradiction if `log c > RHS`!
  by_contra hnot; push Not at hnot
  set H : ℝ := Real.log (c_nat : ℝ)
  have hH_big_full : (R_rem : ℝ) ^ ε * L_ext ^ (3 : ℕ) < H := by
    have hRε : (R_rem : ℝ) ^ ε ≤ Real.exp (C_tot * Real.log ((R_rem : ℝ) + 2) *
        ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) := by
      rw [Real.rpow_def_of_pos hRrem_pos]
      refine Real.exp_le_exp.mpr ?_
      have hL_le : L ≤ Real.log ((R_rem : ℝ) + 2) := Real.log_le_log hRrem_pos (by linarith)
      have hL2_le_2 : log2R ((R_rem : ℝ) + 2) ≤ 2 * L2 := by
        have hsq : (R_rem : ℝ) + 2 ≤ (R_rem : ℝ) ^ (2 : ℕ) := by nlinarith only [hRrem_ge2]
        have h1 := Real.log_le_log (by positivity) hsq; rw [Real.log_pow, Nat.cast_ofNat] at h1
        have h2 : log2R ((R_rem : ℝ) + 2) ≤ Real.log (2 * L) := by
          dsimp only [log2R]; exact Real.log_le_log (by norm_num) (max_le (by linarith only [hL_ge3]) h1)
        rw [Real.log_mul (by norm_num) hL_pos.ne', ← hL2_eq] at h2
        linarith only [h2, log_two_lt_one_m119, hL2_ge]
      have hL3_mono : L3 ≤ log3R ((R_rem : ℝ) + 2) := by
        dsimp only [L3, log3R]
        refine Real.log_le_log (by norm_num) (max_le (le_max_left 3 _) (le_trans ?_ (le_max_right 3 _)))
        dsimp only [log2R]
        exact Real.log_le_log (by norm_num) (max_le (le_max_left 3 _) (le_trans hL_le (le_max_right 3 _)))
      have hfrac : L3 ^ (3 : ℕ) / L2 ≤ 2 * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by
        have h1 : L3 ^ (3 : ℕ) ≤ (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith only [hL3_gt1]) hL3_mono 3
        have h2 : L3 ^ (3 : ℕ) / (2 * L2) ≤ (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2) :=
          div_le_div₀ (by positivity) h1 (by linarith only [hL2p_gt1]) hL2_le_2
        linarith only [h2, show L3 ^ (3 : ℕ) / (2 * L2) = (L3 ^ (3 : ℕ) / L2) / 2 by ring]
      have hprod : L * (L3 ^ (3 : ℕ) / L2) ≤ 2 * (Real.log ((R_rem : ℝ) + 2) *
          ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) := by
        calc L * (L3 ^ (3 : ℕ) / L2)
            ≤ Real.log ((R_rem : ℝ) + 2) * (2 * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) :=
              mul_le_mul hL_le hfrac (by positivity) (by linarith only [hLrem2_ge1])
          _ = 2 * (Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) := by ring
      dsimp only [ε]
      have hnn : 0 ≤ Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) := by positivity
      have h4M : L * (4000000 * (L3 ^ (3 : ℕ) / L2)) = 4000000 * (L * (L3 ^ (3 : ℕ) / L2)) := by ring
      nlinarith only [h4M, hprod, hC_ge8M, hnn]
    have hLext3_le : L_ext ^ (3 : ℕ) ≤ Q_ex ^ ((3 : ℝ) / 2) * Real.exp (C_tot * uTK) * L_R ^ (3 * S_TK + 6) := by
      rw [hLext_cube]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith only [hC_ge8M, huTK_ge1])) (by positivity)) (by positivity)
    have hcomb : (R_rem : ℝ) ^ ε * L_ext ^ (3 : ℕ) ≤
        Real.exp (C_tot * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
          Q_ex ^ ((3 : ℝ) / 2) * Real.exp (C_tot * uTK) * L_R ^ (3 * S_TK + 6) := by
      calc (R_rem : ℝ) ^ ε * L_ext ^ (3 : ℕ)
          ≤ Real.exp (C_tot * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
              (Q_ex ^ ((3 : ℝ) / 2) * Real.exp (C_tot * uTK) * L_R ^ (3 * S_TK + 6)) :=
            mul_le_mul hRε hLext3_le (by positivity) (Real.exp_pos _).le
        _ = _ := by ring
    exact lt_of_le_of_lt hcomb hnot
  have hcop_ac : a.Coprime c_nat := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c_nat := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  -- Initial upper bound `H ≤ R_rem^7 * L_ext^4`!
  have hH_upper : H ≤ (R_rem : ℝ) ^ (7 : ℕ) * L_ext ^ (4 : ℕ) := by
    set M : ℝ := max 2 H
    have hM2 : 2 ≤ M := le_max_left 2 H
    have hlogM_ge1 : 1 ≤ Real.log (M + 2) :=
      le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by linarith only [hM2]))
    have h6120_le_L : 6120 * E_sub ≤ L := by
      have h1 : (ε / 100) * L ≤ L := mul_le_of_le_one_left hL_pos.le (by linarith only [hε_le])
      linarith only [hE_le_eps, h1, hE_pos]
    have hexp_le_Rrem : Real.exp (6120 * E_sub) ≤ (R_rem : ℝ) := by
      calc Real.exp (6120 * E_sub) ≤ Real.exp L := Real.exp_le_exp.mpr h6120_le_L
        _ = (R_rem : ℝ) := Real.exp_log hRrem_pos
    have hR8_le_R : (R_rem : ℝ) ^ (ε / 8) ≤ (R_rem : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (R_rem : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_le])
    set S_lo := (a * b * c_nat).primeFactors.filter (fun p => (a * b * c_nat).factorization p ≤ T)
    set S_anc := (a * b * c_nat).primeFactors.filter (fun p => (a * b * c_nat).factorization p ∈ E)
    set S_hi := remPrimesTE T E (a * b * c_nat)
    have hlog_abc_le : Real.log ((a * b * c_nat : ℕ) : ℝ) ≤
        (∑ p ∈ S_lo, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ S_anc, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ S_hi, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ)) := by
      rw [log_eq_sum_factorization_mul_log (Nat.mul_pos (Nat.mul_pos ha hb) hc1)]
      set S_anc' := (a * b * c_nat).primeFactors.filter (fun p => T < (a * b * c_nat).factorization p ∧ (a * b * c_nat).factorization p ∈ E)
      have hdisj1 : Disjoint S_lo S_anc' := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
      have hdisj2 : Disjoint (S_lo ∪ S_anc') S_hi := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_union.mp h1 with h | h
        · have := (Finset.mem_filter.mp h).2; have := (Finset.mem_filter.mp h2).2.1; omega
        · exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h).2.2
      have heq_u : (a * b * c_nat).primeFactors = (S_lo ∪ S_anc') ∪ S_hi := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, S_lo, S_anc', S_hi, remPrimesTE]
        constructor
        · intro hp
          by_cases h1 : (a * b * c_nat).factorization p ≤ T
          · exact Or.inl (Or.inl ⟨hp, h1⟩)
          · by_cases h2 : (a * b * c_nat).factorization p ∈ E
            · exact Or.inl (Or.inr ⟨hp, by omega, h2⟩)
            · exact Or.inr ⟨hp, by omega, h2⟩
        · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
      have hsub_anc : S_anc' ⊆ S_anc := fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.2⟩
      have hsum_anc_le : ∑ p ∈ S_anc', ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤
          ∑ p ∈ S_anc, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_anc fun p hp _ =>
          mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le))
      rw [heq_u, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      linarith only [hsum_anc_le]
    have hSlo_le : ∑ p ∈ S_lo, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤ L_ext ^ (2 : ℕ) := by
      have ha1 : ∑ p ∈ S_lo, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤ ∑ p ∈ S_lo, (T : ℝ) * Real.log (p : ℝ) :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.mp hp).2)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le))
      rw [← Finset.mul_sum] at ha1
      have hsum_log : ∑ p ∈ S_lo, Real.log (p : ℝ) ≤ L_R := by
        rw [← Real.log_prod (fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne')]
        have hprod_le : ∏ p ∈ S_lo, p ≤ R :=
          Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
        exact Real.log_le_log (Finset.prod_pos fun p hp =>
          Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
          (by rw [← Nat.cast_prod]; exact_mod_cast (by omega : ∏ p ∈ S_lo, p ≤ R + 2))
      have hT_exp : (T : ℝ) ≤ Real.exp (4100 * uTK) := by linarith only [Real.add_one_le_exp (4100 * uTK), hT_le_uTK, huTK_ge1]
      have hLR_p : L_R ≤ L_R ^ (2 * S_TK + 2) := le_self_pow₀ hLR_ge1 (by omega)
      exact le_trans ha1 (le_trans (mul_le_mul_of_nonneg_left hsum_log (Nat.cast_nonneg T))
        (le_trans (mul_le_mul hT_exp hLR_p (by linarith only [hLR_ge1]) (Real.exp_pos _).le) hM2_le_sq))
    have hSanc_raw := c_exp_multiAnchor_levels_sum_TL_subpoly hT ha hb hcop habc hL_sub hL_ge3 le_rfl
    dsimp only at hSanc_raw
    have hSanc_le : ∑ p ∈ S_anc, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤
        (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by
      have hQ_le_R : (Q : ℝ) ≤ 2 * Q_ex * (R_rem : ℝ) :=
        le_trans hQ_le_Qex_R (mul_le_mul_of_nonneg_left hR8_le_R (by positivity))
      have h1 : Real.exp (6120 * E_sub) * (R_rem : ℝ) ≤ (R_rem : ℝ) ^ (2 : ℕ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hexp_le_Rrem hRrem_pos.le
      have h2 : Real.exp (6120 * E_sub) * Real.exp (4100 * uTK) * (Q : ℝ) * L_R ^ (2 * S_TK + 3) ≤
          (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) := by
        calc _ ≤ Real.exp (6120 * E_sub) * Real.exp (4100 * uTK) * (2 * Q_ex * (R_rem : ℝ)) * L_R ^ (2 * S_TK + 3) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_le_R (by positivity)) (by positivity)
          _ = (Real.exp (6120 * E_sub) * (R_rem : ℝ)) * (2 * Q_ex * Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 3)) := by ring
          _ ≤ (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) := mul_le_mul h1 hM3_le_sq (by positivity) (by positivity)
      exact le_trans hSanc_raw (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hShi_raw := c_exp_smooth_high_part_TL_subpoly (T := T) (K := L_anc.card) (E := E) (Q := (R_rem : ℝ))
      hT hE_card ha hb hcop habc hL_ge3 le_rfl (Nat.cast_nonneg R_rem)
    dsimp only at hShi_raw
    have hfilt : S_hi.filter (fun p : ℕ => (p : ℝ) ≤ (R_rem : ℝ)) = S_hi :=
      Finset.filter_true_of_mem fun p hp => by
        exact_mod_cast Nat.le_of_dvd (remRadTE_pos T E _) (Finset.dvd_prod_of_mem id hp)
    rw [hfilt] at hShi_raw
    have hShi_le : ∑ p ∈ S_hi, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤
        (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by
      have h1 : Real.exp (6120 * E_sub) * (R_rem : ℝ) ≤ (R_rem : ℝ) ^ (2 : ℕ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hexp_le_Rrem hRrem_pos.le
      have h2 : Real.exp (6120 * E_sub) * Real.exp (4100 * uTK) * (R_rem : ℝ) * L_R ^ (2 * S_TK + 2) ≤
          (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) := by
        calc _ = (Real.exp (6120 * E_sub) * (R_rem : ℝ)) * (Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 2)) := by ring
          _ ≤ (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) := mul_le_mul h1 hM2_le_sq (by positivity) (by positivity)
      exact le_trans hShi_raw (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hH_le_abc : H ≤ Real.log ((a * b * c_nat : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hc1) (by exact_mod_cast Nat.le_mul_of_pos_left c_nat (Nat.mul_pos ha hb))
    have hR2_ge1 : (1 : ℝ) ≤ (R_rem : ℝ) ^ (2 : ℕ) := one_le_pow₀ (by linarith only [hRrem_ge2])
    have hLext2_ge1 : (1 : ℝ) ≤ L_ext ^ (2 : ℕ) := one_le_pow₀ hLext_ge1
    have hM3_ge1 : (1 : ℝ) ≤ (Real.log (M + 2)) ^ (3 : ℕ) := one_le_pow₀ hlogM_ge1
    have hSlo_full : L_ext ^ (2 : ℕ) ≤ (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by
      have h1 : L_ext ^ (2 : ℕ) ≤ (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) := by nlinarith only [hR2_ge1, hLext2_ge1]
      nlinarith only [h1, hM3_ge1, hLext2_ge1]
    have hM_le_prod : M ≤ 3 * (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := by
      dsimp only [M]
      refine max_le ?_ ?_
      · have h12 : (1 : ℝ) ≤ (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) := by nlinarith only [hR2_ge1, hLext2_ge1]
        nlinarith only [h12, hM3_ge1]
      · linarith only [hH_le_abc, hlog_abc_le, hSlo_le, hSanc_le, hShi_le, hSlo_full]
    have h64 := log_cube_le_64_sqrt_m119 (by linarith only [hM2] : 1 ≤ M)
    have h1 : M ≤ (192 * (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ)) * Real.sqrt M := by
      calc M ≤ 3 * (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) * (Real.log (M + 2)) ^ (3 : ℕ) := hM_le_prod
        _ ≤ 3 * (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) * (64 * Real.sqrt M) := mul_le_mul_of_nonneg_left h64 (by positivity)
        _ = (192 * (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ)) * Real.sqrt M := by ring
    have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by linarith only [hM2])
    have hsq_M : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (by linarith only [hM2])
    have hsqrt_le : Real.sqrt M ≤ 192 * (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ) := by nlinarith only [h1, hsq_M, hsqrt_pos]
    have hM_sq := pow_le_pow_left₀ hsqrt_pos.le hsqrt_le 2
    rw [Real.sq_sqrt (by linarith only [hM2])] at hM_sq
    have h36k_le : (36864 : ℝ) ≤ (R_rem : ℝ) ^ (3 : ℕ) := by
      have h1' : (36864 : ℝ) ≤ (R_rem : ℝ) := by
        have hsum := Real.sum_le_exp_of_nonneg (by linarith only [hL_ge3] : 0 ≤ L) 2
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        have h36k_L : (36864 : ℝ) ≤ L := by
          have h2 := Real.add_one_le_exp ((10 : ℝ) ^ 40)
          have hnum : (36864 : ℝ) ≤ (10 : ℝ) ^ 40 + 1 := by norm_num
          linarith only [h2, hnum, hL_ge_exp40]
        rw [Real.exp_log hRrem_pos] at hsum; linarith only [hsum, h36k_L]
      have hsq : (R_rem : ℝ) ≤ (R_rem : ℝ) ^ (2 : ℕ) := by nlinarith only [hRrem_ge2]
      nlinarith only [h1', hsq, hRrem_ge2]
    calc H ≤ M := le_max_right 2 H
      _ ≤ (192 * (R_rem : ℝ) ^ (2 : ℕ) * L_ext ^ (2 : ℕ)) ^ 2 := hM_sq
      _ = 36864 * (R_rem : ℝ) ^ (4 : ℕ) * L_ext ^ (4 : ℕ) := by ring
      _ ≤ (R_rem : ℝ) ^ (3 : ℕ) * (R_rem : ℝ) ^ (4 : ℕ) * L_ext ^ (4 : ℕ) := by gcongr
      _ = (R_rem : ℝ) ^ (7 : ℕ) * L_ext ^ (4 : ℕ) := by ring
  -- Bound `(log (max 2 H + 2))^3 ≤ exp(12 * E_sub) * L_ext^(1/2)`!
  have hlogM_cube_le : (Real.log (max 2 H + 2)) ^ (3 : ℕ) ≤ Real.exp (12 * E_sub) * L_ext ^ ((1 : ℝ) / 2) := by
    have hmax_le : max 2 H + 2 ≤ (R_rem : ℝ) ^ (8 : ℕ) * L_ext ^ (4 : ℕ) := by
      have hR7 : (2 : ℝ) ≤ (R_rem : ℝ) ^ (7 : ℕ) := le_trans hRrem_ge2 (le_self_pow₀ (by linarith only [hRrem_ge2]) (by omega))
      have hL4 : (1 : ℝ) ≤ L_ext ^ (4 : ℕ) := one_le_pow₀ hLext_ge1
      have h2_le : (2 : ℝ) ≤ (R_rem : ℝ) ^ (7 : ℕ) * L_ext ^ (4 : ℕ) := by nlinarith only [hR7, hL4]
      have h1 : max 2 H ≤ (R_rem : ℝ) ^ (7 : ℕ) * L_ext ^ (4 : ℕ) := max_le h2_le hH_upper
      have hR8 : 2 * (R_rem : ℝ) ^ (7 : ℕ) ≤ (R_rem : ℝ) ^ (8 : ℕ) := by
        have hp7 : (0 : ℝ) < (R_rem : ℝ) ^ (7 : ℕ) := pow_pos hRrem_pos 7
        have hpow8 : (R_rem : ℝ) ^ (8 : ℕ) = (R_rem : ℝ) * (R_rem : ℝ) ^ (7 : ℕ) := by ring
        nlinarith only [hRrem_ge2, hp7, hpow8]
      calc max 2 H + 2 ≤ 2 * ((R_rem : ℝ) ^ (7 : ℕ) * L_ext ^ (4 : ℕ)) := by linarith only [h1, h2_le]
        _ = (2 * (R_rem : ℝ) ^ (7 : ℕ)) * L_ext ^ (4 : ℕ) := by ring
        _ ≤ (R_rem : ℝ) ^ (8 : ℕ) * L_ext ^ (4 : ℕ) := mul_le_mul_of_nonneg_right hR8 (by positivity)
    have hlog_le : Real.log (max 2 H + 2) ≤ 24 * L * L_ext ^ ((1 : ℝ) / 6) := by
      have h2 : (2 : ℝ) ≤ max 2 H := le_max_left 2 H
      have h1 := Real.log_le_log (by linarith only [h2]) hmax_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      have hlogLext : Real.log L_ext ≤ 4 * L_ext ^ ((1 : ℝ) / 6) :=
        le_trans (Real.log_le_log (by linarith only [hLext_ge1]) (by linarith : L_ext ≤ L_ext + 2))
          (log_le_four_rpow_sixth_m119 hLext_ge1)
      have hLext6 : (1 : ℝ) ≤ L_ext ^ ((1 : ℝ) / 6) := Real.one_le_rpow hLext_ge1 (by norm_num)
      have h8L : 8 * L ≤ 8 * L * L_ext ^ ((1 : ℝ) / 6) := by nlinarith only [hL_pos, hLext6]
      have h16 : 4 * Real.log L_ext ≤ 16 * L * L_ext ^ ((1 : ℝ) / 6) := by
        have h1' : 4 * Real.log L_ext ≤ 16 * L_ext ^ ((1 : ℝ) / 6) := by linarith only [hlogLext]
        have hLext6_nn : 0 ≤ L_ext ^ ((1 : ℝ) / 6) := by positivity
        nlinarith only [h1', hL_ge3, hLext6_nn]
      linarith only [h1, h8L, h16]
    have hlog_nn : 0 ≤ Real.log (max 2 H + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) H])
    have hcube := pow_le_pow_left₀ hlog_nn hlog_le 3
    rw [mul_pow, ← Real.rpow_natCast (L_ext ^ ((1 : ℝ) / 6)) 3, ← Real.rpow_mul (by linarith only [hLext_ge1]),
        show ((1 : ℝ) / 6) * ((3 : ℕ) : ℝ) = 1 / 2 by norm_num] at hcube
    have h24L3 : (24 * L) ^ (3 : ℕ) ≤ Real.exp (12 * E_sub) := by
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Real.log_mul (by norm_num) hL_pos.ne']
      push_cast; rw [← hL2_eq]
      have hL2_le_E : L2 ≤ E_sub := by
        have hsq : L2 ≤ Real.sqrt L := by rw [hL2_eq]; exact log_le_sqrt_self_m119 hL_pos
        have h1 : L2 * L2 ≤ L := by
          have h := mul_le_mul hsq hsq (by linarith only [hL2_gt1]) (Real.sqrt_nonneg L)
          rwa [Real.mul_self_sqrt hL_pos.le] at h
        have h2 : L2 ≤ L / L2 := (le_div_iff₀ (by linarith only [hL2_gt1])).mpr h1
        have h3 : L / L2 ≤ E_sub := by
          have := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
          linarith only [this, show L / L2 * L3 = E_sub by dsimp only [E_sub]; ring]
        exact le_trans h2 h3
      have hlog24 : Real.log 24 ≤ 4 := by
        have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        have h4 : (24 : ℝ) ≤ Real.exp 4 := by
          calc (24 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he27 4
            _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
        have := Real.log_le_log (by norm_num) h4; rwa [Real.log_exp] at this
      linarith only [hlog24, hL2_le_E, hL2_ge]
    exact le_trans hcube (mul_le_mul_of_nonneg_right h24L3 (by positivity))
  have hlogM_nn_g : 0 ≤ Real.log (max 2 H + 2) := Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) H])
  have hLext_pow52 : L_ext ^ (2 : ℕ) * L_ext ^ ((1 : ℝ) / 2) = L_ext ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_natCast L_ext 2, ← Real.rpow_add (by linarith only [hLext_ge1])]; norm_num
  -- Archimedean gaps for `a` and `b`!
  have hgap_ab : H - Real.log (a : ℝ) ≤ (R_rem : ℝ) ^ (ε / 16) * L_ext ^ ((5 : ℝ) / 2) ∧
      H - Real.log (b : ℝ) ≤ (R_rem : ℝ) ^ (ε / 16) * L_ext ^ ((5 : ℝ) / 2) := by
    have hR100_16 : (R_rem : ℝ) ^ (ε / 100) ≤ (R_rem : ℝ) ^ (ε / 16) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_pos])
    have hgap_of_le : ∀ {u v : ℕ}, 1 ≤ u → 1 ≤ v → u ≤ v → u.Coprime v → u + v = c_nat →
        remRadTE T E (v * c_nat) ≤ R_rem → rad (v * c_nat) ≤ R →
        H - Real.log (u : ℝ) ≤ (R_rem : ℝ) ^ (ε / 16) * L_ext ^ ((5 : ℝ) / 2) ∧
        H - Real.log (v : ℝ) ≤ (R_rem : ℝ) ^ (ε / 16) * L_ext ^ ((5 : ℝ) / 2) := by
      intro u v hu hv huv hcop_uv huvc hhi_vc hrad_vc
      have h1 := c_exp_arch_gap_TL_subpoly (T := T) (K := L_anc.card) (E := E) hT hE_card hu hv huv hcop_uv huvc hL_ge3 hhi_vc hrad_vc
      dsimp only at h1
      have h2 : H - Real.log (u : ℝ) ≤ Real.exp (6132 * E_sub) * L_ext ^ ((5 : ℝ) / 2) := by
        calc H - Real.log (u : ℝ)
            ≤ Real.exp (6120 * E_sub) * Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 1) * (Real.log (max 2 H + 2)) ^ (3 : ℕ) := h1
          _ ≤ Real.exp (6120 * E_sub) * L_ext ^ (2 : ℕ) * (Real.exp (12 * E_sub) * L_ext ^ ((1 : ℝ) / 2)) := by
              rw [mul_assoc (Real.exp (6120 * E_sub))]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hM1_le_sq (Real.exp_pos _).le) hlogM_cube_le (by positivity) (by positivity)
          _ = (Real.exp (6120 * E_sub) * Real.exp (12 * E_sub)) * (L_ext ^ (2 : ℕ) * L_ext ^ ((1 : ℝ) / 2)) := by ring
          _ = Real.exp (6132 * E_sub) * L_ext ^ ((5 : ℝ) / 2) := by rw [← Real.exp_add, hLext_pow52]; congr 2; ring
      have h3 : Real.exp (6132 * E_sub) ≤ (R_rem : ℝ) ^ (ε / 16) :=
        le_trans (Real.exp_le_exp.mpr (by linarith only [hE_pos])) (le_trans hexp_le_R100 hR100_16)
      have h4 : H - Real.log (u : ℝ) ≤ (R_rem : ℝ) ^ (ε / 16) * L_ext ^ ((5 : ℝ) / 2) :=
        le_trans h2 (mul_le_mul_of_nonneg_right h3 (by positivity))
      have hu_le_v : Real.log (u : ℝ) ≤ Real.log (v : ℝ) := Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast huv)
      exact ⟨h4, by linarith only [h4, hu_le_v]⟩
    rcases le_total a b with hab | hba
    · have hhi_bc : remRadTE T E (b * c_nat) ≤ R_rem := by
        have h1 := remRadTE_le_mul_of_coprime (T := T) (E := E) (Nat.mul_pos hb hc1) ha (Nat.Coprime.mul_left hcop.symm hcop_ac.symm)
        rwa [show b * c_nat * a = a * b * c_nat by ring] at h1
      exact hgap_of_le ha hb hab hcop habc hhi_bc
        (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
          (Nat.primeFactors_mono ⟨a, by ring⟩ (Nat.mul_pos (Nat.mul_pos ha hb) hc1).ne')))
    · have hhi_ac : remRadTE T E (a * c_nat) ≤ R_rem := by
        have h1 := remRadTE_le_mul_of_coprime (T := T) (E := E) (Nat.mul_pos ha hc1) hb (Nat.Coprime.mul_left hcop hcop_bc.symm)
        rwa [show a * c_nat * b = a * b * c_nat by ring] at h1
      have h := hgap_of_le hb ha hba hcop.symm (by omega) hhi_ac
        (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
          (Nat.primeFactors_mono ⟨b, by ring⟩ (Nat.mul_pos (Nat.mul_pos ha hb) hc1).ne')))
      exact ⟨h.2, h.1⟩
  -- Excluded + smooth high part bound: `≤ R_rem^(ε/4) * L_ext^(5/2)`!
  have hεL_ge : 1000 * L ^ ((3 : ℝ) / 4) ≤ ε * L := by
    have hL2_le : L2 ≤ 4 * L ^ ((1 : ℝ) / 4) := by rw [hL2_eq]; exact log_le_four_rpow_quarter_m119 hL_pos
    have hpow_split : L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) = L := by rw [← Real.rpow_add hL_pos]; norm_num
    have h1 : 1000000 * L ^ ((3 : ℝ) / 4) ≤ (4000000 / L2) * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hL2_ge] : 0 < L2)]
      calc 1000000 * L ^ ((3 : ℝ) / 4) * L2
          ≤ 1000000 * L ^ ((3 : ℝ) / 4) * (4 * L ^ ((1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hL2_le (by positivity)
        _ = 4000000 * (L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4)) := by ring
        _ = 4000000 * L := by rw [hpow_split]
    have h2 : (4000000 / L2) * L ≤ ε * L := mul_le_mul_of_nonneg_right hε_ge_4M hL_pos.le
    have hnn : 0 ≤ L ^ ((3 : ℝ) / 4) := by positivity
    linarith only [h1, h2, hnn]
  have hsmooth : ∑ q ∈ (a * b * c_nat).primeFactors.filter (fun q : ℕ =>
        q ∉ remPrimesTE T E (a * b * c_nat) ∨ (q : ℝ) ≤ (R_rem : ℝ) ^ (ε / 8)),
      ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ) ≤ (R_rem : ℝ) ^ (ε / 4) * L_ext ^ ((5 : ℝ) / 2) := by
    set S_tot := (a * b * c_nat).primeFactors.filter (fun q : ℕ =>
      q ∉ remPrimesTE T E (a * b * c_nat) ∨ (q : ℝ) ≤ (R_rem : ℝ) ^ (ε / 8))
    set S_lo := (a * b * c_nat).primeFactors.filter (fun p => (a * b * c_nat).factorization p ≤ T)
    set S_anc' := (a * b * c_nat).primeFactors.filter (fun p => T < (a * b * c_nat).factorization p ∧ (a * b * c_nat).factorization p ∈ E)
    set S_anc := (a * b * c_nat).primeFactors.filter (fun p => (a * b * c_nat).factorization p ∈ E)
    set S_hi_sm := (remPrimesTE T E (a * b * c_nat)).filter (fun q : ℕ => (q : ℝ) ≤ (R_rem : ℝ) ^ (ε / 8))
    have hsub_u : S_tot ⊆ (S_lo ∪ S_anc') ∪ S_hi_sm := fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hqpf, hnot | hle⟩
      · by_cases h1 : (a * b * c_nat).factorization q ≤ T
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqpf, h1⟩))
        · by_cases h2 : (a * b * c_nat).factorization q ∈ E
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqpf, by omega, h2⟩))
          · exfalso; exact hnot (Finset.mem_filter.mpr ⟨hqpf, by omega, h2⟩)
      · by_cases h1 : (a * b * c_nat).factorization q ≤ T
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqpf, h1⟩))
        · by_cases h2 : (a * b * c_nat).factorization q ∈ E
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqpf, by omega, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqpf, by omega, h2⟩, hle⟩)
    have hdisj1 : Disjoint S_lo S_anc' := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
    have hdisj2 : Disjoint (S_lo ∪ S_anc') S_hi_sm := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have hhi := (Finset.mem_filter.mp h2).1
      rcases Finset.mem_union.mp h1 with h | h
      · have := (Finset.mem_filter.mp h).2; have := (Finset.mem_filter.mp hhi).2.1; omega
      · exact (Finset.mem_filter.mp hhi).2.2 (Finset.mem_filter.mp h).2.2
    have hsum_u : ∑ q ∈ S_tot, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ) ≤
        (∑ q ∈ S_lo, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ S_anc', ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ S_hi_sm, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) := by
      rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2]
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun q hq _ => ?_
      have hqp : q.Prime := by
        rcases Finset.mem_union.mp hq with h | h
        · rcases Finset.mem_union.mp h with h1 | h1 <;> exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1
        · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hqp.one_lt.le))
    have hSlo_le : ∑ p ∈ S_lo, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤ L_ext ^ ((5 : ℝ) / 2) := by
      have ha1 : ∑ p ∈ S_lo, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤ ∑ p ∈ S_lo, (T : ℝ) * Real.log (p : ℝ) :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.mp hp).2)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le))
      rw [← Finset.mul_sum] at ha1
      have hsum_log : ∑ p ∈ S_lo, Real.log (p : ℝ) ≤ L_R := by
        rw [← Real.log_prod (fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne')]
        have hprod_le : ∏ p ∈ S_lo, p ≤ R :=
          Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
        exact Real.log_le_log (Finset.prod_pos fun p hp =>
          Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
          (by rw [← Nat.cast_prod]; exact_mod_cast (by omega : ∏ p ∈ S_lo, p ≤ R + 2))
      have hT_exp : (T : ℝ) ≤ Real.exp (4100 * uTK) := by linarith only [Real.add_one_le_exp (4100 * uTK), hT_le_uTK, huTK_ge1]
      have hLR_p : L_R ≤ L_R ^ (2 * S_TK + 2) := le_self_pow₀ hLR_ge1 (by omega)
      have h2_le_52 : L_ext ^ (2 : ℕ) ≤ L_ext ^ ((5 : ℝ) / 2) := by
        rw [← Real.rpow_natCast L_ext 2]; exact Real.rpow_le_rpow_of_exponent_le hLext_ge1 (by norm_num)
      exact le_trans ha1 (le_trans (mul_le_mul_of_nonneg_left hsum_log (Nat.cast_nonneg T))
        (le_trans (mul_le_mul hT_exp hLR_p (by linarith only [hLR_ge1]) (Real.exp_pos _).le) (le_trans hM2_le_sq h2_le_52)))
    have hSanc_le : ∑ p ∈ S_anc', ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤
        (R_rem : ℝ) ^ (ε / 100) * (R_rem : ℝ) ^ (ε / 8) * L_ext ^ ((5 : ℝ) / 2) := by
      have hsub_anc : S_anc' ⊆ S_anc := fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.2⟩
      have h1 : ∑ p ∈ S_anc', ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤
          ∑ p ∈ S_anc, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_anc fun p hp _ =>
          mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le))
      have h2 := c_exp_multiAnchor_levels_sum_TL_subpoly hT ha hb hcop habc hL_sub hL_ge3 le_rfl
      dsimp only at h2
      calc ∑ p ∈ S_anc', ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ)
          ≤ Real.exp (6120 * E_sub) * Real.exp (4100 * uTK) * (Q : ℝ) * L_R ^ (2 * S_TK + 3) * (Real.log (max 2 H + 2)) ^ (3 : ℕ) := le_trans h1 h2
        _ ≤ Real.exp (6120 * E_sub) * Real.exp (4100 * uTK) * (2 * Q_ex * (R_rem : ℝ) ^ (ε / 8)) * L_R ^ (2 * S_TK + 3) * (Real.log (max 2 H + 2)) ^ (3 : ℕ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_le_Qex_R (by positivity)) (by positivity)) (by positivity)
        _ = Real.exp (6120 * E_sub) * (R_rem : ℝ) ^ (ε / 8) * (2 * Q_ex * Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 3)) * (Real.log (max 2 H + 2)) ^ (3 : ℕ) := by ring
        _ ≤ Real.exp (6120 * E_sub) * (R_rem : ℝ) ^ (ε / 8) * L_ext ^ (2 : ℕ) * (Real.exp (12 * E_sub) * L_ext ^ ((1 : ℝ) / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hM3_le_sq (by positivity)) hlogM_cube_le (by positivity) (by positivity)
        _ = (Real.exp (6120 * E_sub) * Real.exp (12 * E_sub)) * (R_rem : ℝ) ^ (ε / 8) * (L_ext ^ (2 : ℕ) * L_ext ^ ((1 : ℝ) / 2)) := by ring
        _ = Real.exp (6132 * E_sub) * (R_rem : ℝ) ^ (ε / 8) * L_ext ^ ((5 : ℝ) / 2) := by rw [← Real.exp_add, hLext_pow52]; congr 3; ring
        _ ≤ (R_rem : ℝ) ^ (ε / 100) * (R_rem : ℝ) ^ (ε / 8) * L_ext ^ ((5 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (le_trans (Real.exp_le_exp.mpr (by linarith only [hE_pos])) hexp_le_R100) (by positivity)) (by positivity)
    have hShi_le : ∑ p ∈ S_hi_sm, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ) ≤
        (R_rem : ℝ) ^ (ε / 100) * (R_rem : ℝ) ^ (ε / 8) * L_ext ^ ((5 : ℝ) / 2) := by
      have h1 := c_exp_smooth_high_part_TL_subpoly (T := T) (K := L_anc.card) (E := E) (Q := (R_rem : ℝ) ^ (ε / 8))
        hT hE_card ha hb hcop habc hL_ge3 le_rfl (by positivity)
      dsimp only at h1
      calc ∑ p ∈ S_hi_sm, ((a * b * c_nat).factorization p : ℝ) * Real.log (p : ℝ)
          ≤ Real.exp (6120 * E_sub) * Real.exp (4100 * uTK) * (R_rem : ℝ) ^ (ε / 8) * L_R ^ (2 * S_TK + 2) * (Real.log (max 2 H + 2)) ^ (3 : ℕ) := h1
        _ = Real.exp (6120 * E_sub) * (R_rem : ℝ) ^ (ε / 8) * (Real.exp (4100 * uTK) * L_R ^ (2 * S_TK + 2)) * (Real.log (max 2 H + 2)) ^ (3 : ℕ) := by ring
        _ ≤ Real.exp (6120 * E_sub) * (R_rem : ℝ) ^ (ε / 8) * L_ext ^ (2 : ℕ) * (Real.exp (12 * E_sub) * L_ext ^ ((1 : ℝ) / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hM2_le_sq (by positivity)) hlogM_cube_le (by positivity) (by positivity)
        _ = (Real.exp (6120 * E_sub) * Real.exp (12 * E_sub)) * (R_rem : ℝ) ^ (ε / 8) * (L_ext ^ (2 : ℕ) * L_ext ^ ((1 : ℝ) / 2)) := by ring
        _ = Real.exp (6132 * E_sub) * (R_rem : ℝ) ^ (ε / 8) * L_ext ^ ((5 : ℝ) / 2) := by rw [← Real.exp_add, hLext_pow52]; congr 3; ring
        _ ≤ (R_rem : ℝ) ^ (ε / 100) * (R_rem : ℝ) ^ (ε / 8) * L_ext ^ ((5 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (le_trans (Real.exp_le_exp.mpr (by linarith only [hE_pos])) hexp_le_R100) (by positivity)) (by positivity)
    have h3_le_R : (3 : ℝ) ≤ (R_rem : ℝ) ^ (ε / 16) := by
      rw [Real.rpow_def_of_pos hRrem_pos]
      have h1 : (3 : ℝ) ≤ (1 / 16) * (ε * L) := by
        have hL34 : (1 : ℝ) ≤ L ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith only [hL_ge3]) (by norm_num)
        linarith only [hεL_ge, hL34]
      exact le_trans (by linarith only [h1, show L * (ε / 16) = (1 / 16) * (ε * L) by ring]) (Real.add_one_le_exp _)
    have hcomb : 1 + 2 * ((R_rem : ℝ) ^ (ε / 100) * (R_rem : ℝ) ^ (ε / 8)) ≤ (R_rem : ℝ) ^ (ε / 4) := by
      have h1 : (R_rem : ℝ) ^ (ε / 100) * (R_rem : ℝ) ^ (ε / 8) = (R_rem : ℝ) ^ (27 * ε / 200) := by
        rw [← Real.rpow_add hRrem_pos]; congr 1; ring
      have hge1 : (1 : ℝ) ≤ (R_rem : ℝ) ^ (27 * ε / 200) := Real.one_le_rpow (by linarith only [hRrem_ge2]) (by positivity)
      have h2 : (R_rem : ℝ) ^ (ε / 16) * (R_rem : ℝ) ^ (27 * ε / 200) ≤ (R_rem : ℝ) ^ (ε / 4) := by
        rw [← Real.rpow_add hRrem_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hRrem_ge2]) (by linarith only [hε_pos])
      calc 1 + 2 * ((R_rem : ℝ) ^ (ε / 100) * (R_rem : ℝ) ^ (ε / 8))
          = 1 + 2 * (R_rem : ℝ) ^ (27 * ε / 200) := by rw [h1]
        _ ≤ 3 * (R_rem : ℝ) ^ (27 * ε / 200) := by linarith only [hge1]
        _ ≤ (R_rem : ℝ) ^ (ε / 16) * (R_rem : ℝ) ^ (27 * ε / 200) := mul_le_mul_of_nonneg_right h3_le_R (by positivity)
        _ ≤ (R_rem : ℝ) ^ (ε / 4) := h2
    calc ∑ q ∈ S_tot, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)
        ≤ (1 + 2 * ((R_rem : ℝ) ^ (ε / 100) * (R_rem : ℝ) ^ (ε / 8))) * L_ext ^ ((5 : ℝ) / 2) := by
            linarith only [hsum_u, hSlo_le, hSanc_le, hShi_le]
      _ ≤ (R_rem : ℝ) ^ (ε / 4) * L_ext ^ ((5 : ℝ) / 2) := mul_le_mul_of_nonneg_right hcomb (by positivity)
  exact subset_sheared_abc_contradiction ha hb hcop habc
    (Finset.filter_subset _ _) rfl hRrem_gt_real rfl hLext_ge1 hLext_ge_L hBR_sq_le
    hH_big_full hH_upper hgap_ab.1 hgap_ab.2 hsmooth

/-- **따름정리 119.4 (`unconditional_global_smooth_hull_sharp_subpoly_abc` — 정규 `Q`-평활 포락 근기 `abc`!)**:
    절대 상수 $C > 0$가 존재하여, **모든** $T \ge 1, Q \ge 2$와 **모든** 서로소 $a + b = c$에서
    $Q$ 이하의 모든 소인수가 달성하는 지수 준위를 자동 제거한 정규 평활-비앵커 근기
    $R_{\mathrm{unanc}} := R_{>T, \mathrm{unanc}(Q)}(abc)$에 대해:
    $$\log c \le \exp\!\left(C \log(R_{\mathrm{unanc}} + 2) \frac{(\log_3(R_{\mathrm{unanc}} + 2))^3}{\log_2(R_{\mathrm{unanc}} + 2)}\right)
      \cdot (\mathrm{excessAnchorScale}\; Q\; R_{\mathrm{unanc}})^{3/2}
      \cdot \exp(C ((T + Q) \log(T + Q + 2))) \cdot (\log(R + 2))^{3(T + Q) + 6}.$$ -/
theorem unconditional_global_smooth_hull_sharp_subpoly_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T Q a b c : ℕ), 1 ≤ T → 2 ≤ Q → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let R : ℕ := rad (a * b * c)
        let R_un : ℕ := smoothUnanchoredRad T Q (a * b * c)
        Real.log (c : ℝ) ≤
          Real.exp (C * Real.log ((R_un : ℝ) + 2) *
            ((log3R ((R_un : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_un : ℝ) + 2))) *
            (excessAnchorScale Q R_un) ^ ((3 : ℝ) / 2) *
            Real.exp (C * (((T + Q : ℕ) : ℝ) * Real.log (((T + Q : ℕ) : ℝ) + 2))) *
            (Real.log ((R : ℝ) + 2)) ^ (3 * (T + Q) + 6) := by
  obtain ⟨C, hC_pos, hC⟩ := unconditional_global_multiAnchor_sharp_subpoly_abc
  refine ⟨C, hC_pos, ?_⟩
  intro T Q a b c hT hQ ha hb hcop habc
  dsimp only
  set m := a * b * c
  set L_anc := smoothAnchorSet Q m
  have h1 := hC T a b c L_anc hT ha hb hcop habc (Finset.filter_subset _ _)
  dsimp only at h1
  have hcard_le : L_anc.card ≤ Q := by
    have hsub : L_anc ⊆ Finset.Icc 1 Q := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpf, hpQ⟩
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpf).pos, hpQ⟩
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hQanc_le : anchorMax L_anc ≤ Q := by
    dsimp only [anchorMax]
    refine max_le (by omega) ?_
    exact Finset.sup_le fun p hp => (Finset.mem_filter.mp hp).2
  have hQex_mono : excessAnchorScale (anchorMax L_anc) (smoothUnanchoredRad T Q m) ≤
      excessAnchorScale Q (smoothUnanchoredRad T Q m) :=
    max_le (le_max_left 1 _) (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hQanc_le)
      (smoothAnchorBudget_pos _).le) (le_max_right 1 _))
  have hQex32 : (excessAnchorScale (anchorMax L_anc) (smoothUnanchoredRad T Q m)) ^ ((3 : ℝ) / 2) ≤
      (excessAnchorScale Q (smoothUnanchoredRad T Q m)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (by linarith only [excessAnchorScale_ge_one (anchorMax L_anc) (smoothUnanchoredRad T Q m)])
      hQex_mono (by norm_num)
  have hS_le : T + L_anc.card ≤ T + Q := by omega
  have hu_mono : ((T + L_anc.card : ℕ) : ℝ) * Real.log (((T + L_anc.card : ℕ) : ℝ) + 2) ≤
      ((T + Q : ℕ) : ℝ) * Real.log (((T + Q : ℕ) : ℝ) + 2) := by
    have hr : ((T + L_anc.card : ℕ) : ℝ) ≤ ((T + Q : ℕ) : ℝ) := by exact_mod_cast hS_le
    exact mul_le_mul hr (Real.log_le_log (by positivity) (by linarith))
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (T + L_anc.card)])) (Nat.cast_nonneg _)
  have hexp_le : Real.exp (C * (((T + L_anc.card : ℕ) : ℝ) * Real.log (((T + L_anc.card : ℕ) : ℝ) + 2))) ≤
      Real.exp (C * (((T + Q : ℕ) : ℝ) * Real.log (((T + Q : ℕ) : ℝ) + 2))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu_mono hC_pos.le)
  have hLR_ge1 : 1 ≤ Real.log ((rad m : ℝ) + 2) :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by exact_mod_cast (by have := rad_pos m; omega : 3 ≤ rad m + 2)))
  have hpow_le : (Real.log ((rad m : ℝ) + 2)) ^ (3 * (T + L_anc.card) + 6) ≤
      (Real.log ((rad m : ℝ) + 2)) ^ (3 * (T + Q) + 6) :=
    pow_le_pow_right₀ hLR_ge1 (by omega)
  have hQex_nn : 0 ≤ (excessAnchorScale (anchorMax L_anc) (smoothUnanchoredRad T Q m)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_nonneg (by linarith only [excessAnchorScale_ge_one (anchorMax L_anc) (smoothUnanchoredRad T Q m)]) _
  have hQexQ_nn : 0 ≤ (excessAnchorScale Q (smoothUnanchoredRad T Q m)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_nonneg (by linarith only [excessAnchorScale_ge_one Q (smoothUnanchoredRad T Q m)]) _
  have hLR_nn : 0 ≤ Real.log ((rad m : ℝ) + 2) := by linarith only [hLR_ge1]
  exact le_trans h1 (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hQex32 (Real.exp_pos _).le)
    hexp_le (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hQexQ_nn)) hpow_le (pow_nonneg hLR_nn _) (by positivity))

/-- **따름정리 119.5 (`unconditional_global_polylog_abc_of_almost_multiAnchored`)**:
    임의의 $T \ge 1, K \ge 0, A > 0, B \ge 0$에 대해 상수 $C > 0$가 존재하여,
    $|\mathcal{L}| \le K$, $\mathrm{anchorMax}(\mathcal{L}) \le (\log(R + 2))^B$,
    $$R_{>T, \notin \mathcal{E}(\mathcal{L})}(abc) \le \exp\!\left(A \cdot \frac{\log_2(R + 2) \cdot \log_3(R + 2)}{(\log_4(R + 2))^3}\right)$$
    를 만족하는 **모든** 서로소 $a + b = c$에서 순수 다항로그 상계
    $$\log c \le (\log(\operatorname{rad}(abc) + 2))^C$$
    가 성립한다! -/
theorem unconditional_global_polylog_abc_of_almost_multiAnchored
    (T K : ℕ) (hT : 1 ≤ T) (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C_pol : ℝ, 0 < C_pol ∧
      ∀ (a b c : ℕ) (L_anc : Finset ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        L_anc ⊆ (a * b * c).primeFactors → L_anc.card ≤ K →
        let R : ℕ := rad (a * b * c)
        let R_rem : ℕ := remRadTE T (anchorLevels L_anc (a * b * c)) (a * b * c)
        (anchorMax L_anc : ℝ) ≤ (Real.log ((R : ℝ) + 2)) ^ B →
        (R_rem : ℝ) ≤ Real.exp (A * (log2R ((R : ℝ) + 2) * log3R ((R : ℝ) + 2) / (log4R ((R : ℝ) + 2)) ^ (3 : ℕ))) →
        Real.log (c : ℝ) ≤ (Real.log ((R : ℝ) + 2)) ^ C_pol := by
  obtain ⟨C0, hC0_pos, hC0⟩ := unconditional_global_multiAnchor_sharp_subpoly_abc
  have hrat_ub : ∀ x : ℝ, (log3R x) ^ (3 : ℕ) / log2R x ≤ 64 := fun x => by
    have hL2_gt1 : 1 < log2R x := log2R_gt_one_m119 x
    have hL2_pos : 0 < log2R x := by linarith only [hL2_gt1]
    have hL3_le : log3R x ≤ 4 * (max 3 (log2R x)) ^ ((1 : ℝ) / 4) :=
      log_le_four_rpow_quarter_m119 (by linarith [le_max_left (3 : ℝ) (log2R x)])
    have hL3_pos : 0 < log3R x := by linarith only [log3R_gt_one_m119 x]
    by_cases h3 : log2R x ≤ 3
    · have heq : log3R x = Real.log 3 := by dsimp only [log3R]; rw [max_eq_left h3]
      have hlog3 : Real.log 3 ≤ 2 := by
        have h3e : (3 : ℝ) ≤ Real.exp 2 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        have := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at this
      have hcube : (log3R x) ^ (3 : ℕ) ≤ 8 := by
        rw [heq]; calc (Real.log 3) ^ (3 : ℕ) ≤ 2 ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith only [one_lt_log_three_m119]) hlog3 3
          _ = 8 := by norm_num
      rw [div_le_iff₀ hL2_pos]; linarith only [hcube, hL2_gt1]
    · push Not at h3; rw [max_eq_right h3.le] at hL3_le
      have hcube : (log3R x) ^ (3 : ℕ) ≤ 64 * (log2R x) ^ ((3 : ℝ) / 4) := by
        have h := pow_le_pow_left₀ hL3_pos.le hL3_le 3
        rw [mul_pow, ← Real.rpow_natCast ((log2R x) ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul hL2_pos.le] at h
        norm_num at h; exact h
      have h34_le : (log2R x) ^ ((3 : ℝ) / 4) ≤ log2R x := by
        conv_rhs => rw [← Real.rpow_one (log2R x)]
        exact Real.rpow_le_rpow_of_exponent_le hL2_gt1.le (by norm_num)
      rw [div_le_iff₀ hL2_pos]; linarith only [hcube, h34_le]
  set S_cap : ℕ := T + K
  set uCap : ℝ := (S_cap : ℝ) * Real.log ((S_cap : ℝ) + 2)
  have hScap_r : (1 : ℝ) ≤ (S_cap : ℝ) := by exact_mod_cast (by omega : 1 ≤ S_cap)
  have huCap_ge1 : 1 ≤ uCap := by
    dsimp only [uCap]
    have hlogS : 1 ≤ Real.log ((S_cap : ℝ) + 2) :=
      le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by linarith only [hScap_r]))
    nlinarith only [hScap_r, hlogS]
  set K_big : ℝ := max 3 (A + 150)
  set C_A : ℝ := 1000 * C0 * (A + 200) ^ (4 : ℕ)
  set C_pol : ℝ := C_A + 4 * C0 * uCap + ((3 : ℝ) / 2) * B + ((3 * S_cap + 6 : ℕ) : ℝ) + 10
  have hCpol_pos : 0 < C_pol := by dsimp only [C_pol, C_A]; positivity
  refine ⟨C_pol, hCpol_pos, ?_⟩
  intro a b c L_anc ha hb hcop habc hL_sub hL_card
  dsimp only
  set R : ℕ := rad (a * b * c)
  set R_rem : ℕ := remRadTE T (anchorLevels L_anc (a * b * c)) (a * b * c)
  intro hQ_le hRrem_le
  have hmain := hC0 T a b c L_anc hT ha hb hcop habc hL_sub
  dsimp only at hmain
  set L_R : ℝ := Real.log ((R : ℝ) + 2)
  set L2R : ℝ := log2R ((R : ℝ) + 2)
  set L3R : ℝ := log3R ((R : ℝ) + 2)
  set L4R : ℝ := log4R ((R : ℝ) + 2)
  have hLR_ge1 : 1 ≤ L_R :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by exact_mod_cast (by have := rad_pos (a * b * c); omega : 3 ≤ R + 2)))
  have hL2R_gt1 : 1 < L2R := log2R_gt_one_m119 _
  have hL3R_gt1 : 1 < L3R := log3R_gt_one_m119 _
  have hL4R_gt1 : 1 < L4R := by
    dsimp only [L4R, log4R]
    exact lt_of_lt_of_le one_lt_log_three_m119 (Real.log_le_log (by norm_num) (le_max_left 3 _))
  have hc2 : 2 ≤ c := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    exact le_trans hq0.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq0, dvd_mul_of_dvd_right hq0dvd (a * b), (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)).ne'⟩)))
  have hlogLR_ge_quarter : (1 : ℝ) / 4 ≤ Real.log L_R := by
    have h4 : (4 : ℝ) ≤ (R : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ R + 2)
    have hLR_ge : (13 : ℝ) / 10 ≤ L_R := by
      have he13 : Real.exp (13 / 10 : ℝ) ≤ 4 := by
        have h2 := Real.log_two_gt_d9
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        have h13 : (13 : ℝ) / 10 ≤ Real.log 4 := by linarith only [h2, hlog4]
        have := Real.exp_le_exp.mpr h13; rwa [Real.exp_log (by norm_num)] at this
      have := Real.log_le_log (Real.exp_pos _) (le_trans he13 h4); rwa [Real.log_exp] at this
    have he025 : Real.exp (1 / 4 : ℝ) ≤ 13 / 10 := by
      have hsq : Real.exp (1 / 4 : ℝ) ^ (4 : ℕ) = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
      have he3 : Real.exp 1 < 2.8 := by linarith only [Real.exp_one_lt_d9]
      have h134 : (2.8 : ℝ) ≤ (13 / 10 : ℝ) ^ (4 : ℕ) := by norm_num
      by_contra hlt; push Not at hlt
      have hp := pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 13 / 10) (by norm_num : 4 ≠ 0)
      linarith only [hsq, he3, h134, hp]
    have := Real.log_le_log (Real.exp_pos _) (le_trans he025 hLR_ge); rwa [Real.log_exp] at this
  have hL2R_le_8 : L2R ≤ 8 * Real.log L_R := by
    dsimp only [L2R, log2R]
    by_cases h3 : L_R ≤ 3
    · rw [max_eq_left h3]
      have hlog3 : Real.log 3 ≤ 2 := by
        have h3e : (3 : ℝ) ≤ Real.exp 2 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        have := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at this
      linarith only [hlog3, hlogLR_ge_quarter]
    · push Not at h3; rw [max_eq_right h3.le]; linarith only [hlogLR_ge_quarter]
  have hexp_le : C0 * Real.log ((R_rem : ℝ) + 2) *
      ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) ≤ C_A * Real.log L_R := by
    by_cases hsmall : Real.log ((R_rem : ℝ) + 2) ≤ L2R
    · have h1 : Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) ≤ 64 * L2R := by
        have hrat := hrat_ub ((R_rem : ℝ) + 2)
        have hrat_nn : 0 ≤ (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2) :=
          div_nonneg (pow_nonneg (by linarith only [log3R_gt_one_m119 ((R_rem : ℝ) + 2)]) _) (by linarith only [log2R_gt_one_m119 ((R_rem : ℝ) + 2)])
        calc _ ≤ L2R * 64 := mul_le_mul hsmall hrat hrat_nn (by linarith only [hL2R_gt1])
          _ = 64 * L2R := by ring
      have h2 : C0 * (64 * L2R) ≤ C_A * Real.log L_R := by
        have h3 : C0 * (64 * L2R) ≤ (512 * C0) * Real.log L_R := by
          have := mul_le_mul_of_nonneg_left hL2R_le_8 (show (0 : ℝ) ≤ 64 * C0 by positivity)
          linarith only [this, show 64 * C0 * (8 * Real.log L_R) = 512 * C0 * Real.log L_R by ring,
            show 64 * C0 * L2R = C0 * (64 * L2R) by ring]
        have h4 : 512 * C0 ≤ C_A := by
          have h200 : (1 : ℝ) ≤ (A + 200) ^ (4 : ℕ) := one_le_pow₀ (by linarith only [hA])
          dsimp only [C_A]; nlinarith only [hC0_pos, h200]
        have h5 := mul_le_mul_of_nonneg_right h4 (by linarith only [hlogLR_ge_quarter] : 0 ≤ Real.log L_R)
        linarith only [h3, h5]
      calc C0 * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))
          = C0 * (Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) := by ring
        _ ≤ C0 * (64 * L2R) := mul_le_mul_of_nonneg_left h1 hC0_pos.le
        _ ≤ C_A * Real.log L_R := h2
    · push Not at hsmall
      have hRrem_pos_nat : 1 ≤ R_rem := remRadTE_pos T (anchorLevels L_anc (a * b * c)) (a * b * c)
      have hLrem_ub : Real.log ((R_rem : ℝ) + 2) ≤ (A + 128) * (L2R * L3R / L4R ^ (3 : ℕ)) := by
        have hRrem2 : (R_rem : ℝ) + 2 ≤ 3 * (R_rem : ℝ) := by
          have h1 : (1 : ℝ) ≤ (R_rem : ℝ) := by exact_mod_cast hRrem_pos_nat
          linarith only [h1]
        have h1 : Real.log ((R_rem : ℝ) + 2) ≤ Real.log 3 + A * (L2R * L3R / L4R ^ (3 : ℕ)) := by
          have ha1 := Real.log_le_log (by positivity) hRrem2
          have hRrem_rpos : (0 : ℝ) < (R_rem : ℝ) := by exact_mod_cast (by omega : 0 < R_rem)
          rw [Real.log_mul (by norm_num) hRrem_rpos.ne'] at ha1
          have ha2 := Real.log_le_log hRrem_rpos hRrem_le
          rw [Real.log_exp] at ha2; linarith only [ha1, ha2]
        have hlog3_le : Real.log 3 ≤ 2 := by
          have h3e : (3 : ℝ) ≤ Real.exp 2 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
          have := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at this
        have hrat34 : L4R ^ (3 : ℕ) / L3R ≤ 64 := by
          have hL4_le : L4R ≤ 4 * (max 3 L3R) ^ ((1 : ℝ) / 4) :=
            log_le_four_rpow_quarter_m119 (by linarith [le_max_left (3 : ℝ) L3R])
          by_cases h3 : L3R ≤ 3
          · have heq : L4R = Real.log 3 := by dsimp only [L4R, log4R]; rw [max_eq_left h3]
            have hcube : L4R ^ (3 : ℕ) ≤ 8 := by
              rw [heq]; calc (Real.log 3) ^ (3 : ℕ) ≤ 2 ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith only [one_lt_log_three_m119]) hlog3_le 3
                _ = 8 := by norm_num
            rw [div_le_iff₀ (by linarith only [hL3R_gt1])]; linarith only [hcube, hL3R_gt1]
          · push Not at h3; rw [max_eq_right h3.le] at hL4_le
            have hcube : L4R ^ (3 : ℕ) ≤ 64 * L3R ^ ((3 : ℝ) / 4) := by
              have h' := pow_le_pow_left₀ (by linarith only [hL4R_gt1]) hL4_le 3
              rw [mul_pow, ← Real.rpow_natCast (L3R ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul (by linarith only [hL3R_gt1])] at h'
              norm_num at h'; exact h'
            have h34_le : L3R ^ ((3 : ℝ) / 4) ≤ L3R := by
              conv_rhs => rw [← Real.rpow_one L3R]
              exact Real.rpow_le_rpow_of_exponent_le hL3R_gt1.le (by norm_num)
            rw [div_le_iff₀ (by linarith only [hL3R_gt1])]; linarith only [hcube, h34_le]
        have hfrac_ge : (1 : ℝ) / 64 ≤ L2R * L3R / L4R ^ (3 : ℕ) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have h1' := (div_le_iff₀ (by linarith only [hL3R_gt1])).mp hrat34
          nlinarith only [h1', hL2R_gt1, hL3R_gt1]
        linarith only [h1, hlog3_le, hfrac_ge]
      have hL2rem_ge : L3R ≤ log2R ((R_rem : ℝ) + 2) := by
        dsimp only [L3R, log3R, log2R]
        exact Real.log_le_log (by norm_num) (max_le (le_max_left 3 _) (le_trans hsmall.le (le_max_right 3 _)))
      have hL3rem_le : log3R ((R_rem : ℝ) + 2) ≤ (K_big + 10) * L4R := by
        have hL4_ge1 : 1 ≤ L4R ^ (3 : ℕ) := one_le_pow₀ hL4R_gt1.le
        have h1 : Real.log ((R_rem : ℝ) + 2) ≤ (A + 128) * (L2R * L3R) :=
          le_trans hLrem_ub (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hL4_ge1) (by positivity))
        have h2 : log2R ((R_rem : ℝ) + 2) ≤ Real.log (max 3 ((A + 128) * (L2R * L3R))) := by
          dsimp only [log2R]
          exact Real.log_le_log (by norm_num) (max_le (le_max_left 3 _) (le_trans h1 (le_max_right 3 _)))
        have hmax_le : max 3 ((A + 128) * (L2R * L3R)) ≤ (A + 132) * (max 3 L2R) ^ (2 : ℕ) := by
          have hL3_le : L3R ≤ max 3 L2R := by
            dsimp only [L3R, log3R]
            exact le_trans (log_le_half_self_m119 (by linarith [le_max_left (3 : ℝ) L2R])) (by linarith [le_max_left (3 : ℝ) L2R])
          have hm3 : (3 : ℝ) ≤ max 3 L2R := le_max_left 3 L2R
          have hm2 : (9 : ℝ) ≤ (max 3 L2R) ^ (2 : ℕ) := by nlinarith only [hm3]
          refine max_le (by nlinarith only [hA, hm2]) ?_
          have hprod : L2R * L3R ≤ (max 3 L2R) ^ (2 : ℕ) := by
            rw [sq]; exact mul_le_mul (le_max_right 3 L2R) hL3_le (by positivity) (by linarith only [hm3])
          exact mul_le_mul (by linarith) hprod (by positivity) (by positivity)
        have hlog_bd : log2R ((R_rem : ℝ) + 2) ≤ Real.log (A + 132) + 2 * L3R := by
          have h3 := Real.log_le_log (by positivity) hmax_le
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at h3
          exact le_trans h2 h3
        have hmax2 : max 3 (log2R ((R_rem : ℝ) + 2)) ≤ (A + 135) * max 3 L3R := by
          have hlogA4 : Real.log (A + 132) ≤ A + 132 := le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
          have hm3 : (3 : ℝ) ≤ max 3 L3R := le_max_left 3 L3R
          refine max_le (by nlinarith only [hA, hm3]) ?_
          have hL3m : L3R ≤ max 3 L3R := le_max_right 3 L3R
          nlinarith only [hlog_bd, hlogA4, hL3m, hm3, hA]
        dsimp only [log3R]
        have h4 := Real.log_le_log (by norm_num) hmax2
        rw [Real.log_mul (by positivity) (by linarith [le_max_left (3 : ℝ) L3R])] at h4
        have hlogA7 : Real.log (A + 135) ≤ A + 135 := le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
        have hKb : A + 150 ≤ K_big := le_max_right 3 (A + 150)
        change Real.log (max 3 (log2R ((R_rem : ℝ) + 2))) ≤ Real.log (A + 135) + L4R at h4
        nlinarith only [h4, hlogA7, hL4R_gt1, hKb, hA]
      have hcomb : Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) ≤
          (A + 128) * (K_big + 10) ^ (3 : ℕ) * L2R := by
        have hcube : (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) ≤ (K_big + 10) ^ (3 : ℕ) * L4R ^ (3 : ℕ) := by
          have h := pow_le_pow_left₀ (by linarith only [log3R_gt_one_m119 ((R_rem : ℝ) + 2)]) hL3rem_le 3
          rwa [mul_pow] at h
        have hfrac : (log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2) ≤
            (K_big + 10) ^ (3 : ℕ) * L4R ^ (3 : ℕ) / L3R :=
          div_le_div₀ (by positivity) hcube (by linarith only [hL3R_gt1]) hL2rem_ge
        calc Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))
            ≤ ((A + 128) * (L2R * L3R / L4R ^ (3 : ℕ))) * ((K_big + 10) ^ (3 : ℕ) * L4R ^ (3 : ℕ) / L3R) :=
              mul_le_mul hLrem_ub hfrac (div_nonneg (pow_nonneg (by linarith only [log3R_gt_one_m119 ((R_rem : ℝ) + 2)]) _) (by linarith only [log2R_gt_one_m119 ((R_rem : ℝ) + 2)])) (by positivity)
          _ = (A + 128) * (K_big + 10) ^ (3 : ℕ) * L2R := by
              field_simp [(by linarith only [hL3R_gt1] : L3R ≠ 0), (by positivity : L4R ^ (3 : ℕ) ≠ 0)]
      have hK_le_200 : K_big + 10 ≤ A + 200 := by
        dsimp only [K_big]; rcases max_choice (3 : ℝ) (A + 150) with h | h <;> linarith only [h, hA]
      have hprod4 : (A + 128) * (K_big + 10) ^ (3 : ℕ) ≤ (A + 200) ^ (4 : ℕ) := by
        have h3 := pow_le_pow_left₀ (by dsimp only [K_big]; positivity) hK_le_200 3
        calc (A + 128) * (K_big + 10) ^ (3 : ℕ) ≤ (A + 200) * (A + 200) ^ (3 : ℕ) :=
              mul_le_mul (by linarith) h3 (by dsimp only [K_big]; positivity) (by linarith only [hA])
          _ = (A + 200) ^ (4 : ℕ) := by ring
      have hcoeff : 8 * C0 * ((A + 128) * (K_big + 10) ^ (3 : ℕ)) ≤ C_A := by
        have h1 := mul_le_mul_of_nonneg_left hprod4 (show (0 : ℝ) ≤ 8 * C0 by positivity)
        have h2 : (0 : ℝ) ≤ C0 * (A + 200) ^ (4 : ℕ) := by positivity
        dsimp only [C_A]; linarith only [h1, h2]
      calc C0 * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))
          = C0 * (Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) := by ring
        _ ≤ C0 * ((A + 128) * (K_big + 10) ^ (3 : ℕ) * L2R) := mul_le_mul_of_nonneg_left hcomb hC0_pos.le
        _ ≤ C0 * ((A + 128) * (K_big + 10) ^ (3 : ℕ) * (8 * Real.log L_R)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2R_le_8 (by dsimp only [K_big]; positivity)) hC0_pos.le
        _ = (8 * C0 * ((A + 128) * (K_big + 10) ^ (3 : ℕ))) * Real.log L_R := by ring
        _ ≤ C_A * Real.log L_R := mul_le_mul_of_nonneg_right hcoeff (by linarith only [hlogLR_ge_quarter])
  have hQex32_le : (excessAnchorScale (anchorMax L_anc) R_rem) ^ ((3 : ℝ) / 2) ≤ L_R ^ (((3 : ℝ) / 2) * B) := by
    have h1 : excessAnchorScale (anchorMax L_anc) R_rem ≤ L_R ^ B :=
      le_trans (excessAnchorScale_le_self (anchorMax L_anc) R_rem (anchorMax_pos L_anc)) hQ_le
    have h2 := Real.rpow_le_rpow (by linarith only [excessAnchorScale_ge_one (anchorMax L_anc) R_rem]) h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [← Real.rpow_mul (by linarith only [hLR_ge1]), mul_comm B] at h2; exact h2
  have hu_le : ((T + L_anc.card : ℕ) : ℝ) * Real.log (((T + L_anc.card : ℕ) : ℝ) + 2) ≤ uCap := by
    have hr : ((T + L_anc.card : ℕ) : ℝ) ≤ (S_cap : ℝ) := by exact_mod_cast (by omega : T + L_anc.card ≤ S_cap)
    exact mul_le_mul hr (Real.log_le_log (by positivity) (by linarith))
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (T + L_anc.card)])) (Nat.cast_nonneg _)
  have hexpT_le : C0 * (((T + L_anc.card : ℕ) : ℝ) * Real.log (((T + L_anc.card : ℕ) : ℝ) + 2)) ≤ (4 * C0 * uCap) * Real.log L_R := by
    have h1 := mul_le_mul_of_nonneg_left hu_le hC0_pos.le
    have h2 := mul_le_mul_of_nonneg_left hlogLR_ge_quarter (show (0 : ℝ) ≤ 4 * C0 * uCap by positivity)
    linarith only [h1, h2, show 4 * C0 * uCap * (1 / 4) = C0 * uCap by ring]
  have hsum_exp : C0 * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) +
      C0 * (((T + L_anc.card : ℕ) : ℝ) * Real.log (((T + L_anc.card : ℕ) : ℝ) + 2)) ≤
      (C_pol - ((3 : ℝ) / 2) * B - ((3 * S_cap + 6 : ℕ) : ℝ)) * Real.log L_R := by
    have h1 : (C_A + 4 * C0 * uCap) * Real.log L_R ≤
        (C_pol - ((3 : ℝ) / 2) * B - ((3 * S_cap + 6 : ℕ) : ℝ)) * Real.log L_R :=
      mul_le_mul_of_nonneg_right (by dsimp only [C_pol]; linarith) (by linarith only [hlogLR_ge_quarter])
    linarith only [hexp_le, hexpT_le, h1]
  have hLR_pow_le : L_R ^ (3 * (T + L_anc.card) + 6) ≤ L_R ^ (3 * S_cap + 6) :=
    pow_le_pow_right₀ hLR_ge1 (by omega)
  have hQex_nn : 0 ≤ (excessAnchorScale (anchorMax L_anc) R_rem) ^ ((3 : ℝ) / 2) :=
    Real.rpow_nonneg (by linarith only [excessAnchorScale_ge_one (anchorMax L_anc) R_rem]) _
  calc Real.log (c : ℝ)
      ≤ Real.exp (C0 * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
          (excessAnchorScale (anchorMax L_anc) R_rem) ^ ((3 : ℝ) / 2) *
          Real.exp (C0 * (((T + L_anc.card : ℕ) : ℝ) * Real.log (((T + L_anc.card : ℕ) : ℝ) + 2))) *
          L_R ^ (3 * (T + L_anc.card) + 6) := hmain
    _ = Real.exp (C0 * Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2)) +
          C0 * (((T + L_anc.card : ℕ) : ℝ) * Real.log (((T + L_anc.card : ℕ) : ℝ) + 2))) *
          (excessAnchorScale (anchorMax L_anc) R_rem) ^ ((3 : ℝ) / 2) * L_R ^ (3 * (T + L_anc.card) + 6) := by
          rw [Real.exp_add]; ring
    _ ≤ Real.exp ((C_pol - ((3 : ℝ) / 2) * B - ((3 * S_cap + 6 : ℕ) : ℝ)) * Real.log L_R) *
          L_R ^ (((3 : ℝ) / 2) * B) * L_R ^ (3 * S_cap + 6) := by
          refine mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hsum_exp) hQex32_le hQex_nn (Real.exp_pos _).le)
            hLR_pow_le (by positivity) (by positivity)
    _ = L_R ^ (C_pol - ((3 : ℝ) / 2) * B - ((3 * S_cap + 6 : ℕ) : ℝ)) *
          L_R ^ (((3 : ℝ) / 2) * B) * L_R ^ (((3 * S_cap + 6 : ℕ) : ℝ)) := by
          have h1 : Real.exp ((C_pol - ((3 : ℝ) / 2) * B - ((3 * S_cap + 6 : ℕ) : ℝ)) * Real.log L_R) =
              L_R ^ (C_pol - ((3 : ℝ) / 2) * B - ((3 * S_cap + 6 : ℕ) : ℝ)) := by
            rw [Real.rpow_def_of_pos (by linarith only [hLR_ge1] : 0 < L_R), mul_comm]
          rw [h1, Real.rpow_natCast]
    _ = L_R ^ C_pol := by
          rw [← Real.rpow_add (by linarith only [hLR_ge1]), ← Real.rpow_add (by linarith only [hLR_ge1])]
          congr 1; ring

/-- **따름정리 119.6 (`unconditional_global_multiAnchor_sharp_subpoly_frey_szpiro`)**:
    Frey 타원곡선 $E_{a, b}$의 Szpiro 판별식/불변량에 대한 평활-앵커 0비용 흡수 전역 다중-앵커 상계! -/
theorem unconditional_global_multiAnchor_sharp_subpoly_frey_szpiro :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T a b c : ℕ) (L_anc : Finset ℕ), 1 ≤ T → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        L_anc ⊆ (a * b * c).primeFactors →
        let N : ℕ := rad (freyCurve a b).Δ.natAbs
        let R_rem : ℕ := remRadTE T (anchorLevels L_anc (a * b * c)) (a * b * c)
        let S_TK : ℕ := T + L_anc.card
        let Q_ex : ℝ := excessAnchorScale (anchorMax L_anc) R_rem
        Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) ≤
          Real.exp (C * Real.log ((R_rem : ℝ) + 2) *
            ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
            Q_ex ^ ((3 : ℝ) / 2) *
            Real.exp (C * ((S_TK : ℝ) * Real.log ((S_TK : ℝ) + 2))) *
            (Real.log ((N : ℝ) + 2)) ^ (3 * S_TK + 6) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := unconditional_global_multiAnchor_sharp_subpoly_abc
  refine ⟨C0 + 20, by linarith only [hC0_pos], ?_⟩
  intro T a b c L_anc hT ha hb hcop habc hL_sub
  dsimp only
  have hmain := hC0 T a b c L_anc hT ha hb hcop habc hL_sub
  dsimp only at hmain
  have hN_eq : rad (freyCurve a b).Δ.natAbs = rad (a * b * c) := freyCurve_rad_Δ_eq ha hb hcop habc
  rw [hN_eq]
  set R : ℕ := rad (a * b * c)
  set R_rem : ℕ := remRadTE T (anchorLevels L_anc (a * b * c)) (a * b * c)
  set S_TK : ℕ := T + L_anc.card
  set Q_ex : ℝ := excessAnchorScale (anchorMax L_anc) R_rem
  set uTK : ℝ := (S_TK : ℝ) * Real.log ((S_TK : ℝ) + 2)
  have hc1 : 1 ≤ c := by omega
  have hS_r : (1 : ℝ) ≤ (S_TK : ℝ) := by exact_mod_cast (by omega : 1 ≤ S_TK)
  have huTK_ge1 : 1 ≤ uTK := by
    dsimp only [uTK]
    have hlogS : 1 ≤ Real.log ((S_TK : ℝ) + 2) :=
      le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by linarith only [hS_r]))
    nlinarith only [hS_r, hlogS]
  have hQex_ge1 : 1 ≤ Q_ex := excessAnchorScale_ge_one _ _
  have hΔ_le : ((freyCurve a b).Δ.natAbs : ℝ) ≤ 16 * (c : ℝ) ^ (6 : ℕ) := by
    have hΔ_eq : (freyCurve a b).Δ.natAbs = 16 * (a * b * c) ^ 2 := by
      rw [freyCurve_Δ habc]
      rw [show (16 * ((a : ℤ) * (b : ℤ) * (c : ℤ)) ^ 2) = ((16 * (a * b * c) ^ 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    rw [hΔ_eq]; push_cast
    have ha_le : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : a ≤ c)
    have hb_le : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : b ≤ c)
    have h1 : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ (c : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul ha_le hb_le (Nat.cast_nonneg b) (Nat.cast_nonneg c)) (Nat.cast_nonneg c)
      linarith only [this, show (c : ℝ) * (c : ℝ) * (c : ℝ) = (c : ℝ) ^ 3 by ring]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith only [h2, show ((c : ℝ) ^ 3) ^ 2 = (c : ℝ) ^ 6 by ring]
  have hc4_le : (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) ≤ 110592 * (c : ℝ) ^ (6 : ℕ) := by
    have hc4_eq : (freyCurve a b).c₄.natAbs = 16 * (a ^ 2 + a * b + b ^ 2) := by
      rw [freyCurve_c4]
      rw [show (16 * ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2)) = ((16 * (a ^ 2 + a * b + b ^ 2) : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    rw [hc4_eq]; push_cast
    have ha_le : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : a ≤ c)
    have hb_le : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : b ≤ c)
    have h1 : (a : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg a) ha_le 2
    have h2 : (b : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg b) hb_le 2
    have h3 : (a : ℝ) * (b : ℝ) ≤ (c : ℝ) ^ 2 := by
      have := mul_le_mul ha_le hb_le (Nat.cast_nonneg b) (Nat.cast_nonneg c)
      linarith only [this, show (c : ℝ) * (c : ℝ) = (c : ℝ) ^ 2 by ring]
    have hbase : 16 * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) ≤ 48 * (c : ℝ) ^ 2 := by linarith only [h1, h2, h3]
    have h4 := pow_le_pow_left₀ (by positivity) hbase 3
    linarith only [h4, show (48 * (c : ℝ) ^ 2) ^ 3 = 110592 * (c : ℝ) ^ 6 by ring]
  have hmax_le : max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) ≤ 110592 * (c : ℝ) ^ (6 : ℕ) := by
    refine max_le ?_ hc4_le
    have hnn : (0 : ℝ) ≤ (c : ℝ) ^ (6 : ℕ) := by positivity
    linarith only [hΔ_le, hnn]
  have hmax_pos : 0 < max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [freyCurve_Δ habc]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by positivity))
  have hlog_max := Real.log_le_log hmax_pos hmax_le
  rw [Real.log_mul (by norm_num) (pow_pos (by exact_mod_cast (by omega : 0 < c)) 6).ne',
      Real.log_pow, Nat.cast_ofNat] at hlog_max
  have hlog110k : Real.log (110592 : ℝ) ≤ 14 := by
    have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
    have h14 : (110592 : ℝ) ≤ Real.exp 14 := by
      calc (110592 : ℝ) ≤ (2.7 : ℝ) ^ 14 := by norm_num
        _ ≤ (Real.exp 1) ^ 14 := pow_le_pow_left₀ (by norm_num) he27 14
        _ = Real.exp 14 := by rw [← Real.exp_natCast_mul]; norm_num
    have := Real.log_le_log (by norm_num) h14; rwa [Real.log_exp] at this
  set X_R : ℝ := Real.log ((R_rem : ℝ) + 2) * ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))
  have hXR_ge : (1 : ℝ) / 2 ≤ X_R := by
    set L := Real.log ((R_rem : ℝ) + 2)
    set L2 := log2R ((R_rem : ℝ) + 2)
    set L3 := log3R ((R_rem : ℝ) + 2)
    have hL_ge1 : (1 : ℝ) ≤ L := by
      have h1 : 1 ≤ R_rem := remRadTE_pos T (anchorLevels L_anc (a * b * c)) (a * b * c)
      exact le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R_rem + 2)))
    have hL2_gt1 : 1 < L2 := log2R_gt_one_m119 _
    have hL3_gt1 : 1 < L3 := log3R_gt_one_m119 _
    have hL2_le_2L : L2 ≤ 2 * L := by
      dsimp only [L2, log2R]
      by_cases h : L ≤ 3
      · rw [max_eq_left h]
        have hlog3_le : Real.log 3 ≤ 2 := by
          have he : (3 : ℝ) ≤ Real.exp 2 := by
            have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h1; norm_num at h1; linarith only [h1]
          have := Real.log_le_log (by norm_num) he; rwa [Real.log_exp] at this
        linarith only [hlog3_le, hL_ge1]
      · push Not at h; rw [max_eq_right h.le]; exact le_trans (log_le_half_self_m119 (by linarith only [h])) (by linarith only [h])
    dsimp only [X_R]
    rw [← mul_div_assoc, le_div_iff₀ (by linarith only [hL2_gt1])]
    have h1 : (1 : ℝ) ≤ L3 ^ (3 : ℕ) := one_le_pow₀ hL3_gt1.le
    nlinarith only [hL2_le_2L, h1, hL_ge1]
  have h20_le : 20 ≤ Real.exp (20 * X_R) := by
    have h1 : (10 : ℝ) ≤ 20 * X_R := by linarith only [hXR_ge]
    have h2 : (20 : ℝ) ≤ Real.exp (10 : ℝ) := by
      have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h3; norm_num at h3; linarith only [h3]
    exact le_trans h2 (Real.exp_le_exp.mpr h1)
  have hLR_ge1 : (1 : ℝ) ≤ Real.log ((R : ℝ) + 2) :=
    le_trans log_three_ge_one_m119 (Real.log_le_log (by norm_num) (by exact_mod_cast (by have := rad_pos (a * b * c); omega : 3 ≤ R + 2)))
  have hQex32_ge1 : (1 : ℝ) ≤ Q_ex ^ ((3 : ℝ) / 2) := Real.one_le_rpow hQex_ge1 (by norm_num)
  have h1_le_exp : (1 : ℝ) ≤ Real.exp (C0 * X_R) * Q_ex ^ ((3 : ℝ) / 2) * Real.exp (C0 * uTK) * (Real.log ((R : ℝ) + 2)) ^ (3 * S_TK + 6) := by
    have ha1 : (1 : ℝ) ≤ Real.exp (C0 * X_R) := Real.one_le_exp (by nlinarith only [hC0_pos, hXR_ge])
    have ha2 : (1 : ℝ) ≤ Real.exp (C0 * uTK) := Real.one_le_exp (by nlinarith only [hC0_pos, huTK_ge1])
    have hb1 : (1 : ℝ) ≤ (Real.log ((R : ℝ) + 2)) ^ (3 * S_TK + 6) := one_le_pow₀ hLR_ge1
    have h12 : (1 : ℝ) ≤ Real.exp (C0 * X_R) * Q_ex ^ ((3 : ℝ) / 2) := by nlinarith only [ha1, hQex32_ge1]
    have h123 : (1 : ℝ) ≤ Real.exp (C0 * X_R) * Q_ex ^ ((3 : ℝ) / 2) * Real.exp (C0 * uTK) := by nlinarith only [h12, ha2]
    nlinarith only [h123, hb1]
  have hmain' : Real.log (c : ℝ) ≤ Real.exp (C0 * X_R) * Q_ex ^ ((3 : ℝ) / 2) * Real.exp (C0 * uTK) * (Real.log ((R : ℝ) + 2)) ^ (3 * S_TK + 6) := by
    simpa only [X_R, uTK, mul_assoc] using hmain
  have hexpT_le : Real.exp (C0 * uTK) ≤ Real.exp ((C0 + 20) * uTK) :=
    Real.exp_le_exp.mpr (by nlinarith only [huTK_ge1])
  calc Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)))
      ≤ 14 + 6 * Real.log (c : ℝ) := by linarith only [hlog_max, hlog110k]
    _ ≤ 14 + 6 * (Real.exp (C0 * X_R) * Q_ex ^ ((3 : ℝ) / 2) * Real.exp (C0 * uTK) * (Real.log ((R : ℝ) + 2)) ^ (3 * S_TK + 6)) := by linarith only [hmain']
    _ ≤ 20 * (Real.exp (C0 * X_R) * Q_ex ^ ((3 : ℝ) / 2) * Real.exp (C0 * uTK) * (Real.log ((R : ℝ) + 2)) ^ (3 * S_TK + 6)) := by linarith only [h1_le_exp]
    _ ≤ Real.exp (20 * X_R) * (Real.exp (C0 * X_R) * Q_ex ^ ((3 : ℝ) / 2) * Real.exp (C0 * uTK) * (Real.log ((R : ℝ) + 2)) ^ (3 * S_TK + 6)) :=
        mul_le_mul_of_nonneg_right h20_le (by positivity)
    _ = (Real.exp (20 * X_R) * Real.exp (C0 * X_R)) * Q_ex ^ ((3 : ℝ) / 2) * Real.exp (C0 * uTK) * (Real.log ((R : ℝ) + 2)) ^ (3 * S_TK + 6) := by ring
    _ ≤ (Real.exp (20 * X_R) * Real.exp (C0 * X_R)) * Q_ex ^ ((3 : ℝ) / 2) * Real.exp ((C0 + 20) * uTK) * (Real.log ((R : ℝ) + 2)) ^ (3 * S_TK + 6) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexpT_le (by positivity)) (by positivity)
    _ = Real.exp ((C0 + 20) * Real.log ((R_rem : ℝ) + 2) *
          ((log3R ((R_rem : ℝ) + 2)) ^ (3 : ℕ) / log2R ((R_rem : ℝ) + 2))) *
          Q_ex ^ ((3 : ℝ) / 2) * Real.exp ((C0 + 20) * uTK) * (Real.log ((R : ℝ) + 2)) ^ (3 * S_TK + 6) := by
        rw [← Real.exp_add]; congr 4; dsimp only [X_R]; ring

end GlobalMultiAnchorBreakthroughs

end AbcResearch
