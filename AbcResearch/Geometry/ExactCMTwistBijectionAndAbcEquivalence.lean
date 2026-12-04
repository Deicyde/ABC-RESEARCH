import Mathlib
import AbcResearch.Geometry.RationalHyperellipticCMTwistAbc

/-!
# 모듈 80: 순수 $\mathbb{Q}$-유리점 CM 초타원 곡선족 $C_{p, d} : u^2 + 4 d t^p = 1$과의 정확한 양방향 동치 (`ExactCMTwistBijectionAndAbcEquivalence`)

이 모듈은 모듈 79의 단방향 환원을 완성하여, **수체 확장 0개**·**지수 손실 0**으로
**완전 Oesterlé–Masser `AbcConjecture`와 순수 유리수체 $\mathbb{Q}$ 위의 CM 초타원 곡선족
$C_{p, d} : u^2 + 4 d t^p = 1$의 유리점 높이 상계 사이의 정확한 양방향 동치($\Longleftrightarrow$)**를
`sorry` 0개로 형식 증명한다!

## 핵심 정리 (`sorry` 0개)
1. **보편 디오판토스 가분성 법칙 (`cmTwist_rational_point_divisibility_law`)**:
   $u^2 + 4 d t^p = 1$ ($d \ge 1, t > 0$) 위의 **모든** $\mathbb{Q}$-유리점 $(u, t)$ ($u = A/B$, $t = X/Y$)는:
   - $|A| < B$, $X \ge 1$, $Y \ge 1$,
   - $4 d X^p B^2 = (B^2 - A^2) Y^p$,
   - $B^2 \mid Y^p \mid 4 d B^2$ 및 $X^p \mid (B^2 - A^2)$ (따라서 $X^p \le B^2$!),
   - $Y_{\text{new}} := \prod_{q \mid Y,\ q \nmid 2d} q^{v_q(Y)}$에 대해 $Y_{\text{new}}^p \mid B^2$ (따라서 $Y_{\text{new}}^p \le B^2$!)
   를 무조건 만족한다!
2. **정확 `abc` 삼중쌍 역구성 (`cmTwist_point_reconstructs_abc_triple`)**:
   임의의 $(u, t) \in C_{p, d}(\mathbb{Q})$ ($t > 0$)로부터 $g = \gcd(B+A, B-A) \in \{1, 2\}$,
   $a = (B+A)/g$, $b = (B-A)/g$, $c = 2B/g$를 구성하면:
   - $1 \le a$, $1 \le b$, $\gcd(a, b) = 1$, $a + b = c$, $B \le c$,
   - **핵심 근기 압축 부등식**:
     $$\operatorname{rad}(a b c) \;\le\; 2 \cdot \operatorname{rad}(d) \cdot X \cdot Y_{\text{new}} \;\le\; 2 \cdot \operatorname{rad}(d) \cdot B^{\frac{4}{p}}!!$$
3. **역방향 정리 (`abc_implies_rational_cmTwist_effective_mordell`)**:
   `AbcConjecture` $\implies$ 모든 $p \ge 5$와 $\varepsilon > 0$에 대해, $C_{p, d}(\mathbb{Q})$ ($t > 0$)의 모든 유리점이
   $$u.\mathrm{den} \;<\; K_{p, \varepsilon} \cdot \operatorname{rad}(d)^{\frac{p}{p - 4} + \varepsilon}$$
   을 만족한다!
4. **주 정리 80.5 — 지수 손실 0의 완전 양방향 동치 (`abc_iff_rational_cmTwist_effective_mordell`)**:
   $$\texttt{AbcConjecture} \;\Longleftrightarrow\; \forall \varepsilon > 0,\ \exists p \ge 5,\ \exists K > 0,\ \forall p\text{-제곱 무관 } d \ge 1,\ \forall (u, t) \in C_{p, d}(\mathbb{Q})\ (t > 0),\ u.\mathrm{den} < K \cdot \operatorname{rad}(d)^{1 + \varepsilon}!!$$
-/

namespace AbcResearch

open Finset

/-! ## Section 1: $C_{p, d}(\mathbb{Q})$ 유리점의 보편 디오판토스 가분성 및 역구성 -/

section RationalPointDivisibility

/-- $Y$에서 $2 d$와 서로소인 소인수들만 추출한 부분 $Y_{\text{new}} := \prod_{q \mid Y,\ q \nmid 2 d} q^{v_q(Y)}$. -/
def coprimePart (Y m : ℕ) : ℕ :=
  (Y.primeFactors.filter (fun q => ¬ (q ∣ m))).prod (fun q => q ^ (Y.factorization q))

lemma coprimePart_dvd_self (Y m : ℕ) (hY : Y ≠ 0) : coprimePart Y m ∣ Y := by
  unfold coprimePart
  have h1 := Finset.prod_dvd_prod_of_subset (Y.primeFactors.filter (fun q => ¬ (q ∣ m)))
    Y.primeFactors (fun q => q ^ (Y.factorization q)) (Finset.filter_subset _ _)
  have h2 : Y.primeFactors.prod (fun q => q ^ (Y.factorization q)) = Y :=
    Nat.prod_factorization_pow_eq_self hY
  rwa [h2] at h1

lemma coprimePart_coprime (Y m : ℕ) : Nat.Coprime (coprimePart Y m) m := by
  unfold coprimePart
  refine Nat.Coprime.prod_left fun q hq => ?_
  have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hndvd : ¬ (q ∣ m) := (Finset.mem_filter.mp hq).2
  exact (hqp.coprime_iff_not_dvd.mpr hndvd).pow_left _

lemma rad_dvd_rad_mul_coprimePart (Y m : ℕ) (hY : Y ≠ 0) (hm : m ≠ 0) :
    rad Y ∣ rad m * coprimePart Y m := by
  let S_in := Y.primeFactors.filter (fun q => q ∣ m)
  let S_out := Y.primeFactors.filter (fun q => ¬ (q ∣ m))
  have hsplit : rad Y = S_in.prod id * S_out.prod id := by
    unfold rad
    exact (Finset.prod_filter_mul_prod_filter_not Y.primeFactors (fun q => q ∣ m) id).symm
  have h1 : S_in.prod id ∣ rad m := by
    unfold rad
    refine Finset.prod_dvd_prod_of_subset S_in m.primeFactors id ?_
    intro q hq
    rw [Finset.mem_filter] at hq
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq.1, hq.2, hm⟩
  have h2 : S_out.prod id ∣ coprimePart Y m := by
    unfold coprimePart
    refine Finset.prod_dvd_prod_of_dvd id (fun q => q ^ (Y.factorization q)) ?_
    intro q hq
    have hqY := (Finset.mem_filter.mp hq).1
    have hpos : 1 ≤ Y.factorization q := by
      have hqp := Nat.prime_of_mem_primeFactors hqY
      have hdvd := Nat.dvd_of_mem_primeFactors hqY
      exact Nat.Prime.factorization_pos_of_dvd hqp hY hdvd
    change q ∣ q ^ (Y.factorization q)
    exact dvd_pow_self q (by omega)
  rw [hsplit]
  exact mul_dvd_mul h1 h2

/-- 정리 80.1 (보편 디오판토스 가분성 법칙 on $C_{p, d}(\mathbb{Q})$):
    $u^2 + 4 d t^p = 1$ ($p \ge 1, d \ge 1, t > 0$)의 임의의 유리점 $(u, t)$에서
    $A = u.\mathrm{num}$, $B = u.\mathrm{den}$, $X = t.\mathrm{num}.\mathrm{natAbs}$, $Y = t.\mathrm{den}$라 두면:
    1. $|A| < B$, $1 \le X$, $1 \le Y$,
    2. $4 d X^p B^2 = (B^2 - A^2) Y^p$ (자연수 등식 `4 * d * X^p * B^2 = (B^2 - A.natAbs^2) * Y^p`),
    3. $B^2 \mid Y^p$, $Y^p \mid 4 d B^2$, $X^p \mid (B^2 - A.\mathrm{natAbs}^2)$,
    4. $X^p \le B^2$ 및 $(\mathrm{coprimePart}\ Y\ (2d))^p \le B^2$! -/
theorem cmTwist_rational_point_divisibility_law {p d : ℕ} (_hp : 1 ≤ p) (hd : 1 ≤ d)
    {u t : ℚ} (ht : 0 < t) (heq : u ^ 2 + 4 * (d : ℚ) * t ^ p = 1) :
    u.num.natAbs < u.den ∧
    1 ≤ t.num.natAbs ∧
    4 * d * t.num.natAbs ^ p * u.den ^ 2 = (u.den ^ 2 - u.num.natAbs ^ 2) * t.den ^ p ∧
    u.den ^ 2 ∣ t.den ^ p ∧
    t.den ^ p ∣ 4 * d * u.den ^ 2 ∧
    t.num.natAbs ^ p ≤ u.den ^ 2 ∧
    (coprimePart t.den (2 * d)) ^ p ≤ u.den ^ 2 := by
  set A : ℤ := u.num
  set B : ℕ := u.den
  set X : ℕ := t.num.natAbs
  set Y : ℕ := t.den
  have hB_pos : 0 < B := u.pos
  have hY_pos : 0 < Y := t.pos
  have ht_num_pos : 0 < t.num := Rat.num_pos.mpr ht
  have hX_pos : 1 ≤ X := by
    have : 0 < t.num.natAbs := Int.natAbs_pos.mpr ht_num_pos.ne'
    omega
  have hX_eq : (X : ℤ) = t.num := Int.natAbs_of_nonneg ht_num_pos.le
  -- From `u^2 + 4 d t^p = 1` and `4 d t^p > 0`, we have `u^2 < 1`, hence `|A| < B`!
  have hu2_lt1 : u ^ 2 < 1 := by
    have h4dt : 0 < 4 * (d : ℚ) * t ^ p := by
      have hd_q : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : 0 < d)
      exact mul_pos (mul_pos (by norm_num) hd_q) (pow_pos ht p)
    linarith
  have hA_lt_B : A.natAbs < B := by
    have hu_eq : u = (A : ℚ) / (B : ℚ) := (Rat.num_div_den u).symm
    have hB_q : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB_pos
    rw [hu_eq, div_pow, div_lt_one (pow_pos hB_q 2)] at hu2_lt1
    have hsq_z : A ^ 2 < (B : ℤ) ^ 2 := by exact_mod_cast hu2_lt1
    have hsq_n : A.natAbs ^ 2 < B ^ 2 := by
      have : (A.natAbs : ℤ) ^ 2 = A ^ 2 := by rw [Int.natAbs_sq]
      have h1 : (A.natAbs : ℤ) ^ 2 < (B : ℤ) ^ 2 := by linarith
      exact_mod_cast h1
    by_contra hge; push Not at hge
    have : B ^ 2 ≤ A.natAbs ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  -- Clear denominators in `u^2 + 4 d t^p = 1`: `4 d X^p B^2 = (B^2 - |A|^2) Y^p`!
  have hdioph : 4 * d * X ^ p * B ^ 2 = (B ^ 2 - A.natAbs ^ 2) * Y ^ p := by
    have hu_eq : u = (A : ℚ) / (B : ℚ) := (Rat.num_div_den u).symm
    have ht_eq : t = (X : ℚ) / (Y : ℚ) := by
      rw [← Rat.num_div_den t]; congr 1; exact_mod_cast hX_eq.symm
    have hB_ne : (B : ℚ) ≠ 0 := by exact_mod_cast hB_pos.ne'
    have hY_ne : (Y : ℚ) ≠ 0 := by exact_mod_cast hY_pos.ne'
    rw [hu_eq, ht_eq, div_pow, div_pow] at heq
    have hclear : (A : ℚ) ^ 2 * (Y : ℚ) ^ p + 4 * (d : ℚ) * (X : ℚ) ^ p * (B : ℚ) ^ 2 =
        (B : ℚ) ^ 2 * (Y : ℚ) ^ p := by
      field_simp [hB_ne, hY_ne] at heq
      linarith only [heq]
    have hA_sq_q : (A : ℚ) ^ 2 = ((A.natAbs ^ 2 : ℕ) : ℚ) := by
      have h1 : (A : ℤ) ^ 2 = ((A.natAbs ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_pow, Int.natAbs_sq]
      have h2 : (((A : ℤ) ^ 2 : ℤ) : ℚ) = (((A.natAbs ^ 2 : ℕ) : ℤ) : ℚ) := congrArg Int.cast h1
      simp
    have hsub_q : ((B ^ 2 - A.natAbs ^ 2 : ℕ) : ℚ) = (B : ℚ) ^ 2 - (A : ℚ) ^ 2 := by
      have hle : A.natAbs ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hA_lt_B.le 2
      rw [Nat.cast_sub hle, hA_sq_q]; push_cast; rfl
    have heq_q : ((4 * d * X ^ p * B ^ 2 : ℕ) : ℚ) = (((B ^ 2 - A.natAbs ^ 2) * Y ^ p : ℕ) : ℚ) := by
      push_cast; rw [hsub_q]; linarith only [hclear]
    exact_mod_cast heq_q
  -- Coprimality: `gcd(A.natAbs, B) = 1` and `gcd(X, Y) = 1`!
  have hcop_AB : Nat.Coprime A.natAbs B := u.reduced
  have hcop_XY : Nat.Coprime X Y := t.reduced
  have hcop_B2_diff : Nat.Coprime (B ^ 2) (B ^ 2 - A.natAbs ^ 2) := by
    have hcop_sq : Nat.Coprime (B ^ 2) (A.natAbs ^ 2) := (hcop_AB.symm.pow_left 2).pow_right 2
    have hle : A.natAbs ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hA_lt_B.le 2
    refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)
    set g := Nat.gcd (B ^ 2) (B ^ 2 - A.natAbs ^ 2)
    have hgB : g ∣ B ^ 2 := Nat.gcd_dvd_left _ _
    have hgD : g ∣ B ^ 2 - A.natAbs ^ 2 := Nat.gcd_dvd_right _ _
    have hgA : g ∣ A.natAbs ^ 2 := by
      have hsub := Nat.dvd_sub hgB hgD
      rwa [Nat.sub_sub_self hle] at hsub
    have hgd := Nat.dvd_gcd hgB hgA
    rwa [hcop_sq.gcd_eq_one] at hgd
  have hB2_dvd_Yp : B ^ 2 ∣ Y ^ p := by
    have h1 : B ^ 2 ∣ (B ^ 2 - A.natAbs ^ 2) * Y ^ p := ⟨4 * d * X ^ p, by linarith only [hdioph]⟩
    exact hcop_B2_diff.dvd_of_dvd_mul_left h1
  have hYp_dvd : Y ^ p ∣ 4 * d * B ^ 2 := by
    have h1 : Y ^ p ∣ X ^ p * (4 * d * B ^ 2) := ⟨B ^ 2 - A.natAbs ^ 2, by linarith only [hdioph]⟩
    have hcop_Yp_Xp : Nat.Coprime (Y ^ p) (X ^ p) := (hcop_XY.symm.pow_left p).pow_right p
    exact hcop_Yp_Xp.dvd_of_dvd_mul_left h1
  have hXp_dvd : X ^ p ∣ B ^ 2 - A.natAbs ^ 2 := by
    have h1 : X ^ p ∣ (B ^ 2 - A.natAbs ^ 2) * Y ^ p := ⟨4 * d * B ^ 2, by linarith only [hdioph]⟩
    have hcop_Xp_Yp : Nat.Coprime (X ^ p) (Y ^ p) := (hcop_XY.pow_left p).pow_right p
    exact hcop_Xp_Yp.dvd_of_dvd_mul_right h1
  have hdiff_pos : 0 < B ^ 2 - A.natAbs ^ 2 := by
    have hlt : A.natAbs ^ 2 < B ^ 2 := Nat.pow_lt_pow_left hA_lt_B (by norm_num)
    omega
  have hXp_le_B2 : X ^ p ≤ B ^ 2 :=
    le_trans (Nat.le_of_dvd hdiff_pos hXp_dvd) (Nat.sub_le _ _)
  have hYnew_p_le_B2 : (coprimePart Y (2 * d)) ^ p ≤ B ^ 2 := by
    have hcop_2d : Nat.Coprime (coprimePart Y (2 * d)) (2 * d) :=
      coprimePart_coprime Y (2 * d)
    have hcop_4d : Nat.Coprime ((coprimePart Y (2 * d)) ^ p) (4 * d) := by
      have h1 : Nat.Coprime (coprimePart Y (2 * d)) (2 * (2 * d)) :=
        Nat.Coprime.mul_right (hcop_2d.coprime_dvd_right (dvd_mul_right 2 d)) hcop_2d
      have h2 : 2 * (2 * d) = 4 * d := by ring
      rw [h2] at h1
      exact h1.pow_left p
    have hdvd_Yp : (coprimePart Y (2 * d)) ^ p ∣ Y ^ p :=
      pow_dvd_pow_of_dvd (coprimePart_dvd_self Y (2 * d) hY_pos.ne') p
    have hdvd_4dB2 : (coprimePart Y (2 * d)) ^ p ∣ (4 * d) * B ^ 2 := dvd_trans hdvd_Yp hYp_dvd
    have hdvd_B2 : (coprimePart Y (2 * d)) ^ p ∣ B ^ 2 := hcop_4d.dvd_of_dvd_mul_left hdvd_4dB2
    exact Nat.le_of_dvd (pow_pos hB_pos 2) hdvd_B2
  exact ⟨hA_lt_B, hX_pos, hdioph, hB2_dvd_Yp, hYp_dvd, hXp_le_B2, hYnew_p_le_B2⟩

/-- **정리 80.2 ($C_{p, d}(\mathbb{Q})$ 유리점으로부터 `abc` 삼중쌍 정확 역구성 및 근기 압축)**:
    임의의 $(u, t) \in C_{p, d}(\mathbb{Q})$ ($p \ge 1, d \ge 1, t > 0$)로부터
    서로소 $a + b = c$ ($a, b \ge 1$)가 구성되어 다음을 만족한다:
    1. $u.\mathrm{den} \le c$,
    2. $\operatorname{rad}(a b c) \le 2 \cdot \operatorname{rad}(d) \cdot t.\mathrm{num}.\mathrm{natAbs} \cdot \mathrm{coprimePart}(t.\mathrm{den}, 2 d)$,
    3. $(\operatorname{rad}(a b c))^p \le (2 \cdot \operatorname{rad}(d))^p \cdot (u.\mathrm{den})^4$! -/
theorem cmTwist_point_reconstructs_abc_triple {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d)
    {u t : ℚ} (ht : 0 < t) (heq : u ^ 2 + 4 * (d : ℚ) * t ^ p = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a.Coprime b ∧ a + b = c ∧
      u.den ≤ c ∧
      (rad (a * b * c)) ^ p ≤ (2 * rad d) ^ p * u.den ^ 4 := by
  obtain ⟨hA_lt_B, hX_pos, hdioph, hB2_dvd_Yp, _, hXp_le_B2, hYnew_p_le_B2⟩ :=
    cmTwist_rational_point_divisibility_law hp hd ht heq
  set A : ℤ := u.num
  set B : ℕ := u.den
  set X : ℕ := t.num.natAbs
  set Y : ℕ := t.den
  have hB_pos : 0 < B := u.pos
  have hY_pos : 0 < Y := t.pos
  -- Set `s₁ = B + A.natAbs`, `s₂ = B - A.natAbs` (both `≥ 1`, sum `2 * B`, product `B^2 - A.natAbs^2`)!
  set s₁ : ℕ := B + A.natAbs
  set s₂ : ℕ := B - A.natAbs
  have hs₁_pos : 1 ≤ s₁ := by omega
  have hs₂_pos : 1 ≤ s₂ := by omega
  set g : ℕ := Nat.gcd s₁ s₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_dvd2 : g ∣ 2 := by
    have hsum : g ∣ s₁ + s₂ := dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have h2B : s₁ + s₂ = 2 * B := by omega
    rw [h2B] at hsum
    have hdiff : g ∣ s₁ - s₂ := Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have h2A : s₁ - s₂ = 2 * A.natAbs := by omega
    rw [h2A] at hdiff
    have hgcd := Nat.dvd_gcd hdiff hsum
    rw [Nat.gcd_mul_left, u.reduced.gcd_eq_one, mul_one] at hgcd
    exact hgcd
  have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by norm_num) hg_dvd2
  let a : ℕ := s₁ / g
  let b : ℕ := s₂ / g
  let c : ℕ := a + b
  have ha_pos : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hg_pos
  have hb_pos : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hg_pos
  have hcop_ab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hgc : g * c = 2 * B := by
    have h1 : g * a = s₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h2 : g * b = s₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    dsimp only [c]; linarith only [h1, h2, show s₁ + s₂ = 2 * B by omega]
  have hB_le_c : B ≤ c := by nlinarith only [hgc, hg_le2]
  -- Now show every prime `q ∣ a * b * c` divides `2 * d * X * Y`!
  -- Actually even sharper: `rad (a * b * c) ∣ rad (2 * d * X * Y)` and `rad (2 * d * X * Y) ≤ 2 * rad d * X * coprimePart Y (2 * d)`!
  have hrad_dvd_all : rad (a * b * c) ∣ rad (2 * d) * X * coprimePart Y (2 * d) := by
    -- First show `rad (a * b * c) ∣ rad (2 * d * X * Y)`? Even easier: show every prime `q ∈ (a*b*c).primeFactors` divides `rad (2*d) * X * coprimePart Y (2*d)`!
    -- Wait: let's show `rad (a * b * c) ∣ rad (2 * d) * rad X * rad Y`? No, we want `coprimePart Y (2*d)` so we don't double-count `rad (2*d)`!
    -- Even cleaner: every prime `q ∈ (a * b * c).primeFactors` is in `(2*d).primeFactors ∪ X.primeFactors ∪ (Y.primeFactors.filter (¬ · ∣ 2*d))`!
    -- Let `S_abc := (a * b * c).primeFactors`!
    -- Split `S_abc` into `S_in := S_abc.filter (fun q => q ∣ 2 * d)` and `S_out := S_abc.filter (fun q => ¬ (q ∣ 2 * d))`!
    -- Every `q ∈ S_out` must divide `X * coprimePart Y (2 * d)`!
    have hab_dvd_diff : a * b ∣ B ^ 2 - A.natAbs ^ 2 := by
      have hprod : (g * a) * (g * b) = B ^ 2 - A.natAbs ^ 2 := by
        have h1 : g * a = s₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        have h2 : g * b = s₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
        rw [h1, h2]
        have hmul : (B + A.natAbs) * (B - A.natAbs) = B ^ 2 - A.natAbs ^ 2 := by
          zify [hA_lt_B.le, Nat.pow_le_pow_left hA_lt_B.le 2]; ring
        exact hmul
      exact ⟨g * g, by linarith only [hprod]⟩
    have hc_dvd_2B : c ∣ 2 * B := ⟨g, by linarith only [hgc]⟩
    have hprime_cases : ∀ q ∈ (a * b * c).primeFactors,
        q ∣ 2 * d ∨ q ∣ X ∨ (q ∣ Y ∧ ¬ (q ∣ 2 * d)) := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hq_abc := Nat.dvd_of_mem_primeFactors hq
      by_cases hq2d : q ∣ 2 * d
      · exact Or.inl hq2d
      · right
        rcases hqp.dvd_mul.mp hq_abc with hq_ab | hq_c
        · have hq_diff : q ∣ B ^ 2 - A.natAbs ^ 2 := dvd_trans hq_ab hab_dvd_diff
          have hq_lhs : q ∣ 4 * d * X ^ p * B ^ 2 := by
            rw [hdioph]; exact dvd_mul_of_dvd_left hq_diff _
          rcases hqp.dvd_mul.mp hq_lhs with hq_4dX | hq_B2
          · rcases hqp.dvd_mul.mp hq_4dX with hq_4d | hq_Xp
            · exfalso
              have h4d : 4 * d = 2 * (2 * d) := by ring
              rw [h4d] at hq_4d
              rcases hqp.dvd_mul.mp hq_4d with hq2 | hq2d'
              · exact hq2d (dvd_mul_of_dvd_left hq2 d)
              · exact hq2d hq2d'
            · exact Or.inl (hqp.dvd_of_dvd_pow hq_Xp)
          · have hq_B : q ∣ B := hqp.dvd_of_dvd_pow hq_B2
            have hq_Yp : q ∣ Y ^ p := dvd_trans hq_B2 hB2_dvd_Yp
            exact Or.inr ⟨hqp.dvd_of_dvd_pow hq_Yp, hq2d⟩
        · have hq_2B : q ∣ 2 * B := dvd_trans hq_c hc_dvd_2B
          rcases hqp.dvd_mul.mp hq_2B with hq2 | hq_B
          · exfalso; exact hq2d (dvd_mul_of_dvd_left hq2 d)
          · have hq_B2 : q ∣ B ^ 2 := dvd_pow hq_B (by norm_num)
            have hq_Yp : q ∣ Y ^ p := dvd_trans hq_B2 hB2_dvd_Yp
            exact Or.inr ⟨hqp.dvd_of_dvd_pow hq_Yp, hq2d⟩
    -- Partition `(a * b * c).primeFactors` into `S1 := {q | q ∣ 2*d}`, `S2 := {q | ¬ q ∣ 2*d ∧ q ∣ X}`, `S3 := {q | ¬ q ∣ 2*d ∧ ¬ q ∣ X}`!
    let S := (a * b * c).primeFactors
    let S1 := S.filter (fun q => q ∣ 2 * d)
    let S23 := S.filter (fun q => ¬ (q ∣ 2 * d))
    let S2 := S23.filter (fun q => q ∣ X)
    let S3 := S23.filter (fun q => ¬ (q ∣ X))
    have hsplit : rad (a * b * c) = S1.prod id * S2.prod id * S3.prod id := by
      have h1 : rad (a * b * c) = S1.prod id * S23.prod id :=
        (Finset.prod_filter_mul_prod_filter_not S (fun q => q ∣ 2 * d) id).symm
      have h2 : S23.prod id = S2.prod id * S3.prod id :=
        (Finset.prod_filter_mul_prod_filter_not S23 (fun q => q ∣ X) id).symm
      rw [h1, h2, mul_assoc]
    have hdvd1 : S1.prod id ∣ rad (2 * d) := by
      unfold rad
      refine Finset.prod_dvd_prod_of_subset S1 (2 * d).primeFactors id ?_
      intro q hq
      rw [Finset.mem_filter] at hq
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq.1, hq.2, by omega⟩
    have hdvd2 : S2.prod id ∣ X := by
      have hsub : S2 ⊆ X.primeFactors := by
        intro q hq
        rw [Finset.mem_filter] at hq
        have hqS := (Finset.mem_filter.mp hq.1).1
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hqS, hq.2, by omega⟩
      exact dvd_trans (Finset.prod_dvd_prod_of_subset S2 X.primeFactors id hsub) (rad_dvd X)
    have hdvd3 : S3.prod id ∣ coprimePart Y (2 * d) := by
      unfold coprimePart
      have hsub : S3 ⊆ Y.primeFactors.filter (fun q => ¬ (q ∣ 2 * d)) := by
        intro q hq
        rw [Finset.mem_filter] at hq
        have hq23 := Finset.mem_filter.mp hq.1
        have hcases := hprime_cases q hq23.1
        rcases hcases with h1 | h2 | ⟨hqY, hqnd⟩
        · exact absurd h1 hq23.2
        · exact absurd h2 hq.2
        · exact Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq23.1, hqY, hY_pos.ne'⟩, hqnd⟩
      have hstep1 := Finset.prod_dvd_prod_of_subset S3
        (Y.primeFactors.filter (fun q => ¬ (q ∣ 2 * d))) id hsub
      have hstep2 : (Y.primeFactors.filter (fun q => ¬ (q ∣ 2 * d))).prod id ∣
          (Y.primeFactors.filter (fun q => ¬ (q ∣ 2 * d))).prod (fun q => q ^ (Y.factorization q)) := by
        refine Finset.prod_dvd_prod_of_dvd id (fun q => q ^ (Y.factorization q)) fun q hq => ?_
        have hqY := (Finset.mem_filter.mp hq).1
        have hpos : 1 ≤ Y.factorization q :=
          Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hqY) hY_pos.ne'
            (Nat.dvd_of_mem_primeFactors hqY)
        change q ∣ q ^ (Y.factorization q)
        exact dvd_pow_self q (by omega)
      exact dvd_trans hstep1 hstep2
    rw [hsplit]
    exact mul_dvd_mul (mul_dvd_mul hdvd1 hdvd2) hdvd3
  -- Bound `rad (2 * d) ≤ 2 * rad d`!
  have hrad2d_le : rad (2 * d) ≤ 2 * rad d := by
    have hsub : (2 * d).primeFactors ⊆ insert 2 d.primeFactors := by
      intro q hq
      rw [Finset.mem_insert]
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqdvd := Nat.dvd_of_mem_primeFactors hq
      rcases hqp.dvd_mul.mp hqdvd with hq2 | hqd
      · left; exact (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hq2
      · right; exact Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩
    have hdvd : rad (2 * d) ∣ (insert 2 d.primeFactors).prod id :=
      Finset.prod_dvd_prod_of_subset _ _ id hsub
    have hprod_le : (insert 2 d.primeFactors).prod id ≤ 2 * rad d := by
      by_cases h2 : 2 ∈ d.primeFactors
      · rw [Finset.insert_eq_of_mem h2]; change rad d ≤ 2 * rad d; omega
      · rw [Finset.prod_insert h2]; rfl
    have hpos_ins : 0 < (insert 2 d.primeFactors).prod id := by
      refine Finset.prod_pos fun q hq => ?_
      rw [Finset.mem_insert] at hq
      rcases hq with rfl | hqd
      · norm_num
      · exact (Nat.prime_of_mem_primeFactors hqd).pos
    exact le_trans (Nat.le_of_dvd hpos_ins hdvd) hprod_le
  have hcp_pos : 0 < coprimePart Y (2 * d) := by
    unfold coprimePart
    exact Finset.prod_pos fun q hq =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _
  have hrad_le : rad (a * b * c) ≤ 2 * rad d * X * coprimePart Y (2 * d) := by
    have h1 : rad (a * b * c) ≤ rad (2 * d) * X * coprimePart Y (2 * d) :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (rad_pos (2 * d)) (by omega)) hcp_pos) hrad_dvd_all
    exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrad2d_le))
  have hrad_pow : (rad (a * b * c)) ^ p ≤ (2 * rad d) ^ p * B ^ 4 := by
    calc (rad (a * b * c)) ^ p
        ≤ (2 * rad d * X * coprimePart Y (2 * d)) ^ p := Nat.pow_le_pow_left hrad_le p
      _ = (2 * rad d) ^ p * X ^ p * (coprimePart Y (2 * d)) ^ p := by rw [mul_pow, mul_pow]
      _ ≤ (2 * rad d) ^ p * B ^ 2 * B ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hXp_le_B2) hYnew_p_le_B2
      _ = (2 * rad d) ^ p * B ^ 4 := by ring
  exact ⟨a, b, c, ha_pos, hb_pos, hcop_ab, rfl, hB_le_c, hrad_pow⟩

end RationalPointDivisibility

/-! ## Section 2: 역방향 정리 & 지수 손실 0의 완전 양방향 동치 (`AbcConjecture ↔` 순수 $\mathbb{Q}$-유리점) -/

section ExactTwoWayEquivalence

/-- **정리 80.3 (역방향 정리: `AbcConjecture` $\implies$ $C_{p, d}(\mathbb{Q})$ 위의 날카로운 유효 Mordell 상계)**:
    `AbcConjecture`가 성립하면, 모든 $p \ge 5$와 $\varepsilon > 0$에 대해 상수 $K > 0$이 존재하여
    모든 $d \ge 1$ 및 $u^2 + 4 d t^p = 1$ ($t > 0$)의 모든 $\mathbb{Q}$-유리점이
    $$u.\mathrm{den} \;<\; K \cdot \operatorname{rad}(d)^{\frac{p}{p - 4} + \varepsilon}$$
    을 만족한다! -/
theorem abc_implies_rational_cmTwist_effective_mordell (hAbc : AbcConjecture)
    {p : ℕ} (hp : 5 ≤ p) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ d : ℕ, 1 ≤ d → ∀ u t : ℚ, 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ p = 1 →
        (u.den : ℝ) < K * (rad d : ℝ) ^ (((p : ℝ) / ((p : ℝ) - 4)) + ε) := by
  intro ε hε
  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp4_pos : (0 : ℝ) < (p : ℝ) - 4 := by linarith
  -- Choose `δ > 0` small enough so `4 * (1 + δ) < p` AND `(1 + δ) / (1 - 4 * (1 + δ) / p) ≤ p / (p - 4) + ε`!
  -- Specifically, set `δ := min (1 / (8 : ℝ)) (ε * ((p : ℝ) - 4) ^ 2 / (2 * (p : ℝ) ^ 2))`!
  let δ : ℝ := min ((p : ℝ) - 4) (ε * ((p : ℝ) - 4) ^ 2) / (8 * (p : ℝ) ^ 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ ((p : ℝ) - 4) / (8 * (p : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  have hδ_le2 : δ ≤ ε * ((p : ℝ) - 4) ^ 2 / (8 * (p : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  -- Check `4 * δ < (p - 4) / 2`!
  have h4δ_lt : 4 * δ ≤ ((p : ℝ) - 4) / 2 := by
    have h1 : 4 * δ ≤ 4 * (((p : ℝ) - 4) / (8 * (p : ℝ) ^ 2)) := by linarith
    have h2 : (2 : ℝ) ≤ 2 * (p : ℝ) ^ 2 := by nlinarith
    have h3 : 4 * (((p : ℝ) - 4) / (8 * (p : ℝ) ^ 2)) ≤ ((p : ℝ) - 4) / 2 := by
      have heq4 : 4 * (((p : ℝ) - 4) / (8 * (p : ℝ) ^ 2)) = ((p : ℝ) - 4) / (2 * (p : ℝ) ^ 2) := by ring
      rw [heq4]
      exact div_le_div_of_nonneg_left hp4_pos.le (by norm_num) h2
    linarith
  set θ : ℝ := 1 - 4 * (1 + δ) / (p : ℝ)
  have hθ_eq : θ = ((p : ℝ) - 4 - 4 * δ) / (p : ℝ) := by
    dsimp only [θ]; field_simp [(by linarith : (p : ℝ) ≠ 0)]; ring
  have hθ_pos : 0 < θ := by
    rw [hθ_eq]; apply div_pos <;> linarith
  have hθ_ge : ((p : ℝ) - 4) / (2 * (p : ℝ)) ≤ θ := by
    rw [hθ_eq]
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  -- Check `(1 + δ) / θ ≤ p / (p - 4) + ε`!
  have hexp_le : (1 + δ) / θ ≤ (p : ℝ) / ((p : ℝ) - 4) + ε := by
    -- `(1 + δ) / θ - p / (p - 4) = δ * p / (θ * (p - 4))`!
    have hdiff : (1 + δ) / θ - (p : ℝ) / ((p : ℝ) - 4) = δ * (p : ℝ) / (θ * ((p : ℝ) - 4)) := by
      have hp_ne : (p : ℝ) ≠ 0 := by linarith
      have hθ_ne : θ ≠ 0 := hθ_pos.ne'
      have hθp : (p : ℝ) * θ = (p : ℝ) - 4 - 4 * δ := by
        rw [hθ_eq]; field_simp [hp_ne]
      rw [div_sub_div _ _ hθ_ne hp4_pos.ne', div_eq_div_iff (mul_ne_zero hθ_ne hp4_pos.ne') (mul_ne_zero hθ_ne hp4_pos.ne')]
      have hkey : (1 + δ) * ((p : ℝ) - 4) - (p : ℝ) * θ = δ * (p : ℝ) := by linarith only [hθp]
      rw [mul_comm θ (p : ℝ), hkey]
    have hbd : δ * (p : ℝ) / (θ * ((p : ℝ) - 4)) ≤ ε := by
      rw [div_le_iff₀ (mul_pos hθ_pos hp4_pos)]
      have h1 : δ * (p : ℝ) ≤ ε * ((p : ℝ) - 4) ^ 2 / (8 * (p : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right hδ_le2 (by linarith : (0 : ℝ) ≤ (p : ℝ))
        have hs : ε * ((p : ℝ) - 4) ^ 2 / (8 * (p : ℝ) ^ 2) * (p : ℝ) =
            ε * ((p : ℝ) - 4) ^ 2 / (8 * (p : ℝ)) := by
          field_simp [(by linarith : (p : ℝ) ≠ 0)]
        linarith
      have h2 : ε * ((p : ℝ) - 4) ^ 2 / (8 * (p : ℝ)) ≤ ε * (θ * ((p : ℝ) - 4)) := by
        have hstep : ((p : ℝ) - 4) ^ 2 / (8 * (p : ℝ)) ≤ θ * ((p : ℝ) - 4) := by
          have hmul := mul_le_mul_of_nonneg_right hθ_ge hp4_pos.le
          have hs : ((p : ℝ) - 4) / (2 * (p : ℝ)) * ((p : ℝ) - 4) =
              ((p : ℝ) - 4) ^ 2 / (2 * (p : ℝ)) := by ring
          have h8 : ((p : ℝ) - 4) ^ 2 / (8 * (p : ℝ)) ≤ ((p : ℝ) - 4) ^ 2 / (2 * (p : ℝ)) := by
            apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
          linarith
        have := mul_le_mul_of_nonneg_left hstep hε.le
        linarith [show ε * (((p : ℝ) - 4) ^ 2 / (8 * (p : ℝ))) =
          ε * ((p : ℝ) - 4) ^ 2 / (8 * (p : ℝ)) by ring]
      linarith
    linarith
  -- Apply `hAbc δ hδ_pos`!
  obtain ⟨K_δ, hKδ_pos, hKδ⟩ := hAbc δ hδ_pos
  let K : ℝ := (K_δ * (2 : ℝ) ^ (1 + δ)) ^ (1 / θ)
  refine ⟨K, Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  intro d hd u t ht heq
  obtain ⟨a, b, c, ha, hb, hcop, habc, hB_le_c, hrad_pow⟩ :=
    cmTwist_point_reconstructs_abc_triple (p := p) (by omega) hd ht heq
  have hc_pos : 1 ≤ c := by omega
  have h1 := hKδ a b c ha hb hc_pos hcop habc
  have hB_pos : (0 : ℝ) < (u.den : ℝ) := by exact_mod_cast u.pos
  have hrad_d_ge1 : (1 : ℝ) ≤ (rad d : ℝ) := by exact_mod_cast rad_pos d
  have hrad_d_pos : (0 : ℝ) < (rad d : ℝ) := by linarith
  have hrad_abc_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hB_lt_c : (u.den : ℝ) < K_δ * (rad (a * b * c) : ℝ) ^ (1 + δ) :=
    lt_of_le_of_lt (by exact_mod_cast hB_le_c) h1
  -- Extract `rad (a * b * c) ≤ 2 * rad d * B ^ (4 / p)` from `(rad (a*b*c))^p ≤ (2 * rad d)^p * B^4`!
  have hrad_le_real : (rad (a * b * c) : ℝ) ≤ 2 * (rad d : ℝ) * (u.den : ℝ) ^ ((4 : ℝ) / (p : ℝ)) := by
    have hpow_r : (rad (a * b * c) : ℝ) ^ p ≤ (2 * (rad d : ℝ)) ^ p * (u.den : ℝ) ^ (4 : ℕ) := by
      exact_mod_cast hrad_pow
    have hrhs_pow : (2 * (rad d : ℝ) * (u.den : ℝ) ^ ((4 : ℝ) / (p : ℝ))) ^ p =
        (2 * (rad d : ℝ)) ^ p * (u.den : ℝ) ^ (4 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((u.den : ℝ) ^ ((4 : ℝ) / (p : ℝ))) p,
          ← Real.rpow_mul hB_pos.le]
      congr 1
      have hp_ne : (p : ℝ) ≠ 0 := by linarith
      rw [div_mul_cancel₀ _ hp_ne]
      exact_mod_cast Real.rpow_natCast (u.den : ℝ) 4
    have hpow_le : (rad (a * b * c) : ℝ) ^ p ≤
        (2 * (rad d : ℝ) * (u.den : ℝ) ^ ((4 : ℝ) / (p : ℝ))) ^ p := by
      linarith only [hpow_r, hrhs_pow]
    by_contra hgt; push Not at hgt
    have hlt_p := pow_lt_pow_left₀ hgt (by positivity) (by omega : p ≠ 0)
    linarith
  -- Plug into `B < K_δ * (rad (a*b*c))^(1+δ)` and collect `B^θ`!
  have hB_lt_prod : (u.den : ℝ) <
      (K_δ * (2 : ℝ) ^ (1 + δ) * (rad d : ℝ) ^ (1 + δ)) * (u.den : ℝ) ^ (4 * (1 + δ) / (p : ℝ)) := by
    have h2 : (rad (a * b * c) : ℝ) ^ (1 + δ) ≤
        (2 * (rad d : ℝ) * (u.den : ℝ) ^ ((4 : ℝ) / (p : ℝ))) ^ (1 + δ) :=
      Real.rpow_le_rpow hrad_abc_pos.le hrad_le_real (by linarith)
    have hsplit : (2 * (rad d : ℝ) * (u.den : ℝ) ^ ((4 : ℝ) / (p : ℝ))) ^ (1 + δ) =
        (2 : ℝ) ^ (1 + δ) * (rad d : ℝ) ^ (1 + δ) * (u.den : ℝ) ^ (4 * (1 + δ) / (p : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hB_pos.le _),
          Real.mul_rpow (by norm_num) hrad_d_pos.le,
          ← Real.rpow_mul hB_pos.le]
      congr 2; ring
    rw [hsplit] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hKδ_pos.le
    linarith [hB_lt_c, h3, show K_δ * ((2 : ℝ) ^ (1 + δ) * (rad d : ℝ) ^ (1 + δ) *
        (u.den : ℝ) ^ (4 * (1 + δ) / (p : ℝ))) =
      (K_δ * (2 : ℝ) ^ (1 + δ) * (rad d : ℝ) ^ (1 + δ)) *
        (u.den : ℝ) ^ (4 * (1 + δ) / (p : ℝ)) by ring]
  have hBθ_lt : (u.den : ℝ) ^ θ < K_δ * (2 : ℝ) ^ (1 + δ) * (rad d : ℝ) ^ (1 + δ) := by
    have hpow_pos : (0 : ℝ) < (u.den : ℝ) ^ (4 * (1 + δ) / (p : ℝ)) :=
      Real.rpow_pos_of_pos hB_pos (4 * (1 + δ) / (p : ℝ))
    have hB_div := div_lt_div_of_pos_right hB_lt_prod hpow_pos
    rw [mul_div_cancel_right₀ _ hpow_pos.ne'] at hB_div
    have hlhs : (u.den : ℝ) / (u.den : ℝ) ^ (4 * (1 + δ) / (p : ℝ)) = (u.den : ℝ) ^ θ := by
      dsimp only [θ]
      rw [Real.rpow_sub hB_pos, Real.rpow_one]
    rwa [hlhs] at hB_div
  -- Raise both sides to `1 / θ > 0`!
  have hraise := Real.rpow_lt_rpow (Real.rpow_nonneg hB_pos.le θ) hBθ_lt (div_pos one_pos hθ_pos)
  rw [← Real.rpow_mul hB_pos.le, mul_one_div_cancel hθ_pos.ne', Real.rpow_one] at hraise
  have hrhs_split : (K_δ * (2 : ℝ) ^ (1 + δ) * (rad d : ℝ) ^ (1 + δ)) ^ (1 / θ) =
      K * (rad d : ℝ) ^ ((1 + δ) / θ) := by
    dsimp only [K]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hrad_d_pos.le _),
        ← Real.rpow_mul hrad_d_pos.le]
    congr 2; ring
  rw [hrhs_split] at hraise
  have hmon : (rad d : ℝ) ^ ((1 + δ) / θ) ≤ (rad d : ℝ) ^ (((p : ℝ) / ((p : ℝ) - 4)) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hrad_d_ge1 hexp_le
  exact lt_of_lt_of_le hraise (mul_le_mul_of_nonneg_left hmon (Real.rpow_pos_of_pos (by positivity) _).le)

/-- **주 정리 80.4 (지수 손실 0의 완전 양방향 동치 — `AbcConjecture ↔` 순수 $\mathbb{Q}$-유리점 CM 초타원 곡선족!)**:
    Oesterlé–Masser `AbcConjecture`는 수체 확장 없이, 오직 유리수체 $\mathbb{Q}$ 위의
    CM 초타원 곡선족 $C_{p, d} : u^2 + 4 d t^p = 1$의 유리점 분모 상계와 **정확히 동치($\Longleftrightarrow$)**이다:
    $$\texttt{AbcConjecture} \;\Longleftrightarrow\;
      \forall \varepsilon > 0,\ \exists p \ge 5,\ \exists K > 0,\
      \forall d \ge 1\text{ ($p$-제곱 무관)},\ \forall (u, t) \in \mathbb{Q}^2,\
      t > 0 \land u^2 + 4 d t^p = 1 \implies u.\mathrm{den} < K \cdot \operatorname{rad}(d)^{1 + \varepsilon}!!$$ -/
theorem abc_iff_rational_cmTwist_effective_mordell :
    AbcConjecture ↔
      (∀ ε : ℝ, 0 < ε → ∃ p : ℕ, 5 ≤ p ∧ ∃ K : ℝ, 0 < K ∧
        ∀ d : ℕ, 1 ≤ d → (∀ q : ℕ, d.factorization q < p) →
          ∀ u t : ℚ, 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ p = 1 →
            (u.den : ℝ) < K * (rad d : ℝ) ^ (1 + ε)) := by
  constructor
  · -- (⇒) Given `AbcConjecture` and `ε > 0`, pick `p ≥ 5` with `4 / (p - 4) ≤ ε / 2`!
    intro hAbc ε hε
    let p : ℕ := max 5 (Nat.ceil (8 / ε) + 5)
    have hp5 : 5 ≤ p := le_max_left _ _
    have hp4_gt : (8 / ε) < (p : ℝ) - 4 := by
      have h1 : Nat.ceil (8 / ε) + 5 ≤ p := le_max_right _ _
      have h2 : (8 / ε) ≤ (Nat.ceil (8 / ε) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (8 / ε) : ℝ) + 5 ≤ (p : ℝ) := by exact_mod_cast h1
      linarith
    have hp4_pos : (0 : ℝ) < (p : ℝ) - 4 := by
      have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      linarith
    have hexp_le : (p : ℝ) / ((p : ℝ) - 4) + ε / 2 ≤ 1 + ε := by
      have hfrac : (p : ℝ) / ((p : ℝ) - 4) = 1 + 4 / ((p : ℝ) - 4) := by
        field_simp [hp4_pos.ne']; ring
      rw [hfrac]
      have h4le : 4 / ((p : ℝ) - 4) ≤ ε / 2 := by
        rw [div_le_iff₀ hp4_pos]
        have hmul := mul_lt_mul_of_pos_right hp4_gt (by positivity : (0 : ℝ) < ε / 2)
        have hsimp : (8 / ε) * (ε / 2) = 4 := by field_simp [hε.ne']; ring
        linarith
      linarith
    obtain ⟨K, hK, hbd⟩ := abc_implies_rational_cmTwist_effective_mordell hAbc hp5 (ε / 2) (by linarith)
    refine ⟨p, hp5, K, hK, ?_⟩
    intro d hd _ u t ht heq
    have h1 := hbd d hd u t ht heq
    have hrad_ge1 : (1 : ℝ) ≤ (rad d : ℝ) := by exact_mod_cast rad_pos d
    have h2 : (rad d : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 4) + ε / 2) ≤ (rad d : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hrad_ge1 hexp_le
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left h2 hK.le)
  · -- (⇐) Plug our Module 79 rational point `(cmTwistU a b c, cmTwistT p a b c)` directly!
    intro hRat ε hε
    obtain ⟨p, hp5, K, hK, hbd⟩ := hRat ε hε
    refine ⟨2 * K, by positivity, ?_⟩
    intro a b c ha hb _ hcop habc
    have hc : 1 ≤ c := by omega
    set d : ℕ := kummerCore p a b c
    have hd_pos : 1 ≤ d := kummerCore_pos p a b c
    have hd_pfree := (kummerCore_pFree_and_le (p := p) (by omega) ha hb hc).1
    have ht_pos : (0 : ℚ) < cmTwistT p a b c := by
      unfold cmTwistT
      exact div_pos (by exact_mod_cast kummerRoot_pos p a b c) (by exact_mod_cast (by omega : 0 < c))
    have hpt := abc_gives_rational_point_on_cmTwist (p := p) (by omega) ha hb habc
    have huden := hbd d hd_pos hd_pfree (cmTwistU a b c) (cmTwistT p a b c) ht_pos hpt
    have hclb : (c : ℝ) ≤ 2 * ((cmTwistU a b c).den : ℝ) := by
      exact_mod_cast cmTwistU_denom_ge_half_c ha hb hcop habc
    have hrad_le : (rad d : ℝ) ≤ (rad (a * b * c) : ℝ) := by
      exact_mod_cast rad_kummerCore_le_rad p ha hb hc
    have hrpow_le : (rad d : ℝ) ^ (1 + ε) ≤ (rad (a * b * c) : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le (by linarith)
    calc (c : ℝ) ≤ 2 * ((cmTwistU a b c).den : ℝ) := hclb
      _ < 2 * (K * (rad d : ℝ) ^ (1 + ε)) := by linarith
      _ = (2 * K) * (rad d : ℝ) ^ (1 + ε) := by ring
      _ ≤ (2 * K) * (rad (a * b * c) : ℝ) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)

end ExactTwoWayEquivalence

end AbcResearch
