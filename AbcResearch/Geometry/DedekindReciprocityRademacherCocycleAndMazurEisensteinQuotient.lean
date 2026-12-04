import Mathlib.Data.Rat.Floor
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# 모듈 107: 1876 Dedekind 상호법칙, 1956 Rademacher $\mathrm{SL}_2(\mathbb{Z})$ 코사이클,
# 그리고 모든 소수 $p \ge 11,\ p \ne 13$에 대한 1977 Mazur Eisenstein 몫 $\mathbb{Z}/n_p\mathbb{Z}$의 무조건 비자명성

본 모듈은 Track B (Frey 타원곡선·모듈러 곡선 $X_0(p)$·Mazur Eisenstein 아이디얼·Ribet 합동 아이디얼)의
핵심 대수적 토대를 **복소해석·리만곡면·모듈러 형식 없이 100% 순수 정수/유리수 격자 대수**로 구축한다:

1. **정리 107.1 (`dedekind_reciprocity_exact_integer`)** — 1876 Richard Dedekind 상호법칙:
   1950 Mordell–Carlitz 직사각형 격자점 분할을 통해 모든 서로소 $h, k \ge 1$에 대해
   $$12 h k \bigl(s(h, k) + s(k, h)\bigr) = h^2 + k^2 + 1 - 3 h k$$
   및 Cauchy–Schwarz 유리수 상계 $|12 s(h, k)| \le \frac{(k - 1)(k - 2)}{k} < k$를 무조건 증명한다.
2. **정리 107.2 (`rademacher_phi_integrality_and_sl2z_cocycle`)** — 1956 Hans Rademacher $\mathrm{SL}_2(\mathbb{Z})$ 코사이클:
   유클리드 생성 정리 $\mathrm{SL}_2(\mathbb{Z}) = \langle S, T^{\pm 1}, -I \rangle$ 및 행렬식 항등식 $a v - c u = r$을 결합하여,
   모든 $A, B \in \mathrm{SL}_2(\mathbb{Z})$에 대해 $\Phi(A) \in \mathbb{Z}$이고
   $$\Phi(A B) = \Phi(A) + \Phi(B) - 3 \operatorname{sgn}(A.c \cdot B.c \cdot (A B).c)$$
   임을 무조건 증명한다.
3. **정리 107.3 (`rademacher_psi12_exact_abelianization_and_level_scaling`)** — Dedekind $\eta^2$-승수 준동형:
   $\psi_{12} : \mathrm{SL}_2(\mathbb{Z}) \twoheadrightarrow \mathbb{Z}/12\mathbb{Z}$가 정확한 군 준동형이며
   $\mathrm{SL}_2(\mathbb{Z}/3\mathbb{Z}) \times \mathrm{SL}_2(\mathbb{Z}/4\mathbb{Z})$ 위의 명시적 닫힌 공식 $(\chi_3, \chi_4)$와 일치하고,
   $\gcd(N, 6) = 1$인 모든 $N$과 $M \in \Gamma_0(N)$에서 $\psi_{12}(M^{(N)}) = N \cdot \psi_{12}(M)$임을 증명한다.
4. **정리 107.4 (`dedekind_mazur_gamma0_exact_homomorphism_and_cusp_vanishing`)** — 1977 Mazur–Dedekind–Rademacher $\Gamma_0(N)$ 준동형:
   $D_N(\gamma) := \Phi_{\mathbb{Z}}(\gamma) - \Phi_{\mathbb{Z}}(\gamma^{(N)}) : \Gamma_0(N) \to \mathbb{Z}$가
   정확한 군 준동형이고 모든 유한 위수 타원 원소에서 $0$이며, 두 첨점 생성원 $T, U_N$에서 $-(N - 1)$을 취하고,
   $\gcd(N, 6) = 1$일 때 항상 $\gcd(N - 1, 12) \mid D_N(\gamma)$임을 증명한다.
5. **정리 107.5 (`mazur_eisenstein_quotient_nontriviality_all_primes`)** — 모든 소수 $p \ge 11,\ p \ne 13$에 대한
   Mazur Eisenstein 몫 $\mathbb{Z}/n_p\mathbb{Z}$ ($n_p = \frac{p - 1}{\gcd(p - 1, 12)} > 1$)의 무조건 비자명성:
   3차 LCM 하계 $\frac{m(m - 1)(m - 2)}{2} > 2(m + 1)^2$ ($m \ge 8$)와 Dedekind 상호법칙을 결합하여,
   **무한히 많은 모든 소수 $p \ge 11,\ p \ne 13$**에서 $-(p - 1) < D_p(\gamma) < 0$인 명시적 $\gamma \in \Gamma_0(p)$가
   존재하여 첨점·타원 원소에서 소멸하는 환원 준동형 $\widetilde{D}_p : \Gamma_0(p) \to \mathbb{Z}/n_p\mathbb{Z}$가
   비자명함($\widetilde{D}_p(\gamma) \ne 0$)을 무조건 증명한다.
-/

namespace AbcResearch.DedekindReciprocityRademacherCocycleAndMazurEisensteinQuotient

/-! ## 제1부: 1876 Dedekind 톱니 함수·Dedekind 합 및 1950 Mordell–Carlitz 상호법칙 -/

/-- 1876 Dedekind 톱니 함수 $((x)) := x - \lfloor x \rfloor - 1/2$ ($x \notin \mathbb{Z}$), $0$ ($x \in \mathbb{Z}$). -/
def sawtooth (x : ℚ) : ℚ :=
  if x.den = 1 then 0 else x - (⌊x⌋ : ℚ) - 1 / 2

/-- 1876 Dedekind 합 $s(h, k) := \sum_{r = 1}^{k - 1} ((r / k)) \cdot ((h r / k))$. -/
def dedekindSum (h : ℤ) (k : ℕ) : ℚ :=
  ∑ r ∈ Finset.Ico 1 k, sawtooth ((r : ℚ) / (k : ℚ)) * sawtooth ((h : ℚ) * (r : ℚ) / (k : ℚ))

lemma rat_den_eq_one_iff_exists_int (x : ℚ) : x.den = 1 ↔ ∃ n : ℤ, x = (n : ℚ) := by
  constructor
  · intro h
    refine ⟨x.num, ?_⟩
    have h1 := x.num_div_den
    rw [h, Nat.cast_one, div_one] at h1
    exact h1.symm
  · rintro ⟨n, rfl⟩
    simp

lemma sawtooth_add_int (x : ℚ) (n : ℤ) : sawtooth (x + (n : ℚ)) = sawtooth x := by
  unfold sawtooth
  have hiff : (x + (n : ℚ)).den = 1 ↔ x.den = 1 := by
    rw [rat_den_eq_one_iff_exists_int, rat_den_eq_one_iff_exists_int]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m - n, by push_cast; linarith⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m + n, by push_cast; ring⟩
  by_cases hx : x.den = 1
  · rw [if_pos (hiff.mpr hx), if_pos hx]
  · rw [if_neg (fun h => hx (hiff.mp h)), if_neg hx, Int.floor_add_intCast]
    push_cast; ring

lemma sawtooth_neg (x : ℚ) : sawtooth (-x) = -sawtooth x := by
  unfold sawtooth
  have hiff : (-x).den = 1 ↔ x.den = 1 := by
    rw [rat_den_eq_one_iff_exists_int, rat_den_eq_one_iff_exists_int]
    constructor
    · rintro ⟨m, hm⟩; exact ⟨-m, by push_cast; linarith⟩
    · rintro ⟨m, rfl⟩; exact ⟨-m, by push_cast; ring⟩
  by_cases hx : x.den = 1
  · rw [if_pos (hiff.mpr hx), if_pos hx, neg_zero]
  · rw [if_neg (fun h => hx (hiff.mp h)), if_neg hx]
    have hnot_int : (⌊x⌋ : ℚ) < x := by
      refine lt_of_le_of_ne (Int.floor_le x) ?_
      intro heq
      exact hx ((rat_den_eq_one_iff_exists_int x).mpr ⟨⌊x⌋, heq.symm⟩)
    have hfl_neg : ⌊-x⌋ = -⌊x⌋ - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      have hlt := Int.lt_floor_add_one x
      constructor <;> linarith
    rw [hfl_neg]
    push_cast; ring

lemma sawtooth_int (n : ℤ) : sawtooth (n : ℚ) = 0 := by
  unfold sawtooth; simp

lemma sawtooth_div_of_not_dvd {a : ℤ} {k : ℕ} (hk : 0 < k) (hnd : ¬ (k : ℤ) ∣ a) :
    sawtooth ((a : ℚ) / (k : ℚ)) = (a : ℚ) / (k : ℚ) - ((a / (k : ℤ) : ℤ) : ℚ) - 1 / 2 := by
  unfold sawtooth
  have hden : ((a : ℚ) / (k : ℚ)).den ≠ 1 := by
    intro h
    rw [rat_den_eq_one_iff_exists_int] at h
    rcases h with ⟨m, hm⟩
    have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    have h1 : (a : ℚ) = (m : ℚ) * (k : ℚ) := (div_eq_iff hkQ).mp hm
    have h2 : a = m * (k : ℤ) := by exact_mod_cast h1
    exact hnd ⟨m, by linarith⟩
  rw [if_neg hden]
  have hfl : ⌊(a : ℚ) / (k : ℚ)⌋ = a / (k : ℤ) := by
    rw [Int.floor_eq_iff]
    have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
    have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
    have hdiv := Int.mul_ediv_add_emod a (k : ℤ)
    have hmod_nn : 0 ≤ a % (k : ℤ) := Int.emod_nonneg a hkZ.ne'
    have hmod_lt : a % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos a hkZ
    constructor
    · rw [le_div_iff₀ hkQ]
      have h1 : (a / (k : ℤ)) * (k : ℤ) ≤ a := by linarith
      exact_mod_cast h1
    · rw [div_lt_iff₀ hkQ]
      have h1 : a < (a / (k : ℤ) + 1) * (k : ℤ) := by nlinarith
      exact_mod_cast h1
  rw [hfl]

lemma sawtooth_nat_div {a k : ℕ} (hk : 0 < k) (hnd : ¬ k ∣ a) :
    sawtooth ((a : ℚ) / (k : ℚ)) = (a : ℚ) / (k : ℚ) - ((a / k : ℕ) : ℚ) - 1 / 2 := by
  have hndZ : ¬ (k : ℤ) ∣ (a : ℤ) := fun h => hnd (Int.ofNat_dvd.mp h)
  have h := sawtooth_div_of_not_dvd (a := (a : ℤ)) hk hndZ
  have hdivZ : (a : ℤ) / (k : ℤ) = ((a / k : ℕ) : ℤ) := (Int.natCast_ediv a k).symm
  rw [hdivZ, Int.cast_natCast, Int.cast_natCast] at h
  exact h

lemma dedekindSum_add_mul (h m : ℤ) (k : ℕ) : dedekindSum (h + m * (k : ℤ)) k = dedekindSum h k := by
  unfold dedekindSum
  by_cases hk : k = 0
  · subst hk; simp
  · have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    have heq : ((h + m * (k : ℤ) : ℤ) : ℚ) * (r : ℚ) / (k : ℚ) =
        (h : ℚ) * (r : ℚ) / (k : ℚ) + ((m * (r : ℤ) : ℤ) : ℚ) := by
      push_cast; field_simp [hkQ]
    rw [heq, sawtooth_add_int]

lemma dedekindSum_mod (h : ℤ) (k : ℕ) : dedekindSum (h % (k : ℤ)) k = dedekindSum h k := by
  have h1 : h = h % (k : ℤ) + (h / (k : ℤ)) * (k : ℤ) := by
    have := Int.mul_ediv_add_emod h (k : ℤ); linarith
  conv_rhs => rw [h1, dedekindSum_add_mul]

lemma dedekindSum_neg (h : ℤ) (k : ℕ) : dedekindSum (-h) k = -dedekindSum h k := by
  unfold dedekindSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have heq : ((-h : ℤ) : ℚ) * (r : ℚ) / (k : ℚ) = -((h : ℚ) * (r : ℚ) / (k : ℚ)) := by
    push_cast; ring
  rw [heq, sawtooth_neg, mul_neg]

lemma dedekindSum_zero (k : ℕ) : dedekindSum 0 k = 0 := by
  unfold dedekindSum
  refine Finset.sum_eq_zero fun r _ => ?_
  have h0 : sawtooth (0 : ℚ) = 0 := sawtooth_int 0
  simp [h0]

lemma dedekindSum_k_eq_one (h : ℤ) : dedekindSum h 1 = 0 := by
  unfold dedekindSum; simp

private lemma sum_Ico_one_nat (k : ℕ) (hk : 1 ≤ k) :
    (∑ r ∈ Finset.Ico 1 k, (r : ℚ)) = ((k : ℚ) - 1) * (k : ℚ) / 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k'
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k' + 1), ih (by omega)]
      push_cast; ring

private lemma sum_Ico_one_sq (k : ℕ) (hk : 1 ≤ k) :
    (∑ r ∈ Finset.Ico 1 k, (r : ℚ) ^ 2) = ((k : ℚ) - 1) * (k : ℚ) * (2 * (k : ℚ) - 1) / 6 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k'
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k' + 1), ih (by omega)]
      push_cast; ring

/-- $s(1, k) = \frac{(k - 1)(k - 2)}{12 k}$ (모든 $k \ge 1$). -/
lemma dedekindSum_one (k : ℕ) (hk : 1 ≤ k) :
    12 * (k : ℚ) * dedekindSum 1 k = ((k : ℚ) - 1) * ((k : ℚ) - 2) := by
  unfold dedekindSum
  have hk_pos : 0 < k := by omega
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk_pos.ne'
  have hterm : ∀ r ∈ Finset.Ico 1 k,
      sawtooth ((r : ℚ) / (k : ℚ)) * sawtooth (((1 : ℤ) : ℚ) * (r : ℚ) / (k : ℚ)) =
        (r : ℚ) ^ 2 / (k : ℚ) ^ 2 - (r : ℚ) / (k : ℚ) + 1 / 4 := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hrk : r < k := (Finset.mem_Ico.mp hr).2
    have hnd : ¬ k ∣ r := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have hs := sawtooth_nat_div hk_pos hnd
    rw [Nat.div_eq_of_lt hrk, Nat.cast_zero, sub_zero] at hs
    have h1r : ((1 : ℤ) : ℚ) * (r : ℚ) / (k : ℚ) = (r : ℚ) / (k : ℚ) := by push_cast; ring
    rw [h1r, hs]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ r ∈ Finset.Ico 1 k, (r : ℚ) ^ 2 / (k : ℚ) ^ 2) =
      (∑ r ∈ Finset.Ico 1 k, (r : ℚ) ^ 2) / (k : ℚ) ^ 2 := (Finset.sum_div _ _ _).symm
  have h2 : (∑ r ∈ Finset.Ico 1 k, (r : ℚ) / (k : ℚ)) =
      (∑ r ∈ Finset.Ico 1 k, (r : ℚ)) / (k : ℚ) := (Finset.sum_div _ _ _).symm
  have h3 : (∑ _r ∈ Finset.Ico 1 k, (1 / 4 : ℚ)) = ((k : ℚ) - 1) / 4 := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one]; ring
  rw [h1, h2, h3, sum_Ico_one_sq k hk, sum_Ico_one_nat k hk]
  field_simp [hkQ]; ring

/-- 서로소 잉여류 곱셈 전단사: $\gcd(h, k) = 1$이면 $r \mapsto (h r) \bmod k$는 `Finset.Ico 1 k`의 자기전단사. -/
private lemma mod_mul_bij {h k : ℕ} (hk : 1 ≤ k) (hcop : Nat.Coprime h k) :
    ∀ f : ℕ → ℚ, (∑ r ∈ Finset.Ico 1 k, f ((h * r) % k)) = ∑ r ∈ Finset.Ico 1 k, f r := by
  intro f
  refine Finset.sum_bij (fun r _ => (h * r) % k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hrk : r < k := (Finset.mem_Ico.mp hr).2
    rw [Finset.mem_Ico]
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    by_contra h0
    have hmod0 : (h * r) % k = 0 := by omega
    have hdvd : k ∣ h * r := Nat.dvd_of_mod_eq_zero hmod0
    have hdvd_r : k ∣ r := hcop.symm.dvd_of_dvd_mul_left hdvd
    have := Nat.le_of_dvd (by omega) hdvd_r
    omega
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1k : r₁ < k := (Finset.mem_Ico.mp hr₁).2
    have h2k : r₂ < k := (Finset.mem_Ico.mp hr₂).2
    have hmod : h * r₁ ≡ h * r₂ [MOD k] := heq
    have hcancel : r₁ ≡ r₂ [MOD k] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
    rwa [Nat.ModEq, Nat.mod_eq_of_lt h1k, Nat.mod_eq_of_lt h2k] at hcancel
  · intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Ico.mp hb).1
    have hbk : b < k := (Finset.mem_Ico.mp hb).2
    -- Inverse of `h` mod `k` via `Nat.gcdA`!
    set hinv : ℕ := ((Nat.gcdA h k % (k : ℤ) + (k : ℤ)) % (k : ℤ)).toNat
    have hhinv : (h * hinv) % k = 1 % k := by
      have hbez : (h : ℤ) * Nat.gcdA h k + (k : ℤ) * Nat.gcdB h k = 1 := by
        have := Nat.gcd_eq_gcd_ab h k
        rw [hcop.gcd_eq_one, Nat.cast_one] at this
        linarith
      have hmod_nn : 0 ≤ (Nat.gcdA h k % (k : ℤ) + (k : ℤ)) % (k : ℤ) :=
        Int.emod_nonneg _ (by exact_mod_cast (by omega : k ≠ 0))
      have hcast : (hinv : ℤ) = (Nat.gcdA h k % (k : ℤ) + (k : ℤ)) % (k : ℤ) :=
        Int.toNat_of_nonneg hmod_nn
      have hcong : ((h : ℤ) * (hinv : ℤ)) % (k : ℤ) = 1 % (k : ℤ) := by
        rw [hcast, Int.mul_emod, Int.emod_emod, Int.add_emod, Int.emod_self, add_zero, Int.emod_emod,
          Int.emod_emod, ← Int.mul_emod]
        have h1 : (h : ℤ) * Nat.gcdA h k = 1 + (-Nat.gcdB h k) * (k : ℤ) := by linarith
        rw [h1, Int.add_mul_emod_self_right]
      exact_mod_cast hcong
    set r : ℕ := (hinv * b) % k
    have hr_lt : r < k := Nat.mod_lt _ (by omega)
    have hhr : (h * r) % k = b := by
      calc (h * ((hinv * b) % k)) % k
          = (h * (hinv * b)) % k := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((h * hinv) * b) % k := by rw [mul_assoc]
        _ = (((h * hinv) % k) * b) % k := by
              rw [Nat.mul_mod (h * hinv) b, ← Nat.mod_mod (h * hinv) k, ← Nat.mul_mod, Nat.mod_mod]
        _ = ((1 % k) * b) % k := by rw [hhinv]
        _ = (1 * b) % k := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = b := by rw [one_mul, Nat.mod_eq_of_lt hbk]
    have hr1 : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, mul_zero, Nat.zero_mod] at hhr
      omega
    exact ⟨r, Finset.mem_Ico.mpr ⟨hr1, hr_lt⟩, hhr⟩

/-- 역원 대칭성: $k \mid (h h' - 1)$이면 $s(h', k) = s(h, k)$. -/
lemma dedekindSum_inv {h h' : ℤ} {k : ℕ} (hk : 1 ≤ k) (hinv : (k : ℤ) ∣ h * h' - 1) :
    dedekindSum h' k = dedekindSum h k := by
  have hk_pos : 0 < k := by omega
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk_pos.ne'
  set hN : ℕ := (h % (k : ℤ)).toNat
  have hhN_eq : (hN : ℤ) = h % (k : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg h (by exact_mod_cast hk_pos.ne'))
  have hcop : Nat.Coprime hN k := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd : ((Nat.gcd hN k : ℕ) : ℤ) ∣ (1 : ℤ) := by
      have hg1 : ((Nat.gcd hN k : ℕ) : ℤ) ∣ (hN : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left hN k)
      have hg2 : ((Nat.gcd hN k : ℕ) : ℤ) ∣ (k : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right hN k)
      have hg_h : ((Nat.gcd hN k : ℕ) : ℤ) ∣ h := by
        have hdiv := Int.mul_ediv_add_emod h (k : ℤ)
        rw [← hhN_eq] at hdiv
        have hmul : ((Nat.gcd hN k : ℕ) : ℤ) ∣ (k : ℤ) * (h / (k : ℤ)) := dvd_mul_of_dvd_left hg2 _
        have hadd := dvd_add hmul hg1
        rwa [hdiv] at hadd
      have hg_hh' : ((Nat.gcd hN k : ℕ) : ℤ) ∣ h * h' := dvd_mul_of_dvd_left hg_h h'
      have hg_sub : ((Nat.gcd hN k : ℕ) : ℤ) ∣ h * h' - 1 := dvd_trans hg2 hinv
      have := dvd_sub hg_hh' hg_sub
      simpa using this
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd)
  rw [← dedekindSum_mod h k, ← hhN_eq]
  unfold dedekindSum
  rw [← mod_mul_bij hk hcop (fun s => sawtooth ((s : ℚ) / (k : ℚ)) * sawtooth ((h' : ℚ) * (s : ℚ) / (k : ℚ)))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_comm]
  congr 1
  · rcases hinv with ⟨t, ht⟩
    have hdivZ := Int.mul_ediv_add_emod h (k : ℤ)
    rw [← hhN_eq] at hdivZ
    set q : ℕ := (hN * r) / k
    have hdivN : ((hN * r : ℕ) : ℤ) = (k : ℤ) * (q : ℤ) + (((hN * r) % k : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (hN * r) k).symm
    have hcong : h' * (((hN * r) % k : ℕ) : ℤ) =
        (r : ℤ) + (k : ℤ) * (t * (r : ℤ) - (h / (k : ℤ)) * h' * (r : ℤ) - h' * (q : ℤ)) := by
      have hh' : h * h' = 1 + (k : ℤ) * t := by linarith
      have hhhN : (hN : ℤ) = h - (k : ℤ) * (h / (k : ℤ)) := by linarith
      have hmod_eq : (((hN * r) % k : ℕ) : ℤ) = (hN : ℤ) * (r : ℤ) - (k : ℤ) * (q : ℤ) := by
        rw [Nat.cast_mul] at hdivN; linarith
      rw [hmod_eq, hhhN]
      linear_combination (r : ℤ) * hh'
    have heq : (h' : ℚ) * (((hN * r) % k : ℕ) : ℚ) / (k : ℚ) =
        (r : ℚ) / (k : ℚ) +
          ((t * (r : ℤ) - (h / (k : ℤ)) * h' * (r : ℤ) - h' * (q : ℤ) : ℤ) : ℚ) := by
      have hcQ := congrArg (Int.cast (R := ℚ)) hcong
      simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast] at hcQ
      rw [hcQ]; field_simp [hkQ]
    rw [heq, sawtooth_add_int]
  · set q : ℕ := (hN * r) / k
    have hdiv : k * q + (hN * r) % k = hN * r := Nat.div_add_mod (hN * r) k
    have heq : ((hN : ℤ) : ℚ) * (r : ℚ) / (k : ℚ) =
        (((hN * r) % k : ℕ) : ℚ) / (k : ℚ) + ((q : ℤ) : ℚ) := by
      have hcast : ((hN * r : ℕ) : ℚ) = (k : ℚ) * (q : ℚ) + (((hN * r) % k : ℕ) : ℚ) := by
        exact_mod_cast hdiv.symm
      rw [Nat.cast_mul] at hcast
      simp only [Int.cast_natCast]
      field_simp [hkQ]; linarith
    rw [heq, sawtooth_add_int]

/-- **Cauchy–Schwarz 유리수 상계**: 모든 서로소 $(h, k)$ ($k \ge 1$)에 대해
    $|12 s(h, k)| \le 12 s(1, k) = \frac{(k - 1)(k - 2)}{k} < k$! -/
lemma abs_twelve_mul_dedekindSum_le {h : ℤ} {k : ℕ} (hk : 1 ≤ k) (hcop : Nat.Coprime h.natAbs k) :
    |12 * dedekindSum h k| ≤ ((k : ℚ) - 1) * ((k : ℚ) - 2) / (k : ℚ) ∧
    |12 * dedekindSum h k| < (k : ℚ) := by
  have hk_pos : 0 < k := by omega
  have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk_pos
  set hN : ℕ := (h % (k : ℤ)).toNat
  have hhN_eq : (hN : ℤ) = h % (k : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg h (by exact_mod_cast hk_pos.ne'))
  have hcopN : Nat.Coprime hN k := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd : ((Nat.gcd hN k : ℕ) : ℤ) ∣ (h : ℤ) := by
      have hg1 : ((Nat.gcd hN k : ℕ) : ℤ) ∣ (hN : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left hN k)
      have hg2 : ((Nat.gcd hN k : ℕ) : ℤ) ∣ (k : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right hN k)
      have hdiv := Int.mul_ediv_add_emod h (k : ℤ)
      rw [← hhN_eq] at hdiv
      have := dvd_add (dvd_mul_of_dvd_left hg2 (h / (k : ℤ))) hg1
      rwa [hdiv] at this
    have hd_abs : Nat.gcd hN k ∣ h.natAbs := Int.ofNat_dvd_left.mp hd
    have hd_k : Nat.gcd hN k ∣ k := Nat.gcd_dvd_right hN k
    exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd_abs hd_k)
  have hsum_sq : (∑ r ∈ Finset.Ico 1 k, (sawtooth (((hN * r : ℕ) : ℚ) / (k : ℚ))) ^ 2) =
      ∑ r ∈ Finset.Ico 1 k, (sawtooth ((r : ℚ) / (k : ℚ))) ^ 2 := by
    have hmod_eq : ∀ r ∈ Finset.Ico 1 k,
        (sawtooth (((hN * r : ℕ) : ℚ) / (k : ℚ))) ^ 2 =
          (sawtooth ((((hN * r) % k : ℕ) : ℚ) / (k : ℚ))) ^ 2 := by
      intro r _
      set q : ℕ := (hN * r) / k
      have hdiv : k * q + (hN * r) % k = hN * r := Nat.div_add_mod (hN * r) k
      have heq : ((hN * r : ℕ) : ℚ) / (k : ℚ) =
          (((hN * r) % k : ℕ) : ℚ) / (k : ℚ) + ((q : ℤ) : ℚ) := by
        have hc : ((hN * r : ℕ) : ℚ) = (k : ℚ) * (q : ℚ) + (((hN * r) % k : ℕ) : ℚ) := by
          exact_mod_cast hdiv.symm
        rw [hc, Int.cast_natCast]; field_simp [hkQ.ne']; ring
      rw [heq, sawtooth_add_int]
    rw [Finset.sum_congr rfl hmod_eq]
    exact mod_mul_bij hk hcopN (fun s => (sawtooth ((s : ℚ) / (k : ℚ))) ^ 2)
  have hs_le : |dedekindSum h k| ≤ dedekindSum 1 k := by
    rw [← dedekindSum_mod h k, ← hhN_eq]
    unfold dedekindSum
    have h2 : 2 * |∑ r ∈ Finset.Ico 1 k, sawtooth ((r : ℚ) / (k : ℚ)) * sawtooth (((hN : ℤ) : ℚ) * (r : ℚ) / (k : ℚ))| ≤
        ∑ r ∈ Finset.Ico 1 k, ((sawtooth ((r : ℚ) / (k : ℚ))) ^ 2 + (sawtooth (((hN * r : ℕ) : ℚ) / (k : ℚ))) ^ 2) := by
      calc 2 * |∑ r ∈ Finset.Ico 1 k, sawtooth ((r : ℚ) / (k : ℚ)) * sawtooth (((hN : ℤ) : ℚ) * (r : ℚ) / (k : ℚ))|
          ≤ 2 * ∑ r ∈ Finset.Ico 1 k, |sawtooth ((r : ℚ) / (k : ℚ)) * sawtooth (((hN : ℤ) : ℚ) * (r : ℚ) / (k : ℚ))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
        _ = ∑ r ∈ Finset.Ico 1 k, 2 * |sawtooth ((r : ℚ) / (k : ℚ)) * sawtooth (((hN * r : ℕ) : ℚ) / (k : ℚ))| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by push_cast; rfl
        _ ≤ ∑ r ∈ Finset.Ico 1 k, ((sawtooth ((r : ℚ) / (k : ℚ))) ^ 2 + (sawtooth (((hN * r : ℕ) : ℚ) / (k : ℚ))) ^ 2) := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [abs_mul]
            nlinarith [sq_nonneg (|sawtooth ((r : ℚ) / (k : ℚ))| - |sawtooth (((hN * r : ℕ) : ℚ) / (k : ℚ))|),
              sq_abs (sawtooth ((r : ℚ) / (k : ℚ))), sq_abs (sawtooth (((hN * r : ℕ) : ℚ) / (k : ℚ)))]
    rw [Finset.sum_add_distrib, hsum_sq] at h2
    have h1eq : (∑ r ∈ Finset.Ico 1 k, sawtooth ((r : ℚ) / (k : ℚ)) * sawtooth (((1 : ℤ) : ℚ) * (r : ℚ) / (k : ℚ))) =
        ∑ r ∈ Finset.Ico 1 k, (sawtooth ((r : ℚ) / (k : ℚ))) ^ 2 := by
      refine Finset.sum_congr rfl fun r _ => by push_cast; ring
    rw [h1eq]
    linarith
  have hs1 : 12 * dedekindSum 1 k = ((k : ℚ) - 1) * ((k : ℚ) - 2) / (k : ℚ) := by
    have h := dedekindSum_one k hk
    rw [eq_div_iff hkQ.ne']; linarith
  have hbound1 : |12 * dedekindSum h k| ≤ ((k : ℚ) - 1) * ((k : ℚ) - 2) / (k : ℚ) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 12), ← hs1]
    linarith
  refine ⟨hbound1, lt_of_le_of_lt hbound1 ?_⟩
  rw [div_lt_iff₀ hkQ]
  have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  nlinarith

/-- **정리 107.1 (`dedekind_reciprocity_exact_integer` — 1876 Dedekind 상호법칙)**:
1950 Mordell–Carlitz 직사각형 격자점 분할을 통해, 모든 $h, k \ge 1$ ($\gcd(h, k) = 1$)에 대해
$$12 h k \bigl(s(h, k) + s(k, h)\bigr) = h^2 + k^2 + 1 - 3 h k$$
임을 100% 순수 정수/유리수 유한합 대수로 무조건 증명한다! -/
theorem dedekind_reciprocity_exact_integer {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (hcop : Nat.Coprime h k) :
    12 * (h : ℚ) * (k : ℚ) * (dedekindSum (h : ℤ) k + dedekindSum (k : ℤ) h) =
      (h : ℚ) ^ 2 + (k : ℚ) ^ 2 + 1 - 3 * (h : ℚ) * (k : ℚ) := by
  have hh_pos : 0 < h := by omega
  have hk_pos : 0 < k := by omega
  have hhQ : (h : ℚ) ≠ 0 := by exact_mod_cast hh_pos.ne'
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk_pos.ne'
  -- Step 1: Eisenstein lattice counts `L₁ = ∑_{x=1}^{k-1} ⌊hx/k⌋`, `L₂ = ∑_{y=1}^{h-1} ⌊ky/h⌋`,
  -- and Mordell–Carlitz weighted sums `T₁, T₂, S₁, S₂`!
  let L₁ : ℚ := ∑ x ∈ Finset.Ico 1 k, ((h * x / k : ℕ) : ℚ)
  let L₂ : ℚ := ∑ y ∈ Finset.Ico 1 h, ((k * y / h : ℕ) : ℚ)
  let T₁ : ℚ := ∑ x ∈ Finset.Ico 1 k, (x : ℚ) * ((h * x / k : ℕ) : ℚ)
  let T₂ : ℚ := ∑ y ∈ Finset.Ico 1 h, (y : ℚ) * ((k * y / h : ℕ) : ℚ)
  let S₁ : ℚ := ∑ x ∈ Finset.Ico 1 k, ((h * x / k : ℕ) : ℚ) ^ 2
  let S₂ : ℚ := ∑ y ∈ Finset.Ico 1 h, ((k * y / h : ℕ) : ℚ) ^ 2
  -- Step 2: Eisenstein identity `2 * L₁ = (h - 1) * (k - 1)` via remainder bijection `hx = k * ⌊hx/k⌋ + (hx % k)`!
  have hL_id : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      2 * (∑ x ∈ Finset.Ico 1 b, ((a * x / b : ℕ) : ℚ)) = ((a : ℚ) - 1) * ((b : ℚ) - 1) := by
    intro a b ha hb hcab
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have hsplit : (∑ x ∈ Finset.Ico 1 b, ((a * x : ℕ) : ℚ)) =
        (b : ℚ) * (∑ x ∈ Finset.Ico 1 b, ((a * x / b : ℕ) : ℚ)) +
        (∑ x ∈ Finset.Ico 1 b, (((a * x) % b : ℕ) : ℚ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact_mod_cast (Nat.div_add_mod (a * x) b).symm
    have hmod_sum : (∑ x ∈ Finset.Ico 1 b, (((a * x) % b : ℕ) : ℚ)) = ∑ x ∈ Finset.Ico 1 b, (x : ℚ) :=
      mod_mul_bij hb hcab (fun s => (s : ℚ))
    have hmul_sum : (∑ x ∈ Finset.Ico 1 b, ((a * x : ℕ) : ℚ)) = (a : ℚ) * ∑ x ∈ Finset.Ico 1 b, (x : ℚ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by push_cast; rfl
    rw [hmod_sum, hmul_sum, sum_Ico_one_nat b hb] at hsplit
    have hcancel : (b : ℚ) * (2 * ∑ x ∈ Finset.Ico 1 b, ((a * x / b : ℕ) : ℚ)) =
        (b : ℚ) * (((a : ℚ) - 1) * ((b : ℚ) - 1)) := by linarith
    exact mul_left_cancel₀ hbQ hcancel
  have hL₁ : 2 * L₁ = ((h : ℚ) - 1) * ((k : ℚ) - 1) := hL_id h k hh hk hcop
  have hL₂ : 2 * L₂ = ((k : ℚ) - 1) * ((h : ℚ) - 1) := hL_id k h hk hh hcop.symm
  -- Step 3: Remainder-bijection quadratic identity:
  -- `6 * (2*a*b*T - b^2*S) = (a^2 - 1) * (b - 1) * b * (2*b - 1)`!
  have hquad_id : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      6 * (2 * (a : ℚ) * (b : ℚ) * (∑ x ∈ Finset.Ico 1 b, (x : ℚ) * ((a * x / b : ℕ) : ℚ)) -
           (b : ℚ) ^ 2 * (∑ x ∈ Finset.Ico 1 b, ((a * x / b : ℕ) : ℚ) ^ 2)) =
        ((a : ℚ) ^ 2 - 1) * ((b : ℚ) - 1) * (b : ℚ) * (2 * (b : ℚ) - 1) := by
    intro a b ha hb hcab
    -- Pointwise: `2*a*b*x*q - b^2*q^2 = a^2*x^2 - r^2` since `r = a*x - b*q`!
    have hpt : ∀ x ∈ Finset.Ico 1 b,
        2 * (a : ℚ) * (b : ℚ) * ((x : ℚ) * ((a * x / b : ℕ) : ℚ)) -
          (b : ℚ) ^ 2 * ((a * x / b : ℕ) : ℚ) ^ 2 =
        (a : ℚ) ^ 2 * (x : ℚ) ^ 2 - (((a * x) % b : ℕ) : ℚ) ^ 2 := by
      intro x _
      have hdiv : ((a * x : ℕ) : ℚ) = (b : ℚ) * ((a * x / b : ℕ) : ℚ) + (((a * x) % b : ℕ) : ℚ) := by
        exact_mod_cast (Nat.div_add_mod (a * x) b).symm
      push_cast at hdiv
      have hr_eq : (((a * x) % b : ℕ) : ℚ) = (a : ℚ) * (x : ℚ) - (b : ℚ) * ((a * x / b : ℕ) : ℚ) := by linarith
      rw [hr_eq]; ring
    have hsum : 2 * (a : ℚ) * (b : ℚ) * (∑ x ∈ Finset.Ico 1 b, (x : ℚ) * ((a * x / b : ℕ) : ℚ)) -
          (b : ℚ) ^ 2 * (∑ x ∈ Finset.Ico 1 b, ((a * x / b : ℕ) : ℚ) ^ 2) =
        (a : ℚ) ^ 2 * (∑ x ∈ Finset.Ico 1 b, (x : ℚ) ^ 2) -
          (∑ x ∈ Finset.Ico 1 b, (((a * x) % b : ℕ) : ℚ) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl hpt
    have hmod_sq : (∑ x ∈ Finset.Ico 1 b, (((a * x) % b : ℕ) : ℚ) ^ 2) = ∑ x ∈ Finset.Ico 1 b, (x : ℚ) ^ 2 :=
      mod_mul_bij hb hcab (fun s => (s : ℚ) ^ 2)
    rw [hsum, hmod_sq, sum_Ico_one_sq b hb]
    ring
  have hQ₂ : 6 * (2 * (k : ℚ) * (h : ℚ) * T₂ - (h : ℚ) ^ 2 * S₂) =
      ((k : ℚ) ^ 2 - 1) * ((h : ℚ) - 1) * (h : ℚ) * (2 * (h : ℚ) - 1) :=
    hquad_id k h hk hh hcop.symm
  -- Step 4: Mordell–Carlitz rectangle partition identity:
  -- Summing `x` over `(x, y) ∈ [1, k-1] × [1, h-1]` split by `k*y < h*x` vs `h*x < k*y`!
  -- Gives `2 * T₁ + S₂ + L₂ = (h - 1) * (k - 1) * k`!
  have hrect : 2 * T₁ + S₂ + L₂ = ((h : ℚ) - 1) * ((k : ℚ) - 1) * (k : ℚ) := by
    -- Sum `x` over the product `Ico 1 k ×ˢ Ico 1 h` in two ways!
    have hno_diag : ∀ x ∈ Finset.Ico 1 k, ∀ y ∈ Finset.Ico 1 h, h * x ≠ k * y := by
      intro x hx y hy heq
      have hx1 := (Finset.mem_Ico.mp hx).1
      have hxk := (Finset.mem_Ico.mp hx).2
      have hdvd : k ∣ h * x := ⟨y, heq⟩
      have hdvd_x : k ∣ x := hcop.symm.dvd_of_dvd_mul_left hdvd
      have := Nat.le_of_dvd (by omega) hdvd_x
      omega
    have htot : (∑ x ∈ Finset.Ico 1 k, ∑ _y ∈ Finset.Ico 1 h, (x : ℚ)) =
        ((h : ℚ) - 1) * ((k : ℚ) - 1) * (k : ℚ) / 2 := by
      have h1 : ∀ x ∈ Finset.Ico 1 k, (∑ _y ∈ Finset.Ico 1 h, (x : ℚ)) = ((h : ℚ) - 1) * (x : ℚ) := fun x _ => by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hh, Nat.cast_one]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_Ico_one_nat k hk]; ring
    have hsplit : (∑ x ∈ Finset.Ico 1 k, ∑ y ∈ Finset.Ico 1 h, (x : ℚ)) =
        (∑ x ∈ Finset.Ico 1 k, ∑ y ∈ Finset.Ico 1 h, if k * y < h * x then (x : ℚ) else 0) +
        (∑ x ∈ Finset.Ico 1 k, ∑ y ∈ Finset.Ico 1 h, if h * x < k * y then (x : ℚ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hne := hno_diag x hx y hy
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [if_neg (by omega), if_pos hlt, zero_add]
      · rw [if_pos hgt, if_neg (by omega), add_zero]
    -- Part A: `∑_x ∑_{y: ky < hx} x = T₁`!
    have hpartA : (∑ x ∈ Finset.Ico 1 k, ∑ y ∈ Finset.Ico 1 h, if k * y < h * x then (x : ℚ) else 0) = T₁ := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxk : x < k := (Finset.mem_Ico.mp hx).2
      have hfilt : (Finset.Ico 1 h).filter (fun y => k * y < h * x) = Finset.Ico 1 (h * x / k + 1) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hy1, hyh⟩, hlt⟩
          refine ⟨hy1, ?_⟩
          have : y ≤ h * x / k := (Nat.le_div_iff_mul_le hk_pos).mpr (by linarith)
          omega
        · rintro ⟨hy1, hyle⟩
          have hy_le_q : y ≤ h * x / k := by omega
          have hq_lt_h : h * x / k < h := (Nat.div_lt_iff_lt_mul hk_pos).mpr (by nlinarith)
          have hky_le : k * y ≤ h * x := by
            have := (Nat.le_div_iff_mul_le hk_pos).mp hy_le_q; linarith
          have hne := hno_diag x hx y (Finset.mem_Ico.mpr ⟨hy1, by omega⟩)
          exact ⟨⟨hy1, by omega⟩, by omega⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    -- Part B: `∑_x ∑_{y: hx < ky} x = ∑_y ∑_{x=1}^{⌊ky/h⌋} x = (S₂ + L₂) / 2`!
    have hpartB : (∑ x ∈ Finset.Ico 1 k, ∑ y ∈ Finset.Ico 1 h, if h * x < k * y then (x : ℚ) else 0) =
        (S₂ + L₂) / 2 := by
      rw [Finset.sum_comm]
      have hinner : ∀ y ∈ Finset.Ico 1 h,
          (∑ x ∈ Finset.Ico 1 k, if h * x < k * y then (x : ℚ) else 0) =
            (((k * y / h : ℕ) : ℚ) ^ 2 + ((k * y / h : ℕ) : ℚ)) / 2 := by
        intro y hy
        have hyh : y < h := (Finset.mem_Ico.mp hy).2
        have hfilt : (Finset.Ico 1 k).filter (fun x => h * x < k * y) = Finset.Ico 1 (k * y / h + 1) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_Ico]
          constructor
          · rintro ⟨⟨hx1, hxk⟩, hlt⟩
            refine ⟨hx1, ?_⟩
            have : x ≤ k * y / h := (Nat.le_div_iff_mul_le hh_pos).mpr (by linarith)
            omega
          · rintro ⟨hx1, hxle⟩
            have hx_le_q : x ≤ k * y / h := by omega
            have hq_lt_k : k * y / h < k := (Nat.div_lt_iff_lt_mul hh_pos).mpr (by nlinarith)
            have hxk : x < k := by omega
            have hhx_le : h * x ≤ k * y := by
              have := (Nat.le_div_iff_mul_le hh_pos).mp hx_le_q; linarith
            have hne := hno_diag x (Finset.mem_Ico.mpr ⟨hx1, hxk⟩) y hy
            exact ⟨⟨hx1, hxk⟩, by omega⟩
        rw [← Finset.sum_filter, hfilt, sum_Ico_one_nat (k * y / h + 1) (Nat.succ_le_succ (Nat.zero_le _))]
        push_cast; ring
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [htot, hpartA, hpartB] at hsplit
    linarith
  -- Step 5: Exact formula expressing `12 * h * k * s(h, k)` in terms of `T₁` and `L₁`!
  have hs_formula : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      12 * (a : ℚ) * (b : ℚ) * dedekindSum (a : ℤ) b =
        2 * (a : ℚ) ^ 2 * ((b : ℚ) - 1) * (2 * (b : ℚ) - 1) -
        12 * (a : ℚ) * (∑ x ∈ Finset.Ico 1 b, (x : ℚ) * ((a * x / b : ℕ) : ℚ)) -
        3 * (a : ℚ) * ((a : ℚ) + 1) * (b : ℚ) * ((b : ℚ) - 1) +
        6 * (a : ℚ) * (b : ℚ) * (∑ x ∈ Finset.Ico 1 b, ((a * x / b : ℕ) : ℚ)) +
        3 * (a : ℚ) * (b : ℚ) * ((b : ℚ) - 1) := by
    intro a b ha hb hcab
    have hb_pos : 0 < b := by omega
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb_pos.ne'
    unfold dedekindSum
    have hterm : ∀ r ∈ Finset.Ico 1 b,
        sawtooth ((r : ℚ) / (b : ℚ)) * sawtooth (((a : ℤ) : ℚ) * (r : ℚ) / (b : ℚ)) =
          (a : ℚ) / (b : ℚ) ^ 2 * (r : ℚ) ^ 2 -
          1 / (b : ℚ) * ((r : ℚ) * ((a * r / b : ℕ) : ℚ)) -
          ((a : ℚ) + 1) / (2 * (b : ℚ)) * (r : ℚ) +
          1 / 2 * ((a * r / b : ℕ) : ℚ) + 1 / 4 := by
      intro r hr
      have hr1 := (Finset.mem_Ico.mp hr).1
      have hrb := (Finset.mem_Ico.mp hr).2
      have hnd1 : ¬ b ∣ r := fun h => by have := Nat.le_of_dvd (by omega) h; omega
      have hnd2 : ¬ b ∣ a * r := fun h => hnd1 (hcab.symm.dvd_of_dvd_mul_left h)
      have hs1 := sawtooth_nat_div hb_pos hnd1
      rw [Nat.div_eq_of_lt hrb, Nat.cast_zero, sub_zero] at hs1
      have hs2 := sawtooth_nat_div hb_pos hnd2
      have hcast : (((a : ℤ) : ℚ) * (r : ℚ) / (b : ℚ)) = ((a * r : ℕ) : ℚ) / (b : ℚ) := by
        push_cast; rfl
      rw [hs1, hcast, hs2]
      push_cast; field_simp [hbQ]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hb, Nat.cast_one, sum_Ico_one_sq b hb, sum_Ico_one_nat b hb]
    field_simp [hbQ]; ring
  have hs_hk := hs_formula h k hh hk hcop
  have hs_kh := hs_formula k h hk hh hcop.symm
  -- Step 6: Eliminate `S₂` from `hrect` and `hQ₂`, giving exact closed form for `12 * (h * T₁ + k * T₂)`!
  have hT_comb : 12 * (h : ℚ) * ((h : ℚ) * T₁ + (k : ℚ) * T₂) =
      6 * (h : ℚ) ^ 2 * ((h : ℚ) - 1) * ((k : ℚ) - 1) * (k : ℚ) - 6 * (h : ℚ) ^ 2 * L₂ +
      ((k : ℚ) ^ 2 - 1) * ((h : ℚ) - 1) * (h : ℚ) * (2 * (h : ℚ) - 1) := by
    linear_combination 6 * (h : ℚ) ^ 2 * hrect + hQ₂
  have h12T : 12 * ((h : ℚ) * T₁ + (k : ℚ) * T₂) =
      6 * (h : ℚ) * ((h : ℚ) - 1) * ((k : ℚ) - 1) * (k : ℚ) - 6 * (h : ℚ) * L₂ +
      ((k : ℚ) ^ 2 - 1) * ((h : ℚ) - 1) * (2 * (h : ℚ) - 1) := by
    apply mul_left_cancel₀ hhQ
    linear_combination hT_comb
  linear_combination hs_hk + hs_kh - h12T + 3 * (h : ℚ) * (k : ℚ) * hL₁ +
    (3 * (h : ℚ) * (k : ℚ) + 3 * (h : ℚ)) * hL₂

/-! ## 제2부: $\mathrm{SL}_2(\mathbb{Z})$ 유클리드 생성과 1956 Rademacher $\Phi$-코사이클 -/

/-- 명시적 $\mathrm{SL}_2(\mathbb{Z})$ 구조체. -/
@[ext]
structure SL2Z where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  det_eq : a * d - b * c = 1

namespace SL2Z

def one : SL2Z := ⟨1, 0, 0, 1, by norm_num⟩
def negOne : SL2Z := ⟨-1, 0, 0, -1, by norm_num⟩
def S : SL2Z := ⟨0, -1, 1, 0, by norm_num⟩
def T : SL2Z := ⟨1, 1, 0, 1, by norm_num⟩
def T_inv : SL2Z := ⟨1, -1, 0, 1, by norm_num⟩

def mul (A B : SL2Z) : SL2Z :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
   A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d, by
    have hA := A.det_eq; have hB := B.det_eq; nlinarith⟩

def inv (A : SL2Z) : SL2Z :=
  ⟨A.d, -A.b, -A.c, A.a, by linarith [A.det_eq]⟩

def neg (A : SL2Z) : SL2Z :=
  ⟨-A.a, -A.b, -A.c, -A.d, by linarith [A.det_eq]⟩

instance : One SL2Z := ⟨one⟩
instance : Mul SL2Z := ⟨mul⟩
instance : Inv SL2Z := ⟨inv⟩
instance : Neg SL2Z := ⟨neg⟩

@[simp] lemma mul_a (A B : SL2Z) : (A * B).a = A.a * B.a + A.b * B.c := rfl
@[simp] lemma mul_b (A B : SL2Z) : (A * B).b = A.a * B.b + A.b * B.d := rfl
@[simp] lemma mul_c (A B : SL2Z) : (A * B).c = A.c * B.a + A.d * B.c := rfl
@[simp] lemma mul_d (A B : SL2Z) : (A * B).d = A.c * B.b + A.d * B.d := rfl
@[simp] lemma one_a : (1 : SL2Z).a = 1 := rfl
@[simp] lemma one_b : (1 : SL2Z).b = 0 := rfl
@[simp] lemma one_c : (1 : SL2Z).c = 0 := rfl
@[simp] lemma one_d : (1 : SL2Z).d = 1 := rfl
@[simp] lemma negOne_a : negOne.a = -1 := rfl
@[simp] lemma negOne_b : negOne.b = 0 := rfl
@[simp] lemma negOne_c : negOne.c = 0 := rfl
@[simp] lemma negOne_d : negOne.d = -1 := rfl
@[simp] lemma S_a : S.a = 0 := rfl
@[simp] lemma S_b : S.b = -1 := rfl
@[simp] lemma S_c : S.c = 1 := rfl
@[simp] lemma S_d : S.d = 0 := rfl
@[simp] lemma T_a : T.a = 1 := rfl
@[simp] lemma T_b : T.b = 1 := rfl
@[simp] lemma T_c : T.c = 0 := rfl
@[simp] lemma T_d : T.d = 1 := rfl
@[simp] lemma T_inv_a : T_inv.a = 1 := rfl
@[simp] lemma T_inv_b : T_inv.b = -1 := rfl
@[simp] lemma T_inv_c : T_inv.c = 0 := rfl
@[simp] lemma T_inv_d : T_inv.d = 1 := rfl
@[simp] lemma neg_a (A : SL2Z) : (-A).a = -A.a := rfl
@[simp] lemma neg_b (A : SL2Z) : (-A).b = -A.b := rfl
@[simp] lemma neg_c (A : SL2Z) : (-A).c = -A.c := rfl
@[simp] lemma neg_d (A : SL2Z) : (-A).d = -A.d := rfl
@[simp] lemma inv_a (A : SL2Z) : A⁻¹.a = A.d := rfl
@[simp] lemma inv_b (A : SL2Z) : A⁻¹.b = -A.b := rfl
@[simp] lemma inv_c (A : SL2Z) : A⁻¹.c = -A.c := rfl
@[simp] lemma inv_d (A : SL2Z) : A⁻¹.d = A.a := rfl

lemma mul_assoc (A B C : SL2Z) : (A * B) * C = A * (B * C) := by
  ext <;> simp <;> ring

lemma one_mul (A : SL2Z) : 1 * A = A := by
  ext <;> simp

lemma mul_one (A : SL2Z) : A * 1 = A := by
  ext <;> simp

lemma mul_inv_cancel (A : SL2Z) : A * A⁻¹ = 1 := by
  ext <;> simp <;> linarith [A.det_eq]

lemma inv_mul_cancel (A : SL2Z) : A⁻¹ * A = 1 := by
  ext <;> simp <;> linarith [A.det_eq]

lemma negOne_mul (A : SL2Z) : negOne * A = -A := by
  ext <;> simp

lemma S_mul_S (A : SL2Z) : S * (S * A) = -A := by
  ext <;> simp

lemma T_mul_T_inv (A : SL2Z) : T * (T_inv * A) = A := by
  ext <;> simp

lemma T_inv_mul_T (A : SL2Z) : T_inv * (T * A) = A := by
  ext <;> simp

/-- 멱승 `M^k` (`k : ℕ`). -/
def npow : SL2Z → ℕ → SL2Z
  | _, 0 => 1
  | M, n + 1 => M * npow M n

/-- 유클리드 생성 원리: $\{1, -1\}$을 포함하고 $S, T, T^{-1}$ 왼쪽 곱셈에 닫힌 성질은 모든 $\mathrm{SL}_2(\mathbb{Z})$에서 성립! -/
theorem induction_left {P : SL2Z → Prop}
    (h1 : P 1) (hn1 : P negOne)
    (hS : ∀ M, P M → P (S * M))
    (hT : ∀ M, P M → P (T * M))
    (hTi : ∀ M, P M → P (T_inv * M)) :
    ∀ M : SL2Z, P M := by
  have hTpow : ∀ (q : ℤ) (M : SL2Z), P M → P (⟨M.a + q * M.c, M.b + q * M.d, M.c, M.d, by
      have := M.det_eq; nlinarith⟩) := by
    intro q
    induction q using Int.induction_on with
    | zero => intro M hM; simpa using hM
    | succ n ih =>
      intro M hM
      have hstep := hT _ (ih M hM)
      convert hstep using 1
      ext <;> simp <;> ring
    | pred n ih =>
      intro M hM
      have hstep := hTi _ (ih M hM)
      convert hstep using 1
      ext <;> simp <;> ring
  have hgen : ∀ (n : ℕ) (M : SL2Z), M.c.natAbs ≤ n → P M := by
    intro n
    induction n with
    | zero =>
      intro M hc0
      have hc : M.c = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hc0)
      have had : M.a * M.d = 1 := by have h := M.det_eq; rw [hc, mul_zero, sub_zero] at h; exact h
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp had with ⟨ha1, hd1⟩ | ⟨ha1, hd1⟩
      · have hstep := hTpow M.b 1 h1
        convert hstep using 1
        ext <;> simp [ha1, hd1, hc]
      · have hstep := hTpow (-M.b) negOne hn1
        convert hstep using 1
        ext <;> simp [ha1, hd1, hc]
    | succ n ih =>
      intro M hle
      by_cases hc : M.c = 0
      · exact ih M (by rw [hc]; simp)
      · set q : ℤ := M.a / M.c
        set r : ℤ := M.a % M.c
        have hr_eq : M.a - q * M.c = r := by
          have := Int.mul_ediv_add_emod M.a M.c; dsimp only [q, r]; linarith
        have hr_lt : r.natAbs < M.c.natAbs := by
          have h1 : 0 ≤ r := Int.emod_nonneg M.a hc
          have h2 : r < |M.c| := Int.emod_lt_abs M.a hc
          have h3 : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg h1
          have h4 : (M.c.natAbs : ℤ) = |M.c| := Int.natCast_natAbs M.c
          omega
        let M1 : SL2Z := ⟨M.a + (-q) * M.c, M.b + (-q) * M.d, M.c, M.d, by
          have := M.det_eq; nlinarith⟩
        let M2 : SL2Z := S * M1
        have hM2_c : M2.c = r := by
          dsimp [M2, M1]; simp; linarith
        have hP_M2 : P M2 := ih M2 (by rw [hM2_c]; omega)
        have hP_S3 : P (S * (S * (S * M2))) := hS _ (hS _ (hS _ hP_M2))
        have hS3_eq : S * (S * (S * M2)) = M1 := by
          ext <;> dsimp [M2] <;> simp
        rw [hS3_eq] at hP_S3
        have hfinal := hTpow q M1 hP_S3
        convert hfinal using 1
        ext <;> dsimp [M1] <;> ring
  intro M
  exact hgen M.c.natAbs M le_rfl

/-- 레벨-$N$ 합동 부분군 $\Gamma_0(N)$의 켤레 변환 $\gamma = \begin{pmatrix} a & b \\ N c & d \end{pmatrix} \mapsto \gamma^{(N)} = \begin{pmatrix} a & N b \\ c & d \end{pmatrix}$. -/
def conjDiag (N : ℕ) (M : SL2Z) (hN : (N : ℤ) ∣ M.c) : SL2Z :=
  ⟨M.a, (N : ℤ) * M.b, M.c / (N : ℤ), M.d, by
    have hmul : (N : ℤ) * (M.c / (N : ℤ)) = M.c := Int.mul_ediv_cancel' hN
    linear_combination M.det_eq - M.b * hmul⟩

lemma conjDiag_mul {N : ℕ} (hN_pos : 0 < N) {A B : SL2Z}
    (hA : (N : ℤ) ∣ A.c) (hB : (N : ℤ) ∣ B.c) :
    conjDiag N (A * B) (by
      simp only [mul_c]
      exact dvd_add (dvd_mul_of_dvd_left hA B.a) (dvd_mul_of_dvd_right hB A.d)) =
    conjDiag N A hA * conjDiag N B hB := by
  have hNZ : (N : ℤ) ≠ 0 := by exact_mod_cast hN_pos.ne'
  have hAm := Int.mul_ediv_cancel' hA
  have hBm := Int.mul_ediv_cancel' hB
  ext
  · change A.a * B.a + A.b * B.c = A.a * B.a + (N : ℤ) * A.b * (B.c / (N : ℤ))
    linear_combination -A.b * hBm
  · change (N : ℤ) * (A.a * B.b + A.b * B.d) = A.a * ((N : ℤ) * B.b) + (N : ℤ) * A.b * B.d
    ring
  · change (A.c * B.a + A.d * B.c) / (N : ℤ) = A.c / (N : ℤ) * B.a + A.d * (B.c / (N : ℤ))
    apply mul_left_cancel₀ hNZ
    have hAB : (N : ℤ) ∣ A.c * B.a + A.d * B.c :=
      dvd_add (dvd_mul_of_dvd_left hA B.a) (dvd_mul_of_dvd_right hB A.d)
    rw [Int.mul_ediv_cancel' hAB]
    linear_combination -B.a * hAm - A.d * hBm
  · change A.c * B.b + A.d * B.d = A.c / (N : ℤ) * ((N : ℤ) * B.b) + A.d * B.d
    linear_combination -B.b * hAm

/-- 첨점 $0$ 생성원 $U_N = \begin{pmatrix} 1 & 0 \\ N & 1 \end{pmatrix} \in \Gamma_0(N)$. -/
def U (N : ℕ) : SL2Z := ⟨1, 0, (N : ℤ), 1, by ring⟩

end SL2Z

/-- 1956 Hans Rademacher의 $\Phi$-함수 on $\mathrm{SL}_2(\mathbb{Z})$. -/
def rademacherPhi (M : SL2Z) : ℚ :=
  if M.c = 0 then (M.b : ℚ) / (M.d : ℚ)
  else ((M.a + M.d : ℤ) : ℚ) / (M.c : ℚ) - 12 * (Int.sign M.c : ℚ) * dedekindSum M.d M.c.natAbs

lemma rademacherPhi_one : rademacherPhi 1 = 0 := by
  unfold rademacherPhi; simp

lemma rademacherPhi_negOne : rademacherPhi SL2Z.negOne = 0 := by
  unfold rademacherPhi; simp

lemma rademacherPhi_S : rademacherPhi SL2Z.S = 0 := by
  unfold rademacherPhi; simp [dedekindSum_k_eq_one]

lemma rademacherPhi_T : rademacherPhi SL2Z.T = 1 := by
  unfold rademacherPhi; simp

lemma rademacherPhi_T_inv : rademacherPhi SL2Z.T_inv = -1 := by
  unfold rademacherPhi; simp

lemma rademacherPhi_neg (M : SL2Z) : rademacherPhi (-M) = rademacherPhi M := by
  unfold rademacherPhi
  simp only [SL2Z.neg_a, SL2Z.neg_b, SL2Z.neg_c, SL2Z.neg_d, neg_eq_zero]
  by_cases hc : M.c = 0
  · rw [if_pos hc, if_pos hc]; push_cast; ring
  · rw [if_neg hc, if_neg hc, Int.sign_neg, Int.natAbs_neg, dedekindSum_neg]
    push_cast; ring

lemma rademacherPhi_T_mul (M : SL2Z) : rademacherPhi (SL2Z.T * M) = rademacherPhi M + 1 := by
  unfold rademacherPhi
  simp only [SL2Z.mul_a, SL2Z.mul_b, SL2Z.mul_c, SL2Z.mul_d, SL2Z.T_a, SL2Z.T_b, SL2Z.T_c, SL2Z.T_d,
    one_mul, zero_mul, zero_add]
  by_cases hc : M.c = 0
  · rw [if_pos hc, if_pos hc]
    have hd_ne : (M.d : ℚ) ≠ 0 := by
      have h : M.a * M.d = 1 := by have := M.det_eq; rw [hc, mul_zero, sub_zero] at this; exact this
      have hd0 : M.d ≠ 0 := by intro h0; rw [h0, mul_zero] at h; omega
      exact_mod_cast hd0
    push_cast; field_simp [hd_ne]
  · rw [if_neg hc, if_neg hc]
    have hcQ : (M.c : ℚ) ≠ 0 := by exact_mod_cast hc
    push_cast; field_simp [hcQ]; ring

lemma rademacherPhi_T_inv_mul (M : SL2Z) : rademacherPhi (SL2Z.T_inv * M) = rademacherPhi M - 1 := by
  have h := rademacherPhi_T_mul (SL2Z.T_inv * M)
  rw [SL2Z.T_mul_T_inv] at h
  linarith

/-- 핵심 생성원 공식: $\Phi(S \cdot M) = \Phi(M) - 3 \operatorname{sgn}(M.c \cdot M.a)$ (1876 Dedekind 상호법칙의 직접 귀결!). -/
lemma rademacherPhi_S_mul (M : SL2Z) :
    rademacherPhi (SL2Z.S * M) = rademacherPhi M - 3 * (Int.sign (M.c * M.a) : ℚ) := by
  suffices hnonneg : ∀ A : SL2Z, 0 ≤ A.c →
      rademacherPhi (SL2Z.S * A) = rademacherPhi A - 3 * (Int.sign (A.c * A.a) : ℚ) by
    rcases le_or_gt 0 M.c with hc | hc
    · exact hnonneg M hc
    · have h1 := hnonneg (-M) (by simp; omega)
      have hSM : SL2Z.S * (-M) = -(SL2Z.S * M) := by ext <;> simp
      rw [hSM, rademacherPhi_neg, rademacherPhi_neg] at h1
      have hca : (-M).c * (-M).a = M.c * M.a := by simp
      rwa [hca] at h1
  intro A hAc_nn
  have hSa : (SL2Z.S * A).a = -A.c := by simp
  have hSb : (SL2Z.S * A).b = -A.d := by simp
  have hSc : (SL2Z.S * A).c = A.a := by simp
  have hSd : (SL2Z.S * A).d = A.b := by simp
  by_cases hc0 : A.c = 0
  · unfold rademacherPhi
    rw [hSa, hSb, hSc, hSd, hc0]
    simp only [zero_mul, mul_zero, Int.sign_zero, Int.cast_zero, sub_zero, ite_true]
    have had : A.a * A.d = 1 := by have h := A.det_eq; rw [hc0, mul_zero, sub_zero] at h; exact h
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp had with ⟨ha1, hd1⟩ | ⟨ha1, hd1⟩
    · rw [ha1, hd1]; simp [dedekindSum_k_eq_one]
    · rw [ha1, hd1]; simp [dedekindSum_k_eq_one]
  · have hc_pos : 0 < A.c := lt_of_le_of_ne hAc_nn (Ne.symm hc0)
    by_cases ha0 : A.a = 0
    · unfold rademacherPhi
      rw [hSa, hSb, hSc, hSd, ha0]
      simp only [mul_zero, Int.sign_zero, Int.cast_zero, sub_zero, ite_true]
      rw [if_neg hc0]
      have hbc : -A.b * A.c = 1 := by have h := A.det_eq; rw [ha0, zero_mul] at h; linarith
      have hc1 : A.c = 1 := by
        have h1 : A.c ∣ 1 := ⟨-A.b, by linarith⟩
        have h2 := Int.le_of_dvd (by norm_num) h1
        omega
      have hb1 : A.b = -1 := by rw [hc1, mul_one] at hbc; linarith
      rw [hc1, hb1]; simp [dedekindSum_k_eq_one]
    · set cN : ℕ := A.c.natAbs
      set aN : ℕ := A.a.natAbs
      have hcN_eq : (cN : ℤ) = A.c := Int.natAbs_of_nonneg hAc_nn
      have hcN_pos : 1 ≤ cN := by omega
      have haN_pos : 1 ≤ aN := by omega
      have hcop : Nat.Coprime aN cN := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hg : ((Nat.gcd aN cN : ℕ) : ℤ) ∣ 1 := by
          have hg1 : ((Nat.gcd aN cN : ℕ) : ℤ) ∣ A.a := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left aN cN)
          have hg2 : ((Nat.gcd aN cN : ℕ) : ℤ) ∣ A.c := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right aN cN)
          have h1 := dvd_sub (dvd_mul_of_dvd_left hg1 A.d) (dvd_mul_of_dvd_right hg2 A.b)
          rwa [A.det_eq] at h1
        exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hg)
      have hrec := dedekind_reciprocity_exact_integer haN_pos hcN_pos hcop
      have hcQ : (cN : ℚ) ≠ 0 := by exact_mod_cast (by omega : cN ≠ 0)
      have haQ : (aN : ℚ) ≠ 0 := by exact_mod_cast (by omega : aN ≠ 0)
      rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
      · have haN_eq : A.a = -(aN : ℤ) := by
          have := Int.ofNat_natAbs_of_nonpos ha_neg.le; dsimp only [aN]; linarith
        have hdetZ : -(aN : ℤ) * A.d - A.b * (cN : ℤ) = 1 := by
          have h := A.det_eq; rw [haN_eq, ← hcN_eq] at h; exact h
        have hs_b : dedekindSum A.b aN = -dedekindSum (cN : ℤ) aN := by
          rw [← dedekindSum_neg]
          apply dedekindSum_inv haN_pos
          exact ⟨A.d, by linarith⟩
        have hs_d : dedekindSum A.d cN = -dedekindSum (aN : ℤ) cN := by
          rw [← dedekindSum_neg]
          apply dedekindSum_inv hcN_pos
          exact ⟨A.b, by linarith⟩
        unfold rademacherPhi
        rw [hSa, hSb, hSc, hSd, if_neg ha0, if_neg hc0]
        have hsign_c : Int.sign A.c = 1 := Int.sign_eq_one_of_pos hc_pos
        have hsign_a : Int.sign A.a = -1 := Int.sign_eq_neg_one_of_neg ha_neg
        have hsign_ca : Int.sign (A.c * A.a) = -1 := Int.sign_eq_neg_one_of_neg (mul_neg_of_pos_of_neg hc_pos ha_neg)
        rw [hsign_c, hsign_a, hsign_ca]
        change ((-A.c + A.b : ℤ) : ℚ) / (A.a : ℚ) - 12 * ((-1 : ℤ) : ℚ) * dedekindSum A.b aN =
            ((A.a + A.d : ℤ) : ℚ) / (A.c : ℚ) - 12 * ((1 : ℤ) : ℚ) * dedekindSum A.d cN - 3 * ((-1 : ℤ) : ℚ)
        rw [hs_b, hs_d, ← hcN_eq, haN_eq]
        have hdetQ : -(aN : ℚ) * (A.d : ℚ) - (A.b : ℚ) * (cN : ℚ) = 1 := by exact_mod_cast hdetZ
        push_cast
        field_simp [haQ, hcQ]
        linear_combination -hrec + hdetQ
      · have haN_eq : (aN : ℤ) = A.a := Int.natAbs_of_nonneg ha_pos.le
        have hdetZ : (aN : ℤ) * A.d - A.b * (cN : ℤ) = 1 := by
          have h := A.det_eq; rw [← haN_eq, ← hcN_eq] at h; exact h
        have hs_b : dedekindSum A.b aN = -dedekindSum (cN : ℤ) aN := by
          rw [← dedekindSum_neg]
          apply dedekindSum_inv haN_pos
          exact ⟨-A.d, by linarith⟩
        have hs_d : dedekindSum A.d cN = dedekindSum (aN : ℤ) cN := by
          apply dedekindSum_inv hcN_pos
          exact ⟨A.b, by linarith⟩
        unfold rademacherPhi
        rw [hSa, hSb, hSc, hSd, if_neg ha0, if_neg hc0]
        have hsign_c : Int.sign A.c = 1 := Int.sign_eq_one_of_pos hc_pos
        have hsign_a : Int.sign A.a = 1 := Int.sign_eq_one_of_pos ha_pos
        have hsign_ca : Int.sign (A.c * A.a) = 1 := Int.sign_eq_one_of_pos (mul_pos hc_pos ha_pos)
        rw [hsign_c, hsign_a, hsign_ca]
        change ((-A.c + A.b : ℤ) : ℚ) / (A.a : ℚ) - 12 * ((1 : ℤ) : ℚ) * dedekindSum A.b aN =
            ((A.a + A.d : ℤ) : ℚ) / (A.c : ℚ) - 12 * ((1 : ℤ) : ℚ) * dedekindSum A.d cN - 3 * ((1 : ℤ) : ℚ)
        rw [hs_b, hs_d, ← hcN_eq, ← haN_eq]
        have hdetQ : (aN : ℚ) * (A.d : ℚ) - (A.b : ℚ) * (cN : ℚ) = 1 := by exact_mod_cast hdetZ
        push_cast
        field_simp [haQ, hcQ]
        linear_combination hrec - hdetQ

/-- 핵심 3줄 행렬식 부호 코사이클 항등식:
    $a v - c u = r$이고 $(a, c) \ne (0, 0)$, $(u, v) \ne (0, 0)$이면
    $\operatorname{sgn}(u v) + \operatorname{sgn}(c r v) = \operatorname{sgn}(a r u) + \operatorname{sgn}(a c)$! -/
private lemma sign_cocycle_det_identity {a c u v r : ℤ}
    (hdet : a * v - c * u = r) (hac : a ≠ 0 ∨ c ≠ 0) (huv : u ≠ 0 ∨ v ≠ 0) :
    Int.sign (u * v) + Int.sign (c * r * v) = Int.sign (a * r * u) + Int.sign (a * c) := by
  have hsq : ∀ x y : ℤ, x ≠ 0 → Int.sign (x * x * y) = Int.sign y := fun x y hx => by
    rw [Int.sign_mul, Int.sign_eq_one_of_pos (mul_self_pos.mpr hx), one_mul]
  by_cases ha0 : a = 0
  · subst ha0
    have hc0 : c ≠ 0 := hac.resolve_left (by simp)
    have hr : r = -c * u := by linarith
    subst hr
    simp only [zero_mul, Int.sign_zero, add_zero]
    have h1 : c * (-c * u) * v = -(c * c * (u * v)) := by ring
    rw [h1, Int.sign_neg, hsq c (u * v) hc0, add_neg_cancel]
  · by_cases hc0 : c = 0
    · subst hc0
      have hr : r = a * v := by linarith
      subst hr
      simp only [zero_mul, mul_zero, Int.sign_zero, add_zero]
      have h1 : a * (a * v) * u = a * a * (u * v) := by ring
      rw [h1, hsq a (u * v) ha0]
    · by_cases hu0 : u = 0
      · subst hu0
        have hv0 : v ≠ 0 := huv.resolve_left (by simp)
        have hr : r = a * v := by linarith
        subst hr
        simp only [zero_mul, mul_zero, Int.sign_zero, zero_add]
        have h1 : c * (a * v) * v = v * v * (a * c) := by ring
        rw [h1, hsq v (a * c) hv0]
      · by_cases hv0 : v = 0
        · subst hv0
          have hr : r = -c * u := by linarith
          subst hr
          simp only [mul_zero, Int.sign_zero, add_zero]
          have h1 : a * (-c * u) * u = -(u * u * (a * c)) := by ring
          rw [h1, Int.sign_neg, hsq u (a * c) hu0, neg_add_cancel]
        · by_cases hr0 : r = 0
          · subst hr0
            simp only [mul_zero, zero_mul, Int.sign_zero, add_zero, zero_add]
            have h1 : a * a * (u * v) = u * u * (a * c) := by
              have : a * v = c * u := by linarith
              calc a * a * (u * v) = a * u * (a * v) := by ring
                _ = a * u * (c * u) := by rw [this]
                _ = u * u * (a * c) := by ring
            rw [← hsq a (u * v) ha0, h1, hsq u (a * c) hu0]
          · -- All five `a, c, u, v, r ≠ 0`: split on signs (`Int.sign` reduces immediately, impossible branches closed by `nlinarith`)!
            rcases lt_or_gt_of_ne ha0 with ha | ha <;>
            rcases lt_or_gt_of_ne hc0 with hc | hc <;>
            rcases lt_or_gt_of_ne hu0 with hu | hu <;>
            rcases lt_or_gt_of_ne hv0 with hv | hv <;>
            rcases lt_or_gt_of_ne hr0 with hr | hr <;>
            simp only [Int.sign_mul,
              Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg,
              ha, hc, hu, hv, hr] <;>
            first | rfl | nlinarith

/-- **정리 107.2 (`rademacher_phi_integrality_and_sl2z_cocycle` — 1956 Hans Rademacher 정리)**:
1. **정수성**: 모든 $M \in \mathrm{SL}_2(\mathbb{Z})$에 대해 $\Phi(M) \in \mathbb{Z}$이다.
2. **정확한 $\mathrm{SL}_2(\mathbb{Z})$ 2-코사이클 법칙**: 모든 $A, B \in \mathrm{SL}_2(\mathbb{Z})$에 대해
   $$\Phi(A B) = \Phi(A) + \Phi(B) - 3 \cdot \operatorname{sgn}(A.c \cdot B.c \cdot (A B).c)!$$ -/
theorem rademacher_phi_integrality_and_sl2z_cocycle :
    (∀ M : SL2Z, ∃ z : ℤ, rademacherPhi M = (z : ℚ)) ∧
    (∀ A B : SL2Z,
      rademacherPhi (A * B) =
        rademacherPhi A + rademacherPhi B - 3 * (Int.sign (A.c * B.c * (A * B).c) : ℚ)) := by
  refine ⟨?_, ?_⟩
  · refine SL2Z.induction_left
      ⟨0, by simp [rademacherPhi_one]⟩
      ⟨0, by simp [rademacherPhi_negOne]⟩
      (fun M ⟨z, hz⟩ => ⟨z - 3 * Int.sign (M.c * M.a), by rw [rademacherPhi_S_mul, hz]; push_cast; ring⟩)
      (fun M ⟨z, hz⟩ => ⟨z + 1, by rw [rademacherPhi_T_mul, hz]; push_cast; ring⟩)
      (fun M ⟨z, hz⟩ => ⟨z - 1, by rw [rademacherPhi_T_inv_mul, hz]; push_cast; ring⟩)
  · intro A B
    revert A
    refine SL2Z.induction_left ?_ ?_ ?_ ?_ ?_
    · rw [SL2Z.one_mul, rademacherPhi_one]
      have : (1 : SL2Z).c = 0 := rfl
      rw [this, zero_mul, zero_mul, Int.sign_zero]; simp
    · rw [SL2Z.negOne_mul, rademacherPhi_neg, rademacherPhi_negOne]
      have : SL2Z.negOne.c = 0 := rfl
      rw [this, zero_mul, zero_mul, Int.sign_zero]; simp
    · intro A ih
      rw [SL2Z.mul_assoc, rademacherPhi_S_mul (A * B), ih, rademacherPhi_S_mul A]
      have hdet : A.a * (A * B).c - A.c * (A * B).a = B.c := by
        simp only [SL2Z.mul_a, SL2Z.mul_c]; linear_combination B.c * A.det_eq
      have hac : A.a ≠ 0 ∨ A.c ≠ 0 := by
        by_contra h; push_neg at h
        have hdet := A.det_eq; rw [h.1, h.2, zero_mul, mul_zero, sub_self] at hdet; omega
      have huv : (A * B).a ≠ 0 ∨ (A * B).c ≠ 0 := by
        by_contra h; push_neg at h
        have hdet := (A * B).det_eq; rw [h.1, h.2, zero_mul, mul_zero, sub_self] at hdet; omega
      have hsig := sign_cocycle_det_identity hdet hac huv
      have hSAc : (SL2Z.S * A).c = A.a := by simp
      have hSABc : (SL2Z.S * (A * B)).c = (A * B).a := by simp
      rw [hSAc, hSABc]
      have hsigQ : (Int.sign ((A * B).c * (A * B).a) : ℚ) + (Int.sign (A.c * B.c * (A * B).c) : ℚ) =
          (Int.sign (A.a * B.c * (A * B).a) : ℚ) + (Int.sign (A.c * A.a) : ℚ) := by
        rw [mul_comm (A * B).c (A * B).a, mul_comm A.c A.a]
        exact_mod_cast hsig
      linarith
    · intro A ih
      rw [SL2Z.mul_assoc, rademacherPhi_T_mul (A * B), ih, rademacherPhi_T_mul A]
      have h1 : (SL2Z.T * A).c = A.c := by simp
      have h2 : (SL2Z.T * (A * B)).c = (A * B).c := by simp
      rw [h1, h2]; ring
    · intro A ih
      rw [SL2Z.mul_assoc, rademacherPhi_T_inv_mul (A * B), ih, rademacherPhi_T_inv_mul A]
      have h1 : (SL2Z.T_inv * A).c = A.c := by simp
      have h2 : (SL2Z.T_inv * (A * B)).c = (A * B).c := by simp
      rw [h1, h2]; ring

/-- 정수값 Rademacher $\Phi_{\mathbb{Z}}(M) \in \mathbb{Z}$ (`rademacherPhi M = (rademacherPhiInt M : ℚ)`). -/
noncomputable def rademacherPhiInt (M : SL2Z) : ℤ :=
  Classical.choose (rademacher_phi_integrality_and_sl2z_cocycle.1 M)

lemma rademacherPhiInt_spec (M : SL2Z) : (rademacherPhiInt M : ℚ) = rademacherPhi M :=
  (Classical.choose_spec (rademacher_phi_integrality_and_sl2z_cocycle.1 M)).symm

lemma rademacherPhiInt_mul (A B : SL2Z) :
    rademacherPhiInt (A * B) = rademacherPhiInt A + rademacherPhiInt B - 3 * Int.sign (A.c * B.c * (A * B).c) := by
  have hQ : ((rademacherPhiInt (A * B) : ℤ) : ℚ) =
      ((rademacherPhiInt A + rademacherPhiInt B - 3 * Int.sign (A.c * B.c * (A * B).c) : ℤ) : ℚ) := by
    push_cast
    rw [rademacherPhiInt_spec, rademacherPhiInt_spec, rademacherPhiInt_spec]
    exact rademacher_phi_integrality_and_sl2z_cocycle.2 A B
  exact_mod_cast hQ

lemma rademacherPhiInt_one : rademacherPhiInt 1 = 0 := by
  have : (rademacherPhiInt 1 : ℚ) = 0 := by rw [rademacherPhiInt_spec, rademacherPhi_one]
  exact_mod_cast this

lemma rademacherPhiInt_negOne : rademacherPhiInt SL2Z.negOne = 0 := by
  have : (rademacherPhiInt SL2Z.negOne : ℚ) = 0 := by rw [rademacherPhiInt_spec, rademacherPhi_negOne]
  exact_mod_cast this

lemma rademacherPhiInt_S : rademacherPhiInt SL2Z.S = 0 := by
  have : (rademacherPhiInt SL2Z.S : ℚ) = 0 := by rw [rademacherPhiInt_spec, rademacherPhi_S]
  exact_mod_cast this

lemma rademacherPhiInt_T : rademacherPhiInt SL2Z.T = 1 := by
  have : (rademacherPhiInt SL2Z.T : ℚ) = 1 := by rw [rademacherPhiInt_spec, rademacherPhi_T]
  exact_mod_cast this

lemma rademacherPhiInt_T_inv : rademacherPhiInt SL2Z.T_inv = -1 := by
  have : (rademacherPhiInt SL2Z.T_inv : ℚ) = -1 := by rw [rademacherPhiInt_spec, rademacherPhi_T_inv]
  exact_mod_cast this

/-! ## 제3부: 정확한 $\mathrm{SL}_2(\mathbb{Z}) \twoheadrightarrow \mathbb{Z}/12\mathbb{Z}$ 아벨화 지표 $\psi_{12}$와 레벨 스케일링 -/

/-- 보정항 $\mathrm{corr}(M) := 3(1 - \operatorname{sgn}(d))$ ($c = 0$), $3 \operatorname{sgn}(c)$ ($c \ne 0$). -/
def rademacherCorr (M : SL2Z) : ℤ :=
  if M.c = 0 then 3 * (1 - Int.sign M.d) else 3 * Int.sign M.c

/-- Dedekind $\eta^2$-승수 지표 $\psi_{12} : \mathrm{SL}_2(\mathbb{Z}) \to \mathbb{Z}/12\mathbb{Z}$. -/
noncomputable def rademacherPsi12 (M : SL2Z) : ZMod 12 :=
  ((rademacherPhiInt M - rademacherCorr M : ℤ) : ZMod 12)

/-- $\mathrm{SL}_2(\mathbb{Z}/3\mathbb{Z})$ 위의 명시적 닫힌 지표 $\chi_3(a, b, c, d) = a b (1 - c^2) + c (a + d)$. -/
def chi3 (M : SL2Z) : ZMod 3 :=
  (M.a : ZMod 3) * (M.b : ZMod 3) * (1 - (M.c : ZMod 3) ^ 2) +
  (M.c : ZMod 3) * ((M.a : ZMod 3) + (M.d : ZMod 3))

/-- $\mathrm{SL}_2(\mathbb{Z}/4\mathbb{Z})$ 위의 명시적 닫힌 지표 $\chi_4$. -/
def chi4 (M : SL2Z) : ZMod 4 :=
  if M.c % 2 = 0 then
    (M.b : ZMod 4) * (M.d : ZMod 4) + (M.c : ZMod 4) + (M.d : ZMod 4) - 1
  else
    (M.c : ZMod 4) * ((M.a : ZMod 4) + (M.d : ZMod 4) + 1)

private lemma chi3_mul (A B : SL2Z) : chi3 (A * B) = chi3 A + chi3 B := by
  have hA3 : (A.a : ZMod 3) * (A.d : ZMod 3) - (A.b : ZMod 3) * (A.c : ZMod 3) = 1 := by
    simpa using congrArg (Int.cast (R := ZMod 3)) A.det_eq
  have hB3 : (B.a : ZMod 3) * (B.d : ZMod 3) - (B.b : ZMod 3) * (B.c : ZMod 3) = 1 := by
    simpa using congrArg (Int.cast (R := ZMod 3)) B.det_eq
  dsimp only [chi3]
  simp only [SL2Z.mul_a, SL2Z.mul_b, SL2Z.mul_c, SL2Z.mul_d]
  push_cast
  generalize (A.a : ZMod 3) = aa, (A.b : ZMod 3) = ab, (A.c : ZMod 3) = ac, (A.d : ZMod 3) = ad,
    (B.a : ZMod 3) = ba, (B.b : ZMod 3) = bb, (B.c : ZMod 3) = bc, (B.d : ZMod 3) = bd at hA3 hB3 ⊢
  fin_cases aa <;> fin_cases ab <;> fin_cases ac <;> fin_cases ad
  all_goals
    try (exfalso; revert hA3; decide)
  all_goals
    fin_cases ba <;> fin_cases bb <;> fin_cases bc <;> fin_cases bd
    all_goals
      try (exfalso; revert hB3; decide)
    all_goals decide

private lemma zmod4_even_iff (x : ℤ) : x % 2 = 0 ↔ ((x : ZMod 4) = 0 ∨ (x : ZMod 4) = 2) := by
  have h4 : ((x % 4 : ℤ) : ZMod 4) = (x : ZMod 4) := by
    have hdiv := Int.mul_ediv_add_emod x 4
    have h0 : ((4 : ℤ) : ZMod 4) = 0 := by decide
    have hc := congrArg (Int.cast (R := ZMod 4)) hdiv
    simp only [Int.cast_add, Int.cast_mul, h0, zero_mul, zero_add] at hc
    exact hc
  rw [← h4]
  have hm0 : 0 ≤ x % 4 := Int.emod_nonneg x (by norm_num)
  have hm4 : x % 4 < 4 := Int.emod_lt_of_pos x (by norm_num)
  have hmod2 : x % 2 = (x % 4) % 2 := by omega
  rw [hmod2]
  set m : ℤ := x % 4
  have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hcases with hm | hm | hm | hm <;> rw [hm] <;> decide

private lemma chi4_one : chi4 1 = 0 := by
  dsimp only [chi4, SL2Z.one_a, SL2Z.one_b, SL2Z.one_c, SL2Z.one_d]
  decide

private lemma chi4_negOne_mul (B : SL2Z) : chi4 (SL2Z.negOne * B) = chi4 SL2Z.negOne + chi4 B := by
  have hB4 : (B.a : ZMod 4) * (B.d : ZMod 4) - (B.b : ZMod 4) * (B.c : ZMod 4) = 1 := by
    simpa using congrArg (Int.cast (R := ZMod 4)) B.det_eq
  dsimp only [chi4]
  simp only [SL2Z.mul_a, SL2Z.mul_b, SL2Z.mul_c, SL2Z.mul_d, SL2Z.negOne, zmod4_even_iff]
  push_cast
  generalize (B.a : ZMod 4) = ba, (B.b : ZMod 4) = bb, (B.c : ZMod 4) = bc, (B.d : ZMod 4) = bd at hB4 ⊢
  fin_cases ba <;> fin_cases bb <;> fin_cases bc <;> fin_cases bd
  all_goals
    try (exfalso; revert hB4; decide)
  all_goals decide

private lemma chi4_S_mul (B : SL2Z) : chi4 (SL2Z.S * B) = chi4 SL2Z.S + chi4 B := by
  have hB4 : (B.a : ZMod 4) * (B.d : ZMod 4) - (B.b : ZMod 4) * (B.c : ZMod 4) = 1 := by
    simpa using congrArg (Int.cast (R := ZMod 4)) B.det_eq
  dsimp only [chi4]
  simp only [SL2Z.mul_a, SL2Z.mul_b, SL2Z.mul_c, SL2Z.mul_d, SL2Z.S, zmod4_even_iff]
  push_cast
  generalize (B.a : ZMod 4) = ba, (B.b : ZMod 4) = bb, (B.c : ZMod 4) = bc, (B.d : ZMod 4) = bd at hB4 ⊢
  fin_cases ba <;> fin_cases bb <;> fin_cases bc <;> fin_cases bd
  all_goals
    try (exfalso; revert hB4; decide)
  all_goals decide

private lemma chi4_T_mul (B : SL2Z) : chi4 (SL2Z.T * B) = chi4 SL2Z.T + chi4 B := by
  have hB4 : (B.a : ZMod 4) * (B.d : ZMod 4) - (B.b : ZMod 4) * (B.c : ZMod 4) = 1 := by
    simpa using congrArg (Int.cast (R := ZMod 4)) B.det_eq
  dsimp only [chi4]
  simp only [SL2Z.mul_a, SL2Z.mul_b, SL2Z.mul_c, SL2Z.mul_d, SL2Z.T, zmod4_even_iff]
  push_cast
  generalize (B.a : ZMod 4) = ba, (B.b : ZMod 4) = bb, (B.c : ZMod 4) = bc, (B.d : ZMod 4) = bd at hB4 ⊢
  fin_cases ba <;> fin_cases bb <;> fin_cases bc <;> fin_cases bd
  all_goals
    try (exfalso; revert hB4; decide)
  all_goals decide

private lemma chi4_T_inv_mul (B : SL2Z) : chi4 (SL2Z.T_inv * B) = chi4 SL2Z.T_inv + chi4 B := by
  have hB4 : (B.a : ZMod 4) * (B.d : ZMod 4) - (B.b : ZMod 4) * (B.c : ZMod 4) = 1 := by
    simpa using congrArg (Int.cast (R := ZMod 4)) B.det_eq
  dsimp only [chi4]
  simp only [SL2Z.mul_a, SL2Z.mul_b, SL2Z.mul_c, SL2Z.mul_d, SL2Z.T_inv, zmod4_even_iff]
  push_cast
  generalize (B.a : ZMod 4) = ba, (B.b : ZMod 4) = bb, (B.c : ZMod 4) = bc, (B.d : ZMod 4) = bd at hB4 ⊢
  fin_cases ba <;> fin_cases bb <;> fin_cases bc <;> fin_cases bd
  all_goals
    try (exfalso; revert hB4; decide)
  all_goals decide

private lemma chi4_mul (A B : SL2Z) : chi4 (A * B) = chi4 A + chi4 B := by
  revert B
  refine SL2Z.induction_left (P := fun A => ∀ B : SL2Z, chi4 (A * B) = chi4 A + chi4 B) ?_ ?_ ?_ ?_ ?_ A
  · intro B; rw [SL2Z.one_mul, chi4_one, zero_add]
  · intro B; exact chi4_negOne_mul B
  · intro M ih B
    rw [SL2Z.mul_assoc, chi4_S_mul, ih, chi4_S_mul]; ring
  · intro M ih B
    rw [SL2Z.mul_assoc, chi4_T_mul, ih, chi4_T_mul]; ring
  · intro M ih B
    rw [SL2Z.mul_assoc, chi4_T_inv_mul, ih, chi4_T_inv_mul]; ring

/-- **정리 107.3 (`rademacher_psi12_exact_abelianization_and_level_scaling`)**:
1. $\psi_{12} : \mathrm{SL}_2(\mathbb{Z}) \to \mathbb{Z}/12\mathbb{Z}$는 정확한 군 준동형 ($\psi_{12}(T) = 1$, $\psi_{12}(S) = 9$, $\psi_{12}(-I) = 6$)이다!
2. 모든 $M \in \mathrm{SL}_2(\mathbb{Z})$에서 $\psi_{12}(M) \bmod 3 = \chi_3(M)$ 및 $\psi_{12}(M) \bmod 4 = \chi_4(M)$이다!
3. $\gcd(N, 6) = 1$인 모든 $N \ge 1$과 $M \in \Gamma_0(N)$에서
   $$\psi_{12}(M^{(N)}) = (N : \mathbb{Z}/12\mathbb{Z}) \cdot \psi_{12}(M)!$$ -/
theorem rademacher_psi12_exact_abelianization_and_level_scaling :
    (rademacherPsi12 SL2Z.T = 1 ∧ rademacherPsi12 SL2Z.S = 9 ∧ rademacherPsi12 SL2Z.negOne = 6) ∧
    (∀ A B : SL2Z, rademacherPsi12 (A * B) = rademacherPsi12 A + rademacherPsi12 B) ∧
    (∀ M : SL2Z, ((rademacherPhiInt M - rademacherCorr M : ℤ) : ZMod 3) = chi3 M ∧
                 ((rademacherPhiInt M - rademacherCorr M : ℤ) : ZMod 4) = chi4 M) ∧
    (∀ {N : ℕ} (hN : Nat.Coprime N 6) (M : SL2Z) (hM : (N : ℤ) ∣ M.c),
      rademacherPsi12 (SL2Z.conjDiag N M hM) = (N : ZMod 12) * rademacherPsi12 M) := by
  -- Step 1: Prove `((rademacherPhiInt M - rademacherCorr M : ℤ) : ZMod 3) = chi3 M` and `ZMod 4 = chi4 M` by `SL2Z.induction_left`!
  -- Wait: first prove `rademacherPsi12 (A * B) = rademacherPsi12 A + rademacherPsi12 B`!
  -- Actually, proving `rademacherPhiInt M - rademacherCorr M ≡ chi3 M (mod 3)` and `≡ chi4 M (mod 4)` by `SL2Z.induction_left`
  -- IMMEDIATELY implies `rademacherPsi12 (A * B) = rademacherPsi12 A + rademacherPsi12 B` by CRT (`3 ∣ x ∧ 4 ∣ x → 12 ∣ x`)!!
  have hcorr3 : ∀ X : SL2Z, (rademacherCorr X : ZMod 3) = 0 := fun X => by
    unfold rademacherCorr
    have h3 : (3 : ZMod 3) = 0 := by decide
    split_ifs <;> simp [h3]
  have hmod3 : ∀ M : SL2Z, ((rademacherPhiInt M - rademacherCorr M : ℤ) : ZMod 3) = chi3 M := by
    refine SL2Z.induction_left ?_ ?_ ?_ ?_ ?_
    · rw [rademacherPhiInt_one]; simp [rademacherCorr, chi3]
    · rw [rademacherPhiInt_negOne]; simp [rademacherCorr, chi3]; decide
    · intro M ih
      have hS_phi : rademacherPhiInt (SL2Z.S * M) = rademacherPhiInt M - 3 * Int.sign (M.c * M.a) := by
        have h := rademacherPhiInt_mul SL2Z.S M
        rw [rademacherPhiInt_S, zero_add] at h
        have hSc : SL2Z.S.c = 1 := rfl
        have hSMc : (SL2Z.S * M).c = M.a := by simp
        rw [hSc, one_mul, hSMc] at h; exact h
      rw [chi3_mul, ← ih, hS_phi]
      have hS3 : chi3 SL2Z.S = 0 := by simp [chi3]
      rw [hS3, zero_add]
      have h3 : (3 : ZMod 3) = 0 := by decide
      push_cast; rw [hcorr3 (SL2Z.S * M), hcorr3 M, h3]; ring
    · intro M ih
      have hT_phi : rademacherPhiInt (SL2Z.T * M) = rademacherPhiInt M + 1 := by
        have h := rademacherPhiInt_mul SL2Z.T M
        rw [rademacherPhiInt_T] at h
        have hTc : SL2Z.T.c = 0 := rfl
        rw [hTc, zero_mul, zero_mul, Int.sign_zero, mul_zero, sub_zero] at h; linarith
      rw [chi3_mul, ← ih, hT_phi]
      have hT3 : chi3 SL2Z.T = 1 := by simp [chi3]
      rw [hT3]
      push_cast; rw [hcorr3 (SL2Z.T * M), hcorr3 M]; ring
    · intro M ih
      have hTi_phi : rademacherPhiInt (SL2Z.T_inv * M) = rademacherPhiInt M - 1 := by
        have h := rademacherPhiInt_mul SL2Z.T_inv M
        rw [rademacherPhiInt_T_inv] at h
        have hTic : SL2Z.T_inv.c = 0 := rfl
        rw [hTic, zero_mul, zero_mul, Int.sign_zero, mul_zero, sub_zero] at h; linarith
      rw [chi3_mul, ← ih, hTi_phi]
      have hTi3 : chi3 SL2Z.T_inv = -1 := by simp [chi3]
      rw [hTi3]
      push_cast; rw [hcorr3 (SL2Z.T_inv * M), hcorr3 M]; ring
  have hmod4 : ∀ M : SL2Z, ((rademacherPhiInt M - rademacherCorr M : ℤ) : ZMod 4) = chi4 M := by
    refine SL2Z.induction_left ?_ ?_ ?_ ?_ ?_
    · rw [rademacherPhiInt_one]; simp [rademacherCorr, chi4]
    · rw [rademacherPhiInt_negOne]; simp [rademacherCorr, chi4]; decide
    · intro M ih
      have hS_phi : rademacherPhiInt (SL2Z.S * M) = rademacherPhiInt M - 3 * Int.sign (M.c * M.a) := by
        have h := rademacherPhiInt_mul SL2Z.S M
        rw [rademacherPhiInt_S, zero_add] at h
        have hSc : SL2Z.S.c = 1 := rfl
        have hSMc : (SL2Z.S * M).c = M.a := by simp
        rw [hSc, one_mul, hSMc] at h; exact h
      rw [chi4_mul, ← ih, hS_phi]
      have hS4 : chi4 SL2Z.S = 1 := by simp [chi4]
      rw [hS4]
      suffices hdiff : ((-3 * Int.sign (M.c * M.a) - rademacherCorr (SL2Z.S * M) + rademacherCorr M : ℤ) : ZMod 4) = 1 by
        push_cast at hdiff ⊢; linear_combination hdiff
      unfold rademacherCorr
      have hSMc : (SL2Z.S * M).c = M.a := by simp
      have hSMd : (SL2Z.S * M).d = M.b := by simp
      rw [hSMc, hSMd]
      by_cases hc : M.c = 0
      · have had : M.a * M.d = 1 := by have h := M.det_eq; rw [hc, mul_zero, sub_zero] at h; exact h
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp had with ⟨ha1, hd1⟩ | ⟨ha1, hd1⟩
        · rw [hc, ha1, hd1]; simp; decide
        · rw [hc, ha1, hd1]; simp; decide
      · by_cases ha : M.a = 0
        · have hbc : -M.b * M.c = 1 := by have h := M.det_eq; rw [ha, zero_mul] at h; linarith
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hbc with ⟨hb1, hc1⟩ | ⟨hb1, hc1⟩
          · have hb : M.b = -1 := by linarith
            rw [ha, hb, hc1]; simp; decide
          · have hb : M.b = 1 := by linarith
            rw [ha, hb, hc1]; simp; decide
        · rw [if_neg ha, if_neg hc]
          rcases lt_or_gt_of_ne hc with hc_neg | hc_pos <;>
          rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
          · rw [Int.sign_eq_neg_one_of_neg hc_neg, Int.sign_eq_neg_one_of_neg ha_neg,
              Int.sign_eq_one_of_pos (mul_pos_of_neg_of_neg hc_neg ha_neg)]; decide
          · rw [Int.sign_eq_neg_one_of_neg hc_neg, Int.sign_eq_one_of_pos ha_pos,
              Int.sign_eq_neg_one_of_neg (mul_neg_of_neg_of_pos hc_neg ha_pos)]; decide
          · rw [Int.sign_eq_one_of_pos hc_pos, Int.sign_eq_neg_one_of_neg ha_neg,
              Int.sign_eq_neg_one_of_neg (mul_neg_of_pos_of_neg hc_pos ha_neg)]; decide
          · rw [Int.sign_eq_one_of_pos hc_pos, Int.sign_eq_one_of_pos ha_pos,
              Int.sign_eq_one_of_pos (mul_pos hc_pos ha_pos)]; decide
    · intro M ih
      have hT_phi : rademacherPhiInt (SL2Z.T * M) = rademacherPhiInt M + 1 := by
        have h := rademacherPhiInt_mul SL2Z.T M
        rw [rademacherPhiInt_T] at h
        have hTc : SL2Z.T.c = 0 := rfl
        rw [hTc, zero_mul, zero_mul, Int.sign_zero, mul_zero, sub_zero] at h; linarith
      have hcorr_eq : rademacherCorr (SL2Z.T * M) = rademacherCorr M := by
        unfold rademacherCorr
        have h1 : (SL2Z.T * M).c = M.c := by simp
        have h2 : (SL2Z.T * M).d = M.d := by simp
        rw [h1, h2]
      rw [chi4_mul, ← ih, hT_phi, hcorr_eq]
      have hT4 : chi4 SL2Z.T = 1 := by simp [chi4]
      rw [hT4]; push_cast; ring
    · intro M ih
      have hTi_phi : rademacherPhiInt (SL2Z.T_inv * M) = rademacherPhiInt M - 1 := by
        have h := rademacherPhiInt_mul SL2Z.T_inv M
        rw [rademacherPhiInt_T_inv] at h
        have hTic : SL2Z.T_inv.c = 0 := rfl
        rw [hTic, zero_mul, zero_mul, Int.sign_zero, mul_zero, sub_zero] at h; linarith
      have hcorr_eq : rademacherCorr (SL2Z.T_inv * M) = rademacherCorr M := by
        unfold rademacherCorr
        have h1 : (SL2Z.T_inv * M).c = M.c := by simp
        have h2 : (SL2Z.T_inv * M).d = M.d := by simp
        rw [h1, h2]
      rw [chi4_mul, ← ih, hTi_phi, hcorr_eq]
      have hTi4 : chi4 SL2Z.T_inv = -1 := by simp [chi4]
      rw [hTi4]; push_cast; ring
  -- CRT helper: `(x : ZMod 3) = 0 ∧ (x : ZMod 4) = 0 → (x : ZMod 12) = 0`!
  have hcrt : ∀ x : ℤ, (x : ZMod 3) = 0 → (x : ZMod 4) = 0 → (x : ZMod 12) = 0 := by
    intro x h3 h4
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3 h4 ⊢
    have hcop : IsCoprime (3 : ℤ) 4 := ⟨-1, 1, by norm_num⟩
    simpa using hcop.mul_dvd h3 h4
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun M => ⟨hmod3 M, hmod4 M⟩, ?_⟩
  · unfold rademacherPsi12 rademacherCorr; rw [rademacherPhiInt_T]; simp [SL2Z.T]
  · unfold rademacherPsi12 rademacherCorr; rw [rademacherPhiInt_S]; simp [SL2Z.S]; decide
  · unfold rademacherPsi12 rademacherCorr; rw [rademacherPhiInt_negOne]; simp [SL2Z.negOne]; decide
  · intro A B
    unfold rademacherPsi12
    rw [← sub_eq_zero]
    have hdiff : ((rademacherPhiInt (A * B) - rademacherCorr (A * B) : ℤ) : ZMod 12) -
        (((rademacherPhiInt A - rademacherCorr A : ℤ) : ZMod 12) +
         ((rademacherPhiInt B - rademacherCorr B : ℤ) : ZMod 12)) =
        (((rademacherPhiInt (A * B) - rademacherCorr (A * B)) -
          ((rademacherPhiInt A - rademacherCorr A) + (rademacherPhiInt B - rademacherCorr B)) : ℤ) : ZMod 12) := by
      push_cast; ring
    rw [hdiff]
    apply hcrt
    · have h3 := hmod3 (A * B); have h3A := hmod3 A; have h3B := hmod3 B
      push_cast at h3 h3A h3B ⊢
      rw [← sub_eq_zero] at h3 h3A h3B
      have h1 : chi3 (A * B) - (chi3 A + chi3 B) = 0 := by rw [chi3_mul, sub_self]
      linear_combination h3 - h3A - h3B + h1
    · have h4 := hmod4 (A * B); have h4A := hmod4 A; have h4B := hmod4 B
      push_cast at h4 h4A h4B ⊢
      have h1 : chi4 (A * B) - (chi4 A + chi4 B) = 0 := by rw [chi4_mul, sub_self]
      linear_combination h4 - h4A - h4B + h1
  · intro N hN M hM
    unfold rademacherPsi12
    rw [← sub_eq_zero]
    have hdiff : ((rademacherPhiInt (SL2Z.conjDiag N M hM) - rademacherCorr (SL2Z.conjDiag N M hM) : ℤ) : ZMod 12) -
        (N : ZMod 12) * ((rademacherPhiInt M - rademacherCorr M : ℤ) : ZMod 12) =
        (((rademacherPhiInt (SL2Z.conjDiag N M hM) - rademacherCorr (SL2Z.conjDiag N M hM)) -
          (N : ℤ) * (rademacherPhiInt M - rademacherCorr M) : ℤ) : ZMod 12) := by
      push_cast; ring
    rw [hdiff]
    have hN3 : (N : ZMod 3) = 1 ∨ (N : ZMod 3) = 2 := by
      have hnd3 : ¬ 3 ∣ N := fun h => by
        have := Nat.dvd_gcd h (by decide : 3 ∣ 6); rw [hN.gcd_eq_one] at this; omega
      have hm := Nat.mod_lt N (by norm_num : 0 < 3)
      have hne0 : N % 3 ≠ 0 := fun h => hnd3 (Nat.dvd_of_mod_eq_zero h)
      have heq : (N : ZMod 3) = ((N % 3 : ℕ) : ZMod 3) := by
        have hdiv := Nat.div_add_mod N 3
        have h30 : ((3 : ℕ) : ZMod 3) = 0 := by decide
        have hc := congrArg (Nat.cast (R := ZMod 3)) hdiv
        simp only [Nat.cast_add, Nat.cast_mul, h30, zero_mul, zero_add] at hc
        exact hc.symm
      rw [heq]
      have hcases : N % 3 = 1 ∨ N % 3 = 2 := by omega
      rcases hcases with h | h <;> rw [h] <;> decide
    have hN4 : (N : ZMod 4) = 1 ∨ (N : ZMod 4) = 3 := by
      have hnd2 : ¬ 2 ∣ N := fun h => by
        have := Nat.dvd_gcd h (by decide : 2 ∣ 6); rw [hN.gcd_eq_one] at this; omega
      have hm := Nat.mod_lt N (by norm_num : 0 < 4)
      have hodd : N % 2 = 1 := by omega
      have heq : (N : ZMod 4) = ((N % 4 : ℕ) : ZMod 4) := by
        have hdiv := Nat.div_add_mod N 4
        have h40 : ((4 : ℕ) : ZMod 4) = 0 := by decide
        have hc := congrArg (Nat.cast (R := ZMod 4)) hdiv
        simp only [Nat.cast_add, Nat.cast_mul, h40, zero_mul, zero_add] at hc
        exact hc.symm
      rw [heq]
      have hcases : N % 4 = 1 ∨ N % 4 = 3 := by omega
      rcases hcases with h | h <;> rw [h] <;> decide
    have hcmul : (N : ℤ) * (M.c / (N : ℤ)) = M.c := Int.mul_ediv_cancel' hM
    apply hcrt
    · have h3c := hmod3 (SL2Z.conjDiag N M hM); have h3m := hmod3 M
      push_cast at h3c h3m ⊢
      rw [show (rademacherPhiInt (SL2Z.conjDiag N M hM) : ZMod 3) - (rademacherCorr (SL2Z.conjDiag N M hM) : ZMod 3) -
          (N : ZMod 3) * ((rademacherPhiInt M : ZMod 3) - (rademacherCorr M : ZMod 3)) =
          chi3 (SL2Z.conjDiag N M hM) - (N : ZMod 3) * chi3 M by rw [h3c, h3m]]
      dsimp only [chi3, SL2Z.conjDiag]
      have hMc3 : (M.c : ZMod 3) = (N : ZMod 3) * ((M.c / (N : ℤ) : ℤ) : ZMod 3) := by
        simpa using congrArg (Int.cast (R := ZMod 3)) hcmul.symm
      rw [hMc3]; push_cast
      rcases hN3 with h1 | h1 <;> rw [h1]
      · ring
      · have h6 : (6 : ZMod 3) = 0 := by decide
        have h3 : (3 : ZMod 3) = 0 := by decide
        ring_nf; simp [h3, h6]
    · have h4c := hmod4 (SL2Z.conjDiag N M hM); have h4m := hmod4 M
      push_cast at h4c h4m ⊢
      rw [show (rademacherPhiInt (SL2Z.conjDiag N M hM) : ZMod 4) - (rademacherCorr (SL2Z.conjDiag N M hM) : ZMod 4) -
          (N : ZMod 4) * ((rademacherPhiInt M : ZMod 4) - (rademacherCorr M : ZMod 4)) =
          chi4 (SL2Z.conjDiag N M hM) - (N : ZMod 4) * chi4 M by rw [h4c, h4m]]
      dsimp only [chi4, SL2Z.conjDiag]
      have hNodd : N % 2 = 1 := by
        have hnd2 : ¬ 2 ∣ N := fun h => by
          have := Nat.dvd_gcd h (by decide : 2 ∣ 6); rw [hN.gcd_eq_one] at this; omega
        omega
      have heven_eq : (M.c / (N : ℤ)) % 2 = 0 ↔ M.c % 2 = 0 := by
        have hNZ2 : (N : ℤ) % 2 = 1 := by exact_mod_cast hNodd
        conv_rhs => rw [← hcmul, Int.mul_emod, hNZ2, one_mul, Int.emod_emod]
      have hMc4 : (M.c : ZMod 4) = (N : ZMod 4) * ((M.c / (N : ℤ) : ℤ) : ZMod 4) := by
        simpa using congrArg (Int.cast (R := ZMod 4)) hcmul.symm
      by_cases hev : M.c % 2 = 0
      · rw [if_pos (heven_eq.mpr hev), if_pos hev, hMc4]; push_cast
        have hce4 : ((M.c / (N : ℤ) : ℤ) : ZMod 4) = 0 ∨ ((M.c / (N : ℤ) : ℤ) : ZMod 4) = 2 :=
          (zmod4_even_iff (M.c / (N : ℤ))).mp (heven_eq.mpr hev)
        have hd4_odd : (M.d : ZMod 4) = 1 ∨ (M.d : ZMod 4) = 3 := by
          have hd_odd : M.d % 2 ≠ 0 := by
            intro hd0
            have hdet := M.det_eq
            have h2a : (2 : ℤ) ∣ M.a * M.d := dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hd0) M.a
            have h2b : (2 : ℤ) ∣ M.b * M.c := dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hev) M.b
            have h21 : (2 : ℤ) ∣ 1 := by rw [← hdet]; exact dvd_sub h2a h2b
            omega
          have h4 : ((M.d % 4 : ℤ) : ZMod 4) = (M.d : ZMod 4) := by
            have hdiv := Int.mul_ediv_add_emod M.d 4
            have h0 : ((4 : ℤ) : ZMod 4) = 0 := by decide
            have hc := congrArg (Int.cast (R := ZMod 4)) hdiv
            simp only [Int.cast_add, Int.cast_mul, h0, zero_mul, zero_add] at hc
            exact hc
          rw [← h4]
          set m := M.d % 4
          have hm0 : 0 ≤ m := Int.emod_nonneg _ (by norm_num)
          have hm4 : m < 4 := Int.emod_lt_of_pos _ (by norm_num)
          have hm2 : m % 2 ≠ 0 := by omega
          have hcases : m = 1 ∨ m = 3 := by omega
          rcases hcases with h | h <;> rw [h] <;> decide
        rcases hN4 with h1 | h1 <;> rw [h1]
        · ring
        · rcases hce4 with hcc | hcc <;> rcases hd4_odd with hdd | hdd <;>
            (rw [hcc, hdd]; ring_nf; try decide)
      · rw [if_neg (fun h => hev (heven_eq.mp h)), if_neg hev, hMc4]; push_cast
        rcases hN4 with h1 | h1 <;> rw [h1]
        · ring
        · have h9 : (3 : ZMod 4) * (3 : ZMod 4) = 1 := by decide
          calc ((M.c / (N : ℤ) : ℤ) : ZMod 4) * ((M.a : ZMod 4) + (M.d : ZMod 4) + 1) -
                3 * (3 * ((M.c / (N : ℤ) : ℤ) : ZMod 4) * ((M.a : ZMod 4) + (M.d : ZMod 4) + 1))
              = (1 - 3 * 3) * (((M.c / (N : ℤ) : ℤ) : ZMod 4) * ((M.a : ZMod 4) + (M.d : ZMod 4) + 1)) := by ring
            _ = 0 := by rw [h9, sub_self, zero_mul]

/-! ## 제4부: 1977 Mazur–Dedekind–Rademacher $\Gamma_0(N)$ 준동형 및 모든 소수 $p \ge 11,\ p \ne 13$ 비자명성 -/

/-- 1977 Mazur–Dedekind–Rademacher $\Gamma_0(N)$ 준동형:
    $D_N(\gamma) := \Phi_{\mathbb{Z}}(\gamma) - \Phi_{\mathbb{Z}}(\gamma^{(N)}) \in \mathbb{Z}$. -/
noncomputable def dedekindMazurHom (N : ℕ) (M : SL2Z) (hN : (N : ℤ) ∣ M.c) : ℤ :=
  rademacherPhiInt M - rademacherPhiInt (SL2Z.conjDiag N M hN)

/-- **정리 107.4 (`dedekind_mazur_gamma0_exact_homomorphism_and_cusp_vanishing`)**:
모든 $N \ge 1$에 대해 $D_N : \Gamma_0(N) \to \mathbb{Z}$는:
1. **정확한 군 준동형**: $D_N(A B) = D_N(A) + D_N(B)$, $D_N(I) = D_N(-I) = 0$, $D_N(A^{-1}) = -D_N(A)$!
2. **모든 유한 위수 타원 원소에서 소멸**: $A^m = \pm I$ ($m \ge 1$)이면 $D_N(A) = 0$!
3. **두 첨점 생성원에서의 정확한 값**: $D_N(T) = -(N - 1)$ 및 $D_N(U_N) = -(N - 1)$ (따라서 $D_N \bmod (N - 1)$은 두 첨점 $\infty, 0$ 및 모든 켤레 포물 원소에서 소멸한다)!
4. **정확한 $\gcd(N - 1, 12)$-가분성**: $\gcd(N, 6) = 1$이면 모든 $M \in \Gamma_0(N)$에 대해
   $(\gcd(N - 1, 12) : \mathbb{Z}) \mid D_N(M)$! -/
theorem dedekind_mazur_gamma0_exact_homomorphism_and_cusp_vanishing :
    (∀ {N : ℕ} (hN : 1 ≤ N) {A B : SL2Z} (hA : (N : ℤ) ∣ A.c) (hB : (N : ℤ) ∣ B.c),
      dedekindMazurHom N (A * B) (by
        simp only [SL2Z.mul_c]
        exact dvd_add (dvd_mul_of_dvd_left hA B.a) (dvd_mul_of_dvd_right hB A.d)) =
      dedekindMazurHom N A hA + dedekindMazurHom N B hB) ∧
    (∀ {N : ℕ} (hN : 1 ≤ N),
      dedekindMazurHom N 1 (by simp) = 0 ∧
      dedekindMazurHom N SL2Z.negOne (by simp) = 0 ∧
      dedekindMazurHom N SL2Z.T (by simp) = -((N : ℤ) - 1) ∧
      dedekindMazurHom N (SL2Z.U N) (by simp [SL2Z.U]) = -((N : ℤ) - 1)) ∧
    (∀ {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {A : SL2Z} (hA : (N : ℤ) ∣ A.c),
      (A.npow m = 1 ∨ A.npow m = SL2Z.negOne) → dedekindMazurHom N A hA = 0) ∧
    (∀ {N : ℕ} (hN : 1 ≤ N) (hcop6 : Nat.Coprime N 6) {M : SL2Z} (hM : (N : ℤ) ∣ M.c),
      ((Nat.gcd (N - 1) 12 : ℕ) : ℤ) ∣ dedekindMazurHom N M hM) := by
  have hmul : ∀ {N : ℕ} (hN : 1 ≤ N) {A B : SL2Z} (hA : (N : ℤ) ∣ A.c) (hB : (N : ℤ) ∣ B.c),
      dedekindMazurHom N (A * B) (by
        simp only [SL2Z.mul_c]
        exact dvd_add (dvd_mul_of_dvd_left hA B.a) (dvd_mul_of_dvd_right hB A.d)) =
      dedekindMazurHom N A hA + dedekindMazurHom N B hB := by
    intro N hN A B hA hB
    have hAB : (N : ℤ) ∣ (A * B).c := by
      simp only [SL2Z.mul_c]
      exact dvd_add (dvd_mul_of_dvd_left hA B.a) (dvd_mul_of_dvd_right hB A.d)
    unfold dedekindMazurHom
    rw [SL2Z.conjDiag_mul (by omega : 0 < N) hA hB, rademacherPhiInt_mul A B,
      rademacherPhiInt_mul (SL2Z.conjDiag N A hA) (SL2Z.conjDiag N B hB)]
    -- Crucial cancellation: `sign(A.c * B.c * (A*B).c) = sign((A.c/N) * (B.c/N) * ((A*B).c/N))`!
    have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast (by omega : 0 < N)
    have hAm := Int.mul_ediv_cancel' hA
    have hBm := Int.mul_ediv_cancel' hB
    have hABm := Int.mul_ediv_cancel' hAB
    have hc_prod : A.c * B.c * (A * B).c =
        (N : ℤ) ^ 3 * ((SL2Z.conjDiag N A hA).c * (SL2Z.conjDiag N B hB).c *
          (SL2Z.conjDiag N A hA * SL2Z.conjDiag N B hB).c) := by
      have hconj_c : (SL2Z.conjDiag N A hA * SL2Z.conjDiag N B hB).c = (A * B).c / (N : ℤ) := by
        rw [← SL2Z.conjDiag_mul (by omega : 0 < N) hA hB]; rfl
      rw [hconj_c]
      dsimp only [SL2Z.conjDiag]
      calc A.c * B.c * (A * B).c
          = ((N : ℤ) * (A.c / (N : ℤ))) * ((N : ℤ) * (B.c / (N : ℤ))) * ((N : ℤ) * ((A * B).c / (N : ℤ))) := by
            rw [hAm, hBm, hABm]
        _ = (N : ℤ) ^ 3 * (A.c / (N : ℤ) * (B.c / (N : ℤ)) * ((A * B).c / (N : ℤ))) := by ring
    rw [hc_prod, Int.sign_mul, Int.sign_eq_one_of_pos (pow_pos hNpos 3), one_mul]
    ring
  have h1_val : ∀ {N : ℕ} (_ : 1 ≤ N), dedekindMazurHom N 1 (by simp) = 0 := by
    intro N _
    unfold dedekindMazurHom
    have hconj : SL2Z.conjDiag N 1 (by simp) = 1 := by
      ext <;> simp [SL2Z.conjDiag]
    rw [hconj, sub_self]
  have hn1_val : ∀ {N : ℕ} (_ : 1 ≤ N), dedekindMazurHom N SL2Z.negOne (by simp) = 0 := by
    intro N _
    unfold dedekindMazurHom
    have hconj : SL2Z.conjDiag N SL2Z.negOne (by simp) = SL2Z.negOne := by
      ext <;> simp [SL2Z.conjDiag]
    rw [hconj, sub_self]
  have hT_val : ∀ {N : ℕ} (_ : 1 ≤ N), dedekindMazurHom N SL2Z.T (by simp) = -((N : ℤ) - 1) := by
    intro N _
    unfold dedekindMazurHom
    have hQ : ((rademacherPhiInt SL2Z.T - rademacherPhiInt (SL2Z.conjDiag N SL2Z.T (by simp)) : ℤ) : ℚ) =
        ((-((N : ℤ) - 1) : ℤ) : ℚ) := by
      push_cast
      rw [rademacherPhiInt_spec, rademacherPhiInt_spec, rademacherPhi_T]
      unfold rademacherPhi SL2Z.conjDiag
      simp
    exact_mod_cast hQ
  have hU_val : ∀ {N : ℕ} (hN : 1 ≤ N), dedekindMazurHom N (SL2Z.U N) (by simp [SL2Z.U]) = -((N : ℤ) - 1) := by
    intro N hN
    unfold dedekindMazurHom
    have hNZ : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hQ : ((rademacherPhiInt (SL2Z.U N) - rademacherPhiInt (SL2Z.conjDiag N (SL2Z.U N) (by simp [SL2Z.U])) : ℤ) : ℚ) =
        ((-((N : ℤ) - 1) : ℤ) : ℚ) := by
      push_cast
      rw [rademacherPhiInt_spec, rademacherPhiInt_spec]
      unfold rademacherPhi SL2Z.conjDiag SL2Z.U
      simp only [hNZ, ite_false, mul_zero, Int.ediv_self hNZ, one_ne_zero, Int.sign_one,
        Int.sign_eq_one_of_pos (by exact_mod_cast (by omega : 0 < N) : (0 : ℤ) < (N : ℤ)),
        Int.natAbs_natCast, Int.natAbs_one, dedekindSum_k_eq_one, mul_zero, sub_zero]
      have hs1 := dedekindSum_one N hN
      have hs1_div : 12 * dedekindSum 1 N = ((N : ℚ) - 1) * ((N : ℚ) - 2) / (N : ℚ) := by
        rw [eq_div_iff hNQ]; linarith
      push_cast
      rw [mul_one, hs1_div]
      field_simp [hNQ]; ring
    exact_mod_cast hQ
  refine ⟨hmul, fun hN => ⟨h1_val hN, hn1_val hN, hT_val hN, hU_val hN⟩, ?_, ?_⟩
  · -- Finite-order elliptic elements map to `0`!
    intro N m hN hm A hA hpow
    have hpow_dvd : ∀ k : ℕ, (N : ℤ) ∣ (A.npow k).c := by
      intro k
      induction k with
      | zero => simp [SL2Z.npow]
      | succ k ih =>
        dsimp only [SL2Z.npow]
        simp only [SL2Z.mul_c]
        exact dvd_add (dvd_mul_of_dvd_left hA _) (dvd_mul_of_dvd_right ih _)
    have hpow_val : ∀ k : ℕ, dedekindMazurHom N (A.npow k) (hpow_dvd k) = (k : ℤ) * dedekindMazurHom N A hA := by
      intro k
      induction k with
      | zero => simp [SL2Z.npow, h1_val hN]
      | succ k ih =>
        have hstep := hmul hN hA (hpow_dvd k)
        change dedekindMazurHom N (A * A.npow k) (hpow_dvd (k + 1)) = _
        rw [hstep, ih]; push_cast; ring
    have h0 : (m : ℤ) * dedekindMazurHom N A hA = 0 := by
      have hcongr : ∀ {X Y : SL2Z} (hX : (N : ℤ) ∣ X.c) (hY : (N : ℤ) ∣ Y.c),
          X = Y → dedekindMazurHom N X hX = dedekindMazurHom N Y hY := by
        intro X Y hX hY hXY; subst hXY; rfl
      rw [← hpow_val m]
      rcases hpow with h1 | hn1
      · rw [hcongr (hpow_dvd m) (by simp) h1]; exact h1_val hN
      · rw [hcongr (hpow_dvd m) (by simp) hn1]; exact hn1_val hN
    exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast (by omega : m ≠ 0))
  · -- Exact `gcd(N - 1, 12)` divisibility from `rademacher_psi12_exact_abelianization_and_level_scaling`!
    intro N hN hcop6 M hM
    have hscale := rademacher_psi12_exact_abelianization_and_level_scaling.2.2.2 hcop6 M hM
    have hcorr_eq : rademacherCorr (SL2Z.conjDiag N M hM) = rademacherCorr M := by
      unfold rademacherCorr SL2Z.conjDiag
      have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast (by omega : 0 < N)
      have hcm := Int.mul_ediv_cancel' hM
      have hiff : M.c / (N : ℤ) = 0 ↔ M.c = 0 := by
        constructor
        · intro h; rw [← hcm, h, mul_zero]
        · intro h; rw [h, Int.zero_ediv]
      by_cases hc : M.c = 0
      · rw [if_pos (hiff.mpr hc), if_pos hc]
      · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
        have hsign : Int.sign M.c = Int.sign (M.c / (N : ℤ)) := by
          conv_lhs => rw [← hcm]
          rw [Int.sign_mul, Int.sign_eq_one_of_pos hNpos, one_mul]
        rw [hsign]
    have hmod12 : ((dedekindMazurHom N M hM : ℤ) : ZMod 12) =
        -((N - 1 : ℕ) : ZMod 12) * rademacherPsi12 M := by
      unfold dedekindMazurHom rademacherPsi12 at hscale ⊢
      have hsub : ((rademacherPhiInt M - rademacherPhiInt (SL2Z.conjDiag N M hM) : ℤ) : ZMod 12) =
          ((rademacherPhiInt M - rademacherCorr M : ℤ) : ZMod 12) -
          ((rademacherPhiInt (SL2Z.conjDiag N M hM) - rademacherCorr (SL2Z.conjDiag N M hM) : ℤ) : ZMod 12) := by
        rw [hcorr_eq]; push_cast; ring
      rw [hsub, hscale, Nat.cast_sub hN, Nat.cast_one]
      ring
    -- From `D_N(M) ≡ -(N - 1) * k (mod 12)`, `gcd(N - 1, 12) ∣ D_N(M)`!
    set g : ℕ := Nat.gcd (N - 1) 12
    have hg1 : (g : ℤ) ∣ ((N - 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left (N - 1) 12)
    have hg2 : (g : ℤ) ∣ (12 : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right (N - 1) 12)
    set kZ : ℤ := rademacherPhiInt M - rademacherCorr M
    have hdvd12 : (12 : ℤ) ∣ dedekindMazurHom N M hM + ((N - 1 : ℕ) : ℤ) * kZ := by
      change ((12 : ℕ) : ℤ) ∣ _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hmod12]
      unfold rademacherPsi12
      dsimp only [kZ]; ring
    have hdvd_sum : (g : ℤ) ∣ dedekindMazurHom N M hM + ((N - 1 : ℕ) : ℤ) * kZ := dvd_trans hg2 hdvd12
    have hdvd_term : (g : ℤ) ∣ ((N - 1 : ℕ) : ℤ) * kZ := dvd_mul_of_dvd_left hg1 kZ
    have hfinal := dvd_sub hdvd_sum hdvd_term
    simpa using hfinal

/-- $c = 1$ 행렬 $M_d = \begin{pmatrix} a & b \\ p & d \end{pmatrix} \in \Gamma_0(p)$에서의 정확한 $D_p$ 닫힌 공식! -/
private lemma dedekindMazurHom_c1_formula {p d a b : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (ha : 1 ≤ a)
    (hdet : a * d = p * b + 1) :
    let M : SL2Z := ⟨(a : ℤ), (b : ℤ), (p : ℤ), (d : ℤ), by
      have hZ : (a : ℤ) * (d : ℤ) = (p : ℤ) * (b : ℤ) + 1 := by exact_mod_cast hdet
      linarith⟩
    (dedekindMazurHom p M (dvd_refl (p : ℤ)) : ℚ) =
      12 * dedekindSum (p : ℤ) d - (((b + 1 : ℕ) : ℚ) * (p : ℚ) - (b : ℚ) + 1) / (d : ℚ) - (d : ℚ) + 3 := by
  intro M
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hcop : Nat.Coprime d p := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg : Nat.gcd d p ∣ 1 := by
      have h1 : Nat.gcd d p ∣ a * d := dvd_mul_of_dvd_right (Nat.gcd_dvd_left d p) a
      have h2 : Nat.gcd d p ∣ p * b := dvd_mul_of_dvd_left (Nat.gcd_dvd_right d p) b
      rw [hdet] at h1
      exact (Nat.dvd_add_right h2).mp h1
    exact Nat.eq_one_of_dvd_one hg
  have hrec := dedekind_reciprocity_exact_integer hd (by omega : 1 ≤ p) hcop
  unfold dedekindMazurHom
  push_cast
  rw [rademacherPhiInt_spec, rademacherPhiInt_spec]
  unfold rademacherPhi SL2Z.conjDiag
  dsimp only [M]
  simp only [hpZ, ite_false, Int.ediv_self hpZ, one_ne_zero, Int.sign_one,
    Int.sign_eq_one_of_pos (by exact_mod_cast (by omega : 0 < p) : (0 : ℤ) < (p : ℤ)),
    Int.natAbs_natCast, Int.natAbs_one, dedekindSum_k_eq_one, mul_zero, sub_zero, one_mul]
  have hdetQ : (a : ℚ) * (d : ℚ) = (p : ℚ) * (b : ℚ) + 1 := by exact_mod_cast hdet
  push_cast
  field_simp [hpQ, hdQ]
  linear_combination -hrec - ((p : ℚ) - 1) * hdetQ

/-- 깨끗한 3차 LCM 나누기 보조정리 (양쪽 홀짝 모두 직접 처리!):
    $m \ge 3$이고 $m, m-1, m-2$가 모두 $n$을 나누면 $(m(m-1)(m-2)/2) \mid n$! -/
private lemma triple_consec_half_dvd {m n : ℕ} (hm : 3 ≤ m)
    (h0 : m ∣ n) (h1 : (m - 1) ∣ n) (h2 : (m - 2) ∣ n) :
    (m * (m - 1) * (m - 2)) / 2 ∣ n := by
  have hcop01 : Nat.Coprime m (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    rw [this]; exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hcop12 : Nat.Coprime (m - 1) (m - 2) := by
    have : m - 1 = (m - 2) + 1 := by omega
    rw [this]; exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- `m = 2*k`: `m - 2 = 2*(k - 1)`!
    -- Pairwise coprime factors: `2`, `k`, `k - 1`, `2*k - 1` — wait: `gcd(2, k)` could be 2!
    -- Instead: `m` and `m - 2` have `lcm(m, m - 2) = m * (m - 2) / gcd(m, m - 2) = 2 * k * (k - 1)`!
    -- Since `k` and `k - 1` are coprime, `gcd(2 * k, 2 * (k - 1)) = 2`, so `lcm(m, m - 2) = 2 * k * (k - 1)`!
    have hgcd2 : Nat.gcd m (m - 2) = 2 := by
      have hm_eq : m = 2 * k := by omega
      have hm2_eq : m - 2 = 2 * (k - 1) := by omega
      rw [hm2_eq, hm_eq, Nat.gcd_mul_left]
      have hkk : Nat.Coprime k (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        rw [this]; exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
      rw [hkk.gcd_eq_one, mul_one]
    have hlcm_eq : Nat.lcm m (m - 2) = m * (m - 2) / 2 := by
      rw [Nat.lcm, hgcd2]
    have hlcm_dvd : m * (m - 2) / 2 ∣ n := by
      rw [← hlcm_eq]; exact Nat.lcm_dvd h0 h2
    have hcop_lcm : Nat.Coprime (m * (m - 2) / 2) (m - 1) := by
      have hd : m * (m - 2) / 2 ∣ m * (m - 2) := by
        have hm_eq : m = 2 * k := by omega
        refine ⟨2, ?_⟩
        rw [hm_eq]
        have : 2 * k * (2 * k - 2) = 2 * (k * (2 * k - 2)) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by norm_num)]; ring
      exact Nat.Coprime.coprime_dvd_left hd (hcop01.mul_left hcop12.symm)
    have hmul_dvd := hcop_lcm.mul_dvd_of_dvd_of_dvd hlcm_dvd h1
    have heq_prod : (m * (m - 2) / 2) * (m - 1) = (m * (m - 1) * (m - 2)) / 2 := by
      have hm_eq : m = 2 * k := by omega
      rw [hm_eq]
      have hL : 2 * k * (2 * k - 2) = 2 * (k * (2 * k - 2)) := by ring
      have hR : 2 * k * (2 * k - 1) * (2 * k - 2) = 2 * (k * (2 * k - 1) * (2 * k - 2)) := by ring
      rw [hL, hR, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
      ring
    rwa [heq_prod] at hmul_dvd
  · -- `m = 2*k + 1` (odd): `m` and `m - 2` are coprime, so `m * (m - 1) * (m - 2) ∣ n`, hence half also divides `n`!
    have hcop02 : Nat.Coprime m (m - 2) := by
      have : m = (m - 2) + 2 := by omega
      conv_lhs => rw [this]
      rw [Nat.coprime_self_add_left]
      have hodd : (m - 2) % 2 = 1 := by omega
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd : Nat.gcd 2 (m - 2) ∣ 2 := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd 2 (m - 2) ∣ m - 2 := Nat.gcd_dvd_right _ _
      have hle : Nat.gcd 2 (m - 2) ≤ 2 := Nat.le_of_dvd (by norm_num) hd
      have hpos : 0 < Nat.gcd 2 (m - 2) := Nat.gcd_pos_of_pos_left _ (by norm_num)
      have hne2 : Nat.gcd 2 (m - 2) ≠ 2 := fun h => by rw [h] at hd2; omega
      omega
    have hprod_dvd : m * (m - 1) * (m - 2) ∣ n :=
      (hcop02.mul_left hcop12).mul_dvd_of_dvd_of_dvd (hcop01.mul_dvd_of_dvd_of_dvd h0 h1) h2
    have hhalf : (m * (m - 1) * (m - 2)) / 2 ∣ m * (m - 1) * (m - 2) := by
      refine ⟨2, ?_⟩
      have hm1_eq : m - 1 = 2 * k := by omega
      rw [hm1_eq]
      have hR : m * (2 * k) * (m - 2) = 2 * (m * k * (m - 2)) := by ring
      rw [hR, Nat.mul_div_cancel_left _ (by norm_num)]; ring
    exact dvd_trans hhalf hprod_dvd

/-- 모든 $p \ge 128$에 대해 $2 \le d < p$, $d \nmid (p - 1)$, $2 d^2 < p + 2 d$인 $d$의 무조건 존재! -/
private lemma exists_small_nondivisor_ge128 {p : ℕ} (hp128 : 128 ≤ p) :
    ∃ d : ℕ, 2 ≤ d ∧ d < p ∧ ¬ d ∣ (p - 1) ∧ 2 * d * d < p + 2 * d := by
  set m : ℕ := Nat.sqrt (p / 2)
  have hm8 : 8 ≤ m := Nat.le_sqrt.mpr (by omega : 8 * 8 ≤ p / 2)
  have hsq_le : m * m ≤ p / 2 := Nat.sqrt_le (p / 2)
  have hsq_lt : p / 2 < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (p / 2)
  have hex : ∃ d ∈ Finset.Icc 2 m, ¬ d ∣ (p - 1) := by
    by_contra hall
    push_neg at hall
    have h0 := hall m (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have h1 := hall (m - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h2 := hall (m - 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hdvd := triple_consec_half_dvd (by omega : 3 ≤ m) h0 h1 h2
    have hle : (m * (m - 1) * (m - 2)) / 2 ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
    -- Cubic bound: `m * (m - 1) * (m - 2) ≥ 4 * (m + 1)^2 + 2` for all `m ≥ 8`!
    have hcubic : 4 * ((m + 1) * (m + 1)) + 2 ≤ m * (m - 1) * (m - 2) := by
      set u : ℕ := m - 8
      have hm_eq : m = u + 8 := by omega
      rw [hm_eq]
      have h1 : u + 8 - 1 = u + 7 := by omega
      have h2 : u + 8 - 2 = u + 6 := by omega
      rw [h1, h2]
      have hL : 4 * ((u + 8 + 1) * (u + 8 + 1)) + 2 = 4 * (u * u) + 72 * u + 326 := by ring
      have hR : (u + 8) * (u + 7) * (u + 6) = u * u * u + 21 * (u * u) + 146 * u + 336 := by ring
      omega
    have hdiv_ge : 2 * ((m + 1) * (m + 1)) + 1 ≤ (m * (m - 1) * (m - 2)) / 2 := by omega
    have hp_lt : p ≤ 2 * ((m + 1) * (m + 1)) - 1 := by omega
    omega
  rcases hex with ⟨d, hd_mem, hnd⟩
  have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd_mem).1
  have hdm : d ≤ m := (Finset.mem_Icc.mp hd_mem).2
  have hdd_le : d * d ≤ p / 2 := le_trans (Nat.mul_le_mul hdm hdm) hsq_le
  have h2dd : 2 * (d * d) ≤ p := by omega
  exact ⟨d, hd2, by nlinarith, hnd, by linarith⟩

/-- 소수 $p \ge 5$에서 $2 \le d < p$, $d \nmid (p - 1)$, $2 d^2 < p + 2 d$이면
    $M_d = \begin{pmatrix} a & b \\ p & d \end{pmatrix} \in \Gamma_0(p)$가 $-(p - 1) < D_p(M_d) < 0$을 만족! -/
private lemma dedekindMazurHom_strict_between_of_small_nondivisor {p d : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hd2 : 2 ≤ d) (hdp : d < p)
    (hnd : ¬ d ∣ (p - 1)) (hquad : 2 * d * d < p + 2 * d) :
    ∃ (M : SL2Z) (hM : (p : ℤ) ∣ M.c),
      -((p - 1 : ℕ) : ℤ) < dedekindMazurHom p M hM ∧ dedekindMazurHom p M hM < 0 := by
  have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr fun h => by
    have := Nat.le_of_dvd (by omega) h; omega).symm
  -- Find `a ∈ {1, ..., p - 1}` and `b ∈ {1, ..., d - 2}` with `a * d = p * b + 1`!
  set a : ℕ := ((Nat.gcdA d p % (p : ℤ) + (p : ℤ)) % (p : ℤ)).toNat
  have ha_lt : a < p := by
    have hnn : 0 ≤ (Nat.gcdA d p % (p : ℤ) + (p : ℤ)) % (p : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast (by omega : p ≠ 0))
    have hlt : (Nat.gcdA d p % (p : ℤ) + (p : ℤ)) % (p : ℤ) < (p : ℤ) :=
      Int.emod_lt_of_pos _ (by exact_mod_cast (by omega : 0 < p))
    omega
  have had_mod : (a * d) % p = 1 := by
    have hbez : (d : ℤ) * Nat.gcdA d p + (p : ℤ) * Nat.gcdB d p = 1 := by
      have := Nat.gcd_eq_gcd_ab d p; rw [hcop.gcd_eq_one, Nat.cast_one] at this; linarith
    have hnn : 0 ≤ (Nat.gcdA d p % (p : ℤ) + (p : ℤ)) % (p : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast (by omega : p ≠ 0))
    have hca : (a : ℤ) = (Nat.gcdA d p % (p : ℤ) + (p : ℤ)) % (p : ℤ) := Int.toNat_of_nonneg hnn
    have hcong : ((a : ℤ) * (d : ℤ)) % (p : ℤ) = 1 % (p : ℤ) := by
      rw [mul_comm, hca, Int.mul_emod, Int.emod_emod, Int.add_emod, Int.emod_self, add_zero,
        Int.emod_emod, Int.emod_emod, ← Int.mul_emod]
      have h1 : (d : ℤ) * Nat.gcdA d p = 1 + (-Nat.gcdB d p) * (p : ℤ) := by linarith
      rw [h1, Int.add_mul_emod_self_right]
    have hnat : (a * d) % p = 1 % p := by exact_mod_cast hcong
    rwa [Nat.mod_eq_of_lt (by omega : 1 < p)] at hnat
  have ha1 : 1 ≤ a := by
    by_contra h0; have : a = 0 := by omega
    rw [this, zero_mul, Nat.zero_mod] at had_mod; omega
  set b : ℕ := (a * d) / p
  have hdet : a * d = p * b + 1 := by
    have := Nat.div_add_mod (a * d) p; rw [had_mod] at this; dsimp only [b]; omega
  have hb1 : 1 ≤ b := by
    by_contra h0
    have hb0 : b = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    rw [hb0, mul_zero, zero_add] at hdet
    have hd1 : d ∣ 1 := ⟨a, by linarith⟩
    have := Nat.le_of_dvd Nat.one_pos hd1
    omega
  have hb_le : b ≤ d - 2 := by
    have hlt : b < d := by nlinarith
    have hne : b ≠ d - 1 := by
      intro hbeq
      rw [hbeq] at hdet
      have hpd : p * d = p * (d - 1) + p := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, mul_add, mul_one]
      have hdvd : d ∣ (p - 1) := by
        refine ⟨p - a, ?_⟩
        have hsub : (p - a) * d = p * d - a * d := Nat.sub_mul p a d
        rw [mul_comm, hsub, hpd, hdet]
        omega
      exact hnd hdvd
    omega
  let M : SL2Z := ⟨(a : ℤ), (b : ℤ), (p : ℤ), (d : ℤ), by
    have hZ : (a : ℤ) * (d : ℤ) = (p : ℤ) * (b : ℤ) + 1 := by exact_mod_cast hdet
    linarith⟩
  refine ⟨M, dvd_refl (p : ℤ), ?_⟩
  have hform := dedekindMazurHom_c1_formula (by omega : 2 ≤ p) (by omega : 1 ≤ d) ha1 hdet
  have hs_lt : |12 * dedekindSum (p : ℤ) d| < (d : ℚ) :=
    (abs_twelve_mul_dedekindSum_le (by omega : 1 ≤ d) (by simpa using hcop.symm)).2
  have hs_lo : -(d : ℚ) < 12 * dedekindSum (p : ℤ) d := (abs_lt.mp hs_lt).1
  have hs_hi : 12 * dedekindSum (p : ℤ) d < (d : ℚ) := (abs_lt.mp hs_lt).2
  have hdQ_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : 0 < d)
  have hquadQ : 2 * (d : ℚ) * (d : ℚ) < (p : ℚ) + 2 * (d : ℚ) := by exact_mod_cast hquad
  have hb1Q : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb1
  have hb_leQ : (b : ℚ) ≤ (d : ℚ) - 2 := by
    have : b + 2 ≤ d := by omega
    have hQ : (b : ℚ) + 2 ≤ (d : ℚ) := by exact_mod_cast this
    linarith
  have hpQ5 : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp5
  have hdQ2 : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd2
  constructor
  · -- Prove `-((p - 1 : ℕ) : ℤ) < dedekindMazurHom p M _` in `ℚ`!
    suffices hQ : -((p : ℚ) - 1) < (dedekindMazurHom p M (dvd_refl (p : ℤ)) : ℚ) by
      have : ((-((p - 1 : ℕ) : ℤ) : ℤ) : ℚ) < (dedekindMazurHom p M (dvd_refl (p : ℤ)) : ℚ) := by
        push_cast; rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; exact hQ
      exact_mod_cast this
    rw [hform]
    have hfrac_le : (((b + 1 : ℕ) : ℚ) * (p : ℚ) - (b : ℚ) + 1) / (d : ℚ) ≤
        ((d : ℚ) - 1) * (p : ℚ) / (d : ℚ) := by
      refine div_le_div_of_nonneg_right ?_ hdQ_pos.le
      push_cast; nlinarith
    have hmain : ((d : ℚ) - 1) * (p : ℚ) / (d : ℚ) + 2 * (d : ℚ) - 3 < (p : ℚ) - 1 := by
      have : ((d : ℚ) - 1) * (p : ℚ) / (d : ℚ) = (p : ℚ) - (p : ℚ) / (d : ℚ) := by
        field_simp [hdQ_pos.ne']
      rw [this]
      have hdiv_gt : 2 * (d : ℚ) - 2 < (p : ℚ) / (d : ℚ) := by
        rw [lt_div_iff₀ hdQ_pos]; nlinarith
      linarith
    linarith
  · -- Prove `dedekindMazurHom p M _ < 0` in `ℚ`!
    suffices hQ : (dedekindMazurHom p M (dvd_refl (p : ℤ)) : ℚ) < 0 by exact_mod_cast hQ
    rw [hform]
    have hfrac_ge : (2 * (p : ℚ) - (d : ℚ) + 3) / (d : ℚ) ≤
        (((b + 1 : ℕ) : ℚ) * (p : ℚ) - (b : ℚ) + 1) / (d : ℚ) := by
      refine div_le_div_of_nonneg_right ?_ hdQ_pos.le
      push_cast; nlinarith
    have hgt3 : 3 < (2 * (p : ℚ) - (d : ℚ) + 3) / (d : ℚ) := by
      rw [lt_div_iff₀ hdQ_pos]
      -- Need `4 * d < 2 * p + 3`, which follows from `2 * d * d < p + 2 * d` and `2 ≤ d`!
      nlinarith
    linarith

/-- **정리 107.5 (`mazur_eisenstein_quotient_nontriviality_all_primes` — 1977 Mazur Eisenstein 몫의 전 소수 무조건 비자명성)**:
**모든 소수 $p \ge 11,\ p \ne 13$**에 대해, Mazur의 Eisenstein 아이디얼 차수
$$n_p := \frac{p - 1}{\gcd(p - 1, 12)}$$
는 $n_p > 1$을 만족하며, 명시적 행렬 $\gamma \in \Gamma_0(p)$가 존재하여
$$-(p - 1) < D_p(\gamma) < 0,$$
따라서 첨점 생성원 $T, U_p$ 및 모든 유한 위수 타원 원소에서 소멸하는 환원 준동형
$$\widetilde{D}_p : \Gamma_0(p) \longrightarrow \mathbb{Z} / n_p \mathbb{Z}, \qquad
  \gamma \longmapsto \left(\frac{D_p(\gamma)}{\gcd(p - 1, 12)} \bmod n_p\right)$$
가 **반드시 비자명 ($\widetilde{D}_p(\gamma) \ne 0$)**이다! -/
theorem mazur_eisenstein_quotient_nontriviality_all_primes {p : ℕ}
    (hp : p.Prime) (hp11 : 11 ≤ p) (hp13 : p ≠ 13) :
    let g12 := Nat.gcd (p - 1) 12
    let n_p := (p - 1) / g12
    1 < n_p ∧
    ∃ (M : SL2Z) (hM : (p : ℤ) ∣ M.c),
      -((p - 1 : ℕ) : ℤ) < dedekindMazurHom p M hM ∧
      dedekindMazurHom p M hM < 0 ∧
      ((dedekindMazurHom p M hM / (g12 : ℤ) : ℤ) : ZMod n_p) ≠ 0 := by
  intro g12 n_p
  have hp5 : 5 ≤ p := by omega
  have hcop6 : Nat.Coprime p 6 := by
    have hnd2 : ¬ 2 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp h; omega
    have hnd3 : ¬ 3 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h; omega
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd : Nat.gcd p 6 ∣ 6 := Nat.gcd_dvd_right p 6
    have hd_p : Nat.gcd p 6 ∣ p := Nat.gcd_dvd_left p 6
    rcases hp.eq_one_or_self_of_dvd _ hd_p with h1 | hself
    · exact h1
    · have := Nat.le_of_dvd (by norm_num) (hself ▸ hd); omega
  have hg12_pos : 0 < g12 := Nat.gcd_pos_of_pos_right _ (by norm_num)
  have hg12_dvd : g12 ∣ (p - 1) := Nat.gcd_dvd_left (p - 1) 12
  have hnp_mul : g12 * n_p = p - 1 := Nat.mul_div_cancel' hg12_dvd
  -- Helper: once we have `-(p - 1) < D_p(M) < 0`, `1 < n_p` and `((D_p(M)/g12) : ZMod n_p) ≠ 0` follow in 5 lines!
  suffices hstrict : ∃ (M : SL2Z) (hM : (p : ℤ) ∣ M.c),
      -((p - 1 : ℕ) : ℤ) < dedekindMazurHom p M hM ∧ dedekindMazurHom p M hM < 0 by
    rcases hstrict with ⟨M, hM, hlo, hhi⟩
    have hdvd_g : (g12 : ℤ) ∣ dedekindMazurHom p M hM :=
      dedekind_mazur_gamma0_exact_homomorphism_and_cusp_vanishing.2.2.2 (by omega) hcop6 hM
    have hmul_g : (g12 : ℤ) * (dedekindMazurHom p M hM / (g12 : ℤ)) = dedekindMazurHom p M hM :=
      Int.mul_ediv_cancel' hdvd_g
    have hq_neg : dedekindMazurHom p M hM / (g12 : ℤ) < 0 := by nlinarith
    have hq_lo : -(n_p : ℤ) < dedekindMazurHom p M hM / (g12 : ℤ) := by
      have hnpZ : (g12 : ℤ) * (n_p : ℤ) = ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hnp_mul
      nlinarith
    have hnp_gt1 : 1 < n_p := by omega
    refine ⟨hnp_gt1, M, hM, hlo, hhi, ?_⟩
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨t, ht⟩
    have ht_neg : t < 0 := by nlinarith
    have ht_le : t ≤ -1 := by omega
    nlinarith
  -- Now prove `hstrict` for ALL primes `p ≥ 11, p ≠ 13`!
  by_cases hp128 : 128 ≤ p
  · rcases exists_small_nondivisor_ge128 hp128 with ⟨d, hd2, hdp, hnd, hquad⟩
    exact dedekindMazurHom_strict_between_of_small_nondivisor hp hp5 hd2 hdp hnd hquad
  · -- Case `11 ≤ p < 128` (`p ≠ 13`): split by `p % 3 = 2` (`d = 3`), `p % 4 = 3` (`d = 4`), or `p ≡ 1 (mod 12)` (`p ∈ {37, 61, 73, 97, 109}`)!
    by_cases hmod3 : p % 3 = 2
    · -- `d = 3`: `2 * 3 * 3 = 18 < 11 + 6 = 17`? Wait: for `p ≥ 17`, `18 < p + 6`! Only `p = 11` has `18 = 17 + 1`!
      by_cases hp11_eq : p = 11
      · -- `p = 11`, explicit `M = (4, 1; 11, 3)` (`D_11(M) = -8`)!
        subst hp11_eq
        let M : SL2Z := ⟨((4 : ℕ) : ℤ), ((1 : ℕ) : ℤ), ((11 : ℕ) : ℤ), ((3 : ℕ) : ℤ), by norm_num⟩
        refine ⟨M, dvd_refl 11, ?_⟩
        have hval : (dedekindMazurHom 11 M (dvd_refl 11) : ℚ) = -8 := by
          have h := dedekindMazurHom_c1_formula (p := 11) (d := 3) (a := 4) (b := 1)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          dsimp only at h
          rw [h]
          have hs : dedekindSum (11 : ℤ) 3 = -dedekindSum 1 3 := by
            rw [show (11 : ℤ) = (-1 : ℤ) + 4 * (3 : ℕ) by norm_num, dedekindSum_add_mul, dedekindSum_neg]
          have hs1 := dedekindSum_one 3 (by norm_num)
          push_cast at hs1 ⊢; rw [hs]; linarith
        have hZ : dedekindMazurHom 11 M (dvd_refl 11) = -8 := by exact_mod_cast hval
        rw [hZ]; constructor <;> omega
      · -- `p ≥ 17` (since `p ≠ 11, 13` and `p % 3 = 2` and `p` prime ⇒ `p ≥ 17`!): `d = 3` works!
        have hp17 : 17 ≤ p := by
          have hne14 : p ≠ 14 := fun h => by rw [h] at hp; exact absurd hp (by decide)
          omega
        exact dedekindMazurHom_strict_between_of_small_nondivisor hp hp5 (by norm_num : 2 ≤ 3) (by omega)
          (by omega : ¬ 3 ∣ (p - 1)) (by omega : 2 * 3 * 3 < p + 2 * 3)
    · by_cases hmod4 : p % 4 = 3
      · -- `p % 4 = 3` and `p % 3 ≠ 2` ⇒ `p ≥ 19` (`d = 4` has `2*4*4 = 32 < 19 + 8 = 27`? Wait: `p = 19, 23` handled directly, `p ≥ 31` has `32 < 31 + 8 = 39`!)
        by_cases hp19 : p = 19
        · subst hp19
          let M : SL2Z := ⟨((5 : ℕ) : ℤ), ((1 : ℕ) : ℤ), ((19 : ℕ) : ℤ), ((4 : ℕ) : ℤ), by norm_num⟩
          refine ⟨M, dvd_refl 19, ?_⟩
          have hval : (dedekindMazurHom 19 M (dvd_refl 19) : ℚ) = -12 := by
            have h := dedekindMazurHom_c1_formula (p := 19) (d := 4) (a := 5) (b := 1)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            dsimp only at h
            rw [h]
            have hs : dedekindSum (19 : ℤ) 4 = -dedekindSum 1 4 := by
              rw [show (19 : ℤ) = (-1 : ℤ) + 5 * (4 : ℕ) by norm_num, dedekindSum_add_mul, dedekindSum_neg]
            have hs1 := dedekindSum_one 4 (by norm_num)
            push_cast at hs1 ⊢; rw [hs]; linarith
          have hZ : dedekindMazurHom 19 M (dvd_refl 19) = -12 := by exact_mod_cast hval
          rw [hZ]; constructor <;> omega
        · have hp31 : 31 ≤ p := by
            have h1 : p ≠ 11 := by omega
            have h2 : p ≠ 15 := fun h => by rw [h] at hp; exact absurd hp (by decide)
            have h3 : p ≠ 23 := by omega
            have h4 : p ≠ 27 := fun h => by rw [h] at hp; exact absurd hp (by decide)
            omega
          exact dedekindMazurHom_strict_between_of_small_nondivisor hp hp5 (by norm_num : 2 ≤ 4) (by omega)
            (by omega : ¬ 4 ∣ (p - 1)) (by omega : 2 * 4 * 4 < p + 2 * 4)
      · -- Remaining case: `p % 12 = 1`, `11 ≤ p < 128`, `p ≠ 13`, `p.Prime` ⇒ `p ∈ {37, 61, 73, 97, 109}`!
        have hp_cases : p = 37 ∨ p = 61 ∨ p = 73 ∨ p = 97 ∨ p = 109 := by
          have hp_mod2 : p % 2 = 1 := by
            have h2 : ¬ 2 ∣ p := fun h => by
              have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp h; omega
            omega
          have hp_mod3 : p % 3 = 1 := by
            have h3 : ¬ 3 ∣ p := fun h => by
              have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h; omega
            omega
          have hmod12 : p % 12 = 1 := by omega
          have hset : p = 13 ∨ p = 25 ∨ p = 37 ∨ p = 49 ∨ p = 61 ∨ p = 73 ∨
              p = 85 ∨ p = 97 ∨ p = 109 ∨ p = 121 := by omega
          rcases hset with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hp13
          · exact absurd hp (by decide)
          · exact Or.inl rfl
          · exact absurd hp (by decide)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd hp (by decide)
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          · exact absurd hp (by decide)
        rcases hp_cases with rfl | rfl | rfl | rfl | rfl
        · -- `p = 37`, `M = (15, 2; 37, 5)` (`D_37(M) = -24`)!
          let M : SL2Z := ⟨((15 : ℕ) : ℤ), ((2 : ℕ) : ℤ), ((37 : ℕ) : ℤ), ((5 : ℕ) : ℤ), by norm_num⟩
          refine ⟨M, dvd_refl 37, ?_⟩
          have hval : (dedekindMazurHom 37 M (dvd_refl 37) : ℚ) = -24 := by
            have h := dedekindMazurHom_c1_formula (p := 37) (d := 5) (a := 15) (b := 2)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            dsimp only at h
            rw [h]
            have hinv : dedekindSum (-37 : ℤ) 5 = dedekindSum (37 : ℤ) 5 :=
              dedekindSum_inv (by norm_num) (⟨-274, by norm_num⟩ : ((5 : ℕ) : ℤ) ∣ (37 : ℤ) * (-37 : ℤ) - 1)
            rw [dedekindSum_neg] at hinv
            have hs0 : dedekindSum (37 : ℤ) 5 = 0 := by linarith
            push_cast; rw [hs0]; norm_num
          have hZ : dedekindMazurHom 37 M (dvd_refl 37) = -24 := by exact_mod_cast hval
          rw [hZ]; constructor <;> omega
        · -- `p = 61`, `M = (35, 4; 61, 7)` (`D_61(M) = -48`)!
          let M : SL2Z := ⟨((35 : ℕ) : ℤ), ((4 : ℕ) : ℤ), ((61 : ℕ) : ℤ), ((7 : ℕ) : ℤ), by norm_num⟩
          refine ⟨M, dvd_refl 61, ?_⟩
          have hval : (dedekindMazurHom 61 M (dvd_refl 61) : ℚ) = -48 := by
            have h := dedekindMazurHom_c1_formula (p := 61) (d := 7) (a := 35) (b := 4)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            dsimp only at h
            rw [h]
            have hs : dedekindSum (61 : ℤ) 7 = -dedekindSum 2 7 := by
              rw [show (61 : ℤ) = (-2 : ℤ) + 9 * (7 : ℕ) by norm_num, dedekindSum_add_mul, dedekindSum_neg]
            have hrec := dedekind_reciprocity_exact_integer (h := 2) (k := 7) (by norm_num) (by norm_num) (by decide)
            have hs72 : dedekindSum (7 : ℤ) 2 = 0 := by
              rw [show (7 : ℤ) = (1 : ℤ) + 3 * (2 : ℕ) by norm_num, dedekindSum_add_mul]
              have h1 := dedekindSum_one 2 (by norm_num)
              push_cast at h1; linarith
            push_cast at hrec hs72 ⊢
            rw [hs]; rw [hs72] at hrec; linarith
          have hZ : dedekindMazurHom 61 M (dvd_refl 61) = -48 := by exact_mod_cast hval
          rw [hZ]; constructor <;> omega
        · -- `p = 73`, `d = 5`: `2 * 5 * 5 = 50 < 73 + 10 = 83`!
          exact dedekindMazurHom_strict_between_of_small_nondivisor hp hp5 (by norm_num : 2 ≤ 5) (by norm_num)
            (by decide) (by norm_num)
        · -- `p = 97`, `d = 5`: `2 * 5 * 5 = 50 < 97 + 10 = 107`!
          exact dedekindMazurHom_strict_between_of_small_nondivisor hp hp5 (by norm_num : 2 ≤ 5) (by norm_num)
            (by decide) (by norm_num)
        · -- `p = 109`, `d = 5`: `2 * 5 * 5 = 50 < 109 + 10 = 119`!
          exact dedekindMazurHom_strict_between_of_small_nondivisor hp hp5 (by norm_num : 2 ≤ 5) (by norm_num)
            (by decide) (by norm_num)

end AbcResearch.DedekindReciprocityRademacherCocycleAndMazurEisensteinQuotient
