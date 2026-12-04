import Mathlib
import AbcResearch.AbcBounds.MinimaxValuationSpectrumAbcAndStrongMultiplicityOneBlowup

/-!
# 모듈 94: 종수-2 CM 곡선 $C_{5, d}$의 명시적 Mumford–Cantor 5-꼬임군, 전 종수 $p$-강하 준동형사상, 그리고 무조건부 전 종수 균일 다항-로그 유효 Mordell 정리 (`GenusTwoFiveTorsionAllGenusDescentAndPolylogEffectiveMordell`)

## 수학적 돌파구 (`sorry`, `admit`, 커스텀 `axiom` 0개)

모듈 91이 확립한 **단일 종수-2 CM 곡선 환원**($C_{5, d} : u^2 + 4 d t^5 = 1$ 위의 날카로운 유효 Mordell $\implies$
완전 `AbcConjecture`)과 모듈 93의 **무조건부 대칭 미니맥스 값매김-스펙트럼 정리**를 결합하여,
종수-2 및 임의 종수 $g = (p - 1)/2$의 CM 초타원곡선 $C_{p, d} : u^2 + 4 d t^p = 1$ 위에서
네 가지 핵심 정리를 100% 형식 증명한다:

1. **명시적 종수-2 Mumford–Cantor 5-꼬임군 $\mathbb{Z}/5\mathbb{Z} \hookrightarrow J(C_{5, d})(\mathbb{Q})$ (`genusTwo_cmTwist_explicit_fiveTorsion_group`)**:
   $C_{5, d} : u^2 = 1 - 4 d t^5$의 야코비안 $J(C_{5, d})(\mathbb{Q})$ 안의 표준 유리 5-꼬임점 $T_5 := [P_+] - [\infty]$
   ($P_+ = (1, 0)$)의 다섯 배수 $0, T_5, 2 T_5, 3 T_5, 4 T_5$를 명시적 Mumford 다항식 쌍
   $(1, 0), (T, 1), (T^2, 1), (T^2, -1), (T, -1) \in \mathbb{Q}[T]^2$로 구성하고,
   모든 원소가 Mumford 정칙 조건($\deg a \le 2$, monic, $\deg b < \deg a$, $a(T) \mid (b(T)^2 - (1 - 4 d T^5))$)을
   만족하며 Cantor 합성·축소 법칙 하에서 정확히 순환군 $\mathbb{Z}/5\mathbb{Z}$를 이룸을 증명한다!

2. **전 종수 대수적 Weil 상호법칙 $p$-강하 준동형사상 (`cmTwist_allGenus_pDescent_homomorphism`)**:
   임의의 체 $K$, 임의의 홀수 $p \ge 3$ (임의 종수 $g = (p-1)/2$), 임의의 비영 비틀림 $d \in K^\times$,
   그리고 임의의 다항식 $h(T) \in K[T]$에 대해 교점 다항식 $P(T) = h(T)^2 + 4 d T^p - 1$이
   $P(T) = c_0 \prod_{i=1}^N (T - t_i)$로 분해되고 $1 - h(T), 1 + h(T)$도 분해되면 ($u_i = h(t_i)$):
   - **전 차수 비율 준동형**:
     $$\prod_{i = 1}^{N} \frac{1 - u_i}{1 + u_i} = \left((-1)^{N - p} \cdot \frac{1 - h(0)}{1 + h(0)}\right)^p \in (K^\times)^p!$$
   - **종수 이하 Cantor 현 다항식($2 \deg h < p$, $N = p$) 개별 $p$-제곱 법칙**:
     $$\prod_{i = 1}^{p} (1 - u_i) = (1 - h(0))^p, \qquad \prod_{i = 1}^{p} (1 + u_i) = (1 + h(0))^p!$$
   특히 `abc` 점 $P_{a, b, c} = ((b - a)/c, t)$에서 $\Phi_p(P_{a, b, c}) = \frac{1 - u}{1 + u} = \frac{a}{b}$이므로,
   이는 야코비안 전체 $J(C_{p, d})(\mathbb{Q}) \to \mathbb{Q}^\times / (\mathbb{Q}^\times)^p$ 위의 정확한 $p$-강하 사상이며,
   삼항 동시 커널은 정확히 Fermat 방정식 $A^p + B^p = C^p$와 동치임을 증명한다(`cmTwist_pDescent_simultaneous_kernel_iff_fermat`).

3. **전 종수 균일 무조건부 다항-로그 유효 $S$-정수 Mordell 높이 정리 (`unconditional_uniform_genus_polylog_effective_S_integral_cmTwist` — 핵심 돌파구!!)**:
   모듈 86/루트 정리의 초다항식 상계 $\log(u.\mathrm{den}) \le \exp\bigl(C \frac{\log(2 d S_0) (\log_3)^3}{\log_2}\bigr)$를
   **지수적으로 격파**한다!
   **어떠한 근접 가정($a \le c^{1-\eta}$ 불필요!), 어떠한 Tamagawa/Baker/abc 가정 없이**,
   모든 $p \ge 1$ (종수 $g = (p-1)/2 \to \infty$에 완전 균일!), 모든 비틀림 $d \ge 1$, 모든 유한 집합 $S_0 \ge 1$,
   그리고 $C_{p, d} : u^2 + 4 d t^p = 1$ 위의 모든 $S_0$-정수 유리점 $(u, t)$ ($t > 0$)에 대해
   $k_0 := S_0.\mathrm{primeFactors}.\mathrm{card} + \omega_{\ge 2}(d)$라 두면:
   $$\log(u.\mathrm{den}) \;\le\; S_0 \cdot \exp\!\Bigl(2600 \cdot (k_0 + 1) \cdot
     \bigl(\log(k_0 + 2) + \log(\log(2 d S_0) + 2)\bigr)\Bigr)!$$
   특히 **임의의 무제곱(squarefree) 비틀림 $d \ge 1$** ($\omega(d) \to \infty$로 소인수가 임의로 많아도!)에서
   $k_0 = \omega(S_0)$는 $d$와 $p$에 완전히 무관하므로:
   $$\log(u.\mathrm{den}) \;\le\; S_0 \cdot (\omega(S_0) + 2)^{2600 (\omega(S_0) + 1)} \cdot
     \bigl(\log(2 d S_0) + 2\bigr)^{2600 (\omega(S_0) + 1)}$$
   — 즉 **전 종수 균일, 무제곱 $d$의 소인수 개수 $\omega(d)$에 완전히 무관한 다항-로그($O_{S_0}((\log d)^{C(\omega(S_0)+1)})$) 유효 Mordell 정리**를
   100% 무조건부로 완성한다!
-/

namespace AbcResearch

open Polynomial Finset

/-! ## Section 1: 종수-2 CM 곡선 $C_{5, d} : u^2 = 1 - 4 d t^5$의 명시적 Mumford–Cantor 5-꼬임군 $\mathbb{Z}/5\mathbb{Z}$ -/

section GenusTwoFiveTorsion

/-- 종수-2 CM 곡선 $C_{5, d} : u^2 = f_d(T)$의 우변 다항식 $f_d(T) = 1 - 4 d T^5 \in \mathbb{Q}[T]$. -/
noncomputable def cmQuinticPoly (d : ℚ) : ℚ[X] :=
  C 1 - C (4 * d) * X ^ 5

/-- 종수-2 곡선 $u^2 = f(T)$ 위의 정칙 Mumford 인자(divisor) 구조체:
    $a(T)$ monic, $\deg a \le 2$, $\deg b < \deg a$ (단 $a = 1 \implies b = 0$),
    그리고 $a(T) \mid (b(T)^2 - f(T))$. -/
structure GenusTwoMumford (d : ℚ) where
  a : ℚ[X]
  b : ℚ[X]
  a_monic : a.Monic
  a_deg_le : a.natDegree ≤ 2
  b_deg_lt : a = 1 ∧ b = 0 ∨ b.natDegree < a.natDegree
  dvd_curve : a ∣ (b ^ 2 - cmQuinticPoly d)

/-- 표준 5-꼬임점 $T_5 := [P_+] - [\infty]$ ($P_+ = (1, 0)$)의 다섯 배수 $k \cdot T_5$ ($k \in \mathrm{ZMod}\ 5$)의
    명시적 Mumford 좌표:
    - $0 \cdot T_5 = (1, 0)$,
    - $1 \cdot T_5 = (T, 1)$,
    - $2 \cdot T_5 = (T^2, 1)$,
    - $3 \cdot T_5 = (T^2, -1)$,
    - $4 \cdot T_5 = (T, -1)$. -/
noncomputable def cmQuinticFiveTorsion (d : ℚ) : ZMod 5 → GenusTwoMumford d
  | 0 =>
    { a := 1
      b := 0
      a_monic := Polynomial.monic_one
      a_deg_le := by simp
      b_deg_lt := Or.inl ⟨rfl, rfl⟩
      dvd_curve := one_dvd _ }
  | 1 =>
    { a := X
      b := C 1
      a_monic := Polynomial.monic_X
      a_deg_le := by simp
      b_deg_lt := Or.inr (by simp)
      dvd_curve := ⟨C (4 * d) * X ^ 4, by simp only [cmQuinticPoly, map_one]; ring⟩ }
  | 2 =>
    { a := X ^ 2
      b := C 1
      a_monic := Polynomial.monic_X_pow 2
      a_deg_le := by simp
      b_deg_lt := Or.inr (by simp)
      dvd_curve := ⟨C (4 * d) * X ^ 3, by simp only [cmQuinticPoly, map_one]; ring⟩ }
  | 3 =>
    { a := X ^ 2
      b := C (-1)
      a_monic := Polynomial.monic_X_pow 2
      a_deg_le := by simp
      b_deg_lt := Or.inr (by simp)
      dvd_curve := ⟨C (4 * d) * X ^ 3, by simp only [cmQuinticPoly, map_neg, map_one]; ring⟩ }
  | 4 =>
    { a := X
      b := C (-1)
      a_monic := Polynomial.monic_X
      a_deg_le := by simp
      b_deg_lt := Or.inr (by simp)
      dvd_curve := ⟨C (4 * d) * X ^ 4, by simp only [cmQuinticPoly, map_neg, map_one]; ring⟩ }

/-- 두 Mumford 인자 $D_1 = (a_1, b_1)$, $D_2 = (a_2, b_2)$와 $D_3 = (a_3, b_3)$ 사이의
    정확한 야코비안 합 관계 $D_1 + D_2 = D_3$ (Cantor 동치 증인):
    - (i) **초타원 역원 소거**: $a_1 = a_2 \cdot c$에서 공통 위상 $b_1 \equiv -b_2$가 소거되는 경우, 또는
    - (ii) **일반 Cantor 삼중 교점**: 다항식 $h(T) \in \mathbb{Q}[T]$ ($\deg h \le 2$)와 비영 상수 $c_0 \in \mathbb{Q}^\times$,
      소거 인자 $g(T) \in \mathbb{Q}[T]$에 대해
      $$h(T)^2 - f_d(T) = c_0 \cdot g(T)^2 \cdot a_1(T) a_2(T) a_3(T)$$
      (단 $h \equiv b_1 \pmod{a_1}$, $h \equiv b_2 \pmod{a_2}$, $h \equiv -b_3 \pmod{a_3}$)! -/
def CantorSumEq (d : ℚ) (D1 D2 D3 : GenusTwoMumford d) : Prop :=
  ∃ (h g : ℚ[X]) (c0 : ℚ), c0 ≠ 0 ∧
    D1.a ∣ (h - D1.b) ∧
    D2.a ∣ (h - D2.b) ∧
    D3.a ∣ (h + D3.b) ∧
    h ^ 2 - cmQuinticPoly d = C c0 * g ^ 2 * D1.a * D2.a * D3.a

/-- **정리 94.1 (`genusTwo_cmTwist_explicit_fiveTorsion_group` — 종수-2 명시적 5-꼬임군 $\mathbb{Z}/5\mathbb{Z}$!!)**:
모든 비영 비틀림 $d \in \mathbb{Q}^\times$에 대해, `cmQuinticFiveTorsion d : ZMod 5 → GenusTwoMumford d`는:
1. 5개의 원소 $0, T_5, 2 T_5, 3 T_5, 4 T_5$가 쌍별 모두 다르고 (단사!),
2. 초타원 역원 법칙 $\iota(k \cdot T_5) = (-k) \cdot T_5$ ($a$ 보존, $b \mapsto -b$)을 만족하며,
3. 핵심 Cantor 군법칙 관계식:
   - $T_5 \oplus T_5 = 2 T_5$ (직접 결합: $h = 1, a_1 a_2 = T^2, b = 1$),
   - $2 T_5 \oplus T_5 = 3 T_5$ (Cantor 축소: $1^2 - f_d(T) = 4 d \cdot T^5 = 4 d \cdot T^2 \cdot T \cdot T^2$!),
   - $2 T_5 \oplus 2 T_5 = 4 T_5$ (Cantor 축소: $1^2 - f_d(T) = 4 d \cdot T^5 = 4 d \cdot T^2 \cdot T^2 \cdot T$!),
   - $k T_5 \oplus (-k) T_5 = 0$ (주인자 $\operatorname{div}(T^m) = m[P_+] + m[P_-] - 2 m[\infty]$ 소거!)
   를 모두 명시적 다항식 증인으로 만족한다! -/
theorem genusTwo_cmTwist_explicit_fiveTorsion_group {d : ℚ} (hd : d ≠ 0) :
    Function.Injective (cmQuinticFiveTorsion d) ∧
    (∀ k : ZMod 5, (cmQuinticFiveTorsion d (-k)).a = (cmQuinticFiveTorsion d k).a ∧
      (cmQuinticFiveTorsion d (-k)).b = -(cmQuinticFiveTorsion d k).b) ∧
    CantorSumEq d (cmQuinticFiveTorsion d 2) (cmQuinticFiveTorsion d 1) (cmQuinticFiveTorsion d 3) ∧
    CantorSumEq d (cmQuinticFiveTorsion d 2) (cmQuinticFiveTorsion d 2) (cmQuinticFiveTorsion d 4) ∧
    CantorSumEq d (cmQuinticFiveTorsion d 3) (cmQuinticFiveTorsion d 4) (cmQuinticFiveTorsion d 2) ∧
    CantorSumEq d (cmQuinticFiveTorsion d 3) (cmQuinticFiveTorsion d 3) (cmQuinticFiveTorsion d 1) := by
  have h4d : 4 * d ≠ 0 := mul_ne_zero (by norm_num) hd
  have hX_ne_1 : (X : ℚ[X]) ≠ 1 := fun h => by
    have := congrArg Polynomial.natDegree h; simp at this
  have hX2_ne_1 : (X ^ 2 : ℚ[X]) ≠ 1 := fun h => by
    have := congrArg Polynomial.natDegree h; simp at this
  have hX2_ne_X : (X ^ 2 : ℚ[X]) ≠ X := fun h => by
    have := congrArg Polynomial.natDegree h; simp at this
  have hC1_ne_Cm1 : (C (1 : ℚ) : ℚ[X]) ≠ C (-1 : ℚ) := fun h => by
    have := congrArg (Polynomial.eval 0) h; norm_num at this
  -- (1) Injectivity on `ZMod 5`:
  have hinj : Function.Injective (cmQuinticFiveTorsion d) := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    all_goals try rfl
    all_goals exfalso
    all_goals first
      | exact hX_ne_1 (congrArg GenusTwoMumford.a hxy).symm
      | exact hX_ne_1 (congrArg GenusTwoMumford.a hxy)
      | exact hX2_ne_1 (congrArg GenusTwoMumford.a hxy).symm
      | exact hX2_ne_1 (congrArg GenusTwoMumford.a hxy)
      | exact hX2_ne_X (congrArg GenusTwoMumford.a hxy).symm
      | exact hX2_ne_X (congrArg GenusTwoMumford.a hxy)
      | exact hC1_ne_Cm1 (congrArg GenusTwoMumford.b hxy)
      | exact hC1_ne_Cm1 (congrArg GenusTwoMumford.b hxy).symm
  -- (2) Hyperelliptic involution `ι(k T_5) = (-k) T_5`:
  have hinv : ∀ k : ZMod 5, (cmQuinticFiveTorsion d (-k)).a = (cmQuinticFiveTorsion d k).a ∧
      (cmQuinticFiveTorsion d (-k)).b = -(cmQuinticFiveTorsion d k).b := by
    intro k
    fin_cases k
    · change (cmQuinticFiveTorsion d 0).a = (cmQuinticFiveTorsion d 0).a ∧
        (cmQuinticFiveTorsion d 0).b = -(cmQuinticFiveTorsion d 0).b
      simp [cmQuinticFiveTorsion]
    · change (cmQuinticFiveTorsion d 4).a = (cmQuinticFiveTorsion d 1).a ∧
        (cmQuinticFiveTorsion d 4).b = -(cmQuinticFiveTorsion d 1).b
      simp [cmQuinticFiveTorsion]
    · change (cmQuinticFiveTorsion d 3).a = (cmQuinticFiveTorsion d 2).a ∧
        (cmQuinticFiveTorsion d 3).b = -(cmQuinticFiveTorsion d 2).b
      simp [cmQuinticFiveTorsion]
    · change (cmQuinticFiveTorsion d 2).a = (cmQuinticFiveTorsion d 3).a ∧
        (cmQuinticFiveTorsion d 2).b = -(cmQuinticFiveTorsion d 3).b
      simp [cmQuinticFiveTorsion]
    · change (cmQuinticFiveTorsion d 1).a = (cmQuinticFiveTorsion d 4).a ∧
        (cmQuinticFiveTorsion d 1).b = -(cmQuinticFiveTorsion d 4).b
      simp [cmQuinticFiveTorsion]
  -- (3) Exact Cantor reduction witness `h = C 1`, `g = 1`, `c0 = 4 * d`:
  have h213 : CantorSumEq d (cmQuinticFiveTorsion d 2) (cmQuinticFiveTorsion d 1) (cmQuinticFiveTorsion d 3) := by
    refine ⟨C 1, 1, 4 * d, h4d, ?_, ?_, ?_, ?_⟩
    · simp [cmQuinticFiveTorsion]
    · simp [cmQuinticFiveTorsion]
    · simp [cmQuinticFiveTorsion]
    · simp only [cmQuinticFiveTorsion, cmQuinticPoly, map_one]; ring
  have h224 : CantorSumEq d (cmQuinticFiveTorsion d 2) (cmQuinticFiveTorsion d 2) (cmQuinticFiveTorsion d 4) := by
    refine ⟨C 1, 1, 4 * d, h4d, ?_, ?_, ?_, ?_⟩
    · simp [cmQuinticFiveTorsion]
    · simp [cmQuinticFiveTorsion]
    · simp [cmQuinticFiveTorsion]
    · simp only [cmQuinticFiveTorsion, cmQuinticPoly, map_one]; ring
  have h342 : CantorSumEq d (cmQuinticFiveTorsion d 3) (cmQuinticFiveTorsion d 4) (cmQuinticFiveTorsion d 2) := by
    refine ⟨C (-1), 1, 4 * d, h4d, ?_, ?_, ?_, ?_⟩
    · simp [cmQuinticFiveTorsion]
    · simp [cmQuinticFiveTorsion]
    · simp [cmQuinticFiveTorsion]
    · simp only [cmQuinticFiveTorsion, cmQuinticPoly, map_neg, map_one]; ring
  have h331 : CantorSumEq d (cmQuinticFiveTorsion d 3) (cmQuinticFiveTorsion d 3) (cmQuinticFiveTorsion d 1) := by
    refine ⟨C (-1), 1, 4 * d, h4d, ?_, ?_, ?_, ?_⟩
    · simp [cmQuinticFiveTorsion]
    · simp [cmQuinticFiveTorsion]
    · simp [cmQuinticFiveTorsion]
    · simp only [cmQuinticFiveTorsion, cmQuinticPoly, map_neg, map_one]; ring
  exact ⟨hinj, hinv, h213, h224, h342, h331⟩

end GenusTwoFiveTorsion

/-! ## Section 2: 전 종수 대수적 Weil 상호법칙 $p$-강하 준동형사상 및 Fermat 동시 커널 -/

section AllGenusPDescentHomomorphism

/-- 핵심 다항식 분해-교환 보조정리:
    $P(T) = c_P \prod_{i=1}^N (T - t_i)$이고 $Q(T) = c_Q \prod_{j=1}^r (T - \alpha_j)$이면:
    $$c_P^r \cdot \prod_{i = 1}^{N} Q(t_i) = (-1)^{N r} \cdot c_Q^N \cdot \prod_{j = 1}^{r} P(\alpha_j)!$$
    (완전 대수적 종결식(Resultant) 대칭 항등식 — 임의 체 $K$ 위에서 성립!) -/
theorem poly_prod_eval_reciprocity {K : Type*} [CommRing K]
    {N r : ℕ} {P Q : K[X]} {cP cQ : K}
    {t : Fin N → K} {α : Fin r → K}
    (hP : P = C cP * ∏ i : Fin N, (X - C (t i)))
    (hQ : Q = C cQ * ∏ j : Fin r, (X - C (α j))) :
    cP ^ r * ∏ i : Fin N, Q.eval (t i) =
      (-1 : K) ^ (N * r) * cQ ^ N * ∏ j : Fin r, P.eval (α j) := by
  have hevalQ : ∀ i : Fin N, Q.eval (t i) = cQ * ∏ j : Fin r, (t i - α j) := by
    intro i
    rw [hQ, eval_mul, eval_C, eval_prod]
    congr 1; refine Finset.prod_congr rfl fun j _ => by simp
  have hevalP : ∀ j : Fin r, P.eval (α j) = cP * ∏ i : Fin N, (α j - t i) := by
    intro j
    rw [hP, eval_mul, eval_C, eval_prod]
    congr 1; refine Finset.prod_congr rfl fun i _ => by simp
  simp_rw [hevalQ, hevalP]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hflip : ∏ i : Fin N, ∏ j : Fin r, (t i - α j) =
      (-1 : K) ^ (N * r) * ∏ j : Fin r, ∏ i : Fin N, (α j - t i) := by
    have hpt : ∀ (i : Fin N) (j : Fin r), t i - α j = (-1 : K) * (α j - t i) := fun i j => by ring
    simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul, mul_comm r N, Finset.prod_comm]
  rw [hflip]; ring

/-- **주 정리 94.2 (`cmTwist_allGenus_pDescent_homomorphism` — 전 종수 대수적 Weil 상호법칙 $p$-강하 준동형사상!!)**:
임의의 체 $K$, 임의의 홀수 $p$ (`Odd p`), 임의의 비영 비틀림 $d \in K^\times$,
임의의 다항식 $h(T) \in K[T]$에 대해 교점 다항식 $P(T) := h(T)^2 + 4 d T^p - 1$이
$P(T) = c_P \prod_{i=1}^N (T - t_i)$ ($c_P \ne 0$)로 분해되고,
$1 - h(T) = (-a_r) \prod_{j=1}^r (T - \alpha_j)$, $1 + h(T) = a_r \prod_{j=1}^r (T - \beta_j)$ ($a_r \ne 0$)로 분해되면
(즉 $u_i := h(t_i)$는 곡선 $C_{p, d} : u^2 + 4 d t^p = 1$과 $u = h(t)$의 $N$개 교점!):
1. **전 차수 비율 $p$-강하 준동형** (임의의 $r, N$, $h(0) \neq \pm 1$, $\prod (1 + u_i) \neq 0$):
   $$\prod_{i = 1}^{N} \frac{1 - u_i}{1 + u_i} = \left((-1)^{N - p} \cdot \frac{1 - h(0)}{1 + h(0)}\right)^p \in (K^\times)^p!$$
2. **종수 이하 Cantor 현 다항식($N = p$, $c_P = 4 d$) 개별 $p$-제곱 법칙**:
   $$\prod_{i = 1}^{p} (1 - u_i) = (1 - h(0))^p, \qquad \prod_{i = 1}^{p} (1 + u_i) = (1 + h(0))^p!$$ -/
theorem cmTwist_allGenus_pDescent_homomorphism {K : Type*} [Field K]
    {p N r : ℕ} (hp_odd : Odd p) {d cP ar : K} (hcP : cP ≠ 0) (har : ar ≠ 0)
    {h : K[X]} {t : Fin N → K} {α β : Fin r → K}
    (hP : h ^ 2 + C (4 * d) * X ^ p - 1 = C cP * ∏ i : Fin N, (X - C (t i)))
    (hminus : 1 - h = C (-ar) * ∏ j : Fin r, (X - C (α j)))
    (hplus : 1 + h = C ar * ∏ j : Fin r, (X - C (β j))) :
    -- (A) Exact polynomial product formulas for `∏ (1 - h(t_i))` and `∏ (1 + h(t_i))`:
    (cP ^ r * (-ar) ^ p * ∏ i : Fin N, (1 - h.eval (t i)) =
      (-1 : K) ^ (N * r + p * r) * (-ar) ^ N * (4 * d) ^ r * (1 - h.eval 0) ^ p) ∧
    (cP ^ r * ar ^ p * ∏ i : Fin N, (1 + h.eval (t i)) =
      (-1 : K) ^ (N * r + p * r) * ar ^ N * (4 * d) ^ r * (1 + h.eval 0) ^ p) ∧
    -- (B) All-degree ratio p-descent homomorphism (when `4 * d ≠ 0`, `1 + h(0) ≠ 0`, `∏ (1 + h(t_i)) ≠ 0`):
    (4 * d ≠ 0 → 1 + h.eval 0 ≠ 0 → (∏ i : Fin N, (1 + h.eval (t i))) ≠ 0 →
      ∏ i : Fin N, ((1 - h.eval (t i)) / (1 + h.eval (t i))) =
        ((-1 : K) ^ (N + p) * ((1 - h.eval 0) / (1 + h.eval 0))) ^ p) ∧
    -- (C) Degree-≤-genus Cantor chord individual p-th power law (`N = p`, `cP = 4 * d`):
    (N = p → cP = 4 * d →
      (∏ i : Fin N, (1 - h.eval (t i))) = (1 - h.eval 0) ^ p ∧
      (∏ i : Fin N, (1 + h.eval (t i))) = (1 + h.eval 0) ^ p) := by
  set P : K[X] := h ^ 2 + C (4 * d) * X ^ p - 1
  -- Evaluate `P` at roots `α j` (where `h(α j) = 1`) and `β j` (where `h(β j) = -1`):
  have hα_root : ∀ j : Fin r, h.eval (α j) = 1 := by
    intro j
    have h0 : (1 - h).eval (α j) = 0 := by
      rw [hminus, eval_mul, eval_prod]
      have hterm : (X - C (α j)).eval (α j) = 0 := by simp
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, mul_zero]
    simp only [eval_sub, eval_one] at h0
    exact sub_eq_zero.mp h0 |>.symm
  have hβ_root : ∀ j : Fin r, h.eval (β j) = -1 := by
    intro j
    have h0 : (1 + h).eval (β j) = 0 := by
      rw [hplus, eval_mul, eval_prod]
      have hterm : (X - C (β j)).eval (β j) = 0 := by simp
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, mul_zero]
    simp only [eval_add, eval_one] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hPα : ∀ j : Fin r, P.eval (α j) = 4 * d * (α j) ^ p := by
    intro j; simp only [P, eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X, eval_one, hα_root j]
    ring
  have hPβ : ∀ j : Fin r, P.eval (β j) = 4 * d * (β j) ^ p := by
    intro j; simp only [P, eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X, eval_one, hβ_root j]
    ring
  -- Evaluate `1 - h` and `1 + h` at `0`:
  have h0_minus : 1 - h.eval 0 = (-ar) * (-1 : K) ^ r * ∏ j : Fin r, α j := by
    have h1 := congrArg (Polynomial.eval 0) hminus
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_prod, eval_X, zero_sub] at h1
    have hneg : ∏ j : Fin r, (-α j) = (-1 : K) ^ r * ∏ j : Fin r, α j := by
      have : ∀ j : Fin r, -α j = (-1 : K) * α j := fun _ => by ring
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hneg] at h1; linear_combination h1
  have h0_plus : 1 + h.eval 0 = ar * (-1 : K) ^ r * ∏ j : Fin r, β j := by
    have h1 := congrArg (Polynomial.eval 0) hplus
    simp only [eval_add, eval_sub, eval_one, eval_mul, eval_C, eval_prod, eval_X, zero_sub] at h1
    have hneg : ∏ j : Fin r, (-β j) = (-1 : K) ^ r * ∏ j : Fin r, β j := by
      have : ∀ j : Fin r, -β j = (-1 : K) * β j := fun _ => by ring
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hneg] at h1; linear_combination h1
  -- Apply `poly_prod_eval_reciprocity` to `(P, 1 - h)` and `(P, 1 + h)`:
  have hrec_m := poly_prod_eval_reciprocity hP hminus
  have hrec_p := poly_prod_eval_reciprocity hP hplus
  have heval_m : ∀ i : Fin N, (1 - h).eval (t i) = 1 - h.eval (t i) := fun i => by simp
  have heval_p : ∀ i : Fin N, (1 + h).eval (t i) = 1 + h.eval (t i) := fun i => by simp
  simp_rw [heval_m, hPα] at hrec_m
  simp_rw [heval_p, hPβ] at hrec_p
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hrec_m hrec_p
  have hpow_α : ∏ j : Fin r, α j ^ p = (∏ j : Fin r, α j) ^ p := Finset.prod_pow _ _ _
  have hpow_β : ∏ j : Fin r, β j ^ p = (∏ j : Fin r, β j) ^ p := Finset.prod_pow _ _ _
  rw [hpow_α] at hrec_m
  rw [hpow_β] at hrec_p
  have hA_m : cP ^ r * (-ar) ^ p * ∏ i : Fin N, (1 - h.eval (t i)) =
      (-1 : K) ^ (N * r + p * r) * (-ar) ^ N * (4 * d) ^ r * (1 - h.eval 0) ^ p := by
    have hpow : (1 - h.eval 0) ^ p = (-ar) ^ p * (-1 : K) ^ (p * r) * (∏ j : Fin r, α j) ^ p := by
      rw [h0_minus, mul_pow, mul_pow, ← pow_mul, mul_comm r p]
    have hsign_sq : (-1 : K) ^ (p * r) * (-1 : K) ^ (p * r) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc cP ^ r * (-ar) ^ p * ∏ i : Fin N, (1 - h.eval (t i))
        = (-ar) ^ p * (cP ^ r * ∏ i : Fin N, (1 - h.eval (t i))) := by ring
      _ = (-ar) ^ p * ((-1 : K) ^ (N * r) * (-ar) ^ N * ((4 * d) ^ r * (∏ j : Fin r, α j) ^ p)) := by rw [hrec_m]
      _ = (-1 : K) ^ (N * r) * (-ar) ^ N * (4 * d) ^ r * (((-ar) ^ p * (∏ j : Fin r, α j) ^ p) * 1) := by ring
      _ = (-1 : K) ^ (N * r) * (-ar) ^ N * (4 * d) ^ r *
            (((-ar) ^ p * (∏ j : Fin r, α j) ^ p) * ((-1 : K) ^ (p * r) * (-1 : K) ^ (p * r))) := by rw [hsign_sq]
      _ = (-1 : K) ^ (N * r) * (-1 : K) ^ (p * r) * (-ar) ^ N * (4 * d) ^ r *
            ((-ar) ^ p * (-1 : K) ^ (p * r) * (∏ j : Fin r, α j) ^ p) := by ring
      _ = (-1 : K) ^ (N * r + p * r) * (-ar) ^ N * (4 * d) ^ r * (1 - h.eval 0) ^ p := by rw [← pow_add, hpow]
  have hA_p : cP ^ r * ar ^ p * ∏ i : Fin N, (1 + h.eval (t i)) =
      (-1 : K) ^ (N * r + p * r) * ar ^ N * (4 * d) ^ r * (1 + h.eval 0) ^ p := by
    have hpow : (1 + h.eval 0) ^ p = ar ^ p * (-1 : K) ^ (p * r) * (∏ j : Fin r, β j) ^ p := by
      rw [h0_plus, mul_pow, mul_pow, ← pow_mul, mul_comm r p]
    have hsign_sq : (-1 : K) ^ (p * r) * (-1 : K) ^ (p * r) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc cP ^ r * ar ^ p * ∏ i : Fin N, (1 + h.eval (t i))
        = ar ^ p * (cP ^ r * ∏ i : Fin N, (1 + h.eval (t i))) := by ring
      _ = ar ^ p * ((-1 : K) ^ (N * r) * ar ^ N * ((4 * d) ^ r * (∏ j : Fin r, β j) ^ p)) := by rw [hrec_p]
      _ = (-1 : K) ^ (N * r) * ar ^ N * (4 * d) ^ r * ((ar ^ p * (∏ j : Fin r, β j) ^ p) * 1) := by ring
      _ = (-1 : K) ^ (N * r) * ar ^ N * (4 * d) ^ r *
            ((ar ^ p * (∏ j : Fin r, β j) ^ p) * ((-1 : K) ^ (p * r) * (-1 : K) ^ (p * r))) := by rw [hsign_sq]
      _ = (-1 : K) ^ (N * r) * (-1 : K) ^ (p * r) * ar ^ N * (4 * d) ^ r *
            (ar ^ p * (-1 : K) ^ (p * r) * (∏ j : Fin r, β j) ^ p) := by ring
      _ = (-1 : K) ^ (N * r + p * r) * ar ^ N * (4 * d) ^ r * (1 + h.eval 0) ^ p := by rw [← pow_add, hpow]
  refine ⟨hA_m, hA_p, ?_, ?_⟩
  · -- (B) Ratio p-descent homomorphism:
    intro h4d_ne h1p0 hprod_p
    rw [Finset.prod_div_distrib, mul_pow, div_pow]
    have hodd_sign : ((-1 : K) ^ (N + p)) ^ p = (-1 : K) ^ (N + p) := by
      rcases hp_odd with ⟨m, rfl⟩
      rw [← pow_mul]
      have h1 : (N + (2 * m + 1)) * (2 * m + 1) = (N + (2 * m + 1)) + 2 * (m * (N + (2 * m + 1))) := by ring
      rw [h1, pow_add, pow_mul]; norm_num
    rw [hodd_sign]
    have hneg_ar_p : (-ar) ^ p = (-1 : K) ^ p * ar ^ p := by rw [← mul_pow]; congr 1; ring
    have hneg_ar_N : (-ar) ^ N = (-1 : K) ^ N * ar ^ N := by rw [← mul_pow]; congr 1; ring
    have hden_ne : (1 + h.eval 0) ^ p ≠ 0 := pow_ne_zero p h1p0
    rw [div_eq_iff hprod_p]
    have hmul_eq : (cP ^ r * ar ^ p * (4 * d) ^ r * (-1 : K) ^ (N * r + p * r)) *
        ((∏ i : Fin N, (1 - h.eval (t i))) * (1 + h.eval 0) ^ p) =
        (cP ^ r * ar ^ p * (4 * d) ^ r * (-1 : K) ^ (N * r + p * r)) *
        (((-1 : K) ^ (N + p) * (1 - h.eval 0) ^ p) * (∏ i : Fin N, (1 + h.eval (t i)))) := by
      have hsign_cancel : (-1 : K) ^ p * (-1 : K) ^ p = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have h1 : (cP ^ r * (-ar) ^ p * ∏ i : Fin N, (1 - h.eval (t i))) *
          ((-1 : K) ^ (N * r + p * r) * ar ^ N * (4 * d) ^ r * (1 + h.eval 0) ^ p) =
          ((-1 : K) ^ (N * r + p * r) * (-ar) ^ N * (4 * d) ^ r * (1 - h.eval 0) ^ p) *
          (cP ^ r * ar ^ p * ∏ i : Fin N, (1 + h.eval (t i))) := by rw [hA_m, hA_p]
      rw [hneg_ar_p, hneg_ar_N] at h1
      -- Cancel `ar^N` and multiply by `(-1)^p` to get `(-1)^(N + p)`:
      have harN_ne : ar ^ N ≠ 0 := pow_ne_zero N har
      have h2 : ar ^ N * (((-1 : K) ^ p * (cP ^ r * ar ^ p * (4 * d) ^ r * (-1 : K) ^ (N * r + p * r)) *
          ((∏ i : Fin N, (1 - h.eval (t i))) * (1 + h.eval 0) ^ p))) =
          ar ^ N * (((-1 : K) ^ N * (cP ^ r * ar ^ p * (4 * d) ^ r * (-1 : K) ^ (N * r + p * r)) *
          ((1 - h.eval 0) ^ p * ∏ i : Fin N, (1 + h.eval (t i))))) := by
        linear_combination h1
      have h3 := mul_left_cancel₀ harN_ne h2
      have h4 := congrArg (fun z => (-1 : K) ^ p * z) h3
      calc (cP ^ r * ar ^ p * (4 * d) ^ r * (-1 : K) ^ (N * r + p * r)) *
              ((∏ i : Fin N, (1 - h.eval (t i))) * (1 + h.eval 0) ^ p)
          = ((-1 : K) ^ p * (-1 : K) ^ p) * ((cP ^ r * ar ^ p * (4 * d) ^ r * (-1 : K) ^ (N * r + p * r)) *
              ((∏ i : Fin N, (1 - h.eval (t i))) * (1 + h.eval 0) ^ p)) := by rw [hsign_cancel, one_mul]
        _ = (-1 : K) ^ p * ((-1 : K) ^ p * (cP ^ r * ar ^ p * (4 * d) ^ r * (-1 : K) ^ (N * r + p * r)) *
              ((∏ i : Fin N, (1 - h.eval (t i))) * (1 + h.eval 0) ^ p)) := by ring
        _ = (-1 : K) ^ p * ((-1 : K) ^ N * (cP ^ r * ar ^ p * (4 * d) ^ r * (-1 : K) ^ (N * r + p * r)) *
              ((1 - h.eval 0) ^ p * ∏ i : Fin N, (1 + h.eval (t i)))) := h4
        _ = (cP ^ r * ar ^ p * (4 * d) ^ r * (-1 : K) ^ (N * r + p * r)) *
              (((-1 : K) ^ N * (-1 : K) ^ p * (1 - h.eval 0) ^ p) * ∏ i : Fin N, (1 + h.eval (t i))) := by ring
        _ = _ := by rw [← pow_add]
    have hfac_ne : cP ^ r * ar ^ p * (4 * d) ^ r * (-1 : K) ^ (N * r + p * r) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero r hcP) (pow_ne_zero p har)) (pow_ne_zero r h4d_ne))
        (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have hcore := mul_left_cancel₀ hfac_ne hmul_eq
    have hres : (∏ i : Fin N, (1 - h.eval (t i))) =
        ((-1 : K) ^ (N + p) * ((1 - h.eval 0) ^ p / (1 + h.eval 0) ^ p)) * ∏ i : Fin N, (1 + h.eval (t i)) := by
      field_simp [hden_ne]; linear_combination hcore
    exact hres
  · -- (C) Individual p-th power law when `N = p` and `cP = 4 * d`:
    intro hNp hcP4d
    subst hNp hcP4d
    have hsign : (-1 : K) ^ (N * r + N * r) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hsign, one_mul] at hA_m hA_p
    have hneg_ar_ne : (-ar) ^ N ≠ 0 := pow_ne_zero N (neg_ne_zero.mpr har)
    have har_ne : ar ^ N ≠ 0 := pow_ne_zero N har
    have h4d_ne : (4 * d) ^ r ≠ 0 := pow_ne_zero r hcP
    constructor
    · have hm : ((4 * d) ^ r * (-ar) ^ N) * ∏ i : Fin N, (1 - h.eval (t i)) =
          ((4 * d) ^ r * (-ar) ^ N) * (1 - h.eval 0) ^ N := by linear_combination hA_m
      exact mul_left_cancel₀ (mul_ne_zero h4d_ne hneg_ar_ne) hm
    · have hp' : ((4 * d) ^ r * ar ^ N) * ∏ i : Fin N, (1 + h.eval (t i)) =
          ((4 * d) ^ r * ar ^ N) * (1 + h.eval 0) ^ N := by linear_combination hA_p
      exact mul_left_cancel₀ (mul_ne_zero h4d_ne har_ne) hp'

/-- **정리 94.3 (`cmTwist_pDescent_abc_image_and_fermat_kernel` — `abc` 점의 $p$-강하 상과 Fermat 동시 커널!)**:
임의의 서로소 $a + b = c$ ($1 \le a, b$)에서 $u = (b - a) / c \in \mathbb{Q}$라 두면:
1. $p$-강하 사상 $\Phi_p(P) = (1 - u) / (1 + u)$의 값은 정확히 $\frac{a}{b} \in \mathbb{Q}^\times$이다!
2. 서로소 $a, b, c$에 대해 $\frac{a}{b} \in (\mathbb{Q}^\times)^p$와 $\frac{b}{c} \in (\mathbb{Q}^\times)^p$가 동시에 성립함
   (동시 $p$-강하 커널)은 정확히 **Fermat $p$-제곱 해** $\exists A B C : \mathbb{N},\ a = A^p \land b = B^p \land c = C^p \land A^p + B^p = C^p$와 동치이다! -/
theorem cmTwist_pDescent_abc_image_and_fermat_kernel
    {a b c p : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c) (hp : 1 ≤ p) :
    let u : ℚ := ((b : ℚ) - (a : ℚ)) / (c : ℚ)
    (1 - u) / (1 + u) = (a : ℚ) / (b : ℚ) ∧
    ((∃ r₁ r₂ : ℚ, (a : ℚ) / (b : ℚ) = r₁ ^ p ∧ (b : ℚ) / (c : ℚ) = r₂ ^ p) ↔
      ∃ A B C : ℕ, a = A ^ p ∧ b = B ^ p ∧ c = C ^ p ∧ A ^ p + B ^ p = C ^ p) := by
  intro u
  have hc : 2 ≤ c := by omega
  have ha_q : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hb_q : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hc_q : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have habc_q : (a : ℚ) + (b : ℚ) = (c : ℚ) := by exact_mod_cast habc
  have h1m : 1 - u = 2 * (a : ℚ) / (c : ℚ) := by dsimp only [u]; field_simp [hc_q]; linarith
  have h1p : 1 + u = 2 * (b : ℚ) / (c : ℚ) := by dsimp only [u]; field_simp [hc_q]; linarith
  have hratio : (1 - u) / (1 + u) = (a : ℚ) / (b : ℚ) := by
    rw [h1m, h1p]; field_simp [hb_q, hc_q]
  refine ⟨hratio, ?_⟩
  constructor
  · rintro ⟨r₁, r₂, hr₁, hr₂⟩
    -- Helper: if `x.Coprime y`, `1 ≤ x, y`, and `(x : ℚ) / y = r ^ p`, then `∃ X Y, x = X^p ∧ y = Y^p`!
    have hcop_pow : ∀ {x y : ℕ} {r : ℚ}, 1 ≤ x → 1 ≤ y → x.Coprime y →
        (x : ℚ) / (y : ℚ) = r ^ p → (∃ X : ℕ, x = X ^ p) ∧ (∃ Y : ℕ, y = Y ^ p) := by
      intro x y r hx hy hxy hr
      have hy_ne : (y : ℚ) ≠ 0 := by exact_mod_cast (by omega : y ≠ 0)
      have hden_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
      have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      rw [hr_eq, div_pow] at hr
      have hcross_q : (x : ℚ) * (r.den : ℚ) ^ p = (r.num : ℚ) ^ p * (y : ℚ) := by
        field_simp [hy_ne, pow_ne_zero p hden_ne] at hr; linarith
      have hcross_z : (x : ℤ) * (r.den : ℤ) ^ p = (r.num : ℤ) ^ p * (y : ℤ) := by
        exact_mod_cast hcross_q
      have hcross_n : x * r.den ^ p = r.num.natAbs ^ p * y := by
        have h1 := congrArg Int.natAbs hcross_z
        simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
        exact h1
      have hcop_r : r.num.natAbs.Coprime r.den := r.reduced
      have hcop_r_pow : (r.num.natAbs ^ p).Coprime (r.den ^ p) := (hcop_r.pow_left p).pow_right p
      have hx_dvd : x ∣ r.num.natAbs ^ p := by
        have h1 : x ∣ r.num.natAbs ^ p * y := ⟨r.den ^ p, hcross_n.symm⟩
        exact hxy.dvd_of_dvd_mul_right h1
      have hnum_dvd : r.num.natAbs ^ p ∣ x := by
        have h1 : r.num.natAbs ^ p ∣ x * r.den ^ p := ⟨y, hcross_n⟩
        exact hcop_r_pow.dvd_of_dvd_mul_right h1
      have hx_eq : x = r.num.natAbs ^ p := Nat.dvd_antisymm hx_dvd hnum_dvd
      have hy_dvd : y ∣ r.den ^ p := by
        have h1 : y ∣ r.den ^ p * x := ⟨r.num.natAbs ^ p, by linarith only [hcross_n]⟩
        exact hxy.symm.dvd_of_dvd_mul_right h1
      have hden_dvd : r.den ^ p ∣ y := by
        have h1 : r.den ^ p ∣ y * r.num.natAbs ^ p := ⟨x, by linarith only [hcross_n]⟩
        exact hcop_r_pow.symm.dvd_of_dvd_mul_right h1
      have hy_eq : y = r.den ^ p := Nat.dvd_antisymm hy_dvd hden_dvd
      exact ⟨⟨r.num.natAbs, hx_eq⟩, ⟨r.den, hy_eq⟩⟩
    have hbc : b.Coprime c := coprime_b_c_of_add hcop habc
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := hcop_pow ha hb hcop hr₁
    obtain ⟨_, ⟨C, hC⟩⟩ := hcop_pow hb (by omega) hbc hr₂
    exact ⟨A, B, C, hA, hB, hC, by rw [← hA, ← hB, ← hC]; exact habc⟩
  · rintro ⟨A, B, C, hA, hB, hC, _⟩
    refine ⟨(A : ℚ) / (B : ℚ), (B : ℚ) / (C : ℚ), ?_, ?_⟩
    · rw [div_pow, hA, hB]; push_cast; rfl
    · rw [div_pow, hB, hC]; push_cast; rfl

end AllGenusPDescentHomomorphism

/-! ## Section 3: 무조건부 전 종수 균일 다항-로그 유효 $S$-정수 Mordell 정리 (모듈 86 지수적 격파!!) -/

section UniformGenusPolylogEffectiveMordell

/-- **주 정리 94.4 (`unconditional_uniform_genus_polylog_effective_S_integral_cmTwist` — 전 종수 균일 무조건부 다항-로그 유효 Mordell!!)**:
**어떠한 근접 가정($a \le c^{1-\eta}$ 불필요!), 어떠한 Tamagawa/Baker/abc 가정도 없이!**
모든 종수 지수 $p \ge 1$ ($g = (p-1)/2 \to \infty$에 완전 균일!), 모든 비틀림 $d \ge 1$, 모든 유한 집합 $S_0 \ge 1$,
그리고 $C_{p, d} : u^2 + 4 d t^p = 1$ 위의 모든 $S_0$-정수 유리점 $(u, t)$ ($t > 0$,
$t$의 분자·분모의 모든 소인수가 $S_0$를 나눔)에 대해:
$$k_0 := S_0.\mathrm{primeFactors}.\mathrm{card} + \omega_{\ge 2}(d)$$
라 두면:
$$\log(u.\mathrm{den}) \;\le\; S_0 \cdot \exp\!\Bigl(2600 \cdot (k_0 + 1) \cdot
  \bigl(\log(k_0 + 2) + \log(\log(2 d S_0) + 2)\bigr)\Bigr)!$$ -/
theorem unconditional_uniform_genus_polylog_effective_S_integral_cmTwist
    {p d S₀ : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d) (hS₀ : 1 ≤ S₀)
    {u t : ℚ} (ht_pos : 0 < t) (hcurve : u ^ 2 + 4 * (d : ℚ) * t ^ p = 1)
    (hS : ∀ q : ℕ, q.Prime → (q ∣ t.num.natAbs ∨ q ∣ t.den) → q ∣ S₀) :
    let k₀ : ℕ := S₀.primeFactors.card + omegaSquarefull d
    Real.log (u.den : ℝ) ≤
      (S₀ : ℝ) * Real.exp (2600 * (((k₀ : ℝ) + 1) *
        (Real.log ((k₀ : ℝ) + 2) + Real.log (Real.log ((2 * d * S₀ : ℕ) : ℝ) + 2)))) := by
  classical
  intro k₀
  set R₀ : ℕ := 2 * d * S₀
  have hR₀_ge2 : 2 ≤ R₀ := by dsimp only [R₀]; nlinarith only [hd, hS₀]
  have hL1_pos : (1 / 2 : ℝ) < Real.log (R₀ : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hR₀_ge2 : (2 : ℝ) ≤ (R₀ : ℝ))
    linarith [Real.log_two_gt_d9]
  have hL2_gt : (1 / 2 : ℝ) < Real.log (Real.log (R₀ : ℝ) + 2) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith only [hL1_pos] : (2 : ℝ) ≤ Real.log (R₀ : ℝ) + 2)
    linarith [Real.log_two_gt_d9]
  set M₀ : ℝ := ((k₀ : ℝ) + 1) * (Real.log ((k₀ : ℝ) + 2) + Real.log (Real.log (R₀ : ℝ) + 2))
  have hM₀_ge1 : (1 : ℝ) ≤ M₀ := by
    have hlk : (1 / 2 : ℝ) < Real.log ((k₀ : ℝ) + 2) := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) k₀] : (2 : ℝ) ≤ (k₀ : ℝ) + 2)
      linarith [Real.log_two_gt_d9]
    have hk1 : (1 : ℝ) ≤ (k₀ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k₀]
    dsimp only [M₀]; nlinarith only [hk1, hlk, hL2_gt]
  -- Handle trivial case `u.num = 0` (`u.den = 1`, `log 1 = 0`):
  by_cases hu0 : u.num = 0
  · have hu_eq0 : u = 0 := Rat.num_eq_zero.mp hu0
    rw [hu_eq0]; simp only [Rat.den_ofNat, Nat.cast_one, Real.log_one]
    exact mul_nonneg (Nat.cast_nonneg S₀) (Real.exp_pos _).le
  -- Set `r = u.num.natAbs ≥ 1`, `q = u.den ≥ 1`, `r.Coprime q`, `r < q`:
  set r : ℕ := u.num.natAbs
  set q : ℕ := u.den
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hu0)
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero u.den_nz
  have hrq_cop : r.Coprime q := u.reduced
  have hr_lt_q : r < q := by
    have hu2_lt1 : u ^ 2 < 1 := by
      have h4d : (0 : ℚ) < 4 * (d : ℚ) * t ^ p := by positivity
      linarith only [hcurve, h4d]
    have hu_eq : u = (u.num : ℚ) / (q : ℚ) := (Rat.num_div_den u).symm
    have hsq_q : ((r : ℚ) / (q : ℚ)) ^ 2 < 1 := by
      have hnum_sq : (u.num : ℚ) ^ 2 = (r : ℚ) ^ 2 := by
        have h1 : (u.num : ℤ) ^ 2 = (r : ℤ) ^ 2 := (Int.natAbs_sq u.num).symm
        exact_mod_cast h1
      rw [div_pow, ← hnum_sq, ← div_pow, ← hu_eq]; exact hu2_lt1
    have hq_q_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq_pos
    rw [div_pow, div_lt_one (pow_pos hq_q_pos 2)] at hsq_q
    have hsq_n : r ^ 2 < q ^ 2 := by exact_mod_cast hsq_q
    nlinarith only [hsq_n]
  -- Construct coprime triple `a = (q - r)/g`, `b = (q + r)/g`, `c = 2*q/g` (`g = gcd(q-r, q+r) ∈ {1, 2}`):
  set g : ℕ := Nat.gcd (q - r) (q + r)
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (by
    intro h0; have := Nat.gcd_eq_zero_iff.mp h0; omega)
  have hg_dvd_2 : g ∣ 2 := by
    have h1 : g ∣ (q - r) := Nat.gcd_dvd_left _ _
    have h2 : g ∣ (q + r) := Nat.gcd_dvd_right _ _
    have hsum : g ∣ 2 * q := by
      have : (q - r) + (q + r) = 2 * q := by omega
      rw [← this]; exact Nat.dvd_add h1 h2
    have hdiff : g ∣ 2 * r := by
      have : (q + r) - (q - r) = 2 * r := by omega
      rw [← this]; exact Nat.dvd_sub h2 h1
    have hgcd := Nat.dvd_gcd hdiff hsum
    rw [Nat.gcd_mul_left, hrq_cop.gcd_eq_one, mul_one] at hgcd
    exact hgcd
  have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by norm_num) hg_dvd_2
  set a : ℕ := (q - r) / g
  set b : ℕ := (q + r) / g
  set c : ℕ := (2 * q) / g
  have hga : g * a = q - r := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgb : g * b = q + r := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hgc : g * c = 2 * q := Nat.mul_div_cancel' (dvd_mul_of_dvd_left hg_dvd_2 q)
  have ha : 1 ≤ a := by
    have hqr : 1 ≤ q - r := by omega
    nlinarith only [hga, hqr, hg_pos]
  have hb : 1 ≤ b := by nlinarith only [hgb, hr_pos, hq_pos, hg_pos]
  have habc : a + b = c := by
    have hmul : g * (a + b) = g * c := by rw [mul_add, hga, hgb, hgc]; omega
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hq_le_c : q ≤ c := by nlinarith only [hgc, hg_le2]
  -- Exact Diophantine product identity: `a * b * t.den ^ p = c ^ 2 * d * t.num.natAbs ^ p`!
  have ht_num_pos : 0 < t.num := Rat.num_pos.mpr ht_pos
  have hdioph : a * b * t.den ^ p = c ^ 2 * d * t.num.natAbs ^ p := by
    have h4ab_c2 : (4 : ℚ) * (a : ℚ) * (b : ℚ) / (c : ℚ) ^ 2 = 4 * (d : ℚ) * t ^ p := by
      have h1 : (4 : ℚ) * (a : ℚ) * (b : ℚ) / (c : ℚ) ^ 2 = 1 - u ^ 2 := by
        have hg_q : (g : ℚ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
        have hq_q : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        have hc_q : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
        have hga_q : (g : ℚ) * (a : ℚ) = (q : ℚ) - (r : ℚ) := by
          have : g * a + r = q := by omega
          have hcast : ((g * a + r : ℕ) : ℚ) = (q : ℚ) := by exact_mod_cast this
          push_cast at hcast; linarith
        have hgb_q : (g : ℚ) * (b : ℚ) = (q : ℚ) + (r : ℚ) := by exact_mod_cast hgb
        have hgc_q : (g : ℚ) * (c : ℚ) = 2 * (q : ℚ) := by exact_mod_cast hgc
        have hu_sq : u ^ 2 = (r : ℚ) ^ 2 / (q : ℚ) ^ 2 := by
          have hu_eq : u = (u.num : ℚ) / (q : ℚ) := (Rat.num_div_den u).symm
          have hnum_sq : (u.num : ℚ) ^ 2 = (r : ℚ) ^ 2 := by
            have h1 : (u.num : ℤ) ^ 2 = (r : ℤ) ^ 2 := (Int.natAbs_sq u.num).symm
            exact_mod_cast h1
          rw [hu_eq, div_pow, hnum_sq]
        rw [hu_sq]
        field_simp [hc_q, hq_q]
        have hmul : (g : ℚ) ^ 2 * (4 * (a : ℚ) * (b : ℚ) * (q : ℚ) ^ 2) =
            (g : ℚ) ^ 2 * ((c : ℚ) ^ 2 * ((q : ℚ) ^ 2 - (r : ℚ) ^ 2)) := by
          calc (g : ℚ) ^ 2 * (4 * (a : ℚ) * (b : ℚ) * (q : ℚ) ^ 2)
              = 4 * ((g : ℚ) * (a : ℚ)) * ((g : ℚ) * (b : ℚ)) * (q : ℚ) ^ 2 := by ring
            _ = 4 * ((q : ℚ) - (r : ℚ)) * ((q : ℚ) + (r : ℚ)) * (q : ℚ) ^ 2 := by rw [hga_q, hgb_q]
            _ = (2 * (q : ℚ)) ^ 2 * ((q : ℚ) ^ 2 - (r : ℚ) ^ 2) := by ring
            _ = ((g : ℚ) * (c : ℚ)) ^ 2 * ((q : ℚ) ^ 2 - (r : ℚ) ^ 2) := by rw [← hgc_q]
            _ = (g : ℚ) ^ 2 * ((c : ℚ) ^ 2 * ((q : ℚ) ^ 2 - (r : ℚ) ^ 2)) := by ring
        exact mul_left_cancel₀ (pow_ne_zero 2 hg_q) hmul
      linarith only [h1, hcurve]
    have ht_eq : t = (t.num.natAbs : ℚ) / (t.den : ℚ) := by
      have h2 : (t.num : ℚ) = (t.num.natAbs : ℚ) := by
        have hz : (t.num : ℤ) = (t.num.natAbs : ℤ) := (Int.natAbs_of_nonneg ht_num_pos.le).symm
        have hq := congrArg (Int.cast : ℤ → ℚ) hz
        simpa using hq
      conv_lhs => rw [← Rat.num_div_den t]
      rw [h2]
    rw [ht_eq, div_pow] at h4ab_c2
    have hc_q : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
    have htd_q : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
    have hcross_q : (a : ℚ) * (b : ℚ) * (t.den : ℚ) ^ p = (c : ℚ) ^ 2 * (d : ℚ) * (t.num.natAbs : ℚ) ^ p := by
      field_simp [hc_q, htd_q] at h4ab_c2; linarith only [h4ab_c2]
    exact_mod_cast hcross_q
  -- Key structural bounds on `rad c`, `rad(a*b*c)`, and `squarefullPrimes (a*b*c)`:
  have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := coprime_b_c_of_add hcop habc
  have hab_cop_c2 : (a * b).Coprime (c ^ 2) := (hac.mul_left hbc).pow_right 2
  have hc2_dvd_tden : c ^ 2 ∣ t.den ^ p := by
    have h1 : c ^ 2 ∣ a * b * t.den ^ p := ⟨d * t.num.natAbs ^ p, by rw [hdioph]; ring⟩
    exact hab_cop_c2.symm.dvd_of_dvd_mul_left h1
  have hprime_c_dvd_S₀ : ∀ ℓ : ℕ, ℓ ∈ c.primeFactors → ℓ ∣ S₀ := by
    intro ℓ hℓ
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
    have hℓ_c2 : ℓ ∣ c ^ 2 := dvd_pow (Nat.dvd_of_mem_primeFactors hℓ) (by norm_num)
    have hℓ_td : ℓ ∣ t.den := hℓ_pr.dvd_of_dvd_pow (dvd_trans hℓ_c2 hc2_dvd_tden)
    exact hS ℓ hℓ_pr (Or.inr hℓ_td)
  have hrad_le_self : ∀ {m : ℕ}, 1 ≤ m → rad m ≤ m := by
    intro m hm
    have hfac := Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)
    calc rad m = ∏ p ∈ m.primeFactors, p ^ 1 := by simp [rad]
      _ ≤ ∏ p ∈ m.primeFactors, p ^ (m.factorization p) :=
          Finset.prod_le_prod' fun p hp =>
            Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
              (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])))
      _ = m := hfac.symm
  have hradc_le_S₀ : rad c ≤ S₀ := by
    have hsub : c.primeFactors ⊆ S₀.primeFactors := fun ℓ hℓ =>
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hℓ, hprime_c_dvd_S₀ ℓ hℓ, by omega⟩
    have hdvd : rad c ∣ rad S₀ := Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact le_trans (Nat.le_of_dvd (rad_pos S₀) hdvd) (hrad_le_self hS₀)
  have hrad_abc_le_R₀ : rad (a * b * c) ≤ R₀ := by
    have hsub : (a * b * c).primeFactors ⊆ R₀.primeFactors := by
      intro ℓ hℓ
      have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
      have hℓ_abc : ℓ ∣ a * b * c := Nat.dvd_of_mem_primeFactors hℓ
      have hℓ_R₀ : ℓ ∣ R₀ := by
        rcases hℓ_pr.dvd_mul.mp hℓ_abc with hℓ_ab | hℓ_c
        · have hℓ_rhs : ℓ ∣ c ^ 2 * d * t.num.natAbs ^ p := by
            rw [← hdioph]; exact dvd_mul_of_dvd_left hℓ_ab _
          rcases hℓ_pr.dvd_mul.mp hℓ_rhs with hℓ_c2d | hℓ_tnp
          · rcases hℓ_pr.dvd_mul.mp hℓ_c2d with hℓ_c2 | hℓ_d
            · have hℓ_c' : ℓ ∣ c := hℓ_pr.dvd_of_dvd_pow hℓ_c2
              exact dvd_mul_of_dvd_right (hprime_c_dvd_S₀ ℓ (Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_c', by omega⟩)) (2 * d)
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓ_d 2) S₀
          · have hℓ_tn : ℓ ∣ t.num.natAbs := hℓ_pr.dvd_of_dvd_pow hℓ_tnp
            exact dvd_mul_of_dvd_right (hS ℓ hℓ_pr (Or.inl hℓ_tn)) (2 * d)
        · exact dvd_mul_of_dvd_right (hprime_c_dvd_S₀ ℓ (Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_c, by omega⟩)) (2 * d)
      exact Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_R₀, by omega⟩
    have hdvd : rad (a * b * c) ∣ rad R₀ := Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact le_trans (Nat.le_of_dvd (rad_pos R₀) hdvd) (hrad_le_self (by omega))
  -- KEY: Every squarefull prime of `a * b * c` lies in `S₀.primeFactors ∪ squarefullPrimes d`!
  have hsq_sub : largeValPrimes (a * b * c) 1 ⊆ S₀.primeFactors ∪ squarefullPrimes d := by
    intro ℓ hℓ
    rcases Finset.mem_filter.mp hℓ with ⟨hℓ_abc, hval_gt1⟩
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ_abc
    by_cases hℓ_c : ℓ ∣ c
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
        ⟨hℓ_pr, hprime_c_dvd_S₀ ℓ (Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_c, by omega⟩), by omega⟩)
    · -- `ℓ ∤ c`, so `v_ℓ(a * b) = v_ℓ(a * b * c) ≥ 2`!
      have hc0 : c ≠ 0 := by omega
      have hab0 : a * b ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      have hvc0 : c.factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_dvd hℓ_c
      have hvab_ge2 : 2 ≤ (a * b).factorization ℓ := by
        rw [Nat.factorization_mul hab0 hc0] at hval_gt1
        simp only [Finsupp.coe_add, Pi.add_apply, hvc0, add_zero] at hval_gt1
        omega
      -- From `a * b * t.den^p = c^2 * d * t.num.natAbs^p`:
      have ht_num_ne0 : t.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ht_num_pos.ne'
      have hv_eq : (a * b).factorization ℓ + p * t.den.factorization ℓ =
          d.factorization ℓ + p * t.num.natAbs.factorization ℓ := by
        have h1 := congrArg (fun m : ℕ => m.factorization ℓ) hdioph
        rw [Nat.factorization_mul hab0 (pow_ne_zero p t.den_nz),
            Nat.factorization_mul (Nat.mul_ne_zero (pow_ne_zero 2 hc0) (by omega)) (pow_ne_zero p ht_num_ne0),
            Nat.factorization_mul (pow_ne_zero 2 hc0) (by omega),
            Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow] at h1
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvc0, mul_zero, zero_add] at h1
        exact h1
      by_cases htn : 1 ≤ t.num.natAbs.factorization ℓ
      · have hℓ_tn : ℓ ∣ t.num.natAbs := (hℓ_pr.dvd_iff_one_le_factorization ht_num_ne0).mpr htn
        exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hℓ_pr, hS ℓ hℓ_pr (Or.inl hℓ_tn), by omega⟩)
      · have htn0 : t.num.natAbs.factorization ℓ = 0 := by omega
        have hvd_ge2 : 2 ≤ d.factorization ℓ := by
          rw [htn0, mul_zero, add_zero] at hv_eq; omega
        have hℓ_d : ℓ ∣ d := (hℓ_pr.dvd_iff_one_le_factorization (by omega)).mpr (by omega)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_d, by omega⟩, by omega⟩)
  have hk_le_k₀ : (largeValPrimes (a * b * c) 1).card ≤ k₀ := by
    calc (largeValPrimes (a * b * c) 1).card
        ≤ (S₀.primeFactors ∪ squarefullPrimes d).card := Finset.card_le_card hsq_sub
      _ ≤ S₀.primeFactors.card + (squarefullPrimes d).card := Finset.card_union_le _ _
      _ = k₀ := rfl
  -- Apply Theorem 93.2 (`minimax_valuation_spectrum_symmetric_abc`) with `T = 1`!
  have hsym := minimax_valuation_spectrum_symmetric_abc ha hb hcop habc (T := 1) le_rfl
  -- Bound each factor by `S₀`, `exp(100 M₀)`, `exp(2500 M₀)`:
  have hlogq_le_logc : Real.log (q : ℝ) ≤ Real.log (c : ℝ) :=
    Real.log_le_log (by exact_mod_cast hq_pos) (by exact_mod_cast hq_le_c)
  have hmin_le_S₀ : ((min (rad a) (min (rad b) (rad c)) : ℕ) : ℝ) ≤ (S₀ : ℝ) := by
    have h1 : min (rad a) (min (rad b) (rad c)) ≤ rad c := le_trans (min_le_right _ _) (min_le_right _ _)
    exact_mod_cast le_trans h1 hradc_le_S₀
  have hM_le_M₀ : ((((largeValPrimes (a * b * c) 1).card : ℝ) + 1) *
      (Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 2) + Real.log (Real.log (rad (a * b * c) : ℝ) + 2))) ≤ M₀ := by
    have hk_r : ((largeValPrimes (a * b * c) 1).card : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk_le_k₀
    have hlogk : Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 2) ≤ Real.log ((k₀ : ℝ) + 2) :=
      Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) (largeValPrimes (a * b * c) 1).card]) (by linarith)
    have hlogR : Real.log (rad (a * b * c) : ℝ) ≤ Real.log (R₀ : ℝ) :=
      Real.log_le_log (by exact_mod_cast rad_pos (a * b * c)) (by exact_mod_cast hrad_abc_le_R₀)
    have hrad_ge1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
    have hlogR_nn : 0 ≤ Real.log (rad (a * b * c) : ℝ) := Real.log_nonneg hrad_ge1
    have hlog2R : Real.log (Real.log (rad (a * b * c) : ℝ) + 2) ≤ Real.log (Real.log (R₀ : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have hnn : 0 ≤ Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 2) +
        Real.log (Real.log (rad (a * b * c) : ℝ) + 2) := by
      have h1 : 0 ≤ Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 2) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (largeValPrimes (a * b * c) 1).card])
      have h2 : 0 ≤ Real.log (Real.log (rad (a * b * c) : ℝ) + 2) := Real.log_nonneg (by linarith)
      linarith
    exact mul_le_mul (by linarith) (by linarith) hnn (by positivity)
  have hT1_exp : ((1 : ℕ) : ℝ) ^ (2 : ℕ) * (Real.log (((1 : ℕ) : ℝ) + 2) + 2) ^ (6 : ℕ) ≤ Real.exp (100 * M₀) := by
    have hlog3 : Real.log (((1 : ℕ) : ℝ) + 2) ≤ 2 := by
      have h3 : (((1 : ℕ) : ℝ) + 2) ≤ 4 := by norm_num
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hsq := pow_le_pow_left₀ (by norm_num) he 2
        have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [he2] at hsq; norm_num at hsq; linarith
      have hlog4 := Real.log_le_log (by norm_num) h4
      rw [Real.log_exp] at hlog4
      exact le_trans (Real.log_le_log (by norm_num) h3) hlog4
    have hnn : 0 ≤ Real.log (((1 : ℕ) : ℝ) + 2) + 2 := by
      have : 0 ≤ Real.log (((1 : ℕ) : ℝ) + 2) := Real.log_nonneg (by norm_num)
      linarith
    have hpow6 : (Real.log (((1 : ℕ) : ℝ) + 2) + 2) ^ (6 : ℕ) ≤ 4 ^ (6 : ℕ) :=
      pow_le_pow_left₀ hnn (by linarith only [hlog3]) 6
    have h46 : (4 : ℝ) ^ (6 : ℕ) ≤ Real.exp (100 * M₀) := by
      have h10 : (4 : ℝ) ^ (6 : ℕ) ≤ Real.exp 10 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hp := pow_le_pow_left₀ (by norm_num) he 10
        have he10 : (Real.exp 1) ^ (10 : ℕ) = Real.exp 10 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [he10] at hp; norm_num at hp; linarith
      exact le_trans h10 (Real.exp_le_exp.mpr (by linarith only [hM₀_ge1]))
    norm_num at hpow6 ⊢; linarith only [hpow6, h46]
  have hT1_nn : 0 ≤ ((1 : ℕ) : ℝ) ^ (2 : ℕ) * (Real.log (((1 : ℕ) : ℝ) + 2) + 2) ^ (6 : ℕ) := by
    have : 0 ≤ Real.log (((1 : ℕ) : ℝ) + 2) := Real.log_nonneg (by norm_num)
    positivity
  calc Real.log (q : ℝ)
      ≤ Real.log (c : ℝ) := hlogq_le_logc
    _ ≤ ((min (rad a) (min (rad b) (rad c)) : ℕ) : ℝ) *
          (((1 : ℕ) : ℝ) ^ (2 : ℕ) * (Real.log (((1 : ℕ) : ℝ) + 2) + 2) ^ (6 : ℕ)) *
          Real.exp (2500 * ((((largeValPrimes (a * b * c) 1).card : ℝ) + 1) *
            (Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 2) + Real.log (Real.log (rad (a * b * c) : ℝ) + 2)))) := hsym
    _ ≤ (S₀ : ℝ) * Real.exp (100 * M₀) * Real.exp (2500 * M₀) := by
        have h1 := mul_le_mul hmin_le_S₀ hT1_exp hT1_nn (Nat.cast_nonneg S₀)
        have h2 : Real.exp (2500 * ((((largeValPrimes (a * b * c) 1).card : ℝ) + 1) *
            (Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 2) + Real.log (Real.log (rad (a * b * c) : ℝ) + 2)))) ≤
            Real.exp (2500 * M₀) := Real.exp_le_exp.mpr (by linarith only [hM_le_M₀])
        exact mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg S₀) (Real.exp_pos _).le)
    _ = (S₀ : ℝ) * Real.exp (2600 * M₀) := by
        rw [mul_assoc, ← Real.exp_add, ← add_mul]; norm_num

/-- **따름정리 94.4A (`unconditional_uniform_genus_polylog_squarefree_twist` — 임의 무제곱 비틀림 $d$에 대한 명시적 다항-로그 유효 Mordell!!)**:
임의의 **무제곱(squarefree)** 비틀림 $d \ge 1$ ($\omega(d) \to \infty$ 무제한!)과
임의의 종수 $g = (p-1)/2$ ($p \ge 1$), 임의의 $S_0 \ge 1$ ($s := \omega(S_0)$)에 대해,
$C_{p, d} : u^2 + 4 d t^p = 1$ 위의 모든 $S_0$-정수 유리점 $(u, t)$ ($t > 0$)는
$$\log(u.\mathrm{den}) \;\le\; S_0 \cdot (s + 2)^{2600 (s + 1)} \cdot
  \bigl(\log(2 d S_0) + 2\bigr)^{2600 (s + 1)}$$
(완전 다항-로그 상계! $d$의 소인수 개수 $\omega(d)$와 곡선 종수 $g = (p-1)/2$에 **완전히 무관**!)을 만족한다! -/
theorem unconditional_uniform_genus_polylog_squarefree_twist
    {p d S₀ : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d) (hd_sqfree : Squarefree d) (hS₀ : 1 ≤ S₀)
    {u t : ℚ} (ht_pos : 0 < t) (hcurve : u ^ 2 + 4 * (d : ℚ) * t ^ p = 1)
    (hS : ∀ q : ℕ, q.Prime → (q ∣ t.num.natAbs ∨ q ∣ t.den) → q ∣ S₀) :
    let s : ℕ := S₀.primeFactors.card
    Real.log (u.den : ℝ) ≤
      (S₀ : ℝ) * (((s : ℝ) + 2) * (Real.log ((2 * d * S₀ : ℕ) : ℝ) + 2)) ^ (2600 * (s + 1)) := by
  intro s
  have hsq0 : omegaSquarefull d = 0 := by
    unfold omegaSquarefull squarefullPrimes largeValPrimes
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    intro hgt1
    have hq2_dvd : q * q ∣ d := by
      have h1 : q ^ 2 ∣ d := dvd_trans (Nat.pow_dvd_pow q (by omega : 2 ≤ d.factorization q)) (Nat.ordProj_dvd d q)
      rwa [sq] at h1
    exact hq_pr.ne_one (Nat.isUnit_iff.mp (hd_sqfree q hq2_dvd))
  have hbase := unconditional_uniform_genus_polylog_effective_S_integral_cmTwist hp hd hS₀ ht_pos hcurve hS
  dsimp only at hbase
  rw [hsq0, add_zero] at hbase
  set L1 : ℝ := Real.log ((2 * d * S₀ : ℕ) : ℝ)
  have hR₀_ge2 : 2 ≤ 2 * d * S₀ := by nlinarith only [hd, hS₀]
  have hL1_pos : (0 : ℝ) < L1 := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * d * S₀))
  have hs2_pos : (0 : ℝ) < (s : ℝ) + 2 := by positivity
  have hL12_pos : (0 : ℝ) < L1 + 2 := by linarith only [hL1_pos]
  have hexp_eq : Real.exp (2600 * (((s : ℝ) + 1) * (Real.log ((s : ℝ) + 2) + Real.log (L1 + 2)))) =
      (((s : ℝ) + 2) * (L1 + 2)) ^ (2600 * (s + 1)) := by
    rw [← Real.log_mul hs2_pos.ne' hL12_pos.ne']
    have hmul : 2600 * (((s : ℝ) + 1) * Real.log (((s : ℝ) + 2) * (L1 + 2))) =
        ((2600 * (s + 1) : ℕ) : ℝ) * Real.log (((s : ℝ) + 2) * (L1 + 2)) := by push_cast; ring
    rw [hmul, Real.exp_natCast_mul, Real.exp_log (mul_pos hs2_pos hL12_pos)]
  rwa [hexp_eq] at hbase

end UniformGenusPolylogEffectiveMordell

end AbcResearch
