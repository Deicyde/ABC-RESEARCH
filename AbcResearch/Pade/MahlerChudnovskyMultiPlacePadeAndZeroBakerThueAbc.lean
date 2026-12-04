import AbcResearch.Pade.GaussChudnovskyEffectiveIrrationalityAndZeroBakerThueAbc

/-!
# 모듈 105: 1931 Mahler–1979 Chudnovsky 합성 법 다중자리(아르키메데스 + $p$-진) 파데 근사와
# 무-Baker 유효 Thue–Mahler·`abc` 거듭제곱 삼중항 경계

모듈 104(1812 Gauss–1964 Baker–1979 Chudnovsky)가 $k = c - b$가 **아르키메데스적으로 작을 때**($k \ll \sqrt{c}$)
Baker 로그 없이 유효 다항식 Thue 경계를 확립한 데 이어, 본 모듈 105에서는
**1772 Chu–Vandermonde 변환**, **1812 Gauss 미분 론스키안**, 그리고 **1931 Kurt Mahler의 비아르키메데스 파데 원리**를
임의의 합성 법(composite modulus) $M \mid k$ ($\gcd(M, n c) = 1$)에 동시에 결합하여,
$k$가 전혀 작지 않은 정반대 영역($k = M \approx c$까지!)과 두 영역이 동시에 작동하는 **혼합(hybrid) 다중자리 영역**에서
100% 무조건적이고 Baker 로그가 전혀 없는 유효 지수 경계를 `sorry` 없이 형식화한다.

## 핵심 정리 목록

1. **`padeHat_vandermonde_shifted_expansion_and_unit_bounds`** (1772 Chu–Vandermonde & 1812 Gauss 대칭 전개):
   모든 $\beta \in \mathbb{Q}$, $r \in \mathbb{N}$에 대해 정확한 다항식 항등식
   $$\hat{P}_r(\beta;\; 1 - X) \;=\; \sum_{m=0}^r \binom{r + \beta}{m}\binom{r - \beta}{r - m} X^m$$
   을 증명한다. 이로부터 $|\beta| < 1$인 모든 $\beta$와 **구간 전체** $z \in [0, 1]$ ($z \le 1/2$ 제약 없음!)에서
   $$0 \;\le\; \hat{P}_r(\beta; z) \;\le\; \binom{2 r}{r} \;\le\; 4^r$$
   및 임의의 $b, c \ge 1$에 대한 대칭 동차 경계
   $0 < c^r \hat{P}_r(\beta; (c-b)/c) \le (4 \max(b, c))^r$을 즉시 얻는다.

2. **`mahler_composite_pade_divisibility_exact`** (1931 Mahler–1979 Chudnovsky 합성 법 파데 가분성):
   - 절단 이항 다항식 $T_E(\alpha; X) := \sum_{j < E} \binom{\alpha}{j} (-X)^j$에 대해
     $X^E \mid \bigl(T_E(1/n; X)^n - (1 - X)\bigr)$ 및
     $X^{\min(2 r + 1, E)} \mid \bigl(\hat{P}_r(\alpha; X) - T_E(\alpha; X)\hat{Q}_r(\alpha; X)\bigr)$을 $\mathbb{Q}[X]$에서 정확히 증명.
   - 임의의 $n \ge 2$, $0 < b < c$, $k = c - b$, $M \mid k$, $\gcd(M, n c) = 1$, $E \ge 1$, $r \ge 0$ 및
     $\gcd(M, y) = 1$, $(\forall p\text{ 소수}, p \mid M \implies p \mid (x - y))$, $M^E \mid (b y^n - c x^n)$인 모든 $(x, y) \in \mathbb{Z}^2$에 대해
     정수 파데 값 $A_r := D_r c^r \hat{P}_r(1/n; k/c)$, $B_r := D_r c^r \hat{Q}_r(1/n; k/c)$ ($D_r = n^r \mu_{\mathrm{Ch}}(n, r)$)가
     $$M^{\min(2 r + 1,\; E)} \;\mid\; (y A_r - x B_r)$$
     을 무조건 만족함을 증명 ($p \mid \binom{2 r}{r}$인 경우 및 짝수·합성수 $M$까지 전부 포함!).

3. **`effective_mahler_chudnovsky_composite_padic_bound`** (무조건 무-Baker 합성 법 Mahler–Chudnovsky 경계):
   $A_p := \frac{M^2}{4 \Delta_{\mathrm{Ch}}(n) c} > 1$이기만 하면 ($k = c - b$가 아무리 커도, 심지어 $b = 1, c = M + 1$에서도!)
   모든 해 $(x, y, E)$ ($|x| + |y| \ge 1$)에 대해
   $$A_p^{E / 2} \;\le\; M \sqrt{4 \Delta_{\mathrm{Ch}}(n) c} \cdot (|x| + |y|), \qquad
     M^E \;\le\; \Bigl(M \sqrt{4 \Delta_{\mathrm{Ch}}(n) c} \cdot (|x| + |y|)\Bigr)^{\frac{2 \log M}{\log A_p}}.$$

4. **`effective_hybrid_multiplace_repulsion_dichotomy`** (아르키메데스 + $p$-진 혼합 다중자리 배척 이분법):
   $2 k \le c$, $M \mid k$, $\gcd(M, n c) = 1$, $A_{\mathrm{hyb}} := \frac{2 b^2 M^2}{\Delta_{\mathrm{Ch}}(n) c k^2} > 1$일 때
   (모듈 104의 $k < \sqrt{c}$ 장벽을 돌파하여 $k = M \le c/2$까지 작동!),
   $r := \lfloor \log(6 y / (n M)) / \log A_{\mathrm{hyb}} \rfloor + 1$에 대해 **둘 중 하나**가 반드시 성립한다:
   - (소 $p$-진 경우) $E \le 2 r + 2$, 즉 $M^E$의 명시적 다항식 상계, 또는
   - (초-Roth 동시 배척) $E \ge 2 r + 3$이면
     $$\frac{M}{2} \cdot \left(\frac{M^2}{4 \Delta_{\mathrm{Ch}}(n) c}\right)^{r + 1} \;\le\; \bigl|y (b / c)^{1 / n} - x\bigr|$$
     (특히 $M^2 \ge 4 \Delta_{\mathrm{Ch}}(n) c$이면 $|y (b / c)^{1/n} - x| \ge M / 2$!).

5. **`effective_zeroBaker_abc_thueMahler_power_bound`** (`abc` 거듭제곱 삼중항 & 순수 Thue–Mahler 유효 경계):
   - $A + B = C$ 형태의 서로소 `abc` 삼중항 $A = b y^n$, $C = c x^n$, $B = M^E m_0$에 대해
     $M^E \le \bigl(2 M \sqrt{4 \Delta_{\mathrm{Ch}}(n) c} \cdot C^{1/n}\bigr)^{\frac{2 \log M}{\log A_p}}$ (점근 지수 $2/n$!).
   - 순수 Thue–Mahler 방정식 $|b y^n - c x^n| = M^E$ ($n \ge 3$, $A_{\mathrm{hyb}} > 1$, $M^2 \ge 4 \Delta_{\mathrm{Ch}}(n) c$,
     $\mu_p := \frac{2 \log M}{\log A_p} < n - 1$)의 큰-$E$ 영역($E \ge 2 r + 3$)에서는 $y$ 자체가 명시적 무-Baker 상수로 유계!
-/

namespace AbcResearch.MahlerChudnovskyMultiPlacePadeAndZeroBakerThueAbc

open AbcResearch
open AbcResearch.GaussChudnovskyEffectiveIrrationalityAndZeroBakerThueAbc

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]

private lemma eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma one_le_chudnovskyBase {n : ℕ} (hn : 1 ≤ n) : 1 ≤ chudnovskyBase n := by
  dsimp only [chudnovskyBase]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpr1 : (1 : ℝ) ≤ ∏ pr ∈ n.primeFactors, (pr : ℝ) ^ ((1 : ℝ) / ((pr : ℝ) - 1)) := by
    have hgen : ∀ s : Finset ℕ, (∀ pr ∈ s, pr.Prime) →
        1 ≤ ∏ pr ∈ s, (pr : ℝ) ^ ((1 : ℝ) / ((pr : ℝ) - 1)) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert pr t hpr ih =>
        rw [Finset.prod_insert hpr]
        have hpp : pr.Prime := hs pr (Finset.mem_insert_self pr t)
        have h1 : (1 : ℝ) ≤ (pr : ℝ) ^ ((1 : ℝ) / ((pr : ℝ) - 1)) :=
          Real.one_le_rpow (by exact_mod_cast hpp.one_le) (by
            have h2p : (2 : ℝ) ≤ (pr : ℝ) := by exact_mod_cast hpp.two_le
            have hsub : (0 : ℝ) < (pr : ℝ) - 1 := by linarith
            positivity)
        have h2 := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
        nlinarith
    exact hgen n.primeFactors fun _ h => Nat.prime_of_mem_primeFactors h
  nlinarith

private lemma four_le_four_mul_chudnovskyBase {n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) :
    4 ≤ 4 * chudnovskyBase n * (c : ℝ) := by
  have h1 : (1 : ℝ) ≤ chudnovskyBase n := one_le_chudnovskyBase hn
  have h2 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have h3 : (1 : ℝ) * 1 ≤ chudnovskyBase n * (c : ℝ) := mul_le_mul h1 h2 (by positivity) (by positivity)
  linarith

/-! ## 제1부: 1772 Chu–Vandermonde 항등식 & $\hat{P}_r(\beta; 1 - X)$ 양의 전개 & 전 구간 $[0, 1]$ 유계 -/

/-- 일반화 Chu–Vandermonde 항등식 ($\mathbb{Q}$ 위에서 모든 $d \in \mathbb{N}$):
    $\sum_{t=0}^d \binom{x}{t} \binom{y}{d - t} = \binom{x + y}{d}$. -/
lemma genBinom_chu_vandermonde (x y : ℚ) :
    ∀ d : ℕ, ∑ t ∈ Finset.range (d + 1), genBinom x t * genBinom y (d - t) =
      genBinom (x + y) d := by
  intro d
  induction d generalizing x with
  | zero => simp [genBinom]
  | succ d ih =>
    -- Prove by induction on `d` using polynomial-like identity or directly via `x`?
    -- Wait: Pascal on `x + 1`: check `d = d + 1` via derivative/Vandermonde?
    -- Better: multiply both sides by `(d + 1 : ℚ)` and use `genBinom_mul_succ`!
    have hd1 : ((d : ℚ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hd1
    rw [genBinom_mul_succ]
    -- `((d + 1) * ∑_{t=0}^{d+1} C(x, t) C(y, d+1-t))`
    -- Split `d + 1 = t + (d + 1 - t)` inside the sum!
    have hsplit : ((d : ℚ) + 1) *
        ∑ t ∈ Finset.range (d + 2), genBinom x t * genBinom y (d + 1 - t) =
        ∑ t ∈ Finset.range (d + 2),
          ((t : ℚ) * genBinom x t * genBinom y (d + 1 - t) +
            genBinom x t * (((d + 1 - t : ℕ) : ℚ) * genBinom y (d + 1 - t))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htle : t ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hcast : ((t : ℚ) + ((d + 1 - t : ℕ) : ℚ)) = (d : ℚ) + 1 := by
        have hnat : t + (d + 1 - t) = d + 1 := Nat.add_sub_of_le htle
        exact_mod_cast hnat
      calc ((d : ℚ) + 1) * (genBinom x t * genBinom y (d + 1 - t))
          = ((t : ℚ) + ((d + 1 - t : ℕ) : ℚ)) * (genBinom x t * genBinom y (d + 1 - t)) := by
              rw [hcast]
        _ = (t : ℚ) * genBinom x t * genBinom y (d + 1 - t) +
              genBinom x t * (((d + 1 - t : ℕ) : ℚ) * genBinom y (d + 1 - t)) := by ring
    rw [hsplit, Finset.sum_add_distrib]
    -- First sum: `t = 0` vanishes, shift `t = k + 1` (`k ∈ range (d + 1)`):
    have hsum1 : ∑ t ∈ Finset.range (d + 2), (t : ℚ) * genBinom x t * genBinom y (d + 1 - t) =
        ∑ k ∈ Finset.range (d + 1), (x - (k : ℚ)) * genBinom x k * genBinom y (d - k) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : d + 1 - (k + 1) = d - k := by omega
      rw [hsub, Nat.cast_add, Nat.cast_one, genBinom_mul_succ]
    -- Second sum: `t = d + 1` vanishes, keep `k ∈ range (d + 1)`:
    have hsum2 : ∑ t ∈ Finset.range (d + 2),
          genBinom x t * (((d + 1 - t : ℕ) : ℚ) * genBinom y (d + 1 - t)) =
        ∑ k ∈ Finset.range (d + 1), genBinom x k * ((y - ((d - k : ℕ) : ℚ)) * genBinom y (d - k)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : d + 1 - k = (d - k) + 1 := by omega
      rw [hsub, Nat.cast_add, Nat.cast_one, genBinom_mul_succ]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    have hcomb : ∑ k ∈ Finset.range (d + 1),
          ((x - (k : ℚ)) * genBinom x k * genBinom y (d - k) +
            genBinom x k * ((y - ((d - k : ℕ) : ℚ)) * genBinom y (d - k))) =
        (x + y - (d : ℚ)) * ∑ k ∈ Finset.range (d + 1), genBinom x k * genBinom y (d - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcast : (k : ℚ) + ((d - k : ℕ) : ℚ) = (d : ℚ) := by
        exact_mod_cast Nat.add_sub_of_le hkle
      linear_combination -(genBinom x k * genBinom y (d - k)) * hcast
    rw [hcomb, ih x]

/-- 일반화 이항계수의 곱 결합 법칙:
    $\binom{x}{m} \binom{m}{j} = \binom{x}{j} \binom{x - j}{m - j}$ ($j \le m$). -/
lemma genBinom_mul_choose (x : ℚ) {j m : ℕ} (hjm : j ≤ m) :
    genBinom x m * (m.choose j : ℚ) = genBinom x j * genBinom (x - (j : ℚ)) (m - j) := by
  unfold genBinom
  have hprod : ∏ i ∈ Finset.range m, (x - (i : ℚ)) =
      (∏ i ∈ Finset.range j, (x - (i : ℚ))) *
      (∏ i ∈ Finset.range (m - j), (x - (j : ℚ) - (i : ℚ))) := by
    have hsplit := Finset.prod_range_add (fun i => x - (i : ℚ)) j (m - j)
    rw [Nat.add_sub_of_le hjm] at hsplit
    rw [hsplit]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    push_cast; ring
  have hch : (m.choose j : ℚ) * (j.factorial : ℚ) * ((m - j).factorial : ℚ) = (m.factorial : ℚ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hjm
    exact_mod_cast hnat
  have hjf : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hmjf : ((m - j).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m - j)
  have hmf : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [hprod]
  field_simp [hjf, hmjf, hmf]
  linear_combination (∏ i ∈ Finset.range j, (x - (i : ℚ))) *
    (∏ i ∈ Finset.range (m - j), (x - (j : ℚ) - (i : ℚ))) * hch

/-- 자연수 $n \in \mathbb{N}$에서의 `genBinom (n : ℚ) k = (n.choose k : ℚ)`. -/
lemma genBinom_natCast (n k : ℕ) : genBinom (n : ℚ) k = (n.choose k : ℚ) := by
  induction k with
  | zero => simp [genBinom]
  | succ k ih =>
    have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hk1
    rw [genBinom_mul_succ, ih]
    by_cases hkn : k ≤ n
    · have hnat : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := by
        have h1 := Nat.choose_succ_right_eq n k
        linarith
      have hq : (n.choose (k + 1) : ℚ) * ((k : ℚ) + 1) =
          (n.choose k : ℚ) * ((n - k : ℕ) : ℚ) := by exact_mod_cast hnat
      rw [Nat.cast_sub hkn] at hq
      linarith
    · have h1 : n.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2 : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h1, h2]

/-- $|\beta| < 1$이고 $m \le r$일 때 $\binom{r + \beta}{m} > 0$. -/
lemma genBinom_pos_of_abs_lt_one {β : ℚ} (hβ1 : -1 < β) (r m : ℕ) (hmr : m ≤ r) :
    0 < genBinom ((r : ℚ) + β) m := by
  unfold genBinom
  apply div_pos
  · apply Finset.prod_pos
    intro i hi
    have hil : i < m := Finset.mem_range.mp hi
    have hir : (i : ℚ) ≤ (r : ℚ) - 1 := by
      have : i + 1 ≤ r := by omega
      have hq : (i : ℚ) + 1 ≤ (r : ℚ) := by exact_mod_cast this
      linarith
    linarith
  · exact_mod_cast Nat.factorial_pos m

/-- **정리 105.1 (`padeHat_vandermonde_shifted_expansion_and_unit_bounds` — 1772 Chu–Vandermonde 대칭 전개 & 전 구간 $[0, 1]$ 유계)**:
1. **정확한 대칭 다항식 항등식** (모든 $\beta \in \mathbb{Q}$, $r \in \mathbb{N}$):
   $$\hat{P}_r(\beta; 1 - X) \;=\; \sum_{m=0}^r \binom{r + \beta}{m}\binom{r - \beta}{r - m} X^m.$$
2. **전 구간 $[0, 1]$ 양수·단위 상계** ($-1 < \beta < 1$, 모든 $z \in [0, 1]$, $z \le 1/2$ 제약 없음!):
   $$0 \;\le\; \hat{P}_r(\beta; z) \;\le\; \binom{2 r}{r} \;\le\; 4^r.$$
3. **대칭 동차 경계** ($-1 < \beta < 1$, 모든 양의 정수 $b, c \ge 1$):
   $$0 \;<\; c^r \cdot \hat{P}_r\!\left(\beta;\; \frac{c - b}{c}\right) \;\le\; \binom{2 r}{r} \cdot (\max b\;c)^r \;\le\; (4 \cdot \max b\;c)^r.$$ -/
theorem padeHat_vandermonde_shifted_expansion_and_unit_bounds :
    (∀ (β : ℚ) (r : ℕ),
      (padeHat β r).comp (1 - Polynomial.X) =
        ∑ m ∈ Finset.range (r + 1),
          Polynomial.C (genBinom ((r : ℚ) + β) m * genBinom ((r : ℚ) - β) (r - m)) *
            Polynomial.X ^ m) ∧
    (∀ (β : ℚ), -1 < β → β < 1 → ∀ (r : ℕ) (z : ℚ), 0 ≤ z → z ≤ 1 →
      0 ≤ Polynomial.eval z (padeHat β r) ∧
      Polynomial.eval z (padeHat β r) ≤ ((2 * r).choose r : ℚ) ∧
      Polynomial.eval z (padeHat β r) ≤ (4 : ℚ) ^ r) ∧
    (∀ (β : ℚ), -1 < β → β < 1 → ∀ (r b c : ℕ), 1 ≤ b → 1 ≤ c →
      0 < (c : ℚ) ^ r * Polynomial.eval (((c : ℚ) - (b : ℚ)) / (c : ℚ)) (padeHat β r) ∧
      (c : ℚ) ^ r * Polynomial.eval (((c : ℚ) - (b : ℚ)) / (c : ℚ)) (padeHat β r) ≤
        ((2 * r).choose r : ℚ) * ((max b c : ℕ) : ℚ) ^ r) := by
  -- 1. Prove exact polynomial identity via substituting `X ↦ 1 - X` (equivalently `padeHat β r = RHS.comp (1 - X)`)
  have hexp : ∀ (β : ℚ) (r : ℕ),
      (padeHat β r).comp (1 - Polynomial.X) =
        ∑ m ∈ Finset.range (r + 1),
          Polynomial.C (genBinom ((r : ℚ) + β) m * genBinom ((r : ℚ) - β) (r - m)) *
            Polynomial.X ^ m := by
    intro β r
    -- Equivalently prove `padeHat β r = (∑ m, C (c_m) * X^m).comp (1 - X)`, then compose with `1 - X`!
    have hcomp_id : (1 - Polynomial.X : Polynomial ℚ).comp (1 - Polynomial.X) = Polynomial.X := by
      simp [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
    suffices hrev :
        (∑ m ∈ Finset.range (r + 1),
          Polynomial.C (genBinom ((r : ℚ) + β) m * genBinom ((r : ℚ) - β) (r - m)) *
            Polynomial.X ^ m).comp (1 - Polynomial.X) = padeHat β r by
      rw [← hrev, Polynomial.comp_assoc, hcomp_id, Polynomial.comp_X]
    rw [Polynomial.sum_comp]
    have hterm : ∀ m ∈ Finset.range (r + 1),
        (Polynomial.C (genBinom ((r : ℚ) + β) m * genBinom ((r : ℚ) - β) (r - m)) *
          Polynomial.X ^ m).comp (1 - Polynomial.X) =
        ∑ j ∈ Finset.range (m + 1),
          Polynomial.C (genBinom ((r : ℚ) + β) m * genBinom ((r : ℚ) - β) (r - m) *
            (m.choose j : ℚ) * (-1 : ℚ) ^ j) * Polynomial.X ^ j := by
      intro m _
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      have hbin : (1 - Polynomial.X : Polynomial ℚ) ^ m =
          ∑ j ∈ Finset.range (m + 1),
            Polynomial.C ((m.choose j : ℚ) * (-1 : ℚ) ^ j) * Polynomial.X ^ j := by
        rw [sub_eq_add_neg, add_comm, add_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_eq_natCast,
          show (-1 : Polynomial ℚ) ^ j = Polynomial.C ((-1 : ℚ) ^ j) by simp]
        rw [Polynomial.C_mul]
        ring
      rw [hbin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← Polynomial.C_mul]
      congr 2; ring
    rw [Finset.sum_congr rfl hterm]
    -- Swap sums over `0 ≤ j ≤ m ≤ r`!
    have hswap :
        ∑ m ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (m + 1),
          Polynomial.C (genBinom ((r : ℚ) + β) m * genBinom ((r : ℚ) - β) (r - m) *
            (m.choose j : ℚ) * (-1 : ℚ) ^ j) * Polynomial.X ^ j =
        ∑ j ∈ Finset.range (r + 1),
          (∑ t ∈ Finset.range (r - j + 1),
            Polynomial.C (genBinom ((r : ℚ) + β) (j + t) * genBinom ((r : ℚ) - β) (r - (j + t)) *
              ((j + t).choose j : ℚ) * (-1 : ℚ) ^ j)) * Polynomial.X ^ j := by
      -- Compare coefficients of every `k : ℕ`!
      ext k
      simp only [coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hkr : k ≤ r
      · have hk_mem : k ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
        -- RHS collapses to the single term `j = k`!
        have hrhs : ∑ j ∈ Finset.range (r + 1),
            ((∑ t ∈ Finset.range (r - j + 1),
              Polynomial.C (genBinom ((r : ℚ) + β) (j + t) * genBinom ((r : ℚ) - β) (r - (j + t)) *
                ((j + t).choose j : ℚ) * (-1 : ℚ) ^ j)) * Polynomial.X ^ j).coeff k =
            ∑ t ∈ Finset.range (r - k + 1),
              genBinom ((r : ℚ) + β) (k + t) * genBinom ((r : ℚ) - β) (r - (k + t)) *
                ((k + t).choose k : ℚ) * (-1 : ℚ) ^ k := by
          rw [Finset.sum_eq_single k]
          · rw [Finset.sum_mul, coeff_finset_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one]
          · intro j _ hjk
            rw [Finset.sum_mul, coeff_finset_sum]
            refine Finset.sum_eq_zero fun t _ => ?_
            simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hjk, ite_false, mul_zero]
          · intro hnot; exact absurd hk_mem hnot
        have hlhs : ∑ m ∈ Finset.range (r + 1),
            ∑ j ∈ Finset.range (m + 1),
              genBinom ((r : ℚ) + β) m * genBinom ((r : ℚ) - β) (r - m) *
                (m.choose j : ℚ) * (-1 : ℚ) ^ j * (if k = j then 1 else 0) =
            ∑ m ∈ (Finset.range (r + 1)).filter (fun m => k ≤ m),
              genBinom ((r : ℚ) + β) m * genBinom ((r : ℚ) - β) (r - m) *
                (m.choose k : ℚ) * (-1 : ℚ) ^ k := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hkm : k ≤ m
          · rw [if_pos hkm, Finset.sum_eq_single k]
            · simp
            · intro j _ hjk; simp [Ne.symm hjk]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · rw [if_neg hkm]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hkj : k ≠ j := by omega
            simp [hkj]
        rw [hlhs, hrhs]
        -- Bijection `t ↦ k + t` from `range (r - k + 1)` to `(range (r + 1)).filter (k ≤ ·)`!
        symm
        refine Finset.sum_nbij (fun t => k + t) ?_ ?_ ?_ ?_
        · intro t ht
          have ht' : t ≤ r - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        · intro t₁ _ t₂ _ h; dsimp only at h; omega
        · intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hmr, hkm⟩
          have hmr' : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmr)
          exact ⟨m - k, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro t _; simp
      · -- `k > r`: both sides are `0`!
        have hl0 : ∑ m ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (m + 1),
            genBinom ((r : ℚ) + β) m * genBinom ((r : ℚ) - β) (r - m) *
              (m.choose j : ℚ) * (-1 : ℚ) ^ j * (if k = j then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun j hj => ?_
          have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hkj : k ≠ j := by omega
          simp [hkj]
        have hr0 : ∑ j ∈ Finset.range (r + 1),
            ((∑ t ∈ Finset.range (r - j + 1),
              Polynomial.C (genBinom ((r : ℚ) + β) (j + t) * genBinom ((r : ℚ) - β) (r - (j + t)) *
                ((j + t).choose j : ℚ) * (-1 : ℚ) ^ j)) * Polynomial.X ^ j).coeff k = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hkj : k ≠ j := by omega
          rw [Finset.sum_mul, coeff_finset_sum]
          refine Finset.sum_eq_zero fun t _ => ?_
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hkj, ite_false, mul_zero]
        rw [hl0, hr0]
    rw [hswap]
    unfold padeHat
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    congr 1
    rw [← map_sum]
    congr 1
    -- Apply `genBinom_mul_choose` and `genBinom_chu_vandermonde`!
    have hinner : ∑ t ∈ Finset.range (r - j + 1),
        genBinom ((r : ℚ) + β) (j + t) * genBinom ((r : ℚ) - β) (r - (j + t)) *
          ((j + t).choose j : ℚ) * (-1 : ℚ) ^ j =
        genBinom ((r : ℚ) + β) j * (-1 : ℚ) ^ j *
          ∑ t ∈ Finset.range (r - j + 1),
            genBinom ((r : ℚ) + β - (j : ℚ)) t * genBinom ((r : ℚ) - β) ((r - j) - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hmc := genBinom_mul_choose ((r : ℚ) + β) (show j ≤ j + t by omega)
      rw [show j + t - j = t by omega] at hmc
      have hsub : r - (j + t) = r - j - t := by omega
      rw [hsub]
      linear_combination genBinom ((r : ℚ) - β) (r - j - t) * (-1 : ℚ) ^ j * hmc
    rw [hinner, genBinom_chu_vandermonde]
    have hadd : (r : ℚ) + β - (j : ℚ) + ((r : ℚ) - β) = ((2 * r - j : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega : j ≤ 2 * r)]
      push_cast; ring
    rw [hadd, genBinom_natCast]
    have hsym : (2 * r - j).choose (r - j) = (2 * r - j).choose r := by
      have := Nat.choose_symm (show r ≤ 2 * r - j by omega)
      rw [show 2 * r - j - r = r - j by omega] at this
      exact this
    rw [hsym]
    ring
  -- 2. Deduce `0 ≤ P̂_r(β; z) ≤ C(2r, r) ≤ 4^r` for ALL `z ∈ [0, 1]` and `-1 < β < 1`!
  have hunit : ∀ (β : ℚ), -1 < β → β < 1 → ∀ (r : ℕ) (z : ℚ), 0 ≤ z → z ≤ 1 →
      0 ≤ Polynomial.eval z (padeHat β r) ∧
      Polynomial.eval z (padeHat β r) ≤ ((2 * r).choose r : ℚ) ∧
      Polynomial.eval z (padeHat β r) ≤ (4 : ℚ) ^ r := by
    intro β hβ1 hβ2 r z hz0 hz1
    have hu0 : 0 ≤ 1 - z := by linarith
    have hu1 : 1 - z ≤ 1 := by linarith
    have heval : Polynomial.eval z (padeHat β r) =
        ∑ m ∈ Finset.range (r + 1),
          genBinom ((r : ℚ) + β) m * genBinom ((r : ℚ) - β) (r - m) * (1 - z) ^ m := by
      have h := congrArg (Polynomial.eval (1 - z)) (hexp β r)
      rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
        show 1 - (1 - z) = z by ring, eval_finset_sum] at h
      simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using h
    have hcoeff_pos : ∀ m ∈ Finset.range (r + 1),
        0 < genBinom ((r : ℚ) + β) m * genBinom ((r : ℚ) - β) (r - m) := by
      intro m hm
      have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h1 := genBinom_pos_of_abs_lt_one hβ1 r m hmr
      have h2 := genBinom_pos_of_abs_lt_one (show -1 < -β by linarith) r (r - m) (Nat.sub_le r m)
      simpa [sub_eq_add_neg] using mul_pos h1 h2
    have hnn : 0 ≤ Polynomial.eval z (padeHat β r) := by
      rw [heval]
      exact Finset.sum_nonneg fun m hm => mul_nonneg (hcoeff_pos m hm).le (pow_nonneg hu0 m)
    have hle_ch : Polynomial.eval z (padeHat β r) ≤ ((2 * r).choose r : ℚ) := by
      rw [heval]
      calc ∑ m ∈ Finset.range (r + 1),
              genBinom ((r : ℚ) + β) m * genBinom ((r : ℚ) - β) (r - m) * (1 - z) ^ m
          ≤ ∑ m ∈ Finset.range (r + 1),
              genBinom ((r : ℚ) + β) m * genBinom ((r : ℚ) - β) (r - m) * (1 : ℚ) ^ m := by
            refine Finset.sum_le_sum fun m hm =>
              mul_le_mul_of_nonneg_left (by simpa using pow_le_one₀ hu0 hu1) (hcoeff_pos m hm).le
        _ = ∑ m ∈ Finset.range (r + 1),
              genBinom ((r : ℚ) + β) m * genBinom ((r : ℚ) - β) (r - m) := by simp
        _ = genBinom (((r : ℚ) + β) + ((r : ℚ) - β)) r := genBinom_chu_vandermonde _ _ r
        _ = ((2 * r).choose r : ℚ) := by
            rw [show ((r : ℚ) + β) + ((r : ℚ) - β) = ((2 * r : ℕ) : ℚ) by push_cast; ring,
              genBinom_natCast]
    have hch4 : ((2 * r).choose r : ℚ) ≤ (4 : ℚ) ^ r := by
      have h1 : (2 * r).choose r ≤ 2 ^ (2 * r) := by
        have hsum := Nat.sum_range_choose (2 * r)
        have hmem : r ∈ Finset.range (2 * r + 1) := Finset.mem_range.mpr (by omega)
        exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem) hsum.le
      have h2 : (2 ^ (2 * r) : ℕ) = 4 ^ r := by rw [pow_mul]; norm_num
      rw [h2] at h1
      exact_mod_cast h1
    exact ⟨hnn, hle_ch, le_trans hle_ch hch4⟩
  -- 3. Symmetric homogeneous bound for ALL `b, c ≥ 1`!
  have hhom : ∀ (β : ℚ), -1 < β → β < 1 → ∀ (r b c : ℕ), 1 ≤ b → 1 ≤ c →
      0 < (c : ℚ) ^ r * Polynomial.eval (((c : ℚ) - (b : ℚ)) / (c : ℚ)) (padeHat β r) ∧
      (c : ℚ) ^ r * Polynomial.eval (((c : ℚ) - (b : ℚ)) / (c : ℚ)) (padeHat β r) ≤
        ((2 * r).choose r : ℚ) * ((max b c : ℕ) : ℚ) ^ r := by
    intro β hβ1 hβ2 r b c hb hc
    have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
    have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
    have hcQ_pos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
    have hz_eq : 1 - ((c : ℚ) - (b : ℚ)) / (c : ℚ) = (b : ℚ) / (c : ℚ) := by
      field_simp [hcQ]; ring
    have heval : (c : ℚ) ^ r * Polynomial.eval (((c : ℚ) - (b : ℚ)) / (c : ℚ)) (padeHat β r) =
        ∑ m ∈ Finset.range (r + 1),
          genBinom ((r : ℚ) + β) m * genBinom ((r : ℚ) - β) (r - m) *
            (b : ℚ) ^ m * (c : ℚ) ^ (r - m) := by
      have h := congrArg (Polynomial.eval ((b : ℚ) / (c : ℚ))) (hexp β r)
      rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
        show 1 - (b : ℚ) / (c : ℚ) = ((c : ℚ) - (b : ℚ)) / (c : ℚ) by field_simp [hcQ],
        eval_finset_sum] at h
      rw [h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hc_split : (c : ℚ) ^ r = (c : ℚ) ^ (r - m) * (c : ℚ) ^ m := by
        rw [← pow_add]; congr 1; omega
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [div_pow, hc_split]
      field_simp [hcQ]
    have hcoeff_pos : ∀ m ∈ Finset.range (r + 1),
        0 < genBinom ((r : ℚ) + β) m * genBinom ((r : ℚ) - β) (r - m) := by
      intro m hm
      have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h1 := genBinom_pos_of_abs_lt_one hβ1 r m hmr
      have h2 := genBinom_pos_of_abs_lt_one (show -1 < -β by linarith) r (r - m) (Nat.sub_le r m)
      simpa [sub_eq_add_neg] using mul_pos h1 h2
    rw [heval]
    refine ⟨?_, ?_⟩
    · apply Finset.sum_pos
      · intro m hm
        exact mul_pos (mul_pos (hcoeff_pos m hm) (pow_pos hbQ m)) (pow_pos hcQ_pos (r - m))
      · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
    · have hb_le : (b : ℚ) ≤ ((max b c : ℕ) : ℚ) := by exact_mod_cast le_max_left b c
      have hc_le : (c : ℚ) ≤ ((max b c : ℕ) : ℚ) := by exact_mod_cast le_max_right b c
      calc ∑ m ∈ Finset.range (r + 1),
              genBinom ((r : ℚ) + β) m * genBinom ((r : ℚ) - β) (r - m) *
                (b : ℚ) ^ m * (c : ℚ) ^ (r - m)
          ≤ ∑ m ∈ Finset.range (r + 1),
              genBinom ((r : ℚ) + β) m * genBinom ((r : ℚ) - β) (r - m) *
                ((max b c : ℕ) : ℚ) ^ r := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            have hpow_le : (b : ℚ) ^ m * (c : ℚ) ^ (r - m) ≤ ((max b c : ℕ) : ℚ) ^ r := by
              have h1 : (b : ℚ) ^ m ≤ ((max b c : ℕ) : ℚ) ^ m := pow_le_pow_left₀ hbQ.le hb_le m
              have h2 : (c : ℚ) ^ (r - m) ≤ ((max b c : ℕ) : ℚ) ^ (r - m) :=
                pow_le_pow_left₀ hcQ_pos.le hc_le (r - m)
              have hmul := mul_le_mul h1 h2 (pow_nonneg hcQ_pos.le _) (by positivity)
              rw [← pow_add, Nat.add_sub_of_le hmr] at hmul
              exact hmul
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hpow_le (hcoeff_pos m hm).le
        _ = (∑ m ∈ Finset.range (r + 1),
              genBinom ((r : ℚ) + β) m * genBinom ((r : ℚ) - β) (r - m)) *
              ((max b c : ℕ) : ℚ) ^ r := by rw [Finset.sum_mul]
        _ = ((2 * r).choose r : ℚ) * ((max b c : ℕ) : ℚ) ^ r := by
            rw [genBinom_chu_vandermonde,
              show ((r : ℚ) + β) + ((r : ℚ) - β) = ((2 * r : ℕ) : ℚ) by push_cast; ring,
              genBinom_natCast]
  exact ⟨hexp, hunit, hhom⟩

/-! ## 제2부: 절단 이항 다항식 $T_E$의 정확한 차수-$E$ 멱근성·차수-$(2r+1)$ 파데 합동 및 합성 법 Mahler 가분성 -/

/-- 절단 이항 다항식 $T_N(\alpha; X) := \sum_{j < N} \binom{\alpha}{j} (-X)^j \in \mathbb{Q}[X]$. -/
noncomputable def truncBinom (α : ℚ) (N : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range N, Polynomial.C (genBinom α j * (-1 : ℚ) ^ j) * Polynomial.X ^ j

lemma truncBinom_coeff (α : ℚ) (N k : ℕ) :
    (truncBinom α N).coeff k = if k < N then genBinom α k * (-1 : ℚ) ^ k else 0 := by
  unfold truncBinom
  rw [coeff_finset_sum]
  by_cases hk : k < N
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one]
    · intro j _ hjk
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hjk, ite_false, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : k ≠ j := by have := Finset.mem_range.mp hj; omega
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjk, ite_false, mul_zero]

/-- 절단 이항 다항식 미분방정식: $k + 1 < N$인 모든 $k$에서
    $\bigl((1 - X) T_N'(\alpha; X) + \alpha T_N(\alpha; X)\bigr).\mathrm{coeff}\;k = 0$! -/
lemma truncBinom_ode_coeff_zero (α : ℚ) (N k : ℕ) (hk : k + 1 < N) :
    ((1 - Polynomial.X) * (truncBinom α N).derivative +
      Polynomial.C α * truncBinom α N).coeff k = 0 := by
  have h1 : ((1 - Polynomial.X) * (truncBinom α N).derivative).coeff k =
      ((truncBinom α N).derivative).coeff k -
        (Polynomial.X * (truncBinom α N).derivative).coeff k := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub]
  rw [Polynomial.coeff_add, h1, Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
  rcases k with _ | k'
  · simp only [Polynomial.coeff_X_mul_zero, sub_zero, Nat.cast_zero, zero_add,
      truncBinom_coeff, if_pos hk, if_pos (show 0 < N by omega)]
    have hmul := genBinom_mul_succ α 0
    simp only [Nat.cast_zero, zero_add, sub_zero, pow_zero, pow_one, one_mul, mul_one] at hmul ⊢
    linarith
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    simp only [truncBinom_coeff, if_pos hk, if_pos (show k' + 1 < N by omega)]
    have hmul := genBinom_mul_succ α (k' + 1)
    have hpow : (-1 : ℚ) ^ (k' + 1 + 1) = -((-1 : ℚ) ^ (k' + 1)) := by rw [pow_succ]; ring
    rw [hpow]
    push_cast at hmul ⊢
    linear_combination -((-1 : ℚ) ^ (k' + 1)) * hmul

/-- 정확한 다항식 $n$-제곱근 합동: 모든 $n \ge 1$, $E \ge 1$ 및 $k < E$에 대해
    $\bigl(T_E(1/n; X)^n - (1 - X)\bigr).\mathrm{coeff}\;k = 0$! -/
lemma truncBinom_pow_sub_coeff_zero {n : ℕ} (hn : 0 < n) (E : ℕ) (hE : 1 ≤ E) :
    ∀ k < E, ((truncBinom ((1 : ℚ) / (n : ℚ)) E) ^ n - (1 - Polynomial.X)).coeff k = 0 := by
  set α : ℚ := (1 : ℚ) / (n : ℚ)
  set T : Polynomial ℚ := truncBinom α E
  set G : Polynomial ℚ := T ^ n - (1 - Polynomial.X)
  have hG0 : G.coeff 0 = 0 := by
    have hT0 : T.coeff 0 = 1 := by simp [T, truncBinom_coeff, if_pos (show 0 < E by omega), genBinom]
    have hTn0 : (T ^ n).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero,
        hT0, one_pow]
    simp [G, hTn0]
  -- Key ODE: `(1 - X) * G' + G = n * T^(n-1) * ((1 - X) * T' + (1/n) * T)` vanishes for all `j < E - 1`!
  have hode_G : ∀ j, j + 1 < E → ((1 - Polynomial.X) * G.derivative + G).coeff j = 0 := by
    intro j hj
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have hG' : G.derivative = Polynomial.C (n : ℚ) * T ^ (n - 1) * T.derivative + 1 := by
      dsimp only [G]
      rw [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_one, Polynomial.derivative_X]
      simp only [Polynomial.C_eq_natCast, zero_sub, sub_neg_eq_add]
    have hcomb : (1 - Polynomial.X) * G.derivative + G =
        Polynomial.C (n : ℚ) * T ^ (n - 1) *
          ((1 - Polynomial.X) * T.derivative + Polynomial.C α * T) := by
      rw [hG']
      have hTn : T ^ n = T ^ (n - 1) * T := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      have hnα : Polynomial.C (n : ℚ) * Polynomial.C α = 1 := by
        rw [← map_mul]; dsimp only [α]; field_simp [hnQ]; simp
      dsimp only [G]
      calc (1 - Polynomial.X) * (Polynomial.C (n : ℚ) * T ^ (n - 1) * T.derivative + 1) +
            (T ^ n - (1 - Polynomial.X))
          = Polynomial.C (n : ℚ) * T ^ (n - 1) * ((1 - Polynomial.X) * T.derivative) +
              (Polynomial.C (n : ℚ) * Polynomial.C α) * (T ^ (n - 1) * T) := by
            rw [hnα, one_mul, hTn]; ring
        _ = Polynomial.C (n : ℚ) * T ^ (n - 1) *
              ((1 - Polynomial.X) * T.derivative + Polynomial.C α * T) := by ring
    rw [hcomb, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hb_le : ab.2 ≤ j := by
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      omega
    rw [truncBinom_ode_coeff_zero α E ab.2 (by omega), mul_zero]
  intro k hk
  induction k with
  | zero => exact hG0
  | succ k ih =>
    have hkj : k + 1 < E := hk
    have hcoeff := hode_G k hkj
    have hprev : G.coeff k = 0 := ih (by omega)
    have h1 : ((1 - Polynomial.X) * G.derivative).coeff k =
        G.derivative.coeff k - (Polynomial.X * G.derivative).coeff k := by
      rw [sub_mul, one_mul, Polynomial.coeff_sub]
    rw [Polynomial.coeff_add, h1, Polynomial.coeff_derivative, hprev, add_zero] at hcoeff
    rcases k with _ | k'
    · simp only [Polynomial.coeff_X_mul_zero, sub_zero, Nat.cast_zero, zero_add, mul_one] at hcoeff
      exact hcoeff
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, ih (by omega)] at hcoeff
      simp only [zero_mul, sub_zero] at hcoeff
      have hne : ((k' : ℚ) + 1 + 1) ≠ 0 := by positivity
      push_cast at hcoeff
      exact (mul_eq_zero.mp hcoeff).resolve_right hne

/-- 정확한 차수-$\min(2r+1, E)$ 파데 다항식 합동:
    모든 $\alpha \in \mathbb{Q}$, $r \in \mathbb{N}$, $E \ge 1$ 및 $k < \min(2 r + 1, E)$에 대해
    $\bigl(\hat{P}_r(\alpha; X) - T_E(\alpha; X) \cdot \hat{Q}_r(\alpha; X)\bigr).\mathrm{coeff}\;k = 0$! -/
lemma padeHat_sub_truncBinom_mul_coeff_zero (α : ℚ) (r E : ℕ) (hE : 1 ≤ E) :
    ∀ k < min (2 * r + 1) E,
      (padeHat α r - truncBinom α E * padeHat (-α) r).coeff k = 0 := by
  -- Prove for unscaled `R := padeP α r - truncBinom α E * padeQ α r`, then multiply by `C ((2r).choose r)`!
  set T : Polynomial ℚ := truncBinom α E
  set P : Polynomial ℚ := padeP α r
  set Q : Polynomial ℚ := padeQ α r
  set R : Polynomial ℚ := P - T * Q
  have hP0 : P.coeff 0 = 1 := by
    have h := congrArg (fun f => f.coeff 0) (padeHat_eq_choose_mul_padeP α r)
    simp only [Polynomial.coeff_C_mul] at h
    have hhat0 : (padeHat α r).coeff 0 = ((2 * r).choose r : ℚ) := by
      unfold padeHat
      rw [coeff_finset_sum, Finset.sum_eq_single 0]
      · simp [genBinom]
      · intro j _ hj0; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hj0]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) hnot
    rw [hhat0] at h
    have hch_ne : ((2 * r).choose r : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show r ≤ 2 * r by omega)).ne'
    exact mul_left_cancel₀ hch_ne (by simpa [P] using h.symm)
  have hQ0 : Q.coeff 0 = 1 := by
    have h := congrArg (fun f => f.coeff 0) (padeHat_neg_eq_choose_mul_padeQ α r)
    simp only [Polynomial.coeff_C_mul] at h
    have hhat0 : (padeHat (-α) r).coeff 0 = ((2 * r).choose r : ℚ) := by
      unfold padeHat
      rw [coeff_finset_sum, Finset.sum_eq_single 0]
      · simp [genBinom]
      · intro j _ hj0; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hj0]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) hnot
    rw [hhat0] at h
    have hch_ne : ((2 * r).choose r : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show r ≤ 2 * r by omega)).ne'
    exact mul_left_cancel₀ hch_ne (by simpa [Q] using h.symm)
  have hR0 : R.coeff 0 = 0 := by
    have hT0 : T.coeff 0 = 1 := by simp [T, truncBinom_coeff, if_pos (show 0 < E by omega), genBinom]
    rw [show R.coeff 0 = P.coeff 0 - (T * Q).coeff 0 from Polynomial.coeff_sub _ _ 0,
      Polynomial.mul_coeff_zero, hP0, hT0, hQ0]
    ring
  -- Key differential identity from `pade_diff_wronskian_all_deg`:
  -- `(1 - X) * (R' * Q - R * Q') + α * R * Q = (2r+1)*κ_r*X^(2r) - Q^2 * ((1 - X) * T' + α * T)`!
  have hode_R : ∀ j, j < 2 * r → j + 1 < E →
      ((1 - Polynomial.X) * (R.derivative * Q - R * Q.derivative) +
        Polynomial.C α * R * Q).coeff j = 0 := by
    intro j hjr hjE
    have hW := pade_diff_wronskian_all_deg α r
    have hR' : R.derivative = P.derivative - (T.derivative * Q + T * Q.derivative) := by
      dsimp only [R]; rw [Polynomial.derivative_sub, Polynomial.derivative_mul]
    have halg : (1 - Polynomial.X) * (R.derivative * Q - R * Q.derivative) +
          Polynomial.C α * R * Q =
        ((1 - Polynomial.X) * (P.derivative * Q - P * Q.derivative) +
          Polynomial.C α * P * Q) -
        Q * Q * ((1 - Polynomial.X) * T.derivative + Polynomial.C α * T) := by
      rw [hR']; dsimp only [R]; ring
    rw [halg, hW, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      if_neg (by omega : j ≠ 2 * r), mul_zero, zero_sub, neg_eq_zero, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hb_le : ab.2 ≤ j := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab; omega
    rw [truncBinom_ode_coeff_zero α E ab.2 (by omega), mul_zero]
  -- Clean strong induction on `k < min (2 * r + 1) E`:
  have hR_strong : ∀ k < min (2 * r + 1) E, R.coeff k = 0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      rcases k with _ | k'
      · exact hR0
      · have hk'r : k' < 2 * r := by omega
        have hk'E : k' + 1 < E := by omega
        have hprev : ∀ j ≤ k', R.coeff j = 0 := fun j hj => ih j (by omega) (by omega)
        have hode := hode_R k' hk'r hk'E
        -- In `((1 - X) * (R' * Q - R * Q') + C α * R * Q).coeff k'`, every term vanishes EXCEPT `(R' * Q).coeff k' = (k' + 1) * R.coeff (k' + 1) * Q.coeff 0`!
        have hRQ0 : ∀ (F : Polynomial ℚ) (m : ℕ), m ≤ k' → (R * F).coeff m = 0 := by
          intro F m hm
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun ab hab => ?_
          have ha : ab.1 ≤ k' := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab; omega
          rw [hprev ab.1 ha, zero_mul]
        have hR'Q_lt : ∀ m < k', (R.derivative * Q).coeff m = 0 := by
          intro m hm
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun ab hab => ?_
          have ha : ab.1 + 1 ≤ k' := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab; omega
          rw [Polynomial.coeff_derivative, hprev (ab.1 + 1) ha, zero_mul, zero_mul]
        have hR'Q_eq : (R.derivative * Q).coeff k' = R.coeff (k' + 1) * ((k' : ℚ) + 1) := by
          rw [Polynomial.coeff_mul, Finset.sum_eq_single (k', 0)]
          · rw [Polynomial.coeff_derivative, hQ0, mul_one]
          · intro ab hab hne
            have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
            have ha : ab.1 < k' := by
              by_contra hge
              have hae : ab.1 = k' := by omega
              have hbe : ab.2 = 0 := by omega
              exact hne (Prod.ext hae hbe)
            rw [Polynomial.coeff_derivative, hprev (ab.1 + 1) (by omega), zero_mul, zero_mul]
          · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero k')) hnot
        have hX_vanish : (Polynomial.X * (R.derivative * Q - R * Q.derivative)).coeff k' = 0 := by
          rcases k' with _ | k''
          · exact Polynomial.coeff_X_mul_zero _
          · rw [Polynomial.coeff_X_mul, Polynomial.coeff_sub, hR'Q_lt k'' (by omega),
              hRQ0 Q.derivative k'' (by omega), sub_zero]
        have hterm1 : ((1 - Polynomial.X) * (R.derivative * Q - R * Q.derivative)).coeff k' =
            R.coeff (k' + 1) * ((k' : ℚ) + 1) := by
          rw [sub_mul, one_mul, Polynomial.coeff_sub, hX_vanish, sub_zero,
            Polynomial.coeff_sub, hR'Q_eq, hRQ0 Q.derivative k' le_rfl, sub_zero]
        have hterm2 : (Polynomial.C α * R * Q).coeff k' = 0 := by
          rw [mul_assoc, Polynomial.coeff_C_mul, hRQ0 Q k' le_rfl, mul_zero]
        rw [Polynomial.coeff_add, hterm1, hterm2, add_zero] at hode
        have hne : ((k' : ℚ) + 1) ≠ 0 := by positivity
        exact (mul_eq_zero.mp hode).resolve_right hne
  intro k hk
  have hscale : padeHat α r - truncBinom α E * padeHat (-α) r =
      Polynomial.C (((2 * r).choose r : ℚ)) * R := by
    rw [padeHat_eq_choose_mul_padeP, padeHat_neg_eq_choose_mul_padeQ]
    dsimp only [R, P, Q]; ring
  rw [hscale, Polynomial.coeff_C_mul, hR_strong k hk, mul_zero]

/-- $D_N = n^N \mu_{\mathrm{Ch}}(n, N)$의 소인수는 오직 $n$의 소인수뿐이므로 $\gcd(M, n) = 1 \implies \gcd(D_N, M) = 1$. -/
lemma coprime_chudnovsky_scale_of_coprime {n M : ℕ} (hn : 0 < n) (hMn : M.Coprime n) (N : ℕ) :
    (n ^ N * chudnovskyMul n N).Coprime M := by
  refine Nat.Coprime.mul_left (hMn.symm.pow_left N) ?_
  dsimp only [chudnovskyMul]
  refine Nat.Coprime.prod_left fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hcop : p.Coprime M := (Nat.Coprime.coprime_dvd_left hpn hMn.symm)
  exact hcop.pow_left _

/-- `genBinom (1 / n) j`의 Chudnovsky 정수화: $j \le N$이면 $n^N \mu_{\mathrm{Ch}}(n, N) \cdot \binom{1/n}{j} \in \mathbb{Z}$. -/
lemma chudnovsky_scale_mul_genBinom_isInt {n : ℕ} (hn : 0 < n) {j N : ℕ} (hjN : j ≤ N) :
    ∃ z : ℤ, ((n ^ N * chudnovskyMul n N : ℕ) : ℚ) * genBinom ((1 : ℚ) / (n : ℚ)) j = (z : ℚ) := by
  rcases factorial_dvd_chudnovsky_pow_mul_arithProg hn j (1 : ℤ) with ⟨z₀, hz₀⟩
  rcases chudnovskyMul_dvd_of_le n hjN with ⟨qch, hqch⟩
  refine ⟨((n : ℤ) ^ (N - j)) * (qch : ℤ) * z₀, ?_⟩
  unfold genBinom
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hfacQ : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hprod_eq : (n : ℚ) ^ j * ∏ i ∈ Finset.range j, ((1 : ℚ) / (n : ℚ) - (i : ℚ)) =
      ∏ i ∈ Finset.range j, ((1 : ℚ) - (i : ℚ) * (n : ℚ)) := by
    have hpow : (n : ℚ) ^ j = ∏ _i ∈ Finset.range j, (n : ℚ) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp [hnQ]
  have hzQ : (chudnovskyMul n j : ℚ) * ∏ i ∈ Finset.range j, ((1 : ℚ) - (i : ℚ) * (n : ℚ)) =
      (j.factorial : ℚ) * (z₀ : ℚ) := by exact_mod_cast hz₀
  have hpow_split : (n : ℚ) ^ N = (n : ℚ) ^ (N - j) * (n : ℚ) ^ j := by
    rw [← pow_add]; congr 1; omega
  rw [Nat.cast_mul, Nat.cast_pow, hpow_split, hqch, Nat.cast_mul]
  push_cast
  calc (n : ℚ) ^ (N - j) * (n : ℚ) ^ j * ((chudnovskyMul n j : ℚ) * (qch : ℚ)) *
        ((∏ i ∈ Finset.range j, ((1 : ℚ) / (n : ℚ) - (i : ℚ))) / (j.factorial : ℚ))
      = (n : ℚ) ^ (N - j) * (qch : ℚ) *
          (((chudnovskyMul n j : ℚ) *
            ((n : ℚ) ^ j * ∏ i ∈ Finset.range j, ((1 : ℚ) / (n : ℚ) - (i : ℚ)))) /
          (j.factorial : ℚ)) := by ring
    _ = (n : ℚ) ^ (N - j) * (qch : ℚ) * (((j.factorial : ℚ) * (z₀ : ℚ)) / (j.factorial : ℚ)) := by
          rw [hprod_eq, hzQ]
    _ = (n : ℚ) ^ (N - j) * (qch : ℚ) * (z₀ : ℚ) := by rw [mul_div_cancel_left₀ _ hfacQ]

/-- 차수 $< K$인 계수가 전부 $0$인 정수 다항식 $F \in \mathbb{Z}[X]$을 $M \mid a$인 정수 $a$에서 평가하면
    $M^K \mid F(a)$! -/
lemma intPoly_eval_dvd_of_coeff_zero_lt (F : Polynomial ℤ) {M K : ℕ} {a : ℤ}
    (hMa : (M : ℤ) ∣ a) (hzero : ∀ j < K, F.coeff j = 0) :
    ((M ^ K : ℕ) : ℤ) ∣ F.eval a := by
  rw [Polynomial.eval_eq_sum_range]
  refine Finset.dvd_sum fun j _ => ?_
  by_cases hjK : j < K
  · rw [hzero j hjK, zero_mul]; exact dvd_zero _
  · have hKj : K ≤ j := by omega
    have hpow : ((M ^ K : ℕ) : ℤ) ∣ a ^ j := by
      rw [Nat.cast_pow]
      exact dvd_trans (pow_dvd_pow_of_dvd hMa K) (pow_dvd_pow a hKj)
    exact dvd_mul_of_dvd_right hpow _

/-- **정리 105.2 (`mahler_composite_pade_divisibility_exact` — 1931 Mahler–1979 Chudnovsky 합성 법 파데 가분성)**:
임의의 $n \ge 2$, $0 < b < c$, $k = c - b$, $M \ge 1$ ($M \mid k$, $\gcd(M, n c) = 1$), $E \ge 1$, $r \ge 0$에 대해:
정수 파데 값 $A_r, B_r \in \mathbb{Z}$를
$A_r = n^r \mu_{\mathrm{Ch}}(n, r) c^r \hat{P}_r(1/n; k/c)$,
$B_r = n^r \mu_{\mathrm{Ch}}(n, r) c^r \hat{Q}_r(1/n; k/c)$라 하자.
그러면:
1. $M \mid (\Theta - 1)$, $M^E \mid (c \Theta^n - b)$, 그리고 $M^{\min(2 r + 1, E)} \mid (A_r - \Theta B_r)$을 동시에 만족하는
   명시적 정수 멱근 근사 $\Theta \in \mathbb{Z}$가 존재한다!
2. $\gcd(M, y) = 1$, $(\forall p\text{ 소수}, p \mid M \implies (p : \mathbb{Z}) \mid (x - y))$, 그리고
   $(M^E : \mathbb{Z}) \mid (b y^n - c x^n)$을 만족하는 **모든** 정수쌍 $(x, y) \in \mathbb{Z}^2$에 대해
   $$\bigl((M^{\min(2 r + 1,\; E)} : \mathbb{N}) : \mathbb{Z}\bigr) \;\mid\; (y \cdot A_r - x \cdot B_r)!$$ -/
theorem mahler_composite_pade_divisibility_exact
    {n b c M E r : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ b) (hbc : b < c)
    (hMk : M ∣ (c - b)) (hMnc : M.Coprime (n * c)) (hE : 1 ≤ E)
    {A_r B_r : ℤ}
    (hA : ((n ^ r * chudnovskyMul n r : ℕ) : ℚ) * (c : ℚ) ^ r *
        Polynomial.eval (((c - b : ℕ) : ℚ) / (c : ℚ)) (padeHat ((1 : ℚ) / (n : ℚ)) r) = (A_r : ℚ))
    (hB : ((n ^ r * chudnovskyMul n r : ℕ) : ℚ) * (c : ℚ) ^ r *
        Polynomial.eval (((c - b : ℕ) : ℚ) / (c : ℚ)) (padeHat (-((1 : ℚ) / (n : ℚ))) r) = (B_r : ℚ)) :
    (∃ Θ : ℤ,
      (M : ℤ) ∣ (Θ - 1) ∧
      ((M ^ E : ℕ) : ℤ) ∣ ((c : ℤ) * Θ ^ n - (b : ℤ)) ∧
      ((M ^ (min (2 * r + 1) E) : ℕ) : ℤ) ∣ (A_r - Θ * B_r)) ∧
    (∀ (x y : ℤ), Int.gcd y M = 1 →
      (∀ p : ℕ, p.Prime → p ∣ M → (p : ℤ) ∣ (x - y)) →
      ((M ^ E : ℕ) : ℤ) ∣ ((b : ℤ) * y ^ n - (c : ℤ) * x ^ n) →
      ((M ^ (min (2 * r + 1) E) : ℕ) : ℤ) ∣ (y * A_r - x * B_r)) := by
  have hn_pos : 0 < n := by omega
  have hc_pos : 0 < c := by omega
  have hMn : M.Coprime n := hMnc.coprime_dvd_right (dvd_mul_right n c)
  have hMc : M.Coprime c := hMnc.coprime_dvd_right (dvd_mul_left c n)
  set k : ℕ := c - b
  set K : ℕ := min (2 * r + 1) E
  set N : ℕ := max r E
  set S : ℕ := n ^ N * chudnovskyMul n N
  set Dr : ℕ := n ^ r * chudnovskyMul n r
  have hS_cop : S.Coprime M := coprime_chudnovsky_scale_of_coprime hn_pos hMn N
  have hS_pos : 0 < S := mul_pos (pow_pos hn_pos N) (chudnovskyMul_pos n N)
  have hDr_pos : 0 < Dr := mul_pos (pow_pos hn_pos r) (chudnovskyMul_pos n r)
  -- Modular inverses `uS` of `S` and `uc` of `c` modulo `M ^ E` (via Bezout `Nat.gcd_eq_gcd_ab`)!
  have hS_copE : (S : ℤ).gcd (M ^ E : ℤ) = 1 := by
    have : S.Coprime (M ^ E) := hS_cop.pow_right E
    exact_mod_cast this.gcd_eq_one
  have hc_copE : (c : ℤ).gcd (M ^ E : ℤ) = 1 := by
    have : c.Coprime (M ^ E) := hMc.symm.pow_right E
    exact_mod_cast this.gcd_eq_one
  have hex_inv : ∀ (a : ℕ), a.Coprime (M ^ E) → ∃ u : ℤ, ((M ^ E : ℕ) : ℤ) ∣ ((a : ℤ) * u - 1) := by
    intro a ha
    have hbez := Nat.gcd_eq_gcd_ab a (M ^ E)
    rw [ha.gcd_eq_one] at hbez
    refine ⟨Nat.gcdA a (M ^ E), ⟨-Nat.gcdB a (M ^ E), ?_⟩⟩
    push_cast at hbez ⊢
    linarith
  rcases hex_inv S (hS_cop.pow_right E) with ⟨uS, huS⟩
  rcases hex_inv c (hMc.symm.pow_right E) with ⟨uc, huc⟩
  -- Build INTEGER polynomials `T_Z`, `P_Z`, `Q_Z : Polynomial ℤ` satisfying:
  --   `T_Z.map (Int.castHom ℚ) = C S * truncBinom (1/n) E`
  --   `P_Z.map (Int.castHom ℚ) = C Dr * padeHat (1/n) r`
  --   `Q_Z.map (Int.castHom ℚ) = C Dr * padeHat (-1/n) r`
  have hT_coeff_int : ∀ j : ℕ, ∃ z : ℤ,
      ((S : ℕ) : ℚ) * (truncBinom ((1 : ℚ) / (n : ℚ)) E).coeff j = (z : ℚ) := by
    intro j
    rw [truncBinom_coeff]
    by_cases hjE : j < E
    · rw [if_pos hjE]
      rcases chudnovsky_scale_mul_genBinom_isInt hn_pos (show j ≤ N by omega) with ⟨z, hz⟩
      refine ⟨z * (-1 : ℤ) ^ j, ?_⟩
      push_cast; rw [← mul_assoc, hz]
    · rw [if_neg hjE, mul_zero]; exact ⟨0, by simp⟩
  have hP_coeff_int : ∀ j : ℕ, ∃ z : ℤ,
      ((Dr : ℕ) : ℚ) * (padeHat ((1 : ℚ) / (n : ℚ)) r).coeff j = (z : ℚ) := by
    intro j
    simpa [Dr] using padeHat_chudnovsky_int_scaled hn_pos (1 : ℤ) r j
  have hQ_coeff_int : ∀ j : ℕ, ∃ z : ℤ,
      ((Dr : ℕ) : ℚ) * (padeHat (-((1 : ℚ) / (n : ℚ))) r).coeff j = (z : ℚ) := by
    intro j
    have hneg : -((1 : ℚ) / (n : ℚ)) = ((-1 : ℤ) : ℚ) / (n : ℚ) := by push_cast; ring
    rw [hneg]
    simpa [Dr] using padeHat_chudnovsky_int_scaled hn_pos (-1 : ℤ) r j
  choose fT hfT using hT_coeff_int
  choose fP hfP using hP_coeff_int
  choose fQ hfQ using hQ_coeff_int
  let T_Z : Polynomial ℤ := ∑ j ∈ Finset.range E, Polynomial.C (fT j) * Polynomial.X ^ j
  let P_Z : Polynomial ℤ := ∑ j ∈ Finset.range (r + 1), Polynomial.C (fP j) * Polynomial.X ^ j
  let Q_Z : Polynomial ℤ := ∑ j ∈ Finset.range (r + 1), Polynomial.C (fQ j) * Polynomial.X ^ j
  have hT_map : T_Z.map (Int.castRingHom ℚ) = Polynomial.C (S : ℚ) * truncBinom ((1 : ℚ) / (n : ℚ)) E := by
    ext j
    simp only [T_Z, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Int.coe_castRingHom]
    by_cases hjE : j < E
    · rw [Finset.sum_eq_single j]
      · simp only [ite_true, mul_one]; exact (hfT j).symm
      · intro i _ hij; simp only [Ne.symm hij, ite_false, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr hjE) hnot
    · have h0 : ∑ i ∈ Finset.range E, (fT i : ℚ) * (if j = i then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hji : j ≠ i := by have := Finset.mem_range.mp hi; omega
        simp only [hji, ite_false, mul_zero]
      rw [h0, truncBinom_coeff, if_neg hjE, mul_zero]
  have hP_map : P_Z.map (Int.castRingHom ℚ) = Polynomial.C (Dr : ℚ) * padeHat ((1 : ℚ) / (n : ℚ)) r := by
    ext j
    simp only [P_Z, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Int.coe_castRingHom]
    by_cases hjr : j ≤ r
    · rw [Finset.sum_eq_single j]
      · simp only [ite_true, mul_one]; exact (hfP j).symm
      · intro i _ hij; simp only [Ne.symm hij, ite_false, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · have h0 : ∑ i ∈ Finset.range (r + 1), (fP i : ℚ) * (if j = i then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hji : j ≠ i := by have := Finset.mem_range.mp hi; omega
        simp only [hji, ite_false, mul_zero]
      have hhat0 : (padeHat ((1 : ℚ) / (n : ℚ)) r).coeff j = 0 := by
        unfold padeHat
        rw [coeff_finset_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hji : j ≠ i := by have := Finset.mem_range.mp hi; omega
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hji, ite_false, mul_zero]
      rw [h0, hhat0, mul_zero]
  have hQ_map : Q_Z.map (Int.castRingHom ℚ) = Polynomial.C (Dr : ℚ) * padeHat (-((1 : ℚ) / (n : ℚ))) r := by
    ext j
    simp only [Q_Z, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Int.coe_castRingHom]
    by_cases hjr : j ≤ r
    · rw [Finset.sum_eq_single j]
      · simp only [ite_true, mul_one]; exact (hfQ j).symm
      · intro i _ hij; simp only [Ne.symm hij, ite_false, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · have h0 : ∑ i ∈ Finset.range (r + 1), (fQ i : ℚ) * (if j = i then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hji : j ≠ i := by have := Finset.mem_range.mp hi; omega
        simp only [hji, ite_false, mul_zero]
      have hhat0 : (padeHat (-((1 : ℚ) / (n : ℚ))) r).coeff j = 0 := by
        unfold padeHat
        rw [coeff_finset_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hji : j ≠ i := by have := Finset.mem_range.mp hi; omega
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hji, ite_false, mul_zero]
      rw [h0, hhat0, mul_zero]
  -- Define explicit integer `Θ := uS * T_Z.eval (k * uc)`!
  set x0 : ℤ := (k : ℤ) * uc
  have hMx0 : (M : ℤ) ∣ x0 := dvd_mul_of_dvd_left (by exact_mod_cast hMk) uc
  set Θ : ℤ := uS * T_Z.eval x0
  have hSΘ : ((M ^ E : ℕ) : ℤ) ∣ ((S : ℤ) * Θ - T_Z.eval x0) := by
    have : (S : ℤ) * Θ - T_Z.eval x0 = ((S : ℤ) * uS - 1) * T_Z.eval x0 := by dsimp only [Θ]; ring
    rw [this]; exact dvd_mul_of_dvd_left huS _
  -- Step 1a: `M ∣ (Θ - 1)`!
  have hT0_eq : fT 0 = (S : ℤ) := by
    have h0 := hfT 0
    simp only [truncBinom_coeff, if_pos (show 0 < E by omega), genBinom, Finset.range_zero,
      Finset.prod_empty, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one] at h0
    exact_mod_cast h0.symm
  have hM_dvd_T : (M : ℤ) ∣ (T_Z.eval x0 - (S : ℤ)) := by
    have hcoeff0 : (T_Z - Polynomial.C (S : ℤ)).coeff 0 = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero]
      have htz0 : T_Z.coeff 0 = fT 0 := by
        simp only [T_Z, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj0; simp [Ne.symm hj0]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [htz0, hT0_eq, sub_self]
    have hd := intPoly_eval_dvd_of_coeff_zero_lt (T_Z - Polynomial.C (S : ℤ)) (K := 1) hMx0
      (fun j hj => by rw [show j = 0 by omega]; exact hcoeff0)
    simpa [pow_one] using hd
  have hM_dvd_ME : (M : ℤ) ∣ ((M ^ E : ℕ) : ℤ) := by
    rw [Nat.cast_pow]; exact dvd_pow_self (M : ℤ) (by omega)
  have hM_Θ : (M : ℤ) ∣ (Θ - 1) := by
    have h1 : (M : ℤ) ∣ ((S : ℤ) * (Θ - 1)) := by
      have : (S : ℤ) * (Θ - 1) = ((S : ℤ) * Θ - T_Z.eval x0) + (T_Z.eval x0 - (S : ℤ)) := by ring
      rw [this]
      exact dvd_add (dvd_trans hM_dvd_ME hSΘ) hM_dvd_T
    have hcop_int : IsCoprime (S : ℤ) (M : ℤ) := by exact_mod_cast hS_cop.isCoprime
    exact hcop_int.symm.dvd_of_dvd_mul_left h1
  -- Step 1b: `M^E ∣ (c * Θ^n - b)`!
  have hME_pow : ((M ^ E : ℕ) : ℤ) ∣ ((c : ℤ) * Θ ^ n - (b : ℤ)) := by
    let F1 : Polynomial ℤ := T_Z ^ n - Polynomial.C ((S : ℤ) ^ n) * (1 - Polynomial.X)
    have hF1_zero : ∀ j < E, F1.coeff j = 0 := by
      intro j hj
      have hmap : (F1.map (Int.castRingHom ℚ)).coeff j = 0 := by
        have hm : F1.map (Int.castRingHom ℚ) =
            Polynomial.C ((S : ℚ) ^ n) *
              ((truncBinom ((1 : ℚ) / (n : ℚ)) E) ^ n - (1 - Polynomial.X)) := by
          dsimp only [F1]
          simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_one, Polynomial.map_X, Int.coe_castRingHom, hT_map, mul_pow,
            ← Polynomial.C_pow]
          push_cast; ring
        rw [hm, Polynomial.coeff_C_mul, truncBinom_pow_sub_coeff_zero hn_pos E hE j hj, mul_zero]
      rw [Polynomial.coeff_map, Int.coe_castRingHom] at hmap
      dsimp only at hmap
      exact_mod_cast hmap
    have hd1 : ((M ^ E : ℕ) : ℤ) ∣ F1.eval x0 := intPoly_eval_dvd_of_coeff_zero_lt F1 hMx0 hF1_zero
    have hev1 : F1.eval x0 = (T_Z.eval x0) ^ n - (S : ℤ) ^ n * (1 - x0) := by
      simp [F1]
    rw [hev1] at hd1
    -- Relate `(S * Θ)^n` to `(T_Z.eval x0)^n` and `c * (1 - x0)` to `b` modulo `M^E`!
    have hd_pow : ((M ^ E : ℕ) : ℤ) ∣ (((S : ℤ) * Θ) ^ n - (T_Z.eval x0) ^ n) :=
      dvd_trans hSΘ (sub_dvd_pow_sub_pow ((S : ℤ) * Θ) (T_Z.eval x0) n)
    have hd_b : ((M ^ E : ℕ) : ℤ) ∣ ((c : ℤ) * (1 - x0) - (b : ℤ)) := by
      have hk_int : (k : ℤ) = (c : ℤ) - (b : ℤ) := by
        dsimp only [k]; rw [Nat.cast_sub (le_of_lt hbc)]
      have hrew : (c : ℤ) * (1 - x0) - (b : ℤ) = -(k : ℤ) * ((c : ℤ) * uc - 1) := by
        dsimp only [x0]; linarith
      rw [hrew]; exact dvd_mul_of_dvd_right huc _
    have hd_Sn : ((M ^ E : ℕ) : ℤ) ∣ ((S : ℤ) ^ n * ((c : ℤ) * Θ ^ n - (b : ℤ))) := by
      have hrew : (S : ℤ) ^ n * ((c : ℤ) * Θ ^ n - (b : ℤ)) =
          (c : ℤ) * (((S : ℤ) * Θ) ^ n - (T_Z.eval x0) ^ n) +
          (c : ℤ) * ((T_Z.eval x0) ^ n - (S : ℤ) ^ n * (1 - x0)) +
          (S : ℤ) ^ n * ((c : ℤ) * (1 - x0) - (b : ℤ)) := by ring
      rw [hrew]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hd_pow _) (dvd_mul_of_dvd_right hd1 _))
        (dvd_mul_of_dvd_right hd_b _)
    have hcop_Sn : IsCoprime ((S : ℤ) ^ n) ((M ^ E : ℕ) : ℤ) := by
      have : (S ^ n).Coprime (M ^ E) := (hS_cop.pow_left n).pow_right E
      exact_mod_cast this.isCoprime
    exact hcop_Sn.symm.dvd_of_dvd_mul_left hd_Sn
  -- Step 1c: `M^K ∣ (A_r - Θ * B_r)`!
  have hMK_dvd_ME : ((M ^ K : ℕ) : ℤ) ∣ ((M ^ E : ℕ) : ℤ) := by
    rw [Nat.cast_pow, Nat.cast_pow]
    exact pow_dvd_pow (M : ℤ) (Nat.min_le_right _ _)
  have hMK_lin : ((M ^ K : ℕ) : ℤ) ∣ (A_r - Θ * B_r) := by
    let F2 : Polynomial ℤ := Polynomial.C (S : ℤ) * P_Z - T_Z * Q_Z
    have hF2_zero : ∀ j < K, F2.coeff j = 0 := by
      intro j hj
      have hmap : (F2.map (Int.castRingHom ℚ)).coeff j = 0 := by
        have hm : F2.map (Int.castRingHom ℚ) =
            Polynomial.C ((S : ℚ) * (Dr : ℚ)) *
              (padeHat ((1 : ℚ) / (n : ℚ)) r -
                truncBinom ((1 : ℚ) / (n : ℚ)) E * padeHat (-((1 : ℚ) / (n : ℚ))) r) := by
          dsimp only [F2]
          simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom,
            hP_map, hT_map, hQ_map, Polynomial.C_mul]
          push_cast; ring
        rw [hm, Polynomial.coeff_C_mul, padeHat_sub_truncBinom_mul_coeff_zero _ r E hE j hj, mul_zero]
      rw [Polynomial.coeff_map, Int.coe_castRingHom] at hmap
      dsimp only at hmap
      exact_mod_cast hmap
    have hd2 : ((M ^ K : ℕ) : ℤ) ∣ F2.eval x0 := intPoly_eval_dvd_of_coeff_zero_lt F2 hMx0 hF2_zero
    have hev2 : F2.eval x0 = (S : ℤ) * P_Z.eval x0 - T_Z.eval x0 * Q_Z.eval x0 := by
      simp [F2]
    rw [hev2] at hd2
    -- Relate `(c : ℤ)^r * P_Z.eval x0` to `A_r` and `(c : ℤ)^r * Q_Z.eval x0` to `B_r` modulo `M^E`!
    have heval_c_mod : ∀ (H : Polynomial ℤ) (H_val : ℤ),
        (∀ j, r < j → H.coeff j = 0) →
        ((c : ℚ) ^ r * (H.map (Int.castRingHom ℚ)).eval ((k : ℚ) / (c : ℚ)) = (H_val : ℚ)) →
        ((M ^ E : ℕ) : ℤ) ∣ ((c : ℤ) ^ r * H.eval x0 - H_val) := by
      intro H H_val hHdeg hHval
      have hH_natdeg : H.natDegree ≤ r := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hHdeg
      have hH_eq : H_val = ∑ j ∈ Finset.range (r + 1), H.coeff j * (k : ℤ) ^ j * (c : ℤ) ^ (r - j) := by
        have hq : (H_val : ℚ) =
            ((∑ j ∈ Finset.range (r + 1), H.coeff j * (k : ℤ) ^ j * (c : ℤ) ^ (r - j) : ℤ) : ℚ) := by
          have hmap_deg : (H.map (Int.castRingHom ℚ)).natDegree ≤ r :=
            le_trans Polynomial.natDegree_map_le hH_natdeg
          rw [← hHval, Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hmap_deg (Nat.lt_succ_self r)),
            Finset.mul_sum, Int.cast_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc_pos.ne'
          have hc_split : (c : ℚ) ^ r = (c : ℚ) ^ (r - j) * (c : ℚ) ^ j := by
            rw [← pow_add]; congr 1; omega
          rw [Polynomial.coeff_map, Int.coe_castRingHom, div_pow, hc_split]
          push_cast
          field_simp [hcQ]
        exact_mod_cast hq
      have hHev : (c : ℤ) ^ r * H.eval x0 =
          ∑ j ∈ Finset.range (r + 1), H.coeff j * (k : ℤ) ^ j * (c : ℤ) ^ (r - j) * ((c : ℤ) * uc) ^ j := by
        rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hH_natdeg (Nat.lt_succ_self r)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hc_split : (c : ℤ) ^ r = (c : ℤ) ^ (r - j) * (c : ℤ) ^ j := by
          rw [← pow_add]; congr 1; omega
        dsimp only [x0]
        rw [hc_split, mul_pow, mul_pow]
        ring
      rw [hHev, hH_eq, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun j _ => ?_
      have hfac : H.coeff j * (k : ℤ) ^ j * (c : ℤ) ^ (r - j) * ((c : ℤ) * uc) ^ j -
          H.coeff j * (k : ℤ) ^ j * (c : ℤ) ^ (r - j) =
          H.coeff j * (k : ℤ) ^ j * (c : ℤ) ^ (r - j) * (((c : ℤ) * uc) ^ j - 1 ^ j) := by ring
      rw [hfac]
      exact dvd_mul_of_dvd_right (dvd_trans huc (sub_dvd_pow_sub_pow ((c : ℤ) * uc) 1 j)) _
    have hP_deg : ∀ j, r < j → P_Z.coeff j = 0 := by
      intro j hj
      simp only [P_Z, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hji : j ≠ i := by have := Finset.mem_range.mp hi; omega
      simp [hji]
    have hQ_deg : ∀ j, r < j → Q_Z.coeff j = 0 := by
      intro j hj
      simp only [Q_Z, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hji : j ≠ i := by have := Finset.mem_range.mp hi; omega
      simp [hji]
    have hPA_mod : ((M ^ E : ℕ) : ℤ) ∣ ((c : ℤ) ^ r * P_Z.eval x0 - A_r) := by
      refine heval_c_mod P_Z A_r hP_deg ?_
      rw [hP_map, Polynomial.eval_mul, Polynomial.eval_C]
      linarith [hA]
    have hQB_mod : ((M ^ E : ℕ) : ℤ) ∣ ((c : ℤ) ^ r * Q_Z.eval x0 - B_r) := by
      refine heval_c_mod Q_Z B_r hQ_deg ?_
      rw [hQ_map, Polynomial.eval_mul, Polynomial.eval_C]
      linarith [hB]
    have hS_AB : ((M ^ K : ℕ) : ℤ) ∣ ((S : ℤ) * (A_r - Θ * B_r)) := by
      have hrew : (S : ℤ) * (A_r - Θ * B_r) =
          (c : ℤ) ^ r * ((S : ℤ) * P_Z.eval x0 - T_Z.eval x0 * Q_Z.eval x0) -
          (S : ℤ) * ((c : ℤ) ^ r * P_Z.eval x0 - A_r) +
          (T_Z.eval x0 - (S : ℤ) * Θ) * ((c : ℤ) ^ r * Q_Z.eval x0) +
          ((S : ℤ) * Θ) * ((c : ℤ) ^ r * Q_Z.eval x0 - B_r) := by ring
      rw [hrew]
      have hd_T : ((M ^ K : ℕ) : ℤ) ∣ (T_Z.eval x0 - (S : ℤ) * Θ) := by
        rw [show T_Z.eval x0 - (S : ℤ) * Θ = -((S : ℤ) * Θ - T_Z.eval x0) by ring]
        exact dvd_neg.mpr (dvd_trans hMK_dvd_ME hSΘ)
      exact dvd_add (dvd_add (dvd_sub (dvd_mul_of_dvd_right hd2 _)
        (dvd_mul_of_dvd_right (dvd_trans hMK_dvd_ME hPA_mod) _))
        (dvd_mul_of_dvd_left hd_T _))
        (dvd_mul_of_dvd_right (dvd_trans hMK_dvd_ME hQB_mod) _)
    have hcop_SK : IsCoprime (S : ℤ) ((M ^ K : ℕ) : ℤ) := by
      have : S.Coprime (M ^ K) := hS_cop.pow_right K
      exact_mod_cast this.isCoprime
    exact hcop_SK.symm.dvd_of_dvd_mul_left hS_AB
  -- Part 2: For ANY `(x, y)` with `gcd(y, M) = 1`, `x ≡ y (mod rad M)`, `M^E ∣ (b*y^n - c*x^n)`:
  --   first prove `M^E ∣ (y*Θ - x)`, then deduce `M^K ∣ (y*A_r - x*B_r)`!
  refine ⟨⟨Θ, hM_Θ, hME_pow, hMK_lin⟩, ?_⟩
  intro x y hyM hxy hME_eq
  have hME_c_diff : ((M ^ E : ℕ) : ℤ) ∣ ((c : ℤ) * ((y * Θ) ^ n - x ^ n)) := by
    have hrew : (c : ℤ) * ((y * Θ) ^ n - x ^ n) =
        y ^ n * ((c : ℤ) * Θ ^ n - (b : ℤ)) + ((b : ℤ) * y ^ n - (c : ℤ) * x ^ n) := by ring
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_right hME_pow _) hME_eq
  have hcop_cE : IsCoprime (c : ℤ) ((M ^ E : ℕ) : ℤ) := by
    have : c.Coprime (M ^ E) := hMc.symm.pow_right E
    exact_mod_cast this.isCoprime
  have hME_diff : ((M ^ E : ℕ) : ℤ) ∣ ((y * Θ) ^ n - x ^ n) :=
    hcop_cE.symm.dvd_of_dvd_mul_left hME_c_diff
  -- Factor `(y * Θ)^n - x^n = (y * Θ - x) * ∑_{i < n} (y * Θ)^i * x^(n - 1 - i)`!
  set Gsum : ℤ := ∑ i ∈ Finset.range n, (y * Θ) ^ i * x ^ (n - 1 - i)
  have hfac_geom : (y * Θ - x) * Gsum = (y * Θ) ^ n - x ^ n := by
    dsimp only [Gsum]
    have h := geom_sum₂_mul (y * Θ) x n
    rw [mul_comm] at h
    exact h
  rw [← hfac_geom] at hME_diff
  -- Show `IsCoprime Gsum (M ^ E)` by showing no prime `p ∣ M` divides `Gsum`!
  have hG_cop_M : (Gsum.natAbs).Coprime M := by
    refine Nat.coprime_of_dvd fun p hp hpdG hpdM => ?_
    have hpG : (p : ℤ) ∣ Gsum := Int.natCast_dvd.mpr hpdG
    have hpM : (p : ℤ) ∣ (M : ℤ) := by exact_mod_cast hpdM
    have hp_Θ : (p : ℤ) ∣ (Θ - 1) := dvd_trans hpM hM_Θ
    have hp_xy : (p : ℤ) ∣ (x - y) := hxy p hp hpdM
    -- Each term `(y*Θ)^i * x^(n-1-i) ≡ y^(n-1) (mod p)`!
    have hp_yΘ : (p : ℤ) ∣ (y * Θ - y) := by
      rw [show y * Θ - y = y * (Θ - 1) by ring]; exact dvd_mul_of_dvd_right hp_Θ _
    have hp_sum : (p : ℤ) ∣ (Gsum - (n : ℤ) * y ^ (n - 1)) := by
      have hny : (n : ℤ) * y ^ (n - 1) = ∑ _i ∈ Finset.range n, y ^ (n - 1) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      dsimp only [Gsum]
      rw [hny, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i hi => ?_
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hy_split : y ^ (n - 1) = y ^ i * y ^ (n - 1 - i) := by
        rw [← pow_add]; congr 1; omega
      rw [hy_split]
      have hrew : (y * Θ) ^ i * x ^ (n - 1 - i) - y ^ i * y ^ (n - 1 - i) =
          ((y * Θ) ^ i - y ^ i) * x ^ (n - 1 - i) + y ^ i * (x ^ (n - 1 - i) - y ^ (n - 1 - i)) := by ring
      rw [hrew]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans hp_yΘ (sub_dvd_pow_sub_pow (y * Θ) y i)) _)
        (dvd_mul_of_dvd_right (dvd_trans hp_xy (sub_dvd_pow_sub_pow x y (n - 1 - i))) _)
    have hp_ny : (p : ℤ) ∣ ((n : ℤ) * y ^ (n - 1)) := by
      have : (n : ℤ) * y ^ (n - 1) = Gsum - (Gsum - (n : ℤ) * y ^ (n - 1)) := by ring
      rw [this]; exact dvd_sub hpG hp_sum
    have hpn_not : ¬ (p : ℤ) ∣ (n : ℤ) := by
      intro hpn
      have hpn_nat : p ∣ n := by exact_mod_cast hpn
      have h1 : p ∣ Nat.gcd M n := Nat.dvd_gcd hpdM hpn_nat
      rw [hMn.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    have hpy_not : ¬ (p : ℤ) ∣ y := by
      intro hpy
      have hpy_nat : p ∣ y.natAbs := Int.natCast_dvd.mp hpy
      have h1 : p ∣ Int.gcd y M := Nat.dvd_gcd hpy_nat hpdM
      rw [hyM] at h1
      exact hp.not_dvd_one h1
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hp_ny with h1 | h2
    · exact hpn_not h1
    · exact hpy_not (hp_int.dvd_of_dvd_pow h2)
  have hG_cop_ME : IsCoprime Gsum ((M ^ E : ℕ) : ℤ) := by
    have hnat : Gsum.natAbs.Coprime (M ^ E) := hG_cop_M.pow_right E
    have h1 : IsCoprime (Gsum.natAbs : ℤ) ((M ^ E : ℕ) : ℤ) := by exact_mod_cast hnat.isCoprime
    rcases Int.natAbs_eq Gsum with heq | heq
    · rwa [← heq] at h1
    · have : Gsum = -(Gsum.natAbs : ℤ) := by linarith
      rw [this]; exact h1.neg_left
  have hME_yΘx : ((M ^ E : ℕ) : ℤ) ∣ (y * Θ - x) :=
    hG_cop_ME.symm.dvd_of_dvd_mul_right hME_diff
  have hcomb : y * A_r - x * B_r = y * (A_r - Θ * B_r) + B_r * (y * Θ - x) := by ring
  rw [hcomb]
  exact dvd_add (dvd_mul_of_dvd_right hMK_lin _)
    (dvd_mul_of_dvd_right (dvd_trans hMK_dvd_ME hME_yΘx) _)

/-! ## 제3부: 무조건 무-Baker 합성 법 Mahler–Chudnovsky 경계 (아르키메데스 소규모성 불필요!) -/

/-- **정리 105.3 (`effective_mahler_chudnovsky_composite_padic_bound` — 무-Baker 합성 법 Mahler–Chudnovsky 경계)**:
임의의 $n \ge 2$, $1 \le b < c$, $M \mid (c - b)$, $\gcd(M, n c) = 1$에 대해
$\Delta := \Delta_{\mathrm{Ch}}(n)$, $A_p := \frac{M^2}{4 \Delta c} > 1$이라 두자
($k = c - b$가 아무리 커도, 심지어 $b = 1, c = M + 1$에서도 작동!).
그러면 $E \ge 1$, $|x| + |y| \ge 1$, $\gcd(y, M) = 1$,
$(\forall p\text{ 소수}, p \mid M \implies (p : \mathbb{Z}) \mid (x - y))$,
$(M^E : \mathbb{Z}) \mid (b y^n - c x^n)$인 **모든** 정수해 $(x, y, E)$에 대해:
1. $A_p^{(E : \mathbb{R}) / 2} \;\le\; (M : \mathbb{R}) \cdot \sqrt{4 \Delta (c : \mathbb{R})} \cdot (|(x : \mathbb{R})| + |(y : \mathbb{R})|)$,
2. $(M : \mathbb{R})^E \;\le\; \Bigl((M : \mathbb{R}) \cdot \sqrt{4 \Delta (c : \mathbb{R})} \cdot (|(x : \mathbb{R})| + |(y : \mathbb{R})|)\Bigr)^{\frac{2 \log M}{\log A_p}}$! -/
theorem effective_mahler_chudnovsky_composite_padic_bound
    {n b c M E : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ b) (hbc : b < c)
    (hMk : M ∣ (c - b)) (hMnc : M.Coprime (n * c)) (hE : 1 ≤ E)
    (hAp_gt1 : 1 < ((M : ℝ) ^ 2) / (4 * chudnovskyBase n * (c : ℝ)))
    {x y : ℤ} (hxy_nz : 1 ≤ |x| + |y|) (hyM : Int.gcd y M = 1)
    (hxy_mod : ∀ p : ℕ, p.Prime → p ∣ M → (p : ℤ) ∣ (x - y))
    (hME : ((M ^ E : ℕ) : ℤ) ∣ ((b : ℤ) * y ^ n - (c : ℤ) * x ^ n)) :
    let Δ : ℝ := chudnovskyBase n
    let B₀ : ℝ := 4 * Δ * (c : ℝ)
    let A_p : ℝ := (M : ℝ) ^ 2 / B₀
    A_p ^ ((E : ℝ) / 2) ≤ (M : ℝ) * Real.sqrt B₀ * (|(x : ℝ)| + |(y : ℝ)|) ∧
    (M : ℝ) ^ E ≤
      ((M : ℝ) * Real.sqrt B₀ * (|(x : ℝ)| + |(y : ℝ)|)) ^
        (2 * Real.log (M : ℝ) / Real.log A_p) := by
  intro Δ B₀ A_p
  have hn_pos : 0 < n := by omega
  have hc_pos : 0 < c := by omega
  have hΔ_pos : 0 < Δ := chudnovskyBase_pos (by omega)
  have hB₀_pos : 0 < B₀ := by
    dsimp only [B₀, Δ]
    have h4 := four_le_four_mul_chudnovskyBase (n := n) (c := c) (by omega) hc_pos
    linarith
  have hM_gt1 : 1 < M := by
    by_contra hle
    have hM_le1 : M ≤ 1 := by omega
    have hM_r : (M : ℝ) ^ 2 ≤ 1 := by
      have : (M : ℝ) ≤ 1 := by exact_mod_cast hM_le1
      nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
    have hB₀_ge4 : 4 ≤ B₀ := four_le_four_mul_chudnovskyBase (by omega) hc_pos
    have hAp_le : A_p ≤ 1 / 4 := by
      dsimp only [A_p]
      rw [div_le_div_iff₀ hB₀_pos (by norm_num)]
      linarith
    linarith [hAp_gt1]
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_rgt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM_gt1
  -- Pick `r := (E - 1) / 2`, so `2 * r + 1 ≥ E - 1` and `2 * (r + 1) ≤ E + 1`!
  set r : ℕ := (E - 1) / 2
  set α : ℚ := (1 : ℚ) / (n : ℚ)
  have hα0 : (0 : ℚ) < α := by dsimp only [α]; positivity
  have hα1 : α < (1 : ℚ) := by
    dsimp only [α]; rw [div_lt_one (by exact_mod_cast hn_pos)]; exact_mod_cast (by omega : 1 < n)
  set zQ : ℚ := ((c - b : ℕ) : ℚ) / (c : ℚ)
  have hzQ_ne : zQ ≠ 0 := by
    dsimp only [zQ]
    exact div_ne_zero (by exact_mod_cast (by omega : c - b ≠ 0)) (by exact_mod_cast hc_pos.ne')
  -- Find `m ∈ {r, r + 1}` with `y * P̂_m(zQ) - x * Q̂_m(zQ) ≠ 0`!
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0] at hyM
    simp only [Int.gcd_zero_left] at hyM
    omega
  have hnbz := padeHat_not_both_zero hα0 hα1 r hzQ_ne ((x : ℚ) / (y : ℚ))
  have hex_m : ∃ m : ℕ, r ≤ m ∧ m ≤ r + 1 ∧
      (y : ℚ) * Polynomial.eval zQ (padeHat α m) -
        (x : ℚ) * Polynomial.eval zQ (padeHat (-α) m) ≠ 0 := by
    have hyQ : (y : ℚ) ≠ 0 := by exact_mod_cast hy_ne
    rcases hnbz with h0 | h1
    · refine ⟨r, le_rfl, Nat.le_succ r, fun heq => h0 ?_⟩
      field_simp [hyQ]; linarith
    · refine ⟨r + 1, Nat.le_succ r, le_rfl, fun heq => h1 ?_⟩
      field_simp [hyQ]; linarith
  rcases hex_m with ⟨m, hrm, hmr1, hnz_m⟩
  -- Integer Padé evaluations `A_m, B_m` at index `m`:
  set Dm : ℕ := n ^ m * chudnovskyMul n m
  have hDm_pos : 0 < Dm := mul_pos (pow_pos hn_pos m) (chudnovskyMul_pos n m)
  rcases padeHat_chudnovsky_eval_isInt hn_pos hc_pos (1 : ℤ) ((c - b : ℕ) : ℤ) m with ⟨A_m, hAm⟩
  rcases padeHat_chudnovsky_eval_isInt hn_pos hc_pos (-1 : ℤ) ((c - b : ℕ) : ℤ) m with ⟨B_m, hBm⟩
  have hAm' : ((Dm : ℕ) : ℚ) * (c : ℚ) ^ m * Polynomial.eval zQ (padeHat α m) = (A_m : ℚ) := by
    simpa [Dm, zQ, α] using hAm
  have hBm' : ((Dm : ℕ) : ℚ) * (c : ℚ) ^ m * Polynomial.eval zQ (padeHat (-α) m) = (B_m : ℚ) := by
    have hneg : ((-1 : ℤ) : ℚ) / (n : ℚ) = -α := by dsimp only [α]; push_cast; ring
    rw [hneg] at hBm
    simpa [Dm, zQ] using hBm
  -- Apply Theorem 105.2 (`mahler_composite_pade_divisibility_exact`): `M^(min (2m+1) E) ∣ (y*A_m - x*B_m)`!
  have hdvd := (mahler_composite_pade_divisibility_exact hn hb hbc hMk hMnc hE hAm' hBm').2
    x y hyM hxy_mod hME
  -- Since `2 * m + 1 ≥ 2 * r + 1 ≥ E - 1`, we have `E - 1 ≤ min (2 * m + 1) E` ⇒ `M^(E - 1) ∣ L_m`!
  have hE1_le : E - 1 ≤ min (2 * m + 1) E := by omega
  set L_m : ℤ := y * A_m - x * B_m
  have hL_dvd : ((M ^ (E - 1) : ℕ) : ℤ) ∣ L_m :=
    dvd_trans (by rw [Nat.cast_pow, Nat.cast_pow]; exact pow_dvd_pow (M : ℤ) hE1_le) hdvd
  have hL_ne : L_m ≠ 0 := by
    intro h0
    have hq : ((Dm : ℕ) : ℚ) * (c : ℚ) ^ m *
        ((y : ℚ) * Polynomial.eval zQ (padeHat α m) -
          (x : ℚ) * Polynomial.eval zQ (padeHat (-α) m)) = 0 := by
      have : ((L_m : ℤ) : ℚ) = 0 := by exact_mod_cast h0
      dsimp only [L_m] at this
      push_cast at this
      rw [← hAm', ← hBm'] at this
      linarith
    have hDmQ : ((Dm : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hDm_pos.ne'
    have hcQ : (c : ℚ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast hc_pos.ne')
    exact hnz_m ((mul_eq_zero.mp hq).resolve_left (mul_ne_zero hDmQ hcQ))
  have hL_ge : ((M ^ (E - 1) : ℕ) : ℝ) ≤ |(L_m : ℝ)| := by
    have hnat : M ^ (E - 1) ≤ L_m.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hL_ne) (Int.natCast_dvd.mp hL_dvd)
    have hr : ((M ^ (E - 1) : ℕ) : ℝ) ≤ (L_m.natAbs : ℝ) := by exact_mod_cast hnat
    have habs : (L_m.natAbs : ℝ) = |(L_m : ℝ)| := by
      simpa [Int.cast_abs] using congrArg (Int.cast (R := ℝ)) (Int.natCast_natAbs L_m)
    rwa [habs] at hr
  -- Archimedean upper bound on `|L_m|` via Theorem 105.1 (valid for ALL `z ∈ [0, 1]`, NO `z ≤ 1/2` needed!):
  have hz0 : (0 : ℚ) ≤ zQ := by dsimp only [zQ]; positivity
  have hz1 : zQ ≤ (1 : ℚ) := by
    dsimp only [zQ]
    rw [div_le_one (by exact_mod_cast hc_pos)]
    exact_mod_cast Nat.sub_le c b
  have hP_bd := (padeHat_vandermonde_shifted_expansion_and_unit_bounds.2.1 α (by linarith) hα1 m zQ hz0 hz1)
  have hQ_bd := (padeHat_vandermonde_shifted_expansion_and_unit_bounds.2.1 (-α) (by linarith) (by linarith) m zQ hz0 hz1)
  have hAm_abs : |(A_m : ℝ)| ≤ B₀ ^ m := by
    have hq_abs : |(A_m : ℚ)| ≤ ((Dm : ℕ) : ℚ) * (c : ℚ) ^ m * (4 : ℚ) ^ m := by
      rw [← hAm', abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hP_bd.1)]
      exact mul_le_mul_of_nonneg_left hP_bd.2.2 (by positivity)
    have hr_abs : |(A_m : ℝ)| ≤ (Dm : ℝ) * (c : ℝ) ^ m * (4 : ℝ) ^ m := by exact_mod_cast hq_abs
    have hDm_le : (Dm : ℝ) ≤ Δ ^ m := chudnovsky_scale_le_base_pow (by omega) m
    have hstep := mul_le_mul_of_nonneg_right hDm_le (by positivity : (0 : ℝ) ≤ (c : ℝ) ^ m * (4 : ℝ) ^ m)
    have hB_pow : Δ ^ m * ((c : ℝ) ^ m * (4 : ℝ) ^ m) = B₀ ^ m := by
      dsimp only [B₀]; rw [mul_pow, mul_pow]; ring
    linarith
  have hBm_abs : |(B_m : ℝ)| ≤ B₀ ^ m := by
    have hq_abs : |(B_m : ℚ)| ≤ ((Dm : ℕ) : ℚ) * (c : ℚ) ^ m * (4 : ℚ) ^ m := by
      rw [← hBm', abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hQ_bd.1)]
      exact mul_le_mul_of_nonneg_left hQ_bd.2.2 (by positivity)
    have hr_abs : |(B_m : ℝ)| ≤ (Dm : ℝ) * (c : ℝ) ^ m * (4 : ℝ) ^ m := by exact_mod_cast hq_abs
    have hDm_le : (Dm : ℝ) ≤ Δ ^ m := chudnovsky_scale_le_base_pow (by omega) m
    have hstep := mul_le_mul_of_nonneg_right hDm_le (by positivity : (0 : ℝ) ≤ (c : ℝ) ^ m * (4 : ℝ) ^ m)
    have hB_pow : Δ ^ m * ((c : ℝ) ^ m * (4 : ℝ) ^ m) = B₀ ^ m := by
      dsimp only [B₀]; rw [mul_pow, mul_pow]; ring
    linarith
  have hL_le : |(L_m : ℝ)| ≤ B₀ ^ m * (|(x : ℝ)| + |(y : ℝ)|) := by
    have htri : |(L_m : ℝ)| ≤ |(y : ℝ)| * |(A_m : ℝ)| + |(x : ℝ)| * |(B_m : ℝ)| := by
      have : (L_m : ℝ) = (y : ℝ) * (A_m : ℝ) - (x : ℝ) * (B_m : ℝ) := by dsimp only [L_m]; push_cast; ring
      rw [this]
      calc |(y : ℝ) * (A_m : ℝ) - (x : ℝ) * (B_m : ℝ)|
          ≤ |(y : ℝ) * (A_m : ℝ)| + |(x : ℝ) * (B_m : ℝ)| := abs_sub _ _
        _ = |(y : ℝ)| * |(A_m : ℝ)| + |(x : ℝ)| * |(B_m : ℝ)| := by rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hAm_abs (abs_nonneg (y : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hBm_abs (abs_nonneg (x : ℝ))
    linarith
  -- Combine `M^(E-1) ≤ B₀^m * (|x| + |y|)` with `2 * m ≤ E + 1` and `B₀ ≥ 1`!
  have hB₀_ge1 : 1 ≤ B₀ := by
    dsimp only [B₀, Δ]
    have h4 := four_le_four_mul_chudnovskyBase (n := n) (c := c) (by omega) hc_pos
    linarith
  have hm_rle : (m : ℝ) ≤ ((E : ℝ) + 1) / 2 := by
    have h2m : 2 * m ≤ E + 1 := by omega
    have h2mr : 2 * (m : ℝ) ≤ (E : ℝ) + 1 := by exact_mod_cast h2m
    linarith
  have hB₀_m_le : B₀ ^ m ≤ B₀ ^ (((E : ℝ) + 1) / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hB₀_ge1 hm_rle
  have hB₀_split : B₀ ^ (((E : ℝ) + 1) / 2) = B₀ ^ ((E : ℝ) / 2) * Real.sqrt B₀ := by
    rw [show ((E : ℝ) + 1) / 2 = (E : ℝ) / 2 + 1 / 2 by ring, Real.rpow_add hB₀_pos,
      Real.sqrt_eq_rpow]
  have hME_le : (M : ℝ) ^ E ≤ (M : ℝ) * Real.sqrt B₀ * B₀ ^ ((E : ℝ) / 2) * (|(x : ℝ)| + |(y : ℝ)|) := by
    have h1 : (M : ℝ) ^ (E - 1) ≤ B₀ ^ ((E : ℝ) / 2) * Real.sqrt B₀ * (|(x : ℝ)| + |(y : ℝ)|) := by
      have hL1 : (M : ℝ) ^ (E - 1) ≤ B₀ ^ m * (|(x : ℝ)| + |(y : ℝ)|) := by
        simpa [Nat.cast_pow] using le_trans hL_ge hL_le
      have hL2 : B₀ ^ m * (|(x : ℝ)| + |(y : ℝ)|) ≤
          B₀ ^ (((E : ℝ) + 1) / 2) * (|(x : ℝ)| + |(y : ℝ)|) :=
        mul_le_mul_of_nonneg_right hB₀_m_le (by positivity)
      rw [hB₀_split] at hL2
      exact le_trans hL1 hL2
    have hM_split : (M : ℝ) ^ E = (M : ℝ) * (M : ℝ) ^ (E - 1) := by
      conv_lhs => rw [show E = (E - 1) + 1 by omega, pow_succ]
      ring
    rw [hM_split]
    have h2 := mul_le_mul_of_nonneg_left h1 hM_rpos.le
    linarith
  -- Part 1: Divide by `B₀^(E/2)` to get `A_p^(E/2) ≤ M * √B₀ * (|x| + |y|)`!
  have hAp_pow_eq : A_p ^ ((E : ℝ) / 2) = (M : ℝ) ^ E / B₀ ^ ((E : ℝ) / 2) := by
    dsimp only [A_p]
    rw [Real.div_rpow (by positivity) hB₀_pos.le, ← Real.rpow_natCast (M : ℝ) 2,
      ← Real.rpow_mul hM_rpos.le, show ((2 : ℕ) : ℝ) * ((E : ℝ) / 2) = (E : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hpart1 : A_p ^ ((E : ℝ) / 2) ≤ (M : ℝ) * Real.sqrt B₀ * (|(x : ℝ)| + |(y : ℝ)|) := by
    rw [hAp_pow_eq, div_le_iff₀ (Real.rpow_pos_of_pos hB₀_pos _)]
    linarith
  -- Part 2: Raise Part 1 to `2 * log M / log A_p > 0`!
  have hlogAp_pos : 0 < Real.log A_p := Real.log_pos hAp_gt1
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM_rgt1
  have hexp_pos : 0 < 2 * Real.log (M : ℝ) / Real.log A_p := by positivity
  have hpart2 : (M : ℝ) ^ E ≤
      ((M : ℝ) * Real.sqrt B₀ * (|(x : ℝ)| + |(y : ℝ)|)) ^
        (2 * Real.log (M : ℝ) / Real.log A_p) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ A_p) _) hpart1 hexp_pos.le
    rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ A_p)] at h1
    have hcancel : (E : ℝ) / 2 * (2 * Real.log (M : ℝ) / Real.log A_p) =
        (E : ℝ) * Real.log (M : ℝ) / Real.log A_p := by ring
    rw [hcancel] at h1
    have hlhs : A_p ^ ((E : ℝ) * Real.log (M : ℝ) / Real.log A_p) = (M : ℝ) ^ E := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < A_p),
        show Real.log A_p * ((E : ℝ) * Real.log (M : ℝ) / Real.log A_p) =
          Real.log (M : ℝ) * (E : ℝ) by field_simp [hlogAp_pos.ne'],
        ← Real.rpow_def_of_pos hM_rpos, Real.rpow_natCast]
    rwa [hlhs] at h1
  exact ⟨hpart1, hpart2⟩

/-! ## 제4부: 아르키메데스 + $p$-진 혼합 다중자리 배척 이분법 (모듈 104의 $k < \sqrt{c}$ 장벽 돌파!) -/

private lemma two_mul_add_one_le_three_mul_three_halves_pow' (r : ℕ) :
    (2 * (r : ℝ) + 1) / (3 : ℝ) ^ r ≤ 3 / (2 : ℝ) ^ r := by
  have hnum : (2 * (r : ℝ) + 1) * (2 : ℝ) ^ r ≤ 3 * (3 : ℝ) ^ r := by
    induction r with
    | zero => norm_num
    | succ m ih =>
      rcases m with _ | m'
      · norm_num
      · rcases m' with _ | m''
        · norm_num
        · push_cast at ih ⊢
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (m'' + 1 + 1) := by positivity
          have hm_nn : (0 : ℝ) ≤ (m'' : ℝ) := Nat.cast_nonneg m''
          have hstep2 : (4 : ℝ) * (2 : ℝ) ^ (m'' + 1 + 1) ≤
              (2 * ((m'' : ℝ) + 1 + 1) + 1) * (2 : ℝ) ^ (m'' + 1 + 1) := by nlinarith
          have hlhs : (2 * ((m'' : ℝ) + 1 + 1 + 1) + 1) * (2 : ℝ) ^ (m'' + 1 + 1 + 1) =
              2 * ((2 * ((m'' : ℝ) + 1 + 1) + 1) * (2 : ℝ) ^ (m'' + 1 + 1)) +
                4 * (2 : ℝ) ^ (m'' + 1 + 1) := by rw [pow_succ]; ring
          have hrhs : 3 * (3 : ℝ) ^ (m'' + 1 + 1 + 1) = 3 * (3 * (3 : ℝ) ^ (m'' + 1 + 1)) := by
            rw [pow_succ]; ring
          linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact hnum

private lemma choose_two_mul_le_four_pow' (r : ℕ) : ((2 * r).choose r : ℝ) ≤ (4 : ℝ) ^ r := by
  have h1 : (2 * r).choose r ≤ 2 ^ (2 * r) := by
    have hsum := Nat.sum_range_choose (2 * r)
    have hmem : r ∈ Finset.range (2 * r + 1) := Finset.mem_range.mpr (by omega)
    exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem) hsum.le
  have h2 : (2 ^ (2 * r) : ℕ) = 4 ^ r := by rw [pow_mul]; norm_num
  rw [h2] at h1
  exact_mod_cast h1

/-- **정리 105.4 (`effective_hybrid_multiplace_repulsion_dichotomy` — 아르키메데스 + $p$-진 혼합 다중자리 배척)**:
$n \ge 2$, $1 \le k$, $2 k \le c$, $b := c - k$, $M \mid k$, $\gcd(M, n c) = 1$, $M \ge 1$에 대해
$$A_{\mathrm{hyb}} \;:=\; \frac{2 b^2 M^2}{\Delta_{\mathrm{Ch}}(n) \cdot c \cdot k^2} \;>\; 1$$
이라 하자 ($k = M \le c/2$일 때 $A_{\mathrm{hyb}} = \frac{2 b^2}{\Delta_{\mathrm{Ch}}(n) c} > 1$이므로,
모듈 104의 $k < \sqrt{c}$ 장벽을 돌파하여 $k \le c/2$ 전체에서 작동!).
임의의 $y \ge 1$, $x \in \mathbb{Z}$, $E \ge 1$이 $\gcd(y, M) = 1$,
$(\forall p\text{ 소수}, p \mid M \implies (p : \mathbb{Z}) \mid (x - y))$,
$(M^E : \mathbb{Z}) \mid (b y^n - c x^n)$을 만족할 때,
$r := \lfloor \max(0, \log(6 y / (n M)) / \log A_{\mathrm{hyb}}) \rfloor + 1$에 대해 **둘 중 하나**가 반드시 성립한다:
1. $E \le 2 r + 2$, 또는
2. $2 r + 3 \le E$이고, 어떤 $m \in \{r, r + 1\}$에 대해 **동시 다중자리 배척 부등식**
   $$\frac{(M : \mathbb{R})}{2} \cdot \left(\frac{(M : \mathbb{R})^2}{4 \Delta_{\mathrm{Ch}}(n) (c : \mathbb{R})}\right)^m
     \;\le\; \bigl|(y : \mathbb{R}) \cdot ((b : \mathbb{R}) / (c : \mathbb{R}))^{1 / (n : \mathbb{R})} - (x : \mathbb{R})\bigr|$$
   이 성립한다! (특히 $M^2 \ge 4 \Delta_{\mathrm{Ch}}(n) c$이면 $\frac{M}{2} \le |y (b/c)^{1/n} - x|$!) -/
theorem effective_hybrid_multiplace_repulsion_dichotomy
    {n c k M E : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkc : 2 * k ≤ c)
    (hMk : M ∣ k) (hMnc : M.Coprime (n * c)) (hM : 1 ≤ M) (hE : 1 ≤ E)
    (hA_gt1 : 1 < (2 * ((c - k : ℕ) : ℝ) ^ 2 * (M : ℝ) ^ 2) /
      (chudnovskyBase n * (c : ℝ) * (k : ℝ) ^ 2))
    {y : ℕ} (hy : 1 ≤ y) (x : ℤ) (hyM : Int.gcd (y : ℤ) M = 1)
    (hxy_mod : ∀ p : ℕ, p.Prime → p ∣ M → (p : ℤ) ∣ (x - (y : ℤ)))
    (hME : ((M ^ E : ℕ) : ℤ) ∣ (((c - k : ℕ) : ℤ) * (y : ℤ) ^ n - (c : ℤ) * x ^ n)) :
    let Δ : ℝ := chudnovskyBase n
    let b : ℕ := c - k
    let A_hyb : ℝ := (2 * (b : ℝ) ^ 2 * (M : ℝ) ^ 2) / (Δ * (c : ℝ) * (k : ℝ) ^ 2)
    let r : ℕ := Nat.floor (max 0 (Real.log (6 * (y : ℝ) / ((n : ℝ) * (M : ℝ))) / Real.log A_hyb)) + 1
    E ≤ 2 * r + 2 ∨
    (2 * r + 3 ≤ E ∧ ∃ m : ℕ, r ≤ m ∧ m ≤ r + 1 ∧
      ((M : ℝ) / 2) * ((M : ℝ) ^ 2 / (4 * Δ * (c : ℝ))) ^ m ≤
        |(y : ℝ) * ((b : ℝ) / (c : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) - (x : ℝ)|) := by
  intro Δ b A_hyb r
  by_cases hE_le : E ≤ 2 * r + 2
  · exact Or.inl hE_le
  · right
    have hE_ge : 2 * r + 3 ≤ E := by omega
    refine ⟨hE_ge, ?_⟩
    have hn_pos : 0 < n := by omega
    have hc_pos : 0 < c := by omega
    have hb_pos : 1 ≤ b := by omega
    have hbc : b < c := by omega
    have hcb_eq : c - b = k := by dsimp only [b]; omega
    have hΔ_pos : 0 < Δ := chudnovskyBase_pos (by omega)
    have hc_rpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
    have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hb_rpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hy_rpos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
    have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hlogA_pos : 0 < Real.log A_hyb := Real.log_pos hA_gt1
    -- Show `6 * y / (n * M) < A_hyb ^ r`!
    have h6y_lt : 6 * (y : ℝ) / ((n : ℝ) * (M : ℝ)) < A_hyb ^ r := by
      have hlt : Real.log (6 * (y : ℝ) / ((n : ℝ) * (M : ℝ))) / Real.log A_hyb < (r : ℝ) := by
        calc Real.log (6 * (y : ℝ) / ((n : ℝ) * (M : ℝ))) / Real.log A_hyb
            ≤ max 0 (Real.log (6 * (y : ℝ) / ((n : ℝ) * (M : ℝ))) / Real.log A_hyb) := le_max_right _ _
          _ < (r : ℝ) := by dsimp only [r]; push_cast; exact Nat.lt_floor_add_one _
      have h1 : Real.log (6 * (y : ℝ) / ((n : ℝ) * (M : ℝ))) < Real.log A_hyb * (r : ℝ) := by
        have := (div_lt_iff₀ hlogA_pos).mp hlt; linarith
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (by positivity), ← Real.rpow_def_of_pos (by linarith : 0 < A_hyb),
        Real.rpow_natCast] at h2
      exact h2
    -- Pick `m ∈ {r, r + 1}` with `y * P̂_m(k/c) - x * Q̂_m(k/c) ≠ 0`!
    set α : ℚ := (1 : ℚ) / (n : ℚ)
    have hα0 : (0 : ℚ) < α := by dsimp only [α]; positivity
    have hα1 : α < (1 : ℚ) := by
      dsimp only [α]; rw [div_lt_one (by exact_mod_cast hn_pos)]; exact_mod_cast (by omega : 1 < n)
    set zQ : ℚ := (k : ℚ) / (c : ℚ)
    have hzQ_ne : zQ ≠ 0 := div_ne_zero (by exact_mod_cast (by omega : k ≠ 0)) (by exact_mod_cast hc_pos.ne')
    have hnbz := padeHat_not_both_zero hα0 hα1 r hzQ_ne ((x : ℚ) / (y : ℚ))
    have hex_m : ∃ m : ℕ, r ≤ m ∧ m ≤ r + 1 ∧
        (y : ℚ) * Polynomial.eval zQ (padeHat α m) -
          (x : ℚ) * Polynomial.eval zQ (padeHat (-α) m) ≠ 0 := by
      have hyQ : (y : ℚ) ≠ 0 := by exact_mod_cast (by omega : y ≠ 0)
      rcases hnbz with h0 | h1
      · refine ⟨r, le_rfl, Nat.le_succ r, fun heq => h0 ?_⟩; field_simp [hyQ]; linarith
      · refine ⟨r + 1, Nat.le_succ r, le_rfl, fun heq => h1 ?_⟩; field_simp [hyQ]; linarith
    rcases hex_m with ⟨m, hrm, hmr1, hnz_m⟩
    refine ⟨m, hrm, hmr1, ?_⟩
    -- Integer Padé evaluations `A_m, B_m` at index `m`:
    set Dm : ℕ := n ^ m * chudnovskyMul n m
    have hDm_pos : 0 < Dm := mul_pos (pow_pos hn_pos m) (chudnovskyMul_pos n m)
    rcases padeHat_chudnovsky_eval_isInt hn_pos hc_pos (1 : ℤ) (k : ℤ) m with ⟨A_m, hAm⟩
    rcases padeHat_chudnovsky_eval_isInt hn_pos hc_pos (-1 : ℤ) (k : ℤ) m with ⟨B_m, hBm⟩
    have hAm' : ((Dm : ℕ) : ℚ) * (c : ℚ) ^ m *
        Polynomial.eval (((c - b : ℕ) : ℚ) / (c : ℚ)) (padeHat α m) = (A_m : ℚ) := by
      rw [hcb_eq]; simpa [Dm, α] using hAm
    have hBm' : ((Dm : ℕ) : ℚ) * (c : ℚ) ^ m *
        Polynomial.eval (((c - b : ℕ) : ℚ) / (c : ℚ)) (padeHat (-α) m) = (B_m : ℚ) := by
      have hneg : ((-1 : ℤ) : ℚ) / (n : ℚ) = -α := by dsimp only [α]; push_cast; ring
      rw [hneg] at hBm
      rw [hcb_eq]; simpa [Dm] using hBm
    -- Divisibility: `2 * m + 1 ≤ 2 * r + 3 ≤ E`, so `M^(2m + 1) ∣ L_m`!
    have hMk' : M ∣ (c - b) := by rwa [hcb_eq]
    have hdvd := (mahler_composite_pade_divisibility_exact hn hb_pos hbc hMk' hMnc hE hAm' hBm').2
      x (y : ℤ) hyM hxy_mod hME
    have hmin_eq : min (2 * m + 1) E = 2 * m + 1 := Nat.min_eq_left (by omega)
    rw [hmin_eq] at hdvd
    set L_m : ℤ := (y : ℤ) * A_m - x * B_m
    have hL_ne : L_m ≠ 0 := by
      intro h0
      have hq : ((Dm : ℕ) : ℚ) * (c : ℚ) ^ m *
          ((y : ℚ) * Polynomial.eval zQ (padeHat α m) -
            (x : ℚ) * Polynomial.eval zQ (padeHat (-α) m)) = 0 := by
        have : ((L_m : ℤ) : ℚ) = 0 := by exact_mod_cast h0
        dsimp only [L_m] at this
        push_cast at this
        rw [hcb_eq] at hAm' hBm'
        rw [← hAm', ← hBm'] at this
        dsimp only [zQ]; linarith
      have hDmQ : ((Dm : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hDm_pos.ne'
      have hcQ : (c : ℚ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast hc_pos.ne')
      exact hnz_m ((mul_eq_zero.mp hq).resolve_left (mul_ne_zero hDmQ hcQ))
    have hL_ge : (M : ℝ) ^ (2 * m + 1) ≤ |(L_m : ℝ)| := by
      have hnat : M ^ (2 * m + 1) ≤ L_m.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hL_ne) (Int.natCast_dvd.mp hdvd)
      have hr : ((M ^ (2 * m + 1) : ℕ) : ℝ) ≤ (L_m.natAbs : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_pow] at hr
      have habs : (L_m.natAbs : ℝ) = |(L_m : ℝ)| := by
        simpa [Int.cast_abs] using congrArg (Int.cast (R := ℝ)) (Int.natCast_natAbs L_m)
      rwa [habs] at hr
    -- Archimedean decomposition of `L_m` into Term 1 (archimedean Padé error) + Term 2 (`|y*θ - x|`)!
    set zR : ℝ := (k : ℝ) / (c : ℝ)
    have hzR0 : 0 < zR := div_pos hk_rpos hc_rpos
    have hzR1 : zR ≤ 1 / 2 := by
      dsimp only [zR]; rw [div_le_div_iff₀ hc_rpos (by norm_num)]
      have : 2 * (k : ℝ) ≤ (c : ℝ) := by exact_mod_cast hkc
      linarith
    have h1mz_eq : 1 - zR = (b : ℝ) / (c : ℝ) := by
      dsimp only [zR, b]
      rw [Nat.cast_sub (by omega : k ≤ c)]
      field_simp [hc_rpos.ne']
    set Pval : ℝ := ((padeP α m).map (Rat.castHom ℝ)).eval zR
    set Qval : ℝ := ((padeQ α m).map (Rat.castHom ℝ)).eval zR
    set θ : ℝ := ((b : ℝ) / (c : ℝ)) ^ ((1 : ℝ) / (n : ℝ))
    have hαR : (α : ℝ) = (1 : ℝ) / (n : ℝ) := by simp [α]
    have hP_cast : ((Polynomial.eval zQ (padeHat α m) : ℚ) : ℝ) = ((2 * m).choose m : ℝ) * Pval := by
      rw [padeHat_eq_choose_mul_padeP α m, Polynomial.eval_mul, Polynomial.eval_C]
      push_cast; congr 1
      have hhom := Polynomial.hom_eval₂ (padeP α m) (RingHom.id ℚ) (Rat.castHom ℝ) zQ
      change (Rat.castHom ℝ) (Polynomial.eval₂ (RingHom.id ℚ) zQ (padeP α m)) = _
      rw [hhom, ← Polynomial.eval_map]; simp [Pval, zQ, zR]
    have hQ_cast : ((Polynomial.eval zQ (padeHat (-α) m) : ℚ) : ℝ) = ((2 * m).choose m : ℝ) * Qval := by
      rw [padeHat_neg_eq_choose_mul_padeQ α m, Polynomial.eval_mul, Polynomial.eval_C]
      push_cast; congr 1
      have hhom := Polynomial.hom_eval₂ (padeQ α m) (RingHom.id ℚ) (Rat.castHom ℝ) zQ
      change (Rat.castHom ℝ) (Polynomial.eval₂ (RingHom.id ℚ) zQ (padeQ α m)) = _
      rw [hhom, ← Polynomial.eval_map]; simp [Qval, zQ, zR]
    have hL_real : (L_m : ℝ) = (Dm : ℝ) * (c : ℝ) ^ m * ((2 * m).choose m : ℝ) *
        ((y : ℝ) * (Pval - θ * Qval) + Qval * ((y : ℝ) * θ - (x : ℝ))) := by
      have hq : (L_m : ℚ) = ((Dm : ℕ) : ℚ) * (c : ℚ) ^ m *
          ((y : ℚ) * Polynomial.eval zQ (padeHat α m) -
            (x : ℚ) * Polynomial.eval zQ (padeHat (-α) m)) := by
        dsimp only [L_m]
        push_cast
        rw [hcb_eq] at hAm' hBm'
        rw [← hAm', ← hBm']; dsimp only [zQ]; ring
      have hcast : ((L_m : ℚ) : ℝ) = (L_m : ℝ) := by simp
      rw [← hcast, hq]; push_cast; rw [hP_cast, hQ_cast]; ring
    have h1mz_pos : 0 < 1 - zR := by linarith
    have herr := pade_approx_error_all_deg hα0 hα1 hzR0 hzR1 m
    rw [hαR, h1mz_eq] at herr
    have hQ_nn : 0 ≤ Qval := le_trans (pow_nonneg h1mz_pos.le m) (padeQ_real_bounds hα0 hα1 hzR0.le hzR1 m).1
    have hQ_le1 : Qval ≤ 1 := padeQ_real_le_one hα0 hα1 hzR0.le hzR1 m
    have hDm_le : (Dm : ℝ) ≤ Δ ^ m := chudnovsky_scale_le_base_pow (by omega) m
    have hch_le : ((2 * m).choose m : ℝ) ≤ (4 : ℝ) ^ m := choose_two_mul_le_four_pow' m
    -- Term 1 bound: `T1 < (1 / 2) * M ^ (2 * m + 1)`!
    have hT1_lt : (Dm : ℝ) * (c : ℝ) ^ m * ((2 * m).choose m : ℝ) *
        ((y : ℝ) * (Pval - θ * Qval)) < (1 / 2) * (M : ℝ) ^ (2 * m + 1) := by
      have hkap_r : (padeKappa α m : ℝ) ≤ (1 / (n : ℝ)) / (12 : ℝ) ^ m := by
        have : (padeKappa α m : ℝ) ≤ (α : ℝ) / (12 : ℝ) ^ m := by
          exact_mod_cast padeKappa_le hα0 hα1 m
        rwa [hαR] at this
      have hz_div : zR / (1 - zR) = (k : ℝ) / (b : ℝ) := by
        rw [h1mz_eq]; dsimp only [zR]; field_simp [hc_rpos.ne', hb_rpos.ne']
      have hz_div_le1 : zR / (1 - zR) ≤ 1 := by
        rw [hz_div, div_le_one hb_rpos]
        have : k ≤ b := by dsimp only [b]; omega
        exact_mod_cast this
      have herr_step : Pval - θ * Qval ≤
          (1 / (n : ℝ)) * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m) * ((k : ℝ) / (b : ℝ)) ^ (2 * m + 1) := by
        have h1 : Pval - θ * Qval ≤
            ((2 * (m : ℝ) + 1) * (padeKappa α m : ℝ) * zR ^ (2 * m + 1)) /
              ((b : ℝ) / (c : ℝ)) ^ (2 * m + 1) := herr.2
        rw [← h1mz_eq] at h1
        have h2 : (2 * (m : ℝ) + 1) * (padeKappa α m : ℝ) ≤
            (1 / (n : ℝ)) * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m) := by
          have := mul_le_mul_of_nonneg_left hkap_r (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) + 1)
          linarith [show (2 * (m : ℝ) + 1) * ((1 / (n : ℝ)) / (12 : ℝ) ^ m) =
            (1 / (n : ℝ)) * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m) by ring]
        rw [← hz_div, div_pow]
        calc Pval - θ * Qval
            ≤ ((2 * (m : ℝ) + 1) * (padeKappa α m : ℝ)) * (zR ^ (2 * m + 1) / (1 - zR) ^ (2 * m + 1)) := by
              linarith [show ((2 * (m : ℝ) + 1) * (padeKappa α m : ℝ) * zR ^ (2 * m + 1)) / (1 - zR) ^ (2 * m + 1) =
                ((2 * (m : ℝ) + 1) * (padeKappa α m : ℝ)) * (zR ^ (2 * m + 1) / (1 - zR) ^ (2 * m + 1)) by ring]
          _ ≤ ((1 / (n : ℝ)) * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m)) *
                (zR ^ (2 * m + 1) / (1 - zR) ^ (2 * m + 1)) :=
              mul_le_mul_of_nonneg_right h2 (div_nonneg (pow_nonneg hzR0.le _) (pow_nonneg h1mz_pos.le _))
      have hcomb : ((2 * m).choose m : ℝ) * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m) ≤ 3 / (2 : ℝ) ^ m := by
        have h1 := mul_le_mul_of_nonneg_right hch_le (by positivity : (0 : ℝ) ≤ (2 * (m : ℝ) + 1) / (12 : ℝ) ^ m)
        have h2 : (4 : ℝ) ^ m * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m) = (2 * (m : ℝ) + 1) / (3 : ℝ) ^ m := by
          have h12 : (12 : ℝ) ^ m = (4 : ℝ) ^ m * (3 : ℝ) ^ m := by rw [← mul_pow]; norm_num
          rw [h12]
          field_simp [show (4 : ℝ) ^ m ≠ 0 by positivity, show (3 : ℝ) ^ m ≠ 0 by positivity]
        linarith [two_mul_add_one_le_three_mul_three_halves_pow' m]
      have hpow_kb : ((k : ℝ) / (b : ℝ)) ^ (2 * m + 1) ≤ (((k : ℝ) / (b : ℝ)) ^ 2) ^ m := by
        rw [pow_succ, ← pow_mul]
        exact mul_le_of_le_one_right (by positivity) (by rw [← hz_div]; exact hz_div_le1)
      have hT1_le : (Dm : ℝ) * (c : ℝ) ^ m * ((2 * m).choose m : ℝ) *
          ((y : ℝ) * (Pval - θ * Qval)) ≤
          (3 * (y : ℝ) / ((n : ℝ) * (M : ℝ))) * (M : ℝ) ^ (2 * m + 1) * A_hyb⁻¹ ^ m := by
        have h1 : (Dm : ℝ) * (c : ℝ) ^ m * ((2 * m).choose m : ℝ) * ((y : ℝ) * (Pval - θ * Qval)) ≤
            Δ ^ m * (c : ℝ) ^ m * (((2 * m).choose m : ℝ) * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m)) *
              ((y : ℝ) * (1 / (n : ℝ)) * ((k : ℝ) / (b : ℝ)) ^ (2 * m + 1)) := by
          have hDm_c := mul_le_mul_of_nonneg_right hDm_le (by positivity : (0 : ℝ) ≤ (c : ℝ) ^ m)
          have hyP := mul_le_mul_of_nonneg_left herr_step hy_rpos.le
          have hstep := mul_le_mul hDm_c
            (mul_le_mul_of_nonneg_left hyP (by positivity : (0 : ℝ) ≤ ((2 * m).choose m : ℝ)))
            (by have := herr.1; positivity) (by positivity)
          linarith [hstep, show Δ ^ m * (c : ℝ) ^ m *
            (((2 * m).choose m : ℝ) * ((y : ℝ) * ((1 / (n : ℝ)) * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m) *
              ((k : ℝ) / (b : ℝ)) ^ (2 * m + 1)))) =
            Δ ^ m * (c : ℝ) ^ m * (((2 * m).choose m : ℝ) * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m)) *
              ((y : ℝ) * (1 / (n : ℝ)) * ((k : ℝ) / (b : ℝ)) ^ (2 * m + 1)) by ring]
        have h2 : Δ ^ m * (c : ℝ) ^ m * (((2 * m).choose m : ℝ) * ((2 * (m : ℝ) + 1) / (12 : ℝ) ^ m)) *
              ((y : ℝ) * (1 / (n : ℝ)) * ((k : ℝ) / (b : ℝ)) ^ (2 * m + 1)) ≤
            Δ ^ m * (c : ℝ) ^ m * (3 / (2 : ℝ) ^ m) *
              ((y : ℝ) * (1 / (n : ℝ)) * (((k : ℝ) / (b : ℝ)) ^ 2) ^ m) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcomb (by positivity))
            (mul_le_mul_of_nonneg_left hpow_kb (by positivity))
            (by positivity) (by positivity)
        have heq_rhs : Δ ^ m * (c : ℝ) ^ m * (3 / (2 : ℝ) ^ m) *
              ((y : ℝ) * (1 / (n : ℝ)) * (((k : ℝ) / (b : ℝ)) ^ 2) ^ m) =
            (3 * (y : ℝ) / ((n : ℝ) * (M : ℝ))) * (M : ℝ) ^ (2 * m + 1) * A_hyb⁻¹ ^ m := by
          have hAinv : A_hyb⁻¹ = (Δ * (c : ℝ) * (k : ℝ) ^ 2) / (2 * (b : ℝ) ^ 2 * (M : ℝ) ^ 2) := by
            dsimp only [A_hyb]; rw [inv_div]
          rw [hAinv]
          simp only [div_pow, mul_pow, pow_succ, ← pow_mul]
          have hM_2m : (M : ℝ) ^ (2 * m) = ((M : ℝ) ^ 2) ^ m := by rw [← pow_mul]
          have hM_ne : ((M : ℝ) ^ 2) ^ m ≠ 0 := by positivity
          field_simp [hM_rpos.ne', hb_rpos.ne', hn_rpos.ne', hM_ne,
            show (2 : ℝ) ^ m ≠ 0 by positivity]
          rw [← pow_mul, mul_comm m 2]
          simp
        exact le_trans (le_trans h1 h2) (le_of_eq heq_rhs)
      refine lt_of_le_of_lt hT1_le ?_
      have hAm : A_hyb ^ r ≤ A_hyb ^ m := pow_le_pow_right₀ hA_gt1.le hrm
      have h6y_Am : 6 * (y : ℝ) / ((n : ℝ) * (M : ℝ)) < A_hyb ^ m := lt_of_lt_of_le h6y_lt hAm
      have hAm_pos : 0 < A_hyb ^ m := pow_pos (by linarith) m
      rw [inv_pow]
      have hcoeff_lt : (3 * (y : ℝ) / ((n : ℝ) * (M : ℝ))) * (A_hyb ^ m)⁻¹ < 1 / 2 := by
        rw [mul_inv_lt_iff₀ hAm_pos]
        have h3eq : 3 * (y : ℝ) / ((n : ℝ) * (M : ℝ)) =
            (1 / 2) * (6 * (y : ℝ) / ((n : ℝ) * (M : ℝ))) := by ring
        linarith
      calc (3 * (y : ℝ) / ((n : ℝ) * (M : ℝ))) * (M : ℝ) ^ (2 * m + 1) * (A_hyb ^ m)⁻¹
          = ((3 * (y : ℝ) / ((n : ℝ) * (M : ℝ))) * (A_hyb ^ m)⁻¹) * (M : ℝ) ^ (2 * m + 1) := by ring
        _ < (1 / 2) * (M : ℝ) ^ (2 * m + 1) :=
            mul_lt_mul_of_pos_right hcoeff_lt (pow_pos hM_rpos _)
    -- Therefore Term 2 ≥ (1/2) * M^(2m + 1), yielding `((M/2) * (M^2 / (4*Δ*c))^m) ≤ |y*θ - x|`!
    have hT2_ge : (1 / 2) * (M : ℝ) ^ (2 * m + 1) ≤
        (Dm : ℝ) * (c : ℝ) ^ m * ((2 * m).choose m : ℝ) * (Qval * |(y : ℝ) * θ - (x : ℝ)|) := by
      have habs_le : |(L_m : ℝ)| ≤
          (Dm : ℝ) * (c : ℝ) ^ m * ((2 * m).choose m : ℝ) * ((y : ℝ) * (Pval - θ * Qval)) +
          (Dm : ℝ) * (c : ℝ) ^ m * ((2 * m).choose m : ℝ) * (Qval * |(y : ℝ) * θ - (x : ℝ)|) := by
        rw [hL_real, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Dm : ℝ) * (c : ℝ) ^ m * ((2 * m).choose m : ℝ))]
        have htri := abs_add_le ((y : ℝ) * (Pval - θ * Qval)) (Qval * ((y : ℝ) * θ - (x : ℝ)))
        rw [abs_of_pos (mul_pos hy_rpos herr.1), abs_mul, abs_of_nonneg hQ_nn] at htri
        have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ (Dm : ℝ) * (c : ℝ) ^ m * ((2 * m).choose m : ℝ))
        linarith
      linarith
    have hscale_le : (Dm : ℝ) * (c : ℝ) ^ m * ((2 * m).choose m : ℝ) * Qval ≤ (4 * Δ * (c : ℝ)) ^ m := by
      have h1 : (Dm : ℝ) * (c : ℝ) ^ m * ((2 * m).choose m : ℝ) ≤ (4 * Δ * (c : ℝ)) ^ m := by
        have hstep := mul_le_mul (mul_le_mul_of_nonneg_right hDm_le (by positivity : (0 : ℝ) ≤ (c : ℝ) ^ m))
          hch_le (by positivity) (by positivity)
        have heq : Δ ^ m * (c : ℝ) ^ m * (4 : ℝ) ^ m = (4 * Δ * (c : ℝ)) ^ m := by
          rw [mul_pow, mul_pow]; ring
        linarith
      calc (Dm : ℝ) * (c : ℝ) ^ m * ((2 * m).choose m : ℝ) * Qval
          ≤ (Dm : ℝ) * (c : ℝ) ^ m * ((2 * m).choose m : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hQ_le1 (by positivity)
        _ ≤ (4 * Δ * (c : ℝ)) ^ m := by linarith
    have hfin : (1 / 2) * (M : ℝ) ^ (2 * m + 1) ≤ (4 * Δ * (c : ℝ)) ^ m * |(y : ℝ) * θ - (x : ℝ)| := by
      have h1 := mul_le_mul_of_nonneg_right hscale_le (abs_nonneg ((y : ℝ) * θ - (x : ℝ)))
      linarith
    have hB_pos : 0 < (4 * Δ * (c : ℝ)) ^ m := by positivity
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ hB_pos]
    have hpowM : (M : ℝ) ^ (2 * m + 1) = (M : ℝ) * ((M : ℝ) ^ 2) ^ m := by
      rw [pow_succ, ← pow_mul]; ring
    rw [hpowM] at hfin
    linarith

/-! ## 제5부: `abc` 거듭제곱 삼중항 & 순수 Thue–Mahler 방정식에의 직접 무-Baker 응용 -/

/-- **정리 105.5 (`effective_zeroBaker_abc_thueMahler_power_bound` — `abc` 거듭제곱 삼중항 & 순수 Thue–Mahler 무-Baker 경계)**:
1. **`abc` 거듭제곱 삼중항 경계**:
   $A + B = C$인 양의 정수 삼중항에서 $A = b y^n$, $C = c x^n$, $B = M^E m_0$
   ($n \ge 2$, $1 \le b < c$, $M \mid (c - b)$, $\gcd(M, n c) = 1$, $A_p = \frac{M^2}{4 \Delta_{\mathrm{Ch}}(n) c} > 1$,
   $E \ge 1$, $\gcd(y, M) = 1$, $\forall p \mid M, p \mid (x - y)$)이면
   $$M^E \;\le\; \Bigl(2 M \sqrt{4 \Delta_{\mathrm{Ch}}(n) c} \cdot C^{1 / n}\Bigr)^{\frac{2 \log M}{\log A_p}}!$$
   (점근 지수 $\frac{2 \log M}{n \log A_p} \to \frac{2}{n}$: 예컨대 $n = 5$에서 $M^E = O(C^{0.4 + \varepsilon})$, Baker 로그 ZERO!)
2. **순수 Thue–Mahler 큰-$E$ 영역의 $y$ 자체 유계**:
   $n \ge 3$, $1 \le k$, $2 k \le c$, $b = c - k$, $M \mid k$, $\gcd(M, n c) = 1$,
   $A_p = \frac{M^2}{4 \Delta_{\mathrm{Ch}}(n) c} > 1$, $A_{\mathrm{hyb}} = \frac{2 b^2 M^2}{\Delta_{\mathrm{Ch}}(n) c k^2} > 1$,
   그리고 $|b y^n - c x^n| = M^E$ ($x, y \ge 1$, $\gcd(y, M) = 1$, $\forall p \mid M, p \mid (x - y)$)인 해가
   큰-$E$ 영역($2 r + 3 \le E$)에 속할 때:
   - **반드시** $\frac{M}{2} \le |y (b/c)^{1/n} - x|$ (초-Roth 상수 배척!),
   - **따라서** $\frac{b M}{2} \cdot y^{n - 1} \le M^E$와 정리 105.3의 상계가 정면 충돌하여,
     $x \le y$인 경우($b y^n \ge c x^n$)
     $$\frac{b M}{2} \cdot y^{n - 1} \;\le\; \Bigl(2 M \sqrt{4 \Delta_{\mathrm{Ch}}(n) c} \cdot y\Bigr)^{\frac{2 \log M}{\log A_p}}!$$
     ($\frac{2 \log M}{\log A_p} < n - 1$일 때 $y$ 자체에 대한 100% 명시적 무-Baker 유계!) -/
theorem effective_zeroBaker_abc_thueMahler_power_bound :
    (∀ {n b c M E m₀ x y : ℕ}, 2 ≤ n → 1 ≤ b → b < c →
      M ∣ (c - b) → M.Coprime (n * c) → 1 ≤ E → 1 ≤ m₀ → 1 ≤ x → 1 ≤ y →
      1 < ((M : ℝ) ^ 2) / (4 * chudnovskyBase n * (c : ℝ)) →
      Int.gcd (y : ℤ) M = 1 →
      (∀ p : ℕ, p.Prime → p ∣ M → (p : ℤ) ∣ ((x : ℤ) - (y : ℤ))) →
      b * y ^ n + M ^ E * m₀ = c * x ^ n →
      let Δ : ℝ := chudnovskyBase n
      let B₀ : ℝ := 4 * Δ * (c : ℝ)
      let A_p : ℝ := (M : ℝ) ^ 2 / B₀
      let C : ℕ := c * x ^ n
      (M : ℝ) ^ E ≤
        (2 * (M : ℝ) * Real.sqrt B₀ * (C : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^
          (2 * Real.log (M : ℝ) / Real.log A_p)) ∧
    (∀ {n c k M E x y : ℕ}, 3 ≤ n → 1 ≤ k → 2 * k ≤ c →
      M ∣ k → M.Coprime (n * c) → 1 ≤ E → 1 ≤ x → 1 ≤ y → x ≤ y →
      1 < ((M : ℝ) ^ 2) / (4 * chudnovskyBase n * (c : ℝ)) →
      1 < (2 * ((c - k : ℕ) : ℝ) ^ 2 * (M : ℝ) ^ 2) /
        (chudnovskyBase n * (c : ℝ) * (k : ℝ) ^ 2) →
      Int.gcd (y : ℤ) M = 1 →
      (∀ p : ℕ, p.Prime → p ∣ M → (p : ℤ) ∣ ((x : ℤ) - (y : ℤ))) →
      ((c - k : ℕ) : ℤ) * (y : ℤ) ^ n - (c : ℤ) * (x : ℤ) ^ n = ((M ^ E : ℕ) : ℤ) →
      let Δ : ℝ := chudnovskyBase n
      let b : ℕ := c - k
      let B₀ : ℝ := 4 * Δ * (c : ℝ)
      let A_p : ℝ := (M : ℝ) ^ 2 / B₀
      let A_hyb : ℝ := (2 * (b : ℝ) ^ 2 * (M : ℝ) ^ 2) / (Δ * (c : ℝ) * (k : ℝ) ^ 2)
      let r : ℕ := Nat.floor (max 0 (Real.log (6 * (y : ℝ) / ((n : ℝ) * (M : ℝ))) / Real.log A_hyb)) + 1
      2 * r + 3 ≤ E →
      ((b : ℝ) * (M : ℝ) / 2) * (y : ℝ) ^ (n - 1) ≤
        (2 * (M : ℝ) * Real.sqrt B₀ * (y : ℝ)) ^
          (2 * Real.log (M : ℝ) / Real.log A_p)) := by
  refine ⟨?_, ?_⟩
  · -- Part 1: `abc` power triple `b * y^n + M^E * m₀ = c * x^n`!
    intro n b c M E m₀ x y hn hb hbc hMk hMnc hE hm₀ hx hy hAp_gt1 hyM hxy_mod habc
    intro Δ B₀ A_p C
    have hME_dvd : ((M ^ E : ℕ) : ℤ) ∣ ((b : ℤ) * (y : ℤ) ^ n - (c : ℤ) * (x : ℤ) ^ n) := by
      refine ⟨-(m₀ : ℤ), ?_⟩
      have habc_z : (b : ℤ) * (y : ℤ) ^ n + ((M ^ E : ℕ) : ℤ) * (m₀ : ℤ) = (c : ℤ) * (x : ℤ) ^ n := by
        exact_mod_cast habc
      linarith
    have hxy_nz : 1 ≤ |(x : ℤ)| + |(y : ℤ)| := by
      have hx1 : (1 : ℤ) ≤ |(x : ℤ)| := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hx
      linarith [abs_nonneg (y : ℤ)]
    have hmah := (effective_mahler_chudnovsky_composite_padic_bound hn hb hbc hMk hMnc hE
      hAp_gt1 hxy_nz hyM hxy_mod hME_dvd).2
    -- Show `|x| + |y| ≤ 2 * C^(1/n)` since `x^n ≤ c*x^n = C` and `y^n ≤ b*y^n ≤ C`!
    have hx_le : (x : ℝ) ≤ (C : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
      have hxn : (x : ℝ) ^ n ≤ (C : ℝ) := by
        dsimp only [C]
        have : x ^ n ≤ c * x ^ n := Nat.le_mul_of_pos_left _ (by omega)
        exact_mod_cast this
      have h1 := Real.rpow_le_rpow (by positivity) hxn (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ))
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel (by exact_mod_cast (by omega : n ≠ 0)), Real.rpow_one] at h1
      exact h1
    have hy_le : (y : ℝ) ≤ (C : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
      have hyn : (y : ℝ) ^ n ≤ (C : ℝ) := by
        dsimp only [C]
        have h1 : y ^ n ≤ b * y ^ n := Nat.le_mul_of_pos_left _ hb
        have h2 : b * y ^ n ≤ c * x ^ n := by omega
        exact_mod_cast le_trans h1 h2
      have h1 := Real.rpow_le_rpow (by positivity) hyn (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ))
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel (by exact_mod_cast (by omega : n ≠ 0)), Real.rpow_one] at h1
      exact h1
    have hsum_le : |((x : ℤ) : ℝ)| + |((y : ℤ) : ℝ)| ≤ 2 * (C : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
      push_cast
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      linarith
    have hM_gt1 : (1 : ℝ) < (M : ℝ) := by
      by_contra hle
      have hM_le1 : (M : ℝ) ≤ 1 := by linarith
      have hB₀_ge4 : 4 ≤ B₀ := four_le_four_mul_chudnovskyBase (by omega) (by omega)
      have hM2 : (M : ℝ) ^ 2 ≤ 1 := by nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
      have hAp_le : A_p ≤ 1 / 4 := by dsimp only [A_p]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith [hAp_gt1]
    have hexp_nn : 0 ≤ 2 * Real.log (M : ℝ) / Real.log A_p :=
      div_nonneg (mul_nonneg (by norm_num) (Real.log_pos hM_gt1).le) (Real.log_pos hAp_gt1).le
    refine le_trans hmah ?_
    apply Real.rpow_le_rpow (by positivity) _ hexp_nn
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (M : ℝ) * Real.sqrt B₀)
    linarith
  · -- Part 2: Pure Thue–Mahler big-`E` regime!
    intro n c k M E x y hn hk hkc hMk hMnc hE hx hy hxy hAp_gt1 hAhyb_gt1 hyM hxy_mod heq
    intro Δ b B₀ A_p A_hyb r hE_big
    have hb_pos : 1 ≤ b := by dsimp only [b]; omega
    have hbc : b < c := by dsimp only [b]; omega
    have hcb_eq : c - b = k := by dsimp only [b]; omega
    have hM_pos : 1 ≤ M := by
      by_contra h0
      have hM0 : M = 0 := by omega
      subst hM0
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div] at hAp_gt1
      linarith
    have hME_dvd : ((M ^ E : ℕ) : ℤ) ∣ (((c - k : ℕ) : ℤ) * (y : ℤ) ^ n - (c : ℤ) * (x : ℤ) ^ n) := by
      rw [heq]
    -- Apply Theorem 105.4 (Hybrid Dichotomy): since `2 * r + 3 ≤ E`, Case 2 MUST hold!
    have hdich := effective_hybrid_multiplace_repulsion_dichotomy (by omega) hk hkc hMk hMnc hM_pos hE
      hAhyb_gt1 hy (x : ℤ) hyM hxy_mod hME_dvd
    have hcase2 : ∃ m : ℕ, r ≤ m ∧ m ≤ r + 1 ∧
        ((M : ℝ) / 2) * A_p ^ m ≤
          |(y : ℝ) * ((b : ℝ) / (c : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) - (x : ℝ)| := by
      change E ≤ 2 * r + 2 ∨ (2 * r + 3 ≤ E ∧ ∃ m : ℕ, r ≤ m ∧ m ≤ r + 1 ∧
        ((M : ℝ) / 2) * A_p ^ m ≤
          |(y : ℝ) * ((b : ℝ) / (c : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) - (x : ℝ)|) at hdich
      rcases hdich with hle | ⟨_, hm⟩
      · omega
      · exact hm
    rcases hcase2 with ⟨m, _, _, hrep⟩
    -- Since `A_p > 1`, `A_p ^ m ≥ 1`, hence `M / 2 ≤ |y * (b/c)^(1/n) - x|`!
    have hrep_M : (M : ℝ) / 2 ≤ |(y : ℝ) * ((b : ℝ) / (c : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) - (x : ℝ)| := by
      have h1 : (1 : ℝ) ≤ A_p ^ m := one_le_pow₀ hAp_gt1.le
      have h2 : (M : ℝ) / 2 ≤ ((M : ℝ) / 2) * A_p ^ m := by nlinarith [show (0 : ℝ) < (M : ℝ) by exact_mod_cast hM_pos]
      exact le_trans h2 hrep
    -- Lower bound `M^E = b*y^n - c*x^n` via `|y*θ - x| ≥ M/2`:
    -- Wait: `b*y^n - c*x^n = c * ((y*θ)^n - x^n) = c * (y*θ - x) * ∑_{i<n} (y*θ)^i * x^(n-1-i)`!
    -- Since `b*y^n > c*x^n`, we have `y*θ > x > 0`, and EVERY term `(y*θ)^i * x^(n-1-i) ≥ 0`,
    -- and the `i = n - 1` term is `(y*θ)^(n-1) = y^(n-1) * (b/c)^((n-1)/n) ≥ y^(n-1) * (b/c)`!
    set θ : ℝ := ((b : ℝ) / (c : ℝ)) ^ ((1 : ℝ) / (n : ℝ))
    have hc_rpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have hb_rpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (div_pos hb_rpos hc_rpos) _
    have hθ_pow : θ ^ n = (b : ℝ) / (c : ℝ) := by
      dsimp only [θ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hb_rpos hc_rpos).le,
        one_div_mul_cancel (by exact_mod_cast (by omega : n ≠ 0)), Real.rpow_one]
    have hME_real : ((M : ℝ) ^ E) = (c : ℝ) * (((y : ℝ) * θ) ^ n - (x : ℝ) ^ n) := by
      have hr : (b : ℝ) * (y : ℝ) ^ n - (c : ℝ) * (x : ℝ) ^ n = (M : ℝ) ^ E := by
        have h := congrArg (Int.cast (R := ℝ)) heq
        simpa [b] using h
      rw [mul_pow, hθ_pow]
      field_simp [hc_rpos.ne']
      linarith
    have hyθ_gt_x : (x : ℝ) < (y : ℝ) * θ := by
      by_contra hle
      have hle' : (y : ℝ) * θ ≤ (x : ℝ) := le_of_not_gt hle
      have hpow : ((y : ℝ) * θ) ^ n ≤ (x : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hle' n
      have hME_pos : (0 : ℝ) < (M : ℝ) ^ E := pow_pos (by exact_mod_cast hM_pos) E
      nlinarith [hME_real]
    have hM2_le : (M : ℝ) / 2 ≤ (y : ℝ) * θ - (x : ℝ) := by
      rwa [abs_of_pos (by linarith)] at hrep_M
    have hsum_ge : ((y : ℝ) * θ) ^ (n - 1) ≤ ∑ i ∈ Finset.range n, ((y : ℝ) * θ) ^ i * (x : ℝ) ^ (n - 1 - i) := by
      have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum (f := fun i => ((y : ℝ) * θ) ^ i * (x : ℝ) ^ (n - 1 - i))
        (fun i _ => by positivity) hmem
      simpa [Nat.sub_self] using hsingle
    have hθ_n1_ge : (b : ℝ) / (c : ℝ) ≤ θ ^ (n - 1) := by
      have hbc_le1 : (b : ℝ) / (c : ℝ) ≤ 1 := by
        rw [div_le_one hc_rpos]; exact_mod_cast hbc.le
      have hθ_le1 : θ ≤ 1 := Real.rpow_le_one (div_pos hb_rpos hc_rpos).le hbc_le1 (by positivity)
      calc (b : ℝ) / (c : ℝ) = θ ^ n := hθ_pow.symm
        _ = θ ^ (n - 1) * θ := by conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        _ ≤ θ ^ (n - 1) * 1 := mul_le_mul_of_nonneg_left hθ_le1 (by positivity)
        _ = θ ^ (n - 1) := mul_one _
    have hlow_ME : ((b : ℝ) * (M : ℝ) / 2) * (y : ℝ) ^ (n - 1) ≤ (M : ℝ) ^ E := by
      have hgeom : ((y : ℝ) * θ) ^ n - (x : ℝ) ^ n =
          ((y : ℝ) * θ - (x : ℝ)) * ∑ i ∈ Finset.range n, ((y : ℝ) * θ) ^ i * (x : ℝ) ^ (n - 1 - i) := by
        rw [mul_comm ((y : ℝ) * θ - (x : ℝ))]
        exact (geom_sum₂_mul ((y : ℝ) * θ) (x : ℝ) n).symm
      rw [hME_real, hgeom]
      have h1 : ((M : ℝ) / 2) * ((y : ℝ) * θ) ^ (n - 1) ≤
          ((y : ℝ) * θ - (x : ℝ)) * ∑ i ∈ Finset.range n, ((y : ℝ) * θ) ^ i * (x : ℝ) ^ (n - 1 - i) :=
        mul_le_mul hM2_le hsum_ge (by positivity) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 hc_rpos.le
      have h3 : (b : ℝ) * (y : ℝ) ^ (n - 1) ≤ (c : ℝ) * ((y : ℝ) * θ) ^ (n - 1) := by
        rw [mul_pow]
        have := mul_le_mul_of_nonneg_left hθ_n1_ge hc_rpos.le
        rw [mul_div_cancel₀ _ hc_rpos.ne'] at this
        have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (y : ℝ) ^ (n - 1))
        linarith
      have h4 : ((b : ℝ) * (M : ℝ) / 2) * (y : ℝ) ^ (n - 1) ≤
          (c : ℝ) * (((M : ℝ) / 2) * ((y : ℝ) * θ) ^ (n - 1)) := by
        have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (M : ℝ) / 2)
        linarith
      exact le_trans h4 h2
    -- Combine with Theorem 105.3 upper bound on `M^E` (using `|x| + |y| ≤ 2 * y`)!
    have hMk' : M ∣ (c - b) := by rwa [hcb_eq]
    have hxy_nz : 1 ≤ |(x : ℤ)| + |(y : ℤ)| := by
      have hx1 : (1 : ℤ) ≤ |(x : ℤ)| := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hx
      linarith [abs_nonneg (y : ℤ)]
    have hmah := (effective_mahler_chudnovsky_composite_padic_bound (by omega) hb_pos hbc hMk' hMnc hE
      hAp_gt1 hxy_nz hyM hxy_mod hME_dvd).2
    have hsum_le : |((x : ℤ) : ℝ)| + |((y : ℤ) : ℝ)| ≤ 2 * (y : ℝ) := by
      push_cast
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
      linarith
    have hM_gt1 : (1 : ℝ) < (M : ℝ) := by
      by_contra hle
      have hM_le1 : (M : ℝ) ≤ 1 := by linarith
      have hB₀_ge4 : 4 ≤ B₀ := four_le_four_mul_chudnovskyBase (by omega) (by omega)
      have hM2 : (M : ℝ) ^ 2 ≤ 1 := by nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
      have hAp_le : A_p ≤ 1 / 4 := by dsimp only [A_p]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith [hAp_gt1]
    have hexp_nn : 0 ≤ 2 * Real.log (M : ℝ) / Real.log A_p :=
      div_nonneg (mul_nonneg (by norm_num) (Real.log_pos hM_gt1).le) (Real.log_pos hAp_gt1).le
    refine le_trans hlow_ME (le_trans hmah ?_)
    apply Real.rpow_le_rpow (by positivity) _ hexp_nn
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (M : ℝ) * Real.sqrt B₀)
    linarith

end AbcResearch.MahlerChudnovskyMultiPlacePadeAndZeroBakerThueAbc
