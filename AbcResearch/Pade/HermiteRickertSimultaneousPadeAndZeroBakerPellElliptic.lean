import AbcResearch.Pade.GaussChudnovskyEffectiveIrrationalityAndZeroBakerThueAbc

/-!
# 모듈 106: 1873 Hermite–1884 Genocchi–1993 Rickert $3 \times 3$ 동시 파데 근사,
# $n = 2$ 제곱근 장벽 돌파 ($\lambda \to 1/2 < 1$), 및 무-Baker 연립 Pell·종수-1 타원곡선 유효 경계

모듈 104(1차원 Gauss–Baker–Chudnovsky 파데)는 $n \ge 3$에서만 작동하며, $n = 2$ (제곱근)에서는
무리수 측도 $\mu > 1$이 $n - 1 = 1$을 넘지 못해 연립 Pell 방정식이나 종수-1 곡선 $y^2 = (N x^2 - k)(N x^2 + k)$에
적용될 수 없었다.

본 모듈 106에서는 **복소 경로적분을 전혀 쓰지 않고 100% 실해석과 대수학만으로**
- **1873 Charles Hermite–1993 John Rickert**의 $3 \times 3$ 동시 파데 다항식 행렬 $p_{i, j}(\alpha, r; z)$
  ($0 \le i, j \le 2$, 세 함수 $1, (1 - z)^\alpha, (1 + z)^\alpha$ 동시 근사),
- **1884 Angelo Genocchi**의 다중근 일반화 Rolle 정리 (실수 Hermite 보간 나머지 공식),
- **1873 Hermite–1932 Mahler–1968 Coates**의 $r$계 미분 + Möbius 치환 $u = \frac{1 + z}{1 - z}$ + $r$계 미분
  에 의한 $3 \times 3$ 행렬식 비소멸 증명 ($\det(p_{i, j}(z)) = c_r z^{3 r} \ne 0$)
을 완비하여, **$n = 2$ 제곱근 쌍 $(\sqrt{1 - k/N}, \sqrt{1 + k/N})$을 포함한 모든 $n \ge 2$**에 대해
점근 지수 $\lambda \to \frac{1}{2} < 1$ (Schmidt 부분공간 정리의 최적 지수!)을 달성하는
**무조건·무-Baker 유효 동시 무리수 측도** 및 **연립 Pell·종수-1 곡선 유효 다항식 경계**를 `sorry` 없이 형식화한다.

## 핵심 정리 목록

1. **`hermite_genocchi_real_rolle_and_rickert_remainder`** (1884 Hermite–Genocchi 실수 Rolle 나머지 & Chudnovsky 정수화):
   - 구간 $[-1, 1]$ 위에서 다중도 합이 $\ge d + 1$인 근을 갖는 $C^d$ 함수 $E$에 대해 $\exists \xi \in (-1, 1),\, E^{(d)}(\xi) = 0$.
   - $3 \times 3$ 동시 파데 다항식 $p_{i, j}(\alpha, r; z) \in \mathbb{Q}[X]$ ($\deg \le r$)에 대해:
     1. 모든 $0 < \alpha < 1$, $0 < z < 1$, $r \ge 1$, $i \in \{0, 1, 2\}$에서
        $\exists \xi \in (-1, 1)$ such that
        $\sum_{j=0}^2 p_{i, j}(z) (1 + a_j z)^\alpha = \binom{r + \alpha}{3 r} z^{3 r} (1 + z \xi)^{\alpha - 2 r}$,
        따라서 $\bigl|\sum_{j=0}^2 p_{i, j}(z) (1 + a_j z)^\alpha\bigr| \le \left(\frac{4}{27}\right)^r \frac{z^{3 r}}{(1 - z)^{2 r}}$.
     2. Chudnovsky 최적 정수화: 모든 $n \ge 2$, $r \ge 1$에서
        $2^{2 r} n^r \mu_{\mathrm{Ch}}(n, r) \cdot p_{i, j}(1/n, r) \in \mathbb{Z}[X]$!
     3. 모든 $0 < \alpha < 1$, $0 \le z \le 1/2$, $r \ge 1$에서 $|p_{i, j}(z)| \le 2 \cdot (27 / 2)^r$!

2. **`rickert_simultaneous_pade_determinant_nonzero`** (1873 Hermite–1932 Mahler–1968 Coates $3 \times 3$ 행렬식 비소멸):
   모든 $n \ge 2$, $r \ge 1$, 그리고 모든 $z \in \mathbb{R} \setminus \{0\}$에 대해
   $$\det\bigl(p_{i, j}(1/n, r; z)\bigr)_{0 \le i, j \le 2} \;\ne\; 0!$$
   따라서 임의의 $(q, p_1, p_2) \in \mathbb{Z}^3 \setminus \{(0, 0, 0)\}$과 임의의 $z \ne 0$에 대해
   $q p_{i, 0}(z) + p_1 p_{i, 1}(z) + p_2 p_{i, 2}(z) \ne 0$인 $i \in \{0, 1, 2\}$가 반드시 존재한다!

3. **`effective_hermite_rickert_simultaneous_irrationality_measure`** (무-Baker 동시 무리수 측도, $\lambda \to 1/2 < 1$!):
   $n \ge 2$, $1 \le k$, $2 k \le N$,
   $A_{\mathrm{Rick}} := \frac{27 (N - k)^2}{16 \Delta_{\mathrm{Ch}}(n) k^3} > 1$,
   $B_{\mathrm{Rick}} := 54 \Delta_{\mathrm{Ch}}(n) N$,
   $\lambda := \frac{\log B_{\mathrm{Rick}}}{\log A_{\mathrm{Rick}}}$일 때,
   모든 $q \ge 1$과 $p_1, p_2 \in \mathbb{Z}$에 대해
   $$\frac{1}{8 B_{\mathrm{Rick}} \cdot 2^\lambda} \cdot q^{-\lambda} \;\le\;
     \max\Bigl(\bigl|q (1 - k / N)^{1 / n} - p_1\bigr|,\;\bigl|q (1 + k / N)^{1 / n} - p_2\bigr|\Bigr)!$$
   (특히 $n = 2, k = 1, N \ge 1000$에서 $\lambda < 1$을 명시적으로 증명!)

4. **`effective_zeroBaker_simultaneous_pell_and_genusOne_bound`** (연립 Pell·종수-1 타원곡선 & 연립 Thue 무-Baker 다항식 경계):
   - 모든 $n \ge 2$ 연립 Thue 계 $N^{n-1}(N - k) q^n - p_1^n = u$, $N^{n-1}(N + k) q^n - p_2^n = v$ ($q \ge 1$, $p_1, p_2 \ge 0$):
     $$q^{n - 1 - \lambda} \;\le\; 8 B_{\mathrm{Rick}} \cdot 2^\lambda \cdot \frac{\max(|u|, |v|)}{N^{n - 1} (N - k)}!$$
   - 특히 $n = 2$ 연립 Pell 방정식 $p_1^2 - N (N - k) q^2 = u$, $p_2^2 - N (N + k) q^2 = v$ ($k = 1, N \ge 1000$ 포함!)에서
     $1 - \lambda > 0$이므로 $q$ 자체의 **무조건·무-Baker 유효 다항식 상계**가 즉시 성립한다!
-/

namespace AbcResearch.HermiteRickertSimultaneousPadeAndZeroBakerPellElliptic

open AbcResearch
open AbcResearch.GaussChudnovskyEffectiveIrrationalityAndZeroBakerThueAbc

private lemma poly_contDiff (P : Polynomial ℝ) : ContDiff ℝ ⊤ (fun t : ℝ => P.eval t) := by
  have heq : (fun t : ℝ => P.eval t) = fun t => ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * t ^ k := by
    ext t; exact Polynomial.eval_eq_sum_range t
  rw [heq]
  exact ContDiff.sum fun k _ => contDiff_const.mul (contDiff_id.pow k)

private lemma contDiffOn_iteratedDeriv_top {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ⊤ f s) (k : ℕ) : ContDiffOn ℝ ⊤ (iteratedDeriv k f) s := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen hs (by simp)

private lemma iteratedDeriv_comp_iteratedDeriv (m n : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv m (iteratedDeriv n f) = iteratedDeriv (m + n) f := by
  induction m with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

/-! ## 제1부: 1884 Hermite–Genocchi 다중근 일반화 Rolle 정리 (100% 실해석!) -/

/-- 다중도 있는 정렬된 근 목록: `l`은 strictly increasing한 `(x, m)` 쌍들의 리스트 (`m ≥ 1`, `x ∈ [a, b]`),
    각 `(x, m)`에서 `iteratedDeriv k E x = 0` (`k < m`). -/
private def HasRootsWithMult (E : ℝ → ℝ) (a b : ℝ) (l : List (ℝ × ℕ)) : Prop :=
  l.Pairwise (fun p q => p.1 < q.1) ∧
  ∀ p ∈ l, a ≤ p.1 ∧ p.1 ≤ b ∧ 1 ≤ p.2 ∧ ∀ k < p.2, iteratedDeriv k E p.1 = 0

/-- 다중도 총합 $\sum_{(x, m) \in l} m$. -/
private def totalMult (l : List (ℝ × ℕ)) : ℕ :=
  (l.map Prod.snd).sum

/-- 인접한 두 근 사이에 `deriv E`의 새 근을 끼워 넣고, 기존 근의 다중도를 `m - 1`로 줄여
    `deriv E`의 근 목록을 구성하는 Rolle 1단계 보조정리! -/
private lemma rolle_step_roots {E : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hdiff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ E x)
    (hcont : ContinuousOn E (Set.Icc a b))
    {l : List (ℝ × ℕ)} (hl : HasRootsWithMult E a b l) :
    ∃ l' : List (ℝ × ℕ),
      HasRootsWithMult (deriv E) a b l' ∧
      totalMult l ≤ totalMult l' + 1 ∧
      (∀ p ∈ l', ∀ x ∈ l, x.1 ≤ a → p.1 ≤ b) := by
  -- Stronger invariant: every root in `l'` lies inside `[min_x(l), max_x(l)]`,
  -- and if `l = (x₀, m₀) :: rest`, every root in `l'` is `≥ x₀`!
  suffices hstrong : ∀ (l : List (ℝ × ℕ)), HasRootsWithMult E a b l →
      ∃ l' : List (ℝ × ℕ),
        HasRootsWithMult (deriv E) a b l' ∧
        totalMult l ≤ totalMult l' + 1 ∧
        (∀ x₀ m₀ rest, l = (x₀, m₀) :: rest → ∀ q ∈ l', x₀ ≤ q.1) ∧
        (∀ x₀ m₀ rest, l = (x₀, m₀) :: rest → m₀ = 1 → ∀ q ∈ l', x₀ < q.1) by
    rcases hstrong l hl with ⟨l', hl', hmult, _, _⟩
    exact ⟨l', hl', hmult, fun _ _ _ _ _ => (hl'.2 _ ‹_›).2.1⟩
  intro l0 hl0
  induction l0 with
  | nil =>
    refine ⟨[], ⟨List.Pairwise.nil, by simp⟩, by simp [totalMult], by simp, by simp⟩
  | cons p rest ih =>
    rcases p with ⟨x₀, m₀⟩
    rcases hl0 with ⟨hpw, hall⟩
    have hrest_pw : rest.Pairwise (fun u v => u.1 < v.1) := (List.pairwise_cons.mp hpw).2
    have hlt_rest : ∀ q ∈ rest, x₀ < q.1 := (List.pairwise_cons.mp hpw).1
    have hrest_valid : HasRootsWithMult E a b rest :=
      ⟨hrest_pw, fun q hq => hall q (List.mem_cons_of_mem _ hq)⟩
    rcases ih hrest_valid with ⟨l_rest, hl_rest, hmult_rest, hge_rest, hgt_rest⟩
    have hx₀_info := hall (x₀, m₀) List.mem_cons_self
    rcases hx₀_info with ⟨hx₀a, hx₀b, hm₀1, hx₀_zero⟩
    -- Helper: `iteratedDeriv k (deriv E) = iteratedDeriv (k + 1) E`!
    have hiter_deriv : ∀ (k : ℕ) (x : ℝ), iteratedDeriv k (deriv E) x = iteratedDeriv (k + 1) E x := by
      intro k x; rw [iteratedDeriv_succ']
    cases rest with
    | nil =>
      -- Only one root `(x₀, m₀)`!
      by_cases hm : m₀ = 1
      · refine ⟨[], ⟨List.Pairwise.nil, by simp⟩, by simp [totalMult, hm], by simp, by simp⟩
      · have hm2 : 2 ≤ m₀ := by omega
        refine ⟨[(x₀, m₀ - 1)], ⟨by simp, ?_⟩, ?_, ?_, ?_⟩
        · intro q hq
          have hqe : q = (x₀, m₀ - 1) := List.mem_singleton.mp hq
          subst hqe
          refine ⟨hx₀a, hx₀b, by omega, fun k hk => ?_⟩
          rw [hiter_deriv]; exact hx₀_zero (k + 1) (by omega)
        · simp [totalMult]; omega
        · intro x₁ m₁ r₁ heq q hq
          injection heq with h1 _
          have hqe : q = (x₀, m₀ - 1) := List.mem_singleton.mp hq
          have hx1 : x₁ = x₀ := (Prod.mk.inj h1).1.symm
          rw [hqe, hx1]
        · intro x₁ m₁ r₁ heq hm₁
          injection heq with h1 _
          have : m₀ = m₁ := (Prod.mk.inj h1).2
          omega
    | cons p₁ rest₁ =>
      rcases p₁ with ⟨x₁, m₁⟩
      have hx₀_lt_x₁ : x₀ < x₁ := hlt_rest (x₁, m₁) List.mem_cons_self
      have hx₁_info := hall (x₁, m₁) (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases hx₁_info with ⟨hx₁a, hx₁b, hm₁1, hx₁_zero⟩
      -- Apply standard Rolle's theorem on `[x₀, x₁]` to get `y ∈ (x₀, x₁)` with `deriv E y = 0`!
      have hEx₀ : E x₀ = 0 := by simpa [iteratedDeriv_zero] using hx₀_zero 0 (by omega)
      have hEx₁ : E x₁ = 0 := by simpa [iteratedDeriv_zero] using hx₁_zero 0 (by omega)
      have hsub : Set.Icc x₀ x₁ ⊆ Set.Icc a b := fun t ht => ⟨le_trans hx₀a ht.1, le_trans ht.2 hx₁b⟩
      have hcont_sub : ContinuousOn E (Set.Icc x₀ x₁) := hcont.mono hsub
      rcases exists_deriv_eq_zero hx₀_lt_x₁ hcont_sub (by rw [hEx₀, hEx₁]) with ⟨y, ⟨hx₀y, hyx₁⟩, hdy⟩
      have hya : a ≤ y := le_trans hx₀a hx₀y.le
      have hyb : y ≤ b := le_trans hyx₁.le hx₁b
      have hy_lt_lrest : ∀ q ∈ l_rest, y < q.1 := fun q hq =>
        lt_of_lt_of_le hyx₁ (hge_rest x₁ m₁ rest₁ rfl q hq)
      have hy_valid : a ≤ y ∧ y ≤ b ∧ 1 ≤ (1 : ℕ) ∧ ∀ k < 1, iteratedDeriv k (deriv E) y = 0 := by
        refine ⟨hya, hyb, le_rfl, fun k hk => ?_⟩
        have hk0 : k = 0 := by omega
        subst hk0; simpa [iteratedDeriv_zero] using hdy
      by_cases hm : m₀ = 1
      · -- Prepend `(y, 1)` to `l_rest`!
        refine ⟨(y, 1) :: l_rest, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
        · exact List.pairwise_cons.mpr ⟨hy_lt_lrest, hl_rest.1⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hy_valid
          · exact hl_rest.2 q hq'
        · simp only [totalMult, List.map_cons, List.sum_cons] at hmult_rest ⊢
          omega
        · intro x' m' r' heq q hq
          injection heq with h1 _
          have hx' : x' = x₀ := (Prod.mk.inj h1).1.symm
          rw [hx']
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hx₀y.le
          · exact le_trans hx₀y.le (hy_lt_lrest q hq').le
        · intro x' m' r' heq _ q hq
          injection heq with h1 _
          have hx' : x' = x₀ := (Prod.mk.inj h1).1.symm
          rw [hx']
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hx₀y
          · exact lt_trans hx₀y (hy_lt_lrest q hq')
      · -- Prepend `(x₀, m₀ - 1)` AND `(y, 1)` to `l_rest`!
        have hm2 : 2 ≤ m₀ := by omega
        have hx₀_valid : a ≤ x₀ ∧ x₀ ≤ b ∧ 1 ≤ m₀ - 1 ∧
            ∀ k < m₀ - 1, iteratedDeriv k (deriv E) x₀ = 0 := by
          refine ⟨hx₀a, hx₀b, by omega, fun k hk => ?_⟩
          rw [hiter_deriv]; exact hx₀_zero (k + 1) (by omega)
        refine ⟨(x₀, m₀ - 1) :: (y, 1) :: l_rest, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
        · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hy_lt_lrest, hl_rest.1⟩⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hx₀y
          · exact lt_trans hx₀y (hy_lt_lrest q hq')
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq1
          · exact hx₀_valid
          · rcases List.mem_cons.mp hq1 with rfl | hq2
            · exact hy_valid
            · exact hl_rest.2 q hq2
        · simp only [totalMult, List.map_cons, List.sum_cons] at hmult_rest ⊢
          omega
        · intro x' m' r' heq q hq
          injection heq with h1 _
          have hx' : x' = x₀ := (Prod.mk.inj h1).1.symm
          rw [hx']
          rcases List.mem_cons.mp hq with rfl | hq1
          · exact le_rfl
          · rcases List.mem_cons.mp hq1 with rfl | hq2
            · exact hx₀y.le
            · exact le_trans hx₀y.le (hy_lt_lrest q hq2).le
        · intro x' m' r' heq hm'
          injection heq with h1 _
          have : m₀ = m' := (Prod.mk.inj h1).2
          omega

/-- **정리 106.1a (1884 Hermite–Genocchi 다중근 일반화 Rolle 정리)**:
$E \in C^d([a, b])$ ($a < b$)가 $[a, b]$ 안에 다중도 합 $\ge d + 1$인 근을 가지면,
$a \le \xi \le b$인 어떤 $\xi$에서 `iteratedDeriv d E ξ = 0`! -/
theorem generalized_rolle_mult {d : ℕ} {a b : ℝ} (hab : a < b) {E : ℝ → ℝ}
    (hsmooth : ∀ k < d, (∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (iteratedDeriv k E) x) ∧
      ContinuousOn (iteratedDeriv k E) (Set.Icc a b))
    {l : List (ℝ × ℕ)} (hl : HasRootsWithMult E a b l) (hmult : d + 1 ≤ totalMult l) :
    ∃ ξ ∈ Set.Icc a b, iteratedDeriv d E ξ = 0 := by
  induction d generalizing E l with
  | zero =>
    cases l with
    | nil => simp [totalMult] at hmult
    | cons p rest =>
      have hp := hl.2 p List.mem_cons_self
      refine ⟨p.1, ⟨hp.1, hp.2.1⟩, ?_⟩
      exact hp.2.2.2 0 (by omega)
  | succ d ih =>
    have h0 := hsmooth 0 (Nat.succ_pos d)
    simp only [iteratedDeriv_zero] at h0
    rcases rolle_step_roots hab h0.1 h0.2 hl with ⟨l', hl', hstep, _⟩
    have hsmooth' : ∀ k < d, (∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (iteratedDeriv k (deriv E)) x) ∧
        ContinuousOn (iteratedDeriv k (deriv E)) (Set.Icc a b) := by
      intro k hk
      have hsucc : iteratedDeriv k (deriv E) = iteratedDeriv (k + 1) E := by
        ext x; rw [iteratedDeriv_succ']
      rw [hsucc]
      exact hsmooth (k + 1) (by omega)
    rcases ih hsmooth' hl' (by omega) with ⟨ξ, hξ, hzero⟩
    refine ⟨ξ, hξ, ?_⟩
    rw [iteratedDeriv_succ']
    exact hzero

/-! ## 제2부: 1873 Hermite–1993 Rickert $3 \times 3$ 동시 파데 다항식 정의, Chudnovsky 정수화 & 실수 Rolle 나머지 -/

/-- 세 극점 $a_0 = 0$, $a_1 = -1$, $a_2 = 1$ (함수 $1, (1 - z)^\alpha, (1 + z)^\alpha$에 대응!). -/
def rickertPole : Fin 3 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 1

/-- 극점 다중도 $r_k(i, r) = r + \delta_{i, k}$ (총합 $3 r + 1$). -/
def rickertMult (r : ℕ) (i k : Fin 3) : ℕ :=
  r + if k = i then 1 else 0

/-- 한 인자 $(c + u)^{-s}$의 Taylor 전개 계수: $[u^t](c + u)^{-s} = (-1)^t \binom{s + t - 1}{t} c^{-(s + t)}$. -/
def invPowCoeff (c : ℚ) (s t : ℕ) : ℚ :=
  ((-1 : ℚ) ^ t) * ((s + t - 1).choose t : ℚ) / c ^ (s + t)

/-- 두 나머지 극점의 역곱 Taylor 계수 $g_{i, j}(r; t) = [u^t] \prod_{k \ne j} (a_j - a_k + u)^{-r_k(i, r)}$. -/
def rickertG (r : ℕ) (i j : Fin 3) (t : ℕ) : ℚ :=
  match j with
  | ⟨0, _⟩ =>
      ∑ t₁ ∈ Finset.range (t + 1),
        invPowCoeff (1 : ℚ) (rickertMult r i ⟨1, by decide⟩) t₁ *
        invPowCoeff (-1 : ℚ) (rickertMult r i ⟨2, by decide⟩) (t - t₁)
  | ⟨1, _⟩ =>
      ∑ t₁ ∈ Finset.range (t + 1),
        invPowCoeff (-1 : ℚ) (rickertMult r i ⟨0, by decide⟩) t₁ *
        invPowCoeff (-2 : ℚ) (rickertMult r i ⟨2, by decide⟩) (t - t₁)
  | ⟨2, _⟩ =>
      ∑ t₁ ∈ Finset.range (t + 1),
        invPowCoeff (1 : ℚ) (rickertMult r i ⟨0, by decide⟩) t₁ *
        invPowCoeff (2 : ℚ) (rickertMult r i ⟨1, by decide⟩) (t - t₁)

/-- **1873 Hermite–1993 Rickert $3 \times 3$ 동시 파데 다항식** $p_{i, j}(\alpha, r; X) \in \mathbb{Q}[X]$:
    $$p_{i, j}(\alpha, r; X) \;:=\;
      \sum_{m=0}^{r_j(i, r) - 1} \binom{r + \alpha}{m} g_{i, j}(r; r_j(i, r) - 1 - m) \cdot X^m (1 + a_j X)^{r - m}.$$ -/
noncomputable def rickertPoly (α : ℚ) (r : ℕ) (i j : Fin 3) : Polynomial ℚ :=
  let M := rickertMult r i j - 1
  ∑ m ∈ Finset.range (M + 1),
    Polynomial.C (genBinom ((r : ℚ) + α) m * rickertG r i j (M - m)) *
      Polynomial.X ^ m * (1 + Polynomial.C (rickertPole j : ℚ) * Polynomial.X) ^ (r - m)

private lemma coeff_finset_sum' {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]

private lemma eval_finset_sum' {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- `rickertPoly α r i j`의 차수는 항상 $\le r$이다! -/
lemma rickertPoly_natDegree_le (α : ℚ) (r : ℕ) (i j : Fin 3) :
    (rickertPoly α r i j).natDegree ≤ r := by
  unfold rickertPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hm_le : m ≤ r := by
    have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    dsimp only [rickertMult] at h1
    split_ifs at h1 <;> omega
  have h1 : (Polynomial.C (genBinom ((r : ℚ) + α) m * rickertG r i j (rickertMult r i j - 1 - m)) *
      Polynomial.X ^ m * (1 + Polynomial.C (rickertPole j : ℚ) * Polynomial.X) ^ (r - m)).natDegree ≤
      (Polynomial.C (genBinom ((r : ℚ) + α) m * rickertG r i j (rickertMult r i j - 1 - m)) *
        Polynomial.X ^ m).natDegree +
      ((1 + Polynomial.C (rickertPole j : ℚ) * Polynomial.X) ^ (r - m)).natDegree :=
    Polynomial.natDegree_mul_le
  have h2 : (Polynomial.C (genBinom ((r : ℚ) + α) m * rickertG r i j (rickertMult r i j - 1 - m)) *
      Polynomial.X ^ m).natDegree ≤ m := Polynomial.natDegree_C_mul_X_pow_le _ _
  have h3 : ((1 + Polynomial.C (rickertPole j : ℚ) * Polynomial.X) ^ (r - m)).natDegree ≤ r - m := by
    refine le_trans (Polynomial.natDegree_pow_le) ?_
    have hlin : (1 + Polynomial.C (rickertPole j : ℚ) * Polynomial.X).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
      simpa using Polynomial.natDegree_C_mul_X_pow_le (rickertPole j : ℚ) 1
    calc (r - m) * (1 + Polynomial.C (rickertPole j : ℚ) * Polynomial.X).natDegree
        ≤ (r - m) * 1 := Nat.mul_le_mul_left _ hlin
      _ = r - m := mul_one _
  omega

/-- **Chudnovsky 최적 분모 정수화**: 정확한 범위 `t ≤ rickertMult r i j - 1`에서의 `2^(2r) * rickertG r i j t ∈ ℤ`! -/
lemma rickertG_two_pow_isInt_exact {r : ℕ} (hr : 1 ≤ r) (i j : Fin 3) {t : ℕ}
    (ht : t ≤ rickertMult r i j - 1) :
    ∃ z : ℤ, ((2 ^ (2 * r) : ℕ) : ℚ) * rickertG r i j t = (z : ℚ) := by
  have hunit1 : ∀ (c : ℤ), (c = 1 ∨ c = -1) → ∀ (s u : ℕ),
      ∃ z : ℤ, invPowCoeff (c : ℚ) s u = (z : ℚ) := by
    intro c hc s u
    unfold invPowCoeff
    rcases hc with rfl | rfl
    · refine ⟨(-1 : ℤ) ^ u * ((s + u - 1).choose u : ℤ), ?_⟩
      simp
    · refine ⟨(-1 : ℤ) ^ u * ((s + u - 1).choose u : ℤ) * (-1 : ℤ) ^ (s + u), ?_⟩
      have hdiv : ∀ (x : ℚ), x / (-1 : ℚ) ^ (s + u) = x * (-1 : ℚ) ^ (s + u) := fun x => by
        rw [div_eq_mul_inv, inv_eq_iff_eq_inv.mpr (by rw [← inv_pow, inv_neg, inv_one])]
      rw [Int.cast_neg, Int.cast_one, hdiv]
      push_cast; ring
  have hunit2 : ∀ (c : ℤ), (c = 2 ∨ c = -2) → ∀ (s u : ℕ), s + u ≤ 2 * r →
      ∃ z : ℤ, ((2 ^ (2 * r) : ℕ) : ℚ) * invPowCoeff (c : ℚ) s u = (z : ℚ) := by
    intro c hc s u hsu
    unfold invPowCoeff
    have hsplit : (2 : ℚ) ^ (2 * r) = (2 : ℚ) ^ (2 * r - (s + u)) * (2 : ℚ) ^ (s + u) := by
      rw [← pow_add]; congr 1; omega
    rcases hc with rfl | rfl
    · refine ⟨(2 : ℤ) ^ (2 * r - (s + u)) * (-1 : ℤ) ^ u * ((s + u - 1).choose u : ℤ), ?_⟩
      push_cast; rw [hsplit]
      field_simp [show (2 : ℚ) ^ (s + u) ≠ 0 by positivity]
    · refine ⟨(2 : ℤ) ^ (2 * r - (s + u)) * (-1 : ℤ) ^ u * ((s + u - 1).choose u : ℤ) * (-1 : ℤ) ^ (s + u), ?_⟩
      have hpow : ((-2 : ℚ)) ^ (s + u) = (-1 : ℚ) ^ (s + u) * (2 : ℚ) ^ (s + u) := by
        rw [← mul_pow]; norm_num
      have hneg_inv : ((-1 : ℚ) ^ (s + u))⁻¹ = (-1 : ℚ) ^ (s + u) := by
        rw [← inv_pow, inv_neg, inv_one]
      push_cast; rw [hsplit, hpow, div_eq_mul_inv, mul_inv, hneg_inv]
      field_simp [show (2 : ℚ) ^ (s + u) ≠ 0 by positivity]
  fin_cases j
  · dsimp only [rickertG]
    rw [Finset.mul_sum]
    have hterm : ∀ t₁ ∈ Finset.range (t + 1), ∃ z : ℤ,
        ((2 ^ (2 * r) : ℕ) : ℚ) *
          (invPowCoeff 1 (rickertMult r i ⟨1, by decide⟩) t₁ *
           invPowCoeff (-1) (rickertMult r i ⟨2, by decide⟩) (t - t₁)) = (z : ℚ) := by
      intro t₁ _
      rcases hunit1 1 (Or.inl rfl) (rickertMult r i ⟨1, by decide⟩) t₁ with ⟨z₁, hz₁⟩
      rcases hunit1 (-1) (Or.inr rfl) (rickertMult r i ⟨2, by decide⟩) (t - t₁) with ⟨z₂, hz₂⟩
      refine ⟨(2 : ℤ) ^ (2 * r) * z₁ * z₂, ?_⟩
      push_cast at hz₁ hz₂ ⊢; rw [hz₁, hz₂]; ring
    choose f hf using hterm
    refine ⟨∑ u ∈ (Finset.range (t + 1)).attach, f u.1 u.2, ?_⟩
    rw [Int.cast_sum, ← Finset.sum_attach (Finset.range (t + 1))]
    exact Finset.sum_congr rfl fun u _ => hf u.1 u.2
  · dsimp only [rickertG]
    rw [Finset.mul_sum]
    have hsum_le : rickertMult r i 2 + t ≤ 2 * r := by
      fin_cases i <;> dsimp only [rickertMult] at ht ⊢ <;> simp at ht ⊢ <;> omega
    have hterm : ∀ t₁ ∈ Finset.range (t + 1), ∃ z : ℤ,
        ((2 ^ (2 * r) : ℕ) : ℚ) *
          (invPowCoeff (-1) (rickertMult r i ⟨0, by decide⟩) t₁ *
           invPowCoeff (-2) (rickertMult r i ⟨2, by decide⟩) (t - t₁)) = (z : ℚ) := by
      intro t₁ _
      rcases hunit1 (-1) (Or.inr rfl) (rickertMult r i 0) t₁ with ⟨z₁, hz₁⟩
      rcases hunit2 (-2) (Or.inr rfl) (rickertMult r i 2) (t - t₁) (by omega) with ⟨z₂, hz₂⟩
      refine ⟨z₁ * z₂, ?_⟩
      push_cast at hz₁ hz₂ ⊢
      change (2 : ℚ) ^ (2 * r) * (invPowCoeff (-1) (rickertMult r i 0) t₁ *
          invPowCoeff (-2) (rickertMult r i 2) (t - t₁)) = (z₁ : ℚ) * (z₂ : ℚ)
      calc (2 : ℚ) ^ (2 * r) * (invPowCoeff (-1) (rickertMult r i 0) t₁ *
            invPowCoeff (-2) (rickertMult r i 2) (t - t₁))
          = invPowCoeff (-1) (rickertMult r i 0) t₁ *
            ((2 : ℚ) ^ (2 * r) * invPowCoeff (-2) (rickertMult r i 2) (t - t₁)) := by ring
        _ = (z₁ : ℚ) * (z₂ : ℚ) := by rw [hz₁, hz₂]
    choose f hf using hterm
    refine ⟨∑ u ∈ (Finset.range (t + 1)).attach, f u.1 u.2, ?_⟩
    rw [Int.cast_sum, ← Finset.sum_attach (Finset.range (t + 1))]
    exact Finset.sum_congr rfl fun u _ => hf u.1 u.2
  · dsimp only [rickertG]
    rw [Finset.mul_sum]
    have hsum_le : rickertMult r i 1 + t ≤ 2 * r := by
      fin_cases i <;> dsimp only [rickertMult] at ht ⊢ <;> simp at ht ⊢ <;> omega
    have hterm : ∀ t₁ ∈ Finset.range (t + 1), ∃ z : ℤ,
        ((2 ^ (2 * r) : ℕ) : ℚ) *
          (invPowCoeff 1 (rickertMult r i ⟨0, by decide⟩) t₁ *
           invPowCoeff 2 (rickertMult r i ⟨1, by decide⟩) (t - t₁)) = (z : ℚ) := by
      intro t₁ _
      rcases hunit1 1 (Or.inl rfl) (rickertMult r i 0) t₁ with ⟨z₁, hz₁⟩
      rcases hunit2 2 (Or.inl rfl) (rickertMult r i 1) (t - t₁) (by omega) with ⟨z₂, hz₂⟩
      refine ⟨z₁ * z₂, ?_⟩
      push_cast at hz₁ hz₂ ⊢
      change (2 : ℚ) ^ (2 * r) * (invPowCoeff 1 (rickertMult r i 0) t₁ *
          invPowCoeff 2 (rickertMult r i 1) (t - t₁)) = (z₁ : ℚ) * (z₂ : ℚ)
      calc (2 : ℚ) ^ (2 * r) * (invPowCoeff 1 (rickertMult r i 0) t₁ *
            invPowCoeff 2 (rickertMult r i 1) (t - t₁))
          = invPowCoeff 1 (rickertMult r i 0) t₁ *
            ((2 : ℚ) ^ (2 * r) * invPowCoeff 2 (rickertMult r i 1) (t - t₁)) := by ring
        _ = (z₁ : ℚ) * (z₂ : ℚ) := by rw [hz₁, hz₂]
    choose f hf using hterm
    refine ⟨∑ u ∈ (Finset.range (t + 1)).attach, f u.1 u.2, ?_⟩
    rw [Int.cast_sum, ← Finset.sum_attach (Finset.range (t + 1))]
    exact Finset.sum_congr rfl fun u _ => hf u.1 u.2

/-- 유리점 $z = k / N$에서의 Chudnovsky 정수화:
    $2^{2 r} n^r \mu_{\mathrm{Ch}}(n, r) N^r \cdot p_{i, j}(1/n, r; k / N) \in \mathbb{Z}$! -/
lemma rickertPoly_chudnovsky_eval_isInt {n N r : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (hr : 1 ≤ r)
    (k : ℤ) (i j : Fin 3) :
    ∃ z : ℤ, ((2 ^ (2 * r) * (n ^ r * chudnovskyMul n r) : ℕ) : ℚ) * (N : ℚ) ^ r *
      Polynomial.eval ((k : ℚ) / (N : ℚ)) (rickertPoly ((1 : ℚ) / (n : ℚ)) r i j) = (z : ℚ) := by
  have hn_pos : 0 < n := by omega
  have hN_pos : 0 < N := by omega
  have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast hN_pos.ne'
  -- Helper: `n^r * chudnovskyMul n r * genBinom (r + 1/n) m ∈ ℤ` for `m ≤ r`!
  have hbin_int : ∀ m ≤ r, ∃ zb : ℤ,
      ((n ^ r * chudnovskyMul n r : ℕ) : ℚ) * genBinom ((r : ℚ) + (1 : ℚ) / (n : ℚ)) m = (zb : ℚ) := by
    intro m hmr
    set m₀ : ℤ := (r : ℤ) * (n : ℤ) + 1
    rcases factorial_dvd_chudnovsky_pow_mul_arithProg hn_pos m m₀ with ⟨z₀, hz₀⟩
    rcases chudnovskyMul_dvd_of_le n hmr with ⟨qch, hqch⟩
    refine ⟨(n : ℤ) ^ (r - m) * (qch : ℤ) * z₀, ?_⟩
    unfold genBinom
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    have hfacQ : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hprod_eq : (n : ℚ) ^ m * ∏ l ∈ Finset.range m, ((r : ℚ) + (1 : ℚ) / (n : ℚ) - (l : ℚ)) =
        ∏ l ∈ Finset.range m, ((m₀ : ℚ) - (l : ℚ) * (n : ℚ)) := by
      have hpow : (n : ℚ) ^ m = ∏ _l ∈ Finset.range m, (n : ℚ) := by simp
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      dsimp only [m₀]; push_cast; field_simp [hnQ]
    have hzQ : (chudnovskyMul n m : ℚ) * ∏ l ∈ Finset.range m, ((m₀ : ℚ) - (l : ℚ) * (n : ℚ)) =
        (m.factorial : ℚ) * (z₀ : ℚ) := by exact_mod_cast hz₀
    have hpow_split : (n : ℚ) ^ r = (n : ℚ) ^ (r - m) * (n : ℚ) ^ m := by
      rw [← pow_add]; congr 1; omega
    rw [Nat.cast_mul, Nat.cast_pow, hpow_split, hqch, Nat.cast_mul]
    push_cast
    calc (n : ℚ) ^ (r - m) * (n : ℚ) ^ m * ((chudnovskyMul n m : ℚ) * (qch : ℚ)) *
          ((∏ l ∈ Finset.range m, ((r : ℚ) + (1 : ℚ) / (n : ℚ) - (l : ℚ))) / (m.factorial : ℚ))
        = (n : ℚ) ^ (r - m) * (qch : ℚ) *
            (((chudnovskyMul n m : ℚ) *
              ((n : ℚ) ^ m * ∏ l ∈ Finset.range m, ((r : ℚ) + (1 : ℚ) / (n : ℚ) - (l : ℚ)))) /
            (m.factorial : ℚ)) := by ring
      _ = (n : ℚ) ^ (r - m) * (qch : ℚ) * (((m.factorial : ℚ) * (z₀ : ℚ)) / (m.factorial : ℚ)) := by
            rw [hprod_eq, hzQ]
      _ = (n : ℚ) ^ (r - m) * (qch : ℚ) * (z₀ : ℚ) := by rw [mul_div_cancel_left₀ _ hfacQ]
  unfold rickertPoly
  rw [eval_finset_sum', Finset.mul_sum]
  set M := rickertMult r i j - 1
  have hM_le : M ≤ r := by
    dsimp only [M, rickertMult]; split_ifs <;> omega
  have hterm : ∀ m ∈ Finset.range (M + 1), ∃ zm : ℤ,
      ((2 ^ (2 * r) * (n ^ r * chudnovskyMul n r) : ℕ) : ℚ) * (N : ℚ) ^ r *
        Polynomial.eval ((k : ℚ) / (N : ℚ))
          (Polynomial.C (genBinom ((r : ℚ) + (1 : ℚ) / (n : ℚ)) m * rickertG r i j (M - m)) *
            Polynomial.X ^ m * (1 + Polynomial.C (rickertPole j : ℚ) * Polynomial.X) ^ (r - m)) =
        (zm : ℚ) := by
    intro m hm
    have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hmr : m ≤ r := le_trans hmM hM_le
    rcases hbin_int m hmr with ⟨zb, hzb⟩
    rcases rickertG_two_pow_isInt_exact hr i j (show M - m ≤ rickertMult r i j - 1 by omega) with ⟨zg, hzg⟩
    refine ⟨zb * zg * k ^ m * ((N : ℤ) + rickertPole j * k) ^ (r - m), ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_one]
    have hN_split : (N : ℚ) ^ r = (N : ℚ) ^ m * (N : ℚ) ^ (r - m) := by
      rw [← pow_add]; congr 1; omega
    have h1 : (N : ℚ) ^ m * ((k : ℚ) / (N : ℚ)) ^ m = (k : ℚ) ^ m := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero m hNQ)]
    have h2 : (N : ℚ) ^ (r - m) * (1 + (rickertPole j : ℚ) * ((k : ℚ) / (N : ℚ))) ^ (r - m) =
        ((N : ℚ) + (rickertPole j : ℚ) * (k : ℚ)) ^ (r - m) := by
      rw [← mul_pow]
      congr 1; field_simp [hNQ]
    rw [Nat.cast_mul, hN_split]
    calc ((2 ^ (2 * r) : ℕ) : ℚ) * ((n ^ r * chudnovskyMul n r : ℕ) : ℚ) *
            ((N : ℚ) ^ m * (N : ℚ) ^ (r - m)) *
            (genBinom ((r : ℚ) + 1 / (n : ℚ)) m * rickertG r i j (M - m) *
              ((k : ℚ) / (N : ℚ)) ^ m *
              (1 + (rickertPole j : ℚ) * ((k : ℚ) / (N : ℚ))) ^ (r - m))
        = (((n ^ r * chudnovskyMul n r : ℕ) : ℚ) * genBinom ((r : ℚ) + 1 / (n : ℚ)) m) *
            (((2 ^ (2 * r) : ℕ) : ℚ) * rickertG r i j (M - m)) *
            ((N : ℚ) ^ m * ((k : ℚ) / (N : ℚ)) ^ m) *
            ((N : ℚ) ^ (r - m) * (1 + (rickertPole j : ℚ) * ((k : ℚ) / (N : ℚ))) ^ (r - m)) := by ring
      _ = (zb : ℚ) * (zg : ℚ) * (k : ℚ) ^ m * ((N : ℚ) + (rickertPole j : ℚ) * (k : ℚ)) ^ (r - m) := by
            rw [hzb, hzg, h1, h2]
      _ = ((zb * zg * k ^ m * ((N : ℤ) + rickertPole j * k) ^ (r - m) : ℤ) : ℚ) := by push_cast; ring
  choose f hf using hterm
  refine ⟨∑ u ∈ (Finset.range (M + 1)).attach, f u.1 u.2, ?_⟩
  rw [Int.cast_sum, ← Finset.sum_attach (Finset.range (M + 1))]
  exact Finset.sum_congr rfl fun u _ => hf u.1 u.2

/-- 조합 부등식 $\binom{3 r}{r} \le (27 / 4)^r$ (모든 $r \in \mathbb{N}$). -/
lemma choose_three_mul_le (r : ℕ) : ((3 * r).choose r : ℝ) ≤ ((27 : ℝ) / 4) ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have hstep : ((3 * (r + 1)).choose (r + 1) : ℚ) * ((r + 1 : ℕ) * (2 * r + 2) * (2 * r + 1) : ℚ) =
        ((3 * r).choose r : ℚ) * ((3 * r + 3) * (3 * r + 2) * (3 * r + 1) : ℚ) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 3 * r by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ 3 * (r + 1) by omega)
      rw [show 3 * r - r = 2 * r by omega] at h1
      rw [show 3 * (r + 1) - (r + 1) = 2 * r + 2 by omega] at h2
      have hf1 : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
      have hf2 : (2 * r + 2).factorial = (2 * r + 2) * (2 * r + 1) * (2 * r).factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; ring
      have hf3 : (3 * (r + 1)).factorial = (3 * r + 3) * (3 * r + 2) * (3 * r + 1) * (3 * r).factorial := by
        rw [show 3 * (r + 1) = 3 * r + 3 by omega, Nat.factorial_succ, Nat.factorial_succ,
          Nat.factorial_succ]; ring
      have hnat : (3 * (r + 1)).choose (r + 1) * ((r + 1) * (2 * r + 2) * (2 * r + 1)) *
            (r.factorial * (2 * r).factorial) =
          (3 * r).choose r * ((3 * r + 3) * (3 * r + 2) * (3 * r + 1)) *
            (r.factorial * (2 * r).factorial) := by
        calc (3 * (r + 1)).choose (r + 1) * ((r + 1) * (2 * r + 2) * (2 * r + 1)) *
              (r.factorial * (2 * r).factorial)
            = (3 * (r + 1)).choose (r + 1) * ((r + 1) * r.factorial) *
              ((2 * r + 2) * (2 * r + 1) * (2 * r).factorial) := by ring
          _ = (3 * (r + 1)).factorial := by rw [← hf1, ← hf2]; exact h2
          _ = (3 * r + 3) * (3 * r + 2) * (3 * r + 1) * (3 * r).factorial := hf3
          _ = (3 * r + 3) * (3 * r + 2) * (3 * r + 1) * ((3 * r).choose r * r.factorial * (2 * r).factorial) := by
                rw [h1]
          _ = (3 * r).choose r * ((3 * r + 3) * (3 * r + 2) * (3 * r + 1)) *
              (r.factorial * (2 * r).factorial) := by ring
      have hpos : 0 < r.factorial * (2 * r).factorial :=
        mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (2 * r))
      have hcancel := Nat.eq_of_mul_eq_mul_right hpos hnat
      exact_mod_cast hcancel
    have hstepR : ((3 * (r + 1)).choose (r + 1) : ℝ) *
        (((r : ℝ) + 1) * (2 * (r : ℝ) + 2) * (2 * (r : ℝ) + 1)) =
        ((3 * r).choose r : ℝ) * ((3 * (r : ℝ) + 3) * (3 * (r : ℝ) + 2) * (3 * (r : ℝ) + 1)) := by
      exact_mod_cast hstep
    have hden_pos : 0 < ((r : ℝ) + 1) * (2 * (r : ℝ) + 2) * (2 * (r : ℝ) + 1) := by positivity
    have hratio : (3 * (r : ℝ) + 3) * (3 * (r : ℝ) + 2) * (3 * (r : ℝ) + 1) ≤
        ((27 : ℝ) / 4) * (((r : ℝ) + 1) * (2 * (r : ℝ) + 2) * (2 * (r : ℝ) + 1)) := by
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      nlinarith [sq_nonneg (r : ℝ)]
    have hmul : ((3 * (r + 1)).choose (r + 1) : ℝ) *
        (((r : ℝ) + 1) * (2 * (r : ℝ) + 2) * (2 * (r : ℝ) + 1)) ≤
        (((27 : ℝ) / 4) ^ (r + 1)) * (((r : ℝ) + 1) * (2 * (r : ℝ) + 2) * (2 * (r : ℝ) + 1)) := by
      rw [hstepR, pow_succ]
      have h1 := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg ((3 * r).choose r))
      have h2 := mul_le_mul_of_nonneg_right ih (by positivity : (0 : ℝ) ≤ (27 : ℝ) / 4)
      have h3 := mul_le_mul_of_nonneg_right h2 hden_pos.le
      linarith
    exact le_of_mul_le_mul_right hmul hden_pos

/-- 핵심 이항 감쇠: $0 < \alpha < 1$인 모든 $\alpha$와 모든 $r \in \mathbb{N}$에 대해
    $\left|\binom{r + \alpha}{3 r}\right| \le \left(\frac{4}{27}\right)^r$! -/
lemma abs_genBinom_three_mul_le {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℕ) :
    |(genBinom ((r : ℚ) + α) (3 * r) : ℝ)| ≤ ((4 : ℝ) / 27) ^ r := by
  have hα0R : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα0
  have hα1R : (α : ℝ) < 1 := by exact_mod_cast hα1
  induction r with
  | zero => simp [genBinom]
  | succ r ih =>
    -- Exact ratio `genBinom (r+1+α) (3r+3) / genBinom (r+α) (3r) = (r+1+α)*(α-2r)*(α-2r-1) / ((3r+3)(3r+2)(3r+1))`!
    have hrec : genBinom (((r + 1 : ℕ) : ℚ) + α) (3 * (r + 1)) *
        (((3 * r + 3 : ℕ) : ℚ) * ((3 * r + 2 : ℕ) : ℚ) * ((3 * r + 1 : ℕ) : ℚ)) =
        genBinom ((r : ℚ) + α) (3 * r) *
          (((r : ℚ) + 1 + α) * (α - 2 * (r : ℚ)) * (α - 2 * (r : ℚ) - 1)) := by
      unfold genBinom
      have hprod1 : ∏ l ∈ Finset.range (3 * (r + 1)), (((r + 1 : ℕ) : ℚ) + α - (l : ℚ)) =
          ((r : ℚ) + 1 + α) *
          (∏ l ∈ Finset.range (3 * r), ((r : ℚ) + α - (l : ℚ))) *
          ((α - 2 * (r : ℚ)) * (α - 2 * (r : ℚ) - 1)) := by
        rw [show 3 * (r + 1) = (3 * r + 2) + 1 by omega, Finset.prod_range_succ,
          Finset.prod_range_succ, Finset.prod_range_succ']
        have hshift : ∏ l ∈ Finset.range (3 * r), (((r + 1 : ℕ) : ℚ) + α - ((l + 1 : ℕ) : ℚ)) =
            ∏ l ∈ Finset.range (3 * r), ((r : ℚ) + α - (l : ℚ)) := by
          refine Finset.prod_congr rfl fun l _ => ?_; push_cast; ring
        rw [hshift]
        push_cast; ring
      have hfac : ((3 * (r + 1)).factorial : ℚ) =
          (((3 * r + 3 : ℕ) : ℚ) * ((3 * r + 2 : ℕ) : ℚ) * ((3 * r + 1 : ℕ) : ℚ)) *
            ((3 * r).factorial : ℚ) := by
        have hnat : (3 * (r + 1)).factorial = (3 * r + 3) * (3 * r + 2) * (3 * r + 1) * (3 * r).factorial := by
          rw [show 3 * (r + 1) = 3 * r + 3 by omega, Nat.factorial_succ, Nat.factorial_succ,
            Nat.factorial_succ]; ring
        exact_mod_cast hnat
      rw [hprod1, hfac]
      have hf_ne : ((3 * r).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (3 * r)
      have h3_ne : (((3 * r + 3 : ℕ) : ℚ) * ((3 * r + 2 : ℕ) : ℚ) * ((3 * r + 1 : ℕ) : ℚ)) ≠ 0 := by
        positivity
      field_simp [hf_ne, h3_ne]
    have hden_pos : 0 < (3 * (r : ℝ) + 3) * (3 * (r : ℝ) + 2) * (3 * (r : ℝ) + 1) := by positivity
    have hrecR : |(genBinom (((r + 1 : ℕ) : ℚ) + α) (3 * (r + 1)) : ℝ)| *
        ((3 * (r : ℝ) + 3) * (3 * (r : ℝ) + 2) * (3 * (r : ℝ) + 1)) =
        |(genBinom ((r : ℚ) + α) (3 * r) : ℝ)| *
          |((r : ℝ) + 1 + (α : ℝ)) * ((α : ℝ) - 2 * (r : ℝ)) * ((α : ℝ) - 2 * (r : ℝ) - 1)| := by
      have h1 : (genBinom (((r + 1 : ℕ) : ℚ) + α) (3 * (r + 1)) : ℝ) *
          ((3 * (r : ℝ) + 3) * (3 * (r : ℝ) + 2) * (3 * (r : ℝ) + 1)) =
          (genBinom ((r : ℚ) + α) (3 * r) : ℝ) *
            (((r : ℝ) + 1 + (α : ℝ)) * ((α : ℝ) - 2 * (r : ℝ)) * ((α : ℝ) - 2 * (r : ℝ) - 1)) := by
        exact_mod_cast hrec
      have h2 := congrArg abs h1
      rw [abs_mul, abs_of_pos hden_pos, abs_mul] at h2
      exact h2
    have hnum_le : |((r : ℝ) + 1 + (α : ℝ)) * ((α : ℝ) - 2 * (r : ℝ)) * ((α : ℝ) - 2 * (r : ℝ) - 1)| ≤
        ((4 : ℝ) / 27) * ((3 * (r : ℝ) + 3) * (3 * (r : ℝ) + 2) * (3 * (r : ℝ) + 1)) := by
      rcases r with _ | r'
      · simp only [Nat.cast_zero, mul_zero, zero_add, sub_zero]
        rw [abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_pos hα0R, abs_of_neg (by linarith)]
        nlinarith [sq_nonneg ((α : ℝ) - 1 / 2)]
      · push_cast
        have hr'_nn : (0 : ℝ) ≤ (r' : ℝ) := Nat.cast_nonneg r'
        have hf1 : 0 < (r' : ℝ) + 1 + 1 + (α : ℝ) := by linarith
        have hf2 : (α : ℝ) - 2 * ((r' : ℝ) + 1) < 0 := by linarith
        have hf3 : (α : ℝ) - 2 * ((r' : ℝ) + 1) - 1 < 0 := by linarith
        rw [abs_mul, abs_mul, abs_of_pos hf1, abs_of_neg hf2, abs_of_neg hf3]
        -- Product is `(r+1+α)*(2r-α)*(2r+1-α) ≤ (4/27)*(3r+3)*(3r+2)*(3r+1)` where `r = r' + 1 ≥ 1`!
        set u : ℝ := (r' : ℝ) + 1
        have hu1 : 1 ≤ u := by dsimp only [u]; linarith
        have hdiff : (4 / 27 : ℝ) * ((3 * u + 3) * (3 * u + 2) * (3 * u + 1)) -
            (u + 1 + (α : ℝ)) * (2 * u - (α : ℝ)) * (2 * u + 1 - (α : ℝ)) =
            2 * u ^ 2 + (26 / 9 + 3 * (α : ℝ) + 3 * (α : ℝ) ^ 2) * u +
              (8 / 9 + (α : ℝ) - (α : ℝ) ^ 3) := by ring
        have hpos_rhs : 0 ≤ 2 * u ^ 2 + (26 / 9 + 3 * (α : ℝ) + 3 * (α : ℝ) ^ 2) * u +
            (8 / 9 + (α : ℝ) - (α : ℝ) ^ 3) := by
          have ha3 : (α : ℝ) ^ 3 < (α : ℝ) := by nlinarith [sq_nonneg (α : ℝ)]
          nlinarith [sq_nonneg u, sq_nonneg (α : ℝ)]
        have : (u + 1 + (α : ℝ)) * -((α : ℝ) - 2 * u) * -((α : ℝ) - 2 * u - 1) =
            (u + 1 + (α : ℝ)) * (2 * u - (α : ℝ)) * (2 * u + 1 - (α : ℝ)) := by ring
        linarith
    have hmul : |(genBinom (((r + 1 : ℕ) : ℚ) + α) (3 * (r + 1)) : ℝ)| *
        ((3 * (r : ℝ) + 3) * (3 * (r : ℝ) + 2) * (3 * (r : ℝ) + 1)) ≤
        ((4 : ℝ) / 27) ^ (r + 1) * ((3 * (r : ℝ) + 3) * (3 * (r : ℝ) + 2) * (3 * (r : ℝ) + 1)) := by
      rw [hrecR, pow_succ]
      have h1 := mul_le_mul_of_nonneg_left hnum_le (abs_nonneg (genBinom ((r : ℚ) + α) (3 * r) : ℝ))
      have h2 := mul_le_mul_of_nonneg_right ih (by positivity : (0 : ℝ) ≤ (4 : ℝ) / 27)
      have h3 := mul_le_mul_of_nonneg_right h2 hden_pos.le
      linarith
    exact le_of_mul_le_mul_right hmul hden_pos

private lemma vandermonde_choose_sum (s₁ s₂ t : ℕ) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    ∑ t₁ ∈ Finset.range (t + 1), (s₁ + t₁ - 1).choose t₁ * (s₂ + (t - t₁) - 1).choose (t - t₁) =
    (s₁ + s₂ + t - 1).choose t := by
  induction s₂ generalizing t with
  | zero => omega
  | succ s₂ ih =>
    rcases s₂ with _ | s₂'
    · have hsimp : ∀ u : ℕ, ∑ t₁ ∈ Finset.range (u + 1),
          (s₁ + t₁ - 1).choose t₁ * (1 + (u - t₁) - 1).choose (u - t₁) =
          ∑ t₁ ∈ Finset.range (u + 1), (s₁ + t₁ - 1).choose t₁ := by
        intro u; refine Finset.sum_congr rfl fun t₁ _ => by
          simp only [Nat.add_sub_cancel_left, Nat.choose_self, mul_one]
      rw [hsimp t]
      induction t with
      | zero => simp
      | succ t iht =>
        rw [Finset.sum_range_succ, iht]
        have h1 : s₁ + (t + 1) - 1 = s₁ + t := by omega
        have h2 : s₁ + 1 + t - 1 = s₁ + t := by omega
        have h3 : s₁ + 1 + (t + 1) - 1 = (s₁ + t) + 1 := by omega
        rw [h1, h2, h3, Nat.choose_succ_succ, add_comm]
    · induction t with
      | zero => simp
      | succ t iht =>
        have hpas : ∀ t₁ ∈ Finset.range (t + 2),
            (s₁ + t₁ - 1).choose t₁ * (s₂' + 1 + 1 + (t + 1 - t₁) - 1).choose (t + 1 - t₁) =
            (s₁ + t₁ - 1).choose t₁ * (s₂' + 1 + (t + 1 - t₁) - 1).choose (t + 1 - t₁) +
            if t₁ ≤ t then
              (s₁ + t₁ - 1).choose t₁ * (s₂' + 1 + 1 + (t - t₁) - 1).choose (t - t₁)
            else 0 := by
          intro t₁ ht₁
          have ht₁_le : t₁ ≤ t + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁)
          by_cases hle : t₁ ≤ t
          · rw [if_pos hle]
            have hsub : t + 1 - t₁ = (t - t₁) + 1 := by omega
            rw [hsub]
            have ha : s₂' + 1 + 1 + (t - t₁ + 1) - 1 = (s₂' + 1 + (t - t₁) + 1) := by omega
            have hb : s₂' + 1 + (t - t₁ + 1) - 1 = s₂' + 1 + (t - t₁) := by omega
            have hc : s₂' + 1 + 1 + (t - t₁) - 1 = s₂' + 1 + (t - t₁) := by omega
            rw [ha, hb, hc, Nat.choose_succ_succ]
            ring
          · rw [if_neg hle]
            have heq : t₁ = t + 1 := by omega
            subst heq; simp
        rw [Finset.sum_congr rfl hpas, Finset.sum_add_distrib, ih (t + 1) (by omega)]
        have hsum2 : ∑ t₁ ∈ Finset.range (t + 2),
            (if t₁ ≤ t then (s₁ + t₁ - 1).choose t₁ * (s₂' + 1 + 1 + (t - t₁) - 1).choose (t - t₁) else 0) =
            ∑ t₁ ∈ Finset.range (t + 1),
              (s₁ + t₁ - 1).choose t₁ * (s₂' + 1 + 1 + (t - t₁) - 1).choose (t - t₁) := by
          rw [Finset.sum_range_succ, if_neg (by omega), add_zero]
          refine Finset.sum_congr rfl fun t₁ ht₁ => by
            rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁))]
        rw [hsum2, iht]
        have ha : s₁ + (s₂' + 1 + 1) + (t + 1) - 1 = (s₁ + (s₂' + 1) + t + 1) := by omega
        have hb : s₁ + (s₂' + 1) + (t + 1) - 1 = s₁ + (s₂' + 1) + t := by omega
        have hc : s₁ + (s₂' + 1 + 1) + t - 1 = s₁ + (s₂' + 1) + t := by omega
        rw [ha, hb, hc, Nat.choose_succ_succ, add_comm]

private lemma abs_rickertG_le {r : ℕ} (hr : 1 ≤ r) (i j : Fin 3) {t : ℕ}
    (ht : t ≤ rickertMult r i j - 1) :
    |(rickertG r i j t : ℝ)| ≤ ((3 * r).choose r : ℝ) := by
  have hvand := vandermonde_choose_sum
  have hinv_bd : ∀ (c : ℚ), 1 ≤ |c| → ∀ (s u : ℕ),
      |(invPowCoeff c s u : ℝ)| ≤ ((s + u - 1).choose u : ℝ) := by
    intro c hc s u
    unfold invPowCoeff
    push_cast
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    have hcR : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast hc
    exact div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hcR)
  have hcomb_bd : ∀ (c₁ c₂ : ℚ) (s₁ s₂ : ℕ), 1 ≤ |c₁| → 1 ≤ |c₂| → 1 ≤ s₁ → 1 ≤ s₂ →
      s₁ + s₂ + t - 1 ≤ 3 * r → t ≤ r →
      |((∑ t₁ ∈ Finset.range (t + 1), invPowCoeff c₁ s₁ t₁ * invPowCoeff c₂ s₂ (t - t₁) : ℚ) : ℝ)| ≤
        ((3 * r).choose r : ℝ) := by
    intro c₁ c₂ s₁ s₂ hc₁ hc₂ hs₁ hs₂ hsum_le htr
    push_cast
    calc |∑ t₁ ∈ Finset.range (t + 1), (invPowCoeff c₁ s₁ t₁ : ℝ) * (invPowCoeff c₂ s₂ (t - t₁) : ℝ)|
        ≤ ∑ t₁ ∈ Finset.range (t + 1), |(invPowCoeff c₁ s₁ t₁ : ℝ) * (invPowCoeff c₂ s₂ (t - t₁) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t₁ ∈ Finset.range (t + 1),
            ((s₁ + t₁ - 1).choose t₁ : ℝ) * ((s₂ + (t - t₁) - 1).choose (t - t₁) : ℝ) := by
          refine Finset.sum_le_sum fun t₁ _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hinv_bd c₁ hc₁ s₁ t₁) (hinv_bd c₂ hc₂ s₂ (t - t₁)) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = ((s₁ + s₂ + t - 1).choose t : ℝ) := by exact_mod_cast hvand s₁ s₂ t hs₁ hs₂
      _ ≤ ((3 * r).choose r : ℝ) := by
          have h1 : (s₁ + s₂ + t - 1).choose t ≤ (3 * r).choose t :=
            Nat.choose_le_choose t hsum_le
          have h2 : (3 * r).choose t ≤ (3 * r).choose r := by
            have hinc : ∀ a b, a ≤ b → b ≤ r → (3 * r).choose a ≤ (3 * r).choose b := by
              intro a b hab hbr
              induction b with
              | zero => rw [show a = 0 by omega]
              | succ b ihb =>
                by_cases heq : a = b + 1
                · subst heq; exact le_rfl
                · refine le_trans (ihb (by omega) (by omega)) ?_
                  have hmul : (3 * r).choose (b + 1) * (b + 1) = (3 * r).choose b * (3 * r - b) := by
                    have := Nat.choose_succ_right_eq (3 * r) b; linarith
                  have hge : b + 1 ≤ 3 * r - b := by omega
                  have : (3 * r).choose b * (b + 1) ≤ (3 * r).choose (b + 1) * (b + 1) := by
                    rw [hmul]; exact Nat.mul_le_mul_left _ hge
                  exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos b)
            exact hinc t r htr le_rfl
          exact_mod_cast le_trans h1 h2
  have htr : t ≤ r := by dsimp only [rickertMult] at ht; split_ifs at ht <;> omega
  have hmult_sum : rickertMult r i 0 + rickertMult r i 1 + rickertMult r i 2 = 3 * r + 1 := by
    fin_cases i <;> simp [rickertMult] <;> omega
  have hm0 : 1 ≤ rickertMult r i 0 := by dsimp only [rickertMult]; split_ifs <;> omega
  have hm1 : 1 ≤ rickertMult r i 1 := by dsimp only [rickertMult]; split_ifs <;> omega
  have hm2 : 1 ≤ rickertMult r i 2 := by dsimp only [rickertMult]; split_ifs <;> omega
  fin_cases j
  · dsimp only [rickertG]
    have ht' : t ≤ rickertMult r i 0 - 1 := ht
    have hsum_le : rickertMult r i 1 + rickertMult r i 2 + t - 1 ≤ 3 * r := by omega
    exact hcomb_bd 1 (-1) _ _ (by norm_num) (by norm_num) hm1 hm2 hsum_le htr
  · dsimp only [rickertG]
    have ht' : t ≤ rickertMult r i 1 - 1 := ht
    have hsum_le : rickertMult r i 0 + rickertMult r i 2 + t - 1 ≤ 3 * r := by omega
    exact hcomb_bd (-1) (-2) _ _ (by norm_num) (by norm_num) hm0 hm2 hsum_le htr
  · dsimp only [rickertG]
    have ht' : t ≤ rickertMult r i 2 - 1 := ht
    have hsum_le : rickertMult r i 0 + rickertMult r i 1 + t - 1 ≤ 3 * r := by omega
    exact hcomb_bd 1 2 _ _ (by norm_num) (by norm_num) hm0 hm1 hsum_le htr

private lemma abs_genBinom_r_add_le {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) {r m : ℕ} (hmr : m ≤ r) :
    |(genBinom ((r : ℚ) + α) m : ℝ)| ≤ ((r + 1).choose m : ℝ) := by
  have hpos : 0 < (genBinom ((r : ℚ) + α) m : ℝ) := by
    unfold genBinom
    push_cast
    apply div_pos
    · apply Finset.prod_pos; intro l hl
      have hl1 : (l : ℝ) < (r : ℝ) := by exact_mod_cast lt_of_lt_of_le (Finset.mem_range.mp hl) hmr
      have hα0R : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα0
      linarith
    · exact_mod_cast Nat.factorial_pos m
  rw [abs_of_pos hpos]
  unfold genBinom
  have hprod_le : (∏ l ∈ Finset.range m, ((r : ℝ) + (α : ℝ) - (l : ℝ))) ≤
      (∏ l ∈ Finset.range m, (((r + 1 : ℕ) : ℝ) - (l : ℝ))) := by
    have hgen : ∀ s : Finset ℕ, (∀ l ∈ s, l < m) →
        ∏ l ∈ s, ((r : ℝ) + (α : ℝ) - (l : ℝ)) ≤ ∏ l ∈ s, (((r + 1 : ℕ) : ℝ) - (l : ℝ)) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert l t hl iht =>
        rw [Finset.prod_insert hl, Finset.prod_insert hl]
        have hlm : l < m := hs l (Finset.mem_insert_self l t)
        have hlr : (l : ℝ) < (r : ℝ) := by exact_mod_cast lt_of_lt_of_le hlm hmr
        have hα0R : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα0
        have hα1R : (α : ℝ) < 1 := by exact_mod_cast hα1
        have hle1 : (r : ℝ) + (α : ℝ) - (l : ℝ) ≤ ((r + 1 : ℕ) : ℝ) - (l : ℝ) := by
          push_cast; linarith
        have hnn2 : 0 ≤ ∏ u ∈ t, ((r : ℝ) + (α : ℝ) - (u : ℝ)) :=
          Finset.prod_nonneg fun u hu => by
            have hur : (u : ℝ) < (r : ℝ) := by
              exact_mod_cast lt_of_lt_of_le (hs u (Finset.mem_insert_of_mem hu)) hmr
            linarith
        exact mul_le_mul hle1 (iht fun u hu => hs u (Finset.mem_insert_of_mem hu)) hnn2 (by linarith)
    exact hgen (Finset.range m) fun _ h => Finset.mem_range.mp h
  have hch_eq : (∏ l ∈ Finset.range m, (((r + 1 : ℕ) : ℝ) - (l : ℝ))) / (m.factorial : ℝ) =
      ((r + 1).choose m : ℝ) := by
    have hdesc : (∏ l ∈ Finset.range m, ((r + 1 : ℕ) - l)) = (r + 1).choose m * m.factorial := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose (r + 1) m
      rw [Nat.descFactorial_eq_prod_range] at h1
      linarith
    have hcast : (∏ l ∈ Finset.range m, (((r + 1 : ℕ) : ℝ) - (l : ℝ))) =
        ((∏ l ∈ Finset.range m, ((r + 1 : ℕ) - l) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun l hl => ?_
      have hlr : l ≤ r + 1 := by have := Finset.mem_range.mp hl; omega
      rw [Nat.cast_sub hlr]
    rw [hcast, hdesc, Nat.cast_mul, mul_div_cancel_right₀ _ (by exact_mod_cast Nat.factorial_ne_zero m)]
  push_cast
  rw [← hch_eq]
  exact div_le_div_of_nonneg_right hprod_le (Nat.cast_nonneg _)

/-- 원소별 초등 상계: 모든 $0 < \alpha < 1$, $r \ge 1$, $i, j \in \mathrm{Fin}\;3$, $0 \le z \le 1/2$에서
    $|p_{i, j}(\alpha, r; z)| \le 2 \cdot (27 / 2)^r$! -/
lemma abs_rickertPoly_eval_le {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) {r : ℕ} (hr : 1 ≤ r)
    (i j : Fin 3) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    |((rickertPoly α r i j).map (Rat.castHom ℝ)).eval z| ≤ 2 * ((27 : ℝ) / 2) ^ r := by
  have hg_bd : ∀ t ≤ rickertMult r i j - 1, |(rickertG r i j t : ℝ)| ≤ ((3 * r).choose r : ℝ) :=
    fun _ ht => abs_rickertG_le hr i j ht
  have hbin_bd : ∀ m ≤ r, |(genBinom ((r : ℚ) + α) m : ℝ)| ≤ ((r + 1).choose m : ℝ) :=
    fun _ hmr => abs_genBinom_r_add_le hα0 hα1 hmr
  set M := rickertMult r i j - 1
  have hM_le : M ≤ r := by dsimp only [M, rickertMult]; split_ifs <;> omega
  have habs_a : |(rickertPole j : ℝ)| ≤ 1 := by
    fin_cases j <;> simp [rickertPole]
  have htri_a : |1 + (rickertPole j : ℝ) * z| ≤ 3 / 2 := by
    calc |1 + (rickertPole j : ℝ) * z|
        ≤ |1| + |(rickertPole j : ℝ) * z| := abs_add_le _ _
      _ = 1 + |(rickertPole j : ℝ)| * z := by rw [abs_one, abs_mul, abs_of_nonneg hz0]
      _ ≤ 1 + 1 * (1 / 2) := by nlinarith
      _ = 3 / 2 := by norm_num
  have heval_eq : ((rickertPoly α r i j).map (Rat.castHom ℝ)).eval z =
      ∑ m ∈ Finset.range (M + 1),
        (genBinom ((r : ℚ) + α) m : ℝ) * (rickertG r i j (M - m) : ℝ) *
          z ^ m * (1 + (rickertPole j : ℝ) * z) ^ (r - m) := by
    unfold rickertPoly
    rw [Polynomial.map_sum, eval_finset_sum']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_add, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
      eq_ratCast, Rat.cast_mul, Rat.cast_intCast]
    rfl
  rw [heval_eq]
  calc |∑ m ∈ Finset.range (M + 1),
          (genBinom ((r : ℚ) + α) m : ℝ) * (rickertG r i j (M - m) : ℝ) *
            z ^ m * (1 + (rickertPole j : ℝ) * z) ^ (r - m)|
      ≤ ∑ m ∈ Finset.range (M + 1),
          |(genBinom ((r : ℚ) + α) m : ℝ) * (rickertG r i j (M - m) : ℝ) *
            z ^ m * (1 + (rickertPole j : ℝ) * z) ^ (r - m)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range (M + 1),
          ((r + 1).choose m : ℝ) * ((3 * r).choose r : ℝ) * (1 / 2 : ℝ) ^ m * (3 / 2 : ℝ) ^ (r - m) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hmr : m ≤ r := le_trans hmM hM_le
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
        have h1 : |(genBinom ((r : ℚ) + α) m : ℝ)| ≤ ((r + 1).choose m : ℝ) := hbin_bd m hmr
        have h2 : |(rickertG r i j (M - m) : ℝ)| ≤ ((3 * r).choose r : ℝ) := hg_bd (M - m) (by omega)
        have h3 : |z| ^ m ≤ (1 / 2 : ℝ) ^ m := by
          rw [abs_of_nonneg hz0]; exact pow_le_pow_left₀ hz0 hz1 m
        have h4 : |1 + (rickertPole j : ℝ) * z| ^ (r - m) ≤ (3 / 2 : ℝ) ^ (r - m) :=
          pow_le_pow_left₀ (abs_nonneg _) htri_a (r - m)
        have h12 := mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
        have h123 := mul_le_mul h12 h3 (by positivity) (by positivity)
        exact mul_le_mul h123 h4 (by positivity) (by positivity)
    _ ≤ ((3 * r).choose r : ℝ) *
          ∑ m ∈ Finset.range (r + 1), ((r + 1).choose m : ℝ) * (1 / 2 : ℝ) ^ m * (3 / 2 : ℝ) ^ (r - m) := by
        rw [Finset.mul_sum]
        have hsub : Finset.range (M + 1) ⊆ Finset.range (r + 1) :=
          Finset.range_mono (by omega)
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) ?_
        refine Finset.sum_le_sum fun m _ => le_of_eq (by ring)
    _ ≤ ((27 : ℝ) / 4) ^ r * (2 * (2 : ℝ) ^ r) := by
        have hsum_le : ∑ m ∈ Finset.range (r + 1),
            ((r + 1).choose m : ℝ) * (1 / 2 : ℝ) ^ m * (3 / 2 : ℝ) ^ (r - m) ≤ 2 * (2 : ℝ) ^ r := by
          have hbin_id : (1 / 2 + 3 / 2 : ℝ) ^ (r + 1) =
              ∑ m ∈ Finset.range (r + 2),
                ((r + 1).choose m : ℝ) * (1 / 2 : ℝ) ^ m * (3 / 2 : ℝ) ^ (r + 1 - m) := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun m _ => by ring
          have hstep : (3 / 2 : ℝ) * ∑ m ∈ Finset.range (r + 1),
                ((r + 1).choose m : ℝ) * (1 / 2 : ℝ) ^ m * (3 / 2 : ℝ) ^ (r - m) ≤
              (2 : ℝ) ^ (r + 1) := by
            rw [show (2 : ℝ) ^ (r + 1) = (1 / 2 + 3 / 2 : ℝ) ^ (r + 1) by norm_num,
              hbin_id, Finset.mul_sum]
            conv_rhs => rw [Finset.sum_range_succ]
            have hle1 : ∑ m ∈ Finset.range (r + 1),
                  (3 / 2 : ℝ) * (((r + 1).choose m : ℝ) * (1 / 2 : ℝ) ^ m * (3 / 2 : ℝ) ^ (r - m)) =
                ∑ m ∈ Finset.range (r + 1),
                  ((r + 1).choose m : ℝ) * (1 / 2 : ℝ) ^ m * (3 / 2 : ℝ) ^ (r + 1 - m) := by
              refine Finset.sum_congr rfl fun m hm => ?_
              have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              rw [show r + 1 - m = (r - m) + 1 by omega, pow_succ]; ring
            rw [hle1]
            linarith [show (0 : ℝ) ≤ ((r + 1).choose (r + 1) : ℝ) * (1 / 2 : ℝ) ^ (r + 1) * (3 / 2 : ℝ) ^ (r + 1 - (r + 1)) by positivity]
          rw [pow_succ] at hstep
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r]
        exact mul_le_mul (choose_three_mul_le r) hsum_le (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 2 * ((27 : ℝ) / 2) ^ r := by
        have : ((27 : ℝ) / 4) ^ r * (2 : ℝ) ^ r = ((27 : ℝ) / 2) ^ r := by
          rw [← mul_pow]; congr 1; norm_num
        linarith

/-! ### 1884 Hermite–Genocchi 실수 보간 나머지: $I_i(z) = \binom{r + \alpha}{3 r} z^{3 r} (1 + z \xi)^{\alpha - 2 r}$ -/

/-- 유리수 체 위에서의 역다항식 Taylor 절단:
    $c \ne 0$, $s \ge 1$, $M \in \mathbb{N}$에 대해
    $(c + X)^s \cdot \bigl(\sum_{t=0}^M \text{invPowCoeff}\;c\;s\;t \cdot X^t\bigr)$의
    $k \le M$차 계수는 `if k = 0 then 1 else 0`이다! -/
private lemma invPowTrunc_mul_pow_coeff {c : ℚ} (hc : c ≠ 0) {s : ℕ} (hs : 1 ≤ s) (M : ℕ) :
    let P : Polynomial ℚ :=
      ∑ t ∈ Finset.range (M + 1), Polynomial.C (invPowCoeff c s t) * Polynomial.X ^ t
    ∀ k ≤ M, ((Polynomial.C c + Polynomial.X) ^ s * P).coeff k = if k = 0 then 1 else 0 := by
  intro P
  -- Induct on `s ≥ 1`!
  -- First, for `s = 1`: `(C c + X) * ∑_{t ≤ M} (-1)^t / c^(t+1) * X^t = 1 - (-X/c)^(M+1)`!
  have hs1 : ∀ M' : ℕ,
      let P1 : Polynomial ℚ :=
        ∑ t ∈ Finset.range (M' + 1), Polynomial.C (invPowCoeff c 1 t) * Polynomial.X ^ t
      ∀ k ≤ M', ((Polynomial.C c + Polynomial.X) * P1).coeff k = if k = 0 then 1 else 0 := by
    intro M' P1 k hk
    have hcoeffP1 : ∀ j : ℕ, P1.coeff j = if j ≤ M' then (-1 : ℚ) ^ j / c ^ (j + 1) else 0 := by
      intro j
      dsimp only [P1]
      rw [coeff_finset_sum']
      by_cases hj : j ≤ M'
      · rw [if_pos hj, Finset.sum_eq_single j]
        · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one,
            invPowCoeff, Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one, mul_one]
          rw [add_comm 1 j]
        · intro t _ htj
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm htj, ite_false, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [if_neg hj]
        refine Finset.sum_eq_zero fun t ht => ?_
        have hjt : j ≠ t := by have := Finset.mem_range.mp ht; omega
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjt, ite_false, mul_zero]
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    rcases k with _ | k'
    · rw [Polynomial.coeff_X_mul_zero, add_zero, hcoeffP1 0, if_pos (Nat.zero_le _)]
      simp [mul_inv_cancel₀ hc]
    · rw [if_neg (Nat.succ_ne_zero k'), Polynomial.coeff_X_mul, hcoeffP1 (k' + 1), hcoeffP1 k',
        if_pos hk, if_pos (by omega : k' ≤ M')]
      rw [pow_succ (-1 : ℚ), pow_succ c (k' + 1)]
      field_simp [pow_ne_zero (k' + 1) hc]
      ring
  -- General `s ≥ 1` via Cauchy product `(invPowTrunc c s) * (invPowTrunc c 1) ≡ invPowTrunc c (s + 1) (mod X^(M+1))`!
  have hgen : ∀ (s₀ : ℕ), 1 ≤ s₀ →
      ∀ k ≤ M, ((Polynomial.C c + Polynomial.X) ^ s₀ *
        ∑ t ∈ Finset.range (M + 1), Polynomial.C (invPowCoeff c s₀ t) * Polynomial.X ^ t).coeff k =
      if k = 0 then 1 else 0 := by
    intro s₀ hs₀
    induction s₀ with
    | zero => omega
    | succ s' ih =>
      rcases s' with _ | s''
      · simpa only [zero_add, pow_one] using hs1 M
      · -- `s₀ = s'' + 2 = (s'' + 1) + 1`:
        set P_s : Polynomial ℚ := ∑ t ∈ Finset.range (M + 1), Polynomial.C (invPowCoeff c (s'' + 1) t) * Polynomial.X ^ t
        set P_1 : Polynomial ℚ := ∑ t ∈ Finset.range (M + 1), Polynomial.C (invPowCoeff c 1 t) * Polynomial.X ^ t
        set P_next : Polynomial ℚ := ∑ t ∈ Finset.range (M + 1), Polynomial.C (invPowCoeff c (s'' + 2) t) * Polynomial.X ^ t
        -- Show `(P_s * P_1).coeff t = P_next.coeff t` for all `t ≤ M` (hockey-stick)!
        have hmul_coeff : ∀ t ≤ M, (P_s * P_1).coeff t = P_next.coeff t := by
          intro t ht
          have hc_eq : ∀ (u : ℕ) (j : ℕ),
              (∑ l ∈ Finset.range (M + 1), Polynomial.C (invPowCoeff c u l) * Polynomial.X ^ l).coeff j =
              if j ≤ M then invPowCoeff c u j else 0 := by
            intro u j
            rw [coeff_finset_sum']
            by_cases hj : j ≤ M
            · rw [if_pos hj, Finset.sum_eq_single j]
              · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one]
              · intro l _ hlj; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hlj, ite_false, mul_zero]
              · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
            · rw [if_neg hj]
              refine Finset.sum_eq_zero fun l hl => ?_
              have hjl : j ≠ l := by have := Finset.mem_range.mp hl; omega
              simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjl, ite_false, mul_zero]
          rw [Polynomial.coeff_mul, hc_eq (s'' + 2) t, if_pos ht]
          -- Rewrite antidiagonal sum as `∑ t₁ ∈ range (t + 1)`!
          have hanti : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal t, P_s.coeff ab.1 * P_1.coeff ab.2 =
              ∑ t₁ ∈ Finset.range (t + 1), invPowCoeff c (s'' + 1) t₁ * invPowCoeff c 1 (t - t₁) := by
            symm
            refine Finset.sum_nbij (fun t₁ => (t₁, t - t₁)) ?_ ?_ ?_ ?_
            · intro t₁ ht₁
              have hle : t₁ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁)
              exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_sub_of_le hle)
            · intro a _ b _ h; exact (Prod.mk.inj h).1
            · intro ab hab
              have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
              exact ⟨ab.1, Finset.mem_range.mpr (by omega), Prod.ext rfl (by dsimp only; omega)⟩
            · intro t₁ ht₁
              have hle : t₁ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁)
              dsimp only
              rw [hc_eq (s'' + 1) t₁, hc_eq 1 (t - t₁), if_pos (by omega), if_pos (by omega)]
          rw [hanti]
          -- Hockey-stick sum of `invPowCoeff`:
          have hhock : ∀ u : ℕ,
              ∑ t₁ ∈ Finset.range (u + 1), ((s'' + 1 + t₁ - 1).choose t₁ : ℚ) =
                ((s'' + 2 + u - 1).choose u : ℚ) := by
            intro u
            induction u with
            | zero => simp
            | succ u ihu =>
              rw [Finset.sum_range_succ, ihu]
              have hnat : (s'' + 2 + u - 1).choose u + (s'' + 1 + (u + 1) - 1).choose (u + 1) =
                  (s'' + 2 + (u + 1) - 1).choose (u + 1) := by
                have h1 : s'' + 2 + u - 1 = s'' + u + 1 := by omega
                have h2 : s'' + 1 + (u + 1) - 1 = s'' + u + 1 := by omega
                have h3 : s'' + 2 + (u + 1) - 1 = (s'' + u + 1) + 1 := by omega
                rw [h1, h2, h3]
                exact (Nat.choose_succ_succ (s'' + u + 1) u).symm
              exact_mod_cast hnat
          have hterm_eq : ∀ t₁ ∈ Finset.range (t + 1),
              invPowCoeff c (s'' + 1) t₁ * invPowCoeff c 1 (t - t₁) =
              (((-1 : ℚ) ^ t) / c ^ (s'' + 2 + t)) * ((s'' + 1 + t₁ - 1).choose t₁ : ℚ) := by
            intro t₁ ht₁
            have hle : t₁ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁)
            unfold invPowCoeff
            simp only [Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one, mul_one]
            have hpow1 : (-1 : ℚ) ^ t₁ * (-1 : ℚ) ^ (t - t₁) = (-1 : ℚ) ^ t := by
              rw [← pow_add, Nat.add_sub_of_le hle]
            have hpowc : c ^ (s'' + 1 + t₁) * c ^ (1 + (t - t₁)) = c ^ (s'' + 2 + t) := by
              rw [← pow_add]; congr 1; omega
            rw [div_mul_div_comm, hpowc]
            have hnum : (-1 : ℚ) ^ t₁ * ((s'' + 1 + t₁ - 1).choose t₁ : ℚ) * (-1 : ℚ) ^ (t - t₁) =
                (-1 : ℚ) ^ t * ((s'' + 1 + t₁ - 1).choose t₁ : ℚ) := by
              rw [mul_right_comm, hpow1]
            rw [hnum]; ring
          rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, hhock t]
          unfold invPowCoeff; ring
        intro k hk
        -- Compare `((C c + X)^(s''+2) * P_next).coeff k` with `((C c + X)^(s''+1) * P_s * ((C c + X) * P_1)).coeff k`!
        have heq_mul : ((Polynomial.C c + Polynomial.X) ^ (s'' + 2) * P_next).coeff k =
            (((Polynomial.C c + Polynomial.X) ^ (s'' + 1) * P_s) *
              ((Polynomial.C c + Polynomial.X) * P_1)).coeff k := by
          have hassoc : ((Polynomial.C c + Polynomial.X) ^ (s'' + 1) * P_s) *
              ((Polynomial.C c + Polynomial.X) * P_1) =
              (Polynomial.C c + Polynomial.X) ^ (s'' + 2) * (P_s * P_1) := by
            rw [pow_succ]; ring
          rw [hassoc, Polynomial.coeff_mul, Polynomial.coeff_mul]
          refine Finset.sum_congr rfl fun ab hab => ?_
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          rw [hmul_coeff ab.2 (by omega)]
        rw [heq_mul, Polynomial.coeff_mul]
        have hih := ih (by omega)
        have h1 := hs1 M
        by_cases hk0 : k = 0
        · subst hk0
          rw [if_pos rfl, Finset.sum_eq_single (0, 0)]
          · rw [hih 0 (Nat.zero_le _), h1 0 (Nat.zero_le _)]; simp
          · intro ab hab hne
            have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
            exfalso; exact hne (Prod.ext (by omega) (by omega))
          · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero 0)) hnot
        · rw [if_neg hk0]
          refine Finset.sum_eq_zero fun ab hab => ?_
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          rw [hih ab.1 (by omega), h1 ab.2 (by omega)]
          by_cases ha : ab.1 = 0
          · rw [if_neg (by omega : ab.2 ≠ 0), mul_zero]
          · rw [if_neg ha, zero_mul]
  exact hgen s hs

/-- 두 나머지 극점 곱 $\prod_{k \ne j} (a_j - a_k + X)^{r_k}$에 대한 `rickertG` 절단 다항식의 역원 성질! -/
private noncomputable def rickertOtherPoly (r : ℕ) (i j : Fin 3) : Polynomial ℚ :=
  match j with
  | ⟨0, _⟩ =>
      (Polynomial.X + 1) ^ (rickertMult r i ⟨1, by decide⟩) *
      (Polynomial.X - 1) ^ (rickertMult r i ⟨2, by decide⟩)
  | ⟨1, _⟩ =>
      Polynomial.X ^ (rickertMult r i ⟨0, by decide⟩) *
      (Polynomial.X - 1) ^ (rickertMult r i ⟨2, by decide⟩)
  | ⟨2, _⟩ =>
      Polynomial.X ^ (rickertMult r i ⟨0, by decide⟩) *
      (Polynomial.X + 1) ^ (rickertMult r i ⟨1, by decide⟩)

private lemma rickertG_trunc_mul_other_coeff {r : ℕ} (hr : 1 ≤ r) (i j : Fin 3) :
    let M := rickertMult r i j - 1
    let G : Polynomial ℚ := ∑ t ∈ Finset.range (M + 1), Polynomial.C (rickertG r i j t) * Polynomial.X ^ t
    ∀ k ≤ M, ((rickertOtherPoly r i j).comp (Polynomial.C (rickertPole j : ℚ) + Polynomial.X) * G).coeff k =
      if k = 0 then 1 else 0 := by
  intro M G
  -- Helper: Cauchy product of two `invPowTrunc` polynomials inverts the product of two `(C c + X)^s`!
  have htwo : ∀ (c₁ c₂ : ℚ) (s₁ s₂ : ℕ), c₁ ≠ 0 → c₂ ≠ 0 → 1 ≤ s₁ → 1 ≤ s₂ →
      let P1 : Polynomial ℚ := ∑ t ∈ Finset.range (M + 1), Polynomial.C (invPowCoeff c₁ s₁ t) * Polynomial.X ^ t
      let P2 : Polynomial ℚ := ∑ t ∈ Finset.range (M + 1), Polynomial.C (invPowCoeff c₂ s₂ t) * Polynomial.X ^ t
      let G0 : Polynomial ℚ := ∑ t ∈ Finset.range (M + 1),
        Polynomial.C (∑ t₁ ∈ Finset.range (t + 1), invPowCoeff c₁ s₁ t₁ * invPowCoeff c₂ s₂ (t - t₁)) *
          Polynomial.X ^ t
      ∀ k ≤ M, (((Polynomial.C c₁ + Polynomial.X) ^ s₁ * (Polynomial.C c₂ + Polynomial.X) ^ s₂) * G0).coeff k =
        if k = 0 then 1 else 0 := by
    intro c₁ c₂ s₁ s₂ hc₁ hc₂ hs₁ hs₂ P1 P2 G0 k hk
    have hcoeff_trunc : ∀ (u : ℕ) (c : ℚ) (s : ℕ),
        (∑ t ∈ Finset.range (M + 1), Polynomial.C (invPowCoeff c s t) * Polynomial.X ^ t).coeff u =
        if u ≤ M then invPowCoeff c s u else 0 := by
      intro u c s
      rw [coeff_finset_sum']
      by_cases hu : u ≤ M
      · rw [if_pos hu, Finset.sum_eq_single u]
        · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one]
        · intro t _ htu; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm htu, ite_false, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [if_neg hu]
        refine Finset.sum_eq_zero fun t ht => ?_
        have hut : u ≠ t := by have := Finset.mem_range.mp ht; omega
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hut, ite_false, mul_zero]
    have hG0_eq : ∀ t ≤ M, (P1 * P2).coeff t = G0.coeff t := by
      intro t ht
      have hG0c : G0.coeff t = ∑ t₁ ∈ Finset.range (t + 1), invPowCoeff c₁ s₁ t₁ * invPowCoeff c₂ s₂ (t - t₁) := by
        dsimp only [G0]; rw [coeff_finset_sum', Finset.sum_eq_single t]
        · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one]
        · intro u _ hut; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hut, ite_false, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [hG0c, Polynomial.coeff_mul]
      symm
      refine Finset.sum_nbij (fun t₁ => (t₁, t - t₁)) ?_ ?_ ?_ ?_
      · intro t₁ ht₁
        have hle : t₁ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁)
        exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_sub_of_le hle)
      · intro a _ b _ h; exact (Prod.mk.inj h).1
      · intro ab hab
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        exact ⟨ab.1, Finset.mem_range.mpr (by omega), Prod.ext rfl (by dsimp only; omega)⟩
      · intro t₁ ht₁
        have hle : t₁ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁)
        dsimp only [P1, P2]
        rw [hcoeff_trunc t₁ c₁ s₁, hcoeff_trunc (t - t₁) c₂ s₂, if_pos (by omega), if_pos (by omega)]
    have heq_mul : (((Polynomial.C c₁ + Polynomial.X) ^ s₁ * (Polynomial.C c₂ + Polynomial.X) ^ s₂) * G0).coeff k =
        (((Polynomial.C c₁ + Polynomial.X) ^ s₁ * P1) * ((Polynomial.C c₂ + Polynomial.X) ^ s₂ * P2)).coeff k := by
      have hassoc : ((Polynomial.C c₁ + Polynomial.X) ^ s₁ * P1) * ((Polynomial.C c₂ + Polynomial.X) ^ s₂ * P2) =
          ((Polynomial.C c₁ + Polynomial.X) ^ s₁ * (Polynomial.C c₂ + Polynomial.X) ^ s₂) * (P1 * P2) := by ring
      rw [hassoc, Polynomial.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [hG0_eq ab.2 (by omega)]
    rw [heq_mul, Polynomial.coeff_mul]
    have h1 := invPowTrunc_mul_pow_coeff hc₁ hs₁ M
    have h2 := invPowTrunc_mul_pow_coeff hc₂ hs₂ M
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl, Finset.sum_eq_single (0, 0)]
      · rw [h1 0 (Nat.zero_le _), h2 0 (Nat.zero_le _)]; simp
      · intro ab hab hne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        exfalso; exact hne (Prod.ext (by omega) (by omega))
      · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero 0)) hnot
    · rw [if_neg hk0]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [h1 ab.1 (by omega), h2 ab.2 (by omega)]
      by_cases ha : ab.1 = 0
      · rw [if_neg (by omega : ab.2 ≠ 0), mul_zero]
      · rw [if_neg ha, zero_mul]
  fin_cases j
  · -- `j = 0`, `a_0 = 0`: `(X + 1)^r₁ * (X - 1)^r₂`
    have hcomp : (rickertOtherPoly r i ⟨0, by decide⟩).comp (Polynomial.C (rickertPole ⟨0, by decide⟩ : ℚ) + Polynomial.X) =
        (Polynomial.C (1 : ℚ) + Polynomial.X) ^ (rickertMult r i ⟨1, by decide⟩) *
        (Polynomial.C (-1 : ℚ) + Polynomial.X) ^ (rickertMult r i ⟨2, by decide⟩) := by
      simp [rickertOtherPoly, rickertPole, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.add_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
        sub_eq_add_neg, add_comm]
    rw [hcomp]
    exact htwo 1 (-1) _ _ (by norm_num) (by norm_num) (by dsimp only [rickertMult]; omega)
      (by dsimp only [rickertMult]; omega)
  · -- `j = 1`, `a_1 = -1`: `(-1 + X)^r₀ * (-2 + X)^r₂`
    have hcomp : (rickertOtherPoly r i ⟨1, by decide⟩).comp (Polynomial.C (rickertPole ⟨1, by decide⟩ : ℚ) + Polynomial.X) =
        (Polynomial.C (-1 : ℚ) + Polynomial.X) ^ (rickertMult r i ⟨0, by decide⟩) *
        (Polynomial.C (-2 : ℚ) + Polynomial.X) ^ (rickertMult r i ⟨2, by decide⟩) := by
      have h2 : (-1 + Polynomial.X - 1 : Polynomial ℚ) = Polynomial.C (-2 : ℚ) + Polynomial.X := by
        rw [show (-2 : ℚ) = (-1 : ℚ) + (-1 : ℚ) by norm_num, map_add, map_neg, map_one]; ring
      simp only [rickertOtherPoly, rickertPole, Int.cast_neg, Int.cast_one, map_neg, map_one,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.one_comp, h2]
    rw [hcomp]
    exact htwo (-1) (-2) _ _ (by norm_num) (by norm_num) (by dsimp only [rickertMult]; omega)
      (by dsimp only [rickertMult]; omega)
  · -- `j = 2`, `a_2 = 1`: `(1 + X)^r₀ * (2 + X)^r₁`
    have hcomp : (rickertOtherPoly r i ⟨2, by decide⟩).comp (Polynomial.C (rickertPole ⟨2, by decide⟩ : ℚ) + Polynomial.X) =
        (Polynomial.C (1 : ℚ) + Polynomial.X) ^ (rickertMult r i ⟨0, by decide⟩) *
        (Polynomial.C (2 : ℚ) + Polynomial.X) ^ (rickertMult r i ⟨1, by decide⟩) := by
      have h2 : (1 + Polynomial.X + 1 : Polynomial ℚ) = Polynomial.C (2 : ℚ) + Polynomial.X := by
        rw [show (2 : ℚ) = (1 : ℚ) + (1 : ℚ) by norm_num, map_add, map_one]; ring
      simp only [rickertOtherPoly, rickertPole, Int.cast_one, map_one,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.one_comp, h2]
    rw [hcomp]
    exact htwo 1 2 _ _ (by norm_num) (by norm_num) (by dsimp only [rickertMult]; omega)
      (by dsimp only [rickertMult]; omega)

/-- 실다항식 $P \in \mathbb{R}[X]$의 $k$계 미분과 이동 계수:
    `iteratedDeriv k (fun t => P.eval t) a = (k! : ℝ) * (P.comp (C a + X)).coeff k`! -/
private lemma iteratedDeriv_poly_eval (P : Polynomial ℝ) (k : ℕ) (a : ℝ) :
    iteratedDeriv k (fun t => P.eval t) a =
      (k.factorial : ℝ) * (P.comp (Polynomial.C a + Polynomial.X)).coeff k := by
  have hiter : ∀ (Q : Polynomial ℝ) (m : ℕ),
      iteratedDeriv m (fun t => Q.eval t) = fun t => (Polynomial.derivative^[m] Q).eval t := by
    intro Q m
    induction m generalizing Q with
    | zero => ext t; simp [iteratedDeriv_zero]
    | succ m ih =>
      rw [iteratedDeriv_succ']
      have hd : deriv (fun t => Q.eval t) = fun t => Q.derivative.eval t := by
        ext t; exact (Polynomial.hasDerivAt Q t).deriv
      rw [hd, ih Q.derivative, Function.iterate_succ_apply]
  have hcomp_deriv : ∀ (Q : Polynomial ℝ),
      (Q.comp (Polynomial.C a + Polynomial.X)).derivative = Q.derivative.comp (Polynomial.C a + Polynomial.X) := by
    intro Q
    rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_C,
      Polynomial.derivative_X, zero_add, one_mul]
  have hiter_comp : ∀ (Q : Polynomial ℝ) (m : ℕ),
      ((Polynomial.derivative^[m] Q).comp (Polynomial.C a + Polynomial.X)) =
        Polynomial.derivative^[m] (Q.comp (Polynomial.C a + Polynomial.X)) := by
    intro Q m
    induction m generalizing Q with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih Q.derivative, hcomp_deriv]
  have heval0 : ∀ (Q : Polynomial ℝ), Q.eval a = (Q.comp (Polynomial.C a + Polynomial.X)).coeff 0 := by
    intro Q
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, add_zero]
  have hcoeff_iter : ∀ (Q : Polynomial ℝ) (m : ℕ),
      (Polynomial.derivative^[m] Q).coeff 0 = (m.factorial : ℝ) * Q.coeff m := by
    intro Q m
    -- Stronger: `∀ j, (derivative^[m] Q).coeff j = (∏ l < m, (j + m - l)) * Q.coeff (j + m)`!
    have hgen : ∀ (m : ℕ) (Q : Polynomial ℝ) (j : ℕ),
        (Polynomial.derivative^[m] Q).coeff j =
          ((∏ l ∈ Finset.range m, (j + l + 1 : ℕ) : ℕ) : ℝ) * Q.coeff (j + m) := by
      intro m
      induction m with
      | zero => intro Q j; simp
      | succ m ih =>
        intro Q j
        rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih Q (j + 1),
          Finset.prod_range_succ']
        have hshift : ∏ l ∈ Finset.range m, (j + (l + 1) + 1) = ∏ l ∈ Finset.range m, (j + 1 + l + 1) := by
          refine Finset.prod_congr rfl fun l _ => by omega
        rw [hshift, Nat.cast_mul, show j + 1 + m = j + (m + 1) by omega]
        push_cast; ring
    have h0 := hgen m Q 0
    have hfac : ∀ u : ℕ, ∏ l ∈ Finset.range u, (0 + l + 1) = u.factorial := by
      intro u
      induction u with
      | zero => simp
      | succ u ihu =>
        rw [Finset.prod_range_succ, ihu, Nat.factorial_succ]
        simp only [zero_add]
        ring
    rw [hfac m, zero_add] at h0
    exact h0
  rw [hiter P k]
  dsimp only
  rw [heval0, hiter_comp P k, hcoeff_iter]

/-- $(1 + z t)^\beta$의 $k$계 실미분 공식 ($1 + z t > 0$인 구간 위에서):
    `iteratedDeriv k (fun t => (1 + z * t)^β) t = (k! : ℝ) * genBinom_R β k * z^k * (1 + z * t)^(β - k)`! -/
private lemma iteratedDeriv_one_add_mul_rpow {z β : ℝ} {a b : ℝ}
    (hpos : ∀ t ∈ Set.Icc a b, 0 < 1 + z * t) (k : ℕ) :
    ∀ t ∈ Set.Ioo a b,
      iteratedDeriv k (fun s => (1 + z * s) ^ β) t =
        (∏ l ∈ Finset.range k, (β - (l : ℝ))) * z ^ k * (1 + z * t) ^ (β - (k : ℝ)) := by
  have hstep : ∀ (γ : ℝ) (t : ℝ), 0 < 1 + z * t →
      HasDerivAt (fun s => (1 + z * s) ^ γ) (γ * z * (1 + z * t) ^ (γ - 1)) t := by
    intro γ t ht
    have hlin : HasDerivAt (fun s => 1 + z * s) z t := by
      have h1 : HasDerivAt (fun s => z * s) (z * 1) t := (hasDerivAt_id t).const_mul z
      simpa using h1.const_add (1 : ℝ)
    have hr := hlin.rpow_const (p := γ) (Or.inl ht.ne')
    convert hr using 1; ring
  -- Induct on `k` over open set `U := {t | 0 < 1 + z * t}` (so `iteratedDeriv` equals the formula on ALL `t ∈ U`!)
  have hon_U : ∀ (m : ℕ) (γ : ℝ) (t : ℝ), 0 < 1 + z * t →
      iteratedDeriv m (fun s => (1 + z * s) ^ γ) t =
        (∏ l ∈ Finset.range m, (γ - (l : ℝ))) * z ^ m * (1 + z * t) ^ (γ - (m : ℝ)) := by
    intro m
    induction m with
    | zero => intro γ t _; simp [iteratedDeriv_zero]
    | succ m ih =>
      intro γ t ht
      rw [iteratedDeriv_succ']
      have hopen : IsOpen {s : ℝ | 0 < 1 + z * s} :=
        isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
      have hev : deriv (fun s => (1 + z * s) ^ γ) =ᶠ[nhds t]
          fun s => (γ * z) * (1 + z * s) ^ (γ - 1) := by
        filter_upwards [hopen.mem_nhds ht] with s hs
        exact (hstep γ s hs).deriv
      rw [hev.iteratedDeriv_eq m, iteratedDeriv_const_mul_field, ih (γ - 1) t ht,
        Finset.prod_range_succ']
      have hprod : ∏ l ∈ Finset.range m, (γ - ((l + 1 : ℕ) : ℝ)) =
          ∏ l ∈ Finset.range m, (γ - 1 - (l : ℝ)) := by
        refine Finset.prod_congr rfl fun l _ => by push_cast; ring
      rw [hprod, pow_succ', show γ - 1 - (m : ℝ) = γ - ((m + 1 : ℕ) : ℝ) by push_cast; ring]
      ring
  intro t ht
  exact hon_U k β t (hpos t ⟨ht.1.le, ht.2.le⟩)

/-- **정리 106.1 (`hermite_genocchi_real_rolle_and_rickert_remainder` — 1884 Hermite–Genocchi 실수 Rolle 나머지 & Chudnovsky 정수화)**:
모든 $0 < \alpha < 1$, $r \ge 1$, $0 < z < 1$, $i \in \mathrm{Fin}\;3$에 대해:
1. **정확한 1884 Hermite–Genocchi 실수 Rolle 나머지**:
   어떤 $\xi \in [-1, 1]$이 존재하여
   $$\sum_{j : \mathrm{Fin}\;3} p_{i, j}(\alpha, r; z) \cdot (1 + a_j z)^\alpha
     \;=\; \binom{r + \alpha}{3 r} \cdot z^{3 r} \cdot (1 + z \xi)^{\alpha - 2 r}!$$
2. **지수적 감쇠 오차 상계** ($0 < z < 1$):
   $$\left|\sum_{j : \mathrm{Fin}\;3} p_{i, j}(\alpha, r; z) \cdot (1 + a_j z)^\alpha\right|
     \;\le\; \left(\frac{4}{27}\right)^r \cdot \frac{z^{3 r}}{(1 - z)^{2 r}}!$$
3. **Chudnovsky 정수화 & $0 \le z \le 1/2$ 균일 상계** (`rickertPoly_chudnovsky_eval_isInt` & `abs_rickertPoly_eval_le` 종합)! -/
theorem hermite_genocchi_real_rolle_and_rickert_remainder
    {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) {r : ℕ} (hr : 1 ≤ r)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (i : Fin 3) :
    (∃ ξ ∈ Set.Icc (-1 : ℝ) 1,
      ∑ j : Fin 3, ((rickertPoly α r i j).map (Rat.castHom ℝ)).eval z *
          (1 + (rickertPole j : ℝ) * z) ^ (α : ℝ) =
        (genBinom ((r : ℚ) + α) (3 * r) : ℝ) * z ^ (3 * r) * (1 + z * ξ) ^ ((α : ℝ) - 2 * (r : ℝ))) ∧
    |∑ j : Fin 3, ((rickertPoly α r i j).map (Rat.castHom ℝ)).eval z *
        (1 + (rickertPole j : ℝ) * z) ^ (α : ℝ)| ≤
      ((4 : ℝ) / 27) ^ r * (z ^ (3 * r) / (1 - z) ^ (2 * r)) := by
  set β : ℝ := (r : ℝ) + (α : ℝ)
  set f : ℝ → ℝ := fun t => (1 + z * t) ^ β
  -- Note `1 + z * t > 0` on an open interval `[-1 - δ, 1 + δ]` containing `[-1, 1]`!
  set δ : ℝ := (1 - z) / (2 * z)
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  have hpos_wide : ∀ t ∈ Set.Icc (-1 - δ) (1 + δ), 0 < 1 + z * t := by
    intro t ht
    have h1 : 1 + z * (-1 - δ) = (1 - z) / 2 := by dsimp only [δ]; field_simp [hz0.ne']; ring
    have h2 : 1 + z * (-1 - δ) ≤ 1 + z * t := by nlinarith [ht.1]
    linarith
  have hf_deriv : ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      iteratedDeriv k f t = (∏ l ∈ Finset.range k, (β - (l : ℝ))) * z ^ k * (1 + z * t) ^ (β - (k : ℝ)) := by
    intro k t ht
    exact iteratedDeriv_one_add_mul_rpow hpos_wide k t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- Build the explicit Hermite interpolating polynomial `H : Polynomial ℝ` of degree `≤ 3 * r`!
  -- For each `j : Fin 3`, let `M_j := rickertMult r i j - 1`:
  --   `T_j(u) := ∑_{m ≤ M_j} (genBinom (r + α) m * z^m * (1 + a_j * z)^(β - m)) * u^m`
  --   `G_j(u) := ∑_{t ≤ M_j} (rickertG r i j t) * u^t`
  --   `S_j(u) := trunc_{≤ M_j}(T_j(u) * G_j(u))`
  --   `H_j(t) := (rickertOtherPoly r i j).map(Rat.castHom ℝ) * S_j(t - a_j)`
  --   `H(t)   := ∑_{j : Fin 3} H_j(t)`!
  let aR : Fin 3 → ℝ := fun j => (rickertPole j : ℝ)
  let M_of : Fin 3 → ℕ := fun j => rickertMult r i j - 1
  let fTaylorCoeff : Fin 3 → ℕ → ℝ := fun j m =>
    (genBinom ((r : ℚ) + α) m : ℝ) * z ^ m * (1 + aR j * z) ^ (β - (m : ℝ))
  let S_of : Fin 3 → Polynomial ℝ := fun j =>
    ∑ k ∈ Finset.range (M_of j + 1),
      Polynomial.C (∑ m ∈ Finset.range (k + 1), fTaylorCoeff j m * (rickertG r i j (k - m) : ℝ)) *
        Polynomial.X ^ k
  let H_of : Fin 3 → Polynomial ℝ := fun j =>
    (rickertOtherPoly r i j).map (Rat.castHom ℝ) * (S_of j).comp (Polynomial.X - Polynomial.C (aR j))
  let H : Polynomial ℝ := ∑ j : Fin 3, H_of j
  -- Property 1: `H.natDegree ≤ 3 * r` and `H.coeff (3 * r) = I_i(z)`!
  have hother_deg : ∀ j : Fin 3,
      ((rickertOtherPoly r i j).map (Rat.castHom ℝ)).natDegree = 3 * r - M_of j ∧
      ((rickertOtherPoly r i j).map (Rat.castHom ℝ)).Monic := by
    intro j
    have hmon_lin : ∀ (c : ℝ), (Polynomial.X + Polynomial.C c).Monic := Polynomial.monic_X_add_C
    have hmon_sub : ∀ (c : ℝ), (Polynomial.X - Polynomial.C c).Monic := Polynomial.monic_X_sub_C
    have hdeg_sum : rickertMult r i ⟨0, by decide⟩ + rickertMult r i ⟨1, by decide⟩ +
        rickertMult r i ⟨2, by decide⟩ = 3 * r + 1 := by
      fin_cases i <;> simp [rickertMult] <;> omega
    fin_cases j
    · have hmap : (rickertOtherPoly r i ⟨0, by decide⟩).map (Rat.castHom ℝ) =
          (Polynomial.X + Polynomial.C (1 : ℝ)) ^ (rickertMult r i ⟨1, by decide⟩) *
          (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (rickertMult r i ⟨2, by decide⟩) := by
        simp [rickertOtherPoly]
      rw [hmap]
      have hm1 : ((Polynomial.X + Polynomial.C (1 : ℝ)) ^ (rickertMult r i ⟨1, by decide⟩)).Monic :=
        (hmon_lin 1).pow _
      have hm2 : ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ (rickertMult r i ⟨2, by decide⟩)).Monic :=
        (hmon_sub 1).pow _
      refine ⟨?_, hm1.mul hm2⟩
      rw [Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero,
        (hmon_lin 1).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one,
        (hmon_sub 1).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      dsimp only [M_of, rickertMult] at hdeg_sum ⊢
      fin_cases i <;> simp at hdeg_sum ⊢ <;> omega
    · have hmap : (rickertOtherPoly r i ⟨1, by decide⟩).map (Rat.castHom ℝ) =
          Polynomial.X ^ (rickertMult r i ⟨0, by decide⟩) *
          (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (rickertMult r i ⟨2, by decide⟩) := by
        simp [rickertOtherPoly]
      rw [hmap]
      have hm1 : (Polynomial.X ^ (rickertMult r i ⟨0, by decide⟩) : Polynomial ℝ).Monic :=
        Polynomial.monic_X_pow _
      have hm2 : ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ (rickertMult r i ⟨2, by decide⟩)).Monic :=
        (hmon_sub 1).pow _
      refine ⟨?_, hm1.mul hm2⟩
      rw [Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero, Polynomial.natDegree_X_pow,
        (hmon_sub 1).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      dsimp only [M_of, rickertMult] at hdeg_sum ⊢
      fin_cases i <;> simp at hdeg_sum ⊢ <;> omega
    · have hmap : (rickertOtherPoly r i ⟨2, by decide⟩).map (Rat.castHom ℝ) =
          Polynomial.X ^ (rickertMult r i ⟨0, by decide⟩) *
          (Polynomial.X + Polynomial.C (1 : ℝ)) ^ (rickertMult r i ⟨1, by decide⟩) := by
        simp [rickertOtherPoly]
      rw [hmap]
      have hm1 : (Polynomial.X ^ (rickertMult r i ⟨0, by decide⟩) : Polynomial ℝ).Monic :=
        Polynomial.monic_X_pow _
      have hm2 : ((Polynomial.X + Polynomial.C (1 : ℝ)) ^ (rickertMult r i ⟨1, by decide⟩)).Monic :=
        (hmon_lin 1).pow _
      refine ⟨?_, hm1.mul hm2⟩
      rw [Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero, Polynomial.natDegree_X_pow,
        (hmon_lin 1).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
      dsimp only [M_of, rickertMult] at hdeg_sum ⊢
      fin_cases i <;> simp at hdeg_sum ⊢ <;> omega
  have hS_deg : ∀ j : Fin 3, ((S_of j).comp (Polynomial.X - Polynomial.C (aR j))).natDegree ≤ M_of j := by
    intro j
    have hdS : (S_of j).natDegree ≤ M_of j := by
      dsimp only [S_of]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    refine le_trans Polynomial.natDegree_comp_le ?_
    rw [Polynomial.natDegree_X_sub_C, mul_one]
    exact hdS
  have hH_deg : H.natDegree ≤ 3 * r := by
    dsimp only [H]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    dsimp only [H_of]
    have h1 := (hother_deg j).1
    have h2 := hS_deg j
    have hMj : M_of j ≤ 3 * r := by dsimp only [M_of, rickertMult]; split_ifs <;> omega
    exact le_trans Polynomial.natDegree_mul_le (by omega)
  -- Leading `[X^(3*r)]`-coefficient of `H` equals `I_i(z)`!
  have hH_lead : H.coeff (3 * r) =
      ∑ j : Fin 3, ((rickertPoly α r i j).map (Rat.castHom ℝ)).eval z *
        (1 + (rickertPole j : ℝ) * z) ^ (α : ℝ) := by
    dsimp only [H]
    rw [coeff_finset_sum']
    refine Finset.sum_congr rfl fun j _ => ?_
    -- For each `j`, `(H_of j).coeff (3*r) = (Other.coeff (3*r - M_j)) * (S_shifted.coeff M_j) = 1 * S_j.coeff M_j`!
    dsimp only [H_of]
    set P_o := (rickertOtherPoly r i j).map (Rat.castHom ℝ)
    set Q_s := (S_of j).comp (Polynomial.X - Polynomial.C (aR j))
    have hdP : P_o.natDegree = 3 * r - M_of j := (hother_deg j).1
    have hmonP : P_o.Monic := (hother_deg j).2
    have hdQ : Q_s.natDegree ≤ M_of j := hS_deg j
    have hMj : M_of j ≤ 3 * r := by dsimp only [M_of, rickertMult]; split_ifs <;> omega
    have hmul_lead : (P_o * Q_s).coeff (3 * r) = Q_s.coeff (M_of j) := by
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (3 * r - M_of j, M_of j)]
      · have hP1 : P_o.coeff (3 * r - M_of j) = 1 := by rw [← hdP]; exact hmonP.leadingCoeff
        rw [hP1, one_mul]
      · intro ab hab hne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        by_cases ha : 3 * r - M_of j < ab.1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        · have hb : M_of j < ab.2 := by
            by_contra hble
            exact hne (Prod.ext (by omega) (by omega))
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := Q_s) (by omega), mul_zero]
      · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.sub_add_cancel hMj)) hnot
    have hQ_lead : Q_s.coeff (M_of j) = (S_of j).coeff (M_of j) := by
      dsimp only [Q_s, S_of]
      rw [Polynomial.sum_comp, coeff_finset_sum', coeff_finset_sum']
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkM : k ≤ M_of j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hkeq : k = M_of j
      · rw [hkeq, if_pos rfl, mul_one]
        have hmon : ((Polynomial.X - Polynomial.C (aR j)) ^ (M_of j)).Monic := (Polynomial.monic_X_sub_C _).pow (M_of j)
        have hdeg : ((Polynomial.X - Polynomial.C (aR j)) ^ (M_of j)).natDegree = M_of j := by
          rw [(Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have hcoeff_one : ((Polynomial.X - Polynomial.C (aR j)) ^ (M_of j)).coeff (M_of j) = 1 := by
          have h1 : ((Polynomial.X - Polynomial.C (aR j)) ^ (M_of j)).coeff
              (((Polynomial.X - Polynomial.C (aR j)) ^ (M_of j)).natDegree) = 1 :=
            Polynomial.coeff_natDegree.trans hmon.leadingCoeff
          rwa [hdeg] at h1
        rw [hcoeff_one, mul_one]
      · rw [if_neg (Ne.symm hkeq), mul_zero]
        have hdeg : ((Polynomial.X - Polynomial.C (aR j)) ^ k).natDegree ≤ k := by
          refine le_trans Polynomial.natDegree_pow_le ?_
          rw [Polynomial.natDegree_X_sub_C, mul_one]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    have hS_lead : (S_of j).coeff (M_of j) =
        ∑ m ∈ Finset.range (M_of j + 1), fTaylorCoeff j m * (rickertG r i j (M_of j - m) : ℝ) := by
      dsimp only [S_of]
      rw [coeff_finset_sum', Finset.sum_eq_single (M_of j)]
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one]
      · intro k _ hne; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne, ite_false, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    rw [hmul_lead, hQ_lead, hS_lead]
    -- Show this sum equals `((rickertPoly α r i j).map (Rat.castHom ℝ)).eval z * (1 + a_j * z)^α`!
    unfold rickertPoly
    rw [Polynomial.map_sum, eval_finset_sum', Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmM : m ≤ M_of j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hmr : m ≤ r := by dsimp only [M_of, rickertMult] at hmM; split_ifs at hmM <;> omega
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_add, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
      eq_ratCast]
    dsimp only [fTaylorCoeff, aR, β, M_of]
    have hpos_j : 0 < 1 + (rickertPole j : ℝ) * z := by
      fin_cases j <;> simp only [rickertPole, Int.cast_zero, Int.cast_neg, Int.cast_one] <;> linarith
    have hrpow_split : (1 + (rickertPole j : ℝ) * z) ^ ((r : ℝ) + (α : ℝ) - (m : ℝ)) =
        (1 + (rickertPole j : ℝ) * z) ^ (r - m) * (1 + (rickertPole j : ℝ) * z) ^ (α : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hpos_j, Nat.cast_sub hmr]
      congr 1; ring
    rw [hrpow_split]; push_cast; ring
  -- Property 2: At each pole `aR j₀`, `iteratedDeriv k (H.eval) (aR j₀) = iteratedDeriv k f (aR j₀)` for ALL `k < rickertMult r i j₀`!
  have hH_interp : ∀ (j₀ : Fin 3) (k : ℕ), k < rickertMult r i j₀ →
      iteratedDeriv k (fun t => H.eval t) (aR j₀) = iteratedDeriv k f (aR j₀) := by
    intro j₀ k hk
    have hk_le : k ≤ M_of j₀ := by dsimp only [M_of]; omega
    rw [iteratedDeriv_poly_eval H k (aR j₀)]
    -- Compute `(H.comp (C (aR j₀) + X)).coeff k = ∑_j ((H_of j).comp (C (aR j₀) + X)).coeff k`!
    have hother_vanish : ∀ (j : Fin 3), j ≠ j₀ →
        ((H_of j).comp (Polynomial.C (aR j₀) + Polynomial.X)).coeff k = 0 := by
      intro j hne
      dsimp only [H_of]
      rw [Polynomial.mul_comp]
      -- Show `X^(rickertMult r i j₀)` divides `(rickertOtherPoly r i j).comp (C (aR j₀) + X)`!
      have hdvd_X : Polynomial.X ^ (rickertMult r i j₀) ∣
          ((rickertOtherPoly r i j).map (Rat.castHom ℝ)).comp (Polynomial.C (aR j₀) + Polynomial.X) := by
        fin_cases j <;> fin_cases j₀
        · exact absurd rfl hne
        · simp [rickertOtherPoly, aR, rickertPole, Polynomial.mul_comp, Polynomial.pow_comp,
            Polynomial.add_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp]
        · simp [rickertOtherPoly, aR, rickertPole, Polynomial.mul_comp, Polynomial.pow_comp,
            Polynomial.add_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp]
        · simp [rickertOtherPoly, aR, rickertPole, Polynomial.mul_comp, Polynomial.pow_comp,
            Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp]
        · exact absurd rfl hne
        · simp [rickertOtherPoly, aR, rickertPole, Polynomial.mul_comp, Polynomial.pow_comp,
            Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp]
        · simp [rickertOtherPoly, aR, rickertPole, Polynomial.mul_comp, Polynomial.pow_comp,
            Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
        · simp [rickertOtherPoly, aR, rickertPole, Polynomial.mul_comp, Polynomial.pow_comp,
            Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
        · exact absurd rfl hne
      rcases hdvd_X with ⟨W, hW⟩
      rw [hW, mul_assoc, Polynomial.coeff_X_pow_mul']
      rw [if_neg (by omega)]
    have hself_eq : ((H_of j₀).comp (Polynomial.C (aR j₀) + Polynomial.X)).coeff k = fTaylorCoeff j₀ k := by
      dsimp only [H_of]
      rw [Polynomial.mul_comp, Polynomial.comp_assoc]
      have hshift_id : (Polynomial.X - Polynomial.C (aR j₀)).comp (Polynomial.C (aR j₀) + Polynomial.X) =
          Polynomial.X := by
        simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      rw [hshift_id, Polynomial.comp_X]
      -- Note `S_of j₀` has coeffs matching `T_j₀ * G_j₀` up to `M_of j₀`, and `Other_shifted * G_j₀ ≡ 1 (mod X^(M_of j₀ + 1))`!
      set G_R : Polynomial ℝ :=
        (∑ t ∈ Finset.range (M_of j₀ + 1), Polynomial.C (rickertG r i j₀ t) * Polynomial.X ^ t).map (Rat.castHom ℝ)
      set T_R : Polynomial ℝ :=
        ∑ m ∈ Finset.range (M_of j₀ + 1), Polynomial.C (fTaylorCoeff j₀ m) * Polynomial.X ^ m
      set O_R : Polynomial ℝ :=
        ((rickertOtherPoly r i j₀).map (Rat.castHom ℝ)).comp (Polynomial.C (aR j₀) + Polynomial.X)
      have hS_eq_TG : ∀ u ≤ M_of j₀, (S_of j₀).coeff u = (T_R * G_R).coeff u := by
        intro u hu
        have hSu : (S_of j₀).coeff u =
            ∑ m ∈ Finset.range (u + 1), fTaylorCoeff j₀ m * (rickertG r i j₀ (u - m) : ℝ) := by
          dsimp only [S_of]; rw [coeff_finset_sum', Finset.sum_eq_single u]
          · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one]
          · intro l _ hlu; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hlu, ite_false, mul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        have hTc : ∀ m ≤ M_of j₀, T_R.coeff m = fTaylorCoeff j₀ m := by
          intro m hm; dsimp only [T_R]; rw [coeff_finset_sum', Finset.sum_eq_single m]
          · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one]
          · intro l _ hlm; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hlm, ite_false, mul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        have hGc : ∀ t ≤ M_of j₀, G_R.coeff t = (rickertG r i j₀ t : ℝ) := by
          intro t ht; dsimp only [G_R]
          rw [Polynomial.coeff_map, coeff_finset_sum', Finset.sum_eq_single t]
          · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one, eq_ratCast]
          · intro l _ hlt; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hlt, ite_false, mul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        rw [hSu, Polynomial.coeff_mul]
        refine Finset.sum_nbij (fun m => (m, u - m)) ?_ ?_ ?_ ?_
        · intro m hm
          exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
        · intro a _ b _ h; exact (Prod.mk.inj h).1
        · intro ab hab
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          exact ⟨ab.1, Finset.mem_range.mpr (by omega), Prod.ext rfl (by dsimp only; omega)⟩
        · intro m hm
          have hmu : m ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          dsimp only
          rw [hTc m (by omega), hGc (u - m) (by omega)]
      have hOG_one : ∀ u ≤ M_of j₀, (O_R * G_R).coeff u = if u = 0 then 1 else 0 := by
        intro u hu
        have hQ := rickertG_trunc_mul_other_coeff hr i j₀ u hu
        have hmap_O : O_R = ((rickertOtherPoly r i j₀).comp
            (Polynomial.C (rickertPole j₀ : ℚ) + Polynomial.X)).map (Rat.castHom ℝ) := by
          dsimp only [O_R, aR]
          rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X]
          simp
        rw [hmap_O]
        dsimp only [G_R]
        rw [← Polynomial.map_mul, Polynomial.coeff_map, hQ]
        split_ifs <;> simp
      have hstep1 : (O_R * S_of j₀).coeff k = (O_R * (T_R * G_R)).coeff k := by
        rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun ab hab => ?_
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        rw [hS_eq_TG ab.2 (by omega)]
      rw [hstep1, show O_R * (T_R * G_R) = (O_R * G_R) * T_R by ring, Polynomial.coeff_mul,
        Finset.sum_eq_single (0, k)]
      · rw [hOG_one 0 (Nat.zero_le _), if_pos rfl, one_mul]
        dsimp only [T_R]; rw [coeff_finset_sum', Finset.sum_eq_single k]
        · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one]
        · intro l _ hlk; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hlk, ite_false, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · intro ab hab hne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        have ha : ab.1 ≠ 0 := by
          intro h0; exact hne (Prod.ext h0 (by omega))
        rw [hOG_one ab.1 (by omega), if_neg ha, zero_mul]
      · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k)) hnot
    have hH_comp : (H.comp (Polynomial.C (aR j₀) + Polynomial.X)).coeff k = fTaylorCoeff j₀ k := by
      dsimp only [H]
      rw [Polynomial.sum_comp, coeff_finset_sum', Finset.sum_eq_single j₀]
      · exact hself_eq
      · intro j _ hne; exact hother_vanish j hne
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    rw [hH_comp]
    have ha_in : aR j₀ ∈ Set.Icc (-1 : ℝ) 1 := by
      fin_cases j₀ <;> simp [aR, rickertPole] <;> norm_num
    rw [hf_deriv k (aR j₀) ha_in]
    dsimp only [fTaylorCoeff, β]
    unfold genBinom
    push_cast
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    rw [mul_comm z (aR j₀)]
    field_simp [hfac_ne]
  -- Apply `generalized_rolle_mult` to `E(t) := f t - H.eval t` on `[-1, 1]` with roots `[(-1, r₁), (0, r₀), (1, r₂)]`!
  set E : ℝ → ℝ := fun t => f t - H.eval t
  have hE_iter : ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      iteratedDeriv k E t = iteratedDeriv k f t - iteratedDeriv k (fun s => H.eval s) t := by
    intro k t ht
    -- Both `f` and `H.eval` are smooth on the open neighborhood `(-1 - δ, 1 + δ)`!
    have hsmooth_f : ContDiffAt ℝ ⊤ f t := by
      have hlin : ContDiffAt ℝ ⊤ (fun s => 1 + z * s) t :=
        contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
      exact hlin.rpow_const_of_ne (hpos_wide t ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
    have hsmooth_H : ContDiffAt ℝ ⊤ (fun s => H.eval s) t := (poly_contDiff H).contDiffAt
    have h1 : ContDiffAt ℝ k f t := hsmooth_f.of_le le_top
    have h2 : ContDiffAt ℝ k (fun s => H.eval s) t := hsmooth_H.of_le le_top
    exact iteratedDeriv_fun_sub h1 h2
  have hE_smooth : ∀ k < 3 * r,
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, DifferentiableAt ℝ (iteratedDeriv k E) x) ∧
      ContinuousOn (iteratedDeriv k E) (Set.Icc (-1 : ℝ) 1) := by
    intro k _
    have hopen : IsOpen (Set.Ioo (-1 - δ) (1 + δ)) := isOpen_Ioo
    have hcd_E : ContDiffOn ℝ ⊤ E (Set.Ioo (-1 - δ) (1 + δ)) := by
      have hcd_f : ContDiffOn ℝ ⊤ f (Set.Ioo (-1 - δ) (1 + δ)) := fun x hx =>
        ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).rpow_const_of_ne
          (hpos_wide x ⟨hx.1.le, hx.2.le⟩).ne').contDiffWithinAt
      exact hcd_f.sub (poly_contDiff H).contDiffOn
    have hcd_k : ContDiffOn ℝ ⊤ (iteratedDeriv k E) (Set.Ioo (-1 - δ) (1 + δ)) :=
      contDiffOn_iteratedDeriv_top hopen hcd_E k
    refine ⟨fun x hx => ?_, ?_⟩
    · have hxin : x ∈ Set.Ioo (-1 - δ) (1 + δ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (hcd_k.differentiableOn (by simp) x hxin).differentiableAt (hopen.mem_nhds hxin)
    · exact hcd_k.continuousOn.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let roots : List (ℝ × ℕ) :=
    [(-1, rickertMult r i ⟨1, by decide⟩), (0, rickertMult r i ⟨0, by decide⟩), (1, rickertMult r i ⟨2, by decide⟩)]
  have hroots_valid : HasRootsWithMult E (-1) 1 roots := by
    refine ⟨by simp [roots], ?_⟩
    intro p hp
    simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨le_rfl, by norm_num, by dsimp only [rickertMult]; split_ifs <;> omega, fun k hk => ?_⟩
      rw [hE_iter k (-1) ⟨le_rfl, by norm_num⟩,
        show (-1 : ℝ) = aR ⟨1, by decide⟩ by simp [aR, rickertPole], hH_interp ⟨1, by decide⟩ k hk, sub_self]
    · refine ⟨by norm_num, by norm_num, by dsimp only [rickertMult]; split_ifs <;> omega, fun k hk => ?_⟩
      have ha0 : (0 : ℝ) = aR ⟨0, by decide⟩ := by
        change (0 : ℝ) = ((0 : ℤ) : ℝ); norm_num
      have hHi : iteratedDeriv k (fun t => H.eval t) 0 = iteratedDeriv k f 0 := by
        simpa only [← ha0] using hH_interp ⟨0, by decide⟩ k hk
      rw [hE_iter k 0 ⟨by norm_num, by norm_num⟩, hHi, sub_self]
    · refine ⟨by norm_num, le_rfl, by dsimp only [rickertMult]; split_ifs <;> omega, fun k hk => ?_⟩
      have ha2 : (1 : ℝ) = aR ⟨2, by decide⟩ := by
        change (1 : ℝ) = ((1 : ℤ) : ℝ); norm_num
      have hHi : iteratedDeriv k (fun t => H.eval t) 1 = iteratedDeriv k f 1 := by
        simpa only [← ha2] using hH_interp ⟨2, by decide⟩ k hk
      rw [hE_iter k 1 ⟨by norm_num, le_rfl⟩, hHi, sub_self]
  have hroots_mult : 3 * r + 1 ≤ totalMult roots := by
    fin_cases i <;> simp [totalMult, roots, rickertMult] <;> omega
  rcases generalized_rolle_mult (by norm_num : (-1 : ℝ) < 1) hE_smooth hroots_valid hroots_mult with
    ⟨ξ, hξ, hE3r⟩
  -- Compute `iteratedDeriv (3 * r) H ξ = (3 * r)! * H.coeff (3 * r) = (3 * r)! * I_i(z)`!
  have hH_3r : iteratedDeriv (3 * r) (fun t => H.eval t) ξ = ((3 * r).factorial : ℝ) * H.coeff (3 * r) := by
    rw [iteratedDeriv_poly_eval H (3 * r) ξ]
    congr 1
    -- Since `H.natDegree ≤ 3 * r`, `(H.comp (C ξ + X)).coeff (3 * r) = H.coeff (3 * r)`!
    have hH_sum : H = ∑ k ∈ Finset.range (3 * r + 1), Polynomial.C (H.coeff k) * Polynomial.X ^ k := by
      have h1 := Polynomial.as_sum_range' H (3 * r + 1) (lt_of_le_of_lt hH_deg (Nat.lt_succ_self _))
      simpa only [← Polynomial.C_mul_X_pow_eq_monomial] using h1
    conv_lhs => rw [hH_sum]
    rw [Polynomial.sum_comp, coeff_finset_sum', Finset.sum_eq_single (3 * r)]
    · rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.coeff_C_mul]
      have hmon : ((Polynomial.C ξ + Polynomial.X) ^ (3 * r)).Monic := by
        rw [add_comm]; exact (Polynomial.monic_X_add_C ξ).pow (3 * r)
      have hdeg : ((Polynomial.C ξ + Polynomial.X) ^ (3 * r)).natDegree = 3 * r := by
        rw [add_comm, (Polynomial.monic_X_add_C ξ).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
      have hcoeff_one : ((Polynomial.C ξ + Polynomial.X) ^ (3 * r)).coeff (3 * r) = 1 := by
        have h1 : ((Polynomial.C ξ + Polynomial.X) ^ (3 * r)).coeff
            (((Polynomial.C ξ + Polynomial.X) ^ (3 * r)).natDegree) = 1 :=
          Polynomial.coeff_natDegree.trans hmon.leadingCoeff
        rwa [hdeg] at h1
      rw [hcoeff_one, mul_one]
    · intro k hk hne
      have hk_lt : k < 3 * r := by have := Finset.mem_range.mp hk; omega
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.coeff_C_mul]
      have hdeg : ((Polynomial.C ξ + Polynomial.X) ^ k).natDegree ≤ k := by
        rw [add_comm]; refine le_trans Polynomial.natDegree_pow_le ?_
        rw [Polynomial.natDegree_X_add_C, mul_one]
      have hlt : ((Polynomial.C ξ + Polynomial.X) ^ k).natDegree < 3 * r := lt_of_le_of_lt hdeg hk_lt
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
  rw [hE_iter (3 * r) ξ hξ, hf_deriv (3 * r) ξ hξ, hH_3r, hH_lead] at hE3r
  have hfac_ne : ((3 * r).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (3 * r)
  have hI_eq : ∑ j : Fin 3, ((rickertPoly α r i j).map (Rat.castHom ℝ)).eval z *
        (1 + (rickertPole j : ℝ) * z) ^ (α : ℝ) =
      (genBinom ((r : ℚ) + α) (3 * r) : ℝ) * z ^ (3 * r) * (1 + z * ξ) ^ ((α : ℝ) - 2 * (r : ℝ)) := by
    have h1 : ((3 * r).factorial : ℝ) *
        (∑ j : Fin 3, ((rickertPoly α r i j).map (Rat.castHom ℝ)).eval z *
          (1 + (rickertPole j : ℝ) * z) ^ (α : ℝ)) =
        (∏ l ∈ Finset.range (3 * r), (β - (l : ℝ))) * z ^ (3 * r) * (1 + z * ξ) ^ (β - ((3 * r : ℕ) : ℝ)) := by
      linarith
    apply mul_left_cancel₀ hfac_ne
    rw [h1]
    unfold genBinom
    dsimp only [β]
    push_cast
    rw [show (r : ℝ) + (α : ℝ) - 3 * (r : ℝ) = (α : ℝ) - 2 * (r : ℝ) by ring]
    field_simp [hfac_ne]
  refine ⟨⟨ξ, hξ, hI_eq⟩, ?_⟩
  rw [hI_eq, abs_mul, abs_mul, abs_of_pos (pow_pos hz0 _),
    abs_of_pos (Real.rpow_pos_of_pos (hpos_wide ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩) _)]
  have h1mz_pos : 0 < 1 - z := by linarith
  have h1m_le : 1 - z ≤ 1 + z * ξ := by nlinarith [hξ.1]
  have hpow_bd : (1 + z * ξ) ^ ((α : ℝ) - 2 * (r : ℝ)) ≤ 1 / (1 - z) ^ (2 * r) := by
    have hexp_neg : (α : ℝ) - 2 * (r : ℝ) ≤ 0 := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have : (α : ℝ) < 1 := by exact_mod_cast hα1
      linarith
    have h1 : (1 + z * ξ) ^ ((α : ℝ) - 2 * (r : ℝ)) ≤ (1 - z) ^ ((α : ℝ) - 2 * (r : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos h1mz_pos h1m_le hexp_neg
    have h2 : (1 - z) ^ ((α : ℝ) - 2 * (r : ℝ)) ≤ (1 - z) ^ (-((2 * r : ℕ) : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_ge h1mz_pos (by linarith)
      have : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα0
      push_cast; linarith
    rw [Real.rpow_neg h1mz_pos.le, Real.rpow_natCast, inv_eq_one_div] at h2
    exact le_trans h1 h2
  have hbin_bd := abs_genBinom_three_mul_le hα0 hα1 r
  calc |(genBinom ((r : ℚ) + α) (3 * r) : ℝ)| * z ^ (3 * r) * (1 + z * ξ) ^ ((α : ℝ) - 2 * (r : ℝ))
      ≤ ((4 : ℝ) / 27) ^ r * z ^ (3 * r) * (1 / (1 - z) ^ (2 * r)) := by
        have h12 := mul_le_mul_of_nonneg_right hbin_bd (pow_nonneg hz0.le (3 * r))
        have hpos_ξ : 0 ≤ 1 + z * ξ := (hpos_wide ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩).le
        exact mul_le_mul h12 hpow_bd (Real.rpow_nonneg hpos_ξ _)
          (mul_nonneg (pow_nonneg (show (0 : ℝ) ≤ (4 : ℝ) / 27 by norm_num) r) (pow_nonneg hz0.le (3 * r)))
    _ = ((4 : ℝ) / 27) ^ r * (z ^ (3 * r) / (1 - z) ^ (2 * r)) := by ring

/-! ## 제3부: 1873 Hermite–1932 Mahler–1968 Coates $3 \times 3$ 행렬식 비소멸 증명 ($\det(p_{i, j}(z)) = c_r z^{3 r} \ne 0$) -/

/-- Cauchy 평균값 정리 기반 매끄러운 함수의 차수-$m$ 소멸 $\implies$ $k < m$계 도함수 0! -/
private lemma iteratedDeriv_zero_of_bound_right {F : ℝ → ℝ} {x₀ δ C : ℝ} {m : ℕ}
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hsmooth : ContDiffOn ℝ ⊤ F (Set.Ioo (x₀ - δ) (x₀ + δ)))
    (hbound : ∀ x ∈ Set.Ioo x₀ (x₀ + δ), |F x| ≤ C * (x - x₀) ^ m) :
    ∀ k < m, iteratedDeriv k F x₀ = 0 := by
  have hopen : IsOpen (Set.Ioo (x₀ - δ) (x₀ + δ)) := isOpen_Ioo
  have hcont_k : ∀ k : ℕ, ContinuousOn (iteratedDeriv k F) (Set.Ioo (x₀ - δ) (x₀ + δ)) := fun k =>
    (contDiffOn_iteratedDeriv_top hopen hsmooth k).continuousOn
  have hderiv_k : ∀ (k : ℕ) (x : ℝ), x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) →
      HasDerivAt (iteratedDeriv k F) (iteratedDeriv (k + 1) F x) x := fun k x hx => by
    have hd : DifferentiableAt ℝ (iteratedDeriv k F) x :=
      ((contDiffOn_iteratedDeriv_top hopen hsmooth k).differentiableOn (by simp) x hx).differentiableAt
        (hopen.mem_nhds hx)
    rw [iteratedDeriv_succ]
    exact hd.hasDerivAt
  -- Strong induction on `k < m`!
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hkm
    have hprev : ∀ j < k, iteratedDeriv j F x₀ = 0 := fun j hj => ih j hj (by omega)
    -- Clean Cauchy MVT induction on `j ≤ k` with `c ∈ Set.Ioc x₀ x`:
    have hcauchy_clean : ∀ (j : ℕ), j ≤ k → ∀ x ∈ Set.Ioo x₀ (x₀ + δ),
        ∃ c ∈ Set.Ioc x₀ x,
          |iteratedDeriv j F c| ≤
            ((∏ l ∈ Finset.range j, (k - l : ℕ) : ℕ) : ℝ) * C * (x - x₀) ^ (m - k) * (c - x₀) ^ (k - j) := by
      intro j hj
      induction j with
      | zero =>
        intro x hx
        refine ⟨x, ⟨hx.1, le_rfl⟩, ?_⟩
        simp only [iteratedDeriv_zero, Finset.range_zero, Finset.prod_empty, Nat.cast_one, one_mul,
          Nat.sub_zero]
        have h1 := hbound x hx
        have hpow : (x - x₀) ^ m = (x - x₀) ^ (m - k) * (x - x₀) ^ k := by
          rw [← pow_add]; congr 1; omega
        rw [hpow] at h1; linarith
      | succ j ihj =>
        intro x hx
        rcases ihj (by omega) x hx with ⟨c, ⟨hcx₀, hcx⟩, hbd_c⟩
        -- Apply `exists_ratio_deriv_eq_ratio_slope` to `iteratedDeriv j F` and `g(t) = (t - x₀)^(k - j)` on `[x₀, c]`!
        have hc_in : c < x₀ + δ := lt_of_le_of_lt hcx hx.2
        have hsub : Set.Icc x₀ c ⊆ Set.Ioo (x₀ - δ) (x₀ + δ) := fun t ht =>
          ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hc_in⟩
        have hf_cont : ContinuousOn (iteratedDeriv j F) (Set.Icc x₀ c) := (hcont_k j).mono hsub
        have hf_deriv : ∀ t ∈ Set.Ioo x₀ c, HasDerivAt (iteratedDeriv j F) (iteratedDeriv (j + 1) F t) t :=
          fun t ht => hderiv_k j t (hsub ⟨ht.1.le, ht.2.le⟩)
        let g : ℝ → ℝ := fun t => (t - x₀) ^ (k - j)
        let g' : ℝ → ℝ := fun t => ((k - j : ℕ) : ℝ) * (t - x₀) ^ (k - j - 1)
        have hg_cont : ContinuousOn g (Set.Icc x₀ c) :=
          ((continuous_id.sub continuous_const).pow (k - j)).continuousOn
        have hg_deriv : ∀ t ∈ Set.Ioo x₀ c, HasDerivAt g (g' t) t := fun t _ => by
          dsimp only [g, g']
          have h := ((hasDerivAt_id t).sub_const x₀).pow (k - j)
          convert h using 1
          · ext u; simp [sub_eq_add_neg, add_comm]
          · simp only [id_eq]; ring
        rcases exists_ratio_hasDerivAt_eq_ratio_slope (iteratedDeriv j F) (iteratedDeriv (j + 1) F)
            hcx₀ hf_cont hf_deriv g g' hg_cont hg_deriv with
          ⟨d, ⟨hdx₀, hdc⟩, hrat⟩
        refine ⟨d, ⟨hdx₀, le_trans hdc.le hcx⟩, ?_⟩
        have hgx₀ : g x₀ = 0 := by dsimp only [g]; rw [sub_self, zero_pow (by omega)]
        have hfx₀ : iteratedDeriv j F x₀ = 0 := hprev j (by omega)
        rw [hgx₀, hfx₀, sub_zero, sub_zero] at hrat
        -- `hrat : (c - x₀)^(k - j) * iteratedDeriv (j + 1) F d = iteratedDeriv j F c * ((k - j) * (d - x₀)^(k - j - 1))`!
        have hcx₀_pos : 0 < c - x₀ := sub_pos.mpr hcx₀
        have hdx₀_pos : 0 < d - x₀ := sub_pos.mpr hdx₀
        have habs_eq : (c - x₀) ^ (k - j) * |iteratedDeriv (j + 1) F d| =
            |iteratedDeriv j F c| * (((k - j : ℕ) : ℝ) * (d - x₀) ^ (k - (j + 1))) := by
          have h1 := congrArg abs hrat
          dsimp only [g, g'] at h1
          rw [abs_mul, abs_mul, abs_of_pos (pow_pos hcx₀_pos _),
            abs_of_pos (mul_pos (by exact_mod_cast (by omega : 0 < k - j)) (pow_pos hdx₀_pos _))] at h1
          simpa [show k - j - 1 = k - (j + 1) by omega] using h1
        have hprod_succ : ((∏ l ∈ Finset.range (j + 1), (k - l : ℕ) : ℕ) : ℝ) =
            ((∏ l ∈ Finset.range j, (k - l : ℕ) : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) := by
          rw [Finset.prod_range_succ, Nat.cast_mul]
        have hmul_le : (c - x₀) ^ (k - j) * |iteratedDeriv (j + 1) F d| ≤
            (c - x₀) ^ (k - j) * (((∏ l ∈ Finset.range (j + 1), (k - l : ℕ) : ℕ) : ℝ) * C *
              (x - x₀) ^ (m - k) * (d - x₀) ^ (k - (j + 1))) := by
          rw [habs_eq, hprod_succ]
          have hstep := mul_le_mul_of_nonneg_right hbd_c
            (mul_nonneg (Nat.cast_nonneg (k - j)) (pow_nonneg hdx₀_pos.le (k - (j + 1))))
          linarith
        exact le_of_mul_le_mul_left hmul_le (pow_pos hcx₀_pos _)
    -- Apply `hcauchy_clean k le_rfl` to a sequence `x_n = x₀ + δ / (n + 2) → x₀+`!
    by_contra hne
    set ε : ℝ := |iteratedDeriv k F x₀| / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; exact half_pos (abs_pos.mpr hne)
    have hcont_at : ContinuousAt (iteratedDeriv k F) x₀ :=
      (hcont_k k).continuousAt (hopen.mem_nhds ⟨by linarith, by linarith⟩)
    rcases Metric.continuousAt_iff.mp hcont_at ε hε_pos with ⟨η, hη_pos, hη⟩
    -- Pick `t ∈ (0, min δ η)` small enough that `k! * C * t^(m - k) < ε`!
    set K0 : ℝ := ((∏ l ∈ Finset.range k, (k - l : ℕ) : ℕ) : ℝ) * C + 1
    have hK0_pos : 0 < K0 := by positivity
    set t : ℝ := min (min (δ / 2) (η / 2)) (min (1 / 2) (ε / (2 * K0)))
    have ht_pos : 0 < t := by positivity
    have ht_lt_δ : t < δ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
    have ht_lt_η : t < η := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
    have ht_le1 : t ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have ht_le_eps : t ≤ ε / (2 * K0) := le_trans (min_le_right _ _) (min_le_right _ _)
    rcases hcauchy_clean k le_rfl (x₀ + t) ⟨by linarith, by linarith⟩ with ⟨c, ⟨hcx₀, hcx⟩, hbd⟩
    simp only [Nat.sub_self, pow_zero, mul_one, add_sub_cancel_left] at hbd
    have hdist : dist c x₀ < η := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
    have hclose := hη hdist
    rw [Real.dist_eq] at hclose
    have hpow_le_t : t ^ (m - k) ≤ t := by
      have h1 : 1 ≤ m - k := by omega
      calc t ^ (m - k) = t * t ^ (m - k - 1) := by conv_lhs => rw [show m - k = (m - k - 1) + 1 by omega, pow_succ']; ring
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht_pos.le (by linarith)) ht_pos.le
        _ = t := mul_one t
    have hbd_lt : |iteratedDeriv k F c| < ε := by
      have h1 : ((∏ l ∈ Finset.range k, (k - l : ℕ) : ℕ) : ℝ) * C * t ^ (m - k) ≤ K0 * t := by
        have hstep1 := mul_le_mul_of_nonneg_left hpow_le_t (by positivity : (0 : ℝ) ≤ ((∏ l ∈ Finset.range k, (k - l : ℕ) : ℕ) : ℝ) * C)
        have hstep2 : ((∏ l ∈ Finset.range k, (k - l : ℕ) : ℕ) : ℝ) * C * t ≤ K0 * t :=
          mul_le_mul_of_nonneg_right (by dsimp only [K0]; linarith) ht_pos.le
        exact le_trans hstep1 hstep2
      have h2 : K0 * t ≤ ε / 2 := by
        have := mul_le_mul_of_nonneg_left ht_le_eps hK0_pos.le
        rw [show K0 * (ε / (2 * K0)) = ε / 2 by field_simp [hK0_pos.ne']] at this
        exact this
      linarith
    have htri : |iteratedDeriv k F x₀| ≤ |iteratedDeriv k F c - iteratedDeriv k F x₀| + |iteratedDeriv k F c| := by
      have := abs_sub_le (iteratedDeriv k F x₀) (iteratedDeriv k F c) 0
      simp only [sub_zero] at this
      rw [abs_sub_comm] at this
      exact this
    dsimp only [ε] at hclose hbd_lt
    linarith

/-- 다항식 × 거듭제곱 함수의 도함수 보존:
    $\deg P \le d$이면 $(P(z) (1 + c z)^\beta)^{(k)} = Q(z) (1 + c z)^{\beta - k}$ ($\deg Q \le d$)! -/
private lemma iteratedDeriv_poly_mul_one_add_rpow {c : ℝ} {a b : ℝ}
    (hpos : ∀ z ∈ Set.Ioo a b, 0 < 1 + c * z) (d : ℕ) :
    ∀ (k : ℕ) (P : Polynomial ℝ) (β : ℝ), P.natDegree ≤ d →
      ∃ Q : Polynomial ℝ, Q.natDegree ≤ d ∧
        ∀ z ∈ Set.Ioo a b,
          iteratedDeriv k (fun t => P.eval t * (1 + c * t) ^ β) z =
            Q.eval z * (1 + c * z) ^ (β - (k : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro P β hP
    exact ⟨P, hP, fun z _ => by simp [iteratedDeriv_zero]⟩
  | succ k ih =>
    intro P β hP
    -- First derivative of `P(t) * (1 + c*t)^β` is `(P'(t)*(1 + c*t) + c*β*P(t)) * (1 + c*t)^(β - 1)`!
    let P1 : Polynomial ℝ := P.derivative * (1 + Polynomial.C c * Polynomial.X) + Polynomial.C (c * β) * P
    have hP1_deg : P1.natDegree ≤ d := by
      dsimp only [P1]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · by_cases hd0 : P.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.derivative_C, zero_mul]
          simp
        · have hPd : P.derivative.natDegree ≤ d - 1 := by
            have := Polynomial.natDegree_derivative_le P; omega
          have hlin : (1 + Polynomial.C c * Polynomial.X).natDegree ≤ 1 := by
            refine le_trans (Polynomial.natDegree_add_le _ _) ?_
            simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
            simpa using Polynomial.natDegree_C_mul_X_pow_le c 1
          exact le_trans Polynomial.natDegree_mul_le (by omega)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) hP
    rcases ih P1 (β - 1) hP1_deg with ⟨Q, hQ_deg, hQ_eq⟩
    refine ⟨Q, hQ_deg, fun z hz => ?_⟩
    rw [iteratedDeriv_succ']
    have hopen : IsOpen (Set.Ioo a b) := isOpen_Ioo
    have hev : deriv (fun t => P.eval t * (1 + c * t) ^ β) =ᶠ[nhds z]
        fun t => P1.eval t * (1 + c * t) ^ (β - 1) := by
      filter_upwards [hopen.mem_nhds hz] with t ht
      have ht_pos : 0 < 1 + c * t := hpos t ht
      have h1 : HasDerivAt (fun s => P.eval s) (P.derivative.eval t) t := Polynomial.hasDerivAt P t
      have h2 : HasDerivAt (fun s => (1 + c * s) ^ β) (β * c * (1 + c * t) ^ (β - 1)) t := by
        have hl : HasDerivAt (fun s => 1 + c * s) c t := by
          have hl1 : HasDerivAt (fun s => c * s) (c * 1) t := (hasDerivAt_id t).const_mul c
          simpa using hl1.const_add (1 : ℝ)
        convert hl.rpow_const (Or.inl ht_pos.ne') using 1; ring
      have hmul : HasDerivAt (fun s => P.eval s * (1 + c * s) ^ β)
          (P.derivative.eval t * (1 + c * t) ^ β + P.eval t * (β * c * (1 + c * t) ^ (β - 1))) t :=
        h1.mul h2
      rw [hmul.deriv]
      have hsplit : (1 + c * t) ^ β = (1 + c * t) * (1 + c * t) ^ (β - 1) := by
        conv_lhs => rw [show β = 1 + (β - 1) by ring, Real.rpow_add ht_pos, Real.rpow_one]
      dsimp only [P1]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C,
        Polynomial.eval_X]
      rw [hsplit]; ring
    rw [hev.iteratedDeriv_eq k, hQ_eq z hz]
    congr 2; push_cast; ring

/-- 단항 거듭제곱 $P(u) u^\beta$의 $r$계 미분의 정확한 계수 공식 ($u > 0$):
    `iteratedDeriv r (fun u => P.eval u * u^β) u = R.eval u * u^(β - r)`
    여기서 `R.natDegree ≤ P.natDegree`이고 `R.coeff m = P.coeff m * ∏_{l < r} (m + β - l)`! -/
private lemma iteratedDeriv_poly_mul_rpow_coeff (P : Polynomial ℝ) (β : ℝ) (r : ℕ) :
    let R : Polynomial ℝ := ∑ m ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff m * ∏ l ∈ Finset.range r, ((m : ℝ) + β - (l : ℝ))) * Polynomial.X ^ m
    ∀ u : ℝ, 0 < u →
      iteratedDeriv r (fun t => P.eval t * t ^ β) u = R.eval u * u ^ (β - (r : ℝ)) := by
  intro R u hu
  have hsingle : ∀ (m : ℕ) (γ : ℝ) (k : ℕ) (t : ℝ), 0 < t →
      iteratedDeriv k (fun s => s ^ m * s ^ γ) t =
        (∏ l ∈ Finset.range k, ((m : ℝ) + γ - (l : ℝ))) * t ^ m * t ^ (γ - (k : ℝ)) := by
    intro m γ k
    induction k generalizing γ with
    | zero => intro t _; simp [iteratedDeriv_zero]
    | succ k ih =>
      intro t ht
      rw [iteratedDeriv_succ']
      have hev : deriv (fun s => s ^ m * s ^ γ) =ᶠ[nhds t]
          fun s => ((m : ℝ) + γ) * (s ^ m * s ^ (γ - 1)) := by
        filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Set.Ioi (0 : ℝ) from ht)] with s hs
        have hs0 : 0 < s := Set.mem_Ioi.mp hs
        have heq_rpow : (fun w => w ^ m * w ^ γ) =ᶠ[nhds s] fun w => w ^ ((m : ℝ) + γ) := by
          filter_upwards [isOpen_Ioi.mem_nhds hs] with w hw
          have hw0 : 0 < w := Set.mem_Ioi.mp hw
          rw [← Real.rpow_natCast, ← Real.rpow_add hw0]
        rw [heq_rpow.deriv_eq, (Real.hasDerivAt_rpow_const (Or.inl hs0.ne')).deriv]
        rw [← Real.rpow_natCast s m, ← Real.rpow_add hs0, show (m : ℝ) + (γ - 1) = (m : ℝ) + γ - 1 by ring]
      rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field, ih (γ - 1) t ht,
        Finset.prod_range_succ']
      have hprod : ∏ l ∈ Finset.range k, ((m : ℝ) + γ - ((l + 1 : ℕ) : ℝ)) =
          ∏ l ∈ Finset.range k, ((m : ℝ) + (γ - 1) - (l : ℝ)) := by
        refine Finset.prod_congr rfl fun l _ => by push_cast; ring
      rw [hprod, show γ - 1 - (k : ℝ) = γ - ((k + 1 : ℕ) : ℝ) by push_cast; ring]
      ring
  have hPeval : (fun t => P.eval t * t ^ β) =
      fun t => ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * (t ^ m * t ^ β) := by
    ext t
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hPeval]
  have hsum_iter : iteratedDeriv r (fun t => ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * (t ^ m * t ^ β)) u =
      ∑ m ∈ Finset.range (P.natDegree + 1),
        P.coeff m * iteratedDeriv r (fun t => t ^ m * t ^ β) u := by
    have hsm : ∀ m ∈ Finset.range (P.natDegree + 1),
        ContDiffAt ℝ r (fun t : ℝ => P.coeff m * (t ^ m * t ^ β)) u := fun m _ =>
      (contDiffAt_const.mul ((contDiffAt_id.pow m).mul (contDiffAt_id.rpow_const_of_ne hu.ne'))).of_le le_top
    rw [iteratedDeriv_fun_sum hsm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [iteratedDeriv_const_mul_field]
  rw [hsum_iter]
  dsimp only [R]
  rw [eval_finset_sum', Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hsingle m β r u hu]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- **1873 Hermite–1932 Mahler–1968 Coates 핵심 비소멸 보조정리**:
$n \ge 2$ ($\alpha = 1/n \notin \mathbb{Z}$), $r \ge 1$일 때,
$\deg P_0, \deg P_1, \deg P_2 \le r - 1$인 세 실다항식이 $(0, 1/2]$ 위에서
$|P_0(z) + P_1(z)(1 - z)^{1/n} + P_2(z)(1 + z)^{1/n}| \le C z^{3 r}$을 만족하면
**반드시 $P_0 = 0 \land P_1 = 0 \land P_2 = 0$**! -/
private lemma no_deg_lt_vanishing_three_r {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    {P₀ P₁ P₂ : Polynomial ℝ}
    (hd0 : P₀.natDegree ≤ r - 1) (hd1 : P₁.natDegree ≤ r - 1) (hd2 : P₂.natDegree ≤ r - 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2),
      |P₀.eval z + P₁.eval z * (1 - z) ^ ((1 : ℝ) / (n : ℝ)) +
        P₂.eval z * (1 + z) ^ ((1 : ℝ) / (n : ℝ))| ≤ C * z ^ (3 * r)) :
    P₀ = 0 ∧ P₁ = 0 ∧ P₂ = 0 := by
  set αR : ℝ := (1 : ℝ) / (n : ℝ)
  have hα_notInt : ∀ k : ℤ, αR ≠ (k : ℝ) := by
    intro k hk
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : (1 : ℝ) = (k : ℝ) * (n : ℝ) := by
      dsimp only [αR] at hk; rw [div_eq_iff hn_pos.ne'] at hk; linarith
    have h1z : (1 : ℤ) = k * (n : ℤ) := by exact_mod_cast h1
    have hdvd : (n : ℤ) ∣ (1 : ℤ) := ⟨k, by linarith⟩
    have hnat : n ∣ 1 := by exact_mod_cast hdvd
    have := Nat.le_of_dvd Nat.one_pos hnat
    omega
  set F : ℝ → ℝ := fun z => P₀.eval z + P₁.eval z * (1 - z) ^ αR + P₂.eval z * (1 + z) ^ αR
  have hF_smooth : ContDiffOn ℝ ⊤ F (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
    intro z hz
    have h1 : ContDiffAt ℝ ⊤ (fun t => P₀.eval t) z := (poly_contDiff P₀).contDiffAt
    have h2 : ContDiffAt ℝ ⊤ (fun t => P₁.eval t * (1 - t) ^ αR) z :=
      (poly_contDiff P₁).contDiffAt.mul
        ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (show (1 : ℝ) - z ≠ 0 by linarith [hz.2]))
    have h3 : ContDiffAt ℝ ⊤ (fun t => P₂.eval t * (1 + t) ^ αR) z :=
      (poly_contDiff P₂).contDiffAt.mul
        ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne (show (1 : ℝ) + z ≠ 0 by linarith [hz.1]))
    exact ((h1.add h2).add h3).contDiffWithinAt
  have hF_zero : ∀ k < 3 * r, iteratedDeriv k F 0 = 0 := by
    have hsm : ContDiffOn ℝ ⊤ F (Set.Ioo ((0 : ℝ) - 1 / 2) ((0 : ℝ) + 1 / 2)) := by
      convert hF_smooth using 2 <;> ring
    exact iteratedDeriv_zero_of_bound_right (x₀ := 0) (δ := 1 / 2) (by norm_num) hC hsm
      (fun x hx => by
        have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hx.1, by linarith [hx.2]⟩
        simpa [F, αR] using hbd x hx')
  -- Step 1: Differentiate `F` `r` times! `P₀^(r) = 0`, leaving `F^(r)(z) = Q₁(z)*(1-z)^(αR-r) + Q₂(z)*(1+z)^(αR-r)`!
  have h1m_pos : ∀ z ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), 0 < 1 + (-1 : ℝ) * z := fun z hz => by linarith [hz.2]
  have h1p_pos : ∀ z ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), 0 < 1 + (1 : ℝ) * z := fun z hz => by linarith [hz.1]
  rcases iteratedDeriv_poly_mul_one_add_rpow h1m_pos (r - 1) r P₁ αR hd1 with ⟨Q₁, hQ₁_deg, hQ₁_eq⟩
  rcases iteratedDeriv_poly_mul_one_add_rpow h1p_pos (r - 1) r P₂ αR hd2 with ⟨Q₂, hQ₂_deg, hQ₂_eq⟩
  have hFr_eq : ∀ z ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      iteratedDeriv r F z = Q₁.eval z * (1 - z) ^ (αR - (r : ℝ)) + Q₂.eval z * (1 + z) ^ (αR - (r : ℝ)) := by
    intro z hz
    have hP0_r : iteratedDeriv r (fun t => P₀.eval t) z = 0 := by
      rw [iteratedDeriv_poly_eval P₀ r z]
      have hdeg : (P₀.comp (Polynomial.C z + Polynomial.X)).natDegree ≤ r - 1 := by
        refine le_trans Polynomial.natDegree_comp_le ?_
        rw [add_comm, Polynomial.natDegree_X_add_C, mul_one]; exact hd0
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    have hcd0 : ContDiffAt ℝ r (fun t => P₀.eval t) z := (poly_contDiff P₀).contDiffAt.of_le le_top
    have hcd1 : ContDiffAt ℝ r (fun t => P₁.eval t * (1 - t) ^ αR) z :=
      ((poly_contDiff P₁).contDiffAt.mul
        ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (show (1 : ℝ) - z ≠ 0 by linarith [hz.2]))).of_le le_top
    have hcd2 : ContDiffAt ℝ r (fun t => P₂.eval t * (1 + t) ^ αR) z :=
      ((poly_contDiff P₂).contDiffAt.mul
        ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne (show (1 : ℝ) + z ≠ 0 by linarith [hz.1]))).of_le le_top
    have hadd : iteratedDeriv r F z =
        iteratedDeriv r (fun t => P₀.eval t) z +
        iteratedDeriv r (fun t => P₁.eval t * (1 - t) ^ αR) z +
        iteratedDeriv r (fun t => P₂.eval t * (1 + t) ^ αR) z := by
      dsimp only [F]
      rw [iteratedDeriv_fun_add (hcd0.add hcd1) hcd2, iteratedDeriv_fun_add hcd0 hcd1]
    rw [hadd, hP0_r, zero_add]
    have h1eq : (fun t => P₁.eval t * (1 - t) ^ αR) = fun t => P₁.eval t * (1 + (-1 : ℝ) * t) ^ αR := by
      ext t; congr 2; ring
    have h2eq : (fun t => P₂.eval t * (1 + t) ^ αR) = fun t => P₂.eval t * (1 + (1 : ℝ) * t) ^ αR := by
      ext t; congr 2; ring
    rw [h1eq, h2eq, hQ₁_eq z hz, hQ₂_eq z hz]
    have h1z : 1 + (-1 : ℝ) * z = 1 - z := by ring
    have h2z : 1 + (1 : ℝ) * z = 1 + z := by ring
    rw [h1z, h2z]
  -- Step 2: `iteratedDeriv r F` vanishes to order `2*r` at `0`, so by Taylor / MVT `|iteratedDeriv r F z| ≤ C₁ * z^(2*r)` on `(0, 1/4)`!
  have hFr_zero : ∀ k < 2 * r, iteratedDeriv k (iteratedDeriv r F) 0 = 0 := by
    intro k hk
    rw [iteratedDeriv_comp_iteratedDeriv]
    exact hF_zero (k + r) (by omega)
  have hFr_bd : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 4),
      |iteratedDeriv r F z| ≤ C₁ * z ^ (2 * r) := by
    have hmvt_bd : ∀ (m : ℕ) (g : ℝ → ℝ),
        ContDiffOn ℝ ⊤ g (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) →
        (∀ j < m, iteratedDeriv j g 0 = 0) →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Set.Icc (0 : ℝ) (1 / 4), |g z| ≤ M * z ^ m := by
      intro m
      induction m with
      | zero =>
        intro g hsm _
        have hcomp : IsCompact (Set.Icc (0 : ℝ) (1 / 4)) := isCompact_Icc
        have hcont : ContinuousOn (fun z => |g z|) (Set.Icc (0 : ℝ) (1 / 4)) :=
          (hsm.continuousOn.mono fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩).abs
        rcases hcomp.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num)) hcont with ⟨z₀, hz₀, hmax⟩
        exact ⟨|g z₀|, abs_nonneg _, fun z hz => by simpa using hmax hz⟩
      | succ m ih =>
        intro g hsm hgz
        have hsm' : ContDiffOn ℝ ⊤ (deriv g) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
          hsm.deriv_of_isOpen isOpen_Ioo (by simp)
        have hgz' : ∀ j < m, iteratedDeriv j (deriv g) 0 = 0 := fun j hj => by
          rw [← iteratedDeriv_succ']; exact hgz (j + 1) (by omega)
        rcases ih (deriv g) hsm' hgz' with ⟨M, hM, hMbd⟩
        refine ⟨M, hM, fun z hz => ?_⟩
        by_cases hz0 : z = 0
        · subst hz0
          have hg0 : g 0 = 0 := by simpa [iteratedDeriv_zero] using hgz 0 (Nat.succ_pos m)
          simp [hg0]
        · have hz_pos : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm hz0)
          have hsub : Set.Icc 0 z ⊆ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := fun t ht =>
            ⟨by linarith [ht.1], by linarith [ht.2, hz.2]⟩
          have hcont_g : ContinuousOn g (Set.Icc 0 z) := hsm.continuousOn.mono hsub
          have hdiff_g : DifferentiableOn ℝ g (Set.Ioo 0 z) :=
            (hsm.differentiableOn (by simp)).mono fun t ht => hsub ⟨ht.1.le, ht.2.le⟩
          rcases exists_deriv_eq_slope g hz_pos hcont_g hdiff_g with ⟨c, ⟨hc0, hcz⟩, hslope⟩
          have hg0 : g 0 = 0 := by simpa [iteratedDeriv_zero] using hgz 0 (Nat.succ_pos m)
          rw [hg0, sub_zero, sub_zero, eq_div_iff hz_pos.ne'] at hslope
          have h1 : |g z| = |deriv g c| * z := by
            rw [← hslope, abs_mul, abs_of_pos hz_pos]
          have h2 : |deriv g c| ≤ M * c ^ m := hMbd c ⟨hc0.le, le_trans hcz.le hz.2⟩
          have h3 : c ^ m ≤ z ^ m := pow_le_pow_left₀ hc0.le hcz.le m
          rw [h1, pow_succ]
          nlinarith [mul_le_mul_of_nonneg_left h3 hM]
    have hFr_sm : ContDiffOn ℝ ⊤ (iteratedDeriv r F) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
      contDiffOn_iteratedDeriv_top isOpen_Ioo hF_smooth r
    rcases hmvt_bd (2 * r) (iteratedDeriv r F) hFr_sm hFr_zero with ⟨M, hM, hMbd⟩
    exact ⟨M, hM, fun z hz => hMbd z ⟨hz.1.le, hz.2.le⟩⟩
  rcases hFr_bd with ⟨C₁, hC₁, hFr_C₁⟩
  -- Step 3: Möbius substitution `z = (u - 1) / (u + 1)` on `u ∈ (1/2, 3/2)`!
  let mobPoly : Polynomial ℝ → Polynomial ℝ := fun Q =>
    ∑ m ∈ Finset.range r,
      Polynomial.C (Q.coeff m) * (Polynomial.X - 1) ^ m * (Polynomial.X + 1) ^ (r - 1 - m)
  have hmob_deg : ∀ Q : Polynomial ℝ, (mobPoly Q).natDegree ≤ r - 1 := by
    intro Q
    dsimp only [mobPoly]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    have hmr : m ≤ r - 1 := by have := Finset.mem_range.mp hm; omega
    have h1 : (Polynomial.C (Q.coeff m) * (Polynomial.X - 1) ^ m).natDegree ≤ m := by
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans Polynomial.natDegree_pow_le ?_
      rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C, mul_one]
    have h2 : ((Polynomial.X + 1 : Polynomial ℝ) ^ (r - 1 - m)).natDegree ≤ r - 1 - m := by
      refine le_trans Polynomial.natDegree_pow_le ?_
      rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one]
    exact le_trans Polynomial.natDegree_mul_le (by omega)
  have hmob_eval : ∀ (Q : Polynomial ℝ), Q.natDegree ≤ r - 1 → ∀ u : ℝ, u + 1 ≠ 0 →
      (mobPoly Q).eval u = (u + 1) ^ (r - 1) * Q.eval ((u - 1) / (u + 1)) := by
    intro Q hQd u hu
    dsimp only [mobPoly]
    rw [eval_finset_sum', Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hQd (by omega : r - 1 < r)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmr : m ≤ r - 1 := by have := Finset.mem_range.mp hm; omega
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have hsplit : (u + 1) ^ (r - 1) = (u + 1) ^ (r - 1 - m) * (u + 1) ^ m := by
      rw [← pow_add]; congr 1; omega
    rw [div_pow, hsplit]
    field_simp [hu]
  set Qt₁ : Polynomial ℝ := mobPoly Q₁
  set Qt₂ : Polynomial ℝ := mobPoly Q₂
  set Gt : ℝ → ℝ := fun u => Qt₁.eval u + Qt₂.eval u * u ^ (αR - (r : ℝ))
  -- For `u ∈ (1, 5/4)`: `z = (u - 1)/(u + 1) ∈ (0, 1/4)`, and `Gt(u) = (u+1)^(r-1) * (2/(u+1))^(r - αR) * F^(r)(z)`!
  have hGt_eq : ∀ u ∈ Set.Ioo (1 : ℝ) (5 / 4),
      Gt u = (u + 1) ^ (r - 1) * ((2 : ℝ) / (u + 1)) ^ ((r : ℝ) - αR) *
        iteratedDeriv r F ((u - 1) / (u + 1)) := by
    intro u hu
    have hu1_pos : 0 < u + 1 := by linarith [hu.1]
    have hu_pos : 0 < u := by linarith [hu.1]
    have hz_in : (u - 1) / (u + 1) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
      constructor
      · rw [lt_div_iff₀ hu1_pos]; linarith [hu.1]
      · rw [div_lt_iff₀ hu1_pos]; linarith [hu.2]
    rw [hFr_eq _ hz_in]
    have h1mz : 1 - (u - 1) / (u + 1) = 2 / (u + 1) := by field_simp [hu1_pos.ne']; ring
    have h1pz : 1 + (u - 1) / (u + 1) = 2 * u / (u + 1) := by field_simp [hu1_pos.ne']; ring
    rw [h1mz, h1pz]
    have h2u_pos : 0 < 2 / (u + 1) := by positivity
    have hcancel1 : (2 / (u + 1)) ^ ((r : ℝ) - αR) * (2 / (u + 1)) ^ (αR - (r : ℝ)) = 1 := by
      rw [← Real.rpow_add h2u_pos, show (r : ℝ) - αR + (αR - (r : ℝ)) = 0 by ring, Real.rpow_zero]
    have hcancel2 : (2 / (u + 1)) ^ ((r : ℝ) - αR) * (2 * u / (u + 1)) ^ (αR - (r : ℝ)) = u ^ (αR - (r : ℝ)) := by
      rw [show 2 * u / (u + 1) = (2 / (u + 1)) * u by ring,
        Real.mul_rpow h2u_pos.le hu_pos.le, ← mul_assoc, hcancel1, one_mul]
    dsimp only [Gt, Qt₁, Qt₂]
    rw [hmob_eval Q₁ hQ₁_deg u hu1_pos.ne', hmob_eval Q₂ hQ₂_deg u hu1_pos.ne']
    calc (u + 1) ^ (r - 1) * Q₁.eval ((u - 1) / (u + 1)) +
          (u + 1) ^ (r - 1) * Q₂.eval ((u - 1) / (u + 1)) * u ^ (αR - (r : ℝ))
        = (u + 1) ^ (r - 1) * (Q₁.eval ((u - 1) / (u + 1)) * 1 +
            Q₂.eval ((u - 1) / (u + 1)) * u ^ (αR - (r : ℝ))) := by ring
      _ = (u + 1) ^ (r - 1) * (Q₁.eval ((u - 1) / (u + 1)) *
            ((2 / (u + 1)) ^ ((r : ℝ) - αR) * (2 / (u + 1)) ^ (αR - (r : ℝ))) +
            Q₂.eval ((u - 1) / (u + 1)) *
            ((2 / (u + 1)) ^ ((r : ℝ) - αR) * (2 * u / (u + 1)) ^ (αR - (r : ℝ)))) := by
          rw [hcancel1, hcancel2]
      _ = (u + 1) ^ (r - 1) * (2 / (u + 1)) ^ ((r : ℝ) - αR) *
            (Q₁.eval ((u - 1) / (u + 1)) * (2 / (u + 1)) ^ (αR - (r : ℝ)) +
             Q₂.eval ((u - 1) / (u + 1)) * (2 * u / (u + 1)) ^ (αR - (r : ℝ))) := by ring
  -- Bound `|Gt u| ≤ C₂ * (u - 1)^(2*r)` on `(1, 5/4)`!
  have hGt_bd : ∀ u ∈ Set.Ioo (1 : ℝ) (5 / 4),
      |Gt u| ≤ (3 ^ (r - 1) * C₁) * (u - 1) ^ (2 * r) := by
    intro u hu
    rw [hGt_eq u hu, abs_mul, abs_mul]
    have hu1_pos : 0 < u + 1 := by linarith [hu.1]
    have h2u_le1 : 2 / (u + 1) ≤ 1 := by rw [div_le_one hu1_pos]; linarith [hu.1]
    have hpow_le1 : (2 / (u + 1)) ^ ((r : ℝ) - αR) ≤ 1 :=
      Real.rpow_le_one (by positivity) h2u_le1 (by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have : αR < 1 := by dsimp only [αR]; rw [div_lt_one (by exact_mod_cast (by omega : 0 < n))]; exact_mod_cast (by omega : 1 < n)
        linarith)
    have hz_in : (u - 1) / (u + 1) ∈ Set.Ioo (0 : ℝ) (1 / 4) := by
      constructor
      · exact div_pos (by linarith [hu.1]) hu1_pos
      · rw [div_lt_iff₀ hu1_pos]; linarith [hu.2]
    have hFr_u := hFr_C₁ _ hz_in
    have hz_le : (u - 1) / (u + 1) ≤ u - 1 := div_le_self (by linarith [hu.1]) (by linarith [hu.1])
    have hz_pow : ((u - 1) / (u + 1)) ^ (2 * r) ≤ (u - 1) ^ (2 * r) :=
      pow_le_pow_left₀ (div_nonneg (by linarith [hu.1]) hu1_pos.le) hz_le (2 * r)
    have hu1_le3 : (u + 1) ^ (r - 1) ≤ (3 : ℝ) ^ (r - 1) :=
      pow_le_pow_left₀ hu1_pos.le (by linarith [hu.2]) (r - 1)
    rw [abs_of_pos (pow_pos hu1_pos _), abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    have hstep1 : |iteratedDeriv r F ((u - 1) / (u + 1))| ≤ C₁ * (u - 1) ^ (2 * r) :=
      le_trans hFr_u (mul_le_mul_of_nonneg_left hz_pow hC₁)
    have hstep2 : (u + 1) ^ (r - 1) * (2 / (u + 1)) ^ ((r : ℝ) - αR) ≤ (3 : ℝ) ^ (r - 1) := by
      calc (u + 1) ^ (r - 1) * (2 / (u + 1)) ^ ((r : ℝ) - αR)
          ≤ (u + 1) ^ (r - 1) * 1 := mul_le_mul_of_nonneg_left hpow_le1 (pow_nonneg hu1_pos.le _)
        _ ≤ (3 : ℝ) ^ (r - 1) := by linarith
    calc (u + 1) ^ (r - 1) * (2 / (u + 1)) ^ ((r : ℝ) - αR) * |iteratedDeriv r F ((u - 1) / (u + 1))|
        ≤ (3 : ℝ) ^ (r - 1) * (C₁ * (u - 1) ^ (2 * r)) :=
          mul_le_mul hstep2 hstep1 (abs_nonneg _) (by positivity)
      _ = (3 ^ (r - 1) * C₁) * (u - 1) ^ (2 * r) := by ring
  -- Apply `iteratedDeriv_zero_of_bound_right` to `Gt` at `u = 1` (`δ = 1/4`)!
  have hGt_smooth : ContDiffOn ℝ ⊤ Gt (Set.Ioo ((1 : ℝ) - 1 / 4) ((1 : ℝ) + 1 / 4)) := by
    intro u hu
    have h1 : ContDiffAt ℝ ⊤ (fun t => Qt₁.eval t) u := (poly_contDiff Qt₁).contDiffAt
    have h2 : ContDiffAt ℝ ⊤ (fun t => Qt₂.eval t * t ^ (αR - (r : ℝ))) u :=
      (poly_contDiff Qt₂).contDiffAt.mul (contDiffAt_id.rpow_const_of_ne (show u ≠ 0 by linarith [hu.1]))
    exact (h1.add h2).contDiffWithinAt
  have hGt_zero : ∀ k < 2 * r, iteratedDeriv k Gt 1 = 0 :=
    iteratedDeriv_zero_of_bound_right (x₀ := 1) (δ := 1 / 4) (by norm_num) (by positivity) hGt_smooth
      (fun u hu => hGt_bd u ⟨hu.1, by linarith [hu.2]⟩)
  -- Step 4: Differentiate `Gt` `r` times! `Qt₁^(r) = 0`, leaving `Gt^(r)(u) = Rt₂(u) * u^(αR - 2r)` with `deg Rt₂ ≤ r - 1`!
  let Rt₂ : Polynomial ℝ := ∑ m ∈ Finset.range (Qt₂.natDegree + 1),
    Polynomial.C (Qt₂.coeff m * ∏ l ∈ Finset.range r, ((m : ℝ) + (αR - (r : ℝ)) - (l : ℝ))) * Polynomial.X ^ m
  have hRt₂_deg : Rt₂.natDegree ≤ r - 1 := by
    dsimp only [Rt₂]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    have hm_le : m ≤ Qt₂.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (le_trans hm_le (hmob_deg Q₂))
  have hGtr_eq : ∀ u : ℝ, 0 < u → iteratedDeriv r Gt u = Rt₂.eval u * u ^ (αR - (r : ℝ) - (r : ℝ)) := by
    intro u hu
    have hcd1 : ContDiffAt ℝ r (fun t => Qt₁.eval t) u := (poly_contDiff Qt₁).contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℝ r (fun t => Qt₂.eval t * t ^ (αR - (r : ℝ))) u :=
      ((poly_contDiff Qt₂).contDiffAt.mul (contDiffAt_id.rpow_const_of_ne hu.ne')).of_le le_top
    have hQ1_r : iteratedDeriv r (fun t => Qt₁.eval t) u = 0 := by
      rw [iteratedDeriv_poly_eval Qt₁ r u]
      have hdeg : (Qt₁.comp (Polynomial.C u + Polynomial.X)).natDegree ≤ r - 1 := by
        refine le_trans Polynomial.natDegree_comp_le ?_
        rw [add_comm, Polynomial.natDegree_X_add_C, mul_one]; exact hmob_deg Q₁
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    dsimp only [Gt]
    rw [iteratedDeriv_fun_add hcd1 hcd2, hQ1_r, zero_add]
    exact iteratedDeriv_poly_mul_rpow_coeff Qt₂ (αR - (r : ℝ)) r u hu
  -- Since `iteratedDeriv k (iteratedDeriv r Gt) 1 = 0` for all `k < r`, deduce `iteratedDeriv k Rt₂ 1 = 0` for all `k < r`!
  have hRt₂_deriv0 : ∀ k < r, iteratedDeriv k (fun t => Rt₂.eval t) 1 = 0 := by
    intro k hk
    have hev : (fun t => Rt₂.eval t) =ᶠ[nhds (1 : ℝ)]
        fun t => iteratedDeriv r Gt t * t ^ ((r : ℝ) + (r : ℝ) - αR) := by
      filter_upwards [isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)] with t ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      rw [hGtr_eq t ht0, mul_assoc, ← Real.rpow_add ht0,
        show αR - (r : ℝ) - (r : ℝ) + ((r : ℝ) + (r : ℝ) - αR) = 0 by ring, Real.rpow_zero, mul_one]
    rw [hev.iteratedDeriv_eq k]
    have hsm1 : ContDiffAt ℝ k (iteratedDeriv r Gt) 1 := by
      have htop := contDiffOn_iteratedDeriv_top isOpen_Ioo hGt_smooth r
      exact ((htop 1 ⟨by norm_num, by norm_num⟩).contDiffAt (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)).of_le le_top
    have hsm2 : ContDiffAt ℝ k (fun t : ℝ => t ^ ((r : ℝ) + (r : ℝ) - αR)) 1 :=
      (contDiffAt_id.rpow_const_of_ne (by norm_num)).of_le le_top
    rw [iteratedDeriv_fun_mul hsm1 hsm2]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hzj : iteratedDeriv j (iteratedDeriv r Gt) 1 = 0 := by
      rw [iteratedDeriv_comp_iteratedDeriv]
      exact hGt_zero (j + r) (by omega)
    rw [hzj, mul_zero, zero_mul]
  -- Therefore `(Rt₂.comp (C 1 + X)).coeff k = 0` for ALL `k < r`, hence `Rt₂ = 0` (since `deg Rt₂ ≤ r - 1`)!
  have hRt₂_zero : Rt₂ = 0 := by
    have hcomp0 : Rt₂.comp (Polynomial.C (1 : ℝ) + Polynomial.X) = 0 := by
      ext k
      by_cases hkr : k < r
      · have h1 := hRt₂_deriv0 k hkr
        rw [iteratedDeriv_poly_eval Rt₂ k 1] at h1
        have hfac_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        exact (mul_eq_zero.mp h1).resolve_left hfac_ne
      · have hdeg : (Rt₂.comp (Polynomial.C (1 : ℝ) + Polynomial.X)).natDegree ≤ r - 1 := by
          refine le_trans Polynomial.natDegree_comp_le ?_
          rw [add_comm, Polynomial.natDegree_X_add_C, mul_one]; exact hRt₂_deg
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hinv : (Polynomial.C (1 : ℝ) + Polynomial.X).comp (Polynomial.X - Polynomial.C (1 : ℝ)) = Polynomial.X := by
      simp [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
    have h := congrArg (fun p => p.comp (Polynomial.X - Polynomial.C (1 : ℝ))) hcomp0
    simpa [Polynomial.comp_assoc, hinv, Polynomial.comp_X] using h
  -- Step 5: `Rt₂ = 0` + `αR ∉ ℤ` ⇒ `Qt₂ = 0` ⇒ `Qt₁ = 0` ⇒ `Q₂ = 0, Q₁ = 0` ⇒ `P₁ = 0, P₂ = 0, P₀ = 0`!
  have hQt₂_zero : Qt₂ = 0 := by
    ext m
    by_cases hmd : m ≤ Qt₂.natDegree
    · have hc0 : Rt₂.coeff m = 0 := by rw [hRt₂_zero]; simp
      dsimp only [Rt₂] at hc0
      rw [coeff_finset_sum', Finset.sum_eq_single m] at hc0
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one] at hc0
        have hprod_ne : (∏ l ∈ Finset.range r, ((m : ℝ) + (αR - (r : ℝ)) - (l : ℝ))) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro l _ heq
          have : αR = (((r + l : ℕ) : ℤ) - (m : ℤ) : ℤ) := by push_cast; linarith
          exact hα_notInt (((r + l : ℕ) : ℤ) - (m : ℤ)) this
        exact (mul_eq_zero.mp hc0).resolve_right hprod_ne
      · intro j _ hjm; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hjm, ite_false, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hQ₂_zero : Q₂ = 0 := by
    by_contra hne
    have hinf : ∀ u ∈ Set.Ioo (1 : ℝ) 2, Q₂.eval ((u - 1) / (u + 1)) = 0 := by
      intro u hu
      have h0 : Qt₂.eval u = 0 := by rw [hQt₂_zero]; simp
      dsimp only [Qt₂] at h0
      rw [hmob_eval Q₂ hQ₂_deg u (by linarith [hu.1])] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by linarith [hu.1]))
    have hroots : Set.Ioo (0 : ℝ) (1 / 3) ⊆ (Q₂.roots.toFinset : Set ℝ) := by
      intro z hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      set u : ℝ := (1 + z) / (1 - z)
      have hu_in : u ∈ Set.Ioo (1 : ℝ) 2 := by
        dsimp only [u]
        constructor
        · rw [lt_div_iff₀ (by linarith [hz.2])]; linarith [hz.1]
        · rw [div_lt_iff₀ (by linarith [hz.2])]; linarith [hz.2]
      have hz_eq : (u - 1) / (u + 1) = z := by
        dsimp only [u]; field_simp [show (1 : ℝ) - z ≠ 0 by linarith [hz.2]]; ring
      rw [← hz_eq]
      exact hinf u hu_in
    exact (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1 / 3)) ((Finset.finite_toSet _).subset hroots)
  have hQt₁_zero : Qt₁ = 0 := by
    have hGt_is_Q1 : Gt = fun u => Qt₁.eval u := by ext u; simp [Gt, hQt₂_zero]
    have hcomp0 : Qt₁.comp (Polynomial.C (1 : ℝ) + Polynomial.X) = 0 := by
      ext k
      by_cases hkr : k < r
      · have h1 := hGt_zero k (by omega)
        rw [hGt_is_Q1, iteratedDeriv_poly_eval Qt₁ k 1] at h1
        exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast Nat.factorial_ne_zero k)
      · have hdeg : (Qt₁.comp (Polynomial.C (1 : ℝ) + Polynomial.X)).natDegree ≤ r - 1 := by
          refine le_trans Polynomial.natDegree_comp_le ?_
          rw [add_comm, Polynomial.natDegree_X_add_C, mul_one]; exact hmob_deg Q₁
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hinv : (Polynomial.C (1 : ℝ) + Polynomial.X).comp (Polynomial.X - Polynomial.C (1 : ℝ)) = Polynomial.X := by
      simp [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
    have h := congrArg (fun p => p.comp (Polynomial.X - Polynomial.C (1 : ℝ))) hcomp0
    simpa [Polynomial.comp_assoc, hinv, Polynomial.comp_X] using h
  have hQ₁_zero : Q₁ = 0 := by
    by_contra hne
    have hinf : ∀ u ∈ Set.Ioo (1 : ℝ) 2, Q₁.eval ((u - 1) / (u + 1)) = 0 := by
      intro u hu
      have h0 : Qt₁.eval u = 0 := by rw [hQt₁_zero]; simp
      dsimp only [Qt₁] at h0
      rw [hmob_eval Q₁ hQ₁_deg u (by linarith [hu.1])] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by linarith [hu.1]))
    have hroots : Set.Ioo (0 : ℝ) (1 / 3) ⊆ (Q₁.roots.toFinset : Set ℝ) := by
      intro z hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      set u : ℝ := (1 + z) / (1 - z)
      have hu_in : u ∈ Set.Ioo (1 : ℝ) 2 := by
        dsimp only [u]; constructor
        · rw [lt_div_iff₀ (by linarith [hz.2])]; linarith [hz.1]
        · rw [div_lt_iff₀ (by linarith [hz.2])]; linarith [hz.2]
      have hz_eq : (u - 1) / (u + 1) = z := by
        dsimp only [u]; field_simp [show (1 : ℝ) - z ≠ 0 by linarith [hz.2]]; ring
      rw [← hz_eq]; exact hinf u hu_in
    exact (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1 / 3)) ((Finset.finite_toSet _).subset hroots)
  -- Finally, `Q₁ = 0 ⇒ P₁ = 0` and `Q₂ = 0 ⇒ P₂ = 0`, and then `F = P₀` vanishes to order `3r` ⇒ `P₀ = 0`!
  have hP₁_zero : P₁ = 0 := by
    -- Substitute `v = 1 - z` (`v ∈ (1/2, 3/2)`): `P₁(1 - v) * v^αR` has `r`-th derivative `(-1)^r * Q₁(1 - v) * v^(αR - r) = 0`!
    set P₁v : Polynomial ℝ := P₁.comp (1 - Polynomial.X)
    have h1v_eq : ∀ v ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2),
        iteratedDeriv r (fun s => P₁v.eval s * s ^ αR) v = 0 := by
      intro v hv
      have hcomp_deriv : ∀ (k : ℕ) (g : ℝ → ℝ) (t : ℝ),
          iteratedDeriv k (fun s => g (1 - s)) t = (-1 : ℝ) ^ k * iteratedDeriv k g (1 - t) := by
        intro k
        induction k with
        | zero => intro g t; simp [iteratedDeriv_zero]
        | succ k ih =>
          intro g t
          rw [iteratedDeriv_succ']
          have hd : deriv (fun s => g (1 - s)) = fun s => -(deriv g (1 - s)) := by
            ext s
            have h1 : (fun w => g (1 - w)) = fun w => (fun u => g (u + 1)) ((-1 : ℝ) * w) := by
              ext w; congr 1; ring
            rw [h1, deriv_comp_mul_left (-1) (fun u => g (u + 1)) s, deriv_comp_add_const g 1 ((-1 : ℝ) * s)]
            simp only [neg_mul, one_mul, neg_inj]
            congr 1; ring
          rw [hd, iteratedDeriv_fun_neg, ih (deriv g) t, iteratedDeriv_succ', pow_succ]
          ring
      have hfun_eq : (fun s => P₁v.eval s * s ^ αR) =
          fun s => (fun w => P₁.eval w * (1 + (-1 : ℝ) * w) ^ αR) (1 - s) := by
        ext s; dsimp only [P₁v]; simp [Polynomial.eval_comp]
      rw [hfun_eq, hcomp_deriv r (fun w => P₁.eval w * (1 + (-1 : ℝ) * w) ^ αR) v,
        hQ₁_eq (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩, hQ₁_zero]
      simp
    let R₁ : Polynomial ℝ := ∑ m ∈ Finset.range (P₁v.natDegree + 1),
      Polynomial.C (P₁v.coeff m * ∏ l ∈ Finset.range r, ((m : ℝ) + αR - (l : ℝ))) * Polynomial.X ^ m
    have hR₁_zero : R₁ = 0 := by
      by_contra hne
      have hroots : Set.Ioo (1 / 2 : ℝ) (3 / 2) ⊆ (R₁.roots.toFinset : Set ℝ) := by
        intro v hv
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
        have h0 := h1v_eq v hv
        rw [iteratedDeriv_poly_mul_rpow_coeff P₁v αR r v (by linarith [hv.1])] at h0
        exact (mul_eq_zero.mp h0).resolve_right (Real.rpow_pos_of_pos (by linarith [hv.1]) _).ne'
      exact (Set.Ioo_infinite (by norm_num : (1 / 2 : ℝ) < 3 / 2)) ((Finset.finite_toSet _).subset hroots)
    have hP₁v_zero : P₁v = 0 := by
      ext m
      by_cases hmd : m ≤ P₁v.natDegree
      · have hc0 : R₁.coeff m = 0 := by rw [hR₁_zero]; simp
        dsimp only [R₁] at hc0
        rw [coeff_finset_sum', Finset.sum_eq_single m] at hc0
        · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one] at hc0
          have hprod_ne : (∏ l ∈ Finset.range r, ((m : ℝ) + αR - (l : ℝ))) ≠ 0 := by
            rw [Finset.prod_ne_zero_iff]
            intro l _ heq
            have : αR = ((l : ℤ) - (m : ℤ) : ℤ) := by push_cast; linarith
            exact hα_notInt ((l : ℤ) - (m : ℤ)) this
          exact (mul_eq_zero.mp hc0).resolve_right hprod_ne
        · intro j _ hjm; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hjm, ite_false, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hinv : (1 - Polynomial.X : Polynomial ℝ).comp (1 - Polynomial.X) = Polynomial.X := by
      simp [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
    have h := congrArg (fun p => p.comp (1 - Polynomial.X)) hP₁v_zero
    simpa [P₁v, Polynomial.comp_assoc, hinv, Polynomial.comp_X] using h
  have hP₂_zero : P₂ = 0 := by
    set P₂w : Polynomial ℝ := P₂.comp (Polynomial.X - 1)
    have h2w_eq : ∀ w ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2),
        iteratedDeriv r (fun s => P₂w.eval s * s ^ αR) w = 0 := by
      intro w hw
      have hcomp_deriv : ∀ (k : ℕ) (g : ℝ → ℝ) (t : ℝ),
          iteratedDeriv k (fun s => g (s - 1)) t = iteratedDeriv k g (t - 1) := by
        intro k
        induction k with
        | zero => intro g t; simp [iteratedDeriv_zero]
        | succ k ih =>
          intro g t
          rw [iteratedDeriv_succ']
          have hd : deriv (fun s => g (s - 1)) = fun s => deriv g (s - 1) := by
            ext s; exact deriv_comp_sub_const g 1 s
          rw [hd, ih (deriv g) t, iteratedDeriv_succ']
      have hfun_eq : (fun s => P₂w.eval s * s ^ αR) =
          fun s => (fun z => P₂.eval z * (1 + (1 : ℝ) * z) ^ αR) (s - 1) := by
        ext s; dsimp only [P₂w]; simp [Polynomial.eval_comp]
      rw [hfun_eq, hcomp_deriv r (fun z => P₂.eval z * (1 + (1 : ℝ) * z) ^ αR) w,
        hQ₂_eq (w - 1) ⟨by linarith [hw.1], by linarith [hw.2]⟩, hQ₂_zero]
      simp
    let R₂ : Polynomial ℝ := ∑ m ∈ Finset.range (P₂w.natDegree + 1),
      Polynomial.C (P₂w.coeff m * ∏ l ∈ Finset.range r, ((m : ℝ) + αR - (l : ℝ))) * Polynomial.X ^ m
    have hR₂_zero : R₂ = 0 := by
      by_contra hne
      have hroots : Set.Ioo (1 / 2 : ℝ) (3 / 2) ⊆ (R₂.roots.toFinset : Set ℝ) := by
        intro w hw
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
        have h0 := h2w_eq w hw
        rw [iteratedDeriv_poly_mul_rpow_coeff P₂w αR r w (by linarith [hw.1])] at h0
        exact (mul_eq_zero.mp h0).resolve_right (Real.rpow_pos_of_pos (by linarith [hw.1]) _).ne'
      exact (Set.Ioo_infinite (by norm_num : (1 / 2 : ℝ) < 3 / 2)) ((Finset.finite_toSet _).subset hroots)
    have hP₂w_zero : P₂w = 0 := by
      ext m
      by_cases hmd : m ≤ P₂w.natDegree
      · have hc0 : R₂.coeff m = 0 := by rw [hR₂_zero]; simp
        dsimp only [R₂] at hc0
        rw [coeff_finset_sum', Finset.sum_eq_single m] at hc0
        · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one] at hc0
          have hprod_ne : (∏ l ∈ Finset.range r, ((m : ℝ) + αR - (l : ℝ))) ≠ 0 := by
            rw [Finset.prod_ne_zero_iff]
            intro l _ heq
            have : αR = ((l : ℤ) - (m : ℤ) : ℤ) := by push_cast; linarith
            exact hα_notInt ((l : ℤ) - (m : ℤ)) this
          exact (mul_eq_zero.mp hc0).resolve_right hprod_ne
        · intro j _ hjm; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hjm, ite_false, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hinv : (Polynomial.X - 1 : Polynomial ℝ).comp (Polynomial.X + 1) = Polynomial.X := by
      simp [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
    have h := congrArg (fun p => p.comp (Polynomial.X + 1)) hP₂w_zero
    simpa [P₂w, Polynomial.comp_assoc, hinv, Polynomial.comp_X] using h
  have hP₀_zero : P₀ = 0 := by
    have hF_is_P0 : F = fun z => P₀.eval z := by ext z; simp [F, hP₁_zero, hP₂_zero]
    ext k
    by_cases hkr : k < r
    · have h1 := hF_zero k (by omega)
      rw [hF_is_P0, iteratedDeriv_poly_eval P₀ k 0] at h1
      simp only [map_zero, zero_add, Polynomial.comp_X] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast Nat.factorial_ne_zero k)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact ⟨hP₀_zero, hP₁_zero, hP₂_zero⟩

/-- $3 \times 3$ 명시적 행렬식 정의 (다항식 환 및 실수 위에서). -/
def det3 {R : Type*} [CommRing R] (M : Fin 3 → Fin 3 → R) : R :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

/-- **정리 106.2 (`rickert_simultaneous_pade_determinant_nonzero` — 1873 Hermite–1932 Mahler–1968 Coates $3 \times 3$ 행렬식 비소멸)**:
모든 $n \ge 2$, $r \ge 1$에 대해:
1. $3 \times 3$ 다항식 행렬식 $\Delta_r(X) := \det\bigl(p_{i, j}(1/n, r; X)\bigr) \in \mathbb{Q}[X]$는
   정확한 단항식 $c_r \cdot X^{3 r}$ ($c_r \ne 0$)이다!
2. 따라서 모든 $z \in \mathbb{R} \setminus \{0\}$에서 $\det\bigl(p_{i, j}(1/n, r; z)\bigr) \ne 0$이며,
   임의의 $(q, p_1, p_2) \in \mathbb{Z}^3 \setminus \{(0, 0, 0)\}$에 대해
   $q \cdot p_{i, 0}(z) + p_1 \cdot p_{i, 1}(z) + p_2 \cdot p_{i, 2}(z) \ne 0$인 $i \in \mathrm{Fin}\;3$이 반드시 존재한다! -/
theorem rickert_simultaneous_pade_determinant_nonzero {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    let α : ℚ := (1 : ℚ) / (n : ℚ)
    let Dpoly : Polynomial ℚ := det3 (fun i j => rickertPoly α r i j)
    (Dpoly.coeff (3 * r) ≠ 0 ∧ Dpoly = Polynomial.C (Dpoly.coeff (3 * r)) * Polynomial.X ^ (3 * r)) ∧
    (∀ (z : ℚ), z ≠ 0 → ∀ (q p₁ p₂ : ℤ), (q ≠ 0 ∨ p₁ ≠ 0 ∨ p₂ ≠ 0) →
      ∃ i : Fin 3,
        (q : ℚ) * Polynomial.eval z (rickertPoly α r i 0) +
        (p₁ : ℚ) * Polynomial.eval z (rickertPoly α r i 1) +
        (p₂ : ℚ) * Polynomial.eval z (rickertPoly α r i 2) ≠ 0) := by
  intro α Dpoly
  have hα0 : (0 : ℚ) < α := by dsimp only [α]; positivity
  have hα1 : α < (1 : ℚ) := by
    dsimp only [α]; rw [div_lt_one (by exact_mod_cast (by omega : 0 < n))]; exact_mod_cast (by omega : 1 < n)
  -- Step 1: `Dpoly.natDegree ≤ 3 * r`!
  have hD_deg : Dpoly.natDegree ≤ 3 * r := by
    have hprod3 : ∀ (a b c : Polynomial ℚ), a.natDegree ≤ r → b.natDegree ≤ r → c.natDegree ≤ r →
        (a * b * c).natDegree ≤ 3 * r := fun a b c ha hb hc =>
      le_trans Polynomial.natDegree_mul_le (by
        have := le_trans Polynomial.natDegree_mul_le (add_le_add ha hb); omega)
    have hterm : ∀ (a b c d e : Polynomial ℚ), a.natDegree ≤ r → b.natDegree ≤ r →
        c.natDegree ≤ r → d.natDegree ≤ r → e.natDegree ≤ r →
        (a * (b * c - d * e)).natDegree ≤ 3 * r := fun a b c d e ha hb hc hd he => by
      refine le_trans Polynomial.natDegree_mul_le ?_
      have hsub : (b * c - d * e).natDegree ≤ 2 * r :=
        le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le (le_trans Polynomial.natDegree_mul_le (by omega))
                  (le_trans Polynomial.natDegree_mul_le (by omega)))
      omega
    dsimp only [Dpoly, det3]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · exact hterm _ _ _ _ _ (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _)
          (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _)
      · exact hterm _ _ _ _ _ (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _)
          (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _)
    · exact hterm _ _ _ _ _ (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _)
        (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _)
  -- Step 2: `|(Dpoly.map (Rat.castHom ℝ)).eval z| ≤ C * z^(3 * r)` on `(0, 1/2)` by column operation + Theorem 106.1!
  have hD_vanish : ∀ k < 3 * r, Dpoly.coeff k = 0 := by
    set DR : Polynomial ℝ := Dpoly.map (Rat.castHom ℝ)
    have hDR_bd : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2),
        |DR.eval z| ≤ (24 * ((4 : ℝ) / 27) ^ r * 4 ^ r * ((27 : ℝ) / 2) ^ (2 * r)) * z ^ (3 * r) := by
      intro z hz
      set P : Fin 3 → Fin 3 → ℝ := fun i j => ((rickertPoly α r i j).map (Rat.castHom ℝ)).eval z
      set I : Fin 3 → ℝ := fun i =>
        P i 0 + P i 1 * (1 - z) ^ (α : ℝ) + P i 2 * (1 + z) ^ (α : ℝ)
      have hDR_det : DR.eval z = det3 P := by
        dsimp only [DR, Dpoly, det3, P]
        simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul]
      -- Column operation: replacing col 0 by `col 0 + (1-z)^α * col 1 + (1+z)^α * col 2` leaves `det3` invariant!
      have hcol_op : det3 P =
          I 0 * (P 1 1 * P 2 2 - P 1 2 * P 2 1) -
          I 1 * (P 0 1 * P 2 2 - P 0 2 * P 2 1) +
          I 2 * (P 0 1 * P 1 2 - P 0 2 * P 1 1) := by
        dsimp only [det3, I]; ring
      rw [hDR_det, hcol_op]
      have hz0 : 0 < z := hz.1
      have hI_bd : ∀ i : Fin 3, |I i| ≤ ((4 : ℝ) / 27) ^ r * 4 ^ r * z ^ (3 * r) := by
        intro i
        have hrem := (hermite_genocchi_real_rolle_and_rickert_remainder hα0 hα1 hr hz0 (by linarith [hz.2]) i).2
        have hI_eq : I i = ∑ j : Fin 3, P i j * (1 + (rickertPole j : ℝ) * z) ^ (α : ℝ) := by
          rw [Fin.sum_univ_three]
          dsimp only [I, rickertPole]
          simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul, add_zero, Real.one_rpow,
            mul_one, neg_mul, one_mul, ← sub_eq_add_neg]
        rw [hI_eq]
        refine le_trans hrem ?_
        have h1mz : (1 / 2 : ℝ) ≤ 1 - z := by linarith [hz.2]
        have hpow : (1 / 4 : ℝ) ^ r ≤ (1 - z) ^ (2 * r) := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (by norm_num) (by nlinarith) r
        have hdiv : z ^ (3 * r) / (1 - z) ^ (2 * r) ≤ 4 ^ r * z ^ (3 * r) := by
          rw [div_le_iff₀ (pow_pos (by linarith [hz.2]) _)]
          have : (4 : ℝ) ^ r * (1 / 4 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
          calc z ^ (3 * r) = ((4 : ℝ) ^ r * z ^ (3 * r)) * (1 / 4 : ℝ) ^ r := by
                rw [mul_right_comm, this, one_mul]
            _ ≤ ((4 : ℝ) ^ r * z ^ (3 * r)) * (1 - z) ^ (2 * r) :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ ((4 : ℝ) / 27) ^ r)
        linarith
      have hP_bd : ∀ i j : Fin 3, |P i j| ≤ 2 * ((27 : ℝ) / 2) ^ r := fun i j =>
        abs_rickertPoly_eval_le hα0 hα1 hr i j hz0.le hz.2.le
      have hminor_bd : ∀ a b c d : Fin 3, |P a b * P c d - P a d * P c b| ≤ 8 * ((27 : ℝ) / 2) ^ (2 * r) := by
        intro a b c d
        have hpow2 : ((27 : ℝ) / 2) ^ (2 * r) = ((27 : ℝ) / 2) ^ r * ((27 : ℝ) / 2) ^ r := by
          rw [two_mul, pow_add]
        have h1 : |P a b * P c d| ≤ 4 * ((27 : ℝ) / 2) ^ (2 * r) := by
          rw [abs_mul]
          have hm := mul_le_mul (hP_bd a b) (hP_bd c d) (abs_nonneg _) (by positivity)
          rw [hpow2]; linarith
        have h2 : |P a d * P c b| ≤ 4 * ((27 : ℝ) / 2) ^ (2 * r) := by
          rw [abs_mul]
          have hm := mul_le_mul (hP_bd a d) (hP_bd c b) (abs_nonneg _) (by positivity)
          rw [hpow2]; linarith
        linarith [abs_sub (P a b * P c d) (P a d * P c b)]
      have ht0 := mul_le_mul (hI_bd 0) (hminor_bd 1 1 2 2) (abs_nonneg _) (by positivity)
      have ht1 := mul_le_mul (hI_bd 1) (hminor_bd 0 1 2 2) (abs_nonneg _) (by positivity)
      have ht2 := mul_le_mul (hI_bd 2) (hminor_bd 0 1 1 2) (abs_nonneg _) (by positivity)
      rw [← abs_mul] at ht0 ht1 ht2
      have htri1 := abs_add_le (I 0 * (P 1 1 * P 2 2 - P 1 2 * P 2 1) - I 1 * (P 0 1 * P 2 2 - P 0 2 * P 2 1))
        (I 2 * (P 0 1 * P 1 2 - P 0 2 * P 1 1))
      have htri2 := abs_sub (I 0 * (P 1 1 * P 2 2 - P 1 2 * P 2 1)) (I 1 * (P 0 1 * P 2 2 - P 0 2 * P 2 1))
      linarith
    intro k hk
    have hC_nn : (0 : ℝ) ≤ 24 * ((4 : ℝ) / 27) ^ r * 4 ^ r * ((27 : ℝ) / 2) ^ (2 * r) := by positivity
    have h0 := iteratedDeriv_zero_of_bound_right (F := fun z => DR.eval z) (x₀ := 0) (δ := 1 / 2)
      (by norm_num) hC_nn (poly_contDiff DR).contDiffOn
      (fun x hx => by
        have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hx.1, by linarith [hx.2]⟩
        simpa using hDR_bd x hx') k hk
    rw [iteratedDeriv_poly_eval DR k 0] at h0
    simp only [map_zero, zero_add, Polynomial.comp_X] at h0
    have hcoeff0 : DR.coeff k = 0 := (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast Nat.factorial_ne_zero k)
    dsimp only [DR] at hcoeff0
    rw [Polynomial.coeff_map, eq_ratCast] at hcoeff0
    exact_mod_cast hcoeff0
  have hD_monomial : Dpoly = Polynomial.C (Dpoly.coeff (3 * r)) * Polynomial.X ^ (3 * r) := by
    ext k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hkeq : k = 3 * r
    · subst hkeq; simp
    · rw [if_neg hkeq, mul_zero]
      by_cases hlt : k < 3 * r
      · exact hD_vanish k hlt
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  -- Step 3: Prove `Dpoly.coeff (3 * r) ≠ 0` by contradiction using `no_deg_lt_vanishing_three_r`!
  -- Notice `Dpoly.coeff (3 * r) = det3 (fun i j => (rickertPoly α r i j).coeff r)`!
  have hD_lead_eq : Dpoly.coeff (3 * r) = det3 (fun i j => (rickertPoly α r i j).coeff r) := by
    have hmul3 : ∀ (a b c : Polynomial ℚ), a.natDegree ≤ r → b.natDegree ≤ r → c.natDegree ≤ r →
        (a * (b * c)).coeff (3 * r) = a.coeff r * (b.coeff r * c.coeff r) := by
      intro a b c ha hb hc
      have hbc : (b * c).natDegree ≤ 2 * r := le_trans Polynomial.natDegree_mul_le (by omega)
      have hbc_c : (b * c).coeff (2 * r) = b.coeff r * c.coeff r := by
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (r, r)]
        · intro ab hab hne
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          have hne1 : ab.1 ≠ r := fun h => hne (Prod.ext h (by omega))
          by_cases h1 : r < ab.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : c.natDegree < ab.2), mul_zero]
        · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (two_mul r).symm) hnot
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (r, 2 * r)]
      · rw [hbc_c]
      · intro ab hab hne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        have hne1 : ab.1 ≠ r := fun h => hne (Prod.ext h (by omega))
        by_cases h1 : r < ab.1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (b * c).natDegree < ab.2), mul_zero]
      · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega : r + 2 * r = 3 * r)) hnot
    dsimp only [Dpoly, det3]
    simp only [mul_sub, Polynomial.coeff_add, Polynomial.coeff_sub]
    rw [hmul3 _ _ _ (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _),
      hmul3 _ _ _ (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _),
      hmul3 _ _ _ (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _),
      hmul3 _ _ _ (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _),
      hmul3 _ _ _ (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _),
      hmul3 _ _ _ (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _) (rickertPoly_natDegree_le _ _ _ _)]
  have hD_lead_ne : Dpoly.coeff (3 * r) ≠ 0 := by
    intro hdet0
    rw [hD_lead_eq] at hdet0
    set L : Fin 3 → Fin 3 → ℚ := fun i j => (rickertPoly α r i j).coeff r
    -- Explicit nonzero left kernel vector `(v₀, v₁, v₂) ∈ ℚ³ \ {0}` of `L` (since `det3 L = 0`)!
    have hex_ker : ∃ v : Fin 3 → ℚ, (v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0) ∧
        ∀ j : Fin 3, v 0 * L 0 j + v 1 * L 1 j + v 2 * L 2 j = 0 := by
      -- Cross product of columns (rows of `Lᵀ`), or direct 3×3 case split on rows 1 & 2!
      set c0 : ℚ := L 1 1 * L 2 2 - L 1 2 * L 2 1
      set c1 : ℚ := -(L 0 1 * L 2 2 - L 0 2 * L 2 1)
      set c2 : ℚ := L 0 1 * L 1 2 - L 0 2 * L 1 1
      by_cases hc : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0
      · refine ⟨![c0, c1, c2], hc, fun j => ?_⟩
        fin_cases j
        · change c0 * L 0 0 + c1 * L 1 0 + c2 * L 2 0 = 0
          have hdet_eq : c0 * L 0 0 + c1 * L 1 0 + c2 * L 2 0 = det3 L := by
            dsimp only [c0, c1, c2, det3]; ring
          rw [hdet_eq]; exact hdet0
        · change c0 * L 0 1 + c1 * L 1 1 + c2 * L 2 1 = 0
          dsimp only [c0, c1, c2]; ring
        · change c0 * L 0 2 + c1 * L 1 2 + c2 * L 2 2 = 0
          dsimp only [c0, c1, c2]; ring
      · push_neg at hc
        -- All 2×2 minors of cols 1, 2 vanish! Now check `L 0 0` vs `L 1 0, L 2 0` (actually `L 1 0 = L 2 0 = 0`!)
        -- Even easier: if cols 1, 2 have rank ≤ 1, then rows 1 & 2 have `(L 1 1, L 1 2)` and `(L 2 1, L 2 2)` linearly dependent,
        -- AND `L 1 0 = L 2 0 = 0`!
        have hL10 : L 1 0 = 0 := by
          dsimp only [L, rickertPoly]
          rw [coeff_finset_sum']
          refine Finset.sum_eq_zero fun m hm => ?_
          have hm_lt : m < r := by
            have := Finset.mem_range.mp hm; dsimp only [rickertMult] at this; simp at this; omega
          simp only [rickertPole, Int.cast_zero, map_zero, zero_mul, add_zero, one_pow, mul_one,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show r ≠ m by omega, ite_false, mul_zero]
        have hL20 : L 2 0 = 0 := by
          dsimp only [L, rickertPoly]
          rw [coeff_finset_sum']
          refine Finset.sum_eq_zero fun m hm => ?_
          have hm_lt : m < r := by
            have := Finset.mem_range.mp hm; dsimp only [rickertMult] at this; simp at this; omega
          simp only [rickertPole, Int.cast_zero, map_zero, zero_mul, add_zero, one_pow, mul_one,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show r ≠ m by omega, ite_false, mul_zero]
        by_cases h11 : L 1 1 ≠ 0 ∨ L 1 2 ≠ 0
        · rcases h11 with h | h
          · refine ⟨![0, L 2 1, -L 1 1], Or.inr (Or.inr (neg_ne_zero.mpr h)), fun j => ?_⟩
            fin_cases j
            · simp [hL10, hL20]
            · simp; ring
            · simp; dsimp only [c0] at hc; linarith [hc.1]
          · refine ⟨![0, L 2 2, -L 1 2], Or.inr (Or.inr (neg_ne_zero.mpr h)), fun j => ?_⟩
            fin_cases j
            · simp [hL10, hL20]
            · simp; dsimp only [c0] at hc; linarith [hc.1]
            · simp; ring
        · push_neg at h11
          refine ⟨![0, 1, 0], Or.inr (Or.inl one_ne_zero), fun j => ?_⟩
          fin_cases j <;> simp [hL10, h11.1, h11.2]
    rcases hex_ker with ⟨v, hv_nz, hv_ker⟩
    -- Form `P_j := ∑_i v_i * p_{i, j}` (real polynomials of degree `≤ r - 1`!)
    let P_of : Fin 3 → Polynomial ℝ := fun j =>
      Polynomial.C (v 0 : ℝ) * (rickertPoly α r 0 j).map (Rat.castHom ℝ) +
      Polynomial.C (v 1 : ℝ) * (rickertPoly α r 1 j).map (Rat.castHom ℝ) +
      Polynomial.C (v 2 : ℝ) * (rickertPoly α r 2 j).map (Rat.castHom ℝ)
    have hP_deg : ∀ j : Fin 3, (P_of j).natDegree ≤ r - 1 := by
      intro j
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      dsimp only [P_of]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map, eq_ratCast]
      by_cases hkr : k = r
      · subst hkr
        have hq := hv_ker j
        dsimp only [L] at hq
        exact_mod_cast hq
      · have hgt : r < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (rickertPoly_natDegree_le _ _ _ _) hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (rickertPoly_natDegree_le _ _ _ _) hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (rickertPoly_natDegree_le _ _ _ _) hgt)]
        simp
    have hP_bd : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2),
        |(P_of 0).eval z + (P_of 1).eval z * (1 - z) ^ ((1 : ℝ) / (n : ℝ)) +
          (P_of 2).eval z * (1 + z) ^ ((1 : ℝ) / (n : ℝ))| ≤
        ((|(v 0 : ℝ)| + |(v 1 : ℝ)| + |(v 2 : ℝ)|) * ((4 : ℝ) / 27) ^ r * 4 ^ r) * z ^ (3 * r) := by
      intro z hz
      set I : Fin 3 → ℝ := fun i =>
        ∑ j : Fin 3, ((rickertPoly α r i j).map (Rat.castHom ℝ)).eval z *
          (1 + (rickertPole j : ℝ) * z) ^ (α : ℝ)
      have hcomb : (P_of 0).eval z + (P_of 1).eval z * (1 - z) ^ ((1 : ℝ) / (n : ℝ)) +
            (P_of 2).eval z * (1 + z) ^ ((1 : ℝ) / (n : ℝ)) =
          (v 0 : ℝ) * I 0 + (v 1 : ℝ) * I 1 + (v 2 : ℝ) * I 2 := by
        have hαR : (α : ℝ) = (1 : ℝ) / (n : ℝ) := by simp [α]
        dsimp only [P_of, I]
        simp only [Fin.sum_univ_three, rickertPole, Int.cast_zero, Int.cast_neg, Int.cast_one,
          zero_mul, add_zero, Real.one_rpow, mul_one, neg_mul, one_mul, ← sub_eq_add_neg,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hαR]
        ring
      rw [hcomb]
      have hz0 : 0 < z := hz.1
      have hI_bd : ∀ i : Fin 3, |I i| ≤ ((4 : ℝ) / 27) ^ r * 4 ^ r * z ^ (3 * r) := by
        intro i
        have hrem := (hermite_genocchi_real_rolle_and_rickert_remainder hα0 hα1 hr hz0 (by linarith [hz.2]) i).2
        refine le_trans hrem ?_
        have hpow : (1 / 4 : ℝ) ^ r ≤ (1 - z) ^ (2 * r) := by
          rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith [hz.2]) r
        have hdiv : z ^ (3 * r) / (1 - z) ^ (2 * r) ≤ 4 ^ r * z ^ (3 * r) := by
          rw [div_le_iff₀ (pow_pos (by linarith [hz.2]) _)]
          have : (4 : ℝ) ^ r * (1 / 4 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
          calc z ^ (3 * r) = ((4 : ℝ) ^ r * z ^ (3 * r)) * (1 / 4 : ℝ) ^ r := by
                rw [mul_right_comm, this, one_mul]
            _ ≤ ((4 : ℝ) ^ r * z ^ (3 * r)) * (1 - z) ^ (2 * r) :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ ((4 : ℝ) / 27) ^ r)
        linarith
      have h0 := mul_le_mul_of_nonneg_left (hI_bd 0) (abs_nonneg (v 0 : ℝ))
      have h1 := mul_le_mul_of_nonneg_left (hI_bd 1) (abs_nonneg (v 1 : ℝ))
      have h2 := mul_le_mul_of_nonneg_left (hI_bd 2) (abs_nonneg (v 2 : ℝ))
      rw [← abs_mul] at h0 h1 h2
      have htri1 := abs_add_le ((v 0 : ℝ) * I 0 + (v 1 : ℝ) * I 1) ((v 2 : ℝ) * I 2)
      have htri2 := abs_add_le ((v 0 : ℝ) * I 0) ((v 1 : ℝ) * I 1)
      linarith
    have hP_all0 := no_deg_lt_vanishing_three_r hn hr (hP_deg 0) (hP_deg 1) (hP_deg 2) (by positivity) hP_bd
    -- Extract `v 0 = 0`, `v 1 = 0`, `v 2 = 0` from `P_of 0 = 0`, `P_of 1 = 0`, `P_of 2 = 0`!
    -- Helper: `genBinom (r + α) r > 0`!
    have hbin_pos : 0 < genBinom ((r : ℚ) + α) r := by
      unfold genBinom
      apply div_pos
      · apply Finset.prod_pos; intro l hl
        have hlr : (l : ℚ) < (r : ℚ) := by exact_mod_cast Finset.mem_range.mp hl
        linarith
      · exact_mod_cast Nat.factorial_pos r
    -- 1. `v 0 = 0`: evaluate `(P_of 0).coeff r`? No, we already know `hv_ker 0` gave `v 0 * L 0 0 = 0`!
    have hv0 : v 0 = 0 := by
      have hL00 : L 0 0 ≠ 0 := by
        dsimp only [L, rickertPoly]
        rw [coeff_finset_sum', Finset.sum_eq_single r]
        · simp only [rickertPole, Int.cast_zero, map_zero, zero_mul, add_zero, one_pow, mul_one,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one]
          have hM0 : rickertMult r 0 0 - 1 - r = 0 := by simp [rickertMult]
          rw [hM0]
          have hg0 : rickertG r 0 0 0 ≠ 0 := by
            simp [rickertG, invPowCoeff]
          exact mul_ne_zero hbin_pos.ne' hg0
        · intro m _ hmr
          simp only [rickertPole, Int.cast_zero, map_zero, zero_mul, add_zero, one_pow, mul_one,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hmr, ite_false, mul_zero]
        · intro hnot
          have : rickertMult r 0 0 - 1 = r := by simp [rickertMult]
          rw [this] at hnot
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hnot
      have hL10 : L 1 0 = 0 := by
        dsimp only [L, rickertPoly]; rw [coeff_finset_sum']
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm_lt : m < r := by have := Finset.mem_range.mp hm; dsimp only [rickertMult] at this; simp at this; omega
        simp only [rickertPole, Int.cast_zero, map_zero, zero_mul, add_zero, one_pow, mul_one,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show r ≠ m by omega, ite_false, mul_zero]
      have hL20 : L 2 0 = 0 := by
        dsimp only [L, rickertPoly]; rw [coeff_finset_sum']
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm_lt : m < r := by have := Finset.mem_range.mp hm; dsimp only [rickertMult] at this; simp at this; omega
        simp only [rickertPole, Int.cast_zero, map_zero, zero_mul, add_zero, one_pow, mul_one,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show r ≠ m by omega, ite_false, mul_zero]
      have h0 := hv_ker 0
      rw [hL10, hL20, mul_zero, mul_zero, add_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right hL00
    -- 2. `v 1 = 0`: evaluate `P_of 1` at `z = 1`! (`p_{0, 1}(1) = p_{2, 1}(1) = 0`, `p_{1, 1}(1) ≠ 0`!)
    have hv1 : v 1 = 0 := by
      have hp01 : Polynomial.eval (1 : ℚ) (rickertPoly α r 0 1) = 0 := by
        unfold rickertPoly; rw [eval_finset_sum']
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm_lt : m < r := by have := Finset.mem_range.mp hm; dsimp only [rickertMult] at this; simp at this; omega
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_add, Polynomial.eval_one, rickertPole, Int.cast_neg, Int.cast_one,
          mul_one, add_neg_cancel, zero_pow (show r - m ≠ 0 by omega), mul_zero]
      have hp21 : Polynomial.eval (1 : ℚ) (rickertPoly α r 2 1) = 0 := by
        unfold rickertPoly; rw [eval_finset_sum']
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm_lt : m < r := by have := Finset.mem_range.mp hm; dsimp only [rickertMult] at this; simp at this; omega
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_add, Polynomial.eval_one, rickertPole, Int.cast_neg, Int.cast_one,
          mul_one, add_neg_cancel, zero_pow (show r - m ≠ 0 by omega), mul_zero]
      have hp11 : Polynomial.eval (1 : ℚ) (rickertPoly α r 1 1) ≠ 0 := by
        unfold rickertPoly; rw [eval_finset_sum', Finset.sum_eq_single r]
        · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_add, Polynomial.eval_one, rickertPole, Int.cast_neg, Int.cast_one,
            Nat.sub_self, pow_zero, one_pow, mul_one]
          have hM1 : rickertMult r 1 1 - 1 - r = 0 := by simp [rickertMult]
          rw [hM1]
          have hg1 : rickertG r 1 1 0 ≠ 0 := by
            change (∑ t₁ ∈ Finset.range 1,
              invPowCoeff (-1) (rickertMult r 1 0) t₁ * invPowCoeff (-2) (rickertMult r 1 2) (0 - t₁)) ≠ 0
            simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, invPowCoeff,
              pow_zero, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
            exact mul_ne_zero (div_ne_zero one_ne_zero (pow_ne_zero _ (by norm_num)))
              (div_ne_zero one_ne_zero (pow_ne_zero _ (by norm_num)))
          exact mul_ne_zero hbin_pos.ne' hg1
        · intro m hm hmr
          have hm_lt : m < r := by
            have := Finset.mem_range.mp hm; dsimp only [rickertMult] at this; simp at this; omega
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_add, Polynomial.eval_one, rickertPole, Int.cast_neg, Int.cast_one,
            mul_one, add_neg_cancel, zero_pow (show r - m ≠ 0 by omega), mul_zero]
        · intro hnot
          have : rickertMult r 1 1 - 1 = r := by simp [rickertMult]
          rw [this] at hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hnot
      have hev := congrArg (Polynomial.eval (1 : ℝ)) hP_all0.2.1
      dsimp only [P_of] at hev
      have hcast_ev : ∀ i : Fin 3,
          ((rickertPoly α r i 1).map (Rat.castHom ℝ)).eval (1 : ℝ) =
            ((Polynomial.eval (1 : ℚ) (rickertPoly α r i 1) : ℚ) : ℝ) := fun i => by
        have hhom := Polynomial.hom_eval₂ (rickertPoly α r i 1) (RingHom.id ℚ) (Rat.castHom ℝ) 1
        change _ = (Rat.castHom ℝ) (Polynomial.eval₂ (RingHom.id ℚ) 1 (rickertPoly α r i 1))
        rw [hhom, ← Polynomial.eval_map]; simp
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero,
        hcast_ev, hp01, hp21, Rat.cast_zero, mul_zero, zero_add, add_zero] at hev
      have hp11R : ((Polynomial.eval (1 : ℚ) (rickertPoly α r 1 1) : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hp11
      have hv1R : (v 1 : ℝ) = 0 := (mul_eq_zero.mp hev).resolve_right hp11R
      exact_mod_cast hv1R
    -- 3. `v 2 = 0`: evaluate `P_of 2` at `z = -1`! (`p_{0, 2}(-1) = p_{1, 2}(-1) = 0`, `p_{2, 2}(-1) ≠ 0`!)
    have hv2 : v 2 = 0 := by
      have hp02 : Polynomial.eval (-1 : ℚ) (rickertPoly α r 0 2) = 0 := by
        unfold rickertPoly; rw [eval_finset_sum']
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm_lt : m < r := by have := Finset.mem_range.mp hm; dsimp only [rickertMult] at this; simp at this; omega
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_add, Polynomial.eval_one, rickertPole, Int.cast_one, one_mul,
          add_neg_cancel, zero_pow (show r - m ≠ 0 by omega), mul_zero]
      have hp12 : Polynomial.eval (-1 : ℚ) (rickertPoly α r 1 2) = 0 := by
        unfold rickertPoly; rw [eval_finset_sum']
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm_lt : m < r := by have := Finset.mem_range.mp hm; dsimp only [rickertMult] at this; simp at this; omega
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_add, Polynomial.eval_one, rickertPole, Int.cast_one, one_mul,
          add_neg_cancel, zero_pow (show r - m ≠ 0 by omega), mul_zero]
      have hp22 : Polynomial.eval (-1 : ℚ) (rickertPoly α r 2 2) ≠ 0 := by
        unfold rickertPoly; rw [eval_finset_sum', Finset.sum_eq_single r]
        · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_add, Polynomial.eval_one, rickertPole, Int.cast_one,
            Nat.sub_self, pow_zero, mul_one]
          have hM2 : rickertMult r 2 2 - 1 - r = 0 := by simp [rickertMult]
          rw [hM2]
          have hg2 : rickertG r 2 2 0 ≠ 0 := by
            change (∑ t₁ ∈ Finset.range 1,
              invPowCoeff 1 (rickertMult r 2 0) t₁ * invPowCoeff 2 (rickertMult r 2 1) (0 - t₁)) ≠ 0
            simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, invPowCoeff,
              pow_zero, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
            exact mul_ne_zero (div_ne_zero one_ne_zero (pow_ne_zero _ (by norm_num)))
              (div_ne_zero one_ne_zero (pow_ne_zero _ (by norm_num)))
          exact mul_ne_zero (mul_ne_zero hbin_pos.ne' hg2) (pow_ne_zero r (by norm_num))
        · intro m hm hmr
          have hm_lt : m < r := by
            have := Finset.mem_range.mp hm; dsimp only [rickertMult] at this; simp at this; omega
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_add, Polynomial.eval_one, rickertPole, Int.cast_one, one_mul,
            add_neg_cancel, zero_pow (show r - m ≠ 0 by omega), mul_zero]
        · intro hnot
          have : rickertMult r 2 2 - 1 = r := by simp [rickertMult]
          rw [this] at hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hnot
      have hev := congrArg (Polynomial.eval (-1 : ℝ)) hP_all0.2.2
      dsimp only [P_of] at hev
      have hcast_ev : ∀ i : Fin 3,
          ((rickertPoly α r i 2).map (Rat.castHom ℝ)).eval (-1 : ℝ) =
            ((Polynomial.eval (-1 : ℚ) (rickertPoly α r i 2) : ℚ) : ℝ) := fun i => by
        have hhom := Polynomial.hom_eval₂ (rickertPoly α r i 2) (RingHom.id ℚ) (Rat.castHom ℝ) (-1)
        change _ = (Rat.castHom ℝ) (Polynomial.eval₂ (RingHom.id ℚ) (-1) (rickertPoly α r i 2))
        rw [hhom, ← Polynomial.eval_map]; simp
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero,
        hcast_ev, hp02, hp12, Rat.cast_zero, mul_zero, zero_add] at hev
      have hp22R : ((Polynomial.eval (-1 : ℚ) (rickertPoly α r 2 2) : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hp22
      have hv2R : (v 2 : ℝ) = 0 := (mul_eq_zero.mp hev).resolve_right hp22R
      exact_mod_cast hv2R
    rcases hv_nz with h | h | h
    · exact h hv0
    · exact h hv1
    · exact h hv2
  -- Step 4: Deduce nonvanishing of at least one linear form `q * p_{i, 0}(z) + p₁ * p_{i, 1}(z) + p₂ * p_{i, 2}(z)`!
  refine ⟨⟨hD_lead_ne, hD_monomial⟩, ?_⟩
  intro z hz q p₁ p₂ hnz
  by_contra hall
  push_neg at hall
  set M : Fin 3 → Fin 3 → ℚ := fun i j => Polynomial.eval z (rickertPoly α r i j)
  have hdet_nz : det3 M ≠ 0 := by
    have heval_det : det3 M = Polynomial.eval z Dpoly := by
      dsimp only [Dpoly, det3, M]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul]
    rw [heval_det, hD_monomial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_ne_zero hD_lead_ne (pow_ne_zero (3 * r) hz)
  have h0 := hall 0
  have h1 := hall 1
  have h2 := hall 2
  -- Cramer's rule: `det3 M * q = 0`, `det3 M * p₁ = 0`, `det3 M * p₂ = 0`!
  have hcq : det3 M * (q : ℚ) = 0 := by
    have hcr : det3 M * (q : ℚ) =
        (M 1 1 * M 2 2 - M 1 2 * M 2 1) * ((q : ℚ) * M 0 0 + (p₁ : ℚ) * M 0 1 + (p₂ : ℚ) * M 0 2) -
        (M 0 1 * M 2 2 - M 0 2 * M 2 1) * ((q : ℚ) * M 1 0 + (p₁ : ℚ) * M 1 1 + (p₂ : ℚ) * M 1 2) +
        (M 0 1 * M 1 2 - M 0 2 * M 1 1) * ((q : ℚ) * M 2 0 + (p₁ : ℚ) * M 2 1 + (p₂ : ℚ) * M 2 2) := by
      dsimp only [det3]; ring
    rw [hcr, h0, h1, h2]; ring
  have hcp1 : det3 M * (p₁ : ℚ) = 0 := by
    have hcr : det3 M * (p₁ : ℚ) =
        -(M 1 0 * M 2 2 - M 1 2 * M 2 0) * ((q : ℚ) * M 0 0 + (p₁ : ℚ) * M 0 1 + (p₂ : ℚ) * M 0 2) +
        (M 0 0 * M 2 2 - M 0 2 * M 2 0) * ((q : ℚ) * M 1 0 + (p₁ : ℚ) * M 1 1 + (p₂ : ℚ) * M 1 2) -
        (M 0 0 * M 1 2 - M 0 2 * M 1 0) * ((q : ℚ) * M 2 0 + (p₁ : ℚ) * M 2 1 + (p₂ : ℚ) * M 2 2) := by
      dsimp only [det3]; ring
    rw [hcr, h0, h1, h2]; ring
  have hcp2 : det3 M * (p₂ : ℚ) = 0 := by
    have hcr : det3 M * (p₂ : ℚ) =
        (M 1 0 * M 2 1 - M 1 1 * M 2 0) * ((q : ℚ) * M 0 0 + (p₁ : ℚ) * M 0 1 + (p₂ : ℚ) * M 0 2) -
        (M 0 0 * M 2 1 - M 0 1 * M 2 0) * ((q : ℚ) * M 1 0 + (p₁ : ℚ) * M 1 1 + (p₂ : ℚ) * M 1 2) +
        (M 0 0 * M 1 1 - M 0 1 * M 1 0) * ((q : ℚ) * M 2 0 + (p₁ : ℚ) * M 2 1 + (p₂ : ℚ) * M 2 2) := by
      dsimp only [det3]; ring
    rw [hcr, h0, h1, h2]; ring
  rcases hnz with h | h | h
  · exact h (by exact_mod_cast (mul_eq_zero.mp hcq).resolve_left hdet_nz)
  · exact h (by exact_mod_cast (mul_eq_zero.mp hcp1).resolve_left hdet_nz)
  · exact h (by exact_mod_cast (mul_eq_zero.mp hcp2).resolve_left hdet_nz)

/-! ## 제4부: 무-Baker 동시 무리수 측도 ($\lambda \to 1/2 < 1$, $n = 2$ 제곱근 장벽 돌파!) -/

/-- **정리 106.3 (`effective_hermite_rickert_simultaneous_irrationality_measure`)**:
임의의 $n \ge 2$ ($n = 2$ 제곱근 포함!), $1 \le k$, $2 k \le N$에 대해
$\Delta := \Delta_{\mathrm{Ch}}(n)$,
$A_{\mathrm{Rick}} := \frac{27 (N - k)^2}{16 \Delta k^3} > 1$,
$B_{\mathrm{Rick}} := 54 \Delta N$,
$\lambda := \frac{\log B_{\mathrm{Rick}}}{\log A_{\mathrm{Rick}}}$라 두면:
1. **모든 $q \ge 1$과 모든 정수 $p_1, p_2 \in \mathbb{Z}$에 대해 100% 유효하게**:
   $$\frac{1}{8 B_{\mathrm{Rick}} \cdot 2^\lambda} \cdot q^{-\lambda}
     \;\le\; \max\Bigl(\bigl|(q : \mathbb{R}) (1 - k / N)^{1 / n} - p_1\bigr|,\;
                       \bigl|(q : \mathbb{R}) (1 + k / N)^{1 / n} - p_2\bigr|\Bigr)!$$
2. **$n = 2$ 제곱근 장벽 돌파 ($\lambda < 1$)**:
   $n = 2$, $k = 1$, $N \ge 1000$인 모든 $N$에서 $A_{\mathrm{Rick}} > B_{\mathrm{Rick}} > 1$, 따라서 **$\lambda < 1$**! -/
theorem effective_hermite_rickert_simultaneous_irrationality_measure :
    (∀ {n N k : ℕ}, 2 ≤ n → 1 ≤ k → 2 * k ≤ N →
      1 < (27 * ((N : ℝ) - (k : ℝ)) ^ 2) / (16 * chudnovskyBase n * (k : ℝ) ^ 3) →
      ∀ {q : ℕ}, 1 ≤ q → ∀ (p₁ p₂ : ℤ),
        let Δ : ℝ := chudnovskyBase n
        let A : ℝ := (27 * ((N : ℝ) - (k : ℝ)) ^ 2) / (16 * Δ * (k : ℝ) ^ 3)
        let B : ℝ := 54 * Δ * (N : ℝ)
        let lam : ℝ := Real.log B / Real.log A
        1 / (8 * B * (2 : ℝ) ^ lam) * (q : ℝ) ^ (-lam) ≤
          max |(q : ℝ) * (1 - (k : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) - (p₁ : ℝ)|
              |(q : ℝ) * (1 + (k : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) - (p₂ : ℝ)|) ∧
    (∀ {N : ℕ}, 1000 ≤ N →
      let Δ : ℝ := chudnovskyBase 2
      let A : ℝ := (27 * ((N : ℝ) - 1) ^ 2) / (16 * Δ * 1 ^ 3)
      let B : ℝ := 54 * Δ * (N : ℝ)
      1 < A ∧ Real.log B / Real.log A < 1) := by
  refine ⟨?_, ?_⟩
  · intro n N k hn hk hkN hA_gt1 q hq p₁ p₂
    intro Δ A B lam
    have hn_pos : 0 < n := by omega
    have hN_pos : 0 < N := by omega
    have hΔ_pos : 0 < Δ := chudnovskyBase_pos (by omega)
    have hΔ_ge2 : 2 ≤ Δ := by
      dsimp only [Δ, chudnovskyBase]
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
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hB_gt1 : 1 < B := by
      dsimp only [B]
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      nlinarith
    have hlogA_pos : 0 < Real.log A := Real.log_pos hA_gt1
    have hlogB_pos : 0 < Real.log B := Real.log_pos hB_gt1
    have hlam_pos : 0 < lam := div_pos hlogB_pos hlogA_pos
    -- Choose `r := ⌊log(2*q) / log A⌋₊ + 1 ≥ 1`, so `2 * q < A^r` and `r ≤ log(2*q)/log A + 1`!
    set r : ℕ := Nat.floor (Real.log (2 * (q : ℝ)) / Real.log A) + 1
    have hr_ge1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
    have h2q_gt1 : 1 < 2 * (q : ℝ) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hlog2q_pos : 0 < Real.log (2 * (q : ℝ)) := Real.log_pos h2q_gt1
    have hr_gt : Real.log (2 * (q : ℝ)) / Real.log A < (r : ℝ) := by
      dsimp only [r]; push_cast; exact Nat.lt_floor_add_one _
    have hr_le : (r : ℝ) ≤ Real.log (2 * (q : ℝ)) / Real.log A + 1 := by
      dsimp only [r]; push_cast
      linarith [Nat.floor_le (div_nonneg hlog2q_pos.le hlogA_pos.le)]
    have h2q_lt_Ar : 2 * (q : ℝ) < A ^ r := by
      have h1 : Real.log (2 * (q : ℝ)) < Real.log A * (r : ℝ) := by
        have := (div_lt_iff₀ hlogA_pos).mp hr_gt; linarith
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (by positivity), ← Real.rpow_def_of_pos (by linarith : 0 < A),
        Real.rpow_natCast] at h2
      exact h2
    -- Pick `i : Fin 3` where `q * p_{i, 0}(k/N) + p₁ * p_{i, 1}(k/N) + p₂ * p_{i, 2}(k/N) ≠ 0` by Theorem 106.2!
    set α : ℚ := (1 : ℚ) / (n : ℚ)
    have hα0 : (0 : ℚ) < α := by dsimp only [α]; positivity
    have hα1 : α < (1 : ℚ) := by
      dsimp only [α]; rw [div_lt_one (by exact_mod_cast hn_pos)]; exact_mod_cast (by omega : 1 < n)
    set zQ : ℚ := (k : ℚ) / (N : ℚ)
    have hzQ_ne : zQ ≠ 0 := div_ne_zero (by exact_mod_cast (by omega : k ≠ 0)) (by exact_mod_cast hN_pos.ne')
    rcases (rickert_simultaneous_pade_determinant_nonzero hn hr_ge1).2 zQ hzQ_ne (q : ℤ) p₁ p₂
        (Or.inl (by exact_mod_cast (by omega : q ≠ 0))) with ⟨i, hnz⟩
    -- Scale to a nonzero integer `L_int := Dr * N^r * (q * p_{i,0} + p₁ * p_{i,1} + p₂ * p_{i,2})`!
    set Dr : ℕ := 2 ^ (2 * r) * (n ^ r * chudnovskyMul n r)
    have hDr_pos : 0 < Dr := mul_pos (pow_pos (by norm_num) _) (mul_pos (pow_pos hn_pos r) (chudnovskyMul_pos n r))
    rcases rickertPoly_chudnovsky_eval_isInt (n := n) (N := N) (r := r) (by omega) hN_pos hr_ge1 (k : ℤ) i 0 with ⟨c0, hc0⟩
    rcases rickertPoly_chudnovsky_eval_isInt (n := n) (N := N) (r := r) (by omega) hN_pos hr_ge1 (k : ℤ) i 1 with ⟨c1, hc1⟩
    rcases rickertPoly_chudnovsky_eval_isInt (n := n) (N := N) (r := r) (by omega) hN_pos hr_ge1 (k : ℤ) i 2 with ⟨c2, hc2⟩
    set L_int : ℤ := (q : ℤ) * c0 + p₁ * c1 + p₂ * c2
    have hL_q : (L_int : ℚ) = ((Dr : ℕ) : ℚ) * (N : ℚ) ^ r *
        ((q : ℚ) * Polynomial.eval zQ (rickertPoly α r i 0) +
         (p₁ : ℚ) * Polynomial.eval zQ (rickertPoly α r i 1) +
         (p₂ : ℚ) * Polynomial.eval zQ (rickertPoly α r i 2)) := by
      dsimp only [L_int, Dr, zQ, α]
      push_cast at hc0 hc1 hc2 ⊢
      rw [← hc0, ← hc1, ← hc2]
      ring
    have hL_ne : L_int ≠ 0 := by
      intro h0
      have hq0 : (L_int : ℚ) = 0 := by exact_mod_cast h0
      rw [hL_q] at hq0
      have hscale : ((Dr : ℕ) : ℚ) * (N : ℚ) ^ r ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hDr_pos.ne') (pow_ne_zero r (by exact_mod_cast hN_pos.ne'))
      exact hnz ((mul_eq_zero.mp hq0).resolve_left hscale)
    have hL_ge1 : (1 : ℝ) ≤ |(L_int : ℝ)| := by
      have : (1 : ℤ) ≤ |L_int| := Int.one_le_abs hL_ne
      exact_mod_cast this
    -- Rewrite `L_int` in `ℝ` using `I_i = P_0 + P_1 * θ₁ + P_2 * θ₂`!
    set zR : ℝ := (k : ℝ) / (N : ℝ)
    have hzR0 : 0 < zR := div_pos hk_rpos hN_rpos
    have hzR1 : zR ≤ 1 / 2 := by
      dsimp only [zR]; rw [div_le_div_iff₀ hN_rpos (by norm_num)]
      have h2kN : 2 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
      linarith
    set θ₁ : ℝ := (1 - zR) ^ ((1 : ℝ) / (n : ℝ))
    set θ₂ : ℝ := (1 + zR) ^ ((1 : ℝ) / (n : ℝ))
    set P : Fin 3 → ℝ := fun j => ((rickertPoly α r i j).map (Rat.castHom ℝ)).eval zR
    have hP_cast : ∀ j : Fin 3, ((Polynomial.eval zQ (rickertPoly α r i j) : ℚ) : ℝ) = P j := fun j => by
      have hhom := Polynomial.hom_eval₂ (rickertPoly α r i j) (RingHom.id ℚ) (Rat.castHom ℝ) zQ
      change (Rat.castHom ℝ) (Polynomial.eval₂ (RingHom.id ℚ) zQ (rickertPoly α r i j)) = _
      rw [hhom, ← Polynomial.eval_map]; simp [P, zQ, zR]
    set I_val : ℝ := P 0 + P 1 * θ₁ + P 2 * θ₂
    have hL_real : (L_int : ℝ) = (Dr : ℝ) * (N : ℝ) ^ r *
        ((q : ℝ) * I_val + P 1 * ((p₁ : ℝ) - (q : ℝ) * θ₁) + P 2 * ((p₂ : ℝ) - (q : ℝ) * θ₂)) := by
      have hcast : ((L_int : ℚ) : ℝ) = (L_int : ℝ) := by simp
      rw [← hcast, hL_q]; push_cast
      rw [hP_cast 0, hP_cast 1, hP_cast 2]
      dsimp only [I_val]; ring
    have hDr_le : (Dr : ℝ) ≤ (4 * Δ) ^ r := by
      dsimp only [Dr]
      have h4r : ((2 ^ (2 * r) : ℕ) : ℝ) = (4 : ℝ) ^ r := by push_cast; rw [pow_mul]; norm_num
      rw [Nat.cast_mul, h4r, mul_pow]
      exact mul_le_mul_of_nonneg_left (chudnovsky_scale_le_base_pow (by omega) r) (by positivity)
    -- Term 1 bound: `Dr * N^r * q * |I_val| ≤ q * A^(-r) < 1 / 2`!
    have hT1_lt : (Dr : ℝ) * (N : ℝ) ^ r * ((q : ℝ) * |I_val|) < 1 / 2 := by
      have hI_rem : |I_val| ≤ ((4 : ℝ) / 27) ^ r * (zR ^ (3 * r) / (1 - zR) ^ (2 * r)) := by
        have hrem := (hermite_genocchi_real_rolle_and_rickert_remainder hα0 hα1 hr_ge1 hzR0 (by linarith) i).2
        have hI_eq : I_val = ∑ j : Fin 3, P j * (1 + (rickertPole j : ℝ) * zR) ^ (α : ℝ) := by
          rw [Fin.sum_univ_three]
          dsimp only [I_val, θ₁, θ₂, rickertPole, α]
          simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul, add_zero, Real.one_rpow,
            mul_one, neg_mul, one_mul, ← sub_eq_add_neg, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
        rwa [← hI_eq] at hrem
      have hA_inv : (4 * Δ * (N : ℝ)) * ((4 : ℝ) / 27) * (zR ^ 3 / (1 - zR) ^ 2) = A⁻¹ := by
        dsimp only [A, zR]
        rw [inv_div]
        have hNk_ne : (N : ℝ) - (k : ℝ) ≠ 0 := by
          have h2kN : 2 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
          linarith
        field_simp [hΔ_pos.ne', hN_rpos.ne', hk_rpos.ne', hNk_ne]
        ring
      have hT1_le : (Dr : ℝ) * (N : ℝ) ^ r * ((q : ℝ) * |I_val|) ≤ (q : ℝ) * (A ^ r)⁻¹ := by
        have h1 : (Dr : ℝ) * (N : ℝ) ^ r ≤ (4 * Δ * (N : ℝ)) ^ r := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right hDr_le (by positivity)
        have hstep := mul_le_mul h1 (mul_le_mul_of_nonneg_left hI_rem hq_rpos.le)
          (by positivity) (by positivity)
        have heq_rhs : (4 * Δ * (N : ℝ)) ^ r * ((q : ℝ) * (((4 : ℝ) / 27) ^ r * (zR ^ (3 * r) / (1 - zR) ^ (2 * r)))) =
            (q : ℝ) * (A ^ r)⁻¹ := by
          rw [← inv_pow, ← hA_inv]
          simp only [mul_pow, div_pow, ← pow_mul]
          ring
        linarith
      refine lt_of_le_of_lt hT1_le ?_
      rw [mul_inv_lt_iff₀ (pow_pos (by linarith) r)]
      linarith
    -- Term 2 bound: `1 / 2 ≤ 4 * B^r * max(|q*θ₁ - p₁|, |q*θ₂ - p₂|)`!
    set Emax : ℝ := max |(q : ℝ) * θ₁ - (p₁ : ℝ)| |(q : ℝ) * θ₂ - (p₂ : ℝ)|
    have hT2_ge : 1 / 2 ≤ 4 * B ^ r * Emax := by
      have hP1 := abs_rickertPoly_eval_le hα0 hα1 hr_ge1 i 1 hzR0.le hzR1
      have hP2 := abs_rickertPoly_eval_le hα0 hα1 hr_ge1 i 2 hzR0.le hzR1
      have habs_L : |(L_int : ℝ)| ≤ (Dr : ℝ) * (N : ℝ) ^ r * ((q : ℝ) * |I_val|) +
          (Dr : ℝ) * (N : ℝ) ^ r * ((|P 1| + |P 2|) * Emax) := by
        rw [hL_real, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (Dr : ℝ) * (N : ℝ) ^ r)]
        have htri : |(q : ℝ) * I_val + P 1 * ((p₁ : ℝ) - (q : ℝ) * θ₁) + P 2 * ((p₂ : ℝ) - (q : ℝ) * θ₂)| ≤
            (q : ℝ) * |I_val| + (|P 1| + |P 2|) * Emax := by
          have ha1 := abs_add_le ((q : ℝ) * I_val + P 1 * ((p₁ : ℝ) - (q : ℝ) * θ₁)) (P 2 * ((p₂ : ℝ) - (q : ℝ) * θ₂))
          have ha2 := abs_add_le ((q : ℝ) * I_val) (P 1 * ((p₁ : ℝ) - (q : ℝ) * θ₁))
          have h1 : |(q : ℝ) * I_val + P 1 * ((p₁ : ℝ) - (q : ℝ) * θ₁) + P 2 * ((p₂ : ℝ) - (q : ℝ) * θ₂)| ≤
              (q : ℝ) * |I_val| + |P 1| * |(q : ℝ) * θ₁ - (p₁ : ℝ)| + |P 2| * |(q : ℝ) * θ₂ - (p₂ : ℝ)| := by
            rw [abs_mul, abs_of_pos hq_rpos, abs_mul, abs_sub_comm (p₁ : ℝ)] at ha2
            rw [abs_mul, abs_sub_comm (p₂ : ℝ)] at ha1
            linarith
          have he1 : |(q : ℝ) * θ₁ - (p₁ : ℝ)| ≤ Emax := le_max_left _ _
          have he2 : |(q : ℝ) * θ₂ - (p₂ : ℝ)| ≤ Emax := le_max_right _ _
          have hm1 := mul_le_mul_of_nonneg_left he1 (abs_nonneg (P 1))
          have hm2 := mul_le_mul_of_nonneg_left he2 (abs_nonneg (P 2))
          linarith
        have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ (Dr : ℝ) * (N : ℝ) ^ r)
        linarith
      have hscale : (Dr : ℝ) * (N : ℝ) ^ r * (|P 1| + |P 2|) ≤ 4 * B ^ r := by
        have h1 : (Dr : ℝ) * (N : ℝ) ^ r ≤ (4 * Δ * (N : ℝ)) ^ r := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right hDr_le (by positivity)
        have h2 : |P 1| + |P 2| ≤ 4 * ((27 : ℝ) / 2) ^ r := by linarith
        have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
        have heq : (4 * Δ * (N : ℝ)) ^ r * (4 * ((27 : ℝ) / 2) ^ r) = 4 * B ^ r := by
          dsimp only [B]
          calc (4 * Δ * (N : ℝ)) ^ r * (4 * ((27 : ℝ) / 2) ^ r)
              = 4 * ((4 * Δ * (N : ℝ)) ^ r * ((27 : ℝ) / 2) ^ r) := by ring
            _ = 4 * ((4 * Δ * (N : ℝ)) * ((27 : ℝ) / 2)) ^ r := by rw [← mul_pow]
            _ = 4 * (54 * Δ * (N : ℝ)) ^ r := by congr 2; ring
        linarith
      have hEmax_nn : 0 ≤ Emax :=
        le_trans (abs_nonneg ((q : ℝ) * θ₁ - (p₁ : ℝ))) (le_max_left _ _)
      have hmulE := mul_le_mul_of_nonneg_right hscale hEmax_nn
      linarith
    -- Upper bound `B^r ≤ B * (2 * q)^lam`!
    have hBr_le : B ^ r ≤ B * (2 : ℝ) ^ lam * (q : ℝ) ^ lam := by
      have h1 : B ^ r ≤ B ^ (Real.log (2 * (q : ℝ)) / Real.log A + 1) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hB_gt1.le hr_le
      have h2 : B ^ (Real.log (2 * (q : ℝ)) / Real.log A + 1) = B * (2 * (q : ℝ)) ^ lam := by
        rw [Real.rpow_add (by linarith : 0 < B), Real.rpow_one, mul_comm]
        congr 1
        rw [Real.rpow_def_of_pos (by linarith : 0 < B), Real.rpow_def_of_pos (by positivity : 0 < 2 * (q : ℝ))]
        congr 1; dsimp only [lam]; ring
      rw [h2, Real.mul_rpow (by norm_num) hq_rpos.le] at h1
      linarith
    have hfinal : 1 / 2 ≤ 4 * (B * (2 : ℝ) ^ lam * (q : ℝ) ^ lam) * Emax := by
      have h1 := mul_le_mul_of_nonneg_left hBr_le (by norm_num : (0 : ℝ) ≤ 4)
      have hEmax_nn : 0 ≤ Emax :=
        le_trans (abs_nonneg ((q : ℝ) * θ₁ - (p₁ : ℝ))) (le_max_left _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 hEmax_nn
      linarith
    have hden_pos : 0 < 8 * B * (2 : ℝ) ^ lam := by positivity
    rw [Real.rpow_neg hq_rpos.le, one_div, mul_comm, inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hq_rpos _)]
    have hdiv : (8 * B * (2 : ℝ) ^ lam)⁻¹ ≤ Emax * (q : ℝ) ^ lam := by
      rw [inv_le_iff_one_le_mul₀' hden_pos]
      linarith
    exact hdiv
  · -- Part 2: Explicit proof that `n = 2, k = 1, N ≥ 1000 ⇒ A > 1` AND `λ = log B / log A < 1`!
    intro N hN Δ A B
    have hΔ2 : Δ = 4 := by
      dsimp only [Δ]
      rw [chudnovskyBase_prime (by norm_num : Nat.Prime 2)]
      norm_num
    have hN_r : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hA_eq : A = 27 * ((N : ℝ) - 1) ^ 2 / 64 := by dsimp only [A]; rw [hΔ2]; ring
    have hB_eq : B = 216 * (N : ℝ) := by dsimp only [B]; rw [hΔ2]; ring
    have hB_lt_A : B < A := by
      rw [hA_eq, hB_eq]
      nlinarith
    have hB_gt1 : 1 < B := by rw [hB_eq]; linarith
    have hA_gt1 : 1 < A := lt_trans hB_gt1 hB_lt_A
    refine ⟨hA_gt1, ?_⟩
    rw [div_lt_one (Real.log_pos hA_gt1)]
    exact Real.log_lt_log (by linarith) hB_lt_A

/-! ## 제5부: 연립 Pell 방정식·종수-1 타원곡선 & 연립 Thue 계의 무조건 무-Baker 다항식 경계 -/

/-- **정리 106.4 (`effective_zeroBaker_simultaneous_pell_and_genusOne_bound`)**:
1. **임의 차수 $n \ge 2$ 연립 Thue 계**:
   $N^{n - 1} (N - k) q^n - p_1^n = u$, $N^{n - 1} (N + k) q^n - p_2^n = v$
   ($n \ge 2$, $1 \le k$, $2 k \le N$, $A_{\mathrm{Rick}} > 1$, $q \ge 1$, $p_1, p_2 \ge 0$)이면:
   $$((N * q : \mathbb{N}) : \mathbb{R})^{(n : \mathbb{R}) - 1 - \lambda}
     \;\le\; 8 B_{\mathrm{Rick}} \cdot 2^\lambda \cdot \frac{N}{N - k} \cdot \max(|u|, |v|)!$$
2. **$n = 2$ 연립 Pell 방정식 / 종수-1 곡선 무조건 유효 다항식 경계 ($k = 1$, $N \ge 1000$)**:
   $N (N - 1) q^2 - p_1^2 = u$, $N (N + 1) q^2 - p_2^2 = v$ ($q \ge 1$, $p_1, p_2 \ge 0$)인 모든 해에 대해
   $1 - \lambda > 0$이고
   $$((N * q : \mathbb{N}) : \mathbb{R})^{1 - \lambda}
     \;\le\; 8 B_{\mathrm{Rick}} \cdot 2^\lambda \cdot \frac{N}{N - 1} \cdot \max(|u|, |v|)!$$ -/
theorem effective_zeroBaker_simultaneous_pell_and_genusOne_bound :
    (∀ {n N k q p₁ p₂ : ℕ} {u v : ℤ}, 2 ≤ n → 1 ≤ k → 2 * k ≤ N → 1 ≤ q →
      1 < (27 * ((N : ℝ) - (k : ℝ)) ^ 2) / (16 * chudnovskyBase n * (k : ℝ) ^ 3) →
      ((N ^ (n - 1) * (N - k) : ℕ) : ℤ) * (q : ℤ) ^ n - (p₁ : ℤ) ^ n = u →
      ((N ^ (n - 1) * (N + k) : ℕ) : ℤ) * (q : ℤ) ^ n - (p₂ : ℤ) ^ n = v →
      let Δ : ℝ := chudnovskyBase n
      let A : ℝ := (27 * ((N : ℝ) - (k : ℝ)) ^ 2) / (16 * Δ * (k : ℝ) ^ 3)
      let B : ℝ := 54 * Δ * (N : ℝ)
      let lam : ℝ := Real.log B / Real.log A
      ((N * q : ℕ) : ℝ) ^ ((n : ℝ) - 1 - lam) ≤
        8 * B * (2 : ℝ) ^ lam * (((N : ℝ) / ((N : ℝ) - (k : ℝ))) * max |(u : ℝ)| |(v : ℝ)|)) ∧
    (∀ {N q p₁ p₂ : ℕ} {u v : ℤ}, 1000 ≤ N → 1 ≤ q →
      ((N * (N - 1) : ℕ) : ℤ) * (q : ℤ) ^ 2 - (p₁ : ℤ) ^ 2 = u →
      ((N * (N + 1) : ℕ) : ℤ) * (q : ℤ) ^ 2 - (p₂ : ℤ) ^ 2 = v →
      let Δ : ℝ := chudnovskyBase 2
      let A : ℝ := (27 * ((N : ℝ) - 1) ^ 2) / (16 * Δ * 1 ^ 3)
      let B : ℝ := 54 * Δ * (N : ℝ)
      let lam : ℝ := Real.log B / Real.log A
      0 < 1 - lam ∧
      ((N * q : ℕ) : ℝ) ^ (1 - lam) ≤
        8 * B * (2 : ℝ) ^ lam * (((N : ℝ) / ((N : ℝ) - 1)) * max |(u : ℝ)| |(v : ℝ)|)) := by
  have hgen : ∀ {n N k q p₁ p₂ : ℕ} {u v : ℤ}, 2 ≤ n → 1 ≤ k → 2 * k ≤ N → 1 ≤ q →
      1 < (27 * ((N : ℝ) - (k : ℝ)) ^ 2) / (16 * chudnovskyBase n * (k : ℝ) ^ 3) →
      ((N ^ (n - 1) * (N - k) : ℕ) : ℤ) * (q : ℤ) ^ n - (p₁ : ℤ) ^ n = u →
      ((N ^ (n - 1) * (N + k) : ℕ) : ℤ) * (q : ℤ) ^ n - (p₂ : ℤ) ^ n = v →
      let Δ : ℝ := chudnovskyBase n
      let A : ℝ := (27 * ((N : ℝ) - (k : ℝ)) ^ 2) / (16 * Δ * (k : ℝ) ^ 3)
      let B : ℝ := 54 * Δ * (N : ℝ)
      let lam : ℝ := Real.log B / Real.log A
      ((N * q : ℕ) : ℝ) ^ ((n : ℝ) - 1 - lam) ≤
        8 * B * (2 : ℝ) ^ lam * (((N : ℝ) / ((N : ℝ) - (k : ℝ))) * max |(u : ℝ)| |(v : ℝ)|) := by
    intro n N k q p₁ p₂ u v hn hk hkN hq hA_gt1 hu hv
    intro Δ A B lam
    have hN_pos : 0 < N := by omega
    have hNq_ge1 : 1 ≤ N * q := Nat.mul_pos hN_pos hq
    have hsim := effective_hermite_rickert_simultaneous_irrationality_measure.1 hn hk hkN hA_gt1
      hNq_ge1 (p₁ : ℤ) (p₂ : ℤ)
    set Q : ℝ := ((N * q : ℕ) : ℝ)
    set θ₁ : ℝ := (1 - (k : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / (n : ℝ))
    set θ₂ : ℝ := (1 + (k : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / (n : ℝ))
    have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hQ_pos : 0 < Q := by dsimp only [Q]; exact_mod_cast (by omega : 0 < N * q)
    have hNk_pos : 0 < (N : ℝ) - (k : ℝ) := by
      have h2kN : 2 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
      linarith
    have h1m_pos : 0 < 1 - (k : ℝ) / (N : ℝ) := by
      rw [show 1 - (k : ℝ) / (N : ℝ) = ((N : ℝ) - (k : ℝ)) / (N : ℝ) by field_simp [hN_rpos.ne']]
      exact div_pos hNk_pos hN_rpos
    have h1p_pos : 0 < 1 + (k : ℝ) / (N : ℝ) := by positivity
    -- Helper: for `α_val > 0`, `p ≥ 0`, `|α_val - p| * α_val^(n - 1) ≤ |α_val^n - p^n|`!
    have hpow_sep : ∀ (a_v p_v : ℝ), 0 < a_v → 0 ≤ p_v →
        |a_v - p_v| * a_v ^ (n - 1) ≤ |a_v ^ n - p_v ^ n| := by
      intro a_v p_v ha hp
      have hgeom : a_v ^ n - p_v ^ n = (a_v - p_v) * ∑ l ∈ Finset.range n, a_v ^ l * p_v ^ (n - 1 - l) := by
        rw [mul_comm (a_v - p_v)]; exact (geom_sum₂_mul a_v p_v n).symm
      rw [hgeom, abs_mul]
      have hsum_ge : a_v ^ (n - 1) ≤ ∑ l ∈ Finset.range n, a_v ^ l * p_v ^ (n - 1 - l) := by
        have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        have hsingle := Finset.single_le_sum (f := fun l => a_v ^ l * p_v ^ (n - 1 - l))
          (fun l _ => by positivity) hmem
        simpa [Nat.sub_self] using hsingle
      rw [abs_of_nonneg (le_trans (pow_nonneg ha.le _) hsum_ge)]
      exact mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
    have hθ1_pow : θ₁ ^ n = ((N : ℝ) - (k : ℝ)) / (N : ℝ) := by
      dsimp only [θ₁]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1m_pos.le,
        one_div_mul_cancel (by exact_mod_cast (by omega : n ≠ 0)), Real.rpow_one]
      field_simp [hN_rpos.ne']
    have hθ2_pow : θ₂ ^ n = ((N : ℝ) + (k : ℝ)) / (N : ℝ) := by
      dsimp only [θ₂]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1p_pos.le,
        one_div_mul_cancel (by exact_mod_cast (by omega : n ≠ 0)), Real.rpow_one]
      field_simp [hN_rpos.ne']
    have hθ1_n1 : ((N : ℝ) - (k : ℝ)) / (N : ℝ) ≤ θ₁ ^ (n - 1) := by
      have hle1 : θ₁ ≤ 1 := Real.rpow_le_one h1m_pos.le (by
        have : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
        linarith) (by positivity)
      calc ((N : ℝ) - (k : ℝ)) / (N : ℝ) = θ₁ ^ n := hθ1_pow.symm
        _ = θ₁ ^ (n - 1) * θ₁ := by conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        _ ≤ θ₁ ^ (n - 1) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = θ₁ ^ (n - 1) := mul_one _
    have hθ2_n1 : ((N : ℝ) - (k : ℝ)) / (N : ℝ) ≤ θ₂ ^ (n - 1) := by
      have hge1 : 1 ≤ θ₂ := Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) by positivity]) (by positivity)
      have h1_le : 1 ≤ θ₂ ^ (n - 1) := one_le_pow₀ hge1
      have hle1 : ((N : ℝ) - (k : ℝ)) / (N : ℝ) ≤ 1 := by rw [div_le_one hN_rpos]; linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
      exact le_trans hle1 h1_le
    -- Upper bound `|Q*θ₁ - p₁|` and `|Q*θ₂ - p₂|`!
    have hQθ1_pow : (Q * θ₁) ^ n - (p₁ : ℝ) ^ n = (u : ℝ) := by
      have huR : ((N ^ (n - 1) * (N - k) : ℕ) : ℝ) * (q : ℝ) ^ n - (p₁ : ℝ) ^ n = (u : ℝ) := by
        exact_mod_cast hu
      rw [← huR, mul_pow, hθ1_pow]
      dsimp only [Q]
      rw [Nat.cast_mul, mul_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : k ≤ N)]
      have hNsplit : (N : ℝ) ^ n = (N : ℝ) ^ (n - 1) * (N : ℝ) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [hNsplit]
      field_simp [hN_rpos.ne']
    have hQθ2_pow : (Q * θ₂) ^ n - (p₂ : ℝ) ^ n = (v : ℝ) := by
      have hvR : ((N ^ (n - 1) * (N + k) : ℕ) : ℝ) * (q : ℝ) ^ n - (p₂ : ℝ) ^ n = (v : ℝ) := by
        exact_mod_cast hv
      rw [← hvR, mul_pow, hθ2_pow]
      dsimp only [Q]
      rw [Nat.cast_mul, mul_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_add]
      have hNsplit : (N : ℝ) ^ n = (N : ℝ) ^ (n - 1) * (N : ℝ) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [hNsplit]
      field_simp [hN_rpos.ne']
    have hbd1 : |Q * θ₁ - (p₁ : ℝ)| ≤ ((N : ℝ) / ((N : ℝ) - (k : ℝ))) * |(u : ℝ)| / Q ^ (n - 1) := by
      have h1 := hpow_sep (Q * θ₁) (p₁ : ℝ) (mul_pos hQ_pos (Real.rpow_pos_of_pos h1m_pos _)) (Nat.cast_nonneg p₁)
      rw [hQθ1_pow, mul_pow] at h1
      have h2 : |Q * θ₁ - (p₁ : ℝ)| * (Q ^ (n - 1) * (((N : ℝ) - (k : ℝ)) / (N : ℝ))) ≤ |(u : ℝ)| := by
        refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ1_n1 (pow_nonneg hQ_pos.le _)) (abs_nonneg _)) h1
      rw [le_div_iff₀ (pow_pos hQ_pos _)]
      have h3 : |Q * θ₁ - (p₁ : ℝ)| * Q ^ (n - 1) * (((N : ℝ) - (k : ℝ)) / (N : ℝ)) ≤ |(u : ℝ)| := by linarith
      have hdiv_pos : 0 < ((N : ℝ) - (k : ℝ)) / (N : ℝ) := div_pos hNk_pos hN_rpos
      have h4 := (le_div_iff₀ hdiv_pos).mpr h3
      rw [div_div_eq_mul_div, mul_comm |(u : ℝ)|, mul_div_right_comm] at h4
      exact h4
    have hbd2 : |Q * θ₂ - (p₂ : ℝ)| ≤ ((N : ℝ) / ((N : ℝ) - (k : ℝ))) * |(v : ℝ)| / Q ^ (n - 1) := by
      have h1 := hpow_sep (Q * θ₂) (p₂ : ℝ) (mul_pos hQ_pos (Real.rpow_pos_of_pos h1p_pos _)) (Nat.cast_nonneg p₂)
      rw [hQθ2_pow, mul_pow] at h1
      have h2 : |Q * θ₂ - (p₂ : ℝ)| * (Q ^ (n - 1) * (((N : ℝ) - (k : ℝ)) / (N : ℝ))) ≤ |(v : ℝ)| := by
        refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ2_n1 (pow_nonneg hQ_pos.le _)) (abs_nonneg _)) h1
      rw [le_div_iff₀ (pow_pos hQ_pos _)]
      have h3 : |Q * θ₂ - (p₂ : ℝ)| * Q ^ (n - 1) * (((N : ℝ) - (k : ℝ)) / (N : ℝ)) ≤ |(v : ℝ)| := by linarith
      have hdiv_pos : 0 < ((N : ℝ) - (k : ℝ)) / (N : ℝ) := div_pos hNk_pos hN_rpos
      have h4 := (le_div_iff₀ hdiv_pos).mpr h3
      rw [div_div_eq_mul_div, mul_comm |(v : ℝ)|, mul_div_right_comm] at h4
      exact h4
    have hmax_le : max |Q * θ₁ - (p₁ : ℝ)| |Q * θ₂ - (p₂ : ℝ)| ≤
        (((N : ℝ) / ((N : ℝ) - (k : ℝ))) * max |(u : ℝ)| |(v : ℝ)|) / Q ^ (n - 1) := by
      apply max_le
      · refine le_trans hbd1 ?_
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (div_pos hN_rpos hNk_pos).le) (pow_nonneg hQ_pos.le _)
      · refine le_trans hbd2 ?_
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (div_pos hN_rpos hNk_pos).le) (pow_nonneg hQ_pos.le _)
    have hcomb : 1 / (8 * B * (2 : ℝ) ^ lam) * Q ^ (-lam) ≤
        (((N : ℝ) / ((N : ℝ) - (k : ℝ))) * max |(u : ℝ)| |(v : ℝ)|) / Q ^ (n - 1) :=
      le_trans hsim hmax_le
    have hB_pos : 0 < B := by dsimp only [B]; have := chudnovskyBase_pos (by omega : 1 ≤ n); positivity
    have hden_pos : 0 < 8 * B * (2 : ℝ) ^ lam := by positivity
    have hQn1_eq : Q ^ ((n : ℝ) - 1 - lam) = Q ^ (-lam) * Q ^ (n - 1) := by
      rw [← Real.rpow_natCast Q (n - 1), ← Real.rpow_add hQ_pos, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      congr 1; ring
    rw [hQn1_eq]
    have h1 : Q ^ (-lam) * Q ^ (n - 1) / (8 * B * (2 : ℝ) ^ lam) ≤
        ((N : ℝ) / ((N : ℝ) - (k : ℝ))) * max |(u : ℝ)| |(v : ℝ)| := by
      have hmul := mul_le_mul_of_nonneg_right hcomb (pow_pos hQ_pos (n - 1)).le
      rw [div_mul_cancel₀ _ (pow_pos hQ_pos (n - 1)).ne'] at hmul
      linarith [show 1 / (8 * B * (2 : ℝ) ^ lam) * Q ^ (-lam) * Q ^ (n - 1) =
        Q ^ (-lam) * Q ^ (n - 1) / (8 * B * (2 : ℝ) ^ lam) by ring]
    have h2 := (div_le_iff₀ hden_pos).mp h1
    linarith
  refine ⟨hgen, ?_⟩
  intro N q p₁ p₂ u v hN hq hu hv Δ A B lam
  have h1000 := effective_hermite_rickert_simultaneous_irrationality_measure.2 hN
  refine ⟨sub_pos.mpr h1000.2, ?_⟩
  have hA1 : 1 < (27 * ((N : ℝ) - ((1 : ℕ) : ℝ)) ^ 2) / (16 * chudnovskyBase 2 * ((1 : ℕ) : ℝ) ^ 3) := by
    simpa using h1000.1
  have hinst := hgen (n := 2) (N := N) (k := 1) (q := q) (p₁ := p₁) (p₂ := p₂) (u := u) (v := v)
    (by omega) le_rfl (by omega) hq hA1 (by simpa using hu) (by simpa using hv)
  dsimp only [Δ, A, B, lam] at hinst ⊢
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  simpa [h21] using hinst

end AbcResearch.HermiteRickertSimultaneousPadeAndZeroBakerPellElliptic

