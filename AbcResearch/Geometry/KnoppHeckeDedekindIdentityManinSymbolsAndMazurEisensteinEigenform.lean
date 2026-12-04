import AbcResearch.Geometry.DedekindReciprocityRademacherCocycleAndMazurEisensteinQuotient

/-!
# 모듈 108: 1783 Raabe 분배 공식, 1980 Knopp–Petersson 데데킨트–헤케 항등식,
# 1972 Manin 모듈러 심볼, 그리고 1977 Mazur 아이젠슈타인 헤케 고유형식 정리

모듈 107(`DedekindReciprocityRademacherCocycleAndMazurEisensteinQuotient`, `.trace` 57 KB)의
순수 정수·유리수 데데킨트–라데마허–마주르 기반 위에, 복소해석학·리만곡면·모듈러 형식 해석론을
**단 한 줄도 사용하지 않고** 다음 다섯 개의 핵심 구조를 무조건적으로(무-`sorry`, 표준 공리만)
형식화한다:

1. **1783 Joseph Ludwig Raabe 톱니 분배 공식 & 데데킨트 합 척도 불변성**
   (`raabe_sawtooth_distribution_and_dedekind_scaling_invariance`):
   모든 $m \ge 1$, $x \in \mathbb{Q}$에서
   $$\sum_{j = 0}^{m - 1} \bigl(\!\bigl(x + \tfrac{j}{m}\bigr)\!\bigr) = ((m x)),$$
   그리고 모든 $m, k \ge 1$, $h \in \mathbb{Z}$에서 $s(m h, m k) = s(h, k)$.

2. **1980 Marvin Knopp – 1950 Hans Petersson 정확한 데데킨트–헤케 항등식**
   (`knopp_petersson_dedekind_hecke_prime_identity`):
   서로소 조건 없이 모든 소수 $\ell$, 모든 $h \in \mathbb{Z}$, 모든 $k \ge 1$에서
   $$s(\ell h, k) + \sum_{j = 0}^{\ell - 1} s(h + j k, \ell k) = (\ell + 1) s(h, k).$$

3. **순수 대수적 헤케 연산자 $T_\ell$과 라데마허–마주르–데데킨트 정확한 정수 고유형식 정리**
   (`rademacher_phi_and_mazur_dedekind_exact_hecke_eigenform`):
   - $\mathrm{SL}_2(\mathbb{Z})$ 및 $\Gamma_0(N)$ ($\ell \nmid N$) 위의 $\ell + 1$개 헤케 잉여류 대표원
     $\alpha_0 = \begin{pmatrix}\ell & 0 \\ 0 & 1\end{pmatrix}$, $\alpha_{j+1} = \begin{pmatrix}1 & j \\ 0 & \ell\end{pmatrix}$
     ($0 \le j < \ell$)에 대한 명시적 얽힘 분해 $\alpha_i \gamma = \gamma_i \alpha_{\pi_\gamma(i)}$와
     코사이클 군 준동형 함자성 $(T_\ell \phi)(\gamma \delta) = (T_\ell \phi)(\gamma) + (T_\ell \phi)(\delta)$;
   - $\mathrm{SL}_2(\mathbb{Z})$ 전역에서의 정확한 정수 항등식
     $\sum_{i = 0}^{\ell} \Phi_{\mathbb{Z}}(\gamma_i) = (\ell + 1)\Phi_{\mathbb{Z}}(\gamma)$;
   - 합성수 포함 모든 $N \ge 1$, $\ell \nmid N$인 모든 소수 $\ell$, 모든 $\gamma \in \Gamma_0(N)$에 대한
     **정확한 $\mathbb{Z}$ 위 헤케 고유치 정리**:
     $$(T_\ell D_N)(\gamma) = \sum_{i = 0}^{\ell} D_N(\gamma_i) = (\ell + 1) D_N(\gamma).$$

4. **Atkin–Lehner 대합 $W_N$과 복소켤레 대합 $\iota$의 정확한 $(-1)$-고유공간**
   (`mazur_dedekind_atkin_lehner_and_complex_conjugation_eigenspaces`):
   모든 $N \ge 1$, 모든 $\gamma \in \Gamma_0(N)$에서
   $$D_N(W_N(\gamma)) = -D_N(\gamma), \qquad D_N(\iota(\gamma)) = -D_N(\gamma).$$

5. **1972 Yuri Manin 모듈러 심볼 관계식, $b = 1$ 폐형식, 그리고 1977 Mazur 아이젠슈타인 이데알 소멸 정리**
   (`manin_modular_symbol_relations_and_mazur_eisenstein_ideal_annihilation`):
   - 모든 $p \ge 5$, $a d = p + 1$에서 $D_p\begin{pmatrix}a & 1 \\ p & d\end{pmatrix} = -2(a + d - 3)$;
   - 모든 소수 $p \ge 5$에 대해 $\mathbb{P}^1(\mathbb{Z}/p\mathbb{Z})$ 위의 명시적 마닌 모듈러 심볼
     $\xi_p(u, v) \in \mathbb{Z}/n_p\mathbb{Z}$가 사영 불변성, 첨점 소멸,
     **마닌 2항 $S$-관계식** $\xi_p(u, v) + \xi_p(v, -u) = 0$,
     **마닌 3항 $ST$-관계식** $\xi_p(u, v) + \xi_p(v, -(u+v)) + \xi_p(-(u+v), u) = 0$을 모두 만족;
   - 모든 소수 $p \ge 11,\ p \ne 13$에 대해 $\xi_p \ne 0$이며, 축약 마주르 준동형
     $\widetilde{D}_p : \Gamma_0(p) \to \mathbb{Z}/n_p\mathbb{Z}$가 0이 아니면서
     아이젠슈타인 이데알 $\mathcal{I}_p = \langle T_\ell - (\ell + 1)\ (\ell \ne p),\; W_p + 1,\; \iota + 1\rangle$에 의해
     동시에 소멸됨을 증명한다.
-/

namespace AbcResearch.KnoppHeckeDedekindIdentityManinSymbolsAndMazurEisensteinEigenform

open AbcResearch.DedekindReciprocityRademacherCocycleAndMazurEisensteinQuotient

/-! ## 제1부: 1783 Raabe 톱니 분배 공식과 데데킨트 합 척도 불변성 -/

private lemma sum_range_nat_rat (m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℚ)) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

private lemma sawtooth_zero_eq : sawtooth 0 = 0 := by
  have h := sawtooth_int 0
  simpa using h

private lemma sum_range_sawtooth_div_self (m : ℕ) (hm : 1 ≤ m) :
    (∑ r ∈ Finset.range m, sawtooth ((r : ℚ) / (m : ℚ))) = 0 := by
  have hm_pos : 0 < m := by omega
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have hsplit : (∑ r ∈ Finset.range m, sawtooth ((r : ℚ) / (m : ℚ))) =
      sawtooth ((0 : ℕ) / (m : ℚ)) + ∑ r ∈ Finset.Ico 1 m, sawtooth ((r : ℚ) / (m : ℚ)) := by
    have h0 : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr hm_pos
    rw [← Finset.add_sum_erase _ _ h0]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hsplit]
  have hzero : sawtooth (((0 : ℕ) : ℚ) / (m : ℚ)) = 0 := by
    simp [sawtooth_zero_eq]
  rw [hzero, zero_add]
  have hterm : ∀ r ∈ Finset.Ico 1 m,
      sawtooth ((r : ℚ) / (m : ℚ)) = (r : ℚ) / (m : ℚ) - 1 / 2 := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hrm : r < m := (Finset.mem_Ico.mp hr).2
    have hnd : ¬ m ∣ r := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have hs := sawtooth_nat_div hm_pos hnd
    rw [Nat.div_eq_of_lt hrm, Nat.cast_zero, sub_zero] at hs
    exact hs
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hsum_Ico : (∑ r ∈ Finset.Ico 1 m, (r : ℚ)) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
    have h0 : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr hm_pos
    have h1 := sum_range_nat_rat m
    rw [← Finset.add_sum_erase _ _ h0, Nat.cast_zero, zero_add] at h1
    have heq : (Finset.range m).erase 0 = Finset.Ico 1 m := by
      ext x; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
    rwa [heq] at h1
  rw [hsum_Ico, Nat.cast_sub hm, Nat.cast_one]
  field_simp [hmQ]; ring

private lemma sum_range_sawtooth_add_int_div (m : ℕ) (hm : 1 ≤ m) (n : ℤ) :
    (∑ j ∈ Finset.range m, sawtooth (((n + (j : ℤ) : ℤ) : ℚ) / (m : ℚ))) = 0 := by
  have hm_pos : 0 < m := by omega
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have hmod_eq : ∀ j ∈ Finset.range m,
      sawtooth (((n + (j : ℤ) : ℤ) : ℚ) / (m : ℚ)) =
        sawtooth (((((n + (j : ℤ)) % (m : ℤ)).toNat : ℕ) : ℚ) / (m : ℚ)) := by
    intro j _
    set r : ℕ := ((n + (j : ℤ)) % (m : ℤ)).toNat
    have hr_eq : (r : ℤ) = (n + (j : ℤ)) % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')
    have hdiv := Int.mul_ediv_add_emod (n + (j : ℤ)) (m : ℤ)
    rw [← hr_eq] at hdiv
    set q : ℤ := (n + (j : ℤ)) / (m : ℤ)
    have hQ : (((n + (j : ℤ) : ℤ) : ℚ) / (m : ℚ)) =
        ((r : ℚ) / (m : ℚ)) + (q : ℚ) := by
      have hc := congrArg (Int.cast (R := ℚ)) hdiv.symm
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hc ⊢
      rw [hc]; field_simp [hmQ]; ring
    rw [hQ, sawtooth_add_int]
  rw [Finset.sum_congr rfl hmod_eq]
  have hbij : (∑ j ∈ Finset.range m, sawtooth (((((n + (j : ℤ)) % (m : ℤ)).toNat : ℕ) : ℚ) / (m : ℚ))) =
      ∑ r ∈ Finset.range m, sawtooth ((r : ℚ) / (m : ℚ)) := by
    refine Finset.sum_bij (fun j _ => ((n + (j : ℤ)) % (m : ℤ)).toNat) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j _
      rw [Finset.mem_range]
      have hnn := Int.emod_nonneg (n + (j : ℤ)) hmZ.ne'
      have hlt := Int.emod_lt_of_pos (n + (j : ℤ)) hmZ
      omega
    · intro j₁ hj₁ j₂ hj₂ hEq
      have hj₁_lt : j₁ < m := Finset.mem_range.mp hj₁
      have hj₂_lt : j₂ < m := Finset.mem_range.mp hj₂
      have hnn₁ := Int.emod_nonneg (n + (j₁ : ℤ)) hmZ.ne'
      have hnn₂ := Int.emod_nonneg (n + (j₂ : ℤ)) hmZ.ne'
      have hZ : (n + (j₁ : ℤ)) % (m : ℤ) = (n + (j₂ : ℤ)) % (m : ℤ) := by
        have h1 := Int.toNat_of_nonneg hnn₁
        have h2 := Int.toNat_of_nonneg hnn₂
        omega
      have hdvd : (m : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) := by
        have hsub : (n + (j₁ : ℤ)) - (n + (j₂ : ℤ)) = (j₁ : ℤ) - (j₂ : ℤ) := by ring
        rw [← hsub]
        exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hZ, sub_self, Int.zero_emod])
      rcases hdvd with ⟨t, ht⟩
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero] at ht; omega
    · intro r hr
      have hr_lt : r < m := Finset.mem_range.mp hr
      set j : ℕ := (((r : ℤ) - n) % (m : ℤ)).toNat
      have hnn := Int.emod_nonneg ((r : ℤ) - n) hmZ.ne'
      have hlt := Int.emod_lt_of_pos ((r : ℤ) - n) hmZ
      have hj_eq : (j : ℤ) = ((r : ℤ) - n) % (m : ℤ) := Int.toNat_of_nonneg hnn
      refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
      have hmod : (n + (j : ℤ)) % (m : ℤ) = (r : ℤ) := by
        rw [hj_eq, Int.add_emod, Int.emod_emod, ← Int.add_emod, add_sub_cancel,
          Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr_lt)]
      rw [hmod]; exact Int.toNat_natCast r
  rw [hbij]
  exact sum_range_sawtooth_div_self m hm

/-- **1783 Raabe 톱니 분배 공식**: 모든 $m \ge 1$과 모든 $x \in \mathbb{Q}$에 대해
    $$\sum_{j = 0}^{m - 1} \bigl(\!\bigl(x + \tfrac{j}{m}\bigr)\!\bigr) = ((m x)).$$ -/
lemma raabe_sawtooth_distribution (m : ℕ) (hm : 1 ≤ m) (x : ℚ) :
    (∑ j ∈ Finset.range m, sawtooth (x + (j : ℚ) / (m : ℚ))) = sawtooth ((m : ℚ) * x) := by
  have hm_pos : 0 < m := by omega
  have hmQ_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm_pos
  have hmQ : (m : ℚ) ≠ 0 := hmQ_pos.ne'
  by_cases hint : ∃ n : ℤ, (m : ℚ) * x = (n : ℚ)
  · rcases hint with ⟨n, hn⟩
    rw [hn, sawtooth_int]
    have hx : x = (n : ℚ) / (m : ℚ) := by
      field_simp [hmQ]; linarith
    have hterm : ∀ j ∈ Finset.range m,
        sawtooth (x + (j : ℚ) / (m : ℚ)) = sawtooth (((n + (j : ℤ) : ℤ) : ℚ) / (m : ℚ)) := by
      intro j _
      rw [hx]; congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hterm]
    exact sum_range_sawtooth_add_int_div m hm n
  · -- Non-integer case: `m * x ∉ ℤ`, so `x + j / m ∉ ℤ` for all `j`.
    set q : ℤ := ⌊x⌋
    set θ : ℚ := x - (q : ℚ)
    have hθ_nn : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le x)
    have hθ_lt : θ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
    set k : ℤ := ⌊(m : ℚ) * θ⌋
    have hk_nn : 0 ≤ k := Int.floor_nonneg.mpr (mul_nonneg hmQ_pos.le hθ_nn)
    have hk_lt_m : k < (m : ℤ) := by
      have h1 : (m : ℚ) * θ < (m : ℚ) := by nlinarith
      have h2 : (k : ℚ) < (m : ℚ) := lt_of_le_of_lt (Int.floor_le _) h1
      exact_mod_cast h2
    set kN : ℕ := k.toNat
    have hkN_eq : (kN : ℤ) = k := Int.toNat_of_nonneg hk_nn
    have hkN_lt : kN < m := by omega
    have hk_le : (k : ℚ) ≤ (m : ℚ) * θ := Int.floor_le _
    have hk_gt : (m : ℚ) * θ < (k : ℚ) + 1 := Int.lt_floor_add_one _
    -- Floor of `m * x` is `m * q + k`
    have hfl_mx : ⌊(m : ℚ) * x⌋ = (m : ℤ) * q + k := by
      rw [Int.floor_eq_iff]
      have hmx : (m : ℚ) * x = (m : ℚ) * (q : ℚ) + (m : ℚ) * θ := by dsimp [θ]; ring
      push_cast; rw [hmx]; constructor <;> linarith
    have hsaw_mx : sawtooth ((m : ℚ) * x) = (m : ℚ) * x - ((m : ℤ) * q + k : ℤ) - 1 / 2 := by
      unfold sawtooth
      have hden : ((m : ℚ) * x).den ≠ 1 := fun h => hint ((rat_den_eq_one_iff_exists_int _).mp h)
      rw [if_neg hden, hfl_mx]
    -- For each `j < m`, `x + j / m` is not an integer and its floor is `q` (for `j < m - kN`) or `q + 1` (for `j ≥ m - kN`).
    have hnotint : ∀ j : ℕ, (x + (j : ℚ) / (m : ℚ)).den ≠ 1 := by
      intro j hden
      rcases (rat_den_eq_one_iff_exists_int _).mp hden with ⟨n, hn⟩
      refine hint ⟨(m : ℤ) * n - (j : ℤ), ?_⟩
      push_cast
      have h1 : (m : ℚ) * (x + (j : ℚ) / (m : ℚ)) = (m : ℚ) * (n : ℚ) := by rw [hn]
      have h2 : (m : ℚ) * ((j : ℚ) / (m : ℚ)) = (j : ℚ) := mul_div_cancel₀ _ hmQ
      linarith
    have hterm : ∀ j ∈ Finset.range m,
        sawtooth (x + (j : ℚ) / (m : ℚ)) =
          x + (j : ℚ) / (m : ℚ) - (q : ℚ) - 1 / 2 - (if j < m - kN then (0 : ℚ) else 1) := by
      intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      unfold sawtooth
      rw [if_neg (hnotint j)]
      split_ifs with hlt
      · have hfl : ⌊x + (j : ℚ) / (m : ℚ)⌋ = q := by
          rw [Int.floor_eq_iff]
          have hjm_le : (j : ℚ) + 1 ≤ (m : ℚ) - (k : ℚ) := by
            have : j + 1 + kN ≤ m := by omega
            have hQ : (j : ℚ) + 1 + (kN : ℚ) ≤ (m : ℚ) := by exact_mod_cast this
            have hkQ : (kN : ℚ) = (k : ℚ) := by exact_mod_cast hkN_eq
            linarith
          have hdiv_lt : θ + (j : ℚ) / (m : ℚ) < 1 := by
            have hmul : (m : ℚ) * (θ + (j : ℚ) / (m : ℚ)) = (m : ℚ) * θ + (j : ℚ) := by
              field_simp [hmQ]
            nlinarith
          have hdiv_nn : (0 : ℚ) ≤ θ + (j : ℚ) / (m : ℚ) := by positivity
          dsimp [θ] at hdiv_nn hdiv_lt
          constructor <;> linarith
        rw [hfl]; ring
      · have hfl : ⌊x + (j : ℚ) / (m : ℚ)⌋ = q + 1 := by
          rw [Int.floor_eq_iff]
          have hjm_ge : (m : ℚ) - (k : ℚ) ≤ (j : ℚ) := by
            have : m ≤ j + kN := by omega
            have hQ : (m : ℚ) ≤ (j : ℚ) + (kN : ℚ) := by exact_mod_cast this
            have hkQ : (kN : ℚ) = (k : ℚ) := by exact_mod_cast hkN_eq
            linarith
          have hdiv_ge : 1 ≤ θ + (j : ℚ) / (m : ℚ) := by
            have hmul : (m : ℚ) * (θ + (j : ℚ) / (m : ℚ)) = (m : ℚ) * θ + (j : ℚ) := by
              field_simp [hmQ]
            nlinarith
          have hj_lt : (j : ℚ) / (m : ℚ) < 1 := by
            rw [div_lt_one hmQ_pos]; exact_mod_cast hjm
          dsimp [θ] at hdiv_ge hθ_lt
          push_cast; constructor <;> linarith
        rw [hfl]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, hsaw_mx]
    -- Compute the indicator sum: `∑ j ∈ range m, (if j < m - kN then 0 else 1) = kN`
    have hind : (∑ j ∈ Finset.range m, (if j < m - kN then (0 : ℚ) else 1)) = (k : ℚ) := by
      have hm_eq : m = (m - kN) + kN := by omega
      have hsplit : (∑ j ∈ Finset.range m, (if j < m - kN then (0 : ℚ) else 1)) =
          (∑ j ∈ Finset.range (m - kN), (if j < m - kN then (0 : ℚ) else 1)) +
          (∑ j ∈ Finset.range kN, (if m - kN + j < m - kN then (0 : ℚ) else 1)) := by
        conv_lhs => arg 1; rw [hm_eq]
        exact Finset.sum_range_add (fun j => if j < m - kN then (0 : ℚ) else 1) (m - kN) kN
      rw [hsplit]
      have h1 : (∑ j ∈ Finset.range (m - kN), (if j < m - kN then (0 : ℚ) else 1)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [if_pos (Finset.mem_range.mp hj)]
      have h2 : (∑ j ∈ Finset.range kN, (if m - kN + j < m - kN then (0 : ℚ) else 1)) = (kN : ℚ) := by
        have hite : ∀ j ∈ Finset.range kN, (if m - kN + j < m - kN then (0 : ℚ) else 1) = 1 := by
          intro j _; rw [if_neg (by omega)]
        rw [Finset.sum_congr rfl hite, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [h1, zero_add, h2]
      exact_mod_cast hkN_eq
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hind, ← Finset.sum_div, sum_range_nat_rat m, Finset.sum_const, Finset.sum_const, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    push_cast; field_simp [hmQ]; ring

private lemma dedekindSum_eq_sum_range (h : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    dedekindSum h k =
      ∑ r ∈ Finset.range k, sawtooth ((r : ℚ) / (k : ℚ)) * sawtooth ((h : ℚ) * (r : ℚ) / (k : ℚ)) := by
  unfold dedekindSum
  have hk_pos : 0 < k := by omega
  have h0 : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr hk_pos
  rw [← Finset.add_sum_erase _ _ h0]
  have hzero : sawtooth (((0 : ℕ) : ℚ) / (k : ℚ)) * sawtooth ((h : ℚ) * ((0 : ℕ) : ℚ) / (k : ℚ)) = 0 := by
    simp [sawtooth_zero_eq]
  rw [hzero, zero_add]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x; simp only [Finset.mem_Ico, Finset.mem_erase, Finset.mem_range]; omega

private lemma sum_range_mul_eq (m k : ℕ) (f : ℕ → ℚ) :
    (∑ r ∈ Finset.range (m * k), f r) =
      ∑ t ∈ Finset.range k, ∑ q ∈ Finset.range m, f (t + q * k) := by
  rw [Finset.sum_comm]
  induction m with
  | zero => simp
  | succ n ih =>
    have hmul : (n + 1) * k = n * k + k := by ring
    rw [hmul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1; ring

/-- **데데킨트 합 척도 불변성**: 모든 $m, k \ge 1$과 $h \in \mathbb{Z}$에서 $s(m h, m k) = s(h, k)$. -/
lemma dedekindSum_mul_scale (m : ℕ) (hm : 1 ≤ m) (h : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    dedekindSum ((m : ℤ) * h) (m * k) = dedekindSum h k := by
  have hm_pos : 0 < m := by omega
  have hk_pos : 0 < k := by omega
  have hmk_pos : 1 ≤ m * k := Nat.mul_pos hm_pos hk_pos
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk_pos.ne'
  rw [dedekindSum_eq_sum_range _ _ hmk_pos, dedekindSum_eq_sum_range _ _ hk, sum_range_mul_eq]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hinner : ∀ q ∈ Finset.range m,
      sawtooth (((t + q * k : ℕ) : ℚ) / ((m * k : ℕ) : ℚ)) *
          sawtooth ((((m : ℤ) * h : ℤ) : ℚ) * ((t + q * k : ℕ) : ℚ) / ((m * k : ℕ) : ℚ)) =
        sawtooth ((t : ℚ) / ((m * k : ℕ) : ℚ) + (q : ℚ) / (m : ℚ)) *
          sawtooth ((h : ℚ) * (t : ℚ) / (k : ℚ)) := by
    intro q _
    congr 1
    · congr 1; push_cast; field_simp [hmQ, hkQ]
    · have heq : ((((m : ℤ) * h : ℤ) : ℚ) * ((t + q * k : ℕ) : ℚ) / ((m * k : ℕ) : ℚ)) =
          (h : ℚ) * (t : ℚ) / (k : ℚ) + ((h * (q : ℤ) : ℤ) : ℚ) := by
        push_cast; field_simp [hmQ, hkQ]
      rw [heq, sawtooth_add_int]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, raabe_sawtooth_distribution m hm]
  congr 2
  push_cast; field_simp [hmQ, hkQ]

/-- **정리 108.1 (`raabe_sawtooth_distribution_and_dedekind_scaling_invariance`)**:
1783 Raabe 톱니 분배 공식 $\sum_{j=0}^{m-1} ((x + j/m)) = ((m x))$와
데데킨트 합 척도 불변성 $s(m h, m k) = s(h, k)$의 무조건 결합 정리. -/
theorem raabe_sawtooth_distribution_and_dedekind_scaling_invariance :
    (∀ (m : ℕ), 1 ≤ m → ∀ x : ℚ,
      (∑ j ∈ Finset.range m, sawtooth (x + (j : ℚ) / (m : ℚ))) = sawtooth ((m : ℚ) * x)) ∧
    (∀ (m k : ℕ), 1 ≤ m → 1 ≤ k → ∀ h : ℤ,
      dedekindSum ((m : ℤ) * h) (m * k) = dedekindSum h k) :=
  ⟨fun m hm x => raabe_sawtooth_distribution m hm x,
   fun m k hm hk h => dedekindSum_mul_scale m hm h k hk⟩

/-! ## 제2부: 1980 Knopp–Petersson 정확한 데데킨트–헤케 항등식 -/

private lemma sum_range_coprime_mul_bij {r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hcop : Nat.Coprime r ℓ) (f : ℕ → ℚ) :
    (∑ j ∈ Finset.range ℓ, f ((j * r) % ℓ)) = ∑ s ∈ Finset.range ℓ, f s := by
  have hℓ_pos : 0 < ℓ := by omega
  refine Finset.sum_bij (fun j _ => (j * r) % ℓ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hℓ_pos)
  · intro j₁ hj₁ j₂ hj₂ hEq
    have hj₁_lt : j₁ < ℓ := Finset.mem_range.mp hj₁
    have hj₂_lt : j₂ < ℓ := Finset.mem_range.mp hj₂
    have hdvd : (ℓ : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) * (r : ℤ) := by
      have h1 : ((j₁ * r : ℕ) : ℤ) % (ℓ : ℤ) = ((j₂ * r : ℕ) : ℤ) % (ℓ : ℤ) := by
        exact_mod_cast hEq
      have h2 : (((j₁ * r : ℕ) : ℤ) - ((j₂ * r : ℕ) : ℤ)) % (ℓ : ℤ) = 0 := by
        rw [Int.sub_emod, h1, sub_self, Int.zero_emod]
      have h3 : (ℓ : ℤ) ∣ ((j₁ * r : ℕ) : ℤ) - ((j₂ * r : ℕ) : ℤ) := Int.dvd_of_emod_eq_zero h2
      simpa [sub_mul] using h3
    have hdvd_diff : (ℓ : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) := by
      have hcopZ : IsCoprime (ℓ : ℤ) (r : ℤ) :=
        (Nat.isCoprime_iff_coprime.mpr hcop.symm)
      exact hcopZ.dvd_of_dvd_mul_right hdvd
    rcases hdvd_diff with ⟨t, ht⟩
    have ht0 : t = 0 := by nlinarith
    rw [ht0, mul_zero] at ht; omega
  · intro s hs
    have hs_lt : s < ℓ := Finset.mem_range.mp hs
    set rinv : ℕ := ((Nat.gcdA r ℓ % (ℓ : ℤ) + (ℓ : ℤ)) % (ℓ : ℤ)).toNat
    have hrinv_mod : (rinv * r) % ℓ = 1 % ℓ := by
      have hbez : (r : ℤ) * Nat.gcdA r ℓ + (ℓ : ℤ) * Nat.gcdB r ℓ = 1 := by
        have := Nat.gcd_eq_gcd_ab r ℓ; rw [hcop.gcd_eq_one, Nat.cast_one] at this; linarith
      have hnn := Int.emod_nonneg (Nat.gcdA r ℓ % (ℓ : ℤ) + (ℓ : ℤ)) (by exact_mod_cast hℓ_pos.ne' : (ℓ : ℤ) ≠ 0)
      have hcast : (rinv : ℤ) = (Nat.gcdA r ℓ % (ℓ : ℤ) + (ℓ : ℤ)) % (ℓ : ℤ) := Int.toNat_of_nonneg hnn
      have hcong : ((rinv : ℤ) * (r : ℤ)) % (ℓ : ℤ) = 1 % (ℓ : ℤ) := by
        rw [hcast, Int.mul_emod, Int.emod_emod, Int.add_emod, Int.emod_self, add_zero, Int.emod_emod,
          Int.emod_emod, ← Int.mul_emod]
        have h1 : Nat.gcdA r ℓ * (r : ℤ) = 1 + (-Nat.gcdB r ℓ) * (ℓ : ℤ) := by linarith
        rw [h1, Int.add_mul_emod_self_right]
      exact_mod_cast hcong
    set j : ℕ := (s * rinv) % ℓ
    refine ⟨j, Finset.mem_range.mpr (Nat.mod_lt _ hℓ_pos), ?_⟩
    calc ((s * rinv) % ℓ * r) % ℓ
        = ((s * rinv) * r) % ℓ := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (s * (rinv * r)) % ℓ := by rw [mul_assoc]
      _ = (s * ((rinv * r) % ℓ)) % ℓ := by rw [Nat.mul_mod, ← Nat.mod_mod (rinv * r) ℓ, ← Nat.mul_mod, Nat.mod_mod]
      _ = (s * (1 % ℓ)) % ℓ := by rw [hrinv_mod]
      _ = (s * 1) % ℓ := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = s := by rw [mul_one, Nat.mod_eq_of_lt hs_lt]

/-- **정리 108.2 (`knopp_petersson_dedekind_hecke_prime_identity`)**:
1980 Marvin Knopp – 1950 Hans Petersson의 정확한 데데킨트–헤케 항등식.
서로소 조건 없이 모든 소수 $\ell$, 모든 $h \in \mathbb{Z}$, 모든 $k \ge 1$에 대해
$$s(\ell h, k) + \sum_{j = 0}^{\ell - 1} s(h + j k, \ell k) = (\ell + 1) s(h, k).$$ -/
theorem knopp_petersson_dedekind_hecke_prime_identity {ℓ : ℕ} (hℓ : ℓ.Prime)
    (h : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    dedekindSum ((ℓ : ℤ) * h) k +
      (∑ j ∈ Finset.range ℓ, dedekindSum (h + (j : ℤ) * (k : ℤ)) (ℓ * k)) =
      ((ℓ : ℚ) + 1) * dedekindSum h k := by
  have hℓ_pos : 0 < ℓ := hℓ.pos
  have hk_pos : 0 < k := by omega
  have hℓk_pos : 1 ≤ ℓ * k := Nat.mul_pos hℓ_pos hk_pos
  have hℓQ : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ_pos.ne'
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk_pos.ne'
  -- Step 1: Expand each `dedekindSum (h + j * k) (ℓ * k)` over `Finset.range (ℓ * k)` and swap sums.
  have hstep1 : (∑ j ∈ Finset.range ℓ, dedekindSum (h + (j : ℤ) * (k : ℤ)) (ℓ * k)) =
      ∑ r ∈ Finset.range (ℓ * k),
        sawtooth ((r : ℚ) / ((ℓ * k : ℕ) : ℚ)) *
          (∑ j ∈ Finset.range ℓ, sawtooth (((h + (j : ℤ) * (k : ℤ) : ℤ) : ℚ) * (r : ℚ) / ((ℓ * k : ℕ) : ℚ))) := by
    have heq : ∀ j ∈ Finset.range ℓ,
        dedekindSum (h + (j : ℤ) * (k : ℤ)) (ℓ * k) =
          ∑ r ∈ Finset.range (ℓ * k),
            sawtooth ((r : ℚ) / ((ℓ * k : ℕ) : ℚ)) *
              sawtooth (((h + (j : ℤ) * (k : ℤ) : ℤ) : ℚ) * (r : ℚ) / ((ℓ * k : ℕ) : ℚ)) :=
      fun j _ => dedekindSum_eq_sum_range _ _ hℓk_pos
    rw [Finset.sum_congr rfl heq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]
  -- Step 2: Evaluate the inner sum over `j ∈ range ℓ` for each `r`, splitting on `ℓ ∣ r`.
  have hinner : ∀ r ∈ Finset.range (ℓ * k),
      (∑ j ∈ Finset.range ℓ, sawtooth (((h + (j : ℤ) * (k : ℤ) : ℤ) : ℚ) * (r : ℚ) / ((ℓ * k : ℕ) : ℚ))) =
        if ℓ ∣ r then (ℓ : ℚ) * sawtooth ((h : ℚ) * (r : ℚ) / ((ℓ * k : ℕ) : ℚ))
        else sawtooth ((h : ℚ) * (r : ℚ) / (k : ℚ)) := by
    intro r _
    split_ifs with hdvd
    · rcases hdvd with ⟨u, rfl⟩
      have hconst : ∀ j ∈ Finset.range ℓ,
          sawtooth (((h + (j : ℤ) * (k : ℤ) : ℤ) : ℚ) * ((ℓ * u : ℕ) : ℚ) / ((ℓ * k : ℕ) : ℚ)) =
            sawtooth ((h : ℚ) * ((ℓ * u : ℕ) : ℚ) / ((ℓ * k : ℕ) : ℚ)) := by
        intro j _
        have hshift : (((h + (j : ℤ) * (k : ℤ) : ℤ) : ℚ) * ((ℓ * u : ℕ) : ℚ) / ((ℓ * k : ℕ) : ℚ)) =
            (h : ℚ) * ((ℓ * u : ℕ) : ℚ) / ((ℓ * k : ℕ) : ℚ) + (((j : ℤ) * (u : ℤ) : ℤ) : ℚ) := by
          push_cast; field_simp [hℓQ, hkQ]
        rw [hshift, sawtooth_add_int]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · have hcop : Nat.Coprime r ℓ := (hℓ.coprime_iff_not_dvd.mpr hdvd).symm
      have hshift : ∀ j ∈ Finset.range ℓ,
          sawtooth (((h + (j : ℤ) * (k : ℤ) : ℤ) : ℚ) * (r : ℚ) / ((ℓ * k : ℕ) : ℚ)) =
            sawtooth ((h : ℚ) * (r : ℚ) / ((ℓ * k : ℕ) : ℚ) + (((j * r) % ℓ : ℕ) : ℚ) / (ℓ : ℚ)) := by
        intro j _
        set q : ℕ := (j * r) / ℓ
        have hdiv : ℓ * q + (j * r) % ℓ = j * r := Nat.div_add_mod (j * r) ℓ
        have hcQ : ((j * r : ℕ) : ℚ) = (ℓ : ℚ) * (q : ℚ) + (((j * r) % ℓ : ℕ) : ℚ) := by
          exact_mod_cast hdiv.symm
        have heq : (((h + (j : ℤ) * (k : ℤ) : ℤ) : ℚ) * (r : ℚ) / ((ℓ * k : ℕ) : ℚ)) =
            ((h : ℚ) * (r : ℚ) / ((ℓ * k : ℕ) : ℚ) + (((j * r) % ℓ : ℕ) : ℚ) / (ℓ : ℚ)) + ((q : ℤ) : ℚ) := by
          rw [Nat.cast_mul] at hcQ
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
          field_simp [hℓQ, hkQ]
          linear_combination (k : ℚ) * hcQ
        rw [heq, sawtooth_add_int]
      rw [Finset.sum_congr rfl hshift,
        sum_range_coprime_mul_bij (by omega : 1 ≤ ℓ) hcop
          (fun s => sawtooth ((h : ℚ) * (r : ℚ) / ((ℓ * k : ℕ) : ℚ) + (s : ℚ) / (ℓ : ℚ))),
        raabe_sawtooth_distribution ℓ (by omega : 1 ≤ ℓ)]
      congr 1; push_cast; field_simp [hℓQ, hkQ]
  -- Step 3: Compare with the full unsplit sum `∑ r ∈ range (ℓ * k), sawtooth (r / (ℓ*k)) * sawtooth (h * r / k) = s(h, k)`.
  have hfull : (∑ r ∈ Finset.range (ℓ * k),
      sawtooth ((r : ℚ) / ((ℓ * k : ℕ) : ℚ)) * sawtooth ((h : ℚ) * (r : ℚ) / (k : ℚ))) = dedekindSum h k := by
    have hscale := dedekindSum_mul_scale ℓ (by omega : 1 ≤ ℓ) h k hk
    rw [← hscale, dedekindSum_eq_sum_range _ _ hℓk_pos]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 2; push_cast; field_simp [hℓQ, hkQ]
  -- Step 4: Difference at `ℓ ∣ r` (`r = ℓ * u`, `u ∈ range k`) gives `ℓ * s(h, k) - s(ℓ * h, k)`.
  have hdiff : (∑ r ∈ Finset.range (ℓ * k),
        sawtooth ((r : ℚ) / ((ℓ * k : ℕ) : ℚ)) *
          (if ℓ ∣ r then (ℓ : ℚ) * sawtooth ((h : ℚ) * (r : ℚ) / ((ℓ * k : ℕ) : ℚ))
           else sawtooth ((h : ℚ) * (r : ℚ) / (k : ℚ)))) -
      (∑ r ∈ Finset.range (ℓ * k),
        sawtooth ((r : ℚ) / ((ℓ * k : ℕ) : ℚ)) * sawtooth ((h : ℚ) * (r : ℚ) / (k : ℚ))) =
      (ℓ : ℚ) * dedekindSum h k - dedekindSum ((ℓ : ℤ) * h) k := by
    rw [← Finset.sum_sub_distrib]
    have hterm_sub : ∀ r ∈ Finset.range (ℓ * k),
        sawtooth ((r : ℚ) / ((ℓ * k : ℕ) : ℚ)) *
          (if ℓ ∣ r then (ℓ : ℚ) * sawtooth ((h : ℚ) * (r : ℚ) / ((ℓ * k : ℕ) : ℚ))
           else sawtooth ((h : ℚ) * (r : ℚ) / (k : ℚ))) -
        sawtooth ((r : ℚ) / ((ℓ * k : ℕ) : ℚ)) * sawtooth ((h : ℚ) * (r : ℚ) / (k : ℚ)) =
        if ℓ ∣ r then
          sawtooth ((r : ℚ) / ((ℓ * k : ℕ) : ℚ)) *
            ((ℓ : ℚ) * sawtooth ((h : ℚ) * (r : ℚ) / ((ℓ * k : ℕ) : ℚ)) -
              sawtooth ((h : ℚ) * (r : ℚ) / (k : ℚ)))
        else 0 := by
      intro r _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm_sub, ← Finset.sum_filter]
    have hbij : (∑ r ∈ (Finset.range (ℓ * k)).filter (fun r => ℓ ∣ r),
          sawtooth ((r : ℚ) / ((ℓ * k : ℕ) : ℚ)) *
            ((ℓ : ℚ) * sawtooth ((h : ℚ) * (r : ℚ) / ((ℓ * k : ℕ) : ℚ)) -
              sawtooth ((h : ℚ) * (r : ℚ) / (k : ℚ)))) =
        ∑ u ∈ Finset.range k,
          sawtooth ((u : ℚ) / (k : ℚ)) *
            ((ℓ : ℚ) * sawtooth ((h : ℚ) * (u : ℚ) / (k : ℚ)) -
              sawtooth (((ℓ : ℤ) * h : ℤ) * (u : ℚ) / (k : ℚ))) := by
      refine Finset.sum_bij (fun r _ => r / ℓ) ?_ ?_ ?_ ?_
      · intro r hr
        have hlt : r < ℓ * k := (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
        exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hlt)
      · intro r₁ hr₁ r₂ hr₂ hEq
        have hd₁ : ℓ ∣ r₁ := (Finset.mem_filter.mp hr₁).2
        have hd₂ : ℓ ∣ r₂ := (Finset.mem_filter.mp hr₂).2
        rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, hEq]
      · intro u hu
        have hu_lt : u < k := Finset.mem_range.mp hu
        refine ⟨ℓ * u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left hu_lt hℓ_pos), ⟨u, rfl⟩⟩,
          Nat.mul_div_cancel_left u hℓ_pos⟩
      · intro r hr
        have hd : ℓ ∣ r := (Finset.mem_filter.mp hr).2
        rcases hd with ⟨u, rfl⟩
        rw [Nat.mul_div_cancel_left u hℓ_pos]
        have h1 : ((ℓ * u : ℕ) : ℚ) / ((ℓ * k : ℕ) : ℚ) = (u : ℚ) / (k : ℚ) := by
          push_cast; field_simp [hℓQ, hkQ]
        have h2 : (h : ℚ) * ((ℓ * u : ℕ) : ℚ) / ((ℓ * k : ℕ) : ℚ) = (h : ℚ) * (u : ℚ) / (k : ℚ) := by
          push_cast; field_simp [hℓQ, hkQ]
        have h3 : (h : ℚ) * ((ℓ * u : ℕ) : ℚ) / (k : ℚ) = (((ℓ : ℤ) * h : ℤ) : ℚ) * (u : ℚ) / (k : ℚ) := by
          push_cast; ring
        rw [h1, h2, h3]
    rw [hbij]
    have hsplit_sub : (∑ u ∈ Finset.range k,
          sawtooth ((u : ℚ) / (k : ℚ)) *
            ((ℓ : ℚ) * sawtooth ((h : ℚ) * (u : ℚ) / (k : ℚ)) -
              sawtooth ((((ℓ : ℤ) * h : ℤ) : ℚ) * (u : ℚ) / (k : ℚ)))) =
        (ℓ : ℚ) * (∑ u ∈ Finset.range k, sawtooth ((u : ℚ) / (k : ℚ)) * sawtooth ((h : ℚ) * (u : ℚ) / (k : ℚ))) -
        (∑ u ∈ Finset.range k, sawtooth ((u : ℚ) / (k : ℚ)) * sawtooth ((((ℓ : ℤ) * h : ℤ) : ℚ) * (u : ℚ) / (k : ℚ))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hsplit_sub, ← dedekindSum_eq_sum_range h k hk, ← dedekindSum_eq_sum_range ((ℓ : ℤ) * h) k hk]
  rw [hstep1, Finset.sum_congr rfl fun r hr => by rw [hinner r hr]]
  linarith

/-- Knopp–Petersson 항등식의 음수 부호 버전:
    $s(\ell h, k) + \sum_{j = 0}^{\ell - 1} s(h - j k, \ell k) = (\ell + 1) s(h, k)$. -/
lemma knopp_petersson_dedekind_hecke_prime_sub {ℓ : ℕ} (hℓ : ℓ.Prime)
    (h : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    dedekindSum ((ℓ : ℤ) * h) k +
      (∑ j ∈ Finset.range ℓ, dedekindSum (h - (j : ℤ) * (k : ℤ)) (ℓ * k)) =
      ((ℓ : ℚ) + 1) * dedekindSum h k := by
  have hneg := knopp_petersson_dedekind_hecke_prime_identity hℓ (-h) hk
  have h1 : dedekindSum ((ℓ : ℤ) * (-h)) k = -dedekindSum ((ℓ : ℤ) * h) k := by
    rw [mul_neg, dedekindSum_neg]
  have h2 : dedekindSum (-h) k = -dedekindSum h k := dedekindSum_neg h k
  have h3 : (∑ j ∈ Finset.range ℓ, dedekindSum (-h + (j : ℤ) * (k : ℤ)) (ℓ * k)) =
      -∑ j ∈ Finset.range ℓ, dedekindSum (h - (j : ℤ) * (k : ℤ)) (ℓ * k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show -h + (j : ℤ) * (k : ℤ) = -(h - (j : ℤ) * (k : ℤ)) by ring, dedekindSum_neg]
  rw [h1, h2, h3] at hneg
  linarith

/-! ## 제3부: 순수 대수적 헤케 연산자 $T_\ell$과 라데마허–마주르–데데킨트 정확한 정수 고유형식 정리 -/

/-- $2 \times 2$ 정수 행렬 구조체 (헤케 잉여류 대표원 $\alpha_i$ 연산용). -/
@[ext]
structure Mat2Z where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Mat2Z

def mul (X Y : Mat2Z) : Mat2Z :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

instance : Mul Mat2Z := ⟨Mat2Z.mul⟩

@[simp] lemma mul_a (X Y : Mat2Z) : (X * Y).a = X.a * Y.a + X.b * Y.c := rfl
@[simp] lemma mul_b (X Y : Mat2Z) : (X * Y).b = X.a * Y.b + X.b * Y.d := rfl
@[simp] lemma mul_c (X Y : Mat2Z) : (X * Y).c = X.c * Y.a + X.d * Y.c := rfl
@[simp] lemma mul_d (X Y : Mat2Z) : (X * Y).d = X.c * Y.b + X.d * Y.d := rfl

lemma mul_assoc (X Y Z : Mat2Z) : (X * Y) * Z = X * (Y * Z) := by
  ext <;> simp <;> ring

def det (X : Mat2Z) : ℤ := X.a * X.d - X.b * X.c

lemma det_mul (X Y : Mat2Z) : (X * Y).det = X.det * Y.det := by
  change (X.a * Y.a + X.b * Y.c) * (X.c * Y.b + X.d * Y.d) -
      (X.a * Y.b + X.b * Y.d) * (X.c * Y.a + X.d * Y.c) =
    (X.a * X.d - X.b * X.c) * (Y.a * Y.d - Y.b * Y.c)
  ring

end Mat2Z

def _root_.AbcResearch.DedekindReciprocityRademacherCocycleAndMazurEisensteinQuotient.SL2Z.toMat2Z (M : SL2Z) : Mat2Z :=
  ⟨M.a, M.b, M.c, M.d⟩

@[simp] lemma SL2Z_toMat2Z_a (M : SL2Z) : M.toMat2Z.a = M.a := rfl
@[simp] lemma SL2Z_toMat2Z_b (M : SL2Z) : M.toMat2Z.b = M.b := rfl
@[simp] lemma SL2Z_toMat2Z_c (M : SL2Z) : M.toMat2Z.c = M.c := rfl
@[simp] lemma SL2Z_toMat2Z_d (M : SL2Z) : M.toMat2Z.d = M.d := rfl

lemma SL2Z.toMat2Z_one : (1 : SL2Z).toMat2Z = ⟨1, 0, 0, 1⟩ := rfl
lemma SL2Z.toMat2Z_mul (A B : SL2Z) : (A * B).toMat2Z = A.toMat2Z * B.toMat2Z := by
  ext <;> simp

lemma SL2Z.toMat2Z_det (M : SL2Z) : M.toMat2Z.det = 1 := M.det_eq

lemma SL2Z.toMat2Z_injective {A B : SL2Z} (h : A.toMat2Z = B.toMat2Z) : A = B := by
  ext
  · exact congrArg Mat2Z.a h
  · exact congrArg Mat2Z.b h
  · exact congrArg Mat2Z.c h
  · exact congrArg Mat2Z.d h

/-- 헤케 연산자 $T_\ell$의 $\ell + 1$개 우잉여류 대표원:
    $i = 0 \mapsto \begin{pmatrix} \ell & 0 \\ 0 & 1 \end{pmatrix}$,
    $i = j + 1 \mapsto \begin{pmatrix} 1 & j \\ 0 & \ell \end{pmatrix}$ ($0 \le j < \ell$). -/
def heckeAlpha (ℓ i : ℕ) : Mat2Z :=
  if i = 0 then ⟨(ℓ : ℤ), 0, 0, 1⟩ else ⟨1, ((i - 1 : ℕ) : ℤ), 0, (ℓ : ℤ)⟩

lemma heckeAlpha_zero (ℓ : ℕ) : heckeAlpha ℓ 0 = ⟨(ℓ : ℤ), 0, 0, 1⟩ := rfl

lemma heckeAlpha_succ (ℓ j : ℕ) : heckeAlpha ℓ (j + 1) = ⟨1, (j : ℤ), 0, (ℓ : ℤ)⟩ := by
  simp [heckeAlpha]

lemma heckeAlpha_det (ℓ i : ℕ) : (heckeAlpha ℓ i).det = (ℓ : ℤ) := by
  unfold heckeAlpha Mat2Z.det
  split_ifs <;> ring

private lemma exists_mod_sol_prime {ℓ : ℕ} (hℓ : ℓ.Prime) {u v : ℤ} (hu : ¬ (ℓ : ℤ) ∣ u) :
    ∃ m : ℕ, m < ℓ ∧ (ℓ : ℤ) ∣ v - (m : ℤ) * u := by
  have hℓ_pos : 0 < ℓ := hℓ.pos
  have hcop : Nat.Coprime u.natAbs ℓ :=
    (hℓ.coprime_iff_not_dvd.mpr fun hd => hu (Int.ofNat_dvd_left.mpr hd)).symm
  have hcopZ : IsCoprime u (ℓ : ℤ) := by
    have h1 : IsCoprime (u.natAbs : ℤ) (ℓ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    rcases Int.natAbs_eq u with hu_eq | hu_eq
    · rwa [← hu_eq] at h1
    · rcases h1 with ⟨s, t, hst⟩
      exact ⟨-s, t, by rw [hu_eq]; linarith⟩
  rcases hcopZ with ⟨s, t, hst⟩
  set m : ℕ := ((v * s) % (ℓ : ℤ)).toNat
  have hnn := Int.emod_nonneg (v * s) (by exact_mod_cast hℓ_pos.ne' : (ℓ : ℤ) ≠ 0)
  have hlt := Int.emod_lt_of_pos (v * s) (by exact_mod_cast hℓ_pos : (0 : ℤ) < (ℓ : ℤ))
  have hm_eq : (m : ℤ) = (v * s) % (ℓ : ℤ) := Int.toNat_of_nonneg hnn
  refine ⟨m, by omega, ?_⟩
  have hdiv := Int.mul_ediv_add_emod (v * s) (ℓ : ℤ)
  rw [← hm_eq] at hdiv
  refine ⟨v * t + ((v * s) / (ℓ : ℤ)) * u, ?_⟩
  linear_combination -v * hst - u * hdiv

/-- 헤케 잉여류 분해의 유일성: $G_1 \alpha_{k_1} = G_2 \alpha_{k_2}$ ($k_1, k_2 < \ell + 1$)이면 $k_1 = k_2$ 및 $G_1 = G_2$. -/
lemma hecke_decomp_unique {ℓ : ℕ} (hℓ : ℓ.Prime) {G₁ G₂ : SL2Z} {k₁ k₂ : ℕ}
    (hk₁ : k₁ < ℓ + 1) (hk₂ : k₂ < ℓ + 1)
    (heq : G₁.toMat2Z * heckeAlpha ℓ k₁ = G₂.toMat2Z * heckeAlpha ℓ k₂) :
    k₁ = k₂ ∧ G₁ = G₂ := by
  have hℓ2 : 2 ≤ ℓ := hℓ.two_le
  set H : SL2Z := G₂⁻¹ * G₁
  have hH : H.toMat2Z * heckeAlpha ℓ k₁ = heckeAlpha ℓ k₂ := by
    calc H.toMat2Z * heckeAlpha ℓ k₁
        = G₂⁻¹.toMat2Z * (G₁.toMat2Z * heckeAlpha ℓ k₁) := by
            rw [SL2Z.toMat2Z_mul, Mat2Z.mul_assoc]
      _ = G₂⁻¹.toMat2Z * (G₂.toMat2Z * heckeAlpha ℓ k₂) := by rw [heq]
      _ = (G₂⁻¹ * G₂).toMat2Z * heckeAlpha ℓ k₂ := by
            rw [← Mat2Z.mul_assoc, ← SL2Z.toMat2Z_mul]
      _ = heckeAlpha ℓ k₂ := by
            rw [SL2Z.inv_mul_cancel, SL2Z.toMat2Z_one]
            ext <;> simp
  have ha := congrArg Mat2Z.a hH
  have hb := congrArg Mat2Z.b hH
  have hc := congrArg Mat2Z.c hH
  have hd := congrArg Mat2Z.d hH
  rcases k₁ with _ | m₁ <;> rcases k₂ with _ | m₂
  · simp [heckeAlpha_zero] at ha hb hc hd
    have hHa : H.a = 1 := by nlinarith
    have hHc : H.c = 0 := hc.resolve_right (by omega)
    have hH1 : H = 1 := by ext <;> simp [hHa, hb, hHc, hd]
    have hG : G₁ = G₂ := by
      calc G₁ = 1 * G₁ := (SL2Z.one_mul G₁).symm
        _ = (G₂ * G₂⁻¹) * G₁ := by rw [SL2Z.mul_inv_cancel]
        _ = G₂ * H := SL2Z.mul_assoc G₂ G₂⁻¹ G₁
        _ = G₂ * 1 := by rw [hH1]
        _ = G₂ := SL2Z.mul_one G₂
    exact ⟨rfl, hG⟩
  · simp [heckeAlpha_zero, heckeAlpha_succ] at ha
    have : (ℓ : ℤ) ∣ 1 := ⟨H.a, by linarith⟩
    have := Int.le_of_dvd (by norm_num) this
    omega
  · simp [heckeAlpha_zero, heckeAlpha_succ] at ha hc hd
    rw [hc, zero_mul, zero_add] at hd
    have : (ℓ : ℤ) ∣ 1 := ⟨H.d, by linarith⟩
    have := Int.le_of_dvd (by norm_num) this
    omega
  · simp [heckeAlpha_succ] at ha hb hc hd
    have hHd : H.d = 1 := by nlinarith
    have hHb0 : H.b = 0 := by nlinarith
    have hm_eq : m₁ = m₂ := by rw [ha, hHb0, one_mul, zero_mul, add_zero] at hb; omega
    have hH1 : H = 1 := by ext <;> simp [ha, hHb0, hc, hHd]
    have hG : G₁ = G₂ := by
      calc G₁ = 1 * G₁ := (SL2Z.one_mul G₁).symm
        _ = (G₂ * G₂⁻¹) * G₁ := by rw [SL2Z.mul_inv_cancel]
        _ = G₂ * H := SL2Z.mul_assoc G₂ G₂⁻¹ G₁
        _ = G₂ * 1 := by rw [hH1]
        _ = G₂ := SL2Z.mul_one G₂
    exact ⟨by omega, hG⟩

/-- 모든 소수 $\ell$, 모든 $M \in \mathrm{SL}_2(\mathbb{Z})$, 모든 $i < \ell + 1$에 대해
    $\alpha_i M = G \alpha_k$ ($G \in \mathrm{SL}_2(\mathbb{Z})$, $k < \ell + 1$)인 분해가 존재한다. -/
lemma exists_hecke_decomp {ℓ : ℕ} (hℓ : ℓ.Prime) (M : SL2Z) (i : ℕ) :
    ∃ (k : ℕ) (G : SL2Z), k < ℓ + 1 ∧ heckeAlpha ℓ i * M.toMat2Z = G.toMat2Z * heckeAlpha ℓ k := by
  have hℓ_pos : (0 : ℤ) < (ℓ : ℤ) := by exact_mod_cast hℓ.pos
  have hℓZ : (ℓ : ℤ) ≠ 0 := hℓ_pos.ne'
  set X : Mat2Z := heckeAlpha ℓ i * M.toMat2Z
  have hXdet : X.a * X.d - X.b * X.c = (ℓ : ℤ) := by
    change X.det = (ℓ : ℤ)
    rw [show X = heckeAlpha ℓ i * M.toMat2Z from rfl, Mat2Z.det_mul, heckeAlpha_det, SL2Z.toMat2Z_det, mul_one]
  by_cases hac : (ℓ : ℤ) ∣ X.a ∧ (ℓ : ℤ) ∣ X.c
  · rcases hac with ⟨⟨a', ha'⟩, ⟨c', hc'⟩⟩
    have hdet' : a' * X.d - X.b * c' = 1 := by
      have : (ℓ : ℤ) * (a' * X.d - X.b * c') = (ℓ : ℤ) * 1 := by
        rw [ha', hc'] at hXdet; linarith
      exact mul_left_cancel₀ hℓZ this
    refine ⟨0, ⟨a', X.b, c', X.d, hdet'⟩, by omega, ?_⟩
    ext <;> simp [heckeAlpha_zero, ha', hc'] <;> ring
  · have hm_ex : ∃ m : ℕ, m < ℓ ∧ (ℓ : ℤ) ∣ X.b - (m : ℤ) * X.a ∧ (ℓ : ℤ) ∣ X.d - (m : ℤ) * X.c := by
      by_cases ha : (ℓ : ℤ) ∣ X.a
      · have hc : ¬ (ℓ : ℤ) ∣ X.c := fun h => hac ⟨ha, h⟩
        rcases exists_mod_sol_prime hℓ hc with ⟨m, hm_lt, hdm⟩
        refine ⟨m, hm_lt, ?_, hdm⟩
        have hmul : (ℓ : ℤ) ∣ X.c * (X.b - (m : ℤ) * X.a) := by
          have hid : X.c * (X.b - (m : ℤ) * X.a) = -(ℓ : ℤ) + X.a * (X.d - (m : ℤ) * X.c) := by
            linear_combination -hXdet
          rw [hid]
          exact dvd_add (dvd_neg.mpr (dvd_refl _)) (dvd_mul_of_dvd_right hdm X.a)
        have hprimeZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
        exact (hprimeZ.dvd_or_dvd hmul).resolve_left hc
      · rcases exists_mod_sol_prime hℓ ha with ⟨m, hm_lt, hbm⟩
        refine ⟨m, hm_lt, hbm, ?_⟩
        have hmul : (ℓ : ℤ) ∣ X.a * (X.d - (m : ℤ) * X.c) := by
          have hid : X.a * (X.d - (m : ℤ) * X.c) = (ℓ : ℤ) + X.c * (X.b - (m : ℤ) * X.a) := by
            linear_combination hXdet
          rw [hid]
          exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right hbm X.c)
        have hprimeZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
        exact (hprimeZ.dvd_or_dvd hmul).resolve_left ha
    rcases hm_ex with ⟨m, hm_lt, ⟨b', hb'⟩, ⟨d', hd'⟩⟩
    have hdet' : X.a * d' - b' * X.c = 1 := by
      have : (ℓ : ℤ) * (X.a * d' - b' * X.c) = (ℓ : ℤ) * 1 := by
        linear_combination hXdet - X.a * hd' + X.c * hb'
      exact mul_left_cancel₀ hℓZ this
    refine ⟨m + 1, ⟨X.a, b', X.c, d', hdet'⟩, by omega, ?_⟩
    ext <;> simp [heckeAlpha_succ] <;> linarith

noncomputable def heckePerm {ℓ : ℕ} (hℓ : ℓ.Prime) (M : SL2Z) (i : ℕ) : ℕ :=
  Classical.choose (exists_hecke_decomp hℓ M i)

noncomputable def heckeMat {ℓ : ℕ} (hℓ : ℓ.Prime) (M : SL2Z) (i : ℕ) : SL2Z :=
  Classical.choose (Classical.choose_spec (exists_hecke_decomp hℓ M i))

lemma heckePerm_lt {ℓ : ℕ} (hℓ : ℓ.Prime) (M : SL2Z) (i : ℕ) :
    heckePerm hℓ M i < ℓ + 1 :=
  (Classical.choose_spec (Classical.choose_spec (exists_hecke_decomp hℓ M i))).1

lemma hecke_intertwine {ℓ : ℕ} (hℓ : ℓ.Prime) (M : SL2Z) (i : ℕ) :
    heckeAlpha ℓ i * M.toMat2Z = (heckeMat hℓ M i).toMat2Z * heckeAlpha ℓ (heckePerm hℓ M i) :=
  (Classical.choose_spec (Classical.choose_spec (exists_hecke_decomp hℓ M i))).2

lemma hecke_eq_of_intertwine {ℓ : ℕ} (hℓ : ℓ.Prime) (M G : SL2Z) {i k : ℕ}
    (hk : k < ℓ + 1) (h : heckeAlpha ℓ i * M.toMat2Z = G.toMat2Z * heckeAlpha ℓ k) :
    heckePerm hℓ M i = k ∧ heckeMat hℓ M i = G :=
  hecke_decomp_unique hℓ (heckePerm_lt hℓ M i) hk ((hecke_intertwine hℓ M i).symm.trans h)

lemma hecke_one {ℓ : ℕ} (hℓ : ℓ.Prime) {i : ℕ} (hi : i < ℓ + 1) :
    heckePerm hℓ 1 i = i ∧ heckeMat hℓ 1 i = 1 :=
  hecke_eq_of_intertwine hℓ 1 1 hi (by ext <;> simp [SL2Z.toMat2Z_one])

lemma hecke_mul {ℓ : ℕ} (hℓ : ℓ.Prime) (A B : SL2Z) (i : ℕ) :
    heckePerm hℓ (A * B) i = heckePerm hℓ B (heckePerm hℓ A i) ∧
    heckeMat hℓ (A * B) i = heckeMat hℓ A i * heckeMat hℓ B (heckePerm hℓ A i) := by
  refine hecke_eq_of_intertwine hℓ (A * B) (heckeMat hℓ A i * heckeMat hℓ B (heckePerm hℓ A i))
    (heckePerm_lt hℓ B (heckePerm hℓ A i)) ?_
  calc heckeAlpha ℓ i * (A * B).toMat2Z
      = (heckeAlpha ℓ i * A.toMat2Z) * B.toMat2Z := by rw [SL2Z.toMat2Z_mul, Mat2Z.mul_assoc]
    _ = ((heckeMat hℓ A i).toMat2Z * heckeAlpha ℓ (heckePerm hℓ A i)) * B.toMat2Z := by
          rw [hecke_intertwine hℓ A i]
    _ = (heckeMat hℓ A i).toMat2Z * (heckeAlpha ℓ (heckePerm hℓ A i) * B.toMat2Z) := Mat2Z.mul_assoc _ _ _
    _ = (heckeMat hℓ A i).toMat2Z * ((heckeMat hℓ B (heckePerm hℓ A i)).toMat2Z *
          heckeAlpha ℓ (heckePerm hℓ B (heckePerm hℓ A i))) := by
          rw [hecke_intertwine hℓ B (heckePerm hℓ A i)]
    _ = (heckeMat hℓ A i * heckeMat hℓ B (heckePerm hℓ A i)).toMat2Z *
          heckeAlpha ℓ (heckePerm hℓ B (heckePerm hℓ A i)) := by
          rw [← Mat2Z.mul_assoc, ← SL2Z.toMat2Z_mul]

lemma hecke_neg {ℓ : ℕ} (hℓ : ℓ.Prime) (M : SL2Z) (i : ℕ) :
    heckePerm hℓ (-M) i = heckePerm hℓ M i ∧ heckeMat hℓ (-M) i = -(heckeMat hℓ M i) := by
  refine hecke_eq_of_intertwine hℓ (-M) (-(heckeMat hℓ M i)) (heckePerm_lt hℓ M i) ?_
  have h := hecke_intertwine hℓ M i
  have ha := congrArg Mat2Z.a h; have hb := congrArg Mat2Z.b h
  have hc := congrArg Mat2Z.c h; have hd := congrArg Mat2Z.d h
  ext <;> simp at ha hb hc hd ⊢ <;> linarith

lemma heckePerm_bij {ℓ : ℕ} (hℓ : ℓ.Prime) (M : SL2Z) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range (ℓ + 1), f (heckePerm hℓ M i)) = ∑ i ∈ Finset.range (ℓ + 1), f i := by
  refine Finset.sum_bij (fun i _ => heckePerm hℓ M i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _; exact Finset.mem_range.mpr (heckePerm_lt hℓ M i)
  · intro i₁ hi₁ i₂ hi₂ hEq
    have h1 := (hecke_mul hℓ M M⁻¹ i₁).1
    have h2 := (hecke_mul hℓ M M⁻¹ i₂).1
    rw [SL2Z.mul_inv_cancel, (hecke_one hℓ (Finset.mem_range.mp hi₁)).1] at h1
    rw [SL2Z.mul_inv_cancel, (hecke_one hℓ (Finset.mem_range.mp hi₂)).1] at h2
    rw [h1, h2, hEq]
  · intro k hk
    have hk_lt : k < ℓ + 1 := Finset.mem_range.mp hk
    refine ⟨heckePerm hℓ M⁻¹ k, Finset.mem_range.mpr (heckePerm_lt hℓ M⁻¹ k), ?_⟩
    have h1 := (hecke_mul hℓ M⁻¹ M k).1
    rw [SL2Z.inv_mul_cancel, (hecke_one hℓ hk_lt).1] at h1
    exact h1.symm

/-- $\gcd(N, \ell) = 1$이면 헤케 행렬 $\gamma_i$는 $\Gamma_0(N)$을 보존한다! -/
lemma heckeMat_gamma0 {ℓ N : ℕ} (hℓ : ℓ.Prime) (hcop : Nat.Coprime N ℓ)
    {M : SL2Z} (hM : (N : ℤ) ∣ M.c) (i : ℕ) :
    (N : ℤ) ∣ (heckeMat hℓ M i).c := by
  have h := congrArg Mat2Z.c (hecke_intertwine hℓ M i)
  simp only [Mat2Z.mul_c, SL2Z_toMat2Z_a, SL2Z_toMat2Z_c] at h
  have hL : (N : ℤ) ∣ (heckeAlpha ℓ i).c * M.a + (heckeAlpha ℓ i).d * M.c := by
    have hc0 : (heckeAlpha ℓ i).c = 0 := by unfold heckeAlpha; split_ifs <;> rfl
    rw [hc0, zero_mul, zero_add]
    exact dvd_mul_of_dvd_right hM _
  rw [h] at hL
  have hαc0 : (heckeAlpha ℓ (heckePerm hℓ M i)).c = 0 := by unfold heckeAlpha; split_ifs <;> rfl
  rw [hαc0, mul_zero, add_zero] at hL
  have hαa : (heckeAlpha ℓ (heckePerm hℓ M i)).a = (ℓ : ℤ) ∨
      (heckeAlpha ℓ (heckePerm hℓ M i)).a = 1 := by
    unfold heckeAlpha; split_ifs <;> simp
  rcases hαa with hα | hα
  · rw [hα] at hL
    have hcopZ : IsCoprime (N : ℤ) (ℓ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    exact hcopZ.dvd_of_dvd_mul_right hL
  · rw [hα, mul_one] at hL; exact hL

/-- 순수 대수적 헤케 연산자 $T_\ell$의 군 준동형 보존성(함자성):
    임의의 $\Gamma_0(N) \to \mathbb{Z}$ 군 준동형 $\phi$에 대해
    $(T_\ell \phi)(\gamma) := \sum_{i = 0}^{\ell} \phi(\gamma_i)$도 군 준동형이다! -/
lemma heckeOp_is_hom {ℓ N : ℕ} (hℓ : ℓ.Prime) (hcop : Nat.Coprime N ℓ)
    (φ : ∀ (M : SL2Z), (N : ℤ) ∣ M.c → ℤ)
    (hφ_mul : ∀ (A B : SL2Z) (hA : (N : ℤ) ∣ A.c) (hB : (N : ℤ) ∣ B.c) (hAB : (N : ℤ) ∣ (A * B).c),
      φ (A * B) hAB = φ A hA + φ B hB)
    (hφ_congr : ∀ {A B : SL2Z} (hA : (N : ℤ) ∣ A.c) (hB : (N : ℤ) ∣ B.c), A = B → φ A hA = φ B hB)
    (A B : SL2Z) (hA : (N : ℤ) ∣ A.c) (hB : (N : ℤ) ∣ B.c) (hAB : (N : ℤ) ∣ (A * B).c) :
    (∑ i ∈ Finset.range (ℓ + 1), φ (heckeMat hℓ (A * B) i) (heckeMat_gamma0 hℓ hcop hAB i)) =
      (∑ i ∈ Finset.range (ℓ + 1), φ (heckeMat hℓ A i) (heckeMat_gamma0 hℓ hcop hA i)) +
      (∑ i ∈ Finset.range (ℓ + 1), φ (heckeMat hℓ B i) (heckeMat_gamma0 hℓ hcop hB i)) := by
  have hterm : ∀ i ∈ Finset.range (ℓ + 1),
      φ (heckeMat hℓ (A * B) i) (heckeMat_gamma0 hℓ hcop hAB i) =
        φ (heckeMat hℓ A i) (heckeMat_gamma0 hℓ hcop hA i) +
        φ (heckeMat hℓ B (heckePerm hℓ A i)) (heckeMat_gamma0 hℓ hcop hB (heckePerm hℓ A i)) := by
    intro i _
    have hm := (hecke_mul hℓ A B i).2
    have hprod : (N : ℤ) ∣ (heckeMat hℓ A i * heckeMat hℓ B (heckePerm hℓ A i)).c := by
      rw [← hm]; exact heckeMat_gamma0 hℓ hcop hAB i
    rw [hφ_congr (heckeMat_gamma0 hℓ hcop hAB i) hprod hm]
    exact hφ_mul _ _ (heckeMat_gamma0 hℓ hcop hA i) (heckeMat_gamma0 hℓ hcop hB (heckePerm hℓ A i)) hprod
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  exact heckePerm_bij hℓ A (fun k => φ (heckeMat hℓ B k) (heckeMat_gamma0 hℓ hcop hB k))

/-- **핵심 정리**: $\mathrm{SL}_2(\mathbb{Z})$ 전역에서의 정확한 라데마허–헤케 고유형식 항등식
    $$\sum_{i = 0}^{\ell} \Phi(\gamma_i) = (\ell + 1)\,\Phi(\gamma)$$
    (모든 소수 $\ell$, 모든 $M \in \mathrm{SL}_2(\mathbb{Z})$). -/
lemma rademacherPhi_hecke_eigenvalue {ℓ : ℕ} (hℓ : ℓ.Prime) (M : SL2Z) :
    (∑ i ∈ Finset.range (ℓ + 1), rademacherPhi (heckeMat hℓ M i)) =
      ((ℓ : ℚ) + 1) * rademacherPhi M := by
  -- Reduce to `0 ≤ M.c` via `M ↦ -M`!
  suffices hnonneg : ∀ A : SL2Z, 0 ≤ A.c →
      (∑ i ∈ Finset.range (ℓ + 1), rademacherPhi (heckeMat hℓ A i)) =
        ((ℓ : ℚ) + 1) * rademacherPhi A by
    by_cases hc : 0 ≤ M.c
    · exact hnonneg M hc
    · have h1 := hnonneg (-M) (by simp; omega)
      rw [rademacherPhi_neg] at h1
      have hterm : ∀ i ∈ Finset.range (ℓ + 1),
          rademacherPhi (heckeMat hℓ (-M) i) = rademacherPhi (heckeMat hℓ M i) := fun i _ => by
        rw [(hecke_neg hℓ M i).2, rademacherPhi_neg]
      rwa [Finset.sum_congr rfl hterm] at h1
  intro A hAc_nn
  have hℓ_pos : 0 < ℓ := hℓ.pos
  have hℓZ : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ_pos.ne'
  have hℓQ : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ_pos.ne'
  have hsum_range_eq : ∀ f : ℕ → ℚ,
      (∑ i ∈ Finset.range (ℓ + 1), f i) = f 0 + ∑ j ∈ Finset.range ℓ, f (j + 1) := by
    intro f; rw [Finset.sum_range_succ']
    ring
  -- Helper: `sum_{i ∈ range (ℓ+1)} (if i = 0 then 0 else i - 1) = ℓ*(ℓ-1)/2`
  -- and permutation sum identity on `Finset.range (ℓ + 1)`.
  have hperm_sum : (∑ i ∈ Finset.range (ℓ + 1), ((heckePerm hℓ A i : ℤ) : ℚ)) =
      ∑ i ∈ Finset.range (ℓ + 1), ((i : ℤ) : ℚ) := by
    have hZ := heckePerm_bij hℓ A (fun k => (k : ℤ))
    exact_mod_cast hZ
  -- Case 1: `A.c = 0`!
  by_cases hc0 : A.c = 0
  · have had : A.a * A.d = 1 := by have h := A.det_eq; rw [hc0, mul_zero, sub_zero] at h; exact h
    have ha_eq_d : A.a = A.d := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp had with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hd_ne : A.d ≠ 0 := by rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp had with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    have hdQ : (A.d : ℚ) ≠ 0 := by exact_mod_cast hd_ne
    -- For `i = 0`: `α_0 * A = (ℓ*a, ℓ*b; 0, d) = (a, ℓ*b; 0, d) * α_0`
    have h0 : heckePerm hℓ A 0 = 0 ∧ heckeMat hℓ A 0 = ⟨A.a, (ℓ : ℤ) * A.b, 0, A.d, by linarith⟩ :=
      hecke_eq_of_intertwine hℓ A ⟨A.a, (ℓ : ℤ) * A.b, 0, A.d, by linarith⟩ (by omega)
        (by ext <;> simp [heckeAlpha_zero, hc0] <;> ring)
    -- For `j ∈ range ℓ`: `α_{j+1} * A = (a, b + j*d; 0, ℓ*d)`. Since `¬ ℓ ∣ a`, `heckePerm (j+1) = m_j + 1`!
    have hj_pos : ∀ j ∈ Finset.range ℓ, 1 ≤ heckePerm hℓ A (j + 1) := by
      intro j _
      by_contra hlt
      have h0p : heckePerm hℓ A (j + 1) = 0 := by omega
      have h := congrArg Mat2Z.a (hecke_intertwine hℓ A (j + 1))
      rw [h0p] at h
      simp [heckeAlpha_succ, heckeAlpha_zero, hc0] at h
      have : (ℓ : ℤ) ∣ A.a := ⟨(heckeMat hℓ A (j + 1)).a, by linarith⟩
      have hd1 : (ℓ : ℤ) ∣ 1 := by rw [← had]; exact dvd_mul_of_dvd_left this A.d
      have := Int.le_of_dvd (by norm_num) hd1
      have := hℓ.two_le; omega
    have hj_phi : ∀ j ∈ Finset.range ℓ,
        rademacherPhi (heckeMat hℓ A (j + 1)) =
          (A.b : ℚ) / ((ℓ : ℚ) * (A.d : ℚ)) + ((j : ℚ) - ((heckePerm hℓ A (j + 1) - 1 : ℕ) : ℚ)) / (ℓ : ℚ) := by
      intro j hj
      have hp1 : 1 ≤ heckePerm hℓ A (j + 1) := hj_pos j hj
      set m : ℕ := heckePerm hℓ A (j + 1) - 1
      have hpm : heckePerm hℓ A (j + 1) = m + 1 := by omega
      have h := hecke_intertwine hℓ A (j + 1)
      rw [hpm] at h
      have ha := congrArg Mat2Z.a h; have hb := congrArg Mat2Z.b h
      have hc := congrArg Mat2Z.c h; have hd := congrArg Mat2Z.d h
      simp [heckeAlpha_succ, hc0] at ha hb hc hd
      have hGd : (heckeMat hℓ A (j + 1)).d = A.d := by
        rw [← hc, zero_mul, zero_add] at hd
        exact mul_left_cancel₀ hℓZ (by linarith)
      unfold rademacherPhi
      rw [← hc, if_pos rfl, hGd]
      have hGb : ((heckeMat hℓ A (j + 1)).b : ℚ) * (ℓ : ℚ) =
          (A.b : ℚ) + (j : ℚ) * (A.d : ℚ) - (m : ℚ) * (A.d : ℚ) := by
        have hZ : (heckeMat hℓ A (j + 1)).b * (ℓ : ℤ) = A.b + (j : ℤ) * A.d - (m : ℤ) * A.d := by
          rw [← ha, ha_eq_d] at hb; linarith
        exact_mod_cast hZ
      field_simp [hℓQ, hdQ]
      linear_combination hGb
    have h0_phi : rademacherPhi (heckeMat hℓ A 0) = (ℓ : ℚ) * ((A.b : ℚ) / (A.d : ℚ)) := by
      rw [h0.2]; unfold rademacherPhi; simp; ring
    have hA_phi : rademacherPhi A = (A.b : ℚ) / (A.d : ℚ) := by
      unfold rademacherPhi; rw [if_pos hc0]
    rw [hsum_range_eq, h0_phi, Finset.sum_congr rfl hj_phi, hA_phi]
    -- Use `hperm_sum` to show `∑ j ∈ range ℓ, (j - (heckePerm (j+1) - 1)) = 0`!
    have hperm_cancel : (∑ j ∈ Finset.range ℓ, (((heckePerm hℓ A (j + 1) - 1 : ℕ) : ℚ))) =
        ∑ j ∈ Finset.range ℓ, (j : ℚ) := by
      rw [hsum_range_eq, hsum_range_eq, h0.1] at hperm_sum
      simp only [Nat.cast_zero, Int.cast_zero, zero_add] at hperm_sum
      have hL : (∑ j ∈ Finset.range ℓ, ((heckePerm hℓ A (j + 1) : ℤ) : ℚ)) =
          (∑ j ∈ Finset.range ℓ, (((heckePerm hℓ A (j + 1) - 1 : ℕ) : ℚ))) + (ℓ : ℚ) := by
        have h1 : ∀ j ∈ Finset.range ℓ,
            ((heckePerm hℓ A (j + 1) : ℤ) : ℚ) = (((heckePerm hℓ A (j + 1) - 1 : ℕ) : ℚ)) + 1 := by
          intro j hj
          have hp1 := hj_pos j hj
          have hsub : heckePerm hℓ A (j + 1) = (heckePerm hℓ A (j + 1) - 1) + 1 := by omega
          conv_lhs => rw [hsub]
          push_cast; rfl
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one]
      have hR : (∑ j ∈ Finset.range ℓ, (((j + 1 : ℕ) : ℤ) : ℚ)) =
          (∑ j ∈ Finset.range ℓ, (j : ℚ)) + (ℓ : ℚ) := by
        have h1 : ∀ j ∈ Finset.range ℓ, (((j + 1 : ℕ) : ℤ) : ℚ) = (j : ℚ) + 1 := fun j _ => by push_cast; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one]
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_div, Finset.sum_sub_distrib, hperm_cancel, sub_self, zero_div, add_zero]
    field_simp [hℓQ, hdQ]
  · -- Case 2: `0 < A.c`! Split on `(ℓ : ℤ) ∣ A.c` vs `¬ (ℓ : ℤ) ∣ A.c`.
    have hc_pos : 0 < A.c := lt_of_le_of_ne hAc_nn (Ne.symm hc0)
    set cN : ℕ := A.c.natAbs
    have hcN_eq : (cN : ℤ) = A.c := Int.natAbs_of_nonneg hAc_nn
    have hcN_pos : 1 ≤ cN := by omega
    have hcQ : (A.c : ℚ) ≠ 0 := by exact_mod_cast hc_pos.ne'
    have hcsgn : Int.sign A.c = 1 := Int.sign_eq_one_of_pos hc_pos
    have hA_phi : rademacherPhi A = ((A.a : ℚ) + (A.d : ℚ)) / (A.c : ℚ) - 12 * dedekindSum A.d cN := by
      unfold rademacherPhi; rw [if_neg hc0, hcsgn]; push_cast; ring
    by_cases hℓc : (ℓ : ℤ) ∣ A.c
    · -- Subcase 2a: `ℓ ∣ A.c`! Write `A.c = ℓ * c'`.
      rcases hℓc with ⟨c', hc'⟩
      have hc'_pos : 0 < c' := by nlinarith
      have h0 : heckePerm hℓ A 0 = 0 ∧
          heckeMat hℓ A 0 = ⟨A.a, (ℓ : ℤ) * A.b, c', A.d, by have := A.det_eq; rw [hc'] at this; linarith⟩ :=
        hecke_eq_of_intertwine hℓ A ⟨A.a, (ℓ : ℤ) * A.b, c', A.d, by have := A.det_eq; rw [hc'] at this; linarith⟩
          (by omega) (by ext <;> simp [heckeAlpha_zero, hc'] <;> ring)
      -- For all `j ∈ range ℓ`, `¬ ℓ ∣ (A.a + j * A.c)` since `ℓ ∣ A.c` and `A.a * A.d - A.b * A.c = 1`,
      -- hence `1 ≤ heckePerm hℓ A (j + 1)`!
      have hj_pos : ∀ j ∈ Finset.range ℓ, 1 ≤ heckePerm hℓ A (j + 1) := by
        intro j _
        by_contra hlt
        have h0p : heckePerm hℓ A (j + 1) = 0 := by omega
        have ha := congrArg Mat2Z.a (hecke_intertwine hℓ A (j + 1))
        rw [h0p] at ha
        simp [heckeAlpha_succ, heckeAlpha_zero] at ha
        have hℓa : (ℓ : ℤ) ∣ A.a := by
          have : A.a = (ℓ : ℤ) * ((heckeMat hℓ A (j + 1)).a - (j : ℤ) * c') := by rw [hc'] at ha; linarith
          exact ⟨_, this⟩
        have hℓ1 : (ℓ : ℤ) ∣ 1 := by
          rw [← A.det_eq]
          exact dvd_sub (dvd_mul_of_dvd_left hℓa A.d) (dvd_mul_of_dvd_right ⟨c', hc'⟩ A.b)
        have := Int.le_of_dvd (by norm_num) hℓ1
        have := hℓ.two_le; omega
      have h0_phi : rademacherPhi (heckeMat hℓ A 0) =
          (ℓ : ℚ) * (((A.a : ℚ) + (A.d : ℚ)) / (A.c : ℚ)) - 12 * dedekindSum ((ℓ : ℤ) * A.d) cN := by
        rw [h0.2]; unfold rademacherPhi
        rw [if_neg hc'_pos.ne', Int.sign_eq_one_of_pos hc'_pos]
        have hcN_eq' : cN = ℓ * c'.natAbs := by
          have h1 : (cN : ℤ) = ((ℓ * c'.natAbs : ℕ) : ℤ) := by
            rw [hcN_eq, hc', Nat.cast_mul, Int.natAbs_of_nonneg hc'_pos.le]
          exact_mod_cast h1
        have hscale : dedekindSum ((ℓ : ℤ) * A.d) cN = dedekindSum A.d c'.natAbs := by
          rw [hcN_eq']
          exact dedekindSum_mul_scale ℓ (by omega) A.d c'.natAbs (by omega)
        rw [hscale]
        have hc'Q : (A.c : ℚ) = (ℓ : ℚ) * (c' : ℚ) := by exact_mod_cast hc'
        have hc'ne : (c' : ℚ) ≠ 0 := by exact_mod_cast hc'_pos.ne'
        push_cast; rw [hc'Q]; field_simp [hℓQ, hc'ne]
      have hj_phi : ∀ j ∈ Finset.range ℓ,
          rademacherPhi (heckeMat hℓ A (j + 1)) =
            (((A.a : ℚ) + (A.d : ℚ)) / ((ℓ : ℚ) * (A.c : ℚ)) +
              ((j : ℚ) - ((heckePerm hℓ A (j + 1) - 1 : ℕ) : ℚ)) / (ℓ : ℚ)) -
            12 * dedekindSum (A.d - ((heckePerm hℓ A (j + 1) - 1 : ℕ) : ℤ) * (cN : ℤ)) (ℓ * cN) := by
        intro j hj
        have hp1 := hj_pos j hj
        set m : ℕ := heckePerm hℓ A (j + 1) - 1
        have hpm : heckePerm hℓ A (j + 1) = m + 1 := by omega
        have h := hecke_intertwine hℓ A (j + 1)
        rw [hpm] at h
        have ha := congrArg Mat2Z.a h; have hc := congrArg Mat2Z.c h; have hd := congrArg Mat2Z.d h
        simp [heckeAlpha_succ] at ha hc hd
        have hGd : (heckeMat hℓ A (j + 1)).d = A.d - (m : ℤ) * A.c := by
          have : (ℓ : ℤ) * (heckeMat hℓ A (j + 1)).d = (ℓ : ℤ) * (A.d - (m : ℤ) * A.c) := by
            rw [← hc] at hd; linarith
          exact mul_left_cancel₀ hℓZ this
        have hGc_pos : 0 < (heckeMat hℓ A (j + 1)).c := by rw [← hc]; positivity
        have hGc_abs : (heckeMat hℓ A (j + 1)).c.natAbs = ℓ * cN := by
          have h1 : (((heckeMat hℓ A (j + 1)).c.natAbs : ℕ) : ℤ) = ((ℓ * cN : ℕ) : ℤ) := by
            rw [Int.natAbs_of_nonneg hGc_pos.le, ← hc, Nat.cast_mul, hcN_eq]
          exact_mod_cast h1
        unfold rademacherPhi
        rw [if_neg hGc_pos.ne', Int.sign_eq_one_of_pos hGc_pos, hGc_abs, ← ha, ← hc, hGd, hcN_eq]
        push_cast; field_simp [hℓQ, hcQ]; ring
      -- The map `j ↦ heckePerm hℓ A (j + 1) - 1` is a bijection on `Finset.range ℓ`!
      have hbij_m : ∀ f : ℕ → ℚ,
          (∑ j ∈ Finset.range ℓ, f (heckePerm hℓ A (j + 1) - 1)) = ∑ m ∈ Finset.range ℓ, f m := by
        intro f
        refine Finset.sum_bij (fun j _ => heckePerm hℓ A (j + 1) - 1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro j hj
          have hp1 := hj_pos j hj
          have hlt := heckePerm_lt hℓ A (j + 1)
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ hEq
          have hp1 := hj_pos j₁ hj₁; have hp2 := hj_pos j₂ hj₂
          have hpEq : heckePerm hℓ A (j₁ + 1) = heckePerm hℓ A (j₂ + 1) := by omega
          have h1 := (hecke_mul hℓ A A⁻¹ (j₁ + 1)).1
          have h2 := (hecke_mul hℓ A A⁻¹ (j₂ + 1)).1
          rw [SL2Z.mul_inv_cancel, (hecke_one hℓ (by have := Finset.mem_range.mp hj₁; omega)).1] at h1
          rw [SL2Z.mul_inv_cancel, (hecke_one hℓ (by have := Finset.mem_range.mp hj₂; omega)).1] at h2
          have : j₁ + 1 = j₂ + 1 := by rw [h1, h2, hpEq]
          omega
        · intro m hm
          have hm_lt : m < ℓ := Finset.mem_range.mp hm
          set idx : ℕ := heckePerm hℓ A⁻¹ (m + 1)
          have hidx_lt : idx < ℓ + 1 := heckePerm_lt hℓ A⁻¹ (m + 1)
          have hback : heckePerm hℓ A idx = m + 1 := by
            have h1 := (hecke_mul hℓ A⁻¹ A (m + 1)).1
            rw [SL2Z.inv_mul_cancel, (hecke_one hℓ (by omega)).1] at h1
            exact h1.symm
          have hidx_ne0 : idx ≠ 0 := fun h => by rw [h, h0.1] at hback; omega
          refine ⟨idx - 1, Finset.mem_range.mpr (by omega), ?_⟩
          have : idx - 1 + 1 = idx := by omega
          rw [this, hback]; omega
      rw [hsum_range_eq, h0_phi, Finset.sum_congr rfl hj_phi, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_div, Finset.sum_sub_distrib, hbij_m (fun m => (m : ℚ)), sub_self, zero_div, add_zero,
        ← Finset.mul_sum, hbij_m (fun m => dedekindSum (A.d - (m : ℤ) * (cN : ℤ)) (ℓ * cN)), hA_phi]
      have hknopp := knopp_petersson_dedekind_hecke_prime_sub hℓ A.d hcN_pos
      have hfrac : (ℓ : ℚ) * (((A.a : ℚ) + (A.d : ℚ)) / (A.c : ℚ)) +
          (ℓ : ℚ) * (((A.a : ℚ) + (A.d : ℚ)) / ((ℓ : ℚ) * (A.c : ℚ))) =
          ((ℓ : ℚ) + 1) * (((A.a : ℚ) + (A.d : ℚ)) / (A.c : ℚ)) := by
        field_simp [hℓQ, hcQ]
      linear_combination hfrac - 12 * hknopp
    · -- Subcase 2b: `¬ (ℓ : ℤ) ∣ A.c`!
      -- Step 1: For `i = 0`, `α_0 * A = (ℓ*a, ℓ*b; c, d)` has `¬ ℓ ∣ c`, so `heckePerm 0 = m₀ + 1`!
      have h0_pos : 1 ≤ heckePerm hℓ A 0 := by
        by_contra hlt
        have h0p : heckePerm hℓ A 0 = 0 := by omega
        have hc := congrArg Mat2Z.c (hecke_intertwine hℓ A 0)
        rw [h0p] at hc; simp [heckeAlpha_zero] at hc
        exact hℓc ⟨(heckeMat hℓ A 0).c, by linarith⟩
      set m₀ : ℕ := heckePerm hℓ A 0 - 1
      have hm₀_lt : m₀ < ℓ := by have := heckePerm_lt hℓ A 0; omega
      have h0p_eq : heckePerm hℓ A 0 = m₀ + 1 := by omega
      -- Evaluate `rademacherPhi (heckeMat hℓ A 0)` and note `s(G₀.d, cN) = s(A.d - m₀ * cN, ℓ * cN)`!
      have h0_phi : rademacherPhi (heckeMat hℓ A 0) =
          ((ℓ : ℚ) * (A.a : ℚ) / (A.c : ℚ) + (A.d : ℚ) / ((ℓ : ℚ) * (A.c : ℚ)) - (m₀ : ℚ) / (ℓ : ℚ)) -
            12 * dedekindSum (A.d - (m₀ : ℤ) * (cN : ℤ)) (ℓ * cN) := by
        have h := hecke_intertwine hℓ A 0
        rw [h0p_eq] at h
        have ha := congrArg Mat2Z.a h; have hc := congrArg Mat2Z.c h; have hd := congrArg Mat2Z.d h
        simp [heckeAlpha_zero, heckeAlpha_succ] at ha hc hd
        have hGd_mul : (ℓ : ℤ) * (heckeMat hℓ A 0).d = A.d - (m₀ : ℤ) * A.c := by
          rw [← hc] at hd; linarith
        have hscale : dedekindSum (A.d - (m₀ : ℤ) * (cN : ℤ)) (ℓ * cN) =
            dedekindSum (heckeMat hℓ A 0).d cN := by
          rw [hcN_eq, ← hGd_mul]
          exact dedekindSum_mul_scale ℓ (by omega) (heckeMat hℓ A 0).d cN hcN_pos
        have hGdQ : ((heckeMat hℓ A 0).d : ℚ) = ((A.d : ℚ) - (m₀ : ℚ) * (A.c : ℚ)) / (ℓ : ℚ) := by
          have hcQ' : (ℓ : ℚ) * ((heckeMat hℓ A 0).d : ℚ) = (A.d : ℚ) - (m₀ : ℚ) * (A.c : ℚ) := by
            exact_mod_cast hGd_mul
          field_simp [hℓQ]; linarith
        unfold rademacherPhi
        rw [← hc, if_neg hc0, hcsgn, ← ha, hscale]
        push_cast; rw [hGdQ]; field_simp [hℓQ, hcQ]; ring
      -- Step 2: There is a unique `j_* ∈ range ℓ` with `heckePerm hℓ A (j_* + 1) = 0`!
      set idx0 : ℕ := heckePerm hℓ A⁻¹ 0
      have hidx0_lt : idx0 < ℓ + 1 := heckePerm_lt hℓ A⁻¹ 0
      have hidx0_back : heckePerm hℓ A idx0 = 0 := by
        have h1 := (hecke_mul hℓ A⁻¹ A 0).1
        rw [SL2Z.inv_mul_cancel, (hecke_one hℓ (by omega)).1] at h1
        exact h1.symm
      have hidx0_ne0 : idx0 ≠ 0 := fun h => by rw [h] at hidx0_back; omega
      set j₀ : ℕ := idx0 - 1
      have hj₀_lt : j₀ < ℓ := by omega
      have hj₀_perm : heckePerm hℓ A (j₀ + 1) = 0 := by
        have : j₀ + 1 = idx0 := by omega
        rwa [this]
      -- Evaluate `rademacherPhi (heckeMat hℓ A (j₀ + 1))`!
      have hj₀_phi : rademacherPhi (heckeMat hℓ A (j₀ + 1)) =
          ((A.a : ℚ) / ((ℓ : ℚ) * (A.c : ℚ)) + (j₀ : ℚ) / (ℓ : ℚ) + (ℓ : ℚ) * (A.d : ℚ) / (A.c : ℚ)) -
            12 * dedekindSum ((ℓ : ℤ) * A.d) cN := by
        have h := hecke_intertwine hℓ A (j₀ + 1)
        rw [hj₀_perm] at h
        have ha := congrArg Mat2Z.a h; have hc := congrArg Mat2Z.c h; have hd := congrArg Mat2Z.d h
        simp [heckeAlpha_zero, heckeAlpha_succ] at ha hc hd
        have hGc : (heckeMat hℓ A (j₀ + 1)).c = A.c := mul_left_cancel₀ hℓZ (by linarith)
        have hGaQ : ((heckeMat hℓ A (j₀ + 1)).a : ℚ) = ((A.a : ℚ) + (j₀ : ℚ) * (A.c : ℚ)) / (ℓ : ℚ) := by
          have haQ : ((heckeMat hℓ A (j₀ + 1)).a : ℚ) * (ℓ : ℚ) = (A.a : ℚ) + (j₀ : ℚ) * (A.c : ℚ) := by
            exact_mod_cast ha.symm
          field_simp [hℓQ]; linarith
        unfold rademacherPhi
        rw [hGc, if_neg hc0, hcsgn, ← hd]
        push_cast; rw [hGaQ]; field_simp [hℓQ, hcQ]; ring
      -- Step 3: For all `j ∈ (Finset.range ℓ).erase j₀`, `heckePerm hℓ A (j + 1) ≥ 1`!
      have hj_ne_pos : ∀ j ∈ (Finset.range ℓ).erase j₀, 1 ≤ heckePerm hℓ A (j + 1) := by
        intro j hj
        have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        have hj_lt : j < ℓ := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        by_contra hlt
        have h0p : heckePerm hℓ A (j + 1) = 0 := by omega
        have h1 := (hecke_mul hℓ A A⁻¹ (j + 1)).1
        have h2 := (hecke_mul hℓ A A⁻¹ (j₀ + 1)).1
        rw [SL2Z.mul_inv_cancel, (hecke_one hℓ (by omega)).1] at h1
        rw [SL2Z.mul_inv_cancel, (hecke_one hℓ (by omega)).1] at h2
        rw [h0p] at h1; rw [hj₀_perm] at h2
        omega
      have hj_ne_phi : ∀ j ∈ (Finset.range ℓ).erase j₀,
          rademacherPhi (heckeMat hℓ A (j + 1)) =
            (((A.a : ℚ) + (A.d : ℚ)) / ((ℓ : ℚ) * (A.c : ℚ)) +
              ((j : ℚ) - ((heckePerm hℓ A (j + 1) - 1 : ℕ) : ℚ)) / (ℓ : ℚ)) -
            12 * dedekindSum (A.d - ((heckePerm hℓ A (j + 1) - 1 : ℕ) : ℤ) * (cN : ℤ)) (ℓ * cN) := by
        intro j hj
        have hp1 := hj_ne_pos j hj
        set m : ℕ := heckePerm hℓ A (j + 1) - 1
        have hpm : heckePerm hℓ A (j + 1) = m + 1 := by omega
        have h := hecke_intertwine hℓ A (j + 1)
        rw [hpm] at h
        have ha := congrArg Mat2Z.a h; have hc := congrArg Mat2Z.c h; have hd := congrArg Mat2Z.d h
        simp [heckeAlpha_succ] at ha hc hd
        have hGd : (heckeMat hℓ A (j + 1)).d = A.d - (m : ℤ) * A.c := by
          have : (ℓ : ℤ) * (heckeMat hℓ A (j + 1)).d = (ℓ : ℤ) * (A.d - (m : ℤ) * A.c) := by
            rw [← hc] at hd; linarith
          exact mul_left_cancel₀ hℓZ this
        have hGc_pos : 0 < (heckeMat hℓ A (j + 1)).c := by rw [← hc]; positivity
        have hGc_abs : (heckeMat hℓ A (j + 1)).c.natAbs = ℓ * cN := by
          have h1 : (((heckeMat hℓ A (j + 1)).c.natAbs : ℕ) : ℤ) = ((ℓ * cN : ℕ) : ℤ) := by
            rw [Int.natAbs_of_nonneg hGc_pos.le, ← hc, Nat.cast_mul, hcN_eq]
          exact_mod_cast h1
        unfold rademacherPhi
        rw [if_neg hGc_pos.ne', Int.sign_eq_one_of_pos hGc_pos, hGc_abs, ← ha, ← hc, hGd, hcN_eq]
        push_cast; field_simp [hℓQ, hcQ]; ring
      -- Step 4: Bijection `(Finset.range ℓ).erase j₀ ≃ (Finset.range ℓ).erase m₀` via `j ↦ heckePerm (j + 1) - 1`!
      have hbij_erase : ∀ f : ℕ → ℚ,
          (∑ j ∈ (Finset.range ℓ).erase j₀, f (heckePerm hℓ A (j + 1) - 1)) =
            ∑ m ∈ (Finset.range ℓ).erase m₀, f m := by
        intro f
        refine Finset.sum_bij (fun j _ => heckePerm hℓ A (j + 1) - 1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro j hj
          have hp1 := hj_ne_pos j hj
          have hj_lt : j < ℓ := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
          have hlt := heckePerm_lt hℓ A (j + 1)
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (by omega)⟩
          intro hEq
          have hpEq : heckePerm hℓ A (j + 1) = heckePerm hℓ A 0 := by omega
          have h1 := (hecke_mul hℓ A A⁻¹ (j + 1)).1
          have h2 := (hecke_mul hℓ A A⁻¹ 0).1
          rw [SL2Z.mul_inv_cancel, (hecke_one hℓ (by omega)).1] at h1
          rw [SL2Z.mul_inv_cancel, (hecke_one hℓ (by omega)).1] at h2
          rw [hpEq] at h1; omega
        · intro j₁ hj₁ j₂ hj₂ hEq
          have hp1 := hj_ne_pos j₁ hj₁; have hp2 := hj_ne_pos j₂ hj₂
          have hj₁_lt : j₁ < ℓ := Finset.mem_range.mp (Finset.mem_erase.mp hj₁).2
          have hj₂_lt : j₂ < ℓ := Finset.mem_range.mp (Finset.mem_erase.mp hj₂).2
          have hpEq : heckePerm hℓ A (j₁ + 1) = heckePerm hℓ A (j₂ + 1) := by omega
          have h1 := (hecke_mul hℓ A A⁻¹ (j₁ + 1)).1
          have h2 := (hecke_mul hℓ A A⁻¹ (j₂ + 1)).1
          rw [SL2Z.mul_inv_cancel, (hecke_one hℓ (by omega)).1] at h1
          rw [SL2Z.mul_inv_cancel, (hecke_one hℓ (by omega)).1] at h2
          rw [hpEq] at h1; omega
        · intro m hm
          have hm_ne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
          have hm_lt : m < ℓ := Finset.mem_range.mp (Finset.mem_erase.mp hm).2
          set idx : ℕ := heckePerm hℓ A⁻¹ (m + 1)
          have hidx_lt : idx < ℓ + 1 := heckePerm_lt hℓ A⁻¹ (m + 1)
          have hback : heckePerm hℓ A idx = m + 1 := by
            have h1 := (hecke_mul hℓ A⁻¹ A (m + 1)).1
            rw [SL2Z.inv_mul_cancel, (hecke_one hℓ (by omega)).1] at h1
            exact h1.symm
          have hidx_ne0 : idx ≠ 0 := fun h => by rw [h, h0p_eq] at hback; omega
          have hidx_nej₀ : idx - 1 ≠ j₀ := fun h => by
            have : idx = j₀ + 1 := by omega
            rw [this, hj₀_perm] at hback; omega
          refine ⟨idx - 1, Finset.mem_erase.mpr ⟨hidx_nej₀, Finset.mem_range.mpr (by omega)⟩, ?_⟩
          have : idx - 1 + 1 = idx := by omega
          rw [this, hback]; omega
      -- Step 5: Assemble the total sum and close with Knopp–Petersson!
      have hj₀_mem : j₀ ∈ Finset.range ℓ := Finset.mem_range.mpr hj₀_lt
      have hm₀_mem : m₀ ∈ Finset.range ℓ := Finset.mem_range.mpr hm₀_lt
      rw [hsum_range_eq, h0_phi, ← Finset.add_sum_erase _ _ hj₀_mem, hj₀_phi,
        Finset.sum_congr rfl hj_ne_phi, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_erase_of_mem hj₀_mem, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_div, Finset.sum_sub_distrib, hbij_erase (fun m => (m : ℚ)),
        ← Finset.mul_sum, hbij_erase (fun m => dedekindSum (A.d - (m : ℤ) * (cN : ℤ)) (ℓ * cN)), hA_phi]
      have hcard_cast : ((ℓ - 1 : ℕ) : ℚ) = (ℓ : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
      have hsum_j : (j₀ : ℚ) + ∑ j ∈ (Finset.range ℓ).erase j₀, (j : ℚ) = ∑ j ∈ Finset.range ℓ, (j : ℚ) :=
        Finset.add_sum_erase (Finset.range ℓ) (fun j : ℕ => (j : ℚ)) hj₀_mem
      have hsum_m : (m₀ : ℚ) + ∑ m ∈ (Finset.range ℓ).erase m₀, (m : ℚ) = ∑ m ∈ Finset.range ℓ, (m : ℚ) :=
        Finset.add_sum_erase (Finset.range ℓ) (fun m : ℕ => (m : ℚ)) hm₀_mem
      have hsum_ded : dedekindSum (A.d - (m₀ : ℤ) * (cN : ℤ)) (ℓ * cN) +
          (∑ m ∈ (Finset.range ℓ).erase m₀, dedekindSum (A.d - (m : ℤ) * (cN : ℤ)) (ℓ * cN)) =
          ∑ m ∈ Finset.range ℓ, dedekindSum (A.d - (m : ℤ) * (cN : ℤ)) (ℓ * cN) :=
        Finset.add_sum_erase (Finset.range ℓ) (fun m : ℕ => dedekindSum (A.d - (m : ℤ) * (cN : ℤ)) (ℓ * cN)) hm₀_mem
      have hknopp := knopp_petersson_dedekind_hecke_prime_sub hℓ A.d hcN_pos
      have hjm_eq : (j₀ : ℚ) / (ℓ : ℚ) - (m₀ : ℚ) / (ℓ : ℚ) +
          ((∑ j ∈ (Finset.range ℓ).erase j₀, (j : ℚ)) - ∑ m ∈ (Finset.range ℓ).erase m₀, (m : ℚ)) / (ℓ : ℚ) = 0 := by
        field_simp [hℓQ]; linarith
      have hfrac : (ℓ : ℚ) * (A.a : ℚ) / (A.c : ℚ) + (A.d : ℚ) / ((ℓ : ℚ) * (A.c : ℚ)) +
          ((A.a : ℚ) / ((ℓ : ℚ) * (A.c : ℚ)) + (ℓ : ℚ) * (A.d : ℚ) / (A.c : ℚ)) +
          ((ℓ : ℚ) - 1) * (((A.a : ℚ) + (A.d : ℚ)) / ((ℓ : ℚ) * (A.c : ℚ))) =
          ((ℓ : ℚ) + 1) * (((A.a : ℚ) + (A.d : ℚ)) / (A.c : ℚ)) := by
        field_simp [hℓQ, hcQ]; ring
      rw [hcard_cast]
      linear_combination hfrac + hjm_eq - 12 * hsum_ded - 12 * hknopp

lemma rademacherPhiInt_hecke_eigenvalue {ℓ : ℕ} (hℓ : ℓ.Prime) (M : SL2Z) :
    (∑ i ∈ Finset.range (ℓ + 1), rademacherPhiInt (heckeMat hℓ M i)) =
      ((ℓ : ℤ) + 1) * rademacherPhiInt M := by
  have hQ := rademacherPhi_hecke_eigenvalue hℓ M
  have hL : ((∑ i ∈ Finset.range (ℓ + 1), rademacherPhiInt (heckeMat hℓ M i) : ℤ) : ℚ) =
      ∑ i ∈ Finset.range (ℓ + 1), rademacherPhi (heckeMat hℓ M i) := by
    push_cast; refine Finset.sum_congr rfl fun i _ => rademacherPhiInt_spec _
  have hR : ((((ℓ : ℤ) + 1) * rademacherPhiInt M : ℤ) : ℚ) =
      ((ℓ : ℚ) + 1) * rademacherPhi M := by
    push_cast; rw [rademacherPhiInt_spec]
  exact_mod_cast (hL.trans (hQ.trans hR.symm))

/-- $T^q$ 행렬 ($q \in \mathbb{Z}$): $\begin{pmatrix} 1 & q \\ 0 & 1 \end{pmatrix}$. -/
def SL2Z.Tpow (q : ℤ) : SL2Z := ⟨1, q, 0, 1, by ring⟩

@[simp] lemma SL2Z.Tpow_a (q : ℤ) : (SL2Z.Tpow q).a = 1 := rfl
@[simp] lemma SL2Z.Tpow_b (q : ℤ) : (SL2Z.Tpow q).b = q := rfl
@[simp] lemma SL2Z.Tpow_c (q : ℤ) : (SL2Z.Tpow q).c = 0 := rfl
@[simp] lemma SL2Z.Tpow_d (q : ℤ) : (SL2Z.Tpow q).d = 1 := rfl

lemma rademacherPhiInt_Tpow (q : ℤ) : rademacherPhiInt (SL2Z.Tpow q) = q := by
  have h := rademacherPhiInt_spec (SL2Z.Tpow q)
  unfold rademacherPhi at h
  simp [SL2Z.Tpow] at h
  exact_mod_cast h

lemma rademacherPhiInt_Tpow_mul (q : ℤ) (M : SL2Z) :
    rademacherPhiInt (SL2Z.Tpow q * M) = rademacherPhiInt M + q := by
  have h := rademacherPhiInt_mul (SL2Z.Tpow q) M
  rw [rademacherPhiInt_Tpow] at h
  simp [SL2Z.Tpow_c] at h; linarith

lemma rademacherPhiInt_mul_Tpow (M : SL2Z) (q : ℤ) :
    rademacherPhiInt (M * SL2Z.Tpow q) = rademacherPhiInt M + q := by
  have h := rademacherPhiInt_mul M (SL2Z.Tpow q)
  rw [rademacherPhiInt_Tpow] at h
  simp [SL2Z.Tpow_c] at h; linarith

/-- **정리 108.3 (`rademacher_phi_and_mazur_dedekind_exact_hecke_eigenform`)**:
1. 임의의 소수 $\ell$과 $M \in \mathrm{SL}_2(\mathbb{Z})$에서
   $\sum_{i = 0}^{\ell} \Phi_{\mathbb{Z}}(\gamma_i) = (\ell + 1)\,\Phi_{\mathbb{Z}}(M)$.
2. 합성수 포함 모든 $N \ge 1$, $\gcd(N, \ell) = 1$인 모든 소수 $\ell$, 모든 $M \in \Gamma_0(N)$에서
   **(1977 Mazur–Dedekind 정확한 $\mathbb{Z}$ 위 헤케 고유치 정리)**:
   $$(T_\ell D_N)(M) := \sum_{i = 0}^{\ell} D_N(\gamma_i) = (\ell + 1)\,D_N(M)!$$ -/
theorem rademacher_phi_and_mazur_dedekind_exact_hecke_eigenform :
    (∀ {ℓ : ℕ} (hℓ : ℓ.Prime) (M : SL2Z),
      (∑ i ∈ Finset.range (ℓ + 1), rademacherPhiInt (heckeMat hℓ M i)) =
        ((ℓ : ℤ) + 1) * rademacherPhiInt M) ∧
    (∀ {N ℓ : ℕ} (_hN : 1 ≤ N) (hℓ : ℓ.Prime) (hcop : Nat.Coprime N ℓ)
      (M : SL2Z) (hM : (N : ℤ) ∣ M.c),
      (∑ i ∈ Finset.range (ℓ + 1),
        dedekindMazurHom N (heckeMat hℓ M i) (heckeMat_gamma0 hℓ hcop hM i)) =
      ((ℓ : ℤ) + 1) * dedekindMazurHom N M hM) := by
  refine ⟨fun hℓ M => rademacherPhiInt_hecke_eigenvalue hℓ M, ?_⟩
  intro N ℓ hN hℓ hcop M hM
  have hN_pos : 0 < N := by omega
  have hNZ : (N : ℤ) ≠ 0 := by exact_mod_cast hN_pos.ne'
  have hℓ_pos : 0 < ℓ := hℓ.pos
  -- Define `q_i : ℤ` and `r_i : ℕ` for `i ∈ range (ℓ + 1)`:
  -- `i = 0 => q = 0, r = 0`; `i = j + 1 => q = (N * j) / ℓ, r = (N * j) % ℓ + 1`.
  let qf : ℕ → ℤ := fun i => if i = 0 then 0 else ((N * (i - 1) / ℓ : ℕ) : ℤ)
  let rf : ℕ → ℕ := fun i => if i = 0 then 0 else (N * (i - 1)) % ℓ + 1
  have hrf_lt : ∀ i : ℕ, rf i < ℓ + 1 := by
    intro i; dsimp only [rf]; split_ifs
    · omega
    · have := Nat.mod_lt (N * (i - 1)) hℓ_pos; omega
  -- Key intertwining under `conjDiag N`:
  -- `heckeAlpha ℓ (rf i) * (conjDiag N M hM).toMat2Z = (Tpow (-qf i) * conjDiag N (heckeMat hℓ M i) _ * Tpow (qf (heckePerm hℓ M i))).toMat2Z * heckeAlpha ℓ (rf (heckePerm hℓ M i))`!
  have hconj_eq : ∀ i : ℕ,
      heckeMat hℓ (SL2Z.conjDiag N M hM) (rf i) =
        SL2Z.Tpow (-qf i) * SL2Z.conjDiag N (heckeMat hℓ M i) (heckeMat_gamma0 hℓ hcop hM i) *
          SL2Z.Tpow (qf (heckePerm hℓ M i)) := by
    intro i
    set G : SL2Z := heckeMat hℓ M i
    have hG : (N : ℤ) ∣ G.c := heckeMat_gamma0 hℓ hcop hM i
    set k : ℕ := heckePerm hℓ M i
    have hint := hecke_intertwine hℓ M i
    -- Use diagonal matrix `D_N = diag(N, 1)`: `D_N * α_i = Tpow(qf i) * α_{rf i} * D_N`!
    let DN : Mat2Z := ⟨(N : ℤ), 0, 0, 1⟩
    have hD_conj : ∀ (X : SL2Z) (hX : (N : ℤ) ∣ X.c),
        DN * X.toMat2Z = (SL2Z.conjDiag N X hX).toMat2Z * DN := by
      intro X hX
      have hc : (N : ℤ) * (X.c / (N : ℤ)) = X.c := Int.mul_ediv_cancel' hX
      ext <;> simp [DN, SL2Z.conjDiag] <;> linarith
    have hD_alpha : ∀ idx : ℕ,
        DN * heckeAlpha ℓ idx = (SL2Z.Tpow (qf idx)).toMat2Z * heckeAlpha ℓ (rf idx) * DN := by
      intro idx
      rcases idx with _ | j
      · ext <;> simp [DN, qf, rf, heckeAlpha_zero, SL2Z.Tpow] <;> ring
      · have hdiv : ℓ * (N * j / ℓ) + (N * j) % ℓ = N * j := Nat.div_add_mod (N * j) ℓ
        have hdivZ : (ℓ : ℤ) * ((N * j / ℓ : ℕ) : ℤ) + ((N * j) % ℓ : ℕ) = (N : ℤ) * (j : ℤ) := by
          exact_mod_cast hdiv
        ext <;> simp [DN, qf, rf, heckeAlpha_succ, SL2Z.Tpow] <;> linarith
    -- Multiply `hint : α_i * M = G * α_k` on the left by `DN`!
    have hmul : ((SL2Z.Tpow (qf i)).toMat2Z * heckeAlpha ℓ (rf i) * (SL2Z.conjDiag N M hM).toMat2Z) * DN =
        ((SL2Z.conjDiag N G hG).toMat2Z * (SL2Z.Tpow (qf k)).toMat2Z * heckeAlpha ℓ (rf k)) * DN := by
      calc ((SL2Z.Tpow (qf i)).toMat2Z * heckeAlpha ℓ (rf i) * (SL2Z.conjDiag N M hM).toMat2Z) * DN
          = ((SL2Z.Tpow (qf i)).toMat2Z * heckeAlpha ℓ (rf i)) * ((SL2Z.conjDiag N M hM).toMat2Z * DN) := by
              rw [Mat2Z.mul_assoc]
        _ = ((SL2Z.Tpow (qf i)).toMat2Z * heckeAlpha ℓ (rf i)) * (DN * M.toMat2Z) := by
              rw [← hD_conj M hM]
        _ = ((SL2Z.Tpow (qf i)).toMat2Z * heckeAlpha ℓ (rf i) * DN) * M.toMat2Z := by
              rw [← Mat2Z.mul_assoc]
        _ = (DN * heckeAlpha ℓ i) * M.toMat2Z := by rw [← hD_alpha i]
        _ = DN * (heckeAlpha ℓ i * M.toMat2Z) := Mat2Z.mul_assoc _ _ _
        _ = DN * (G.toMat2Z * heckeAlpha ℓ k) := by rw [hint]
        _ = (DN * G.toMat2Z) * heckeAlpha ℓ k := (Mat2Z.mul_assoc _ _ _).symm
        _ = ((SL2Z.conjDiag N G hG).toMat2Z * DN) * heckeAlpha ℓ k := by rw [hD_conj G hG]
        _ = (SL2Z.conjDiag N G hG).toMat2Z * (DN * heckeAlpha ℓ k) := Mat2Z.mul_assoc _ _ _
        _ = (SL2Z.conjDiag N G hG).toMat2Z * ((SL2Z.Tpow (qf k)).toMat2Z * heckeAlpha ℓ (rf k) * DN) := by
              rw [hD_alpha k]
        _ = ((SL2Z.conjDiag N G hG).toMat2Z * (SL2Z.Tpow (qf k)).toMat2Z * heckeAlpha ℓ (rf k)) * DN := by
              rw [← Mat2Z.mul_assoc, ← Mat2Z.mul_assoc]
    -- Cancel `DN` on the right (`N ≠ 0`)!
    have hcancel : (SL2Z.Tpow (qf i)).toMat2Z * heckeAlpha ℓ (rf i) * (SL2Z.conjDiag N M hM).toMat2Z =
        (SL2Z.conjDiag N G hG).toMat2Z * (SL2Z.Tpow (qf k)).toMat2Z * heckeAlpha ℓ (rf k) := by
      have ha := congrArg Mat2Z.a hmul; have hb := congrArg Mat2Z.b hmul
      have hc := congrArg Mat2Z.c hmul; have hd := congrArg Mat2Z.d hmul
      simp only [Mat2Z.mul_a, Mat2Z.mul_b, Mat2Z.mul_c, Mat2Z.mul_d, DN, mul_zero, add_zero, zero_add, mul_one] at ha hb hc hd
      ext
      · exact mul_right_cancel₀ hNZ ha
      · exact hb
      · exact mul_right_cancel₀ hNZ hc
      · exact hd
    -- Multiply on the left by `(Tpow (-qf i)).toMat2Z`!
    have hfinal : heckeAlpha ℓ (rf i) * (SL2Z.conjDiag N M hM).toMat2Z =
        (SL2Z.Tpow (-qf i) * SL2Z.conjDiag N G hG * SL2Z.Tpow (qf k)).toMat2Z * heckeAlpha ℓ (rf k) := by
      have hTinv : (SL2Z.Tpow (-qf i)).toMat2Z * (SL2Z.Tpow (qf i)).toMat2Z = ⟨1, 0, 0, 1⟩ := by
        ext <;> simp [SL2Z.Tpow]
      have h1 : (SL2Z.Tpow (-qf i)).toMat2Z *
          ((SL2Z.Tpow (qf i)).toMat2Z * heckeAlpha ℓ (rf i) * (SL2Z.conjDiag N M hM).toMat2Z) =
          (SL2Z.Tpow (-qf i)).toMat2Z *
          ((SL2Z.conjDiag N G hG).toMat2Z * (SL2Z.Tpow (qf k)).toMat2Z * heckeAlpha ℓ (rf k)) :=
        congrArg ((SL2Z.Tpow (-qf i)).toMat2Z * ·) hcancel
      have hL : (SL2Z.Tpow (-qf i)).toMat2Z *
          ((SL2Z.Tpow (qf i)).toMat2Z * heckeAlpha ℓ (rf i) * (SL2Z.conjDiag N M hM).toMat2Z) =
          heckeAlpha ℓ (rf i) * (SL2Z.conjDiag N M hM).toMat2Z := by
        rw [← Mat2Z.mul_assoc, ← Mat2Z.mul_assoc, hTinv]
        ext <;> simp
      rw [hL] at h1
      rw [h1, SL2Z.toMat2Z_mul, SL2Z.toMat2Z_mul, Mat2Z.mul_assoc, Mat2Z.mul_assoc, Mat2Z.mul_assoc]
    exact (hecke_eq_of_intertwine hℓ (SL2Z.conjDiag N M hM) _ (hrf_lt k) hfinal).2
  -- Show `rf` is a bijection on `Finset.range (ℓ + 1)`!
  have hrf_bij : ∀ f : ℕ → ℤ,
      (∑ i ∈ Finset.range (ℓ + 1), f (rf i)) = ∑ i ∈ Finset.range (ℓ + 1), f i := by
    intro f
    have hsplit : ∀ g : ℕ → ℤ, (∑ i ∈ Finset.range (ℓ + 1), g i) = g 0 + ∑ j ∈ Finset.range ℓ, g (j + 1) := by
      intro g; rw [Finset.sum_range_succ']; ring
    rw [hsplit, hsplit]
    have hr0 : rf 0 = 0 := rfl
    rw [hr0]; congr 1
    have hcop_sym : Nat.Coprime N ℓ := hcop
    refine Finset.sum_bij (fun j _ => (N * j) % ℓ) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hℓ_pos)
    · intro j₁ hj₁ j₂ hj₂ hEq
      have hj₁_lt : j₁ < ℓ := Finset.mem_range.mp hj₁
      have hj₂_lt : j₂ < ℓ := Finset.mem_range.mp hj₂
      have hdvd : (ℓ : ℤ) ∣ (N : ℤ) * ((j₁ : ℤ) - (j₂ : ℤ)) := by
        have h1 : ((N * j₁ : ℕ) : ℤ) % (ℓ : ℤ) = ((N * j₂ : ℕ) : ℤ) % (ℓ : ℤ) := by exact_mod_cast hEq
        have h2 : (((N * j₁ : ℕ) : ℤ) - ((N * j₂ : ℕ) : ℤ)) % (ℓ : ℤ) = 0 := by
          rw [Int.sub_emod, h1, sub_self, Int.zero_emod]
        simpa [mul_sub] using Int.dvd_of_emod_eq_zero h2
      have hcopZ : IsCoprime (ℓ : ℤ) (N : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_sym.symm
      rcases hcopZ.dvd_of_dvd_mul_left hdvd with ⟨t, ht⟩
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero] at ht; omega
    · intro s hs
      have hs_lt : s < ℓ := Finset.mem_range.mp hs
      set Ninv : ℕ := ((Nat.gcdA N ℓ % (ℓ : ℤ) + (ℓ : ℤ)) % (ℓ : ℤ)).toNat
      have hNinv : (N * Ninv) % ℓ = 1 % ℓ := by
        have hbez : (N : ℤ) * Nat.gcdA N ℓ + (ℓ : ℤ) * Nat.gcdB N ℓ = 1 := by
          have := Nat.gcd_eq_gcd_ab N ℓ; rw [hcop_sym.gcd_eq_one, Nat.cast_one] at this; linarith
        have hnn := Int.emod_nonneg (Nat.gcdA N ℓ % (ℓ : ℤ) + (ℓ : ℤ)) (by exact_mod_cast hℓ_pos.ne' : (ℓ : ℤ) ≠ 0)
        have hcast : (Ninv : ℤ) = (Nat.gcdA N ℓ % (ℓ : ℤ) + (ℓ : ℤ)) % (ℓ : ℤ) := Int.toNat_of_nonneg hnn
        have hcong : ((N : ℤ) * (Ninv : ℤ)) % (ℓ : ℤ) = 1 % (ℓ : ℤ) := by
          rw [hcast, Int.mul_emod, Int.emod_emod, Int.add_emod, Int.emod_self, add_zero, Int.emod_emod,
            Int.emod_emod, ← Int.mul_emod]
          have h1 : (N : ℤ) * Nat.gcdA N ℓ = 1 + (-Nat.gcdB N ℓ) * (ℓ : ℤ) := by linarith
          rw [h1, Int.add_mul_emod_self_right]
        exact_mod_cast hcong
      set j : ℕ := (Ninv * s) % ℓ
      refine ⟨j, Finset.mem_range.mpr (Nat.mod_lt _ hℓ_pos), ?_⟩
      calc (N * ((Ninv * s) % ℓ)) % ℓ
          = (N * (Ninv * s)) % ℓ := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((N * Ninv) * s) % ℓ := by rw [mul_assoc]
        _ = (((N * Ninv) % ℓ) * s) % ℓ := by
              rw [Nat.mul_mod (N * Ninv) s, ← Nat.mod_mod (N * Ninv) ℓ, ← Nat.mul_mod, Nat.mod_mod]
        _ = ((1 % ℓ) * s) % ℓ := by rw [hNinv]
        _ = (1 * s) % ℓ := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = s := by rw [one_mul, Nat.mod_eq_of_lt hs_lt]
    · intro j _; dsimp only [rf]; simp
  -- Now evaluate `∑ i, rademacherPhiInt (conjDiag N (heckeMat hℓ M i) _) = (ℓ + 1) * rademacherPhiInt (conjDiag N M hM)`!
  have hsum_conj : (∑ i ∈ Finset.range (ℓ + 1),
        rademacherPhiInt (SL2Z.conjDiag N (heckeMat hℓ M i) (heckeMat_gamma0 hℓ hcop hM i))) =
      ((ℓ : ℤ) + 1) * rademacherPhiInt (SL2Z.conjDiag N M hM) := by
    have hterm : ∀ i ∈ Finset.range (ℓ + 1),
        rademacherPhiInt (heckeMat hℓ (SL2Z.conjDiag N M hM) (rf i)) =
          rademacherPhiInt (SL2Z.conjDiag N (heckeMat hℓ M i) (heckeMat_gamma0 hℓ hcop hM i)) -
            qf i + qf (heckePerm hℓ M i) := by
      intro i _
      rw [hconj_eq i, rademacherPhiInt_mul_Tpow, rademacherPhiInt_Tpow_mul]; ring
    have h1 := rademacherPhiInt_hecke_eigenvalue hℓ (SL2Z.conjDiag N M hM)
    rw [← hrf_bij (fun idx => rademacherPhiInt (heckeMat hℓ (SL2Z.conjDiag N M hM) idx)),
      Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      heckePerm_bij hℓ M qf] at h1
    linarith
  have hsum_orig := rademacherPhiInt_hecke_eigenvalue hℓ M
  unfold dedekindMazurHom
  rw [Finset.sum_sub_distrib, hsum_orig, hsum_conj]; ring

/-! ## 제4부: Atkin–Lehner 대합 $W_N$과 복소켤레 대합 $\iota$의 정확한 $(-1)$-고유공간 -/

/-- Atkin–Lehner 대합 $W_N : \Gamma_0(N) \to \Gamma_0(N)$:
    $W_N\!\begin{pmatrix} a & b \\ N c' & d \end{pmatrix} = \begin{pmatrix} d & -c' \\ -N b & a \end{pmatrix}$. -/
def atkinLehner (N : ℕ) (M : SL2Z) (hM : (N : ℤ) ∣ M.c) : SL2Z :=
  ⟨M.d, -(M.c / (N : ℤ)), -((N : ℤ) * M.b), M.a, by
    have hc : (N : ℤ) * (M.c / (N : ℤ)) = M.c := Int.mul_ediv_cancel' hM
    have hdet := M.det_eq
    linear_combination hdet - M.b * hc⟩

@[simp] lemma atkinLehner_a (N : ℕ) (M : SL2Z) (hM : (N : ℤ) ∣ M.c) :
    (atkinLehner N M hM).a = M.d := rfl
@[simp] lemma atkinLehner_b (N : ℕ) (M : SL2Z) (hM : (N : ℤ) ∣ M.c) :
    (atkinLehner N M hM).b = -(M.c / (N : ℤ)) := rfl
@[simp] lemma atkinLehner_c (N : ℕ) (M : SL2Z) (hM : (N : ℤ) ∣ M.c) :
    (atkinLehner N M hM).c = -((N : ℤ) * M.b) := rfl
@[simp] lemma atkinLehner_d (N : ℕ) (M : SL2Z) (hM : (N : ℤ) ∣ M.c) :
    (atkinLehner N M hM).d = M.a := rfl

lemma atkinLehner_gamma0 (N : ℕ) (M : SL2Z) (hM : (N : ℤ) ∣ M.c) :
    (N : ℤ) ∣ (atkinLehner N M hM).c :=
  ⟨-M.b, by simp [atkinLehner]⟩

lemma atkinLehner_involutive {N : ℕ} (hN : 1 ≤ N) (M : SL2Z) (hM : (N : ℤ) ∣ M.c) :
    atkinLehner N (atkinLehner N M hM) (atkinLehner_gamma0 N M hM) = M := by
  have hNZ : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hc : (N : ℤ) * (M.c / (N : ℤ)) = M.c := Int.mul_ediv_cancel' hM
  have hb : -((N : ℤ) * M.b) / (N : ℤ) = -M.b := by
    rw [show -((N : ℤ) * M.b) = (N : ℤ) * (-M.b) by ring, Int.mul_ediv_cancel_left _ hNZ]
  ext <;> simp [atkinLehner, hb, hc]

lemma atkinLehner_mul {N : ℕ} (hN : 1 ≤ N) {A B : SL2Z}
    (hA : (N : ℤ) ∣ A.c) (hB : (N : ℤ) ∣ B.c) (hAB : (N : ℤ) ∣ (A * B).c) :
    atkinLehner N (A * B) hAB = atkinLehner N A hA * atkinLehner N B hB := by
  have hNZ : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hAc := Int.mul_ediv_cancel' hA
  have hBc := Int.mul_ediv_cancel' hB
  have hABc := Int.mul_ediv_cancel' hAB
  have hdiv : (A * B).c / (N : ℤ) = (A.c / (N : ℤ)) * B.a + A.d * (B.c / (N : ℤ)) := by
    apply mul_left_cancel₀ hNZ
    have hmul : (A * B).c = A.c * B.a + A.d * B.c := rfl
    linear_combination hABc - B.a * hAc - A.d * hBc + hmul
  ext
  · simp [atkinLehner]; linear_combination -B.b * hAc
  · change -((A * B).c / (N : ℤ)) = _; rw [hdiv]; simp [atkinLehner]
  · simp [atkinLehner]; ring
  · simp [atkinLehner]; linear_combination -A.b * hBc

/-- 복소켤레 대합 $\iota : \mathrm{SL}_2(\mathbb{Z}) \to \mathrm{SL}_2(\mathbb{Z})$:
    $\iota\!\begin{pmatrix} a & b \\ c & d \end{pmatrix} = \begin{pmatrix} a & -b \\ -c & d \end{pmatrix}$. -/
def complexConj (M : SL2Z) : SL2Z :=
  ⟨M.a, -M.b, -M.c, M.d, by have := M.det_eq; linarith⟩

@[simp] lemma complexConj_a (M : SL2Z) : (complexConj M).a = M.a := rfl
@[simp] lemma complexConj_b (M : SL2Z) : (complexConj M).b = -M.b := rfl
@[simp] lemma complexConj_c (M : SL2Z) : (complexConj M).c = -M.c := rfl
@[simp] lemma complexConj_d (M : SL2Z) : (complexConj M).d = M.d := rfl

lemma complexConj_gamma0 {N : ℕ} {M : SL2Z} (hM : (N : ℤ) ∣ M.c) :
    (N : ℤ) ∣ (complexConj M).c :=
  dvd_neg.mpr hM

lemma complexConj_involutive (M : SL2Z) : complexConj (complexConj M) = M := by
  ext <;> simp

lemma complexConj_mul (A B : SL2Z) : complexConj (A * B) = complexConj A * complexConj B := by
  ext <;> simp <;> ring

private lemma rademacherPhiInt_S_conj (X : SL2Z) :
    rademacherPhiInt (SL2Z.S * X * SL2Z.S⁻¹) =
      rademacherPhiInt X - 3 * Int.sign (X.c * X.a) - 3 * Int.sign (X.a * X.b) := by
  have h1 := rademacherPhiInt_mul (SL2Z.S * X) SL2Z.S⁻¹
  have h2 := rademacherPhiInt_mul SL2Z.S X
  have hSinv_eq : SL2Z.S⁻¹ = -SL2Z.S := by ext <;> simp [SL2Z.S, SL2Z.inv, SL2Z.neg]
  have hPhi_Sinv : rademacherPhiInt SL2Z.S⁻¹ = 0 := by
    have hQ := rademacherPhiInt_spec SL2Z.S⁻¹
    rw [hSinv_eq, rademacherPhi_neg, rademacherPhi_S] at hQ
    exact_mod_cast hQ
  rw [rademacherPhiInt_S, zero_add] at h2
  rw [hPhi_Sinv, add_zero, h2] at h1
  have hSc : SL2Z.S.c = 1 := rfl
  have hSXc : (SL2Z.S * X).c = X.a := by simp [SL2Z.S]
  have hSinv_c : SL2Z.S⁻¹.c = -1 := by simp [SL2Z.S, SL2Z.inv]
  have hSXS_c : (SL2Z.S * X * SL2Z.S⁻¹).c = -X.b := by simp [SL2Z.S, SL2Z.inv]
  rw [hSc, one_mul, hSXc, hSinv_c, hSXS_c] at h1
  have hmul : X.a * -1 * -X.b = X.a * X.b := by ring
  rw [hmul] at h1
  linarith

lemma rademacherPhi_complexConj (M : SL2Z) : rademacherPhi (complexConj M) = -rademacherPhi M := by
  unfold rademacherPhi
  by_cases hc : M.c = 0
  · have hcc : (complexConj M).c = 0 := by simp [hc]
    rw [if_pos hcc, if_pos hc]; simp [complexConj]; ring
  · have hcc : (complexConj M).c ≠ 0 := by simp [hc]
    rw [if_neg hcc, if_neg hc]
    simp only [complexConj_a, complexConj_c, complexConj_d, Int.sign_neg, Int.natAbs_neg, Int.cast_neg]
    ring

lemma rademacherPhiInt_complexConj (M : SL2Z) :
    rademacherPhiInt (complexConj M) = -rademacherPhiInt M := by
  have h1 := rademacherPhiInt_spec (complexConj M)
  have h2 := rademacherPhiInt_spec M
  rw [rademacherPhi_complexConj] at h1
  have hQ : (rademacherPhiInt (complexConj M) : ℚ) = ((-rademacherPhiInt M : ℤ) : ℚ) := by
    push_cast; linarith
  exact_mod_cast hQ

/-- **정리 108.4 (`mazur_dedekind_atkin_lehner_and_complex_conjugation_eigenspaces`)**:
모든 $N \ge 1$과 모든 $M \in \Gamma_0(N)$에 대해:
1. $W_N$과 $\iota$는 $\Gamma_0(N)$의 대합적 군 자기동형사상($W_N^2 = \mathrm{id}$, $\iota^2 = \mathrm{id}$)이다;
2. **Atkin–Lehner $(-1)$-고유공간**: $D_N(W_N(M)) = -D_N(M)$ (정확히 $\mathbb{Z}$에서!);
3. **복소켤레 $(-1)$-고유공간**: $D_N(\iota(M)) = -D_N(M)$ (정확히 $\mathbb{Z}$에서!). -/
theorem mazur_dedekind_atkin_lehner_and_complex_conjugation_eigenspaces :
    (∀ {N : ℕ} (_hN : 1 ≤ N) (M : SL2Z) (hM : (N : ℤ) ∣ M.c),
      atkinLehner N (atkinLehner N M hM) (atkinLehner_gamma0 N M hM) = M ∧
      complexConj (complexConj M) = M) ∧
    (∀ {N : ℕ} (hN : 1 ≤ N) (M : SL2Z) (hM : (N : ℤ) ∣ M.c),
      dedekindMazurHom N (atkinLehner N M hM) (atkinLehner_gamma0 N M hM) =
        -dedekindMazurHom N M hM) ∧
    (∀ {N : ℕ} (hN : 1 ≤ N) (M : SL2Z) (hM : (N : ℤ) ∣ M.c),
      dedekindMazurHom N (complexConj M) (complexConj_gamma0 hM) =
        -dedekindMazurHom N M hM) := by
  refine ⟨fun hN M hM => ⟨atkinLehner_involutive hN M hM, complexConj_involutive M⟩, ?_, ?_⟩
  · intro N hN M hM
    have hN_pos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast (by omega : 0 < N)
    have hNZ : (N : ℤ) ≠ 0 := hN_pos.ne'
    have hc : (N : ℤ) * (M.c / (N : ℤ)) = M.c := Int.mul_ediv_cancel' hM
    -- `atkinLehner N M hM = S * conjDiag N M hM * S⁻¹`
    have hW_eq : atkinLehner N M hM = SL2Z.S * SL2Z.conjDiag N M hM * SL2Z.S⁻¹ := by
      ext <;> simp [atkinLehner, SL2Z.conjDiag, SL2Z.S, SL2Z.inv]
    -- `conjDiag N (atkinLehner N M hM) _ = S * M * S⁻¹`
    have hWc_eq : SL2Z.conjDiag N (atkinLehner N M hM) (atkinLehner_gamma0 N M hM) =
        SL2Z.S * M * SL2Z.S⁻¹ := by
      have hb : -((N : ℤ) * M.b) / (N : ℤ) = -M.b := by
        rw [show -((N : ℤ) * M.b) = (N : ℤ) * (-M.b) by ring, Int.mul_ediv_cancel_left _ hNZ]
      ext <;> simp [atkinLehner, SL2Z.conjDiag, SL2Z.S, hb]
      linear_combination hc
    -- Signs of `(conjDiag N M hM).c * a` and `(conjDiag N M hM).a * b` match `M`!
    have hsgn_N : Int.sign (N : ℤ) = 1 := Int.sign_eq_one_of_pos hN_pos
    have hsgn_ca : Int.sign ((SL2Z.conjDiag N M hM).c * (SL2Z.conjDiag N M hM).a) =
        Int.sign (M.c * M.a) := by
      have h1 : M.c * M.a = (N : ℤ) * ((M.c / (N : ℤ)) * M.a) := by linear_combination -M.a * hc
      conv_rhs => rw [h1, Int.sign_mul, hsgn_N, one_mul]
      rfl
    have hsgn_ab : Int.sign ((SL2Z.conjDiag N M hM).a * (SL2Z.conjDiag N M hM).b) =
        Int.sign (M.a * M.b) := by
      have h1 : (SL2Z.conjDiag N M hM).a * (SL2Z.conjDiag N M hM).b = (N : ℤ) * (M.a * M.b) := by
        simp [SL2Z.conjDiag]; ring
      rw [h1, Int.sign_mul, hsgn_N, one_mul]
    unfold dedekindMazurHom
    rw [hWc_eq, hW_eq, rademacherPhiInt_S_conj, rademacherPhiInt_S_conj, hsgn_ca, hsgn_ab]
    ring
  · intro N hN M hM
    have hNZ : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hconj_comm : SL2Z.conjDiag N (complexConj M) (complexConj_gamma0 hM) =
        complexConj (SL2Z.conjDiag N M hM) := by
      have hc : (N : ℤ) * (M.c / (N : ℤ)) = M.c := Int.mul_ediv_cancel' hM
      have hdiv : (-M.c) / (N : ℤ) = -(M.c / (N : ℤ)) := by
        rw [show -M.c = (N : ℤ) * (-(M.c / (N : ℤ))) by linear_combination hc,
          Int.mul_ediv_cancel_left _ hNZ]
      ext <;> simp [SL2Z.conjDiag, complexConj, hdiv]
    unfold dedekindMazurHom
    rw [hconj_comm, rademacherPhiInt_complexConj, rademacherPhiInt_complexConj]
    ring

/-! ## 제5부: 1972 Manin 모듈러 심볼 관계식, $b = 1$ 폐형식, 그리고 1977 Mazur 아이젠슈타인 이데알 소멸 정리 -/

/-- **$b = 1$ 정확 폐형식**: 모든 $p \ge 5$와 $a d = p + 1$ ($a, d \ge 1$)에 대해
    $$D_p\!\begin{pmatrix} a & 1 \\ p & d \end{pmatrix} = -2 (a + d - 3).$$ -/
lemma dedekindMazurHom_b1_formula {p a d : ℕ} (hp : 5 ≤ p) (hd : 1 ≤ d) (had : a * d = p + 1) :
    let M : SL2Z := ⟨(a : ℤ), 1, (p : ℤ), (d : ℤ), by
      have hZ : (a : ℤ) * (d : ℤ) = (p : ℤ) + 1 := by exact_mod_cast had
      linarith⟩
    dedekindMazurHom p M (dvd_refl (p : ℤ)) = -2 * ((a : ℤ) + (d : ℤ) - 3) := by
  intro M
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hd_pos : 0 < d := by omega
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hp_pos : 0 < p := by omega
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  have hadQ : (a : ℚ) * (d : ℚ) = (p : ℚ) + 1 := by exact_mod_cast had
  -- Compute `D_p(M)` directly in `ℚ` using `rademacherPhi` and reciprocity for `(p, d)`!
  suffices hQ : (dedekindMazurHom p M (dvd_refl (p : ℤ)) : ℚ) = -2 * ((a : ℚ) + (d : ℚ) - 3) by
    have hR : ((-2 * ((a : ℤ) + (d : ℤ) - 3) : ℤ) : ℚ) = -2 * ((a : ℚ) + (d : ℚ) - 3) := by push_cast; ring
    exact_mod_cast (hQ.trans hR.symm)
  unfold dedekindMazurHom
  rw [Int.cast_sub, rademacherPhiInt_spec, rademacherPhiInt_spec]
  have h1 : rademacherPhi M = ((a : ℚ) + (d : ℚ)) / (p : ℚ) - 12 * dedekindSum (d : ℤ) p := by
    unfold rademacherPhi
    have hMc : M.c = (p : ℤ) := rfl
    rw [hMc, if_neg hpZ, Int.sign_eq_one_of_pos (by exact_mod_cast hp_pos), Int.natAbs_natCast]
    simp only [M, Int.cast_natCast]; push_cast; ring
  have h2 : rademacherPhi (SL2Z.conjDiag p M (dvd_refl (p : ℤ))) = (a : ℚ) + (d : ℚ) := by
    unfold rademacherPhi
    have hc : (SL2Z.conjDiag p M (dvd_refl (p : ℤ))).c = 1 := Int.ediv_self hpZ
    rw [hc, if_neg one_ne_zero, Int.sign_one, Int.natAbs_one, dedekindSum_k_eq_one]
    simp [SL2Z.conjDiag, M]
  have hcop : Nat.Coprime d p := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1' : Nat.gcd d p ∣ a * d := dvd_mul_of_dvd_right (Nat.gcd_dvd_left d p) a
    have h2' : Nat.gcd d p ∣ p := Nat.gcd_dvd_right d p
    rw [had] at h1'
    have h3' : Nat.gcd d p ∣ 1 := (Nat.dvd_add_right h2').mp h1'
    exact Nat.eq_one_of_dvd_one h3'
  have hrec := dedekind_reciprocity_exact_integer hd (by omega : 1 ≤ p) hcop
  -- Since `p = -1 + a * d`, `dedekindSum p d = -dedekindSum 1 d`!
  have hspd : dedekindSum (p : ℤ) d = -dedekindSum 1 d := by
    have hpeq : (p : ℤ) = (-1 : ℤ) + (a : ℤ) * (d : ℕ) := by
      have hZ : (a : ℤ) * (d : ℤ) = (p : ℤ) + 1 := by exact_mod_cast had
      linarith
    rw [hpeq, dedekindSum_add_mul, dedekindSum_neg]
  have hs1d := dedekindSum_one d hd
  have h12spd : 12 * dedekindSum (p : ℤ) d = -(((d : ℚ) - 1) * ((d : ℚ) - 2) / (d : ℚ)) := by
    rw [hspd]; field_simp [hdQ]; linarith
  have h12sdp : 12 * dedekindSum (d : ℤ) p =
      (((d : ℚ) ^ 2 + (p : ℚ) ^ 2 + 1 - 3 * (d : ℚ) * (p : ℚ)) / ((d : ℚ) * (p : ℚ))) -
        12 * dedekindSum (p : ℤ) d := by
    field_simp [hdQ, hpQ]
    linear_combination hrec
  rw [h1, h2, h12sdp, h12spd]
  field_simp [hdQ, hpQ]
  linear_combination ((p : ℚ) + 1) * hadQ

/-- 마주르 아이젠슈타인 몫의 위수 $n_p = \frac{p - 1}{\gcd(p - 1, 12)}$. -/
def mazurEisensteinOrder (p : ℕ) : ℕ := (p - 1) / Nat.gcd (p - 1) 12

/-- 축약 마주르–데데킨트 준동형 $\widetilde{D}_p : \Gamma_0(p) \to \mathbb{Z}/n_p\mathbb{Z}$:
    $\widetilde{D}_p(M) := (D_p(M) / \gcd(p - 1, 12)) \bmod n_p$. -/
noncomputable def reducedMazurHom (p : ℕ) (M : SL2Z) (hM : (p : ℤ) ∣ M.c) :
    ZMod (mazurEisensteinOrder p) :=
  ((dedekindMazurHom p M hM / (Nat.gcd (p - 1) 12 : ℤ) : ℤ) : ZMod (mazurEisensteinOrder p))

private lemma prime_coprime_six {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime p 6 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp h; omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h; omega
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd := Nat.gcd_dvd_right p 6
  have hdp := Nat.gcd_dvd_left p 6
  have hle : Nat.gcd p 6 ≤ 6 := Nat.le_of_dvd (by norm_num) hd
  have hpos : 0 < Nat.gcd p 6 := Nat.gcd_pos_of_pos_right p (by norm_num)
  interval_cases g : Nat.gcd p 6
  · rfl
  · exact absurd (g ▸ hdp) h2
  · exact absurd (g ▸ hdp) h3
  · omega
  · omega
  · exact absurd (dvd_trans (by decide : 2 ∣ 6) (g ▸ hdp)) h2

private lemma dedekindMazurHom_dvd_g12 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (M : SL2Z) (hM : (p : ℤ) ∣ M.c) :
    ((Nat.gcd (p - 1) 12 : ℕ) : ℤ) ∣ dedekindMazurHom p M hM :=
  dedekind_mazur_gamma0_exact_homomorphism_and_cusp_vanishing.2.2.2
    (by omega : 1 ≤ p) (prime_coprime_six hp hp5) hM

lemma reducedMazurHom_congr {p : ℕ} {A B : SL2Z} (hA : (p : ℤ) ∣ A.c) (hB : (p : ℤ) ∣ B.c)
    (h : A = B) : reducedMazurHom p A hA = reducedMazurHom p B hB := by
  subst h; rfl

lemma reducedMazurHom_mul {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {A B : SL2Z}
    (hA : (p : ℤ) ∣ A.c) (hB : (p : ℤ) ∣ B.c) (hAB : (p : ℤ) ∣ (A * B).c) :
    reducedMazurHom p (A * B) hAB = reducedMazurHom p A hA + reducedMazurHom p B hB := by
  have hmul := dedekind_mazur_gamma0_exact_homomorphism_and_cusp_vanishing.1
    (by omega : 1 ≤ p) hA hB
  have hg_pos : (0 : ℤ) < (Nat.gcd (p - 1) 12 : ℤ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right (p - 1) (by norm_num : 0 < 12)
  have hdA := dedekindMazurHom_dvd_g12 hp hp5 A hA
  have hdB := dedekindMazurHom_dvd_g12 hp hp5 B hB
  have hdiv : dedekindMazurHom p (A * B) hAB / (Nat.gcd (p - 1) 12 : ℤ) =
      dedekindMazurHom p A hA / (Nat.gcd (p - 1) 12 : ℤ) +
      dedekindMazurHom p B hB / (Nat.gcd (p - 1) 12 : ℤ) := by
    apply mul_left_cancel₀ hg_pos.ne'
    have h1 := Int.mul_ediv_cancel' (by rw [hmul]; exact dvd_add hdA hdB : ((Nat.gcd (p - 1) 12 : ℕ) : ℤ) ∣ dedekindMazurHom p (A * B) hAB)
    have h2 := Int.mul_ediv_cancel' hdA
    have h3 := Int.mul_ediv_cancel' hdB
    rw [mul_add, h1, h2, h3, hmul]
  unfold reducedMazurHom
  rw [hdiv, Int.cast_add]

lemma reducedMazurHom_one {p : ℕ} : reducedMazurHom p 1 (dvd_zero (p : ℤ)) = 0 := by
  unfold reducedMazurHom dedekindMazurHom
  have h1 : SL2Z.conjDiag p 1 (dvd_zero (p : ℤ)) = 1 := by ext <;> simp [SL2Z.conjDiag]
  rw [h1, sub_self, Int.zero_ediv, Int.cast_zero]

lemma reducedMazurHom_negOne {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    reducedMazurHom p SL2Z.negOne (dvd_zero (p : ℤ)) = 0 := by
  have h1 : dedekindMazurHom p SL2Z.negOne (dvd_zero (p : ℤ)) = 0 := by
    unfold dedekindMazurHom
    have hc : SL2Z.conjDiag p SL2Z.negOne (dvd_zero (p : ℤ)) = SL2Z.negOne := by
      ext <;> simp [SL2Z.conjDiag, SL2Z.negOne]
    rw [hc, sub_self]
  unfold reducedMazurHom; rw [h1, Int.zero_ediv, Int.cast_zero]

lemma reducedMazurHom_neg {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (M : SL2Z) (hM : (p : ℤ) ∣ M.c) :
    reducedMazurHom p (-M) (by simpa using dvd_neg.mpr hM) = reducedMazurHom p M hM := by
  have h1 : -M = SL2Z.negOne * M := (SL2Z.negOne_mul M).symm
  have h2 : (p : ℤ) ∣ (SL2Z.negOne * M).c := by rw [← h1]; simpa using dvd_neg.mpr hM
  rw [reducedMazurHom_congr _ h2 h1, reducedMazurHom_mul hp hp5 (dvd_zero _) hM h2,
    reducedMazurHom_negOne hp hp5, zero_add]

lemma reducedMazurHom_inv {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (M : SL2Z) (hM : (p : ℤ) ∣ M.c) :
    reducedMazurHom p M⁻¹ (by simpa [SL2Z.inv] using dvd_neg.mpr hM) = -reducedMazurHom p M hM := by
  have hinv_c : (p : ℤ) ∣ M⁻¹.c := by simpa [SL2Z.inv] using dvd_neg.mpr hM
  have hmul := reducedMazurHom_mul hp hp5 hM hinv_c (by rw [SL2Z.mul_inv_cancel]; exact dvd_zero _)
  rw [reducedMazurHom_congr _ (dvd_zero _) (SL2Z.mul_inv_cancel M), reducedMazurHom_one] at hmul
  exact eq_neg_of_add_eq_zero_right hmul.symm

lemma reducedMazurHom_Tpow {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (q : ℤ) :
    reducedMazurHom p (SL2Z.Tpow q) (dvd_zero (p : ℤ)) = 0 := by
  have hval : dedekindMazurHom p (SL2Z.Tpow q) (dvd_zero (p : ℤ)) = -q * ((p - 1 : ℕ) : ℤ) := by
    unfold dedekindMazurHom
    have hconj : SL2Z.conjDiag p (SL2Z.Tpow q) (dvd_zero (p : ℤ)) = SL2Z.Tpow ((p : ℤ) * q) := by
      ext <;> simp [SL2Z.conjDiag, SL2Z.Tpow]
    rw [hconj, rademacherPhiInt_Tpow, rademacherPhiInt_Tpow, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    ring
  have hg_dvd : Nat.gcd (p - 1) 12 ∣ p - 1 := Nat.gcd_dvd_left _ _
  have hmul_np : Nat.gcd (p - 1) 12 * mazurEisensteinOrder p = p - 1 := Nat.mul_div_cancel' hg_dvd
  have hg_pos : (0 : ℤ) < (Nat.gcd (p - 1) 12 : ℤ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right (p - 1) (by norm_num : 0 < 12)
  have hdiv : dedekindMazurHom p (SL2Z.Tpow q) (dvd_zero (p : ℤ)) / (Nat.gcd (p - 1) 12 : ℤ) =
      -q * (mazurEisensteinOrder p : ℤ) := by
    apply mul_left_cancel₀ hg_pos.ne'
    have hZ : (Nat.gcd (p - 1) 12 : ℤ) * (mazurEisensteinOrder p : ℤ) = ((p - 1 : ℕ) : ℤ) := by
      exact_mod_cast hmul_np
    have hcancel := Int.mul_ediv_cancel' (dedekindMazurHom_dvd_g12 hp hp5 (SL2Z.Tpow q) (dvd_zero _))
    rw [hcancel, hval]; linear_combination q * hZ
  unfold reducedMazurHom
  rw [hdiv, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]

lemma reducedMazurHom_U {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    reducedMazurHom p (SL2Z.U p) (dvd_refl (p : ℤ)) = 0 := by
  have hval := (dedekind_mazur_gamma0_exact_homomorphism_and_cusp_vanishing.2.1 (by omega : 1 ≤ p)).2.2.2
  have hg_dvd : Nat.gcd (p - 1) 12 ∣ p - 1 := Nat.gcd_dvd_left _ _
  have hmul_np : Nat.gcd (p - 1) 12 * mazurEisensteinOrder p = p - 1 := Nat.mul_div_cancel' hg_dvd
  have hg_pos : (0 : ℤ) < (Nat.gcd (p - 1) 12 : ℤ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right (p - 1) (by norm_num : 0 < 12)
  have hdiv : dedekindMazurHom p (SL2Z.U p) (dvd_refl (p : ℤ)) / (Nat.gcd (p - 1) 12 : ℤ) =
      -(mazurEisensteinOrder p : ℤ) := by
    apply mul_left_cancel₀ hg_pos.ne'
    have hZ : (Nat.gcd (p - 1) 12 : ℤ) * (mazurEisensteinOrder p : ℤ) = (p : ℤ) - 1 := by
      have h1 : (Nat.gcd (p - 1) 12 : ℤ) * (mazurEisensteinOrder p : ℤ) = ((p - 1 : ℕ) : ℤ) := by
        exact_mod_cast hmul_np
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h1
      exact h1
    have hcancel := Int.mul_ediv_cancel' (dedekindMazurHom_dvd_g12 hp hp5 (SL2Z.U p) (dvd_refl _))
    rw [hcancel, hval]; linear_combination hZ
  unfold reducedMazurHom
  rw [hdiv, Int.cast_neg, Int.cast_natCast, ZMod.natCast_self, neg_zero]

/-- $c = p$인 두 $\Gamma_0(p)$ 행렬의 아래오른쪽 원소 $d$가 $\bmod p$ 합동이면 $\widetilde{D}_p$ 값이 일치한다! -/
lemma reducedMazurHom_c_eq_p_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {M₁ M₂ : SL2Z} (hc₁ : M₁.c = (p : ℤ)) (hc₂ : M₂.c = (p : ℤ))
    (hd_eq : (M₁.d : ZMod p) = (M₂.d : ZMod p)) :
    reducedMazurHom p M₁ (by rw [hc₁]) = reducedMazurHom p M₂ (by rw [hc₂]) := by
  have hdvd : (p : ℤ) ∣ M₂.d - M₁.d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hd_eq, sub_self]
  rcases hdvd with ⟨k, hk⟩
  set N₁ : SL2Z := M₁ * SL2Z.Tpow k
  have hN₁c : N₁.c = (p : ℤ) := by simp [N₁, SL2Z.Tpow, hc₁]
  have hN₁d : N₁.d = M₂.d := by simp [N₁, SL2Z.Tpow, hc₁]; linarith
  set Q : SL2Z := M₂ * N₁⁻¹
  have hQc : Q.c = 0 := by
    change M₂.c * N₁.d + M₂.d * (-N₁.c) = 0
    rw [hc₂, hN₁c, hN₁d]; ring
  have hQa : Q.a = 1 := by
    change M₂.a * N₁.d + M₂.b * (-N₁.c) = 1
    rw [hN₁d, hN₁c, ← hc₂]; have := M₂.det_eq; linarith
  have hQd : Q.d = 1 := by
    have hdet := Q.det_eq; rw [hQc, mul_zero, sub_zero, hQa, one_mul] at hdet; exact hdet
  set qb : ℤ := Q.b
  have hQ_Tpow : Q = SL2Z.Tpow qb := by ext <;> simp [hQa, hQc, hQd, SL2Z.Tpow, qb]
  have hM₂_eq : M₂ = SL2Z.Tpow qb * (M₁ * SL2Z.Tpow k) := by
    calc M₂ = M₂ * 1 := (SL2Z.mul_one M₂).symm
      _ = M₂ * (N₁⁻¹ * N₁) := by rw [SL2Z.inv_mul_cancel]
      _ = Q * N₁ := (SL2Z.mul_assoc M₂ N₁⁻¹ N₁).symm
      _ = SL2Z.Tpow qb * (M₁ * SL2Z.Tpow k) := by rw [hQ_Tpow]
  have hM₁T_c : (p : ℤ) ∣ (M₁ * SL2Z.Tpow k).c := by
    change (p : ℤ) ∣ N₁.c; rw [hN₁c]
  have hprod_c : (p : ℤ) ∣ (SL2Z.Tpow qb * (M₁ * SL2Z.Tpow k)).c := by
    rw [← hM₂_eq, hc₂]
  rw [reducedMazurHom_congr (by rw [hc₂]) hprod_c hM₂_eq,
    reducedMazurHom_mul hp hp5 (dvd_zero _) hM₁T_c hprod_c,
    reducedMazurHom_Tpow hp hp5 qb, zero_add,
    reducedMazurHom_mul hp hp5 (by rw [hc₁]) (dvd_zero _) hM₁T_c,
    reducedMazurHom_Tpow hp hp5 k, add_zero]

/-- $x \in (\mathbb{Z}/p\mathbb{Z})^\times$에 대응하는 표준 $\Gamma_0(p)$ 원소 $M_x = \begin{pmatrix} a & b \\ p & d \end{pmatrix}$. -/
private noncomputable def maninLift (p : ℕ) (hp : p.Prime) (x : ZMod p) (hx : x ≠ 0) : SL2Z :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  let d : ℕ := x.val
  let hcop : Nat.Coprime d p := by
    have hd_lt : d < p := x.val_lt
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      apply hx
      simpa [d, hd0] using (ZMod.natCast_zmod_val x).symm
    exact (hp.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd hd_pos h; omega).symm
  let a : ℤ := Nat.gcdA d p
  let b : ℤ := -Nat.gcdB d p
  ⟨a, b, (p : ℤ), (d : ℤ), by
    have hbez := Nat.gcd_eq_gcd_ab d p
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    dsimp only [a, b]; linarith⟩

private lemma maninLift_c (p : ℕ) (hp : p.Prime) (x : ZMod p) (hx : x ≠ 0) :
    (maninLift p hp x hx).c = (p : ℤ) := rfl

private lemma maninLift_d_zmod (p : ℕ) (hp : p.Prime) (x : ZMod p) (hx : x ≠ 0) :
    ((maninLift p hp x hx).d : ZMod p) = x := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  change (((x.val : ℕ) : ℤ) : ZMod p) = x
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- **1972 Yuri Manin 아이젠슈타인 모듈러 심볼** $\xi_p : \mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z} \to \mathbb{Z}/n_p\mathbb{Z}$:
    $u = 0$ 또는 $v = 0$이면 $0$, 그렇지 않으면 $\widetilde{D}_p(M_{v u^{-1}})$. -/
noncomputable def maninEisensteinSymbol (p : ℕ) (hp : p.Prime) (u v : ZMod p) :
    ZMod (mazurEisensteinOrder p) :=
  letI : Fact p.Prime := ⟨hp⟩
  if hu : u = 0 then 0
  else if hv : v = 0 then 0
  else
    have hvu : v * u⁻¹ ≠ 0 := mul_ne_zero hv (inv_ne_zero hu)
    reducedMazurHom p (maninLift p hp (v * u⁻¹) hvu) (by rw [maninLift_c])

private lemma reducedMazurHom_eq_maninSymbol_of_c_eq_p {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {M : SL2Z} (hc : M.c = (p : ℤ)) :
    reducedMazurHom p M (by rw [hc]) = maninEisensteinSymbol p hp 1 (M.d : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hd_ne : (M.d : ZMod p) ≠ 0 := by
    intro hd0
    have hdet := congrArg (Int.cast (R := ZMod p)) M.det_eq
    have hc0 : (M.c : ZMod p) = 0 := by rw [hc, Int.cast_natCast, ZMod.natCast_self]
    simp [hd0, hc0] at hdet
  unfold maninEisensteinSymbol
  rw [dif_neg h1, dif_neg hd_ne]
  have hvu : (M.d : ZMod p) * (1 : ZMod p)⁻¹ = (M.d : ZMod p) := by simp
  refine reducedMazurHom_c_eq_p_eq hp hp5 hc (maninLift_c p hp _ _) ?_
  rw [maninLift_d_zmod, hvu]

/-- **1972 Manin–Schreier 생성 정리**: 모든 소수 $p \ge 5$에 대해,
    만약 $\xi_p(1, x) = 0$ ($\forall x \in \mathbb{Z}/p\mathbb{Z}$)이면
    $\widetilde{D}_p(M) = 0$ ($\forall M \in \Gamma_0(p)$)이다! -/
lemma reducedMazurHom_eq_zero_of_maninSymbol_eq_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hzero : ∀ x : ZMod p, maninEisensteinSymbol p hp 1 x = 0) :
    ∀ (M : SL2Z) (hM : (p : ℤ) ∣ M.c), reducedMazurHom p M hM = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  -- Coset reps of `Γ_0(p) \ SL_2(Z)`: `R 0 = 1`, `R (x + 1) = S * Tpow x = (0, -1; 1, x)` (`0 ≤ x < p`).
  let R : ℕ → SL2Z := fun i => if i = 0 then 1 else ⟨0, -1, 1, ((i - 1 : ℕ) : ℤ), by ring⟩
  have hR_zero : R 0 = 1 := rfl
  have hR_succ : ∀ x : ℕ, R (x + 1) = ⟨0, -1, 1, (x : ℤ), by ring⟩ := fun x => by
    dsimp only [R]; simp
  -- For every `A ∈ SL_2(Z)` and every `i < p + 1`, there exists `j < p + 1` with `R i * A * (R j)⁻¹ ∈ Γ_0(p)`
  -- and `reducedMazurHom p (R i * A * (R j)⁻¹) _ = 0`!
  have hmain : ∀ A : SL2Z, ∀ i : ℕ, i < p + 1 →
      ∃ j : ℕ, j < p + 1 ∧ ∃ hG : (p : ℤ) ∣ (R i * A * (R j)⁻¹).c,
        reducedMazurHom p (R i * A * (R j)⁻¹) hG = 0 := by
    refine SL2Z.induction_left ?_ ?_ ?_ ?_ ?_
    · -- `A = 1`: `j = i`
      intro i hi
      refine ⟨i, hi, ?_, ?_⟩
      · rw [SL2Z.mul_one, SL2Z.mul_inv_cancel]; exact dvd_zero _
      · rw [reducedMazurHom_congr _ (dvd_zero _) (by rw [SL2Z.mul_one, SL2Z.mul_inv_cancel])]
        exact reducedMazurHom_one
    · -- `A = -1`: `j = i`
      intro i hi
      have heq : R i * SL2Z.negOne * (R i)⁻¹ = SL2Z.negOne := by
        have h1 : R i * SL2Z.negOne = -R i := by ext <;> simp [SL2Z.negOne]
        have h2 : (-R i) * (R i)⁻¹ = -(R i * (R i)⁻¹) := by ext <;> simp <;> ring
        rw [h1, h2, SL2Z.mul_inv_cancel]; ext <;> simp [SL2Z.negOne]
      refine ⟨i, hi, by rw [heq]; exact dvd_zero _, ?_⟩
      rw [reducedMazurHom_congr _ (dvd_zero _) heq]
      exact reducedMazurHom_negOne hp hp5
    · -- Step `A ↦ S * A`: suffices to show `S` itself preserves the zero property!
      intro A ih i hi
      -- First handle `S` on `R i`: find `k < p + 1` with `R i * S * (R k)⁻¹ ∈ Γ_0(p)` and `reducedMazurHom = 0`!
      have hS_step : ∃ k : ℕ, k < p + 1 ∧ ∃ hS : (p : ℤ) ∣ (R i * SL2Z.S * (R k)⁻¹).c,
          reducedMazurHom p (R i * SL2Z.S * (R k)⁻¹) hS = 0 := by
        rcases i with _ | x
        · -- `i = 0`: `R 0 = 1`, `R 1 = S`, so `1 * S * S⁻¹ = 1`!
          have heq : R 0 * SL2Z.S * (R 1)⁻¹ = 1 := by
            rw [hR_zero, hR_succ 0, SL2Z.one_mul]
            have : (⟨0, -1, 1, ((0 : ℕ) : ℤ), by ring⟩ : SL2Z) = SL2Z.S := by ext <;> simp [SL2Z.S]
            rw [this, SL2Z.mul_inv_cancel]
          exact ⟨1, by omega, by rw [heq]; exact dvd_zero _, by
            rw [reducedMazurHom_congr _ (dvd_zero _) heq]; exact reducedMazurHom_one⟩
        · rcases x with _ | x'
          · -- `i = 1`: `R 1 = S`, `R 0 = 1`, so `S * S * 1⁻¹ = -1`!
            have heq : R 1 * SL2Z.S * (R 0)⁻¹ = SL2Z.negOne := by
              rw [hR_zero, hR_succ 0]; ext <;> simp [SL2Z.S, SL2Z.inv, SL2Z.negOne]
            exact ⟨0, by omega, by rw [heq]; exact dvd_zero _, by
              rw [reducedMazurHom_congr _ (dvd_zero _) heq]; exact reducedMazurHom_negOne hp hp5⟩
          · -- `i = (x' + 1) + 1`, `1 ≤ x' + 1 < p`: choose `y ∈ {1, ..., p - 1}` with `(x' + 1) * y ≡ -1 (mod p)`!
            set xv : ℕ := x' + 1
            have hxv_pos : 0 < xv := by omega
            have hxv_lt : xv < p := by omega
            have hxv_ne : (xv : ZMod p) ≠ 0 := by
              intro h0
              have hdvd : p ∣ xv := (ZMod.natCast_eq_zero_iff xv p).mp h0
              have := Nat.le_of_dvd hxv_pos hdvd; omega
            set yZ : ZMod p := -(xv : ZMod p)⁻¹
            set y : ℕ := yZ.val
            have hy_lt : y < p := yZ.val_lt
            have hxy_mod : (p : ℤ) ∣ (xv : ℤ) * (y : ℤ) + 1 := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast
              have hy_cast : (y : ZMod p) = -(xv : ZMod p)⁻¹ := ZMod.natCast_zmod_val yZ
              rw [hy_cast, mul_neg, mul_inv_cancel₀ hxv_ne, neg_add_cancel]
            have hG_eq : R (xv + 1) * SL2Z.S * (R (y + 1))⁻¹ =
                ⟨-(y : ℤ), -1, (xv : ℤ) * (y : ℤ) + 1, (xv : ℤ), by ring⟩ := by
              rw [hR_succ xv, hR_succ y]; ext <;> simp [SL2Z.S] <;> ring
            set G : SL2Z := R (xv + 1) * SL2Z.S * (R (y + 1))⁻¹
            have hGc : (p : ℤ) ∣ G.c := by rw [hG_eq]; exact hxy_mod
            -- Apply Atkin–Lehner `W_p` to `G`! `(atkinLehner p G hGc).c = -(p * (-1)) = p`!
            have hWGc : (atkinLehner p G hGc).c = (p : ℤ) := by
              have hGb : G.b = -1 := by rw [hG_eq]
              simp [atkinLehner, hGb]
            have hWG_zero : reducedMazurHom p (atkinLehner p G hGc) (by rw [hWGc]) = 0 := by
              rw [reducedMazurHom_eq_maninSymbol_of_c_eq_p hp hp5 hWGc]
              exact hzero _
            -- Since `D_p(W_p G) = -D_p(G)`, `reducedMazurHom p (W_p G) = -reducedMazurHom p G`, so `reducedMazurHom p G = 0`!
            have hG_zero : reducedMazurHom p G hGc = 0 := by
              have hW_neg := mazur_dedekind_atkin_lehner_and_complex_conjugation_eigenspaces.2.1
                (by omega : 1 ≤ p) G hGc
              have hdiv_neg : dedekindMazurHom p (atkinLehner p G hGc) (atkinLehner_gamma0 p G hGc) /
                  (Nat.gcd (p - 1) 12 : ℤ) =
                  -(dedekindMazurHom p G hGc / (Nat.gcd (p - 1) 12 : ℤ)) := by
                have hg_pos : (0 : ℤ) < (Nat.gcd (p - 1) 12 : ℤ) := by
                  exact_mod_cast Nat.gcd_pos_of_pos_right (p - 1) (by norm_num : 0 < 12)
                apply mul_left_cancel₀ hg_pos.ne'
                have h1 := Int.mul_ediv_cancel' (dedekindMazurHom_dvd_g12 hp hp5 (atkinLehner p G hGc) (atkinLehner_gamma0 p G hGc))
                have h2 := Int.mul_ediv_cancel' (dedekindMazurHom_dvd_g12 hp hp5 G hGc)
                linear_combination h1 + h2 + hW_neg
              have hneg_eq : reducedMazurHom p (atkinLehner p G hGc) (by rw [hWGc]) =
                  -reducedMazurHom p G hGc := by
                unfold reducedMazurHom; rw [hdiv_neg, Int.cast_neg]
              rw [hneg_eq] at hWG_zero
              exact neg_eq_zero.mp hWG_zero
            exact ⟨y + 1, by omega, hGc, hG_zero⟩
      rcases hS_step with ⟨k, hk, hS, hS0⟩
      rcases ih k hk with ⟨j, hj, hA, hA0⟩
      have hprod : R i * (SL2Z.S * A) * (R j)⁻¹ = (R i * SL2Z.S * (R k)⁻¹) * (R k * A * (R j)⁻¹) := by
        calc R i * (SL2Z.S * A) * (R j)⁻¹
            = (R i * SL2Z.S) * A * (R j)⁻¹ := by rw [← SL2Z.mul_assoc]
          _ = (R i * SL2Z.S) * (1 * A) * (R j)⁻¹ := by rw [SL2Z.one_mul]
          _ = (R i * SL2Z.S) * (((R k)⁻¹ * R k) * A) * (R j)⁻¹ := by rw [SL2Z.inv_mul_cancel]
          _ = (R i * SL2Z.S * (R k)⁻¹) * (R k * A * (R j)⁻¹) := by simp only [SL2Z.mul_assoc]
      have hG : (p : ℤ) ∣ (R i * (SL2Z.S * A) * (R j)⁻¹).c := by
        rw [hprod]
        exact dvd_add (dvd_mul_of_dvd_left hS _) (dvd_mul_of_dvd_right hA _)
      refine ⟨j, hj, hG, ?_⟩
      have hG' : (p : ℤ) ∣ ((R i * SL2Z.S * (R k)⁻¹) * (R k * A * (R j)⁻¹)).c := by rw [← hprod]; exact hG
      rw [reducedMazurHom_congr hG hG' hprod, reducedMazurHom_mul hp hp5 hS hA hG', hS0, hA0, add_zero]
    · -- Step `A ↦ T * A`: `R i * T * (R k)⁻¹` is `T`, `1`, or `U_p⁻¹`, all with `reducedMazurHom = 0`!
      intro A ih i hi
      have hT_step : ∃ k : ℕ, k < p + 1 ∧ ∃ hT : (p : ℤ) ∣ (R i * SL2Z.T * (R k)⁻¹).c,
          reducedMazurHom p (R i * SL2Z.T * (R k)⁻¹) hT = 0 := by
        rcases i with _ | x
        · have heq : R 0 * SL2Z.T * (R 0)⁻¹ = SL2Z.Tpow 1 := by
            rw [hR_zero]; ext <;> simp [SL2Z.T, SL2Z.Tpow, SL2Z.inv]
          exact ⟨0, by omega, by rw [heq]; exact dvd_zero _, by
            rw [reducedMazurHom_congr _ (dvd_zero _) heq]; exact reducedMazurHom_Tpow hp hp5 1⟩
        · by_cases hxp : x + 1 < p
          · have heq : R (x + 1) * SL2Z.T * (R (x + 2))⁻¹ = 1 := by
              rw [hR_succ x, hR_succ (x + 1)]; ext <;> simp [SL2Z.T, SL2Z.inv] <;> ring
            exact ⟨x + 2, by omega, by rw [heq]; exact dvd_zero _, by
              rw [reducedMazurHom_congr _ (dvd_zero _) heq]; exact reducedMazurHom_one⟩
          · have hxeq : x + 1 = p := by omega
            have heq : R (x + 1) * SL2Z.T * (R 1)⁻¹ = (SL2Z.U p)⁻¹ := by
              rw [hR_succ x, hR_succ 0]; ext <;> simp [SL2Z.T, SL2Z.U, SL2Z.inv] <;> omega
            have hUc : (p : ℤ) ∣ (SL2Z.U p)⁻¹.c := by simp [SL2Z.U, SL2Z.inv]
            refine ⟨1, by omega, by rw [heq]; exact hUc, ?_⟩
            rw [reducedMazurHom_congr _ hUc heq, reducedMazurHom_inv hp hp5 (SL2Z.U p) (dvd_refl _),
              reducedMazurHom_U hp hp5, neg_zero]
      rcases hT_step with ⟨k, hk, hT, hT0⟩
      rcases ih k hk with ⟨j, hj, hA, hA0⟩
      have hprod : R i * (SL2Z.T * A) * (R j)⁻¹ = (R i * SL2Z.T * (R k)⁻¹) * (R k * A * (R j)⁻¹) := by
        calc R i * (SL2Z.T * A) * (R j)⁻¹
            = (R i * SL2Z.T) * A * (R j)⁻¹ := by rw [← SL2Z.mul_assoc]
          _ = (R i * SL2Z.T) * (1 * A) * (R j)⁻¹ := by rw [SL2Z.one_mul]
          _ = (R i * SL2Z.T) * (((R k)⁻¹ * R k) * A) * (R j)⁻¹ := by rw [SL2Z.inv_mul_cancel]
          _ = (R i * SL2Z.T * (R k)⁻¹) * (R k * A * (R j)⁻¹) := by simp only [SL2Z.mul_assoc]
      have hG : (p : ℤ) ∣ (R i * (SL2Z.T * A) * (R j)⁻¹).c := by
        rw [hprod]; exact dvd_add (dvd_mul_of_dvd_left hT _) (dvd_mul_of_dvd_right hA _)
      refine ⟨j, hj, hG, ?_⟩
      have hG' : (p : ℤ) ∣ ((R i * SL2Z.T * (R k)⁻¹) * (R k * A * (R j)⁻¹)).c := by rw [← hprod]; exact hG
      rw [reducedMazurHom_congr hG hG' hprod, reducedMazurHom_mul hp hp5 hT hA hG', hT0, hA0, add_zero]
    · -- Step `A ↦ T_inv * A`: `R i * T_inv * (R k)⁻¹` is `T_inv`, `1`, or `U_p`, all with `reducedMazurHom = 0`!
      intro A ih i hi
      have hTi_step : ∃ k : ℕ, k < p + 1 ∧ ∃ hT : (p : ℤ) ∣ (R i * SL2Z.T_inv * (R k)⁻¹).c,
          reducedMazurHom p (R i * SL2Z.T_inv * (R k)⁻¹) hT = 0 := by
        rcases i with _ | x
        · have heq : R 0 * SL2Z.T_inv * (R 0)⁻¹ = SL2Z.Tpow (-1) := by
            rw [hR_zero]; ext <;> simp [SL2Z.T_inv, SL2Z.Tpow, SL2Z.inv]
          exact ⟨0, by omega, by rw [heq]; exact dvd_zero _, by
            rw [reducedMazurHom_congr _ (dvd_zero _) heq]; exact reducedMazurHom_Tpow hp hp5 (-1)⟩
        · rcases x with _ | x'
          · have heq : R 1 * SL2Z.T_inv * (R p)⁻¹ = SL2Z.U p := by
              rw [hR_succ 0, show p = (p - 1) + 1 by omega, hR_succ (p - 1)]
              ext <;> simp [SL2Z.T_inv, SL2Z.U, SL2Z.inv] <;> omega
            exact ⟨p, by omega, by rw [heq]; exact dvd_refl _, by
              rw [reducedMazurHom_congr _ (dvd_refl _) heq]; exact reducedMazurHom_U hp hp5⟩
          · have heq : R (x' + 2) * SL2Z.T_inv * (R (x' + 1))⁻¹ = 1 := by
              rw [hR_succ (x' + 1), hR_succ x']; ext <;> simp [SL2Z.T_inv, SL2Z.inv] <;> ring
            exact ⟨x' + 1, by omega, by rw [heq]; exact dvd_zero _, by
              rw [reducedMazurHom_congr _ (dvd_zero _) heq]; exact reducedMazurHom_one⟩
      rcases hTi_step with ⟨k, hk, hT, hT0⟩
      rcases ih k hk with ⟨j, hj, hA, hA0⟩
      have hprod : R i * (SL2Z.T_inv * A) * (R j)⁻¹ = (R i * SL2Z.T_inv * (R k)⁻¹) * (R k * A * (R j)⁻¹) := by
        calc R i * (SL2Z.T_inv * A) * (R j)⁻¹
            = (R i * SL2Z.T_inv) * A * (R j)⁻¹ := by rw [← SL2Z.mul_assoc]
          _ = (R i * SL2Z.T_inv) * (1 * A) * (R j)⁻¹ := by rw [SL2Z.one_mul]
          _ = (R i * SL2Z.T_inv) * (((R k)⁻¹ * R k) * A) * (R j)⁻¹ := by rw [SL2Z.inv_mul_cancel]
          _ = (R i * SL2Z.T_inv * (R k)⁻¹) * (R k * A * (R j)⁻¹) := by simp only [SL2Z.mul_assoc]
      have hG : (p : ℤ) ∣ (R i * (SL2Z.T_inv * A) * (R j)⁻¹).c := by
        rw [hprod]; exact dvd_add (dvd_mul_of_dvd_left hT _) (dvd_mul_of_dvd_right hA _)
      refine ⟨j, hj, hG, ?_⟩
      have hG' : (p : ℤ) ∣ ((R i * SL2Z.T_inv * (R k)⁻¹) * (R k * A * (R j)⁻¹)).c := by rw [← hprod]; exact hG
      rw [reducedMazurHom_congr hG hG' hprod, reducedMazurHom_mul hp hp5 hT hA hG', hT0, hA0, add_zero]
  -- Apply `hmain` to `A = M` and `i = 0`! Since `p ∣ M.c`, we MUST have `j = 0`!
  intro M hM
  rcases hmain M 0 (by omega) with ⟨j, hj, hG, hG0⟩
  have hj0 : j = 0 := by
    by_contra hne
    set x : ℕ := j - 1
    have hj_eq : j = x + 1 := by omega
    rw [hj_eq, hR_zero, hR_succ x, SL2Z.one_mul] at hG
    have hc : (M * (⟨0, -1, 1, (x : ℤ), by ring⟩ : SL2Z)⁻¹).c = -M.d + M.c * (x : ℤ) := by
      simp [SL2Z.inv]; ring
    rw [hc] at hG
    have hd_dvd : (p : ℤ) ∣ M.d := by
      have := dvd_sub (dvd_mul_of_dvd_left hM (x : ℤ)) hG
      simpa using this
    have h1_dvd : (p : ℤ) ∣ 1 := by
      rw [← M.det_eq]
      exact dvd_sub (dvd_mul_of_dvd_right hd_dvd M.a) (dvd_mul_of_dvd_right hM M.b)
    have := Int.le_of_dvd (by norm_num) h1_dvd
    omega
  have heq : R 0 * M * (R j)⁻¹ = M := by
    rw [hj0, hR_zero, SL2Z.one_mul]; ext <;> simp [SL2Z.inv]
  rw [← reducedMazurHom_congr hG hM heq, hG0]

/-- **정리 108.5 (`manin_modular_symbol_relations_and_mazur_eisenstein_ideal_annihilation`)**:
1. **$b = 1$ 폐형식**: 모든 $p \ge 5$, $a d = p + 1$ ($a, d \ge 1$)에서
   $D_p\begin{pmatrix} a & 1 \\ p & d \end{pmatrix} = -2(a + d - 3)$.
2. **1972 Yuri Manin 모듈러 심볼 공리 (모든 소수 $p \ge 5$)**:
   $\xi_p : \mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z} \to \mathbb{Z}/n_p\mathbb{Z}$는
   - 사영 불변성 $\xi_p(\lambda u, \lambda v) = \xi_p(u, v)$ ($\lambda \ne 0$),
   - 첨점 소멸 $\xi_p(0, v) = \xi_p(u, 0) = 0$,
   - **2항 $S$-관계식** $\xi_p(u, v) + \xi_p(v, -u) = 0$,
   - **3항 $ST$-관계식** $\xi_p(u, v) + \xi_p(v, -(u+v)) + \xi_p(-(u+v), u) = 0$,
   - 복소켤레 반대칭성 $\xi_p(u, -v) = -\xi_p(u, v)$ 및 상호성 $\xi_p(v, u) = \xi_p(u, v)$를 만족!
3. **1977 Mazur 아이젠슈타인 이데알 소멸 및 비자명성 (모든 소수 $p \ge 11,\ p \ne 13$)**:
   - $\exists u, v \in \mathbb{Z}/p\mathbb{Z},\ \xi_p(u, v) \ne 0$;
   - $\widetilde{D}_p : \Gamma_0(p) \to \mathbb{Z}/n_p\mathbb{Z}$는 0이 아닌 군 준동형이며,
     아이젠슈타인 이데알의 모든 생성원 $T_\ell - (\ell + 1)$ (소수 $\ell \ne p$), $W_p + 1$, $\iota + 1$에 의해
     정확히 소멸된다! -/
theorem manin_modular_symbol_relations_and_mazur_eisenstein_ideal_annihilation :
    (∀ {p a d : ℕ}, 5 ≤ p → 1 ≤ d → ∀ (had : a * d = p + 1),
      let M : SL2Z := ⟨(a : ℤ), 1, (p : ℤ), (d : ℤ), by
        have hZ : (a : ℤ) * (d : ℤ) = (p : ℤ) + 1 := by exact_mod_cast had
        linarith⟩
      dedekindMazurHom p M (dvd_refl (p : ℤ)) = -2 * ((a : ℤ) + (d : ℤ) - 3)) ∧
    (∀ {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p),
      (∀ (lam u v : ZMod p), lam ≠ 0 →
        maninEisensteinSymbol p hp (lam * u) (lam * v) = maninEisensteinSymbol p hp u v) ∧
      (∀ u v : ZMod p, maninEisensteinSymbol p hp 0 v = 0 ∧ maninEisensteinSymbol p hp u 0 = 0) ∧
      (∀ u v : ZMod p, maninEisensteinSymbol p hp u v + maninEisensteinSymbol p hp v (-u) = 0) ∧
      (∀ u v : ZMod p, maninEisensteinSymbol p hp u v + maninEisensteinSymbol p hp v (-(u + v)) +
        maninEisensteinSymbol p hp (-(u + v)) u = 0) ∧
      (∀ u v : ZMod p, maninEisensteinSymbol p hp u (-v) = -maninEisensteinSymbol p hp u v ∧
        maninEisensteinSymbol p hp v u = maninEisensteinSymbol p hp u v)) ∧
    (∀ {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hp13 : p ≠ 13),
      (∃ u v : ZMod p, maninEisensteinSymbol p hp u v ≠ 0) ∧
      (∀ {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) (M : SL2Z) (hM : (p : ℤ) ∣ M.c),
        let hcop : Nat.Coprime p ℓ := (hp.coprime_iff_not_dvd.mpr fun h =>
          hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp h).symm)
        (∑ i ∈ Finset.range (ℓ + 1),
          reducedMazurHom p (heckeMat hℓ M i) (heckeMat_gamma0 hℓ hcop hM i)) =
        (((ℓ : ℕ) + 1 : ℕ) : ZMod (mazurEisensteinOrder p)) * reducedMazurHom p M hM) ∧
      (∀ (M : SL2Z) (hM : (p : ℤ) ∣ M.c),
        reducedMazurHom p (atkinLehner p M hM) (atkinLehner_gamma0 p M hM) +
          reducedMazurHom p M hM = 0 ∧
        reducedMazurHom p (complexConj M) (complexConj_gamma0 hM) +
          reducedMazurHom p M hM = 0)) := by
  refine ⟨fun hp hd had => dedekindMazurHom_b1_formula hp hd had, ?_, ?_⟩
  · -- Part 2: Manin modular symbol relations for all primes `p ≥ 5`!
    intro p hp hp5
    letI : Fact p.Prime := ⟨hp⟩
    -- Key helper 1: oddness `ξ(1, -x) = -ξ(1, x)` from `complexConj`!
    have hodd1 : ∀ x : ZMod p, maninEisensteinSymbol p hp 1 (-x) = -maninEisensteinSymbol p hp 1 x := by
      intro x
      by_cases hx : x = 0
      · subst hx; simp [maninEisensteinSymbol]
      · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
        set M : SL2Z := maninLift p hp x hx
        have hMc : M.c = (p : ℤ) := maninLift_c p hp x hx
        have hMd : (M.d : ZMod p) = x := maninLift_d_zmod p hp x hx
        set N : SL2Z := -(complexConj M)
        have hNc : N.c = (p : ℤ) := by simp [N, complexConj, SL2Z.neg, hMc]
        have hNd : (N.d : ZMod p) = -x := by simp [N, complexConj, SL2Z.neg, hMd]
        have hN_sym : reducedMazurHom p N (by rw [hNc]) = maninEisensteinSymbol p hp 1 (-x) := by
          rw [← hNd]; exact reducedMazurHom_eq_maninSymbol_of_c_eq_p hp hp5 hNc
        have hM_sym : reducedMazurHom p M (by rw [hMc]) = maninEisensteinSymbol p hp 1 x := by
          rw [← hMd]; exact reducedMazurHom_eq_maninSymbol_of_c_eq_p hp hp5 hMc
        rw [← hN_sym, ← hM_sym]
        have hcc_c : (p : ℤ) ∣ (complexConj M).c := complexConj_gamma0 (by rw [hMc])
        have hneg_cc : reducedMazurHom p N (by rw [hNc]) = reducedMazurHom p (complexConj M) hcc_c :=
          reducedMazurHom_neg hp hp5 (complexConj M) hcc_c
        rw [hneg_cc]
        -- `reducedMazurHom p (complexConj M) = -reducedMazurHom p M`
        have hnegZ := mazur_dedekind_atkin_lehner_and_complex_conjugation_eigenspaces.2.2
          (by omega : 1 ≤ p) M (by rw [hMc])
        have hg_pos : (0 : ℤ) < (Nat.gcd (p - 1) 12 : ℤ) := by
          exact_mod_cast Nat.gcd_pos_of_pos_right (p - 1) (by norm_num : 0 < 12)
        have hdiv : dedekindMazurHom p (complexConj M) hcc_c / (Nat.gcd (p - 1) 12 : ℤ) =
            -(dedekindMazurHom p M (by rw [hMc]) / (Nat.gcd (p - 1) 12 : ℤ)) := by
          apply mul_left_cancel₀ hg_pos.ne'
          have h1 := Int.mul_ediv_cancel' (dedekindMazurHom_dvd_g12 hp hp5 (complexConj M) hcc_c)
          have h2 := Int.mul_ediv_cancel' (dedekindMazurHom_dvd_g12 hp hp5 M (by rw [hMc]))
          linear_combination h1 + h2 + hnegZ
        unfold reducedMazurHom; rw [hdiv, Int.cast_neg]
    -- Key helper 2: inversion `ξ(1, -x⁻¹) = -ξ(1, x)` from `-M⁻¹`!
    have hinv_neg1 : ∀ x : ZMod p, x ≠ 0 →
        maninEisensteinSymbol p hp 1 (-x⁻¹) = -maninEisensteinSymbol p hp 1 x := by
      intro x hx
      set M : SL2Z := maninLift p hp x hx
      have hMc : M.c = (p : ℤ) := maninLift_c p hp x hx
      have hMd : (M.d : ZMod p) = x := maninLift_d_zmod p hp x hx
      set N : SL2Z := -M⁻¹
      have hNc : N.c = (p : ℤ) := by simp [N, hMc]
      have hMa : (M.a : ZMod p) = x⁻¹ := by
        have hdet := congrArg (Int.cast (R := ZMod p)) M.det_eq
        have hc0 : (M.c : ZMod p) = 0 := by rw [hMc, Int.cast_natCast, ZMod.natCast_self]
        simp [hc0, hMd] at hdet
        exact eq_inv_of_mul_eq_one_left hdet
      have hNd : (N.d : ZMod p) = -x⁻¹ := by simp [N, hMa]
      have hN_sym : reducedMazurHom p N (by rw [hNc]) = maninEisensteinSymbol p hp 1 (-x⁻¹) := by
        rw [← hNd]; exact reducedMazurHom_eq_maninSymbol_of_c_eq_p hp hp5 hNc
      have hM_sym : reducedMazurHom p M (by rw [hMc]) = maninEisensteinSymbol p hp 1 x := by
        rw [← hMd]; exact reducedMazurHom_eq_maninSymbol_of_c_eq_p hp hp5 hMc
      rw [← hN_sym, ← hM_sym]
      have hinv_c : (p : ℤ) ∣ M⁻¹.c := by simpa [SL2Z.inv] using dvd_neg.mpr (by rw [hMc] : (p : ℤ) ∣ M.c)
      have hneg_inv : reducedMazurHom p N (by rw [hNc]) = reducedMazurHom p M⁻¹ hinv_c :=
        reducedMazurHom_neg hp hp5 M⁻¹ hinv_c
      rw [hneg_inv, reducedMazurHom_inv hp hp5 M (by rw [hMc])]
    -- Helper 3: `ξ(1, x⁻¹) = ξ(1, x)`!
    have hinv1 : ∀ x : ZMod p, x ≠ 0 →
        maninEisensteinSymbol p hp 1 x⁻¹ = maninEisensteinSymbol p hp 1 x := by
      intro x hx
      have h1 := hodd1 x⁻¹
      have h2 := hinv_neg1 x hx
      rw [h2] at h1
      exact neg_inj.mp h1.symm
    -- Helper 4: `ξ(u, v) = ξ(1, v * u⁻¹)` for `u ≠ 0`!
    have hreduce : ∀ u v : ZMod p, u ≠ 0 →
        maninEisensteinSymbol p hp u v = maninEisensteinSymbol p hp 1 (v * u⁻¹) := by
      intro u v hu
      by_cases hv : v = 0
      · subst hv; unfold maninEisensteinSymbol; simp [hu]
      · have hvu : v * u⁻¹ ≠ 0 := mul_ne_zero hv (inv_ne_zero hu)
        unfold maninEisensteinSymbol
        rw [dif_neg hu, dif_neg hv, dif_neg (one_ne_zero : (1 : ZMod p) ≠ 0), dif_neg hvu]
        refine reducedMazurHom_c_eq_p_eq hp hp5 (maninLift_c p hp _ _) (maninLift_c p hp _ _) ?_
        rw [maninLift_d_zmod, maninLift_d_zmod]; simp
    -- Helper 5: **3-term Manin identity on `ξ(1, x)`**: for `x ≠ 0, x ≠ -1`,
    -- `ξ(1, x) - ξ(1, x + 1) = ξ(1, x * (x + 1)⁻¹)` via `M_x * M_{x+1}⁻¹ = (a+1, ...; p, x*a' - p*b')`!
    have hmanin3_1 : ∀ x : ZMod p, x ≠ 0 → x + 1 ≠ 0 →
        maninEisensteinSymbol p hp 1 x - maninEisensteinSymbol p hp 1 (x + 1) =
          maninEisensteinSymbol p hp 1 (x * (x + 1)⁻¹) := by
      intro x hx hx1
      set M₁ : SL2Z := maninLift p hp x hx
      have hM₁c : M₁.c = (p : ℤ) := maninLift_c p hp x hx
      have hM₁d : (M₁.d : ZMod p) = x := maninLift_d_zmod p hp x hx
      -- Construct `M₂` with `M₂.c = p` and `M₂.d = M₁.d + 1`!
      set M₂_base : SL2Z := maninLift p hp (x + 1) hx1
      have hM₂b_c : M₂_base.c = (p : ℤ) := maninLift_c p hp (x + 1) hx1
      have hM₂b_d : (M₂_base.d : ZMod p) = x + 1 := maninLift_d_zmod p hp (x + 1) hx1
      have hdvd_d : (p : ℤ) ∣ (M₁.d + 1) - M₂_base.d := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hM₁d, hM₂b_d]; ring
      rcases hdvd_d with ⟨k, hk⟩
      set M₂ : SL2Z := M₂_base * SL2Z.Tpow k
      have hM₂c : M₂.c = (p : ℤ) := by simp [M₂, SL2Z.Tpow, hM₂b_c]
      have hM₂d : M₂.d = M₁.d + 1 := by simp [M₂, SL2Z.Tpow, hM₂b_c]; linarith
      have hM₂dZ : (M₂.d : ZMod p) = x + 1 := by rw [hM₂d]; push_cast; rw [hM₁d]
      -- Compute `P := M₁ * M₂⁻¹`! Its bottom-left entry is LITERALLY `p`!!
      set P : SL2Z := M₁ * M₂⁻¹
      have hPc : P.c = (p : ℤ) := by
        change M₁.c * M₂.d + M₁.d * (-M₂.c) = (p : ℤ)
        rw [hM₁c, hM₂c, hM₂d]; ring
      have hM₂aZ : (M₂.a : ZMod p) = (x + 1)⁻¹ := by
        have hdet := congrArg (Int.cast (R := ZMod p)) M₂.det_eq
        have hc0 : (M₂.c : ZMod p) = 0 := by rw [hM₂c, Int.cast_natCast, ZMod.natCast_self]
        simp [hc0, hM₂dZ] at hdet
        exact eq_inv_of_mul_eq_one_left hdet
      have hPdZ : (P.d : ZMod p) = x * (x + 1)⁻¹ := by
        change ((M₁.c * (-M₂.b) + M₁.d * M₂.a : ℤ) : ZMod p) = x * (x + 1)⁻¹
        have hc0 : (M₁.c : ZMod p) = 0 := by rw [hM₁c, Int.cast_natCast, ZMod.natCast_self]
        push_cast; rw [hc0, zero_mul, zero_add, hM₁d, hM₂aZ]
      have hM₁_sym := reducedMazurHom_eq_maninSymbol_of_c_eq_p hp hp5 hM₁c
      have hM₂_sym := reducedMazurHom_eq_maninSymbol_of_c_eq_p hp hp5 hM₂c
      have hP_sym := reducedMazurHom_eq_maninSymbol_of_c_eq_p hp hp5 hPc
      rw [hM₁d] at hM₁_sym; rw [hM₂dZ] at hM₂_sym; rw [hPdZ] at hP_sym
      have hinv_c : (p : ℤ) ∣ M₂⁻¹.c := by simpa [SL2Z.inv] using dvd_neg.mpr (by rw [hM₂c] : (p : ℤ) ∣ M₂.c)
      have hmul := reducedMazurHom_mul hp hp5 (by rw [hM₁c]) hinv_c (by rw [hPc])
      rw [reducedMazurHom_inv hp hp5 M₂ (by rw [hM₂c])] at hmul
      rw [← hM₁_sym, ← hM₂_sym, ← hP_sym]
      rw [sub_eq_add_neg]; exact hmul.symm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- 1. Projective invariance `ξ(λu, λv) = ξ(u, v)`
      intro lam u v hlam
      by_cases hu : u = 0
      · subst hu; simp [maninEisensteinSymbol]
      · rw [hreduce (lam * u) (lam * v) (mul_ne_zero hlam hu), hreduce u v hu]
        congr 1
        rw [mul_inv_rev]
        calc lam * v * (u⁻¹ * lam⁻¹) = (lam * lam⁻¹) * (v * u⁻¹) := by ring
          _ = v * u⁻¹ := by rw [mul_inv_cancel₀ hlam, one_mul]
    · -- 2. Cusp vanishing `ξ(0, v) = 0` and `ξ(u, 0) = 0`
      intro u v
      constructor
      · simp [maninEisensteinSymbol]
      · unfold maninEisensteinSymbol; by_cases hu : u = 0 <;> simp [hu]
    · -- 3. Manin 2-term `S`-relation: `ξ(u, v) + ξ(v, -u) = 0`
      intro u v
      by_cases hu : u = 0
      · subst hu; simp [maninEisensteinSymbol]
      · by_cases hv : v = 0
        · subst hv; unfold maninEisensteinSymbol; simp [hu]
        · rw [hreduce u v hu, hreduce v (-u) hv]
          have h1 : -u * v⁻¹ = -(v * u⁻¹)⁻¹ := by
            rw [mul_inv_rev, inv_inv]; ring
          rw [h1, hinv_neg1 (v * u⁻¹) (mul_ne_zero hv (inv_ne_zero hu)), add_neg_cancel]
    · -- 4. Manin 3-term `ST`-relation: `ξ(u, v) + ξ(v, -(u+v)) + ξ(-(u+v), u) = 0`
      have h1_zero : maninEisensteinSymbol p hp 1 1 = 0 := by
        have hU := reducedMazurHom_eq_maninSymbol_of_c_eq_p hp hp5 (M := SL2Z.U p) rfl
        have hUd : ((SL2Z.U p).d : ZMod p) = 1 := by simp [SL2Z.U]
        rw [hUd] at hU
        rw [← hU]
        exact reducedMazurHom_U hp hp5
      intro u v
      by_cases hu : u = 0
      · subst hu
        have h0v : maninEisensteinSymbol p hp 0 v = 0 := by simp [maninEisensteinSymbol]
        rw [h0v, zero_add, zero_add]
        by_cases hv : v = 0
        · subst hv; simp [maninEisensteinSymbol]
        · have hzero2 : maninEisensteinSymbol p hp (-v) 0 = 0 := by
            unfold maninEisensteinSymbol; by_cases h : -v = 0 <;> simp [h]
          rw [hzero2, add_zero, hreduce v (-v) hv]
          have hneg1 : -v * v⁻¹ = (-1 : ZMod p) := by rw [neg_mul, mul_inv_cancel₀ hv]
          rw [hneg1, hodd1 1, h1_zero, neg_zero]
      · by_cases hv : v = 0
        · subst hv
          have h1 : maninEisensteinSymbol p hp u 0 = 0 := by unfold maninEisensteinSymbol; simp [hu]
          have h2 : maninEisensteinSymbol p hp 0 (-(u + 0)) = 0 := by simp [maninEisensteinSymbol]
          rw [h1, h2, zero_add, zero_add, add_zero, hreduce (-u) u (neg_ne_zero.mpr hu)]
          have hneg1 : u * (-u)⁻¹ = (-1 : ZMod p) := by rw [inv_neg, mul_neg, mul_inv_cancel₀ hu]
          rw [hneg1, hodd1 1, h1_zero, neg_zero]
        · by_cases huv : u + v = 0
          · have hv_eq : v = -u := eq_neg_of_add_eq_zero_right huv
            rw [huv, neg_zero]
            have h2 : maninEisensteinSymbol p hp v 0 = 0 := by unfold maninEisensteinSymbol; simp [hv]
            have h3 : maninEisensteinSymbol p hp 0 u = 0 := by simp [maninEisensteinSymbol]
            rw [h2, h3, add_zero, add_zero, hv_eq, hreduce u (-u) hu]
            have hneg1 : -u * u⁻¹ = (-1 : ZMod p) := by rw [neg_mul, mul_inv_cancel₀ hu]
            rw [hneg1, hodd1 1, h1_zero, neg_zero]
          · -- Generic case: `u ≠ 0, v ≠ 0, u + v ≠ 0`! Put `x = v * u⁻¹` (`x ≠ 0, x + 1 ≠ 0`).
            set x : ZMod p := v * u⁻¹
            have hx : x ≠ 0 := mul_ne_zero hv (inv_ne_zero hu)
            have hx1 : x + 1 ≠ 0 := by
              intro h0
              apply huv
              have : (v * u⁻¹ + 1) * u = 0 := by rw [h0, zero_mul]
              rw [add_mul, mul_assoc, inv_mul_cancel₀ hu, mul_one, one_mul, add_comm] at this
              exact this
            rw [hreduce u v hu, hreduce v (-(u + v)) hv, hreduce (-(u + v)) u (neg_ne_zero.mpr huv)]
            have hr2 : -(u + v) * v⁻¹ = -(x + 1) * x⁻¹ := by
              have h1 : (x + 1) * x⁻¹ = (u + v) * v⁻¹ := by
                rw [add_mul, mul_inv_cancel₀ hx, one_mul]
                dsimp [x]
                rw [mul_inv_rev, inv_inv, add_mul, mul_inv_cancel₀ hv, add_comm]
              rw [neg_mul, neg_mul, h1]
            have hr3 : u * (-(u + v))⁻¹ = -(x + 1)⁻¹ := by
              have h1 : (x + 1) = (u + v) * u⁻¹ := by
                dsimp [x]; rw [add_mul, mul_inv_cancel₀ hu, add_comm]
              rw [inv_neg, mul_neg, h1, mul_inv_rev, inv_inv, mul_comm]
            rw [hr2, hr3]
            have hstep2 : maninEisensteinSymbol p hp 1 (-(x + 1) * x⁻¹) =
                -maninEisensteinSymbol p hp 1 (x * (x + 1)⁻¹) := by
              have hinv_eq : (x + 1) * x⁻¹ = (x * (x + 1)⁻¹)⁻¹ := by
                conv_rhs => rw [mul_inv_rev, inv_inv]
              rw [show -(x + 1) * x⁻¹ = -((x + 1) * x⁻¹) by ring, hodd1, hinv_eq,
                hinv1 _ (mul_ne_zero hx (inv_ne_zero hx1))]
            have hstep3 : maninEisensteinSymbol p hp 1 (-(x + 1)⁻¹) =
                -maninEisensteinSymbol p hp 1 (x + 1) := hinv_neg1 (x + 1) hx1
            rw [hstep2, hstep3, ← hmanin3_1 x hx hx1]
            ring
    · -- 5. Oddness `ξ(u, -v) = -ξ(u, v)` and reciprocity `ξ(v, u) = ξ(u, v)`
      intro u v
      constructor
      · by_cases hu : u = 0
        · subst hu; simp [maninEisensteinSymbol]
        · rw [hreduce u (-v) hu, hreduce u v hu, neg_mul, hodd1]
      · by_cases hu : u = 0
        · subst hu
          have h1 : maninEisensteinSymbol p hp v 0 = 0 := by unfold maninEisensteinSymbol; by_cases hv : v = 0 <;> simp [hv]
          simp [maninEisensteinSymbol, h1]
        · by_cases hv : v = 0
          · subst hv
            have h1 : maninEisensteinSymbol p hp u 0 = 0 := by unfold maninEisensteinSymbol; simp [hu]
            simp [maninEisensteinSymbol, h1]
          · rw [hreduce v u hv, hreduce u v hu,
              show u * v⁻¹ = (v * u⁻¹)⁻¹ by rw [mul_inv_rev, inv_inv],
              hinv1 _ (mul_ne_zero hv (inv_ne_zero hu))]
  · -- Part 3: Nonvanishing + Mazur Eisenstein ideal annihilation for all primes `p ≥ 11, p ≠ 13`!
    intro p hp hp11 hp13
    have hp5 : 5 ≤ p := by omega
    have hg_pos : (0 : ℤ) < (Nat.gcd (p - 1) 12 : ℤ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_right (p - 1) (by norm_num : 0 < 12)
    refine ⟨?_, ?_, ?_⟩
    · -- Nonvanishing of `maninEisensteinSymbol` via Module 107 Theorem 107.5 + Manin–Schreier generation!
      by_contra hall
      push_neg at hall
      have hzero1 : ∀ x : ZMod p, maninEisensteinSymbol p hp 1 x = 0 := fun x => hall 1 x
      have hred0 := reducedMazurHom_eq_zero_of_maninSymbol_eq_zero hp hp5 hzero1
      rcases (mazur_eisenstein_quotient_nontriviality_all_primes hp hp11 hp13).2 with ⟨M, hM, hlo, hhi, _⟩
      have hM0 : reducedMazurHom p M hM = 0 := hred0 M hM
      unfold reducedMazurHom at hM0
      have hdvd_np : (mazurEisensteinOrder p : ℤ) ∣ dedekindMazurHom p M hM / (Nat.gcd (p - 1) 12 : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hM0
      have hg_dvd : Nat.gcd (p - 1) 12 ∣ p - 1 := Nat.gcd_dvd_left _ _
      have hmul_np : Nat.gcd (p - 1) 12 * mazurEisensteinOrder p = p - 1 := Nat.mul_div_cancel' hg_dvd
      have hmul_npZ : (Nat.gcd (p - 1) 12 : ℤ) * (mazurEisensteinOrder p : ℤ) = ((p - 1 : ℕ) : ℤ) := by
        exact_mod_cast hmul_np
      have hdvd_p1 : ((p - 1 : ℕ) : ℤ) ∣ dedekindMazurHom p M hM := by
        rcases hdvd_np with ⟨t, ht⟩
        have hcancel := Int.mul_ediv_cancel' (dedekindMazurHom_dvd_g12 hp hp5 M hM)
        refine ⟨t, ?_⟩
        linear_combination -hcancel + (Nat.gcd (p - 1) 12 : ℤ) * ht + t * hmul_npZ
      rcases hdvd_p1 with ⟨t, ht⟩
      have ht_neg : t < 0 := by nlinarith
      have ht_gt : -1 < t := by nlinarith
      omega
    · -- Exact Hecke annihilation `(T_ℓ - (ℓ + 1)) (reducedMazurHom p) = 0`!
      intro ℓ hℓ hℓp M hM hcop
      have heig := rademacher_phi_and_mazur_dedekind_exact_hecke_eigenform.2
        (by omega : 1 ≤ p) hℓ hcop M hM
      have hdiv_sum : (∑ i ∈ Finset.range (ℓ + 1),
            dedekindMazurHom p (heckeMat hℓ M i) (heckeMat_gamma0 hℓ hcop hM i) / (Nat.gcd (p - 1) 12 : ℤ)) =
          ((ℓ : ℤ) + 1) * (dedekindMazurHom p M hM / (Nat.gcd (p - 1) 12 : ℤ)) := by
        apply mul_left_cancel₀ hg_pos.ne'
        rw [Finset.mul_sum]
        have hL : (∑ i ∈ Finset.range (ℓ + 1),
              (Nat.gcd (p - 1) 12 : ℤ) *
                (dedekindMazurHom p (heckeMat hℓ M i) (heckeMat_gamma0 hℓ hcop hM i) / (Nat.gcd (p - 1) 12 : ℤ))) =
            ∑ i ∈ Finset.range (ℓ + 1),
              dedekindMazurHom p (heckeMat hℓ M i) (heckeMat_gamma0 hℓ hcop hM i) :=
          Finset.sum_congr rfl fun i _ =>
            Int.mul_ediv_cancel' (dedekindMazurHom_dvd_g12 hp hp5 _ _)
        have hR := Int.mul_ediv_cancel' (dedekindMazurHom_dvd_g12 hp hp5 M hM)
        rw [hL, heig]; linear_combination -((ℓ : ℤ) + 1) * hR
      unfold reducedMazurHom
      have hc := congrArg (Int.cast (R := ZMod (mazurEisensteinOrder p))) hdiv_sum
      push_cast at hc ⊢
      exact hc
    · -- Exact Atkin–Lehner `W_p + 1` and complex-conjugation `ι + 1` annihilation!
      intro M hM
      constructor
      · have hW := mazur_dedekind_atkin_lehner_and_complex_conjugation_eigenspaces.2.1
          (by omega : 1 ≤ p) M hM
        have hdiv : dedekindMazurHom p (atkinLehner p M hM) (atkinLehner_gamma0 p M hM) / (Nat.gcd (p - 1) 12 : ℤ) +
            dedekindMazurHom p M hM / (Nat.gcd (p - 1) 12 : ℤ) = 0 := by
          apply mul_left_cancel₀ hg_pos.ne'
          have h1 := Int.mul_ediv_cancel' (dedekindMazurHom_dvd_g12 hp hp5 (atkinLehner p M hM) (atkinLehner_gamma0 p M hM))
          have h2 := Int.mul_ediv_cancel' (dedekindMazurHom_dvd_g12 hp hp5 M hM)
          linear_combination h1 + h2 + hW
        unfold reducedMazurHom
        simpa using congrArg (Int.cast (R := ZMod (mazurEisensteinOrder p))) hdiv
      · have hI := mazur_dedekind_atkin_lehner_and_complex_conjugation_eigenspaces.2.2
          (by omega : 1 ≤ p) M hM
        have hdiv : dedekindMazurHom p (complexConj M) (complexConj_gamma0 hM) / (Nat.gcd (p - 1) 12 : ℤ) +
            dedekindMazurHom p M hM / (Nat.gcd (p - 1) 12 : ℤ) = 0 := by
          apply mul_left_cancel₀ hg_pos.ne'
          have h1 := Int.mul_ediv_cancel' (dedekindMazurHom_dvd_g12 hp hp5 (complexConj M) (complexConj_gamma0 hM))
          have h2 := Int.mul_ediv_cancel' (dedekindMazurHom_dvd_g12 hp hp5 M hM)
          linear_combination h1 + h2 + hI
        unfold reducedMazurHom
        simpa using congrArg (Int.cast (R := ZMod (mazurEisensteinOrder p))) hdiv

end AbcResearch.KnoppHeckeDedekindIdentityManinSymbolsAndMazurEisensteinEigenform
