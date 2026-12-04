import Mathlib
import AbcResearch.AbcBounds.SymmetricMaxPrimeMinimaxAbcAndHeckeCongruenceDivisibility

/-!
# 모듈 96: 2-소수 비둘기집 붕괴(제3최대 지수 순수 다항-로그 `abc`) 및 종수-2 CM 곡선 $C_{5, d}$의 실곱셈 $\mathbb{Z}[\frac{1+\sqrt{5}}{2}]$·Lucas 높이 법칙 (`OrderStatisticTwoPrimeCollapseAndGenusTwoRealMultiplication`)

## 수학적 목표 (`sorry` 0개, `admit` 0개, 커스텀 `axiom` 0개)

### 제1부: 2-소수 비둘기집 붕괴 & 순수 다항-로그 `abc` (모듈 93·94·95의 지수적 돌파!)
쌍별 서로소인 세 양의 정수 $a, b, c$ ($a + b = c$)와 임의의 지수 임계치 $T \ge 1$에 대해,
$S_{>T}(abc) = S_{>T}(a) \sqcup S_{>T}(b) \sqcup S_{>T}(c)$는 **서로소 분할**이므로
$$|S_{>T}(abc)| \le 2 \;\implies\; S_{>T}(a) = \emptyset \lor S_{>T}(b) = \emptyset \lor S_{>T}(c) = \emptyset
  \;\implies\; P^*_{>T}(a, b, c) = 1$$
이 **완전히 무조건적으로 자동 성립**한다!

1. **주 정리 96.1 (`unconditional_polylog_abc_of_at_most_two_large_val_primes`)**:
   **비대칭 가정($a \le c^{1-\eta}$) 0개, $\omega(abc)$ 제한 0개, 최상위 2개 소수 $p_1, p_2$의 크기·지수 제한 0개, Tamagawa 곱 제한 0개!**
   $|S_{>T}(abc)| \le 2$인 **모든** 서로소 $a + b = c$ ($1 \le a, b$)에서:
   $$\log c \;\le\; T^2 \cdot (\log(T + 2) + 2)^6 \cdot \bigl(4 (\log R + 2)\bigr)^{7800}!$$

2. **따름정리 96.2 (`unconditional_symmetric_polylog_abc_of_two_squarefull_primes`)**:
   $T = 1$: 제곱인수 소인수가 최대 2개인 **모든** 서로소 $a + b = c$ ($\omega_{\ge 2}(abc) \le 2$, 예: $p^x s_1 + q^y s_2 = s_3$,
   임의 거대 소수 $p, q$, 무제한 무제곱 소인수 $\omega(s_1 s_2 s_3) \to \infty$, 대칭 $a \approx c/2$ 허용!)에서
   Stewart–Yu의 $R^{1/3}$ 장벽과 모듈 93의 $\min(\operatorname{rad} a, \operatorname{rad} b, \operatorname{rad} c) (\log R)^C$를
   **순수 다항-로그 상계**로 완전히 분쇄한다:
   $$\log c \;\le\; 4096 \cdot \bigl(4 (\log R + 2)\bigr)^{7800}!$$

3. **따름정리 96.3 (`unconditional_abc_order_statistic_third_valuation` & `unconditional_stretched_exp_of_third_valuation`)**:
   최상위 2개 소인수 $p_1, p_2$를 제외한 나머지 모든 소인수의 지수가 $T$ 이하(제3최대 지수 $v_{(3)}(abc) \le T$)이면
   즉시 위 다항-로그 상계가 성립하며, 특히 $v_{(3)}(abc) \le \exp(\sqrt{\log R \cdot \log(\log R + 2)})$이면
   **비대칭 가정 0개, $P^*$ 가정 0개**로 확장-지수 상계 $\log c \le \exp(28000\sqrt{\log R \cdot \log(\log R + 2)})$가 성립한다!

4. **주 정리 96.4 (`unconditional_uniform_genus_cmTwist_two_prime_unit_pure_polylog`)**:
   전 종수 CM 비틀림 곡선 $C_{p, d} : u^2 + 4 d t^p = 1$ ($p \ge 1$, **임의의 무제곱 $d \ge 1$**, $\omega(d) \to \infty$ 무제한!)에서
   $t$의 분자·분모가 **임의의 두 거대 소수 $\{r_1, r_2\}$**로만 지지되면, 모듈 94의 $S_0$와 모듈 95의 $P^+(S_0)$ **선형 인자를 완전히 제거**한
   **순수 다항-로그 유효 Mordell 상계**가 성립한다:
   $$\log(u.\mathrm{den}) \;\le\; 4096 \cdot \bigl(4 (\log(2 d r_1 r_2) + 2)\bigr)^{7800}!$$

### 제2부: 종수-2 CM 곡선 $C_{5, d} : u^2 + 4 d t^5 = 1$의 실곱셈 $\mathbb{Z}[\frac{1+\sqrt{5}}{2}]$, 명시적 Mumford 좌표 및 황금비 Lucas 높이 법칙
모듈 91에서 단일 종수-2 족 $C_{5, d}$의 유효 Mordell이 완전 `AbcConjecture`와 동치임을 증명한 데 이어,
$J(C_{5, d})$의 $\mathbb{Z}[\zeta_5]$-CM 및 $\mathbb{Z}[\frac{1+\sqrt{5}}{2}]$-실곱셈 산술 기하의 핵심 구조 정리를 완전히 형식화한다:

5. **주 정리 96.5 (`cmQuintic_realMult_mumford_reduced`)**:
   원시 5제곱근 $\zeta_5$와 실곱셈 원소 $\phi = \zeta_5 + \zeta_5^4$ ($\phi^2 + \phi - 1 = 0$)를 포함하는 임의의 체 $K$ 위에서,
   임의의 점 $(t_0, u_0) \in C_{5, d}(K)$의 실곱셈 인자 $D_\phi = (\zeta_5 t_0, u_0) + (\zeta_5^4 t_0, u_0) - 2\infty$는
   $K(\phi)$ 위에서 **명시적 기약 Mumford 좌표** $U_\phi(X) = X^2 - \phi t_0 X + t_0^2$, $V_\phi(X) = u_0$를 가지며
   $U_\phi(X) \mid (V_\phi(X)^2 - (1 - 4 d X^5))$를 정확히 만족한다!

6. **주 정리 96.6 (`cmQuintic_cm_height_gram_and_lucas_law`)**:
   $J(C_{5, d})(\mathbb{Q}(\zeta_5))$ 위의 $\mathbb{Z}[\zeta_5]$-등거리 Néron–Tate 높이 쌍선형 형식에서,
   임의의 $\operatorname{Gal}(\mathbb{Q}(\zeta_5)/\mathbb{Q})$-불변점 $P$에 대해:
   - 정확한 비대각 내적: $\langle P, \zeta^j P \rangle = -\frac{1}{4}\|P\|^2$ ($j = 1, 2, 3, 4$),
   - 4차원 CM Gram 행렬식(계수-4 регулятор): $\det G_4 = \frac{125}{256}\|P\|^8$,
   - 2차원 $\mathbb{Q}(\sqrt{5})$-실곱셈 Gram 행렬식 ($\psi = I + \zeta + \zeta^4$, $\psi^2 = \psi + I$): $\det G_2 = \frac{5}{4}\|P\|^4$,
   - **정확한 황금비 Lucas 높이 성장 법칙**: 모든 $k \in \mathbb{N}$에 대해
     $$\|\psi^k P\|^2 = \frac{L_{2k}}{2}\|P\|^2, \qquad \langle \psi^k P, \psi^{k+1} P \rangle = \frac{L_{2k+1}}{2}\|P\|^2,$$
   - **정확한 Lucas–Cassini 각도 항등식 및 Vojta 금지 원뿔 함입**: 모든 $k \ge 1$에서
     $$\cos^2 \angle(\psi^k P, \psi^{k+1} P) = \frac{L_{2k+1}^2}{L_{2k} L_{2k+2}} = 1 - \frac{5}{L_{2k} L_{2k+2}} > \frac{1}{2} = \frac{1}{g}!$$
-/

namespace AbcResearch

open Nat Finset Real Polynomial Matrix

section OrderStatisticTwoPrimeCollapseAndGenusTwoRealMultiplication

/-! ## 제1부: 2-소수 비둘기집 붕괴 & 제3최대 지수 순수 다항-로그 `abc` -/

/-- **보조정리 96.1 (`two_prime_pigeonhole_collapse_powerfree`)**:
쌍별 서로소 양의 정수 $a, b, c \ge 1$과 임계치 $T \ge 1$에 대해
$|S_{>T}(a b c)| \le 2$이면, $a, b, c$ 중 **적어도 하나는 반드시 $T$-제곱인수-자유**
($S_{>T}(a) = \emptyset \lor S_{>T}(b) = \emptyset \lor S_{>T}(c) = \emptyset$)이다! -/
theorem two_prime_pigeonhole_collapse_powerfree
    {a b c T : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hcard : (largeValPrimes (a * b * c) T).card ≤ 2) :
    largeValPrimes a T = ∅ ∨ largeValPrimes b T = ∅ ∨ largeValPrimes c T = ∅ := by
  by_contra hnot
  have ha_ne : largeValPrimes a T ≠ ∅ := fun h => hnot (Or.inl h)
  have hb_ne : largeValPrimes b T ≠ ∅ := fun h => hnot (Or.inr (Or.inl h))
  have hc_ne : largeValPrimes c T ≠ ∅ := fun h => hnot (Or.inr (Or.inr h))
  obtain ⟨pa, hpa⟩ := Finset.ne_empty_iff_nonempty.mp ha_ne
  obtain ⟨pb, hpb⟩ := Finset.ne_empty_iff_nonempty.mp hb_ne
  obtain ⟨pc, hpc⟩ := Finset.ne_empty_iff_nonempty.mp hc_ne
  have hmem_abc : ∀ {m p : ℕ}, 1 ≤ m → m ∣ a * b * c → p ∈ largeValPrimes m T →
      p ∈ largeValPrimes (a * b * c) T := by
    intro m p hm hm_dvd hp
    rcases Finset.mem_filter.mp hp with ⟨hp_m, hp_gt⟩
    refine Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hm_dvd (by positivity) hp_m, ?_⟩
    have hle := (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr hm_dvd p
    omega
  have hpa_abc : pa ∈ largeValPrimes (a * b * c) T := hmem_abc ha ⟨b * c, by ring⟩ hpa
  have hpb_abc : pb ∈ largeValPrimes (a * b * c) T := hmem_abc hb ⟨a * c, by ring⟩ hpb
  have hpc_abc : pc ∈ largeValPrimes (a * b * c) T := hmem_abc hc ⟨a * b, by ring⟩ hpc
  have hpa_pr : pa.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpa).1
  have hpb_pr : pb.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpb).1
  have hpc_pr : pc.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpc).1
  have hpa_dvd : pa ∣ a := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpa).1
  have hpb_dvd : pb ∣ b := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpb).1
  have hpc_dvd : pc ∣ c := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpc).1
  have hab_ne : pa ≠ pb := fun heq => hpa_pr.not_dvd_one (hab ▸ Nat.dvd_gcd hpa_dvd (heq ▸ hpb_dvd))
  have hac_ne : pa ≠ pc := fun heq => hpa_pr.not_dvd_one (hac ▸ Nat.dvd_gcd hpa_dvd (heq ▸ hpc_dvd))
  have hbc_ne : pb ≠ pc := fun heq => hpb_pr.not_dvd_one (hbc ▸ Nat.dvd_gcd hpb_dvd (heq ▸ hpc_dvd))
  have hsub : ({pa, pb, pc} : Finset ℕ) ⊆ largeValPrimes (a * b * c) T := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact hpa_abc
    · exact hpb_abc
    · exact hpc_abc
  have h3 : ({pa, pb, pc} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc_ne]
    · simp [hab_ne, hac_ne]
  have hle := Finset.card_le_card hsub
  omega

/-- **주 정리 96.1 (`unconditional_polylog_abc_of_at_most_two_large_val_primes` — 2-소수 붕괴 순수 다항-로그 `abc`!!)**:
**비대칭 가정($a \le c^{1-\eta}$) 0개, $\omega(abc)$ 제한 0개, 최상위 2개 소인수 크기·지수 제한 0개, Tamagawa 곱 제한 0개!**
임의의 서로소 $a + b = c$ ($1 \le a, b$)와 임의의 임계치 $T \ge 1$에서 $|S_{>T}(abc)| \le 2$이면:
$$\log c \;\le\; T^2 \cdot (\log(T + 2) + 2)^6 \cdot \bigl(4 \cdot (\log R + 2)\bigr)^{7800}!$$ -/
theorem unconditional_polylog_abc_of_at_most_two_large_val_primes
    {a b c T : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hT : 1 ≤ T) (hcard : (largeValPrimes (a * b * c) T).card ≤ 2) :
    let R : ℕ := rad (a * b * c)
    Real.log (c : ℝ) ≤
      (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ) *
        (4 * (Real.log (R : ℝ) + 2)) ^ (7800 : ℕ) := by
  intro R
  have hc : 1 ≤ c := by omega
  have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := coprime_b_c_of_add hcop habc
  have hpf := two_prime_pigeonhole_collapse_powerfree ha hb hc hcop hac hbc hcard
  have hmain := unconditional_symmetric_polylog_of_powerfree_term ha hb hcop habc hT hpf hcard
  have h22 : ((2 : ℕ) : ℝ) + 2 = 4 := by norm_num
  have h78 : 2600 * (2 + 1) = 7800 := rfl
  rw [h22, h78] at hmain
  exact hmain

/-- **따름정리 96.2 (`unconditional_symmetric_polylog_abc_of_two_squarefull_primes` — $\omega_{\ge 2}(abc) \le 2$ 완전 대칭 순수 다항-로그 `abc`!!)**:
제곱인수 소인수 개수가 최대 2개인 **모든** 서로소 $a + b = c$ ($\omega_{\ge 2}(abc) \le 2$,
$\omega(abc) \to \infty$ 무제한, $a \approx c/2$ 허용, 최상위 2개 소인수 크기·지수 무제한!)에서:
$$\log c \;\le\; 4096 \cdot \bigl(4 \cdot (\log R + 2)\bigr)^{7800}!$$ -/
theorem unconditional_symmetric_polylog_abc_of_two_squarefull_primes
    {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hsq2 : omegaSquarefull (a * b * c) ≤ 2) :
    let R : ℕ := rad (a * b * c)
    Real.log (c : ℝ) ≤ 4096 * (4 * (Real.log (R : ℝ) + 2)) ^ (7800 : ℕ) := by
  intro R
  have hcard : (largeValPrimes (a * b * c) 1).card ≤ 2 := hsq2
  have hmain := unconditional_polylog_abc_of_at_most_two_large_val_primes ha hb hcop habc (T := 1) le_rfl hcard
  have hlog3 : Real.log (((1 : ℕ) : ℝ) + 2) ≤ 2 := by
    have h3 : (((1 : ℕ) : ℝ) + 2) ≤ 4 := by norm_num
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have hsq := pow_le_pow_left₀ (by norm_num) he 2
      have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [he2] at hsq; norm_num at hsq; linarith only [hsq]
    have hlog4 := Real.log_le_log (by norm_num) h4; rw [Real.log_exp] at hlog4
    exact le_trans (Real.log_le_log (by norm_num) h3) hlog4
  have hnn : 0 ≤ Real.log (((1 : ℕ) : ℝ) + 2) + 2 := by
    have h0 : 0 ≤ Real.log (((1 : ℕ) : ℝ) + 2) := Real.log_nonneg (by norm_num); linarith only [h0]
  have hpow6 : (Real.log (((1 : ℕ) : ℝ) + 2) + 2) ^ (6 : ℕ) ≤ 4096 := by
    have h := pow_le_pow_left₀ hnn (by linarith only [hlog3] : Real.log (((1 : ℕ) : ℝ) + 2) + 2 ≤ 4) 6
    exact le_trans h (by norm_num)
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg hR_ge1
  have hbase_nn : 0 ≤ (4 * (Real.log (R : ℝ) + 2)) ^ (7800 : ℕ) :=
    pow_nonneg (by linarith only [hlogR_nn]) 7800
  have h1 : ((1 : ℕ) : ℝ) ^ (2 : ℕ) * (Real.log (((1 : ℕ) : ℝ) + 2) + 2) ^ (6 : ℕ) ≤ 4096 := by
    rw [Nat.cast_one, one_pow, one_mul]; exact hpow6
  exact le_trans hmain (mul_le_mul_of_nonneg_right h1 hbase_nn)

/-- **따름정리 96.3A (`unconditional_abc_order_statistic_third_valuation` — 제3최대 소수 지수 $v_{(3)}(abc)$ 순서통계 `abc`)**:
$abc$의 소인수 중 최대 2개($p_1, p_2$)를 제외한 모든 소인수 $q$가 $v_q(abc) \le T$를 만족하면,
$|S_{>T}(abc)| \le 2$이므로 즉시:
$$\log c \;\le\; T^2 \cdot (\log(T + 2) + 2)^6 \cdot \bigl(4 \cdot (\log R + 2)\bigr)^{7800}!$$ -/
theorem unconditional_abc_order_statistic_third_valuation
    {a b c T : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hT : 1 ≤ T)
    (hv3 : ∃ p₁ p₂ : ℕ, ∀ q ∈ (a * b * c).primeFactors, q ≠ p₁ → q ≠ p₂ → (a * b * c).factorization q ≤ T) :
    let R : ℕ := rad (a * b * c)
    Real.log (c : ℝ) ≤
      (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ) *
        (4 * (Real.log (R : ℝ) + 2)) ^ (7800 : ℕ) := by
  rcases hv3 with ⟨p₁, p₂, hv3⟩
  have hsub : largeValPrimes (a * b * c) T ⊆ {p₁, p₂} := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_pf, hq_gt⟩
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hle : (a * b * c).factorization q ≤ T := hv3 q hq_pf hnot.1 hnot.2
    omega
  have hcard : (largeValPrimes (a * b * c) T).card ≤ 2 :=
    le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  exact unconditional_polylog_abc_of_at_most_two_large_val_primes ha hb hcop habc hT hcard

/-- **따름정리 96.3B (`unconditional_stretched_exp_of_third_valuation` — 비대칭 가정 0개, $P^*$ 가정 0개 확장-지수 `abc`!)**:
$abc$의 소인수 중 최대 2개($p_1, p_2$)를 제외한 모든 소인수 $q$가
$v_q(abc) \le \lceil \exp(\sqrt{\log R \cdot \log(\log R + 2)}) \rceil$를 만족하면,
**비대칭 가정 0개, $P^*$ 가정 0개**로 무조건적 확장-지수 상계
$$\log c \;\le\; \exp\!\bigl(28000 \sqrt{\log R \cdot \log(\log R + 2)}\bigr)$$
가 성립한다! -/
theorem unconditional_stretched_exp_of_third_valuation
    {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hv3 :
      let R : ℕ := rad (a * b * c)
      let T : ℕ := Nat.ceil (Real.exp (Real.sqrt (Real.log (R : ℝ) * Real.log (Real.log (R : ℝ) + 2))))
      ∃ p₁ p₂ : ℕ, ∀ q ∈ (a * b * c).primeFactors, q ≠ p₁ → q ≠ p₂ → (a * b * c).factorization q ≤ T) :
    let R : ℕ := rad (a * b * c)
    Real.log (c : ℝ) ≤ Real.exp (28000 * Real.sqrt (Real.log (R : ℝ) * Real.log (Real.log (R : ℝ) + 2))) := by
  intro R
  set L1 : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := Real.log (L1 + 2)
  set S : ℝ := Real.sqrt (L1 * L2)
  set T : ℕ := Nat.ceil (Real.exp S)
  rcases hv3 with ⟨p₁, p₂, hv3⟩
  have hsub : largeValPrimes (a * b * c) T ⊆ {p₁, p₂} := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_pf, hq_gt⟩
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hle : (a * b * c).factorization q ≤ T := hv3 q hq_pf hnot.1 hnot.2
    omega
  have hcard : (largeValPrimes (a * b * c) T).card ≤ 2 :=
    le_trans (Finset.card_le_card hsub) Finset.card_le_two
  have hc : 1 ≤ c := by omega
  have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := coprime_b_c_of_add hcop habc
  have hT_ge1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have := Nat.le_ceil (Real.exp S); rw [show (T : ℝ) = 0 by exact_mod_cast h0] at this
    linarith [Real.exp_pos S])
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    have hp_R : p ∣ R := Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_of_dvd_right hp_dvd (a * b), by positivity⟩)
    exact le_trans hp_pr.two_le (Nat.le_of_dvd (rad_pos _) hp_R)
  have hL1_gt : (1 / 2 : ℝ) < L1 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hR_ge2 : (2 : ℝ) ≤ (R : ℝ))
    linarith [Real.log_two_gt_d9]
  have hL2_gt : (1 / 2 : ℝ) < L2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith only [hL1_gt] : (2 : ℝ) ≤ L1 + 2)
    linarith [Real.log_two_gt_d9]
  have hS_ge_half : (1 / 2 : ℝ) ≤ S := by
    dsimp only [S]
    have h1 : (1 / 4 : ℝ) ≤ L1 * L2 := by nlinarith only [hL1_gt, hL2_gt]
    have h2 := Real.sqrt_le_sqrt h1
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)] at h2
    exact h2
  -- Apply Theorem 96.1 directly (even stronger — works for ALL `R ≥ 2` without needing `2 ≤ √(L1/L2)`!):
  have hpoly := unconditional_polylog_abc_of_at_most_two_large_val_primes ha hb hcop habc hT_ge1 hcard
  have hT_le_2exp : (T : ℝ) ≤ 2 * Real.exp S := by
    have h1 := (Nat.ceil_lt_add_one (Real.exp_pos S).le).le
    have h2 : (1 : ℝ) ≤ Real.exp S := Real.one_le_exp (by linarith only [hS_ge_half])
    linarith only [h1, h2]
  have hT2_le : (T : ℝ) ^ (2 : ℕ) ≤ Real.exp (6 * S) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg T) hT_le_2exp 2
    rw [mul_pow, ← Real.exp_natCast_mul] at h1; norm_num at h1
    have h4 : (4 : ℝ) ≤ Real.exp (4 * S) := by
      have h4e : (4 : ℝ) ≤ Real.exp 2 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have hp := pow_le_pow_left₀ (by norm_num) he 2
        have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [he2] at hp; norm_num at hp; linarith only [hp]
      exact le_trans h4e (Real.exp_le_exp.mpr (by linarith only [hS_ge_half]))
    have h2 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (2 * S)).le
    rw [← Real.exp_add, show 4 * S + 2 * S = 6 * S by ring] at h2
    linarith only [h1, h2]
  have hLT6_le : (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ) ≤ Real.exp (100 * S) := by
    have hT2_arg : (T : ℝ) + 2 ≤ 4 * Real.exp S := by
      have : (1 : ℝ) ≤ Real.exp S := Real.one_le_exp (by linarith only [hS_ge_half])
      linarith only [hT_le_2exp, this]
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have hp := pow_le_pow_left₀ (by norm_num) he 2
        have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [he2] at hp; norm_num at hp; linarith only [hp]
      have h := Real.log_le_log (by norm_num) h4; rwa [Real.log_exp] at h
    have hlogT2 : Real.log ((T : ℝ) + 2) + 2 ≤ S + 4 := by
      have h1 := Real.log_le_log (by positivity) hT2_arg
      rw [Real.log_mul (by norm_num) (Real.exp_pos S).ne', Real.log_exp] at h1
      linarith only [h1, hlog4]
    have hnn : 0 ≤ Real.log ((T : ℝ) + 2) + 2 := by
      have h0 : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) T])
      linarith only [h0]
    have h1 : Real.log ((T : ℝ) + 2) + 2 ≤ Real.exp (16 * S) :=
      le_trans hlogT2 (le_trans (by linarith only [hS_ge_half] : S + 4 ≤ 16 * S + 1) (Real.add_one_le_exp _))
    have h2 := pow_le_pow_left₀ hnn h1 6
    rw [← Real.exp_natCast_mul] at h2
    exact le_trans h2 (Real.exp_le_exp.mpr (by push_cast; linarith only [hS_ge_half]))
  have hL1_ge69 : (69 : ℝ) / 100 ≤ L1 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hR_ge2 : (2 : ℝ) ≤ (R : ℝ))
    linarith only [h, Real.log_two_gt_d9]
  have hL2_ge98 : (98 : ℝ) / 100 ≤ L2 := by
    have harg : (269 : ℝ) / 100 ≤ L1 + 2 := by linarith only [hL1_ge69]
    have h1 : Real.log ((269 : ℝ) / 100) ≤ L2 := Real.log_le_log (by norm_num) harg
    have h2 : Real.log (Real.exp 1 / ((269 : ℝ) / 100)) ≤ Real.exp 1 / ((269 : ℝ) / 100) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (Real.exp_pos 1).ne' (by norm_num), Real.log_exp] at h2
    have he_lt := Real.exp_one_lt_d9
    linarith only [h1, h2, he_lt]
  have hS_ge45 : (4 : ℝ) / 5 ≤ S := by
    dsimp only [S]
    have h1 : ((4 : ℝ) / 5) ^ (2 : ℕ) ≤ L1 * L2 := by nlinarith only [hL1_ge69, hL2_ge98]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have hL2_le_13S : L2 ≤ (13 : ℝ) / 10 * S := by
    have hL2_le_16L1 : L2 ≤ (16 : ℝ) / 10 * L1 := by
      have hdiv : L1 + 2 = 2 * (L1 / 2 + 1) := by ring
      have h1 : L2 = Real.log 2 + Real.log (L1 / 2 + 1) := by
        dsimp only [L2]; rw [hdiv, Real.log_mul (by norm_num) (by linarith only [hL1_ge69])]
      have h2 : Real.log (L1 / 2 + 1) ≤ L1 / 2 := by
        have := Real.log_le_sub_one_of_pos (by linarith only [hL1_ge69] : (0 : ℝ) < L1 / 2 + 1)
        linarith only [this]
      linarith only [h1, h2, Real.log_two_lt_d9, hL1_ge69]
    have hsq : L2 ^ (2 : ℕ) ≤ ((13 : ℝ) / 10) ^ (2 : ℕ) * (L1 * L2) := by
      nlinarith only [hL2_le_16L1, hL2_ge98, hL1_ge69]
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by linarith only [hL2_ge98]), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)] at h1
    exact h1
  have hbase_le : (4 * (L1 + 2)) ^ (7800 : ℕ) ≤ Real.exp (27800 * S) := by
    have hlog4 : Real.log (4 : ℝ) ≤ (7 : ℝ) / 4 * S := by
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      linarith only [h4, Real.log_two_lt_d9, hS_ge45]
    have h4L : 4 * (L1 + 2) = Real.exp (Real.log 4 + L2) := by
      rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by linarith only [hL1_gt])]
    rw [h4L, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    linarith only [hlog4, hL2_le_13S, hS_ge45]
  have hbase_nn : 0 ≤ (4 * (L1 + 2)) ^ (7800 : ℕ) := pow_nonneg (by linarith only [hL1_gt]) 7800
  calc Real.log (c : ℝ) ≤ _ := hpoly
    _ ≤ Real.exp (6 * S) * Real.exp (100 * S) * Real.exp (27800 * S) := by
        have h1 := mul_le_mul hT2_le hLT6_le (by positivity) (Real.exp_pos _).le
        exact mul_le_mul h1 hbase_le hbase_nn (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = Real.exp (27906 * S) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (28000 * S) := Real.exp_le_exp.mpr (by linarith only [hS_ge_half])

/-- **주 정리 96.4 (`unconditional_uniform_genus_cmTwist_two_prime_unit_pure_polylog` — 선형 인자 $S_0, P^+(S_0)$ 완전 제거 순수 다항-로그 유효 Mordell!!)**:
임의의 종수 $g = (p-1)/2$ ($p \ge 1$), 임의의 **무제곱(squarefree)** 비틀림 $d \ge 1$ ($\omega(d) \to \infty$ 무제한!),
그리고 임의의 두 거대 소수 $r_1, r_2$ (크기 제한 0!)에 대해,
$C_{p, d} : u^2 + 4 d t^p = 1$ 위의 모든 유리점 $(u, t) \in C_{p, d}(\mathbb{Q})$ ($t > 0$)이
$t$의 분자·분모가 $\{r_1, r_2\}$로만 지지되면, **모듈 94의 $S_0$와 모듈 95의 $P^+(S_0)$ 선형 인자를 완전히 제거한
순수 다항-로그 상계**가 성립한다:
$$\log(u.\mathrm{den}) \;\le\; 4096 \cdot \bigl(4 \cdot (\log(2 d r_1 r_2) + 2)\bigr)^{7800}!$$ -/
theorem unconditional_uniform_genus_cmTwist_two_prime_unit_pure_polylog
    {p d r₁ r₂ : ℕ} (_hp : 1 ≤ p) (hd : 1 ≤ d) (hd_sqf : Squarefree d)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {u t : ℚ} (hcurve : u ^ 2 + 4 * (d : ℚ) * t ^ p = 1) (ht_pos : 0 < t)
    (hsupp : ∀ ℓ : ℕ, Nat.Prime ℓ → (ℓ ∣ t.num.natAbs ∨ ℓ ∣ t.den) → ℓ = r₁ ∨ ℓ = r₂) :
    Real.log (u.den : ℝ) ≤ 4096 * (4 * (Real.log ((2 * d * r₁ * r₂ : ℕ) : ℝ) + 2)) ^ (7800 : ℕ) := by
  have ht_num_pos : 0 < t.num := Rat.num_pos.mpr ht_pos
  have hu_sq_lt : u ^ 2 < 1 := by
    have h4dt : 0 < 4 * (d : ℚ) * t ^ p := by positivity
    linarith only [hcurve, h4dt]
  set q : ℕ := u.den
  set r : ℕ := u.num.natAbs
  have hq_pos : 1 ≤ q := u.den_pos
  have hr_lt_q : r < q := by
    have hq_q : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq_pos
    have hu_eq : u ^ 2 = ((r : ℚ) / (q : ℚ)) ^ 2 := by
      have h1 : (u.num : ℚ) ^ 2 = (r : ℚ) ^ 2 := by exact_mod_cast (Int.natAbs_sq u.num).symm
      calc u ^ 2 = ((u.num : ℚ) / (q : ℚ)) ^ 2 := by rw [Rat.num_div_den u]
        _ = (u.num : ℚ) ^ 2 / (q : ℚ) ^ 2 := div_pow _ _ 2
        _ = (r : ℚ) ^ 2 / (q : ℚ) ^ 2 := by rw [h1]
        _ = ((r : ℚ) / (q : ℚ)) ^ 2 := (div_pow _ _ 2).symm
    rw [hu_eq, div_pow, div_lt_one (pow_pos hq_q 2)] at hu_sq_lt
    have hr2_lt : r ^ 2 < q ^ 2 := by exact_mod_cast hu_sq_lt
    nlinarith only [hr2_lt]
  have hrq_cop : r.Coprime q := u.reduced
  set g : ℕ := Nat.gcd (q - r) (q + r)
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_dvd_2q : g ∣ 2 * q := by
    have hsum : (q - r) + (q + r) = 2 * q := by omega
    rw [← hsum]; exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hg_le2 : g ≤ 2 := by
    have hsub : (q + r) - (q - r) = 2 * r := by omega
    have hg_dvd_2r : g ∣ 2 * r := by
      rw [← hsub]; exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hg_dvd_gcd : g ∣ Nat.gcd (2 * r) (2 * q) := Nat.dvd_gcd hg_dvd_2r hg_dvd_2q
    rw [Nat.gcd_mul_left, hrq_cop.gcd_eq_one, mul_one] at hg_dvd_gcd
    exact Nat.le_of_dvd (by norm_num) hg_dvd_gcd
  set a : ℕ := (q - r) / g
  set b : ℕ := (q + r) / g
  set c : ℕ := (2 * q) / g
  have hga : g * a = q - r := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgb : g * b = q + r := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hgc : g * c = 2 * q := Nat.mul_div_cancel' hg_dvd_2q
  have hqr_sub : 1 ≤ q - r := by omega
  have hqr_sum : (q - r) + (q + r) = 2 * q := by omega
  have ha : 1 ≤ a := by nlinarith only [hga, hqr_sub, hg_pos]
  have hb : 1 ≤ b := by nlinarith only [hgb, hq_pos, hg_pos]
  have habc : a + b = c := by nlinarith only [hga, hgb, hgc, hqr_sum, hg_pos]
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hq_le_c : q ≤ c := by nlinarith only [hgc, hg_le2, hg_pos]
  have hdioph : a * b * t.den ^ p = c ^ 2 * d * t.num.natAbs ^ p := by
    have h4ab_c2 : 4 * (a : ℚ) * (b : ℚ) / (c : ℚ) ^ 2 = 4 * (d : ℚ) * t ^ p := by
      have h1 : 4 * (a : ℚ) * (b : ℚ) / (c : ℚ) ^ 2 = 1 - u ^ 2 := by
        have hq_q : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        have hc_q : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
        have hg_q : (g : ℚ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
        have hga_q : (g : ℚ) * (a : ℚ) = (q : ℚ) - (r : ℚ) := by
          have h : (g * a : ℕ) + r = q := by omega
          have hq' : ((g * a + r : ℕ) : ℚ) = (q : ℚ) := by exact_mod_cast h
          push_cast at hq'; linarith only [hq']
        have hgb_q : (g : ℚ) * (b : ℚ) = (q : ℚ) + (r : ℚ) := by exact_mod_cast hgb
        have hgc_q : (g : ℚ) * (c : ℚ) = 2 * (q : ℚ) := by exact_mod_cast hgc
        have hu_sq : u ^ 2 = (r : ℚ) ^ 2 / (q : ℚ) ^ 2 := by
          have h1 : (u.num : ℚ) ^ 2 = (r : ℚ) ^ 2 := by exact_mod_cast (Int.natAbs_sq u.num).symm
          calc u ^ 2 = ((u.num : ℚ) / (q : ℚ)) ^ 2 := by rw [Rat.num_div_den u]
            _ = (u.num : ℚ) ^ 2 / (q : ℚ) ^ 2 := div_pow _ _ 2
            _ = (r : ℚ) ^ 2 / (q : ℚ) ^ 2 := by rw [h1]
        rw [hu_sq]; field_simp [hq_q, hc_q]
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
        simpa using congrArg (Int.cast : ℤ → ℚ) hz
      conv_lhs => rw [← Rat.num_div_den t]
      rw [h2]
    rw [ht_eq, div_pow] at h4ab_c2
    have hc_q : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
    have htd_q : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
    have hcross_q : (a : ℚ) * (b : ℚ) * (t.den : ℚ) ^ p = (c : ℚ) ^ 2 * (d : ℚ) * (t.num.natAbs : ℚ) ^ p := by
      field_simp [hc_q, htd_q] at h4ab_c2; linarith only [h4ab_c2]
    exact_mod_cast hcross_q
  have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := coprime_b_c_of_add hcop habc
  have hab_cop_c2 : (a * b).Coprime (c ^ 2) := (hac.mul_left hbc).pow_right 2
  have hc2_dvd_tden : c ^ 2 ∣ t.den ^ p := by
    have h1 : c ^ 2 ∣ a * b * t.den ^ p := ⟨d * t.num.natAbs ^ p, by rw [hdioph]; ring⟩
    exact hab_cop_c2.symm.dvd_of_dvd_mul_left h1
  have hprime_c_supp : ∀ ℓ : ℕ, ℓ ∈ c.primeFactors → ℓ = r₁ ∨ ℓ = r₂ := by
    intro ℓ hℓ
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
    have hℓ_c2 : ℓ ∣ c ^ 2 := dvd_pow (Nat.dvd_of_mem_primeFactors hℓ) (by norm_num)
    have hℓ_td : ℓ ∣ t.den := hℓ_pr.dvd_of_dvd_pow (dvd_trans hℓ_c2 hc2_dvd_tden)
    exact hsupp ℓ hℓ_pr (Or.inr hℓ_td)
  -- Every squarefull prime of `a * b * c` belongs to `{r₁, r₂}` because `d` is squarefree!
  have hsq_sub : squarefullPrimes (a * b * c) ⊆ {r₁, r₂} := by
    intro ℓ hℓ
    rcases Finset.mem_filter.mp hℓ with ⟨hℓ_abc, hval_gt1⟩
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ_abc
    have hmem_pair : ℓ = r₁ ∨ ℓ = r₂ → ℓ ∈ ({r₁, r₂} : Finset ℕ) := by
      intro h; simp only [Finset.mem_insert, Finset.mem_singleton]; exact h
    by_cases hℓ_c : ℓ ∣ c
    · exact hmem_pair (hprime_c_supp ℓ (Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_c, by omega⟩))
    · have hc0 : c ≠ 0 := by omega
      have hab0 : a * b ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      have hvc0 : c.factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_dvd hℓ_c
      have hvab_ge2 : 2 ≤ (a * b).factorization ℓ := by
        rw [Nat.factorization_mul hab0 hc0] at hval_gt1
        simp only [Finsupp.coe_add, Pi.add_apply, hvc0, add_zero] at hval_gt1; omega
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
      have hvd_le1 : d.factorization ℓ ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hℓ2_dvd : ℓ ^ 2 ∣ d := by
          have := Nat.ordProj_dvd d ℓ
          exact dvd_trans (Nat.pow_dvd_pow ℓ hgt) this
        have hsq_dvd : ℓ * ℓ ∣ d := by simpa [sq] using hℓ2_dvd
        exact hℓ_pr.ne_one (Nat.isUnit_iff.mp (hd_sqf ℓ hsq_dvd))
      have htn_ge1 : 1 ≤ t.num.natAbs.factorization ℓ := by nlinarith only [hvab_ge2, hv_eq, hvd_le1]
      have hℓ_tn : ℓ ∣ t.num.natAbs := (hℓ_pr.dvd_iff_one_le_factorization ht_num_ne0).mpr htn_ge1
      exact hmem_pair (hsupp ℓ hℓ_pr (Or.inl hℓ_tn))
  have hsq2 : omegaSquarefull (a * b * c) ≤ 2 :=
    le_trans (Finset.card_le_card hsq_sub) Finset.card_le_two
  -- Bound `rad(a * b * c) ≤ 2 * d * r₁ * r₂`:
  set R₀ : ℕ := 2 * d * r₁ * r₂
  have hR₀_pos : 1 ≤ R₀ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hd) hr₁) hr₂
  have hrad_le_self : ∀ {m : ℕ}, 1 ≤ m → rad m ≤ m := by
    intro m hm
    have hfac := Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)
    calc rad m = ∏ p ∈ m.primeFactors, p ^ 1 := by simp [rad]
      _ ≤ ∏ p ∈ m.primeFactors, p ^ (m.factorization p) :=
          Finset.prod_le_prod fun p hp =>
            Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
              (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])))
      _ = m := hfac.symm
  have hrad_le_R₀ : rad (a * b * c) ≤ R₀ := by
    have hsub : (a * b * c).primeFactors ⊆ R₀.primeFactors := by
      intro ℓ hℓ
      have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
      have hℓ_abc : ℓ ∣ a * b * c := Nat.dvd_of_mem_primeFactors hℓ
      have hℓ_r12_dvd : ℓ = r₁ ∨ ℓ = r₂ → ℓ ∣ R₀ := by
        rintro (rfl | rfl)
        · exact ⟨2 * d * r₂, by dsimp only [R₀]; ring⟩
        · exact ⟨2 * d * r₁, by dsimp only [R₀]; ring⟩
      have hℓ_R₀ : ℓ ∣ R₀ := by
        rcases hℓ_pr.dvd_mul.mp hℓ_abc with hℓ_ab | hℓ_c
        · have hℓ_rhs : ℓ ∣ c ^ 2 * d * t.num.natAbs ^ p := by rw [← hdioph]; exact dvd_mul_of_dvd_left hℓ_ab _
          rcases hℓ_pr.dvd_mul.mp hℓ_rhs with hℓ_c2d | hℓ_tnp
          · rcases hℓ_pr.dvd_mul.mp hℓ_c2d with hℓ_c2 | hℓ_d
            · exact hℓ_r12_dvd (hprime_c_supp ℓ (Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_pr.dvd_of_dvd_pow hℓ_c2, by omega⟩))
            · exact dvd_trans hℓ_d ⟨2 * r₁ * r₂, by dsimp only [R₀]; ring⟩
          · exact hℓ_r12_dvd (hsupp ℓ hℓ_pr (Or.inl (hℓ_pr.dvd_of_dvd_pow hℓ_tnp)))
        · exact hℓ_r12_dvd (hprime_c_supp ℓ (Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_c, by omega⟩))
      exact Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_R₀, by omega⟩
    exact le_trans (Nat.le_of_dvd (rad_pos R₀) (Finset.prod_dvd_prod_of_subset _ _ _ hsub)) (hrad_le_self hR₀_pos)
  have hmain := unconditional_symmetric_polylog_abc_of_two_squarefull_primes ha hb hcop habc hsq2
  have hlogq : Real.log (q : ℝ) ≤ Real.log (c : ℝ) :=
    Real.log_le_log (by exact_mod_cast hq_pos) (by exact_mod_cast hq_le_c)
  have hlogR : Real.log (rad (a * b * c) : ℝ) ≤ Real.log (R₀ : ℝ) :=
    Real.log_le_log (by exact_mod_cast rad_pos (a * b * c)) (by exact_mod_cast hrad_le_R₀)
  have hlogR_nn : 0 ≤ Real.log (rad (a * b * c) : ℝ) := Real.log_nonneg (by exact_mod_cast rad_pos (a * b * c))
  have hpow_mono : (4 * (Real.log (rad (a * b * c) : ℝ) + 2)) ^ (7800 : ℕ) ≤
      (4 * (Real.log (R₀ : ℝ) + 2)) ^ (7800 : ℕ) :=
    pow_le_pow_left₀ (by linarith only [hlogR_nn]) (by linarith only [hlogR]) 7800
  calc Real.log (q : ℝ) ≤ Real.log (c : ℝ) := hlogq
    _ ≤ 4096 * (4 * (Real.log (rad (a * b * c) : ℝ) + 2)) ^ (7800 : ℕ) := hmain
    _ ≤ 4096 * (4 * (Real.log (R₀ : ℝ) + 2)) ^ (7800 : ℕ) :=
        mul_le_mul_of_nonneg_left hpow_mono (by norm_num)

/-! ## 제2부: 종수-2 CM 곡선 $C_{5, d}$의 실곱셈 $\mathbb{Z}[\frac{1+\sqrt{5}}{2}]$, 명시적 Mumford 좌표 및 황금비 Lucas 높이 법칙 -/

/-- 표준 Lucas 수열: $L_0 = 2,\ L_1 = 1,\ L_{n+2} = L_{n+1} + L_n$. -/
def lucasNum : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucasNum (n + 1) + lucasNum n

lemma lucasNum_zero : lucasNum 0 = 2 := rfl
lemma lucasNum_one : lucasNum 1 = 1 := rfl
lemma lucasNum_two : lucasNum 2 = 3 := rfl
lemma lucasNum_three : lucasNum 3 = 4 := rfl
lemma lucasNum_four : lucasNum 4 = 7 := rfl
lemma lucasNum_succ_succ (n : ℕ) : lucasNum (n + 2) = lucasNum (n + 1) + lucasNum n := rfl

lemma lucasNum_pos : ∀ n : ℕ, 1 ≤ lucasNum n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by rw [lucasNum_succ_succ]; have := lucasNum_pos (n + 1); omega

lemma lucasNum_even_ge_three : ∀ k : ℕ, 1 ≤ k → 3 ≤ lucasNum (2 * k)
  | 0, hk => by omega
  | 1, _ => by decide
  | k + 2, _ => by
      have hprev := lucasNum_even_ge_three (k + 1) (by omega)
      have hstep : 2 * (k + 2) = (2 * (k + 1) + 1) + 1 := by omega
      have hstep2 : 2 * (k + 1) + 1 = 2 * (k + 1) + 1 := rfl
      rw [show 2 * (k + 2) = (2 * (k + 1)) + 2 by omega, lucasNum_succ_succ]
      omega

/-- **정확한 Lucas–Cassini 항등식**: 모든 $n \in \mathbb{N}$에 대해
$$L_{n+1}^2 - L_n L_{n+2} = 5 \cdot (-1)^{n+1},$$
특히 모든 짝수 $n = 2 k$에서 $L_{2k+1}^2 + 5 = L_{2k} L_{2k+2}$! -/
theorem lucasNum_cassini (n : ℕ) :
    ((lucasNum (n + 1) : ℤ) ^ 2) - (lucasNum n : ℤ) * (lucasNum (n + 2) : ℤ) =
      5 * (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (lucasNum (n + 2) : ℤ) ^ 2 - (lucasNum (n + 1) : ℤ) * (lucasNum (n + 3) : ℤ) =
      5 * (-1 : ℤ) ^ (n + 2)
    have hrec : (lucasNum (n + 3) : ℤ) = (lucasNum (n + 2) : ℤ) + (lucasNum (n + 1) : ℤ) := by
      exact_mod_cast lucasNum_succ_succ (n + 1)
    have hrec2 : (lucasNum (n + 2) : ℤ) = (lucasNum (n + 1) : ℤ) + (lucasNum n : ℤ) := by
      exact_mod_cast lucasNum_succ_succ n
    rw [hrec, pow_succ]
    linear_combination -ih + (lucasNum (n + 2) : ℤ) * hrec2

lemma lucasNum_even_cassini (k : ℕ) :
    (lucasNum (2 * k + 1) : ℝ) ^ 2 + 5 = (lucasNum (2 * k) : ℝ) * (lucasNum (2 * k + 2) : ℝ) := by
  have hz := lucasNum_cassini (2 * k)
  have hneg : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  rw [hneg] at hz
  have hq : ((lucasNum (2 * k + 1) : ℝ) ^ 2) - (lucasNum (2 * k) : ℝ) * (lucasNum (2 * k + 2) : ℝ) = -5 := by
    exact_mod_cast hz
  linarith only [hq]

/-- **주 정리 96.5 (`cmQuintic_realMult_mumford_reduced` — 종수-2 CM 곡선 $C_{5, d}$의 명시적 실곱셈 Mumford 좌표)**:
원시 5제곱근 $\zeta$ ($\zeta^4 + \zeta^3 + \zeta^2 + \zeta + 1 = 0$)를 포함하는 임의의 체(또는 가환환) $K$에서
실곱셈 원소 $\phi := \zeta + \zeta^4$는 **황금비 방정식 $\phi^2 + \phi - 1 = 0$**을 만족하며,
곡선 $C_{5, d} : u^2 + 4 d t^5 = 1$ 위의 임의의 점 $(t_0, u_0)$에 대해 실곱셈 인자
$D_\phi = (\zeta t_0, u_0) + (\zeta^4 t_0, u_0) - 2\infty$의 Mumford 다항식
$$U_\phi(X) := X^2 - \phi t_0 X + t_0^2, \qquad V_\phi(X) := u_0$$
은:
1. $U_\phi(X) = (X - \zeta t_0)(X - \zeta^4 t_0)$,
2. $\phi^2 + \phi - 1 = 0$ (실곱셈 환 $\mathbb{Z}[\frac{1+\sqrt{5}}{2}]$ 생성!),
3. $U_\phi(X)$는 최고차항 계수가 $1$인 정확히 $2$차(= 종수 $g$) 다항식이며 $\deg V_\phi \le 0 < 2$,
4. **정확한 Mumford 곡선 가분성**:
   $$U_\phi(X) \;\Big|\; \bigl(V_\phi(X)^2 - (1 - 4 d X^5)\bigr)$$
   (명시적 3차 몫 다항식 $Q_\phi(X) = 4 d (X^3 + \phi t_0 X^2 + (\phi^2 - 1) t_0^2 X + (\phi^3 - 2\phi) t_0^3)$과 함께!). -/
theorem cmQuintic_realMult_mumford_reduced
    {K : Type*} [CommRing K] [Nontrivial K] {d ζ t₀ u₀ : K}
    (hcyclo : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)
    (hcurve : u₀ ^ 2 + 4 * d * t₀ ^ 5 = 1) :
    let phi : K := ζ + ζ ^ 4
    let U : K[X] := X ^ 2 - C (phi * t₀) * X + C (t₀ ^ 2)
    let V : K[X] := C u₀
    let f : K[X] := 1 - C (4 * d) * X ^ 5
    phi ^ 2 + phi - 1 = 0 ∧
    U = (X - C (ζ * t₀)) * (X - C (ζ ^ 4 * t₀)) ∧
    U.Monic ∧
    U.natDegree = 2 ∧
    U ∣ (V ^ 2 - f) := by
  intro phi U V f
  have hζ5_sub : ζ ^ 5 - 1 = 0 := by
    linear_combination (ζ - 1) * hcyclo
  have hphi_eq : phi ^ 2 + phi - 1 = 0 := by
    dsimp only [phi]
    linear_combination hcyclo + (ζ ^ 3 + 2) * hζ5_sub
  have hU_fac : U = (X - C (ζ * t₀)) * (X - C (ζ ^ 4 * t₀)) := by
    dsimp only [U, phi]
    have hprod : ζ * t₀ * (ζ ^ 4 * t₀) = t₀ ^ 2 := by
      linear_combination t₀ ^ 2 * hζ5_sub
    have hsum : ζ * t₀ + ζ ^ 4 * t₀ = (ζ + ζ ^ 4) * t₀ := by ring
    have hCmul : C (ζ * t₀ * (ζ ^ 4 * t₀)) = C (ζ * t₀) * C (ζ ^ 4 * t₀) := map_mul C _ _
    have hCadd : C (ζ * t₀ + ζ ^ 4 * t₀) = C (ζ * t₀) + C (ζ ^ 4 * t₀) := map_add C _ _
    calc X ^ 2 - C ((ζ + ζ ^ 4) * t₀) * X + C (t₀ ^ 2)
        = X ^ 2 - C (ζ * t₀ + ζ ^ 4 * t₀) * X + C (ζ * t₀ * (ζ ^ 4 * t₀)) := by rw [hsum, hprod]
      _ = (X - C (ζ * t₀)) * (X - C (ζ ^ 4 * t₀)) := by rw [hCadd, hCmul]; ring
  have hU_monic : U.Monic := by
    rw [hU_fac]
    exact (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)
  have hU_deg : U.natDegree = 2 := by
    rw [hU_fac, Polynomial.natDegree_mul' (by
          rw [(Polynomial.monic_X_sub_C _).leadingCoeff, (Polynomial.monic_X_sub_C _).leadingCoeff, mul_one]
          exact one_ne_zero),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hU_dvd : U ∣ (V ^ 2 - f) := by
    refine ⟨C (4 * d) * (X ^ 3 + C (phi * t₀) * X ^ 2 - C (phi * t₀ ^ 2) * X - C (t₀ ^ 3)), ?_⟩
    have hV2_f : V ^ 2 - f = C (4 * d) * (X ^ 5 - C (t₀ ^ 5)) := by
      dsimp only [V, f]
      have h1 : u₀ ^ 2 - 1 = -(4 * d * t₀ ^ 5) := by linear_combination hcurve
      calc C u₀ ^ 2 - (1 - C (4 * d) * X ^ 5)
          = C (u₀ ^ 2 - 1) + C (4 * d) * X ^ 5 := by rw [← map_pow, map_sub, map_one]; ring
        _ = C (-(4 * d * t₀ ^ 5)) + C (4 * d) * X ^ 5 := by rw [h1]
        _ = C (4 * d) * (X ^ 5 - C (t₀ ^ 5)) := by rw [map_neg, map_mul]; ring
    rw [hV2_f]
    have hfac5 : X ^ 5 - C (t₀ ^ 5) = U * (X ^ 3 + C (phi * t₀) * X ^ 2 - C (phi * t₀ ^ 2) * X - C (t₀ ^ 3)) := by
      dsimp only [U]
      have heq1 : C (phi * t₀) * C (phi * t₀) = C (phi ^ 2 * t₀ ^ 2) := by rw [← map_mul]; congr 1; ring
      have heq2 : C (phi * t₀) * C (phi * t₀ ^ 2) = C (phi ^ 2 * t₀ ^ 3) := by rw [← map_mul]; congr 1; ring
      have heq3 : C (phi * t₀) * C (t₀ ^ 3) = C (phi * t₀ ^ 4) := by rw [← map_mul]; congr 1; ring
      have heq4 : C (t₀ ^ 2) * C (phi * t₀) = C (phi * t₀ ^ 3) := by rw [← map_mul]; congr 1; ring
      have heq5 : C (t₀ ^ 2) * C (phi * t₀ ^ 2) = C (phi * t₀ ^ 4) := by rw [← map_mul]; congr 1; ring
      have heq6 : C (t₀ ^ 2) * C (t₀ ^ 3) = C (t₀ ^ 5) := by rw [← map_mul]; congr 1; ring
      have hrel1 : C (phi ^ 2 * t₀ ^ 2) + C (phi * t₀ ^ 2) - C (t₀ ^ 2) = (0 : K[X]) := by
        rw [← map_add, ← map_sub, show phi ^ 2 * t₀ ^ 2 + phi * t₀ ^ 2 - t₀ ^ 2 = (phi ^ 2 + phi - 1) * t₀ ^ 2 by ring,
            hphi_eq, zero_mul, map_zero]
      have hrel2 : C (phi ^ 2 * t₀ ^ 3) + C (phi * t₀ ^ 3) - C (t₀ ^ 3) = (0 : K[X]) := by
        rw [← map_add, ← map_sub, show phi ^ 2 * t₀ ^ 3 + phi * t₀ ^ 3 - t₀ ^ 3 = (phi ^ 2 + phi - 1) * t₀ ^ 3 by ring,
            hphi_eq, zero_mul, map_zero]
      linear_combination X ^ 3 * hrel1 - X ^ 2 * hrel2
        + X ^ 3 * heq1 - X ^ 2 * heq2 - X * heq3 - X ^ 2 * heq4 + X * heq5 + heq6
    rw [hfac5]; ring
  exact ⟨hphi_eq, hU_fac, hU_monic, hU_deg, hU_dvd⟩

/-- **주 정리 96.6 (`cmQuintic_cm_height_gram_and_lucas_law` — 종수-2 CM 야코비안의 정확한 계수-4/계수-2 Néron–Tate 높이 격자 & 황금비 Lucas 높이 법칙)**:
실내적(또는 대칭 쌍선형 Néron–Tate 높이 쌍) `B : V → V → ℝ`를 갖춘 실벡터공간 $V$ 위의
위수 5 등거리 선형 사상 $\zeta : V \to_{\mathbb{R}} V$ ($\zeta^5 = \mathrm{id}$, $1 + \zeta + \zeta^2 + \zeta^3 + \zeta^4 = 0$)와
Galois-대칭점 $P \in V$ ($\langle P, \zeta P \rangle = \langle P, \zeta^2 P \rangle = \langle P, \zeta^3 P \rangle = \langle P, \zeta^4 P \rangle$)에 대해,
실곱셈 황금비 단원 $\psi := I + \zeta + \zeta^4$를 정의하면 ($\psi^2 = \psi + I$):
1. **정확한 비대각 높이 쌍**: $\langle P, \zeta^j P \rangle = -\frac{1}{4}\|P\|^2$ ($j = 1, 2, 3, 4$),
2. **계수-4 CM Gram 행렬식 (4차원 regulator)**: $\det(\langle \zeta^i P, \zeta^j P \rangle)_{0 \le i,j < 4} = \frac{125}{256} \|P\|^8$,
3. **계수-2 $\mathbb{Q}(\sqrt{5})$-실곱셈 Gram 행렬식**: $\det\begin{pmatrix} \|P\|^2 & \langle P, \psi P \rangle \\ \langle \psi P, P \rangle & \|\psi P\|^2 \end{pmatrix} = \frac{5}{4} \|P\|^4$,
4. **정확한 황금비 Lucas 높이 성장 법칙**: 모든 $k \in \mathbb{N}$에 대해
   $$\|\psi^k P\|^2 = \frac{L_{2k}}{2}\|P\|^2, \qquad \langle \psi^k P, \psi^{k+1} P \rangle = \frac{L_{2k+1}}{2}\|P\|^2!$$ -/
theorem cmQuintic_cm_height_gram_and_lucas_law
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V)
    (hB_symm : ∀ x y : V, B x y = B y x)
    (ζ : V →ₗ[ℝ] V)
    (hζ_iso : ∀ x y : V, B (ζ x) (ζ y) = B x y)
    (hζ_cyclo : ∀ x : V, x + ζ x + ζ (ζ x) + ζ (ζ (ζ x)) + ζ (ζ (ζ (ζ x))) = 0)
    (P : V)
    (hgal : B P (ζ P) = B P (ζ (ζ P)) ∧ B P (ζ P) = B P (ζ (ζ (ζ P))) ∧ B P (ζ P) = B P (ζ (ζ (ζ (ζ P))))) :
    let hP : ℝ := B P P
    let ψ : V →ₗ[ℝ] V := LinearMap.id + ζ + (ζ ^ 4)
    (B P (ζ P) = -(1 / 4 : ℝ) * hP) ∧
    (Matrix.of (fun i j : Fin 4 => B ((ζ ^ i.val) P) ((ζ ^ j.val) P))).det = (125 / 256 : ℝ) * hP ^ 4 ∧
    (B P P * B (ψ P) (ψ P) - B P (ψ P) * B (ψ P) P = (5 / 4 : ℝ) * hP ^ 2) ∧
    (∀ k : ℕ,
      B ((ψ ^ k) P) ((ψ ^ k) P) = ((lucasNum (2 * k) : ℝ) / 2) * hP ∧
      B ((ψ ^ k) P) ((ψ ^ (k + 1)) P) = ((lucasNum (2 * k + 1) : ℝ) / 2) * hP) := by
  intro hP ψ
  have hpow_succ' : ∀ (f : V →ₗ[ℝ] V) (m : ℕ) (x : V), (f ^ (m + 1)) x = f ((f ^ m) x) :=
    fun f m x => by rw [pow_succ' f m]; rfl
  have hpow_add_apply : ∀ (f : V →ₗ[ℝ] V) (a b : ℕ) (x : V), (f ^ (a + b)) x = (f ^ a) ((f ^ b) x) :=
    fun f a b x => by rw [pow_add]; rfl
  have hζ4_apply : ∀ x : V, (ζ ^ 4) x = ζ (ζ (ζ (ζ x))) := fun x => by
    simp only [hpow_succ', pow_zero, one_apply_eq_self]
  have hζ5_apply : ∀ x : V, (ζ ^ 5) x = ζ (ζ (ζ (ζ (ζ x)))) := fun x => by
    simp only [hpow_succ', pow_zero, one_apply_eq_self]
  -- Power helper `ζ^5 = 1`:
  have hζ5 : ∀ x : V, (ζ ^ 5) x = x := by
    intro x
    have h1 := hζ_cyclo x
    have h2 := hζ_cyclo (ζ x)
    rw [hζ5_apply]
    have hsub : ζ x + ζ (ζ x) + ζ (ζ (ζ x)) + ζ (ζ (ζ (ζ x))) + ζ (ζ (ζ (ζ (ζ x)))) -
        (x + ζ x + ζ (ζ x) + ζ (ζ (ζ x)) + ζ (ζ (ζ (ζ x)))) = 0 := by rw [h2, h1, sub_self]
    have hzero : ζ x + ζ (ζ x) + ζ (ζ (ζ x)) + ζ (ζ (ζ (ζ x))) + ζ (ζ (ζ (ζ (ζ x)))) -
        (x + ζ x + ζ (ζ x) + ζ (ζ (ζ x)) + ζ (ζ (ζ (ζ x)))) = ζ (ζ (ζ (ζ (ζ x)))) - x := by abel
    rw [hzero] at hsub
    exact sub_eq_zero.mp hsub
  have hζ_iso_pow : ∀ (m : ℕ) (x y : V), B ((ζ ^ m) x) ((ζ ^ m) y) = B x y := by
    intro m
    induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro x y
      rw [hpow_succ', hpow_succ', hζ_iso, ih]
  -- 1. Exact off-diagonal pairing `B P (ζ P) = -hP / 4`:
  have hoff : B P (ζ P) = -(1 / 4 : ℝ) * hP := by
    have h0 : B P (P + ζ P + ζ (ζ P) + ζ (ζ (ζ P)) + ζ (ζ (ζ (ζ P)))) = 0 := by
      rw [hζ_cyclo P, map_zero]
    simp only [map_add] at h0
    rcases hgal with ⟨h12, h13, h14⟩
    dsimp only [hP]
    linarith only [h0, h12, h13, h14]
  have hpair_all : ∀ i j : Fin 4, B ((ζ ^ i.val) P) ((ζ ^ j.val) P) =
      if i = j then hP else -(1 / 4 : ℝ) * hP := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; exact hζ_iso_pow i.val P P
    · simp only [hij, ↓reduceIte]
      have hdiff : ∀ d : ℕ, 1 ≤ d → d ≤ 3 → B P ((ζ ^ d) P) = -(1 / 4 : ℝ) * hP := by
        intro d hd1 hd3
        rcases hgal with ⟨h12, h13, _⟩
        interval_cases d
        · simpa [pow_one] using hoff
        · rw [hpow_succ', pow_one]; exact h12.symm.trans hoff
        · rw [hpow_succ', hpow_succ', pow_one]; exact h13.symm.trans hoff
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have hsub : j.val = i.val + (j.val - i.val) := by omega
        rw [hsub, hpow_add_apply, hζ_iso_pow]
        exact hdiff (j.val - i.val) (by omega) (by omega)
      · rw [hB_symm]
        have hsub : i.val = j.val + (i.val - j.val) := by omega
        rw [hsub, hpow_add_apply, hζ_iso_pow]
        exact hdiff (i.val - j.val) (by omega) (by omega)
  -- 2. Exact 4x4 Gram determinant = (125/256) * hP^4 via explicit row-0 cofactor expansion (`det_succ_row_zero`):
  have hdet4 : (Matrix.of (fun i j : Fin 4 => B ((ζ ^ i.val) P) ((ζ ^ j.val) P))).det = (125 / 256 : ℝ) * hP ^ 4 := by
    let M0 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = j then (1 : ℝ) else -(1 / 4 : ℝ)
    have hM0_det : M0.det = (125 / 256 : ℝ) := by
      simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
        Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        Fin.succAbove_zero, M0, Matrix.of_apply]
      norm_num [Fin.succAbove]
    have hmat_eq : Matrix.of (fun i j : Fin 4 => B ((ζ ^ i.val) P) ((ζ ^ j.val) P)) = hP • M0 := by
      ext i j
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, M0]
      rw [hpair_all i j]
      split_ifs <;> ring
    rw [hmat_eq, Matrix.det_smul, Fintype.card_fin, hM0_det]
    ring
  -- 3. `ψ^2 = ψ + id` and exact 2x2 Gram matrix for `(P, ψ P)`:
  have hψ_eval : ∀ y : V, ψ y = y + ζ y + ζ (ζ (ζ (ζ y))) := fun y => by
    dsimp only [ψ]; simp only [LinearMap.add_apply, LinearMap.id_apply, hζ4_apply]
  have hψ_sq : ∀ x : V, ψ (ψ x) = ψ x + x := by
    intro x
    have h5a : ζ (ζ (ζ (ζ (ζ x)))) = x := by rw [← hζ5_apply]; exact hζ5 x
    rw [hψ_eval (ψ x), hψ_eval x]
    simp only [map_add]
    rw [h5a]
    have hc := hζ_cyclo x
    have hgoal : (x + ζ x + ζ (ζ (ζ (ζ x)))) + (ζ x + ζ (ζ x) + x) + (ζ (ζ (ζ (ζ x))) + x + ζ (ζ (ζ x))) -
        ((x + ζ x + ζ (ζ (ζ (ζ x)))) + x) = x + ζ x + ζ (ζ x) + ζ (ζ (ζ x)) + ζ (ζ (ζ (ζ x))) := by abel
    exact sub_eq_zero.mp (hgoal.trans hc)
  have hB_P_ψP : B P (ψ P) = (1 / 2 : ℝ) * hP := by
    rw [hψ_eval P, map_add, map_add]
    rcases hgal with ⟨_, _, h14⟩
    dsimp only [hP]
    linarith only [hoff, h14]
  have hB_ψP_ψP : B (ψ P) (ψ P) = (3 / 2 : ℝ) * hP := by
    rw [hψ_eval P]
    simp only [map_add, LinearMap.add_apply]
    have h11 : B (ζ P) (ζ P) = hP := hζ_iso P P
    have h44 : B (ζ (ζ (ζ (ζ P)))) (ζ (ζ (ζ (ζ P)))) = hP := by rw [← hζ4_apply]; exact hζ_iso_pow 4 P P
    have h14_pair : B (ζ P) (ζ (ζ (ζ (ζ P)))) = -(1 / 4 : ℝ) * hP := by
      have h := hζ_iso P (ζ (ζ (ζ P)))
      rw [h]; exact hgal.2.1.symm.trans hoff
    have h41_pair : B (ζ (ζ (ζ (ζ P)))) (ζ P) = -(1 / 4 : ℝ) * hP := by
      rw [hB_symm]; exact h14_pair
    have h04 : B P (ζ (ζ (ζ (ζ P)))) = -(1 / 4 : ℝ) * hP := hgal.2.2.symm.trans hoff
    have h40 : B (ζ (ζ (ζ (ζ P)))) P = -(1 / 4 : ℝ) * hP := by rw [hB_symm]; exact h04
    have h10 : B (ζ P) P = -(1 / 4 : ℝ) * hP := by rw [hB_symm]; exact hoff
    dsimp only [hP]
    linarith only [hoff, h11, h44, h14_pair, h41_pair, h04, h40, h10]
  have hdet2 : B P P * B (ψ P) (ψ P) - B P (ψ P) * B (ψ P) P = (5 / 4 : ℝ) * hP ^ 2 := by
    rw [hB_symm (ψ P) P, hB_P_ψP, hB_ψP_ψP]; dsimp only [hP]; ring
  -- 4. Exact Golden-Ratio Lucas Height Law by induction on `k`!
  have hψ_selfadj : ∀ x y : V, B (ψ x) y = B x (ψ y) := by
    intro x y
    have hζ_adj : B (ζ x) y = B x (ζ (ζ (ζ (ζ y)))) := by
      have hy5 : ζ (ζ (ζ (ζ (ζ y)))) = y := by rw [← hζ5_apply]; exact hζ5 y
      calc B (ζ x) y = B (ζ x) (ζ (ζ (ζ (ζ (ζ y))))) := by rw [hy5]
        _ = B x (ζ (ζ (ζ (ζ y)))) := hζ_iso x _
    have hζ4_adj : B (ζ (ζ (ζ (ζ x)))) y = B x (ζ y) := by
      have hy5 : (ζ ^ 4) (ζ y) = y := by
        rw [show (ζ ^ 4) (ζ y) = (ζ ^ 5) y from (hpow_succ' ζ 4 y).symm |> fun _ => by rw [pow_succ]; rfl]
        exact hζ5 y
      calc B (ζ (ζ (ζ (ζ x)))) y = B ((ζ ^ 4) x) ((ζ ^ 4) (ζ y)) := by rw [hζ4_apply, hy5]
        _ = B x (ζ y) := hζ_iso_pow 4 x (ζ y)
    rw [hψ_eval x, hψ_eval y]
    simp only [map_add, LinearMap.add_apply]
    linarith only [hζ_adj, hζ4_adj]
  have hlucas_linear : ∀ m : ℕ, B P ((ψ ^ m) P) = ((lucasNum m : ℝ) / 2) * hP := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      match m with
      | 0 => simp [lucasNum_zero, hP]
      | 1 => simp [lucasNum_one, hB_P_ψP]
      | n + 2 =>
        have hstep : (ψ ^ (n + 2)) P = (ψ ^ (n + 1)) P + (ψ ^ n) P := by
          rw [hpow_succ' ψ (n + 1) P, hpow_succ' ψ n P, hψ_sq]
        rw [hstep, map_add, ih (n + 1) (by omega), ih n (by omega), lucasNum_succ_succ]
        push_cast; ring
  have hψ_pow_adj : ∀ (k m : ℕ), B ((ψ ^ k) P) ((ψ ^ m) P) = B P ((ψ ^ (k + m)) P) := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [hpow_succ' ψ k P, hψ_selfadj, ← hpow_succ' ψ m P, ih (m + 1), show k + (m + 1) = k + 1 + m by omega]
  have hlucas_law : ∀ k : ℕ,
      B ((ψ ^ k) P) ((ψ ^ k) P) = ((lucasNum (2 * k) : ℝ) / 2) * hP ∧
      B ((ψ ^ k) P) ((ψ ^ (k + 1)) P) = ((lucasNum (2 * k + 1) : ℝ) / 2) * hP := by
    intro k
    constructor
    · rw [hψ_pow_adj k k, show k + k = 2 * k by omega, hlucas_linear]
    · rw [hψ_pow_adj k (k + 1), show k + (k + 1) = 2 * k + 1 by omega, hlucas_linear]
  exact ⟨hoff, hdet4, hdet2, hlucas_law⟩

/-- **따름정리 96.7 (`cmQuintic_realMult_vojta_cone_alignment` — 황금비 실곱셈 궤도의 Vojta 금지 원뿔 함입 정리)**:
정리 96.6의 조건 하에 $\|P\|^2 = B(P, P) > 0$인 비비틀림 점 $P$에 대해, 모든 $k \ge 1$에서:
$$\cos^2 \angle(\psi^k P, \psi^{k+1} P)
  = \frac{\langle \psi^k P, \psi^{k+1} P \rangle^2}{\|\psi^k P\|^2 \cdot \|\psi^{k+1} P\|^2}
  = 1 - \frac{5}{L_{2k} L_{2k+2}}
  \ge \frac{16}{21}
  > \frac{1}{2} = \frac{1}{g}!$$
즉, 실곱셈 궤도 $\{\psi^k P\}_{k \ge 1}$는 $k = 1$부터 이미 Vojta의 종수-2 금지 원뿔($\cos\angle > 1/\sqrt{2}$)
내부에 엄밀히 진입하여 $1$로 지수 수렴한다! -/
theorem cmQuintic_realMult_vojta_cone_alignment
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V)
    (hB_symm : ∀ x y : V, B x y = B y x)
    (ζ : V →ₗ[ℝ] V)
    (hζ_iso : ∀ x y : V, B (ζ x) (ζ y) = B x y)
    (hζ_cyclo : ∀ x : V, x + ζ x + ζ (ζ x) + ζ (ζ (ζ x)) + ζ (ζ (ζ (ζ x))) = 0)
    (P : V) (hP_pos : 0 < B P P)
    (hgal : B P (ζ P) = B P (ζ (ζ P)) ∧ B P (ζ P) = B P (ζ (ζ (ζ P))) ∧ B P (ζ P) = B P (ζ (ζ (ζ (ζ P)))))
    (k : ℕ) (hk : 1 ≤ k) :
    let ψ : V →ₗ[ℝ] V := LinearMap.id + ζ + (ζ ^ 4)
    (B ((ψ ^ k) P) ((ψ ^ (k + 1)) P)) ^ 2 / (B ((ψ ^ k) P) ((ψ ^ k) P) * B ((ψ ^ (k + 1)) P) ((ψ ^ (k + 1)) P)) =
      1 - 5 / ((lucasNum (2 * k) : ℝ) * (lucasNum (2 * k + 2) : ℝ)) ∧
    (1 / 2 : ℝ) < (B ((ψ ^ k) P) ((ψ ^ (k + 1)) P)) ^ 2 /
      (B ((ψ ^ k) P) ((ψ ^ k) P) * B ((ψ ^ (k + 1)) P) ((ψ ^ (k + 1)) P)) := by
  intro ψ
  have hlaw := (cmQuintic_cm_height_gram_and_lucas_law B hB_symm ζ hζ_iso hζ_cyclo P hgal).2.2.2
  have hk_eq := hlaw k
  have hk1_eq := hlaw (k + 1)
  have h2k_pos : (0 : ℝ) < (lucasNum (2 * k) : ℝ) := by exact_mod_cast lucasNum_pos (2 * k)
  have h2k2_pos : (0 : ℝ) < (lucasNum (2 * k + 2) : ℝ) := by exact_mod_cast lucasNum_pos (2 * k + 2)
  have hcass := lucasNum_even_cassini k
  have hcos_eq :
      (B ((ψ ^ k) P) ((ψ ^ (k + 1)) P)) ^ 2 / (B ((ψ ^ k) P) ((ψ ^ k) P) * B ((ψ ^ (k + 1)) P) ((ψ ^ (k + 1)) P)) =
      1 - 5 / ((lucasNum (2 * k) : ℝ) * (lucasNum (2 * k + 2) : ℝ)) := by
    dsimp only [ψ]
    rw [hk_eq.2, hk_eq.1, hk1_eq.1, show 2 * (k + 1) = 2 * k + 2 by omega]
    have hPne : B P P ≠ 0 := hP_pos.ne'
    have hnum : (lucasNum (2 * k + 1) : ℝ) ^ 2 = (lucasNum (2 * k) : ℝ) * (lucasNum (2 * k + 2) : ℝ) - 5 := by
      linarith only [hcass]
    field_simp [hPne, h2k_pos.ne', h2k2_pos.ne']
    nlinarith only [hnum]
  refine ⟨hcos_eq, ?_⟩
  rw [hcos_eq]
  have hL2k_ge3 : (3 : ℝ) ≤ (lucasNum (2 * k) : ℝ) := by exact_mod_cast lucasNum_even_ge_three k hk
  have hL2k2_ge7 : (7 : ℝ) ≤ (lucasNum (2 * k + 2) : ℝ) := by
    have h1 : 3 ≤ lucasNum (2 * k) := lucasNum_even_ge_three k hk
    have h2 : 1 ≤ lucasNum (2 * k - 1) := lucasNum_pos (2 * k - 1)
    have hstep1 : 2 * k + 1 = (2 * k - 1) + 2 := by omega
    have hL2k1 : 4 ≤ lucasNum (2 * k + 1) := by
      rw [hstep1, lucasNum_succ_succ, show 2 * k - 1 + 1 = 2 * k by omega]; omega
    rw [lucasNum_succ_succ]
    exact_mod_cast (by omega : 7 ≤ lucasNum (2 * k + 1) + lucasNum (2 * k))
  have hprod_ge21 : (21 : ℝ) ≤ (lucasNum (2 * k) : ℝ) * (lucasNum (2 * k + 2) : ℝ) := by
    nlinarith only [hL2k_ge3, hL2k2_ge7]
  have h5div : 5 / ((lucasNum (2 * k) : ℝ) * (lucasNum (2 * k + 2) : ℝ)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hprod_ge21]
  linarith only [h5div]

end OrderStatisticTwoPrimeCollapseAndGenusTwoRealMultiplication

end AbcResearch
