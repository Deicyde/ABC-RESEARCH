import Mathlib
import Challenge.PadicDefs

/-!
# Challenge file for `lake comparator`

Ten of the theorems that `AbcResearch/AxiomAudit.lean` checks, with `sorry` in place of each
proof. The three it leaves out (`cyclic_ideal_slab_injectivity`,
`slab_height_determinant_inequality`, `cartesian_tuple_sqrt_log_abc_bound`) are steps of the
slab argument, not final results.

Every statement and definition is copied unchanged from the file named above it. This file
imports only Mathlib and `Challenge.PadicDefs`, and nothing imports it. `comparator.json` lists
the theorems. `lake comparator` checks that `AbcResearch.AxiomAudit` proves exactly these
statements, with no axioms other than `propext`, `Quot.sound` and `Classical.choice`.
-/

namespace AbcResearch

/-! ## `a + b = c` -/

-- AbcResearch/Slab/CyclicIdealFatPointAndSingleLog3Abc.lean
theorem unconditional_global_single_log3_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let R : ℝ := ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ)
        let log2R : ℝ := Real.log (max 3 (Real.log R))
        let log3R : ℝ := Real.log (max 3 log2R)
        Real.log (c : ℝ) ≤ Real.exp (C * (Real.log R * log3R / log2R)) := sorry

/-! ## Linear forms in logarithms of primes -/

-- AbcResearch/Baker/ArchimedeanNLogBaker.lean
noncomputable def bakerNLogExpr {n : ℕ} (q : Fin n → ℕ) (B : ℕ) : ℝ :=
  let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
  (2 : ℝ) ^ (2 * n * n + 30 * n) * (n : ℝ) ^ (4 * n + 8) * Ω *
    (Real.log ((B : ℝ) + 2) + Real.log (Ω + 2) + 4) ^ (n + 5)

-- AbcResearch/Baker/ArchimedeanNLogBaker.lean
theorem archimedean_n_log_baker {n : ℕ} (hn : 2 ≤ n)
    {q : Fin n → ℕ} (hinj : Function.Injective q) (hprime : ∀ i, (q i).Prime)
    {b : Fin n → ℤ} {B : ℕ} (hB : 1 ≤ B)
    (hb_ne : ∃ i : Fin n, b i ≠ 0) (hb_le : ∀ i, |b i| ≤ (B : ℤ)) :
    Real.exp (-bakerNLogExpr q B) ≤
      |∑ i : Fin n, (b i : ℝ) * Real.log (q i : ℝ)| := sorry

-- AbcResearch/Baker/PadicNLogBaker.lean
theorem padic_n_log_baker {n : ℕ} (hn : 2 ≤ n) {p : ℕ} (hp : p.Prime)
    {q : Fin n → ℕ} (hinj : Function.Injective q) (hprime : ∀ i, (q i).Prime)
    (hndvd : ∀ i, ¬ p ∣ q i)
    {u v : Fin n → ℕ} {B : ℕ} (hB : 1 ≤ B)
    (hu : ∀ i, u i ≤ B) (hv : ∀ i, v i ≤ B)
    (hne : (∏ i : Fin n, q i ^ (u i)) ≠ ∏ i : Fin n, q i ^ (v i)) :
    (padicValInt p ((∏ i : Fin n, (q i : ℤ) ^ (u i)) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) : ℝ) ≤
      padicBakerNLogExpr p q B + 2 * Real.log ((B : ℝ) + 2) + 2 := sorry

-- AbcResearch/Baker/CExpArchimedeanBaker.lean
theorem c_exp_archimedean_n_log_baker {n : ℕ} (hn : 1 ≤ n)
    {q : Fin n → ℕ} (hprime : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    {b : Fin n → ℤ} (hb_ne : b ≠ 0) :
    let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
    let B : ℕ := max 1 (Finset.univ.sup fun i : Fin n => (b i).natAbs)
    let W : ℝ := Real.log (Ω * (B : ℝ) + 2) + (n : ℝ) + 2
    Real.exp (-((2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        Ω * W ^ 3)) ≤ |∑ i : Fin n, (b i : ℝ) * Real.log (q i : ℝ)| := sorry

-- AbcResearch/Baker/CExpPadicBaker.lean
theorem c_exp_padic_n_log_baker {n p V : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    {q : Fin n → ℕ} (hprime : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (hq_p : ∀ i, ¬ p ∣ q i)
    {u v : Fin n → ℕ} (huv : u ≠ v)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i))) :
    let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
    let B : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
    let W : ℝ := Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2
    (V : ℝ) * Real.log (p : ℝ) ≤
      (2 : ℝ) ^ (255 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := sorry

-- AbcResearch/Baker/PrimitiveBaseCExpArchimedeanBaker.lean
def PrimitiveNat (m : ℕ) : Prop :=
  2 ≤ m ∧ ∀ ℓ : ℕ, ℓ.Prime → ∃ p ∈ m.primeFactors, ¬ ℓ ∣ m.factorization p

-- AbcResearch/Baker/PrimitiveBaseCExpArchimedeanBaker.lean
theorem c_exp_archimedean_n_log_baker_primitive {n : ℕ} (hn : 1 ≤ n)
    {q : Fin n → ℕ} (hq_prim : ∀ i, PrimitiveNat (q i))
    (hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j))
    {b : Fin n → ℤ} (hb_ne : b ≠ 0) :
    let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
    let B : ℕ := max 1 (Finset.univ.sup fun i : Fin n => (b i).natAbs)
    let W : ℝ := Real.log (Ω * (B : ℝ) + 2) + (n : ℝ) + 2
    Real.exp (-((2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        Ω * W ^ 3)) ≤ |∑ i : Fin n, (b i : ℝ) * Real.log (q i : ℝ)| := sorry

-- AbcResearch/Baker/PrimitiveBaseCExpPadicBaker.lean
theorem c_exp_padic_n_log_baker_primitive {n p V : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    {q : Fin n → ℕ} (hq_prim : ∀ i, PrimitiveNat (q i))
    (hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (hq_p : ∀ i, ¬ p ∣ q i)
    {u v : Fin n → ℕ} (huv : u ≠ v)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i))) :
    let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
    let B : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
    let W : ℝ := Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2
    (V : ℝ) * Real.log (p : ℝ) ≤
      (2 : ℝ) ^ (255 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := sorry

end AbcResearch

/-! ## Padé approximation -/

namespace AbcResearch.GaussChudnovskyEffectiveIrrationalityAndZeroBakerThueAbc

-- AbcResearch/Pade/GaussChudnovskyEffectiveIrrationalityAndZeroBakerThueAbc.lean
noncomputable def chudnovskyBase (n : ℕ) : ℝ :=
  (n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))

-- AbcResearch/Pade/GaussChudnovskyEffectiveIrrationalityAndZeroBakerThueAbc.lean
theorem effective_gauss_baker_chudnovsky_irrationality_measure
    {n b k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkb : 2 * k ≤ b)
    (hA_gt1 : 1 < (2 * ((b : ℝ) - (k : ℝ)) ^ 2) / (chudnovskyBase n * (b : ℝ) * (k : ℝ) ^ 2))
    (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    let Δ : ℝ := chudnovskyBase n
    let A : ℝ := (2 * ((b : ℝ) - (k : ℝ)) ^ 2) / (Δ * (b : ℝ) * (k : ℝ) ^ 2)
    let B : ℝ := 4 * Δ * (b : ℝ)
    let μ : ℝ := Real.log B / Real.log A
    1 / (2 * B ^ 2 * (6 : ℝ) ^ μ) * (q : ℝ) ^ (-μ) ≤
      |(q : ℝ) * (1 - (k : ℝ) / (b : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) - (p : ℝ)| := sorry

end AbcResearch.GaussChudnovskyEffectiveIrrationalityAndZeroBakerThueAbc

namespace AbcResearch.HermiteRickertSimultaneousPadeAndZeroBakerPellElliptic

open AbcResearch.GaussChudnovskyEffectiveIrrationalityAndZeroBakerThueAbc

-- AbcResearch/Pade/HermiteRickertSimultaneousPadeAndZeroBakerPellElliptic.lean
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
      1 < A ∧ Real.log B / Real.log A < 1) := sorry

end AbcResearch.HermiteRickertSimultaneousPadeAndZeroBakerPellElliptic

namespace AbcResearch.MahlerChudnovskyMultiPlacePadeAndZeroBakerThueAbc

open AbcResearch.GaussChudnovskyEffectiveIrrationalityAndZeroBakerThueAbc

-- AbcResearch/Pade/MahlerChudnovskyMultiPlacePadeAndZeroBakerThueAbc.lean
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
          (2 * Real.log (M : ℝ) / Real.log A_p)) := sorry

end AbcResearch.MahlerChudnovskyMultiPlacePadeAndZeroBakerThueAbc
