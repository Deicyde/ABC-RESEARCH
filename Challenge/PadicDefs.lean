import Mathlib

/-!
The two definitions that the statement of `AbcResearch.padic_n_log_baker` in `Challenge.lean`
uses, copied from `AbcResearch/Baker/PadicNLogBaker.lean`.

They are in a file of their own because the repository does not have them in the same file as
`bakerNLogExpr`. When two definitions in one file need the same helper proof, Lean makes it once
and names it after the first, so in a single challenge file `padicBakerNLogExpr` would use
`bakerNLogExpr._proof_1` where the repository's uses `padicBakerNLogExpr._proof_1`, and
Comparator would report the two definitions as different.
-/

namespace AbcResearch

-- AbcResearch/Baker/PadicNLogBaker.lean
def padicExp (p : ℕ) : ℕ :=
  if p = 2 then 4 else p * p * (p - 1)

-- AbcResearch/Baker/PadicNLogBaker.lean
noncomputable def padicBakerNLogExpr {n : ℕ} (p : ℕ) (q : Fin n → ℕ) (B : ℕ) : ℝ :=
  let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
  let Ω_Q : ℝ := ((padicExp p : ℕ) : ℝ) ^ n * Ω
  let W : ℝ := Real.log ((B : ℝ) + 2) + Real.log (Ω_Q + 2) + 4
  (2 : ℝ) ^ (22 * n * n + 80 * n) * (n : ℝ) ^ (8 * n * n + 14 * n) *
    Ω_Q ^ (2 * n + 1) * W ^ (2 * n * n + 5 * n + 6)

end AbcResearch
