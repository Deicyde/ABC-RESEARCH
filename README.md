# ABC-RESEARCH

[![Lean Action CI](https://github.com/Miyamoto-Renya/ABC-RESEARCH/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/Miyamoto-Renya/ABC-RESEARCH/actions/workflows/lean_action_ci.yml)
[![Blueprint](https://github.com/Miyamoto-Renya/ABC-RESEARCH/actions/workflows/blueprint.yml/badge.svg)](https://github.com/Miyamoto-Renya/ABC-RESEARCH/actions/workflows/blueprint.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

A **Lean 4 / Mathlib** formalization of:
1. **Unconditional Effective Baker's Theorem** (both Archimedean and $p$-adic linear forms in $n$ logarithms, with single-exponential $C^n$ dependence and no $(\log B)^n$ factor, extended to arbitrary primitive/squarefree bases),
2. **Unconditional Global Subexponential `abc` Bounds** via a pure algebraic **Cyclic Ideal Slab & Cartesian Fat-Point Engine**, culminating in
   $$\log c \le \exp\!\left(C \cdot \frac{\log R \cdot \log_3 R}{\log_2 R}\right) \qquad (R = \operatorname{rad}(abc)),$$
3. **Zero-Baker Effective Padé Approximations** (Gauss–Chudnovsky, Hermite–Rickert simultaneous Padé, Mahler multi-place Padé), and
4. **Arithmetic-Geometric & Structural Bridges** (Frey minimal models & AGM isogenies, CM hyperelliptic twists $C_{p,d}$, superspecial Coleman–Chabauty, genus-2 Kummer surfaces, and structural obstruction theorems).

All flagship theorems are proved **unconditionally from `import Mathlib` alone**, with **`0 sorry`, `0 admit`, and `0 custom axiom`** (only standard Lean 4 axioms: `propext`, `Classical.choice`, `Quot.sound`).

---

## Flagship Theorems

| Area | Mathematical Statement (Informal) | Lean Declaration | Module |
| :--- | :--- | :--- | :--- |
| **Global `abc` (Single-$\log_3$)** | For all coprime $a + b = c$, $\log c \le \exp\!\left(C \cdot \frac{\log R \cdot \log_3 R}{\log_2 R}\right)$ | `AbcResearch.unconditional_global_single_log3_abc` | [`CyclicIdealFatPointAndSingleLog3Abc.lean`](AbcResearch/Slab/CyclicIdealFatPointAndSingleLog3Abc.lean) |
| **Cyclic Ideal Slab Engine** | Full injectivity & height-determinant inequality for Cartesian fat-point cyclic-ideal slabs | `AbcResearch.cyclic_ideal_slab_injectivity`, `AbcResearch.slab_height_determinant_inequality` | [`CyclicIdealFatPointAndSingleLog3Abc.lean`](AbcResearch/Slab/CyclicIdealFatPointAndSingleLog3Abc.lean) |
| **Archimedean Baker ($C^n$)** | Single-exponential, zero-$(\log B)^n$, zero-$n^n$ lower bound on $\left|\sum_{i=1}^n b_i \log q_i\right|$ | `AbcResearch.c_exp_archimedean_n_log_baker` | [`CExpArchimedeanBaker.lean`](AbcResearch/Baker/CExpArchimedeanBaker.lean) |
| **$p$-adic Baker ($C^n$)** | Single-exponential, zero-$(\log B)^n$, zero-$n^n$ upper bound on $v_p\!\left(\prod q_i^{u_i} \pm \prod q_i^{v_i}\right)$ | `AbcResearch.c_exp_padic_n_log_baker` | [`CExpPadicBaker.lean`](AbcResearch/Baker/CExpPadicBaker.lean) |
| **General-Base Baker** | Extension of $C^n$ Archimedean and $p$-adic Baker bounds to arbitrary primitive integer bases | `AbcResearch.c_exp_archimedean_n_log_baker_primitive`, `AbcResearch.c_exp_padic_n_log_baker_primitive` | [`PrimitiveBaseCExpArchimedeanBaker.lean`](AbcResearch/Baker/PrimitiveBaseCExpArchimedeanBaker.lean), [`PrimitiveBaseCExpPadicBaker.lean`](AbcResearch/Baker/PrimitiveBaseCExpPadicBaker.lean) |
| **Chudnovsky Padé** | Effective Gauss–Baker–Chudnovsky irrationality measure & zero-Baker polynomial Thue bound | `...effective_gauss_baker_chudnovsky_irrationality_measure` | [`GaussChudnovskyEffectiveIrrationalityAndZeroBakerThueAbc.lean`](AbcResearch/Pade/GaussChudnovskyEffectiveIrrationalityAndZeroBakerThueAbc.lean) |
| **Rickert Simultaneous Padé** | Effective Hermite–Rickert simultaneous irrationality measure & Pell/genus-1 bound | `...effective_hermite_rickert_simultaneous_irrationality_measure` | [`HermiteRickertSimultaneousPadeAndZeroBakerPellElliptic.lean`](AbcResearch/Pade/HermiteRickertSimultaneousPadeAndZeroBakerPellElliptic.lean) |
| **Mahler Multi-Place Padé** | Effective composite $p$-adic Padé bound & zero-Baker Thue–Mahler power bound | `...effective_zeroBaker_abc_thueMahler_power_bound` | [`MahlerChudnovskyMultiPlacePadeAndZeroBakerThueAbc.lean`](AbcResearch/Pade/MahlerChudnovskyMultiPlacePadeAndZeroBakerThueAbc.lean) |

---

## Verification & Reproducibility

Requires Lean 4 (`lean-toolchain`: `leanprover/lean4:v4.37.0-rc1`).

```bash
# 1. Fetch precompiled Mathlib oleans
lake exe cache get

# 2. Verify all flagship theorems and inspect their exact axiom footprint
lake build AbcResearch.AxiomAudit

# 3. Build the full library (130 modules)
lake build AbcResearch
```

`AbcResearch/AxiomAudit.lean` runs `#print axioms` on every flagship theorem listed above. Every declaration must depend solely on `[propext, Classical.choice, Quot.sound]`.

[`Challenge.lean`](Challenge.lean) states ten of these theorems with `sorry` in place of the proofs. It depends only on Mathlib: the definitions its statements use are copied from the proof files. [`comparator.json`](comparator.json) lists the ten. On Linux with `bubblewrap` installed,

```bash
lake comparator
```

builds `AbcResearch.AxiomAudit` in a sandbox and checks that it proves exactly the statements of `Challenge.lean`, that the proofs use no axioms other than the three above, and that Lean's kernel accepts them. `lake comparator --paranoid` also runs the other checkers that ship with Lean.

---

## Blueprint

A Lean Blueprint (`blueprint/src/content.tex`) organizes the library into four parts:
- **Part I**: Effective Baker's Theorem (Archimedean & $p$-adic, $2$-log $\to$ $n$-log $\to$ Zero-$(\log B)^n$ $\to$ $C^n$ Single-Exponential $\to$ General Bases)
- **Part II**: Unconditional Global `abc` Bounds & Cyclic Ideal Slab Engine
- **Part III**: Zero-Baker Effective Padé Approximations (Chudnovsky, Rickert, Mahler)
- **Part IV**: Arithmetic Geometry, CM Twists, & Structural Obstructions

---

## Context & Attribution

This library builds purely on [`Mathlib4`](https://github.com/leanprover-community/mathlib4). The mathematical landscape draws on classical and modern Diophantine approximation and arithmetic geometry, including Baker, Mahler, Chudnovsky, Rickert, Stewart–Tijdeman, Stewart–Yu, and Pasten.

> **Important Note on Unconditional `abc` Records:**  
> Classical exponential bounds such as Stewart–Tijdeman ($\log c \ll R^{15}$) and Stewart–Yu ($\log c \ll R^{1/3+\varepsilon}$) are **no longer** the best known unconditional `abc` bounds; modern Shimura-curve / Arakelov results (Pasten) achieve the subexponential regime $\log\log c \ll \frac{\log R}{\log_2 R}$.  
> The unconditional bound formalized in this repository ($\log c \le \exp\!\bigl(C \frac{\log R \cdot \log_3 R}{\log_2 R}\bigr)$) surpasses the classical Stewart–Tijdeman / Stewart–Yu regime using **purely elementary algebraic slab and Baker machinery alone** (without Shimura curves), while remaining **strictly weaker** than the Shimura-curve record by a $\log_3 R$ factor—and far from the full polynomial `abc` conjecture.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
