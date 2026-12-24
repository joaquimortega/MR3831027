# Formalization of Carroll, Marzo, Massaneda and Ortega-Cerdà, *Equidistribution and β-ensembles* (2018)

A Lean 4 / Mathlib formalization of

> T. Carroll, J. Marzo, X. Massaneda, J. Ortega-Cerdà, *Equidistribution and β-ensembles*, Ann. Fac. Sci. Toulouse Math. (6) **27** (2018), 377–387. [doi:10.5802/afst.1572](https://doi.org/10.5802/afst.1572). MR3831027.

Page numbers are those of the journal. The formalization was directed by one of the authors.

Let `X` be a compact complex manifold of dimension `n` and `(L, φ)` a holomorphic line bundle with a smooth positive hermitian metric. The `β`-ensemble of level `k` is the random set of `N_k = dim H⁰(X, Lᵏ)` points of `X` with density proportional to
`|det(sᵢ(xⱼ))|^β`, for a basis of the holomorphic sections of `Lᵏ`. The paper proves that the expected Kantorovich–Vaserstein distance from its empirical measure `μ_k` to the equilibrium measure `ν = (i∂∂̄φ)ⁿ/∫(i∂∂̄φ)ⁿ` is `O(1/√k)`, which is sharp, for every `β ≥ 1`.
When `β = 2` the process is determinantal and the convergence is almost sure, with a rate. An example is the spherical ensemble.

## What is proved

All the results of the paper, with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. The names are in the namespace `BetaEnsembles`.

| Paper | Lean | File |
|---|---|---|
| Theorem 1.2: `𝔼W(μ_k, ν) ≤ C/√k`, with the same `C` for all `β ≥ 1` | `Main.theorem1_2` | `Bundle.lean` |
| Corollary 3.1: almost sure convergence for `β = 2`, `n > 1` and `n = 1` | `Main.corollary3_1_of_one_lt`, `Main.corollary3_1_of_eq_one` | `Bundle.lean` |
| the same with the rate `√(log k)/√k` for `n = 1`, better than the printed one | `Main.corollary3_1_sqrt_log` | `Bundle.lean` |
| Remark, p. 383: the rate cannot be improved | `Main.remark_sharpness` | `Sharpness.lean` |
| Theorem 1.2 and Corollary 3.1 for the spherical ensemble | `Main.theorem1_2_sphere`, `Main.corollary3_1_sphere`, `Main.corollary3_1_sphere_sqrt_log` | `Sphere/Main.lean` |
| (1.2) is the spherical ensemble in the stereographic coordinate; invariance under rotations | `Main.map_planarEnsemble`, `Main.map_sphericalEnsemble` | `Sphere/Main.lean` |
| Definition 1.1 does not depend on the basis | `betaEnsemble_basis_eq` | `Lagrange.lean` |
| `β = 2`: `\|det(sᵢ(xⱼ))\|² = det K(xᵢ, xⱼ)`; the correlation functions | `norm_det_sq_eq_det_kernel`, `sum_map_betaEnsemble_two` | `Determinantal.lean` |
| Section 1.1: complex transport plans, the dual formula (1.4) | `complexWasserstein_eq_wasserstein`, `wasserstein_eq_iSup` | `Transport.lean` |
| Section 1.2: Lagrange sections, (1.5), `𝔼‖ℓⱼ‖_β^β ≤ 1` | `lagrange_apply`, `norm_lagrange_rpow_mul`, `lintegral_norm_lagrange_rpow_le` | `Lagrange.lean` |
| Section 2: the estimate `𝔼W(μ_k, b_k) ≤ sup_y ∫ d(x,y)\|K_k(x,y)\|dσ(x)` | `lintegral_wasserstein_bergmanMeasure_le` | `Expectation.lean` |

The results that the paper quotes and uses are proved too:

| Quoted result | Lean | File |
|---|---|---|
| Theorem of Pemantle and Peres, p. 386, for determinantal processes with exactly `N` points | `pemantle_peres`, `pemantle_peres_homogeneous` | `Concentration.lean` |
| Asymptotics of `N_k`, with the error `O(k^{n-1/2})` | `Main.finrank_sections_asymptotics` | `Bundle.lean` |
| Bergman kernel: (2.1), (2.2), (2.3) | `Main.bergmanMeasure_sub_le`, `Main.integral_dist_mul_norm_kernel_le`, `Main.norm_kernel_le` | `Bundle.lean` |

Not formalized: results that the paper mentions as background and does not use (the theorem of Berman, Boucksom and Witt Nyström on Fekete points, the large deviations of Berman, Krishnapur's theorem on the eigenvalues of `A⁻¹B`, the results of Bordenave and of Alishahi and Zamani), and some side remarks (the better error `O(k^{n-1})` for `N_k`, the limit `β → ∞`, that `W` metrizes the weak-* convergence). See the section "Not formalized" of [`NOTEBOOK.md`](NOTEBOOK.md).

## Statements

- Most definitions are in [`BetaEnsembles/Defs.lean`](BetaEnsembles/Defs.lean), on top of those of line bundles, volume, curvature and Kantorovich–Vaserstein distance of [`FeketeManifolds/Defs.lean`](FeketeManifolds/Defs.lean).
- `X` is a compact manifold with charts in `ℂⁿ` with a smooth Riemannian metric, its distance (so `X` is connected) and its volume. That the metric is hermitian is not used.
- A section is read as a function on `X`, its coordinate in a unit vector of each fibre. A configuration is a tuple of `N` points.
- The dimension is `n ≥ 1`. The ensembles are probability measures for `β > 0` (`isProbabilityMeasure_betaEnsemble`), so in Corollary 3.1 the measure `Q` is a probability and this is not a hypothesis.
- Theorem 1.2 is for all `k ≥ 1` with `N_k ≥ 1`, which holds for large `k`; otherwise there are no points.
- In Corollary 3.1 the configurations are random variables on one probability space. They need not be independent.
- The spherical ensemble has any number `N ≥ 1` of points on `𝕊² ⊂ ℝ³`, with the chordal distance.
- The theorem of Pemantle and Peres is for processes with exactly `N` points in a `σ`-finite space, given by `N` orthonormal functions. The proof gives the bound `exp(-a²/(8N))`.

## Repository

| Path | Content |
|---|---|
| `BetaEnsembles/` | the formalization |
| `FeketeManifolds/`, `FockHypersurfaces/` | Bergman kernels of positive line bundles and Hörmander's theorem on `ℂⁿ`, copied from other formalizations of the same author: [`VENDORED.md`](VENDORED.md) |
| `BetaEnsemblesChallenge.lean`, `BetaEnsemblesSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and proof documents |
| `reviews/` | independent reviews of the definitions, statements and proof documents |
| `NOTEBOOK.md` | errors, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- [comparator](https://github.com/leanprover/comparator) checks the 19 main theorems. `BetaEnsemblesChallenge.lean` states them with Mathlib only. See [`comparator/README.md`](comparator/README.md) and the log `comparator/last_run.log`.
- `lake build` gives no warning in `BetaEnsembles/` (Mathlib standard linter set) and `#lint` finds nothing. See [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).
- The axioms of all the theorems of `BetaEnsembles/` are `propext`, `Classical.choice` and `Quot.sound`.
- `BetaEnsembles/` has 16 files and about 5800 lines; the vendored code has about 21700 lines.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.3.0` (a private library of the same author; Mathlib and Tau Ceti come through it).

```sh
lake exe cache get
lake build BetaEnsembles
```
