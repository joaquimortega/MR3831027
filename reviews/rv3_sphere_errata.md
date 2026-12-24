# Review rv3: sphere (document D, `Defs.lean`), errata, main statements

Reviewed: `blueprint/D_sphere.md`, `BetaEnsembles/Sphere/{Stereographic,Sections,Main}.lean`, `BetaEnsembles/Defs.lean`, `NOTEBOOK.md`, and the statements of `Bundle.lean`, `Sharpness.lean`, against every page (377–387) of the PDF, read as page images because the text layer moves the square roots.

## Verdicts
| Module | Verdict |
|---|---|
| `Defs.lean` | accept |
| `Sphere/Stereographic.lean` | accept (blueprint: minor 1, 2) |
| `Sphere/Sections.lean` | accept |
| `Sphere/Main.lean` | accept (blueprint: minor 3) |
| `Bundle.lean`, statements of Theorem 1.2 and Corollary 3.1 | accept (minor 4, 5) |
| `Sharpness.lean`, statement of the Remark | accept |
| `NOTEBOOK.md` | accept after small additions (minor 6–12); all 11 errata are real |

**Blockers: none. Majors: none.**

## What was checked
Numerics (random points, quadrature, Monte Carlo):
* (1.2) with exponent `N+1` against `∏‖Pᵢ-Pⱼ‖²` times the density `π⁻¹(1+|z|²)⁻²` of `σ`: constant quotient `4^{N(N-1)/2}π^{-N}` for `N = 1, 2, 3, 5`.
* `dist_invStereo`; `norm_homog`, `norm_homog_mul_conj_add`, `norm_homog_det`, also with the north pole and an antipodal pair.
* `integral_planarArea_pow` for all `j ≤ d ≤ 4`; orthonormality of the monomials, `norm_kernel_sphereSections` and the constant `∏ⱼ√((d+1)C(d,j))·2^{-d(d+1)/2}` for `d = 0, 1, 4`.
* `norm_kernel_sphereSections_le` on a grid (`d < 60`): largest quotient of the two sides `1`. (2.2) on the sphere: `√(d+1)·∫ρ|K| ≤ 4.99` for sampled `d < 400`.
* `sphereArea_real_closedBall`: Monte Carlo for `r = 0.3, 1, 1.7, 2`.

By hand:
* `integral_planarArea_mul_conj` has no hypothesis `i, j ≤ d`. It is still true: if the function is not integrable the Bochner integral is `0`.
* `sphericalEnsemble_eq` and `map_sphericalEnsemble` have no hypothesis on `β`. They are true for all real `β`: `(c∏dist)^β = c^β∏dist^β` holds also at zeros, and if the mass is `⊤` both sides are the measure `0`.
* `N = 0`: the ensembles are the unit mass on the one configuration; `empiricalMeasure = 0` and `W = ⊤`. Harmless: Theorem 1.2 has `1 ≤ N`, the corollaries are for `k → ∞`.

Lean (`scratch/rv3_1.lean`; it uses the project's statements, which are still `sorry`):
* `theorem1_2_sphere` follows in a few lines from `lintegral_wasserstein_bergmanMeasure_le` and Section D2.
* `corollary3_1_sphere_sqrt_log` follows from `ae_eventually_wasserstein_le` (`N k = k`, `n = 1`, `c = 1`, `k₀ = 1`, `D = 2`) and `measureReal_wasserstein_le`. So the interfaces agree; no hypothesis is missing.
* Coercions in `sphereMonomial`, `planarWeight`, `sphericalWeight` are the intended ones. `N = 0` checked for `betaEnsemble`, `planarEnsemble`, `empiricalMeasure`.
* The Mathlib and Tau Ceti names of D exist that were looked up: `Matrix.det_projVandermonde`, `Measure.pi_map_pi`, `Complex.(l)integral_comp_polarCoord_symm`, `lintegral_image_eq_lintegral_abs_deriv_mul`, `LinearIsometryEquiv.map_toSphere`; and `lintegral_surface_two`, `surface_two_real_cap` in `../MR2726443`.

## Findings: document D and Lean statements
1. `sphereArea_real_closedBall`, blueprint, **minor**. `surface_two_real_cap` is for the *open geodesic* cap `geoDist < δ`; the statement has the *closed chordal* ball. Add to D1: "`‖P-Q‖ ≤ r` iff `geoDist P Q ≤ δ`, `δ = 2 arcsin(r/2)`; the boundary circle has measure zero (or let the radius decrease to `δ`)".
2. `exists_integral_dist_mul_kernel_sphere_le`, blueprint, **minor**. The shells need `σ(ρ ≤ r) ≤ r²/4` for all `r ≥ 0`, but the lemma has `r ≤ 2`. Add: "for `r > 2`, `σ ≤ 1 ≤ r²/4`".
3. `Sphere/Main.lean`, blueprint, **minor**. "Uses C2, D2" should be "Uses A3, C2, D2" (`theorem1_2_sphere` needs A3). `LinearIsometryEquiv.map_toSphere` needs `import TauCeti.MeasureTheory.Constructions.HaarToSphere`; no present import gives it. Say so in D3.
4. `Main.norm_kernel_le`, `Main.integral_dist_mul_norm_kernel_le`, **minor** (minimal hypotheses). `ν` is not in the conclusions and `hν` is not needed: the decay comes from `hL.kernel_decay hV`, and `kⁿ ≤ C N_k` from the field `diag` of `SectionSystem.IsPositive`, integrated over `X`. Fix: delete `hν` in both.
5. `Main.finrank_sections_asymptotics`, **minor** (faithfulness). The paper has the error `O(k^{n-1})`, the Lean statement `O(k^{n-1/2})`. The docstring gives the weaker error but does not say that the paper has a better one. Add this to the docstring and to `NOTEBOOK.md`.

## Findings: `NOTEBOOK.md`
All errata E-01 … E-11 are in the PDF. Only one page reference has to be completed.

6. **E-07, minor (page).** The formula is on p. 385, but the sentence "where here `d(z,w)` coincides with the chordal metric" is on p. 386. Write "p. 385–386".
7. **E-08, minor (incomplete).** The same claim is on p. 384, before (2.1): "the total variation (which dominates the Kantorovich–Vaserstein distance)". Also there the factor `diam X` is needed. Write "p. 384 and p. 386".
8. **E-09, minor (wording).** The constant of Theorem 1.2 is an upper bound, so it may be enlarged, and then the printed choice works. This is a clarification: "`C` must be taken large enough, not only such that Theorem 1.2 holds". Move it to the clarifications or change "cannot be just".
9. **Missing, p. 382, minor.** `𝔼(‖ℓⱼ‖_β) ≤ 1` is proved with Jensen's inequality, which needs `β ≥ 1`; Definition 1.1 allows `β > 0`. For `β < 1` it is false: for two points on the sphere a simulation gives `1.12` for `β = 1/4` and `1.07` for `β = 1/2`. `𝔼‖ℓⱼ‖_β^β ≤ 1` holds for all `β > 0`, and this is the one formalized. Add it.
10. **Missing, p. 379, minor (misprints).** "Fekete sequence for the bundle `H⁰(X, Lᵏ)`" should be "for the bundle `Lᵏ`"; "`dim_ℂ(M) = 1`" should be "`dim_ℂ(X) = 1`".
11. **Missing clarification, sphere, minor.** (a) The spherical ensemble of `k` points is the ensemble of `𝒪(1)^{k-1}`, not of the `k`-th power (`N_k = k+1` there), so the formula of p. 385 has the exponent `k-1`. (b) The formalization uses the chordal distance; the distance of the metric is the geodesic one, at most `π/2` times larger, so the results hold for it with another constant. (c) `𝒪(d)` is not built as a `HermitianLineBundle`: the spherical case is proved directly on `𝕊²`, not deduced from the bundle theorems.
12. **Header, minor.** "True as stated, up to E-05 and C-03": C-03 is an improvement, not a correction. The ones that matter are E-05, E-11 and C-01.

The other clarifications C-01 … C-06 and S-01 are correct.

## Main statements against the paper
* **Theorem 1.2** (p. 380): faithful. `V` is the volume of the metric, `normalize V` is `σ`, `normalize ν` is the equilibrium measure. Stronger in one point: `C` does not depend on `β`. `k ≥ 1` and `N_k > 0` are explicit. The metric is not assumed hermitian, which is more general.
* **Corollary 3.1** (p. 386): faithful, both cases and the sphere. The constant is not random; no independence is assumed; the version with `√(log k)` is stronger than the printed one.
* **Remark** (p. 383): faithful and more general: `g` continuous instead of smooth, `#E ≤ Dkⁿ` instead of `#E ≃ kⁿ`, `c` uniform in `E`.

## Statements of the paper that are not formalized
Quoted from other papers and not used in the proofs:
* p. 379: the theorem of Berman, Boucksom and Witt Nyström; the large deviations of [3]; Krishnapur's theorem that (1.2) is the law of the eigenvalues of `A⁻¹B`. (`planarEnsemble` is defined by the density, so nothing in Lean speaks of random matrices.)
* p. 380: the results of Bordenave and of Alishahi–Zamani.

Statements of the paper itself, or standard facts in it:
* p. 378: the error `O(k^{n-1})` for `dim H⁰(X, Lᵏ)` (finding 5); the limit `β → ∞`.
* p. 381: `W` metrizes the weak-* convergence.
* p. 382: `𝔼(‖ℓⱼ‖_β) ≤ 1` in this form, for `β ≥ 1` (the version with the power `β` is formalized); `sup |ℓⱼ| = 1` for Fekete points.
* p. 383: the second Remark (the constant depends on (2.2)); it is informal.
* p. 384: the expansion of the Bergman kernel in powers of `1/k`; only the consequence (2.1) is proved.

`blueprint/README.md` lists only the first group. Put the complete list in `NOTEBOOK.md`.
