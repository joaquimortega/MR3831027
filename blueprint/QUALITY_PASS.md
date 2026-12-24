# Quality pass (Tau Ceti filters)

One pass (2026-12-24) by an agent that had not written the proofs, on `Transport`, `Lagrange`, `Expectation`, `FederMihail`, `Rayleigh`, `Determinantal`, `AlmostSure`, `Bundle`, `Sharpness` and `Sphere/`.
`Domination.lean` and `Concentration.lean` were not finished and are not included. `Defs.lean`, the vendored code and the frozen statements were not edited.

## Q1. Library duplicates: changed
Replaced by library lemmas:
* `TauCeti.rpow_lintegral_le_measure_univ_rpow_mul` for the private Hölder inequality of `Expectation`; two measurability proofs were no longer needed.
* `MeasureTheory.integral_prod_mul_norm_det_sq` (Andréief, Tau Ceti) with the counting measure for the expansion over pairs of permutations in `sum_detWeight_mul_prod` (`Rayleigh`).
* `isProbabilityMeasure_withDensity_ofReal`, `integral_withDensity_ofReal`, `measureReal_withDensity_ofReal` (Tau Ceti) in `Transport`, `Expectation`, `Bundle`, `Sharpness`.
* `Continuous.integrable_of_compactSpace` (Tau Ceti) for the integrability of continuous functions.
* `Metric.maximalSeparatedSet` and the packing and covering numbers of Mathlib for the maximal separated set of `Sharpness`. The separation is now strict (`>`), so the cover is by closed balls and the constant is `t / 4` instead of `t / 2`.
* `Complex.integral_pow_mul_one_sub_pow` (Tau Ceti) for the beta integral, `Measure.map_withDensity_comp` (Tau Ceti), `Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag` (Mathlib) in `Sphere/`.
* `Real.sqrt_le_self_iff` for `√(log k) ≤ log k`.

Left:
* `Matrix.det_add_vecMulVec` (`TauCeti.LinearAlgebra.Matrix.Determinant.RankOne`) is not compiled in the store; `det_add_two_of_posDef` uses the determinant lemmas of Mathlib. The same holds for `TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Sphere`, which has Archimedes' theorem for its own area form.
* `Measure.pi_smul` (Tau Ceti) has scalars in `ℝ≥0`; the proof for `ℝ≥0∞` in `betaEnsemble_smul_measure` has two lines.

## Q2. Project duplicates: changed
New shared lemmas: `sum_repr_mul_coe` (evaluation of a basis expansion, was written three times), `sum_filter_and_add_sum_filter_and_not` (three times), `exists_ae_eventually_le_log` (the printed rate of Corollary 3.1, for bundles and for the sphere), `sectionEquiv` (three times), `exists_isPositive`, `isProbabilityMeasure_normalize`, `isOpenPosMeasure_normalize`, `norm_kernel_normalize`, `bergmanMeasure_normalize` in `Bundle`;
`sum_sq_coord`, `height_mem_Icc`, `dist_le_two`, `isometry_rotate`, `map_rotate_sphereArea` and the half angle formulas in `Sphere/Stereographic`. The vendored `FM.DensityAux.div_sqrt_pow` is used in `Sharpness`.

Left: `wasserstein_eq_wassersteinEDist`, `exists_det_ne_zero`, `exists_abs_bergman_div_finrank_sub_le` and `diam_univ_pos` have copies in `FeketeManifolds/`, which are private there and cannot be imported.

## Q3. Hypotheses and imports: changed
The linter of unused arguments reports nothing. Redundant imports of Mathlib modules were removed (`FeketeManifolds/Defs.lean` imports Mathlib); every other direct import is used. It was not checked systematically whether hypotheses can be weakened.
`abs_mul_wasserstein_cons_sub_le`, `betaEnsemble_smul_measure`, `lintegral_norm_lagrange_rpow_le`, `norm_kernel_le` and `bergmanMeasure_sub_le` are statements of the paper that no other proof uses.

## Q4. Proofs: changed
No proof had more than 100 lines. Shorter: `sum_detWeight_mul_prod`, `integral_dist_mul_norm_kernel_le`, `sphereArea_real_closedBall`, `homog_invStereo`, `sphericalEnsemble_eq`, `map_planarEnsemble`, `corollary3_1_of_eq_one`, `corollary3_1_sphere`. A `simp` before `field_simp` (`Bundle`) and two `norm_num` in the middle of a proof (`Stereographic`) were replaced by rewriting. The mathematical arguments are the same.

## Q5. Names and docstrings: changed
Every declaration has a docstring, private ones included. The notes on mistakes of the paper in the module docstrings are plain remarks; the facts are in `NOTEBOOK.md` (E-03, E-08, E-09, E-10, S-01).

## Q6. Blueprint: changed
* A: Hölder and Jensen are one inequality for all `β ≥ 1`; the exchange of `xⱼ` and `y` is proved on rectangles; triangle inequality by duality, bound by the diameter with the product coupling.
* C: `exists_bergmanMeasure_close`, `exists_isPositive`, `sectionEquiv`; the covering argument of `Sharpness` with the final constants; references to scratch files removed.
* D: the moments and the caps are computed with Archimedes' theorem; the alternatives that were not used are removed.

## Candidates for the library
General lemmas; (p) marks private ones. That they are missing from Mathlib, Tau Ceti and AnalysisToolkit was checked by name and keyword only.

| Name | File | Statement |
|---|---|---|
| `measurePreserving_exchange` (p) | `Lagrange` | `(x, y) ↦ (update x j y, x j)` preserves `V^N ⊗ V`, `V` finite |
| `IsNegDep.feder_mihail` | `FederMihail` | theorem of Feder and Mihail for homogeneous weights on finite sets that are negatively correlated after every conditioning |
| `det_mul_det_le_of_posSemidef` | `Rayleigh` | `det G · det (G + uu* + vv*) ≤ det (G + uu*) · det (G + vv*)`, `G` positive semidefinite (Tau Ceti has Fischer's inequality for principal minors) |
| `isNegDep_detWeight` | `Rayleigh` | the weights `‖det‖²` of finitely many vectors are negatively dependent |
| `wasserstein_eq_iSup` | `Transport` | Kantorovich–Rubinstein duality on a compact space with the absolute value of the difference |
| `complexWasserstein_eq_wasserstein` | `Transport` | complex measures with marginals `μ`, `ν` give the same distance `W₁` as couplings |
| `wasserstein_empiricalMeasure_le` | `Transport` | bound of `W₁` between an empirical measure and `g dV` from a complex plan `∑ⱼ wⱼ dV ⊗ δ_{xⱼ}` |
| `lintegral_surface_two` | `Sphere/Coordinates` | integration on `𝕊²` in spherical coordinates (from MR2726443) |
| `lintegral_sphereArea_height` (p) | `Sphere/Stereographic` | Archimedes: the height of a uniform point of `𝕊²` is uniform on `[-1, 1]` |
| `map_invStereo_planarArea` | `Sphere/Stereographic` | the area of `𝕊²` is the image of `π⁻¹ (1 + ‖z‖²)⁻² dm(z)` by the inverse stereographic projection |
| `sphereArea_real_closedBall` | `Sphere/Stereographic` | a cap of chordal radius `r ≤ 2` has normalized area `r² / 4` |
