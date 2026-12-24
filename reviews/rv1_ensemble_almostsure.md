# Review rv1: documents A and C

Referee rv1, 2026-12-24. Scope: `blueprint/A_ensemble.md`, `blueprint/C_almost_sure.md`; `Defs`, `Transport`, `Lagrange`, `Expectation`, `Determinantal`, `AlmostSure`, `Bundle`, `Sharpness`.
No false statement was found. There are no blockers. There are four majors, all of them unused hypotheses in `Bundle.lean`: they must go before the freeze, because `GUIDE_impl.md` tells an implementer to stop on them.

## Verdicts
| Module | Verdict |
|---|---|
| `Defs` (ensemble part) | accept |
| `Transport` | accept, minor 5, 6 |
| `Lagrange` | accept, minor 7 |
| `Expectation` | accept, minor 10 (blueprint only) |
| `Determinantal` | accept after minor 8 |
| `AlmostSure` | accept, minor 5, 9 |
| `Bundle` | **change before the freeze**: majors 1–4 |
| `Sharpness` | accept after minor 8, 11 |

## Findings

### Major (unused hypotheses; the statements change)
1. **`Bundle.integral_dist_mul_norm_kernel_le`: `hν` is not used.** `FM.integral_dist_mul_kernel_le` needs only `volumeBounds hn` and `hP`; the measure `ν` does not occur in the conclusion. Proved in Lean without `hν` (`scratch/rv1_bundle.lean`, `t2`, from `kernel_smul_measure`). *Fix:* delete `(hν : L.IsCurvatureMeasure ν)`.
2. **`Bundle.norm_kernel_le`: `hn` and `hν` are not used.** The bound `kⁿ ≤ C N_k` follows from `hP.diag` and `FM.integral_norm_kernel_self`: `N_k = ∫‖K(x,x)‖dV ≥ c kⁿ V(X)`. Proved in Lean without both (`t3`, from `kernel_smul_measure`). *Fix:* delete both. In C3 replace "and `kⁿ≤C N_k` for `k≥k₀`" by this argument.
3. **`Bundle.finrank_sections_asymptotics`: `hn` is not used.** `exists_localModel`, `isPositive`, `kernel_decay` and `abs_finrank_sub_le` do not take it. The asymptotic part is proved in Lean without `hn` and without `sorry` (`t1`), which also confirms the constant `(2π)ⁿ n!`; the other two conjuncts follow from `ν = V.withDensity (positive continuous)`. *Fix:* delete `hn`.
4. **`Bundle.bergmanMeasure_sub_le`: `hn` is not used** (by inspection, not proved in Lean). The written proof uses only `exists_abs_bergman_div_finrank_sub_le hP hν' hm` and an integration over `A`; neither takes `hn`. *Fix:* delete `hn`.

`hn` is used in `theorem1_2` and `corollary3_1_*`, through (2.2). `hν` is needed there and in 3 and 4, since `ν` is in the conclusion.

### Minor
5. **Redundant `hN : 0 < N`.**
   - `abs_wasserstein_update_sub_le`: it is `i.pos`. *Fix:* delete `hN`.
   - `continuous_wasserstein_empiricalMeasure`: for `N = 0` the domain is a single point. *Fix:* delete `hN`, or keep it for convenience.
   - `AlmostSure.measureReal_wasserstein_le`: `hN` and `hD` are redundant. If `N = 0` or `D = 0` the right side is `exp 0 = 1`, and `D ≥ 0` follows from `hdiam`. *Fix:* delete both, change the docstring to "a bound of the diameter", and take `D = diam X` there. `ae_eventually_wasserstein_le` does need `hD`, so `D = diam X + 1` stays in `corollary3_1_sqrt_log`.

   The three versions without these hypotheses were derived in Lean from the present ones (`scratch/rv1_iface.lean`). `wasserstein_empiricalMeasure_le` and `abs_mul_wasserstein_cons_sub_le` are also true for `N = 0` (by hand); there `hN` is harmless.
6. **`Transport.wasserstein_empiricalMeasure_le`: `[IsFiniteMeasure V]` is not needed.** `g = ∑ⱼ wⱼ` is integrable by `hw` and `h2`. *Fix:* optional; delete it.
7. **`Lagrange`, section instances** (by inspection).
   - `lintegral_lintegral_lagrange_le` does not use `[V.IsOpenPosMeasure]`: both sides have the same factor `Z⁻¹`, whatever its value. *Fix:* `omit [V.IsOpenPosMeasure] in`.
   - `lintegral_norm_lagrange_rpow_le` has both `[IsFiniteMeasure V]` and `[IsProbabilityMeasure V]`. *Fix:* `omit [IsFiniteMeasure V] in`.
8. **Other section instances that the proofs do not use.** `linter.unusedSectionVars` is silent under `sorry` and will warn once the proofs are there, while implementers may neither suppress a linter nor change a statement.
   - `norm_det_sq_eq_det_kernel`: `[V.IsOpenPosMeasure]`. Proved in Lean without it (`scratch/rv1_misc.lean`). *Fix:* `omit [V.IsOpenPosMeasure] in`.
   - `exists_disjoint_balls`: `[Nonempty X]`, `[BorelSpace X]`, `[IsFiniteMeasure V]`. `hV0` gives the first and `V univ ≠ ⊤`; the covering uses only subadditivity. By inspection. *Fix:* `omit [BorelSpace X] [Nonempty X] [IsFiniteMeasure V] in`.
   - `le_wasserstein_pointMeasure`, `remark_sharpness`: `[Nonempty X]` follows from `hg1`. For `remark_sharpness` this was checked in Lean, using `le_wasserstein_pointMeasure`. *Fix:* delete `[Nonempty X]` from both `variable` lines.

   *General fix:* state in `GUIDE_impl.md` that adding an `omit … in` line is allowed; `check_statements.py` compares only the text from the keyword on, so it does not see it.
9. **`[IsProbabilityMeasure Q]` is redundant** in `ae_eventually_wasserstein_le` and in the three corollaries: it follows from `hx` and `hlaw`, because the ensembles are probability measures (checked in Lean for a general law). `#lint` (`unusedArguments`) may report it. *Fix:* delete it, or keep it for readability and note the reason. `hx` must stay: in this Mathlib `Measure.map` of a function that is not a.e. measurable is a Dirac mass, not `0`, so `hlaw` does not imply `hx`.
10. **Blueprint A3, step 2: library names.** `ENNReal.inner_le_nnorm_mul_nnorm` does not exist, `ENNReal.rpow_arith_mean_le_arith_mean2_rpow` is only for two terms, and `lintegral_rpow_le…` is not a Mathlib name. *Fix:* `ENNReal.rpow_arith_mean_le_arith_mean_rpow` for the mean over `j`; `eLpNorm_le_eLpNorm_of_exponent_le` or `ENNReal.lintegral_mul_le_Lp_mul_Lq` with the constant `1` for Jensen. The other names of A and C that I searched for exist.
11. **Blueprint C4: the choice `ε ≤ diam X`.** `exists_disjoint_balls` returns some `ε` with no upper bound, so it cannot be chosen "from the start". *Fix:* write "replace `ε` by `min ε (diam X)`; the smaller balls with the same centres are still disjoint". Also write `M'` in place of `#E` in the displayed bound.
12. **Blueprint C3: "the injective linear map `(L.pow k).valₗ`".** It is injective only on the sections (`injOn_val`), not on `ι → X → ℂ`. *Fix:* say so and refer to `injOn_val`.
13. **`bergmanMeasure_sub_le`, docstring.** The statement bounds `sup_A |b_k(A) - ν(A)|`, which is half of the total variation norm of (2.1). *Fix:* say it; the constant is not affected.
14. **`NOTEBOOK.md`.**
    - The first paragraph cites C-03 as a needed clarification; C-03 is an improvement, and the needed one is C-01 (`N_k ≥ 1`). *Fix:* "E-05 and C-01".
    - Add a clarification: the metric need not be hermitian here (`IsHermitianMetric` is not assumed), so the results hold for the volume of any smooth Riemannian metric; for a hermitian metric the normalized volume is the paper's `σ`.
    - Add: `finrank_sections_asymptotics` has the error `O(k^{n-1/2})`, weaker than the quoted `O(k^{n-1})` and enough for the paper.

## The points that needed special care
- **`N = 0`, empty `X`.** For `N = 0` the empirical measure is `0`, the ensemble is a point mass, and the distance to a probability is `⊤`. So `0 < finrank` in `theorem1_2` is necessary, and so is `1 ≤ k` (for `k = 0` the bound is `C/√0 = 0`). `exists_det_ne_zero` and `partitionFunction_ne` hold for `N = 0` and for empty `X`.
- **Measurability.** Every integrand is a modulus or a continuous product. `‖ℓⱼ(y)‖ = D(update x j y)/D(x)` holds everywhere, also where `D(x) = 0`, so it is jointly measurable. The frame of C1 is right; `u` itself need not be measurable.
- **`complexWasserstein`.** The equality is true as stated: the marginal conditions are on all measurable sets, and `X × X` has the product σ-algebra. The proof with the real part and the Jordan decomposition is correct.
- **`lintegral_wasserstein_bergmanMeasure_le`.** The five steps are right for `β > 1` and for `β = 1`; `M ≥ 0` is automatic since `X` is not empty. For `M = 0`, `β = 1` the factor `M^{β-1}` is `1`.
- **`theorem1_2`.** `C` is chosen before `β`, and the proof gives this. The range `1 ≤ k < k₀` is covered by the diameter.
- **`ae_eventually_wasserstein_le`.** The choice of `B` and the summability are right for `n = 1` and `n > 1`; no independence is used.
- **C4, sets with few points.** The claim is true: with `M' = max(#E, kⁿ)` at least `M'` of the `2M'` balls are free. Constants `max(D,1)` suffice.
- **Interface with the vendored code.** The transfer of a basis of the sections to `sectionSpace`, and the application of the main estimate to `bundleEnsemble`, compile (`scratch/rv1_iface.lean`, `step`).

## Numerical check
Twelve random examples on spaces of 5 points in the plane (random weights `V`, random complex `H`, `N ≤ 3`, `β = 1, 1.5, 2, 6`), with the transport distance computed by linear programming. The main estimate, the exchange inequality, the tail bound for `β = 2` and the correlations of order 2 all hold. The largest ratio `𝔼W/M` was 0.75.

## Not checked
The vendored proofs, documents B and D, and `measureReal_betaEnsemble_two_le`, on which the tail bound depends.
