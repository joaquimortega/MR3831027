# Review rv4: final referee

Reviewed: `README.md`, `formalization.yaml`, `comparator/README.md`, `VENDORED.md`, `NOTEBOOK.md`, `BetaEnsemblesChallenge.lean`, `fixed/` (clean and red PDF, `CHANGES.md`, `corrections.py`, TeX), against the printed PDF (text layer and page images). Lean was not run. Line counts and comparator results were ignored, as agreed.

## Verdict
**Publishable after one correction in `fixed/` (finding 1).** The Lean statements are faithful; no cheat was found. Blockers: none. Majors: 1. The rest is minor.

## Major
1. **`fixed/`, change C-06 (Remark, printed p. 383): it makes the proof wrong.** The hypothesis `#E_k ≃ kⁿ` was weakened to `#E_k ≲ kⁿ`, but the printed proof was not changed. Its last line is `≳ #E_k k^{-1/2} k^{-n} ≃ k^{-1/2}`, and the last step needs `#E_k ≳ kⁿ` (for `#E_k = 1` it gives only `k^{-1/2-n}`). The stronger statement is true, but its proof needs `2 max(#E_k, kⁿ)` balls; the implementation notes of `Sharpness.lean` say this. The printed text has no error here.
   Fix: delete the line `T("C-06", …)` of `fixed/corrections.py` and rebuild the TeX, both PDFs and `CHANGES.md`. In `NOTEBOOK.md` add to C-06: "The printed proof uses `#E_k ≃ kⁿ`; for smaller sets take `2 max(#E_k, kⁿ)` balls. The text of `fixed/` is not changed."

## Minor: `fixed/`
2. **C-04, printed p. 382.** `= 1` was changed to `≤ 1`, but the printed equality is true (the zeros of the determinant are a null set), and `NOTEBOOK.md` C-04 says so. The change is not a correction. Fix: delete the line `M("C-04", …)` of `corrections.py` and rebuild.
3. **Page 7 of both PDFs.** The display after "Then, by (1.5), we obtain:" goes to the edge of the paper (right end at 594.9 pt, page width 595.3 pt); two other displays go into the margin. Fix: break the lines before `\rho_k`, as in print (`× ρ_k(…)` on its own line).
4. **First sentence of Section 1.** Print: "be an n-dimensional"; `fixed/`: "be a n-dimensional". Fix in `align.py`: `R("be a $n$-dimensional", "be an $n$-dimensional")`.

## Minor: `NOTEBOOK.md`
5. **Section "Not formalized".** `𝔼‖ℓⱼ‖_β ≤ 1` for `β ≥ 1` (p. 382) is not proved in this form, only `𝔼‖ℓⱼ‖_β^β ≤ 1`. Add to "Side remarks": "`𝔼‖ℓⱼ‖_β ≤ 1` (it follows from `𝔼‖ℓⱼ‖_β^β ≤ 1` by Jensen's inequality)".
6. **Dimension.** The main theorems have the hypothesis `1 ≤ n` (`hn`), and no document says it. Add to C-01, and to "Statements" in `README.md`: "The dimension is `n ≥ 1`; for `n = 0` the manifold is a point."

## Minor: `README.md`, `formalization.yaml`, `comparator/README.md`
7. **`README.md`, "Not formalized", and `formalization.yaml`, "Not proved here".** Both list only background results. `NOTEBOOK.md` lists also side remarks of the paper, for example the error `O(k^{n-1})` of p. 378. Add: "and a few side remarks (the error `O(k^{n-1})` for `N_k`, the limit `β → ∞`, `W` metrizes the weak-* convergence)". The section is not at the end of `NOTEBOOK.md`: write "See the section *Not formalized* of `NOTEBOOK.md`".
8. **`README.md`, "Statements": probability measures.** A reader of the challenge file can ask whether `bundleEnsemble` may be the zero measure (`normalize` gives `0` if the mass is `0` or `∞`) and why `Q` is not assumed to be a probability measure. Add: "For `β > 0` the ensembles are probability measures (`isProbabilityMeasure_betaEnsemble`). So in Corollary 3.1 `Q` is a probability measure: this follows from the hypothesis on the laws."
9. **`comparator/README.md`, table; `README.md`, "Statements".** The definitions do not come only from the two `Defs.lean`. `kernel`, `IsONB`, `IsSectionSpace` are from `FeketeManifolds/Abstract/Defs.lean`, `valₗ` from `FeketeManifolds/Geometry/Sections.lean`, `bergmanMeasure` from `Expectation.lean`, `sectionSpace` from `Bundle.lean`, `IsOrthonormalFamily` and `IsLipschitzOne` from `Concentration.lean`. Fix: "(copied from the project, most of them from …)" and "The main definitions are in …".
10. **`comparator/README.md`, "What is not in the list".** `norm_det_sq_eq_det_kernel` (`Determinantal.lean`) is in the table of `README.md` and not in the list of the 19 theorems. Add it.
11. **`blueprint/QUALITY_PASS.md`** says that `Domination.lean` and `Concentration.lean` are not included, but `README.md` cites it for all of `BetaEnsembles/`. Update it when the second pass is merged.
12. **`formalization.yaml`, `review` and `automation`.** Say `reviews/rv1–rv4`, and that the fourth referee read the final documents. Check `wall_time: "about 5 hours"`: the first commit is of 04:24 and the last one of 05:12 on the same day.

## What was checked
**Tables.** All 25 declarations of the two tables of `README.md` exist in the files given there and say what the tables say. The 19 names of `config.json` are those of the challenge file and of the yaml, and the 19 statements are textually the same as in the project. No theorem statement present at the tag `scaffold-reviewed` has changed. There is no `sorry`, `axiom` or `native_decide` in the sources. The vendored directories are identical to commit `1e79e718` of MR3459956. The versions in "Building" agree with `lake-manifest.json` and `lean-toolchain`.

**Definitions and statements.**
* `wasserstein`: infimum over all measures with the two marginals; if there is none (for example `N = 0`) it is `⊤`, so a junk value never helps an upper bound. As a function of the configuration it is continuous (`continuous_wasserstein_empiricalMeasure`), so the `∫⁻` of Theorem 1.2 is the true expectation.
* `normalize`, `bundleEnsemble`: a zero measure would make Theorem 1.2 and the corollaries empty, but it does not occur (finding 8).
* `Q`: `Q.map (x k)` is a probability measure and `x k` is a.e. measurable, so `Q` has mass 1. The hypotheses are satisfiable: take the product of the laws.
* `IsCurvatureMeasure`, `IsVolume`: they determine the measure on the measurable subsets of the charts, hence everywhere; the constants `2ⁿ n!` and `√det g` are right. `complexHessian` is `∂²u/∂zⱼ∂z̄ₖ`. With `|e|² = e^{-φ}` the constant `(2π)⁻ⁿ/n!` of `finrank_sections_asymptotics` is `c₁(L)ⁿ/n!`.
* `IsPositive`: strict positivity at every point, in every frame.
* `IsOrthonormalFamily`, `IsLipschitzOne`: the usual ones; the distance is `#(S \ T) + #(T \ S)`, with multiplicity. The measurability of `F` is an explicit hypothesis.
* `kernel` is `0` without an orthonormal basis; one exists under the hypotheses of the theorems that use it.
* Quantifiers: in Theorem 1.2 `C` is chosen before `β`, `k` and the basis; in the corollaries `C` is not random; in the Remark `c` is chosen before `k` and `E`. All are at least as strong as the paper.

**Errata.** E-01 to E-13 are all in the printed PDF on the pages given, all are mistakes, and the corrections are right. The numbers in C-05 (Theorems 3.4 and 3.5 of Pemantle and Peres) and both bounds agree with arXiv:1108.0687. C-01 to C-09 and S-01 are true. The English is clear.

**`fixed/`.** `CHANGES.md` agrees with `corrections.py` and with the red marks. Except for findings 1 and 2 the changes are true, consistent and minimal. A word-by-word comparison with the print found no lost or added formula, reference or figure; the other differences are typesetting (dashes, `|dρ|` for `d|ρ|`, data of the bibliography) and finding 4.
