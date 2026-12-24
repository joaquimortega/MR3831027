# Notebook: mistakes, clarifications and simplifications (MR3831027)

T. Carroll, J. Marzo, X. Massaneda, J. Ortega-Cerdà, *Equidistribution and β-ensembles*, Ann. Fac. Sci. Toulouse Math. (6) 27 (2018), 377–387. Pages and numbers of the journal.
**Theorem 1.2 and Corollary 3.1 are true as stated**, up to the corrections E-05 and E-11 and the clarification C-01. No gap was found in the main argument.

## Errata
- **E-01, p. 377.** With `|eᵢ|²_φ = e^{-φᵢ}` the compatibility condition is `φᵢ - φⱼ = log |g_{ij}|²` (printed `log |g_{ij}|`).
- **E-02, p. 378.** In the definition of `det(sᵢ(xⱼ))` the permutations are in `S_N`, not `S_n`; and `σ` is also the name of the measure.
- **E-03, p. 378.** `|det(sᵢ(xⱼ))|²_φ = |det K(xᵢ,xⱼ)|_φ` holds for an *orthonormal* basis; for another basis there is a constant factor.
- **E-04, p. 378, Definition 1.1.** It is given for `L` and `N`, but it names the metric of `(Lᵏ)^{⊠N_k}`: it should be `L^{⊠N}`.
- **E-05, p. 380, Theorem 1.2.** "from `μ_k` to `μ`" should be "to `ν`".
- **E-06, p. 385.** In the first estimate after (2.3) the factor `N_k` is missing: `∫ d|K_k| dσ ≲ N_k ∫₀^∞ σ({h(d) > s}) ds`.
- **E-07, p. 385–386.** `|z-w|²/((1+|z|²)(1+|w|²))` is a quarter of the square of the chordal distance of the unit sphere: `d` coincides with it up to the factor `2` (or for the sphere of diameter 1).
- **E-08, p. 384 and p. 386.** The total variation dominates `W` only up to the factor `diam X`. The functional `f(σ) = nW(σ/n, ν)` has Lipschitz constant `diam X`, not `1`: the distance is bounded by `diam X` times the total variation. It is enough to normalize the diameter, or to change the constant in `α_k`.
- **E-09, p. 386.** In `α_k = C√(log k)` it is not enough that Theorem 1.2 holds with `C`: for `n = 1` the constant must also be large enough for `exp(-α_k² N_k/k) ≲ k⁻²`. (Theorem 1.2 holds with any larger constant, so there is no problem.)
- **E-10, p. 387.** In the last display `11√α_k/√k` should be `11α_k/√k`.
- **E-11, p. 386.** "any realization of the spherical ensemble satisfies … almost surely": the statement is almost sure, not for any realization.
- **E-12, p. 382.** `𝔼‖ℓⱼ‖_β ≤ 1` is deduced from Jensen's inequality, which needs `β ≥ 1`, while Definition 1.1 allows `β > 0`; for `β < 1` it is false in general. `𝔼‖ℓⱼ‖_β^β ≤ 1`, the one that is used, holds for all `β > 0`.
- **E-13, p. 379.** Misprints: "Fekete sequence for the bundle `H⁰(X,Lᵏ)`" should be "for the bundle `Lᵏ`", and "`dim_ℂ(M) = 1`" should be "`dim_ℂ(X) = 1`".

## Clarifications
- **C-01.** `μ_k` is defined only if `N_k ≥ 1`. This holds for large `k`; Theorem 1.2 is proved for all `k ≥ 1` with `N_k ≥ 1`. The dimension `n` is at least `1`, as is understood in the paper.
- **C-02.** The constant of Theorem 1.2 does not depend on `β ≥ 1`: the proof gives `𝔼W(μ_k,b_k) ≤ sup_y ∫ d(x,y)|K_k(x,y)|dσ(x)` for all `β`.
- **C-03.** For `n = 1` the proof gives `O(√(log k)/√k)`, better than the printed `O(log k/√k)`. The independence of the configurations for different `k` is not used.
- **C-04, p. 382.** `𝔼‖ℓⱼ‖_β^β = 1`: the inequality `≤ 1` is what is used. Where the determinant vanishes `ℓⱼ` is not defined; it is a null set for the ensemble.
- **C-05, p. 386.** The theorem of Pemantle and Peres for a process with exactly `N` points holds with the bound `exp(-a²/(8N))`; this is what is proved, and it implies the quoted one. (It is Theorem 3.4 of Pemantle–Peres, for homogeneous processes; the quoted one is their Theorem 3.5.)
- **C-06, p. 383, Remark.** The lower bound holds for all sets `E` with `#E ≤ Dkⁿ`; it is not necessary that `#E ≳ kⁿ`. The printed proof uses `#E_k ≃ kⁿ`, as it is assumed; for smaller sets take `2 max(#E_k, kⁿ)` balls. The text of `fixed/` is not changed.
- **C-07, p. 379–380, 385.** The spherical ensemble of `k` points is the ensemble of `𝒪(1)^{k-1}`, not of the `k`-th power (for which `N_k = k + 1`); this is why the exponent in the formula of the kernel is `k - 1`. In the formalization the spherical case is proved directly on `𝕊²`, for every number of points and with the chordal distance. The geodesic distance is at most `π/2` times larger, so the results hold for it with another constant.
- **C-08, p. 378.** The error `O(k^{n-1})` in the asymptotics of `N_k` is not needed; the formalization proves `O(k^{n-1/2})`, which is enough.
- **C-09, p. 377.** That the metric `ω` is hermitian is not used: the results hold for the normalized volume `σ` and the distance of any smooth Riemannian metric.

## Not formalized
- Quoted and not used in the proofs: the theorem of Berman, Boucksom and Witt Nyström, Berman's large deviations, Krishnapur's theorem on the eigenvalues of `A⁻¹B`, the results of Bordenave and of Alishahi and Zamani, the full expansion of the Bergman kernel in powers of `1/k` (only (2.1) is proved).
- Side remarks: the error `O(k^{n-1})` (C-08), the limit `β → ∞`, `sup |ℓⱼ| = 1` for Fekete points, `𝔼‖ℓⱼ‖_β ≤ 1` for `β ≥ 1` (only `𝔼‖ℓⱼ‖_β^β ≤ 1`, which is used, is proved), that `W` metrizes the weak-* convergence, and the second Remark of p. 383, which is informal.

## Simplifications
- **S-01, p. 383, Remark.** Without Vitali's lemma: `σ({d(x,E_k) < δ/√k}) ≤ #E_k·C(δ/√k)^{2n} ≤ 1/2` for small `δ`, so `∫d(x,E_k)dσ ≥ δ/(2√k)`. (The proof of the paper is the one formalized.)
