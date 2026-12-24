# Notebook: mistakes, clarifications and simplifications (MR3831027)

T. Carroll, J. Marzo, X. Massaneda, J. Ortega-Cerdà, *Equidistribution and β-ensembles*, Ann. Fac. Sci. Toulouse Math. (6) 27 (2018), 377–387. Pages and numbers of the journal.
**Theorem 1.2 and Corollary 3.1 are true as stated**, up to the clarifications E-05 and C-03. No gap was found in the main argument.

## Errata
- **E-01, p. 377.** With `|eᵢ|²_φ = e^{-φᵢ}` the compatibility condition is `φᵢ - φⱼ = log |g_{ij}|²` (printed `log |g_{ij}|`).
- **E-02, p. 378.** In the definition of `det(sᵢ(xⱼ))` the permutations are in `S_N`, not `S_n`; and `σ` is also the name of the measure.
- **E-03, p. 378.** `|det(sᵢ(xⱼ))|²_φ = |det K(xᵢ,xⱼ)|_φ` holds for an *orthonormal* basis; for another basis there is a constant factor.
- **E-04, p. 378, Definition 1.1.** It is given for `L` and `N`, but it names the metric of `(Lᵏ)^{⊠N_k}`: it should be `L^{⊠N}`.
- **E-05, p. 380, Theorem 1.2.** "from `μ_k` to `μ`" should be "to `ν`".
- **E-06, p. 385.** In the first estimate after (2.3) the factor `N_k` is missing: `∫ d|K_k| dσ ≲ N_k ∫₀^∞ σ({h(d) > s}) ds`.
- **E-07, p. 385.** `|z-w|²/((1+|z|²)(1+|w|²))` is a quarter of the square of the chordal distance of the unit sphere: `d` coincides with it up to the factor `2` (or for the sphere of diameter 1).
- **E-08, p. 386.** The functional `f(σ) = nW(σ/n, ν)` has Lipschitz constant `diam X`, not `1`: the distance is bounded by `diam X` times the total variation. It is enough to normalize the diameter, or to change the constant in `α_k`.
- **E-09, p. 386.** `C` in `α_k = C√(log k)` cannot be just the constant of Theorem 1.2: for `n = 1` one needs `C` large to have `exp(-α_k² N_k/k) ≲ k⁻²`.
- **E-10, p. 387.** In the last display `11√α_k/√k` should be `11α_k/√k`.
- **E-11, p. 386.** "any realization of the spherical ensemble satisfies … almost surely": the statement is almost sure, not for any realization.

## Clarifications
- **C-01.** `μ_k` is defined only if `N_k ≥ 1`. This holds for large `k`; Theorem 1.2 is proved for all `k ≥ 1` with `N_k ≥ 1`.
- **C-02.** The constant of Theorem 1.2 does not depend on `β ≥ 1`: the proof gives `𝔼W(μ_k,b_k) ≤ sup_y ∫ d(x,y)|K_k(x,y)|dσ(x)` for all `β`.
- **C-03.** For `n = 1` the proof gives `O(√(log k)/√k)`, better than the printed `O(log k/√k)`. The independence of the configurations for different `k` is not used.
- **C-04, p. 382.** `𝔼‖ℓⱼ‖_β^β = 1`: the inequality `≤ 1` is what is used. Where the determinant vanishes `ℓⱼ` is not defined; it is a null set for the ensemble.
- **C-05, p. 386.** The theorem of Pemantle and Peres for a process with exactly `N` points holds with the bound `exp(-a²/(8N))`; this is what is proved, and it implies the quoted one.
- **C-06, p. 383, Remark.** The lower bound holds for all sets `E` with `#E ≤ Dkⁿ`; it is not necessary that `#E ≳ kⁿ`.

## Simplifications
- **S-01, p. 383, Remark.** Without Vitali's lemma: `σ({d(x,E_k) < δ/√k}) ≤ #E_k·C(δ/√k)^{2n} ≤ 1/2` for small `δ`, so `∫d(x,E_k)dσ ≥ δ/(2√k)`. (The proof of the paper is the one formalized.)
