# Referee 2: theorem of Pemantle and Peres (document B)

Files: `blueprint/B_pemantle_peres.md`, `BetaEnsembles/{FederMihail,Rayleigh,Domination,Concentration}.lean`. Every step was rechecked by hand as a new proof; the finite statements were tested numerically.
The source [14] (arXiv:1108.0687) was read for the constants and for the distance.

## Verdicts
| Module | Statements | Written proof |
|---|---|---|
| `FederMihail` | true, accept | correct and complete |
| `Rayleigh` | true, accept | correct and complete |
| `Domination` | true, accept after F1 | correct; F3, F4 make it literal |
| `Concentration` | true and faithful, accept after F2 | correct; F5–F7 make it literal |

**No blocker, no major.** F1 and F2 change frozen statements (superfluous hypotheses), so apply them before the tag. The rest is text.

## Findings
**F1 (minor, statement) `sum_sum_sqDet_mul_le`: `hc : 0 ≤ c` is superfluous.** The proof never uses it (`hF` needs only `|f̃(S∪{e}) - f̃(S∪{y})| ≤ c`), and it follows from `hf` and `x`:
`(abs_nonneg _).trans (hf.abs_update_sub_le y 0 (y 0))` for any `y : Fin (m+2) → X` (compiled). An implementer would hit the rule "unused hypothesis: stop". Fix: delete `(hc : 0 ≤ c)`.
In the document, `c ≥ 0` in `abs_condMean_sub_le` has the same one-line reason (`N = m+1 > 0` and a point exists); say it. For `N = 0`, `c` may be negative, which is harmless since only `c²` occurs.

**F2 (minor, statement) `integral_exp_mul_sqDet_le`: `hZ` is superfluous.** If `∫ sqDet = 0`, then `sqDet = 0` a.e. (it is `≥ 0` and integrable), so both sides are `0` (compiled, given integrability). Fix: delete `hZ`, and treat `Z = 0` first in the proof.
This also simplifies the induction: the hypothesis applies to every `x` with `v x ≠ 0`, without the case `J(x) = 0` in the inner step.

**F3 (minor, proof) `sum_sum_sqDet_mul_le`: the multiplicities `(m+2)(m+1)` and `(m+2)` are right (checked by enumeration) but "by symmetry" is not a literal step.** Proposed helper: if `g : (Fin (n+1) → E) → ℝ` is symmetric and `0` on non-injective tuples, then
`∑_t [a ∈ range t] g t = (n+1) ∑_{s : Fin n → E} g (Fin.cons a s)`. Proof: an injective `t` takes the value `a` at exactly one `i`; sum over `i`, write `t = Fin.insertNth i a s`, and move `i` to `0` by symmetry.
Use it for `a = none`, and for the first family again for `a = some none` with `s ↦ g (cons none s)`, which is again symmetric and `0` on non-injective tuples. The remaining tuples with a value in `{none, some none}` have weight `0` (repetition) or are excluded, so `s = some ∘ some ∘ u`.

**F4 (minor, proof) `integral_nonpos_of_sum_nonpos`: name the limit.** `M^{\underline L}/M^L → 1` is `isEquivalent_descFactorial` (`Mathlib/Analysis/SpecialFunctions/Choose.lean`). Say also that `B ≥ 0` because `X` is not empty when `μ ≠ 0`, and that the pairs to discard are those whose *joint* map `Fin a ⊕ Fin b → Fin M` is not injective (the document does this correctly).

**F5 (minor, proof) `integral_exp_mul_sqDet_le`: the matrix `A` with `A v(x) = e₁`.** I did not find this in Mathlib as such. Explicit alternative: choose `i₀` with `v(x)_{i₀} ≠ 0`, subtract `(v(x)_i/v(x)_{i₀})·row i₀` from the row `i ≠ i₀` (`Matrix.det_eq_of_forall_row_eq_smul_add_const`) and expand along the first column (`Matrix.det_succ_column_zero`):
`sqDet v (cons x y) = ‖v(x)_{i₀}‖² · sqDet v' y`, `v'(y)_i = v(y)_{i₀.succAbove i} - (v(x)_{i₀.succAbove i}/v(x)_{i₀}) v(y)_{i₀}`. `v'` is measurable and bounded by a constant that depends on `x`; this is allowed because the induction is over all `v, R, f`.

**F6 (minor, proof) `integral_exp_mul_sqDet_le`: measurability is not mentioned.** Hoeffding's lemma needs `condMean` a.e. measurable: `condMass` and the numerator are integrals with a parameter (`StronglyMeasurable.integral_prod_right'`). The interval is `[I, I+2c]`, `I = inf {g(x) : J(x) ≠ 0}`; `π{J = 0} = 0`, so no extension by a constant is needed (`hasSubgaussianMGF_of_mem_Icc` asks for an a.e. bound).

**F7 (minor, proof) library names.** All compiled in the store:
- `exists_bounded_generators`: `TauCeti.pi_withDensity` (module `TauCeti.MeasureTheory.Measure.PiWithDensity`) is exactly the statement that the document tells the reader to search for.
- `partitionFunction_two`: `MeasureTheory.integral_norm_det_sq` (module `TauCeti.MeasureTheory.Integral.Determinant.Andreief`) gives `∫ ‖det‖² = N!` directly, with hypotheses of the same form as `memLp` and `integral_eq`; `TauCeti.integral_determinantalDensity` has the factor `1/N!`.
- `sum_detWeight_mul_prod`: `MeasureTheory.integral_prod_mul_norm_det_sq` is the weighted version.
- `measureReal_betaEnsemble_two_le`: `ProbabilityTheory.measure_ge_le_exp_mul_mgf`.

**F8 (minor, text) introduction of document B.** "strong Rayleigh, hence negatively associated, hence the stochastic covering property" is not a chain of implications. [14, Prop. 2.2] uses negative association of *all conditionings* and *homogeneity*. This is what `IsNegDep` contains, so the Lean statements are right. Proposed text:
"determinantal measures are strong Rayleigh, hence all their conditionings are negatively associated (Feder–Mihail); with homogeneity this gives the stochastic covering property".

**F9 (minor, NOTEBOOK C-05).** The bound `exp(-a²/(8N))` is not new: it is [14, Theorem 3.4] (homogeneous processes). The constant quoted on p. 386 agrees with [14, Theorem 3.5]. So there is no erratum there; add the reference to C-05 and to the docstring of `pemantle_peres_homogeneous`.

## What was checked
**Feder–Mihail.** `w(ef)w(ēf̄) ≤ w(ef̄)w(ēf)` divided by `ab` is `p₁(1-p₀) ≤ (1-p₁)p₀`, i.e. `p₁ ≤ p₀`. The covariances with `1_f`, `f ≠ e`, add up to `Cov₁(G, m-1) = 0`, and the terms with `p₁(f) ∈ {0,1}` are `0`; so in case 1 some `f` with `0 < p₁(f) < 1` has covariance `≥ 0`.
This `f` is free for `w` and for neither restriction, and restricting creates no free letter: `d` decreases in both branches. `p₀ ≥ p₁ > 0`, so the family `{e ∉ T, f ∈ T}` is not empty; if `p₀ = 1` then `E₁G ≤ g₊ ≤ E₀F₀`. If `a = 0` or `b = 0` both sides are `0`.
Case 2: `T = S∪{y}` with `y ∉ S`, `y ≠ e`, `#S+1 = m`, exactly the hypotheses of `hF`. `m = 0` gives `a = 0`.

**Rayleigh.** The `2×2` determinant is `(1+α)(1+γ)-|δ|²`; the semidefinite case follows by continuity. `q₀ + q_e` etc. are the values at `z_e, z_f ∈ {0,1}`. In the limit `λ → ∞` the exponent `#(T∩A) - #A` is `≤ 0`, with equality only for `A ⊆ T`; both sides have the factor `λ^{2#A}`. `e` or `f` in `A∪B`, and `A∩B ≠ ∅`, are treated correctly.

**Domination.** With `Φ(u,s) = D(x,x',u)D(x,s)(f(x,x',u)-f(x,s)-c)` the double integral is `qJ(x)(C-g(x)-c)`; with `-f`, and with `x'`, one gets `2c`. `q = 0`: the null sets in the coordinates without `yⱼ` have null preimages, `J(x) > 0` gives a good `y`, so `v(x') = αv(x)` with `α ≠ 0`, and the difference is `≤ c`.
`m = 0`, `μ = 0`, `a+b = 0` are right.

**Concentration.** Interval of length `2c`: Hoeffding gives `(2c)²t²/8 = c²t²/2` per point, total `N c²t²/2`; `t = a/(Nc²)` gives `-a²/(2Nc²)`; `c = 2` gives `-a²/(8N)`. `16(a+2N) ≥ 8N` gives the quoted bound (compiled).
Junk values: `N = 0` or `c = 0` gives `exp(-a²/0) = 1`, a trivial bound. In `pemantle_peres` with `N = 0`: `a > 0` empty set, `a = 0` bound `3`. `-a ^ 2` is `-(a²)`. For `N ≥ 1` orthonormality forces `μ ≠ 0`, so `X` is not empty. The law is a probability measure (`Z = N!`, also for `N = 0`).
σ-finite reduction: `μ' = k dμ` has mass `N`; if `k(xⱼ) = 0` the column vanishes and both densities are `0`; `N = 0` is right.

**Distance.** `#(S∖T)+#(T∖S)` is the total mass of `|S-T|`, the unit used in [14] (adding a point costs 1, moving a point costs 2). If the total variation distance is read as `sup_A |S(A)-T(A)|`, it is smaller, so a function Lipschitz-1 for it satisfies `IsLipschitzOne`: the Lean theorem covers both readings.
Processes with exactly `N` points and orthonormal families of `N` functions are the same class.

## Numerical tests (all passed)
| Statement | Test | Worst value |
|---|---|---|
| `neg_corr`, `feder_mihail` | 43627 random weights, `m ≤ 4`, `#E ≤ 7`, zero and parallel vectors, scales up to `e^{±9}`, extremal `F₁(S) = min_y F₀(S∪y)` | excess `≤ 4e-15` (rounding) |
| `det_mul_det_le_of_posSemidef` | same run, `G` of every rank, `v` parallel to `u` | excess `≤ 4e-24` |
| `sum_detWeight_mul_prod` | 600 cases in exact integer arithmetic, `z` of both signs, all tuples, `m = 0`, `E = ∅` | exact equality |
| multiplicities in F3 | 300 exact enumerations | no failure |
| `sum_sum_sqDet_mul_le` | 25634 cases, `M ≤ 4`, repeated sample points, `x = x'`, zero and parallel vectors | `≤ 0` |
| `abs_condMean_sub_le` | same run, atomic `μ` with null atoms | `1.37 c` (bound `2c`; so `c` would be false) |
| the same, `v(x') = αv(x)` | 3000 cases | `1.00 c` (bound `c`) |
| `integral_exp_mul_sqDet_le` | same run, 6 values of `t` | `0.25` of the exponent allowed |
| tail bound `exp(-a²/(2Nc²))` | same run | never exceeded |
