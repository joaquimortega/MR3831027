# B. The theorem of Pemantle and Peres

Quoted on p. 386: for a determinantal process `Z` of `N` points and `f` Lipschitz-1 on finite counting measures (total variation distance), `ℙ(f-𝔼f ≥ a) ≤ 3 exp(-a²/(16(a+2N)))`. It is not in Mathlib nor Tau Ceti, so it is proved.
A determinantal process with exactly `N` points has as kernel a projection of rank `N`; its law on tuples has the density `|det(φᵢ(xⱼ))|²/N!`. The original proof: determinantal measures are strong Rayleigh, a property that conditioning preserves; so all the conditionings are negatively associated (Feder–Mihail), and with homogeneity this gives
the stochastic covering property, hence the increments of the Doob martingale are bounded, and Azuma–Hoeffding. Here is the same proof, written for this class. The passage from finite sets to a general space is done by averaging over samples.

## B1 `FederMihail.lean` (only Mathlib)
Weight `w` on subsets of a finite `E`. `IsNegDep m w`: `w ≥ 0`, supported on `#T=m`, and for all `A, B` and `e≠f` the weight restricted to `{A⊆T, B∩T=∅}` has `w(ef)w(ē f̄) ≤ w(e f̄)w(ē f)`.
* `restrict_mem`, `restrict_notMem`: replace `A` by `A∪{f}`, or `B` by `B∪{f}`; `∑_T [f∈T]w(T)` with a filter is the sum over the smaller filter (`Finset.sum_filter`, `Finset.sum_congr`).
* **`feder_mihail`.** Notation: `a=∑_{T∋e}w`, `b=∑_{T∌e}w`, `G(T)=F₁(T\{e})`. Claim `(∑_{T∋e}wG)·b ≤ (∑_{T∌e}wF₀)·a`. Strong induction on the number `d(w)` of `f≠e` that are *free*: there are `T∋f` and `T'∌f` with `w(T),w(T')>0`.
  If `a=0` or `b=0` then `w=0` on that family and both sides are `0`. Assume `a,b>0`; `E₁`, `E₀` are the means for `w/a` on `{T∋e}` and `w/b` on `{T∌e}`; `p₁(f)=E₁[f∈T]`, `p₀(f)=E₀[f∈T]`. By `neg_corr` (`A=B=∅`): `p₁(1-p₀) ≤ (1-p₁)p₀`, i.e. `p₁(f) ≤ p₀(f)`.
  - *Case 1: some `f≠e` has `0<p₁(f)<1`.* Under `E₁`, `∑_{f≠e}1_f = m-1` is constant, so `∑_{f≠e}Cov₁(G,1_f)=0`, and the terms with `p₁(f)∈{0,1}` vanish. So there is `f≠e` with `0<p₁(f)<1` and `Cov₁(G,1_f) ≥ 0`, i.e. `g₊:=E₁[G|f] ≥ g₋:=E₁[G|¬f]`.
    `f` is free for `w`, and it is not free for `w|_{f}` nor `w|_{¬f}`, while a letter free for a restriction is free for `w`: `d` decreases. By induction `g₊ ≤ E₀[F₀|f]` (if `p₀(f)>0`, which holds since `p₀≥p₁>0`) and `g₋ ≤ E₀[F₀|¬f]` if `p₀(f)<1`.
    So `E₁G = p₁g₊+(1-p₁)g₋ ≤ p₀g₊+(1-p₀)g₋ ≤ E₀F₀`; if `p₀=1` the last term is absent.
  - *Case 2: `p₁(f)∈{0,1}` for all `f≠e`.* Then `w` restricted to `{T∋e}` is supported on one set `T₁=S∪{e}`, `S={f≠e : p₁(f)=1}`, `#S=m-1`, and `E₁G=F₁(S)`. For `f∈S`: `p₀(f)≥p₁(f)=1`. So each `T∌e` with `w(T)>0` contains `S`, and `#T=m`, so `T=S∪{y}` with `y∉S`, `y≠e`; `F₀(T) ≥ F₁(S)` by `hF`. Hence `E₀F₀ ≥ E₁G`.
  In Lean avoid division: work with the sums `w(ef)`, `w(e f̄)`, …, or define the means and clear denominators at the end. The induction uses the *same* `F₀, F₁`.

## B2 `Rayleigh.lean`
* `sqDet_comp_perm`: `det_permute'` (sign of modulus 1). `sqDet_eq_zero`: two equal columns.
* `det_mul_det_le_of_posSemidef`. For `G` positive definite, `det(G+uu*) = det G (1+α)`, `det(G+vv*)=det G(1+γ)`, `det(G+uu*+vv*) = det G((1+α)(1+γ)-|δ|²)` with `α=u*G⁻¹u ≥0`, `γ=v*G⁻¹v`, `δ=u*G⁻¹v` (`Matrix.det_add_mul`/`det_one_add_mul_comm` with the `m×2` matrix `(u v)`; or the rank one lemma twice).
  Determinants of positive semidefinite matrices are real and `≥0`. So `det G·det(G+uu*+vv*) ≤ det(G+uu*)det(G+vv*)`. For `G` semidefinite use `G+εI`, `ε→0⁺`: both sides are continuous in `ε`.
* `sum_detWeight_mul_prod`. Left side `= ∑_{t:Fin m→E} sqDet v t ∏ⱼ z(tⱼ)` (`Finset.sum_fiberwise`; for injective `t` the product over the image is the product over `j`, otherwise `sqDet=0`). Expand `|det(v(tⱼ)ᵢ)|² = ∑_{σ,τ}sgnσ sgnτ∏ⱼ v(tⱼ)_{σj}conj v(tⱼ)_{τj}`, exchange sums
  (`Finset.prod_univ_sum`): `∑_{σ,τ}sgnσ sgnτ∏ⱼ M_{σj,τj}` with `M=∑ₑz_e v_e v_e*`, `= m! det M`. (The measure version is `TauCeti.MeasureTheory.Integral.Determinant.Andreief`, compiled in the store; with `Measure.count` it gives this identity too.)
* `isNegDep_detWeight`. `nonneg`, `card_eq` (`t` injective, image of cardinality `m`). `neg_corr`: let `Q(z)=∑_T w(T)∏_{T}z ` for `z≥0`. Fix `e≠f`; `Q = q₀+q_e z_e+q_f z_f+q_{ef}z_e z_f`, where the `q`'s are the sums over `T` with the prescribed membership of `e,f`, with the factor `∏_{T\{e,f}}z`.
  By the identity with `G=∑_{g≠e,f}z_g v_g v_g*` (semidefinite), `u=v_e`, `v=v_f`: `m! det G=q₀`, `m! det(G+uu*)=q₀+q_e`, …, and the inequality for determinants gives `q₀(q₀+q_e+q_f+q_{ef}) ≤ (q₀+q_e)(q₀+q_f)`, i.e. `q₀q_{ef} ≤ q_eq_f`.
  Now `z=0` on `B`, `z=λ` on `A`, `z=1` elsewhere (if `e` or `f` is in `A∪B`, one factor on the left is `0`; if `A∩B≠∅` everything is `0`). Then `λ^{-#A}q(λ) → ∑ over {A⊆T, B∩T=∅}` as `λ→∞`, since `λ^{#(T∩A)-#A} → [A⊆T]` (finite sums). Divide by `λ^{2#A}` and take limits.

## B3 `Domination.lean`
* `sum_sum_sqDet_mul_le` (finite sample). Letters `E = Option (Option (Fin M))`, `none ↦ x`, `some none ↦ x'`, `some (some i) ↦ ωᵢ`; `pt : E → X`, vectors `v∘pt`, `w = detWeight (v∘pt)` with `m+2` in the place of `m`. `f̃(T) = f(pt∘t)` for any enumeration `t` of `T` if `#T=m+2` (well defined: `f` is symmetric), `0` otherwise.
  `w' = w·[none∈T]` is negatively dependent (`restrict_mem`). Apply `feder_mihail` with `e=some none`, `F₁(S)=f̃(S∪{e})-c`, `F₀=f̃`. Hypothesis `hF` for `#S=m+1`: `S∪{e}` and `S∪{y}` differ in one point, `f̃(S∪{e})-c ≤ f̃(S∪{y})`.
  Conversion to tuples: a sum `∑_{T∋none,e}w(T)h(T)` is `∑_t sqDet(v∘pt)(t)h(im t)` over the `t` whose image contains the two letters; by symmetry it is `(m+2)(m+1)` times the sum over `t=(none, some none, ω∘u)`; similarly `∑_{T∋none, T∌e}` is `(m+2)` times the sum over `t=(none, ω∘s)`. Tuples with repetitions have weight `0`. The factors are the same on both sides of the inequality and cancel.
  Result: `(∑_u D(x,x',ω_u)(f(x,x',ω_u)-c))(∑_s D(x,ω_s)) ≤ (∑_s D(x,ω_s)f(x,ω_s))(∑_u D(x,x',ω_u))`, which is the statement.
* `integral_nonpos_of_sum_nonpos`. If `a+b=0` take `M=0`. If `μ=0` and `a+b>0` one of the two integrals is over a zero measure. Otherwise `m₀=μ(X)>0`; put `P=m₀⁻¹μ`. Integrate the hypothesis over `ω∈X^M` with `P^M`: `∑_{(u,s)}∫Φ(ω_u,ω_s)dP^M ≤ 0`. If the joint map `(u,s):Fin a⊕Fin b→Fin M` is injective the integral is `I=∬Φ dP^a dP^b`
  (marginals of a product measure on distinct coordinates: `measurePreserving_…`, or `iIndepFun` and `Measure.pi`). There are `M^{\underline{a+b}}` such pairs (`Fintype.card_embedding_eq`) and the others contribute at least `-B` each: `M^{\underline{L}}I ≤ B(M^L-M^{\underline{L}})`, `L=a+b`. Divide by `M^L`, `M→∞`: `M^{\underline{L}}/M^L→1` (`Nat.descFactorial`, `tendsto…`). So `I≤0`.
* `abs_condMean_sub_le`, for `v:X→ℂ^{m+1}`. Let `J=condMass`, `g=condMean`; `c≥0`. `|f|` is bounded: any two configurations differ by `m+1` moves, so `|f(x)-f(y)| ≤ (m+1)c`; everything is bounded and measurable on a finite measure space.
  *`m=0`*: `g(x)=f(x)`: `|f(x)-f(x')|≤c`. *`m=m'+1`*: put `q=∫D(x,x',u)dμ^{m'}(u)`, `C=∫f(x,x',u)D(x,x',u)/q`.
  If `q>0`: integrate `sum_sum_sqDet_mul_le` with `integral_nonpos_of_sum_nonpos`: `(Cq)J(x) - q g(x)J(x) - c q J(x) ≤ 0`, i.e. `C-g(x) ≤ c`; with `-f` in the place of `f`: `g(x)-C ≤ c`. The same for `x'` (`D(x',x,u)=D(x,x',u)`, `f` symmetric). So `|g(x)-g(x')|≤2c`.
  If `q=0`: `D(x,x',u)=0` for `μ^{m'}`-almost all `u`. Take `y=(y₁,…,y_m)` with `D(x,y)≠0`; `v(x),v(y₁),…` is a basis, `v(x')=αv(x)+∑βⱼv(yⱼ)`, and `D(x,x',y without yⱼ)=|βⱼ|²D(x,y)`. For almost every `y` (Fubini in the coordinates) the left side is `0` for all `j`, and `J(x)>0`, so there is such a `y` with all `βⱼ=0`: `v(x')=αv(x)`. As `J(x')>0`, `α≠0`. Then `D(x',y)=|α|²D(x,y)` for all `y`, and `|g(x)-g(x')| ≤ sup_y|f(x,y)-f(x',y)| ≤ c`.

## B4 `Concentration.lean`
* `integral_exp_mul_sqDet_le`. Induction on `m`, for all `v, f` at the same time. `m=0`: one point, `sqDet=1`. Step `m→m+1`: by Fubini (`measurePreserving_piFinSuccAbove`, `Fin.cons`) `∫e^{tf}D=∫_x∫_y e^{tf(x,y)}D(x,y)`.
  **Reduction of the inner integral**: if `v(x)=0`, `D(x,·)=0`. Otherwise there is an invertible matrix `A` with `A v(x)=(1,0,…,0)`; expanding along the first column `D(x,y)=|det A|⁻²|det(v'(yⱼ))|²`, where `v'(y)∈ℂ^m` are the last `m` coordinates of `A v(y)`: bounded and measurable. `f(x,·)` is again symmetric and `c`-Lipschitz for moves. So the induction hypothesis (which is homogeneous in `D`) gives, if `J(x)=condMass≠0`,
  `∫_y e^{tf(x,y)}D(x,y) ≤ J(x)exp(t g(x)+m c²t²/2)`, `g=condMean`; if `J(x)=0` both sides are `0` (`D(x,·)=0` almost everywhere).
  Let `Z=∫J dμ`; the probability `π=Z⁻¹J dμ`; `∫g dπ=Z⁻¹∫fD=:E`. By `abs_condMean_sub_le`, `g` takes values in an interval of length `2c` for `π`-almost every `x` (extend by a constant where `J=0`). **Hoeffding's lemma** (`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`, or `mgf_le_of_mem_Icc_of_integral_eq_zero`): `∫e^{t(g-E)}dπ ≤ exp(t²(2c)²/8)=exp(c²t²/2)`. Multiply: `(m+1)c²t²/2`.
* `partitionFunction_two`: `TauCeti.integral_determinantalDensity` (module `TauCeti.Probability.Determinantal.Ensemble`, compiled), or Andréief. `‖·‖^(2:ℝ)=‖·‖^2`.
* `exists_bounded_generators`: `k(x)=∑ᵢ|φᵢ(x)|²`, measurable and finite, `∫k dμ=N`; `μ'=k dμ` (`withDensity`), finite; `v(x)ᵢ=φᵢ(x)/√k(x)` (`0` where `k=0`). Then `|φ-det|²(x)=∏ⱼk(xⱼ)·sqDet v x` (if some `k(xⱼ)=0` the column is `0`), and `Measure.pi μ'=(Measure.pi μ).withDensity ∏k(xⱼ)` (search `pi_withDensity`/`withDensity_pi`; Tau Ceti `MeasureTheory.Measure.WithDensity`).
* `measureReal_betaEnsemble_two_le`: by the previous item the law is `Z⁻¹D dμ'^N`, `Z=N!`. Chernoff: for `t≥0`, `ℙ(f-𝔼f≥a) ≤ e^{-ta}𝔼e^{t(f-𝔼f)} ≤ exp(-ta+Nc²t²/2)`; `t=a/(Nc²)`. If `Nc²=0` the right side is `exp 0=1` (division by zero in Lean). `f` is bounded, so integrable.
* `pemantle_peres_homogeneous`: `f(x)=F({x₁,…,x_N})` is symmetric and moving a point changes the multiset by total variation `≤2`: `c=2`, `2Nc²=8N`.
* `pemantle_peres`: `a²/(16(a+2N)) ≤ a²/(8N)` for `N>0`, `a≥0`. For `N=0`: `f` is constant; if `a>0` the set is empty; if `a=0` the bound is `3`.

## Details for the implementer (from the review)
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

