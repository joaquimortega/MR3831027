/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Defs
public import FeketeManifolds.Abstract.Kernel

/-!
# The β-ensemble of a space of sections and the Lagrange sections (Section 1.2)

`H` is a finite dimensional space of functions such that the products `s * conj t` are continuous
(`FM.IsSectionSpace`): the space `H⁰(X, Lᵏ)` in unit frames. The functions themselves may be not
measurable, so all the integrals are of moduli of determinants.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Module
open scoped ComplexConjugate ENNReal

namespace BetaEnsembles

open FM (IsSectionSpace)

variable {X : Type*} {N : ℕ}

/-- The Lagrange function `ℓⱼ` of p. 382: the quotient of the determinants, with `y` in the place of
`xⱼ` in the numerator. -/
def lagrange (s : Fin N → X → ℂ) (x : Fin N → X) (j : Fin N) (y : X) : ℂ :=
  (evalMatrix s (Function.update x j y)).det / (evalMatrix s x).det

/-- The definition of `ℓⱼ` with cofactors, p. 382. -/
theorem lagrange_eq_sum (s : Fin N → X → ℂ) (x : Fin N → X) (j : Fin N) (y : X) :
    lagrange s x j y = (evalMatrix s x).det⁻¹ * ∑ i, (evalMatrix s x).adjugate j i * s i y := by
  sorry

/-- `ℓⱼ` is in the space of the sections `sᵢ`. -/
theorem lagrange_mem {H : Submodule ℂ (X → ℂ)} {s : Fin N → X → ℂ} (hs : ∀ i, s i ∈ H)
    (x : Fin N → X) (j : Fin N) : lagrange s x j ∈ H := by
  sorry

/-- `ℓⱼ(xᵢ) = δᵢⱼ` (p. 382). -/
theorem lagrange_apply (s : Fin N → X → ℂ) {x : Fin N → X} (hx : (evalMatrix s x).det ≠ 0)
    (i j : Fin N) : lagrange s x j (x i) = if i = j then 1 else 0 := by
  sorry

/-- The identity (1.5) before division. -/
theorem norm_lagrange_rpow_mul (s : Fin N → X → ℂ) {x : Fin N → X}
    (hx : (evalMatrix s x).det ≠ 0) (j : Fin N) (y : X) (β : ℝ) :
    ‖lagrange s x j y‖ ^ β * ‖(evalMatrix s x).det‖ ^ β =
      ‖(evalMatrix s (Function.update x j y)).det‖ ^ β := by
  sorry

/-- The Lagrange functions reproduce the space: `s = ∑ⱼ s(xⱼ) ℓⱼ`. -/
theorem sum_mul_lagrange {H : Submodule ℂ (X → ℂ)} (b : Basis (Fin N) ℂ H) {x : Fin N → X}
    (hx : (evalMatrix (fun i ↦ (b i : X → ℂ)) x).det ≠ 0) {s : X → ℂ} (hs : s ∈ H) (y : X) :
    s y = ∑ j, s (x j) * lagrange (fun i ↦ (b i : X → ℂ)) x j y := by
  sorry

section Ensemble

variable [MeasurableSpace X]

/-- The β-ensemble does not see a constant factor of the reference measure. -/
theorem betaEnsemble_smul_measure (V : Measure X) [IsFiniteMeasure V] (s : Fin N → X → ℂ) (β : ℝ)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤) : betaEnsemble (c • V) s β = betaEnsemble V s β := by
  sorry

variable [MetricSpace X] [CompactSpace X] [BorelSpace X] {V : Measure X} [IsFiniteMeasure V]
  [V.IsOpenPosMeasure] {H : Submodule ℂ (X → ℂ)}

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
/-- The modulus of the determinant is a continuous function of the configuration. -/
theorem continuous_norm_det (hH : IsSectionSpace H) {s : Fin N → X → ℂ} (hs : ∀ i, s i ∈ H) :
    Continuous fun x ↦ ‖(evalMatrix s x).det‖ := by
  sorry

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [MetricSpace X] in
/-- The determinant of a basis is not identically zero. -/
theorem exists_det_ne_zero (b : Basis (Fin N) ℂ H) :
    ∃ x, (evalMatrix (fun i ↦ (b i : X → ℂ)) x).det ≠ 0 := by
  sorry

/-- The normalization constant `Z_N(β)` is positive and finite. -/
theorem partitionFunction_ne (hH : IsSectionSpace H) (b : Basis (Fin N) ℂ H) {β : ℝ}
    (hβ : 0 < β) : partitionFunction V (fun i ↦ (b i : X → ℂ)) β ≠ 0 ∧
      partitionFunction V (fun i ↦ (b i : X → ℂ)) β ≠ ⊤ := by
  sorry

/-- The law (1.1) is a probability measure. -/
theorem isProbabilityMeasure_betaEnsemble (hH : IsSectionSpace H) (b : Basis (Fin N) ℂ H) {β : ℝ}
    (hβ : 0 < β) : IsProbabilityMeasure (betaEnsemble V (fun i ↦ (b i : X → ℂ)) β) := by
  sorry

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- "The random point process is independent of the choice of basis" (p. 378). -/
theorem betaEnsemble_basis_eq (b b' : Basis (Fin N) ℂ H) (β : ℝ) :
    betaEnsemble V (fun i ↦ (b i : X → ℂ)) β = betaEnsemble V (fun i ↦ (b' i : X → ℂ)) β := by
  sorry

/-- The exchange of `xⱼ` and a new point `y`, used twice in the paper (p. 382 and p. 385): by (1.5)
`∫ (∫ |ℓⱼ(y)|^β g(xⱼ, y) dV(y)) ρ(x) dV^N(x) ≤ ∫ (∫ g(y, xⱼ) dV(y)) ρ(x) dV^N(x)`. -/
theorem lintegral_lintegral_lagrange_le (hH : IsSectionSpace H) (b : Basis (Fin N) ℂ H) {β : ℝ}
    (hβ : 0 < β) (j : Fin N) {g : X → X → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖lagrange (fun i ↦ (b i : X → ℂ)) x j y‖ ^ β) * g (x j) y ∂V
        ∂(betaEnsemble V (fun i ↦ (b i : X → ℂ)) β) ≤
      ∫⁻ x, ∫⁻ y, g y (x j) ∂V ∂(betaEnsemble V (fun i ↦ (b i : X → ℂ)) β) := by
  sorry

/-- `𝔼 ‖ℓⱼ‖_β^β ≤ 1` (p. 382), for a probability measure `V`. -/
theorem lintegral_norm_lagrange_rpow_le [IsProbabilityMeasure V] (hH : IsSectionSpace H)
    (b : Basis (Fin N) ℂ H) {β : ℝ} (hβ : 0 < β) (j : Fin N) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖lagrange (fun i ↦ (b i : X → ℂ)) x j y‖ ^ β) ∂V
      ∂(betaEnsemble V (fun i ↦ (b i : X → ℂ)) β) ≤ 1 := by
  sorry

end Ensemble

end BetaEnsembles
