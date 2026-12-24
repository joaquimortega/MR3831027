/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Lagrange
public import BetaEnsembles.Transport

/-!
# The expected distance to the Bergman measure (Section 2, proof of Theorem 1.2)

The estimate `𝔼 W(μ, b) ≤ sup_y ∫ d(x, y) |K(x, y)| dV(x)`, for a space of sections `H` with
Bergman kernel `K`, `b = N⁻¹ K(x, x) dV` and `β ≥ 1`. This is the argument of p. 384–385.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Module
open scoped ComplexConjugate ENNReal

namespace BetaEnsembles

open FM (IsSectionSpace kernel wasserstein)

variable {X : Type*} [MeasurableSpace X]

/-- The Bergman measure `b(x) = N⁻¹ K(x, x)` (p. 383), as a measure. -/
def bergmanMeasure (V : Measure X) (H : Submodule ℂ (X → ℂ)) : Measure X :=
  V.withDensity fun y ↦ ENNReal.ofReal (‖kernel V H y y‖ / finrank ℂ H)

variable [MetricSpace X] [CompactSpace X] [BorelSpace X] {V : Measure X} [IsFiniteMeasure V]
  [V.IsOpenPosMeasure] {H : Submodule ℂ (X → ℂ)} {N : ℕ}

/-- The Bergman measure is a probability measure. -/
theorem isProbabilityMeasure_bergmanMeasure (hH : IsSectionSpace H) (hN : 0 < finrank ℂ H) :
    IsProbabilityMeasure (bergmanMeasure V H) := by
  sorry

/-- The estimate of the transport plan `p` of p. 384, for a configuration with nonzero
determinant. -/
theorem wasserstein_bergmanMeasure_le (hH : IsSectionSpace H) (b : Basis (Fin N) ℂ H) (hN : 0 < N)
    {x : Fin N → X} (hx : (evalMatrix (fun i ↦ (b i : X → ℂ)) x).det ≠ 0) :
    wasserstein (empiricalMeasure x) (bergmanMeasure V H) ≤ ENNReal.ofReal ((N : ℝ)⁻¹ *
      ∑ j, ∫ y, dist y (x j) * ‖lagrange (fun i ↦ (b i : X → ℂ)) x j y‖ * ‖kernel V H y (x j)‖
        ∂V) := by
  sorry

/-- **The main estimate** (p. 384–385): the off-diagonal bound (2.2) of the Bergman kernel bounds
the expected distance, with the same constant for all `β ≥ 1`. -/
theorem lintegral_wasserstein_bergmanMeasure_le (hH : IsSectionSpace H) (b : Basis (Fin N) ℂ H)
    (hN : 0 < N) {β : ℝ} (hβ : 1 ≤ β) {M : ℝ}
    (hM : ∀ y, ∫ x, dist x y * ‖kernel V H x y‖ ∂V ≤ M) :
    ∫⁻ x, wasserstein (empiricalMeasure x) (bergmanMeasure V H)
      ∂(betaEnsemble V (fun i ↦ (b i : X → ℂ)) β) ≤ ENNReal.ofReal M := by
  sorry

end BetaEnsembles
