/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Concentration
public import BetaEnsembles.Lagrange

/-!
# The case `β = 2` (p. 378)

For `β = 2` the ensemble of a space of sections is determinantal: its correlation functions are the
determinants of the Bergman kernel.
-/

public section

open MeasureTheory Metric Set Module
open scoped ComplexConjugate ENNReal

namespace BetaEnsembles

open FM (IsSectionSpace IsONB kernel)

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {H : Submodule ℂ (X → ℂ)} {N : ℕ}

omit [CompactSpace X] in
/-- There are unit frames in which all the sections are measurable. -/
theorem exists_measurable_frame (hH : IsSectionSpace H) :
    ∃ u : X → ℂ, (∀ x, ‖u x‖ = 1) ∧ ∀ s ∈ H, Measurable fun x ↦ u x * s x := by
  sorry

/-- `|det (sᵢ(xⱼ))|² = det (K(xᵢ, xⱼ))` (p. 378). The basis must be orthonormal. -/
theorem norm_det_sq_eq_det_kernel (hH : IsSectionSpace H) {b : Basis (Fin (finrank ℂ H)) ℂ H}
    (hb : IsONB V H b) (x : Fin (finrank ℂ H) → X) :
    ((‖(evalMatrix (fun i ↦ (b i : X → ℂ)) x).det‖ ^ 2 : ℝ) : ℂ) =
      (Matrix.of fun i j ↦ kernel V H (x i) (x j)).det := by
  sorry

/-- The ensemble with `β = 2` is the law of an orthonormal family of measurable functions. -/
theorem exists_isOrthonormalFamily (hH : IsSectionSpace H) (b : Basis (Fin N) ℂ H) :
    ∃ φ : Fin N → X → ℂ, IsOrthonormalFamily V φ ∧
      betaEnsemble V (fun i ↦ (b i : X → ℂ)) 2 = betaEnsemble V φ 2 ∧
      ∀ x y, ‖kernel V H x y‖ = ‖∑ i, φ i x * conj (φ i y)‖ := by
  sorry

/-- "When `β = 2` the process is determinantal" (p. 378): the correlation measure of order `k` has
the density `det (K(yᵢ, yⱼ))`. -/
theorem sum_map_betaEnsemble_two (hH : IsSectionSpace H) (b : Basis (Fin N) ℂ H) (k : ℕ) :
    ∑ a : Fin k ↪ Fin N, (betaEnsemble V (fun i ↦ (b i : X → ℂ)) 2).map (fun x ↦ x ∘ a) =
      (Measure.pi fun _ ↦ V).withDensity fun y ↦
        ENNReal.ofReal (Matrix.of fun i j ↦ kernel V H (y i) (y j)).det.re := by
  sorry

end BetaEnsembles
