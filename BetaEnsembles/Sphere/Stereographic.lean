/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Defs

/-!
# The sphere and the stereographic projection (p. 380)

The normalized area of `𝕊²` is the image of the measure `π⁻¹ (1 + |z|²)⁻² dm(z)` by the inverse of
the stereographic projection, and `‖P - Q‖ = 2 |z - w| / (√(1 + |z|²) √(1 + |w|²))`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace BetaEnsembles

/-- The normalized area is a probability measure. -/
instance isProbabilityMeasure_sphereArea : IsProbabilityMeasure sphereArea := by
  sorry

/-- The area charges every nonempty open set. -/
instance isOpenPosMeasure_sphereArea : sphereArea.IsOpenPosMeasure := by
  sorry

/-- The inverse of the stereographic projection is continuous. -/
theorem continuous_invStereo : Continuous invStereo := by
  sorry

/-- The inverse of the stereographic projection is injective. -/
theorem injective_invStereo : Function.Injective invStereo := by
  sorry

/-- The chordal distance in the stereographic coordinate. -/
theorem dist_invStereo (z w : ℂ) :
    dist (invStereo z) (invStereo w) = 2 * ‖z - w‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2)) := by
  sorry

/-- The measure `π⁻¹ (1 + |z|²)⁻² dm(z)` on the plane. -/
def planarArea : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2))

/-- The normalized area of the sphere in the stereographic coordinate. -/
theorem map_invStereo_planarArea : planarArea.map invStereo = sphereArea := by
  sorry

/-- The moments of the area: `∫ |z|^{2j} (1 + |z|²)^{-d} = j! (d - j)! / (d + 1)!`. -/
theorem integral_planarArea_pow {d j : ℕ} (hj : j ≤ d) :
    ∫ z, ‖z‖ ^ (2 * j) / (1 + ‖z‖ ^ 2) ^ d ∂planarArea =
      (j.factorial * (d - j).factorial : ℝ) / (d + 1).factorial := by
  sorry

/-- Orthogonality of the monomials. -/
theorem integral_planarArea_mul_conj {d i j : ℕ} (hij : i ≠ j) :
    ∫ z, z ^ i * starRingEnd ℂ z ^ j / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ d ∂planarArea = 0 := by
  sorry

/-- The distance to a point `Q` has the distribution `sphereArea {P | dist P Q ≤ r} = r² / 4`. -/
theorem sphereArea_real_closedBall (Q : S2) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 2) :
    sphereArea.real (closedBall Q r) = r ^ 2 / 4 := by
  sorry

end BetaEnsembles
