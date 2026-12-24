/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.AlmostSure
public import BetaEnsembles.Sphere.Sections

/-!
# The spherical ensemble

Theorem 1.2 and Corollary 3.1 for the spherical ensemble, with the chordal distance, and its density
(1.2) in the plane.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace BetaEnsembles

namespace Main

open FM (wasserstein)

/-- The density (1.2) in the plane is the density `∏_{i<j} ‖Pᵢ - Pⱼ‖²` on the sphere (p. 380). -/
theorem map_planarEnsemble (N : ℕ) :
    (planarEnsemble N).map (fun z i ↦ invStereo (z i)) = sphericalEnsemble N 2 := by
  sorry

/-- The spherical ensemble is invariant under the isometries of the sphere (p. 380). -/
theorem map_sphericalEnsemble (N : ℕ) (β : ℝ)
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (sphericalEnsemble N β).map (fun P i ↦ (⟨U (P i), by simp⟩ : S2)) = sphericalEnsemble N β := by
  sorry

/-- **Theorem 1.2 for the spherical ensemble**, for all `β ≥ 1` and any number `N ≥ 1` of
points. -/
theorem theorem1_2_sphere : ∃ C : ℝ, ∀ β : ℝ, 1 ≤ β → ∀ N : ℕ, 1 ≤ N →
    ∫⁻ P, wasserstein (empiricalMeasure P) sphereArea ∂(sphericalEnsemble N β) ≤
      ENNReal.ofReal (C / √N) := by
  sorry

/-- **Corollary 3.1 for the spherical ensemble** (p. 386), with `√(log k)`. -/
theorem corollary3_1_sphere_sqrt_log {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {P : ∀ k : ℕ, Ω → Fin k → S2} (hP : ∀ k, AEMeasurable (P k) Q)
    (hlaw : ∀ k, Q.map (P k) = sphericalEnsemble k 2) :
    ∃ C : ℝ, ∀ᵐ ω ∂Q, ∀ᶠ k : ℕ in atTop, wasserstein (empiricalMeasure (P k ω)) sphereArea ≤
      ENNReal.ofReal (C * √(Real.log k) / √k) := by
  sorry

/-- **Corollary 3.1 for the spherical ensemble** (p. 386), as printed: `W(μ_k, ν) = O(log k / √k)`
almost surely. -/
theorem corollary3_1_sphere {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {P : ∀ k : ℕ, Ω → Fin k → S2} (hP : ∀ k, AEMeasurable (P k) Q)
    (hlaw : ∀ k, Q.map (P k) = sphericalEnsemble k 2) :
    ∃ C : ℝ, ∀ᵐ ω ∂Q, ∀ᶠ k : ℕ in atTop, wasserstein (empiricalMeasure (P k ω)) sphereArea ≤
      ENNReal.ofReal (C * Real.log k / √k) := by
  sorry

end Main

end BetaEnsembles
