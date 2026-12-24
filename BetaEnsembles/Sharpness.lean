/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Transport
public import FeketeManifolds.Geometry.Volume

/-!
# The rate of convergence cannot be improved (Remark of p. 383)

For a measure with a positive continuous density and any set `E` with at most `D kⁿ` points the
distance from the empirical measure of `E` is at least `c / √k`. The proof is the one of the paper:
there are `2 #E` disjoint balls of radius `ε / √k` by a covering argument, half of them without
points of `E`, and the function `d(x, E)` is large on the concentric balls of half the radius.
-/

public section

open MeasureTheory Metric Set Bundle
open scoped ContDiff ENNReal Manifold

namespace BetaEnsembles

open FM (Cn IsVolume pointMeasure wasserstein)

section Abstract

open FM (VolumeBounds)

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [Nonempty X] {V : Measure X} [IsFiniteMeasure V]

/-- The covering argument: for a small `ε` there are at least `2 M` disjoint balls of radius
`ε / √k`, if `M ≤ D kⁿ`. -/
theorem exists_disjoint_balls {n : ℕ} (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n))
    (hV0 : 0 < V.real univ) (D : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 ≤ k → ∀ M : ℕ, (M : ℝ) ≤ D * (k : ℝ) ^ n → ∃ F : Finset X,
      2 * M ≤ F.card ∧ (F : Set X).PairwiseDisjoint fun y ↦ ball y (ε / √k) := by
  sorry

/-- The lower bound for a measure with a positive continuous density on a space with the volume
estimates of a manifold of real dimension `2 n`. -/
theorem le_wasserstein_pointMeasure {n : ℕ} (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) {g : X → ℝ}
    (hg : Continuous g) (hg0 : ∀ x, 0 < g x) (hg1 : ∫ x, g x ∂V = 1) (D : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ E : Finset X, E.Nonempty →
      (E.card : ℝ) ≤ D * (k : ℝ) ^ n → ENNReal.ofReal (c / √k) ≤
        wasserstein (pointMeasure E) (V.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
  sorry

end Abstract

namespace Main

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [ChartedSpace (Cn n) X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

/-- **Remark** (p. 383): for a nowhere vanishing continuous probability density `g` on the manifold,
and sets `E` with at most `D kⁿ` points, `W(μ, g dV) ≥ c / √k`. -/
theorem remark_sharpness (hn : 1 ≤ n) (hV : IsVolume n V) {g : X → ℝ} (hg : Continuous g)
    (hg0 : ∀ x, 0 < g x) (hg1 : ∫ x, g x ∂V = 1) (D : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ E : Finset X, E.Nonempty →
      (E.card : ℝ) ≤ D * (k : ℝ) ^ n → ENNReal.ofReal (c / √k) ≤
        wasserstein (pointMeasure E) (V.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
  sorry

end Main

end BetaEnsembles
