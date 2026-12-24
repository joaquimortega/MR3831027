/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Defs
public import FeketeManifolds.Abstract.Wasserstein

/-!
# The Kantorovich–Vaserstein distance (Section 1.1)

The dual formulation (1.4), the equality of the distances `W` and `W̃` of (1.3), and the elementary
properties of the distance to an empirical measure.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace BetaEnsembles

open FM (wasserstein)

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {N : ℕ}

/-- The dual formulation (1.4), p. 381. -/
theorem wasserstein_eq_iSup :
    wasserstein μ ν = ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f),
      ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν| := by
  sorry

/-- An upper bound for the differences of integrals of Lipschitz functions bounds the distance. -/
theorem wasserstein_le_of_forall {B : ℝ}
    (h : ∀ f : X → ℝ, LipschitzWith 1 f → ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ B) :
    wasserstein μ ν ≤ ENNReal.ofReal B := by
  sorry

/-- `W̃(μ, ν) = W(μ, ν)` (p. 381): complex transport plans give the same distance. -/
theorem complexWasserstein_eq_wasserstein : complexWasserstein μ ν = wasserstein μ ν := by
  sorry

/-- The triangle inequality. -/
theorem wasserstein_triangle (μ ν ρ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] : wasserstein μ ρ ≤ wasserstein μ ν + wasserstein ν ρ := by
  sorry

/-- The distance is at most the diameter. -/
theorem wasserstein_le_diam : wasserstein μ ν ≤ ENNReal.ofReal (diam (univ : Set X)) := by
  sorry

omit [CompactSpace X] [BorelSpace X] [MetricSpace X] in
/-- The empirical measure of a nonempty configuration is a probability measure. -/
theorem isProbabilityMeasure_empiricalMeasure (hN : 0 < N) (x : Fin N → X) :
    IsProbabilityMeasure (empiricalMeasure x) := by
  sorry

omit [CompactSpace X] [BorelSpace X] [MetricSpace X] in
/-- The empirical measure does not depend on the order of the points. -/
theorem empiricalMeasure_comp_perm (x : Fin N → X) (σ : Equiv.Perm (Fin N)) :
    empiricalMeasure (x ∘ σ) = empiricalMeasure x := by
  sorry

/-- The distance to a fixed measure is a continuous function of the configuration. -/
theorem continuous_wasserstein_empiricalMeasure (hN : 0 < N) (ν : Measure X)
    [IsProbabilityMeasure ν] :
    Continuous fun x : Fin N → X ↦ (wasserstein (empiricalMeasure x) ν).toReal := by
  sorry

/-- If one of the `N` points moves, the distance to a fixed measure changes at most `diam X / N`.
This is the Lipschitz property of the functional `f(σ) = n W(σ / n, ν)` of p. 386. -/
theorem abs_wasserstein_update_sub_le (hN : 0 < N) (ν : Measure X) [IsProbabilityMeasure ν]
    (x : Fin N → X) (i : Fin N) (y : X) :
    |(wasserstein (empiricalMeasure x) ν).toReal -
      (wasserstein (empiricalMeasure (Function.update x i y)) ν).toReal| ≤
        diam (univ : Set X) / N := by
  sorry

/-- The functional `f(σ) = n W(σ / n, ν)` of p. 386 on configurations of any number of points: when
a point is added it changes at most `diam X`. (The paper takes the constant `1`.) -/
theorem abs_mul_wasserstein_cons_sub_le (ν : Measure X) [IsProbabilityMeasure ν] (hN : 0 < N)
    (x : Fin N → X) (y : X) :
    |((N + 1 : ℕ) : ℝ) * (wasserstein (empiricalMeasure (Fin.cons y x : Fin (N + 1) → X)) ν).toReal
      - N * (wasserstein (empiricalMeasure x) ν).toReal| ≤ diam (univ : Set X) := by
  sorry

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- The transport estimate of p. 384: the complex measure `p = ∑ⱼ w j(x) dV(x) ⊗ δ_{xⱼ}(y)` has
marginals `g dV` and `N⁻¹ ∑ δ_{xⱼ}`. -/
theorem wasserstein_empiricalMeasure_le {V : Measure X} [IsFiniteMeasure V] (hN : 0 < N)
    (x : Fin N → X) {w : Fin N → X → ℂ} {g : X → ℝ} (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y)
    (hw : ∀ j, Integrable (w j) V) (h1 : ∀ j, ∫ y, w j y ∂V = (N : ℂ)⁻¹)
    (h2 : ∀ y, ∑ j, w j y = (g y : ℂ)) :
    wasserstein (empiricalMeasure x) (V.withDensity fun y ↦ ENNReal.ofReal (g y)) ≤
      ENNReal.ofReal (∑ j, ∫ y, dist y (x j) * ‖w j y‖ ∂V) := by
  sorry

end BetaEnsembles
