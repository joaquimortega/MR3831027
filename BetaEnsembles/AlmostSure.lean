/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Determinantal
public import BetaEnsembles.Transport

/-!
# Almost sure convergence (Section 3)

Concentration of the distance `W(μ_k, ν)` and the lemma of Borel and Cantelli.
-/

public section

open MeasureTheory Metric Set Module Filter
open scoped ENNReal Topology

namespace BetaEnsembles

open FM (IsSectionSpace wasserstein)

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The tail of the distance `W(μ, ν)` for `N` points of a determinantal ensemble (p. 386). Here
`D` is a positive bound of the diameter. -/
theorem measureReal_wasserstein_le {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure]
    {H : Submodule ℂ (X → ℂ)} (hH : IsSectionSpace H) {N : ℕ} (b : Basis (Fin N) ℂ H) (hN : 0 < N)
    (ν : Measure X) [IsProbabilityMeasure ν] {D : ℝ} (hD : 0 < D) (hdiam : diam (univ : Set X) ≤ D)
    {a : ℝ} (ha : 0 ≤ a) :
    (betaEnsemble V (fun i ↦ (b i : X → ℂ)) 2).real
      {x | a ≤ (wasserstein (empiricalMeasure x) ν).toReal -
        ∫ y, (wasserstein (empiricalMeasure y) ν).toReal
          ∂(betaEnsemble V (fun i ↦ (b i : X → ℂ)) 2)} ≤ Real.exp (-(N * a ^ 2) / (2 * D ^ 2)) := by
  sorry

/-- **Corollary 3.1 for a sequence of ensembles.** `N k` is the number of points and `P k` the law
at level `k`; the hypotheses are the expected value of Theorem 1.2 and the concentration. No
independence between the levels is needed. -/
theorem ae_eventually_wasserstein_le {N : ℕ → ℕ} (P : ∀ k, Measure (Fin (N k) → X))
    [∀ k, IsProbabilityMeasure (P k)] (ν : Measure X) [IsProbabilityMeasure ν] {n : ℕ} (hn : 1 ≤ n)
    {A c D : ℝ} (hc : 0 < c) (hD : 0 < D) {k₀ : ℕ}
    (hN : ∀ k ≥ k₀, c * (k : ℝ) ^ n ≤ N k)
    (hmean : ∀ k ≥ k₀, ∫⁻ x, wasserstein (empiricalMeasure x) ν ∂(P k) ≤ ENNReal.ofReal (A / √k))
    (htail : ∀ k ≥ k₀, ∀ a : ℝ, 0 ≤ a → (P k).real
      {x | a ≤ (wasserstein (empiricalMeasure x) ν).toReal -
        ∫ y, (wasserstein (empiricalMeasure y) ν).toReal ∂(P k)} ≤
          Real.exp (-(N k * a ^ 2) / (2 * D ^ 2)))
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {x : ∀ k, Ω → Fin (N k) → X} (hx : ∀ k, AEMeasurable (x k) Q)
    (hlaw : ∀ k, Q.map (x k) = P k) :
    ∃ C : ℝ, ∀ᵐ ω ∂Q, ∀ᶠ k : ℕ in atTop, wasserstein (empiricalMeasure (x k ω)) ν ≤
      ENNReal.ofReal (if n = 1 then C * √(Real.log k) / √k else C / √k) := by
  sorry

end BetaEnsembles
