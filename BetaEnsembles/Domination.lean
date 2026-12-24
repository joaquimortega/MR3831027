/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Rayleigh

/-!
# Conditional expectations of a determinantal ensemble

`μ` is a finite measure and `v : X → ℂᵐ⁺¹` is bounded and measurable; the ensemble has the density
`|det (v(x₀), …, v(x_m))|²`. The mean of a Lipschitz function given `x₀ = x` changes at most `2 c`
with `x`, where `c` bounds the change of the function when one point moves. In the language of
Pemantle and Peres this is the stochastic covering property. The inequality for finite sets is
applied to the points `x`, `x'` and a sample `ω₁, …, ω_M`, and is averaged over the sample: when
`M → ∞` almost all the pairs of tuples in the sums are disjoint.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ComplexConjugate ENNReal Topology

namespace BetaEnsembles

variable {X : Type*} {m : ℕ}

/-- `f` is symmetric and changes at most `c` when one of the points moves. -/
structure IsSwapLipschitz {N : ℕ} (f : (Fin N → X) → ℝ) (c : ℝ) : Prop where
  comp_perm : ∀ x (σ : Equiv.Perm (Fin N)), f (x ∘ σ) = f x
  abs_update_sub_le : ∀ x i y, |f x - f (Function.update x i y)| ≤ c

/-- The comparison for a finite sample `ω`: conditioning on the two points `x`, `x'` and on the
point `x` only. -/
theorem sum_sum_sqDet_mul_le (v : X → Fin (m + 2) → ℂ) {f : (Fin (m + 2) → X) → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : IsSwapLipschitz f c) (x x' : X) {M : ℕ} (ω : Fin M → X) :
    ∑ u : Fin m → Fin M, ∑ s : Fin (m + 1) → Fin M,
      sqDet v (Fin.cons x (Fin.cons x' (ω ∘ u) : Fin (m + 1) → X) : Fin (m + 2) → X) *
        sqDet v (Fin.cons x (ω ∘ s) : Fin (m + 2) → X) *
        (f (Fin.cons x (Fin.cons x' (ω ∘ u) : Fin (m + 1) → X) : Fin (m + 2) → X) -
          f (Fin.cons x (ω ∘ s) : Fin (m + 2) → X) - c) ≤ 0 := by
  sorry

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Averages over samples: if the sum of a bounded function over all the pairs of tuples of a sample
is never positive, its integral is not positive. -/
theorem integral_nonpos_of_sum_nonpos {a b : ℕ} {Φ : (Fin a → X) → (Fin b → X) → ℝ}
    (hΦ : Measurable (Function.uncurry Φ)) {B : ℝ} (hB : ∀ u s, |Φ u s| ≤ B)
    (h : ∀ (M : ℕ) (ω : Fin M → X), ∑ u : Fin a → Fin M, ∑ s : Fin b → Fin M,
      Φ (ω ∘ u) (ω ∘ s) ≤ 0) :
    ∫ u, ∫ s, Φ u s ∂(Measure.pi fun _ ↦ μ) ∂(Measure.pi fun _ ↦ μ) ≤ 0 := by
  sorry

/-- The mass of the law given the first point. -/
def condMass (μ : Measure X) (v : X → Fin (m + 1) → ℂ) (x : X) : ℝ :=
  ∫ y : Fin m → X, sqDet v (Fin.cons x y : Fin (m + 1) → X) ∂(Measure.pi fun _ ↦ μ)

/-- The mean of `f` given the first point. -/
def condMean (μ : Measure X) (v : X → Fin (m + 1) → ℂ) (f : (Fin (m + 1) → X) → ℝ) (x : X) : ℝ :=
  (∫ y : Fin m → X, f (Fin.cons x y : Fin (m + 1) → X) * sqDet v (Fin.cons x y : Fin (m + 1) → X)
    ∂(Measure.pi fun _ ↦ μ)) / condMass μ v x

/-- **Stochastic covering**: the conditional means differ at most `2 c`. -/
theorem abs_condMean_sub_le {v : X → Fin (m + 1) → ℂ} (hv : Measurable v) {R : ℝ}
    (hR : ∀ x i, ‖v x i‖ ≤ R) {f : (Fin (m + 1) → X) → ℝ} (hfm : Measurable f) {c : ℝ}
    (hf : IsSwapLipschitz f c) {x x' : X} (hx : condMass μ v x ≠ 0) (hx' : condMass μ v x' ≠ 0) :
    |condMean μ v f x - condMean μ v f x'| ≤ 2 * c := by
  sorry

end BetaEnsembles
