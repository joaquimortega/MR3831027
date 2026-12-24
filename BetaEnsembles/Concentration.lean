/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Defs
public import BetaEnsembles.Domination

/-!
# The theorem of Pemantle and Peres (p. 386)

Concentration of Lipschitz functionals of a determinantal process of `N` points. The law is the
`β`-ensemble with `β = 2` of an orthonormal family `φ₁, …, φ_N` of `L²(μ)`: a determinantal process
with exactly `N` points has the kernel of a projection of rank `N`.

The exponential moments are bounded by induction on the number of points: the first point is
integrated with Hoeffding's lemma, by `abs_condMean_sub_le`. For homogeneous processes this gives
`exp (-a² / (8 N))`, better than the bound `3 exp (-a² / (16 (a + 2 N)))` quoted in the paper.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace BetaEnsembles

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Bound of the exponential moments, for bounded generators and a finite measure. -/
theorem integral_exp_mul_sqDet_le [IsFiniteMeasure μ] {m : ℕ} {v : X → Fin m → ℂ}
    (hv : Measurable v) {R : ℝ} (hR : ∀ x i, ‖v x i‖ ≤ R) {f : (Fin m → X) → ℝ}
    (hfm : Measurable f) {c : ℝ} (hf : IsSwapLipschitz f c) (t : ℝ) :
    ∫ x, Real.exp (t * f x) * sqDet v x ∂(Measure.pi fun _ ↦ μ) ≤
      (∫ x, sqDet v x ∂(Measure.pi fun _ ↦ μ)) *
        Real.exp (t * ((∫ x, f x * sqDet v x ∂(Measure.pi fun _ ↦ μ)) /
          ∫ x, sqDet v x ∂(Measure.pi fun _ ↦ μ)) + m * c ^ 2 * t ^ 2 / 2) := by
  sorry

/-- An orthonormal family of `L²(μ)`. -/
structure IsOrthonormalFamily {N : ℕ} (μ : Measure X) (φ : Fin N → X → ℂ) : Prop where
  measurable : ∀ i, Measurable (φ i)
  memLp : ∀ i, MemLp (φ i) 2 μ
  integral_eq : ∀ i j, ∫ x, φ i x * conj (φ j x) ∂μ = if i = j then 1 else 0

variable [SigmaFinite μ] {N : ℕ} {φ : Fin N → X → ℂ}

/-- For an orthonormal family `Z_N(2) = N!`. -/
theorem partitionFunction_two (hφ : IsOrthonormalFamily μ φ) :
    partitionFunction μ φ 2 = N.factorial := by
  sorry

/-- A determinantal process of `N` points in a finite measure space with bounded generators: the
change of the measure `μ` to `K(x, x) dμ` does not change the law. -/
theorem exists_bounded_generators (hφ : IsOrthonormalFamily μ φ) :
    ∃ (μ' : Measure X) (v : X → Fin N → ℂ), IsFiniteMeasure μ' ∧ Measurable v ∧
      (∀ x i, ‖v x i‖ ≤ 1) ∧ weightMeasure μ φ 2 =
        (Measure.pi fun _ ↦ μ').withDensity fun x ↦ ENNReal.ofReal (sqDet v x) := by
  sorry

/-- **Pemantle–Peres** for a symmetric function that changes at most `c` when a point moves. -/
theorem measureReal_betaEnsemble_two_le (hφ : IsOrthonormalFamily μ φ) {f : (Fin N → X) → ℝ}
    (hfm : Measurable f) {c : ℝ} (hf : IsSwapLipschitz f c) {a : ℝ} (ha : 0 ≤ a) :
    (betaEnsemble μ φ 2).real {x | a ≤ f x - ∫ y, f y ∂(betaEnsemble μ φ 2)} ≤
      Real.exp (-a ^ 2 / (2 * N * c ^ 2)) := by
  sorry

open Classical in
/-- A functional of finite configurations is Lipschitz with constant `1` for the distance of total
variation of the counting measures, `#(S \ T) + #(T \ S)`. -/
def IsLipschitzOne (F : Multiset X → ℝ) : Prop :=
  ∀ S T : Multiset X, |F S - F T| ≤ (S - T).card + (T - S).card

/-- **Theorem of Pemantle and Peres** (p. 386), as quoted in the paper. -/
theorem pemantle_peres (hφ : IsOrthonormalFamily μ φ) {F : Multiset X → ℝ}
    (hF : IsLipschitzOne F) (hFm : Measurable fun x : Fin N → X ↦ F (Finset.univ.val.map x))
    {a : ℝ} (ha : 0 ≤ a) :
    (betaEnsemble μ φ 2).real {x | a ≤ F (Finset.univ.val.map x) -
        ∫ y, F (Finset.univ.val.map y) ∂(betaEnsemble μ φ 2)} ≤
      3 * Real.exp (-a ^ 2 / (16 * (a + 2 * N))) := by
  sorry

/-- The bound given by the proof, for a process with exactly `N` points (Theorem 3.4 of Pemantle and
Peres, for homogeneous processes). -/
theorem pemantle_peres_homogeneous (hφ : IsOrthonormalFamily μ φ) {F : Multiset X → ℝ}
    (hF : IsLipschitzOne F) (hFm : Measurable fun x : Fin N → X ↦ F (Finset.univ.val.map x))
    {a : ℝ} (ha : 0 ≤ a) :
    (betaEnsemble μ φ 2).real {x | a ≤ F (Finset.univ.val.map x) -
        ∫ y, F (Finset.univ.val.map y) ∂(betaEnsemble μ φ 2)} ≤
      Real.exp (-a ^ 2 / (8 * N)) := by
  sorry

end BetaEnsembles
