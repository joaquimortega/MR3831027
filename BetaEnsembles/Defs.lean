/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Defs

/-!
# Definitions of the paper

T. Carroll, J. Marzo, X. Massaneda, J. Ortega-Cerdà, *Equidistribution and β-ensembles*,
Ann. Fac. Sci. Toulouse Math. (6) 27 (2018), 377–387 (MR3831027). Page numbers are those of the
journal.

## Conventions

* The compact complex manifold `X`, its hermitian line bundles `L` (`FM.HermitianLineBundle`), the
  volume of a metric (`FM.IsVolume`), the measure `(i∂∂̄φ)ⁿ` (`FM.IsCurvatureMeasure`) and the
  Kantorovich–Vaserstein distance (`FM.wasserstein`) are those of the formalization of MR3459956,
  file `FeketeManifolds/Defs.lean`.
* A section `s` is read as the function `L.val s : X → ℂ`, its coordinate in a unit vector of the
  fibre at each point. So `‖L.val s x‖ = |s(x)|_φ`, and the norm of the section `det (sᵢ(xⱼ))` of
  `L^{⊠N}` is the modulus of the determinant of the matrix of these coordinates.
* A configuration of `N` points is a tuple `x : Fin N → X`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace BetaEnsembles

variable {X : Type*} {N : ℕ}

/-- The matrix `(sᵢ(xⱼ))` of p. 378. -/
def evalMatrix (s : Fin N → X → ℂ) (x : Fin N → X) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ s i (x j)

section Measure

variable [MeasurableSpace X]

/-- The measure `μ / μ(X)`. -/
def normalize {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) : Measure Y := (μ univ)⁻¹ • μ

/-- The measure `|det (sᵢ(xⱼ))|^β dσ(x₁) ⊗ ⋯ ⊗ dσ(x_N)` of (1.1), before normalization. -/
def weightMeasure (σ : Measure X) (s : Fin N → X → ℂ) (β : ℝ) : Measure (Fin N → X) :=
  (Measure.pi fun _ ↦ σ).withDensity fun x ↦ ENNReal.ofReal (‖(evalMatrix s x).det‖ ^ β)

/-- The constant `Z_N(β)` of (1.1). -/
def partitionFunction (σ : Measure X) (s : Fin N → X → ℂ) (β : ℝ) : ℝ≥0∞ :=
  weightMeasure σ s β univ

/-- The law (1.1) of the `β`-ensemble (Definition 1.1, p. 378). -/
def betaEnsemble (σ : Measure X) (s : Fin N → X → ℂ) (β : ℝ) : Measure (Fin N → X) :=
  normalize (weightMeasure σ s β)

/-- The empirical measure `N⁻¹ ∑ δ_{xᵢ}` (p. 379). -/
def empiricalMeasure (x : Fin N → X) : Measure X :=
  (N : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)

/-- The distance `W̃` of (1.3), p. 381: the infimum of `∬ d(x, y) d|ρ|(x, y)` over the complex
measures `ρ` on `X × X` with marginals `μ` and `ν`. -/
def complexWasserstein [MetricSpace X] (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (ρ : ComplexMeasure (X × X))
    (_ : ∀ A, MeasurableSet A → ρ (A ×ˢ univ) = ((μ.real A : ℝ) : ℂ))
    (_ : ∀ A, MeasurableSet A → ρ (univ ×ˢ A) = ((ν.real A : ℝ) : ℂ)),
    ∫⁻ p, edist p.1 p.2 ∂ρ.variation

/-- The `β`-ensemble of a hermitian line bundle `L` (Definition 1.1): the law (1.1) for a basis `b`
of the space of holomorphic sections `H⁰(X, L)`. It does not depend on `b`. -/
def bundleEnsemble {n : ℕ} [TopologicalSpace X] [ChartedSpace (FM.Cn n) X]
    (L : FM.HermitianLineBundle n X) (σ : Measure X) (b : Module.Basis (Fin N) ℂ L.sections)
    (β : ℝ) : Measure (Fin N → X) :=
  betaEnsemble σ (fun i ↦ L.val (b i)) β

end Measure

/-! ## The spherical ensemble (p. 379–380) -/

/-- The unit sphere of `ℝ³`, with the chordal distance. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The action of a linear isometry of `ℝ³` on the sphere. -/
def rotate (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (P : S2) : S2 :=
  ⟨U P, by simp⟩

/-- The normalized area measure of the sphere. -/
def sphereArea : Measure S2 :=
  normalize (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- The measure `∏_{i<j} ‖Pᵢ - Pⱼ‖^β` with respect to the product of the area measures. -/
def sphericalWeight (N : ℕ) (β : ℝ) : Measure (Fin N → S2) :=
  (Measure.pi fun _ ↦ sphereArea).withDensity fun P ↦
    ENNReal.ofReal (∏ i, ∏ j ∈ Finset.Ioi i, dist (P i) (P j) ^ β)

/-- The spherical `β`-ensemble of `N` points; for `β = 2` it is the spherical ensemble of p. 380. -/
def sphericalEnsemble (N : ℕ) (β : ℝ) : Measure (Fin N → S2) :=
  normalize (sphericalWeight N β)

/-- The measure (1.2) on `ℂᴺ`, before normalization. -/
def planarWeight (N : ℕ) : Measure (Fin N → ℂ) :=
  volume.withDensity fun z ↦ ENNReal.ofReal
    ((∏ l, 1 / (1 + ‖z l‖ ^ 2) ^ (N + 1)) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ 2)

/-- The law (1.2) of the generalized eigenvalues, p. 379. -/
def planarEnsemble (N : ℕ) : Measure (Fin N → ℂ) := normalize (planarWeight N)

/-- The inverse of the stereographic projection `π : 𝕊² → ℂ` of p. 380, from the north pole. -/
def invStereo (z : ℂ) : S2 :=
  ⟨!₂[2 * z.re / (1 + ‖z‖ ^ 2), 2 * z.im / (1 + ‖z‖ ^ 2), (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)], by
    have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    field_simp
    rw [h2]
    ring⟩

end BetaEnsembles
