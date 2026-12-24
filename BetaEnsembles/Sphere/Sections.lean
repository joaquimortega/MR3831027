/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Expectation
public import BetaEnsembles.Sphere.Stereographic

/-!
# The sections on the sphere (p. 379–380, p. 385)

The sections of `𝒪(d)` on `𝕊² = ℂℙ¹` are the polynomials of degree at most `d` in the stereographic
coordinate `z`, with the norm `|p(z)| (1 + |z|²)^{-d/2}`. They are written here as functions on the
sphere with a unit vector `(u₀, u₁) ∈ ℂ²` over each point, `z = u₀ / u₁`. For `N` points the degree
is `d = N - 1`, and the Bergman kernel is `|K(P, Q)| = N (1 - ‖P - Q‖² / 4)^{(N - 1) / 2}`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Module
open scoped ComplexConjugate ENNReal

namespace BetaEnsembles

open FM (IsSectionSpace IsONB kernel)

/-- The second homogeneous coordinate `u₁ = √((1 - h) / 2)` of the point `(a, b, h)`. -/
def homogTwo (P : S2) : ℂ := (√((1 - (P : EuclideanSpace ℝ (Fin 3)) 2) / 2) : ℝ)

/-- The first homogeneous coordinate `u₀ = (a + i b) / (2 u₁)`, and `u₀ = 1` at the north pole. -/
def homogOne (P : S2) : ℂ :=
  if homogTwo P = 0 then 1 else
    ((P : EuclideanSpace ℝ (Fin 3)) 0 + (P : EuclideanSpace ℝ (Fin 3)) 1 * Complex.I) /
      (2 * homogTwo P)

/-- The vector `(u₀, u₁)` is a unit vector. -/
theorem norm_homog (P : S2) : ‖homogOne P‖ ^ 2 + ‖homogTwo P‖ ^ 2 = 1 := by
  sorry

/-- The hermitian product of the vectors of two points. -/
theorem norm_homog_mul_conj_add (P Q : S2) :
    ‖homogOne P * conj (homogOne Q) + homogTwo P * conj (homogTwo Q)‖ ^ 2 =
      1 - dist P Q ^ 2 / 4 := by
  sorry

/-- The determinant of the vectors of two points is half the distance. -/
theorem norm_homog_det (P Q : S2) :
    ‖homogOne P * homogTwo Q - homogOne Q * homogTwo P‖ = dist P Q / 2 := by
  sorry

/-- The monomials `√((d+1) (d choose j)) u₀ʲ u₁^{d-j}`. -/
def sphereMonomial (d : ℕ) (j : Fin (d + 1)) (P : S2) : ℂ :=
  (√((d + 1) * d.choose j) : ℝ) * (homogOne P ^ (j : ℕ) * homogTwo P ^ (d - j))

/-- The space of sections of `𝒪(d)`. -/
def sphereSections (d : ℕ) : Submodule ℂ (S2 → ℂ) := Submodule.span ℂ (range (sphereMonomial d))

/-- The products of a section and a conjugate section are continuous on the sphere. -/
theorem isSectionSpace_sphereSections (d : ℕ) : IsSectionSpace (sphereSections d) := by
  sorry

/-- The monomials are orthonormal. -/
theorem integral_sphereMonomial (d : ℕ) (i j : Fin (d + 1)) :
    ∫ P, sphereMonomial d i P * conj (sphereMonomial d j P) ∂sphereArea =
      if i = j then 1 else 0 := by
  sorry

/-- The monomials are a basis. -/
theorem exists_basis_sphereSections (d : ℕ) :
    ∃ b : Basis (Fin (d + 1)) ℂ (sphereSections d), ∀ j, (b j : S2 → ℂ) = sphereMonomial d j := by
  sorry

/-- The Bergman kernel is explicit (p. 385). -/
theorem norm_kernel_sphereSections (d : ℕ) (P Q : S2) :
    ‖kernel sphereArea (sphereSections d) P Q‖ ^ 2 =
      ((d + 1 : ℕ) : ℝ) ^ 2 * (1 - dist P Q ^ 2 / 4) ^ d := by
  sorry

/-- The Bergman kernel in the stereographic coordinate, as it is printed on p. 385, for `k = d + 1`
points. -/
theorem norm_kernel_invStereo (d : ℕ) (z w : ℂ) :
    ‖kernel sphereArea (sphereSections d) (invStereo z) (invStereo w)‖ ^ 2 =
      ((d + 1 : ℕ) : ℝ) ^ 2 * (1 - ‖z - w‖ ^ 2 / ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2))) ^ d := by
  sorry

/-- The Gaussian decay of the kernel (p. 385). -/
theorem norm_kernel_sphereSections_le (d : ℕ) (P Q : S2) :
    ‖kernel sphereArea (sphereSections d) P Q‖ ^ 2 ≤
      Real.exp 1 * ((d + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-((d + 1 : ℕ) * dist P Q ^ 2 / 4)) := by
  sorry

/-- The Bergman measure is the area (p. 384). -/
theorem bergmanMeasure_sphereSections (d : ℕ) :
    bergmanMeasure sphereArea (sphereSections d) = sphereArea := by
  sorry

/-- The estimate (2.2) on the sphere. -/
theorem exists_integral_dist_mul_kernel_sphere_le :
    ∃ C : ℝ, ∀ (d : ℕ) (Q : S2), ∫ P, dist P Q * ‖kernel sphereArea (sphereSections d) P Q‖
      ∂sphereArea ≤ C / √(d + 1 : ℕ) := by
  sorry

/-- The determinant of the monomials is a multiple of the product of the distances. -/
theorem exists_norm_det_sphereMonomial_eq (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Fin (d + 1) → S2, ‖(evalMatrix (sphereMonomial d) P).det‖ =
      c * ∏ i, ∏ j ∈ Finset.Ioi i, dist (P i) (P j) := by
  sorry

/-- The spherical `β`-ensemble of `d + 1` points is the `β`-ensemble of `𝒪(d)`. -/
theorem sphericalEnsemble_eq (d : ℕ) (β : ℝ) :
    sphericalEnsemble (d + 1) β = betaEnsemble sphereArea (sphereMonomial d) β := by
  sorry

end BetaEnsembles
