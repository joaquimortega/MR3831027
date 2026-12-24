/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Definitions of the paper

N. Lev, J. Ortega-Cerdà, *Equidistribution estimates for Fekete points on complex manifolds*,
J. Eur. Math. Soc. 18 (2016), 425–464 (MR3459956). This file imports only Mathlib and contains the
definitions used in the statements of the main theorems. Page numbers are those of the journal.

## Conventions

* `X` is a compact connected complex manifold of dimension `n`, with charts in `Cn n = ℂⁿ`. Its
  holomorphic structure is `𝓘(ℂ, Cn n)` and the underlying real one is `𝓘(ℝ, Cn n)`.
* A hermitian line bundle is given as in Section 2.1 (p. 430): an open cover `U i`, transition
  functions `g i j`, and local weights `φ i` with `φ i - φ j = log |g i j|²`. A section is a family
  of local functions `s i` with `s i = g i j * s j`, and `|s|² = |s i|² e^{-φ i}`.
* An element of the fibre at `x` is given by its coordinate in the unit vector of the fibre
  determined by the chosen index `L.idx x`: see `HermitianLineBundle.val`.
* The density of a measure in a chart is with respect to the Lebesgue measure `volume` of `ℂⁿ`.
* `(i∂∂̄φ)ⁿ` is the usual exterior power: `(i∂∂̄|z|²)ⁿ = 2ⁿ n! volume`. With this normalization
  the critical density is `1 / ((2π)ⁿ n!)`, and not the printed `1 / (πⁿ n!)`: see NOTEBOOK.md.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle Complex
open scoped ContDiff ENNReal NNReal Topology Manifold ComplexConjugate

namespace FM

/-- The space `ℂⁿ` with its Euclidean norm. -/
abbrev Cn (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

variable {n : ℕ}

/-! ## The complex Hessian -/

/-- The second real derivative `D²u(z)(v, w)`. -/
def hess (u : Cn n → ℝ) (z v w : Cn n) : ℝ := fderiv ℝ (fderiv ℝ u) z v w

/-- The Levi form `(∂∂̄u)(v, v̄) = ∑ ∂²u/∂zⱼ∂z̄ₖ vⱼ v̄ₖ = ¼ (D²u(v, v) + D²u(iv, iv))`. -/
def levi (u : Cn n → ℝ) (z v : Cn n) : ℝ := (hess u z v v + hess u z (I • v) (I • v)) / 4

/-- The matrix `∂²u/∂zⱼ∂z̄ₖ`. -/
def complexHessian (u : Cn n → ℝ) (z : Cn n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦
    letI a : Cn n := EuclideanSpace.single j 1
    letI b : Cn n := EuclideanSpace.single k 1
    (((hess u z a b + hess u z (I • a) (I • b) : ℝ) : ℂ) +
      I * ((hess u z a (I • b) - hess u z (I • a) b : ℝ) : ℂ)) / 4

/-! ## Hermitian line bundles (Section 2.1) -/

variable (n) in
/-- A holomorphic line bundle with a smooth hermitian metric on the complex manifold `X`
(Section 2.1, p. 430). -/
structure HermitianLineBundle (X : Type*) [TopologicalSpace X] [ChartedSpace (Cn n) X] where
  /-- The index set of the cover. -/
  ι : Type
  /-- The trivializing open sets. -/
  U : ι → Set X
  /-- The transition functions. -/
  g : ι → ι → X → ℂ
  /-- The representatives of the metric. -/
  φ : ι → X → ℝ
  isOpen_U : ∀ i, IsOpen (U i)
  exists_mem_U : ∀ x, ∃ i, x ∈ U i
  mdifferentiableOn_g : ∀ i j, MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) (g i j) (U i ∩ U j)
  g_self : ∀ i, ∀ x ∈ U i, g i i x = 1
  g_mul : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, g i j x * g j k x = g i k x
  contMDiffOn_φ : ∀ i, ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ) ∞ (φ i) (U i)
  φ_sub : ∀ i j, ∀ x ∈ U i ∩ U j, φ i x - φ j x = Real.log (‖g i j x‖ ^ 2)

namespace HermitianLineBundle

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Cn n) X] (L : HermitianLineBundle n X)

/-- The space `H⁰(L)` of global holomorphic sections: families `s i` of holomorphic functions on
`U i` with `s i = g i j * s j` (extended by `0` outside `U i`). -/
def sections : Submodule ℂ (L.ι → X → ℂ) where
  carrier := {s | (∀ i, MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) (s i) (L.U i)) ∧
    (∀ i j, ∀ x ∈ L.U i ∩ L.U j, s i x = L.g i j x * s j x) ∧ ∀ i, ∀ x ∉ L.U i, s i x = 0}
  add_mem' := by
    rintro s t ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨fun i ↦ (h1 i).add (k1 i), fun i j x hx ↦ ?_, fun i x hx ↦ ?_⟩
    · simp only [Pi.add_apply, h2 i j x hx, k2 i j x hx, mul_add]
    · simp only [Pi.add_apply, h3 i x hx, k3 i x hx, add_zero]
  zero_mem' := ⟨fun _ ↦ mdifferentiableOn_const, fun _ _ _ _ ↦ by simp, fun _ _ _ ↦ rfl⟩
  smul_mem' := by
    rintro c s ⟨h1, h2, h3⟩
    refine ⟨fun i ↦ (h1 i).const_smul c, fun i j x hx ↦ ?_, fun i x hx ↦ ?_⟩
    · simp only [Pi.smul_apply, h2 i j x hx, smul_eq_mul]; ring
    · simp only [Pi.smul_apply, h3 i x hx, smul_zero]

/-- The transition functions do not vanish. -/
theorem g_ne_zero {i j : L.ι} {x : X} (hx : x ∈ L.U i ∩ L.U j) : L.g i j x ≠ 0 := fun h ↦ by
  have := L.g_mul i j i x ⟨hx, hx.1⟩
  rw [h, zero_mul, L.g_self i x hx.1] at this
  exact zero_ne_one this

/-- A chosen index with `x ∈ U (idx x)`. -/
def idx (x : X) : L.ι := (L.exists_mem_U x).choose

/-- The value `s(x)`, as the coordinate in the unit vector of the fibre at `x` given by the frame
of index `idx x`. Hence `‖L.val s x‖ = |s(x)|_φ`, and `L.val s x * conj (L.val t x)` is the
scalar product `⟨s(x), t(x)⟩` of p. 430. -/
def val (s : L.ι → X → ℂ) (x : X) : ℂ := s (L.idx x) x * Real.exp (-L.φ (L.idx x) x / 2)

/-- The powers `Lᵏ`, with the metric `k φ`. -/
def pow (k : ℕ) : HermitianLineBundle n X where
  ι := L.ι
  U := L.U
  g i j x := L.g i j x ^ k
  φ i x := k * L.φ i x
  isOpen_U := L.isOpen_U
  exists_mem_U := L.exists_mem_U
  mdifferentiableOn_g i j := (L.mdifferentiableOn_g i j).pow k
  g_self i x hx := by simp [L.g_self i x hx]
  g_mul i j l x hx := by rw [← mul_pow, L.g_mul i j l x hx]
  contMDiffOn_φ i := contMDiffOn_const.mul (L.contMDiffOn_φ i)
  φ_sub i j x hx := by
    rw [← mul_sub, L.φ_sub i j x hx, norm_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.log_pow _ k]

/-- The tensor product `L ⊗ M`, with the metric `φ + ψ`. -/
def tensor (L M : HermitianLineBundle n X) : HermitianLineBundle n X where
  ι := L.ι × M.ι
  U i := L.U i.1 ∩ M.U i.2
  g i j x := L.g i.1 j.1 x * M.g i.2 j.2 x
  φ i x := L.φ i.1 x + M.φ i.2 x
  isOpen_U i := (L.isOpen_U i.1).inter (M.isOpen_U i.2)
  exists_mem_U x := by
    obtain ⟨i, hi⟩ := L.exists_mem_U x
    obtain ⟨j, hj⟩ := M.exists_mem_U x
    exact ⟨(i, j), hi, hj⟩
  mdifferentiableOn_g i j :=
    ((L.mdifferentiableOn_g i.1 j.1).mono
      (inter_subset_inter inter_subset_left inter_subset_left)).mul
      ((M.mdifferentiableOn_g i.2 j.2).mono
        (inter_subset_inter inter_subset_right inter_subset_right))
  g_self i x hx := by rw [L.g_self i.1 x hx.1, M.g_self i.2 x hx.2, one_mul]
  g_mul i j k x hx := by
    rw [← L.g_mul i.1 j.1 k.1 x ⟨⟨hx.1.1.1, hx.1.2.1⟩, hx.2.1⟩,
      ← M.g_mul i.2 j.2 k.2 x ⟨⟨hx.1.1.2, hx.1.2.2⟩, hx.2.2⟩]
    ring
  contMDiffOn_φ i := ((L.contMDiffOn_φ i.1).mono inter_subset_left).add
    ((M.contMDiffOn_φ i.2).mono inter_subset_right)
  φ_sub i j x hx := by
    have hL : x ∈ L.U i.1 ∩ L.U j.1 := ⟨hx.1.1, hx.2.1⟩
    have hM : x ∈ M.U i.2 ∩ M.U j.2 := ⟨hx.1.2, hx.2.2⟩
    rw [norm_mul, mul_pow, Real.log_mul (by simpa using L.g_ne_zero hL)
      (by simpa using M.g_ne_zero hM), ← L.φ_sub _ _ x hL, ← M.φ_sub _ _ x hM]
    ring

/-- The dual bundle `L⁻¹`, with the metric `-φ`. -/
def dual : HermitianLineBundle n X where
  ι := L.ι
  U := L.U
  g i j x := L.g j i x
  φ i x := -L.φ i x
  isOpen_U := L.isOpen_U
  exists_mem_U := L.exists_mem_U
  mdifferentiableOn_g i j := (L.mdifferentiableOn_g j i).mono fun _ h ↦ ⟨h.2, h.1⟩
  g_self := L.g_self
  g_mul i j k x hx := by
    rw [mul_comm, L.g_mul k j i x ⟨⟨hx.2, hx.1.2⟩, hx.1.1⟩]
  contMDiffOn_φ i := (L.contMDiffOn_φ i).neg
  φ_sub i j x hx := by rw [← L.φ_sub j i x ⟨hx.2, hx.1⟩]; ring

/-! ### Curvature -/

/-- The curvature form `∂∂̄φ(v, v̄)` at `x`, in the chart at `x` and the frame of index `i`. -/
def curvature (i : L.ι) (x : X) (v : Cn n) : ℝ :=
  levi (L.φ i ∘ (chartAt (Cn n) x).symm) (chartAt (Cn n) x x) v

/-- The curvature is strictly positive at the point `x`. -/
def IsPositiveAt (x : X) : Prop := ∀ i, x ∈ L.U i → ∀ v : Cn n, v ≠ 0 → 0 < L.curvature i x v

/-- `(L, φ)` is positive (p. 430): `i∂∂̄φ` is a positive form. -/
def IsPositive : Prop := ∀ x, L.IsPositiveAt x

/-- The metric `φ` is semipositive. -/
def IsSemipositive : Prop := ∀ i, ∀ x ∈ L.U i, ∀ v : Cn n, 0 ≤ L.curvature i x v

/-- `ν` is the measure `(i∂∂̄φ)ⁿ`: in a chart, `(i∂∂̄φ)ⁿ = 2ⁿ n! det (∂²φ/∂zⱼ∂z̄ₖ) dm`. -/
def IsCurvatureMeasure [MeasurableSpace X] (ν : Measure X) : Prop :=
  ∀ (a : X) (i : L.ι) (s : Set X), MeasurableSet s → s ⊆ (chartAt (Cn n) a).source ∩ L.U i →
    ν s = ∫⁻ z in chartAt (Cn n) a '' s, ENNReal.ofReal
      (2 ^ n * n.factorial * (complexHessian (L.φ i ∘ (chartAt (Cn n) a).symm) z).det.re)

/-! ### Fekete points (Section 3) -/

/-- The finite set `F` is a Fekete configuration for `(L, φ)` (p. 432): it consists of the
`N = dim H⁰(L)` points `x₁, …, x_N` that maximize the pointwise norm of `det (sᵢ(xⱼ))`, for a basis
`s₁, …, s_N` of `H⁰(L)`. (The basis does not matter.) -/
def IsFekete (F : Finset X) : Prop :=
  ∃ (b : Basis (Fin (finrank ℂ L.sections)) ℂ L.sections) (x : Fin (finrank ℂ L.sections) → X),
    (F : Set X) = range x ∧ ∀ y : Fin (finrank ℂ L.sections) → X,
      ‖(Matrix.of fun i j ↦ L.val (b i) (y j)).det‖ ≤ ‖(Matrix.of fun i j ↦ L.val (b i) (x j)).det‖

/-! ### Sampling and interpolation (Section 4) -/

/-- `Λ` is a sampling set at level `k` with constants `A`, `B` (Definition 1, p. 435). -/
def IsSamplingSet [MeasurableSpace X] (V : Measure X) (k : ℕ) (Λ : Finset X) (A B : ℝ) : Prop :=
  ∀ s ∈ (L.pow k).sections,
    A / k ^ n * ∑ x ∈ Λ, ‖(L.pow k).val s x‖ ^ 2 ≤ ∫ x, ‖(L.pow k).val s x‖ ^ 2 ∂V ∧
    ∫ x, ‖(L.pow k).val s x‖ ^ 2 ∂V ≤ B / k ^ n * ∑ x ∈ Λ, ‖(L.pow k).val s x‖ ^ 2

/-- `Λ` is an interpolation set at level `k` with constant `C` (Definition 1, p. 435). -/
def IsInterpolationSet [MeasurableSpace X] (V : Measure X) (k : ℕ) (Λ : Finset X) (C : ℝ) : Prop :=
  ∀ v : X → ℂ, ∃ s ∈ (L.pow k).sections, (∀ x ∈ Λ, (L.pow k).val s x = v x) ∧
    ∫ x, ‖(L.pow k).val s x‖ ^ 2 ∂V ≤ C / k ^ n * ∑ x ∈ Λ, ‖v x‖ ^ 2

/-- Sampling arrays (Definition 2, p. 435). -/
def IsSamplingArray [MeasurableSpace X] (V : Measure X) (Λ : ℕ → Finset X) : Prop :=
  ∃ (k₀ : ℕ) (A B : ℝ), 0 < A ∧ 0 < B ∧ ∀ k ≥ k₀, L.IsSamplingSet V k (Λ k) A B

/-- Interpolation arrays (Definition 2, p. 435). -/
def IsInterpolationArray [MeasurableSpace X] (V : Measure X) (Λ : ℕ → Finset X) : Prop :=
  ∃ (k₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ k ≥ k₀, L.IsInterpolationSet V k (Λ k) C

end HermitianLineBundle

/-! ## Separated arrays and densities -/

section Arrays

variable {X : Type*} [MetricSpace X]

/-- `Λ` is `δ`-separated at level `k` (p. 438). -/
def IsSeparatedAt (δ : ℝ) (k : ℕ) (Λ : Finset X) : Prop :=
  ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → δ / √k ≤ dist x y

/-- Separated arrays (p. 427). -/
def IsSeparatedArray (Λ : ℕ → Finset X) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, 1 ≤ k → IsSeparatedAt δ k (Λ k)

variable [MeasurableSpace X]

/-- The ratio (2) of p. 427, `k⁻ⁿ #(Λ_k ∩ B(x, r)) / ν(B(x, r))` with `ν = (i∂∂̄φ)ⁿ`. -/
def densityRatio (n : ℕ) (ν : Measure X) (Λ : ℕ → Finset X) (k : ℕ) (x : X) (r : ℝ) : ℝ≥0∞ :=
  ((Λ k : Set X) ∩ ball x r).encard / (k ^ n * ν (ball x r))

/-- `ν⁻_Λ(R)` (p. 427): the infimum of the ratios with `R / √k ≤ r ≤ diam X`. -/
def lowerCount (n : ℕ) (ν : Measure X) (Λ : ℕ → Finset X) (R : ℝ) : ℝ≥0∞ :=
  ⨅ (x : X) (k : ℕ) (r : ℝ) (_ : 1 ≤ k) (_ : R / √k ≤ r) (_ : r ≤ diam (univ : Set X)),
    densityRatio n ν Λ k x r

/-- `ν⁺_Λ(R)` (p. 427): the supremum of the ratios with `R / √k ≤ r ≤ diam X`. -/
def upperCount (n : ℕ) (ν : Measure X) (Λ : ℕ → Finset X) (R : ℝ) : ℝ≥0∞ :=
  ⨆ (x : X) (k : ℕ) (r : ℝ) (_ : 1 ≤ k) (_ : R / √k ≤ r) (_ : r ≤ diam (univ : Set X)),
    densityRatio n ν Λ k x r

/-- The lower Beurling–Landau density `D⁻(Λ)` (p. 428). -/
def lowerDensity (n : ℕ) (ν : Measure X) (Λ : ℕ → Finset X) : ℝ≥0∞ :=
  liminf (lowerCount n ν Λ) atTop

/-- The upper Beurling–Landau density `D⁺(Λ)` (p. 428). -/
def upperDensity (n : ℕ) (ν : Measure X) (Λ : ℕ → Finset X) : ℝ≥0∞ :=
  limsup (upperCount n ν Λ) atTop

/-- The critical density `1 / ((2π)ⁿ n!)`. It is printed `1 / (πⁿ n!)` in the paper. -/
def criticalDensity (n : ℕ) : ℝ := 1 / ((2 * Real.pi) ^ n * n.factorial)

/-! ## The measures of Theorem 2 -/

/-- The Fekete measure `μ_k` (1), p. 426: the normalized counting measure of `F`. -/
def pointMeasure (F : Finset X) : Measure X := (F.card : ℝ≥0∞)⁻¹ • ∑ x ∈ F, Measure.dirac x

/-- The Kantorovich–Wasserstein distance (p. 449): the infimum of `∬ d(x, y) dρ(x, y)` over the
measures `ρ` on `X × X` with marginals `μ` and `ν`. -/
def wasserstein (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (ρ : Measure (X × X)) (_ : ρ.map Prod.fst = μ) (_ : ρ.map Prod.snd = ν),
    ∫⁻ p, edist p.1 p.2 ∂ρ

end Arrays

/-! ## Hermitian metrics on the manifold -/

section Metric

variable (n) in
/-- The real basis `e_j, i e_j` of `ℂⁿ`, orthonormal for the real scalar product. -/
def realVec : Fin n ⊕ Fin n → Cn n :=
  Sum.elim (fun j ↦ EuclideanSpace.single j 1) fun j ↦ I • EuclideanSpace.single j 1

variable (n) (X : Type*) [TopologicalSpace X] [ChartedSpace (Cn n) X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]

/-- The Riemannian metric is hermitian: multiplication by `i` is an isometry of the tangent spaces.
(The tangent space at `x` is `ℂⁿ`, through the chart at `x`.) -/
def IsHermitianMetric : Prop :=
  ∀ (x : X) (v w : Cn n), inner ℝ (I • v : Cn n) (E := TangentSpace 𝓘(ℝ, Cn n) x) (I • w : Cn n) =
    inner ℝ v (E := TangentSpace 𝓘(ℝ, Cn n) x) w

variable {X}

/-- The Gram matrix of the coordinate vectors `∂/∂x_j, ∂/∂y_j` of the chart at `a`, at the point
with coordinates `z`. -/
def gram (a : X) (z : Cn n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun j k ↦ inner ℝ
    (mfderiv 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) (chartAt (Cn n) a).symm z (realVec n j))
    (mfderiv 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) (chartAt (Cn n) a).symm z (realVec n k))

/-- `V` is the volume form of the metric: `dV = √(det g) dm` in each chart. -/
def IsVolume [MeasurableSpace X] (V : Measure X) : Prop :=
  ∀ (a : X) (s : Set X), MeasurableSet s → s ⊆ (chartAt (Cn n) a).source →
    V s = ∫⁻ z in chartAt (Cn n) a '' s, ENNReal.ofReal √(gram n a z).det

end Metric

end FM
