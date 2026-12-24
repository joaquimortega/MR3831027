/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Defs

/-!
# Spaces of sections as spaces of functions

In a unit frame of the fibre at each point a section of a hermitian line bundle becomes a function
`s : X → ℂ` with `‖s x‖ = |s(x)|`. The function itself need not be continuous, nor measurable, but
the products `s x * conj (t x)` are the scalar products `⟨s(x), t(x)⟩`, which are continuous. This
file contains the definitions of Sections 2.2, 3 and 4 of the paper for such spaces of functions.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A finite dimensional space of functions with continuous products `s * conj t`. -/
structure IsSectionSpace (H : Submodule ℂ (X → ℂ)) : Prop where
  finiteDimensional : FiniteDimensional ℂ H
  continuous_mul_conj : ∀ s ∈ H, ∀ t ∈ H, Continuous fun x ↦ s x * conj (t x)

/-- The scalar product `⟨s, t⟩ = ∫ ⟨s(x), t(x)⟩ dV(x)` of Section 2.2. -/
def ip (V : Measure X) (s t : X → ℂ) : ℂ := ∫ x, s x * conj (t x) ∂V

/-- `b` is an orthonormal basis of `H`. -/
def IsONB (V : Measure X) (H : Submodule ℂ (X → ℂ)) (b : Basis (Fin (finrank ℂ H)) ℂ H) : Prop :=
  ∀ i j, ip V (b i) (b j) = if i = j then 1 else 0

open Classical in
/-- The Bergman kernel `Π(x, y) = ∑ⱼ sⱼ(x) ⊗ conj sⱼ(y)`, formula (4). -/
def kernel (V : Measure X) (H : Submodule ℂ (X → ℂ)) (x y : X) : ℂ :=
  if h : ∃ b, IsONB V H b then ∑ j, (h.choose j : X → ℂ) x * conj ((h.choose j : X → ℂ) y) else 0

/-- A Fekete configuration of a space of functions (Section 3.1). -/
def IsFeketeSet (H : Submodule ℂ (X → ℂ)) (F : Finset X) : Prop :=
  ∃ (b : Basis (Fin (finrank ℂ H)) ℂ H) (x : Fin (finrank ℂ H) → X), (F : Set X) = range x ∧
    ∀ y : Fin (finrank ℂ H) → X, ‖(Matrix.of fun i j ↦ (b i : X → ℂ) (y j)).det‖ ≤
      ‖(Matrix.of fun i j ↦ (b i : X → ℂ) (x j)).det‖

/-- The estimates (15) of Definition 1, with `K` in the place of `kⁿ`. -/
def IsSamplingFor (V : Measure X) (H : Submodule ℂ (X → ℂ)) (K : ℝ) (Λ : Finset X)
    (A B : ℝ) : Prop :=
  ∀ s ∈ H, A / K * ∑ x ∈ Λ, ‖s x‖ ^ 2 ≤ ∫ x, ‖s x‖ ^ 2 ∂V ∧
    ∫ x, ‖s x‖ ^ 2 ∂V ≤ B / K * ∑ x ∈ Λ, ‖s x‖ ^ 2

/-- The interpolation property (16) of Definition 1, with `K` in the place of `kⁿ`. -/
def IsInterpolationFor (V : Measure X) (H : Submodule ℂ (X → ℂ)) (K : ℝ) (Λ : Finset X)
    (C : ℝ) : Prop :=
  ∀ v : X → ℂ, ∃ s ∈ H, (∀ x ∈ Λ, s x = v x) ∧ ∫ x, ‖s x‖ ^ 2 ∂V ≤ C / K * ∑ x ∈ Λ, ‖v x‖ ^ 2

/-- The spaces `H k = H⁰(Lᵏ)` of a line bundle, as spaces of functions. -/
structure SectionSystem (X : Type*) [MetricSpace X] where
  /-- The space of sections of the `k`-th power. -/
  H : ℕ → Submodule ℂ (X → ℂ)
  isSectionSpace : ∀ k, IsSectionSpace (H k)
  mul_mem : ∀ k l, ∀ s ∈ H k, ∀ t ∈ H l, s * t ∈ H (k + l)

/-- Volume estimates for balls: `V(B(x, r)) ≃ r^m`, and the estimate (37) of shells. -/
structure VolumeBounds (V : Measure X) (m : ℕ) : Prop where
  ball_le : ∃ C : ℝ, 0 < C ∧ ∀ x r, 0 ≤ r → V.real (ball x r) ≤ C * r ^ m
  le_ball : ∃ c : ℝ, 0 < c ∧ ∀ x r, 0 ≤ r → r ≤ diam (univ : Set X) → c * r ^ m ≤ V.real (ball x r)
  shell_le : ∃ C : ℝ, 0 < C ∧ ∀ x r t, 0 ≤ r → 0 < t →
    V.real (ball x (r + t) \ ball x r) ≤ C * t * (r + t) ^ (m - 1)

namespace SectionSystem

variable (S : SectionSystem X) (V : Measure X) (n : ℕ)

/-- The estimates valid for all line bundles: the sub-mean value property (10), and the
consequence of Lemma 4 that `|s|` has Lipschitz constant `≲ √k sup |s|`. -/
structure IsRegular : Prop where
  submean : ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ s ∈ S.H k, ∀ z, ∀ δ : ℝ,
    0 < δ → δ ≤ 1 → ‖s z‖ ^ p ≤ C * (√k / δ) ^ (2 * n) * ∫ x in ball z (δ / √k), ‖s x‖ ^ p ∂V
  lipschitz : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ s ∈ S.H k, ∀ M : ℝ, (∀ x, ‖s x‖ ≤ M) →
    ∀ x y, |‖s x‖ - ‖s y‖| ≤ C * √k * M * dist x y

/-- The estimates of the Bergman kernel for positive line bundles: (8), (9) and (34). The function
`β` is `π⁻ⁿ λ₁ ⋯ λₙ`. The error `k ^ (n - 1/2)` in (34) is enough for the paper. -/
structure IsPositive (β : X → ℝ) : Prop where
  continuous : Continuous β
  pos : ∀ x, 0 < β x
  diag : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ x,
    c * (k : ℝ) ^ n ≤ ‖kernel V (S.H k) x x‖ ∧ ‖kernel V (S.H k) x x‖ ≤ C * (k : ℝ) ^ n
  decay : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ x y,
    ‖kernel V (S.H k) x y‖ ≤ C * (k : ℝ) ^ n * Real.exp (-c * √k * dist x y)
  asymptotics : ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ x,
    |‖kernel V (S.H k) x x‖ - β x * (k : ℝ) ^ n| ≤ C * (k : ℝ) ^ n / √k

/-- Sampling arrays (Definition 2). -/
def IsSamplingArray (Λ : ℕ → Finset X) : Prop :=
  ∃ (k₀ : ℕ) (A B : ℝ), 0 < A ∧ 0 < B ∧ ∀ k ≥ k₀, IsSamplingFor V (S.H k) ((k : ℝ) ^ n) (Λ k) A B

/-- Interpolation arrays (Definition 2). -/
def IsInterpolationArray (Λ : ℕ → Finset X) : Prop :=
  ∃ (k₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ k ≥ k₀, IsInterpolationFor V (S.H k) ((k : ℝ) ^ n) (Λ k) C

end SectionSystem

open Classical in
/-- The eigenvalues `λⱼ(Ω)`, in decreasing order, of the concentration operator `T_Ω s = P(s 1_Ω)`
of Section 5.2. They are the diagonal entries of the matrix of `⟨T_Ω s, t⟩ = ∫_Ω ⟨s, t⟩` in an
orthonormal basis for which it is diagonal. -/
def concentrationEigenvalue (V : Measure X) (H : Submodule ℂ (X → ℂ)) (Ω : Set X) :
    Fin (finrank ℂ H) → ℝ :=
  if h : ∃ l : Fin (finrank ℂ H) → ℝ, Antitone l ∧ ∃ b, IsONB V H b ∧
    ∀ i j, ip (V.restrict Ω) (b i) (b j) = if i = j then (l i : ℂ) else 0 then h.choose else 0

/-- The number `n(Ω, γ)` of eigenvalues strictly greater than `γ`. -/
def eigenvalueCount (V : Measure X) (H : Submodule ℂ (X → ℂ)) (Ω : Set X) (γ : ℝ) : ℕ :=
  Nat.card {i // γ < concentrationEigenvalue V H Ω i}

end FM
