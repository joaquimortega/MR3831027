/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Defs

/-!
# The Bargmann–Fock space `BF²(ℂⁿ)` (Section 8.2)

The norm is `‖f‖² = ∫ |f(z)|² e^{-|z|²} dm(z)` (Definition 5). Sums are in `ℝ≥0∞`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace FM

variable {n : ℕ}

/-- The square of the norm of `BF²` (Definition 5). -/
def fockSq (f : Cn n → ℂ) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2))

/-- The sum `∑_{σ ∈ Σ} |v σ|² e^{-|σ|²}`. -/
def fockSum (Γ : Set (Cn n)) (v : Cn n → ℂ) : ℝ≥0∞ :=
  ∑' σ : Γ, ENNReal.ofReal (‖v σ‖ ^ 2 * Real.exp (-‖(σ : Cn n)‖ ^ 2))

/-- Sampling sequences for `BF²` (p. 452). -/
def IsFockSampling (Γ : Set (Cn n)) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Cn n → ℂ, Differentiable ℂ f → fockSq f ≠ ⊤ →
    fockSq f ≤ C * fockSum Γ f ∧ fockSum Γ f ≤ C * fockSq f

/-- Interpolation sequences for `BF²` (p. 452). -/
def IsFockInterpolation (Γ : Set (Cn n)) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : Cn n → ℂ, fockSum Γ v ≠ ⊤ → ∃ f : Cn n → ℂ, Differentiable ℂ f ∧
    (∀ σ ∈ Γ, f σ = v σ) ∧ fockSq f ≤ C * fockSum Γ v

/-- `Γ` is `δ`-separated. -/
def IsSep (δ : ℝ) (Γ : Set (Cn n)) : Prop := ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b

/-- Weak convergence of the sets `Γ i` to `Γ₀` (p. 452): convergence of the sums over the sets of
the continuous functions with compact support. -/
def TendstoWeakly {ι : Type*} (Γ : ι → Set (Cn n)) (l : Filter ι) (Γ₀ : Set (Cn n)) : Prop :=
  ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun i ↦ ∑ᶠ σ ∈ Γ i, f σ) l (𝓝 (∑ᶠ σ ∈ Γ₀, f σ))

end FM
