/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.AlmostSure
public import BetaEnsembles.Expectation
public import FeketeManifolds.Geometry.Positive
public import FeketeManifolds.Geometry.Volume
public import FeketeManifolds.Model.Bergman

/-!
# Positive line bundles: Theorem 1.2 and Corollary 3.1

The standard estimates (2.1) and (2.3) of the Bergman kernel and the asymptotics of
`N_k = dim H⁰(X, Lᵏ)`, which the paper quotes, are proved in the formalization of MR3459956
(`FeketeManifolds/`). Here they are written for the normalized volume `σ`, and the two results of
the paper follow.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold

namespace BetaEnsembles

open FM (Cn HermitianLineBundle IsVolume kernel wasserstein)

/-- The space of the functions `L.val s`, for the holomorphic sections `s` of `L`: the sections read
in unit vectors of the fibres. -/
def sectionSpace {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X]
    (L : HermitianLineBundle n X) : Submodule ℂ (X → ℂ) :=
  L.sections.map L.valₗ

section Kernel

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {H : Submodule ℂ (X → ℂ)}

/-- The Bergman kernel for the measure `c V` is `c⁻¹` times the one for `V`. -/
theorem kernel_smul_measure (hH : FM.IsSectionSpace H) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (x y : X) : kernel (c • V) H x y = ((c.toReal : ℂ))⁻¹ * kernel V H x y := by
  sorry

/-- The Bergman measure does not change when the reference measure is multiplied by a constant. -/
theorem bergmanMeasure_smul_measure (hH : FM.IsSectionSpace H) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : c ≠ ⊤) : bergmanMeasure (c • V) H = bergmanMeasure V H := by
  sorry

end Kernel

namespace Main

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [ChartedSpace (Cn n) X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X]
  {V ν : Measure X} {L : HermitianLineBundle n X}

/-- `N_k = c kⁿ + O(k^{n-1/2})` with `c = (2π)⁻ⁿ (n!)⁻¹ ∫ (i∂∂̄φ)ⁿ = c₁(L)ⁿ / n!` (p. 378). -/
theorem finrank_sections_asymptotics (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) :
    0 < ν.real univ ∧ ν univ ≠ ⊤ ∧ ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀,
      |(finrank ℂ (L.pow k).sections : ℝ) -
        ν.real univ / ((2 * Real.pi) ^ n * n.factorial) * (k : ℝ) ^ n| ≤ C * (k : ℝ) ^ n / √k := by
  sorry

/-- The estimate (2.1), p. 384: the total variation of `N_k⁻¹ K_k(x, x) dσ - ν`. -/
theorem bergmanMeasure_sub_le (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∀ A : Set X, MeasurableSet A →
      |(bergmanMeasure (normalize V) (sectionSpace (L.pow k))).real A - (normalize ν).real A| ≤
        C / √k := by
  sorry

/-- The off-diagonal estimate (2.3), p. 385. -/
theorem norm_kernel_le (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) :
    ∃ (c C : ℝ) (k₀ : ℕ), 0 < c ∧ ∀ k ≥ k₀, ∀ x y : X,
      ‖kernel (normalize V) (sectionSpace (L.pow k)) x y‖ ≤
        C * finrank ℂ (L.pow k).sections * Real.exp (-c * √k * dist x y) := by
  sorry

/-- The estimate (2.2), p. 385. -/
theorem integral_dist_mul_norm_kernel_le (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∀ y : X,
      ∫ x, dist x y * ‖kernel (normalize V) (sectionSpace (L.pow k)) x y‖ ∂(normalize V) ≤
        C / √k := by
  sorry

/-- **Theorem 1.2** (p. 380). The expected Kantorovich–Vaserstein distance from the empirical
measure of the `β`-ensemble of `Lᵏ` to the equilibrium measure is at most `C / √k`. The constant is
the same for all `β ≥ 1`. The bundle `Lᵏ` must have a nonzero section, which holds for large `k`:
see `finrank_sections_asymptotics`. -/
theorem theorem1_2 (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) :
    ∃ C : ℝ, ∀ β : ℝ, 1 ≤ β → ∀ k : ℕ, 1 ≤ k → 0 < finrank ℂ (L.pow k).sections →
      ∀ b : Basis (Fin (finrank ℂ (L.pow k).sections)) ℂ (L.pow k).sections,
        ∫⁻ x, wasserstein (empiricalMeasure x) (normalize ν)
          ∂(bundleEnsemble (L.pow k) (normalize V) b β) ≤ ENNReal.ofReal (C / √k) := by
  sorry

/-- **Corollary 3.1** (p. 386), with `√(log k)` in dimension one. For each `k` the random
configuration `x k` has the law of the ensemble of `Lᵏ` with `β = 2`. The configurations need not be
independent. -/
theorem corollary3_1_sqrt_log (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν)
    (b : ∀ k, Basis (Fin (finrank ℂ (L.pow k).sections)) ℂ (L.pow k).sections)
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {x : ∀ k, Ω → Fin (finrank ℂ (L.pow k).sections) → X} (hx : ∀ k, AEMeasurable (x k) Q)
    (hlaw : ∀ k, Q.map (x k) = bundleEnsemble (L.pow k) (normalize V) (b k) 2) :
    ∃ C : ℝ, ∀ᵐ a ∂Q, ∀ᶠ k : ℕ in atTop, wasserstein (empiricalMeasure (x k a)) (normalize ν) ≤
      ENNReal.ofReal (if n = 1 then C * √(Real.log k) / √k else C / √k) := by
  sorry

/-- **Corollary 3.1** (p. 386), first case: `W(μ_k, ν) = O(1 / √k)` almost surely if
`dim X > 1`. -/
theorem corollary3_1_of_one_lt (hn : 1 < n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν)
    (b : ∀ k, Basis (Fin (finrank ℂ (L.pow k).sections)) ℂ (L.pow k).sections)
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {x : ∀ k, Ω → Fin (finrank ℂ (L.pow k).sections) → X} (hx : ∀ k, AEMeasurable (x k) Q)
    (hlaw : ∀ k, Q.map (x k) = bundleEnsemble (L.pow k) (normalize V) (b k) 2) :
    ∃ C : ℝ, ∀ᵐ a ∂Q, ∀ᶠ k : ℕ in atTop, wasserstein (empiricalMeasure (x k a)) (normalize ν) ≤
      ENNReal.ofReal (C / √k) := by
  sorry

/-- **Corollary 3.1** (p. 386), second case: `W(μ_k, ν) = O(log k / √k)` almost surely if
`dim X = 1`. -/
theorem corollary3_1_of_eq_one (hn : n = 1) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν)
    (b : ∀ k, Basis (Fin (finrank ℂ (L.pow k).sections)) ℂ (L.pow k).sections)
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {x : ∀ k, Ω → Fin (finrank ℂ (L.pow k).sections) → X} (hx : ∀ k, AEMeasurable (x k) Q)
    (hlaw : ∀ k, Q.map (x k) = bundleEnsemble (L.pow k) (normalize V) (b k) 2) :
    ∃ C : ℝ, ∀ᵐ a ∂Q, ∀ᶠ k : ℕ in atTop, wasserstein (empiricalMeasure (x k a)) (normalize ν) ≤
      ENNReal.ofReal (C * Real.log k / √k) := by
  sorry

end Main

end BetaEnsembles
