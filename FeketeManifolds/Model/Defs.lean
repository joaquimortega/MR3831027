/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Defs
public import FeketeManifolds.Fock.Defs

/-!
# Scaled normal coordinates

Definition 3 and the scaling of Section 8.2, as an interface between the geometry and the
Bargmann–Fock space. For `x` in a set `P`, where the curvature is positive, `T₀ x` is the inverse of
a normal chart at `x`, defined on a ball of `ℂⁿ`. The function `fr₀ x` is the coordinate, in the
holomorphic frame of the normal coordinates, of the unit vectors that give the values of the
sections of `L`. So `z ↦ fr₀ x z ^ k * s (T₀ x z)` is holomorphic if `s` is a section of `Lᵏ`, and
`|fr₀ x z| = e^{|z|²/2 + O(|z|³)}`, which is (44). At the level `k` we use the dilation `z = w/√k`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Normal coordinates at the points of `P` (Definition 3), with uniform constants. -/
structure LocalModel (S : SectionSystem X) (V : Measure X) (n : ℕ) (P : Set X) where
  /-- The inverse of the chart. -/
  T₀ : X → Cn n → X
  /-- The frame. -/
  fr₀ : X → Cn n → ℂ
  /-- The density of the volume. -/
  J₀ : X → Cn n → ℝ
  /-- The radius of the charts. -/
  r₀ : ℝ
  /-- A constant for all the estimates. -/
  C : ℝ
  r₀_pos : 0 < r₀
  one_le_C : 1 ≤ C
  T_zero : ∀ x ∈ P, T₀ x 0 = x
  dist_le : ∀ x ∈ P, ∀ z ∈ ball (0 : Cn n) r₀, ∀ z' ∈ ball (0 : Cn n) r₀,
    dist (T₀ x z) (T₀ x z') ≤ C * dist z z'
  le_dist : ∀ x ∈ P, ∀ z ∈ ball (0 : Cn n) r₀, ∀ z' ∈ ball (0 : Cn n) r₀,
    dist z z' ≤ C * dist (T₀ x z) (T₀ x z')
  surj : ∀ x ∈ P, ∀ y, dist x y < r₀ / C → ∃ z ∈ ball (0 : Cn n) r₀, T₀ x z = y
  holo : ∀ x ∈ P, ∀ k : ℕ, ∀ s ∈ S.H k,
    DifferentiableOn ℂ (fun z ↦ fr₀ x z ^ k * s (T₀ x z)) (ball 0 r₀)
  norm_fr : ∀ x ∈ P, ∀ z ∈ ball (0 : Cn n) r₀, ∃ ε : ℝ,
    ‖fr₀ x z‖ = Real.exp (‖z‖ ^ 2 / 2 + ε) ∧ |ε| ≤ C * ‖z‖ ^ 3 ∧ |ε| ≤ ‖z‖ ^ 2 / 8
  continuousOn_J : ∀ x ∈ P, ContinuousOn (J₀ x) (ball 0 r₀)
  volume_image : ∀ x ∈ P, ∀ A ⊆ ball (0 : Cn n) r₀, MeasurableSet A →
    MeasurableSet (T₀ x '' A) ∧ V (T₀ x '' A) = ∫⁻ z in A, ENNReal.ofReal (J₀ x z)
  J_mem : ∀ x ∈ P, ∀ z ∈ ball (0 : Cn n) r₀,
    C⁻¹ ≤ J₀ x z ∧ J₀ x z ≤ C ∧ |J₀ x z - J₀ x 0| ≤ C * ‖z‖

namespace LocalModel

variable {S : SectionSystem X} {V : Measure X} {n : ℕ} {P : Set X} (𝓜 : LocalModel S V n P)

/-- The chart is injective. -/
theorem injOn_T₀ {x : X} (hx : x ∈ P) : InjOn (𝓜.T₀ x) (ball 0 𝓜.r₀) := by
  intro z hz z' hz' h
  have := 𝓜.le_dist x hx z hz z' hz'
  rw [h, dist_self, mul_zero] at this
  exact dist_le_zero.1 this

/-- The chart is continuous. -/
theorem continuousOn_T₀ {x : X} (hx : x ∈ P) : ContinuousOn (𝓜.T₀ x) (ball 0 𝓜.r₀) :=
  (LipschitzOnWith.of_dist_le_mul (K := 𝓜.C.toNNReal) fun z hz z' hz' ↦ by
    rw [Real.coe_toNNReal _ (zero_le_one.trans 𝓜.one_le_C)]
    exact 𝓜.dist_le x hx z hz z' hz').continuousOn

/-- The scaled chart at the level `k`. -/
def T (x : X) (k : ℕ) (w : Cn n) : X := 𝓜.T₀ x ((√k)⁻¹ • w)

/-- The dilation of level `k` maps the ball of radius `r₀√k` to the ball of the chart. -/
theorem inv_sqrt_smul_mem {k : ℕ} (hk : 1 ≤ k) {w : Cn n} (hw : ‖w‖ < 𝓜.r₀ * √k) :
    (√k)⁻¹ • w ∈ ball (0 : Cn n) 𝓜.r₀ := by
  have h : (0 : ℝ) < √k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_lt_iff₀ h,
    mul_comm]
  exact hw

/-- A scaled chart maps balls to measurable sets. -/
theorem measurableSet_image_T {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k) {R : ℝ}
    (hR : R ≤ 𝓜.r₀ * √k) : MeasurableSet (𝓜.T x k '' ball 0 R) := by
  have himg : 𝓜.T x k '' ball 0 R = 𝓜.T₀ x '' ((fun w : Cn n ↦ (√k)⁻¹ • w) '' ball 0 R) := by
    rw [image_image]
    rfl
  rw [himg]
  have hsub : (fun w : Cn n ↦ (√k)⁻¹ • w) '' ball 0 R ⊆ ball 0 𝓜.r₀ := by
    rintro _ ⟨w, hw, rfl⟩
    exact 𝓜.inv_sqrt_smul_mem hk ((mem_ball_zero_iff.1 hw).trans_le hR)
  have h0 : (√(k : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (by exact_mod_cast hk)).ne'
  exact (𝓜.volume_image x hx _ hsub
    ((measurableEmbedding_const_smul₀ h0).measurableSet_image.2 measurableSet_ball)).1

/-- The frame of the level `k` in the scaled chart. -/
def fr (x : X) (k : ℕ) (w : Cn n) : ℂ := 𝓜.fr₀ x ((√k)⁻¹ • w) ^ k

/-- The density of the volume at the point `x`. -/
def D (x : X) : ℝ := 𝓜.J₀ x 0

/-- A function on `X` (a section, in unit frames) in the scaled normal coordinates. -/
def loc (x : X) (k : ℕ) (s : X → ℂ) (w : Cn n) : ℂ := 𝓜.fr x k w * s (𝓜.T x k w)

/-- The set `Σ_k` of Definition 4: a subset of `X` in the scaled coordinates. -/
def pull (x : X) (k : ℕ) (Λ : Set X) : Set (Cn n) := {w ∈ ball 0 (𝓜.r₀ * √k) | 𝓜.T x k w ∈ Λ}

/-- The section `s` of level `k` approximates the function `f` on the ball of radius `M`, in the
scaled normal coordinates at `x`, up to an error `e`; `χ` is a cut-off function. -/
def IsApprox (x : X) (k : ℕ) (M : ℝ) (χ : Cn n → ℝ) (f : Cn n → ℂ) (s : X → ℂ) (e : ℝ) : Prop :=
  ∫ w in ball (0 : Cn n) M, ‖χ w * f w - 𝓜.loc x k s w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) ≤ e ∧
    (k : ℝ) ^ n * ∫ y in (𝓜.T x k '' ball 0 M)ᶜ, ‖s y‖ ^ 2 ∂V ≤ e

/-- **Lemma 16**, as a property of the local model: functions that are holomorphic on a ball of
radius `2M` are approximated by sections, with an error `O(M⁻²)`. -/
def HasApprox : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 1 ≤ M → ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, 2 * M < 𝓜.r₀ * √k ∧
    ∃ χ : Cn n → ℝ, Continuous χ ∧ (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) ∧ (∀ w, ‖w‖ ≤ M / 2 → χ w = 1) ∧
      (∀ w, M ≤ ‖w‖ → χ w = 0) ∧ (∀ w w', |χ w - χ w'| ≤ C / M * dist w w') ∧
      ∀ x ∈ P, ∀ f : Cn n → ℂ, DifferentiableOn ℂ f (ball 0 (2 * M)) →
        ∃ s ∈ S.H k, 𝓜.IsApprox x k M χ f s
          (C / M ^ 2 * ∫ w in ball (0 : Cn n) M, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2))

/-- Peak sections: sections with `|s(x)| = 1` and almost minimal norm. -/
def HasPeak : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ x ∈ P, ∃ s ∈ S.H k, ‖s x‖ = 1 ∧
    (k : ℝ) ^ n * ∫ y, ‖s y‖ ^ 2 ∂V ≤ Real.pi ^ n * 𝓜.D x * (1 + C / √k)

/-- The metric is conformal to the Euclidean one in the limit: `√k d(x, T w) → a(x) |w|`. In
dimension one this holds for every hermitian metric. -/
def IsIsotropic (a : X → ℝ) : Prop :=
  (∀ x ∈ P, 0 < a x ∧ 𝓜.D x = a x ^ (2 * n)) ∧ ∀ M ε : ℝ, 0 < ε → ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀,
    ∀ x ∈ P, ∀ w w' : Cn n, ‖w‖ ≤ M → ‖w'‖ ≤ M →
      |√k * dist (𝓜.T x k w) (𝓜.T x k w') - a x * dist w w'| ≤ ε

end LocalModel

end FM
