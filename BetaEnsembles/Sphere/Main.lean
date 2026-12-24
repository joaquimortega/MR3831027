/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.AlmostSure
public import BetaEnsembles.Sphere.Sections
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The spherical ensemble

Theorem 1.2 and Corollary 3.1 for the spherical ensemble, with the chordal distance, and its density
(1.2) in the plane.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace BetaEnsembles

namespace Main

open FM (wasserstein)

/-- `normalize` commutes with the image of measures. -/
private lemma map_normalize {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (μ : Measure α) {g : α → γ} (hg : Measurable g) :
    (BetaEnsembles.normalize μ).map g = BetaEnsembles.normalize (μ.map g) := by
  rw [BetaEnsembles.normalize, BetaEnsembles.normalize, Measure.map_smul,
    Measure.map_apply hg MeasurableSet.univ, preimage_univ]
  exact hg.aemeasurable

/-- Every index occurs in `N - 1` pairs. -/
private lemma prod_prod_Ioi_mul {M : Type*} [CommMonoid M] {N : ℕ} (a : Fin N → M) :
    ∏ i, ∏ j ∈ Finset.Ioi i, (a i * a j) = ∏ l, a l ^ (N - 1) := by
  refine (Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag fun _ i ↦ a i).trans ?_
  simp [Finset.card_compl]

/-- The density of `sphericalWeight` is measurable. -/
private lemma measurable_weight (N : ℕ) (β : ℝ) : Measurable fun P : Fin N → S2 ↦
    ENNReal.ofReal (∏ i, ∏ j ∈ Finset.Ioi i, dist (P i) (P j) ^ β) := by
  fun_prop

/-- The density of the sphere, with the area factors, is a multiple of the density (1.2). -/
private lemma weight_invStereo {N : ℕ} (z : Fin N → ℂ) :
    (∏ l, ENNReal.ofReal (1 / (Real.pi * (1 + ‖z l‖ ^ 2) ^ 2))) *
      ENNReal.ofReal (∏ i, ∏ j ∈ Finset.Ioi i, dist (invStereo (z i)) (invStereo (z j)) ^ (2 : ℝ)) =
    ENNReal.ofReal ((∏ _l : Fin N, Real.pi⁻¹) * ∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, (4 : ℝ)) *
      ENNReal.ofReal ((∏ l, 1 / (1 + ‖z l‖ ^ 2) ^ (N + 1)) *
        ∏ i, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ 2) := by
  have ha : ∀ l, (0 : ℝ) < 1 + ‖z l‖ ^ 2 := fun l ↦ by positivity
  have hdist : ∀ i j, dist (invStereo (z i)) (invStereo (z j)) ^ (2 : ℝ) =
      4 * ‖z i - z j‖ ^ 2 / ((1 + ‖z i‖ ^ 2) * (1 + ‖z j‖ ^ 2)) := fun i j ↦ by
    rw [Real.rpow_two, dist_invStereo, div_pow, mul_pow, mul_pow, Real.sq_sqrt (ha i).le,
      Real.sq_sqrt (ha j).le]
    ring
  have hpair : ∏ i, ∏ j ∈ Finset.Ioi i,
        (4 * ‖z i - z j‖ ^ 2 / ((1 + ‖z i‖ ^ 2) * (1 + ‖z j‖ ^ 2))) =
      (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, (4 : ℝ)) * (∏ i, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ 2) /
        ∏ l, (1 + ‖z l‖ ^ 2) ^ (N - 1) := by
    rw [← prod_prod_Ioi_mul]
    simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hprod : (∏ l, 1 / (Real.pi * (1 + ‖z l‖ ^ 2) ^ 2)) / ∏ l, (1 + ‖z l‖ ^ 2) ^ (N - 1) =
      (∏ _l : Fin N, Real.pi⁻¹) * ∏ l, 1 / (1 + ‖z l‖ ^ 2) ^ (N + 1) := by
    rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hl := l.pos
    rw [show N + 1 = 2 + (N - 1) by omega, pow_add]
    field_simp
  rw [← ENNReal.ofReal_prod_of_nonneg (fun l _ ↦ by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [hdist]
  rw [hpair]
  linear_combination (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, (4 : ℝ)) *
    (∏ i, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ 2) * hprod

/-- The density (1.2) in the plane is the density `∏_{i<j} ‖Pᵢ - Pⱼ‖²` on the sphere (p. 380). -/
theorem map_planarEnsemble (N : ℕ) :
    (planarEnsemble N).map (fun z i ↦ invStereo (z i)) = sphericalEnsemble N 2 := by
  set g : (Fin N → ℂ) → (Fin N → S2) := fun z i ↦ invStereo (z i)
  have hg : Measurable g :=
    Measurable.of_eval fun i ↦ continuous_invStereo.measurable.comp (measurable_pi_apply i)
  set c := ENNReal.ofReal ((∏ _l : Fin N, Real.pi⁻¹) * ∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, (4 : ℝ))
    with hc
  have hρ : Measurable fun w : ℂ ↦ ENNReal.ofReal (1 / (Real.pi * (1 + ‖w‖ ^ 2) ^ 2)) := by
    fun_prop
  have : IsProbabilityMeasure (planarArea.map invStereo) := by
    rw [map_invStereo_planarArea]; infer_instance
  have : IsProbabilityMeasure planarArea :=
    Measure.isProbabilityMeasure_of_map continuous_invStereo.aemeasurable
  have hpi : (Measure.pi fun _ : Fin N ↦ planarArea) = volume.withDensity
      fun z ↦ ∏ l, ENNReal.ofReal (1 / (Real.pi * (1 + ‖z l‖ ^ 2) ^ 2)) := by
    have : SigmaFinite ((volume : Measure ℂ).withDensity
        fun w ↦ ENNReal.ofReal (1 / (Real.pi * (1 + ‖w‖ ^ 2) ^ 2))) :=
      inferInstanceAs (SigmaFinite planarArea)
    exact TauCeti.pi_withDensity (fun _ : Fin N ↦ (volume : Measure ℂ)) fun _ ↦ hρ
  have hσ : (Measure.pi fun _ : Fin N ↦ sphereArea) =
      (Measure.pi fun _ : Fin N ↦ planarArea).map g := by
    rw [← map_invStereo_planarArea]
    exact (Measure.pi_map_pi fun _ ↦ continuous_invStereo.measurable.aemeasurable).symm
  have h : sphericalWeight N 2 = c • (planarWeight N).map g := by
    rw [sphericalWeight, hσ, ← Measure.map_withDensity_comp hg.aemeasurable
      (measurable_weight N 2).aemeasurable, hpi,
      ← withDensity_mul _ (by fun_prop) ((measurable_weight N 2).comp hg), ← Measure.map_smul,
      planarWeight, ← withDensity_smul _ (by fun_prop)]
    · congr 2
      funext z
      exact weight_invStereo z
    · exact hg.aemeasurable
  have h0 : c ≠ 0 := by
    rw [hc, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos (Finset.prod_pos fun _ _ ↦ inv_pos.2 Real.pi_pos)
      (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ by norm_num)
  rw [planarEnsemble, map_normalize _ hg, sphericalEnsemble, h,
    normalize_smul _ h0 ENNReal.ofReal_ne_top]

/-- The spherical ensemble is invariant under the isometries of the sphere (p. 380). -/
theorem map_sphericalEnsemble (N : ℕ) (β : ℝ)
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (sphericalEnsemble N β).map (fun P i ↦ rotate U (P i)) = sphericalEnsemble N β := by
  have hr : Measurable (rotate U) := (isometry_rotate U).continuous.measurable
  have hg : Measurable fun (P : Fin N → S2) i ↦ rotate U (P i) :=
    Measurable.of_eval fun i ↦ hr.comp (measurable_pi_apply i)
  have hpi : (Measure.pi fun _ : Fin N ↦ sphereArea).map (fun P i ↦ rotate U (P i)) =
      Measure.pi fun _ : Fin N ↦ sphereArea := by
    have : SigmaFinite (sphereArea.map (rotate U)) := by
      rw [map_rotate_sphereArea]; infer_instance
    rw [Measure.pi_map_pi fun _ ↦ hr.aemeasurable, map_rotate_sphereArea]
  have h : (sphericalWeight N β).map (fun P i ↦ rotate U (P i)) = sphericalWeight N β := by
    conv_rhs => rw [sphericalWeight, ← hpi]
    rw [← Measure.map_withDensity_comp hg.aemeasurable (measurable_weight N β).aemeasurable,
      sphericalWeight]
    simp only [Function.comp_def, (isometry_rotate U).dist_eq]
  rw [sphericalEnsemble, map_normalize _ hg, h]

/-- **Theorem 1.2 for the spherical ensemble**, for all `β ≥ 1` and any number `N ≥ 1` of
points. -/
theorem theorem1_2_sphere : ∃ C : ℝ, ∀ β : ℝ, 1 ≤ β → ∀ N : ℕ, 1 ≤ N →
    ∫⁻ P, wasserstein (empiricalMeasure P) sphereArea ∂(sphericalEnsemble N β) ≤
      ENNReal.ofReal (C / √N) := by
  obtain ⟨C, hC⟩ := exists_integral_dist_mul_kernel_sphere_le
  refine ⟨C, fun β hβ N hN ↦ ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, N = d + 1 := ⟨N - 1, by omega⟩
  obtain ⟨b, hb⟩ := exists_basis_sphereSections d
  have h := lintegral_wasserstein_bergmanMeasure_le (V := sphereArea)
    (isSectionSpace_sphereSections d) b (Nat.succ_pos d) hβ (hC d)
  have he : (fun i ↦ (b i : S2 → ℂ)) = sphereMonomial d := funext hb
  rw [he, bergmanMeasure_sphereSections, ← sphericalEnsemble_eq] at h
  exact h

/-- **Corollary 3.1 for the spherical ensemble** (p. 386), with `√(log k)`. -/
theorem corollary3_1_sphere_sqrt_log {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {P : ∀ k : ℕ, Ω → Fin k → S2} (hP : ∀ k, AEMeasurable (P k) Q)
    (hlaw : ∀ k, Q.map (P k) = sphericalEnsemble k 2) :
    ∃ C : ℝ, ∀ᵐ ω ∂Q, ∀ᶠ k : ℕ in atTop, wasserstein (empiricalMeasure (P k ω)) sphereArea ≤
      ENNReal.ofReal (C * √(Real.log k) / √k) := by
  -- For `k = 0` the law is the unit mass on a point, so `Q` is a probability measure.
  have h0 : IsProbabilityMeasure (sphericalEnsemble 0 2) := by
    constructor
    simp [sphericalEnsemble, sphericalWeight, BetaEnsembles.normalize]
  have : IsProbabilityMeasure (Q.map (P 0)) := by rw [hlaw]; exact h0
  have : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_of_map (hP 0)
  have hprob : ∀ k, IsProbabilityMeasure (sphericalEnsemble k 2) := fun k ↦
    hlaw k ▸ (Measure.isProbabilityMeasure_map_iff (hP k)).2 inferInstance
  obtain ⟨C, hC⟩ := theorem1_2_sphere
  have hdiam : diam (univ : Set S2) ≤ 2 :=
    diam_le_of_forall_dist_le (by norm_num) fun x _ y _ ↦ dist_le_two x y
  obtain ⟨B, hB⟩ := ae_eventually_wasserstein_le (N := fun k ↦ k) (fun k ↦ sphericalEnsemble k 2)
    sphereArea (n := 1) le_rfl (A := C) (c := 1) (D := 2) one_pos two_pos (k₀ := 1)
    (fun k _ ↦ by simp) (fun k hk ↦ hC 2 one_le_two k hk) (fun k hk a ha ↦ by
      obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
      obtain ⟨b, hb⟩ := exists_basis_sphereSections d
      have h := measureReal_wasserstein_le (V := sphereArea) (isSectionSpace_sphereSections d) b
        sphereArea hdiam ha
      have he : (fun i ↦ (b i : S2 → ℂ)) = sphereMonomial d := funext hb
      rw [he, ← sphericalEnsemble_eq] at h
      exact h) hP hlaw
  exact ⟨B, by simpa using hB⟩

/-- **Corollary 3.1 for the spherical ensemble** (p. 386), as printed: `W(μ_k, ν) = O(log k / √k)`
almost surely. -/
theorem corollary3_1_sphere {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {P : ∀ k : ℕ, Ω → Fin k → S2} (hP : ∀ k, AEMeasurable (P k) Q)
    (hlaw : ∀ k, Q.map (P k) = sphericalEnsemble k 2) :
    ∃ C : ℝ, ∀ᵐ ω ∂Q, ∀ᶠ k : ℕ in atTop, wasserstein (empiricalMeasure (P k ω)) sphereArea ≤
      ENNReal.ofReal (C * Real.log k / √k) :=
  exists_ae_eventually_le_log (corollary3_1_sphere_sqrt_log hP hlaw)

end Main

end BetaEnsembles
