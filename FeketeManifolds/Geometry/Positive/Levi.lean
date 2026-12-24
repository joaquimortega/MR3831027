/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Positive.Basic

/-!
# Weights in the charts of a good atlas

Smoothness of the weights in the charts, independence of the Levi form of the frame, and the
uniform lower bound of the Levi form of a positive bundle.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X] [MeasurableSpace X]
  {V : Measure X} (𝒜 : GoodAtlas n X V)

namespace HermitianLineBundle

variable (E : HermitianLineBundle n X)

/-- The weight of a frame in a chart is smooth at a point of the chart and of the frame. -/
theorem contDiffAt_weight [IsManifold 𝓘(ℝ, Cn n) ∞ X] {i : E.ι} {j : Fin 𝒜.N} {z : Cn n}
    (hz : z ∈ (𝒜.e j).target) (hi : (𝒜.e j).symm z ∈ E.U i) :
    ContDiffAt ℝ 2 (E.φ i ∘ (𝒜.e j).symm) z :=
  ((E.contDiffOn_weight i (𝒜.mem_atlas j)).contDiffAt (((𝒜.e j).isOpen_inter_preimage_symm
    (E.isOpen_U i)).mem_nhds ⟨hz, hi⟩)).of_le (by norm_cast)

/-- The Levi form of the weight does not depend on the frame. -/
theorem levi_weight_eq [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
    {i i' : E.ι} {j : Fin 𝒜.N} {z : Cn n} (hz : z ∈ (𝒜.e j).target)
    (hi : (𝒜.e j).symm z ∈ E.U i) (hi' : (𝒜.e j).symm z ∈ E.U i') (v : Cn n) :
    levi (E.φ i ∘ (𝒜.e j).symm) z v = levi (E.φ i' ∘ (𝒜.e j).symm) z v := by
  have : IsManifold 𝓘(ℂ, Cn n) 1 X := IsManifold.of_le (n := ∞) (by simp)
  set g := E.g i i' ∘ (𝒜.e j).symm
  have hW : IsOpen ((𝒜.e j).target ∩ (𝒜.e j).symm ⁻¹' (E.U i ∩ E.U i')) :=
    (𝒜.e j).isOpen_inter_preimage_symm ((E.isOpen_U i).inter (E.isOpen_U i'))
  have hmem : z ∈ (𝒜.e j).target ∩ (𝒜.e j).symm ⁻¹' (E.U i ∩ E.U i') := ⟨hz, hi, hi'⟩
  have hgd : DifferentiableOn ℂ g
      ((𝒜.e j).target ∩ (𝒜.e j).symm ⁻¹' (E.U i ∩ E.U i')) := by
    rw [← mdifferentiableOn_iff_differentiableOn]
    exact (E.mdifferentiableOn_g i i').comp ((mdifferentiableOn_atlas_symm
      (𝒜.mem_atlas j)).mono inter_subset_left) fun u hu ↦ hu.2
  have hg0 : ∀ u ∈ (𝒜.e j).target ∩ (𝒜.e j).symm ⁻¹' (E.U i ∩ E.U i'), g u ≠ 0 :=
    fun u hu ↦ E.g_ne_zero hu.2
  have hev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w := by
    filter_upwards [hW.mem_nhds hmem] with w hw
    exact hgd.differentiableAt (hW.mem_nhds hw)
  have heq : (E.φ i ∘ (𝒜.e j).symm) =ᶠ[𝓝 z]
      fun w ↦ (E.φ i' ∘ (𝒜.e j).symm) w + Real.log (‖g w‖ ^ 2) := by
    filter_upwards [hW.mem_nhds hmem] with w hw
    have := E.φ_sub i i' _ hw.2
    simp only [Function.comp_apply, g]
    linarith
  have hlog : ContDiffAt ℝ 2 (fun w ↦ Real.log (‖g w‖ ^ 2)) z := by
    have hgc : ContDiffAt ℝ 2 g z :=
      ((contDiffOn_real_of_differentiableOn hW hgd).contDiffAt (hW.mem_nhds hmem)).of_le
        (by norm_cast)
    exact (hgc.norm_sq ℝ).log (by simpa using hg0 z hmem)
  have h1 := E.contDiffAt_weight 𝒜 hz hi'
  have hlevi : levi (E.φ i ∘ (𝒜.e j).symm) z v =
      levi (fun w ↦ (E.φ i' ∘ (𝒜.e j).symm) w + Real.log (‖g w‖ ^ 2)) z v := by
    unfold levi hess
    rw [heq.fderiv.fderiv_eq]
  rw [hlevi, levi_add h1 hlog, levi_log_norm_sq hev (hg0 z hmem), add_zero]

/-- **Positivity is uniform**: the Levi form of the weights of a positive bundle is bounded below
in the charts of the atlas. -/
theorem IsPositive.exists_levi_lower [IsManifold 𝓘(ℂ, Cn n) ∞ X]
    [IsManifold 𝓘(ℝ, Cn n) ∞ X] (hE : E.IsPositive)
    {i : Fin 𝒜.N → E.ι} (hi : ∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ E.U (i j)) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ (i' : E.ι) (j : Fin 𝒜.N), ∀ z ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ),
      (𝒜.e j).symm z ∈ E.U i' → ∀ v, a₀ * ‖v‖ ^ 2 ≤ levi (E.φ i' ∘ (𝒜.e j).symm) z v := by
  have hj : ∀ j : Fin 𝒜.N, ∃ a : ℝ, 0 < a ∧ ∀ z ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ),
      ∀ v ∈ sphere (0 : Cn n) 1, a ≤ levi (E.φ (i j) ∘ (𝒜.e j).symm) z v := by
    intro j
    set ψ := E.φ (i j) ∘ (𝒜.e j).symm
    set W := (𝒜.e j).target ∩ (𝒜.e j).symm ⁻¹' E.U (i j)
    have hWo : IsOpen W := (𝒜.e j).isOpen_inter_preimage_symm (E.isOpen_U _)
    have h4W : closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ W := fun z hz ↦
      ⟨𝒜.closedBall_subset j hz, hi j (mem_image_of_mem _ hz)⟩
    have hψ : ContDiffOn ℝ ∞ ψ W := E.contDiffOn_weight (i j) (𝒜.mem_atlas j)
    have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ ψ)) W :=
      (hψ.fderiv_of_isOpen (m := ∞) hWo le_rfl).continuousOn_fderiv_of_isOpen hWo
        (WithTop.coe_le_coe.2 le_top)
    set K := closedBall (𝒜.c j) (4 * 𝒜.ρ) ×ˢ sphere (0 : Cn n) 1
    have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
    have hc : ContinuousOn (fun p : Cn n × Cn n ↦ levi ψ p.1 p.2) K := by
      have hD : ContinuousOn (fun p : Cn n × Cn n ↦ fderiv ℝ (fderiv ℝ ψ) p.1) K :=
        (h2.mono h4W).comp continuous_fst.continuousOn fun p hp ↦ hp.1
      unfold levi hess
      refine ContinuousOn.div_const (ContinuousOn.add ?_ ?_) _
      · exact (hD.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
      · exact (hD.clm_apply (continuous_snd.const_smul Complex.I).continuousOn).clm_apply
          (continuous_snd.const_smul Complex.I).continuousOn
    have hpos : ∀ p ∈ K, 0 < levi ψ p.1 p.2 := by
      rintro ⟨z, v⟩ ⟨hz, hv⟩
      have hzt := 𝒜.closedBall_subset j hz
      have hv0 : v ≠ 0 := by
        rintro rfl
        simp at hv
      have h := (hE ((𝒜.e j).symm z)).levi_pos (𝒜.mem_atlas j) ((𝒜.e j).map_target hzt)
        (h4W hz).2 hv0
      rwa [(𝒜.e j).right_inv hzt] at h
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz v hv ↦ (he.subset ⟨hz, hv⟩ : (z, v) ∈ (∅ : Set _)).elim⟩
    obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hc
    exact ⟨_, hpos p hp, fun z hz v hv ↦ isMinOn_iff.1 hmin (z, v) ⟨hz, hv⟩⟩
  choose a ha hle using hj
  obtain ⟨a₀, ha₀, haa⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ j, a₀ ≤ a j := by
    rcases isEmpty_or_nonempty (Fin 𝒜.N) with h | h
    · exact ⟨1, one_pos, fun j ↦ (IsEmpty.false j).elim⟩
    obtain ⟨j₀, hj₀⟩ := Finite.exists_min a
    exact ⟨a j₀, ha j₀, hj₀⟩
  refine ⟨a₀, ha₀, fun i' j z hz hi' v ↦ ?_⟩
  have hzt := 𝒜.closedBall_subset j hz
  rw [E.levi_weight_eq 𝒜 hzt hi' (hi j (mem_image_of_mem _ hz))]
  rcases eq_or_ne v 0 with rfl | hv
  · simp [levi, hess]
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  set u := ‖v‖⁻¹ • v
  have hu : u ∈ sphere (0 : Cn n) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv']
  have hvu : v = ‖v‖ • u := by rw [smul_inv_smul₀ hv']
  conv_rhs => rw [hvu, levi_smul_vec]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left ((haa j).trans (hle j z hz u hu)) (sq_nonneg _)

end HermitianLineBundle

end FM
