/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Dbar.Local
public import FeketeManifolds.Geometry.Atlas
public import FeketeManifolds.Fock.Basic

/-!
# Preliminaries for the gluing theorem

The pointwise norm of a family of local functions that is compatible with the transition functions,
the change of variables in a chart of a good atlas, and the mean value inequality for entire
functions.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ}

/-! ## Entire functions -/

/-- The mean value property of entire functions on balls of `ℂⁿ`. -/
theorem setIntegral_ball_zero_of_differentiable {f : Cn n → ℂ} (hf : Differentiable ℂ f)
    (z : Cn n) (r : ℝ) :
    ∫ w in ball (0 : Cn n) r, f (z + w) = volume.real (ball (0 : Cn n) r) • f z := by
  have h := setIntegral_ball_eq_smul (lt_add_one r)
    (hf.comp (differentiable_id.const_add z)).differentiableOn
  simpa using h

/-- The mean value inequality for the square of an entire function. -/
theorem norm_sq_le_setIntegral_ball {f : Cn n → ℂ} (hf : Differentiable ℂ f) (z : Cn n) {r : ℝ}
    (hr : 0 < r) :
    ‖f z‖ ^ 2 ≤ (volume.real (ball (0 : Cn n) r))⁻¹ * ∫ w in ball z r, ‖f w‖ ^ 2 := by
  have hV : 0 < volume.real (ball (0 : Cn n) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  have h := setIntegral_ball_zero_of_differentiable (f := fun w ↦ f w ^ 2) (hf.pow 2) z r
  have htr : ∫ w in ball (0 : Cn n) r, ‖f (z + w)‖ ^ 2 = ∫ w in ball z r, ‖f w‖ ^ 2 := by
    have hm := measurePreserving_add_left (volume : Measure (Cn n)) z
    have := hm.setIntegral_preimage_emb (MeasurableEquiv.addLeft z).measurableEmbedding
      (fun w ↦ ‖f w‖ ^ 2) (ball z r)
    rwa [preimage_add_ball, sub_self] at this
  rw [le_inv_mul_iff₀ hV, ← htr]
  have h2 := norm_integral_le_integral_norm (μ := volume.restrict (ball (0 : Cn n) r))
    (fun w ↦ f (z + w) ^ 2)
  rw [h, norm_smul, Real.norm_of_nonneg hV.le, norm_pow] at h2
  simpa only [norm_pow] using h2

/-! ## The pointwise norm -/

variable {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X]

/-- Local functions that are continuous on the trivializing sets and compatible with the
transition functions. -/
structure HermitianLineBundle.IsCompatible (E : HermitianLineBundle n X) (f : E.ι → X → ℂ) :
    Prop where
  /-- Continuity. -/
  continuousOn : ∀ i, ContinuousOn (f i) (E.U i)
  /-- The transformation rule. -/
  eq_mul : ∀ i j, ∀ x ∈ E.U i ∩ E.U j, f i x = E.g i j x * f j x

namespace HermitianLineBundle

variable (E : HermitianLineBundle n X)

/-- Differences of compatible families are compatible. -/
theorem IsCompatible.sub {E : HermitianLineBundle n X} {f g : E.ι → X → ℂ}
    (hf : E.IsCompatible f) (hg : E.IsCompatible g) : E.IsCompatible (f - g) :=
  ⟨fun i ↦ (hf.continuousOn i).sub (hg.continuousOn i), fun i j x hx ↦ by
    simp only [Pi.sub_apply, hf.eq_mul i j x hx, hg.eq_mul i j x hx, mul_sub]⟩

/-- The transition functions are unitary for the metric. -/
theorem norm_g_mul_exp {i j : E.ι} {x : X} (hx : x ∈ E.U i ∩ E.U j) :
    ‖E.g i j x‖ * Real.exp (-E.φ i x / 2) = Real.exp (-E.φ j x / 2) := by
  have h0 : 0 < ‖E.g i j x‖ := norm_pos_iff.2 (E.g_ne_zero hx)
  have h := E.φ_sub i j x hx
  rw [Real.log_pow] at h
  push_cast at h
  conv_lhs => rw [← Real.exp_log h0]
  rw [← Real.exp_add]
  congr 1
  linarith

/-- The norm of the value of a family that satisfies the transition rule, in any frame. -/
theorem norm_val_of_trans {f : E.ι → X → ℂ}
    (hf : ∀ i j, ∀ x ∈ E.U i ∩ E.U j, f i x = E.g i j x * f j x) {i : E.ι} {x : X}
    (hx : x ∈ E.U i) : ‖E.val f x‖ = ‖f i x‖ * Real.exp (-E.φ i x / 2) := by
  have hidx : x ∈ E.U (E.idx x) := (E.exists_mem_U x).choose_spec
  rw [val, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    hf i (E.idx x) x ⟨hx, hidx⟩, norm_mul, ← E.norm_g_mul_exp ⟨hx, hidx⟩]
  ring

/-- The square of the norm of the value of a family that satisfies the transition rule. -/
theorem norm_val_sq_of_trans {f : E.ι → X → ℂ}
    (hf : ∀ i j, ∀ x ∈ E.U i ∩ E.U j, f i x = E.g i j x * f j x) {i : E.ι} {x : X}
    (hx : x ∈ E.U i) : ‖E.val f x‖ ^ 2 = ‖f i x‖ ^ 2 * Real.exp (-E.φ i x) := by
  rw [E.norm_val_of_trans hf hx, mul_pow, sq (Real.exp _), ← Real.exp_add]
  congr 2
  ring

/-- The norm of the value of a compatible family can be computed in any frame. -/
theorem norm_val_eq {f : E.ι → X → ℂ} (hf : E.IsCompatible f) {i : E.ι} {x : X} (hx : x ∈ E.U i) :
    ‖E.val f x‖ = ‖f i x‖ * Real.exp (-E.φ i x / 2) :=
  E.norm_val_of_trans hf.eq_mul hx

/-- The square of the norm of the value of a compatible family, in any frame. -/
theorem norm_val_sq {f : E.ι → X → ℂ} (hf : E.IsCompatible f) {i : E.ι} {x : X} (hx : x ∈ E.U i) :
    ‖E.val f x‖ ^ 2 = ‖f i x‖ ^ 2 * Real.exp (-E.φ i x) :=
  E.norm_val_sq_of_trans hf.eq_mul hx

/-- The pointwise norm of a compatible family is continuous. -/
theorem continuous_norm_val {f : E.ι → X → ℂ} (hf : E.IsCompatible f) :
    Continuous fun x ↦ ‖E.val f x‖ := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨i, hi⟩ := E.exists_mem_U x
  have hU := (E.isOpen_U i).mem_nhds hi
  have hc : ContinuousAt (fun y ↦ ‖f i y‖ * Real.exp (-E.φ i y / 2)) x :=
    ((hf.continuousOn i).continuousAt hU).norm.mul (Real.continuous_exp.continuousAt.comp
      (((E.contMDiffOn_φ i).continuousOn.continuousAt hU).neg.div_const 2))
  refine hc.congr ?_
  filter_upwards [hU] with y hy
  exact (E.norm_val_eq hf hy).symm

/-- The weight of a frame is smooth in every chart. -/
theorem contDiffOn_weight [IsManifold 𝓘(ℝ, Cn n) ∞ X] (i : E.ι)
    {e : OpenPartialHomeomorph X (Cn n)} (he : e ∈ atlas (Cn n) X) :
    ContDiffOn ℝ ∞ (E.φ i ∘ e.symm) (e.target ∩ e.symm ⁻¹' E.U i) := by
  have h : ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
  exact ((E.contMDiffOn_φ i).comp (h.mono inter_subset_left) inter_subset_right).contDiffOn

/-- The value of a difference. -/
theorem val_sub (f g : E.ι → X → ℂ) (x : X) : E.val (f - g) x = E.val f x - E.val g x := by
  simp [val, sub_mul]

end HermitianLineBundle

/-! ## The charts of a good atlas -/

variable [MeasurableSpace X] [BorelSpace X] {V : Measure X}

namespace GoodAtlas

variable (𝒜 : GoodAtlas n X V)

omit [BorelSpace X] in
/-- Balls of radius at most `4ρ` lie in the target of the chart. -/
theorem closedBall_subset_target (j : Fin 𝒜.N) {t : ℝ} (ht : t ≤ 4 * 𝒜.ρ) :
    closedBall (𝒜.c j) t ⊆ (𝒜.e j).target :=
  (closedBall_subset_closedBall ht).trans (𝒜.closedBall_subset j)

/-- The volume on the image of a set of coordinates. -/
theorem restrict_volume_eq (j : Fin 𝒜.N) {B : Set (Cn n)} (hB : MeasurableSet B)
    (hBt : B ⊆ (𝒜.e j).target) :
    V.restrict ((𝒜.e j).symm '' B) =
      ((volume.restrict B).withDensity fun z ↦ ENNReal.ofReal (𝒜.w j z)).map (𝒜.e j).symm := by
  have hae : AEMeasurable (𝒜.e j).symm (volume.restrict B) :=
    ((𝒜.e j).continuousOn_symm.mono hBt).aemeasurable hB
  have hae' := hae.mono_ac (withDensity_absolutelyContinuous _ fun z ↦ ENNReal.ofReal (𝒜.w j z))
  have himg : (𝒜.e j).symm '' B = (𝒜.e j).source ∩ (𝒜.e j) ⁻¹' B :=
    (𝒜.e j).symm_image_eq_source_inter_preimage hBt
  have hBm : MeasurableSet ((𝒜.e j).symm '' B) :=
    hB.image_of_continuousOn_injOn ((𝒜.e j).continuousOn_symm.mono hBt)
      ((𝒜.e j).symm.injOn.mono hBt)
  ext s hs
  have hsub : s ∩ (𝒜.e j).symm '' B ⊆ (𝒜.e j).source := by
    rw [himg]
    exact inter_subset_right.trans inter_subset_left
  have himg2 : (𝒜.e j) '' (s ∩ (𝒜.e j).symm '' B) = (𝒜.e j).symm ⁻¹' s ∩ B := by
    ext z
    constructor
    · rintro ⟨x, ⟨hxs, ⟨y, hy, rfl⟩⟩, rfl⟩
      rw [(𝒜.e j).right_inv (hBt hy)]
      exact ⟨hxs, hy⟩
    · rintro ⟨hzs, hzB⟩
      exact ⟨(𝒜.e j).symm z, ⟨hzs, z, hzB, rfl⟩, (𝒜.e j).right_inv (hBt hzB)⟩
  rw [Measure.restrict_apply hs, Measure.map_apply_of_aemeasurable hae' hs, withDensity_apply',
    Measure.restrict_restrict₀ (hae.nullMeasurable hs), 𝒜.volume_eq j _ hsub (hs.inter hBm),
    himg2]

/-- The integral over a set of coordinates is bounded by the integral over `X`. -/
theorem setLIntegral_coord_le (j : Fin 𝒜.N) {B : Set (Cn n)} (hB : MeasurableSet B)
    (hBt : B ⊆ closedBall (𝒜.c j) (4 * 𝒜.ρ)) {F : X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in B, F ((𝒜.e j).symm z) ≤
      ENNReal.ofReal 𝒜.A * ∫⁻ x in (𝒜.e j).symm '' B, F x ∂V := by
  have hBt' := hBt.trans (𝒜.closedBall_subset j)
  have hae : AEMeasurable (𝒜.e j).symm (volume.restrict B) :=
    ((𝒜.e j).continuousOn_symm.mono hBt').aemeasurable hB
  have hwm : AEMeasurable (fun z ↦ ENNReal.ofReal (𝒜.w j z)) (volume.restrict B) :=
    (((𝒜.contDiffOn_w j).continuousOn.mono hBt').aemeasurable hB).ennreal_ofReal
  have hA : 0 < 𝒜.A := zero_lt_one.trans_le 𝒜.one_le_A
  have hFe : AEMeasurable (fun z ↦ F ((𝒜.e j).symm z)) (volume.restrict B) :=
    hF.comp_aemeasurable hae
  rw [𝒜.restrict_volume_eq j hB hBt', lintegral_map' hF.aemeasurable
    (hae.mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul₀ hwm hFe, ← lintegral_const_mul'' _ (hwm.mul hFe)]
  refine setLIntegral_mono_ae (aemeasurable_const.mul (hwm.mul hFe))
    (ae_of_all _ fun z hz ↦ ?_)
  rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul hA.le]
  refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ?_)
  have := mul_le_mul_of_nonneg_left (𝒜.w_mem j z (hBt hz)).1 hA.le
  rwa [mul_inv_cancel₀ hA.ne'] at this

/-- The integral over the image of a set of coordinates is bounded by the integral in the
coordinates. -/
theorem setLIntegral_image_le (j : Fin 𝒜.N) {B : Set (Cn n)} (hB : MeasurableSet B)
    (hBt : B ⊆ closedBall (𝒜.c j) (4 * 𝒜.ρ)) {F : X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in (𝒜.e j).symm '' B, F x ∂V ≤
      ENNReal.ofReal 𝒜.A * ∫⁻ z in B, F ((𝒜.e j).symm z) := by
  have hBt' := hBt.trans (𝒜.closedBall_subset j)
  have hae : AEMeasurable (𝒜.e j).symm (volume.restrict B) :=
    ((𝒜.e j).continuousOn_symm.mono hBt').aemeasurable hB
  have hwm : AEMeasurable (fun z ↦ ENNReal.ofReal (𝒜.w j z)) (volume.restrict B) :=
    (((𝒜.contDiffOn_w j).continuousOn.mono hBt').aemeasurable hB).ennreal_ofReal
  have hFe : AEMeasurable (fun z ↦ F ((𝒜.e j).symm z)) (volume.restrict B) :=
    hF.comp_aemeasurable hae
  rw [𝒜.restrict_volume_eq j hB hBt', lintegral_map' hF.aemeasurable
    (hae.mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul₀ hwm hFe, ← lintegral_const_mul'' _ hFe]
  refine setLIntegral_mono_ae (aemeasurable_const.mul hFe) (ae_of_all _ fun z hz ↦ ?_)
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (𝒜.w_mem j z (hBt hz)).2) _

end GoodAtlas

end FM
