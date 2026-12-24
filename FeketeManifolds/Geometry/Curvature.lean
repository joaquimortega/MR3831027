/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Atlas

import TauCeti.Analysis.Complex.LeviForm.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.MeasureTheory.Measure.Glue

/-!
# Curvature (Sections 2.1 and 6.1)

The Levi form and the complex Hessian under holomorphic changes of coordinates, positivity of the
curvature in all the charts, and the measure `(i∂∂̄φ)ⁿ`.

The Levi form is the diagonal of the sesquilinear form `TauCeti.leviForm`, and the complex Hessian
is its matrix. So under a holomorphic change of coordinates `F` and a change of frame, the
determinant of the complex Hessian is multiplied by `|det F'|²`, which is the real Jacobian of `F`.
Hence the densities of `(i∂∂̄φ)ⁿ` in the different charts and frames are compatible, and the
measure is obtained by gluing them on a disjointed finite cover. Formula (33) is proved by showing
`V = (1/d) ν`, where `d` is the quotient of the densities: in this way only the measurability of
the densities of `ν` is used.
-/

public section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate ComplexOrder

namespace FM

/-- The smoothness order `2` is at most the order `∞`. -/
private theorem two_le_smooth : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top

/-- The Levi form `levi` is the real part of the diagonal of `TauCeti.leviForm`. -/
private theorem levi_eq_re_leviForm {n : ℕ} (u : Cn n → ℝ) (z v : Cn n) :
    levi u z v = (TauCeti.leviForm u z v v).re := by
  simp [levi, hess]

/-- The Levi form under a holomorphic change of variables. -/
theorem levi_comp_holomorphic {n : ℕ} {u : Cn n → ℝ} {F : Cn n → Cn n} {z : Cn n}
    (hu : ContDiffAt ℝ 2 u (F z)) (hF : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ F w) (v : Cn n) :
    levi (u ∘ F) z v = levi u (F z) (fderiv ℂ F z v) := by
  rw [levi_eq_re_leviForm, levi_eq_re_leviForm, TauCeti.leviForm_comp_apply hu
    (TauCeti.analyticAt_iff_eventually_differentiableAt_of_finiteDimensional.2 hF).contDiffAt]

/-- The logarithm of the modulus of a holomorphic function is pluriharmonic. -/
theorem levi_log_norm_sq {n : ℕ} {g : Cn n → ℂ} {z : Cn n}
    (hg : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w) (h0 : g z ≠ 0) (v : Cn n) :
    levi (fun w ↦ Real.log (‖g w‖ ^ 2)) z v = 0 := by
  rw [levi_eq_re_leviForm, TauCeti.leviForm_log_norm_sq_eq_zero
    (TauCeti.analyticAt_iff_eventually_differentiableAt_of_finiteDimensional.2 hg).contDiffAt h0]
  simp

/-- The entries of the complex Hessian are the values of the Levi form on the coordinate
vectors. -/
private theorem complexHessian_eq_leviForm {n : ℕ} {u : Cn n → ℝ} {z : Cn n}
    (hu : ContDiffAt ℝ 2 u z) (j k : Fin n) : complexHessian u z j k =
      TauCeti.leviForm u z (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) := by
  have hs : ∀ v w, fderiv ℝ (fderiv ℝ u) z v w = fderiv ℝ (fderiv ℝ u) z w v :=
    (hu.isSymmSndFDerivAt (by simp)).eq
  apply Complex.ext
  · simp [complexHessian, hess, hs (EuclideanSpace.single j 1),
      hs (Complex.I • EuclideanSpace.single j 1)]
  · simp [complexHessian, hess, hs (EuclideanSpace.single j 1),
      hs (Complex.I • EuclideanSpace.single j 1)]

/-- A vector of `ℂⁿ` is the combination of the coordinate vectors with its coordinates as
coefficients. -/
private theorem sum_single_eq {n : ℕ} (v : Cn n) :
    ∑ j, v j • EuclideanSpace.single j (1 : ℂ) = v := by
  simpa using (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr v

/-- The Levi form on two linear combinations of coordinate vectors, expanded as a double sum. -/
private theorem leviForm_sum_sum {n : ℕ} {u : Cn n → ℝ} {z : Cn n} (a b : Fin n → ℂ) :
    TauCeti.leviForm u z (∑ k, a k • EuclideanSpace.single k 1)
        (∑ j, b j • EuclideanSpace.single j 1) =
      ∑ k, ∑ j, conj (a k) * b j *
        TauCeti.leviForm u z (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The complex Hessian is the matrix of the Levi form. -/
theorem levi_eq_dotProduct {n : ℕ} {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z)
    (v : Cn n) :
    (levi u z v : ℂ) = ∑ j, ∑ k, complexHessian u z j k * v j * conj (v k) := by
  have h1 : (levi u z v : ℂ) = TauCeti.leviForm u z v v := by
    rw [levi_eq_re_leviForm, TauCeti.leviForm_apply_self hu, Complex.ofReal_re]
  have h2 := leviForm_sum_sum (u := u) (z := z) v v
  rw [sum_single_eq] at h2
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [complexHessian_eq_leviForm hu]
  ring

/-- The determinant of the complex Hessian under a holomorphic change of variables. -/
theorem det_complexHessian_comp {n : ℕ} {u : Cn n → ℝ} {F : Cn n → Cn n} {z : Cn n}
    (hu : ContDiffAt ℝ 2 u (F z)) (hF : ContDiffAt ℂ 2 F z) :
    (complexHessian (u ∘ F) z).det =
      Complex.normSq (LinearMap.det (fderiv ℂ F z : Cn n →ₗ[ℂ] Cn n)) *
        (complexHessian u (F z)).det := by
  set b := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis with hb
  set M := LinearMap.toMatrix b b (fderiv ℂ F z : Cn n →ₗ[ℂ] Cn n) with hM
  have hcol : ∀ k, fderiv ℂ F z (EuclideanSpace.single k 1) =
      ∑ p, M p k • EuclideanSpace.single p (1 : ℂ) := fun k ↦ by
    conv_lhs => rw [← sum_single_eq (fderiv ℂ F z (EuclideanSpace.single k 1))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [hM, hb, LinearMap.toMatrix_apply]
  have huF : ContDiffAt ℝ 2 (u ∘ F) z := hu.comp z (hF.restrict_scalars ℝ)
  have key : complexHessian (u ∘ F) z =
      M.transpose * complexHessian u (F z) * M.map (starRingEnd ℂ) := by
    ext j k
    rw [complexHessian_eq_leviForm huF, TauCeti.leviForm_comp_apply hu hF, hcol, hcol,
      leviForm_sum_sum]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [complexHessian_eq_leviForm hu]
    ring
  have hstar : (M.map (starRingEnd ℂ)).det = conj M.det := ((starRingEnd ℂ).map_det M).symm
  rw [key, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hstar,
    Complex.normSq_eq_conj_mul_self, ← LinearMap.det_toMatrix b, ← hM]
  ring

/-- The real Jacobian of a holomorphic map is the square of the modulus of the complex one. -/
theorem det_fderiv_real_eq_normSq {n : ℕ} {F : Cn n → Cn n} {z : Cn n}
    (hF : DifferentiableAt ℂ F z) :
    (fderiv ℝ F z).det = Complex.normSq (LinearMap.det (fderiv ℂ F z : Cn n →ₗ[ℂ] Cn n)) := by
  rw [hF.fderiv_restrictScalars ℝ]
  exact LinearMap.det_restrictScalars_eq_normSq (fderiv ℂ F z : Cn n →ₗ[ℂ] Cn n)

section Charts

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  {e e' : OpenPartialHomeomorph X (Cn n)}

/-- Changes of charts are holomorphic. -/
theorem contDiffAt_transition (he : e ∈ atlas (Cn n) X) (he' : e' ∈ atlas (Cn n) X) {z : Cn n}
    (hz : z ∈ e.target) (hz' : e.symm z ∈ e'.source) : ContDiffAt ℂ ∞ (e' ∘ e.symm) z := by
  have h := (contDiffGroupoid ∞ 𝓘(ℂ, Cn n)).compatible he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have h1 : ContDiffOn ℂ ∞ (e' ∘ e.symm) (e.symm.trans e').source := by
    simpa [contDiffPregroupoid] using h.1
  exact h1.contDiffAt ((e.symm.trans e').open_source.mem_nhds ⟨hz, hz'⟩)

/-- The derivative of a change of charts is injective. -/
theorem injective_fderiv_transition (he : e ∈ atlas (Cn n) X) (he' : e' ∈ atlas (Cn n) X) {x : X}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    Function.Injective (fderiv ℂ (e' ∘ e.symm) (e x)) := by
  have h1 := (contDiffAt_transition he he' (e.map_source hx) (by rwa [e.left_inv hx])
    ).differentiableAt (by simp)
  have h2 := (contDiffAt_transition he' he (e'.map_source hx') (by rwa [e'.left_inv hx'])
    ).differentiableAt (by simp)
  have hval : (e' ∘ e.symm) (e x) = e' x := by simp [e.left_inv hx]
  have hid : (e ∘ e'.symm) ∘ (e' ∘ e.symm) =ᶠ[𝓝 (e x)] id := by
    have hc : ContinuousAt e.symm (e x) := e.continuousAt_symm (e.map_source hx)
    filter_upwards [e.open_target.mem_nhds (e.map_source hx),
      hc.preimage_mem_nhds (e'.open_source.mem_nhds (by rwa [e.left_inv hx]))] with w hw hw'
    simp only [Function.comp_apply, id_eq]
    rw [e'.left_inv hw', e.right_inv hw]
  have h3 := hid.fderiv_eq (𝕜 := ℂ)
  have h2' : DifferentiableAt ℂ (e ∘ e'.symm) ((e' ∘ e.symm) (e x)) := by rwa [hval]
  rw [fderiv_comp (e x) h2' h1, fderiv_id] at h3
  refine Function.LeftInverse.injective (g := fderiv ℂ (e ∘ e'.symm) ((e' ∘ e.symm) (e x)))
    fun v ↦ ?_
  exact DFunLike.congr_fun h3 v

/-- Holomorphic functions on an open set of `X` are smooth in charts. -/
theorem contDiffAt_comp_chart_symm {g : X → ℂ} {U : Set X} (hU : IsOpen U)
    (hg : MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) g U) (he : e ∈ atlas (Cn n) X) {z : Cn n}
    (hz : z ∈ e.target) (hzU : e.symm z ∈ U) : ContDiffAt ℂ 2 (g ∘ e.symm) z := by
  refine (TauCeti.analyticAt_iff_eventually_differentiableAt_of_finiteDimensional.2 ?_).contDiffAt
  have hc : ContinuousAt e.symm z := e.continuousAt_symm hz
  filter_upwards [e.open_target.mem_nhds hz, hc.preimage_mem_nhds (hU.mem_nhds hzU)] with w hw hwU
  exact mdifferentiableAt_iff_differentiableAt.1
    ((hg.mdifferentiableAt (hU.mem_nhds hwU)).comp w (mdifferentiableAt_atlas_symm he hw))

variable [IsManifold 𝓘(ℝ, Cn n) ∞ X]

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The weights are smooth in charts. -/
theorem contDiffAt_weight_chart (L : HermitianLineBundle n X) (he : e ∈ atlas (Cn n) X) {i : L.ι}
    {z : Cn n} (hz : z ∈ e.target) (hzU : e.symm z ∈ L.U i) :
    ContDiffAt ℝ ∞ (L.φ i ∘ e.symm) z := by
  have h1 : ContMDiffAt 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) ∞ e.symm z :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
      (e.open_target.mem_nhds hz)
  exact (((L.contMDiffOn_φ i).contMDiffAt ((L.isOpen_U i).mem_nhds hzU)).comp z h1).contDiffAt

/-- The Levi form in two charts and two frames. -/
private theorem leviForm_chart_change (L : HermitianLineBundle n X) (he : e ∈ atlas (Cn n) X)
    (he' : e' ∈ atlas (Cn n) X) {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) {i i' : L.ι}
    (hi : x ∈ L.U i) (hi' : x ∈ L.U i') :
    TauCeti.leviForm (L.φ i ∘ e.symm) (e x) =
      TauCeti.leviForm ((L.φ i' ∘ e'.symm) ∘ (e' ∘ e.symm)) (e x) := by
  have hxt := e.map_source hx
  have hsx : e.symm (e x) = x := e.left_inv hx
  have hg : ContDiffAt ℂ 2 (L.g i i' ∘ e.symm) (e x) :=
    contDiffAt_comp_chart_symm ((L.isOpen_U i).inter (L.isOpen_U i'))
      (L.mdifferentiableOn_g i i') he hxt (by rw [hsx]; exact ⟨hi, hi'⟩)
  have h0 : (L.g i i' ∘ e.symm) (e x) ≠ 0 := by
    simpa [hsx] using L.g_ne_zero ⟨hi, hi'⟩
  have hc : ContinuousAt e.symm (e x) := e.continuousAt_symm hxt
  have heq : L.φ i ∘ e.symm =ᶠ[𝓝 (e x)] (L.φ i' ∘ e'.symm) ∘ (e' ∘ e.symm) +
      fun w ↦ Real.log (‖(L.g i i' ∘ e.symm) w‖ ^ 2) := by
    filter_upwards [hc.preimage_mem_nhds (((L.isOpen_U i).inter
      ((L.isOpen_U i').inter e'.open_source)).mem_nhds
        (by rw [hsx]; exact ⟨hi, hi', hx'⟩))] with w hw
    simp only [Pi.add_apply, Function.comp_apply, e'.left_inv hw.2.2]
    have := L.φ_sub i i' (e.symm w) ⟨hw.1, hw.2.1⟩
    linarith
  have hw : ContDiffAt ℝ 2 ((L.φ i' ∘ e'.symm) ∘ (e' ∘ e.symm)) (e x) := by
    have h1 : ContDiffAt ℝ 2 (L.φ i' ∘ e'.symm) ((e' ∘ e.symm) (e x)) := by
      rw [Function.comp_apply, hsx]
      exact (contDiffAt_weight_chart L he' (e'.map_source hx') (by rwa [e'.left_inv hx'])).of_le
        two_le_smooth
    exact h1.comp _ (((contDiffAt_transition he he' hxt (by rwa [hsx])).restrict_scalars ℝ).of_le
      two_le_smooth)
  have hlog : ContDiffAt ℝ 2 (fun w ↦ Real.log (‖(L.g i i' ∘ e.symm) w‖ ^ 2)) (e x) :=
    ((hg.restrict_scalars ℝ).norm_sq ℝ).log (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))
  rw [TauCeti.leviForm_congr_of_eventuallyEq heq, TauCeti.leviForm_add hw hlog,
    TauCeti.leviForm_log_norm_sq_eq_zero hg h0, add_zero]

/-- The determinant of the complex Hessian in two charts and two frames. -/
theorem det_complexHessian_chart_change (L : HermitianLineBundle n X) (he : e ∈ atlas (Cn n) X)
    (he' : e' ∈ atlas (Cn n) X) {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) {i i' : L.ι}
    (hi : x ∈ L.U i) (hi' : x ∈ L.U i') :
    (complexHessian (L.φ i ∘ e.symm) (e x)).det =
      Complex.normSq (LinearMap.det (fderiv ℂ (e' ∘ e.symm) (e x) : Cn n →ₗ[ℂ] Cn n)) *
        (complexHessian (L.φ i' ∘ e'.symm) (e' x)).det := by
  have hsx : e.symm (e x) = x := e.left_inv hx
  have hval : (e' ∘ e.symm) (e x) = e' x := by simp [hsx]
  have h1 : ContDiffAt ℝ 2 (L.φ i' ∘ e'.symm) ((e' ∘ e.symm) (e x)) := by
    rw [hval]
    exact (contDiffAt_weight_chart L he' (e'.map_source hx') (by rwa [e'.left_inv hx'])).of_le
      two_le_smooth
  have hT : ContDiffAt ℂ 2 (e' ∘ e.symm) (e x) :=
    (contDiffAt_transition he he' (e.map_source hx) (by rwa [hsx])).of_le
      two_le_smooth
  have h0 : ContDiffAt ℝ 2 (L.φ i ∘ e.symm) (e x) :=
    (contDiffAt_weight_chart L he (e.map_source hx) (by rwa [hsx])).of_le
      two_le_smooth
  have h2 : ContDiffAt ℝ 2 ((L.φ i' ∘ e'.symm) ∘ (e' ∘ e.symm)) (e x) :=
    h1.comp _ (hT.restrict_scalars ℝ)
  have key : complexHessian (L.φ i ∘ e.symm) (e x) =
      complexHessian ((L.φ i' ∘ e'.symm) ∘ (e' ∘ e.symm)) (e x) := by
    ext j k
    rw [complexHessian_eq_leviForm h0, complexHessian_eq_leviForm h2,
      leviForm_chart_change L he he' hx hx' hi hi']
  rw [key, det_complexHessian_comp h1 hT, hval]

/-- The Levi form in two charts and two frames. -/
theorem levi_chart_change (L : HermitianLineBundle n X) (he : e ∈ atlas (Cn n) X)
    (he' : e' ∈ atlas (Cn n) X) {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) {i i' : L.ι}
    (hi : x ∈ L.U i) (hi' : x ∈ L.U i') (v : Cn n) :
    levi (L.φ i ∘ e.symm) (e x) v =
      levi (L.φ i' ∘ e'.symm) (e' x) (fderiv ℂ (e' ∘ e.symm) (e x) v) := by
  have hsx : e.symm (e x) = x := e.left_inv hx
  have hval : (e' ∘ e.symm) (e x) = e' x := by simp [hsx]
  have h1 : ContDiffAt ℝ 2 (L.φ i' ∘ e'.symm) ((e' ∘ e.symm) (e x)) := by
    rw [hval]
    exact (contDiffAt_weight_chart L he' (e'.map_source hx') (by rwa [e'.left_inv hx'])).of_le
      two_le_smooth
  have hT : ContDiffAt ℂ 2 (e' ∘ e.symm) (e x) :=
    (contDiffAt_transition he he' (e.map_source hx) (by rwa [hsx])).of_le
      two_le_smooth
  rw [levi_eq_re_leviForm, leviForm_chart_change L he he' hx hx' hi hi',
    TauCeti.leviForm_comp_apply h1 hT, ← levi_eq_re_leviForm, hval]

end Charts

/-- Measures that are given on the open sets of a cover of a compact space, and agree on the
overlaps, glue to a unique measure. -/
theorem existsUnique_measure_of_isOpen_cover {X J : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {W : J → Set X} (hW : ∀ j, IsOpen (W j))
    (hcov : ∀ x, ∃ j, x ∈ W j) {μ : J → Measure X}
    (h : ∀ j k s, MeasurableSet s → s ⊆ W j → s ⊆ W k → μ j s = μ k s) :
    ∃! ν : Measure X, ∀ j s, MeasurableSet s → s ⊆ W j → ν s = μ j s := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hW
    fun x _ ↦ mem_iUnion.2 (hcov x)
  have hglue := TauCeti.existsUnique_restrict_eq (μ := μ) (fun j ↦ (hW j).measurableSet)
    t.countable_toSet (univ_subset_iff.1 ht) fun i _ j ↦ Measure.ext fun s hs ↦ by
      rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
      exact h i j _ (hs.inter ((hW i).inter (hW j)).measurableSet)
        (inter_subset_right.trans inter_subset_left) (inter_subset_right.trans inter_subset_right)
  refine (existsUnique_congr fun {ν} ↦ ?_).1 hglue
  refine ⟨fun H j s _ hsj ↦ ?_, fun H j ↦ Measure.ext fun s hs ↦ ?_⟩
  · rw [← Measure.restrict_eq_self ν hsj, H j, Measure.restrict_eq_self _ hsj]
  · rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
    exact H j _ (hs.inter (hW j).measurableSet) inter_subset_right

section Densities

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {e e' : OpenPartialHomeomorph X (Cn n)}

/-- Change of variables between two charts of the atlas. -/
theorem lintegral_image_chart_change (he : e ∈ atlas (Cn n) X) (he' : e' ∈ atlas (Cn n) X)
    {s : Set X} (hs : MeasurableSet s) (h : s ⊆ e.source) (h' : s ⊆ e'.source)
    (f : Cn n → ℝ≥0∞) :
    ∫⁻ z in e' '' s, f z = ∫⁻ z in e '' s, ENNReal.ofReal (Complex.normSq
      (LinearMap.det (fderiv ℂ (e' ∘ e.symm) z : Cn n →ₗ[ℂ] Cn n))) * f (e' (e.symm z)) := by
  have hm : MeasurableSet (e '' s) :=
    hs.image_of_continuousOn_injOn (e.continuousOn.mono h) (e.injOn.mono h)
  have hd : ∀ z ∈ e '' s, DifferentiableAt ℂ (e' ∘ e.symm) z := by
    rintro _ ⟨x, hx, rfl⟩
    exact (contDiffAt_transition he he' (e.map_source (h hx))
      (by rw [e.left_inv (h hx)]; exact h' hx)).differentiableAt (by simp)
  have himg : (e' ∘ e.symm) '' (e '' s) = e' '' s := by
    rw [image_image]
    exact image_congr fun x hx ↦ by simp [e.left_inv (h hx)]
  have hinj : InjOn (e' ∘ e.symm) (e '' s) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    simp only [Function.comp_apply, e.left_inv (h hx), e.left_inv (h hy)] at hxy
    rw [e'.injOn (h' hx) (h' hy) hxy]
  rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
    (fun z hz ↦ ((hd z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hm fun z hz ↦ ?_
  simp only [det_fderiv_real_eq_normSq (hd z hz), abs_of_nonneg (Complex.normSq_nonneg _),
    Function.comp_apply]

/-- The measure with density `f` in the chart `e`. -/
private noncomputable def chartMeasure (e : OpenPartialHomeomorph X (Cn n)) (f : Cn n → ℝ≥0∞) :
    Measure X :=
  ((volume.restrict e.target).withDensity f).map e.symm

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [ChartedSpace (Cn n) X] in
/-- The inverse of a chart is almost everywhere measurable for a measure with a density on the
target of the chart. -/
private theorem aemeasurable_chart_symm (f : Cn n → ℝ≥0∞) :
    AEMeasurable e.symm ((volume.restrict e.target).withDensity f) :=
  (e.continuousOn_symm.aemeasurable e.open_target.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [ChartedSpace (Cn n) X] in
/-- The chart measure of a set contained in the source of the chart is the integral of the
density over its image. -/
private theorem chartMeasure_apply (f : Cn n → ℝ≥0∞) {s : Set X} (hs : MeasurableSet s)
    (h : s ⊆ e.source) : chartMeasure e f s = ∫⁻ z in e '' s, f z := by
  rw [chartMeasure, Measure.map_apply_of_aemeasurable (aemeasurable_chart_symm f) hs,
    withDensity_apply', Measure.restrict_restrict' e.open_target.measurableSet, inter_comm,
    ← e.image_eq_target_inter_inv_preimage h]

end Densities

section Gram

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]

/-- The Gram determinant of the coordinate vectors is positive. -/
theorem det_gram_pos (a : X) {z : Cn n} (hz : z ∈ (chartAt (Cn n) a).target) :
    0 < (gram n a z).det := by
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) (chartAt (Cn n) a).symm z) :=
    (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, Cn n)) (chart_mem_atlas (Cn n) a)).symm
      |>.mfderiv_injective hz
  have hli : LinearIndependent ℝ (realVec n) := by
    refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
    have hj : ∀ j, (g (.inl j) : ℂ) + g (.inr j) * Complex.I = 0 := fun j ↦ by
      have h := congrArg (fun v : Cn n ↦ v j) hg
      simpa [realVec, Fintype.sum_sum_type, Pi.single_apply, Finset.sum_apply,
        WithLp.ofLp_sum, Complex.real_smul] using h
    rintro (j | j)
    · simpa using congrArg Complex.re (hj j)
    · simpa using congrArg Complex.im (hj j)
  exact (Matrix.posDef_gram_of_linearIndependent (𝕜 := ℝ)
    (hli.map' (mfderiv 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) (chartAt (Cn n) a).symm z).toLinearMap
      (LinearMap.ker_eq_bot.2 hinj))).det_pos

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]

/-- The Gram matrix of the coordinate vectors is continuous. -/
theorem continuousOn_det_gram (a : X) :
    ContinuousOn (fun z ↦ (gram n a z).det) (chartAt (Cn n) a).target := by
  have : IsContinuousRiemannianBundle (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x) := by
    obtain ⟨g, hg, h⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB := 𝓘(ℝ, Cn n)) (n := ∞)
      (F := Cn n) (E := fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)
    exact ⟨g, hg.continuous, h⟩
  set e := chartAt (Cn n) a
  have hsm : ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) ∞ e.symm e.target :=
    contMDiffOn_chart_symm
  have hT := hsm.continuousOn_tangentMapWithin (by simp) e.open_target.uniqueMDiffOn
  have hsec : ∀ v : Cn n, ContinuousOn (fun z ↦ (⟨e.symm z,
      mfderiv 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) e.symm z v⟩ : TangentBundle 𝓘(ℝ, Cn n) X)) e.target := by
    intro v
    have h1 : Continuous fun z : Cn n ↦ (⟨z, v⟩ : TangentBundle 𝓘(ℝ, Cn n) (Cn n)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Cn n)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    refine (hT.comp h1.continuousOn fun z hz ↦ hz).congr fun z hz ↦ ?_
    simp only [Function.comp_apply, tangentMapWithin, mfderivWithin_of_isOpen e.open_target hz]
  have hent : ∀ j k, ContinuousOn (fun z ↦ gram n a z j k) e.target := fun j k z hz ↦
    (hsec (realVec n j) z hz).inner_bundle (hsec (realVec n k) z hz)
  exact (continuous_id.matrix_det).comp_continuousOn
    (continuousOn_pi.2 fun j ↦ continuousOn_pi.2 fun k ↦ hent j k)

variable [IsManifold 𝓘(ℂ, Cn n) ∞ X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} {e : OpenPartialHomeomorph X (Cn n)}

/-- A continuous density of the volume in any chart of the atlas is the one of the metric. -/
theorem IsVolume.density_eq (hV : IsVolume n V) (he : e ∈ atlas (Cn n) X) {w : Cn n → ℝ}
    (hw : ContinuousOn w e.target) {x : X} (hx : x ∈ e.source) (hw0 : 0 ≤ w (e x))
    (hwV : ∀ s ⊆ e.source, MeasurableSet s → V s = ∫⁻ z in e '' s, ENNReal.ofReal (w z)) :
    w (e x) = Complex.normSq (LinearMap.det
        (fderiv ℂ (chartAt (Cn n) x ∘ e.symm) (e x) : Cn n →ₗ[ℂ] Cn n)) *
      √(gram n x (chartAt (Cn n) x x)).det := by
  set b := chartAt (Cn n) x with hb
  set O := e.target ∩ e.symm ⁻¹' b.source
  have hOo : IsOpen O := e.isOpen_inter_preimage_symm b.open_source
  have hxO : e x ∈ O := ⟨e.map_source hx, by
    rw [mem_preimage, e.left_inv hx]; exact mem_chart_source (Cn n) x⟩
  set g : Cn n → ℝ := fun z ↦ Complex.normSq (LinearMap.det
      (fderiv ℂ (b ∘ e.symm) z : Cn n →ₗ[ℂ] Cn n)) * √(gram n x (b (e.symm z))).det with hg
  have hT : ∀ z ∈ O, ContDiffAt ℂ ∞ (b ∘ e.symm) z := fun z hz ↦
    contDiffAt_transition he (chart_mem_atlas (Cn n) x) hz.1 hz.2
  have hgc : ContinuousOn g O := by
    have h1 : ContinuousOn (fun z ↦ (fderiv ℝ (b ∘ e.symm) z).det) O := fun z hz ↦
      (ContinuousLinearMap.continuous_det.continuousAt.comp
        (((hT z hz).restrict_scalars ℝ).fderiv_right (m := 0)
          (by exact_mod_cast le_top (a := (1 : ℕ∞)))).continuousAt).continuousWithinAt
    have h2 : ContinuousOn (fun z ↦ √(gram n x (b (e.symm z))).det) O :=
      ((continuousOn_det_gram x).comp ((b.continuousOn.comp
        (e.continuousOn_symm.mono inter_subset_left) fun z hz ↦ hz.2))
          fun z hz ↦ b.map_source hz.2).sqrt
    refine (h1.mul h2).congr fun z hz ↦ ?_
    simp only [hg, Pi.mul_apply, det_fderiv_real_eq_normSq ((hT z hz).differentiableAt (by simp))]
  have hwc : ContinuousOn w O := hw.mono inter_subset_left
  have hae : (fun z ↦ ENNReal.ofReal (w z)) =ᵐ[volume.restrict O]
      fun z ↦ ENNReal.ofReal (g z) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
      ((hwc.aemeasurable hOo.measurableSet).ennreal_ofReal)
      ((hgc.aemeasurable hOo.measurableSet).ennreal_ofReal) fun A hA _ ↦ ?_
    rw [Measure.restrict_restrict hA]
    have hAO : A ∩ O ⊆ e.target := inter_subset_right.trans inter_subset_left
    have hAm : MeasurableSet (A ∩ O) := hA.inter hOo.measurableSet
    set s := e.symm '' (A ∩ O) with hs
    have hse : s ⊆ e.source := by
      rintro _ ⟨z, hz, rfl⟩; exact e.map_target (hAO hz)
    have hsb : s ⊆ b.source := by
      rintro _ ⟨z, hz, rfl⟩; exact hz.2.2
    have hsm : MeasurableSet s :=
      hAm.image_of_continuousOn_injOn (e.continuousOn_symm.mono hAO) (e.symm.injOn.mono hAO)
    have hes : e '' s = A ∩ O := by
      rw [hs, image_image]
      exact (image_congr fun z hz ↦ e.right_inv (hAO hz)).trans (image_id' _)
    have h1 := hwV s hse hsm
    rw [hV x s hsm hsb, ← hb, lintegral_image_chart_change he (chart_mem_atlas (Cn n) x) hsm hse
      hsb, hes] at h1
    rw [← h1]
    refine setLIntegral_congr_fun hAm fun z _ ↦ ?_
    simp only [hg, ← hb]
    rw [ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
  have h := Measure.eqOn_open_of_ae_eq hae hOo
    (ENNReal.continuous_ofReal.comp_continuousOn hwc)
    (ENNReal.continuous_ofReal.comp_continuousOn hgc) hxO
  have h' := (ENNReal.ofReal_eq_ofReal_iff hw0
    (mul_nonneg (Complex.normSq_nonneg _) (Real.sqrt_nonneg _))).1 h
  rwa [e.left_inv hx] at h'

end Gram

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

omit [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] in
/-- The curvature is positive in all the charts of the atlas and all the frames. -/
theorem HermitianLineBundle.IsPositiveAt.levi_pos {L : HermitianLineBundle n X} {x : X}
    (h : L.IsPositiveAt x) {e : OpenPartialHomeomorph X (Cn n)} (he : e ∈ atlas (Cn n) X)
    (hx : x ∈ e.source) {i : L.ι} (hi : x ∈ L.U i) {v : Cn n} (hv : v ≠ 0) :
    0 < levi (L.φ i ∘ e.symm) (e x) v := by
  have hx' := mem_chart_source (Cn n) x
  rw [levi_chart_change L he (chart_mem_atlas (Cn n) x) hx hx' hi hi]
  refine h i hi _ fun h0 ↦ hv ?_
  exact injective_fderiv_transition he (chart_mem_atlas (Cn n) x) hx hx'
    (h0.trans (map_zero _).symm)

omit [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] in
/-- A semipositive metric has a nonnegative Levi form in all the charts. -/
theorem HermitianLineBundle.IsSemipositive.levi_nonneg {L : HermitianLineBundle n X}
    (h : L.IsSemipositive) {e : OpenPartialHomeomorph X (Cn n)} (he : e ∈ atlas (Cn n) X) {x : X}
    (hx : x ∈ e.source) {i : L.ι} (hi : x ∈ L.U i) (v : Cn n) :
    0 ≤ levi (L.φ i ∘ e.symm) (e x) v := by
  rw [levi_chart_change L he (chart_mem_atlas (Cn n) x) hx (mem_chart_source (Cn n) x) hi hi]
  exact h i x hi _

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The density of `(i∂∂̄φ)ⁿ` in the chart at `a` and the frame of index `i`. -/
private noncomputable def curvatureDensity (L : HermitianLineBundle n X) (a : X) (i : L.ι)
    (z : Cn n) : ℝ :=
  2 ^ n * n.factorial * (complexHessian (L.φ i ∘ (chartAt (Cn n) a).symm) z).det.re

omit [CompactSpace X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] in
/-- The transformation rule of the curvature density under a change of chart: it is multiplied
by the squared modulus of the complex Jacobian determinant. -/
private theorem curvatureDensity_change (L : HermitianLineBundle n X) {a b x : X} {i j : L.ι}
    (ha : x ∈ (chartAt (Cn n) a).source) (hb : x ∈ (chartAt (Cn n) b).source) (hi : x ∈ L.U i)
    (hj : x ∈ L.U j) : curvatureDensity L a i (chartAt (Cn n) a x) =
      Complex.normSq (LinearMap.det (fderiv ℂ (chartAt (Cn n) b ∘ (chartAt (Cn n) a).symm)
        (chartAt (Cn n) a x) : Cn n →ₗ[ℂ] Cn n)) * curvatureDensity L b j (chartAt (Cn n) b x) := by
  unfold curvatureDensity
  rw [det_complexHessian_chart_change L (chart_mem_atlas (Cn n) a) (chart_mem_atlas (Cn n) b) ha
    hb hi hj, Complex.re_ofReal_mul]
  ring

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The measure `(i∂∂̄φ)ⁿ` exists and is unique. (If the metric is not semipositive, the definition
takes the positive part of the density.) -/
theorem HermitianLineBundle.existsUnique_isCurvatureMeasure (L : HermitianLineBundle n X) :
    ∃! ν : Measure X, L.IsCurvatureMeasure ν := by
  set μ : X × L.ι → Measure X := fun p ↦ chartMeasure (chartAt (Cn n) p.1)
    fun z ↦ ENNReal.ofReal (curvatureDensity L p.1 p.2 z)
  set W : X × L.ι → Set X := fun p ↦ (chartAt (Cn n) p.1).source ∩ L.U p.2
  have hμs : ∀ (p : X × L.ι) (s : Set X), MeasurableSet s → s ⊆ W p → μ p s =
      ∫⁻ z in chartAt (Cn n) p.1 '' s, ENNReal.ofReal (curvatureDensity L p.1 p.2 z) :=
    fun p s hs h ↦ chartMeasure_apply _ hs (h.trans inter_subset_left)
  have hglue : ∃! ν : Measure X, ∀ p s, MeasurableSet s → s ⊆ W p → ν s = μ p s := by
    refine existsUnique_measure_of_isOpen_cover (W := W) (μ := μ)
      (fun p ↦ (chartAt (Cn n) p.1).open_source.inter (L.isOpen_U p.2)) (fun x ↦ ?_)
      fun p q s hs hp hq ↦ ?_
    · obtain ⟨i, hi⟩ := L.exists_mem_U x
      exact ⟨(x, i), mem_chart_source (Cn n) x, hi⟩
    · have h1 : s ⊆ (chartAt (Cn n) p.1).source := hp.trans inter_subset_left
      have h2 : s ⊆ (chartAt (Cn n) q.1).source := hq.trans inter_subset_left
      rw [hμs p s hs hp, hμs q s hs hq, lintegral_image_chart_change (chart_mem_atlas (Cn n) p.1)
        (chart_mem_atlas (Cn n) q.1) hs h1 h2]
      refine setLIntegral_congr_fun
        (hs.image_of_continuousOn_injOn ((chartAt (Cn n) p.1).continuousOn.mono h1)
          ((chartAt (Cn n) p.1).injOn.mono h1)) ?_
      rintro _ ⟨x, hx, rfl⟩
      simp only [(chartAt (Cn n) p.1).left_inv (h1 hx)]
      rw [curvatureDensity_change L (h1 hx) (h2 hx) (hp hx).2 (hq hx).2,
        ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
  have hiff : ∀ ν : Measure X, L.IsCurvatureMeasure ν ↔
      ∀ p s, MeasurableSet s → s ⊆ W p → ν s = μ p s := fun ν ↦
    ⟨fun h p s hs hsW ↦ (h p.1 p.2 s hs hsW).trans (hμs p s hs hsW).symm,
      fun h a i s hs hsW ↦ (h (a, i) s hs hsW).trans (hμs (a, i) s hs hsW)⟩
  simpa only [hiff] using hglue

omit [CompactSpace X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] in
/-- The density of the curvature of a positive metric is positive. -/
private theorem curvatureDensity_pos {L : HermitianLineBundle n X} (hL : L.IsPositive) {a x : X}
    {i : L.ι} (ha : x ∈ (chartAt (Cn n) a).source) (hi : x ∈ L.U i) :
    0 < curvatureDensity L a i (chartAt (Cn n) a x) := by
  set z := chartAt (Cn n) a x with hz
  have hzt : z ∈ (chartAt (Cn n) a).target := (chartAt (Cn n) a).map_source ha
  have hu : ContDiffAt ℝ 2 (L.φ i ∘ (chartAt (Cn n) a).symm) z :=
    (contDiffAt_weight_chart L (chart_mem_atlas (Cn n) a) hzt
      (by rwa [hz, (chartAt (Cn n) a).left_inv ha])).of_le two_le_smooth
  set H := complexHessian (L.φ i ∘ (chartAt (Cn n) a).symm) z with hH
  have hherm : H.IsHermitian := by
    refine Matrix.IsHermitian.ext fun j k ↦ ?_
    rw [hH, complexHessian_eq_leviForm hu, complexHessian_eq_leviForm hu]
    exact (TauCeti.isSymm_leviForm hu).eq _ _
  have hpos : H.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun {v} hv ↦ ?_
    set u : Cn n := WithLp.toLp 2 (star v) with hu'
    have hu0 : u ≠ 0 := fun h0 ↦ hv (star_eq_zero.1 (by simpa [hu'] using congrArg WithLp.ofLp h0))
    have h1 := (hL x).levi_pos (chart_mem_atlas (Cn n) a) ha hi hu0
    have h2 := levi_eq_dotProduct hu u
    have h3 : star v ⬝ᵥ H.mulVec v = (levi (L.φ i ∘ (chartAt (Cn n) a).symm) z u : ℂ) := by
      rw [h2]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, hu', hH]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pi.star_apply, RCLike.star_def, Complex.conj_conj]
      ring
    rw [h3]
    exact_mod_cast h1
  have hdet := (Complex.lt_def.1 hpos.det_pos).1
  exact mul_pos (by positivity) (by simpa [hH] using hdet)

omit [CompactSpace X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- The curvature density in a chart is measurable. -/
private theorem measurable_curvatureDensity (L : HermitianLineBundle n X) (a : X) (i : L.ι) :
    Measurable (curvatureDensity L a i) := by
  set u := L.φ i ∘ (chartAt (Cn n) a).symm
  have hent : ∀ v w : Cn n, Measurable fun z ↦ fderiv ℝ (fderiv ℝ u) z v w := fun v w ↦
    (ContinuousLinearMap.apply ℝ ℝ w).measurable.comp
      (measurable_fderiv_apply_const ℝ (fderiv ℝ u) v)
  have hM : Measurable fun z ↦ complexHessian u z := by
    refine measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun k ↦ ?_
    simp only [complexHessian, Matrix.of_apply, hess]
    exact ((Complex.measurable_ofReal.comp ((hent _ _).add (hent _ _))).add
      (measurable_const.mul (Complex.measurable_ofReal.comp
        ((hent _ _).sub (hent _ _))))).div_const _
  exact measurable_const.mul (Complex.measurable_re.comp
    (continuous_id.matrix_det.measurable.comp hM))

omit [CompactSpace X] [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The quotient of the densities of the curvature and of the volume is continuous. -/
private theorem continuousAt_curvatureDensity_div (L : HermitianLineBundle n X) {a : X} {i : L.ι}
    (ha : a ∈ (chartAt (Cn n) a).source) (hi : a ∈ L.U i) :
    ContinuousAt (fun x ↦ curvatureDensity L a i (chartAt (Cn n) a x) /
      √(gram n a (chartAt (Cn n) a x)).det) a := by
  set e := chartAt (Cn n) a
  have hz : e a ∈ e.target := e.map_source ha
  have hsm : ContDiffAt ℝ ∞ (L.φ i ∘ e.symm) (e a) :=
    contDiffAt_weight_chart L (chart_mem_atlas (Cn n) a) hz (by rwa [e.left_inv ha])
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ (L.φ i ∘ e.symm))) (e a) :=
    ((hsm.fderiv_right (m := 2) (WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 1)
      (by norm_num)).continuousAt
  have hH : ContinuousAt (fun z ↦ curvatureDensity L a i z) (e a) := by
    have hent : ∀ v w : Cn n, ContinuousAt
        (fun z ↦ fderiv ℝ (fderiv ℝ (L.φ i ∘ e.symm)) z v w) (e a) := fun v w ↦
      (h2.clm_apply continuousAt_const).clm_apply continuousAt_const
    have hM : ContinuousAt (fun z ↦ complexHessian (L.φ i ∘ e.symm) z) (e a) := by
      refine continuousAt_pi.2 fun j ↦ continuousAt_pi.2 fun k ↦ ?_
      simp only [complexHessian, Matrix.of_apply, hess]
      exact ((Complex.continuous_ofReal.continuousAt.comp ((hent _ _).add (hent _ _))).add
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
          ((hent _ _).sub (hent _ _))))).div_const _
    exact continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      (continuous_id.matrix_det.continuousAt.comp hM))
  have hG : ContinuousAt (fun z ↦ √(gram n a z).det) (e a) :=
    ((continuousOn_det_gram a).continuousAt (e.open_target.mem_nhds hz)).sqrt
  exact (hH.div hG (Real.sqrt_pos.2 (det_gram_pos a hz)).ne').comp (e.continuousAt ha)

omit [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- Formula (33): the density of `(i∂∂̄φ)ⁿ` with respect to the volume. It is enough to know it at
each point in one chart; `D x` is `1 / (λ₁(x) ⋯ λₙ(x))`. -/
theorem HermitianLineBundle.IsCurvatureMeasure.eq_withDensity {L : HermitianLineBundle n X}
    (hL : L.IsPositive) (hV : IsVolume n V) {ν : Measure X} (hν : L.IsCurvatureMeasure ν)
    {D : X → ℝ} (hD : ∀ x, ∃ i, x ∈ L.U i ∧ D x * (complexHessian (L.φ i ∘ (chartAt (Cn n) x).symm)
      (chartAt (Cn n) x x)).det.re = √(gram n x (chartAt (Cn n) x x)).det) :
    ν = V.withDensity fun x ↦ ENNReal.ofReal (1 / (Real.pi ^ n * D x) / criticalDensity n) := by
  set d : X → ℝ := fun x ↦ 1 / (Real.pi ^ n * D x) / criticalDensity n with hd
  have hat : ∀ x : X, x ∈ (chartAt (Cn n) x).source := fun x ↦ mem_chart_source (Cn n) x
  -- the value of `d` in any chart
  have hval : ∀ (a x : X) (i : L.ι), x ∈ (chartAt (Cn n) a).source → x ∈ L.U i →
      d x = curvatureDensity L a i (chartAt (Cn n) a x) /
        √(gram n a (chartAt (Cn n) a x)).det := by
    intro a x i ha hi
    obtain ⟨j, hj, hDj⟩ := hD x
    have h1 := hV.density_eq (w := fun z ↦ √(gram n a z).det) (chart_mem_atlas (Cn n) a)
      (continuousOn_det_gram a).sqrt ha (Real.sqrt_nonneg _)
      (fun s hs hsm ↦ hV a s hsm hs)
    have h2 := curvatureDensity_change L ha (hat x) hi hj
    have hpos := curvatureDensity_pos hL (hat x) hj
    have hg := Real.sqrt_pos.2 (det_gram_pos x ((chartAt (Cn n) x).map_source (hat x)))
    have hG := Real.sqrt_pos.2 (det_gram_pos a ((chartAt (Cn n) a).map_source ha))
    have hJ : 0 < Complex.normSq (LinearMap.det (fderiv ℂ
        (chartAt (Cn n) x ∘ (chartAt (Cn n) a).symm) (chartAt (Cn n) a x) : Cn n →ₗ[ℂ] Cn n)) := by
      refine (Complex.normSq_nonneg _).lt_of_ne fun h0 ↦ ?_
      rw [h1, ← h0, zero_mul] at hG
      exact lt_irrefl _ hG
    have hDx : D x = 2 ^ n * n.factorial * √(gram n x (chartAt (Cn n) x x)).det /
        curvatureDensity L x j (chartAt (Cn n) x x) := by
      rw [eq_div_iff hpos.ne', curvatureDensity, ← hDj]
      ring
    have hpi : Real.pi ^ n ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
    rw [h2, h1, hd]
    simp only [criticalDensity, hDx, mul_pow]
    have := hpos.ne'
    have := hg.ne'
    have := hJ.ne'
    field_simp
  have hdpos : ∀ x, 0 < d x := fun x ↦ by
    obtain ⟨i, hi⟩ := L.exists_mem_U x
    rw [hval x x i (hat x) hi]
    exact div_pos (curvatureDensity_pos hL (hat x) hi)
      (Real.sqrt_pos.2 (det_gram_pos x ((chartAt (Cn n) x).map_source (hat x))))
  have hdc : Continuous d := by
    refine continuous_iff_continuousAt.2 fun a ↦ ?_
    obtain ⟨i, hi⟩ := L.exists_mem_U a
    refine (continuousAt_curvatureDensity_div L (mem_chart_source (Cn n) a) hi).congr ?_
    filter_upwards [(((chartAt (Cn n) a).open_source.inter (L.isOpen_U i)).mem_nhds
      ⟨hat a, hi⟩ : (chartAt (Cn n) a).source ∩ L.U i ∈ 𝓝 a)] with x hx
    exact (hval a x i hx.1 hx.2).symm
  set g : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (d x) with hg
  have hgm : Measurable g := hdc.measurable.ennreal_ofReal
  have hV' : V = ν.withDensity g⁻¹ := by
    have hW : ∀ p : X × L.ι, IsOpen ((chartAt (Cn n) p.1).source ∩ L.U p.2) := fun p ↦
      (chartAt (Cn n) p.1).open_source.inter (L.isOpen_U p.2)
    refine (existsUnique_measure_of_isOpen_cover (μ := fun _ ↦ V) hW (fun x ↦ ?_)
      (fun _ _ _ _ _ _ ↦ rfl)).unique (fun _ _ _ _ ↦ rfl) fun (p : X × L.ι) s hs hsW ↦ ?_
    · obtain ⟨i, hi⟩ := L.exists_mem_U x
      exact ⟨(x, i), hat x, hi⟩
    obtain ⟨a, i⟩ := p
    set e := chartAt (Cn n) a with he
    set f : Cn n → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (curvatureDensity L a i z) with hf
    have hse : s ⊆ e.source := hsW.trans inter_subset_left
    have hres : ν.restrict s = (chartMeasure e f).restrict s := by
      refine Measure.ext fun t ht ↦ ?_
      have hts : t ∩ s ⊆ e.source := inter_subset_right.trans hse
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        chartMeasure_apply f (ht.inter hs) hts]
      exact hν a i _ (ht.inter hs) (inter_subset_right.trans hsW)
    have hfm : Measurable f := (measurable_curvatureDensity L a i).ennreal_ofReal
    rw [withDensity_apply _ hs, hres, ← lintegral_indicator hs, chartMeasure,
      lintegral_map' (hgm.inv.indicator hs).aemeasurable (aemeasurable_chart_symm f),
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hfm.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hV a s hs hse, ← he]
    have hm : MeasurableSet (e '' s) :=
      hs.image_of_continuousOn_injOn (e.continuousOn.mono hse) (e.injOn.mono hse)
    have het : e '' s ⊆ e.target := by
      rintro _ ⟨x, hx, rfl⟩
      exact e.map_source (hse hx)
    conv_rhs => rw [← inter_eq_left.2 het, ← setLIntegral_indicator hm]
    refine (setLIntegral_congr_fun e.open_target.measurableSet fun z hz ↦ ?_).symm
    by_cases hzs : e.symm z ∈ s
    · have hzes : z ∈ e '' s := ⟨e.symm z, hzs, e.right_inv hz⟩
      have hzW := hsW hzs
      have h1 := hval a _ i hzW.1 hzW.2
      rw [← he, e.right_inv hz] at h1
      have h2 := curvatureDensity_pos hL (a := a) hzW.1 hzW.2
      rw [← he, e.right_inv hz] at h2
      have hG := Real.sqrt_pos.2 (det_gram_pos a hz)
      simp only [Pi.mul_apply, Pi.inv_apply, indicator_of_mem hzes, indicator_of_mem hzs, hf, hg,
        h1]
      rw [← ENNReal.ofReal_inv_of_pos (div_pos h2 hG), inv_div,
        ← ENNReal.ofReal_mul h2.le, mul_div_cancel₀ _ h2.ne']
    · have hzes : z ∉ e '' s := by
        rintro ⟨x, hx, rfl⟩
        exact hzs (by rwa [e.left_inv (hse hx)])
      simp only [Pi.mul_apply, indicator_of_notMem hzes, indicator_of_notMem hzs, mul_zero]
  have hmul : g⁻¹ * g = 1 := funext fun x ↦
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (hdpos x)).ne' ENNReal.ofReal_ne_top
  rw [hV', ← withDensity_mul _ hgm.inv hgm, hmul, withDensity_one]

end FM
