/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Positive.Patch

/-!
# Change of variables, the energy of a section given in a patch, and positivity

The integrals over `X` are compared with the integrals in the charts of a good atlas and in the
coordinates of a patch. The energy of a smooth section given in a patch is bounded by the integral
of `‖∂̄h‖²`. The Levi form of a positive bundle is uniformly bounded below in the charts.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [MeasurableSpace X] [BorelSpace X] {V : Measure X}

namespace GoodAtlas

variable (𝒜 : GoodAtlas n X V)

omit [CompactSpace X] in
/-- The integral over the image of a Euclidean set in a chart, with the density of the volume. -/
theorem setIntegral_image_symm (j : Fin 𝒜.N) {s : Set (Cn n)} (hs : IsOpen s)
    (hsub : s ⊆ closedBall (𝒜.c j) (4 * 𝒜.ρ)) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : X → F} (hg : Continuous g) :
    ∫ x in (𝒜.e j).symm '' s, g x ∂V = ∫ z in s, 𝒜.w j z • g ((𝒜.e j).symm z) := by
  set e := 𝒜.e j
  have htar : s ⊆ e.target := hsub.trans (𝒜.closedBall_subset j)
  set S := e.symm '' s
  have hSeq : S = e.source ∩ e ⁻¹' s := e.symm_image_eq_source_inter_preimage htar
  have hSo : IsOpen S := hSeq ▸ e.isOpen_inter_preimage hs
  have hSs : S ⊆ e.source := hSeq ▸ inter_subset_left
  have heS : AEMeasurable e (V.restrict S) :=
    (e.continuousOn.mono hSs).aemeasurable hSo.measurableSet
  have hmap : (V.restrict S).map e =
      (volume.restrict s).withDensity fun z ↦ ENNReal.ofReal (𝒜.w j z) := by
    refine Measure.ext fun T hT ↦ ?_
    have hmeas : MeasurableSet (e ⁻¹' T ∩ S) := by
      have h1 : Measurable (e.source.domRestrict e) := e.continuousOn.domRestrict.measurable
      have h2 := e.open_source.measurableSet.subtype_image (h1 hT)
      have h3 : e ⁻¹' T ∩ S = (Subtype.val '' (e.source.domRestrict e ⁻¹' T)) ∩ S := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, domRestrict_apply,
          exists_and_right, exists_eq_right]
        exact ⟨fun h ↦ ⟨⟨hSs h.2, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩
      rw [h3]
      exact h2.inter hSo.measurableSet
    have himg : e '' (e ⁻¹' T ∩ S) = T ∩ s := by
      ext z
      constructor
      · rintro ⟨x, ⟨hxT, y, hy, rfl⟩, rfl⟩
        refine ⟨hxT, ?_⟩
        rwa [e.right_inv (htar hy)]
      · rintro ⟨hzT, hz⟩
        have h := e.right_inv (htar hz)
        exact ⟨e.symm z, ⟨by rwa [mem_preimage, h], mem_image_of_mem _ hz⟩, h⟩
    rw [Measure.map_apply_of_aemeasurable heS hT,
      Measure.restrict_apply₀' hSo.measurableSet.nullMeasurableSet,
      𝒜.volume_eq j _ (inter_subset_right.trans hSs) hmeas, ← show e = 𝒜.e j from rfl, himg,
      withDensity_apply _ hT, Measure.restrict_restrict hT]
  have hw : ContinuousOn (𝒜.w j) s := (𝒜.contDiffOn_w j).continuousOn.mono htar
  have hwm : AEMeasurable (fun z ↦ ENNReal.ofReal (𝒜.w j z)) (volume.restrict s) :=
    (hw.aemeasurable hs.measurableSet).ennreal_ofReal
  have hgc : ContinuousOn (fun z ↦ g (e.symm z)) s :=
    hg.comp_continuousOn (e.continuousOn_symm.mono htar)
  have h1 : ∫ x in S, g x ∂V = ∫ x in S, g (e.symm (e x)) ∂V :=
    setIntegral_congr_fun hSo.measurableSet fun x hx ↦ by
      simp only [e.left_inv (hSs hx)]
  have h2 : AEStronglyMeasurable (fun z ↦ g (e.symm z)) ((V.restrict S).map e) := by
    rw [hmap]
    exact (hgc.aestronglyMeasurable hs.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [h1, ← integral_map heS h2, hmap,
    integral_withDensity_eq_integral_toReal_smul₀ hwm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun hs.measurableSet fun z hz ↦ ?_
  have hA : 0 < 𝒜.A := zero_lt_one.trans_le 𝒜.one_le_A
  rw [ENNReal.toReal_ofReal ((inv_nonneg.2 hA.le).trans (𝒜.w_mem j z (hsub hz)).1)]

omit [CompactSpace X] [BorelSpace X] in
/-- A continuous function on `X`, read in a chart, is continuous on the ball of radius `4ρ`. -/
theorem continuousOn_comp_symm (j : Fin 𝒜.N) {g : X → ℝ} (hg : Continuous g) :
    ContinuousOn (fun z ↦ g ((𝒜.e j).symm z)) (closedBall (𝒜.c j) (4 * 𝒜.ρ)) :=
  hg.comp_continuousOn ((𝒜.e j).continuousOn_symm.mono (𝒜.closedBall_subset j))

/-- The integral of a nonnegative function over a Euclidean set in a chart is controlled by the
integral over `X`. -/
theorem setIntegral_comp_symm_le_integral [IsFiniteMeasure V] (j : Fin 𝒜.N) {s : Set (Cn n)}
    (hs : IsOpen s) (hsub : s ⊆ closedBall (𝒜.c j) (4 * 𝒜.ρ)) {g : X → ℝ} (hg : Continuous g)
    (hg0 : ∀ x, 0 ≤ g x) : ∫ z in s, g ((𝒜.e j).symm z) ≤ 𝒜.A * ∫ x, g x ∂V := by
  have hA : 0 < 𝒜.A := zero_lt_one.trans_le 𝒜.one_le_A
  have h1 : IntegrableOn (fun z ↦ g ((𝒜.e j).symm z)) s :=
    ((𝒜.continuousOn_comp_symm j hg).integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub
  have h2 : IntegrableOn (fun z ↦ 𝒜.w j z * g ((𝒜.e j).symm z)) s :=
    (((𝒜.contDiffOn_w j).continuousOn.mono (𝒜.closedBall_subset j)).mul
      (𝒜.continuousOn_comp_symm j hg) |>.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      hsub
  have h3 : ∫ z in s, g ((𝒜.e j).symm z) ≤
      ∫ z in s, 𝒜.A * (𝒜.w j z * g ((𝒜.e j).symm z)) := by
    refine setIntegral_mono_on h1 (h2.const_mul _) hs.measurableSet fun z hz ↦ ?_
    rw [← mul_assoc]
    refine le_mul_of_one_le_left (hg0 _) ?_
    have := mul_le_mul_of_nonneg_left (𝒜.w_mem j z (hsub hz)).1 hA.le
    rwa [mul_inv_cancel₀ hA.ne'] at this
  have h4 : ∫ z in s, 𝒜.w j z * g ((𝒜.e j).symm z) = ∫ x in (𝒜.e j).symm '' s, g x ∂V :=
    (𝒜.setIntegral_image_symm j hs hsub hg).symm
  rw [integral_const_mul, h4] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral ?_
    (Eventually.of_forall hg0)) hA.le)
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end GoodAtlas

namespace Patch

variable {𝒜 : GoodAtlas n X V} {B : ℝ} (p : Patch 𝒜 B)

omit [CompactSpace X] in
/-- The integral of a nonnegative function over the patch, in the coordinate of the patch. -/
theorem setIntegral_image_le {s : Set (Cn n)} (hs : IsOpen s) (hsr : s ⊆ ball 0 p.r) {g : X → ℝ}
    (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hint : IntegrableOn (fun z ↦ g (p.map z)) s) :
    ∫ x in p.map '' s, g x ∂V ≤ 𝒜.A * B ^ (2 * n) * ∫ z in s, g (p.map z) := by
  have hA : 0 < 𝒜.A := zero_lt_one.trans_le 𝒜.one_le_A
  set f : Cn n →ₗ[ℝ] Cn n := ((p.A : Cn n →L[ℂ] Cn n).restrictScalars ℝ : Cn n →ₗ[ℝ] Cn n)
  have hmap : p.map '' s = (𝒜.e p.j).symm '' (p.aff '' s) := by
    rw [image_image]
    rfl
  have hopen : IsOpen (p.aff '' s) :=
    ((Homeomorph.addLeft p.a).isOpenMap.comp p.A.toHomeomorph.isOpenMap) s hs
  have hsub : p.aff '' s ⊆ closedBall (𝒜.c p.j) (4 * 𝒜.ρ) := by
    rintro _ ⟨z, hz, rfl⟩
    exact p.aff_mem_four (hsr hz)
  rw [hmap, 𝒜.setIntegral_image_symm p.j hopen hsub hg]
  simp only [smul_eq_mul]
  have hderiv : ∀ z ∈ s, HasFDerivWithinAt p.aff
      ((p.A : Cn n →L[ℂ] Cn n).restrictScalars ℝ) s z := fun z _ ↦
    ((((p.A : Cn n →L[ℂ] Cn n).restrictScalars ℝ).hasFDerivAt).const_add p.a).hasFDerivWithinAt
  have hinj : InjOn p.aff s := fun z _ z' _ h ↦ p.A.injective (add_left_cancel h)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs.measurableSet hderiv hinj]
  rw [mul_assoc, ← integral_const_mul (B ^ (2 * n)), ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((hint.const_mul _).const_mul _) ?_
  · refine (ae_restrict_iff' hs.measurableSet).2 (Eventually.of_forall fun z hz ↦ ?_)
    have hw0 : 0 ≤ 𝒜.w p.j (p.aff z) :=
      (inv_nonneg.2 hA.le).trans (𝒜.w_mem p.j _ (p.aff_mem_four (hsr hz))).1
    exact smul_nonneg (abs_nonneg _) (mul_nonneg hw0 (hg0 _))
  · refine (ae_restrict_iff' hs.measurableSet).2 (Eventually.of_forall fun z hz ↦ ?_)
    have hw := 𝒜.w_mem p.j _ (p.aff_mem_four (hsr hz))
    have hw0 : 0 ≤ 𝒜.w p.j (p.aff z) := (inv_nonneg.2 hA.le).trans hw.1
    change |f.det| * (𝒜.w p.j (p.aff z) * g (p.map z)) ≤ 𝒜.A * (B ^ (2 * n) * g (p.map z))
    rw [mul_left_comm 𝒜.A]
    have hdet := abs_det_restrictScalars_le p.norm_A_le
    exact mul_le_mul hdet (mul_le_mul_of_nonneg_right hw.2 (hg0 _)) (mul_nonneg hw0 (hg0 _))
      ((abs_nonneg _).trans hdet)

end Patch

namespace GoodAtlas

variable (𝒜 : GoodAtlas n X V) [IsManifold 𝓘(ℂ, Cn n) ∞ X]

omit [CompactSpace X] [BorelSpace X] in
/-- The changes of charts of the atlas are holomorphic. -/
theorem contDiffOn_transition (j l : Fin 𝒜.N) :
    ContDiffOn ℂ ∞ (𝒜.e j ∘ (𝒜.e l).symm)
      ((𝒜.e l).target ∩ (𝒜.e l).symm ⁻¹' (𝒜.e j).source) := by
  have h := (contDiffGroupoid ∞ 𝓘(ℂ, Cn n)).compatible (𝒜.mem_atlas l) (𝒜.mem_atlas j)
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have h1 := h.1
  simpa [contDiffPregroupoid] using h1

omit [CompactSpace X] [BorelSpace X] in
/-- A uniform bound of the derivatives of the changes of charts. -/
theorem exists_bound_transition : ∃ T : ℝ, 0 ≤ T ∧ ∀ j l, ∀ w ∈ closedBall (𝒜.c l) (3 * 𝒜.ρ),
    (𝒜.e l).symm w ∈ (𝒜.e j).symm '' closedBall (𝒜.c j) (2 * 𝒜.ρ) →
      ‖fderiv ℂ (𝒜.e j ∘ (𝒜.e l).symm) w‖ ≤ T := by
  have hρ := 𝒜.ρ_pos
  have h : ∀ j l, ∃ T : ℝ, ∀ w ∈ closedBall (𝒜.c l) (3 * 𝒜.ρ),
      (𝒜.e l).symm w ∈ (𝒜.e j).symm '' closedBall (𝒜.c j) (2 * 𝒜.ρ) →
        ‖fderiv ℂ (𝒜.e j ∘ (𝒜.e l).symm) w‖ ≤ T := by
    intro j l
    have h2 : closedBall (𝒜.c j) (2 * 𝒜.ρ) ⊆ (𝒜.e j).target :=
      (closedBall_subset_closedBall (by linarith)).trans (𝒜.closedBall_subset j)
    have h3 : closedBall (𝒜.c l) (3 * 𝒜.ρ) ⊆ (𝒜.e l).target :=
      (closedBall_subset_closedBall (by linarith)).trans (𝒜.closedBall_subset l)
    set C := (𝒜.e j).symm '' closedBall (𝒜.c j) (2 * 𝒜.ρ)
    have hC : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn
      ((𝒜.e j).continuousOn_symm.mono h2)
    set K := closedBall (𝒜.c l) (3 * 𝒜.ρ) ∩ (𝒜.e l).symm ⁻¹' C
    have hK : IsCompact K := by
      refine (isCompact_closedBall (𝒜.c l) (3 * 𝒜.ρ)).of_isClosed_subset ?_ inter_subset_left
      exact ((𝒜.e l).continuousOn_symm.mono h3).preimage_isClosed_of_isClosed isClosed_closedBall
        hC.isClosed
    have ho : IsOpen ((𝒜.e l).target ∩ (𝒜.e l).symm ⁻¹' (𝒜.e j).source) :=
      (𝒜.e l).isOpen_inter_preimage_symm (𝒜.e j).open_source
    have hKo : K ⊆ (𝒜.e l).target ∩ (𝒜.e l).symm ⁻¹' (𝒜.e j).source := by
      rintro w ⟨hw, z, hz, hzw⟩
      refine ⟨h3 hw, ?_⟩
      rw [mem_preimage, ← hzw]
      exact (𝒜.e j).map_target (h2 hz)
    have hc := (𝒜.contDiffOn_transition j l).continuousOn_fderiv_of_isOpen ho
      (by exact_mod_cast le_top)
    obtain ⟨T, hT⟩ := hK.exists_bound_of_continuousOn (hc.mono hKo)
    exact ⟨T, fun w hw hwC ↦ hT w ⟨hw, hwC⟩⟩
  choose T hT using h
  refine ⟨∑ j, ∑ l, |T j l|, by positivity, fun j l w hw hwC ↦ ?_⟩
  refine (hT j l w hw hwC).trans ((le_abs_self _).trans ?_)
  refine (Finset.single_le_sum (f := fun l ↦ |T j l|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ l)).trans ?_
  exact Finset.single_le_sum (f := fun j ↦ ∑ l, |T j l|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)

end GoodAtlas

namespace Patch

variable {𝒜 : GoodAtlas n X V} {B : ℝ}

omit [BorelSpace X] [CompactSpace X] in
/-- `∂̄` of the function of a patch, read in the chart of the patch. -/
theorem norm_conjWirtingerDeriv_fn_le (p : Patch 𝒜 B) {h : Cn n → ℂ} (hh : ContDiff ℝ ∞ h)
    {z : Cn n} (hz : z ∈ ball (0 : Cn n) p.r) :
    ‖conjWirtingerDeriv (p.fn h ∘ (𝒜.e p.j).symm) (p.aff z)‖ ≤
      B * ‖conjWirtingerDeriv h z‖ := by
  set F : Cn n → Cn n := fun u ↦ p.A.symm (u - p.a)
  have hF : ∀ u, HasFDerivAt F (p.A.symm : Cn n →L[ℂ] Cn n) u := fun u ↦
    ((p.A.symm : Cn n →L[ℂ] Cn n).hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const p.a) :)
  have hFz : F (p.aff z) = z := by simp [F, aff]
  have heq : p.fn h ∘ (𝒜.e p.j).symm =ᶠ[𝓝 (p.aff z)] h ∘ F := by
    have ho : IsOpen ((𝒜.e p.j).target ∩ F ⁻¹' ball 0 p.r) :=
      (𝒜.e p.j).open_target.inter (isOpen_ball.preimage (by unfold F; fun_prop))
    filter_upwards [ho.mem_nhds ⟨p.aff_mem_target hz, by rwa [mem_preimage, hFz]⟩] with u hu
    have hc : p.coord ((𝒜.e p.j).symm u) = F u := by
      rw [coord, (𝒜.e p.j).right_inv hu.1]
    rw [Function.comp_apply, fn, ite_eq_left, hc]
    · rfl
    · exact ⟨(𝒜.e p.j).map_target hu.1, hc ▸ hu.2⟩
  rw [heq.conjWirtingerDeriv_eq]
  refine (norm_conjWirtingerDeriv_comp_le (hh.differentiable (by simp) _)
    (hF _).differentiableAt).trans ?_
  rw [hFz, (hF _).fderiv, mul_comm]
  exact mul_le_mul_of_nonneg_right p.norm_A_symm_le (norm_nonneg _)

end Patch

namespace GoodAtlas

variable (𝒜 : GoodAtlas n X V) [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [IsFiniteMeasure V]

/-- `‖∂̄f‖² e^{-φ}` on `C`, computed in the chart `j`. -/
private def dbarSq (E : HermitianLineBundle n X) (j : Fin 𝒜.N) (i₀ : E.ι) (f : X → ℂ)
    (C : Set X) : X → ℝ :=
  open Classical in fun y ↦ if y ∈ C then
    ‖conjWirtingerDeriv (f ∘ (𝒜.e j).symm) (𝒜.e j y)‖ ^ 2 * Real.exp (-E.φ i₀ y) else 0

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [IsFiniteMeasure V] [BorelSpace X] in
/-- The density of the `∂̄` energy is not negative. -/
private theorem dbarSq_nonneg (E : HermitianLineBundle n X) (j : Fin 𝒜.N) (i₀ : E.ι) (f : X → ℂ)
    (C : Set X) (y : X) : 0 ≤ 𝒜.dbarSq E j i₀ f C y := by
  unfold dbarSq
  split_ifs <;> positivity

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsFiniteMeasure V] [BorelSpace X] in
/-- The density of the `∂̄` energy of a smooth function with compact support in a chart is
continuous. -/
private theorem continuous_dbarSq (E : HermitianLineBundle n X) (j : Fin 𝒜.N) (i₀ : E.ι)
    {f : X → ℂ} (hfs : ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ, ℂ) ∞ f) {C : Set X} (hCc : IsCompact C)
    (hCs : C ⊆ (𝒜.e j).source) (hCU : C ⊆ E.U i₀) (hf0 : ∀ y ∉ C, f =ᶠ[𝓝 y] 0) :
    Continuous (𝒜.dbarSq E j i₀ f C) := by
  classical
  have hcomp0 : ∀ (l : Fin 𝒜.N) (w : Cn n), w ∈ (𝒜.e l).target → (𝒜.e l).symm w ∉ C →
      f ∘ (𝒜.e l).symm =ᶠ[𝓝 w] 0 := fun l w hw hy ↦
    ((𝒜.e l).continuousAt_symm hw).eventually (hf0 _ hy)
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  by_cases hy : y ∈ (𝒜.e j).source ∩ E.U i₀
  · have hW : IsOpen ((𝒜.e j).source ∩ E.U i₀) :=
      (𝒜.e j).open_source.inter (E.isOpen_U _)
    have heq : 𝒜.dbarSq E j i₀ f C =ᶠ[𝓝 y] fun y ↦
        ‖conjWirtingerDeriv (f ∘ (𝒜.e j).symm) (𝒜.e j y)‖ ^ 2 * Real.exp (-E.φ i₀ y) := by
      filter_upwards [hW.mem_nhds hy] with w hw
      by_cases hwC : w ∈ C
      · simp only [dbarSq, ite_eq_left hwC]
      have h1 := hcomp0 j (𝒜.e j w) ((𝒜.e j).map_source hw.1)
        (by rwa [(𝒜.e j).left_inv hw.1])
      simp [dbarSq, conjWirtingerDeriv_eq_zero_of_eventuallyEq h1]
    refine ContinuousAt.congr ?_ heq.symm
    have hfc : ContDiffOn ℝ ∞ (f ∘ (𝒜.e j).symm) (𝒜.e j).target := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact hfs.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
        (I := 𝓘(ℝ, Cn n)) (n := ∞) (IsManifold.subset_maximalAtlas (𝒜.mem_atlas j)))
    have hc : ContinuousAt
        (fun y ↦ ‖conjWirtingerDeriv (f ∘ (𝒜.e j).symm) (𝒜.e j y)‖) y :=
      ((continuousOn_norm_conjWirtingerDeriv hfc (𝒜.e j).open_target).continuousAt
        ((𝒜.e j).open_target.mem_nhds ((𝒜.e j).map_source hy.1))).comp
        (f := 𝒜.e j) ((𝒜.e j).continuousAt hy.1)
    refine (hc.pow 2).mul (Real.continuous_exp.continuousAt.comp ?_)
    exact ((E.contMDiffOn_φ _).continuousOn.continuousAt ((E.isOpen_U _).mem_nhds hy.2)).neg
  · have hyC : y ∉ C := fun c ↦ hy ⟨hCs c, hCU c⟩
    have heq : 𝒜.dbarSq E j i₀ f C =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [hCc.isClosed.isOpen_compl.mem_nhds hyC] with w hw
      simp only [dbarSq, ite_eq_right (show w ∉ C from hw)]
    exact continuousAt_const.congr heq.symm

omit [CompactSpace X] [IsFiniteMeasure V] [BorelSpace X] in
/-- The `∂̄` energy density of the extended family, in any chart of the atlas, is bounded by the
density in the chart that contains the support. -/
private theorem norm_dbar_extendFrame_sq_le (E : HermitianLineBundle n X) (i : Fin 𝒜.N → E.ι)
    (himg : ∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ E.U (i j)) {T : ℝ}
    (hT : ∀ j l, ∀ w ∈ closedBall (𝒜.c l) (3 * 𝒜.ρ),
      (𝒜.e l).symm w ∈ (𝒜.e j).symm '' closedBall (𝒜.c j) (2 * 𝒜.ρ) →
        ‖fderiv ℂ (𝒜.e j ∘ (𝒜.e l).symm) w‖ ≤ T)
    (j : Fin 𝒜.N) (i₀ : E.ι) {f : X → ℂ} (hfs : ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ, ℂ) ∞ f) {C : Set X}
    (h2ρ : C ⊆ (𝒜.e j).symm '' closedBall (𝒜.c j) (2 * 𝒜.ρ)) (hCs : C ⊆ (𝒜.e j).source)
    (hCU : C ⊆ E.U i₀)
    (hcomp0 : ∀ (l : Fin 𝒜.N) (w : Cn n), w ∈ (𝒜.e l).target → (𝒜.e l).symm w ∉ C →
      f ∘ (𝒜.e l).symm =ᶠ[𝓝 w] 0)
    (l : Fin 𝒜.N) {w : Cn n} (hw : w ∈ ball (𝒜.c l) (3 * 𝒜.ρ)) :
    ‖conjWirtingerDeriv (E.extendFrame i₀ f (i l) ∘ (𝒜.e l).symm) w‖ ^ 2 *
        Real.exp (-E.φ (i l) ((𝒜.e l).symm w)) ≤
      T ^ 2 * 𝒜.dbarSq E j i₀ f C ((𝒜.e l).symm w) := by
  classical
  have h34 : ball (𝒜.c l) (3 * 𝒜.ρ) ⊆ closedBall (𝒜.c l) (4 * 𝒜.ρ) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [𝒜.ρ_pos]))
  have hwt : w ∈ (𝒜.e l).target := 𝒜.closedBall_subset l (h34 hw)
  set y := (𝒜.e l).symm w
  change _ * _ ≤ T ^ 2 * 𝒜.dbarSq E j i₀ f C y
  have hyl : y ∈ E.U (i l) := himg l (mem_image_of_mem _ (h34 hw))
  by_cases hyC : y ∈ C
  swap
  · have h1 : E.extendFrame i₀ f (i l) ∘ (𝒜.e l).symm =ᶠ[𝓝 w] 0 := by
      filter_upwards [hcomp0 l w hwt hyC] with u hu
      have hu' : f ((𝒜.e l).symm u) = 0 := hu
      simp [HermitianLineBundle.extendFrame, hu']
    rw [conjWirtingerDeriv_eq_zero_of_eventuallyEq h1, norm_zero]
    simpa using mul_nonneg (sq_nonneg T) (𝒜.dbarSq_nonneg E j i₀ f C y)
  have hyj : y ∈ E.U i₀ := hCU hyC
  have hysj : y ∈ (𝒜.e j).source := hCs hyC
  set F := 𝒜.e j ∘ (𝒜.e l).symm
  set g := E.g (i l) i₀ ∘ (𝒜.e l).symm
  have hW : IsOpen ((𝒜.e l).target ∩ (𝒜.e l).symm ⁻¹'
      ((𝒜.e j).source ∩ (E.U (i l) ∩ E.U i₀))) :=
    (𝒜.e l).isOpen_inter_preimage_symm
      ((𝒜.e j).open_source.inter ((E.isOpen_U _).inter (E.isOpen_U _)))
  have hwW : w ∈ (𝒜.e l).target ∩ (𝒜.e l).symm ⁻¹'
      ((𝒜.e j).source ∩ (E.U (i l) ∩ E.U i₀)) := ⟨hwt, hysj, hyl, hyj⟩
  have heq : E.extendFrame i₀ f (i l) ∘ (𝒜.e l).symm =ᶠ[𝓝 w]
      fun u ↦ g u * (f ∘ (𝒜.e j).symm) (F u) := by
    filter_upwards [hW.mem_nhds hwW] with u hu
    obtain ⟨-, husj, huU⟩ := hu
    simp only [HermitianLineBundle.extendFrame, Function.comp_apply, g, F,
      ite_eq_left huU, (𝒜.e j).left_inv husj]
  have hFd : DifferentiableAt ℂ F w := by
    have ho : IsOpen ((𝒜.e l).target ∩ (𝒜.e l).symm ⁻¹' (𝒜.e j).source) :=
      (𝒜.e l).isOpen_inter_preimage_symm (𝒜.e j).open_source
    exact ((𝒜.contDiffOn_transition j l).contDiffAt (ho.mem_nhds ⟨hwt, hysj⟩)).differentiableAt
      (by simp)
  have hgd : DifferentiableAt ℂ g w := by
    have : IsManifold 𝓘(ℂ, Cn n) 1 X := IsManifold.of_le (n := ∞) (by simp)
    have h1 : DifferentiableOn ℂ g
        ((𝒜.e l).target ∩ (𝒜.e l).symm ⁻¹' (E.U (i l) ∩ E.U i₀)) := by
      rw [← mdifferentiableOn_iff_differentiableOn]
      exact (E.mdifferentiableOn_g _ _).comp ((mdifferentiableOn_atlas_symm
        (𝒜.mem_atlas l)).mono inter_subset_left) fun u hu ↦ hu.2
    exact h1.differentiableAt (((𝒜.e l).isOpen_inter_preimage_symm
      ((E.isOpen_U _).inter (E.isOpen_U _))).mem_nhds ⟨hwt, hyl, hyj⟩)
  have hFw : F w = 𝒜.e j y := rfl
  have hfd : DifferentiableAt ℝ (f ∘ (𝒜.e j).symm) (F w) := by
    have hfc : ContDiffOn ℝ ∞ (f ∘ (𝒜.e j).symm) (𝒜.e j).target := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact hfs.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
        (I := 𝓘(ℝ, Cn n)) (n := ∞) (IsManifold.subset_maximalAtlas (𝒜.mem_atlas j)))
    exact (hfc.contDiffAt ((𝒜.e j).open_target.mem_nhds
      (hFw ▸ (𝒜.e j).map_source hysj))).differentiableAt (by simp)
  have hfF : DifferentiableAt ℝ (fun u ↦ (f ∘ (𝒜.e j).symm) (F u)) w :=
    hfd.comp w (hFd.restrictScalars ℝ)
  rw [heq.conjWirtingerDeriv_eq, norm_conjWirtingerDeriv_holomorphic_mul hgd hfF]
  have hTw : ‖fderiv ℂ F w‖ ≤ T :=
    hT j l w (ball_subset_closedBall hw) (h2ρ hyC)
  have h1 : ‖conjWirtingerDeriv (fun u ↦ (f ∘ (𝒜.e j).symm) (F u)) w‖ ≤
      ‖conjWirtingerDeriv (f ∘ (𝒜.e j).symm) (𝒜.e j y)‖ * T :=
    (norm_conjWirtingerDeriv_comp_le hfd hFd).trans
      (hFw ▸ mul_le_mul_of_nonneg_left hTw (norm_nonneg _))
  have hweight : ‖g w‖ ^ 2 * Real.exp (-E.φ (i l) y) = Real.exp (-E.φ i₀ y) := by
    have hgy : g w = E.g (i l) i₀ y := rfl
    have h0 : 0 < ‖E.g (i l) i₀ y‖ ^ 2 := by
      have := E.g_ne_zero (i := i l) (j := i₀) (x := y) ⟨hyl, hyj⟩
      positivity
    rw [hgy, ← Real.exp_log h0, ← E.φ_sub _ _ y ⟨hyl, hyj⟩, ← Real.exp_add]
    ring_nf
  simp only [dbarSq, ite_eq_left hyC]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow] at h2 ⊢
  calc ‖g w‖ ^ 2 * ‖conjWirtingerDeriv (fun u ↦ (f ∘ (𝒜.e j).symm) (F u)) w‖ ^ 2 *
        Real.exp (-E.φ (i l) y)
      = ‖conjWirtingerDeriv (fun u ↦ (f ∘ (𝒜.e j).symm) (F u)) w‖ ^ 2 *
        (‖g w‖ ^ 2 * Real.exp (-E.φ (i l) y)) := by ring
    _ ≤ (‖conjWirtingerDeriv (f ∘ (𝒜.e j).symm) (𝒜.e j y)‖ ^ 2 * T ^ 2) *
        Real.exp (-E.φ i₀ y) := by
      rw [hweight]
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = _ := by ring

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [IsFiniteMeasure V] in
/-- The integral of the `∂̄` energy density of a patch, computed in the coordinate of the patch. -/
private theorem integral_dbarSq_le (E : HermitianLineBundle n X) (i₀ : E.ι) {B : ℝ}
    (p : Patch 𝒜 B) (himg : (𝒜.e p.j).symm '' closedBall (𝒜.c p.j) (4 * 𝒜.ρ) ⊆ E.U i₀)
    {h : Cn n → ℂ} (hh : ContDiff ℝ ∞ h) {M : ℝ} (hM : M < p.r) (h0 : ∀ z, M < ‖z‖ → h z = 0)
    (hΨ : Continuous (𝒜.dbarSq E p.j i₀ (p.fn h) (p.map '' closedBall 0 M))) :
    ∫ y, 𝒜.dbarSq E p.j i₀ (p.fn h) (p.map '' closedBall 0 M) y ∂V ≤
      𝒜.A * B ^ (2 * n) * B ^ 2 * ∫ z in ball (0 : Cn n) p.r,
        ‖conjWirtingerDeriv h z‖ ^ 2 * Real.exp (-E.φ i₀ (p.map z)) := by
  classical
  have hA : 0 < 𝒜.A := zero_lt_one.trans_le 𝒜.one_le_A
  set C := p.map '' closedBall 0 M
  set G : Cn n → ℝ := fun z ↦
    ‖conjWirtingerDeriv h z‖ ^ 2 * Real.exp (-E.φ i₀ (p.map z))
  have hrU : ∀ z ∈ ball (0 : Cn n) p.r, p.map z ∈ E.U i₀ := fun z hz ↦
    himg (mem_image_of_mem _ (p.aff_mem_four hz))
  have hdh : Continuous fun z ↦ ‖conjWirtingerDeriv h z‖ :=
    continuousOn_univ.1 (continuousOn_norm_conjWirtingerDeriv hh.contDiffOn isOpen_univ)
  have hh0 : ∀ z, M < ‖z‖ → conjWirtingerDeriv h z = 0 := fun z hz ↦ by
    refine conjWirtingerDeriv_eq_zero_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with u hu
    exact h0 u hu
  have hGint : IntegrableOn G (ball (0 : Cn n) p.r) := by
    obtain ⟨M', hMM', hM'r⟩ := exists_between hM
    have hGc : ContinuousOn G (closedBall 0 M') := by
      refine (hdh.pow 2).continuousOn.mul (Real.continuous_exp.comp_continuousOn ?_)
      exact ((E.contMDiffOn_φ _).continuousOn.comp
        (p.continuousOn_map.mono (closedBall_subset_ball hM'r))
        fun z hz ↦ hrU z (closedBall_subset_ball hM'r hz)).neg
    refine (hGc.integrableOn_compact (isCompact_closedBall _ _)).of_forall_sdiff_eq_zero
      measurableSet_ball fun z hz ↦ ?_
    have : M < ‖z‖ := hMM'.trans (not_le.1 fun c ↦ hz.2 (mem_closedBall_zero_iff.2 c))
    simp [G, hh0 z this]
  have hΨle : ∀ z ∈ ball (0 : Cn n) p.r, 𝒜.dbarSq E p.j i₀ (p.fn h) C (p.map z) ≤ B ^ 2 * G z := by
    intro z hz
    simp only [dbarSq, G]
    split_ifs
    swap
    · positivity
    have hzz : 𝒜.e p.j (p.map z) = p.aff z := (𝒜.e p.j).right_inv (p.aff_mem_target hz)
    rw [hzz, ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (p.norm_conjWirtingerDeriv_fn_le hh hz) 2) (Real.exp_nonneg _)
  have hΨint : IntegrableOn (fun z ↦ 𝒜.dbarSq E p.j i₀ (p.fn h) C (p.map z)) 
      (ball (0 : Cn n) p.r) := by
    refine Integrable.mono' (hGint.const_mul (B ^ 2)) ?_ ?_
    · exact (hΨ.comp_continuousOn p.continuousOn_map).aestronglyMeasurable measurableSet_ball
    · refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz ↦ ?_)
      rw [Real.norm_of_nonneg (𝒜.dbarSq_nonneg E p.j i₀ (p.fn h) C _)]
      exact hΨle z hz
  have hX : ∫ y, 𝒜.dbarSq E p.j i₀ (p.fn h) C y ∂V ≤
      𝒜.A * B ^ (2 * n) * B ^ 2 * ∫ z in ball (0 : Cn n) p.r, G z := by
    have h1 : ∫ y, 𝒜.dbarSq E p.j i₀ (p.fn h) C y ∂V =
        ∫ y in p.map '' ball 0 p.r, 𝒜.dbarSq E p.j i₀ (p.fn h) C y ∂V := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
      simp only [dbarSq]
      exact ite_eq_right fun c ↦ hy (image_mono (closedBall_subset_ball hM) c)
    have hBn : 0 ≤ B ^ (2 * n) := by rw [pow_mul]; positivity
    rw [h1, mul_assoc _ (B ^ 2), ← integral_const_mul (B ^ 2)]
    refine (p.setIntegral_image_le isOpen_ball subset_rfl hΨ
      (𝒜.dbarSq_nonneg E p.j i₀ (p.fn h) C) hΨint).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA.le hBn)
    exact setIntegral_mono_on hΨint (hGint.const_mul _) measurableSet_ball hΨle
  exact hX

/-- The energy of a smooth section that is given in a patch is bounded by the integral of
`‖∂̄h‖²` in the coordinate of the patch. The constant depends only on the atlas and on `B`. -/
theorem exists_energy_extendFrame_le (B : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (E : HermitianLineBundle n X) (i : Fin 𝒜.N → E.ι),
      (∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ E.U (i j)) →
      ∀ (p : Patch 𝒜 B) (h : Cn n → ℂ), ContDiff ℝ ∞ h → ∀ M < p.r, (∀ z, M < ‖z‖ → h z = 0) →
        𝒜.energy E i (E.extendFrame (i p.j) (p.fn h)) ≤
          C * ∫ z in ball (0 : Cn n) p.r,
            ‖conjWirtingerDeriv h z‖ ^ 2 * Real.exp (-E.φ (i p.j) (p.map z)) := by
  classical
  obtain ⟨T, _, hT⟩ := 𝒜.exists_bound_transition
  have hA : 0 < 𝒜.A := zero_lt_one.trans_le 𝒜.one_le_A
  refine ⟨𝒜.N * T ^ 2 * 𝒜.A * (𝒜.A * B ^ (2 * n) * B ^ 2) + 1, ?_, ?_⟩
  · have : 0 ≤ B ^ (2 * n) := by rw [pow_mul]; positivity
    positivity
  intro E i himg p h hh M hM h0
  set f := p.fn h
  have hfs : ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ, ℂ) ∞ f := p.contMDiff_fn hh hM h0
  set C := p.map '' closedBall 0 M
  have hCc : IsCompact C := p.isCompact_image hM
  have h2ρ : C ⊆ (𝒜.e p.j).symm '' closedBall (𝒜.c p.j) (2 * 𝒜.ρ) := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem _ (p.aff_mem (closedBall_subset_ball hM hz))
  have h4ρ : closedBall (𝒜.c p.j) (2 * 𝒜.ρ) ⊆ closedBall (𝒜.c p.j) (4 * 𝒜.ρ) :=
    closedBall_subset_closedBall (by linarith [𝒜.ρ_pos])
  have hCU : C ⊆ E.U (i p.j) := h2ρ.trans ((image_mono h4ρ).trans (himg p.j))
  have hCs : C ⊆ (𝒜.e p.j).source := by
    refine h2ρ.trans ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (𝒜.e p.j).map_target (𝒜.closedBall_subset p.j (h4ρ hu))
  -- the square of `∂̄f`, times the weight
  have hf0 : ∀ y ∉ C, f =ᶠ[𝓝 y] 0 := fun y hy ↦ by
    filter_upwards [hCc.isClosed.isOpen_compl.mem_nhds hy] with w hw
    exact p.fn_eq_zero h0 hw
  have hcomp0 : ∀ (l : Fin 𝒜.N) (w : Cn n), w ∈ (𝒜.e l).target → (𝒜.e l).symm w ∉ C →
      f ∘ (𝒜.e l).symm =ᶠ[𝓝 w] 0 := fun l w hw hy ↦
    ((𝒜.e l).continuousAt_symm hw).eventually (hf0 _ hy)
  set Ψ := 𝒜.dbarSq E p.j (i p.j) f C
  have hΨ0 : ∀ y, 0 ≤ Ψ y := 𝒜.dbarSq_nonneg E p.j (i p.j) f C
  have hΨ : Continuous Ψ := 𝒜.continuous_dbarSq E p.j (i p.j) hfs hCc hCs hCU hf0
  -- in every chart of the atlas
  have hchart : ∀ l, ∫ w in ball (𝒜.c l) (3 * 𝒜.ρ),
      ‖conjWirtingerDeriv (E.extendFrame (i p.j) f (i l) ∘ (𝒜.e l).symm) w‖ ^ 2 *
        Real.exp (-E.φ (i l) ((𝒜.e l).symm w)) ≤ T ^ 2 * (𝒜.A * ∫ y, Ψ y ∂V) := by
    intro l
    have h34 : ball (𝒜.c l) (3 * 𝒜.ρ) ⊆ closedBall (𝒜.c l) (4 * 𝒜.ρ) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [𝒜.ρ_pos]))
    have hint : IntegrableOn (fun w ↦ Ψ ((𝒜.e l).symm w)) (ball (𝒜.c l) (3 * 𝒜.ρ)) :=
      ((hΨ.comp_continuousOn ((𝒜.e l).continuousOn_symm.mono
        (𝒜.closedBall_subset l))).integrableOn_compact (isCompact_closedBall _ _)).mono_set h34
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (𝒜.setIntegral_comp_symm_le_integral l isOpen_ball h34 hΨ hΨ0) (sq_nonneg T))
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
      (hint.const_mul _)
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun w hw ↦ ?_))
    exact 𝒜.norm_dbar_extendFrame_sq_le E i himg hT p.j (i p.j) hfs h2ρ hCs hCU hcomp0 l hw
  -- the integral over `X` in the coordinate of the patch
  set G : Cn n → ℝ := fun z ↦
    ‖conjWirtingerDeriv h z‖ ^ 2 * Real.exp (-E.φ (i p.j) (p.map z))
  have hX : ∫ y, Ψ y ∂V ≤ 𝒜.A * B ^ (2 * n) * B ^ 2 * ∫ z in ball (0 : Cn n) p.r, G z :=
    𝒜.integral_dbarSq_le E (i p.j) p (himg p.j) hh hM h0 hΨ
  have hG0 : 0 ≤ ∫ z in ball (0 : Cn n) p.r, G z := integral_nonneg fun z ↦ by positivity
  unfold energy
  refine (Finset.sum_le_sum fun l _ ↦ hchart l).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (𝒜.N : ℝ) * (T ^ 2 * (𝒜.A * ∫ y, Ψ y ∂V))
      ≤ 𝒜.N * (T ^ 2 * (𝒜.A * (𝒜.A * B ^ (2 * n) * B ^ 2 *
          ∫ z in ball (0 : Cn n) p.r, G z))) := by gcongr
    _ = 𝒜.N * T ^ 2 * 𝒜.A * (𝒜.A * B ^ (2 * n) * B ^ 2) *
          ∫ z in ball (0 : Cn n) p.r, G z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hG0

end GoodAtlas

end FM
