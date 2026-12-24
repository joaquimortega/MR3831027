/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Gluing
public import FeketeManifolds.Geometry.Curvature
public import FeketeManifolds.Geometry.Sections

/-!
# Local lemmas for the construction of sections

General facts that are used to apply the gluing theorem to a smooth section that is supported in
one coordinate patch: the patch `z ↦ (e j).symm (a + A z)` of a good atlas, the smooth section of
any line bundle given by a function on the patch, the bound of its energy, the change of
variables, and the uniform lower bound of the Levi form of a positive bundle.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ}

/-! ## Calculus -/

/-- The `∂̄` derivative of a composition with a holomorphic map. -/
theorem conjWirtingerDeriv_comp_holomorphic {u : Cn n → ℂ} {F : Cn n → Cn n} {w : Cn n}
    (hu : DifferentiableAt ℝ u (F w)) (hF : DifferentiableAt ℂ F w) :
    conjWirtingerDeriv (u ∘ F) w =
      (conjWirtingerDeriv u (F w)).comp (fderiv ℂ F w) := by
  ext v
  have h : fderiv ℝ (u ∘ F) w = (fderiv ℝ u (F w)).comp ((fderiv ℂ F w).restrictScalars ℝ) := by
    rw [fderiv_comp w hu (hF.restrictScalars ℝ), hF.fderiv_restrictScalars ℝ]
  simp [conjWirtingerDeriv_apply, h, map_smul]

/-- The norm of `∂̄` of a composition with a holomorphic map. -/
theorem norm_conjWirtingerDeriv_comp_le {u : Cn n → ℂ} {F : Cn n → Cn n} {w : Cn n}
    (hu : DifferentiableAt ℝ u (F w)) (hF : DifferentiableAt ℂ F w) :
    ‖conjWirtingerDeriv (u ∘ F) w‖ ≤ ‖conjWirtingerDeriv u (F w)‖ * ‖fderiv ℂ F w‖ := by
  rw [conjWirtingerDeriv_comp_holomorphic hu hF]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- `∂̄ (g f) = g ∂̄ f + f ∂̄ g`. -/
theorem conjWirtingerDeriv_fun_mul {g f : Cn n → ℂ} {w : Cn n} (hg : DifferentiableAt ℝ g w)
    (hf : DifferentiableAt ℝ f w) (v : Cn n) :
    conjWirtingerDeriv (fun z ↦ g z * f z) w v =
      g w * conjWirtingerDeriv f w v + f w * conjWirtingerDeriv g w v := by
  have h := conjWirtingerDeriv_smul_apply hg hf v
  simp only [smul_eq_mul] at h
  rw [h, mul_comm (f w)]

/-- `∂̄` of a holomorphic function vanishes. -/
theorem conjWirtingerDeriv_eq_zero_of_holomorphic {g : Cn n → ℂ} {w : Cn n}
    (hg : DifferentiableAt ℂ g w) : conjWirtingerDeriv g w = 0 :=
  hg.conjWirtingerDeriv_eq_zero

/-- `∂̄ (g f) = g ∂̄ f` for a holomorphic `g`, in norm. -/
theorem norm_conjWirtingerDeriv_holomorphic_mul {g f : Cn n → ℂ} {w : Cn n}
    (hg : DifferentiableAt ℂ g w) (hf : DifferentiableAt ℝ f w) :
    ‖conjWirtingerDeriv (fun z ↦ g z * f z) w‖ = ‖g w‖ * ‖conjWirtingerDeriv f w‖ := by
  have h : conjWirtingerDeriv (fun z ↦ g z * f z) w = g w • conjWirtingerDeriv f w := by
    ext v
    rw [conjWirtingerDeriv_fun_mul (hg.restrictScalars ℝ) hf,
      conjWirtingerDeriv_eq_zero_of_holomorphic hg]
    simp
  rw [h, norm_smul]

/-- The norm of `∂̄g` through the real derivative. -/
theorem norm_conjWirtingerDeriv_eq (g : Cn n → ℂ) (w : Cn n) :
    ‖conjWirtingerDeriv g w‖ =
      ‖ContinuousLinearMap.complexAntilinearPartL (fderiv ℝ g w)‖ := by
  have h : ∀ v, conjWirtingerDeriv g w v =
      ContinuousLinearMap.complexAntilinearPartL (fderiv ℝ g w) v := fun v ↦
    conjWirtingerDeriv_apply_eq_complexAntilinearPartL g w v
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    rw [h]
    exact ContinuousLinearMap.le_opNorm _ _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    rw [← h]
    exact ContinuousLinearMap.le_opNorm _ _

/-- The norm of `∂̄g` is continuous where the real derivative is. -/
theorem continuousOn_norm_conjWirtingerDeriv {g : Cn n → ℂ} {s : Set (Cn n)}
    (hg : ContDiffOn ℝ ∞ g s) (hs : IsOpen s) :
    ContinuousOn (fun w ↦ ‖conjWirtingerDeriv g w‖) s := by
  simp only [norm_conjWirtingerDeriv_eq]
  exact (ContinuousLinearMap.complexAntilinearPartL.continuous.comp_continuousOn
    (hg.continuousOn_fderiv_of_isOpen hs (by exact_mod_cast le_top))).norm

/-- `∂̄` of the zero function. -/
theorem conjWirtingerDeriv_eq_zero_of_eventuallyEq {g : Cn n → ℂ} {w : Cn n} (h : g =ᶠ[𝓝 w] 0) :
    conjWirtingerDeriv g w = 0 := by
  rw [h.conjWirtingerDeriv_eq]
  exact conjWirtingerDeriv_eq_zero_of_holomorphic (differentiableAt_const 0)

/-- The Levi form of a sum. -/
theorem levi_add {u v : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z)
    (hv : ContDiffAt ℝ 2 v z) (w : Cn n) :
    levi (fun y ↦ u y + v y) z w = levi u z w + levi v z w := by
  have h : ∀ x y, hess (fun y ↦ u y + v y) z x y = hess u z x y + hess v z x y := by
    intro x y
    have h1 : (fderiv ℝ fun y ↦ u y + v y) =ᶠ[𝓝 z] fun y ↦ fderiv ℝ u y + fderiv ℝ v y := by
      filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with y hy hy'
      exact fderiv_fun_add (hy.differentiableAt (by simp)) (hy'.differentiableAt (by simp))
    have h2 : ∀ {f : Cn n → ℝ}, ContDiffAt ℝ 2 f z → DifferentiableAt ℝ (fderiv ℝ f) z :=
      fun hf ↦ (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    unfold hess
    rw [h1.fderiv_eq, fderiv_fun_add (h2 hu) (h2 hv)]
    rfl
  unfold levi
  rw [h, h]
  ring

/-- The Levi form of a multiple. -/
theorem levi_const_mul {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z) (c : ℝ) (w : Cn n) :
    levi (fun y ↦ c * u y) z w = c * levi u z w := by
  have h : ∀ x y, hess (fun y ↦ c * u y) z x y = c * hess u z x y := by
    intro x y
    have h1 : (fderiv ℝ fun y ↦ c * u y) =ᶠ[𝓝 z] fun y ↦ c • fderiv ℝ u y := by
      filter_upwards [hu.eventually (by simp)] with y hy
      exact fderiv_const_mul (hy.differentiableAt (by simp)) c
    have h2 : DifferentiableAt ℝ (fderiv ℝ u) z :=
      (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    unfold hess
    rw [h1.fderiv_eq, fderiv_fun_const_smul h2]
    rfl
  unfold levi
  rw [h, h]
  ring

/-- The Levi form under a real multiple of the vector. -/
theorem levi_smul_vec (u : Cn n → ℝ) (z w : Cn n) (t : ℝ) :
    levi u z (t • w) = t ^ 2 * levi u z w := by
  have h : ∀ x, hess u z (t • x) (t • x) = t ^ 2 * hess u z x x := by
    intro x
    simp only [hess, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  unfold levi
  rw [smul_comm Complex.I t w, h, h]
  ring

/-- The real Jacobian of a complex linear map of `ℂⁿ` of norm at most `B` is at most `B^(2n)`. -/
theorem abs_det_restrictScalars_le {A : Cn n →L[ℂ] Cn n} {B : ℝ} (hA : ‖A‖ ≤ B) :
    |(A.restrictScalars ℝ).det| ≤ B ^ (2 * n) := by
  set T : Cn n →L[ℝ] Cn n := A.restrictScalars ℝ
  have hB : 0 ≤ B := (norm_nonneg _).trans hA
  have hsub : T '' closedBall (0 : Cn n) 1 ⊆ closedBall 0 B := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz ⊢
    exact (A.le_opNorm z).trans ((mul_le_mul hA hz (norm_nonneg _) hB).trans (mul_one B).le)
  have h := measureReal_mono (μ := volume) hsub measure_closedBall_lt_top.ne
  have himg : volume.real (T '' closedBall (0 : Cn n) 1) =
      |T.det| * volume.real (closedBall (0 : Cn n) 1) := by
    rw [measureReal_def, Measure.addHaar_image_continuousLinearMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def]
  rw [himg, Measure.addHaar_real_closedBall' volume _ hB, finrank_real_of_complex,
    finrank_euclideanSpace_fin] at h
  exact le_of_mul_le_mul_right h (ENNReal.toReal_pos (measure_closedBall_pos volume _ one_pos).ne'
    measure_closedBall_lt_top.ne)

/-! ## Smooth families of local functions -/

variable {X : Type*}

/-- A holomorphic function of several variables is smooth. -/
theorem contDiffOn_real_of_differentiableOn {f : Cn n → ℂ} {s : Set (Cn n)} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) : ContDiffOn ℝ ∞ f s :=
  fun z hz ↦
  ((hf.analyticOnNhd_of_finiteDimensional hs z hz).contDiffAt.restrict_scalars ℝ).contDiffWithinAt

/-- A holomorphic function on an open set of the complex manifold is smooth. -/
theorem contMDiffAt_restrictScalars_of_mdifferentiableOn [TopologicalSpace X]
    [ChartedSpace (Cn n) X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] {f : X → ℂ} {W : Set X} (hW : IsOpen W)
    (hf : MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) f W) {y : X} (hy : y ∈ W) :
    ContMDiffAt 𝓘(ℝ, Cn n) 𝓘(ℝ, ℂ) ∞ f y := by
  have : IsManifold 𝓘(ℂ, Cn n) 1 X := IsManifold.of_le (n := ∞) (by simp)
  let e := chartAt (Cn n) y
  have hey : e y ∈ e.target ∩ e.symm ⁻¹' W := by
    refine ⟨mem_chart_target _ y, ?_⟩
    rw [mem_preimage, e.left_inv (mem_chart_source _ y)]
    exact hy
  have ho : IsOpen (e.target ∩ e.symm ⁻¹' W) := e.isOpen_inter_preimage_symm hW
  have h1 : DifferentiableOn ℂ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' W) := by
    rw [← mdifferentiableOn_iff_differentiableOn]
    exact hf.comp ((mdifferentiableOn_atlas_symm (chart_mem_atlas (Cn n) y)).mono
      inter_subset_left) fun z hz ↦ hz.2
  have h2 : ContDiffAt ℝ ∞ (f ∘ e.symm) (e y) :=
    (contDiffOn_real_of_differentiableOn ho h1).contDiffAt (ho.mem_nhds hey)
  rw [contMDiffAt_iff]
  refine ⟨((hf.continuousOn).continuousAt (hW.mem_nhds hy)), ?_⟩
  simpa [e] using h2.contDiffWithinAt

section Bundle

variable [TopologicalSpace X] [ChartedSpace (Cn n) X]

namespace HermitianLineBundle

/-- The scalar product of the values of two families that satisfy the transition rule, in the
frame of any index. -/
theorem val_mul_conj_val_of_trans (E : HermitianLineBundle n X) {s t : E.ι → X → ℂ}
    (hs : ∀ i j, ∀ x ∈ E.U i ∩ E.U j, s i x = E.g i j x * s j x)
    (ht : ∀ i j, ∀ x ∈ E.U i ∩ E.U j, t i x = E.g i j x * t j x) {i : E.ι} {x : X}
    (hx : x ∈ E.U i) :
    E.val s x * conj (E.val t x) = s i x * conj (t i x) * Real.exp (-E.φ i x) := by
  have hj : x ∈ E.U (E.idx x) := (E.exists_mem_U x).choose_spec
  have h : x ∈ E.U (E.idx x) ∩ E.U i := ⟨hj, hx⟩
  have hn : ‖E.g (E.idx x) i x‖ ≠ 0 := by simpa using E.g_ne_zero h
  have hφ : Real.exp (E.φ (E.idx x) x) =
      Real.exp (E.φ i x) * Complex.normSq (E.g (E.idx x) i x) := by
    rw [Complex.normSq_eq_norm_sq, ← Real.exp_log (show 0 < ‖E.g (E.idx x) i x‖ ^ 2 by positivity),
      ← Real.exp_add, ← E.φ_sub _ _ x h]
    ring_nf
  have he : Complex.normSq (E.g (E.idx x) i x) * (Real.exp (-E.φ (E.idx x) x / 2) *
      Real.exp (-E.φ (E.idx x) x / 2)) = Real.exp (-E.φ i x) := by
    have h0 : Complex.normSq (E.g (E.idx x) i x) ≠ 0 := by simpa using E.g_ne_zero h
    rw [← Real.exp_add, show -E.φ (E.idx x) x / 2 + -E.φ (E.idx x) x / 2 = -E.φ (E.idx x) x by ring,
      Real.exp_neg, Real.exp_neg, hφ]
    field_simp
  unfold val
  rw [hs _ i x h, ht _ i x h, ← he]
  push_cast [← Complex.mul_conj]
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_div₀, map_neg, map_ofNat]
  ring

/-- The product `⟨s, t⟩` of two families with the transition rule is continuous. -/
theorem continuous_val_mul_conj (E : HermitianLineBundle n X)
    {s t : E.ι → X → ℂ} (hs : ∀ i j, ∀ x ∈ E.U i ∩ E.U j, s i x = E.g i j x * s j x)
    (ht : ∀ i j, ∀ x ∈ E.U i ∩ E.U j, t i x = E.g i j x * t j x)
    (hsc : ∀ i, ContinuousOn (s i) (E.U i)) (htc : ∀ i, ContinuousOn (t i) (E.U i)) :
    Continuous fun x ↦ E.val s x * conj (E.val t x) := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  obtain ⟨i, hi⟩ := E.exists_mem_U y
  have hn := (E.isOpen_U i).mem_nhds hi
  have heq : (fun x ↦ E.val s x * conj (E.val t x)) =ᶠ[𝓝 y]
      fun x ↦ s i x * conj (t i x) * Real.exp (-E.φ i x) := by
    filter_upwards [hn] with w hw
    exact E.val_mul_conj_val_of_trans hs ht hw
  refine ContinuousAt.congr ?_ heq.symm
  refine (((hsc i).continuousAt hn).mul (Complex.continuous_conj.continuousAt.comp
    ((htc i).continuousAt hn))).mul ?_
  exact Complex.continuous_ofReal.continuousAt.comp (Real.continuous_exp.continuousAt.comp
    ((E.contMDiffOn_φ i).continuousOn.continuousAt hn).neg)

/-- The family of local functions given by the function `f` in the frame of index `i`. -/
def extendFrame (E : HermitianLineBundle n X) (i : E.ι) (f : X → ℂ) : E.ι → X → ℂ :=
  open Classical in fun l y ↦ if y ∈ E.U l ∩ E.U i then E.g l i y * f y else 0

/-- In the frame of index `i`, the family `extendFrame i f` is `f`. -/
theorem extendFrame_self (E : HermitianLineBundle n X) {i : E.ι} {f : X → ℂ} {y : X}
    (hy : y ∈ E.U i) : E.extendFrame i f i y = f y := by
  rw [extendFrame, ite_eq_left ⟨hy, hy⟩, E.g_self i y hy, one_mul]

/-- The family `extendFrame i f` satisfies the transition rule. -/
theorem extendFrame_trans (E : HermitianLineBundle n X) {i : E.ι} {f : X → ℂ} (l m : E.ι)
    (y : X) (hy : y ∈ E.U l ∩ E.U m) :
    E.extendFrame i f l y = E.g l m y * E.extendFrame i f m y := by
  unfold extendFrame
  by_cases h : y ∈ E.U i
  · rw [ite_eq_left ⟨hy.1, h⟩, ite_eq_left ⟨hy.2, h⟩, ← mul_assoc, E.g_mul l m i y ⟨hy, h⟩]
  · rw [ite_eq_right (fun c ↦ h c.2), ite_eq_right (fun c ↦ h c.2), mul_zero]

/-- The family `extendFrame i f` vanishes where `f` does. -/
theorem val_extendFrame_eq_zero (E : HermitianLineBundle n X) {i : E.ι} {f : X → ℂ} {y : X}
    (hf : f y = 0) : E.val (E.extendFrame i f) y = 0 := by
  simp [val, extendFrame, hf]

end HermitianLineBundle

end Bundle

open HermitianLineBundle

/-- A smooth function that is supported in a compact subset of `U i` gives a smooth section. -/
theorem HermitianLineBundle.isSmoothSection_extendFrame {X : Type*} [MetricSpace X]
    [ChartedSpace (Cn n) X] [IsManifold 𝓘(ℂ, Cn n) ∞ X]
    (E : HermitianLineBundle n X) {i : E.ι} {f : X → ℂ}
    (hf : ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ, ℂ) ∞ f) {C : Set X} (hC : IsCompact C) (hCU : C ⊆ E.U i)
    (h0 : ∀ y ∉ C, f y = 0) : E.IsSmoothSection (E.extendFrame i f) := by
  refine ⟨fun l y hy ↦ ?_,
    fun l m y hy ↦ E.extendFrame_trans l m y hy⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases h : y ∈ E.U i
  · have hW : IsOpen (E.U l ∩ E.U i) := (E.isOpen_U l).inter (E.isOpen_U i)
    have heq : E.extendFrame i f l =ᶠ[𝓝 y] fun z ↦ E.g l i z * f z := by
      filter_upwards [hW.mem_nhds ⟨hy, h⟩] with z hz
      rw [extendFrame, ite_eq_left hz]
    have hg : ContMDiffAt 𝓘(ℝ, Cn n) 𝓘(ℝ, ℂ) ∞ (E.g l i) y :=
      contMDiffAt_restrictScalars_of_mdifferentiableOn hW (E.mdifferentiableOn_g l i) ⟨hy, h⟩
    have hm := (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ) (n := ∞)).contDiffAt.comp_contMDiffAt
      (hg.prodMk_space (hf y))
    exact hm.congr_of_eventuallyEq heq
  · have heq : E.extendFrame i f l =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun c ↦ h (hCU c)] with z hz
      simp [extendFrame, h0 z hz]
    exact contMDiffAt_const.congr_of_eventuallyEq heq


end FM
