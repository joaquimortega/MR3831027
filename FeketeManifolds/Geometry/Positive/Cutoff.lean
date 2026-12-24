/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Positive.Basic
public import FeketeManifolds.Model.Defs
public import FeketeManifolds.Fock.Basic

/-!
# Cut-off functions, Gaussian integrals and the integral formula of a local model

Local lemmas in the scaled coordinate `w = √k z` that are used to approximate holomorphic
functions by sections: the cut-off `χ`, the smooth function `χ(√k z) f(√k z) m(z)` and the
integral of `‖∂̄‖²` of it, the moments of the Gaussian, and the integrals over `T₀ x '' s`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology ComplexConjugate

namespace FM

variable {n : ℕ}

/-! ## The cut-off -/

variable (n) in
/-- A smooth function on `ℂⁿ` that is `1` on the ball of radius `1/2` and `0` outside the unit
ball. -/
def bump₁ : ContDiffBump (0 : Cn n) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The cut-off `χ(w)` at the radius `M`. -/
def cutoff (M : ℝ) (w : Cn n) : ℝ := bump₁ n (M⁻¹ • w)

/-- The cut-off is nonnegative. -/
theorem cutoff_nonneg (M : ℝ) (w : Cn n) : 0 ≤ cutoff M w := (bump₁ n).nonneg

/-- The cut-off is at most one. -/
theorem cutoff_le_one (M : ℝ) (w : Cn n) : cutoff M w ≤ 1 := (bump₁ n).le_one

/-- The cut-off is smooth. -/
theorem contDiff_cutoff (M : ℝ) : ContDiff ℝ ∞ (cutoff (n := n) M) :=
  (bump₁ n).contDiff.comp (contDiff_id.const_smul M⁻¹)

/-- The cut-off is one on the ball of radius `M / 2`. -/
theorem cutoff_eq_one {M : ℝ} (hM : 0 < M) {w : Cn n} (hw : ‖w‖ ≤ M / 2) : cutoff M w = 1 := by
  refine (bump₁ n).one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hM.le, inv_mul_le_iff₀ hM]
  change ‖w‖ ≤ M * (1 / 2)
  linarith

/-- The cut-off vanishes outside the ball of radius `M`. -/
theorem cutoff_eq_zero {M : ℝ} (hM : 0 < M) {w : Cn n} (hw : M ≤ ‖w‖) : cutoff M w = 0 := by
  refine (bump₁ n).zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hM.le]
  change (1 : ℝ) ≤ M⁻¹ * ‖w‖
  rwa [le_inv_mul_iff₀ hM, mul_one]

variable (n) in
/-- The derivative of the cut-off is `O(1/M)`. -/
theorem exists_fderiv_cutoff_le : ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ w : Cn n,
    ‖fderiv ℝ (cutoff M) w‖ ≤ C / M := by
  have hc : HasCompactSupport (fderiv ℝ (bump₁ n : Cn n → ℝ)) :=
    (bump₁ n).hasCompactSupport.fderiv ℝ
  have h1 : ContDiff ℝ ∞ (bump₁ n : Cn n → ℝ) := (bump₁ n).contDiff
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous (h1.continuous_fderiv (by simp))
  refine ⟨max C 1, by positivity, fun M hM w ↦ ?_⟩
  have h2 : HasFDerivAt (cutoff (n := n) M)
      ((fderiv ℝ (bump₁ n : Cn n → ℝ) (M⁻¹ • w)).comp (M⁻¹ • ContinuousLinearMap.id ℝ (Cn n)))
      w := ((h1.differentiable (by simp) _).hasFDerivAt.comp w
    ((hasFDerivAt_id w).const_smul M⁻¹) :)
  rw [h2.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul,
    norm_inv, Real.norm_of_nonneg hM.le, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((hC _).trans (le_max_left _ _)) hM.le

/-- The cut-off is Lipschitz with constant `O(1/M)`. -/
theorem abs_cutoff_sub_le {C M : ℝ} (hC : ∀ w : Cn n, ‖fderiv ℝ (cutoff M) w‖ ≤ C / M)
    (w w' : Cn n) : |cutoff M w - cutoff M w'| ≤ C / M * dist w w' := by
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := cutoff (n := n) M)
    (C := C / M) (fun z _ ↦ (contDiff_cutoff M).differentiable (by simp) z) (fun z _ ↦ hC z)
    (mem_univ w') (mem_univ w)
  rwa [Real.norm_eq_abs, ← dist_eq_norm w] at h

/-! ## The cut-off function times a holomorphic function -/

/-- The function `χ(√k z) f(√k z) m(z)` of the coordinate `z`. -/
def cutFun (M : ℝ) (k : ℕ) (f m : Cn n → ℂ) (z : Cn n) : ℂ :=
  cutoff M (√k • z) * f (√k • z) * m z

/-- The cut-off function vanishes if `√k z` is outside the ball of radius `M`. -/
theorem cutFun_eq_zero {M : ℝ} (hM : 0 < M) {k : ℕ} {f m : Cn n → ℂ} {z : Cn n}
    (hz : M ≤ ‖√k • z‖) : cutFun M k f m z = 0 := by
  simp [cutFun, cutoff_eq_zero hM hz]

/-- The norm of a dilation by `√k`. -/
private theorem norm_sqrt_smul (k : ℕ) (z : Cn n) : ‖√k • z‖ = √k * ‖z‖ := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- `χ(√k z) f(√k z) m(z)` is smooth if `f` and `m` are holomorphic near the support. -/
theorem contDiff_cutFun {M r : ℝ} (hM : 0 < M) {k : ℕ} (hk : 0 < √(k : ℝ)) (hMr : M < √k * r)
    {f m : Cn n → ℂ} (hf : DifferentiableOn ℂ f (ball 0 (2 * M)))
    (hm : DifferentiableOn ℂ m (ball 0 r)) : ContDiff ℝ ∞ (cutFun M k f m) := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  obtain ⟨M', hMM', hM'⟩ := exists_between (lt_min (show M < 2 * M by linarith) hMr)
  have hM'2 : M' < 2 * M := hM'.trans_le (min_le_left _ _)
  have hM'r : M' < √k * r := hM'.trans_le (min_le_right _ _)
  by_cases hz : ‖√k • z‖ < M'
  · have h1 : √k • z ∈ ball (0 : Cn n) (2 * M) := mem_ball_zero_iff.2 (hz.trans hM'2)
    have h2 : z ∈ ball (0 : Cn n) r := by
      rw [mem_ball_zero_iff]
      rw [norm_sqrt_smul] at hz
      exact lt_of_mul_lt_mul_left (hz.trans hM'r) hk.le
    have hs : ContDiff ℝ ∞ fun z : Cn n ↦ √(k : ℝ) • z := contDiff_id.const_smul _
    have hfa : ContDiffAt ℝ ∞ (fun z ↦ f (√k • z)) z :=
      ((contDiffOn_real_of_differentiableOn isOpen_ball hf).contDiffAt
        (isOpen_ball.mem_nhds h1)).comp z hs.contDiffAt
    have hma : ContDiffAt ℝ ∞ m z :=
      (contDiffOn_real_of_differentiableOn isOpen_ball hm).contDiffAt (isOpen_ball.mem_nhds h2)
    exact ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_cutoff M).comp hs)).contDiffAt.mul hfa).mul hma
  · have h : cutFun M k f m =ᶠ[𝓝 z] fun _ ↦ 0 := by
      have ho : IsOpen {u : Cn n | M < ‖√k • u‖} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [ho.mem_nhds (hMM'.trans_le (not_lt.1 hz))] with u hu
      exact cutFun_eq_zero hM (le_of_lt hu)
    exact contDiffAt_const.congr_of_eventuallyEq h

/-- `∂̄` of `χ(√k z) f(√k z) m(z)`: only the cut-off contributes. -/
theorem norm_conjWirtingerDeriv_cutFun_le {M r C : ℝ} (hM : 0 < M) {k : ℕ} {f m : Cn n → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 (2 * M))) (hm : DifferentiableOn ℂ m (ball 0 r))
    (hC : ∀ w : Cn n, ‖fderiv ℝ (cutoff M) w‖ ≤ C / M) {z : Cn n} (hz : z ∈ ball (0 : Cn n) r)
    (hzM : ‖√k • z‖ ≤ M) :
    ‖conjWirtingerDeriv (cutFun M k f m) z‖ ≤ √k * (C / M) * (‖f (√k • z)‖ * ‖m z‖) := by
  have hs : HasFDerivAt (fun z : Cn n ↦ √(k : ℝ) • z)
      (√(k : ℝ) • ContinuousLinearMap.id ℝ (Cn n)) z :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul (√(k : ℝ)) :)
  have h1 : √k • z ∈ ball (0 : Cn n) (2 * M) := mem_ball_zero_iff.2 (by linarith)
  have hg : DifferentiableAt ℂ (fun z ↦ f (√k • z) * m z) z := by
    refine DifferentiableAt.mul ?_ (hm.differentiableAt (isOpen_ball.mem_nhds hz))
    refine (hf.differentiableAt (isOpen_ball.mem_nhds h1)).comp z ?_
    have h2 : DifferentiableAt ℂ (fun z : Cn n ↦ (√(k : ℝ) : ℂ) • z) z := by fun_prop
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ (Complex.coe_smul _ _).symm)
  have hχ : HasFDerivAt (fun z : Cn n ↦ (cutoff M (√k • z) : ℂ))
      (Complex.ofRealCLM.comp ((fderiv ℝ (cutoff M) (√k • z)).comp
        (√(k : ℝ) • ContinuousLinearMap.id ℝ (Cn n)))) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z
      (((contDiff_cutoff M).differentiable (by simp) _).hasFDerivAt.comp z hs)
  have heq : cutFun M k f m = fun z ↦ (f (√k • z) * m z) * (cutoff M (√k • z) : ℂ) := by
    funext u
    simp only [cutFun]
    ring
  rw [heq, norm_conjWirtingerDeriv_holomorphic_mul hg hχ.differentiableAt, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hC0 : 0 ≤ C / M := (norm_nonneg _).trans (hC 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine (norm_conjWirtingerDeriv_apply_le _ _ v).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  rw [hχ.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply, Complex.norm_real, map_smul,
    norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg (k : ℝ))]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))) (Real.sqrt_nonneg _)

/-- `∂̄` of `χ(√k z) f(√k z) m(z)` vanishes where the cut-off is locally constant. -/
theorem conjWirtingerDeriv_cutFun_eq_zero {M r : ℝ} (hM : 0 < M) {k : ℕ} {f m : Cn n → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 (2 * M))) (hm : DifferentiableOn ℂ m (ball 0 r))
    {z : Cn n} (hz : z ∈ ball (0 : Cn n) r) (hzM : ‖√k • z‖ < M / 2 ∨ M < ‖√k • z‖) :
    conjWirtingerDeriv (cutFun M k f m) z = 0 := by
  have hc : Continuous fun u : Cn n ↦ ‖√(k : ℝ) • u‖ := by fun_prop
  rcases hzM with h | h
  · have heq : cutFun M k f m =ᶠ[𝓝 z] fun u ↦ f (√k • u) * m u := by
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with u hu
      rw [cutFun, cutoff_eq_one hM (le_of_lt hu), Complex.ofReal_one, one_mul]
    rw [heq.conjWirtingerDeriv_eq]
    refine conjWirtingerDeriv_eq_zero_of_holomorphic (DifferentiableAt.mul ?_
      (hm.differentiableAt (isOpen_ball.mem_nhds hz)))
    have h1 : √k • z ∈ ball (0 : Cn n) (2 * M) :=
      mem_ball_zero_iff.2 (h.trans (by linarith))
    refine (hf.differentiableAt (isOpen_ball.mem_nhds h1)).comp z ?_
    have h2 : DifferentiableAt ℂ (fun z : Cn n ↦ (√(k : ℝ) : ℂ) • z) z := by fun_prop
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ (Complex.coe_smul _ _).symm)
  · refine conjWirtingerDeriv_eq_zero_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with u hu
    exact cutFun_eq_zero hM (le_of_lt hu)

/-! ## Scaling and Gaussian integrals -/

/-- The change of variables `w = √k z`. -/
theorem setIntegral_ball_comp_sqrt {k : ℕ} (hk : 0 < √(k : ℝ)) (r : ℝ) (F : Cn n → ℝ) :
    ∫ z in ball (0 : Cn n) r, F (√k • z) =
      ((k : ℝ) ^ n)⁻¹ * ∫ w in ball (0 : Cn n) (√k * r), F w := by
  rw [Measure.setIntegral_comp_smul_of_pos volume F _ hk, finrank_real_of_complex,
    finrank_euclideanSpace_fin, smul_eq_mul, pow_mul, Real.sq_sqrt (Nat.cast_nonneg k),
    _root_.smul_ball hk.ne', smul_zero, Real.norm_of_nonneg hk.le]

variable (n) in
/-- The moments of the Gaussian are finite. -/
theorem integrable_pow_norm_mul_exp (m : ℕ) :
    Integrable fun w : Cn n ↦ ‖w‖ ^ m * Real.exp (-‖w‖ ^ 2) := by
  refine Integrable.mono' ((integrable_exp_neg_mul_sq_norm (n := n) one_half_pos).const_mul
    ((m.factorial : ℝ) * 2 ^ m * Real.exp (1 / 2))) (by fun_prop) (Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖w‖ ≤ 1 + ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖w‖ - 1), norm_nonneg w]
  have h2 := Real.pow_div_factorial_le_exp ((1 + ‖w‖ ^ 2) / 2) (by positivity) m
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h2
  have h3 : ‖w‖ ^ m ≤ (m.factorial : ℝ) * 2 ^ m * Real.exp ((1 + ‖w‖ ^ 2) / 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 m).trans (h2.trans_eq ?_)
    ring
  refine (mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc, mul_assoc _ (Real.exp (1 / 2)), ← Real.exp_add, ← Real.exp_add]
  ring_nf

/-! ## The integral formula of a local model -/

namespace LocalModel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {S : SectionSystem X}
  {V : Measure X} {P : Set X} (𝓜 : LocalModel S V n P)

/-- The integral over `T₀ x '' s`, in the coordinate. -/
theorem setIntegral_image {x : X} (hx : x ∈ P) {s : Set (Cn n)} (hs : IsOpen s)
    (hsr : s ⊆ ball 0 𝓜.r₀) {g : X → ℝ} (hg : Continuous g) :
    ∫ y in 𝓜.T₀ x '' s, g y ∂V = ∫ z in s, 𝓜.J₀ x z * g (𝓜.T₀ x z) := by
  have hT : ContinuousOn (𝓜.T₀ x) s := (𝓜.continuousOn_T₀ hx).mono hsr
  have hTm : AEMeasurable (𝓜.T₀ x) (volume.restrict s) := hT.aemeasurable hs.measurableSet
  have hJ : ContinuousOn (𝓜.J₀ x) s := (𝓜.continuousOn_J x hx).mono hsr
  have hJm : AEMeasurable (fun z ↦ ENNReal.ofReal (𝓜.J₀ x z)) (volume.restrict s) :=
    (hJ.aemeasurable hs.measurableSet).ennreal_ofReal
  set ν := (volume.restrict s).withDensity fun z ↦ ENNReal.ofReal (𝓜.J₀ x z) with hν
  have hTν : AEMeasurable (𝓜.T₀ x) ν := hTm.mono_ac (withDensity_absolutelyContinuous _ _)
  have hmap : V.restrict (𝓜.T₀ x '' s) = ν.map (𝓜.T₀ x) := by
    refine Measure.ext fun U hU ↦ ?_
    have hmeas : MeasurableSet (s ∩ 𝓜.T₀ x ⁻¹' U) := by
      have h1 : Measurable (s.domRestrict (𝓜.T₀ x)) := hT.domRestrict.measurable
      have h2 := hs.measurableSet.subtype_image (h1 hU)
      have h3 : s ∩ 𝓜.T₀ x ⁻¹' U = Subtype.val '' (s.domRestrict (𝓜.T₀ x) ⁻¹' U) := by
        ext z
        simp [domRestrict_apply, and_comm]
      rw [h3]
      exact h2
    have himg : U ∩ 𝓜.T₀ x '' s = 𝓜.T₀ x '' (s ∩ 𝓜.T₀ x ⁻¹' U) := by
      rw [image_inter_preimage, inter_comm]
    rw [Measure.restrict_apply hU, himg,
      (𝓜.volume_image x hx _ (inter_subset_left.trans hsr) hmeas).2,
      Measure.map_apply_of_aemeasurable hTν hU, hν, withDensity_apply',
      Measure.restrict_restrict' hs.measurableSet, inter_comm]
  rw [hmap, integral_map hTν hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hJm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun hs.measurableSet fun z hz ↦ ?_
  have h0 : 0 ≤ 𝓜.J₀ x z :=
    (inv_nonneg.2 (zero_le_one.trans 𝓜.one_le_C)).trans (𝓜.J_mem x hx z (hsr hz)).1
  simp only [smul_eq_mul, ENNReal.toReal_ofReal h0]

/-- The integral in the coordinate is controlled by the integral over `X`. -/
theorem setIntegral_comp_le [CompactSpace X] [IsFiniteMeasure V] {x : X} (hx : x ∈ P)
    {s : Set (Cn n)} (hs : IsOpen s) (hsr : s ⊆ ball 0 𝓜.r₀) {g : X → ℝ} (hg : Continuous g)
    (hg0 : ∀ y, 0 ≤ g y) (hint : IntegrableOn (fun z ↦ g (𝓜.T₀ x z)) s) :
    ∫ z in s, g (𝓜.T₀ x z) ≤ 𝓜.C * ∫ y, g y ∂V := by
  have hC : 0 < 𝓜.C := zero_lt_one.trans_le 𝓜.one_le_C
  have h1 : ∫ z in s, 𝓜.C⁻¹ * g (𝓜.T₀ x z) ≤ ∫ y in 𝓜.T₀ x '' s, g y ∂V := by
    rw [𝓜.setIntegral_image hx hs hsr hg]
    refine setIntegral_mono_on (hint.const_mul _) ?_ hs.measurableSet fun z hz ↦
      mul_le_mul_of_nonneg_right (𝓜.J_mem x hx z (hsr hz)).1 (hg0 _)
    refine Integrable.mono' (hint.const_mul 𝓜.C) ?_ ?_
    · exact (((𝓜.continuousOn_J x hx).mono hsr).mul (hg.comp_continuousOn
        ((𝓜.continuousOn_T₀ hx).mono hsr))).aestronglyMeasurable hs.measurableSet
    · refine (ae_restrict_iff' hs.measurableSet).2 (Eventually.of_forall fun z hz ↦ ?_)
      have hJ := 𝓜.J_mem x hx z (hsr hz)
      have hJ0 : 0 ≤ 𝓜.J₀ x z := (inv_nonneg.2 hC.le).trans hJ.1
      rw [Real.norm_of_nonneg (mul_nonneg hJ0 (hg0 _))]
      exact mul_le_mul_of_nonneg_right hJ.2.1 (hg0 _)
  rw [integral_const_mul, inv_mul_le_iff₀ hC] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall hg0)) hC.le)

end LocalModel

end FM
