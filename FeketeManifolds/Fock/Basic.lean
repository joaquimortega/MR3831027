/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Fock.Defs
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import AnalysisToolkit.Sequences.Separated

/-!
# Basic estimates in the Bargmann–Fock space, and weak limits of separated sets

`fockShift a` is the translation by `a` that preserves the norm; most estimates are proved at the
origin and translated.

## Implementation notes

* The mean value property on balls of `ℂⁿ` is obtained from the one-variable one by invariance of
  the Lebesgue measure under the rotations `w ↦ e^{iθ} w`; applied to `F²` it gives the sub-mean
  value inequality.
* The reproducing formula is obtained by integrating the mean value property over the radius, since
  `e^{-|w|²} = ∫_{|w|}^∞ 2 s e^{-s²} ds`.
* For normal families, the limit exists along the ultrafilter by compactness and is uniform on balls
  by the Cauchy estimate; its holomorphy is Montel's theorem for a sequence taken from the family.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology ComplexConjugate

namespace FM

variable {n : ℕ}

/-! ## Translations -/

/-- The translation by `a` that preserves the norm of `BF²`. -/
@[expose] noncomputable def fockShift (a : Cn n) (f : Cn n → ℂ) : Cn n → ℂ :=
  fun w ↦ f (w + a) * Complex.exp (-inner ℂ a w - (‖a‖ ^ 2 / 2 : ℝ))

/-- The value of a translate at the origin. -/
theorem fockShift_zero (a : Cn n) (f : Cn n → ℂ) :
    fockShift a f 0 = f a * Real.exp (-‖a‖ ^ 2 / 2) := by
  simp [fockShift, neg_div]

/-- Pointwise, the translation preserves the weighted modulus. -/
theorem norm_fockShift_sq (a : Cn n) (f : Cn n → ℂ) (w : Cn n) :
    ‖fockShift a f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) =
      ‖f (w + a)‖ ^ 2 * Real.exp (-‖w + a‖ ^ 2) := by
  have h : ‖w + a‖ ^ 2 = ‖w‖ ^ 2 + 2 * (inner ℂ a w).re + ‖a‖ ^ 2 := by
    rw [add_comm w a, norm_add_sq (𝕜 := ℂ)]
    simp only [RCLike.re_to_complex]
    ring
  rw [fockShift, norm_mul, Complex.norm_exp, mul_pow, mul_assoc, ← Real.exp_natCast_mul,
    ← Real.exp_add, h]
  congr 2
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
  push_cast
  ring

/-- Translates of holomorphic functions are holomorphic. -/
theorem _root_.DifferentiableOn.fockShift {f : Cn n → ℂ} {U V : Set (Cn n)} {a : Cn n}
    (hf : DifferentiableOn ℂ f U) (h : MapsTo (· + a) V U) :
    DifferentiableOn ℂ (fockShift a f) V := by
  refine (hf.comp (differentiable_id.add_const a).differentiableOn h).mul
    (Differentiable.differentiableOn ?_)
  exact (((innerSL ℂ a).differentiable.neg).sub_const _).cexp

/-- Translates of entire functions are entire. -/
theorem _root_.Differentiable.fockShift {f : Cn n → ℂ} (hf : Differentiable ℂ f) (a : Cn n) :
    Differentiable ℂ (fockShift a f) :=
  differentiableOn_univ.1 (hf.differentiableOn.fockShift (mapsTo_univ _ _))

/-- The translation preserves the norm of `BF²`. -/
theorem fockSq_fockShift (a : Cn n) (f : Cn n → ℂ) : fockSq (fockShift a f) = fockSq f := by
  simp only [fockSq, norm_fockShift_sq]
  exact lintegral_add_right_eq_self
    (fun z ↦ ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2))) a

/-! ## Mean values -/

/-- Multiplication by a complex number of modulus one, as a real linear isometry. -/
@[expose] noncomputable def rotation {a : ℂ} (ha : ‖a‖ = 1) : Cn n ≃ₗᵢ[ℝ] Cn n where
  toFun w := a • w
  invFun w := a⁻¹ • w
  left_inv w := by
    have : a ≠ 0 := norm_ne_zero_iff.1 (ha ▸ one_ne_zero)
    simp [this]
  right_inv w := by
    have : a ≠ 0 := norm_ne_zero_iff.1 (ha ▸ one_ne_zero)
    simp [this]
  map_add' := smul_add a
  map_smul' t w := smul_comm a t w
  norm_map' w := by
    change ‖a • w‖ = ‖w‖
    rw [norm_smul, ha, one_mul]

/-- The integral over a ball centred at `0` is invariant under the rotations. -/
theorem setIntegral_ball_rotation {a : ℂ} (ha : ‖a‖ = 1) (f : Cn n → ℂ) (r : ℝ) :
    ∫ w in ball (0 : Cn n) r, f (a • w) = ∫ w in ball (0 : Cn n) r, f w := by
  have h := (rotation (n := n) ha).measurePreserving
  have hpre : (rotation (n := n) ha) ⁻¹' ball 0 r = ball 0 r := by
    ext w
    simp [rotation, norm_smul, ha]
  have := h.setIntegral_preimage_emb
    (rotation (n := n) ha).toHomeomorph.measurableEmbedding f (ball 0 r)
  rwa [hpre] at this

/-- The mean value property on balls, by invariance of the measure under rotations. -/
theorem setIntegral_ball_eq_smul {F : Cn n → ℂ} {r s : ℝ} (hsr : s < r)
    (hF : DifferentiableOn ℂ F (ball 0 r)) :
    ∫ w in ball (0 : Cn n) s, F w = volume.real (ball (0 : Cn n) s) • F 0 := by
  have hsub : closedBall (0 : Cn n) s ⊆ ball 0 r := closedBall_subset_ball hsr
  have hmem : ∀ θ : ℝ, ∀ w ∈ closedBall (0 : Cn n) s,
      circleMap 0 1 θ • w ∈ closedBall (0 : Cn n) s := fun θ w hw ↦ by
    simpa [norm_smul] using hw
  have hrot : ∀ θ : ℝ,
      ∫ w in ball (0 : Cn n) s, F (circleMap 0 1 θ • w) = ∫ w in ball (0 : Cn n) s, F w :=
    fun θ ↦ setIntegral_ball_rotation (by simp) F s
  have hint : Integrable (Function.uncurry fun (θ : ℝ) (w : Cn n) ↦ F (circleMap 0 1 θ • w))
      ((volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict (ball 0 s))) := by
    have hcont : ContinuousOn (fun q : ℝ × Cn n ↦ F (circleMap 0 1 q.1 • q.2))
        (Icc 0 (2 * Real.pi) ×ˢ closedBall 0 s) :=
      hF.continuousOn.comp (((continuous_circleMap 0 1).comp continuous_fst).smul
        continuous_snd).continuousOn fun q hq ↦ hsub (hmem q.1 q.2 hq.2)
    have := hcont.integrableOn_compact (μ := volume.prod volume)
      (isCompact_Icc.prod (isCompact_closedBall _ _))
    rw [Measure.prod_restrict]
    exact this.mono_set (prod_mono Ioc_subset_Icc_self ball_subset_closedBall)
  have hcirc : ∀ w ∈ ball (0 : Cn n) s,
      ∫ θ in Ioc 0 (2 * Real.pi), F (circleMap 0 1 θ • w) = (2 * Real.pi) • F 0 := by
    intro w hw
    have hd : DiffContOnCl ℂ (fun t : ℂ ↦ F (t • w)) (ball 0 |1|) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [abs_one, closure_ball _ one_ne_zero]
      refine hF.comp (differentiable_id.smul_const w).differentiableOn fun t ht ↦ hsub ?_
      rw [mem_closedBall_zero_iff] at ht ⊢
      change ‖t • w‖ ≤ s
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans
        (mem_ball_zero_iff.1 hw).le
    have h := hd.circleAverage
    rw [Real.circleAverage_def, zero_smul] at h
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le, ← h,
      smul_inv_smul₀ Real.two_pi_pos.ne']
  have h := integral_integral_swap hint
  rw [setIntegral_congr_fun measurableSet_ball hcirc, setIntegral_const] at h
  simp only [hrot, setIntegral_const, Real.volume_real_Ioc_of_le Real.two_pi_pos.le,
    sub_zero] at h
  rw [smul_comm] at h
  exact smul_right_injective ℂ Real.two_pi_pos.ne' h

/-- The sub-mean value property for the weight `e^{-|z|²}`. -/
theorem exists_norm_sq_le_setLIntegral {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Cn n → ℂ) (a : Cn n), DifferentiableOn ℂ f (ball a r) →
      ENNReal.ofReal (‖f a‖ ^ 2 * Real.exp (-‖a‖ ^ 2)) ≤ ENNReal.ofReal C *
        ∫⁻ z in ball a r, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) := by
  have hr2 : 0 < r / 2 := half_pos hr
  have hV : 0 < volume.real (ball (0 : Cn n) (r / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hr2).ne' measure_ball_lt_top.ne
  refine ⟨Real.exp ((r / 2) ^ 2) / volume.real (ball (0 : Cn n) (r / 2)),
    div_pos (Real.exp_pos _) hV, fun f a hf ↦ ?_⟩
  set F := fockShift a f with hF
  have hFd : DifferentiableOn ℂ F (ball 0 r) := hf.fockShift fun w hw ↦ by simpa using hw
  have hmv := setIntegral_ball_eq_smul (F := fun w ↦ F w ^ 2) (half_lt_self hr) (hFd.pow 2)
  have hint : IntegrableOn (fun w ↦ ‖F w‖ ^ 2) (ball 0 (r / 2)) :=
    (((hFd.continuousOn.mono (closedBall_subset_ball (half_lt_self hr))).norm.pow 2
      ).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have h1 : volume.real (ball (0 : Cn n) (r / 2)) * ‖F 0‖ ^ 2 ≤
      ∫ w in ball (0 : Cn n) (r / 2), ‖F w‖ ^ 2 := by
    have := norm_integral_le_integral_norm (μ := volume.restrict (ball (0 : Cn n) (r / 2)))
      (fun w ↦ F w ^ 2)
    rw [hmv, norm_smul, Real.norm_of_nonneg hV.le] at this
    simpa only [norm_pow] using this
  have h2 : ENNReal.ofReal (∫ w in ball (0 : Cn n) (r / 2), ‖F w‖ ^ 2) ≤
      ENNReal.ofReal (Real.exp ((r / 2) ^ 2)) *
        ∫⁻ z in ball a r, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    have hstep : ∀ w ∈ ball (0 : Cn n) (r / 2), ENNReal.ofReal (‖F w‖ ^ 2) ≤
        ENNReal.ofReal (Real.exp ((r / 2) ^ 2)) *
          ENNReal.ofReal (‖f (w + a)‖ ^ 2 * Real.exp (-‖w + a‖ ^ 2)) := by
      intro w hw
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← norm_fockShift_sq, ← hF]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_left_comm, ← Real.exp_add]
      refine le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp ?_)
      have := pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.1 hw).le 2
      linarith
    refine (setLIntegral_mono' measurableSet_ball hstep).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right ?_ _
    have h := (measurePreserving_add_right (volume : Measure (Cn n)) a
      ).setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight a).measurableEmbedding
      (fun z ↦ ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2))) (ball a (r / 2))
    have hpre : (· + a) ⁻¹' ball a (r / 2) = ball (0 : Cn n) (r / 2) := by
      ext w
      simp
    rw [hpre] at h
    rw [h]
    exact lintegral_mono_set (ball_subset_ball (half_le_self hr.le))
  have h0 : ‖F 0‖ ^ 2 = ‖f a‖ ^ 2 * Real.exp (-‖a‖ ^ 2) := by
    have := norm_fockShift_sq a f 0
    simpa [hF] using this
  rw [← h0, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hV.le), mul_assoc]
  refine le_trans ?_ (mul_le_mul_right h2 _)
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hV.le)]
  exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hV).2 h1)

/-- In a separated set the points in a bounded region are finitely many. -/
theorem IsSep.finite_inter_closedBall {δ : ℝ} (hδ : 0 < δ) {Γ : Set (Cn n)} (h : IsSep δ Γ)
    (M : ℝ) : (Γ ∩ closedBall 0 M).Finite :=
  AnalysisToolkit.IsSeparatedFor.finite_inter ⟨δ, hδ, h⟩ (isCompact_closedBall _ _).totallyBounded

/-- A separated set is countable. -/
theorem IsSep.countable {δ : ℝ} (hδ : 0 < δ) {Γ : Set (Cn n)} (h : IsSep δ Γ) : Γ.Countable :=
  AnalysisToolkit.IsSeparatedFor.countable ⟨δ, hδ, h⟩

/-- Plancherel–Pólya inequality on a set: the balls of radius `δ / 2` are disjoint. -/
theorem exists_fockSum_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Cn n → ℂ) (Γ U : Set (Cn n)), IsSep δ Γ → IsOpen U →
      DifferentiableOn ℂ f U → (∀ a ∈ Γ, ball a (δ / 2) ⊆ U) → fockSum Γ f ≤ ENNReal.ofReal C *
        ∫⁻ z in U, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_sq_le_setLIntegral (n := n) (half_pos hδ)
  refine ⟨C, hC, fun f Γ U hΓ _ hf hsub ↦ ?_⟩
  have : Countable Γ := (hΓ.countable hδ).to_subtype
  have hdisj : Pairwise (Function.onFun Disjoint fun σ : Γ ↦ ball (σ : Cn n) (δ / 2)) := by
    intro a b hab
    refine ball_disjoint_ball ?_
    rw [add_halves]
    exact hΓ a a.property b b.property (Subtype.coe_injective.ne hab)
  calc fockSum Γ f ≤ ∑' σ : Γ, ENNReal.ofReal C * ∫⁻ z in ball (σ : Cn n) (δ / 2),
        ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) :=
        tsum_le_tsum fun σ ↦ h f σ (hf.mono (hsub σ σ.property))
    _ = ENNReal.ofReal C * ∫⁻ z in ⋃ σ : Γ, ball (σ : Cn n) (δ / 2),
        ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion (fun _ ↦ measurableSet_ball) hdisj]
    _ ≤ _ := by
        gcongr
        exact iUnion_subset fun σ ↦ hsub σ σ.property

/-- The pointwise bound for the functions of `BF²`. -/
theorem exists_norm_sq_le_fockSq :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Cn n → ℂ, Differentiable ℂ f → ∀ z,
      ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) ≤ ENNReal.ofReal C * fockSq f := by
  obtain ⟨C, hC, h⟩ := exists_norm_sq_le_setLIntegral (n := n) one_pos
  refine ⟨C, hC, fun f hf z ↦ (h f z hf.differentiableOn).trans ?_⟩
  gcongr
  exact setLIntegral_le_lintegral _ _

/-- A function of `BF²` is bounded by a multiple of `e^{|z|²/2}`. -/
theorem exists_norm_le_exp_of_fockSq {f : Cn n → ℂ} (hf : Differentiable ℂ f)
    (hf2 : fockSq f ≠ ⊤) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖f z‖ ≤ B * Real.exp (‖z‖ ^ 2 / 2) := by
  obtain ⟨C, hC, h⟩ := exists_norm_sq_le_fockSq (n := n)
  refine ⟨√(C * (fockSq f).toReal), Real.sqrt_nonneg _, fun z ↦ ?_⟩
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf2) (h f hf z)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le,
    ENNReal.toReal_ofReal (by positivity)] at h1
  have h2 : ‖f z‖ ^ 2 ≤ C * (fockSq f).toReal * Real.exp (‖z‖ ^ 2) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
    exact h1
  rw [Real.exp_half, ← Real.sqrt_mul' _ (Real.exp_nonneg _)]
  exact Real.le_sqrt_of_sq_le h2

/-! ## The reproducing formula -/

/-- For `a ≥ 0`, the integral of `2 s e^{-s²}` over `(a, ∞)` is `e^{-a²}`. -/
private theorem integral_Ioi_two_mul_exp_neg_sq {a : ℝ} (ha : 0 ≤ a) :
    ∫ s in Ioi a, 2 * s * Real.exp (-s ^ 2) = Real.exp (-a ^ 2) := by
  have hd : ∀ s ∈ Ici a, HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2))
      (2 * s * Real.exp (-s ^ 2)) s := fun s _ ↦ by
    have h := ((hasDerivAt_pow 2 s).fun_neg.exp).fun_neg
    refine h.congr_deriv ?_
    norm_num
    ring
  have hlim : Tendsto (fun t : ℝ ↦ -Real.exp (-t ^ 2)) atTop (𝓝 (-0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun s hs ↦ by have := ha.trans_lt hs; positivity) hlim]
  ring

/-- The integral of an entire function against the Gaussian weight is its value at the origin, up to
a constant: integrate the mean value property over the radius. -/
private theorem integral_mul_exp_neg_sq {G : Cn n → ℂ} (hG : Differentiable ℂ G)
    (hi : Integrable fun w ↦ G w * Real.exp (-‖w‖ ^ 2)) :
    ∫ w, G w * Real.exp (-‖w‖ ^ 2) =
      (∫ s in Ioi (0 : ℝ), 2 * s * Real.exp (-s ^ 2) * volume.real (ball (0 : Cn n) s)) •
        G 0 := by
  set H : Cn n → ℝ → ℂ := fun w s ↦
    (Ioi ‖w‖).indicator (fun t ↦ G w * ((2 * t * Real.exp (-t ^ 2) : ℝ) : ℂ)) s with hH
  have hsec : ∀ w, ∫ s in Ioi (0 : ℝ), H w s = G w * Real.exp (-‖w‖ ^ 2) := by
    intro w
    rw [hH, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.2 (Ioi_subset_Ioi (norm_nonneg w)), integral_const_mul,
      integral_complex_ofReal,
      integral_Ioi_two_mul_exp_neg_sq (norm_nonneg w)]
  have hnorm : ∀ w, ∫ s in Ioi (0 : ℝ), ‖H w s‖ = ‖G w * Real.exp (-‖w‖ ^ 2)‖ := by
    intro w
    have : ∀ s, ‖H w s‖ = (Ioi ‖w‖).indicator (fun t ↦ ‖G w‖ * (2 * t * Real.exp (-t ^ 2))) s := by
      intro s
      rw [hH]
      dsimp only
      rw [norm_indicator_eq_indicator_norm]
      refine congrFun (indicator_congr fun t ht ↦ ?_) s
      have : 0 ≤ t := (norm_nonneg w).trans ht.le
      rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
    simp only [this]
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.2 (Ioi_subset_Ioi (norm_nonneg w)), integral_const_mul,
      integral_Ioi_two_mul_exp_neg_sq (norm_nonneg w), norm_mul,
      Complex.norm_of_nonneg (Real.exp_nonneg _)]
  have hm : AEStronglyMeasurable (Function.uncurry H)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have : Function.uncurry H = {q : Cn n × ℝ | ‖q.1‖ < q.2}.indicator
        fun q ↦ G q.1 * ((2 * q.2 * Real.exp (-q.2 ^ 2) : ℝ) : ℂ) := by
      ext ⟨w, s⟩
      simp [hH, indicator_apply]
    rw [this]
    refine (Continuous.aestronglyMeasurable ?_).indicator
      (measurableSet_lt (by fun_prop) (by fun_prop))
    exact (hG.continuous.comp continuous_fst).mul (by fun_prop)
  have hint : Integrable (Function.uncurry H)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine (integrable_prod_iff hm).2 ⟨.of_forall fun w ↦ ?_, ?_⟩
    · change Integrable ((Ioi ‖w‖).indicator _) _
      refine Integrable.indicator ?_ measurableSet_Ioi
      refine (Integrable.ofReal (Integrable.integrableOn ?_)).const_mul (G w)
      refine ((integrable_mul_exp_neg_mul_sq one_pos).const_mul 2).congr (.of_forall fun t ↦ ?_)
      change _ = 2 * t * Real.exp (-t ^ 2)
      simp [mul_assoc]
    · simpa only [Function.uncurry_apply_pair, hnorm] using hi.norm
  have h := integral_integral_swap hint
  simp only [hsec] at h
  rw [h, ← integral_smul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  have hball : (fun w ↦ H w s) = (ball (0 : Cn n) s).indicator
      fun w ↦ G w * ((2 * s * Real.exp (-s ^ 2) : ℝ) : ℂ) := by
    ext w
    by_cases h : ‖w‖ < s <;> simp [hH, h]
  rw [hball, integral_indicator measurableSet_ball, integral_mul_const,
    setIntegral_ball_eq_smul (lt_add_one s) hG.differentiableOn, Complex.real_smul,
    Complex.real_smul]
  push_cast
  ring

/-- Gaussians are integrable on `ℂⁿ`. -/
theorem integrable_exp_neg_mul_sq_norm {b : ℝ} (hb : 0 < b) :
    Integrable fun w : Cn n ↦ Real.exp (-b * ‖w‖ ^ 2) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Cn n) (b := (b : ℂ))
    (by simpa using hb) 0 0).norm
  refine h.congr (.of_forall fun w ↦ ?_)
  dsimp only
  rw [Complex.norm_exp]
  simp [← Complex.ofReal_pow]

/-- A function of `BF²` is integrable against the Gaussian weight `e^{-|w|²}`. -/
private theorem integrable_mul_exp_neg_sq {G : Cn n → ℂ} (hG : Differentiable ℂ G)
    (hG2 : fockSq G ≠ ⊤) : Integrable fun w ↦ G w * Real.exp (-‖w‖ ^ 2) := by
  obtain ⟨B, -, hB⟩ := exists_norm_le_exp_of_fockSq hG hG2
  have := hG.continuous
  refine Integrable.mono' ((integrable_exp_neg_mul_sq_norm (n := n) one_half_pos).const_mul B)
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun w ↦ ?_)
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]
  refine (mul_le_mul_of_nonneg_right (hB w) (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The integrals of the Gaussians on `ℂⁿ`. -/
theorem integral_exp_neg_mul_sq_norm {b : ℝ} (hb : 0 < b) :
    ∫ w : Cn n, Real.exp (-b * ‖w‖ ^ 2) = (Real.pi / b) ^ n := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  have hdim : Module.finrank ℝ (Cn n) = 2 * n := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  rw [hdim]
  push_cast
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_natCast]

/-- The integral of the Gaussian weight. -/
theorem integral_exp_neg_sq_norm : ∫ w : Cn n, Real.exp (-‖w‖ ^ 2) = Real.pi ^ n := by
  simpa using integral_exp_neg_mul_sq_norm (n := n) one_pos

/-- The reproducing kernel of `BF²` is `π⁻ⁿ e^{⟨z, w⟩}`. The inner product of Mathlib is conjugate
linear in the first variable. -/
theorem fock_reproducing {f : Cn n → ℂ} (hf : Differentiable ℂ f) (hf2 : fockSq f ≠ ⊤) (z : Cn n) :
    ∫ w, f w * Complex.exp (inner ℂ w z) * Real.exp (-‖w‖ ^ 2) = (Real.pi : ℂ) ^ n * f z := by
  set G := fockShift z f with hG
  have hGd : Differentiable ℂ G := hf.fockShift z
  have hG2 : fockSq G ≠ ⊤ := by rwa [hG, fockSq_fockShift]
  -- the constant is computed with the function `1`
  have hone : Integrable fun w : Cn n ↦ (1 : ℂ) * Real.exp (-‖w‖ ^ 2) := by
    simpa using (integrable_exp_neg_mul_sq_norm (n := n) one_pos).ofReal (𝕜 := ℂ)
  have hc : (∫ s in Ioi (0 : ℝ), 2 * s * Real.exp (-s ^ 2) * volume.real (ball (0 : Cn n) s)) =
      Real.pi ^ n := by
    have h := integral_mul_exp_neg_sq (differentiable_const 1) hone
    simp only [one_mul] at h
    rw [integral_complex_ofReal, integral_exp_neg_sq_norm, Complex.real_smul, mul_one] at h
    exact_mod_cast h.symm
  have h := integral_mul_exp_neg_sq hGd (integrable_mul_exp_neg_sq hGd hG2)
  rw [hc] at h
  have hsub : ∫ w, G (w - z) * Real.exp (-‖w - z‖ ^ 2) =
      ∫ w, G w * Real.exp (-‖w‖ ^ 2) :=
    integral_sub_right_eq_self (fun w ↦ G w * Real.exp (-‖w‖ ^ 2)) z
  have hpt : ∀ w, G (w - z) * Real.exp (-‖w - z‖ ^ 2) =
      (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) *
        (f w * Complex.exp (inner ℂ w z) * Real.exp (-‖w‖ ^ 2)) := by
    intro w
    set c : ℂ := inner ℂ w z with hc
    have hzw : inner ℂ z w = conj c := (inner_conj_symm z w).symm
    have hn : ‖w - z‖ ^ 2 = ‖w‖ ^ 2 - 2 * c.re + ‖z‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), ← hc]
      simp only [RCLike.re_to_complex]
    have hin : inner ℂ z (w - z) = conj c - ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_sub_right, hzw, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have hexp : Complex.exp (-inner ℂ z (w - z) - ((‖z‖ ^ 2 / 2 : ℝ) : ℂ)) *
          Complex.exp ((-‖w - z‖ ^ 2 : ℝ) : ℂ) =
        Complex.exp ((-‖z‖ ^ 2 / 2 : ℝ) : ℂ) *
          (Complex.exp c * Complex.exp ((-‖w‖ ^ 2 : ℝ) : ℂ)) := by
      simp only [← Complex.exp_add]
      have h2 := Complex.add_conj c
      congr 1
      rw [hin, hn]
      push_cast at h2 ⊢
      linear_combination -h2
    simp only [hG, fockShift, sub_add_cancel, Complex.ofReal_exp]
    rw [mul_assoc, hexp]
    ring
  rw [← hsub] at h
  simp only [hpt] at h
  rw [integral_const_mul, hG, fockShift_zero] at h
  have hne : (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  refine mul_left_cancel₀ hne (h.trans ?_)
  rw [Complex.real_smul]
  push_cast
  ring

/-! ## Cauchy estimates -/

/-- The Lipschitz estimate at the centre of a ball, by the Schwarz lemma on lines. -/
theorem norm_sub_le_of_norm_le_ball {F : Cn n → ℂ} {a b : Cn n} {R B : ℝ}
    (hF : DifferentiableOn ℂ F (ball a R)) (hB : ∀ z ∈ ball a R, ‖F z‖ ≤ B)
    (hb : b ∈ ball a R) : ‖F b - F a‖ ≤ 2 * B / R * ‖b - a‖ := by
  rcases eq_or_ne b a with rfl | hab
  · simp
  have hR : 0 < R := dist_nonneg.trans_lt hb
  have hd : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  set v : Cn n := ((‖b - a‖⁻¹ : ℝ) : ℂ) • (b - a) with hv
  have hv1 : ‖v‖ = 1 := by
    rw [hv, norm_smul, Complex.norm_of_nonneg (inv_nonneg.2 hd.le), inv_mul_cancel₀ hd.ne']
  have hmaps : MapsTo (fun t : ℂ ↦ a + t • v) (ball 0 R) (ball a R) := fun t ht ↦ by
    simpa [norm_smul, hv1] using ht
  have hg : DifferentiableOn ℂ (fun t : ℂ ↦ F (a + t • v)) (ball 0 R) :=
    hF.comp ((differentiable_id.smul_const v).const_add a).differentiableOn hmaps
  have h0 : a ∈ ball a R := mem_ball_self hR
  have hm : MapsTo (fun t : ℂ ↦ F (a + t • v)) (ball 0 R)
      (closedBall (F (a + (0 : ℂ) • v)) (2 * B)) := fun t ht ↦ by
    rw [mem_closedBall, zero_smul, add_zero, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hB _ (hmaps ht), hB _ h0])
  have ht : ((‖b - a‖ : ℝ) : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hd.le, ← dist_eq_norm]
    exact hb
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hm ht
  have hbv : a + ((‖b - a‖ : ℝ) : ℂ) • v = b := by
    rw [hv, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hd.ne', Complex.ofReal_one, one_smul,
      add_sub_cancel]
  rwa [hbv, zero_smul, add_zero, dist_eq_norm, dist_zero_right,
    Complex.norm_of_nonneg hd.le] at h

/-- An interpolation sequence for `BF²` is separated. -/
theorem IsFockInterpolation.exists_isSep {Γ : Set (Cn n)} (h : IsFockInterpolation Γ) :
    ∃ δ : ℝ, 0 < δ ∧ IsSep δ Γ := by
  classical
  obtain ⟨C, hC, hint⟩ := h
  obtain ⟨C₀, hC₀, hpt⟩ := exists_norm_sq_le_fockSq (n := n)
  set B : ℝ := √(C₀ * C.toReal * Real.exp (2 ^ 2))
  refine ⟨min 1 (1 / (B + 1)), lt_min one_pos (by positivity), fun σ hσ τ hτ hne ↦ ?_⟩
  set v : Cn n → ℂ := fun z ↦ if z = σ then (Real.exp (‖σ‖ ^ 2 / 2) : ℂ) else 0 with hv
  have hsum : fockSum Γ v = 1 := by
    rw [fockSum, tsum_eq_single (⟨σ, hσ⟩ : Γ)]
    · rw [hv]
      simp only [ite_true]
      rw [Complex.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_natCast_mul, ← Real.exp_add,
        show ((2 : ℕ) : ℝ) * (‖σ‖ ^ 2 / 2) + -‖σ‖ ^ 2 = 0 by push_cast; ring,
        Real.exp_zero, ENNReal.ofReal_one]
    · intro b hb
      have : (b : Cn n) ≠ σ := fun h ↦ hb (Subtype.ext h)
      simp [hv, this]
  obtain ⟨f, hf, hfv, hfn⟩ := hint v (by simp [hsum])
  rw [hsum, mul_one] at hfn
  set F := fockShift σ f with hF
  have hFd : Differentiable ℂ F := hf.fockShift σ
  have hFn : fockSq F ≤ C := by rwa [hF, fockSq_fockShift]
  have hF0 : F 0 = 1 := by
    rw [hF, fockShift_zero, hfv σ hσ, hv]
    simp only [ite_true]
    rw [← Complex.ofReal_mul, ← Real.exp_add,
      show ‖σ‖ ^ 2 / 2 + -‖σ‖ ^ 2 / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one]
  have hFτ : F (τ - σ) = 0 := by
    simp [hF, fockShift, hfv τ hτ, hv, hne.symm]
  have hbound : ∀ z ∈ ball (0 : Cn n) 2, ‖F z‖ ≤ B := by
    intro z hz
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC)
      ((hpt F hFd z).trans (mul_le_mul_right hFn _))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀.le,
      ENNReal.toReal_ofReal (by positivity), Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)] at h1
    refine Real.le_sqrt_of_sq_le (h1.trans ?_)
    have h2 := pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz).le 2
    gcongr
  rw [dist_comm, dist_eq_norm]
  by_contra hcon
  rw [not_le, lt_min_iff] at hcon
  have h := norm_sub_le_of_norm_le_ball (a := 0) (b := τ - σ) hFd.differentiableOn hbound
    (by rw [mem_ball_zero_iff]; linarith [hcon.1])
  rw [hFτ, hF0, zero_sub, norm_neg, norm_one, sub_zero, mul_div_cancel_left₀ B two_ne_zero] at h
  have h2 := (lt_div_iff₀ (by positivity : 0 < B + 1)).1 hcon.2
  nlinarith [norm_nonneg (τ - σ)]

/-- Weak convergence from the convergence of the points. -/
private theorem tendstoWeakly_of_near {ι : Type*} {l : Filter ι} {δ : ℝ} (hδ : 0 < δ)
    {Γ : ι → Set (Cn n)} {Γ₀ : Set (Cn n)} (hΓ : ∀ᶠ i in l, IsSep δ (Γ i)) (h0 : IsSep δ Γ₀)
    (h1 : ∀ σ ∈ Γ₀, ∀ ε > 0, ∀ᶠ i in l, ∃ a ∈ Γ i, dist a σ < ε)
    (h2 : ∀ M : ℝ, ∀ ε > 0, ∀ᶠ i in l, ∀ a ∈ Γ i, ‖a‖ ≤ M → ∃ σ ∈ Γ₀, dist a σ < ε) :
    TendstoWeakly Γ l Γ₀ := by
  classical
  intro f hf hfs
  obtain ⟨M, hM⟩ := hfs.isCompact.isBounded.subset_closedBall 0
  have hsupp : ∀ x, f x ≠ 0 → ‖x‖ ≤ M := fun x hx ↦
    mem_closedBall_zero_iff.1 (hM (subset_tsupport f hx))
  have hfin := h0.finite_inter_closedBall hδ (M + 1)
  set S := hfin.toFinset
  have hS0 : ∀ σ ∈ S, σ ∈ Γ₀ := fun σ hσ ↦ (hfin.mem_toFinset.1 hσ).1
  have hsum0 : ∑ᶠ σ ∈ Γ₀, f σ = ∑ σ ∈ S, f σ := by
    refine finsum_mem_eq_sum_of_subset f (fun x hx ↦ ?_) fun x hx ↦ hS0 x hx
    exact hfin.mem_toFinset.2
      ⟨hx.1, mem_closedBall_zero_iff.2 ((hsupp x hx.2).trans (by linarith))⟩
  set ε := min (δ / 4) 1
  have hε0 : 0 < ε := lt_min (by positivity) one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεδ : ε ≤ δ / 4 := min_le_left _ _
  set a : ι → Cn n → Cn n := fun i σ ↦
    if h : ∃ x ∈ Γ i, dist x σ < ε then h.choose else 0 with ha
  have hspec : ∀ᶠ i in l, ∀ σ ∈ S, a i σ ∈ Γ i ∧ dist (a i σ) σ < ε := by
    refine (eventually_all_finset S).2 fun σ hσ ↦ (h1 σ (hS0 σ hσ) ε hε0).mono fun i hi ↦ ?_
    simp only [ha, dite_eq_left hi]
    exact hi.choose_spec
  have huniq : ∀ i, IsSep δ (Γ i) → ∀ σ x y : Cn n, x ∈ Γ i → y ∈ Γ i → dist x σ < ε →
      dist y σ < ε → x = y := by
    intro i hi σ x y hx hy hxσ hyσ
    by_contra hne
    have := hi x hx y hy hne
    have := dist_triangle_right x y σ
    linarith
  have htend : ∀ σ ∈ S, Tendsto (fun i ↦ a i σ) l (𝓝 σ) := by
    intro σ hσ
    refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
    filter_upwards [h1 σ (hS0 σ hσ) (min η ε) (lt_min hη hε0), hspec, hΓ]
      with i ⟨x, hx, hxσ⟩ hi hsi
    have := huniq i hsi σ x (a i σ) hx (hi σ hσ).1 (hxσ.trans_le (min_le_right _ _)) (hi σ hσ).2
    exact this ▸ hxσ.trans_le (min_le_left _ _)
  have hev : ∀ᶠ i in l, ∑ σ ∈ S, f (a i σ) = ∑ᶠ x ∈ Γ i, f x := by
    filter_upwards [hspec, hΓ, h2 M ε hε0] with i hi hsi h2i
    have hinj : InjOn (a i) S := by
      intro σ hσ τ hτ heq
      by_contra hne
      have := h0 σ (hS0 σ hσ) τ (hS0 τ hτ) hne
      have h3 := dist_triangle_left σ τ (a i σ)
      have h4 := (hi σ hσ).2
      have h5 := (hi τ hτ).2
      rw [← heq] at h5
      linarith
    rw [← Finset.sum_image (f := f) hinj]
    refine (finsum_mem_eq_sum_of_subset f (fun x hx ↦ ?_) fun x hx ↦ ?_).symm
    · have hxM := hsupp x hx.2
      obtain ⟨σ, hσ, hxσ⟩ := h2i x hx.1 hxM
      have hσS : σ ∈ S := by
        refine hfin.mem_toFinset.2 ⟨hσ, mem_closedBall_zero_iff.2 ?_⟩
        have := norm_le_norm_add_norm_sub x σ
        rw [← dist_eq_norm] at this
        linarith
      rw [Finset.coe_image]
      exact ⟨σ, hσS, huniq i hsi σ _ _ (hi σ hσS).1 hx.1 (hi σ hσS).2 hxσ⟩
    · rw [Finset.coe_image] at hx
      obtain ⟨σ, hσ, rfl⟩ := hx
      exact (hi σ hσ).1
  rw [hsum0]
  exact (tendsto_finsetSum S fun σ hσ ↦ (hf.tendsto σ).comp (htend σ hσ)).congr' hev

/-- Uniformly separated sets have weak limits along ultrafilters. -/
theorem exists_tendstoWeakly {ι : Type*} (l : Ultrafilter ι) {δ : ℝ} (hδ : 0 < δ)
    {Γ : ι → Set (Cn n)} (hΓ : ∀ᶠ i in l, IsSep δ (Γ i)) :
    ∃ Γ₀, IsSep δ Γ₀ ∧ TendstoWeakly Γ (l : Filter ι) Γ₀ := by
  set Γ₀ : Set (Cn n) := {σ | ∀ ε > 0, ∀ᶠ i in (l : Filter ι), (Γ i ∩ ball σ ε).Nonempty}
   
  have hsep : IsSep δ Γ₀ := by
    intro a ha b hb hab
    have hd : 0 < dist a b := dist_pos.2 hab
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hε : 0 < min (η / 2) (dist a b / 2) := lt_min (half_pos hη) (half_pos hd)
    obtain ⟨i, ⟨⟨a', ha', haa⟩, ⟨b', hb', hbb⟩⟩, hi⟩ :=
      (((ha _ hε).and (hb _ hε)).and hΓ).exists
    rw [mem_ball] at haa hbb
    have h1 := min_le_left (η / 2) (dist a b / 2)
    have h2 := min_le_right (η / 2) (dist a b / 2)
    have hne : a' ≠ b' := by
      rintro rfl
      have := dist_triangle_left a b a'
      linarith
    have := hi a' ha' b' hb' hne
    have := dist_triangle4 a' a b b'
    rw [dist_comm b b'] at this
    linarith
  refine ⟨Γ₀, hsep, tendstoWeakly_of_near hδ hΓ hsep (fun σ hσ ε hε ↦ ?_) fun M ε hε ↦ ?_⟩
  · exact (hσ ε hε).mono fun i ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩
  · by_contra hcon
    rw [← Ultrafilter.eventually_not] at hcon
    have hbad : ∀ᶠ i in (l : Filter ι), ∃ a, a ∈ Γ i ∧ ‖a‖ ≤ M ∧ ∀ σ ∈ Γ₀, ε ≤ dist a σ := by
      refine hcon.mono fun i hi ↦ ?_
      push Not at hi
      exact hi
    have : Nonempty (Cn n) := ⟨0⟩
    choose! a ha using fun i (h : ∃ a, a ∈ Γ i ∧ ‖a‖ ≤ M ∧ ∀ σ ∈ Γ₀, ε ≤ dist a σ) ↦ h
    have hmem : ∀ᶠ i in (l : Filter ι), a i ∈ closedBall (0 : Cn n) M :=
      hbad.mono fun i hi ↦ mem_closedBall_zero_iff.2 (ha i hi).2.1
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : Cn n) M).ultrafilter_le_nhds' (l.map a) hmem
    have hx : Tendsto a (l : Filter ι) (𝓝 x) := hx
    have hx0 : x ∈ Γ₀ := fun η hη ↦
      (hbad.and (hx.eventually (ball_mem_nhds x hη))).mono fun i hi ↦
        ⟨a i, (ha i hi.1).1, hi.2⟩
    obtain ⟨i, hi, hix⟩ := (hbad.and (hx.eventually (ball_mem_nhds x hε))).exists
    exact ((ha i hi).2.2 x hx0).not_gt hix

/-- Points of a weak limit are limits of points. -/
theorem TendstoWeakly.eventually_exists {ι : Type*} {l : Filter ι} {δ : ℝ} (hδ : 0 < δ)
    {Γ : ι → Set (Cn n)} {Γ₀ : Set (Cn n)} (h0 : IsSep δ Γ₀)
    (h : TendstoWeakly Γ l Γ₀) {σ : Cn n} (hσ : σ ∈ Γ₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ a ∈ Γ i, dist a σ < ε := by
  have hr : 0 < min ε δ := lt_min hε hδ
  set r := min ε δ
  set g : Cn n → ℝ := fun x ↦ max 0 (1 - dist x σ / r) with hg
  have hzero : ∀ x, r ≤ dist x σ → g x = 0 := fun x hx ↦
    max_eq_left (sub_nonpos.2 ((one_le_div₀ hr).2 hx))
  have hgs : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_closedBall σ r) fun x hx ↦
      hzero x (not_le.1 hx).le
  have h1 : ∑ᶠ τ ∈ Γ₀, g τ = 1 := by
    have : ∑ᶠ τ ∈ Γ₀, g τ = ∑ᶠ τ ∈ ({σ} : Set (Cn n)), g τ := by
      refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun τ ↦ ⟨fun ⟨hτ, hs⟩ ↦ ⟨?_, hs⟩,
        fun ⟨hτ, hs⟩ ↦ ⟨?_, hs⟩⟩)
      · by_contra hne
        exact hs (hzero τ ((min_le_right ε δ).trans (h0 τ hτ σ hσ hne)))
      · rwa [mem_singleton_iff.1 hτ]
    rw [this, finsum_mem_singleton]
    simp [hg]
  have h2 := h g (by fun_prop) hgs
  rw [h1] at h2
  refine (h2.eventually_ne one_ne_zero).mono fun i hi ↦ ?_
  by_contra hcon
  push Not at hcon
  exact hi (finsum_mem_eq_zero_of_forall_eq_zero fun a ha ↦
    hzero a ((min_le_left ε δ).trans (hcon a ha)))

/-- In a bounded set, all the points of `Γ i` are close to points of the weak limit. -/
theorem TendstoWeakly.eventually_forall {ι : Type*} {l : Filter ι} {δ : ℝ} (hδ : 0 < δ)
    {Γ : ι → Set (Cn n)} {Γ₀ : Set (Cn n)} (hΓ : ∀ᶠ i in l, IsSep δ (Γ i))
    (h : TendstoWeakly Γ l Γ₀) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ a ∈ Γ i, ‖a‖ ≤ M → ∃ σ ∈ Γ₀, dist a σ < ε := by
  classical
  set d : Cn n → ℝ := fun x ↦ if Γ₀ = ∅ then 1 else min 1 (infDist x Γ₀ / ε) with hd
  have hdc : Continuous d := by
    rw [hd]
    split_ifs
    · exact continuous_const
    · exact continuous_const.min ((continuous_infDist_pt _).div_const _)
  have hd0 : ∀ x, 0 ≤ d x := fun x ↦ by
    simp only [hd]
    split_ifs
    · exact zero_le_one
    · exact le_min zero_le_one (div_nonneg infDist_nonneg hε.le)
  set c : Cn n → ℝ := fun x ↦ max 0 (min 1 (M + 1 - ‖x‖)) with hc
  have hc0 : ∀ x, M + 1 ≤ ‖x‖ → c x = 0 := fun x hx ↦
    max_eq_left ((min_le_right _ _).trans (by linarith))
  set g : Cn n → ℝ := fun x ↦ c x * d x with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ mul_nonneg (le_max_left _ _) (hd0 x)
  have hgs : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_closedBall 0 (M + 1)) fun x hx ↦ by
      rw [mem_closedBall_zero_iff, not_le] at hx
      simp [hg, hc0 x hx.le]
  have h1 : ∑ᶠ τ ∈ Γ₀, g τ = 0 := by
    refine finsum_mem_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    have : Γ₀ ≠ ∅ := Nonempty.ne_empty ⟨τ, hτ⟩
    simp [hg, hd, this, infDist_zero_of_mem hτ]
  have h2 := h g (by fun_prop) hgs
  rw [h1] at h2
  filter_upwards [h2.eventually_lt_const one_pos, hΓ] with i hi hsi a ha haM
  by_contra hcon
  push Not at hcon
  refine hi.not_ge ?_
  have hga : g a = 1 := by
    have h3 : c a = 1 := by
      simp only [hc]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have h4 : d a = 1 := by
      simp only [hd]
      split_ifs with h0
      · rfl
      · refine min_eq_left ((one_le_div₀ hε).2 ?_)
        exact (le_infDist (ne_empty_iff_nonempty.1 h0)).2 hcon
    simp [hg, h3, h4]
  have hfin : (Γ i ∩ Function.support g).Finite := by
    refine (hsi.finite_inter_closedBall hδ (M + 1)).subset fun x hx ↦ ⟨hx.1, ?_⟩
    rw [mem_closedBall_zero_iff]
    by_contra hx'
    exact hx.2 (by simp [hg, hc0 x (not_le.1 hx').le])
  rw [← hga, ← finsum_mem_inter_support g (Γ i), finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.single_le_sum (fun x _ ↦ hg0 x) (hfin.mem_toFinset.2 ⟨ha, ?_⟩)
  rw [Function.mem_support, hga]
  exact one_ne_zero

/-- Normal families: locally bounded holomorphic functions on balls that exhaust `ℂⁿ` have limits
along ultrafilters, locally uniformly. -/
theorem exists_tendsto_of_locally_bounded {ι : Type*} (l : Ultrafilter ι) {R : ι → ℝ}
    (hR : Tendsto R l atTop) {f : ι → Cn n → ℂ}
    (hf : ∀ᶠ i in l, DifferentiableOn ℂ (f i) (ball 0 (R i)))
    (hb : ∀ M : ℝ, ∃ C : ℝ, ∀ᶠ i in l, ∀ z, ‖z‖ ≤ M → ‖f i z‖ ≤ C) :
    ∃ g : Cn n → ℂ, Differentiable ℂ g ∧
      ∀ M : ℝ, TendstoUniformlyOn f g l (closedBall 0 M) := by
  have key : ∀ M : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (l : Filter ι),
      DifferentiableOn ℂ (f i) (ball 0 (M + 2)) ∧ (∀ z, ‖z‖ ≤ M + 1 → ‖f i z‖ ≤ C) ∧
        ∀ z w : Cn n, ‖z‖ ≤ M → ‖w - z‖ < 1 → ‖f i w - f i z‖ ≤ 2 * C * ‖w - z‖ := by
    intro M
    obtain ⟨C, hC⟩ := hb (M + 1)
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    filter_upwards [hf, hC, hR.eventually_ge_atTop (M + 2)] with i hfi hCi hRi
    have hd := hfi.mono (ball_subset_ball hRi)
    have hb' : ∀ z, ‖z‖ ≤ M + 1 → ‖f i z‖ ≤ max C 0 := fun z hz ↦
      (hCi z hz).trans (le_max_left _ _)
    refine ⟨hd, hb', fun z w hz hw ↦ ?_⟩
    have hsub : ∀ x ∈ ball z 1, ‖x‖ ≤ M + 1 := fun x hx ↦ by
      have := norm_le_norm_add_norm_sub' x z
      rw [mem_ball_iff_norm] at hx
      linarith
    have h := norm_sub_le_of_norm_le_ball (a := z) (b := w) (R := 1) (B := max C 0)
      (hd.mono fun x hx ↦ mem_ball_zero_iff.2 ((hsub x hx).trans_lt (by linarith)))
      (fun x hx ↦ hb' x (hsub x hx)) (mem_ball_iff_norm.2 hw)
    simpa using h
  have hlim : ∀ z, ∃ y, Tendsto (fun i ↦ f i z) (l : Filter ι) (𝓝 y) := by
    intro z
    obtain ⟨C, -, hC⟩ := key ‖z‖
    have hmem : ∀ᶠ i in (l : Filter ι), f i z ∈ closedBall (0 : ℂ) C :=
      hC.mono fun i hi ↦ mem_closedBall_zero_iff.2 (hi.2.1 z (by linarith))
    obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds'
      (l.map fun i ↦ f i z) hmem
    exact ⟨y, hy⟩
  choose g hg using hlim
  have hunif : ∀ M : ℝ, TendstoUniformlyOn f g l (closedBall 0 M) := by
    intro M
    obtain ⟨C, hC0, hC⟩ := key M
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set η := min 1 (ε / (6 * C + 1))
    have hη0 : 0 < η := lt_min one_pos (by positivity)
    have hCη : 2 * C * η ≤ ε / 3 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * C + 1)).1 (min_le_right 1 _ : η ≤ _)
      nlinarith
    obtain ⟨t, ht, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : Cn n) M)
      hη0
    have hlip : ∀ x ∈ t, ∀ z ∈ ball x η, ∀ᶠ i in (l : Filter ι),
        ‖f i z - f i x‖ ≤ ε / 3 := by
      intro x hx z hz
      refine hC.mono fun i hi ↦ ?_
      rw [mem_ball_iff_norm] at hz
      refine (hi.2.2 x z (mem_closedBall_zero_iff.1 (ht hx))
        (hz.trans_le (min_le_left _ _))).trans (le_trans ?_ hCη)
      gcongr
    have hcent : ∀ᶠ i in (l : Filter ι), ∀ x ∈ t, dist (f i x) (g x) < ε / 3 :=
      (eventually_all_finite htf).2 fun x _ ↦
        Metric.tendsto_nhds.1 (hg x) _ (by positivity)
    filter_upwards [hcent, hC] with i hi hiC z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hcov hz)
    have hg' : ‖g z - g x‖ ≤ ε / 3 :=
      le_of_tendsto ((hg z).sub (hg x)).norm (hlip x hx z hzx)
    have h1 : ‖f i z - f i x‖ ≤ ε / 3 := by
      rw [mem_ball_iff_norm] at hzx
      refine (hiC.2.2 x z (mem_closedBall_zero_iff.1 (ht hx))
        (hzx.trans_le (min_le_left _ _))).trans (le_trans ?_ hCη)
      gcongr
    have h2 := hi x hx
    rw [dist_eq_norm] at h2 ⊢
    have h3 : g z - f i z = (g z - g x) - (f i x - g x) - (f i z - f i x) := by ring
    rw [h3]
    refine (norm_sub_le _ _).trans_lt ?_
    have := norm_sub_le (g z - g x) (f i x - g x)
    linarith
  refine ⟨g, fun z ↦ ?_, hunif⟩
  -- holomorphy of the limit: Montel applied to a sequence taken from the family
  set M := ‖z‖ + 1 with hM
  obtain ⟨C, -, hC⟩ := key M
  have hseq : ∀ k : ℕ, ∃ i, DifferentiableOn ℂ (f i) (ball 0 M) ∧
      (∀ x ∈ ball (0 : Cn n) M, ‖f i x‖ ≤ C) ∧
      ∀ x ∈ ball (0 : Cn n) M, dist (g x) (f i x) < 1 / (k + 1) := by
    intro k
    obtain ⟨i, hi, hik⟩ := (hC.and (Metric.tendstoUniformlyOn_iff.1 (hunif M) (1 / (k + 1))
      (by positivity))).exists
    refine ⟨i, hi.1.mono (ball_subset_ball (by linarith)), fun x hx ↦ ?_, fun x hx ↦
      hik x (ball_subset_closedBall hx)⟩
    exact hi.2.1 x ((mem_ball_zero_iff.1 hx).le.trans (by linarith))
  choose i hid hib hig using hseq
  have hbdd : TauCeti.IsLocallyBoundedOn (fun k ↦ f (i k)) (ball (0 : Cn n) M) :=
    TauCeti.isLocallyBoundedOn_def.2 fun K hK _ ↦ ⟨C, fun k x hx ↦ hib k x (hK hx)⟩
  obtain ⟨φ, g', hφ, hg'd, hg'⟩ := TauCeti.montel isOpen_ball hid hbdd
  have heq : EqOn g' g (ball 0 M) := by
    intro x hx
    refine tendsto_nhds_unique (hg'.tendsto_at hx) ?_
    refine (tendsto_iff_dist_tendsto_zero.2 ?_)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    rw [dist_comm]
    exact (hig (φ k) x hx).le
  have hz : z ∈ ball (0 : Cn n) M := by simp [hM]
  exact ((hg'd.congr fun x hx ↦ (heq hx).symm).differentiableAt (isOpen_ball.mem_nhds hz))

end FM
