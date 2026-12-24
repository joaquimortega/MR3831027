/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Atlas
public import FeketeManifolds.Geometry.Sections
import AnalysisToolkit.Complex.LocalEstimates
import FeketeManifolds.Fock.Basic
import FeketeManifolds.Geometry.Volume

/-!
# The estimates that hold for all line bundles: (10) and Lemma 4
-/

public section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

/-- Multiplication by a complex number of modulus one preserves the volume of `ℂⁿ` and the
balls about the origin. -/
private theorem setIntegral_ball_comp_smul {n : ℕ} (g : Cn n → ℝ) {u : ℂ} (hu : ‖u‖ = 1)
    (t : ℝ) : ∫ w in ball (0 : Cn n) t, g (u • w) = ∫ w in ball (0 : Cn n) t, g w := by
  have h := setIntegral_ball_rotation hu (fun w ↦ (g w : ℂ)) t
  rw [integral_complex_ofReal, integral_complex_ofReal] at h
  exact_mod_cast h

/-- The sub-mean value property of `‖F‖ ^ p` on balls of `ℂⁿ`. -/
private theorem norm_rpow_mul_volume_le {n : ℕ} {F : Cn n → ℂ} {r t p : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 r)) (ht : t < r) (hp : 0 ≤ p) :
    ‖F 0‖ ^ p * volume.real (ball (0 : Cn n) t) ≤ ∫ w in ball (0 : Cn n) t, ‖F w‖ ^ p := by
  have hsub : closedBall (0 : Cn n) t ⊆ ball 0 r := closedBall_subset_ball ht
  have hmem : ∀ w ∈ closedBall (0 : Cn n) t, ∀ u : ℂ, ‖u‖ ≤ 1 →
      u • w ∈ closedBall (0 : Cn n) t := by
    intro w hw u hu
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans hw
  let G : Cn n → ℝ → ℝ := fun w θ ↦ ‖F (circleMap 0 1 θ • w)‖ ^ p
  have hcirc : ∀ θ, ‖circleMap 0 1 θ‖ = 1 := fun θ ↦ by simp
  have hGc : ContinuousOn (Function.uncurry G) (closedBall 0 t ×ˢ Icc 0 (2 * Real.pi)) := by
    refine (ContinuousOn.norm ?_).rpow_const fun _ _ ↦ Or.inr hp
    refine hF.continuousOn.comp (Continuous.continuousOn ?_) fun q hq ↦
      hsub (hmem _ hq.1 _ (hcirc _).le)
    exact ((continuous_circleMap 0 1).comp continuous_snd).smul continuous_fst
  have hGint : Integrable (Function.uncurry G)
      ((volume.restrict (ball (0 : Cn n) t)).prod
        (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
    rw [Measure.prod_restrict]
    exact (hGc.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
      (prod_mono ball_subset_closedBall Ioc_subset_Icc_self)
  have hpt : ∀ w ∈ ball (0 : Cn n) t, ‖F 0‖ ^ p ≤
      (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi), G w θ := by
    intro w hw
    have hw' := ball_subset_closedBall hw
    have hg : DiffContOnCl ℂ (fun u : ℂ ↦ F (u • w)) (ball 0 |(1 : ℝ)|) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [abs_one, closure_ball _ one_ne_zero]
      exact hF.comp (differentiable_id.smul_const w).differentiableOn fun u hu ↦
        hsub (hmem _ hw' _ (mem_closedBall_zero_iff.1 hu))
    have h := AnalysisToolkit.norm_rpow_le_circleAverage hg hp
    rwa [zero_smul, Real.circleAverage_def,
      intervalIntegral.integral_of_le Real.two_pi_pos.le] at h
  have hfin : volume (ball (0 : Cn n) t) ≠ ⊤ := measure_ball_lt_top.ne
  have h1 : ∫ _ in ball (0 : Cn n) t, ‖F 0‖ ^ p ≤
      ∫ w in ball (0 : Cn n) t, (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi), G w θ :=
    setIntegral_mono_on (integrableOn_const hfin) (hGint.integral_prod_left.const_mul _)
      measurableSet_ball hpt
  rw [setIntegral_const, smul_eq_mul, mul_comm, integral_const_mul,
    integral_integral_swap hGint] at h1
  have h2 : ∀ θ, ∫ w in ball (0 : Cn n) t, G w θ = ∫ w in ball (0 : Cn n) t, ‖F w‖ ^ p :=
    fun θ ↦ setIntegral_ball_comp_smul (fun w ↦ ‖F w‖ ^ p) (hcirc θ) t
  simp only [h2, setIntegral_const, Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero,
    smul_eq_mul] at h1
  rwa [inv_mul_cancel_left₀ Real.two_pi_pos.ne'] at h1

/-- The first order Taylor expansion of a weight with bounded second derivatives, with the linear
term written as the real part of a complex linear form. -/
private theorem exists_linear_approx {n : ℕ} {φ : Cn n → ℝ} {a : Cn n} {B r : ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (ball a r)) (hB : ∀ z ∈ ball a r, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ B) :
    ∃ ℓ : Cn n →L[ℂ] ℂ, ∀ w : Cn n, ‖w‖ < r → |φ (a + w) - φ a - (ℓ w).re| ≤ B * ‖w‖ ^ 2 := by
  refine ⟨StrongDual.extendRCLike (fderiv ℝ φ a), fun w hw ↦ ?_⟩
  have hre : (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ φ a) w).re = fderiv ℝ φ a w := by
    simp [StrongDual.extendRCLike_apply]
  rw [hre]
  have har : a ∈ ball a r := mem_ball_self ((norm_nonneg w).trans_lt hw)
  have hB0 : 0 ≤ B := (ContinuousLinearMap.opNorm_nonneg _).trans (hB a har)
  have hsub : closedBall a ‖w‖ ⊆ ball a r := closedBall_subset_ball hw
  have hd : ∀ z ∈ ball a r, DifferentiableAt ℝ φ z := fun z hz ↦
    (hφ.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hd2 : ∀ z ∈ ball a r, DifferentiableAt ℝ (fderiv ℝ φ) z := fun z hz ↦
    ((hφ.contDiffAt (isOpen_ball.mem_nhds hz)).fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero
  have hlip : ∀ z ∈ closedBall a ‖w‖, ‖fderiv ℝ φ z - fderiv ℝ φ a‖ ≤ B * ‖w‖ := by
    intro z hz
    have h := (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le hd2 hB har (hsub hz)
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hz) hB0)
  have h := (convex_closedBall a ‖w‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (fun z hz ↦ hd z (hsub hz)) hlip (mem_closedBall_self (norm_nonneg _))
    (y := a + w) (by simp)
  rw [add_sub_cancel_left, Real.norm_eq_abs] at h
  rwa [pow_two, ← mul_assoc]

/-- The holomorphic function `f (a + w) e^{-k (ℓ w + φ a) / 2}` of the proofs of (10) and of
Lemma 4, and its modulus. -/
private theorem gauge_norm {n : ℕ} (f : Cn n → ℂ) (φ : Cn n → ℝ) (a w : Cn n)
    (ℓ : Cn n →L[ℂ] ℂ) (k : ℕ) :
    ‖f (a + w) * Complex.exp (-(k : ℂ) * (ℓ w + φ a) / 2)‖ =
      ‖f (a + w)‖ * Real.exp (-k * φ (a + w) / 2) *
        Real.exp (k * (φ (a + w) - φ a - (ℓ w).re) / 2) := by
  have hre : (-(k : ℂ) * (ℓ w + φ a) / 2).re = -k * ((ℓ w).re + φ a) / 2 := by
    simp
  rw [norm_mul, Complex.norm_exp, hre, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The holomorphy of the function of `gauge_norm`. -/
private theorem differentiableOn_gauge {n : ℕ} {f : Cn n → ℂ} {a : Cn n} {r s : ℝ}
    (hf : DifferentiableOn ℂ f (ball a r)) (hs : s ≤ r) (ℓ : Cn n →L[ℂ] ℂ) (c : ℂ) (k : ℕ) :
    DifferentiableOn ℂ (fun w ↦ f (a + w) * Complex.exp (-(k : ℂ) * (ℓ w + c) / 2))
      (ball 0 s) := by
  refine (hf.comp (differentiable_id.const_add a).differentiableOn fun w hw ↦ ?_).mul
    (Differentiable.differentiableOn (by fun_prop))
  rw [mem_ball_zero_iff] at hw
  simpa [mem_ball_iff_norm] using hw.trans_le hs

/-- The integral of `‖F‖ ^ p`, for the function of `gauge_norm`, is controlled by the integral
of `(‖f‖ e^{-kφ/2}) ^ p` around `a`. -/
private theorem setIntegral_gauge_le {n : ℕ} {f : Cn n → ℂ} {φ : Cn n → ℝ} {a : Cn n}
    {ℓ : Cn n →L[ℂ] ℂ} {k : ℕ} {t p E : ℝ} (hp : 0 ≤ p)
    (hF : ContinuousOn (fun w ↦ f (a + w) * Complex.exp (-(k : ℂ) * (ℓ w + φ a) / 2))
      (closedBall 0 t))
    (hf : ContinuousOn f (closedBall a t)) (hφ : ContinuousOn φ (closedBall a t))
    (hE : ∀ w ∈ ball (0 : Cn n) t, k * (φ (a + w) - φ a - (ℓ w).re) / 2 ≤ E) :
    ∫ w in ball (0 : Cn n) t, ‖f (a + w) * Complex.exp (-(k : ℂ) * (ℓ w + φ a) / 2)‖ ^ p ≤
      Real.exp (p * E) * ∫ z in ball a t, (‖f z‖ * Real.exp (-k * φ z / 2)) ^ p := by
  let h : Cn n → ℝ := fun z ↦ (‖f z‖ * Real.exp (-k * φ z / 2)) ^ p
  have hhc : ContinuousOn h (closedBall a t) := by
    refine ContinuousOn.rpow_const (hf.norm.mul ?_) fun _ _ ↦ Or.inr hp
    exact Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul hφ).div_const _)
  have hhint : IntegrableOn (fun w ↦ h (a + w)) (ball 0 t) := by
    refine (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : Cn n) t) ?_).mono_set
      ball_subset_closedBall
    refine hhc.comp (continuous_const_add a).continuousOn fun w hw ↦ ?_
    simpa [mem_closedBall_iff_norm] using hw
  have htrans : ∫ w in ball (0 : Cn n) t, h (a + w) = ∫ z in ball a t, h z := by
    have h' := (measurePreserving_add_left volume a).setIntegral_preimage_emb
      (Homeomorph.addLeft a).measurableEmbedding h (ball a t)
    rwa [preimage_add_ball, sub_self] at h'
  change _ ≤ _ * ∫ z in ball a t, h z
  rw [← htrans, ← integral_const_mul]
  refine setIntegral_mono_on ?_ (hhint.const_mul _) measurableSet_ball fun w hw ↦ ?_
  · exact ((hF.norm.rpow_const fun _ _ ↦ Or.inr hp).integrableOn_compact
      (isCompact_closedBall (0 : Cn n) t)).mono_set ball_subset_closedBall
  change _ ≤ Real.exp (p * E) * (‖f (a + w)‖ * Real.exp (-k * φ (a + w) / 2)) ^ p
  rw [gauge_norm f φ a w ℓ k, Real.mul_rpow (by positivity) (Real.exp_nonneg _), mul_comm,
    ← Real.exp_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  rw [mul_comm p]
  exact mul_le_mul_of_nonneg_right (hE w hw) hp

/-- The sub-mean value property (10) for a function that is holomorphic near one point. -/
theorem norm_rpow_le_of_holomorphic (n : ℕ) (B r p : ℝ) (hr : 0 < r) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : Cn n → ℝ) (a : Cn n), ContDiffOn ℝ ∞ φ (ball a r) →
      (∀ z ∈ ball a r, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ B) → ∀ k : ℕ, 1 ≤ k → ∀ f : Cn n → ℂ,
        DifferentiableOn ℂ f (ball a r) → ∀ t : ℝ, 0 < t → t ≤ r / (2 * √k) →
          (‖f a‖ * Real.exp (-k * φ a / 2)) ^ p ≤
            C / t ^ (2 * n) * ∫ z in ball a t, (‖f z‖ * Real.exp (-k * φ z / 2)) ^ p := by
  set B' := max B 0 with hB'
  set v := volume.real (ball (0 : Cn n) 1) with hv
  have hv0 : 0 < v :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨Real.exp (p * (B' * r ^ 2 / 8)) / v, by positivity,
    fun φ a hφ hB k hk f hf t ht htr ↦ ?_⟩
  have hk1 : 1 ≤ √(k : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hk
  have htr2 : t ≤ r / 2 := htr.trans (div_le_div_of_nonneg_left hr.le two_pos (by linarith))
  have htr' : t < r := htr2.trans_lt (half_lt_self hr)
  obtain ⟨ℓ, hℓ⟩ := exists_linear_approx hφ
    fun z hz ↦ (hB z hz).trans (le_max_left B 0)
  let F : Cn n → ℂ := fun w ↦ f (a + w) * Complex.exp (-(k : ℂ) * (ℓ w + φ a) / 2)
  have hF : DifferentiableOn ℂ F (ball 0 r) := differentiableOn_gauge hf le_rfl ℓ _ k
  have hkt : k * t ^ 2 ≤ r ^ 2 / 4 := by
    have h : √k * t ≤ r / 2 := by
      rw [le_div_iff₀ (by positivity)] at htr
      linarith
    have := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)] at this
    linarith
  have hsub : closedBall a t ⊆ ball a r := closedBall_subset_ball htr'
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hE : ∀ w ∈ ball (0 : Cn n) t,
      k * (φ (a + w) - φ a - (ℓ w).re) / 2 ≤ B' * r ^ 2 / 8 := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    have hR := (le_abs_self _).trans (hℓ w (hw.trans htr'))
    have h1 : k * ‖w‖ ^ 2 ≤ r ^ 2 / 4 := le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hw.le 2) (Nat.cast_nonneg _)) hkt
    have h2 := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) k)
    have h3 := mul_le_mul_of_nonneg_left h1 (le_max_right B 0)
    rw [← hB'] at h3
    linarith
  have hle := setIntegral_gauge_le (ℓ := ℓ) (k := k) hp0
    (hF.continuousOn.mono (closedBall_subset_ball htr')) (hf.continuousOn.mono hsub)
    (hφ.continuousOn.mono hsub) hE
  have hsm := norm_rpow_mul_volume_le hF htr' hp0
  have hF0 : ‖F 0‖ = ‖f a‖ * Real.exp (-k * φ a / 2) := by
    have := gauge_norm f φ a 0 ℓ k
    simpa [F] using this
  have hvol : volume.real (ball (0 : Cn n) t) = t ^ (2 * n) * v := by
    rw [hv, Measure.real, Measure.real, Measure.addHaar_ball_of_pos volume _ ht,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_real_of_complex,
      finrank_euclideanSpace_fin]
  rw [hF0, hvol] at hsm
  have hfin := hsm.trans hle
  rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm v]
  exact hfin

/-- The error made in replacing `h` by `h e^x`. -/
private theorem abs_sub_mul_exp_le {h x M α β : ℝ} (hh : 0 ≤ h) (hhM : h ≤ M)
    (hα : |x| ≤ α) (hβ : |x| ≤ β) : |h - h * Real.exp x| ≤ M * (β * Real.exp α) := by
  have hexp : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 1
    simpa [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real] using this
  rw [abs_sub_comm, ← mul_sub_one, abs_mul, abs_of_nonneg hh]
  refine mul_le_mul hhM (hexp.trans ?_) (abs_nonneg _) (hh.trans hhM)
  exact mul_le_mul hβ (Real.exp_le_exp.2 hα) (Real.exp_nonneg _) ((abs_nonneg _).trans hβ)

/-- The Lipschitz estimate at the centre given by the Schwarz lemma. -/
private theorem norm_sub_le_of_bound {n : ℕ} {F : Cn n → ℂ} {R M : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 R)) (hM : ∀ w : Cn n, ‖w‖ < R → ‖F w‖ ≤ M) {w : Cn n}
    (hw : ‖w‖ < R) : ‖F w - F 0‖ ≤ 2 * M / R * ‖w‖ := by
  have hR : 0 < R := (norm_nonneg _).trans_lt hw
  have hmaps : MapsTo F (ball 0 R) (closedBall (F 0) (2 * M)) := by
    intro v hv
    rw [mem_closedBall, dist_eq_norm, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hM v (mem_ball_zero_iff.1 hv))
      (hM 0 (by simpa using hR)))
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hF hmaps (mem_ball_zero_iff.2 hw)
  simpa [dist_eq_norm] using this

/-- **Lemma 4** in the form that is used: a holomorphic function with `|f|² e^{-kφ} ≤ M²` near `z`
has `|f| e^{-kφ/2}` with Lipschitz constant `≤ C √k M`. The constant depends on bounds of the first
two derivatives of `φ`. -/
theorem abs_norm_sub_le_of_holomorphic (n : ℕ) (B r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : Cn n → ℝ) (a : Cn n), ContDiffOn ℝ ∞ φ (ball a r) →
      (∀ z ∈ ball a r, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ B) → ∀ k : ℕ, 1 ≤ k → ∀ f : Cn n → ℂ,
        DifferentiableOn ℂ f (ball a r) → ∀ M : ℝ,
          (∀ z ∈ ball a r, ‖f z‖ * Real.exp (-k * φ z / 2) ≤ M) → ∀ z ∈ ball a (r / (2 * √k)),
            |‖f z‖ * Real.exp (-k * φ z / 2) - ‖f a‖ * Real.exp (-k * φ a / 2)| ≤
              C * √k * M * dist z a := by
  set B' := max B 0
  have hB0 : 0 ≤ B' := le_max_right _ _
  refine ⟨2 * Real.exp (B' * r ^ 2 / 2) / r + Real.exp (B' * r ^ 2 / 8) * B' * r / 4,
    by positivity, fun φ a hφ hB k hk f hf M hM z hz ↦ ?_⟩
  have hk1 : 1 ≤ √(k : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hk
  have hk0 : (0 : ℝ) < √k := zero_lt_one.trans_le hk1
  have hksq : (√(k : ℝ)) ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM a (mem_ball_self hr))
  obtain ⟨ℓ, hℓ⟩ := exists_linear_approx hφ
    fun z hz ↦ (hB z hz).trans (le_max_left B 0)
  let F : Cn n → ℂ := fun w ↦ f (a + w) * Complex.exp (-(k : ℂ) * (ℓ w + φ a) / 2)
  set R := r / √k with hR
  have hR0 : 0 < R := div_pos hr hk0
  have hRr : R ≤ r := div_le_self hr.le hk1
  have hF : DifferentiableOn ℂ F (ball 0 R) := differentiableOn_gauge hf hRr ℓ _ k
  have hkR : ∀ w : Cn n, ‖w‖ ≤ R → k * ‖w‖ ^ 2 ≤ r ^ 2 := by
    intro w hw
    rw [hR, le_div_iff₀ hk0] at hw
    have := pow_le_pow_left₀ (by positivity) hw 2
    rw [mul_pow, hksq] at this
    linarith
  have hE : ∀ w : Cn n, ‖w‖ < R →
      |k * (φ (a + w) - φ a - (ℓ w).re) / 2| ≤ B' * (k * ‖w‖ ^ 2) / 2 := by
    intro w hw
    rw [abs_div, abs_mul, Nat.abs_cast, abs_two]
    have := mul_le_mul_of_nonneg_left (hℓ w (hw.trans_le hRr)) (Nat.cast_nonneg (α := ℝ) k)
    linarith
  have hmemr : ∀ w : Cn n, ‖w‖ < R → a + w ∈ ball a r := fun w hw ↦ by
    simpa [mem_ball_iff_norm] using hw.trans_le hRr
  have hbound : ∀ w : Cn n, ‖w‖ < R → ‖F w‖ ≤ M * Real.exp (B' * r ^ 2 / 2) := by
    intro w hw
    rw [gauge_norm f φ a w ℓ k]
    refine mul_le_mul (hM _ (hmemr w hw)) (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) hM0
    refine (le_abs_self _).trans ((hE w hw).trans ?_)
    have := mul_le_mul_of_nonneg_left (hkR w hw.le) hB0
    linarith
  set w := z - a with hw
  have hzw : z = a + w := by simp [hw]
  have hwR : ‖w‖ < R / 2 := by
    rw [mem_ball_iff_norm] at hz
    rwa [hR, div_div, mul_comm]
  have hwR' : ‖w‖ < R := hwR.trans (half_lt_self hR0)
  have hkw : √k * ‖w‖ ≤ r / 2 := by
    rw [hR, div_div, lt_div_iff₀ (by positivity)] at hwR
    linarith
  have hschwarz := norm_sub_le_of_bound hF hbound hwR'
  -- the error of the weight
  set h := ‖f z‖ * Real.exp (-k * φ z / 2) with hh
  set x := k * (φ (a + w) - φ a - (ℓ w).re) / 2
  have hFw : ‖F w‖ = h * Real.exp x := by
    rw [hh, hzw]
    exact gauge_norm f φ a w ℓ k
  have hF0 : ‖F 0‖ = ‖f a‖ * Real.exp (-k * φ a / 2) := by
    have := gauge_norm f φ a 0 ℓ k
    simpa [F] using this
  have hh0 : 0 ≤ h := by positivity
  have hhM : h ≤ M := by
    rw [hh, hzw]
    exact hM _ (hmemr w hwR')
  have hxb : |x| ≤ B' * (k * ‖w‖ ^ 2) / 2 := hE w hwR'
  have hxb' : |x| ≤ B' * r ^ 2 / 8 := by
    have h1 := pow_le_pow_left₀ (by positivity) hkw 2
    rw [mul_pow, hksq] at h1
    have := mul_le_mul_of_nonneg_left h1 hB0
    linarith
  have hxk : |x| ≤ B' * r / 4 * (√k * ‖w‖) := by
    refine hxb.trans ?_
    have h1 : k * ‖w‖ ^ 2 = (√k * ‖w‖) * (√k * ‖w‖) := by
      rw [← pow_two, mul_pow, hksq]
    have h2 := mul_le_mul_of_nonneg_right hkw (show 0 ≤ √k * ‖w‖ by positivity)
    have := mul_le_mul_of_nonneg_left h2 hB0
    rw [h1]
    linarith
  have herr : |h - ‖F w‖| ≤
      M * (B' * r / 4 * (√k * ‖w‖) * Real.exp (B' * r ^ 2 / 8)) := by
    rw [hFw]
    exact abs_sub_mul_exp_le hh0 hhM hxb' hxk
  have hmain : |‖F w‖ - ‖F 0‖| ≤ 2 * (M * Real.exp (B' * r ^ 2 / 2)) / R * ‖w‖ :=
    (abs_norm_sub_norm_le _ _).trans hschwarz
  rw [← hF0, dist_eq_norm, ← hw]
  refine (abs_sub_le h ‖F w‖ ‖F 0‖).trans ((add_le_add herr hmain).trans_eq ?_)
  rw [hR]
  field_simp
  ring

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The image in a chart of a good atlas of the volume on the preimage of a Euclidean ball. -/
private theorem map_restrict_image_symm (𝒜 : GoodAtlas n X V) (j : Fin 𝒜.N) {a : Cn n} {t : ℝ}
    (htar : ball a t ⊆ (𝒜.e j).target) :
    AEMeasurable (𝒜.e j) (V.restrict ((𝒜.e j).symm '' ball a t)) ∧
      (V.restrict ((𝒜.e j).symm '' ball a t)).map (𝒜.e j) =
        (volume.restrict (ball a t)).withDensity fun z ↦ ENNReal.ofReal (𝒜.w j z) := by
  set e := 𝒜.e j with he
  set S := e.symm '' ball a t
  have hSeq : S = e.source ∩ e ⁻¹' ball a t := e.symm_image_eq_source_inter_preimage htar
  have hSo : IsOpen S := hSeq ▸ e.isOpen_inter_preimage isOpen_ball
  have hSs : S ⊆ e.source := hSeq ▸ inter_subset_left
  have heS : AEMeasurable e (V.restrict S) :=
    (e.continuousOn.mono hSs).aemeasurable hSo.measurableSet
  refine ⟨heS, Measure.ext fun T hT ↦ ?_⟩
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
  have himg : e '' (e ⁻¹' T ∩ S) = T ∩ ball a t := by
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
    𝒜.volume_eq j _ (inter_subset_right.trans hSs) hmeas, ← he, himg, withDensity_apply _ hT,
    Measure.restrict_restrict hT]

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- In a chart of a good atlas, the integral over a Euclidean ball is controlled by the integral
over its image in `X`. -/
private theorem setIntegral_comp_symm_le (𝒜 : GoodAtlas n X V) (j : Fin 𝒜.N)
    {g : X → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) {a : Cn n} {t : ℝ}
    (hat : ball a t ⊆ closedBall (𝒜.c j) (4 * 𝒜.ρ)) :
    ∫ z in ball a t, g ((𝒜.e j).symm z) ≤
      𝒜.A * ∫ x in (𝒜.e j).symm '' ball a t, g x ∂V := by
  set e := 𝒜.e j
  have htar : ball a t ⊆ e.target := hat.trans (𝒜.closedBall_subset j)
  set S := e.symm '' ball a t
  have hSeq : S = e.source ∩ e ⁻¹' ball a t := e.symm_image_eq_source_inter_preimage htar
  have hSo : IsOpen S := hSeq ▸ e.isOpen_inter_preimage isOpen_ball
  have hSs : S ⊆ e.source := hSeq ▸ inter_subset_left
  obtain ⟨heS, hmap⟩ := map_restrict_image_symm 𝒜 j htar
  have hw : ContinuousOn (𝒜.w j) (ball a t) := (𝒜.contDiffOn_w j).continuousOn.mono htar
  have hwm : AEMeasurable (fun z ↦ ENNReal.ofReal (𝒜.w j z)) (volume.restrict (ball a t)) :=
    (hw.aemeasurable measurableSet_ball).ennreal_ofReal
  have hgc : ContinuousOn (fun z ↦ g (e.symm z)) (ball a t) :=
    hg.comp_continuousOn (e.continuousOn_symm.mono htar)
  have hint : ∫ x in S, g x ∂V = ∫ z in ball a t, (ENNReal.ofReal (𝒜.w j z)).toReal •
      g (e.symm z) := by
    have h1 : ∫ x in S, g x ∂V = ∫ x in S, g (e.symm (e x)) ∂V :=
      setIntegral_congr_fun hSo.measurableSet fun x hx ↦ by
        simp only [e.left_inv (hSs hx)]
    have h2 : AEStronglyMeasurable (fun z ↦ g (e.symm z)) ((V.restrict S).map e) := by
      rw [hmap]
      exact (hgc.aestronglyMeasurable measurableSet_ball).mono_ac
        (withDensity_absolutelyContinuous _ _)
    rw [h1, ← integral_map heS h2, hmap,
      integral_withDensity_eq_integral_toReal_smul₀ hwm
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hA : 0 < 𝒜.A := zero_lt_one.trans_le 𝒜.one_le_A
  have hwb : ∀ z ∈ ball a t, 𝒜.A⁻¹ ≤ 𝒜.w j z ∧ 𝒜.w j z ≤ 𝒜.A := fun z hz ↦
    𝒜.w_mem j z (hat hz)
  have hbd : IntegrableOn (fun z ↦ g (e.symm z)) (ball a t) := by
    have hc : ContinuousOn (fun z ↦ g (e.symm z)) (closedBall (𝒜.c j) (4 * 𝒜.ρ)) :=
      hg.comp_continuousOn (e.continuousOn_symm.mono (𝒜.closedBall_subset j))
    exact (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set hat
  have hbdw : IntegrableOn (fun z ↦ (ENNReal.ofReal (𝒜.w j z)).toReal • g (e.symm z))
      (ball a t) := by
    refine Integrable.mono' (hbd.const_mul 𝒜.A) ?_ ?_
    · exact ((hwm.ennreal_toReal).aestronglyMeasurable).smul
        (hgc.aestronglyMeasurable measurableSet_ball)
    · refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz ↦ ?_)
      have hw0 : 0 ≤ 𝒜.w j z := (inv_nonneg.2 hA.le).trans (hwb z hz).1
      rw [ENNReal.toReal_ofReal hw0, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hw0 (hg0 _))]
      exact mul_le_mul_of_nonneg_right (hwb z hz).2 (hg0 _)
  rw [hint, ← integral_const_mul]
  refine setIntegral_mono_on hbd (hbdw.const_mul _) measurableSet_ball fun z hz ↦ ?_
  have hw0 : 0 ≤ 𝒜.w j z := (inv_nonneg.2 hA.le).trans (hwb z hz).1
  rw [ENNReal.toReal_ofReal hw0, smul_eq_mul, ← mul_assoc]
  refine le_mul_of_one_le_left (hg0 _) ?_
  have := mul_le_mul_of_nonneg_left (hwb z hz).1 hA.le
  rwa [mul_inv_cancel₀ hA.ne'] at this

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] [MeasurableSpace X] in
/-- A section of `Lᵏ` in a chart and a frame: its pointwise norm and its holomorphy. -/
private theorem section_in_chart (L : HermitianLineBundle n X) (k : ℕ) {u : L.ι → X → ℂ}
    (hu : u ∈ (L.pow k).sections) (i : L.ι) {e : OpenPartialHomeomorph X (Cn n)}
    (he : e ∈ atlas (Cn n) X) :
    (∀ y ∈ L.U i, ‖(L.pow k).val u y‖ = ‖u i y‖ * Real.exp (-k * L.φ i y / 2)) ∧
      DifferentiableOn ℂ (fun z ↦ u i (e.symm z))
        (e.target ∩ e.symm ⁻¹' L.U i) ∧
      Continuous fun y ↦ ‖(L.pow k).val u y‖ := by
  refine ⟨fun y hy ↦ ?_, ?_, ?_⟩
  · have h := (L.pow k).val_mul_conj_val hu hu (i := i) hy
    have h2 := congrArg (fun c : ℂ ↦ ‖c‖) h
    simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_exp] at h2
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [pow_two, mul_pow, pow_two (‖u i y‖), pow_two (Real.exp _), ← Real.exp_add]
    refine h2.trans ?_
    change _ * Real.exp (-((k : ℝ) * L.φ i y)) = _
    ring_nf
  · have : IsManifold 𝓘(ℂ, Cn n) 1 X := IsManifold.of_le (n := ∞) (by simp)
    rw [← mdifferentiableOn_iff_differentiableOn]
    exact (hu.1 i).comp ((mdifferentiableOn_atlas_symm he).mono
      inter_subset_left) fun z hz ↦ hz.2
  · have h := ((L.pow k).isSectionSpace.continuous_mul_conj _
      (Submodule.mem_map_of_mem hu) _ (Submodule.mem_map_of_mem hu)).norm.sqrt
    refine h.congr fun y ↦ ?_
    change √‖(L.pow k).val u y * conj ((L.pow k).val u y)‖ = _
    rw [norm_mul, Complex.norm_conj, Real.sqrt_mul_self (norm_nonneg _)]

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- The chart of a good atlas used at a point. -/
private theorem exists_chart_ball (𝒜 : GoodAtlas n X V) (x : X) :
    ∃ j, x ∈ (𝒜.e j).source ∧
      ball (𝒜.e j x) 𝒜.ρ ⊆ closedBall (𝒜.c j) (3 * 𝒜.ρ) ∧
      𝒜.e j x ∈ closedBall (𝒜.c j) (3 * 𝒜.ρ) := by
  have hρ := 𝒜.ρ_pos
  obtain ⟨j, hx, hc⟩ := 𝒜.cover x
  rw [mem_ball] at hc
  refine ⟨j, hx, fun z hz ↦ ?_, mem_closedBall.2 (by linarith)⟩
  exact ball_subset_closedBall.trans (closedBall_subset_closedBall' (by linarith)) hz

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- A bound for the second derivatives of the weights in the charts of a good atlas. -/
private theorem exists_bound_weights (L : HermitianLineBundle n X) (𝒜 : GoodAtlas n X V)
    (i : Fin 𝒜.N → L.ι)
    (hi : ∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ L.U (i j)) :
    ∃ B : ℝ, ∀ j, ContDiffOn ℝ ∞ (fun z ↦ L.φ (i j) ((𝒜.e j).symm z))
        ((𝒜.e j).target ∩ (𝒜.e j).symm ⁻¹' L.U (i j)) ∧
      ∀ z ∈ closedBall (𝒜.c j) (3 * 𝒜.ρ),
        ‖fderiv ℝ (fderiv ℝ fun z ↦ L.φ (i j) ((𝒜.e j).symm z)) z‖ ≤ B := by
  have hρ := 𝒜.ρ_pos
  -- the weights in the charts and a bound of their second derivatives
  let ψ : Fin 𝒜.N → Cn n → ℝ := fun j z ↦ L.φ (i j) ((𝒜.e j).symm z)
  let W : Fin 𝒜.N → Set (Cn n) := fun j ↦ (𝒜.e j).target ∩ (𝒜.e j).symm ⁻¹' L.U (i j)
  have hWo : ∀ j, IsOpen (W j) := fun j ↦
    (𝒜.e j).isOpen_inter_preimage_symm (L.isOpen_U _)
  have h4W : ∀ j, closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ W j := fun j z hz ↦
    ⟨𝒜.closedBall_subset j hz, hi j (mem_image_of_mem _ hz)⟩
  have hψ : ∀ j, ContDiffOn ℝ ∞ (ψ j) (W j) := by
    intro j
    rw [← contMDiffOn_iff_contDiffOn]
    refine (L.contMDiffOn_φ (i j)).comp ?_ fun z hz ↦ hz.2
    exact (contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, Cn n)) (n := ∞)
      (IsManifold.subset_maximalAtlas (𝒜.mem_atlas j))).mono
      inter_subset_left
  have h3 : ∀ j, closedBall (𝒜.c j) (3 * 𝒜.ρ) ⊆ W j := fun j ↦
    (closedBall_subset_closedBall (by linarith)).trans (h4W j)
  have hB : ∀ j, ∃ B, ∀ z ∈ closedBall (𝒜.c j) (3 * 𝒜.ρ), ‖fderiv ℝ (fderiv ℝ (ψ j)) z‖ ≤ B := by
    intro j
    have h := (hψ j).fderiv_of_isOpen (m := ∞) (hWo j) le_rfl
    have hc := (h.continuousOn_fderiv_of_isOpen (hWo j) (WithTop.coe_le_coe.2 le_top)).mono (h3 j)
    obtain ⟨B, hB⟩ := (isCompact_closedBall (𝒜.c j) (3 * 𝒜.ρ)).exists_bound_of_continuousOn
      hc.norm
    exact ⟨B, fun z hz ↦ (Real.le_norm_self _).trans (hB z hz)⟩
  choose B₀ hB₀ using hB
  set B := ∑ j, |B₀ j|
  have hBj : ∀ j, ∀ z ∈ closedBall (𝒜.c j) (3 * 𝒜.ρ), ‖fderiv ℝ (fderiv ℝ (ψ j)) z‖ ≤ B :=
    fun j z hz ↦ (hB₀ j z hz).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j ↦ |B₀ j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)))
  exact ⟨B, fun j ↦ ⟨hψ j, hBj j⟩⟩

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The sub-mean value property (10) for the powers of `L`. -/
private theorem submean_system [IsFiniteMeasure V] (L : HermitianLineBundle n X)
    (𝒜 : GoodAtlas n X V)
    (i : Fin 𝒜.N → L.ι)
    (hi : ∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ L.U (i j)) (B : ℝ)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun z ↦ L.φ (i j) ((𝒜.e j).symm z))
        ((𝒜.e j).target ∩ (𝒜.e j).symm ⁻¹' L.U (i j)) ∧
      ∀ z ∈ closedBall (𝒜.c j) (3 * 𝒜.ρ),
        ‖fderiv ℝ (fderiv ℝ fun z ↦ L.φ (i j) ((𝒜.e j).symm z)) z‖ ≤ B) (p : ℝ)
    (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ s ∈ L.system.H k, ∀ x, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ‖s x‖ ^ p ≤ C * (√k / δ) ^ (2 * n) * ∫ y in ball x (δ / √k), ‖s y‖ ^ p ∂V := by
  have hρ := 𝒜.ρ_pos
  have hA : 0 < 𝒜.A := zero_lt_one.trans_le 𝒜.one_le_A
  let ψ : Fin 𝒜.N → Cn n → ℝ := fun j z ↦ L.φ (i j) ((𝒜.e j).symm z)
  let W : Fin 𝒜.N → Set (Cn n) := fun j ↦ (𝒜.e j).target ∩ (𝒜.e j).symm ⁻¹' L.U (i j)
  have h3 : ∀ j, closedBall (𝒜.c j) (3 * 𝒜.ρ) ⊆ W j := fun j z hz ↦ by
    have h4 := closedBall_subset_closedBall (by linarith : 3 * 𝒜.ρ ≤ 4 * 𝒜.ρ) hz
    exact ⟨𝒜.closedBall_subset j h4, hi j (mem_image_of_mem _ h4)⟩
  have hψ : ∀ j, ContDiffOn ℝ ∞ (ψ j) (W j) := fun j ↦ (hB j).1
  have hBj : ∀ j, ∀ z ∈ closedBall (𝒜.c j) (3 * 𝒜.ρ), ‖fderiv ℝ (fderiv ℝ (ψ j)) z‖ ≤ B :=
    fun j ↦ (hB j).2
  have hloc := exists_chart_ball 𝒜
  have hsec : ∀ (k : ℕ) (u : L.ι → X → ℂ), u ∈ (L.pow k).sections → ∀ (j : Fin 𝒜.N),
      (∀ y ∈ L.U (i j), ‖(L.pow k).val u y‖ = ‖u (i j) y‖ * Real.exp (-k * L.φ (i j) y / 2)) ∧
      DifferentiableOn ℂ (fun z ↦ u (i j) ((𝒜.e j).symm z)) (W j) ∧
      Continuous fun y ↦ ‖(L.pow k).val u y‖ :=
    fun k u hu j ↦ section_in_chart L k hu (i j) (𝒜.mem_atlas j)
  obtain ⟨C, hC, hsm⟩ := norm_rpow_le_of_holomorphic n B 𝒜.ρ p hρ hp
  set m := min (𝒜.ρ / 2) 𝒜.A⁻¹
  have hm0 : 0 < m := lt_min (half_pos hρ) (inv_pos.2 hA)
  refine ⟨C * 𝒜.A / m ^ (2 * n), by positivity, ?_⟩
  rintro k hk _ ⟨u, hu, rfl⟩ x δ hδ hδ1
  obtain ⟨j, hx, hball, ha⟩ := hloc x
  obtain ⟨hval, hf, hcont⟩ := hsec k u hu j
  change ‖(L.pow k).val u x‖ ^ p ≤ C * 𝒜.A / m ^ (2 * n) * (√k / δ) ^ (2 * n) *
    ∫ y in ball x (δ / √k), ‖(L.pow k).val u y‖ ^ p ∂V
  set a := 𝒜.e j x
  have hk0 : (0 : ℝ) < √k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  set t := m * δ / √k with ht
  have ht0 : 0 < t := by positivity
  have htρ : t ≤ 𝒜.ρ / (2 * √k) := by
    rw [ht, ← div_div]
    refine div_le_div_of_nonneg_right ?_ hk0.le
    exact (mul_le_of_le_one_right hm0.le hδ1).trans (min_le_left _ _)
  have htρ' : t ≤ 𝒜.ρ := by
    have h1 : (1 : ℝ) ≤ √k := by
      rw [Real.one_le_sqrt]
      exact_mod_cast hk
    exact htρ.trans (div_le_self hρ.le (by linarith))
  have hat : ball a t ⊆ closedBall (𝒜.c j) (3 * 𝒜.ρ) := (ball_subset_ball htρ').trans hball
  have h := hsm (ψ j) a ((hψ j).mono (hball.trans (h3 j)))
    (fun z hz ↦ hBj j z (hball hz)) k hk _ (hf.mono (hball.trans (h3 j))) t ht0 htρ
  have hxa : (𝒜.e j).symm a = x := (𝒜.e j).left_inv hx
  have haU : x ∈ L.U (i j) := hxa ▸ (h3 j ha).2
  simp only [ψ, hxa, ← hval x haU] at h
  have h4 : ball a t ⊆ closedBall (𝒜.c j) (4 * 𝒜.ρ) :=
    hat.trans (closedBall_subset_closedBall (by linarith))
  have hgc : Continuous fun y ↦ ‖(L.pow k).val u y‖ ^ p :=
    hcont.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hp)
  have hint : ∫ z in ball a t, (‖u (i j) ((𝒜.e j).symm z)‖ *
        Real.exp (-k * L.φ (i j) ((𝒜.e j).symm z) / 2)) ^ p ≤
      𝒜.A * ∫ y in ball x (δ / √k), ‖(L.pow k).val u y‖ ^ p ∂V := by
    rw [setIntegral_congr_fun measurableSet_ball fun z hz ↦ by
      rw [← hval _ (h3 j (hat hz)).2]]
    refine (setIntegral_comp_symm_le 𝒜 j hgc (fun _ ↦ by positivity) h4).trans ?_
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_set ?_
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall ?_)) hA.le
    · exact (hgc.continuousOn.integrableOn_compact isCompact_univ).mono_set (subset_univ _)
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball, ← hxa]
    refine (𝒜.dist_le j z (h4 hz) a (closedBall_subset_closedBall (by linarith) ha)).trans_lt ?_
    refine (mul_lt_mul_of_pos_left (mem_ball.1 hz) hA).trans_le ?_
    rw [ht, ← mul_div_assoc, ← mul_assoc]
    refine div_le_div_of_nonneg_right (mul_le_of_le_one_left hδ.le ?_) hk0.le
    have := mul_le_mul_of_nonneg_left (min_le_right (𝒜.ρ / 2) 𝒜.A⁻¹) hA.le
    rwa [mul_inv_cancel₀ hA.ne'] at this
  refine h.trans ((mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq ?_)
  rw [ht]
  simp only [div_pow, mul_pow]
  field_simp

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- Lemma 4 for the powers of `L`. -/
private theorem lipschitz_system (L : HermitianLineBundle n X) (𝒜 : GoodAtlas n X V)
    (i : Fin 𝒜.N → L.ι)
    (hi : ∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ L.U (i j)) (B : ℝ)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun z ↦ L.φ (i j) ((𝒜.e j).symm z))
        ((𝒜.e j).target ∩ (𝒜.e j).symm ⁻¹' L.U (i j)) ∧
      ∀ z ∈ closedBall (𝒜.c j) (3 * 𝒜.ρ),
        ‖fderiv ℝ (fderiv ℝ fun z ↦ L.φ (i j) ((𝒜.e j).symm z)) z‖ ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ s ∈ L.system.H k, ∀ M : ℝ, (∀ x, ‖s x‖ ≤ M) →
      ∀ x y, |‖s x‖ - ‖s y‖| ≤ C * √k * M * dist x y := by
  have hρ := 𝒜.ρ_pos
  have hA : 0 < 𝒜.A := zero_lt_one.trans_le 𝒜.one_le_A
  let ψ : Fin 𝒜.N → Cn n → ℝ := fun j z ↦ L.φ (i j) ((𝒜.e j).symm z)
  let W : Fin 𝒜.N → Set (Cn n) := fun j ↦ (𝒜.e j).target ∩ (𝒜.e j).symm ⁻¹' L.U (i j)
  have h3 : ∀ j, closedBall (𝒜.c j) (3 * 𝒜.ρ) ⊆ W j := fun j z hz ↦ by
    have h4 := closedBall_subset_closedBall (by linarith : 3 * 𝒜.ρ ≤ 4 * 𝒜.ρ) hz
    exact ⟨𝒜.closedBall_subset j h4, hi j (mem_image_of_mem _ h4)⟩
  have hψ : ∀ j, ContDiffOn ℝ ∞ (ψ j) (W j) := fun j ↦ (hB j).1
  have hBj : ∀ j, ∀ z ∈ closedBall (𝒜.c j) (3 * 𝒜.ρ), ‖fderiv ℝ (fderiv ℝ (ψ j)) z‖ ≤ B :=
    fun j ↦ (hB j).2
  have hloc := exists_chart_ball 𝒜
  have hsec : ∀ (k : ℕ) (u : L.ι → X → ℂ), u ∈ (L.pow k).sections → ∀ (j : Fin 𝒜.N),
      (∀ y ∈ L.U (i j), ‖(L.pow k).val u y‖ = ‖u (i j) y‖ * Real.exp (-k * L.φ (i j) y / 2)) ∧
      DifferentiableOn ℂ (fun z ↦ u (i j) ((𝒜.e j).symm z)) (W j) ∧
      Continuous fun y ↦ ‖(L.pow k).val u y‖ :=
    fun k u hu j ↦ section_in_chart L k hu (i j) (𝒜.mem_atlas j)
  obtain ⟨C, hC, hlip⟩ := abs_norm_sub_le_of_holomorphic n B 𝒜.ρ hρ
  refine ⟨C * 𝒜.A + 2 * 𝒜.A ^ 2 / 𝒜.ρ, by positivity, ?_⟩
  rintro k hk _ ⟨u, hu, rfl⟩ M hM x y
  change ∀ z, ‖(L.pow k).val u z‖ ≤ M at hM
  change |‖(L.pow k).val u x‖ - ‖(L.pow k).val u y‖| ≤ _
  have hk0 : (0 : ℝ) < √k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hk1 : (1 : ℝ) ≤ √k := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hk
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  have hrhs : (C * 𝒜.A + 2 * 𝒜.A ^ 2 / 𝒜.ρ) * √k * M * dist x y =
      C * √k * M * (𝒜.A * dist x y) + M * (2 * 𝒜.A ^ 2 * √k * dist x y / 𝒜.ρ) := by ring
  rw [hrhs]
  rcases lt_or_ge (dist x y) (𝒜.ρ / (2 * 𝒜.A ^ 2 * √k)) with hd | hd
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    obtain ⟨j, hx, hball, ha⟩ := hloc x
    obtain ⟨hval, hf, -⟩ := hsec k u hu j
    set a := 𝒜.e j x
    have hxa : (𝒜.e j).symm a = x := (𝒜.e j).left_inv hx
    have hdA : dist x y < 𝒜.ρ / 𝒜.A := by
      refine hd.trans_le (div_le_div_of_nonneg_left hρ.le hA ?_)
      have h1 : 𝒜.A ≤ 𝒜.A ^ 2 := le_self_pow₀ 𝒜.one_le_A two_ne_zero
      have h2 := le_mul_of_one_le_right (show 0 ≤ 2 * 𝒜.A ^ 2 by positivity) hk1
      linarith
    obtain ⟨z, hz, hzy⟩ := 𝒜.surj j a ha y (by rwa [hxa])
    have hza : dist z a ≤ 𝒜.A * dist x y := by
      have := 𝒜.le_dist j z (ball_subset_closedBall hz) a
        (closedBall_subset_closedBall (by linarith) ha)
      rwa [hzy, hxa, dist_comm y] at this
    have hzs : z ∈ ball a (𝒜.ρ / (2 * √k)) := by
      refine mem_ball.2 (hza.trans_lt ((mul_lt_mul_of_pos_left hd hA).trans_le ?_))
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have := le_mul_of_one_le_left (show 0 ≤ 𝒜.ρ * (2 * 𝒜.A * √k) by positivity) 𝒜.one_le_A
      linarith
    have hzρ : z ∈ ball a 𝒜.ρ :=
      ball_subset_ball (div_le_self hρ.le (by linarith)) hzs
    have h := hlip (ψ j) a ((hψ j).mono (hball.trans (h3 j)))
      (fun z hz ↦ hBj j z (hball hz)) k hk _ (hf.mono (hball.trans (h3 j))) M
      (fun w hw ↦ by
        rw [← hval _ (h3 j (hball hw)).2]
        exact hM _) z hzs
    simp only [ψ] at h
    rw [← hval _ (h3 j (hball hzρ)).2, ← hval _ (h3 j (hball (mem_ball_self hρ))).2,
      hzy, hxa] at h
    rw [abs_sub_comm]
    exact h.trans (mul_le_mul_of_nonneg_left hza (by positivity))
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have h1 : |‖(L.pow k).val u x‖ - ‖(L.pow k).val u y‖| ≤ M :=
      abs_sub_le_of_nonneg_of_le (norm_nonneg _) (hM x) (norm_nonneg _) (hM y)
    refine h1.trans (le_mul_of_one_le_right hM0 ?_)
    rw [one_le_div hρ]
    rw [div_le_iff₀ (by positivity)] at hd
    linarith

/-- The sub-mean value property (10) and the Lipschitz estimate for the powers of `L`. -/
theorem HermitianLineBundle.isRegular (hV : IsVolume n V)
    (L : HermitianLineBundle n X) : L.system.IsRegular V n := by
  have := hV.isFiniteMeasure
  obtain ⟨𝒜, i, hi⟩ := exists_goodAtlas hV L.isOpen_U L.exists_mem_U
  obtain ⟨B, hB⟩ := exists_bound_weights L 𝒜 i hi
  exact ⟨submean_system L 𝒜 i hi B hB, lipschitz_system L 𝒜 i hi B hB⟩

end FM
