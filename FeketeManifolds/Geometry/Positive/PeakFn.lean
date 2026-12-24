/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Positive.Basic
public import FeketeManifolds.Geometry.Positive.Weight

/-!
# The local peak function

The function `β(√k w) e^{k (φ(a + w) - (conj (ℓ w) + φ a) / 2)} / (W(a + w) Z)` of which the
`L²` pairing with a holomorphic function `F` is, by the mean value property, the value of `F` at
the centre.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology ComplexConjugate

namespace FM

variable {n : ℕ}

/-- A smooth radial function supported in the unit ball. -/
def radial (w : Cn n) : ℝ := Real.smoothTransition (1 - ‖w‖ ^ 2)

/-- The radial function is nonnegative. -/
theorem radial_nonneg (w : Cn n) : 0 ≤ radial w := Real.smoothTransition.nonneg _

/-- The radial function is at most one. -/
theorem radial_le_one (w : Cn n) : radial w ≤ 1 := Real.smoothTransition.le_one _

/-- The radial function is smooth. -/
theorem contDiff_radial : ContDiff ℝ ∞ (radial (n := n)) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

/-- The radial function vanishes outside the unit ball. -/
theorem radial_eq_zero {w : Cn n} (hw : 1 ≤ ‖w‖) : radial w = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (one_le_pow₀ hw))

variable (n) in
/-- The integral of the radial function. -/
def radialInt : ℝ := ∫ w : Cn n, radial w

/-- The radial function has compact support. -/
theorem hasCompactSupport_radial : HasCompactSupport (radial (n := n)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun _ hw ↦
    mem_closedBall_zero_iff.2 (not_lt.1 fun h ↦ hw (radial_eq_zero h.le))

/-- The integral of the radial function is positive. -/
theorem radialInt_pos : 0 < radialInt n := by
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) contDiff_radial.continuous
    (contDiff_radial.continuous.integrable_of_hasCompactSupport hasCompactSupport_radial)
    radial_nonneg ?_
  exact (Real.smoothTransition.pos_of_pos (by simp)).ne'

variable (n) in
/-- The derivative of the radial function is bounded. -/
theorem exists_fderiv_radial_le : ∃ C : ℝ, 0 < C ∧ ∀ w : Cn n, ‖fderiv ℝ radial w‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((hasCompactSupport_radial (n := n)).fderiv ℝ).exists_bound_of_continuous
    (contDiff_radial.continuous_fderiv (by simp))
  exact ⟨max C 1, lt_max_of_lt_right one_pos, fun w ↦ (hC w).trans (le_max_left _ _)⟩

/-- The real dimension of `ℂⁿ` is `2n`. -/
theorem finrank_real_Cn : finrank ℝ (Cn n) = 2 * n := by
  rw [← finrank_mul_finrank ℝ ℂ (Cn n), Complex.finrank_real_complex, finrank_euclideanSpace_fin]

/-- The scaling of integrals over `ℂⁿ` by `√k`. -/
theorem integral_comp_sqrt_smul {k : ℕ} (hk : 0 < k) (g : Cn n → ℝ) :
    ∫ w, g ((√k : ℝ) • w) = ((k : ℝ) ^ n)⁻¹ * ∫ w, g w := by
  rw [Measure.integral_comp_smul, finrank_real_Cn, pow_mul,
    Real.sq_sqrt (Nat.cast_nonneg k), abs_of_nonneg (by positivity), smul_eq_mul]

/-- The volume of the ball of radius `1 / √k`. -/
theorem volume_real_closedBall_sqrt {k : ℕ} (hk : 0 < k) :
    volume.real (closedBall (0 : Cn n) (√k)⁻¹) =
      ((k : ℝ) ^ n)⁻¹ * volume.real (closedBall (0 : Cn n) 1) := by
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  rw [Measure.addHaar_real_closedBall' volume _ (inv_nonneg.2 hsk.le), finrank_real_Cn, inv_pow,
    pow_mul, Real.sq_sqrt (Nat.cast_nonneg k)]

/-- The data of a local peak function: a real weight `φ` and a density `W` smooth on the ball of
radius `r` around `a`, with bounds. -/
structure PeakData (n : ℕ) where
  /-- The weight. -/
  φ : Cn n → ℝ
  /-- The density. -/
  W : Cn n → ℝ
  /-- The centre. -/
  a : Cn n
  /-- The radius. -/
  r : ℝ
  /-- The bound. -/
  B : ℝ
  r_pos : 0 < r
  one_le_B : 1 ≤ B
  smooth_φ : ∀ w ∈ ball (0 : Cn n) r, ContDiffAt ℝ ∞ φ (a + w)
  smooth_W : ∀ w ∈ ball (0 : Cn n) r, ContDiffAt ℝ ∞ W (a + w)
  W_mem : ∀ w ∈ ball (0 : Cn n) r, B⁻¹ ≤ W (a + w)
  norm_fderiv_W : ∀ w ∈ ball (0 : Cn n) r, ‖fderiv ℝ W (a + w)‖ ≤ B
  norm_hess : ∀ w ∈ ball (0 : Cn n) r, ‖fderiv ℝ (fderiv ℝ φ) (a + w)‖ ≤ B

namespace PeakData

variable (D : PeakData n)

/-- The complex linear functional whose real part is the derivative of `φ` at the centre. -/
def ℓ : Cn n →L[ℂ] ℂ := StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ D.φ D.a)

/-- The real part of `ℓ` is the derivative of `φ` at the centre. -/
theorem re_ℓ (w : Cn n) : (D.ℓ w).re = fderiv ℝ D.φ D.a w :=
  StrongDual.re_extendRCLike_apply (𝕜 := ℂ) _ w

/-- The remainder `φ(a + w) - Re ℓ w`. -/
def ψ (w : Cn n) : ℝ := D.φ (D.a + w) - fderiv ℝ D.φ D.a w

/-- The derivative of the remainder. -/
theorem hasFDerivAt_ψ {w : Cn n} (hw : w ∈ ball (0 : Cn n) D.r) :
    HasFDerivAt D.ψ (fderiv ℝ D.φ (D.a + w) - fderiv ℝ D.φ D.a) w := by
  have h := ((D.smooth_φ w hw).differentiableAt (by simp)).hasFDerivAt
  exact (h.comp w ((hasFDerivAt_id w).const_add D.a)).sub (fderiv ℝ D.φ D.a).hasFDerivAt

/-- The derivative of `φ` is Lipschitz at the centre. -/
theorem norm_fderiv_sub_le {w : Cn n} (hw : w ∈ ball (0 : Cn n) D.r) :
    ‖fderiv ℝ D.φ (D.a + w) - fderiv ℝ D.φ D.a‖ ≤ D.B * ‖w‖ := by
  have h0 : (0 : Cn n) ∈ ball (0 : Cn n) D.r := mem_ball_self D.r_pos
  have h := (convex_ball (0 : Cn n) D.r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun w ↦ fderiv ℝ D.φ (D.a + w)) (f' := fun w ↦ fderiv ℝ (fderiv ℝ D.φ) (D.a + w))
    (C := D.B) (fun u hu ↦ ?_) D.norm_hess h0 hw
  · simpa using h
  have h1 : DifferentiableAt ℝ (fderiv ℝ D.φ) (D.a + u) :=
    ((D.smooth_φ u hu).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero
  exact (h1.hasFDerivAt.comp u ((hasFDerivAt_id u).const_add D.a)).hasFDerivWithinAt

/-- The Taylor estimate of the weight. -/
theorem abs_ψ_sub_le {w : Cn n} (hw : w ∈ ball (0 : Cn n) D.r) :
    |D.ψ w - D.φ D.a| ≤ D.B * ‖w‖ ^ 2 := by
  have hsub : closedBall (0 : Cn n) ‖w‖ ⊆ ball 0 D.r :=
    closedBall_subset_ball (mem_ball_zero_iff.1 hw)
  have h := (convex_closedBall (0 : Cn n) ‖w‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := D.ψ) (f' := fun u ↦ fderiv ℝ D.φ (D.a + u) - fderiv ℝ D.φ D.a) (C := D.B * ‖w‖)
    (fun u hu ↦ (D.hasFDerivAt_ψ (hsub hu)).hasFDerivWithinAt)
    (fun u hu ↦ (D.norm_fderiv_sub_le (hsub hu)).trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.1 hu) (zero_le_one.trans D.one_le_B)))
    (mem_closedBall_self (norm_nonneg w)) (mem_closedBall_zero_iff.2 le_rfl)
  have h0 : D.ψ 0 = D.φ D.a := by simp [ψ]
  rw [h0, sub_zero, Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

/-- The real factor of the peak function. -/
def amp (k : ℕ) (Z : ℝ) (w : Cn n) : ℝ :=
  radial ((√k : ℝ) • w) * Real.exp (k * D.ψ w - k * D.φ D.a / 2) * (D.W (D.a + w))⁻¹ * Z⁻¹

/-- The local peak function. -/
def peak (k : ℕ) (Z : ℝ) (w : Cn n) : ℂ :=
  Complex.exp (k * D.ℓ w / 2) * (D.amp k Z w : ℂ)

/-- The peak function is supported in the ball of radius `1 / √k`. -/
theorem peak_eq_zero {k : ℕ} (hk : 0 < k) (Z : ℝ) {w : Cn n} (hw : (√k)⁻¹ ≤ ‖w‖) :
    D.peak k Z w = 0 := by
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have : radial ((√k : ℝ) • w) = 0 := by
    refine radial_eq_zero ?_
    rw [norm_smul, Real.norm_of_nonneg hsk.le]
    rwa [inv_le_iff_one_le_mul₀' hsk] at hw
  simp [peak, amp, this]

/-- The real factor of the peak function is smooth. -/
theorem contDiffAt_amp (k : ℕ) (Z : ℝ) {w : Cn n} (hw : w ∈ ball (0 : Cn n) D.r) :
    ContDiffAt ℝ ∞ (D.amp k Z) w := by
  have ha : ContDiffAt ℝ ∞ (fun u ↦ D.a + u) w := contDiffAt_const.add contDiffAt_id
  have hψ : ContDiffAt ℝ ∞ D.ψ w :=
    ((D.smooth_φ w hw).comp w ha).sub (fderiv ℝ D.φ D.a).contDiff.contDiffAt
  have hW : D.W (D.a + w) ≠ 0 :=
    ((inv_pos.2 (zero_lt_one.trans_le D.one_le_B)).trans_le (D.W_mem w hw)).ne'
  refine ((((contDiff_radial.comp (contDiff_id.const_smul _)).contDiffAt).mul
    (Real.contDiff_exp.contDiffAt.comp w ((contDiffAt_const.mul hψ).sub contDiffAt_const))).mul
    (((D.smooth_W w hw).comp w ha).inv hW)).mul contDiffAt_const

/-- The peak function is smooth in the ball. -/
theorem contDiffAt_peak (k : ℕ) (Z : ℝ) {w : Cn n} (hw : w ∈ ball (0 : Cn n) D.r) :
    ContDiffAt ℝ ∞ (D.peak k Z) w := by
  have h1 : ContDiffAt ℝ ∞ (fun u ↦ Complex.exp (k * D.ℓ u / 2)) w :=
    (((contDiff_const.mul (D.ℓ.contDiff.restrict_scalars ℝ)).div_const 2).cexp).contDiffAt
  exact h1.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp w (D.contDiffAt_amp k Z hw))

/-- For large `k` the peak function is smooth everywhere. -/
theorem contDiff_peak {k : ℕ} (hk : 0 < k) (Z : ℝ) (hkr : (√k)⁻¹ < D.r) :
    ContDiff ℝ ∞ (D.peak k Z) := by
  refine contDiff_iff_contDiffAt.2 fun w ↦ ?_
  by_cases hw : w ∈ ball (0 : Cn n) D.r
  · exact D.contDiffAt_peak k Z hw
  have h : D.peak k Z =ᶠ[𝓝 w] fun _ ↦ 0 := by
    have hw' : (√k)⁻¹ < ‖w‖ := hkr.trans_le (by simpa using hw)
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw'] with u hu
    exact D.peak_eq_zero hk Z (le_of_lt hu)
  exact contDiffAt_const.congr_of_eventuallyEq h

/-- The norm of the holomorphic factor of the peak function. -/
theorem norm_exp_ℓ_sq (k : ℕ) (w : Cn n) :
    ‖Complex.exp (k * D.ℓ w / 2)‖ ^ 2 = Real.exp (k * fderiv ℝ D.φ D.a w) := by
  rw [Complex.norm_exp, ← Real.exp_natCast_mul]
  have : (k * D.ℓ w / 2 : ℂ).re = k * fderiv ℝ D.φ D.a w / 2 := by
    rw [← D.re_ℓ]
    simp [Complex.mul_re]
  rw [this]
  ring_nf

/-- The exponential factors of the peak function are bounded near the centre. -/
theorem exp_mul_exp_le {k : ℕ} (hk : 0 < k) {w : Cn n} (hw : w ∈ ball (0 : Cn n) D.r)
    (hwk : ‖w‖ ≤ (√k)⁻¹) :
    Real.exp (k * fderiv ℝ D.φ D.a w) * Real.exp (k * D.ψ w - k * D.φ D.a / 2) ^ 2 *
      Real.exp (-(k * D.φ (D.a + w))) ≤ Real.exp D.B := by
  rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : k * ‖w‖ ^ 2 ≤ 1 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg w) hwk 2
    rw [inv_pow, Real.sq_sqrt hk0.le] at h2
    have := mul_le_mul_of_nonneg_left h2 hk0.le
    rwa [mul_inv_cancel₀ hk0.ne'] at this
  have h3 := (le_abs_self _).trans (D.abs_ψ_sub_le hw)
  have h4 : k * (D.ψ w - D.φ D.a) ≤ D.B := by
    refine (mul_le_mul_of_nonneg_left h3 hk0.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (zero_le_one.trans D.one_le_B) h1
  have h5 : D.φ (D.a + w) = D.ψ w + fderiv ℝ D.φ D.a w := by simp [ψ]
  rw [h5]
  push_cast
  linarith

/-- The bound of the derivative of the real factor. -/
theorem norm_fderiv_amp_le {Cr : ℝ} (hCr : ∀ w : Cn n, ‖fderiv ℝ radial w‖ ≤ Cr) {k : ℕ}
    (hk : 0 < k) {Z : ℝ} (hZ : 0 < Z) {w : Cn n} (hw : w ∈ ball (0 : Cn n) D.r)
    (hwk : ‖w‖ ≤ (√k)⁻¹) :
    ‖fderiv ℝ (D.amp k Z) w‖ ≤ (Cr * D.B + D.B ^ 2 + D.B ^ 3) * √k *
      Real.exp (k * D.ψ w - k * D.φ D.a / 2) * Z⁻¹ := by
  have hB : 0 < D.B := zero_lt_one.trans_le D.one_le_B
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hsk1 : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hk)
  have hW0 : 0 < D.W (D.a + w) := (inv_pos.2 hB).trans_le (D.W_mem w hw)
  have hWi : (D.W (D.a + w))⁻¹ ≤ D.B := by
    have := inv_anti₀ (inv_pos.2 hB) (D.W_mem w hw)
    rwa [inv_inv] at this
  set E := Real.exp (k * D.ψ w - k * D.φ D.a / 2) with hE
  have h1 : HasFDerivAt (fun u : Cn n ↦ radial ((√k : ℝ) • u))
      ((fderiv ℝ radial ((√k : ℝ) • w)).comp ((√k : ℝ) • ContinuousLinearMap.id ℝ (Cn n))) w :=
    ((contDiff_radial.differentiable (by simp)) _).hasFDerivAt.comp w
      ((hasFDerivAt_id w).const_smul (√k : ℝ))
  have h2 := (((D.hasFDerivAt_ψ hw).const_mul (k : ℝ)).sub_const (k * D.φ D.a / 2)).exp
  have h3 : HasFDerivAt (fun u ↦ (D.W (D.a + u))⁻¹)
      (-(D.W (D.a + w) ^ 2)⁻¹ • fderiv ℝ D.W (D.a + w)) w := by
    have h := ((D.smooth_W w hw).differentiableAt (by simp)).hasFDerivAt.comp w
      ((hasFDerivAt_id w).const_add D.a)
    exact (hasDerivAt_inv hW0.ne').comp_hasFDerivAt w h
  have h := (((h1.mul h2).mul h3).mul_const Z⁻¹).fderiv
  change fderiv ℝ (D.amp k Z) w = _ at h
  rw [h]
  have n1 : ‖(fderiv ℝ radial ((√k : ℝ) • w)).comp
      ((√k : ℝ) • ContinuousLinearMap.id ℝ (Cn n))‖ ≤ Cr * √k := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hCr _) ?_ (norm_nonneg _)
      ((norm_nonneg _).trans (hCr 0)))
    rw [norm_smul, Real.norm_of_nonneg hsk.le]
    exact mul_le_of_le_one_right hsk.le ContinuousLinearMap.norm_id_le
  have n2 : ‖E • (k : ℝ) • (fderiv ℝ D.φ (D.a + w) - fderiv ℝ D.φ D.a)‖ ≤ E * (D.B * √k) := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), RCLike.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    have h4 := (D.norm_fderiv_sub_le hw).trans (mul_le_mul_of_nonneg_left hwk hB.le)
    refine (mul_le_mul_of_nonneg_left h4 hk0.le).trans_eq ?_
    have : (k : ℝ) = √k * √k := (Real.mul_self_sqrt hk0.le).symm
    nth_rw 1 [this]
    field_simp
  have n3 : ‖-(D.W (D.a + w) ^ 2)⁻¹ • fderiv ℝ D.W (D.a + w)‖ ≤ D.B ^ 2 * D.B := by
    rw [norm_smul, norm_neg, norm_inv, norm_pow, Real.norm_of_nonneg hW0.le, ← inv_pow]
    exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 hW0.le) hWi 2) (D.norm_fderiv_W w hw)
      (norm_nonneg _) (by positivity)
  have r1 : ‖radial ((√k : ℝ) • w)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (radial_nonneg _)]
    exact radial_le_one _
  have rE : ‖E‖ = E := Real.norm_of_nonneg (Real.exp_nonneg _)
  have rW : ‖(D.W (D.a + w))⁻¹‖ ≤ D.B := by rwa [Real.norm_of_nonneg (inv_nonneg.2 hW0.le)]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hZ.le), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hZ.le)
  have hE0 : 0 ≤ E := Real.exp_nonneg _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Pi.mul_apply, norm_mul]
  have m1 := (norm_smul _ _).symm.trans_le n3
  have m2 : ‖radial ((√k : ℝ) • w) • E • (k : ℝ) • (fderiv ℝ D.φ (D.a + w) - fderiv ℝ D.φ D.a)‖ ≤
      1 * (E * (D.B * √k)) :=
    le_of_eq_of_le (norm_smul _ _) (mul_le_mul r1 n2 (norm_nonneg _) zero_le_one)
  have m3 : ‖E • (fderiv ℝ radial ((√k : ℝ) • w)).comp
      ((√k : ℝ) • ContinuousLinearMap.id ℝ (Cn n))‖ ≤ E * (Cr * √k) :=
    le_of_eq_of_le (norm_smul _ _) (mul_le_mul rE.le n1 (norm_nonneg _) hE0)
  have m4 := mul_le_mul (mul_le_mul r1 rE.le (norm_nonneg E) zero_le_one) m1
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg zero_le_one hE0)
  have m5 := mul_le_mul rW ((norm_add_le _ _).trans (add_le_add m2 m3)) (norm_nonneg _) hB.le
  rw [← hE, norm_smul (D.W (D.a + w))⁻¹]
  refine (add_le_add m4 m5).trans ?_
  have h5 : D.B ^ 3 * E ≤ D.B ^ 3 * E * √k := le_mul_of_one_le_right (by positivity) hsk1
  linear_combination h5

/-- The bound of `∂̄` of the peak function. -/
theorem norm_dbar_peak_sq_le {Cr : ℝ} (hCr : ∀ w : Cn n, ‖fderiv ℝ radial w‖ ≤ Cr) {k : ℕ}
    (hk : 0 < k) {Z : ℝ} (hZ : 0 < Z) {w : Cn n} (hw : w ∈ ball (0 : Cn n) D.r)
    (hwk : ‖w‖ ≤ (√k)⁻¹) :
    ‖conjWirtingerDeriv (D.peak k Z) w‖ ^ 2 * Real.exp (-(k * D.φ (D.a + w))) ≤
      (Cr * D.B + D.B ^ 2 + D.B ^ 3) ^ 2 * Real.exp D.B * k * (Z⁻¹) ^ 2 := by
  have hamp : DifferentiableAt ℝ (fun u ↦ (D.amp k Z u : ℂ)) w :=
    Complex.ofRealCLM.differentiableAt.comp w
      ((D.contDiffAt_amp k Z hw).differentiableAt (by simp))
  have hhol : DifferentiableAt ℂ (fun u ↦ Complex.exp (k * D.ℓ u / 2)) w := by
    have := D.ℓ.differentiableAt (x := w)
    fun_prop
  have h1 : ‖conjWirtingerDeriv (fun u ↦ (D.amp k Z u : ℂ)) w‖ ≤ ‖fderiv ℝ (D.amp k Z) w‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    refine (norm_conjWirtingerDeriv_apply_le _ _ v).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    have h := Complex.ofRealCLM.hasFDerivAt.comp w
      ((D.contDiffAt_amp k Z hw).differentiableAt (by simp)).hasFDerivAt
    rw [show (fun u ↦ (D.amp k Z u : ℂ)) = Complex.ofRealCLM ∘ D.amp k Z from rfl, h.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.ofRealCLM_norm, one_mul]
  have h2 := h1.trans (D.norm_fderiv_amp_le hCr hk hZ hw hwk)
  unfold peak
  rw [norm_conjWirtingerDeriv_holomorphic_mul hhol hamp, mul_pow, D.norm_exp_ℓ_sq]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h2 2) (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans ?_
  have h3 := D.exp_mul_exp_le hk hw hwk
  have h4 : √(k : ℝ) ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  set c := Cr * D.B + D.B ^ 2 + D.B ^ 3
  rw [mul_pow, mul_pow, mul_pow, h4]
  refine le_of_eq_of_le (b := c ^ 2 * k * Z⁻¹ ^ 2 * (Real.exp (k * fderiv ℝ D.φ D.a w) *
    Real.exp (k * D.ψ w - k * D.φ D.a / 2) ^ 2 * Real.exp (-(k * D.φ (D.a + w))))) (by ring) ?_
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  ring

/-- **The reproducing property** of the peak function: its pairing with a holomorphic function is
the value at the centre. -/
theorem integral_conj_peak {F : Cn n → ℂ} (hF : DifferentiableOn ℂ F (ball 0 D.r)) {k : ℕ}
    (hk : 0 < k) (hkr : (√k)⁻¹ < D.r) :
    ∫ w, D.W (D.a + w) • (F (D.a + w - D.a) * conj (D.peak k (radialInt n / (k : ℝ) ^ n) w) *
      Real.exp (-(k * D.φ (D.a + w)))) = F 0 * Real.exp (-(k * D.φ D.a) / 2) := by
  set Z := radialInt n / (k : ℝ) ^ n with hZ
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hZ0 : 0 < Z := div_pos radialInt_pos (pow_pos (by exact_mod_cast hk) n)
  set G : Cn n → ℂ := fun w ↦ F w * Complex.exp (-(k * D.ℓ w) / 2)
  have hGd : DifferentiableOn ℂ G (ball 0 D.r) := by
    have h : Differentiable ℂ fun w : Cn n ↦ Complex.exp (-(k * D.ℓ w) / 2) := by
      have := D.ℓ.differentiable
      fun_prop
    exact hF.mul h.differentiableOn
  have hrad : ∫ w : Cn n, ((radial ((√k : ℝ) • w) : ℝ) : ℂ) * G w =
      (∫ w : Cn n, ((radial ((√k : ℝ) • w) : ℝ) : ℂ)) * G 0 := by
    refine integral_radial_mul_holomorphic (R := (√k)⁻¹) hGd hkr
      (contDiff_radial.continuous.comp (continuous_const_smul _)) (fun w w' h ↦ ?_) fun w hw ↦ ?_
    · simp only [radial, norm_smul, h]
    · refine radial_eq_zero ?_
      rw [norm_smul, Real.norm_of_nonneg hsk.le]
      rw [inv_lt_iff_one_lt_mul₀' hsk] at hw
      exact hw.le
  have hint : ∫ w : Cn n, ((radial ((√k : ℝ) • w) : ℝ) : ℂ) = (Z : ℂ) := by
    rw [integral_complex_ofReal, integral_comp_sqrt_smul hk radial, hZ, radialInt,
      div_eq_inv_mul]
  have hpt : ∀ w, D.W (D.a + w) • (F (D.a + w - D.a) * conj (D.peak k Z w) *
      Real.exp (-(k * D.φ (D.a + w)))) = (Z : ℂ)⁻¹ * Real.exp (-(k * D.φ D.a) / 2) *
        (((radial ((√k : ℝ) • w) : ℝ) : ℂ) * G w) := by
    intro w
    rcases le_or_gt (√k)⁻¹ ‖w‖ with h | h
    · have h0 : radial ((√k : ℝ) • w) = 0 := by
        refine radial_eq_zero ?_
        rw [norm_smul, Real.norm_of_nonneg hsk.le]
        rwa [inv_le_iff_one_le_mul₀' hsk] at h
      simp [D.peak_eq_zero hk Z h, h0]
    have hw : w ∈ ball (0 : Cn n) D.r := mem_ball_zero_iff.2 (h.trans hkr)
    have hW0 : D.W (D.a + w) ≠ 0 :=
      ((inv_pos.2 (zero_lt_one.trans_le D.one_le_B)).trans_le (D.W_mem w hw)).ne'
    have hℓ : conj (Complex.exp (k * D.ℓ w / 2)) =
        Complex.exp (-(k * D.ℓ w) / 2) * Complex.exp (k * fderiv ℝ D.φ D.a w : ℝ) := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      have h2 : conj (D.ℓ w) = 2 * (fderiv ℝ D.φ D.a w : ℝ) - D.ℓ w := by
        rw [← D.re_ℓ]
        have := Complex.add_conj (D.ℓ w)
        push_cast at this ⊢
        linear_combination this
      rw [map_div₀, map_mul, Complex.conj_natCast, h2, map_ofNat]
      push_cast
      ring
    have hexp : Complex.exp (k * fderiv ℝ D.φ D.a w : ℝ) *
        Complex.exp (k * D.ψ w - k * D.φ D.a / 2 : ℝ) *
        Complex.exp (-(k * D.φ (D.a + w)) : ℝ) = Complex.exp (-(k * D.φ D.a) / 2 : ℝ) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have h5 : D.φ (D.a + w) = D.ψ w + fderiv ℝ D.φ D.a w := by simp [ψ]
      rw [h5]
      push_cast
      ring
    rw [add_sub_cancel_left, peak, amp, map_mul, Complex.conj_ofReal, hℓ, Complex.real_smul]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp, G]
    have hW0' : (D.W (D.a + w) : ℂ) ≠ 0 := by exact_mod_cast hW0
    rw [← hexp]
    field_simp
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_const_mul, hrad, hint]
  have h0 : G 0 = F 0 := by simp [G]
  have hZc : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ0.ne'
  rw [h0]
  field_simp

end PeakData

end FM
