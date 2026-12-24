/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Kernel
public import FeketeManifolds.Fock.Basic
public import FeketeManifolds.Model.Limits

/-!
# The Bergman function and the Bergman kernel in normal coordinates

Formula (34), with the error `O(k^{n - 1/2})`, from the existence of peak sections; the lower and
upper bounds (8); and the convergence of the kernel to the kernel of the Bargmann–Fock space
([BSZ00], quoted on pp. 452 and 462).

## Implementation notes

* Upper bound in (34): the mean value property is applied on the ball of radius `r₀ √k / 2`
  (and not `k^{1/6}`). The error of the frame, `|ε| ≤ min (C |w|³ / √k) (|w|² / 8)`, is integrated
  against the Gaussian, so the radius plays no role in the error term.
* Universality: the step from the diagonal to all the pairs `(w, w')` uses one complex variable,
  on the line `t ↦ (a + t b, a + conj t b)`; the point `t = i` is `(w, w')`.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {S : SectionSystem X} {n : ℕ}
  {β : X → ℝ}
  {P : Set X}

/-- Invariance of `ℂⁿ` under rotations: the mean value property with a radial weight. -/
private lemma setIntegral_radial {F : Cn n → ℂ} {R R' : ℝ} (hRR : R < R')
    (hF : DifferentiableOn ℂ F (ball 0 R')) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ w in ball (0 : Cn n) R, F w * (g ‖w‖ : ℂ) =
      F 0 * ((∫ w in ball (0 : Cn n) R, g ‖w‖ : ℝ) : ℂ) := by
  set μ : Measure (Cn n) := volume.restrict (ball 0 R)
  have hFc : ContinuousOn F (closedBall 0 R) :=
    hF.continuousOn.mono (closedBall_subset_ball hRR)
  have hrot (θ : ℝ) : ∫ w, F (circleMap 0 1 θ • w) * (g ‖w‖ : ℂ) ∂μ
      = ∫ w, F w * (g ‖w‖ : ℂ) ∂μ := by
    simpa [norm_smul] using setIntegral_ball_rotation (a := circleMap 0 1 θ) (by simp)
      (fun w ↦ F w * (g ‖w‖ : ℂ)) R
  have hcircle (w : Cn n) (hw : w ∈ ball (0 : Cn n) R) :
      ∫ θ in (0)..2 * Real.pi, F (circleMap 0 1 θ • w) = (2 * Real.pi) • F 0 := by
    have hd : DiffContOnCl ℂ (fun t : ℂ ↦ F (t • w)) (ball 0 |(1 : ℝ)|) := by
      have hmaps : MapsTo (fun t : ℂ ↦ t • w) (closedBall 0 1) (ball 0 R') := by
        intro t ht
        rw [mem_closedBall_zero_iff] at ht
        rw [mem_ball_zero_iff] at hw ⊢
        rw [norm_smul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht) (hw.trans hRR)
      have h : DifferentiableOn ℂ (fun t : ℂ ↦ F (t • w)) (closedBall 0 1) :=
        hF.comp (differentiable_id.smul_const w).differentiableOn hmaps
      rw [abs_one]
      exact h.diffContOnCl_ball subset_rfl
    have h := hd.circleAverage
    rw [Real.circleAverage_def, zero_smul] at h
    rw [← h, smul_inv_smul₀ Real.two_pi_pos.ne']
  have hint : Integrable (Function.uncurry fun (θ : ℝ) (w : Cn n) ↦
      F (circleMap 0 1 θ • w) * (g ‖w‖ : ℂ))
      ((volume.restrict (uIoc 0 (2 * Real.pi))).prod μ) := by
    have hc : ContinuousOn (Function.uncurry fun (θ : ℝ) (w : Cn n) ↦
        F (circleMap 0 1 θ • w) * (g ‖w‖ : ℂ)) (Icc 0 (2 * Real.pi) ×ˢ closedBall 0 R) := by
      refine ContinuousOn.mul (hFc.comp ?_ ?_) ?_
      · exact (((continuous_circleMap 0 1).comp continuous_fst).smul
          continuous_snd).continuousOn
      · rintro ⟨θ, w⟩ ⟨-, hw⟩
        rw [mem_closedBall_zero_iff] at hw ⊢
        rwa [norm_smul, norm_circleMap_zero, abs_one, one_mul]
      · exact (Complex.continuous_ofReal.comp
          (hg.comp continuous_snd.norm)).continuousOn
    have h := hc.integrableOn_compact (μ := volume.prod volume)
      (isCompact_Icc.prod (isCompact_closedBall _ _))
    rw [IntegrableOn, ← Measure.prod_restrict] at h
    refine h.mono_measure (Measure.prod_mono (Measure.restrict_mono ?_ le_rfl)
      (Measure.restrict_mono ball_subset_closedBall le_rfl))
    rw [uIoc_of_le Real.two_pi_pos.le]
    exact Ioc_subset_Icc_self
  have hswap := intervalIntegral_integral_swap hint
  simp only [hrot, intervalIntegral.integral_const, sub_zero] at hswap
  have h3 : ∫ w, (∫ θ in (0)..2 * Real.pi, F (circleMap 0 1 θ • w) * (g ‖w‖ : ℂ)) ∂μ
      = ∫ w, (2 * Real.pi) • (F 0 * (g ‖w‖ : ℂ)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    rw [intervalIntegral.integral_mul_const, hcircle w hw, smul_mul_assoc]
  rw [h3, integral_smul, integral_const_mul, integral_complex_ofReal] at hswap
  exact smul_right_injective ℂ Real.two_pi_pos.ne' hswap

/-- Cauchy–Schwarz on a ball, for functions that are continuous on the closed ball. -/
private lemma sq_setIntegral_mul_le {R : ℝ} {f g : Cn n → ℝ}
    (hf : ContinuousOn f (closedBall 0 R)) (hg : ContinuousOn g (closedBall 0 R))
    (hf0 : ∀ w, 0 ≤ f w) (hg0 : ∀ w, 0 ≤ g w) :
    (∫ w in ball (0 : Cn n) R, f w * g w) ^ 2 ≤
      (∫ w in ball (0 : Cn n) R, f w ^ 2) * ∫ w in ball (0 : Cn n) R, g w ^ 2 := by
  have hmem (h : Cn n → ℝ) (hh : ContinuousOn h (closedBall 0 R)) :
      MemLp h (ENNReal.ofReal 2) (volume.restrict (ball (0 : Cn n) R)) := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : Cn n) R)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    obtain ⟨c, hc⟩ := (isCompact_closedBall (0 : Cn n) R).exists_bound_of_continuousOn hh
    refine MemLp.of_bound
      ((hh.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) c ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    exact hc w (ball_subset_closedBall hw)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (ball (0 : Cn n) R))
    Real.HolderConjugate.two_two (ae_of_all _ hf0) (ae_of_all _ hg0) (hmem f hf) (hmem g hg)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have h0 : 0 ≤ ∫ w in ball (0 : Cn n) R, f w * g w :=
    integral_nonneg fun w ↦ mul_nonneg (hf0 w) (hg0 w)
  refine (pow_le_pow_left₀ h0 h 2).trans (le_of_eq ?_)
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun w ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun w ↦ sq_nonneg _)]

/-- The elementary bound used for the Gaussian integral with the error of the frame. -/
private lemma weight_le {C r q : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hq : 1 ≤ q) :
    Real.exp (2 * min (C * r ^ 3 / q) (r ^ 2 / 8)) * (1 + C ^ 2 * (r / q)) *
        Real.exp (-r ^ 2) ≤
      Real.exp (-1 * r ^ 2) +
        625 * (C ^ 2 + 2 * C * (1 + C ^ 2)) / q * Real.exp (-(1 / 2) * r ^ 2) := by
  set E := min (C * r ^ 3 / q) (r ^ 2 / 8)
  have h1 : Real.exp (2 * E) ≤ 1 + 2 * (C * r ^ 3 / q) * Real.exp (r ^ 2 / 4) := by
    have h : Real.exp (2 * E) - 1 ≤ 2 * E * Real.exp (2 * E) := by
      have := Real.add_one_le_exp (-(2 * E))
      have h' := mul_le_mul_of_nonneg_right this (Real.exp_pos (2 * E)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h'
      linarith
    have h2 : 2 * E * Real.exp (2 * E) ≤ 2 * (C * r ^ 3 / q) * Real.exp (r ^ 2 / 4) := by
      refine mul_le_mul (by linarith [min_le_left (C * r ^ 3 / q) (r ^ 2 / 8)])
        (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      linarith [min_le_right (C * r ^ 3 / q) (r ^ 2 / 8)]
    linarith
  set A := C ^ 2 + 2 * C * (1 + C ^ 2) with hA
  have h3 : (1 + 2 * (C * r ^ 3 / q) * Real.exp (r ^ 2 / 4)) * (1 + C ^ 2 * (r / q)) ≤
      1 + A * (1 + r) ^ 4 / q * Real.exp (r ^ 2 / 4) := by
    have he : 1 ≤ Real.exp (r ^ 2 / 4) := Real.one_le_exp (by positivity)
    have h4 : r / q ≤ r := div_le_self hr hq
    have h5 : r ≤ (1 + r) ^ 4 :=
      (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith) (by norm_num))
    have h6 : r ^ 3 * (1 + C ^ 2 * (r / q)) ≤ (1 + C ^ 2) * (1 + r) ^ 4 := by
      have h7 : r ^ 3 ≤ (1 + r) ^ 4 :=
        (pow_le_pow_left₀ hr (by linarith) 3).trans
          (pow_le_pow_right₀ (by linarith) (by norm_num))
      have h8 : r ^ 3 * r ≤ (1 + r) ^ 4 := by
        rw [← pow_succ]
        exact pow_le_pow_left₀ hr (by linarith) 4
      have h9 : r ^ 3 * (C ^ 2 * (r / q)) ≤ C ^ 2 * (1 + r) ^ 4 := by
        calc r ^ 3 * (C ^ 2 * (r / q)) ≤ r ^ 3 * (C ^ 2 * r) := by gcongr
          _ = C ^ 2 * (r ^ 3 * r) := by ring
          _ ≤ C ^ 2 * (1 + r) ^ 4 := by gcongr
      nlinarith
    have h10 : C ^ 2 * (r / q) ≤ C ^ 2 * (1 + r) ^ 4 / q * Real.exp (r ^ 2 / 4) := by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) he)
      rw [mul_div_assoc]
      gcongr
    have h11 : 2 * (C * r ^ 3 / q) * Real.exp (r ^ 2 / 4) * (1 + C ^ 2 * (r / q)) ≤
        2 * C * (1 + C ^ 2) * (1 + r) ^ 4 / q * Real.exp (r ^ 2 / 4) := by
      have : 2 * (C * r ^ 3 / q) * Real.exp (r ^ 2 / 4) * (1 + C ^ 2 * (r / q)) =
          2 * C * (r ^ 3 * (1 + C ^ 2 * (r / q))) / q * Real.exp (r ^ 2 / 4) := by ring
      rw [this, mul_assoc (2 * C) (1 + C ^ 2)]
      gcongr
    have : A * (1 + r) ^ 4 / q * Real.exp (r ^ 2 / 4) =
        C ^ 2 * (1 + r) ^ 4 / q * Real.exp (r ^ 2 / 4) +
          2 * C * (1 + C ^ 2) * (1 + r) ^ 4 / q * Real.exp (r ^ 2 / 4) := by
      rw [hA]; ring
    nlinarith
  have h12 : (1 + r) ^ 4 ≤ 625 * Real.exp (r ^ 2 / 4) := by
    have h : 1 + r ≤ 5 * Real.exp (r ^ 2 / 16) := by
      have := Real.add_one_le_exp (r ^ 2 / 16)
      nlinarith [sq_nonneg (r - 8)]
    refine (pow_le_pow_left₀ (by linarith) h 4).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_natCast_mul]
    norm_num
    ring_nf
  have h13 : Real.exp (r ^ 2 / 4) * Real.exp (r ^ 2 / 4) * Real.exp (-r ^ 2) =
      Real.exp (-(1 / 2) * r ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  calc Real.exp (2 * E) * (1 + C ^ 2 * (r / q)) * Real.exp (-r ^ 2)
      ≤ (1 + A * (1 + r) ^ 4 / q * Real.exp (r ^ 2 / 4)) * Real.exp (-r ^ 2) := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ h3) (Real.exp_pos _).le
        gcongr
    _ ≤ (1 + A * (625 * Real.exp (r ^ 2 / 4)) / q * Real.exp (r ^ 2 / 4)) *
          Real.exp (-r ^ 2) := by gcongr
    _ = _ := by rw [← h13, neg_one_mul]; ring

namespace LocalModel

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The constant `D x` of the local model lies between `C⁻¹` and `C`. -/
private lemma D_mem (𝓜 : LocalModel S V n univ) (x : X) : 𝓜.C⁻¹ ≤ 𝓜.D x ∧ 𝓜.D x ≤ 𝓜.C := by
  have h := 𝓜.J_mem x (mem_univ x) 0 (mem_ball_self 𝓜.r₀_pos)
  exact ⟨h.1, h.2.1⟩

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The constant `D x` of the local model is positive. -/
private lemma D_pos (𝓜 : LocalModel S V n univ) (x : X) : 0 < 𝓜.D x :=
  lt_of_lt_of_le (inv_pos.2 (lt_of_lt_of_le one_pos 𝓜.one_le_C)) (D_mem 𝓜 x).1

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The density of the volume near the centre of a chart. -/
private lemma inv_J_le (𝓜 : LocalModel S V n univ) (x : X) {z : Cn n}
    (hz : z ∈ ball (0 : Cn n) 𝓜.r₀) :
    0 < 𝓜.J₀ x z ∧ (𝓜.J₀ x z)⁻¹ ≤ (1 + 𝓜.C ^ 2 * ‖z‖) / 𝓜.D x := by
  have hC0 : 0 < 𝓜.C := lt_of_lt_of_le one_pos 𝓜.one_le_C
  have hD := D_pos 𝓜 x
  obtain ⟨h1, -, h3⟩ := 𝓜.J_mem x (mem_univ x) z hz
  have h0 : 0 < 𝓜.J₀ x z := lt_of_lt_of_le (inv_pos.2 hC0) h1
  refine ⟨h0, ?_⟩
  have h4 : 𝓜.D x - 𝓜.J₀ x z ≤ 𝓜.C * ‖z‖ := by
    have := neg_abs_le (𝓜.J₀ x z - 𝓜.J₀ x 0)
    unfold LocalModel.D
    linarith
  have h5 : 1 ≤ 𝓜.C * 𝓜.J₀ x z := by
    have := mul_le_mul_of_nonneg_left h1 hC0.le
    rwa [mul_inv_cancel₀ hC0.ne'] at this
  have h6 : 𝓜.C * ‖z‖ ≤ 𝓜.C ^ 2 * ‖z‖ * 𝓜.J₀ x z := by
    have := mul_le_mul_of_nonneg_left h5 (mul_nonneg hC0.le (norm_nonneg z))
    nlinarith
  rw [inv_eq_one_div, div_le_div_iff₀ h0 hD]
  nlinarith

/-- The Gaussian integral of the majorant of the frame and of the density. -/
private lemma setIntegral_weight_le {C q D R : ℝ} (hC : 0 ≤ C) (hq : 1 ≤ q) (hD : 0 < D)
    {g : Cn n → ℝ} (hgi : IntegrableOn (fun w ↦ g w ^ 2) (ball 0 R))
    (hg : ∀ w ∈ ball (0 : Cn n) R, g w ^ 2 ≤
      Real.exp (2 * min (C * ‖w‖ ^ 3 / q) (‖w‖ ^ 2 / 8)) * (1 + C ^ 2 * (‖w‖ / q)) *
        Real.exp (-‖w‖ ^ 2) / D) :
    ∫ w in ball (0 : Cn n) R, g w ^ 2 ≤ ((∫ w in ball (0 : Cn n) R, Real.exp (-1 * ‖w‖ ^ 2)) +
      625 * (C ^ 2 + 2 * C * (1 + C ^ 2)) * (2 * Real.pi) ^ n / q) / D := by
  set B := 625 * (C ^ 2 + 2 * C * (1 + C ^ 2))
  have hi1 := (integrable_exp_neg_mul_sq_norm (n := n) one_pos).integrableOn (s := ball 0 R)
  have hi2 := (integrable_exp_neg_mul_sq_norm (n := n) (b := 1 / 2) (by norm_num)).const_mul (B / q)
  have hle : ∫ w in ball (0 : Cn n) R, g w ^ 2 ≤ ∫ w in ball (0 : Cn n) R,
      (Real.exp (-1 * ‖w‖ ^ 2) + B / q * Real.exp (-(1 / 2) * ‖w‖ ^ 2)) / D := by
    refine setIntegral_mono_on hgi ((hi1.add hi2.integrableOn).div_const D)
      measurableSet_ball fun w hw ↦ (hg w hw).trans ?_
    exact div_le_div_of_nonneg_right (weight_le hC (norm_nonneg w) hq) hD.le
  refine hle.trans ?_
  rw [integral_div, integral_add hi1 hi2.integrableOn]
  refine div_le_div_of_nonneg_right (add_le_add le_rfl ?_) hD.le
  refine (setIntegral_le_integral hi2 (ae_of_all _ fun w ↦ by positivity)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

omit [V.IsOpenPosMeasure] [IsFiniteMeasure V] [BorelSpace X] [CompactSpace X] in
/-- The mean value property at the centre of a scaled chart. -/
private lemma norm_mul_le_setIntegral (𝓜 : LocalModel S V n univ) {x : X} {k : ℕ} (hk : 1 ≤ k)
    {R : ℝ} (hRr : R < 𝓜.r₀ * √k) {s : X → ℂ} (hs : s ∈ S.H k) {h : Cn n → ℝ}
    (hh : IntegrableOn h (ball 0 R)) (hb : ∀ w ∈ ball (0 : Cn n) R,
      ‖𝓜.loc x k s w‖ * Real.exp (-1 * ‖w‖ ^ 2) ≤ h w) :
    ‖s x‖ * ∫ w in ball (0 : Cn n) R, Real.exp (-1 * ‖w‖ ^ 2) ≤
      ∫ w in ball (0 : Cn n) R, h w := by
  have hq0 : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hF := 𝓜.differentiableOn_loc (mem_univ x) hk hs
  have hF0 : ‖𝓜.loc x k s 0‖ = ‖s x‖ := by
    obtain ⟨ε, hε, -, h⟩ := 𝓜.norm_loc (mem_univ x) hk
      (show ‖(0 : Cn n)‖ < 𝓜.r₀ * √k by
        rw [norm_zero]; exact mul_pos 𝓜.r₀_pos hq0) s
    have hε0 : ε = 0 := by simpa using hε
    have hT0 : 𝓜.T x k 0 = x := by
      unfold LocalModel.T
      rw [smul_zero, 𝓜.T_zero x (mem_univ x)]
    simpa [hε0, hT0] using h
  have hmean := setIntegral_radial hRr hF (g := fun r ↦ Real.exp (-1 * r ^ 2))
    (by fun_prop)
  have hn : ‖s x‖ * ∫ w in ball (0 : Cn n) R, Real.exp (-1 * ‖w‖ ^ 2) =
      ‖∫ w in ball (0 : Cn n) R, 𝓜.loc x k s w * (Real.exp (-1 * ‖w‖ ^ 2) : ℂ)‖ := by
    rw [hmean, norm_mul, hF0, Complex.norm_real, Real.norm_of_nonneg
      (integral_nonneg fun w ↦ (Real.exp_pos _).le)]
  rw [hn]
  refine norm_integral_le_of_norm_le hh ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hb w hw

omit [V.IsOpenPosMeasure] in
/-- The estimate of `|s(x)|` from above, by the mean value property in the scaled chart. -/
private lemma norm_sq_at_le (𝓜 : LocalModel S V n univ) {x : X} {k : ℕ} (hk : 1 ≤ k) {R : ℝ}
    (hRr : R < 𝓜.r₀ * √k) {s : X → ℂ} (hs : s ∈ S.H k) :
    (‖s x‖ * ∫ w in ball (0 : Cn n) R, Real.exp (-1 * ‖w‖ ^ 2)) ^ 2 ≤
      (k : ℝ) ^ n * (∫ y, ‖s y‖ ^ 2 ∂V) *
        (((∫ w in ball (0 : Cn n) R, Real.exp (-1 * ‖w‖ ^ 2)) +
          625 * (𝓜.C ^ 2 + 2 * 𝓜.C * (1 + 𝓜.C ^ 2)) * (2 * Real.pi) ^ n / √k) / 𝓜.D x) := by
  set C := 𝓜.C
  have hC1 : 1 ≤ C := 𝓜.one_le_C
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  set D := 𝓜.D x
  have hD : 0 < D := D_pos 𝓜 x
  have hq : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hk)
  have hq0 : 0 < √(k : ℝ) := lt_of_lt_of_le one_pos hq
  set I := ∫ w in ball (0 : Cn n) R, Real.exp (-1 * ‖w‖ ^ 2)
  have hsub : closedBall (0 : Cn n) R ⊆ ball 0 (𝓜.r₀ * √k) := closedBall_subset_ball hRr
  have hz (w : Cn n) (hw : w ∈ closedBall (0 : Cn n) R) :
      (√(k : ℝ))⁻¹ • w ∈ ball (0 : Cn n) 𝓜.r₀ := by
    have h := mem_ball_zero_iff.1 (hsub hw)
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hq0.le, inv_mul_eq_div,
      div_lt_iff₀ hq0]
    exact h
  have hscale : ContinuousOn (fun w : Cn n ↦ (√(k : ℝ))⁻¹ • w) (closedBall 0 R) :=
    (continuous_const_smul _).continuousOn
  have hT : ContinuousOn (𝓜.T₀ x) (ball 0 𝓜.r₀) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := C.toNNReal) fun z hz z' hz' ↦ ?_).continuousOn
    rw [Real.coe_toNNReal C hC0.le]
    exact 𝓜.dist_le x (mem_univ x) z hz z' hz'
  have hJ (w : Cn n) (hw : w ∈ closedBall (0 : Cn n) R) :
      0 < 𝓜.J₀ x ((√(k : ℝ))⁻¹ • w) ∧
        (𝓜.J₀ x ((√(k : ℝ))⁻¹ • w))⁻¹ ≤ (1 + C ^ 2 * (‖w‖ / √k)) / D := by
    have h := inv_J_le 𝓜 x (hz w hw)
    rwa [norm_smul, norm_inv, Real.norm_of_nonneg hq0.le, inv_mul_eq_div] at h
  set E : Cn n → ℝ := fun w ↦ min (C * ‖w‖ ^ 3 / √k) (‖w‖ ^ 2 / 8) with hE
  set f : Cn n → ℝ := fun w ↦ ‖s (𝓜.T x k w)‖ * √(𝓜.J₀ x ((√(k : ℝ))⁻¹ • w)) with hf
  set g : Cn n → ℝ := fun w ↦
    Real.exp (E w - ‖w‖ ^ 2 / 2) / √(𝓜.J₀ x ((√(k : ℝ))⁻¹ • w)) with hg
  have hJc : ContinuousOn (fun w : Cn n ↦ √(𝓜.J₀ x ((√(k : ℝ))⁻¹ • w))) (closedBall 0 R) :=
    ((𝓜.continuousOn_J x (mem_univ x)).comp hscale hz).sqrt
  have hfc : ContinuousOn f (closedBall 0 R) :=
    (((S.isSectionSpace k).continuous_norm hs).comp_continuousOn (hT.comp hscale hz)).mul hJc
  have hgc : ContinuousOn g (closedBall 0 R) := by
    have hEc : Continuous fun w : Cn n ↦ Real.exp (E w - ‖w‖ ^ 2 / 2) := by
      rw [hE]; fun_prop
    exact hEc.continuousOn.div hJc fun w hw ↦ (Real.sqrt_pos.2 (hJ w hw).1).ne'
  have h1 : ‖s x‖ * I ≤ ∫ w in ball (0 : Cn n) R, f w * g w := by
    refine norm_mul_le_setIntegral 𝓜 hk hRr hs (((hfc.mul hgc).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall) fun w hw ↦ ?_
    have hw' := ball_subset_closedBall hw
    obtain ⟨ε, hε1, hε2, h⟩ := 𝓜.norm_loc (mem_univ x) hk
      (mem_ball_zero_iff.1 (hsub hw')) s
    have hεE : ε ≤ E w := (le_abs_self ε).trans (le_min hε1 hε2)
    have hfg : f w * g w = Real.exp (E w - ‖w‖ ^ 2 / 2) * ‖s (𝓜.T x k w)‖ := by
      have := (Real.sqrt_pos.2 (hJ w hw').1).ne'
      simp only [hf, hg]
      rw [mul_assoc, mul_div_cancel₀ _ this, mul_comm]
    rw [h, hfg, mul_right_comm, ← Real.exp_add]
    gcongr
    linarith
  have h2 : ∫ w in ball (0 : Cn n) R, f w ^ 2 ≤ (k : ℝ) ^ n * ∫ y, ‖s y‖ ^ 2 ∂V := by
    have heq : ∫ w in ball (0 : Cn n) R, f w ^ 2 =
        (k : ℝ) ^ n * ∫ y in 𝓜.T x k '' ball 0 R, ‖s y‖ ^ 2 ∂V := by
      rw [𝓜.integral_image (mem_univ x) hk hRr.le fun y ↦ ‖s y‖ ^ 2]
      refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
      simp only [hf]
      rw [mul_pow, Real.sq_sqrt (hJ w (ball_subset_closedBall hw)).1.le]
    rw [heq]
    refine mul_le_mul_of_nonneg_left (setIntegral_le_integral ?_
      (ae_of_all _ fun y ↦ sq_nonneg _)) (by positivity)
    exact (((S.isSectionSpace k).continuous_norm hs).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h3 : ∫ w in ball (0 : Cn n) R, g w ^ 2 ≤
      (I + 625 * (C ^ 2 + 2 * C * (1 + C ^ 2)) * (2 * Real.pi) ^ n / √k) / D := by
    refine setIntegral_weight_le hC0.le hq hD
      (((hgc.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall) fun w hw ↦ ?_
    have hw' := ball_subset_closedBall hw
    have hg2 : g w ^ 2 = Real.exp (2 * E w) * Real.exp (-‖w‖ ^ 2) *
        (𝓜.J₀ x ((√(k : ℝ))⁻¹ • w))⁻¹ := by
      simp only [hg]
      rw [div_pow, Real.sq_sqrt (hJ w hw').1.le, ← Real.exp_natCast_mul, ← Real.exp_add,
        div_eq_mul_inv]
      push_cast
      ring_nf
    rw [hg2]
    refine (mul_le_mul_of_nonneg_left (hJ w hw').2 (by positivity)).trans (le_of_eq ?_)
    simp only [hE]
    ring
  have hcs := sq_setIntegral_mul_le hfc hgc (fun w ↦ by positivity) (fun w ↦ by positivity)
  have hI0 : 0 ≤ I := integral_nonneg fun w ↦ (Real.exp_pos _).le
  refine (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hI0) h1 2).trans (hcs.trans ?_)
  exact mul_le_mul h2 h3 (integral_nonneg fun w ↦ sq_nonneg _)
    (mul_nonneg (by positivity) (integral_nonneg fun y ↦ sq_nonneg _))

/-- The Gaussian integral over a large ball is close to `πⁿ`. -/
private lemma setIntegral_gauss_ge {R : ℝ} (hR : 0 ≤ R) :
    Real.pi ^ n - (2 * Real.pi) ^ n * Real.exp (-R ^ 2 / 2) ≤
      ∫ w in ball (0 : Cn n) R, Real.exp (-1 * ‖w‖ ^ 2) := by
  have h1 := integral_add_compl (measurableSet_ball (x := (0 : Cn n)) (ε := R))
    (integrable_exp_neg_mul_sq_norm (n := n) one_pos)
  rw [integral_exp_neg_mul_sq_norm one_pos, div_one] at h1
  have hi := (integrable_exp_neg_mul_sq_norm (n := n) (b := 1 / 2) (by norm_num)).const_mul
    (Real.exp (-R ^ 2 / 2))
  have h2 : ∫ w in (ball (0 : Cn n) R)ᶜ, Real.exp (-1 * ‖w‖ ^ 2) ≤
      (2 * Real.pi) ^ n * Real.exp (-R ^ 2 / 2) := by
    refine (setIntegral_mono_on (integrable_exp_neg_mul_sq_norm one_pos).integrableOn
      hi.integrableOn
      measurableSet_ball.compl fun w hw ↦ ?_).trans
      ((setIntegral_le_integral hi (ae_of_all _ fun w ↦ by positivity)).trans (le_of_eq ?_))
    · rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hw
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [pow_le_pow_left₀ hR hw 2]
    · rw [integral_const_mul, integral_exp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 2),
        mul_comm]
      ring
  linarith

/-- The elementary inequality for the quotient of the Gaussian integrals. -/
private lemma gauss_ratio_le {P B T q I : ℝ} (hP : 0 < P) (hB : 0 ≤ B) (hT : 0 ≤ T) (hq : 1 ≤ q)
    (hbq : 2 * T / P ≤ q) (hIge : P - T / q ≤ I) (hI2 : P / 2 ≤ I) :
    (I + B / q) / I ^ 2 ≤
      (1 + (2 * B / P + 2 * T / P + 2 * B / P * (2 * T / P)) / q) / P := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hI0 : 0 < I := lt_of_lt_of_le (by positivity) hI2
  set a := 2 * B / P with ha
  set b := 2 * T / P with hb
  have h1 : 1 + B / q / I ≤ 1 + a / q := by
    have : B / q / I ≤ B / q / (P / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hI2
    refine add_le_add le_rfl (this.trans (le_of_eq ?_))
    rw [ha]
    field_simp
  have h2 : I⁻¹ ≤ (1 + b / q) / P := by
    rw [inv_eq_one_div, div_le_div_iff₀ hI0 hP, one_mul]
    have h3 : b / q = 2 * (T / q) / P := by rw [hb]; ring
    have h4 : b / q ≤ 1 := (div_le_one hq0).2 hbq
    have h5 : P * (b / q) = 2 * (T / q) := by rw [h3]; field_simp
    have h6 : 0 ≤ T / q := by positivity
    have h7 : (P - T / q) * (1 + b / q) ≤ (1 + b / q) * I := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hIge (by positivity)
    nlinarith [mul_nonneg h6 (sub_nonneg.2 h4)]
  have h3 : (1 + a / q) * (1 + b / q) ≤ 1 + (a + b + a * b) / q := by
    have h4 : a * b / q ^ 2 ≤ a * b / q :=
      div_le_div_of_nonneg_left (by positivity) hq0 (le_self_pow₀ hq two_ne_zero)
    have h5 : (1 + a / q) * (1 + b / q) = 1 + a / q + b / q + a * b / q ^ 2 := by ring
    rw [h5, add_div, add_div]
    linarith
  calc (I + B / q) / I ^ 2 = (1 + B / q / I) * I⁻¹ := by field_simp
    _ ≤ (1 + a / q) * ((1 + b / q) / P) :=
      mul_le_mul h1 h2 (inv_nonneg.2 hI0.le) (by positivity)
    _ = (1 + a / q) * (1 + b / q) / P := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h3 hP.le

/-- The upper bound in (34). -/
private lemma kernel_le (𝓜 : LocalModel S V n univ) :
    ∃ E : ℝ, 0 < E ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ x,
      ‖kernel V (S.H k) x x‖ ≤ 1 / (Real.pi ^ n * 𝓜.D x) * (k : ℝ) ^ n * (1 + E / √k) := by
  set P := Real.pi ^ n
  have hP0 : 0 < P := pow_pos Real.pi_pos n
  have hr := 𝓜.r₀_pos
  have hC0 : 0 < 𝓜.C := lt_of_lt_of_le one_pos 𝓜.one_le_C
  set T := (2 * Real.pi) ^ n * (8 / 𝓜.r₀ ^ 2) with hT
  have hT0 : 0 < T := by positivity
  set B := 625 * (𝓜.C ^ 2 + 2 * 𝓜.C * (1 + 𝓜.C ^ 2)) * (2 * Real.pi) ^ n
  have hB0 : 0 < B := by positivity
  set a := 2 * B / P
  set b := 2 * T / P
  refine ⟨a + b + a * b, by positivity, ⌈b ^ 2⌉₊ + 1, by omega, fun k hk x ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hq : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hk1)
  set q := √(k : ℝ) with hqdef
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hbq : b ≤ q := by
    refine Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans ?_)
    exact_mod_cast (show ⌈b ^ 2⌉₊ ≤ k by omega)
  set R := 𝓜.r₀ * q / 2 with hRdef
  have hR : 0 < R := by positivity
  set I := ∫ w in ball (0 : Cn n) R, Real.exp (-1 * ‖w‖ ^ 2) with hI
  have htail : (2 * Real.pi) ^ n * Real.exp (-R ^ 2 / 2) ≤ T / q := by
    have h1 : Real.exp (-R ^ 2 / 2) ≤ 8 / 𝓜.r₀ ^ 2 / q := by
      have h2 : -R ^ 2 / 2 = -(𝓜.r₀ ^ 2 * q ^ 2 / 8) := by rw [hRdef]; ring
      have h3 : 𝓜.r₀ ^ 2 * q / 8 ≤ Real.exp (𝓜.r₀ ^ 2 * q ^ 2 / 8) := by
        have : 𝓜.r₀ ^ 2 * q / 8 ≤ 𝓜.r₀ ^ 2 * q ^ 2 / 8 := by
          gcongr
          exact le_self_pow₀ hq two_ne_zero
        exact this.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
      rw [h2, Real.exp_neg]
      refine (inv_anti₀ (by positivity) h3).trans (le_of_eq ?_)
      field_simp
    rw [hT, mul_div_assoc]
    gcongr
  have hIge : P - T / q ≤ I := by
    have := setIntegral_gauss_ge (n := n) hR.le
    linarith
  have hTq : T / q ≤ P / 2 := by
    rw [div_le_iff₀ hq0]
    have : 2 * T ≤ q * P := (div_le_iff₀ hP0).1 hbq
    linarith
  have hI2 : P / 2 ≤ I := by linarith
  have hI0 : 0 < I := lt_of_lt_of_le (by positivity) hI2
  have hD := D_pos 𝓜 x
  have hRr : R < 𝓜.r₀ * √k := by rw [← hqdef, hRdef]; linarith [mul_pos hr hq0]
  set K := ‖kernel V (S.H k) x x‖ with hK
  have h := norm_sq_at_le 𝓜 (x := x) hk1 hRr (s := fun y ↦ kernel V (S.H k) y x)
    (kernel_mem x)
  have hN : ∫ y, ‖kernel V (S.H k) y x‖ ^ 2 ∂V = K := by
    rw [hK, ← integral_norm_kernel_sq (S.isSectionSpace k) x]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only
    rw [← conj_kernel x y, RCLike.norm_conj]
  rw [hN, ← hI, ← hK, ← hqdef] at h
  have hB' : 625 * (𝓜.C ^ 2 + 2 * 𝓜.C * (1 + 𝓜.C ^ 2)) * (2 * Real.pi) ^ n / q = B / q := rfl
  rw [hB'] at h
  have hfin : (I + B / q) / I ^ 2 ≤ (1 + (a + b + a * b) / q) / P :=
    gauss_ratio_le hP0 hB0.le hT0.le hq hbq hIge hI2
  have hrhs : 1 / (P * 𝓜.D x) * (k : ℝ) ^ n * (1 + (a + b + a * b) / q) =
      (k : ℝ) ^ n / 𝓜.D x * ((1 + (a + b + a * b) / q) / P) := by ring
  rw [hrhs]
  rcases (norm_nonneg (kernel V (S.H k) x x)).eq_or_lt with h0 | h0
  · rw [← hK] at h0
    rw [← h0]
    positivity
  rw [← hK] at h0
  have h1 : K ≤ (k : ℝ) ^ n / 𝓜.D x * ((I + B / q) / I ^ 2) := by
    have h2 : K * (K * I ^ 2) ≤ K * ((k : ℝ) ^ n * ((I + B / q) / 𝓜.D x)) := by
      calc K * (K * I ^ 2) = (K * I) ^ 2 := by ring
        _ ≤ (k : ℝ) ^ n * K * ((I + B / q) / 𝓜.D x) := h
        _ = _ := by ring
    have h3 := le_of_mul_le_mul_left h2 h0
    rw [← le_div_iff₀ (by positivity)] at h3
    exact h3.trans (le_of_eq (by ring))
  exact h1.trans (mul_le_mul_of_nonneg_left hfin (by positivity))

/-- Formula (34): here `D x = (π ⁿ β x)⁻¹`. -/
theorem abs_kernel_sub_le (𝓜 : LocalModel S V n univ) (hM : 𝓜.HasPeak) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ x,
      |‖kernel V (S.H k) x x‖ - 1 / (Real.pi ^ n * 𝓜.D x) * (k : ℝ) ^ n| ≤
        C * (k : ℝ) ^ n / √k := by
  obtain ⟨E, hE, k₁, hk₁, hup⟩ := kernel_le 𝓜
  obtain ⟨Cp, hCp, k₂, _, hpeak⟩ := hM
  have hC0 : 0 < 𝓜.C := lt_of_lt_of_le one_pos 𝓜.one_le_C
  refine ⟨𝓜.C / Real.pi ^ n * (E + Cp), by positivity, max k₁ k₂, le_max_of_le_left hk₁,
    fun k hk x ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans hk₁ (le_trans (le_max_left _ _) hk)
  have hk0 : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast hk1) n
  have hD := D_pos 𝓜 x
  have hu := hup k (le_trans (le_max_left _ _) hk) x
  obtain ⟨s, hs, hsx, hsn⟩ := hpeak k (le_trans (le_max_right _ _) hk) x (mem_univ x)
  have hl := norm_sq_le_kernel (V := V) (S.isSectionSpace k) hs x
  rw [hsx, one_pow] at hl
  set K := ‖kernel V (S.H k) x x‖
  set β := 1 / (Real.pi ^ n * 𝓜.D x) with hβ
  have hβ0 : 0 < β := by positivity
  have hβC : β ≤ 𝓜.C / Real.pi ^ n := by
    have h1 : 1 / 𝓜.D x ≤ 𝓜.C := by
      rw [one_div]
      exact inv_le_of_inv_le₀ hC0 (D_mem 𝓜 x).1
    have h2 : β = 1 / 𝓜.D x / Real.pi ^ n := by rw [hβ]; ring
    rw [h2]
    gcongr
  have hlow : β * (k : ℝ) ^ n * (1 - Cp / √k) ≤ K := by
    have h1 : (k : ℝ) ^ n ≤ K * (Real.pi ^ n * 𝓜.D x * (1 + Cp / √k)) := by
      have h2 := mul_le_mul_of_nonneg_left hl hk0.le
      rw [mul_one, mul_left_comm] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hsn (norm_nonneg _))
    have h3 : β * (k : ℝ) ^ n ≤ K * (1 + Cp / √k) := by
      have h4 := mul_le_mul_of_nonneg_left h1 hβ0.le
      refine h4.trans (le_of_eq ?_)
      rw [hβ]
      field_simp
    rcases le_total (Cp / √k) 1 with h6 | h6
    · refine (mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 h6)).trans ?_
      have : 0 ≤ K * (Cp / √k) ^ 2 := mul_nonneg (norm_nonneg _) (sq_nonneg _)
      nlinarith
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 h6)).trans
        (norm_nonneg _)
  have key : |K - β * (k : ℝ) ^ n| ≤ β * (k : ℝ) ^ n * ((E + Cp) / √k) := by
    have h1 : 0 ≤ β * (k : ℝ) ^ n * (E / √k) := by positivity
    have h2 : 0 ≤ β * (k : ℝ) ^ n * (Cp / √k) := by positivity
    rw [abs_sub_le_iff, add_div]
    constructor <;> linarith
  refine key.trans ?_
  have h := mul_le_mul_of_nonneg_right hβC
    (show 0 ≤ (k : ℝ) ^ n * ((E + Cp) / √k) by positivity)
  calc β * (k : ℝ) ^ n * ((E + Cp) / √k) = β * ((k : ℝ) ^ n * ((E + Cp) / √k)) := by ring
    _ ≤ 𝓜.C / Real.pi ^ n * ((k : ℝ) ^ n * ((E + Cp) / √k)) := h
    _ = _ := by ring

/-- The function `1 / (πⁿ D)` is continuous, as the uniform limit of `K_k(x, x) / kⁿ`. -/
private lemma continuous_beta (𝓜 : LocalModel S V n univ) (hM : 𝓜.HasPeak) :
    Continuous fun x ↦ 1 / (Real.pi ^ n * 𝓜.D x) := by
  obtain ⟨C, _, k₀, hk₀, h⟩ := abs_kernel_sub_le 𝓜 hM
  have hu : TendstoUniformly (fun (k : ℕ) x ↦ ‖kernel V (S.H k) x x‖ / (k : ℝ) ^ n)
      (fun x ↦ 1 / (Real.pi ^ n * 𝓜.D x)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have ht : Tendsto (fun k : ℕ ↦ C / √(k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [ht.eventually_lt_const hε, eventually_ge_atTop k₀] with k hk hk' x
    have hk0 : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast le_trans hk₀ hk') n
    rw [Real.dist_eq, abs_sub_comm]
    refine lt_of_le_of_lt ?_ hk
    have h1 := h k hk' x
    set β := 1 / (Real.pi ^ n * 𝓜.D x)
    have h2 : ‖kernel V (S.H k) x x‖ / (k : ℝ) ^ n - β =
        (‖kernel V (S.H k) x x‖ - β * (k : ℝ) ^ n) / (k : ℝ) ^ n := by
      field_simp
    rw [h2, abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
    exact h1.trans (le_of_eq (by ring))
  refine hu.continuous (Eventually.frequently (Eventually.of_forall fun k ↦ ?_))
  exact ((continuous_norm_kernel (S.isSectionSpace k)).comp
    (continuous_id.prodMk continuous_id)).div_const _

/-- The properties (8), (9), (34) from the local model and the decay of the kernel. -/
theorem isPositive (𝓜 : LocalModel S V n univ) (hM : 𝓜.HasPeak)
    (hd : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ x y,
      ‖kernel V (S.H k) x y‖ ≤ C * (k : ℝ) ^ n * Real.exp (-c * √k * dist x y)) :
    S.IsPositive V n fun x ↦ 1 / (Real.pi ^ n * 𝓜.D x) := by
  have hC0 : 0 < 𝓜.C := lt_of_lt_of_le one_pos 𝓜.one_le_C
  have hP0 : 0 < Real.pi ^ n := pow_pos Real.pi_pos n
  refine ⟨continuous_beta 𝓜 hM, fun x ↦ ?_, ?_, hd, abs_kernel_sub_le 𝓜 hM⟩
  · have := D_pos 𝓜 x
    positivity
  obtain ⟨C, hC, k₀, hk₀, h⟩ := abs_kernel_sub_le 𝓜 hM
  set c := 1 / (Real.pi ^ n * 𝓜.C)
  have hc0 : 0 < c := by positivity
  refine ⟨c / 2, 𝓜.C / Real.pi ^ n + C, by positivity, by positivity,
    max k₀ ⌈(2 * C / c) ^ 2⌉₊, le_max_of_le_left hk₀, fun k hk x ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans hk₀ (le_trans (le_max_left _ _) hk)
  have hq : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hk1)
  have hq0 : 0 < √(k : ℝ) := lt_of_lt_of_le one_pos hq
  have hk0 : (0 : ℝ) ≤ (k : ℝ) ^ n := by positivity
  have hCq : 2 * C / c ≤ √(k : ℝ) := by
    refine Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans ?_)
    exact_mod_cast le_trans (le_max_right _ _) hk
  have h1 := abs_sub_le_iff.1 (h k (le_trans (le_max_left _ _) hk) x)
  have hD := D_pos 𝓜 x
  set β := 1 / (Real.pi ^ n * 𝓜.D x) with hβ
  have hlow : c ≤ β :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (D_mem 𝓜 x).2 hP0.le)
  have hup : β ≤ 𝓜.C / Real.pi ^ n := by
    have h2 : 1 / 𝓜.D x ≤ 𝓜.C := by
      rw [one_div]
      exact inv_le_of_inv_le₀ hC0 (D_mem 𝓜 x).1
    have h3 : β = 1 / 𝓜.D x / Real.pi ^ n := by rw [hβ]; ring
    rw [h3]
    gcongr
  have he : C * (k : ℝ) ^ n / √k ≤ c / 2 * (k : ℝ) ^ n := by
    rw [div_le_iff₀ hq0]
    have : 2 * C ≤ √(k : ℝ) * c := (div_le_iff₀ hc0).1 hCq
    nlinarith [mul_le_mul_of_nonneg_right this hk0]
  have he' : C * (k : ℝ) ^ n / √k ≤ C * (k : ℝ) ^ n := div_le_self (by positivity) hq
  have h4 := mul_le_mul_of_nonneg_right hlow hk0
  have h5 := mul_le_mul_of_nonneg_right hup hk0
  constructor
  · linarith [h1.2]
  · linarith [h1.1]

/-- The kernel of level `k` in the scaled coordinates at `x`, normalized. -/
private noncomputable def scaledKernel (𝓜 : LocalModel S V n univ) (x : X) (k : ℕ)
    (w w' : Cn n) : ℂ :=
  (Real.pi ^ n * 𝓜.D x / (k : ℝ) ^ n : ℝ) * (𝓜.fr x k w *
    kernel V (S.H k) (𝓜.T x k w) (𝓜.T x k w') * conj (𝓜.fr x k w'))

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The modulus of the scaled kernel in terms of the frames and of the Bergman kernel. -/
private lemma norm_scaledKernel (𝓜 : LocalModel S V n univ) (x : X) (k : ℕ) (w w' : Cn n) :
    ‖scaledKernel 𝓜 x k w w'‖ = Real.pi ^ n * 𝓜.D x / (k : ℝ) ^ n *
      (‖𝓜.fr x k w‖ * ‖kernel V (S.H k) (𝓜.T x k w) (𝓜.T x k w')‖ * ‖𝓜.fr x k w'‖) := by
  have := D_pos 𝓜 x
  rw [scaledKernel, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- `|Π(x, y)|² ≤ Π(x, x) Π(y, y)`. -/
private lemma norm_kernel_sq_le (k : ℕ) (x y : X) :
    ‖kernel V (S.H k) x y‖ ^ 2 ≤ ‖kernel V (S.H k) x x‖ * ‖kernel V (S.H k) y y‖ := by
  have h := norm_sq_le_kernel (V := V) (S.isSectionSpace k) (kernel_mem (V := V) y) x
  have hN : ∫ z, ‖kernel V (S.H k) z y‖ ^ 2 ∂V = ‖kernel V (S.H k) y y‖ := by
    rw [← integral_norm_kernel_sq (S.isSectionSpace k) y]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only
    rw [← conj_kernel y z, RCLike.norm_conj]
  rwa [hN] at h

/-- The scaled kernels are uniformly bounded on bounded sets. -/
private lemma norm_scaledKernel_le (𝓜 : LocalModel S V n univ) (M : ℝ) :
    ∃ A : ℝ, ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ x, ∀ w w' : Cn n, ‖w‖ ≤ M → ‖w'‖ ≤ M →
      ‖w‖ < 𝓜.r₀ * √k → ‖w'‖ < 𝓜.r₀ * √k → ‖scaledKernel 𝓜 x k w w'‖ ≤ A := by
  obtain ⟨E, hE, k₀, hk₀, h⟩ := kernel_le 𝓜
  have hC0 : 0 < 𝓜.C := lt_of_lt_of_le one_pos 𝓜.one_le_C
  set F := Real.exp (M ^ 2 / 2 + M ^ 2 / 8) with hF
  refine ⟨F * F * (𝓜.C * 𝓜.C * (1 + E)), k₀, hk₀, fun k hk x w w' hw hw' hwr hwr' ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans hk₀ hk
  have hq : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hk1)
  have hD := D_pos 𝓜 x
  have hfr (u : Cn n) (hu : ‖u‖ ≤ M) (hur : ‖u‖ < 𝓜.r₀ * √k) : ‖𝓜.fr x k u‖ ≤ F := by
    obtain ⟨ε, -, h2, h3⟩ := 𝓜.exists_norm_fr (mem_univ x) hk1 hur
    rw [h3, hF, Real.exp_le_exp]
    have h4 := pow_le_pow_left₀ (norm_nonneg u) hu 2
    linarith [le_abs_self ε]
  set Q := (k : ℝ) ^ n * (1 + E) / Real.pi ^ n * 𝓜.C with hQ
  have hdiag (y : X) : ‖kernel V (S.H k) y y‖ ≤ Q := by
    have hDy := D_pos 𝓜 y
    have h1 : 1 / 𝓜.D y ≤ 𝓜.C := by
      rw [one_div]
      exact inv_le_of_inv_le₀ hC0 (D_mem 𝓜 y).1
    have h2 : 1 + E / √k ≤ 1 + E := add_le_add le_rfl (div_le_self hE.le hq)
    have h3 : 1 / (Real.pi ^ n * 𝓜.D y) * (k : ℝ) ^ n * (1 + E / √k) =
        (k : ℝ) ^ n * (1 + E / √k) / Real.pi ^ n * (1 / 𝓜.D y) := by ring
    refine (h k hk y).trans (h3.le.trans ?_)
    rw [hQ]
    gcongr
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hdiag x)
  have hK : ‖kernel V (S.H k) (𝓜.T x k w) (𝓜.T x k w')‖ ≤ Q := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hQ0 ?_
    rw [sq Q]
    exact (norm_kernel_sq_le k _ _).trans
      (mul_le_mul (hdiag _) (hdiag _) (norm_nonneg _) hQ0)
  rw [norm_scaledKernel]
  have h1 : ‖𝓜.fr x k w‖ * ‖kernel V (S.H k) (𝓜.T x k w) (𝓜.T x k w')‖ * ‖𝓜.fr x k w'‖ ≤
      F * Q * F :=
    mul_le_mul (mul_le_mul (hfr w hw hwr) hK (norm_nonneg _) (Real.exp_pos _).le)
      (hfr w' hw' hwr') (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le hQ0)
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  have h2 : Real.pi ^ n * 𝓜.D x / (k : ℝ) ^ n * (F * Q * F) =
      F * F * (𝓜.D x * 𝓜.C * (1 + E)) := by
    rw [hQ]; field_simp
  rw [h2]
  gcongr
  exact (D_mem 𝓜 x).2

/-- If the levels `κ j` tend to infinity, so do their square roots. -/
private lemma tendsto_sqrt_level {l : Filter ℕ} {κ : ℕ → ℕ} (hκ : Tendsto κ l atTop) :
    Tendsto (fun j ↦ √(κ j : ℝ)) l atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)

/-- The points `T u` of the scaled charts approach the centres, so the values of `β` agree in
the limit. -/
private lemma tendsto_beta_ratio (𝓜 : LocalModel S V n univ) (hM : 𝓜.HasPeak)
    {l : Filter ℕ} (x : ℕ → X) (κ : ℕ → ℕ) (hκ : Tendsto κ l atTop) (u : ℕ → Cn n) {u₀ : Cn n}
    (hu : Tendsto u l (𝓝 u₀)) (hev : ∀ᶠ j in l, 1 ≤ κ j ∧ ‖u j‖ < 𝓜.r₀ * √(κ j : ℝ)) :
    Tendsto (fun j ↦ 1 / (Real.pi ^ n * 𝓜.D (𝓜.T (x j) (κ j) (u j))) /
      (1 / (Real.pi ^ n * 𝓜.D (x j)))) l (𝓝 1) := by
  have hC0 : 0 < 𝓜.C := lt_of_lt_of_le one_pos 𝓜.one_le_C
  have hP0 : 0 < Real.pi ^ n := pow_pos Real.pi_pos n
  obtain ⟨β, hβ⟩ : ∃ β : X → ℝ, ∀ y, β y = 1 / (Real.pi ^ n * 𝓜.D y) := ⟨_, fun _ ↦ rfl⟩
  simp only [← hβ]
  have hinv : Tendsto (fun j ↦ (√(κ j : ℝ))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_level hκ)
  have hdist : Tendsto (fun j ↦ dist (𝓜.T (x j) (κ j) (u j)) (x j)) l (𝓝 0) := by
    have h0 : Tendsto (fun j ↦ 𝓜.C * ((√(κ j : ℝ))⁻¹ * ‖u j‖)) l (𝓝 0) := by
      simpa using (hinv.mul hu.norm).const_mul 𝓜.C
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ h0
    filter_upwards [hev] with j ⟨h1, h2⟩
    have hq0 : 0 < √(κ j : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast h1)
    have hn : ‖(√(κ j : ℝ))⁻¹ • u j‖ = (√(κ j : ℝ))⁻¹ * ‖u j‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hq0.le]
    have hz : (√(κ j : ℝ))⁻¹ • u j ∈ ball (0 : Cn n) 𝓜.r₀ := by
      rw [mem_ball_zero_iff, hn, inv_mul_eq_div, div_lt_iff₀ hq0]
      exact h2
    have h := 𝓜.dist_le (x j) (mem_univ _) _ hz 0 (mem_ball_self 𝓜.r₀_pos)
    rwa [𝓜.T_zero _ (mem_univ _), dist_zero_right, hn] at h
  have hβc : Continuous β := by
    rw [funext hβ]
    exact continuous_beta 𝓜 hM
  have huc : UniformContinuous β := CompactSpace.uniformContinuous_of_continuous hβc
  have h0 : Tendsto (fun j ↦ dist (β (𝓜.T (x j) (κ j) (u j))) (β (x j))) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨d, hd, h⟩ := Metric.uniformContinuous_iff.1 huc e he
    filter_upwards [hdist.eventually_lt_const hd] with j hj
    rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg]
    exact h hj
  have hlow (y : X) : 1 / (Real.pi ^ n * 𝓜.C) ≤ β y := by
    have := D_pos 𝓜 y
    rw [hβ]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (D_mem 𝓜 y).2 hP0.le)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (by simpa using h0.mul_const (Real.pi ^ n * 𝓜.C))
  have hβ0 : 0 < β (x j) := lt_of_lt_of_le (by positivity) (hlow _)
  rw [div_sub_one hβ0.ne', norm_div, Real.norm_of_nonneg hβ0.le, Real.dist_eq,
    ← Real.norm_eq_abs, div_le_iff₀ hβ0, mul_assoc]
  refine le_mul_of_one_le_right (norm_nonneg _) ?_
  have := mul_le_mul_of_nonneg_left (hlow (x j)) (show 0 ≤ Real.pi ^ n * 𝓜.C by positivity)
  rwa [mul_one_div_cancel (by positivity)] at this

/-- Formula (34) along a sequence of points. -/
private lemma tendsto_kernel_ratio (𝓜 : LocalModel S V n univ) (hM : 𝓜.HasPeak)
    {l : Filter ℕ} (κ : ℕ → ℕ) (hκ : Tendsto κ l atTop) (y : ℕ → X) :
    Tendsto (fun j ↦ ‖kernel V (S.H (κ j)) (y j) (y j)‖ /
      (1 / (Real.pi ^ n * 𝓜.D (y j)) * (κ j : ℝ) ^ n)) l (𝓝 1) := by
  have hP0 : 0 < Real.pi ^ n := pow_pos Real.pi_pos n
  have hinv : Tendsto (fun j ↦ (√(κ j : ℝ))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_level hκ)
  obtain ⟨C, hC, k₀, hk₀, h⟩ := abs_kernel_sub_le 𝓜 hM
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun j ↦ C * (Real.pi ^ n * 𝓜.C) * (√(κ j : ℝ))⁻¹) l (𝓝 0) := by
    simpa using hinv.const_mul (C * (Real.pi ^ n * 𝓜.C))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
  filter_upwards [hκ.eventually_ge_atTop k₀] with j hj
  have hk1 : 1 ≤ κ j := le_trans hk₀ hj
  have hk0 : (0 : ℝ) < (κ j : ℝ) ^ n := pow_pos (by exact_mod_cast hk1) n
  have hDy := D_pos 𝓜 (y j)
  have h1 := h (κ j) hj (y j)
  set β := 1 / (Real.pi ^ n * 𝓜.D (y j)) with hβ
  have hβ0 : 0 < β := by positivity
  have h2 : 1 / β ≤ Real.pi ^ n * 𝓜.C := by
    rw [hβ, one_div_one_div]
    exact mul_le_mul_of_nonneg_left (D_mem 𝓜 (y j)).2 hP0.le
  have hpos : 0 < β * (κ j : ℝ) ^ n := mul_pos hβ0 hk0
  rw [div_sub_one hpos.ne', norm_div, Real.norm_of_nonneg hpos.le, Real.norm_eq_abs,
    div_le_iff₀ hpos]
  refine h1.trans ?_
  have h3 : 1 ≤ Real.pi ^ n * 𝓜.C * β := (div_le_iff₀ hβ0).1 h2
  have h4 := mul_le_mul_of_nonneg_left h3
    (show 0 ≤ C * (κ j : ℝ) ^ n / √(κ j : ℝ) by positivity)
  rw [mul_one] at h4
  exact h4.trans (le_of_eq (by ring))

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The square of the modulus of the frame tends to the Gaussian weight. -/
private lemma tendsto_norm_fr_sq (𝓜 : LocalModel S V n univ) {l : Filter ℕ} (x : ℕ → X)
    (κ : ℕ → ℕ) (hκ : Tendsto κ l atTop) (u : ℕ → Cn n) {u₀ : Cn n} (hu : Tendsto u l (𝓝 u₀))
    (hev : ∀ᶠ j in l, 1 ≤ κ j ∧ ‖u j‖ < 𝓜.r₀ * √(κ j : ℝ)) :
    Tendsto (fun j ↦ ‖𝓜.fr (x j) (κ j) (u j)‖ ^ 2) l (𝓝 (Real.exp (‖u₀‖ ^ 2))) := by
  have hinv : Tendsto (fun j ↦ (√(κ j : ℝ))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_level hκ)
  have hex (j : ℕ) : ∃ ε : ℝ, (1 ≤ κ j ∧ ‖u j‖ < 𝓜.r₀ * √(κ j : ℝ)) →
      |ε| ≤ 𝓜.C * ‖u j‖ ^ 3 / √(κ j : ℝ) ∧
        ‖𝓜.fr (x j) (κ j) (u j)‖ ^ 2 = Real.exp (‖u j‖ ^ 2 + 2 * ε) := by
    by_cases hj : 1 ≤ κ j ∧ ‖u j‖ < 𝓜.r₀ * √(κ j : ℝ)
    · obtain ⟨ε, h3, -, h4⟩ := 𝓜.exists_norm_fr (mem_univ (x j)) hj.1 hj.2
      refine ⟨ε, fun _ ↦ ⟨h3, ?_⟩⟩
      rw [h4, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    · exact ⟨0, fun h ↦ (hj h).elim⟩
  choose ε hε' using hex
  have hε : ∀ᶠ j in l, |ε j| ≤ 𝓜.C * ‖u j‖ ^ 3 / √(κ j : ℝ) ∧
      ‖𝓜.fr (x j) (κ j) (u j)‖ ^ 2 = Real.exp (‖u j‖ ^ 2 + 2 * ε j) := hev.mono hε'
  have hε0 : Tendsto ε l (𝓝 0) := by
    have h0 : Tendsto (fun j ↦ 𝓜.C * ‖u j‖ ^ 3 * (√(κ j : ℝ))⁻¹) l (𝓝 0) := by
      simpa using ((hu.norm.pow 3).const_mul 𝓜.C).mul hinv
    exact squeeze_zero_norm' (hε.mono fun j h ↦ by
      rw [Real.norm_eq_abs, ← div_eq_mul_inv]; exact h.1) h0
  have h := (Real.continuous_exp.tendsto _).comp ((hu.norm.pow 2).add (hε0.const_mul 2))
  rw [mul_zero, add_zero] at h
  exact h.congr' (hε.mono fun j h ↦ h.2.symm)

/-- The scaled kernel on the diagonal, along a sequence with convergent points. -/
private lemma tendsto_scaledKernel_diag (𝓜 : LocalModel S V n univ) (hM : 𝓜.HasPeak)
    {l : Filter ℕ} (x : ℕ → X) (κ : ℕ → ℕ) (hκ : Tendsto κ l atTop) (u : ℕ → Cn n) {u₀ : Cn n}
    (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun j ↦ scaledKernel 𝓜 (x j) (κ j) (u j) (u j)) l
      (𝓝 (Real.exp (‖u₀‖ ^ 2) : ℂ)) := by
  have hev : ∀ᶠ j in l, 1 ≤ κ j ∧ ‖u j‖ < 𝓜.r₀ * √(κ j : ℝ) := by
    filter_upwards [hκ.eventually_ge_atTop 1,
      hu.norm.eventually_lt_const (lt_add_one ‖u₀‖),
      ((tendsto_sqrt_level hκ).const_mul_atTop 𝓜.r₀_pos).eventually_ge_atTop
        (‖u₀‖ + 1)] with j h1 h2 h3
    exact ⟨h1, h2.trans_le h3⟩
  have hall := (Complex.continuous_ofReal.tendsto _).comp
    (((tendsto_norm_fr_sq 𝓜 x κ hκ u hu hev).mul
      (tendsto_kernel_ratio 𝓜 hM κ hκ fun j ↦ 𝓜.T (x j) (κ j) (u j))).mul
      (tendsto_beta_ratio 𝓜 hM x κ hκ u hu hev))
  rw [mul_one, mul_one] at hall
  refine hall.congr' ?_
  filter_upwards [hκ.eventually_ge_atTop 1] with j hj
  have hD := D_pos 𝓜 (x j)
  have hDy := D_pos 𝓜 (𝓜.T (x j) (κ j) (u j))
  rw [Function.comp, scaledKernel, mul_right_comm (𝓜.fr (x j) (κ j) (u j)), Complex.mul_conj',
    kernel_self (V := V) (H := S.H (κ j)) (𝓜.T (x j) (κ j) (u j))]
  simp only [Complex.norm_real, norm_norm]
  norm_cast
  field_simp

/-- The restriction of the scaled kernel to a complex line is holomorphic in `t`. -/
private lemma differentiableOn_scaledKernel (𝓜 : LocalModel S V n univ) (x : X) {k : ℕ}
    (hk : 1 ≤ k) (a b : Cn n) {R : ℝ} (hR : ∀ t : ℂ, ‖t‖ < R → ‖a‖ + ‖t‖ * ‖b‖ < 𝓜.r₀ * √k) :
    DifferentiableOn ℂ (fun t : ℂ ↦ scaledKernel 𝓜 x k (a + t • b) (a + conj t • b))
      (ball 0 R) := by
  obtain ⟨e, he⟩ := exists_isONB (V := V) (S.isSectionSpace k)
  have heq (w w' : Cn n) : scaledKernel 𝓜 x k w w' =
      (Real.pi ^ n * 𝓜.D x / (k : ℝ) ^ n : ℝ) *
        ∑ j, 𝓜.loc x k (e j : X → ℂ) w * conj (𝓜.loc x k (e j : X → ℂ) w') := by
    rw [scaledKernel, kernel_eq_sum (S.isSectionSpace k) he, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [LocalModel.loc, map_mul]
    ring
  have hline (s : X → ℂ) (hs : s ∈ S.H k) :
      DifferentiableOn ℂ (fun t : ℂ ↦ 𝓜.loc x k s (a + t • b)) (ball 0 R) := by
    refine (𝓜.differentiableOn_loc (mem_univ x) hk hs).comp
      ((differentiable_id.smul_const b).const_add a).differentiableOn fun t ht ↦ ?_
    rw [mem_ball_zero_iff] at ht ⊢
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_smul]
    exact hR t ht
  simp only [heq]
  refine (DifferentiableOn.fun_sum fun j _ ↦ ?_).const_mul _
  refine (hline _ (e j).property).mul fun t ht ↦ ?_
  have ht' : conj t ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball_zero_iff, RCLike.norm_conj] using ht
  have h := ((hline _ (e j).property).differentiableAt (isOpen_ball.mem_nhds ht')).conj_conj
  rw [Complex.conj_conj] at h
  exact h.differentiableWithinAt

/-- Normal family in one variable: the scaled kernels on the complex lines through `a j` in the
direction `b j` have an entire limit. -/
private lemma exists_tendsto_scaledKernel_line (𝓜 : LocalModel S V n univ) {l : Ultrafilter ℕ}
    (x : ℕ → X) (κ : ℕ → ℕ) (hκ : Tendsto κ l atTop) (a b : ℕ → Cn n) {a₀ b₀ : Cn n}
    (hat : Tendsto a l (𝓝 a₀)) (hbt : Tendsto b l (𝓝 b₀)) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ t : ℂ, Tendsto (fun j ↦
      scaledKernel 𝓜 (x j) (κ j) (a j + t • b j) (a j + conj t • b j)) l (𝓝 (G t)) := by
  set N := ‖a₀‖ + ‖b₀‖ + 1 with hN
  have hN0 : 0 < N := by positivity
  have hbd : ∀ᶠ j in (l : Filter ℕ), ‖a j‖ ≤ N ∧ ‖b j‖ ≤ N := by
    filter_upwards [hat.norm.eventually_le_const (show ‖a₀‖ < N by
        rw [hN]; linarith [norm_nonneg b₀]),
      hbt.norm.eventually_le_const (show ‖b₀‖ < N by
        rw [hN]; linarith [norm_nonneg a₀])] with j h1 h2
    exact ⟨h1, h2⟩
  set R : ℕ → ℝ := fun j ↦ 𝓜.r₀ * √(κ j : ℝ) / N - 1 with hRdef
  have hR : Tendsto R l atTop := tendsto_atTop_add_const_right _ _
    (((tendsto_sqrt_level hκ).const_mul_atTop 𝓜.r₀_pos).atTop_div_const hN0)
  have hin (j : ℕ) (hj : ‖a j‖ ≤ N ∧ ‖b j‖ ≤ N) (t : ℂ) (ht : ‖t‖ < R j) :
      ‖a j‖ + ‖t‖ * ‖b j‖ < 𝓜.r₀ * √(κ j : ℝ) := by
    have h1 : (‖t‖ + 1) * N < 𝓜.r₀ * √(κ j : ℝ) := by
      rw [← lt_div_iff₀ hN0]
      simp only [hRdef] at ht
      linarith
    have h2 := mul_le_mul_of_nonneg_left hj.2 (norm_nonneg t)
    linarith [hj.1]
  set f : ℕ → Cn 1 → ℂ := fun j z ↦
    scaledKernel 𝓜 (x j) (κ j) (a j + z 0 • b j) (a j + conj (z 0) • b j) with hf
  have hzn (z : Cn 1) : ‖z 0‖ ≤ ‖z‖ := PiLp.norm_apply_le z 0
  have hfd : ∀ᶠ j in (l : Filter ℕ), DifferentiableOn ℂ (f j) (ball 0 (R j)) := by
    filter_upwards [hbd, hκ.eventually_ge_atTop 1] with j hj h1
    have h := differentiableOn_scaledKernel 𝓜 (x j) h1 (a j) (b j) (hin j hj)
    refine h.comp (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).differentiableOn fun z hz ↦ ?_
    rw [mem_ball_zero_iff] at hz ⊢
    exact (hzn z).trans_lt hz
  have hfb : ∀ M : ℝ, ∃ C : ℝ, ∀ᶠ j in (l : Filter ℕ), ∀ z, ‖z‖ ≤ M → ‖f j z‖ ≤ C := by
    intro M
    obtain ⟨A, k₀, -, hA⟩ := norm_scaledKernel_le 𝓜 (N + M * N)
    refine ⟨A, ?_⟩
    filter_upwards [hbd, hκ.eventually_ge_atTop k₀, hR.eventually_gt_atTop M] with j hj h1 h2 z hz
    have ht : ‖z 0‖ ≤ M := (hzn z).trans hz
    have hlt := hin j hj (z 0) (ht.trans_lt h2)
    have hle : ‖a j‖ + ‖z 0‖ * ‖b j‖ ≤ N + M * N :=
      add_le_add hj.1 (mul_le_mul ht hj.2 (norm_nonneg _) ((norm_nonneg _).trans ht))
    have hn (t : ℂ) (htt : ‖t‖ = ‖z 0‖) : ‖a j + t • b j‖ ≤ ‖a j‖ + ‖z 0‖ * ‖b j‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, htt]
    have h3 := hn (z 0) rfl
    have h4 := hn (conj (z 0)) (RCLike.norm_conj _)
    exact hA (κ j) h1 (x j) _ _ (h3.trans hle) (h4.trans hle) (h3.trans_lt hlt)
      (h4.trans_lt hlt)
  obtain ⟨G, hG, hGu⟩ := exists_tendsto_of_locally_bounded l hR hfd hfb
  have hs : Differentiable ℂ fun t : ℂ ↦ (EuclideanSpace.single (0 : Fin 1) t) := by
    rw [differentiable_piLp]
    intro i
    simp only [Fin.fin_one_eq_zero i, PiLp.single_apply, ite_true]
    exact differentiable_id
  refine ⟨fun t ↦ G (EuclideanSpace.single 0 t), hG.comp hs, fun t ↦ ?_⟩
  have h := (hGu ‖t‖).tendsto_at (x := EuclideanSpace.single 0 t) (by simp)
  simpa [hf] using h

/-- Universality along a sequence: the step from the diagonal to all pairs is by one variable. -/
private lemma tendsto_scaledKernel (𝓜 : LocalModel S V n univ) (hM : 𝓜.HasPeak)
    {l : Ultrafilter ℕ} (x : ℕ → X) (κ : ℕ → ℕ) (hκ : Tendsto κ l atTop) (w w' : ℕ → Cn n)
    {v v' : Cn n} (hw : Tendsto w l (𝓝 v)) (hw' : Tendsto w' l (𝓝 v')) :
    Tendsto (fun j ↦ scaledKernel 𝓜 (x j) (κ j) (w j) (w' j)) l
      (𝓝 (Complex.exp (inner ℂ v' v))) := by
  set c : ℂ := (2 * Complex.I)⁻¹ with hc
  set a : ℕ → Cn n := fun j ↦ (2⁻¹ : ℂ) • (w j + w' j) with ha
  set b : ℕ → Cn n := fun j ↦ c • (w j - w' j) with hb
  set a₀ : Cn n := (2⁻¹ : ℂ) • (v + v') with ha₀
  set b₀ : Cn n := c • (v - v') with hb₀
  have hat : Tendsto a l (𝓝 a₀) := (hw.add hw').const_smul _
  have hbt : Tendsto b l (𝓝 b₀) := (hw.sub hw').const_smul _
  obtain ⟨G, hG, hlim⟩ := exists_tendsto_scaledKernel_line 𝓜 x κ hκ a b hat hbt
  set E : ℂ → ℂ := fun t ↦ Complex.exp (inner ℂ (a₀ + conj t • b₀) (a₀ + t • b₀)) with hE
  have hEd : Differentiable ℂ E := by
    have h : E = fun t ↦ Complex.exp (inner ℂ a₀ a₀ + t * inner ℂ a₀ b₀ +
        t * inner ℂ b₀ a₀ + t * t * inner ℂ b₀ b₀) := by
      funext t
      simp only [hE, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        Complex.conj_conj]
      ring_nf
    rw [h]
    fun_prop
  have hreal (t : ℝ) : G t = E t := by
    have hu : Tendsto (fun j ↦ a j + (t : ℂ) • b j) l (𝓝 (a₀ + (t : ℂ) • b₀)) :=
      hat.add (hbt.const_smul _)
    have h1 := tendsto_scaledKernel_diag 𝓜 hM x κ hκ _ hu
    have h2 := hlim t
    simp only [Complex.conj_ofReal] at h2
    rw [tendsto_nhds_unique h2 h1, hE]
    simp only [Complex.conj_ofReal]
    rw [inner_self_eq_norm_sq_to_K]
    simp [Complex.ofReal_exp]
  have hGE : G = E := by
    refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0)
      (fun z _ ↦ hG.analyticAt z) (fun z _ ↦ hEd.analyticAt z) ?_
    have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
          nhdsWithin_le_nhds) ?_
      exact eventually_nhdsWithin_of_forall fun t ht ↦ by simpa using ht
    exact ht.frequently (Frequently.of_forall hreal)
  have hcI : Complex.I * c = 2⁻¹ := by
    rw [hc, mul_inv, mul_left_comm, mul_inv_cancel₀ Complex.I_ne_zero, mul_one]
  have hIw (y y' : Cn n) : (2⁻¹ : ℂ) • (y + y') + Complex.I • c • (y - y') = y := by
    rw [smul_smul, hcI]
    module
  have hIw' (y y' : Cn n) : (2⁻¹ : ℂ) • (y + y') + conj Complex.I • c • (y - y') = y' := by
    rw [Complex.conj_I, smul_smul, neg_mul, hcI]
    module
  have h := hlim Complex.I
  rw [hGE, hE] at h
  simp only [ha, hb, ha₀, hb₀, hIw, hIw'] at h
  exact h

/-- Universality of the Bergman kernel. -/
theorem kernel_universality (𝓜 : LocalModel S V n univ) (hM : 𝓜.HasPeak) (M : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ x, ∀ w w' : Cn n, ‖w‖ ≤ M → ‖w'‖ ≤ M →
      ‖(Real.pi ^ n * 𝓜.D x / (k : ℝ) ^ n : ℝ) * (𝓜.fr x k w *
        kernel V (S.H k) (𝓜.T x k w) (𝓜.T x k w') * conj (𝓜.fr x k w')) -
          Complex.exp (inner ℂ w' w)‖ ≤ ε := by
  by_contra! h
  choose κ hκ x w w' hw hw' hbad using fun j : ℕ ↦ h (j + 1) (Nat.le_add_left 1 j)
  set l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hκt : Tendsto κ l atTop :=
    (tendsto_atTop_mono (fun j ↦ (Nat.le_succ j).trans (hκ j)) tendsto_id).mono_left hl
  have hlim (u : ℕ → Cn n) (hu : ∀ j, ‖u j‖ ≤ M) : ∃ v, Tendsto u l (𝓝 v) := by
    obtain ⟨v, -, hv⟩ := (isCompact_closedBall (0 : Cn n) M).ultrafilter_le_nhds (l.map u)
      (le_principal_iff.2 (Ultrafilter.mem_map.2 (univ_mem' fun j ↦
        mem_closedBall_zero_iff.2 (hu j))))
    exact ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hlim w hw
  obtain ⟨v', hv'⟩ := hlim w' hw'
  have h1 := tendsto_scaledKernel 𝓜 hM x κ hκt w w' hv hv'
  have h2 : Tendsto (fun j ↦ Complex.exp (inner ℂ (w' j) (w j))) l
      (𝓝 (Complex.exp (inner ℂ v' v))) :=
    (Complex.continuous_exp.tendsto _).comp (hv'.inner hv)
  have h3 := (h1.sub h2).norm
  rw [sub_self, norm_zero] at h3
  obtain ⟨j, hj⟩ := (h3.eventually_lt_const hε).exists
  exact lt_asymm hj (hbad j)

end LocalModel

end FM
