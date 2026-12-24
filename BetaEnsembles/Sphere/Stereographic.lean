/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Defs
import BetaEnsembles.Sphere.Coordinates
import TauCeti.Analysis.SpecialFunctions.Beta.Complex

/-!
# The sphere and the stereographic projection (p. 380)

The normalized area of `𝕊²` is the image of the measure `π⁻¹ (1 + |z|²)⁻² dm(z)` by the inverse of
the stereographic projection, and `‖P - Q‖ = 2 |z - w| / (√(1 + |z|²) √(1 + |w|²))`.

## Implementation notes

The area is compared with `planarArea` in the spherical coordinates of
`BetaEnsembles.Sphere.Coordinates`, with `|z| = cot (θ / 2)`. The moments and the caps are read off
from Archimedes' theorem: the height of a uniform point of `𝕊²` is uniform on `[-1, 1]`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal

namespace BetaEnsembles

/-- The normalized area is a probability measure. -/
instance isProbabilityMeasure_sphereArea : IsProbabilityMeasure sphereArea := by
  constructor
  have h0 : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  rw [sphereArea, normalize, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]

/-- The area charges every nonempty open set. -/
instance isOpenPosMeasure_sphereArea : sphereArea.IsOpenPosMeasure := by
  exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))

/-- The coordinates of a point of the sphere satisfy its equation. -/
theorem sum_sq_coord (P : S2) :
    (P : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (P : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (P : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  have := EuclideanSpace.real_norm_sq_eq (P : EuclideanSpace ℝ (Fin 3))
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_three, one_pow] at this
  exact this.symm

/-- The height of a point of the sphere is between `-1` and `1`. -/
theorem height_mem_Icc (P : S2) : (P : EuclideanSpace ℝ (Fin 3)) 2 ∈ Icc (-1 : ℝ) 1 := by
  have := PiLp.norm_apply_le (P : EuclideanSpace ℝ (Fin 3)) 2
  rwa [norm_eq_of_mem_sphere, Real.norm_eq_abs, abs_le] at this

/-- The chordal distance is at most `2`. -/
theorem dist_le_two (P Q : S2) : dist P Q ≤ 2 := by
  have := dist_le_norm_add_norm (P : EuclideanSpace ℝ (Fin 3)) Q
  rwa [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_add_one_eq_two] at this

/-- An orthogonal transformation preserves the chordal distance. -/
theorem isometry_rotate (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    Isometry (rotate U) :=
  Isometry.of_dist_eq fun P Q ↦ U.dist_map P.val Q.val

/-- The area is invariant under the orthogonal transformations. -/
theorem map_rotate_sphereArea (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    sphereArea.map (rotate U) = sphereArea := by
  rw [sphereArea, normalize, Measure.map_smul _ (isometry_rotate U).continuous.aemeasurable]
  congr 1
  exact (U.map_toSphere volume).trans (by rw [U.measurePreserving.map_eq])

/-- The inverse of the stereographic projection is continuous. -/
theorem continuous_invStereo : Continuous invStereo := by
  have h : ∀ z : ℂ, 1 + ‖z‖ ^ 2 ≠ 0 := fun z ↦ by positivity
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  fin_cases i
  all_goals
    change Continuous fun z : ℂ ↦ _ / (1 + ‖z‖ ^ 2)
    exact Continuous.div (by fun_prop) (by fun_prop) h

/-- The chordal distance in the stereographic coordinate. -/
theorem dist_invStereo (z w : ℂ) :
    dist (invStereo z) (invStereo w) = 2 * ‖z - w‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2)) := by
  have h : ∀ z : ℂ, 0 < 1 + ‖z‖ ^ 2 := fun z ↦ by positivity
  have h2 : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq, div_pow, mul_pow, mul_pow, Real.sq_sqrt (h z).le,
    Real.sq_sqrt (h w).le]
  have hzw : 1 + (z.re ^ 2 + z.im ^ 2) ≠ 0 := h2 z ▸ (h z).ne'
  have hww : 1 + (w.re ^ 2 + w.im ^ 2) ≠ 0 := h2 w ▸ (h w).ne'
  simp only [invStereo, Fin.sum_univ_three, Matrix.cons_val, Real.dist_eq, sq_abs, h2,
    Complex.sub_re, Complex.sub_im]
  field_simp
  ring

/-- The inverse of the stereographic projection is injective. -/
theorem injective_invStereo : Function.Injective invStereo := by
  intro z w h
  have h1 := dist_invStereo z w
  rw [h, dist_self, eq_comm, div_eq_zero_iff] at h1
  rcases h1 with h1 | h1
  · exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith))
  · exact absurd h1 (by positivity)

/-- The measure `π⁻¹ (1 + |z|²)⁻² dm(z)` on the plane. -/
def planarArea : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2))

/-- The area of the unit sphere is `4π`. -/
private theorem toSphere_univ3 :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
    EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

/-- The normalized area in spherical coordinates. -/
private theorem lintegral_sphereArea {g : S2 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ P, g P ∂sphereArea = (ENNReal.ofReal (4 * Real.pi))⁻¹ *
      ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ θ in Ioo 0 Real.pi,
        g (sphPt φ θ) * ENNReal.ofReal (Real.sin θ) := by
  rw [sphereArea, normalize, lintegral_smul_measure, toSphere_univ3, lintegral_surface_two hg,
    smul_eq_mul]

/-- The change of variables `h = cos θ`. -/
private theorem lintegral_sin_comp_cos (G : ℝ → ℝ≥0∞) :
    ∫⁻ θ in Ioo 0 Real.pi, G (Real.cos θ) * ENNReal.ofReal (Real.sin θ) =
      ∫⁻ h in Ioo (-1) 1, G h := by
  have himg : Real.cos '' Ioo 0 Real.pi = Ioo (-1) 1 := by
    ext h
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have h1 := Real.sin_pos_of_mem_Ioo hθ
      have h2 := Real.sin_sq_add_cos_sq θ
      exact ⟨by nlinarith, by nlinarith⟩
    · intro hh
      refine ⟨Real.arccos h, ⟨Real.arccos_pos.2 hh.2, Real.arccos_lt_pi.2 hh.1⟩, ?_⟩
      exact Real.cos_arccos hh.1.le hh.2.le
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.injOn_cos.mono Ioo_subset_Icc_self)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  rw [abs_neg, abs_of_pos (Real.sin_pos_of_mem_Ioo hθ), mul_comm]

/-- Archimedes: the height of a uniform point is uniformly distributed on `[-1, 1]`. -/
private theorem lintegral_sphereArea_height {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ P, G ((P : EuclideanSpace ℝ (Fin 3)) 2) ∂sphereArea =
      2⁻¹ * ∫⁻ h in Ioo (-1) 1, G h := by
  have hm : Measurable fun P : S2 ↦ G ((P : EuclideanSpace ℝ (Fin 3)) 2) :=
    hG.comp (by fun_prop)
  have h : ∀ φ θ : ℝ, (sphPt φ θ : EuclideanSpace ℝ (Fin 3)) 2 = Real.cos θ := fun _ _ ↦ by
    simp [sphPt]
  rw [lintegral_sphereArea hm]
  simp only [h, lintegral_sin_comp_cos, setLIntegral_const, Real.volume_Ioo]
  rw [mul_comm (∫⁻ h in Ioo (-1) 1, G h), ← mul_assoc]
  congr 1
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, show 4 * Real.pi = 2 * (2 * Real.pi) by ring,
    ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top,
    mul_one]

/-- `sin (θ / 2) > 0` for `0 < θ < π`. -/
private theorem sin_half_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩

/-- `cos (θ / 2) > 0` for `0 < θ < π`. -/
private theorem cos_half_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.cos (θ / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩

/-- `1 + cot² = 1 / sin²`. -/
private theorem one_add_cot_sq {t : ℝ} (ht : 0 < Real.sin t) :
    1 + (Real.cos t / Real.sin t) ^ 2 = 1 / Real.sin t ^ 2 := by
  field_simp
  exact Real.sin_sq_add_cos_sq _

/-- The sine as a function of the half angle. -/
private theorem sin_eq_two_mul_half (θ : ℝ) :
    Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  rw [← Real.sin_two_mul, mul_div_cancel₀ θ two_ne_zero]

/-- The function `r = cot (θ / 2)` maps `(0, π)` onto `(0, ∞)`. -/
private theorem image_cot_half :
    (fun θ ↦ Real.cos (θ / 2) / Real.sin (θ / 2)) '' Ioo 0 Real.pi = Ioi 0 := by
  ext r
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact div_pos (cos_half_pos hθ) (sin_half_pos hθ)
  · intro (hr : 0 < r)
    refine ⟨2 * Real.arctan r⁻¹, ⟨?_, ?_⟩, ?_⟩
    · have := Real.arctan_pos.2 (inv_pos.2 hr)
      positivity
    · have := Real.arctan_lt_pi_div_two r⁻¹
      linarith
    · have h : (2 : ℝ) * Real.arctan r⁻¹ / 2 = Real.arctan r⁻¹ := by ring
      have := Real.cos_arctan_pos r⁻¹
      have ht := Real.tan_arctan r⁻¹
      rw [Real.tan_eq_sin_div_cos] at ht
      simp only [h]
      rw [← inv_div, ht, inv_inv]

/-- The derivative of `cot (θ / 2)`. -/
private theorem hasDerivAt_cot_half {θ : ℝ} (hθ : Real.sin (θ / 2) ≠ 0) :
    HasDerivAt (fun θ ↦ Real.cos (θ / 2) / Real.sin (θ / 2))
      (-(1 / (2 * Real.sin (θ / 2) ^ 2))) θ := by
  have h2 : HasDerivAt (fun θ : ℝ ↦ θ / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
  refine (h2.cos.div h2.sin hθ).congr_deriv ?_
  field_simp
  linear_combination (-1 : ℝ) * Real.sin_sq_add_cos_sq (θ / 2)

/-- The function `cot (θ / 2)` is injective on `(0, π)`. -/
private theorem injOn_cot_half :
    InjOn (fun θ ↦ Real.cos (θ / 2) / Real.sin (θ / 2)) (Ioo 0 Real.pi) := by
  refine StrictAntiOn.injOn (strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi) ?_ ?_)
  · exact fun θ hθ ↦ (hasDerivAt_cot_half (sin_half_pos hθ).ne').continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Ioo] at hθ
    have := sin_half_pos hθ
    rw [(hasDerivAt_cot_half this.ne').deriv, neg_lt_zero]
    positivity

/-- The stereographic coordinate of the point with spherical coordinates `(θ, φ)` is
`cot (θ / 2) e^{iφ}`. -/
private theorem invStereo_polar (φ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    invStereo (Complex.polarCoord.symm (Real.cos (θ / 2) / Real.sin (θ / 2), φ)) =
      sphPt φ θ := by
  have hs := sin_half_pos hθ
  have hc := cos_half_pos hθ
  have hn : ‖Complex.polarCoord.symm (Real.cos (θ / 2) / Real.sin (θ / 2), φ)‖ ^ 2 =
      (Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.norm_polarCoord_symm, sq_abs]
  have h1 := one_add_cot_sq hs
  have hsin := sin_eq_two_mul_half θ
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_two_mul', mul_div_cancel₀ θ two_ne_zero]
  have hre : ∀ R : ℝ, (Complex.polarCoord.symm (R, φ)).re = R * Real.cos φ := fun R ↦ by
    simp [Complex.polarCoord_symm_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : ∀ R : ℝ, (Complex.polarCoord.symm (R, φ)).im = R * Real.sin φ := fun R ↦ by
    simp [Complex.polarCoord_symm_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  fin_cases i
  · change 2 * (Complex.polarCoord.symm _).re / (1 + ‖Complex.polarCoord.symm _‖ ^ 2) =
      Real.sin θ * Real.cos φ
    rw [hn, h1, hre, hsin]
    field_simp
  · change 2 * (Complex.polarCoord.symm _).im / (1 + ‖Complex.polarCoord.symm _‖ ^ 2) =
      Real.sin θ * Real.sin φ
    rw [hn, h1, him, hsin]
    field_simp
  · change (‖Complex.polarCoord.symm _‖ ^ 2 - 1) / (1 + ‖Complex.polarCoord.symm _‖ ^ 2) =
      Real.cos θ
    rw [hn, h1, hcos]
    field_simp

/-- The change of variables `r = cot (θ / 2)` on a ray. -/
private theorem lintegral_radial {g : S2 → ℝ≥0∞} (φ : ℝ) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
        (ENNReal.ofReal (1 / (Real.pi * (1 + r ^ 2) ^ 2)) *
          g (invStereo (Complex.polarCoord.symm (r, φ)))) =
      (ENNReal.ofReal (4 * Real.pi))⁻¹ *
        ∫⁻ θ in Ioo 0 Real.pi, g (sphPt φ θ) * ENNReal.ofReal (Real.sin θ) := by
  rw [← image_cot_half, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun θ hθ ↦ (hasDerivAt_cot_half (sin_half_pos hθ).ne').hasDerivWithinAt) injOn_cot_half,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2
      (ENNReal.ofReal_pos.2 (by positivity)).ne')]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have h := sin_half_pos hθ
  have hc := cos_half_pos hθ
  have key : |(-(1 / (2 * Real.sin (θ / 2) ^ 2)))| *
      (Real.cos (θ / 2) / Real.sin (θ / 2)) *
      (1 / (Real.pi * (1 + (Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 2) ^ 2)) =
      (4 * Real.pi)⁻¹ * Real.sin θ := by
    rw [abs_neg, abs_of_pos (by positivity), one_add_cot_sq h, sin_eq_two_mul_half θ]
    field_simp
    ring
  simp only [invStereo_polar φ hθ]
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), mul_comm (g _), ← mul_assoc
    (ENNReal.ofReal (4 * Real.pi)⁻¹), ← ENNReal.ofReal_mul (by positivity), ← key,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (abs_nonneg _)]
  ring

/-- The normalized area of the sphere in the stereographic coordinate. -/
theorem map_invStereo_planarArea : planarArea.map invStereo = sphereArea := by
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  have hm : Measurable fun z : ℂ ↦ ENNReal.ofReal (1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)) := by
    fun_prop
  have hgi : Measurable fun z ↦ g (invStereo z) := hg.comp continuous_invStereo.measurable
  have hF : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 *
      (ENNReal.ofReal (1 / (Real.pi * (1 + p.1 ^ 2) ^ 2)) *
        g (invStereo (Complex.polarCoord.symm p))) :=
    measurable_fst.ennreal_ofReal.mul ((Measurable.ennreal_ofReal (by fun_prop)).mul
      (hgi.comp (Complex.measurableEquivRealProd.symm.measurable.comp
        continuous_polarCoord_symm.measurable)))
  rw [lintegral_map hg continuous_invStereo.measurable, planarArea,
    lintegral_withDensity_eq_lintegral_mul _ hm hgi, ← Complex.lintegral_comp_polarCoord_symm,
    lintegral_sphereArea hg, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2
      (ENNReal.ofReal_pos.2 (by positivity)).ne')]
  simp only [Pi.mul_apply, smul_eq_mul, Complex.norm_polarCoord_symm, sq_abs]
  rw [polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod_symm _ hF.aemeasurable]
  exact lintegral_congr fun φ ↦ lintegral_radial φ

/-- Archimedes' theorem for the Bochner integral. -/
private theorem integral_sphereArea_height {G : ℝ → ℝ} (hG : Continuous G)
    (h0 : ∀ h ∈ Icc (-1) 1, 0 ≤ G h) :
    ∫ P, G ((P : EuclideanSpace ℝ (Fin 3)) 2) ∂sphereArea = 2⁻¹ * ∫ h in (-1 : ℝ)..1, G h := by
  have hae : ∀ᵐ h ∂volume.restrict (Ioo (-1 : ℝ) 1), 0 ≤ G h :=
    (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun h hh ↦ h0 h (Ioo_subset_Icc_self hh))
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    integral_eq_lintegral_of_nonneg_ae hae hG.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun P ↦ h0 _ (height_mem_Icc P))
      (by exact (hG.comp (by fun_prop)).aestronglyMeasurable),
    lintegral_sphereArea_height (G := fun h ↦ ENNReal.ofReal (G h))
      hG.measurable.ennreal_ofReal, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

/-- The beta integral with natural exponents, in real form. -/
private theorem integral_pow_mul_one_sub_pow (j m : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ j * (1 - t) ^ m =
      (j.factorial * m.factorial : ℝ) / (j + m + 1).factorial := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  push_cast
  exact Complex.integral_pow_mul_one_sub_pow j m

/-- The moments of the area: `∫ |z|^{2j} (1 + |z|²)^{-d} = j! (d - j)! / (d + 1)!`. -/
theorem integral_planarArea_pow {d j : ℕ} (hj : j ≤ d) :
    ∫ z, ‖z‖ ^ (2 * j) / (1 + ‖z‖ ^ 2) ^ d ∂planarArea =
      (j.factorial * (d - j).factorial : ℝ) / (d + 1).factorial := by
  set G : ℝ → ℝ := fun h ↦ ((h + 1) / 2) ^ j * (1 - (h + 1) / 2) ^ (d - j) with hGdef
  have hG : Continuous G := by fun_prop
  have h0 : ∀ h ∈ Icc (-1 : ℝ) 1, 0 ≤ G h := fun h hh ↦
    mul_nonneg (pow_nonneg (by linarith [hh.1]) _) (pow_nonneg (by linarith [hh.2]) _)
  have hz : ∀ z : ℂ, ‖z‖ ^ (2 * j) / (1 + ‖z‖ ^ 2) ^ d =
      G ((invStereo z : EuclideanSpace ℝ (Fin 3)) 2) := by
    intro z
    have : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    have h2 : ((invStereo z : EuclideanSpace ℝ (Fin 3)) 2 + 1) / 2 =
        ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) := by
      change ((‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) + 1) / 2 = _
      field_simp
      ring
    have h3 : 1 - ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) = 1 / (1 + ‖z‖ ^ 2) := by
      field_simp
      ring
    simp only [hGdef, h2, h3]
    rw [div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add,
      Nat.add_sub_cancel' hj, pow_mul]
  simp only [hz]
  rw [← integral_map (φ := invStereo) (f := fun P : S2 ↦ G ((P : EuclideanSpace ℝ (Fin 3)) 2))
    continuous_invStereo.aemeasurable (by exact (hG.comp (by fun_prop)).aestronglyMeasurable),
    map_invStereo_planarArea, integral_sphereArea_height hG h0]
  have h4 : ∫ h in (-1 : ℝ)..1, G h = 2 * ∫ t in (0 : ℝ)..1, t ^ j * (1 - t) ^ (d - j) := by
    have := intervalIntegral.smul_integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
      (fun t ↦ t ^ j * (1 - t) ^ (d - j)) (2⁻¹) (2⁻¹)
    rw [show (2⁻¹ : ℝ) * -1 + 2⁻¹ = 0 by norm_num, show (2⁻¹ : ℝ) * 1 + 2⁻¹ = 1 by norm_num,
      smul_eq_mul] at this
    rw [← this, mul_inv_cancel_left₀ two_ne_zero]
    refine intervalIntegral.integral_congr fun h _ ↦ ?_
    simp only [hGdef]
    ring_nf
  rw [h4, integral_pow_mul_one_sub_pow, Nat.add_sub_cancel' hj]
  ring

/-- Orthogonality of the monomials. -/
theorem integral_planarArea_mul_conj {d i j : ℕ} (hij : i ≠ j) :
    ∫ z, z ^ i * starRingEnd ℂ z ^ j / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ d ∂planarArea = 0 := by
  set α : ℝ := Real.pi / ((i : ℝ) - j) with hα
  set a : Circle := Circle.exp α
  have hinv : MeasurePreserving (rotation a) planarArea planarArea := by
    have h := (rotation a).measurePreserving
    refine ⟨h.measurable, ?_⟩
    have hm : Measurable fun z : ℂ ↦ ENNReal.ofReal (1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)) := by
      fun_prop
    refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
    rw [lintegral_map hg h.measurable, planarArea,
      lintegral_withDensity_eq_lintegral_mul _ hm
        (show Measurable fun z ↦ g (rotation a z) from hg.comp h.measurable),
      lintegral_withDensity_eq_lintegral_mul _ hm hg, ← h.lintegral_comp (hm.mul hg)]
    exact lintegral_congr fun z ↦ by simp
  set f : ℂ → ℂ := fun z ↦ z ^ i * starRingEnd ℂ z ^ j / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ d with hf
  have hrot : ∀ z, f (rotation a z) = -f z := by
    intro z
    have ha : (a : ℂ) ^ i * conj (a : ℂ) ^ j = -1 := by
      have h0 : ((i : ℂ) - j) ≠ 0 := sub_ne_zero.2 (mod_cast hij)
      rw [Circle.coe_exp, ← Complex.exp_conj, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
        ← Complex.exp_add, ← Complex.exp_pi_mul_I]
      congr 1
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I, hα]
      push_cast
      field_simp
      ring
    simp only [hf, rotation_apply, Complex.norm_mul, Circle.norm_coe, one_mul, mul_pow, map_mul]
    linear_combination (z ^ i * conj z ^ j / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ d) * ha
  have h := hinv.integral_comp (rotation a).toHomeomorph.measurableEmbedding f
  simp only [hrot, integral_neg] at h
  exact CharZero.neg_eq_self_iff.1 h

/-- The distance to a point `Q` has the distribution `sphereArea {P | dist P Q ≤ r} = r² / 4`. -/
theorem sphereArea_real_closedBall (Q : S2) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 2) :
    sphereArea.real (closedBall Q r) = r ^ 2 / 4 := by
  let S : S2 := ⟨!₂[0, 0, -1], by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩
  set U := (ℝ ∙ ((S : EuclideanSpace ℝ (Fin 3)) - Q))ᗮ.reflection
  have hUS : U S = Q := Submodule.reflection_sub (by simp)
  have hfS : rotate U S = Q := Subtype.ext hUS
  have hpre : rotate U ⁻¹' closedBall Q r = closedBall S r := by
    rw [← hfS, (isometry_rotate U).preimage_closedBall]
  have hball : closedBall S r =
      (fun P : S2 ↦ (P : EuclideanSpace ℝ (Fin 3)) 2) ⁻¹' Iic (r ^ 2 / 2 - 1) := by
    ext P
    have hd : dist P S ^ 2 = 2 + 2 * (P : EuclideanSpace ℝ (Fin 3)) 2 := by
      rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
      simp only [S, Real.dist_eq, sq_abs, Matrix.cons_val]
      linear_combination sum_sq_coord P
    rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg h0, hd, mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
  have hmeas : sphereArea (closedBall Q r) = ENNReal.ofReal (r ^ 2 / 4) := by
    have hm : Measurable fun P : S2 ↦ (P : EuclideanSpace ℝ (Fin 3)) 2 := by fun_prop
    conv_lhs => rw [← map_rotate_sphereArea U]
    rw [Measure.map_apply (isometry_rotate U).continuous.measurable measurableSet_closedBall, hpre,
      hball, ← lintegral_indicator_one (hm measurableSet_Iic)]
    have h2 : ∀ P : S2, ((fun P : S2 ↦ (P : EuclideanSpace ℝ (Fin 3)) 2) ⁻¹'
        Iic (r ^ 2 / 2 - 1)).indicator (1 : S2 → ℝ≥0∞) P =
        (Iic (r ^ 2 / 2 - 1)).indicator 1 ((P : EuclideanSpace ℝ (Fin 3)) 2) := fun _ ↦ rfl
    have hc : r ^ 2 / 2 - 1 ≤ 1 := by nlinarith
    simp only [h2]
    rw [lintegral_sphereArea_height (measurable_one.indicator measurableSet_Iic),
      lintegral_indicator_one measurableSet_Iic, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      Measure.restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic, min_eq_right hc,
      Real.volume_Ioc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [measureReal_def, hmeas, ENNReal.toReal_ofReal (by positivity)]

end BetaEnsembles
