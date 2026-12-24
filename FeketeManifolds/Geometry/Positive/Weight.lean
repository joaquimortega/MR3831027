/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Positive.Cutoff
public import FeketeManifolds.Geometry.Positive.Patch
public import FeketeManifolds.Fock.Basic

/-!
# Tools for the decay of the kernel

A smooth embedding `Φ` of `X` in a Euclidean space, the derivatives of `√(1 + k |Φ - Φ(y)|²)`,
the twisted metric and the mean value property for radial weights.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ}

/-- An injective continuous map of a compact metric space that does not contract near the
diagonal does not contract anywhere. -/
private theorem exists_mul_dist_le {Y F : Type*} [MetricSpace Y] [CompactSpace Y]
    [NormedAddCommGroup F] {Φ : Y → F} (hΦ : Continuous Φ) (hinj : ∀ x y, Φ x = Φ y → x = y)
    {δ c₀ : ℝ} (hδ : 0 < δ) (hc₀ : 0 < c₀)
    (hnear : ∀ x y, dist x y < δ → c₀ * dist x y ≤ ‖Φ x - Φ y‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, c * dist x y ≤ ‖Φ x - Φ y‖ := by
  set K : Set (Y × Y) := {p | δ ≤ dist p.1 p.2}
  have hK : IsCompact K := (isClosed_le continuous_const continuous_dist).isCompact
  obtain ⟨m, hm, hmle⟩ : ∃ m : ℝ, 0 < m ∧ ∀ p ∈ K, m ≤ ‖Φ p.1 - Φ p.2‖ := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp ↦ (he.subset hp : p ∈ (∅ : Set _)).elim⟩
    have hc : Continuous fun p : Y × Y ↦ ‖Φ p.1 - Φ p.2‖ :=
      ((hΦ.comp continuous_fst).sub (hΦ.comp continuous_snd)).norm
    obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
    refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ ?_), fun q hq ↦ isMinOn_iff.1 hmin q hq⟩
    have h1 : δ ≤ dist p.1 p.2 := hp
    rw [hinj _ _ h, dist_self] at h1
    exact absurd h1 (not_le.2 hδ)
  set d := diam (univ : Set Y)
  refine ⟨min c₀ (m / (d + 1)), lt_min hc₀ (by positivity), fun x y ↦ ?_⟩
  rcases lt_or_ge (dist x y) δ with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg).trans (hnear x y h)
  have hxy : dist x y ≤ d + 1 :=
    (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)).trans
      (le_add_of_nonneg_right zero_le_one)
  refine (mul_le_mul (min_le_right _ _) hxy dist_nonneg (by positivity)).trans ?_
  rw [div_mul_cancel₀ _ (by positivity)]
  exact hmle (x, y) h

/-! ## The mean value property for a radial weight -/

/-- **The mean value property**: the integral of a holomorphic function against a radial weight
with compact support in its domain is the value at the centre times the integral of the weight. -/
theorem integral_radial_mul_holomorphic {F : Cn n → ℂ} {r R : ℝ} {β : Cn n → ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 r)) (hRr : R < r) (hβ : Continuous β)
    (hrad : ∀ w w' : Cn n, ‖w‖ = ‖w'‖ → β w = β w') (h0 : ∀ w : Cn n, R < ‖w‖ → β w = 0) :
    ∫ w, (β w : ℂ) * F w = (∫ w, (β w : ℂ)) * F 0 := by
  -- the integrand is continuous with compact support, also after a rotation
  have hsupp : ∀ w : Cn n, w ∉ closedBall (0 : Cn n) R → β w = 0 := fun w hw ↦
    h0 w (not_le.1 fun h ↦ hw (mem_closedBall_zero_iff.2 h))
  have hsub : closedBall (0 : Cn n) R ⊆ ball 0 r := closedBall_subset_ball hRr
  have hrot : ∀ θ : ℝ, ∀ w ∈ closedBall (0 : Cn n) R,
      circleMap 0 1 θ • w ∈ closedBall (0 : Cn n) R := by
    intro θ w hw
    rwa [mem_closedBall_zero_iff, norm_smul, norm_circleMap_zero, abs_one, one_mul,
      ← mem_closedBall_zero_iff]
  set G : ℝ → Cn n → ℂ := fun θ w ↦ (β w : ℂ) * F (circleMap 0 1 θ • w)
  have hGc : ContinuousOn (Function.uncurry G) (univ ×ˢ closedBall (0 : Cn n) R) := by
    refine ((Complex.continuous_ofReal.comp (hβ.comp continuous_snd)).continuousOn).mul ?_
    refine hF.continuousOn.comp (((continuous_circleMap 0 1).comp continuous_fst).smul
      continuous_snd).continuousOn fun p hp ↦ hsub (hrot p.1 p.2 hp.2)
  have hGeq : ∀ θ, ∫ w, G θ w = ∫ w, (β w : ℂ) * F w := by
    intro θ
    have hu : ‖circleMap 0 1 θ‖ = 1 := by rw [norm_circleMap_zero, abs_one]
    have h : ∫ w : Cn n, (β (circleMap 0 1 θ • w) : ℂ) * F (circleMap 0 1 θ • w) =
        ∫ w, (β w : ℂ) * F w :=
      (rotation hu).measurePreserving.integral_comp (rotation hu).toHomeomorph.measurableEmbedding
        fun w ↦ (β w : ℂ) * F w
    rw [← h]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [G]
    rw [hrad (circleMap 0 1 θ • w) w (by rw [norm_smul, norm_circleMap_zero, abs_one, one_mul])]
  have hGint : ∀ θ w, w ∉ closedBall (0 : Cn n) R → G θ w = 0 := fun θ w hw ↦ by
    simp [G, hsupp w hw]
  have hmean : ∀ w ∈ closedBall (0 : Cn n) R,
      ∫ θ in (0 : ℝ)..2 * Real.pi, G θ w = (2 * Real.pi) • ((β w : ℂ) * F 0) := by
    intro w hw
    set f : ℂ → ℂ := fun l ↦ F (l • w)
    have hfd : DifferentiableOn ℂ f (closedBall 0 1) := by
      refine hF.comp (by fun_prop) fun l hl ↦ hsub ?_
      rw [mem_closedBall_zero_iff] at hw hl ⊢
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans hw
    have h : Real.circleAverage f 0 1 = f 0 := by
      refine DiffContOnCl.circleAverage ?_
      rw [abs_one]
      exact hfd.diffContOnCl_ball subset_rfl
    have h2 : ∫ θ in (0 : ℝ)..2 * Real.pi, f (circleMap 0 1 θ) = (2 * Real.pi) • f 0 := by
      rw [← h, Real.circleAverage_def, smul_inv_smul₀ (by positivity)]
    simp only [G]
    rw [intervalIntegral.integral_const_mul]
    simp only [f, zero_smul] at h2
    rw [h2, mul_smul_comm]
  have hswap : ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ w, G θ w =
      ∫ w, ∫ θ in (0 : ℝ)..2 * Real.pi, G θ w := by
    refine intervalIntegral_integral_swap ?_
    have hc : IntegrableOn (Function.uncurry G)
        (uIcc 0 (2 * Real.pi) ×ˢ closedBall (0 : Cn n) R) (volume.prod volume) :=
      (hGc.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_uIcc.prod (isCompact_closedBall _ _))
    have h2 : IntegrableOn (Function.uncurry G) (uIoc 0 (2 * Real.pi) ×ˢ univ)
        (volume.prod volume) := by
      refine (hc.mono_set (prod_mono uIoc_subset_uIcc subset_rfl)).of_forall_sdiff_eq_zero
        (measurableSet_uIoc.prod MeasurableSet.univ) fun p hp ↦ ?_
      exact hGint p.1 p.2 fun h ↦ hp.2 ⟨hp.1.1, h⟩
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h2
  have hL : ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ w, G θ w =
      (2 * Real.pi) • ∫ w, (β w : ℂ) * F w := by
    simp only [hGeq, intervalIntegral.integral_const, sub_zero]
  have hR : ∫ w, ∫ θ in (0 : ℝ)..2 * Real.pi, G θ w =
      (2 * Real.pi) • ((∫ w, (β w : ℂ)) * F 0) := by
    rw [← integral_mul_const, ← integral_smul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ closedBall (0 : Cn n) R
    · exact hmean w hw
    · simp [G, hsupp w hw]
  rw [hL, hR] at hswap
  exact smul_right_injective ℂ (show (2 * Real.pi) ≠ 0 by positivity) hswap

/-! ## Derivatives of `√(1 + k |U|²)` -/

/-- The second derivative of `k |U|²`, on the diagonal. -/
private theorem fderiv_inner_apply_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : Cn n → E} {z : Cn n} {k : ℝ}
    (hUd : HasFDerivAt U (fderiv ℝ U z) z) (hU1 : DifferentiableAt ℝ (fderiv ℝ U) z)
    (hDD : HasFDerivAt (fun w ↦ (2 * k) • (innerSL ℝ (U w)).comp (fderiv ℝ U w))
      (fderiv ℝ (fun w ↦ (2 * k) • (innerSL ℝ (U w)).comp (fderiv ℝ U w)) z) z) (v : Cn n) :
    fderiv ℝ (fun w ↦ (2 * k) • (innerSL ℝ (U w)).comp (fderiv ℝ U w)) z v v =
      2 * k * (‖fderiv ℝ U z v‖ ^ 2 + inner ℝ (U z) (fderiv ℝ (fderiv ℝ U) z v v)) := by
  set D : Cn n → Cn n →L[ℝ] ℝ := fun w ↦
    (2 * k) • (innerSL ℝ (U w)).comp (fderiv ℝ U w)
  have h1' : HasFDerivAt (fun w ↦ D w v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ D z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hDD
  have h2' : HasFDerivAt (fun w ↦ fderiv ℝ U w v)
      ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ (fderiv ℝ U) z)) z :=
    (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp z hU1.hasFDerivAt
  have h3 : HasFDerivAt (fun w ↦ D w v) _ z := (hUd.inner ℝ h2').const_mul (2 * k)
  have h4 := congrArg (fun T : Cn n →L[ℝ] ℝ ↦ T v) (h1'.unique h3)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, real_inner_self_eq_norm_sq] at h4
  rw [h4]
  ring

/-- The second derivative of `√g`, from the first derivative of `√g` near the point. -/
private theorem fderiv_two_sqrt_apply {g : Cn n → ℝ} {D : Cn n → Cn n →L[ℝ] ℝ} {z : Cn n}
    (hgz : HasFDerivAt g (D z) z) (hg : 0 < g z) (hDD : HasFDerivAt D (fderiv ℝ D z) z)
    (hfD : fderiv ℝ (fun w ↦ √(g w)) =ᶠ[𝓝 z] fun w ↦ (2 * √(g w))⁻¹ • D w) (v : Cn n) :
    fderiv ℝ (fderiv ℝ fun w ↦ √(g w)) z v v =
      (2 * √(g z))⁻¹ * fderiv ℝ D z v v + -(4 * √(g z) ^ 3)⁻¹ * D z v * D z v := by
  have hcd : HasFDerivAt (fun w ↦ (2 * √(g w))⁻¹) (-(4 * √(g z) ^ 3)⁻¹ • D z) z := by
    have h := ((hgz.sqrt hg.ne').const_mul 2)
    have h' := (hasDerivAt_inv (show 2 * √(g z) ≠ 0 by positivity)).comp_hasFDerivAt z h
    refine h'.congr_fderiv ?_
    ext u
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [hfD.fderiv_eq, (hcd.fun_smul hDD).fderiv]
  simp

/-- The bound of the first term of the second derivative of `√(1 + k |U|²)`. -/
private theorem abs_mul_norm_sq_add_inner_div_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k L L₂ R s t : ℝ} {a b c : E} (hk : 0 ≤ k) (hs : 1 ≤ s)
    (hR : ‖b‖ ≤ R) (ha : ‖a‖ ≤ L * t) (hc : ‖c‖ ≤ L₂ * t * t) :
    |k * (‖a‖ ^ 2 + inner ℝ b c) / s| ≤ k * (L ^ 2 + R * L₂) * t ^ 2 := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  rw [abs_div, abs_of_nonneg (zero_le_one.trans hs), abs_mul, abs_of_nonneg hk]
  refine (div_le_self (by positivity) hs).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hk
  rw [abs_of_nonneg (sq_nonneg _), add_mul]
  refine add_le_add ((pow_le_pow_left₀ (norm_nonneg _) ha 2).trans_eq (by ring)) ?_
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul hR hc (norm_nonneg _) hR0).trans_eq ?_)
  ring

/-- The Levi form and the derivative of `√(1 + k |U|²)`, from bounds of `U` and its
derivatives. -/
theorem abs_hess_sqrt_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Cn n → E} {z : Cn n} {k L L₂ R : ℝ} (hk : 0 ≤ k) (hU : ContDiffAt ℝ 2 U z)
    (h1 : ‖fderiv ℝ U z‖ ≤ L) (h2 : ‖fderiv ℝ (fderiv ℝ U) z‖ ≤ L₂) (hR : ‖U z‖ ≤ R) :
    ‖fderiv ℝ (fun w ↦ √(1 + k * ‖U w‖ ^ 2)) z‖ ≤ √k * L ∧
      ∀ v, |fderiv ℝ (fderiv ℝ fun w ↦ √(1 + k * ‖U w‖ ^ 2)) z v v| ≤
        k * (2 * L ^ 2 + R * L₂) * ‖v‖ ^ 2 := by
  have hL : 0 ≤ L := (norm_nonneg _).trans h1
  set g : Cn n → ℝ := fun w ↦ 1 + k * ‖U w‖ ^ 2
  have hg1 : ∀ w, 1 ≤ g w := fun w ↦ le_add_of_nonneg_right (mul_nonneg hk (sq_nonneg _))
  have hg0 : ∀ w, g w ≠ 0 := fun w ↦ (zero_lt_one.trans_le (hg1 w)).ne'
  set D : Cn n → Cn n →L[ℝ] ℝ := fun w ↦
    (2 * k) • (innerSL ℝ (U w)).comp (fderiv ℝ U w)
  have hDg : ∀ᶠ w in 𝓝 z, HasFDerivAt g (D w) w := by
    filter_upwards [hU.eventually (by simp)] with w hw
    have h := ((hw.differentiableAt two_ne_zero).hasFDerivAt.norm_sq.const_mul k).const_add 1
    refine h.congr_fderiv ?_
    ext v
    simp [D]
    ring
  have hU1 : DifferentiableAt ℝ (fderiv ℝ U) z :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hUd : HasFDerivAt U (fderiv ℝ U z) z := (hU.differentiableAt two_ne_zero).hasFDerivAt
  have hDD : HasFDerivAt D (fderiv ℝ D z) z := by
    refine DifferentiableAt.hasFDerivAt ?_
    have h : DifferentiableAt ℝ (fun w ↦ (innerSL ℝ (U w)).comp (fderiv ℝ U w)) z :=
      ((innerSL ℝ).differentiableAt.comp z hUd.differentiableAt).clm_comp hU1
    exact h.fun_const_smul (2 * k)
  have hDDv : ∀ v, fderiv ℝ D z v v =
      2 * k * (‖fderiv ℝ U z v‖ ^ 2 + inner ℝ (U z) (fderiv ℝ (fderiv ℝ U) z v v)) :=
    fun v ↦ fderiv_inner_apply_apply hUd hU1 hDD v
  set f : Cn n → ℝ := fun w ↦ √(g w)
  set c : Cn n → ℝ := fun w ↦ (2 * √(g w))⁻¹
  have hfD : fderiv ℝ f =ᶠ[𝓝 z] fun w ↦ c w • D w := by
    filter_upwards [hDg] with w hw
    have h := hw.sqrt (hg0 w)
    rw [h.fderiv, one_div]
  have hfz : 1 ≤ √(g z) := Real.one_le_sqrt.2 (hg1 z)
  have hsk : √k * ‖U z‖ ≤ √(g z) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hk]
    exact le_add_of_nonneg_left zero_le_one
  have hDv : ∀ v, |D z v| ≤ 2 * k * (‖U z‖ * (L * ‖v‖)) := by
    intro v
    simp only [D, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, abs_mul, abs_two, abs_of_nonneg hk]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (by positivity)
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have hDf : ∀ v, |c z * D z v| ≤ √k * L * ‖v‖ := by
    intro v
    have hc0 : 0 ≤ c z := by positivity
    rw [abs_mul, abs_of_nonneg hc0]
    refine (mul_le_mul_of_nonneg_left (hDv v) hc0).trans ?_
    have h3 : c z * (2 * k * (‖U z‖ * (L * ‖v‖))) =
        √k * L * ‖v‖ * ((√k * ‖U z‖) / √(g z)) := by
      simp only [c]
      field_simp
      rw [Real.sq_sqrt hk]
      ring
    rw [h3]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 hsk)
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [hfD.eq_of_nhds]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    exact hDf v
  have h2D : fderiv ℝ (fderiv ℝ f) z v v =
      c z * fderiv ℝ D z v v + -(4 * √(g z) ^ 3)⁻¹ * D z v * D z v :=
    fderiv_two_sqrt_apply hDg.self_of_nhds (zero_lt_one.trans_le (hg1 z)) hDD hfD v
  have hA : |c z * fderiv ℝ D z v v| ≤ k * (L ^ 2 + R * L₂) * ‖v‖ ^ 2 := by
    have h3 : c z * fderiv ℝ D z v v = k * (‖fderiv ℝ U z v‖ ^ 2 +
        inner ℝ (U z) (fderiv ℝ (fderiv ℝ U) z v v)) / √(g z) := by
      rw [hDDv]
      simp only [c]
      field_simp
    rw [h3]
    exact abs_mul_norm_sq_add_inner_div_le hk hfz hR
      ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))
      ((ContinuousLinearMap.le_opNorm₂ _ v v).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (norm_nonneg _)))
  have hB : |-(4 * √(g z) ^ 3)⁻¹ * D z v * D z v| ≤ k * L ^ 2 * ‖v‖ ^ 2 := by
    have h3 : |-(4 * √(g z) ^ 3)⁻¹ * D z v * D z v| = (c z * D z v) ^ 2 / √(g z) := by
      have h4 : -(4 * √(g z) ^ 3)⁻¹ * D z v * D z v = -((c z * D z v) ^ 2 / √(g z)) := by
        simp only [c]
        field_simp
        ring
      rw [h4, abs_neg, abs_of_nonneg (by positivity)]
    rw [h3]
    refine (div_le_self (sq_nonneg _) hfz).trans ?_
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hDf v) 2).trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hk]
  rw [h2D]
  refine (abs_add_le _ _).trans ((add_le_add hA hB).trans_eq ?_)
  ring

/-! ## The twisted metric -/

variable {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X]

/-- The line bundle `E` with the metric `φ + t`, for a smooth function `t`. -/
def HermitianLineBundle.twist (E : HermitianLineBundle n X) (t : X → ℝ)
    (ht : ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ) ∞ t) : HermitianLineBundle n X where
  ι := E.ι
  U := E.U
  g := E.g
  φ i x := E.φ i x + t x
  isOpen_U := E.isOpen_U
  exists_mem_U := E.exists_mem_U
  mdifferentiableOn_g := E.mdifferentiableOn_g
  g_self := E.g_self
  g_mul := E.g_mul
  contMDiffOn_φ i := (E.contMDiffOn_φ i).add ht.contMDiffOn
  φ_sub i j x hx := by
    rw [add_sub_add_right_eq_sub]
    exact E.φ_sub i j x hx

/-- The values for the twisted metric. -/
theorem HermitianLineBundle.val_twist (E : HermitianLineBundle n X) (t : X → ℝ)
    (ht : ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ) ∞ t) (s : E.ι → X → ℂ) (x : X) :
    (E.twist t ht).val s x = E.val s x * Real.exp (-t x / 2) := by
  change s (E.idx x) x * Real.exp (-(E.φ (E.idx x) x + t x) / 2) =
    s (E.idx x) x * Real.exp (-E.φ (E.idx x) x / 2) * Real.exp (-t x / 2)
  rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  ring_nf

/-! ## A smooth embedding in a Euclidean space -/

variable [MeasurableSpace X] {V : Measure X} [CompactSpace X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]

omit [CompactSpace X] in
/-- A smooth function of the chart with support in the ball of radius `3ρ`, extended by zero. -/
private theorem contMDiff_extend (𝒜 : GoodAtlas n X V) (j : Fin 𝒜.N) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Cn n → E} (hF : ContDiff ℝ ∞ F)
    (h0 : ∀ u, u ∉ closedBall (𝒜.c j) (3 * 𝒜.ρ) → F u = 0) [DecidablePred (· ∈ (𝒜.e j).source)] :
    ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ, E) ∞
      fun y ↦ if y ∈ (𝒜.e j).source then F (𝒜.e j y) else 0 := by
  intro y
  have h3 : closedBall (𝒜.c j) (3 * 𝒜.ρ) ⊆ (𝒜.e j).target :=
    (closedBall_subset_closedBall (by linarith [𝒜.ρ_pos])).trans (𝒜.closedBall_subset j)
  set C := (𝒜.e j).symm '' closedBall (𝒜.c j) (3 * 𝒜.ρ)
  have hC : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn
    ((𝒜.e j).continuousOn_symm.mono h3)
  by_cases hy : y ∈ (𝒜.e j).source
  · have heq : (fun y ↦ if y ∈ (𝒜.e j).source then F (𝒜.e j y) else 0) =ᶠ[𝓝 y]
        fun y ↦ F (𝒜.e j y) := by
      filter_upwards [(𝒜.e j).open_source.mem_nhds hy] with w hw
      rw [ite_eq_left hw]
    have he : ContMDiffAt 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) ∞ (𝒜.e j) y :=
      (contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, Cn n)) (n := ∞)
        (IsManifold.subset_maximalAtlas (𝒜.mem_atlas j))).contMDiffAt
        ((𝒜.e j).open_source.mem_nhds hy)
    exact (hF.contDiffAt.comp_contMDiffAt he).congr_of_eventuallyEq heq
  · have hyC : y ∉ C := by
      rintro ⟨u, hu, rfl⟩
      exact hy ((𝒜.e j).map_target (h3 hu))
    have heq : (fun y ↦ if y ∈ (𝒜.e j).source then F (𝒜.e j y) else 0) =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hyC] with w hw
      split_ifs with h
      · exact h0 _ fun c ↦ hw ⟨_, c, (𝒜.e j).left_inv h⟩
      · rfl
    exact contMDiffAt_const.congr_of_eventuallyEq heq

/-- **A smooth embedding** of `X` in a Euclidean space, with `c d(x, y) ≤ |Φ x - Φ y|`. -/
theorem exists_embedding (𝒜 : GoodAtlas n X V) :
    ∃ Φ : X → PiLp 2 fun _ : Fin 𝒜.N ↦ WithLp 2 (ℝ × Cn n),
      ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ, PiLp 2 fun _ : Fin 𝒜.N ↦ WithLp 2 (ℝ × Cn n)) ∞ Φ ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x y, c * dist x y ≤ ‖Φ x - Φ y‖ := by
  classical
  have hρ := 𝒜.ρ_pos
  have hA : 0 < 𝒜.A := zero_lt_one.trans_le 𝒜.one_le_A
  set β : (j : Fin 𝒜.N) → ContDiffBump (𝒜.c j) := fun j ↦
    ⟨2 * 𝒜.ρ, 3 * 𝒜.ρ, by positivity, by linarith⟩
  set χ : Fin 𝒜.N → X → ℝ := fun j y ↦
    if y ∈ (𝒜.e j).source then β j (𝒜.e j y) else 0
  set ζ : Fin 𝒜.N → X → Cn n := fun j y ↦
    if y ∈ (𝒜.e j).source then β j (𝒜.e j y) • 𝒜.e j y else 0
  have h0 : ∀ j u, u ∉ closedBall (𝒜.c j) (3 * 𝒜.ρ) → β j u = 0 := fun j u hu ↦
    (β j).zero_of_le_dist (le_of_lt (not_le.1 fun h ↦ hu (mem_closedBall.2 h)))
  have hχs : ∀ j, ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ) ∞ (χ j) := fun j ↦
    contMDiff_extend 𝒜 j (β j).contDiff (h0 j)
  have hζs : ∀ j, ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) ∞ (ζ j) := fun j ↦
    contMDiff_extend 𝒜 j (F := fun u ↦ β j u • u) ((β j).contDiff.smul contDiff_id)
      fun u hu ↦ by simp [h0 j u hu]
  set Φ : X → PiLp 2 fun _ : Fin 𝒜.N ↦ WithLp 2 (ℝ × Cn n) := fun y ↦
    WithLp.toLp 2 fun j ↦ WithLp.toLp 2 (χ j y, ζ j y)
  have hΦs : ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ, PiLp 2 fun _ : Fin 𝒜.N ↦ WithLp 2 (ℝ × Cn n)) ∞ Φ := by
    have h1 : ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ, Fin 𝒜.N → WithLp 2 (ℝ × Cn n)) ∞
        fun y j ↦ WithLp.toLp 2 (χ j y, ζ j y) := by
      refine contMDiff_pi_module_iff.2 fun j ↦ ?_
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Cn n)).symm.contDiff.comp_contMDiff
        ((hχs j).prodMk_space (hζs j))
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 𝒜.N ↦ WithLp 2 (ℝ × Cn n)).symm.contDiff
      |>.comp_contMDiff h1
  have hcomp : ∀ x y j, |χ j x - χ j y| ≤ ‖Φ x - Φ y‖ ∧ ‖ζ j x - ζ j y‖ ≤ ‖Φ x - Φ y‖ := by
    intro x y j
    have h1 := PiLp.norm_apply_le (Φ x - Φ y) j
    have h2 : (Φ x - Φ y) j = WithLp.toLp 2 (χ j x - χ j y, ζ j x - ζ j y) := rfl
    rw [h2] at h1
    refine ⟨?_, ?_⟩
    · rw [← Real.norm_eq_abs]
      exact (WithLp.norm_fst_le _ (WithLp.toLp 2 (χ j x - χ j y, ζ j x - ζ j y))).trans h1
    · exact (WithLp.norm_snd_le _ (WithLp.toLp 2 (χ j x - χ j y, ζ j x - ζ j y))).trans h1
  -- the points of the chart where the cut-off is one
  have hone : ∀ j y, y ∈ (𝒜.e j).source → 𝒜.e j y ∈ closedBall (𝒜.c j) (2 * 𝒜.ρ) →
      χ j y = 1 ∧ ζ j y = 𝒜.e j y := by
    intro j y hy h
    have h1 : β j (𝒜.e j y) = 1 := (β j).one_of_mem_closedBall h
    simp only [χ, ζ, ite_eq_left hy, h1, one_smul, and_self]
  have hcov : ∀ x, ∃ j, x ∈ (𝒜.e j).source ∧ 𝒜.e j x ∈ ball (𝒜.c j) 𝒜.ρ := 𝒜.cover
  have h2ρ : ∀ j x, 𝒜.e j x ∈ ball (𝒜.c j) 𝒜.ρ → 𝒜.e j x ∈ closedBall (𝒜.c j) (2 * 𝒜.ρ) :=
    fun j x h ↦ closedBall_subset_closedBall (by linarith) (ball_subset_closedBall h)
  have hnear : ∀ x y, dist x y < 𝒜.ρ / 𝒜.A → 𝒜.A⁻¹ * dist x y ≤ ‖Φ x - Φ y‖ := by
    intro x y hxy
    obtain ⟨j, hx, hxb⟩ := hcov x
    have hxa : (𝒜.e j).symm (𝒜.e j x) = x := (𝒜.e j).left_inv hx
    have h3 : 𝒜.e j x ∈ closedBall (𝒜.c j) (3 * 𝒜.ρ) :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hxb)
    obtain ⟨z, hz, hzy⟩ := 𝒜.surj j _ h3 y (by rwa [hxa])
    have hz4 := ball_subset_closedBall hz
    have hzt := 𝒜.closedBall_subset j hz4
    have hyS : y ∈ (𝒜.e j).source := hzy ▸ (𝒜.e j).map_target hzt
    have hey : 𝒜.e j y = z := by rw [← hzy, (𝒜.e j).right_inv hzt]
    have hzx : dist z (𝒜.e j x) ≤ 𝒜.A * dist x y := by
      have := 𝒜.le_dist j z hz4 (𝒜.e j x)
        (closedBall_subset_closedBall (by linarith) h3)
      rwa [hzy, hxa, dist_comm y] at this
    have hz2 : 𝒜.e j y ∈ closedBall (𝒜.c j) (2 * 𝒜.ρ) := by
      rw [hey, mem_closedBall]
      have h4 : 𝒜.A * dist x y < 𝒜.ρ := by
        rw [lt_div_iff₀ hA] at hxy
        rwa [mul_comm]
      have h5 := dist_triangle z (𝒜.e j x) (𝒜.c j)
      have h6 := mem_ball.1 hxb
      linarith
    have h7 := (hcomp x y j).2
    rw [(hone j x hx (h2ρ j x hxb)).2, (hone j y hyS hz2).2] at h7
    rw [inv_mul_le_iff₀ hA]
    have h8 := 𝒜.dist_le j (𝒜.e j x) (closedBall_subset_closedBall (by linarith) h3) z hz4
    rw [hxa, hzy] at h8
    exact h8.trans (mul_le_mul_of_nonneg_left (dist_eq_norm (𝒜.e j x) z ▸ hey ▸ h7) hA.le)
  have hinj : ∀ x y, Φ x = Φ y → x = y := by
    intro x y h
    obtain ⟨j, hx, hxb⟩ := hcov x
    have h1 := hcomp x y j
    rw [h, sub_self, norm_zero] at h1
    have h1x := hone j x hx (h2ρ j x hxb)
    have hχy : χ j y = 1 := by
      have := abs_nonpos_iff.1 h1.1
      rw [h1x.1] at this
      linarith
    have hy : y ∈ (𝒜.e j).source := by
      by_contra hy
      simp only [χ, ite_eq_right hy] at hχy
      exact zero_ne_one hχy
    have hβy : β j (𝒜.e j y) = 1 := by simpa only [χ, ite_eq_left hy] using hχy
    have hζy : ζ j y = 𝒜.e j y := by simp only [ζ, ite_eq_left hy, hβy, one_smul]
    have h2 : 𝒜.e j x = 𝒜.e j y := by
      have := norm_le_zero_iff.1 h1.2
      rwa [h1x.2, hζy, sub_eq_zero] at this
    exact (𝒜.e j).injOn hx hy h2
  obtain ⟨c, hc, hle⟩ := exists_mul_dist_le hΦs.continuous hinj (div_pos hρ hA) (inv_pos.2 hA)
    hnear
  exact ⟨Φ, hΦs, c, hc, hle⟩

end FM
