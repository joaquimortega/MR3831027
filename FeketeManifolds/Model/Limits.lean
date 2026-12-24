/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Kernel
public import FeketeManifolds.Fock.Basic
public import FeketeManifolds.Model.Defs

/-!
# The local model at a fixed scale, and weak limits of arrays (Theorem 6)

The centres `x i` of the normal coordinates may change with the index: this is needed in Section 9.
The index `i` runs along a filter, so that subsequences and ultrafilters are included.

## Implementation notes

* Theorem 6 follows the paper. In the sampling part the points of `Λ_k` that are far from the centre
  are controlled by the mass of the approximating section outside a ball (the second estimate of
  `IsApprox`). NOTEBOOK: the paper's proof needs this control of the "mass outside".
* The interpolation part of Theorem 6 does not need that the array is separated, only that the
  limit set is.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology Pointwise

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {S : SectionSystem X} {n : ℕ}
  {β : X → ℝ}
  {P : Set X}

namespace LocalModel

section Basics

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {S : SectionSystem X} {V : Measure X}
  {n : ℕ} {P : Set X} (𝓜 : LocalModel S V n P)

/-- The dilation by `1 / √k` maps the ball of radius `r₀ √k` into the ball of radius `r₀`. -/
private theorem mapsTo_inv_sqrt_smul {k : ℕ} (hk : 1 ≤ k) :
    MapsTo (fun w : Cn n ↦ (√k)⁻¹ • w) (ball 0 (𝓜.r₀ * √k)) (ball 0 𝓜.r₀) :=
  fun _ hw ↦ 𝓜.inv_sqrt_smul_mem hk (mem_ball_zero_iff.1 hw)

/-- The scaled chart is injective. -/
theorem injOn_T {x : X} (hx : x ∈ P) (k : ℕ) : InjOn (𝓜.T x k) (ball 0 (𝓜.r₀ * √k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  intro w hw w' hw' h
  have h0 : (√k : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (by exact_mod_cast hk)).ne'
  exact smul_right_injective (Cn n) h0 (𝓜.injOn_T₀ hx (𝓜.mapsTo_inv_sqrt_smul hk hw)
    (𝓜.mapsTo_inv_sqrt_smul hk hw') h)

/-- The scaled chart is continuous. -/
theorem continuousOn_T {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (𝓜.T x k) (ball 0 (𝓜.r₀ * √k)) :=
  (𝓜.continuousOn_T₀ hx).comp (continuous_const_smul ((√k : ℝ)⁻¹)).continuousOn
    (𝓜.mapsTo_inv_sqrt_smul hk)

/-- The dilation by `1 / √k` divides distances by `√k`. -/
private theorem dist_inv_sqrt_smul (k : ℕ) (w w' : Cn n) :
    dist ((√k)⁻¹ • w) ((√k)⁻¹ • w') = dist w w' / √k := by
  rw [dist_smul₀, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_eq_div]

/-- The scaled chart is Lipschitz with constant `C / √k`. -/
theorem dist_T_le {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k) {w w' : Cn n}
    (hw : ‖w‖ < 𝓜.r₀ * √k) (hw' : ‖w'‖ < 𝓜.r₀ * √k) :
    dist (𝓜.T x k w) (𝓜.T x k w') ≤ 𝓜.C * dist w w' / √k := by
  have := 𝓜.dist_le x hx _ (𝓜.inv_sqrt_smul_mem hk hw) _ (𝓜.inv_sqrt_smul_mem hk hw')
  rwa [dist_inv_sqrt_smul, ← mul_div_assoc] at this

/-- The inverse of the scaled chart is Lipschitz with constant `C √k`. -/
theorem le_dist_T {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k) {w w' : Cn n}
    (hw : ‖w‖ < 𝓜.r₀ * √k) (hw' : ‖w'‖ < 𝓜.r₀ * √k) :
    dist w w' ≤ 𝓜.C * √k * dist (𝓜.T x k w) (𝓜.T x k w') := by
  have h : (0 : ℝ) < √k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have := 𝓜.le_dist x hx _ (𝓜.inv_sqrt_smul_mem hk hw) _ (𝓜.inv_sqrt_smul_mem hk hw')
  rw [dist_inv_sqrt_smul, div_le_iff₀ h] at this
  exact this.trans_eq (by rw [mul_right_comm]; rfl)

/-- The pull back of a finite set is finite. -/
theorem finite_pull {x : X} (hx : x ∈ P) (k : ℕ) (Λ : Finset X) : (𝓜.pull x k Λ).Finite := by
  refine Set.Finite.of_finite_image (f := 𝓜.T x k) (Λ.finite_toSet.subset ?_)
    ((𝓜.injOn_T hx k).mono fun w hw ↦ hw.1)
  rintro _ ⟨w, hw, rfl⟩
  exact hw.2

/-- The frame does not vanish. -/
theorem fr_ne_zero {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k) {w : Cn n}
    (hw : ‖w‖ < 𝓜.r₀ * √k) : 𝓜.fr x k w ≠ 0 := by
  obtain ⟨ε, h, -⟩ := 𝓜.norm_fr x hx _ (𝓜.inv_sqrt_smul_mem hk hw)
  refine pow_ne_zero _ (norm_ne_zero_iff.1 ?_)
  rw [h]
  exact (Real.exp_pos _).ne'

/-- Change of variables in the chart. -/
private theorem setIntegral_image_T₀ [BorelSpace X] {x : X} (hx : x ∈ P) {A : Set (Cn n)}
    (hA : A ⊆ ball 0 𝓜.r₀) (hAm : MeasurableSet A) (g : X → ℝ) :
    ∫ y in 𝓜.T₀ x '' A, g y ∂V = ∫ z in A, g (𝓜.T₀ x z) * 𝓜.J₀ x z := by
  set e : A → X := fun a ↦ 𝓜.T₀ x a with he
  have himage : ∀ B : Set A, e '' B = 𝓜.T₀ x '' (Subtype.val '' B) := fun B ↦ by
    rw [image_image]
  have hsub : ∀ B : Set A, Subtype.val '' B ⊆ A := fun B ↦ by
    rintro _ ⟨a, -, rfl⟩
    exact a.property
  have hemb : MeasurableEmbedding e := by
    refine ⟨fun a b h ↦ Subtype.ext
      (𝓜.injOn_T₀ hx (hA a.property) (hA b.property) h), ?_, fun {B} hB ↦ ?_⟩
    · exact (continuousOn_iff_continuous_domRestrict.1
        ((𝓜.continuousOn_T₀ hx).mono hA)).measurable
    · rw [himage]
      exact (𝓜.volume_image x hx _ ((hsub B).trans hA) (hAm.subtype_image hB)).1
  set J : A → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (𝓜.J₀ x a) with hJ
  have hJm : Measurable J := (continuousOn_iff_continuous_domRestrict.1
    ((𝓜.continuousOn_J x hx).mono hA)).measurable.ennreal_ofReal
  have hmap : ((Measure.comap Subtype.val volume).withDensity J).map e
      = V.restrict (𝓜.T₀ x '' A) := by
    ext B hB
    have hpre : MeasurableSet (e ⁻¹' B) := hemb.measurable hB
    have himg : 𝓜.T₀ x '' (Subtype.val '' (e ⁻¹' B)) = B ∩ 𝓜.T₀ x '' A := by
      rw [← himage, image_preimage_eq_inter_range]
      congr 1
      rw [← image_univ, himage, image_univ, Subtype.range_coe]
    rw [hemb.map_apply, withDensity_apply _ hpre, Measure.restrict_apply hB, ← himg,
      (𝓜.volume_image x hx _ ((hsub _).trans hA) (hAm.subtype_image hpre)).2,
      ← setLIntegral_subtype hAm _ fun z ↦ ENNReal.ofReal (𝓜.J₀ x z)]
  rw [← hmap, hemb.integral_map,
    integral_withDensity_eq_integral_toReal_smul hJm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_subtype_comap hAm]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  have h0 : 0 ≤ 𝓜.J₀ x a :=
    (inv_nonneg.2 (zero_le_one.trans 𝓜.one_le_C)).trans (𝓜.J_mem x hx a (hA a.property)).1
  simp only [hJ, he, ENNReal.toReal_ofReal h0, smul_eq_mul, mul_comm]

end Basics

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The size of a section in the scaled normal coordinates. -/
theorem norm_loc (𝓜 : LocalModel S V n P) {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k) {w : Cn n}
    (hw : ‖w‖ < 𝓜.r₀ * √k) (s : X → ℂ) : ∃ ε : ℝ, |ε| ≤ 𝓜.C * ‖w‖ ^ 3 / √k ∧ |ε| ≤ ‖w‖ ^ 2 / 8 ∧
      ‖𝓜.loc x k s w‖ = Real.exp (‖w‖ ^ 2 / 2 + ε) * ‖s (𝓜.T x k w)‖ := by
  have h : (0 : ℝ) < √k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hk2 : (√k) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  obtain ⟨ε, he, h1, h2⟩ := 𝓜.norm_fr x hx _ (𝓜.inv_sqrt_smul_mem hk hw)
  have hz : ‖(√k)⁻¹ • w‖ = ‖w‖ / √k := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_eq_div]
  have hz2 : (k : ℝ) * (‖w‖ / √k) ^ 2 = ‖w‖ ^ 2 := by
    rw [div_pow, hk2, mul_div_cancel₀ _ hk0]
  rw [hz] at he h1 h2
  have habs : |(k : ℝ) * ε| = k * |ε| := by rw [abs_mul, Nat.abs_cast]
  refine ⟨k * ε, ?_, ?_, ?_⟩
  · rw [habs]
    refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans_eq ?_
    calc (k : ℝ) * (𝓜.C * (‖w‖ / √k) ^ 3)
        = 𝓜.C * ((k : ℝ) * (‖w‖ / √k) ^ 2) * (‖w‖ / √k) := by ring
      _ = 𝓜.C * ‖w‖ ^ 3 / √k := by rw [hz2]; ring
  · rw [habs]
    refine (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans_eq ?_
    rw [← mul_div_assoc, hz2]
  · rw [loc, norm_mul, fr, norm_pow, he, ← Real.exp_natCast_mul]
    congr 2
    rw [mul_add, ← mul_div_assoc, hz2]

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The size of the frame in the scaled coordinates. -/
theorem exists_norm_fr (𝓜 : LocalModel S V n P) {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k)
    {w : Cn n} (hw : ‖w‖ < 𝓜.r₀ * √k) : ∃ ε : ℝ, |ε| ≤ 𝓜.C * ‖w‖ ^ 3 / √k ∧ |ε| ≤ ‖w‖ ^ 2 / 8 ∧
      ‖𝓜.fr x k w‖ = Real.exp (‖w‖ ^ 2 / 2 + ε) := by
  obtain ⟨ε, h1, h2, h3⟩ := 𝓜.norm_loc hx hk hw fun _ ↦ 1
  exact ⟨ε, h1, h2, by simpa [loc] using h3⟩

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- Sections are holomorphic in the scaled normal coordinates. -/
theorem differentiableOn_loc (𝓜 : LocalModel S V n P) {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k)
    {s : X → ℂ} (hs : s ∈ S.H k) : DifferentiableOn ℂ (𝓜.loc x k s) (ball 0 (𝓜.r₀ * √k)) := by
  have hd : Differentiable ℂ fun w : Cn n ↦ (√k)⁻¹ • w := by
    have : (fun w : Cn n ↦ (√k)⁻¹ • w) = fun w ↦ (((√k)⁻¹ : ℝ) : ℂ) • w := by
      funext w
      rw [Complex.coe_smul]
    rw [this]
    exact ((((√k)⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Cn n)).differentiable
  exact (𝓜.holo x hx k s hs).comp hd.differentiableOn (𝓜.mapsTo_inv_sqrt_smul hk)

omit [CompactSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- Change of variables in the scaled normal coordinates. -/
theorem integral_image (𝓜 : LocalModel S V n P) {x : X} (hx : x ∈ P) {k : ℕ}
    (hk : 1 ≤ k) {R : ℝ} (hR : R ≤ 𝓜.r₀ * √k) (g : X → ℝ) :
    (k : ℝ) ^ n * ∫ y in 𝓜.T x k '' ball 0 R, g y ∂V =
      ∫ w in ball (0 : Cn n) R, g (𝓜.T x k w) * 𝓜.J₀ x ((√k)⁻¹ • w) := by
  have h : (0 : ℝ) < √k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hinv : (√k : ℝ)⁻¹ ≠ 0 := inv_ne_zero h.ne'
  have himg : 𝓜.T x k '' ball 0 R = 𝓜.T₀ x '' ((√k)⁻¹ • ball (0 : Cn n) R) := by
    rw [← image_smul, image_image]
    rfl
  have hsub : (√k)⁻¹ • ball (0 : Cn n) R ⊆ ball 0 𝓜.r₀ := by
    rw [← image_smul]
    rintro _ ⟨w, hw, rfl⟩
    exact 𝓜.inv_sqrt_smul_mem hk ((mem_ball_zero_iff.1 hw).trans_le hR)
  rw [himg, 𝓜.setIntegral_image_T₀ hx hsub (measurableSet_ball.const_smul₀ _)]
  have hcomp := Measure.setIntegral_comp_smul volume
    (fun z : Cn n ↦ g (𝓜.T₀ x z) * 𝓜.J₀ x z) (ball (0 : Cn n) R) hinv
  have hfin : finrank ℝ (Cn n) = 2 * n := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  have hfac : |((√k : ℝ)⁻¹ ^ finrank ℝ (Cn n))⁻¹| = (k : ℝ) ^ n := by
    rw [hfin, inv_pow, inv_inv, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _),
      abs_of_nonneg (by positivity)]
  rw [hfac, smul_eq_mul] at hcomp
  exact hcomp.symm

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The sets of a separated array are separated in the scaled coordinates. -/
theorem isSep_pull (𝓜 : LocalModel S V n P) {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    {Λ : Finset X} (hΛ : IsSeparatedAt δ k Λ) : IsSep (δ / 𝓜.C) (𝓜.pull x k Λ) := by
  intro a ha b hb hab
  have h : (0 : ℝ) < √k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hne : 𝓜.T x k a ≠ 𝓜.T x k b := fun e ↦ hab (𝓜.injOn_T hx k ha.1 hb.1 e)
  have h1 := (hΛ _ ha.2 _ hb.2 hne).trans
    (𝓜.dist_T_le hx hk (mem_ball_zero_iff.1 ha.1) (mem_ball_zero_iff.1 hb.1))
  rw [div_le_div_iff_of_pos_right h] at h1
  rwa [div_le_iff₀ (zero_lt_one.trans_le 𝓜.one_le_C), mul_comm]

section Estimates

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {S : SectionSystem X} {V : Measure X}
  {n : ℕ} {P : Set X} (𝓜 : LocalModel S V n P)

/-- The density of `‖h‖²` for the weight of `BF²`. -/
private noncomputable def wsq (h : Cn n → ℂ) (w : Cn n) : ℝ := ‖h w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)

/-- The weighted squared modulus is nonnegative. -/
private theorem wsq_nonneg (h : Cn n → ℂ) (w : Cn n) : 0 ≤ wsq h w := by
  unfold wsq
  positivity

/-- The weighted squared modulus of a continuous function is continuous. -/
private theorem continuousOn_wsq {h : Cn n → ℂ} {U : Set (Cn n)} (hh : ContinuousOn h U) :
    ContinuousOn (wsq h) U :=
  (hh.norm.pow 2).mul (by fun_prop : Continuous fun w : Cn n ↦ Real.exp (-‖w‖ ^ 2)).continuousOn

/-- A function continuous on a ball is integrable on every ball of smaller radius. -/
private theorem integrableOn_ball {g : Cn n → ℝ} {R R' : ℝ} (hg : ContinuousOn g (ball 0 R'))
    (h : R < R') : IntegrableOn g (ball 0 R) :=
  ((hg.mono (closedBall_subset_ball h)).integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall

/-- For an integrable weighted squared modulus the lower integral is the integral. -/
private theorem lintegral_wsq {h : Cn n → ℂ} {U : Set (Cn n)} (hi : IntegrableOn (wsq h) U) :
    ∫⁻ w in U, ENNReal.ofReal (‖h w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) =
      ENNReal.ofReal (∫ w in U, wsq h w) :=
  (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (wsq_nonneg h))).symm

/-- A finite set of points, separated, controls the values by the integral. -/
private theorem exists_sum_wsq_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : Cn n → ℂ) (F : Finset (Cn n)) (R : ℝ), IsSep δ (F : Set (Cn n)) →
      DifferentiableOn ℂ h (ball 0 R) → IntegrableOn (wsq h) (ball 0 R) →
      (∀ a ∈ F, ‖a‖ + δ / 2 ≤ R) → ∑ a ∈ F, wsq h a ≤ C * ∫ w in ball 0 R, wsq h w := by
  obtain ⟨C, hC, H⟩ := exists_fockSum_le (n := n) hδ
  refine ⟨C, hC, fun h F R hF hh hi hR ↦ ?_⟩
  have key := H h F (ball 0 R) hF isOpen_ball hh fun a ha ↦ ball_subset_ball' (by
    rw [dist_zero_right, add_comm]
    exact hR a ha)
  have hsum : fockSum (F : Set (Cn n)) h = ENNReal.ofReal (∑ a ∈ F, wsq h a) := by
    rw [fockSum, ENNReal.ofReal_sum_of_nonneg fun a _ ↦ wsq_nonneg h a]
    exact Finset.tsum_subtype' F fun a ↦ ENNReal.ofReal (‖h a‖ ^ 2 * Real.exp (-‖a‖ ^ 2))
  rw [hsum, lintegral_wsq hi, ← ENNReal.ofReal_mul hC.le] at key
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hC.le (integral_nonneg (wsq_nonneg h)))).1 key

/-- The local integrals pass to the limit under uniform convergence. -/
private theorem tendsto_setIntegral_wsq {ι : Type*} {l : Filter ι} {f : ι → Cn n → ℂ}
    {g : Cn n → ℂ} (hg : Differentiable ℂ g) {M : ℝ}
    (hf : ∀ᶠ i in l, ContinuousOn (f i) (closedBall 0 M))
    (h : TendstoUniformlyOn f g l (closedBall 0 M)) :
    Tendsto (fun i ↦ ∫ w in ball 0 M, wsq (f i) w) l (𝓝 (∫ w in ball 0 M, wsq g w)) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Cn n) M).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have hunif : TendstoUniformlyOn (fun i ↦ wsq (f i)) (wsq g) l (closedBall 0 M) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set B' := max B 0
    have hB' : 0 < 2 * B' + 1 := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h (min 1 (ε / (2 * B' + 1)))
      (lt_min one_pos (div_pos hε hB'))] with i hi w hw
    have h1 := hi w hw
    rw [dist_eq_norm] at h1
    have h2 : |‖g w‖ - ‖f i w‖| ≤ ‖g w - f i w‖ := abs_norm_sub_norm_le _ _
    have h3 : ‖g w‖ ≤ B' := (hB w hw).trans (le_max_left _ _)
    have h4 : ‖f i w‖ ≤ B' + 1 := by
      have := (abs_le.1 h2).1
      linarith [h1.le.trans (min_le_left _ _)]
    have h5 : |‖g w‖ ^ 2 - ‖f i w‖ ^ 2| < ε := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖g w‖ + ‖f i w‖)]
      calc (‖g w‖ + ‖f i w‖) * |‖g w‖ - ‖f i w‖| ≤ (2 * B' + 1) * ‖g w - f i w‖ :=
            mul_le_mul (by linarith) h2 (abs_nonneg _) hB'.le
        _ < (2 * B' + 1) * (ε / (2 * B' + 1)) :=
            mul_lt_mul_of_pos_left (h1.trans_le (min_le_right _ _)) hB'
        _ = ε := mul_div_cancel₀ _ hB'.ne'
    rw [Real.dist_eq, wsq, wsq, ← sub_mul, abs_mul, Real.abs_exp]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) ?_) h5
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _))
  have hsub : ball (0 : Cn n) M ⊆ closedBall 0 M := ball_subset_closedBall
  rw [Metric.tendsto_nhds]
  intro ε hε
  set m := volume.real (ball (0 : Cn n) M)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (ε / (m + 1)) (by positivity), hf]
    with i hi hc
  have i1 : IntegrableOn (wsq (f i)) (ball 0 M) :=
    ((continuousOn_wsq hc).integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub
  have i2 : IntegrableOn (wsq g) (ball 0 M) :=
    ((continuousOn_wsq hg.continuous.continuousOn).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set hsub
  rw [dist_eq_norm, ← integral_sub i1 i2]
  refine (norm_setIntegral_le_of_norm_le_const (C := ε / (m + 1)) measure_ball_lt_top
    fun w hw ↦ ?_).trans_lt ?_
  · rw [norm_sub_rev, ← dist_eq_norm]
    exact (hi w (hsub hw)).le
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_one m) hε

/-- A bound for the norm in `BF²` from bounds on the balls. -/
private theorem fockSq_le_of_balls {g : Cn n → ℂ} (hg : Continuous g) {b : ℝ}
    (h : ∀ M : ℕ, ∫ w in ball (0 : Cn n) M, wsq g w ≤ b) : fockSq g ≤ ENNReal.ofReal b := by
  have hU : ⋃ M : ℕ, ball (0 : Cn n) M = univ := iUnion_ball_nat _
  have hm : Monotone fun M : ℕ ↦ ball (0 : Cn n) M := fun a b hab ↦
    ball_subset_ball (by exact_mod_cast hab)
  rw [fockSq, ← setLIntegral_univ, ← hU, setLIntegral_iUnion_of_directed _ hm.directed_le]
  refine iSup_le fun M ↦ ?_
  rw [lintegral_wsq (integrableOn_ball (continuousOn_wsq hg.continuousOn) (lt_add_one _))]
  exact ENNReal.ofReal_le_ofReal (h M)

/-- The constant in the error of `norm_loc` tends to zero. -/
private theorem tendsto_exp_div_sqrt {ι : Type*} {l : Filter ι} {κ : ι → ℕ}
    (hκ : Tendsto κ l atTop) (A : ℝ) : Tendsto (fun i ↦ Real.exp (A / √(κ i))) l (𝓝 1) := by
  have h : Tendsto (fun i ↦ √(κ i : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)
  simpa using (h.const_div_atTop A).rexp

/-- Large levels: the balls of the scaled coordinates are large. -/
private theorem eventually_lt_radius {ι : Type*} {l : Filter ι} {κ : ι → ℕ}
    (hκ : Tendsto κ l atTop) (M : ℝ) : ∀ᶠ i in l, 1 ≤ κ i ∧ M < 𝓜.r₀ * √(κ i) := by
  have h : Tendsto (fun i ↦ 𝓜.r₀ * √(κ i : ℝ)) l atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)).const_mul_atTop 𝓜.r₀_pos
  exact (hκ.eventually_ge_atTop 1).and (h.eventually_gt_atTop M)

/-- If the levels tend to infinity, so do the radii `r₀ √k` of the coordinate balls. -/
private theorem tendsto_radius {ι : Type*} {l : Filter ι} {κ : ι → ℕ}
    (hκ : Tendsto κ l atTop) : Tendsto (fun i ↦ 𝓜.r₀ * √(κ i : ℝ)) l atTop :=
  (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)).const_mul_atTop 𝓜.r₀_pos

/-- On bounded sets, `wsq (loc s)` and `‖s ∘ T‖²` are comparable. -/
private theorem wsq_loc_bounds {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k) {M : ℝ} {w : Cn n}
    (hw : ‖w‖ < 𝓜.r₀ * √k) (hwM : ‖w‖ ≤ M) (s : X → ℂ) :
    wsq (𝓜.loc x k s) w ≤ Real.exp (2 * 𝓜.C * M ^ 3 / √k) * ‖s (𝓜.T x k w)‖ ^ 2 ∧
      ‖s (𝓜.T x k w)‖ ^ 2 ≤ Real.exp (2 * 𝓜.C * M ^ 3 / √k) * wsq (𝓜.loc x k s) w := by
  obtain ⟨ε, h1, -, h2⟩ := 𝓜.norm_loc hx hk hw s
  have hC : 0 ≤ 𝓜.C := zero_le_one.trans 𝓜.one_le_C
  have hε : |2 * ε| ≤ 2 * 𝓜.C * M ^ 3 / √k := by
    rw [abs_mul, abs_two, mul_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) zero_le_two
    gcongr
  have heq : wsq (𝓜.loc x k s) w = Real.exp (2 * ε) * ‖s (𝓜.T x k w)‖ ^ 2 := by
    rw [wsq, h2, mul_pow, ← Real.exp_natCast_mul, mul_right_comm, ← Real.exp_add]
    congr 2
    push_cast
    ring
  rw [heq, ← mul_assoc, ← Real.exp_add]
  constructor
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ((le_abs_self _).trans hε))
      (sq_nonneg _)
  · refine le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp ?_)
    linarith [(abs_le.1 hε).1]

omit [MeasurableSpace X] in
/-- The squared modulus of a section of level `k` is continuous. -/
private theorem continuous_norm_sq {s : X → ℂ} {k : ℕ} (hs : s ∈ S.H k) :
    Continuous fun y ↦ ‖s y‖ ^ 2 := by
  have h := Complex.continuous_re.comp ((S.isSectionSpace k).continuous_mul_conj s hs s hs)
  refine h.congr fun y ↦ ?_
  rw [Function.comp_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The squared modulus of a section in the scaled chart is continuous on the coordinate ball. -/
private theorem continuousOn_norm_sq_T {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k) {s : X → ℂ}
    (hs : s ∈ S.H k) :
    ContinuousOn (fun w ↦ ‖s (𝓜.T x k w)‖ ^ 2) (ball 0 (𝓜.r₀ * √k)) :=
  (continuous_norm_sq hs).comp_continuousOn (𝓜.continuousOn_T hx hk)

/-- The volume of the chart is comparable with the Lebesgue measure. -/
private theorem integral_T_bounds [BorelSpace X] {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k)
    {R : ℝ} (hR : R < 𝓜.r₀ * √k) {s : X → ℂ} (hs : s ∈ S.H k) :
    ∫ w in ball 0 R, ‖s (𝓜.T x k w)‖ ^ 2 ≤
        𝓜.C * ((k : ℝ) ^ n * ∫ y in 𝓜.T x k '' ball 0 R, ‖s y‖ ^ 2 ∂V) ∧
      (k : ℝ) ^ n * ∫ y in 𝓜.T x k '' ball 0 R, ‖s y‖ ^ 2 ∂V ≤
        𝓜.C * ∫ w in ball 0 R, ‖s (𝓜.T x k w)‖ ^ 2 := by
  have hC : 0 < 𝓜.C := zero_lt_one.trans_le 𝓜.one_le_C
  have hJ : ∀ w ∈ ball (0 : Cn n) R, 𝓜.C⁻¹ ≤ 𝓜.J₀ x ((√k)⁻¹ • w) ∧
      𝓜.J₀ x ((√k)⁻¹ • w) ≤ 𝓜.C := fun w hw ↦
    have h := 𝓜.J_mem x hx _ (𝓜.inv_sqrt_smul_mem hk ((mem_ball_zero_iff.1 hw).trans hR))
    ⟨h.1, h.2.1⟩
  have i1 : IntegrableOn (fun w ↦ ‖s (𝓜.T x k w)‖ ^ 2) (ball 0 R) :=
    integrableOn_ball (𝓜.continuousOn_norm_sq_T hx hk hs) hR
  have i2 : IntegrableOn (fun w ↦ ‖s (𝓜.T x k w)‖ ^ 2 * 𝓜.J₀ x ((√k)⁻¹ • w)) (ball 0 R) :=
    integrableOn_ball ((𝓜.continuousOn_norm_sq_T hx hk hs).mul ((𝓜.continuousOn_J x hx).comp
      (continuous_const_smul ((√k : ℝ)⁻¹)).continuousOn (𝓜.mapsTo_inv_sqrt_smul hk))) hR
  rw [𝓜.integral_image hx hk hR.le]
  constructor
  · rw [← integral_const_mul]
    refine setIntegral_mono_on i1 (i2.const_mul _) measurableSet_ball fun w hw ↦ ?_
    have := (inv_le_iff_one_le_mul₀' hC).1 (hJ w hw).1
    calc ‖s (𝓜.T x k w)‖ ^ 2 ≤ ‖s (𝓜.T x k w)‖ ^ 2 * (𝓜.C * 𝓜.J₀ x ((√k)⁻¹ • w)) :=
          le_mul_of_one_le_right (sq_nonneg _) this
      _ = _ := by ring
  · rw [← integral_const_mul]
    refine setIntegral_mono_on i2 (i1.const_mul _) measurableSet_ball fun w hw ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hJ w hw).2 (sq_nonneg _)

/-- The inequality `|f|² ≤ 2|g|² + 2|f - g|²` with the Gaussian weight. -/
private theorem wsq_le_add (f g : Cn n → ℂ) (w : Cn n) :
    wsq f w ≤ 2 * wsq g w + 2 * wsq (fun z ↦ f z - g z) w := by
  have h : ‖f w‖ ≤ ‖g w‖ + ‖f w - g w‖ := norm_le_insert' _ _
  have h2 : ‖f w‖ ^ 2 ≤ 2 * ‖g w‖ ^ 2 + 2 * ‖f w - g w‖ ^ 2 := by
    nlinarith [norm_nonneg (f w), sq_nonneg (‖g w‖ - ‖f w - g w‖)]
  unfold wsq
  nlinarith [mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg (-‖w‖ ^ 2))]

/-- The weighted squared modulus of a difference is symmetric. -/
private theorem wsq_sub_comm (f g : Cn n → ℂ) :
    wsq (fun z ↦ f z - g z) = wsq fun z ↦ g z - f z := by
  funext w
  simp only [wsq, norm_sub_rev]

/-- The mass of a section on a ball controls the norm of the approximated function. -/
private theorem setIntegral_wsq_le_of_approx [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V]
    {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k) {s : X → ℂ} (hs : s ∈ S.H k) {f : Cn n → ℂ}
    (hf : Continuous f) {R M e : ℝ} (hR : R < 𝓜.r₀ * √k) (hRM : R ≤ M)
    (hexp : Real.exp (2 * 𝓜.C * M ^ 3 / √k) ≤ 2)
    (he : ∫ w in ball 0 R, wsq (fun z ↦ f z - 𝓜.loc x k s z) w ≤ e) :
    ∫ w in ball 0 R, wsq f w ≤ 4 * 𝓜.C * ((k : ℝ) ^ n * ∫ y, ‖s y‖ ^ 2 ∂V) + 2 * e := by
  have hC : 0 ≤ 𝓜.C := zero_le_one.trans 𝓜.one_le_C
  have hd := (𝓜.differentiableOn_loc hx hk hs).continuousOn
  have i1 : IntegrableOn (wsq f) (ball 0 R) :=
    integrableOn_ball (continuousOn_wsq hf.continuousOn) (lt_add_one R)
  have i2 : IntegrableOn (wsq (𝓜.loc x k s)) (ball 0 R) :=
    integrableOn_ball (continuousOn_wsq hd) hR
  have i3 : IntegrableOn (wsq fun z ↦ f z - 𝓜.loc x k s z) (ball 0 R) :=
    integrableOn_ball (continuousOn_wsq (hf.continuousOn.sub hd)) hR
  have i4 : IntegrableOn (fun w ↦ ‖s (𝓜.T x k w)‖ ^ 2) (ball 0 R) :=
    integrableOn_ball (𝓜.continuousOn_norm_sq_T hx hk hs) hR
  have h1 : ∫ w in ball 0 R, wsq (𝓜.loc x k s) w ≤
      2 * (𝓜.C * ((k : ℝ) ^ n * ∫ y, ‖s y‖ ^ 2 ∂V)) := by
    refine (setIntegral_mono_on i2 (i4.const_mul 2) measurableSet_ball fun w hw ↦ ?_).trans ?_
    · have hw' := mem_ball_zero_iff.1 hw
      exact (𝓜.wsq_loc_bounds hx hk (hw'.trans hR) (hw'.le.trans hRM) s).1.trans
        (mul_le_mul_of_nonneg_right hexp (sq_nonneg _))
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((𝓜.integral_T_bounds hx hk hR hs).1.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hC)) zero_le_two
    exact setIntegral_le_integral ((continuous_norm_sq hs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (ae_of_all _ fun _ ↦ sq_nonneg _)
  have h2 := setIntegral_mono_on i1 ((i2.const_mul 2).add (i3.const_mul 2)) measurableSet_ball
    fun w _ ↦ wsq_le_add f (𝓜.loc x k s) w
  rw [integral_add' (i2.const_mul 2) (i3.const_mul 2), integral_const_mul,
    integral_const_mul] at h2
  linarith

/-- The mass of an approximating section outside a ball is small. -/
private theorem mass_compl_le [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] {x : X}
    (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k) {s : X → ℂ} (hs : s ∈ S.H k) {f g : Cn n → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hgf : ∀ w, wsq g w ≤ wsq f w) {R M e T : ℝ}
    (hRM : R ≤ M) (hM : M < 𝓜.r₀ * √k) (hexp : Real.exp (2 * 𝓜.C * M ^ 3 / √k) ≤ 2)
    (he : ∫ w in ball 0 M, wsq (fun z ↦ g z - 𝓜.loc x k s z) w ≤ e)
    (hout : (k : ℝ) ^ n * ∫ y in (𝓜.T x k '' ball 0 M)ᶜ, ‖s y‖ ^ 2 ∂V ≤ e)
    (hT : (∫ w in ball 0 M, wsq f w) - ∫ w in ball 0 R, wsq f w ≤ T) :
    (k : ℝ) ^ n * ∫ y in (𝓜.T x k '' ball 0 R)ᶜ, ‖s y‖ ^ 2 ∂V ≤ e + 4 * 𝓜.C * (T + e) := by
  have hC : 0 ≤ 𝓜.C := zero_le_one.trans 𝓜.one_le_C
  have hR : R < 𝓜.r₀ * √k := hRM.trans_lt hM
  have hsub : ball (0 : Cn n) R ⊆ ball 0 M := ball_subset_ball hRM
  have hd := (𝓜.differentiableOn_loc hx hk hs).continuousOn
  have hsi : Integrable (fun y ↦ ‖s y‖ ^ 2) V :=
    (continuous_norm_sq hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i1 : IntegrableOn (wsq f) (ball 0 M) :=
    integrableOn_ball (continuousOn_wsq hf.continuousOn) (lt_add_one M)
  have i3 : IntegrableOn (wsq fun z ↦ g z - 𝓜.loc x k s z) (ball 0 M) :=
    integrableOn_ball (continuousOn_wsq (hg.continuousOn.sub hd)) hM
  have i4 : IntegrableOn (fun w ↦ ‖s (𝓜.T x k w)‖ ^ 2) (ball 0 M) :=
    integrableOn_ball (𝓜.continuousOn_norm_sq_T hx hk hs) hM
  have i5 : IntegrableOn (fun w ↦ ‖s (𝓜.T x k w)‖ ^ 2 * 𝓜.J₀ x ((√k)⁻¹ • w)) (ball 0 M) :=
    integrableOn_ball ((𝓜.continuousOn_norm_sq_T hx hk hs).mul ((𝓜.continuousOn_J x hx).comp
      (continuous_const_smul ((√k : ℝ)⁻¹)).continuousOn (𝓜.mapsTo_inv_sqrt_smul hk))) hM
  have h1 : (k : ℝ) ^ n * ∫ y in 𝓜.T x k '' ball 0 M \ 𝓜.T x k '' ball 0 R, ‖s y‖ ^ 2 ∂V ≤
      𝓜.C * ∫ w in ball 0 M \ ball 0 R, ‖s (𝓜.T x k w)‖ ^ 2 := by
    rw [setIntegral_sdiff (𝓜.measurableSet_image_T hx hk hR.le) hsi.integrableOn
      (image_mono hsub), mul_sub, 𝓜.integral_image hx hk hM.le,
      𝓜.integral_image hx hk hR.le, ← setIntegral_sdiff measurableSet_ball i5 hsub,
      ← integral_const_mul]
    refine setIntegral_mono_on (i5.mono_set sdiff_subset) ((i4.mono_set sdiff_subset).const_mul _)
      (measurableSet_ball.diff measurableSet_ball) fun w hw ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (𝓜.J_mem x hx _ (𝓜.inv_sqrt_smul_mem hk
      ((mem_ball_zero_iff.1 hw.1).trans hM))).2.1 (sq_nonneg _)
  have h2 : ∫ w in ball 0 M \ ball 0 R, ‖s (𝓜.T x k w)‖ ^ 2 ≤ 4 * (T + e) := by
    have i6 : IntegrableOn (fun w ↦ 4 * wsq f w + 4 * wsq (fun z ↦ g z - 𝓜.loc x k s z) w)
        (ball 0 M) := (i1.const_mul 4).add (i3.const_mul 4)
    refine (setIntegral_mono_on (i4.mono_set sdiff_subset) (i6.mono_set sdiff_subset)
      (measurableSet_ball.diff measurableSet_ball) fun w hw ↦ ?_).trans ?_
    · have hw' := mem_ball_zero_iff.1 hw.1
      refine (𝓜.wsq_loc_bounds hx hk (hw'.trans hM) hw'.le s).2.trans
        ((mul_le_mul_of_nonneg_right hexp (wsq_nonneg _ _)).trans ?_)
      have := wsq_le_add (𝓜.loc x k s) g w
      rw [wsq_sub_comm] at this
      linarith [hgf w]
    have j1 : IntegrableOn (fun w ↦ 4 * wsq f w) (ball 0 M \ ball 0 R) :=
      IntegrableOn.mono_set (i1.const_mul 4) sdiff_subset
    have j3 : IntegrableOn (fun w ↦ 4 * wsq (fun z ↦ g z - 𝓜.loc x k s z) w)
        (ball 0 M \ ball 0 R) := IntegrableOn.mono_set (i3.const_mul 4) sdiff_subset
    rw [integral_add j1 j3, integral_const_mul, integral_const_mul, mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_four)
      (mul_le_mul_of_nonneg_left ?_ zero_le_four)
    · rwa [setIntegral_sdiff measurableSet_ball i1 hsub]
    · exact (setIntegral_mono_set i3 (ae_of_all _ (wsq_nonneg _))
        (ae_of_all _ sdiff_subset)).trans he
  have h3 := integral_inter_add_sdiff (𝓜.measurableSet_image_T hx hk hM.le)
    (hsi.integrableOn (s := (𝓜.T x k '' ball 0 R)ᶜ))
  have e1 : (𝓜.T x k '' ball 0 R)ᶜ ∩ 𝓜.T x k '' ball 0 M =
      𝓜.T x k '' ball 0 M \ 𝓜.T x k '' ball 0 R := by
    rw [inter_comm, sdiff_eq_compl_inter, inter_comm]
  have e2 : (𝓜.T x k '' ball 0 R)ᶜ \ 𝓜.T x k '' ball 0 M = (𝓜.T x k '' ball 0 M)ᶜ := by
    rw [Set.sdiff_eq, inter_eq_right]
    exact compl_subset_compl.2 (image_mono hsub)
  rw [e1, e2] at h3
  rw [← h3, mul_add]
  have := h1.trans (mul_le_mul_of_nonneg_left h2 hC)
  linarith

/-- The points of `Λ` that are far from the centre are controlled by the mass outside. -/
private theorem sum_norm_sq_le_outside [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] {x : X}
    (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k) {δ δ₁ Cs : ℝ} (hδ₁ : 0 < δ₁) (h1 : δ₁ ≤ 1)
    (hC1 : 𝓜.C * δ₁ ≤ 1) (h2 : δ₁ ≤ δ / 2) (hCs : 0 ≤ Cs) {s : X → ℂ} (hs : s ∈ S.H k)
    (hsub : ∀ z, ‖s z‖ ^ 2 ≤ Cs * (√k / δ₁) ^ (2 * n) * ∫ y in ball z (δ₁ / √k), ‖s y‖ ^ 2 ∂V)
    {Λ Λ' : Finset X} (hΛ : IsSeparatedAt δ k Λ) (hΛ' : Λ' ⊆ Λ) {R M : ℝ} (hR : R ≤ M)
    (hM : R + 1 < 𝓜.r₀ * √k) (hM' : (𝓜.C * M + 1) / √k < 𝓜.r₀ / 𝓜.C)
    (hfar : ∀ y ∈ Λ', ∀ σ ∈ 𝓜.pull x k Λ, ‖σ‖ ≤ R + 1 → 𝓜.T x k σ ≠ y) :
    ∑ y ∈ Λ', ‖s y‖ ^ 2 ≤
      Cs / δ₁ ^ (2 * n) * ((k : ℝ) ^ n * ∫ y in (𝓜.T x k '' ball 0 R)ᶜ, ‖s y‖ ^ 2 ∂V) := by
  have hq : (0 : ℝ) < √k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hC : 0 < 𝓜.C := zero_lt_one.trans_le 𝓜.one_le_C
  have hsi : Integrable (fun y ↦ ‖s y‖ ^ 2) V :=
    (continuous_norm_sq hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdisj : (Λ' : Set X).PairwiseDisjoint fun y ↦ ball y (δ₁ / √k) := fun a ha b hb hab ↦ by
    refine ball_disjoint_ball ?_
    refine le_trans ?_ (hΛ a (hΛ' ha) b (hΛ' hb) hab)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hq.le
  have hout : (⋃ y ∈ Λ', ball y (δ₁ / √k)) ⊆ (𝓜.T x k '' ball 0 R)ᶜ := by
    refine iUnion₂_subset fun y hy z hz ↦ ?_
    rintro ⟨w, hw, rfl⟩
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball] at hz
    have hw1 : ‖w‖ < 𝓜.r₀ * √k := by linarith
    have h0 : dist x (𝓜.T x k w) ≤ 𝓜.C * M / √k := by
      have h00 : ‖(0 : Cn n)‖ < 𝓜.r₀ * √k := by
        rw [norm_zero]
        exact mul_pos 𝓜.r₀_pos hq
      have := 𝓜.dist_T_le hx hk h00 hw1
      rw [dist_zero_left] at this
      have hT0 : 𝓜.T x k 0 = x := by rw [T, smul_zero, 𝓜.T_zero x hx]
      rw [hT0] at this
      exact this.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hw.le.trans hR) hC.le) hq.le)
    have hxy : dist x y < 𝓜.r₀ / 𝓜.C := by
      refine lt_of_le_of_lt ((dist_triangle x (𝓜.T x k w) y).trans ?_) hM'
      rw [add_div]
      exact add_le_add h0 (hz.le.trans (div_le_div_of_nonneg_right h1 hq.le))
    obtain ⟨z', hz', hzy⟩ := 𝓜.surj x hx y hxy
    set σ : Cn n := √k • z' with hσ
    have hσz : (√k)⁻¹ • σ = z' := inv_smul_smul₀ hq.ne' z'
    have hTσ : 𝓜.T x k σ = y := by rw [T, hσz, hzy]
    have hσr : ‖σ‖ < 𝓜.r₀ * √k := by
      rw [hσ, norm_smul, Real.norm_of_nonneg hq.le, mul_comm]
      exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.1 hz') hq
    have hdist : dist σ w < 1 := by
      have := 𝓜.le_dist_T hx hk hσr hw1
      rw [hTσ, dist_comm y] at this
      refine this.trans_lt ?_
      calc 𝓜.C * √k * dist (𝓜.T x k w) y < 𝓜.C * √k * (δ₁ / √k) :=
            mul_lt_mul_of_pos_left hz (mul_pos hC hq)
        _ = 𝓜.C * δ₁ := by rw [mul_assoc, mul_div_cancel₀ _ hq.ne']
        _ ≤ 1 := hC1
    have hσn : ‖σ‖ ≤ R + 1 := by
      have := norm_le_norm_add_norm_sub' σ w
      rw [← dist_eq_norm] at this
      linarith
    exact hfar y hy σ ⟨mem_ball_zero_iff.2 hσr, hTσ ▸ hΛ' hy⟩ hσn hTσ
  have hpow : (√k / δ₁) ^ (2 * n) = (k : ℝ) ^ n / δ₁ ^ (2 * n) := by
    rw [div_pow, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  refine (Finset.sum_le_sum fun y _ ↦ hsub y).trans ?_
  rw [← Finset.mul_sum, ← integral_biUnion_finset Λ' (fun _ _ ↦ measurableSet_ball) hdisj
    (fun _ _ ↦ hsi.integrableOn), hpow]
  refine (mul_le_mul_of_nonneg_left (setIntegral_mono_set hsi.integrableOn
    (ae_of_all _ fun _ ↦ sq_nonneg _) (ae_of_all _ hout)) (by positivity)).trans_eq ?_
  ring

/-- The points of `Λ` near the centre are controlled by the values of the approximated function. -/
private theorem sum_near_le {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k) {s : X → ℂ}
    (hs : s ∈ S.H k) {f : Cn n → ℂ} (hf : Differentiable ℂ f) {δ C₁ R M e : ℝ} (hδ : 0 < δ)
    (hC₁ : 0 ≤ C₁)
    (H : ∀ (h : Cn n → ℂ) (F : Finset (Cn n)) (R : ℝ), IsSep δ (F : Set (Cn n)) →
      DifferentiableOn ℂ h (ball 0 R) → IntegrableOn (wsq h) (ball 0 R) →
      (∀ a ∈ F, ‖a‖ + δ / 2 ≤ R) → ∑ a ∈ F, wsq h a ≤ C₁ * ∫ w in ball 0 R, wsq h w)
    {F : Finset (Cn n)} (hF : IsSep δ (F : Set (Cn n))) (hFR : ∀ a ∈ F, ‖a‖ + δ / 2 ≤ R)
    (hRM : R ≤ M) (hR : R < 𝓜.r₀ * √k) (hexp : Real.exp (2 * 𝓜.C * M ^ 3 / √k) ≤ 2)
    (he : ∫ w in ball 0 R, wsq (fun z ↦ f z - 𝓜.loc x k s z) w ≤ e) :
    ∑ a ∈ F, ‖s (𝓜.T x k a)‖ ^ 2 ≤ 4 * (∑ a ∈ F, wsq f a + C₁ * e) := by
  have hd := 𝓜.differentiableOn_loc hx hk hs
  have hsub : DifferentiableOn ℂ (fun z ↦ 𝓜.loc x k s z - f z) (ball 0 R) :=
    (hd.mono (ball_subset_ball hR.le)).sub hf.differentiableOn
  have hi : IntegrableOn (wsq fun z ↦ 𝓜.loc x k s z - f z) (ball 0 R) :=
    integrableOn_ball (continuousOn_wsq (hd.continuousOn.sub hf.continuous.continuousOn)) hR
  have h1 := H _ F R hF hsub hi hFR
  rw [wsq_sub_comm] at he
  have h2 : ∀ a ∈ F, ‖s (𝓜.T x k a)‖ ^ 2 ≤
      4 * wsq f a + 4 * wsq (fun z ↦ 𝓜.loc x k s z - f z) a := fun a ha ↦ by
    have ha' : ‖a‖ < R := by linarith [hFR a ha]
    refine (𝓜.wsq_loc_bounds hx hk (ha'.trans hR) (ha'.le.trans hRM) s).2.trans
      ((mul_le_mul_of_nonneg_right hexp (wsq_nonneg _ _)).trans ?_)
    linarith [wsq_le_add (𝓜.loc x k s) f a]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (h1.trans (mul_le_mul_of_nonneg_left he hC₁))) zero_le_four

/-- A bound of the norm of `BF²` on a ball gives a pointwise bound. -/
private theorem norm_le_of_setIntegral_wsq {C₁ : ℝ} (hC₁ : 0 < C₁)
    (H : ∀ (f : Cn n → ℂ) (a : Cn n), DifferentiableOn ℂ f (ball a 1) →
      ENNReal.ofReal (‖f a‖ ^ 2 * Real.exp (-‖a‖ ^ 2)) ≤ ENNReal.ofReal C₁ *
        ∫⁻ z in ball a 1, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)))
    {f : Cn n → ℂ} {M b : ℝ} (hf : DifferentiableOn ℂ f (ball 0 (M + 1)))
    (hi : IntegrableOn (wsq f) (ball 0 (M + 1))) (hb : ∫ w in ball 0 (M + 1), wsq f w ≤ b)
    {z : Cn n} (hz : ‖z‖ ≤ M) : ‖f z‖ ≤ √(C₁ * b * Real.exp (M ^ 2)) := by
  have hsub : ball z 1 ⊆ ball 0 (M + 1) := ball_subset_ball' (by
    rw [dist_zero_right]
    linarith)
  have h1 := H f z (hf.mono hsub)
  rw [lintegral_wsq (hi.mono_set hsub), ← ENNReal.ofReal_mul hC₁.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₁.le (integral_nonneg (wsq_nonneg _)))] at h1
  have h2 : wsq f z ≤ C₁ * b :=
    h1.trans (mul_le_mul_of_nonneg_left ((setIntegral_mono_set hi
      (ae_of_all _ (wsq_nonneg _)) (ae_of_all _ hsub)).trans hb) hC₁.le)
  have h3 : 0 ≤ C₁ * b := (wsq_nonneg f z).trans h2
  refine Real.le_sqrt_of_sq_le ?_
  rw [wsq, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (pow_le_pow_left₀ (norm_nonneg _) hz 2)) h3)

/-- At points converging to `σ` and lying in the coordinate balls, the size of the frames of the
levels `κ i → ∞` tends to `e^{|σ|² / 2}`. -/
theorem tendsto_norm_fr_of_mem (𝓜 : LocalModel S V n P) {ι : Type*} {l : Filter ι} {κ : ι → ℕ}
    {x : ι → X} (hκ : Tendsto κ l atTop) (hx : ∀ i, x i ∈ P) {a : ι → Cn n} {σ : Cn n}
    (ha : Tendsto a l (𝓝 σ)) (hmem : ∀ᶠ i in l, ‖a i‖ < 𝓜.r₀ * √(κ i)) :
    Tendsto (fun i ↦ ‖𝓜.fr (x i) (κ i) (a i)‖) l (𝓝 (Real.exp (‖σ‖ ^ 2 / 2))) := by
  have herr : Tendsto (fun i ↦ 𝓜.C * ‖a i‖ ^ 3 / √(κ i)) l (𝓝 0) :=
    (ha.norm.pow 3 |>.const_mul 𝓜.C).div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ))
  have H : ∀ i, ∃ ε : ℝ, 1 ≤ κ i → ‖a i‖ < 𝓜.r₀ * √(κ i) →
      |ε| ≤ 𝓜.C * ‖a i‖ ^ 3 / √(κ i) ∧
        ‖𝓜.fr (x i) (κ i) (a i)‖ = Real.exp (‖a i‖ ^ 2 / 2 + ε) := fun i ↦ by
    by_cases h : 1 ≤ κ i ∧ ‖a i‖ < 𝓜.r₀ * √(κ i)
    · obtain ⟨ε, h1, -, h2⟩ := 𝓜.exists_norm_fr (hx i) h.1 h.2
      exact ⟨ε, fun _ _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose ε hε using H
  have hev : ∀ᶠ i in l, |ε i| ≤ 𝓜.C * ‖a i‖ ^ 3 / √(κ i) ∧
      ‖𝓜.fr (x i) (κ i) (a i)‖ = Real.exp (‖a i‖ ^ 2 / 2 + ε i) := by
    filter_upwards [hκ.eventually_ge_atTop 1, hmem] with i h1 h2
    exact hε i h1 h2
  have h0 : Tendsto ε l (𝓝 0) := squeeze_zero_norm' (hev.mono fun i h ↦ h.1) herr
  have := (((ha.norm.pow 2).div_const 2).add h0).rexp
  rw [add_zero] at this
  exact this.congr' (hev.mono fun i h ↦ h.2.symm)

end Estimates

variable {ι : Type*} {l : Filter ι} [l.NeBot] {κ : ι → ℕ} {x : ι → X} {Λ : ι → Finset X}
  {Γ : Set (Cn n)}

/-- If all finite sets of values can be interpolated with a uniform bound of the norm, then all
the values can. -/
private theorem exists_differentiable_of_finset {Γ : Set (Cn n)} {v : Cn n → ℂ} {b : ℝ}
    (h : ∀ F : Finset Γ, ∃ g : Cn n → ℂ, Differentiable ℂ g ∧ (∀ σ ∈ F, g σ = v σ) ∧
      fockSq g ≤ ENNReal.ofReal (max b 0)) :
    ∃ g : Cn n → ℂ, Differentiable ℂ g ∧ (∀ σ ∈ Γ, g σ = v σ) ∧
      fockSq g ≤ ENNReal.ofReal (max b 0) := by
  classical
  choose g hg hgv hgn using h
  set u : Ultrafilter (Finset Γ × ℕ) := Ultrafilter.of atTop
  have hu : (u : Filter (Finset Γ × ℕ)) ≤ atTop := Ultrafilter.of_le _
  set f : Finset Γ × ℕ → Cn n → ℂ := fun p ↦ g p.1
  have hint : ∀ p (M : ℝ), IntegrableOn (wsq (f p)) (ball 0 M) := fun p M ↦
    integrableOn_ball (continuousOn_wsq ((hg p.1).continuous.continuousOn (s := ball 0 (M + 1))))
      (lt_add_one M)
  have hball : ∀ p (M : ℝ), ∫ w in ball 0 M, wsq (f p) w ≤ max b 0 := fun p M ↦ by
    have h1 := (setLIntegral_le_lintegral (ball (0 : Cn n) M) fun z ↦
      ENNReal.ofReal (‖f p z‖ ^ 2 * Real.exp (-‖z‖ ^ 2))).trans (hgn p.1)
    rw [lintegral_wsq (hint p M)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).1 h1
  have hbound : ∀ M : ℝ, ∃ K : ℝ, ∀ᶠ p in (u : Filter (Finset Γ × ℕ)), ∀ z, ‖z‖ ≤ M →
      ‖f p z‖ ≤ K := fun M ↦ by
    obtain ⟨C₁, hC₁, H1⟩ := exists_norm_sq_le_setLIntegral (n := n) one_pos
    exact ⟨_, Eventually.of_forall fun p _ hz ↦ norm_le_of_setIntegral_wsq hC₁ H1
      (hg p.1).differentiableOn (hint p (M + 1)) (hball p _) hz⟩
  have hR : Tendsto (fun p : Finset Γ × ℕ ↦ (p.2 : ℝ)) u atTop := by
    refine (tendsto_natCast_atTop_atTop.comp ?_).mono_left hu
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  obtain ⟨g₀, hg₀, hlim⟩ := exists_tendsto_of_locally_bounded u hR
    (Eventually.of_forall fun p ↦ (hg p.1).differentiableOn) hbound
  refine ⟨g₀, hg₀, fun σ hσ ↦ ?_, fockSq_le_of_balls hg₀.continuous fun M ↦ ?_⟩
  · have h1 := (hlim ‖σ‖).tendsto_at (mem_closedBall_zero_iff.2 le_rfl)
    refine tendsto_nhds_unique_of_eventuallyEq h1 tendsto_const_nhds ?_
    have : ∀ᶠ p : Finset Γ × ℕ in atTop, ({⟨σ, hσ⟩} : Finset Γ) ≤ p.1 := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_fst.eventually (eventually_ge_atTop _)
    filter_upwards [hu this] with p hp
    exact hgv p.1 _ (hp (Finset.mem_singleton_self _))
  · exact le_of_tendsto' (tendsto_setIntegral_wsq hg₀
      (Eventually.of_forall fun p ↦ (hg p.1).continuous.continuousOn) (hlim M))
      fun p ↦ hball p M

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- Bounded sections, at levels that tend to infinity, have limits in the scaled coordinates. -/
theorem exists_tendsto_loc {l : Ultrafilter ι} (𝓜 : LocalModel S V n P) (hκ : Tendsto κ l atTop)
    (hx : ∀ i, x i ∈ P) {s : ι → X → ℂ} (hs : ∀ i, s i ∈ S.H (κ i)) (h1 : ∀ i y, ‖s i y‖ ≤ 1) :
    ∃ f : Cn n → ℂ, Differentiable ℂ f ∧ (∀ w, ‖f w‖ ≤ Real.exp (‖w‖ ^ 2 / 2)) ∧
      ∀ M : ℝ, TendstoUniformlyOn (fun i ↦ 𝓜.loc (x i) (κ i) (s i)) f l (closedBall 0 M) := by
  have hb : ∀ M : ℝ, ∃ C : ℝ, ∀ᶠ i in (l : Filter ι), ∀ z, ‖z‖ ≤ M →
      ‖𝓜.loc (x i) (κ i) (s i) z‖ ≤ C := fun M ↦ by
    refine ⟨Real.exp (M ^ 2 / 2 + M ^ 2 / 8), ?_⟩
    filter_upwards [𝓜.eventually_lt_radius hκ M] with i hi z hz
    obtain ⟨ε, -, h2, h3⟩ := 𝓜.norm_loc (hx i) hi.1 (hz.trans_lt hi.2) (s i)
    rw [h3]
    refine (mul_le_of_le_one_right (Real.exp_nonneg _) (h1 i _)).trans (Real.exp_le_exp.2 ?_)
    have := (le_abs_self ε).trans h2
    gcongr ?_ / 2 + ?_
    · gcongr
    · refine this.trans ?_
      gcongr
  have hd : ∀ᶠ i in (l : Filter ι), DifferentiableOn ℂ (𝓜.loc (x i) (κ i) (s i))
      (ball 0 (𝓜.r₀ * √(κ i))) := by
    filter_upwards [hκ.eventually_ge_atTop 1] with i hi
    exact 𝓜.differentiableOn_loc (hx i) hi (hs i)
  obtain ⟨f, hf, hlim⟩ := exists_tendsto_of_locally_bounded l (𝓜.tendsto_radius hκ) hd hb
  refine ⟨f, hf, fun w ↦ ?_, hlim⟩
  have h2 : Tendsto (fun i ↦ ‖𝓜.loc (x i) (κ i) (s i) w‖) l (𝓝 ‖f w‖) :=
    ((hlim ‖w‖).tendsto_at (mem_closedBall_zero_iff.2 le_rfl)).norm
  have h3 := (tendsto_exp_div_sqrt hκ (𝓜.C * ‖w‖ ^ 3)).const_mul (Real.exp (‖w‖ ^ 2 / 2))
  rw [mul_one] at h3
  refine le_of_tendsto_of_tendsto h2 h3 ?_
  filter_upwards [𝓜.eventually_lt_radius hκ ‖w‖] with i hi
  obtain ⟨ε, h4, -, h5⟩ := 𝓜.norm_loc (hx i) hi.1 hi.2 (s i)
  rw [h5, ← Real.exp_add]
  refine (mul_le_of_le_one_right (Real.exp_nonneg _) (h1 i _)).trans (Real.exp_le_exp.2 ?_)
  gcongr
  exact (le_abs_self ε).trans h4

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- Points of a weak limit are limits of points. -/
private theorem exists_tendsto_of_mem {ι : Type*} {l : Filter ι} {δ : ℝ} (hδ : 0 < δ)
    {Γi : ι → Set (Cn n)} {Γ : Set (Cn n)} (h0 : IsSep δ Γ) (h : TendstoWeakly Γi l Γ)
    (hfin : ∀ i, (Γi i).Finite) {σ : Cn n} (hσ : σ ∈ Γ) :
    ∃ a : ι → Cn n, Tendsto a l (𝓝 σ) ∧ ∀ᶠ i in l, a i ∈ Γi i := by
  have H : ∀ i, ∃ a, (Γi i).Nonempty → a ∈ Γi i ∧ ∀ b ∈ Γi i, dist a σ ≤ dist b σ := fun i ↦ by
    rcases (Γi i).eq_empty_or_nonempty with hi | hi
    · exact ⟨σ, fun h ↦ absurd hi h.ne_empty⟩
    · obtain ⟨a, ha, hmin⟩ := (Γi i).exists_min_image (dist · σ) (hfin i) hi
      exact ⟨a, fun _ ↦ ⟨ha, hmin⟩⟩
  choose a ha using H
  refine ⟨a, Metric.tendsto_nhds.2 fun ε hε ↦ ?_, ?_⟩
  · filter_upwards [h.eventually_exists hδ h0 hσ hε] with i hi
    obtain ⟨b, hb, hd⟩ := hi
    exact ((ha i ⟨b, hb⟩).2 b hb).trans_lt hd
  · filter_upwards [h.eventually_exists hδ h0 hσ one_pos] with i hi
    obtain ⟨b, hb, -⟩ := hi
    exact (ha i ⟨b, hb⟩).1

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- Interpolation at one level: the section of level `k` with the given values at the points of
the scaled coordinates, if these points are distinct points of the pull back of `Λ`. -/
private theorem exists_section_values (𝓜 : LocalModel S V n P) {x : X} (hx : x ∈ P) {k : ℕ}
    {Λ : Finset X} {C : ℝ} (hΛ : IsInterpolationFor V (S.H k) ((k : ℝ) ^ n) Λ C)
    (F : Finset (Cn n)) (a : Cn n → Cn n) (v : Cn n → ℂ) :
    ∃ s ∈ S.H k, 1 ≤ k → (∀ σ ∈ F, a σ ∈ 𝓜.pull x k Λ) →
      (∀ σ ∈ F, ∀ τ ∈ F, a σ = a τ → σ = τ) →
        (∀ σ ∈ F, 𝓜.loc x k s (a σ) = v σ) ∧
          (k : ℝ) ^ n * ∫ y, ‖s y‖ ^ 2 ∂V ≤ C * ∑ σ ∈ F, ‖v σ‖ ^ 2 / ‖𝓜.fr x k (a σ)‖ ^ 2 := by
  classical
  set T : Cn n → X := fun σ ↦ 𝓜.T x k (a σ)
  set W : X → ℂ := fun y ↦
    if h : ∃ σ ∈ F, T σ = y then v h.choose / 𝓜.fr x k (a h.choose) else 0 with hW
  obtain ⟨s, hs, hsW, hsn⟩ := hΛ W
  refine ⟨s, hs, fun hk hm hi ↦ ?_⟩
  have hTinj : Set.InjOn T F := fun σ hσ τ hτ e ↦
    hi σ hσ τ hτ (𝓜.injOn_T hx k (hm σ hσ).1 (hm τ hτ).1 e)
  have hWT : ∀ σ ∈ F, W (T σ) = v σ / 𝓜.fr x k (a σ) := fun σ hσ ↦ by
    have hex : ∃ τ ∈ F, T τ = T σ := ⟨σ, hσ, rfl⟩
    have : hex.choose = σ := hTinj hex.choose_spec.1 hσ hex.choose_spec.2
    simp only [hW, dite_eq_left hex, this]
  have hsub : F.image T ⊆ Λ := Finset.image_subset_iff.2 fun σ hσ ↦ (hm σ hσ).2
  have hsum : ∑ y ∈ Λ, ‖W y‖ ^ 2 = ∑ σ ∈ F, ‖v σ‖ ^ 2 / ‖𝓜.fr x k (a σ)‖ ^ 2 := by
    rw [← Finset.sum_subset hsub fun y _ hy ↦ ?_, Finset.sum_image hTinj]
    · exact Finset.sum_congr rfl fun σ hσ ↦ by rw [hWT σ hσ, norm_div, div_pow]
    · have : ¬∃ σ ∈ F, T σ = y := by simpa only [Finset.mem_image] using hy
      simp [hW, dite_eq_right this]
  refine ⟨fun σ hσ ↦ ?_, ?_⟩
  · have h0 := 𝓜.fr_ne_zero hx hk (mem_ball_zero_iff.1 (hm σ hσ).1)
    change 𝓜.fr x k (a σ) * s (T σ) = v σ
    rw [hsW _ (hm σ hσ).2, hWT σ hσ, mul_div_cancel₀ _ h0]
  · have hk0 : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast hk) _
    refine (mul_le_mul_of_nonneg_left hsn hk0.le).trans_eq ?_
    rw [hsum, ← mul_assoc, mul_div_cancel₀ _ hk0.ne']

omit [V.IsOpenPosMeasure] in
/-- Interpolation of finitely many values, with the bound of the norm. -/
private theorem exists_interpolant_finset (𝓜 : LocalModel S V n P) {l : Ultrafilter ι}
    (hκ : Tendsto κ l atTop) (hx : ∀ i, x i ∈ P) {δ C : ℝ} (hδ : 0 < δ)
    (hΛ : ∀ i, IsInterpolationFor V (S.H (κ i)) ((κ i : ℝ) ^ n) (Λ i) C)
    (hΓ : IsSep δ Γ) (h : TendstoWeakly (fun i ↦ 𝓜.pull (x i) (κ i) (Λ i)) l Γ)
    (F : Finset (Cn n)) (hF : ↑F ⊆ Γ) (v : Cn n → ℂ) :
    ∃ g : Cn n → ℂ, Differentiable ℂ g ∧ (∀ σ ∈ F, g σ = v σ) ∧
      fockSq g ≤ ENNReal.ofReal (𝓜.C * C * ∑ σ ∈ F, ‖v σ‖ ^ 2 * Real.exp (-‖σ‖ ^ 2)) := by
  classical
  have H : ∀ σ : Cn n, ∃ a : ι → Cn n, σ ∈ F → Tendsto a l (𝓝 σ) ∧
      ∀ᶠ i in (l : Filter ι), a i ∈ 𝓜.pull (x i) (κ i) (Λ i) := fun σ ↦ by
    by_cases hσ : σ ∈ F
    · obtain ⟨a, ha⟩ := exists_tendsto_of_mem hδ hΓ h
        (fun i ↦ 𝓜.finite_pull (hx i) (κ i) (Λ i)) (hF hσ)
      exact ⟨a, fun _ ↦ ha⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hσ⟩
  choose a ha using H
  have hmem : ∀ᶠ i in (l : Filter ι), ∀ σ ∈ F, a σ i ∈ 𝓜.pull (x i) (κ i) (Λ i) :=
    (eventually_all_finset F).2 fun σ hσ ↦ (ha σ hσ).2
  have hinj : ∀ᶠ i in (l : Filter ι), ∀ σ ∈ F, ∀ τ ∈ F, a σ i = a τ i → σ = τ := by
    refine (eventually_all_finset F).2 fun σ hσ ↦ (eventually_all_finset F).2 fun τ hτ ↦ ?_
    by_cases hστ : σ = τ
    · exact Eventually.of_forall fun _ _ ↦ hστ
    obtain ⟨U, W, hU, hW, hUW⟩ := t2_separation_nhds hστ
    filter_upwards [(ha σ hσ).1 hU, (ha τ hτ).1 hW] with i h1 h2 e
    exact absurd h2 (Set.disjoint_left.1 hUW (e ▸ h1))
  -- the data at the level `κ i`
  have H' := fun i ↦ 𝓜.exists_section_values (hx i) (hΛ i) F (fun σ ↦ a σ i) v
  choose s hs H' using H'
  set f : ι → Cn n → ℂ := fun i ↦ 𝓜.loc (x i) (κ i) (s i)
  have hgood : ∀ᶠ i in (l : Filter ι), 1 ≤ κ i ∧
      (∀ σ ∈ F, f i (a σ i) = v σ) ∧
        (κ i : ℝ) ^ n * ∫ y, ‖s i y‖ ^ 2 ∂V ≤
          C * ∑ σ ∈ F, ‖v σ‖ ^ 2 / ‖𝓜.fr (x i) (κ i) (a σ i)‖ ^ 2 := by
    filter_upwards [hinj, hmem, hκ.eventually_ge_atTop 1] with i hi hm hk
    exact ⟨hk, H' i hk hm hi⟩
  -- the bound of the norm on the balls
  set b : ℝ → ι → ℝ := fun M i ↦ Real.exp (2 * 𝓜.C * M ^ 3 / √(κ i)) * (𝓜.C *
    (C * ∑ σ ∈ F, ‖v σ‖ ^ 2 / ‖𝓜.fr (x i) (κ i) (a σ i)‖ ^ 2))
  set B : ℝ := 𝓜.C * C * ∑ σ ∈ F, ‖v σ‖ ^ 2 * Real.exp (-‖σ‖ ^ 2)
  have hfr : ∀ σ ∈ F, Tendsto (fun i ↦ ‖v σ‖ ^ 2 / ‖𝓜.fr (x i) (κ i) (a σ i)‖ ^ 2) l
      (𝓝 (‖v σ‖ ^ 2 * Real.exp (-‖σ‖ ^ 2))) := fun σ hσ ↦ by
    have h1 := 𝓜.tendsto_norm_fr_of_mem hκ hx (ha σ hσ).1
      (hmem.mono fun i h ↦ mem_ball_zero_iff.1 (h σ hσ).1)
    have h2 := (tendsto_const_nhds (x := ‖v σ‖ ^ 2)).div (h1.pow 2) (by positivity)
    convert h2 using 2
    rw [← Real.exp_natCast_mul, Real.exp_neg, div_eq_mul_inv]
    congr 3
    push_cast
    ring
  have hbB : ∀ M, Tendsto (b M) l (𝓝 B) := fun M ↦ by
    have := (tendsto_exp_div_sqrt hκ (2 * 𝓜.C * M ^ 3)).mul
      (((tendsto_finsetSum F hfr).const_mul C).const_mul 𝓜.C)
    rwa [one_mul, ← mul_assoc] at this
  have hfb : ∀ M : ℝ, ∀ᶠ i in (l : Filter ι),
      ContinuousOn (f i) (closedBall 0 M) ∧ ∫ w in ball 0 M, wsq (f i) w ≤ b M i := fun M ↦ by
    filter_upwards [hgood, 𝓜.eventually_lt_radius hκ M] with i hi hM
    obtain ⟨hk, -, hn⟩ := hi
    have hd := (𝓜.differentiableOn_loc (hx i) hk (hs i)).continuousOn
    have hC0 : 0 ≤ 𝓜.C := zero_le_one.trans 𝓜.one_le_C
    refine ⟨hd.mono (closedBall_subset_ball hM.2), ?_⟩
    have i1 : IntegrableOn (wsq (f i)) (ball 0 M) := integrableOn_ball (continuousOn_wsq hd) hM.2
    have i2 : IntegrableOn (fun w ↦ ‖s i (𝓜.T (x i) (κ i) w)‖ ^ 2) (ball 0 M) :=
      integrableOn_ball (𝓜.continuousOn_norm_sq_T (hx i) hk (hs i)) hM.2
    refine (setIntegral_mono_on i1 (i2.const_mul (Real.exp (2 * 𝓜.C * M ^ 3 / √(κ i))))
      measurableSet_ball fun w hw ↦ ?_).trans ?_
    · have hw' := mem_ball_zero_iff.1 hw
      exact (𝓜.wsq_loc_bounds (hx i) hk (hw'.trans hM.2) hw'.le (s i)).1
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    refine (𝓜.integral_T_bounds (hx i) hk hM.2 (hs i)).1.trans
      (mul_le_mul_of_nonneg_left ?_ hC0)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hn
    exact setIntegral_le_integral (((continuous_norm_sq (hs i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (ae_of_all _ fun _ ↦ sq_nonneg _)
  -- normal families
  have hbound : ∀ M : ℝ, ∃ K : ℝ, ∀ᶠ i in (l : Filter ι), ∀ z, ‖z‖ ≤ M → ‖f i z‖ ≤ K := by
    intro M
    obtain ⟨C₁, hC₁, H1⟩ := exists_norm_sq_le_setLIntegral (n := n) one_pos
    refine ⟨√(C₁ * (B + 1) * Real.exp (M ^ 2)), ?_⟩
    filter_upwards [hfb (M + 1), (hbB (M + 1)).eventually_le_const (lt_add_one B),
      𝓜.eventually_lt_radius hκ (M + 2), hgood] with i hi hbi hM hk z hz
    have hd := 𝓜.differentiableOn_loc (hx i) hk.1 (hs i)
    exact norm_le_of_setIntegral_wsq hC₁ H1 (hd.mono (ball_subset_ball (by linarith [hM.2])))
      (integrableOn_ball (continuousOn_wsq hd.continuousOn) (by linarith [hM.2]))
      (hi.2.trans hbi) hz
  have hd : ∀ᶠ i in (l : Filter ι), DifferentiableOn ℂ (f i) (ball 0 (𝓜.r₀ * √(κ i))) := by
    filter_upwards [hgood] with i hi
    exact 𝓜.differentiableOn_loc (hx i) hi.1 (hs i)
  obtain ⟨g, hg, hlim⟩ := exists_tendsto_of_locally_bounded l (𝓜.tendsto_radius hκ) hd hbound
  refine ⟨g, hg, fun σ hσ ↦ ?_, fockSq_le_of_balls hg.continuous fun M ↦ ?_⟩
  · have h1 : Tendsto (fun i ↦ f i (a σ i)) l (𝓝 (g σ)) := by
      refine (hlim (‖σ‖ + 1)).tendsto_comp hg.continuous.continuousWithinAt ?_
      refine tendsto_nhdsWithin_iff.2 ⟨(ha σ hσ).1, ?_⟩
      filter_upwards [(ha σ hσ).1.norm.eventually_le_const (lt_add_one ‖σ‖)] with i hi
      exact mem_closedBall_zero_iff.2 hi
    exact tendsto_nhds_unique_of_eventuallyEq h1 tendsto_const_nhds
      (hgood.mono fun i hi ↦ hi.2.1 σ hσ)
  · exact le_of_tendsto_of_tendsto (tendsto_setIntegral_wsq hg ((hfb M).mono fun i h ↦ h.1)
      (hlim M)) (hbB M) ((hfb M).mono fun i h ↦ h.2)

/-- Where the cut-off is `1`, the error is the one of the function itself. -/
private theorem setIntegral_wsq_cutoff_le {f h : Cn n → ℂ} (hf : Continuous f) {χ : Cn n → ℝ}
    (hχc : Continuous χ) {M R e : ℝ} (hχ1 : ∀ w, ‖w‖ ≤ M / 2 → χ w = 1)
    (hh : ContinuousOn h (ball 0 R)) (hM0 : 0 ≤ M) (hM : M < R)
    (he : ∫ w in ball 0 M, wsq (fun w ↦ (χ w : ℂ) * f w - h w) w ≤ e) :
    ∫ w in ball 0 (M / 2), wsq (fun w ↦ f w - h w) w ≤ e := by
  have i : IntegrableOn (wsq fun w ↦ (χ w : ℂ) * f w - h w) (ball 0 M) :=
    integrableOn_ball (continuousOn_wsq
      (((Complex.continuous_ofReal.comp hχc).mul hf).continuousOn.sub hh)) hM
  refine le_trans (le_of_eq ?_) ((setIntegral_mono_set i (ae_of_all _ (wsq_nonneg _))
    (ae_of_all _ (ball_subset_ball (half_le_self hM0)))).trans he)
  refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  rw [wsq, wsq, hχ1 w (mem_ball_zero_iff.1 hw).le, Complex.ofReal_one, one_mul]

/-- An inequality between nonnegative real numbers that collects the constants of an estimate
into one. -/
private theorem sum_bound_arith {a C C₁ S T e : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (he : 0 ≤ e) :
    a * (e + 4 * C * (T + e)) + 4 * (S + C₁ * e) ≤
      (4 + 4 * C₁ + a * (1 + 8 * C)) * (S + T + e) := by
  have h : 0 ≤ a * C := mul_nonneg ha hC
  nlinarith [mul_nonneg hC₁ hS, mul_nonneg hC₁ hT, mul_nonneg ha hS, mul_nonneg ha hT,
    mul_nonneg h hS, mul_nonneg h hT, mul_nonneg h he]

/-- The sum over a finite subset of the set `Γi` is bounded by the sum of a cut-off function. -/
private theorem sum_wsq_le_finsum (f : Cn n → ℂ) {φ : Cn n → ℝ} (hφ : ∀ w, 0 ≤ φ w)
    {Γi : Set (Cn n)} (hΓi : Γi.Finite) (F : Finset (Cn n)) (hF : ↑F ⊆ Γi) (h1 : ∀ a ∈ F, φ a = 1) :
    ∑ a ∈ F, wsq f a ≤ ∑ᶠ a ∈ Γi, φ a * wsq f a := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hΓi]
  refine le_trans (Finset.sum_le_sum fun a ha ↦ ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (hΓi.subset_toFinset.2 hF)
      fun a _ _ ↦ mul_nonneg (hφ a) (wsq_nonneg f a))
  rw [h1 a ha, one_mul]

/-- The sum of a cut-off function over any set is bounded by the sum of `BF²`. -/
private theorem finsum_le_fockSum (f : Cn n → ℂ) {φ : Cn n → ℝ} (hφ : ∀ w, φ w ≤ 1)
    {Γ : Set (Cn n)} (hfin : fockSum Γ f ≠ ⊤) :
    ∑ᶠ a ∈ Γ, φ a * wsq f a ≤ (fockSum Γ f).toReal := by
  classical
  by_cases h : (Γ ∩ Function.support fun a ↦ φ a * wsq f a).Finite
  swap
  · rw [finsum_mem_eq_zero_of_infinite h]
    exact ENNReal.toReal_nonneg
  rw [← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ h]
  refine (ENNReal.ofReal_le_iff_le_toReal hfin).1 ?_
  refine (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun a _ ↦
    mul_le_of_le_one_left (wsq_nonneg f a) (hφ a))).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ wsq_nonneg f a]
  have hsub : ∀ a ∈ h.toFinset, a ∈ Γ := fun a ha ↦ (h.mem_toFinset.1 ha).1
  rw [← Finset.sum_subtype_of_mem (fun a ↦ ENNReal.ofReal (wsq f a)) hsub]
  exact _root_.sum_le_tsum _

/-- The weak convergence, applied to the function cut off outside the ball of radius `R`. -/
private theorem eventually_exists_cutoff {ι : Type*} {l : Filter ι} {Γi : ι → Set (Cn n)}
    {Γ : Set (Cn n)} {f : Cn n → ℂ} (hf : Continuous f) (h : TendstoWeakly Γi l Γ)
    (hfin : fockSum Γ f ≠ ⊤) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∃ φ : Cn n → ℝ, (∀ w, 0 ≤ φ w) ∧ (∀ w, ‖w‖ ≤ R → φ w = 1) ∧
      ∑ᶠ a ∈ Γi i, φ a * wsq f a ≤ (fockSum Γ f).toReal + η := by
  set φ : Cn n → ℝ := fun w ↦ max 0 (min 1 (R + 1 - ‖w‖)) with hφ
  have hφc : Continuous φ := by
    rw [hφ]
    fun_prop
  have hφs : HasCompactSupport φ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Cn n) (R + 1)) fun w hw ↦ ?_
    rw [mem_closedBall_zero_iff, not_le] at hw
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hlim := h (fun w ↦ φ w * wsq f w)
    (hφc.mul (continuousOn_univ.1 (continuousOn_wsq hf.continuousOn))) hφs.mul_right
  have hev := hlim.eventually_le_const (u := (fockSum Γ f).toReal + η)
    ((finsum_le_fockSum f (fun _ ↦ max_le zero_le_one (min_le_left _ _)) hfin).trans_lt
      (lt_add_of_pos_right _ hη))
  filter_upwards [hev] with i hi
  refine ⟨φ, fun _ ↦ le_max_left _ _, fun a ha ↦ ?_, hi⟩
  have : 1 ≤ R + 1 - ‖a‖ := by linarith
  simp only [hφ, min_eq_left this, max_eq_right zero_le_one]

/-- The integrals over the balls of radius `R` tend to the integral over `ℂⁿ`. -/
private theorem tendsto_setIntegral_ball_wsq {f : Cn n → ℂ} (hf : Integrable (wsq f)) :
    Tendsto (fun R : ℝ ↦ ∫ w in ball 0 R, wsq f w) atTop (𝓝 (∫ w, wsq f w)) := by
  have hU : ⋃ R : ℝ, ball (0 : Cn n) R = univ :=
    eq_univ_of_forall fun w ↦ mem_iUnion.2 ⟨‖w‖ + 1, mem_ball_zero_iff.2 (lt_add_one _)⟩
  have := tendsto_setIntegral_of_monotone (μ := volume) (f := wsq f)
    (s := fun R : ℝ ↦ ball (0 : Cn n) R) (fun _ ↦ measurableSet_ball)
    (fun _ _ h ↦ ball_subset_ball h) (hU ▸ hf.integrableOn)
  rwa [hU, setIntegral_univ] at this

/-- The radius tends to infinity in the estimate of the sampling inequality. -/
private theorem le_of_estimate_radius {f : Cn n → ℂ} (hfi : Integrable (wsq f)) {K Cf CA c : ℝ}
    (hM : ∀ᶠ M : ℝ in atTop, ∫ w in ball 0 (M / 2), wsq f w ≤
      K * (Cf + ((∫ w, wsq f w) - ∫ w in ball 0 (M / 2 - c - 1), wsq f w) +
        CA / M ^ 2 * ∫ w, wsq f w) + 2 * (CA / M ^ 2 * ∫ w, wsq f w)) :
    ∫ w, wsq f w ≤ K * Cf := by
  have hlim := tendsto_setIntegral_ball_wsq hfi
  set N := ∫ w, wsq f w
  have h1 : Tendsto (fun M : ℝ ↦ M / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have h2 : Tendsto (fun M : ℝ ↦ M / 2 - c - 1) atTop atTop := by
    simpa only [sub_eq_add_neg, id] using
      tendsto_atTop_add_const_right _ (-1) (tendsto_atTop_add_const_right _ (-c) h1)
  have h3 : Tendsto (fun M : ℝ ↦ CA / M ^ 2 * N) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := CA)).div_atTop (tendsto_pow_atTop (α := ℝ) two_ne_zero)
    simpa using this.mul_const N
  have h4 := (((tendsto_const_nhds (x := Cf)).add
    ((tendsto_const_nhds (x := N)).sub (hlim.comp h2))).add h3).const_mul K |>.add
    (h3.const_mul 2)
  have h5 := le_of_tendsto_of_tendsto (hlim.comp h1) h4 hM
  simpa using h5

omit [V.IsOpenPosMeasure] in
/-- The sampling inequality for one level: the norm of `f` on a ball is bounded by the values of `f`
at the points of the pulled back set, up to the error of the approximation. -/
private theorem setIntegral_wsq_le_sampling (𝓜 : LocalModel S V n P) {x : X} (hx : x ∈ P) {k : ℕ}
    (hk : 1 ≤ k) {δ δ₁ Cs C₁ B M e T : ℝ} (hδ : 0 < δ) (hδ₁ : 0 < δ₁) (hδ1 : δ₁ ≤ 1)
    (hCδ : 𝓜.C * δ₁ ≤ 1) (hδ2 : δ₁ ≤ δ / 2) (hCs : 0 ≤ Cs) (hC₁ : 0 ≤ C₁) (hB : 0 ≤ B)
    (H : ∀ (h : Cn n → ℂ) (F : Finset (Cn n)) (R : ℝ), IsSep (δ / 𝓜.C) (F : Set (Cn n)) →
      DifferentiableOn ℂ h (ball 0 R) → IntegrableOn (wsq h) (ball 0 R) →
      (∀ a ∈ F, ‖a‖ + δ / 𝓜.C / 2 ≤ R) → ∑ a ∈ F, wsq h a ≤ C₁ * ∫ w in ball 0 R, wsq h w)
    {s : X → ℂ} (hs : s ∈ S.H k)
    (hsub : ∀ z, ‖s z‖ ^ 2 ≤ Cs * (√k / δ₁) ^ (2 * n) * ∫ y in ball z (δ₁ / √k), ‖s y‖ ^ 2 ∂V)
    {Λ : Finset X} (hΛ : IsSeparatedAt δ k Λ)
    (hsamp : ∫ y, ‖s y‖ ^ 2 ∂V ≤ B / (k : ℝ) ^ n * ∑ y ∈ Λ, ‖s y‖ ^ 2)
    {f : Cn n → ℂ} (hf : Differentiable ℂ f) (hfi : Integrable (wsq f)) {χ : Cn n → ℝ}
    (hχc : Continuous χ) (hχ : ∀ w, 0 ≤ χ w ∧ χ w ≤ 1) (hχ1 : ∀ w, ‖w‖ ≤ M / 2 → χ w = 1)
    (hM : M < 𝓜.r₀ * √k) (hM2 : 2 ≤ M) (hMs : (𝓜.C * M + 1) / √k < 𝓜.r₀ / 𝓜.C)
    (hexp : Real.exp (2 * 𝓜.C * M ^ 3 / √k) ≤ 2)
    (happ : 𝓜.IsApprox x k M χ f s e)
    (hT : (∫ w, wsq f w) - ∫ w in ball 0 (M / 2 - δ / 𝓜.C / 2 - 1), wsq f w ≤ T) :
    ∃ F : Finset (Cn n), ↑F ⊆ 𝓜.pull x k Λ ∧ (∀ a ∈ F, ‖a‖ ≤ M / 2 - δ / 𝓜.C / 2) ∧
      ∫ w in ball 0 (M / 2), wsq f w ≤
        4 * 𝓜.C * (B * (4 + 4 * C₁ + Cs / δ₁ ^ (2 * n) * (1 + 8 * 𝓜.C))) *
          (∑ a ∈ F, wsq f a + T + e) + 2 * e := by
  classical
  have hC : 0 < 𝓜.C := zero_lt_one.trans_le 𝓜.one_le_C
  set δp := δ / 𝓜.C
  have hδp0 : 0 < δp := div_pos hδ hC
  set R₁ := M / 2 - δp / 2 with hR₁
  set h := 𝓜.loc x k s
  have hhd := (𝓜.differentiableOn_loc hx hk hs).continuousOn
  have hg : Continuous fun w ↦ (χ w : ℂ) * f w :=
    (Complex.continuous_ofReal.comp hχc).mul hf.continuous
  have hgf : ∀ w, wsq (fun w ↦ (χ w : ℂ) * f w) w ≤ wsq f w := fun w ↦ by
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (Real.exp_nonneg _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ w).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ w).2
  have he : ∫ w in ball 0 M, wsq (fun w ↦ (χ w : ℂ) * f w - h w) w ≤ e := happ.1
  have hM0 : 0 ≤ M := by linarith
  have he2 : ∫ w in ball 0 (M / 2), wsq (fun w ↦ f w - h w) w ≤ e :=
    setIntegral_wsq_cutoff_le hf.continuous hχc hχ1 hhd hM0 hM he
  have he0 : 0 ≤ e := (integral_nonneg (wsq_nonneg _)).trans he
  have hfin : (𝓜.pull x k Λ ∩ closedBall 0 R₁).Finite :=
    (𝓜.finite_pull hx k Λ).inter_of_left _
  set F := hfin.toFinset with hF
  have hFmem : ∀ a, a ∈ F ↔ a ∈ 𝓜.pull x k Λ ∧ ‖a‖ ≤ R₁ := fun a ↦ by
    rw [hF, hfin.mem_toFinset, mem_inter_iff, mem_closedBall_zero_iff]
  have hFsub : ↑F ⊆ 𝓜.pull x k Λ := fun a ha ↦ ((hFmem a).1 ha).1
  refine ⟨F, hFsub, fun a ha ↦ ((hFmem a).1 ha).2, ?_⟩
  have hsep : IsSep δp (F : Set (Cn n)) := fun a ha b hb ↦
    𝓜.isSep_pull hx hk hΛ a (hFsub ha) b (hFsub hb)
  -- the points near the centre
  have hinj : Set.InjOn (𝓜.T x k) F := fun a ha b hb e ↦
    𝓜.injOn_T hx k (hFsub ha).1 (hFsub hb).1 e
  have hsubΛ : F.image (𝓜.T x k) ⊆ Λ := Finset.image_subset_iff.2 fun a ha ↦ (hFsub ha).2
  have hnear : ∑ y ∈ F.image (𝓜.T x k), ‖s y‖ ^ 2 ≤ 4 * (∑ a ∈ F, wsq f a + C₁ * e) := by
    rw [Finset.sum_image hinj]
    refine 𝓜.sum_near_le hx hk hs hf hδp0 hC₁ H hsep (fun a ha ↦ ?_) (half_le_self hM0)
      ((half_le_self hM0).trans_lt hM) hexp he2
    linarith [((hFmem a).1 ha).2]
  -- the other points
  have hfar : ∑ y ∈ Λ \ F.image (𝓜.T x k), ‖s y‖ ^ 2 ≤
      Cs / δ₁ ^ (2 * n) * (e + 4 * 𝓜.C * (T + e)) := by
    have hR2 : R₁ - 1 ≤ M := by linarith
    refine (𝓜.sum_norm_sq_le_outside (R := R₁ - 1) (M := M) hx hk hδ₁ hδ1 hCδ hδ2 hCs hs hsub hΛ
      Finset.sdiff_subset hR2 (by linarith) hMs fun y hy σ hσ hσn e' ↦ ?_).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · rw [sub_add_cancel] at hσn
      exact (Finset.mem_sdiff.1 hy).2 (Finset.mem_image.2 ⟨σ, (hFmem σ).2 ⟨hσ, hσn⟩, e'⟩)
    refine 𝓜.mass_compl_le hx hk hs hf.continuous hg hgf hR2 hM hexp he happ.2 ?_
    exact (sub_le_sub_right (setIntegral_le_integral hfi (ae_of_all _ (wsq_nonneg f))) _).trans hT
  have hT0 : 0 ≤ T :=
    (sub_nonneg.2 (setIntegral_le_integral hfi (ae_of_all _ (wsq_nonneg f)))).trans hT
  have hV : (k : ℝ) ^ n * ∫ y, ‖s y‖ ^ 2 ∂V ≤
      B * (4 + 4 * C₁ + Cs / δ₁ ^ (2 * n) * (1 + 8 * 𝓜.C)) * (∑ a ∈ F, wsq f a + T + e) := by
    have hk0 : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast hk) _
    have h1 := mul_le_mul_of_nonneg_left hsamp hk0.le
    rw [← mul_assoc, mul_div_cancel₀ _ hk0.ne', ← Finset.sum_sdiff hsubΛ] at h1
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((add_le_add hfar hnear).trans
      (sum_bound_arith (by positivity) hC.le hC₁
        (Finset.sum_nonneg fun a _ ↦ wsq_nonneg f a) hT0 he0)) hB
  refine (𝓜.setIntegral_wsq_le_of_approx hx hk hs hf.continuous
    ((half_le_self hM0).trans_lt hM) (half_le_self hM0) hexp he2).trans ?_
  rw [mul_assoc (4 * 𝓜.C)]
  exact add_le_add (mul_le_mul_of_nonneg_left hV (by positivity)) le_rfl

omit [V.IsOpenPosMeasure] in
/-- **Theorem 6**, sampling part. -/
theorem isFockSampling_of_tendstoWeakly (𝓜 : LocalModel S V n P) (hS : S.IsRegular V n)
    (hM : 𝓜.HasApprox) (hκ : Tendsto κ l atTop) (hx : ∀ i, x i ∈ P) {δ A B : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i, IsSeparatedAt δ (κ i) (Λ i))
    (hΛ : ∀ i, IsSamplingFor V (S.H (κ i)) ((κ i : ℝ) ^ n) (Λ i) A B) (hΓ : IsSep (δ / 𝓜.C) Γ)
    (h : TendstoWeakly (fun i ↦ 𝓜.pull (x i) (κ i) (Λ i)) l Γ) : IsFockSampling Γ := by
  classical
  have hC : 0 < 𝓜.C := zero_lt_one.trans_le 𝓜.one_le_C
  set δp := δ / 𝓜.C
  have hδp0 : 0 < δp := div_pos hδ hC
  set δ₁ := min 𝓜.C⁻¹ (δ / 2)
  have hδ₁0 : 0 < δ₁ := lt_min (inv_pos.2 hC) (half_pos hδ)
  have hδ₁1 : δ₁ ≤ 1 := (min_le_left _ _).trans (inv_le_one_of_one_le₀ 𝓜.one_le_C)
  have hCδ : 𝓜.C * δ₁ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le).trans_eq (mul_inv_cancel₀ hC.ne')
  obtain ⟨Cu, -, Hu⟩ := exists_fockSum_le (n := n) hδp0
  obtain ⟨C₁, hC₁, H1⟩ := exists_sum_wsq_le (n := n) hδp0
  obtain ⟨Cs, hCs, Hs⟩ := hS.submean 2 one_le_two
  obtain ⟨CA, hCA, HA⟩ := hM
  set B' := max B 1
  have hB'0 : 0 ≤ B' := by positivity
  set K : ℝ := 4 * 𝓜.C * (B' * (4 + 4 * C₁ + Cs / δ₁ ^ (2 * n) * (1 + 8 * 𝓜.C))) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max (ENNReal.ofReal K) (ENNReal.ofReal Cu),
    (max_lt ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne, fun f hf hf2 ↦ ?_⟩
  have hup : fockSum Γ f ≤ ENNReal.ofReal Cu * fockSq f := by
    have := Hu f Γ univ hΓ isOpen_univ hf.differentiableOn fun a _ ↦ subset_univ _
    rwa [setLIntegral_univ] at this
  refine ⟨le_trans ?_ (mul_le_mul_left (le_max_left (ENNReal.ofReal K) _) _),
    hup.trans (mul_le_mul_left (le_max_right _ _) _)⟩
  -- the lower inequality
  have hfin : fockSum Γ f ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf2) hup
  have hfi : Integrable (wsq f) := by
    refine ⟨(continuousOn_univ.1 (continuousOn_wsq hf.continuous.continuousOn)
      ).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (wsq_nonneg f))]
    exact lt_top_iff_ne_top.2 hf2
  set N := ∫ w, wsq f w
  have hfN : fockSq f = ENNReal.ofReal N :=
    (ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ (wsq_nonneg f))).symm
  set Cf := (fockSum Γ f).toReal
  suffices hmain : N ≤ K * Cf by
    rw [hfN, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hK0]
    exact ENNReal.ofReal_le_ofReal hmain
  -- the estimate at a fixed radius
  have hM1 : ∀ᶠ M : ℝ in atTop, ∫ w in ball 0 (M / 2), wsq f w ≤
      K * (Cf + (N - ∫ w in ball 0 (M / 2 - δp / 2 - 1), wsq f w) + CA / M ^ 2 * N) +
        2 * (CA / M ^ 2 * N) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with M hM2
    obtain ⟨k₀, -, Hk⟩ := HA M (by linarith)
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set η' := η / (K + 1) with hη'
    have hη'0 : 0 < η' := div_pos hη (by linarith)
    have hKη : K * η' ≤ η := by
      rw [hη', ← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith
    have hev1 := eventually_exists_cutoff hf.continuous h hfin (M / 2 - δp / 2) hη'0
    have hev2 : ∀ᶠ i in l, Real.exp (2 * 𝓜.C * M ^ 3 / √(κ i)) ≤ 2 :=
      (tendsto_exp_div_sqrt hκ _).eventually_le_const one_lt_two
    have hev3 : ∀ᶠ i in l, (𝓜.C * M + 1) / √(κ i) < 𝓜.r₀ / 𝓜.C :=
      (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp hκ))).eventually_lt_const (div_pos 𝓜.r₀_pos hC)
    obtain ⟨i, ⟨φ, hφ0, hφ1, h1⟩, h2, h3, h4, h5⟩ := (hev1.and (hev2.and (hev3.and
      ((𝓜.eventually_lt_radius hκ M).and (hκ.eventually_ge_atTop k₀))))).exists
    obtain ⟨-, χ, hχc, hχ, hχ1, -, -, Happ⟩ := Hk (κ i) h5
    obtain ⟨s, hs, happ⟩ := Happ (x i) (hx i) f hf.differentiableOn
    have happ' : 𝓜.IsApprox (x i) (κ i) M χ f s (CA / M ^ 2 * N) := by
      have hle : CA / M ^ 2 * ∫ w in ball (0 : Cn n) M, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) ≤
          CA / M ^ 2 * N :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hfi (ae_of_all _ (wsq_nonneg f)))
          (by positivity)
      exact ⟨happ.1.trans hle, happ.2.trans hle⟩
    have hsamp : ∫ y, ‖s y‖ ^ 2 ∂V ≤ B' / (κ i : ℝ) ^ n * ∑ y ∈ Λ i, ‖s y‖ ^ 2 :=
      (hΛ i s hs).2.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (le_max_left _ _) (by positivity)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hsub : ∀ z, ‖s z‖ ^ 2 ≤ Cs * (√(κ i) / δ₁) ^ (2 * n) *
        ∫ y in ball z (δ₁ / √(κ i)), ‖s y‖ ^ 2 ∂V := fun z ↦ by
      simpa only [Real.rpow_two] using Hs (κ i) h4.1 s hs z δ₁ hδ₁0 hδ₁1
    obtain ⟨F, hF, hFn, hle⟩ := 𝓜.setIntegral_wsq_le_sampling (hx i) h4.1
      (T := N - ∫ w in ball 0 (M / 2 - δp / 2 - 1), wsq f w) hδ hδ₁0 hδ₁1
      hCδ (min_le_right _ _) hCs.le hC₁.le hB'0 H1 hs hsub (hsep i) hsamp hf hfi hχc hχ hχ1
      h4.2 hM2 h3 h2 happ' le_rfl
    have hF1 : ∑ a ∈ F, wsq f a ≤ Cf + η' := by
      refine (sum_wsq_le_finsum f (φ := φ) hφ0
        (𝓜.finite_pull (hx i) (κ i) (Λ i)) F hF fun a ha ↦ hφ1 a (hFn a ha)).trans h1
    refine hle.trans ?_
    rw [← hK]
    have := mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left hF1
      (N - ∫ w in ball 0 (M / 2 - δp / 2 - 1), wsq f w)) (CA / M ^ 2 * N)) hK0
    linear_combination this + hKη
  exact le_of_estimate_radius hfi hM1

omit [V.IsOpenPosMeasure] in
/-- **Theorem 6**, interpolation part. -/
theorem isFockInterpolation_of_tendstoWeakly (𝓜 : LocalModel S V n P)
    (hκ : Tendsto κ l atTop) (hx : ∀ i, x i ∈ P) {δ C : ℝ} (hδ : 0 < δ)
    (hΛ : ∀ i, IsInterpolationFor V (S.H (κ i)) ((κ i : ℝ) ^ n) (Λ i) C)
    (hΓ : IsSep (δ / 𝓜.C) Γ) (h : TendstoWeakly (fun i ↦ 𝓜.pull (x i) (κ i) (Λ i)) l Γ) :
    IsFockInterpolation Γ := by
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le l
  have hC' : 0 < 𝓜.C := zero_lt_one.trans_le 𝓜.one_le_C
  set C' := max C 0
  have hΛ' : ∀ i, IsInterpolationFor V (S.H (κ i)) ((κ i : ℝ) ^ n) (Λ i) C' := fun i v ↦ by
    obtain ⟨s, hs, hv, hb⟩ := hΛ i v
    refine ⟨s, hs, hv, hb.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  refine ⟨ENNReal.ofReal (𝓜.C * C'), ENNReal.ofReal_ne_top, fun v hv ↦ ?_⟩
  set S' : ℝ := (fockSum Γ v).toReal
  have hsum : ∀ F : Finset Γ,
      ∑ σ ∈ F, ‖v σ‖ ^ 2 * Real.exp (-‖(σ : Cn n)‖ ^ 2) ≤ S' := fun F ↦ by
    have h1 : ∑ σ ∈ F, ENNReal.ofReal (‖v σ‖ ^ 2 * Real.exp (-‖(σ : Cn n)‖ ^ 2)) ≤
        fockSum Γ v := _root_.sum_le_tsum F
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity] at h1
    exact (ENNReal.ofReal_le_iff_le_toReal hv).1 h1
  have hfin : ∀ F : Finset Γ, ∃ g : Cn n → ℂ, Differentiable ℂ g ∧ (∀ σ ∈ F, g σ = v σ) ∧
      fockSq g ≤ ENNReal.ofReal (max (𝓜.C * C' * S') 0) := fun F ↦ by
    obtain ⟨g, hg, hgv, hgn⟩ := 𝓜.exists_interpolant_finset (l := u) (hκ.mono_left hu) hx
      (div_pos hδ hC') hΛ' hΓ (fun f hf hf' ↦ (h f hf hf').mono_left hu)
      (F.map (Function.Embedding.subtype _)) (by simp) v
    refine ⟨g, hg, fun σ hσ ↦ hgv _ (Finset.mem_map_of_mem _ hσ), hgn.trans
      (ENNReal.ofReal_le_ofReal (le_max_of_le_left
        (mul_le_mul_of_nonneg_left ?_ (by positivity))))⟩
    rw [Finset.sum_map]
    exact hsum F
  obtain ⟨g, hg, hgv, hgn⟩ := exists_differentiable_of_finset hfin
  refine ⟨g, hg, hgv, hgn.trans_eq ?_⟩
  rw [max_eq_left (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hv]

end LocalModel

end FM
