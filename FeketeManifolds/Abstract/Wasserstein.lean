/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Equidistribution
import FeketeManifolds.Abstract.Density
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# The Kantorovich–Wasserstein distance (Section 7.3)

Theorem 2 for section systems.

## Implementation notes

`wasserstein` (of `Defs.lean`) is the `1`-Wasserstein distance of Tau Ceti; the duality used in the
proofs is `TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace`. The triangle inequality through
the measure `ν_k = N⁻¹ Π(y, y) dV` in the upper bound is also obtained by duality.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure]
  {S : SectionSystem X} {n : ℕ} {β : X → ℝ}

omit [CompactSpace X] in
/-- The distance of `Defs.lean` is the `1`-Wasserstein distance of Tau Ceti. -/
private lemma wasserstein_eq_wassersteinEDist [SecondCountableTopology X] (μ ν : Measure X) :
    wasserstein μ ν = TauCeti.wassersteinEDist 1 μ ν := by
  have hn : ∀ ρ : Measure (X × X),
      eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 ρ = ∫⁻ p, edist p.1 p.2 ∂ρ := fun ρ ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
    rfl
  refine le_antisymm (TauCeti.le_wassersteinEDist fun ρ hρ ↦ ?_)
    (le_iInf fun ρ ↦ le_iInf fun h1 ↦ le_iInf fun h2 ↦ ?_)
  · rw [hn]
    exact iInf_le_of_le ρ (iInf_le_of_le hρ.fst_eq (iInf_le _ hρ.snd_eq))
  · exact (TauCeti.wassersteinEDist_le ⟨h1, h2⟩ 1).trans_eq (hn ρ)

/-- The Kantorovich–Rubinstein duality: a bound of the differences of integrals of Lipschitz
functions bounds the distance. -/
private lemma wasserstein_le_of_forall {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {B : ℝ}
    (h : ∀ f : X → ℝ, LipschitzWith 1 f → ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ B) :
    wasserstein μ ν ≤ ENNReal.ofReal B := by
  rw [wasserstein_eq_wassersteinEDist, TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
  exact iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal (h f hf)

omit [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- Half of (42): Lipschitz functions give lower bounds of the distance. -/
theorem ofReal_integral_sub_le_wasserstein {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : X → ℝ} (hf : LipschitzWith 1 f) :
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) ≤ wasserstein μ ν := by
  rw [wasserstein_eq_wassersteinEDist, TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
  exact le_iSup₂ (f := fun (f : X → ℝ) (_ : LipschitzWith 1 f) ↦
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν)) f hf

omit [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The upper bound in (43), for the couplings of the proof of Theorem 2: here `ρ` is the complex
measure `∑ₐ δₐ × (w a) dV`. -/
theorem wasserstein_le_of_complex_coupling {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {F : Finset X} {w : X → X → ℂ} (hw : ∀ a ∈ F, Integrable (w a) V)
    (hμ : ∀ f : X → ℝ, Continuous f → ∫ x, f x ∂μ = (∑ a ∈ F, f a * ∫ y, w a y ∂V).re)
    (hν : ∀ f : X → ℝ, Continuous f → ∫ x, f x ∂ν = (∫ y, f y * ∑ a ∈ F, w a y ∂V).re) :
    wasserstein μ ν ≤ ENNReal.ofReal (∑ a ∈ F, ∫ y, dist a y * ‖w a y‖ ∂V) := by
  refine wasserstein_le_of_forall fun f hf ↦ ?_
  have hfc := hf.continuous
  obtain ⟨M, hM⟩ := (isCompact_range hfc.norm).bddAbove
  have hfw : ∀ a ∈ F, Integrable (fun y ↦ (f y : ℂ) * w a y) V := fun a ha ↦
    (hw a ha).bdd_mul (c := M) (Complex.continuous_ofReal.comp hfc).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by simpa using hM ⟨y, rfl⟩)
  have hsum : ∫ y, (f y : ℂ) * ∑ a ∈ F, w a y ∂V = ∑ a ∈ F, ∫ y, (f y : ℂ) * w a y ∂V := by
    simp only [Finset.mul_sum]
    exact integral_finsetSum F hfw
  rw [hμ f hfc, hν f hfc, hsum, ← Complex.sub_re, ← Finset.sum_sub_distrib]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_))
  rw [← integral_const_mul, ← integral_sub ((hw a ha).const_mul _) (hfw a ha)]
  have hdw : Integrable (fun y ↦ dist a y * ‖w a y‖) V := by
    obtain ⟨D, hD⟩ := (isCompact_range (continuous_const.dist continuous_id :
      Continuous fun y : X ↦ dist a y)).bddAbove
    exact (hw a ha).norm.bdd_mul (c := D)
      (continuous_const.dist continuous_id).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg dist_nonneg]
        exact hD ⟨y, rfl⟩)
  refine norm_integral_le_of_norm_le hdw (ae_of_all _ fun y ↦ ?_)
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
  gcongr
  simpa using hf.dist_le_mul a y

omit [V.IsOpenPosMeasure] in
/-- The total variation controls the distance: here for the densities `f` and `g`. -/
theorem wasserstein_withDensity_le {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hf1 : ∫ x, f x ∂V = 1) (hg1 : ∫ x, g x ∂V = 1) :
    wasserstein (V.withDensity fun x ↦ ENNReal.ofReal (f x))
      (V.withDensity fun x ↦ ENNReal.ofReal (g x)) ≤
        ENNReal.ofReal (diam (univ : Set X) * ∫ x, |f x - g x| ∂V) := by
  have hint : ∀ {f : X → ℝ}, Continuous f → Integrable f V := fun hf ↦
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hprob : ∀ {f : X → ℝ}, Continuous f → (∀ x, 0 ≤ f x) → ∫ x, f x ∂V = 1 →
      IsProbabilityMeasure (V.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
    intro f hf hf0 hf1
    constructor
    rw [withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint hf) (ae_of_all _ hf0), hf1,
      ENNReal.ofReal_one]
  have := hprob hf hf0 hf1
  have := hprob hg hg0 hg1
  have : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [integral_of_isEmpty] at hf1
    exact zero_ne_one hf1
  obtain ⟨x₀⟩ := this
  refine wasserstein_le_of_forall fun φ hφ ↦ ?_
  have hφc := hφ.continuous
  have key : ∀ {f : X → ℝ}, Continuous f → (∀ x, 0 ≤ f x) →
      ∫ x, φ x ∂(V.withDensity fun x ↦ ENNReal.ofReal (f x)) = ∫ x, f x * φ x ∂V := by
    intro f hf hf0
    rw [integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hf0 _), smul_eq_mul]
  have h1 : ∫ x, f x * φ x ∂V - ∫ x, g x * φ x ∂V = ∫ x, (f x - g x) * (φ x - φ x₀) ∂V := by
    have h2 : ∫ x, (f x - g x) * (φ x - φ x₀) ∂V =
        ∫ x, (f x * φ x - g x * φ x) - (f x - g x) * φ x₀ ∂V := by
      congr 1
      ext x
      ring
    have i1 : Integrable (fun x ↦ f x * φ x) V := hint (hf.mul hφc)
    have i2 : Integrable (fun x ↦ g x * φ x) V := hint (hg.mul hφc)
    rw [h2, integral_sub (i1.sub' i2) (((hint hf).sub' (hint hg)).mul_const _), integral_sub i1 i2,
      integral_mul_const, integral_sub (hint hf) (hint hg), hf1, hg1]
    ring
  rw [key hf hf0, key hg hg0, h1, ← integral_const_mul]
  refine integral_mono (hint ((hf.sub hg).mul (hφc.sub continuous_const)))
    (hint ((continuous_const.mul (hf.sub hg).abs))) fun x ↦ ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm]
  gcongr
  calc |φ x - φ x₀| ≤ dist x x₀ := by simpa [Real.dist_eq] using hφ.dist_le_mul x x₀
    _ ≤ diam (univ : Set X) := dist_le_diam_of_mem isCompact_univ.isBounded trivial trivial

omit [V.IsOpenPosMeasure] in
/-- **Theorem 2**, lower bound, for all sets with at most `D kⁿ` points. -/
theorem le_wasserstein (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) (hβ : Continuous β)
    {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x)) (D : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ F : Finset X, F.Nonempty → (F.card : ℝ) ≤ D * (k : ℝ) ^ n →
      ENNReal.ofReal (c / √k) ≤ wasserstein (pointMeasure F) ν := by
  obtain ⟨CV, hCV, hball⟩ := hV.ball_le
  obtain ⟨B, hB⟩ := (isCompact_range hβ).bddAbove
  set C' := max B 1 * CV with hC'
  have hC'0 : 0 < C' := by positivity
  set c := (2 * (C' * max D 1 + 1))⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    have : 0 ≤ C' * max D 1 := by positivity
    exact inv_le_one_of_one_le₀ (by linarith)
  refine ⟨c / 2, by positivity, fun k hk F hF hcard ↦ ?_⟩
  set δ := c / √k with hδ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hδ0 : 0 < δ := by positivity
  have hN : (F.card : ℝ≥0∞) ≠ 0 := by simpa using hF.ne_empty
  have : IsProbabilityMeasure (pointMeasure F) := by
    constructor
    simp only [pointMeasure, _root_.smul_apply, _root_.sum_apply, measure_univ,
      Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hN (ENNReal.natCast_ne_top _)
  set f : X → ℝ := fun x ↦ infDist x (F : Set X)
  have hfl : LipschitzWith 1 f := lipschitz_infDist_pt _
  have hint : ∀ (μ : Measure X) [IsFiniteMeasure μ], Integrable f μ := fun μ _ ↦
    hfl.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hzero : ∫ x, f x ∂(pointMeasure F) = 0 := by
    rw [pointMeasure, integral_smul_measure, integral_finsetSum_measure fun a _ ↦ hint _,
      Finset.sum_eq_zero, smul_zero]
    intro a ha
    rw [integral_dirac]
    exact infDist_zero_of_mem (Finset.mem_coe.2 ha)
  have hνball : ∀ a : X, ν.real (ball a δ) ≤ C' * δ ^ (2 * n) := by
    intro a
    have h1 : ν (ball a δ) ≤ ENNReal.ofReal (max B 1) * V (ball a δ) := by
      rw [hν, withDensity_apply _ measurableSet_ball, ← setLIntegral_const]
      exact lintegral_mono fun x ↦
        ENNReal.ofReal_le_ofReal ((hB ⟨x, rfl⟩).trans (le_max_left _ _))
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
    refine h2.trans ?_
    rw [hC', mul_assoc]
    gcongr
    exact hball a δ hδ0.le
  have hsmall : (F.card : ℝ) * (C' * δ ^ (2 * n)) ≤ 1 / 2 := by
    have hδn : δ ^ (2 * n) = c ^ (2 * n) / (k : ℝ) ^ n := by
      rw [hδ, div_pow, pow_mul √(k : ℝ), Real.sq_sqrt hk0.le]
    have hcn : c ^ (2 * n) ≤ c := pow_le_of_le_one hc0.le hc1 (by omega)
    calc (F.card : ℝ) * (C' * δ ^ (2 * n))
        ≤ (max D 1 * (k : ℝ) ^ n) * (C' * (c / (k : ℝ) ^ n)) := by
          rw [hδn]
          gcongr
          exact hcard.trans (by gcongr; exact le_max_left _ _)
      _ = C' * max D 1 * c := by
          have : (k : ℝ) ^ n ≠ 0 := by positivity
          field_simp
      _ ≤ 1 / 2 := by
          rw [hc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          linarith
  set U : Set X := ⋃ a ∈ F, ball a δ
  have hUm : MeasurableSet U := F.measurableSet_biUnion fun _ _ ↦ measurableSet_ball
  have hUν : ν.real U ≤ 1 / 2 := by
    refine (measureReal_biUnion_finset_le F _).trans (le_trans ?_ hsmall)
    refine (Finset.sum_le_sum fun a _ ↦ hνball a).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hlow : δ / 2 ≤ ∫ x, f x ∂ν := by
    have h1 : ∫ x, Uᶜ.indicator (fun _ ↦ δ) x ∂ν ≤ ∫ x, f x ∂ν := by
      refine integral_mono ((integrable_const δ).indicator hUm.compl) (hint ν) fun x ↦ ?_
      by_cases hx : x ∈ Uᶜ
      swap
      · rw [indicator_of_notMem hx]
        exact infDist_nonneg
      rw [indicator_of_mem hx]
      refine (le_infDist (Finset.coe_nonempty.2 hF)).2 fun a ha ↦ ?_
      by_contra h
      exact hx (mem_biUnion (Finset.mem_coe.1 ha) (mem_ball.2 (not_le.1 h)))
    rw [integral_indicator_const _ hUm.compl, probReal_compl_eq_one_sub hUm, smul_eq_mul] at h1
    refine le_trans ?_ h1
    have := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - ν.real U by linarith) hδ0.le
    linarith
  have hfinal := ofReal_integral_sub_le_wasserstein (μ := pointMeasure F) (ν := ν) hfl.neg
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hfinal
  simp only [Pi.neg_apply]
  rw [integral_neg, integral_neg, hzero]
  have h2 : c / 2 / √k = δ / 2 := by rw [hδ]; ring
  linarith

/-- The coupling step of the proof of Theorem 2: the Fekete measure is close to the measure
`ν_k = N⁻¹ Π(y, y) dV`, by Lemma 15 and Lemma 14 (iii). -/
private lemma wasserstein_pointMeasure_kernel_le {H : Submodule ℂ (X → ℂ)}
    (hH : IsSectionSpace H) {F : Finset X} (hF : IsFeketeSet H F) (hN : 0 < finrank ℂ H) {B : ℝ}
    (hB : ∀ a, ∫ y, dist a y * ‖kernel V H a y‖ ∂V ≤ B)
    [IsProbabilityMeasure (pointMeasure F)]
    [IsProbabilityMeasure
      (V.withDensity fun y ↦ ENNReal.ofReal (‖kernel V H y y‖ / finrank ℂ H))] :
    wasserstein (pointMeasure F)
      (V.withDensity fun y ↦ ENNReal.ofReal (‖kernel V H y y‖ / finrank ℂ H)) ≤
        ENNReal.ofReal B := by
  obtain ⟨l, hl, h1, _, hbd, hexp⟩ := hF.exists_lagrange
  obtain ⟨hint1, hsum⟩ := lagrange_dual (V := V) hH hl h1 hexp
  have hcard := hF.card_eq
  set N := finrank ℂ H
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hcont : ∀ a ∈ F, Continuous fun y ↦ l a y * conj (kernel V H y a) := fun a ha ↦
    hH.continuous_mul_conj _ (hl a ha) _ (kernel_mem a)
  set w : X → X → ℂ := fun a y ↦ (N : ℂ)⁻¹ * (l a y * conj (kernel V H y a)) with hw
  have hwi : ∀ a ∈ F, Integrable (w a) V := fun a ha ↦
    (continuous_const.mul (hcont a ha)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hgc : Continuous fun y ↦ ‖kernel V H y y‖ / N :=
    ((continuous_norm_kernel hH).comp (continuous_id.prodMk continuous_id)).div_const _
  refine (wasserstein_le_of_complex_coupling (V := V) (F := F) (w := w) hwi ?_ ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · intro f hf
    have hi : ∀ a ∈ F, ∫ y, w a y ∂V = (N : ℂ)⁻¹ := fun a ha ↦ by
      have : ∫ y, l a y * conj (kernel V H y a) ∂V = 1 := hint1 a ha
      simp only [hw, integral_const_mul, this, mul_one]
    have hfi : ∀ a : X, Integrable f (Measure.dirac a) := fun a ↦
      hf.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [pointMeasure, integral_smul_measure, integral_finsetSum_measure fun a _ ↦ hfi a,
      Finset.sum_congr rfl fun a ha ↦ show (f a : ℂ) * ∫ y, w a y ∂V = f a * (N : ℂ)⁻¹ by
        rw [hi a ha], ← Finset.sum_mul, ← Complex.ofReal_sum]
    simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, hcard]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re,
      mul_comm]
  · intro f _
    have hw' : ∀ y, ∑ a ∈ F, w a y = ((‖kernel V H y y‖ / N : ℝ) : ℂ) := fun y ↦ by
      simp only [hw, ← Finset.mul_sum, hsum y]
      rw [kernel_self (V := V) (H := H) y, Complex.norm_real, norm_norm, Complex.ofReal_div,
        Complex.ofReal_natCast, div_eq_inv_mul]
    simp only [hw', ← Complex.ofReal_mul]
    rw [integral_complex_ofReal, Complex.ofReal_re,
      integral_withDensity_eq_integral_toReal_smul hgc.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have : 0 ≤ ‖kernel V H y y‖ / N := by positivity
    simp only [ENNReal.toReal_ofReal this, smul_eq_mul, mul_comm]
  · have hterm : ∀ a ∈ F, ∫ y, dist a y * ‖w a y‖ ∂V ≤ (N : ℝ)⁻¹ * B := by
      intro a ha
      have hdk : Integrable (fun y ↦ dist a y * ‖kernel V H a y‖) V :=
        ((continuous_const.dist continuous_id).mul ((continuous_norm_kernel hH).comp
          (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB a) (by positivity))
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ by positivity) (hdk.const_mul _)
        (ae_of_all _ fun y ↦ ?_)
      have hK : ‖kernel V H y a‖ = ‖kernel V H a y‖ := by
        rw [← conj_kernel (V := V) (H := H) a y, RCLike.norm_conj]
      have hwn : ‖w a y‖ ≤ (N : ℝ)⁻¹ * ‖kernel V H a y‖ := by
        simp only [hw, norm_mul, norm_inv, RCLike.norm_natCast, RCLike.norm_conj, hK]
        gcongr
        exact mul_le_of_le_one_left (norm_nonneg _) (hbd a ha y)
      exact (mul_le_mul_of_nonneg_left hwn dist_nonneg).trans_eq (mul_left_comm _ _ _)
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_inv_cancel_left₀ hN0.ne']

/-- The pointwise comparison of `N⁻¹ Π(y, y)` with the limit density, from (34) and (41). -/
private lemma exists_abs_bergman_div_finrank_sub_le [Nonempty X] (hP : S.IsPositive V n β)
    {ν : Measure X} (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    (hm : 0 < ν.real univ) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, 0 < finrank ℂ (S.H k) ∧ ∀ y,
      |‖kernel V (S.H k) y y‖ / finrank ℂ (S.H k) -
        β y / (criticalDensity n * ν.real univ)| ≤ C / √k := by
  obtain ⟨C₁, hC₁, k₁, hk₁, h₁⟩ := hP.asymptotics
  obtain ⟨C₂, hC₂, k₂, _, h₂⟩ := abs_finrank_sub_le hP hν
  obtain ⟨B, hB⟩ := (isCompact_range hP.continuous).bddAbove
  have hB0 : 0 < B := (hP.pos (Classical.arbitrary X)).trans_le (hB ⟨_, rfl⟩)
  have hcrit : 0 < criticalDensity n := DensityAux.crit_pos n
  set a := criticalDensity n * ν.real univ with ha
  have ha0 : 0 < a := mul_pos hcrit hm
  set k₃ := ⌈(2 * C₂ / a) ^ 2⌉₊
  refine ⟨2 * (C₁ * a + B * C₂) / a ^ 2, by positivity, max k₁ (max k₂ k₃),
    le_max_of_le_left hk₁, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₁.trans ((le_max_left _ _).trans hk)
  have hsq : 0 < √(k : ℝ) := by positivity
  set N : ℝ := (finrank ℂ (S.H k) : ℝ)
  set K : ℝ := (k : ℝ) ^ n with hK
  have hK0 : 0 < K := by positivity
  have h2 : |N - a * K| ≤ C₂ * K / √k := by
    have := h₂ k ((le_max_left _ _).trans ((le_max_right _ _).trans hk))
    rwa [mul_right_comm, ← ha] at this
  have hsmall : C₂ / √k ≤ a / 2 := by
    have h3 : 2 * C₂ / a ≤ √k := by
      refine Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans ?_)
      exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hk)
    rw [div_le_iff₀ ha0] at h3
    rw [div_le_iff₀ hsq]
    linarith
  have hNlow : a / 2 * K ≤ N := by
    have h4 : C₂ * K / √k ≤ a / 2 * K := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hsmall hK0.le
    have := (abs_le.1 h2).1
    linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hNlow
  refine ⟨Nat.cast_pos.1 hN0, fun y ↦ ?_⟩
  have h1 := h₁ k ((le_max_left _ _).trans hk) y
  rw [← hK] at h1
  set P := ‖kernel V (S.H k) y y‖
  have hnum : |P * a - N * β y| ≤ (C₁ * a + B * C₂) * K / √k := by
    have heq : P * a - N * β y = (P - β y * K) * a - β y * (N - a * K) := by ring
    have hβ : |β y| ≤ B := by
      rw [abs_of_pos (hP.pos y)]
      exact hB ⟨y, rfl⟩
    rw [heq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (P - β y * K), abs_mul (β y), abs_of_pos ha0]
    refine (add_le_add (mul_le_mul_of_nonneg_right h1 ha0.le)
      (mul_le_mul hβ h2 (abs_nonneg _) hB0.le)).trans_eq ?_
    ring
  rw [div_sub_div _ _ hN0.ne' ha0.ne', abs_div, abs_of_pos (mul_pos hN0 ha0),
    div_le_iff₀ (mul_pos hN0 ha0)]
  refine hnum.trans ?_
  have h5 : (C₁ * a + B * C₂) * K / √k =
      2 * (C₁ * a + B * C₂) / a ^ 2 / √k * (a / 2 * K * a) := by
    field_simp
  rw [h5]
  gcongr

/-- **Theorem 2**, upper bound. -/
theorem wasserstein_le [Nonempty X] (hV : VolumeBounds V (2 * n)) (hP : S.IsPositive V n β)
    {ν : Measure X} (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ F, IsFeketeSet (S.H k) F →
      wasserstein (pointMeasure F) ((ν univ)⁻¹ • ν) ≤ ENNReal.ofReal (C / √k) := by
  have hcrit : 0 < criticalDensity n := DensityAux.crit_pos n
  have hint : ∀ {f : X → ℝ}, Continuous f → Integrable f V := fun hf ↦
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hβc : Continuous fun x ↦ β x / criticalDensity n := hP.continuous.div_const _
  have hβ0 : ∀ x, 0 < β x / criticalDensity n := fun x ↦ div_pos (hP.pos x) hcrit
  set m := ∫ x, β x / criticalDensity n ∂V with hm
  have hm0 : 0 < m :=
    hβc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (.of_compactSpace _)
      (fun x ↦ (hβ0 x).le) (hβ0 (Classical.arbitrary X)).ne'
  have hνu : ν univ = ENNReal.ofReal m := by
    rw [hν, withDensity_apply _ .univ, Measure.restrict_univ, hm,
      ofReal_integral_eq_lintegral_ofReal (hint hβc) (ae_of_all _ fun x ↦ (hβ0 x).le)]
  have hνr : ν.real univ = m := by rw [measureReal_def, hνu, ENNReal.toReal_ofReal hm0.le]
  set h : X → ℝ := fun x ↦ β x / (criticalDensity n * m) with hh
  have hhc : Continuous h := hP.continuous.div_const _
  have hh0 : ∀ x, 0 ≤ h x := fun x ↦ (div_pos (hP.pos x) (mul_pos hcrit hm0)).le
  have hh1 : ∫ x, h x ∂V = 1 := by
    have : h = fun x ↦ β x / criticalDensity n / m := by
      ext x
      rw [hh, div_div]
    rw [this, integral_div, ← hm, div_self hm0.ne']
  have hνn : (ν univ)⁻¹ • ν = V.withDensity fun x ↦ ENNReal.ofReal (h x) := by
    rw [hνu, hν, ← withDensity_smul _ hβc.measurable.ennreal_ofReal]
    congr 1
    ext x
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_inv_of_pos hm0,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hm0.le)]
    change _ = ENNReal.ofReal (β x / (criticalDensity n * m))
    rw [← div_div, inv_mul_eq_div]
  have hprob : ∀ {f : X → ℝ}, Continuous f → (∀ x, 0 ≤ f x) → ∫ x, f x ∂V = 1 →
      IsProbabilityMeasure (V.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
    intro f hf hf0 hf1
    constructor
    rw [withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint hf) (ae_of_all _ hf0), hf1,
      ENNReal.ofReal_one]
  have := hprob hhc hh0 hh1
  obtain ⟨C₁, hC₁, k₁, hk₁, h₁⟩ := integral_dist_mul_kernel_le hV hP
  obtain ⟨C₂, hC₂, k₂, _, h₂⟩ := exists_abs_bergman_div_finrank_sub_le hP hν (hνr ▸ hm0)
  set D := diam (univ : Set X)
  have hD0 : 0 ≤ D := diam_nonneg
  refine ⟨C₁ + D * (C₂ * V.real univ) + 1, by positivity, max k₁ k₂, le_max_of_le_left hk₁,
    fun k hk F hF ↦ ?_⟩
  obtain ⟨hN, hclose⟩ := h₂ k ((le_max_right _ _).trans hk)
  have hH := S.isSectionSpace k
  set g : X → ℝ := fun y ↦ ‖kernel V (S.H k) y y‖ / finrank ℂ (S.H k) with hg
  have hgc : Continuous g :=
    ((continuous_norm_kernel hH).comp (continuous_id.prodMk continuous_id)).div_const _
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ by positivity
  have hg1 : ∫ x, g x ∂V = 1 := by
    have : (finrank ℂ (S.H k) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [hg, integral_div, integral_norm_kernel_self hH, div_self this]
  have := hprob hgc hg0 hg1
  have hFc : (F.card : ℝ≥0∞) ≠ 0 := by
    rw [hF.card_eq]
    exact_mod_cast hN.ne'
  have : IsProbabilityMeasure (pointMeasure F) := by
    constructor
    simp only [pointMeasure, _root_.smul_apply, _root_.sum_apply, measure_univ,
      Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hFc (ENNReal.natCast_ne_top _)
  have hA := wasserstein_pointMeasure_kernel_le hH hF hN
    (h₁ k ((le_max_left _ _).trans hk))
  have hL : ∫ x, |g x - h x| ∂V ≤ C₂ / √k * V.real univ := by
    have hle : ∫ x, |g x - h x| ∂V ≤ ∫ _, C₂ / √k ∂V := by
      refine integral_mono (hint (hgc.sub hhc).abs) (integrable_const _) fun x ↦ ?_
      have := hclose x
      rwa [hνr] at this
    rwa [integral_const, smul_eq_mul, mul_comm] at hle
  have hB := (wasserstein_withDensity_le (V := V) hgc hhc hg0 hh0 hg1 hh1).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hL hD0))
  rw [hνn]
  refine wasserstein_le_of_forall fun f hf ↦ ?_
  have e1 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    ((ofReal_integral_sub_le_wasserstein hf).trans hA)
  have e2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    ((ofReal_integral_sub_le_wasserstein hf).trans hB)
  refine (sub_add_sub_cancel _ _ _).symm.trans_le ((add_le_add e1 e2).trans ?_)
  have : (C₁ + D * (C₂ * V.real univ) + 1) / √k =
      C₁ / √k + D * (C₂ / √k * V.real univ) + 1 / √k := by ring
  rw [this]
  exact le_add_of_nonneg_right (by positivity)

end FM
