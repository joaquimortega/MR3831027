/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Lagrange
public import BetaEnsembles.Transport

/-!
# The expected distance to the Bergman measure (Section 2, proof of Theorem 1.2)

The estimate `𝔼 W(μ, b) ≤ sup_y ∫ d(x, y) |K(x, y)| dV(x)`, for a space of sections `H` with
Bergman kernel `K`, `b = N⁻¹ K(x, x) dV` and `β ≥ 1`. This is the argument of p. 384–385.

## Implementation notes

* The two uses of convexity of the paper (Jensen for the expectation, Hölder for the measure
  `d(y, xⱼ) |K(y, xⱼ)| dV(y)`) are the same inequality `rpow_lintegral_le`, valid for all `β ≥ 1`,
  so `β = 1` is not a special case.
* The cost of a point is measurable only almost everywhere: it is computed where `det ≠ 0`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Module
open scoped ComplexConjugate ENNReal

namespace BetaEnsembles

open FM (IsSectionSpace kernel wasserstein)

variable {X : Type*} [MeasurableSpace X]

/-- The Bergman measure `b(x) = N⁻¹ K(x, x)` (p. 383), as a measure. -/
def bergmanMeasure (V : Measure X) (H : Submodule ℂ (X → ℂ)) : Measure X :=
  V.withDensity fun y ↦ ENNReal.ofReal (‖kernel V H y y‖ / finrank ℂ H)

variable [MetricSpace X] [CompactSpace X] [BorelSpace X] {V : Measure X} [IsFiniteMeasure V]
  [V.IsOpenPosMeasure] {H : Submodule ℂ (X → ℂ)} {N : ℕ}

/-- The Bergman measure is a probability measure. -/
theorem isProbabilityMeasure_bergmanMeasure (hH : IsSectionSpace H) (hN : 0 < finrank ℂ H) :
    IsProbabilityMeasure (bergmanMeasure V H) := by
  have hc : Continuous fun y ↦ ‖kernel V H y y‖ / finrank ℂ H :=
    ((FM.continuous_norm_kernel hH).comp (continuous_id.prodMk continuous_id)).div_const _
  constructor
  rw [bergmanMeasure, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (ae_of_all _ fun _ ↦ by positivity),
    integral_div, FM.integral_norm_kernel_self hH, div_self (by positivity), ENNReal.ofReal_one]

/-- The estimate of the transport plan `p` of p. 384, for a configuration with nonzero
determinant. -/
theorem wasserstein_bergmanMeasure_le (hH : IsSectionSpace H) (b : Basis (Fin N) ℂ H) (hN : 0 < N)
    {x : Fin N → X} (hx : (evalMatrix (fun i ↦ (b i : X → ℂ)) x).det ≠ 0) :
    wasserstein (empiricalMeasure x) (bergmanMeasure V H) ≤ ENNReal.ofReal ((N : ℝ)⁻¹ *
      ∑ j, ∫ y, dist y (x j) * ‖lagrange (fun i ↦ (b i : X → ℂ)) x j y‖ * ‖kernel V H y (x j)‖
        ∂V) := by
  set s : Fin N → X → ℂ := fun i ↦ (b i : X → ℂ)
  have hdim : finrank ℂ H = N := by rw [finrank_eq_card_basis b, Fintype.card_fin]
  have hsH : ∀ i, s i ∈ H := fun i ↦ (b i).property
  set w : Fin N → X → ℂ := fun j y ↦
    (N : ℂ)⁻¹ * (lagrange s x j y * conj (kernel V H y (x j))) with hw
  have hwc : ∀ j, Continuous (w j) := fun j ↦
    continuous_const.mul (hH.continuous_mul_conj _ (lagrange_mem hsH x j) _ (FM.kernel_mem (x j)))
  have hgc : Continuous fun y ↦ ‖kernel V H y y‖ / N :=
    ((FM.continuous_norm_kernel hH).comp (continuous_id.prodMk continuous_id)).div_const _
  have h1 : ∀ j, ∫ y, w j y ∂V = (N : ℂ)⁻¹ := fun j ↦ by
    simp only [hw, integral_const_mul, FM.conj_kernel]
    rw [FM.reproducing hH (lagrange_mem hsH x j), lagrange_apply s hx, ite_eq_left rfl, mul_one]
  have h2 : ∀ y, ∑ j, w j y = ((‖kernel V H y y‖ / N : ℝ) : ℂ) := fun y ↦ by
    have h := sum_mul_lagrange b hx (FM.kernel_mem (V := V) (H := H) y) y
    simp only [hw, FM.conj_kernel, ← Finset.mul_sum]
    simp only [mul_comm (lagrange s x _ y)]
    rw [← h, FM.kernel_self (V := V) (H := H) y, Complex.norm_real, norm_norm,
      Complex.ofReal_div, Complex.ofReal_natCast, div_eq_inv_mul]
  have key := wasserstein_empiricalMeasure_le (V := V) hN x (w := w) hgc
    (fun _ ↦ by positivity)
    (fun j ↦ (hwc j).integrable_of_hasCompactSupport (.of_compactSpace _)) h1 h2
  rw [bergmanMeasure, hdim]
  refine key.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul]
  congr 1
  ext y
  simp only [hw, norm_mul, norm_inv, RCLike.norm_natCast, RCLike.norm_conj]
  ring

/-- Hölder's inequality against the constant function, for any exponent `β ≥ 1`. -/
private lemma rpow_lintegral_le {α : Type*} [MeasurableSpace α] (ν : Measure α) {β : ℝ}
    (hβ : 1 ≤ β) {h : α → ℝ≥0∞} (hh : AEMeasurable h ν) :
    (∫⁻ a, h a ∂ν) ^ β ≤ ν univ ^ (β - 1) * ∫⁻ a, h a ^ β ∂ν := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have key := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (μ := ν) one_pos hβ
    hh.aestronglyMeasurable
  simp only [eLpNorm'_eq_lintegral_eNorm, eNorm_eq_self, ENNReal.rpow_one, div_one] at key
  refine (ENNReal.rpow_le_rpow key hβ0.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hβ0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hβ0.ne', ENNReal.rpow_one, mul_comm]
  congr 2
  field_simp

/-- The kernel `d(y, a) |K(y, a)|` of the transport estimate. -/
private def distKernel (V : Measure X) (H : Submodule ℂ (X → ℂ)) (a y : X) : ℝ :=
  dist y a * ‖kernel V H y a‖

/-- The cost `∫ |ℓⱼ(y)| d(y, xⱼ) |K(y, xⱼ)| dV(y)` of the `j`-th point. -/
private def pointCost (V : Measure X) (H : Submodule ℂ (X → ℂ)) (s : Fin N → X → ℂ)
    (x : Fin N → X) (j : Fin N) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ‖lagrange s x j y‖ * ENNReal.ofReal (distKernel V H (x j) y) ∂V

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
private lemma distKernel_symm (a y : X) :
    distKernel V H a y = distKernel V H y a := by
  rw [distKernel, distKernel, dist_comm, ← FM.conj_kernel (V := V) (H := H) a y, RCLike.norm_conj]

private lemma continuous_distKernel (hH : IsSectionSpace H) :
    Continuous fun p : X × X ↦ distKernel V H p.1 p.2 :=
  (continuous_snd.dist continuous_fst).mul
    ((FM.continuous_norm_kernel hH).comp continuous_swap)

private lemma lintegral_distKernel_le (hH : IsSectionSpace H) {M : ℝ}
    (hM : ∀ y, ∫ x, dist x y * ‖kernel V H x y‖ ∂V ≤ M) (a : X) :
    ∫⁻ y, ENNReal.ofReal (distKernel V H a y) ∂V ≤ ENNReal.ofReal M := by
  have hc : Continuous (distKernel V H a) :=
    (continuous_distKernel hH).comp (Continuous.prodMk_right a)
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport
    (.of_compactSpace _)) (ae_of_all _ fun y ↦ by unfold distKernel; positivity)]
  exact ENNReal.ofReal_le_ofReal (hM a)

omit [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- Almost every configuration has a nonzero determinant. -/
private lemma ae_det_ne_zero (hH : IsSectionSpace H) {s : Fin N → X → ℂ} (hs : ∀ i, s i ∈ H)
    {β : ℝ} (hβ : 0 < β) : ∀ᵐ x ∂betaEnsemble V s β, (evalMatrix s x).det ≠ 0 := by
  have hD : Continuous fun x ↦ ‖(evalMatrix s x).det‖ := continuous_norm_det hH hs
  rw [betaEnsemble, normalize, weightMeasure]
  refine Measure.ae_smul_measure ?_ _
  rw [ae_withDensity_iff (hD.rpow_const fun _ ↦ Or.inr hβ.le).measurable.ennreal_ofReal]
  refine ae_of_all _ fun x hx h0 ↦ hx ?_
  rw [h0, norm_zero, Real.zero_rpow hβ.ne', ENNReal.ofReal_zero]

/-- The cost of a point is a measurable function of the configuration, up to a null set. -/
private lemma aemeasurable_pointCost (hH : IsSectionSpace H) {s : Fin N → X → ℂ}
    (hs : ∀ i, s i ∈ H) {β : ℝ} (hβ : 0 < β) (j : Fin N) :
    AEMeasurable (fun x ↦ pointCost V H s x j) (betaEnsemble V s β) := by
  have hD : Continuous fun x ↦ ‖(evalMatrix s x).det‖ := continuous_norm_det hH hs
  have hu : Continuous fun p : (Fin N → X) × X ↦
      ‖(evalMatrix s (Function.update p.1 j p.2)).det‖ :=
    hD.comp (continuous_fst.update j continuous_snd)
  have hF : Measurable fun p : (Fin N → X) × X ↦
      ENNReal.ofReal ‖(evalMatrix s (Function.update p.1 j p.2)).det‖ *
        ENNReal.ofReal (distKernel V H (p.1 j) p.2) :=
    hu.measurable.ennreal_ofReal.mul ((continuous_distKernel hH).comp
      (f := fun p : (Fin N → X) × X ↦ (p.1 j, p.2))
      (((continuous_apply j).comp continuous_fst).prodMk
        continuous_snd)).measurable.ennreal_ofReal
  refine ⟨fun x ↦ (ENNReal.ofReal ‖(evalMatrix s x).det‖)⁻¹ *
    ∫⁻ y, ENNReal.ofReal ‖(evalMatrix s (Function.update x j y)).det‖ *
      ENNReal.ofReal (distKernel V H (x j) y) ∂V,
    hD.measurable.ennreal_ofReal.inv.mul hF.lintegral_prod_right', ?_⟩
  filter_upwards [ae_det_ne_zero (V := V) hH hs hβ] with x hx
  have hx' : 0 < ‖(evalMatrix s x).det‖ := norm_pos_iff.2 hx
  rw [pointCost, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hx').ne')]
  refine lintegral_congr fun y ↦ ?_
  rw [← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_inv_of_pos hx', ← ENNReal.ofReal_mul (inv_nonneg.2 hx'.le), lagrange,
    norm_div, inv_mul_eq_div]

/-- The transport plan bounds the distance by the mean of the costs of the points. -/
private lemma wasserstein_le_sum_pointCost (hH : IsSectionSpace H) (b : Basis (Fin N) ℂ H)
    (hN : 0 < N) {x : Fin N → X} (hx : (evalMatrix (fun i ↦ (b i : X → ℂ)) x).det ≠ 0) :
    wasserstein (empiricalMeasure x) (bergmanMeasure V H) ≤
      ∑ j, (N : ℝ≥0∞)⁻¹ * pointCost V H (fun i ↦ (b i : X → ℂ)) x j := by
  refine (wasserstein_bergmanMeasure_le hH b hN hx).trans_eq ?_
  rw [← Finset.mul_sum, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun j _ ↦ integral_nonneg fun y ↦ by positivity]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : Continuous fun y ↦ dist y (x j) *
      ‖lagrange (fun i ↦ (b i : X → ℂ)) x j y‖ * ‖kernel V H y (x j)‖ :=
    ((continuous_id.dist continuous_const).mul
      (hH.continuous_norm (lagrange_mem (fun i ↦ (b i).property) x j))).mul
      ((FM.continuous_norm_kernel hH).comp (continuous_id.prodMk continuous_const))
  rw [ofReal_integral_eq_lintegral_ofReal
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (ae_of_all _ fun y ↦ by positivity)]
  refine lintegral_congr fun y ↦ ?_
  rw [← ENNReal.ofReal_mul (norm_nonneg _), distKernel]
  congr 1
  ring

/-- Hölder with the measure `d(y, xⱼ) |K(y, xⱼ)| dV(y)`, then the exchange of `xⱼ` and `y`: the
`β`-th moment of the cost of a point is at most `M ^ β`. -/
private lemma lintegral_pointCost_rpow_le (hH : IsSectionSpace H) (b : Basis (Fin N) ℂ H)
    {β : ℝ} (hβ : 1 ≤ β) {M : ℝ} (hM : ∀ y, ∫ x, dist x y * ‖kernel V H x y‖ ∂V ≤ M)
    (j : Fin N) :
    ∫⁻ x, pointCost V H (fun i ↦ (b i : X → ℂ)) x j ^ β
        ∂(betaEnsemble V (fun i ↦ (b i : X → ℂ)) β) ≤ ENNReal.ofReal M ^ β := by
  set s : Fin N → X → ℂ := fun i ↦ (b i : X → ℂ)
  have hsH : ∀ i, s i ∈ H := fun i ↦ (b i).property
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  set m := ENNReal.ofReal M
  set g : X → X → ℝ≥0∞ := fun a y ↦ ENNReal.ofReal (distKernel V H a y)
  have hgm : Measurable (Function.uncurry g) :=
    (continuous_distKernel hH).measurable.ennreal_ofReal
  have hgM : ∀ a, ∫⁻ y, g a y ∂V ≤ m := lintegral_distKernel_le hH hM
  have hT : ∀ x, pointCost V H s x j ^ β ≤
      m ^ (β - 1) * ∫⁻ y, ENNReal.ofReal (‖lagrange s x j y‖ ^ β) * g (x j) y ∂V := by
    intro x
    have hgx : Measurable (g (x j)) := hgm.comp measurable_prodMk_left
    have hℓm : Measurable fun y ↦ ENNReal.ofReal ‖lagrange s x j y‖ :=
      (hH.continuous_norm (lagrange_mem hsH x j)).measurable.ennreal_ofReal
    have h := rpow_lintegral_le (V.withDensity (g (x j))) hβ hℓm.aemeasurable
    rw [lintegral_withDensity_eq_lintegral_mul _ hgx hℓm,
      lintegral_withDensity_eq_lintegral_mul _ hgx (hℓm.pow_const β),
      withDensity_apply _ .univ, Measure.restrict_univ] at h
    simp only [Pi.mul_apply, mul_comm (g (x j) _),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hβ0.le] at h
    exact h.trans (mul_le_mul_left (ENNReal.rpow_le_rpow (hgM _) (by linarith)) _)
  refine (lintegral_mono hT).trans ?_
  rw [lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)]
  have h : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖lagrange s x j y‖ ^ β) * g (x j) y ∂V
      ∂(betaEnsemble V s β) ≤ m := by
    have := isProbabilityMeasure_betaEnsemble (V := V) hH b hβ0
    refine (lintegral_lintegral_lagrange_le hH b hβ0 j hgm).trans ?_
    refine (lintegral_mono (g := fun _ ↦ m) fun x ↦ ?_).trans_eq (by simp)
    refine le_of_eq_of_le (lintegral_congr fun y ↦ ?_) (hgM (x j))
    simp only [g, distKernel_symm y]
  refine (mul_le_mul_right h _).trans_eq ?_
  conv_rhs => rw [← sub_add_cancel β 1]
  rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]

/-- **The main estimate** (p. 384–385): the off-diagonal bound (2.2) of the Bergman kernel bounds
the expected distance, with the same constant for all `β ≥ 1`. -/
theorem lintegral_wasserstein_bergmanMeasure_le (hH : IsSectionSpace H) (b : Basis (Fin N) ℂ H)
    (hN : 0 < N) {β : ℝ} (hβ : 1 ≤ β) {M : ℝ}
    (hM : ∀ y, ∫ x, dist x y * ‖kernel V H x y‖ ∂V ≤ M) :
    ∫⁻ x, wasserstein (empiricalMeasure x) (bergmanMeasure V H)
      ∂(betaEnsemble V (fun i ↦ (b i : X → ℂ)) β) ≤ ENNReal.ofReal M := by
  set s : Fin N → X → ℂ := fun i ↦ (b i : X → ℂ)
  have hsH : ∀ i, s i ∈ H := fun i ↦ (b i).property
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  set P := betaEnsemble V s β
  have : IsProbabilityMeasure P := isProbabilityMeasure_betaEnsemble hH b hβ0
  set m := ENNReal.ofReal M
  set T : Fin N → (Fin N → X) → ℝ≥0∞ := fun j x ↦ pointCost V H s x j
  have hTm : ∀ j, AEMeasurable (T j) P := aemeasurable_pointCost hH hsH hβ0
  have hW : ∀ᵐ x ∂P, wasserstein (empiricalMeasure x) (bergmanMeasure V H) ≤
      ∑ j, (N : ℝ≥0∞)⁻¹ * T j x := by
    filter_upwards [ae_det_ne_zero (V := V) hH hsH hβ0] with x hx
    exact wasserstein_le_sum_pointCost hH b hN hx
  have hET : ∀ j, ∫⁻ x, T j x ^ β ∂P ≤ m ^ β := lintegral_pointCost_rpow_le hH b hβ hM
  -- Jensen
  have hw : ∑ _j : Fin N, (N : ℝ≥0∞)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (by simp [hN.ne']) (ENNReal.natCast_ne_top _)]
  have hhm : AEMeasurable (fun x ↦ ∑ j, (N : ℝ≥0∞)⁻¹ * T j x) P :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦ (hTm j).const_mul _
  refine (ENNReal.rpow_le_rpow_iff hβ0).1 ?_
  calc (∫⁻ x, wasserstein (empiricalMeasure x) (bergmanMeasure V H) ∂P) ^ β
      ≤ (∫⁻ x, ∑ j, (N : ℝ≥0∞)⁻¹ * T j x ∂P) ^ β :=
        ENNReal.rpow_le_rpow (lintegral_mono_ae hW) hβ0.le
    _ ≤ ∫⁻ x, (∑ j, (N : ℝ≥0∞)⁻¹ * T j x) ^ β ∂P := by
        simpa using rpow_lintegral_le P hβ hhm
    _ ≤ ∫⁻ x, ∑ j, (N : ℝ≥0∞)⁻¹ * T j x ^ β ∂P :=
        lintegral_mono fun x ↦ ENNReal.rpow_arith_mean_le_arith_mean_rpow _ _ _ hw hβ
    _ = ∑ j, (N : ℝ≥0∞)⁻¹ * ∫⁻ x, T j x ^ β ∂P := by
        rw [lintegral_finsetSum' _ fun j _ ↦ ((hTm j).pow_const β).const_mul _]
        exact Finset.sum_congr rfl fun j _ ↦ lintegral_const_mul'' _ ((hTm j).pow_const β)
    _ ≤ ∑ _j : Fin N, (N : ℝ≥0∞)⁻¹ * m ^ β :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_right (hET j) _
    _ = m ^ β := by rw [← Finset.sum_mul, hw, one_mul]

end BetaEnsembles
