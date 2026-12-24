/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Defs
public import FeketeManifolds.Abstract.Wasserstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# The Kantorovich–Vaserstein distance (Section 1.1)

The dual formulation (1.4), the equality of the distances `W` and `W̃` of (1.3), and the elementary
properties of the distance to an empirical measure.

## Implementation notes

* `complexWasserstein_eq_wasserstein`: the inequality `W ≤ W̃` is the displayed inequality of
  p. 381, applied to the Jordan decomposition of the real part of the complex plan, followed by
  duality.
* NOTEBOOK: p. 386 states that `f(σ) = n W(σ / n, ν)` is Lipschitz with norm one. For configurations
  of different numbers of points the constant obtained is `diam X`
  (`abs_mul_wasserstein_cons_sub_le`), not `1`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace BetaEnsembles

open FM (wasserstein)

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {N : ℕ}

-- The next lemma is copied from `FeketeManifolds/Abstract/Wasserstein.lean` (private there).
omit [CompactSpace X] in
/-- The distance of `FeketeManifolds/Defs.lean` is the `1`-Wasserstein distance of Tau Ceti. -/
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

/-- The dual formulation (1.4), p. 381. -/
theorem wasserstein_eq_iSup :
    wasserstein μ ν = ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f),
      ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν| := by
  rw [wasserstein_eq_wassersteinEDist, TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
  refine le_antisymm (iSup₂_mono fun f _ ↦ ENNReal.ofReal_le_ofReal (le_abs_self _))
    (iSup₂_le fun f hf ↦ ?_)
  have key : ∀ g : X → ℝ, LipschitzWith 1 g → ENNReal.ofReal (∫ x, g x ∂μ - ∫ x, g x ∂ν) ≤
      ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f), ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) :=
    fun g hg ↦ le_iSup₂ (f := fun (g : X → ℝ) (_ : LipschitzWith 1 g) ↦
      ENNReal.ofReal (∫ x, g x ∂μ - ∫ x, g x ∂ν)) g hg
  rcases abs_cases (∫ x, f x ∂μ - ∫ x, f x ∂ν) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact key f hf
  · refine le_of_eq_of_le ?_ (key (-f) hf.neg)
    simp only [Pi.neg_apply, integral_neg]
    ring_nf

/-- An upper bound for the differences of integrals of Lipschitz functions bounds the distance. -/
theorem wasserstein_le_of_forall {B : ℝ}
    (h : ∀ f : X → ℝ, LipschitzWith 1 f → ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ B) :
    wasserstein μ ν ≤ ENNReal.ofReal B := by
  rw [wasserstein_eq_wassersteinEDist, TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
  exact iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal (h f hf)

/-- The displayed inequality of p. 381: a signed measure with marginals `μ` and `ν` bounds the
distance through its total variation. -/
private lemma wasserstein_le_of_signed (r : SignedMeasure (X × X))
    (h1 : ∀ A, MeasurableSet A → r (A ×ˢ univ) = μ.real A)
    (h2 : ∀ A, MeasurableSet A → r (univ ×ˢ A) = ν.real A) :
    wasserstein μ ν ≤ ∫⁻ p, edist p.1 p.2 ∂r.totalVariation := by
  set rp := r.toJordanDecomposition.posPart
  set rm := r.toJordanDecomposition.negPart
  have htv : r.totalVariation = rp + rm := rfl
  have hr : ∀ E, MeasurableSet E → r E = rp.real E - rm.real E := fun E hE ↦ by
    conv_lhs => rw [← r.toSignedMeasure_toJordanDecomposition]
    exact Measure.toSignedMeasure_sub_apply hE
  have hmarg : ∀ (q : X × X → X), Measurable q → ∀ (κ : Measure X) [IsFiniteMeasure κ],
      (∀ A, MeasurableSet A → r (q ⁻¹' A) = κ.real A) → ∀ f : X → ℝ, Continuous f →
      ∫ x, f x ∂κ = ∫ p, f (q p) ∂rp - ∫ p, f (q p) ∂rm := by
    intro q hq κ _ h f hf
    have hm : rp.map q = κ + rm.map q := by
      ext A hA
      rw [add_apply, Measure.map_apply hq hA, Measure.map_apply hq hA,
        ← ofReal_measureReal (μ := rp), ← ofReal_measureReal (μ := κ),
        ← ofReal_measureReal (μ := rm),
        ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
      congr 1
      have := (hr _ (hq hA)).symm.trans (h A hA)
      linarith
    have hint : ∀ (ρ : Measure X) [IsFiniteMeasure ρ], Integrable f ρ := fun ρ _ ↦
      hf.integrable_of_hasCompactSupport (.of_compactSpace _)
    have := congrArg (fun ρ : Measure X ↦ ∫ x, f x ∂ρ) hm
    simp only [integral_add_measure (hint κ) (hint _)] at this
    rw [integral_map hq.aemeasurable hf.aestronglyMeasurable,
      integral_map hq.aemeasurable hf.aestronglyMeasurable] at this
    linarith
  have hd : Continuous fun p : X × X ↦ dist p.1 p.2 := continuous_dist
  have hint : ∀ {g : X × X → ℝ}, Continuous g → ∀ (ρ : Measure (X × X)) [IsFiniteMeasure ρ],
      Integrable g ρ := fun hg ρ _ ↦ hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfin : ∫⁻ p, edist p.1 p.2 ∂r.totalVariation =
      ENNReal.ofReal (∫ p, dist p.1 p.2 ∂r.totalVariation) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hint hd _) (ae_of_all _ fun _ ↦ dist_nonneg)]
    simp only [edist_dist]
  rw [hfin]
  refine wasserstein_le_of_forall fun f hf ↦ ?_
  have hf1 : Continuous fun p : X × X ↦ f p.1 := hf.continuous.comp continuous_fst
  have hf2 : Continuous fun p : X × X ↦ f p.2 := hf.continuous.comp continuous_snd
  rw [hmarg Prod.fst measurable_fst μ (fun A hA ↦ by rw [← prod_univ]; exact h1 A hA) f
      hf.continuous,
    hmarg Prod.snd measurable_snd ν (fun A hA ↦ by rw [← univ_prod]; exact h2 A hA) f
      hf.continuous, htv, integral_add_measure (hint hd _) (hint hd _)]
  have key : ∀ (ρ : Measure (X × X)) [IsFiniteMeasure ρ],
      |∫ p, f p.1 ∂ρ - ∫ p, f p.2 ∂ρ| ≤ ∫ p, dist p.1 p.2 ∂ρ := fun ρ _ ↦ by
    rw [← integral_sub (hint hf1 ρ) (hint hf2 ρ), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hint hd ρ) (ae_of_all _ fun p ↦ ?_)
    simpa [Real.dist_eq] using hf.dist_le_mul p.1 p.2
  have hp := (abs_le.1 (key rp)).2
  have hm := (abs_le.1 (key rm)).1
  linarith

/-- `W̃(μ, ν) = W(μ, ν)` (p. 381): complex transport plans give the same distance. -/
theorem complexWasserstein_eq_wasserstein : complexWasserstein μ ν = wasserstein μ ν := by
  apply le_antisymm
  · refine le_iInf fun ρ ↦ le_iInf fun h1 ↦ le_iInf fun h2 ↦ ?_
    have : IsProbabilityMeasure ρ := by
      have : IsProbabilityMeasure (ρ.map Prod.fst) := h1 ▸ inferInstance
      exact Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
    set c : ComplexMeasure (X × X) := ρ.toSignedMeasure.toComplexMeasure 0 with hc
    have hcE : ∀ E, MeasurableSet E → c E = (ρ.real E : ℂ) := fun E hE ↦ by
      rw [hc, SignedMeasure.toComplexMeasure_apply, Measure.toSignedMeasure_apply_measurable hE]
      rfl
    refine iInf_le_of_le c (iInf_le_of_le (fun A hA ↦ ?_) (iInf_le_of_le (fun A hA ↦ ?_)
      (lintegral_mono' (VectorMeasure.variation_le_of_forall_eNorm_le fun E hE ↦ ?_) le_rfl)))
    · rw [hcE _ (hA.prod .univ), ← h1, map_measureReal_apply measurable_fst hA, prod_univ]
    · rw [hcE _ (MeasurableSet.univ.prod hA), ← h2, map_measureReal_apply measurable_snd hA,
        univ_prod]
    · rw [hcE E hE, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg measureReal_nonneg, ofReal_measureReal]
  · refine le_iInf fun ρ ↦ le_iInf fun h1 ↦ le_iInf fun h2 ↦ ?_
    set r : SignedMeasure (X × X) := ComplexMeasure.re ρ
    refine (wasserstein_le_of_signed (μ := μ) (ν := ν) r (fun A hA ↦ ?_) (fun A hA ↦ ?_)).trans
      (lintegral_mono' ?_ le_rfl)
    · change (ρ (A ×ˢ univ)).re = _
      rw [h1 A hA, Complex.ofReal_re]
    · change (ρ (univ ×ˢ A)).re = _
      rw [h2 A hA, Complex.ofReal_re]
    · rw [SignedMeasure.totalVariation_eq_variation]
      refine VectorMeasure.variation_le_of_forall_eNorm_le fun E _ ↦
        le_trans ?_ (VectorMeasure.eNorm_measure_le_variation ρ E)
      change ‖(ρ E).re‖ₑ ≤ ‖ρ E‖ₑ
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)

/-- The triangle inequality. -/
theorem wasserstein_triangle (μ ν ρ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] : wasserstein μ ρ ≤ wasserstein μ ν + wasserstein ν ρ := by
  rw [wasserstein_eq_iSup (μ := μ) (ν := ρ)]
  refine iSup₂_le fun f hf ↦ (ENNReal.ofReal_le_ofReal
    (abs_sub_le _ (∫ x, f x ∂ν) _)).trans (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_))
  all_goals
    rw [wasserstein_eq_iSup]
    exact le_iSup₂_of_le f hf le_rfl

/-- The distance is at most the diameter. -/
theorem wasserstein_le_diam : wasserstein μ ν ≤ ENNReal.ofReal (diam (univ : Set X)) := by
  refine iInf_le_of_le (μ.prod ν) (iInf_le_of_le (by simp) (iInf_le_of_le (by simp) ?_))
  refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (diam (univ : Set X))) fun p ↦ ?_).trans
    (by simp)
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal
    (dist_le_diam_of_mem isCompact_univ.isBounded trivial trivial)

omit [CompactSpace X] [BorelSpace X] [MetricSpace X] in
/-- The empirical measure of a nonempty configuration is a probability measure. -/
theorem isProbabilityMeasure_empiricalMeasure (hN : 0 < N) (x : Fin N → X) :
    IsProbabilityMeasure (empiricalMeasure x) := by
  constructor
  simp only [empiricalMeasure, _root_.smul_apply, _root_.sum_apply, measure_univ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp [hN.ne']) (ENNReal.natCast_ne_top _)

omit [CompactSpace X] [BorelSpace X] [MetricSpace X] in
/-- The empirical measure does not depend on the order of the points. -/
theorem empiricalMeasure_comp_perm (x : Fin N → X) (σ : Equiv.Perm (Fin N)) :
    empiricalMeasure (x ∘ σ) = empiricalMeasure x := by
  unfold empiricalMeasure
  congr 1
  exact Equiv.sum_comp σ fun i ↦ Measure.dirac (x i)

/-- The integral against an empirical measure is the mean over the points. -/
private lemma integral_empiricalMeasure {f : X → ℝ} (hf : Continuous f) (x : Fin N → X) :
    ∫ y, f y ∂empiricalMeasure x = (N : ℝ)⁻¹ * ∑ i, f (x i) := by
  have hint : ∀ a : X, Integrable f (Measure.dirac a) := fun a ↦
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [empiricalMeasure, integral_smul_measure, integral_finsetSum_measure fun i _ ↦ hint _]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

/-- The distance changes at most by the mean displacement of the points. -/
private lemma abs_wasserstein_sub_le_sum (ν : Measure X) [IsProbabilityMeasure ν] (hN : 0 < N)
    (x x' : Fin N → X) :
    |(wasserstein (empiricalMeasure x) ν).toReal -
      (wasserstein (empiricalMeasure x') ν).toReal| ≤ (N : ℝ)⁻¹ * ∑ i, dist (x i) (x' i) := by
  have key : ∀ x x' : Fin N → X, (wasserstein (empiricalMeasure x) ν).toReal ≤
      (N : ℝ)⁻¹ * ∑ i, dist (x i) (x' i) + (wasserstein (empiricalMeasure x') ν).toReal := by
    intro x x'
    have := isProbabilityMeasure_empiricalMeasure hN x
    have := isProbabilityMeasure_empiricalMeasure hN x'
    have h0 : 0 ≤ (N : ℝ)⁻¹ * ∑ i, dist (x i) (x' i) := by positivity
    have h1 : wasserstein (empiricalMeasure x) (empiricalMeasure x') ≤
        ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, dist (x i) (x' i)) := by
      refine wasserstein_le_of_forall fun f hf ↦ ?_
      rw [integral_empiricalMeasure hf.continuous, integral_empiricalMeasure hf.continuous,
        ← mul_sub, ← Finset.sum_sub_distrib]
      gcongr with i
      refine (le_abs_self _).trans ?_
      simpa [Real.dist_eq] using hf.dist_le_mul (x i) (x' i)
    have hfin : wasserstein (empiricalMeasure x') ν ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top wasserstein_le_diam
    have h2 := (wasserstein_triangle (empiricalMeasure x) (empiricalMeasure x') ν).trans
      (add_le_add_left h1 _)
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hfin⟩) h2
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin, ENNReal.toReal_ofReal h0] at h3
  have h1 := key x x'
  have h2 := key x' x
  simp only [dist_comm (x' _)] at h2
  rw [abs_le]
  constructor <;> linarith

/-- The distance to a fixed measure is a continuous function of the configuration. -/
theorem continuous_wasserstein_empiricalMeasure (ν : Measure X) [IsProbabilityMeasure ν] :
    Continuous fun x : Fin N → X ↦ (wasserstein (empiricalMeasure x) ν).toReal := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact continuous_of_const fun x y ↦ by rw [Subsingleton.elim x y]
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x x' ↦ ?_).continuous
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  refine (abs_wasserstein_sub_le_sum ν hN x x').trans ?_
  have h : ∑ i, dist (x i) (x' i) ≤ N * dist x x' :=
    (Finset.sum_le_sum fun i _ ↦ dist_le_pi_dist x x' i).trans_eq (by simp)
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [inv_mul_cancel_left₀ (by positivity)]

/-- If one of the `N` points moves, the distance to a fixed measure changes at most `diam X / N`.
This is the Lipschitz property of the functional `f(σ) = n W(σ / n, ν)` of p. 386. -/
theorem abs_wasserstein_update_sub_le (ν : Measure X) [IsProbabilityMeasure ν]
    (x : Fin N → X) (i : Fin N) (y : X) :
    |(wasserstein (empiricalMeasure x) ν).toReal -
      (wasserstein (empiricalMeasure (Function.update x i y)) ν).toReal| ≤
        diam (univ : Set X) / N := by
  refine (abs_wasserstein_sub_le_sum ν i.pos x _).trans ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Function.update_of_ne hj, dist_self])
    (by simp), Function.update_self, div_eq_inv_mul]
  gcongr
  exact dist_le_diam_of_mem isCompact_univ.isBounded trivial trivial

/-- The functional `f(σ) = n W(σ / n, ν)` of p. 386 on configurations of any number of points: when
a point is added it changes at most `diam X`. (The paper takes the constant `1`.) -/
theorem abs_mul_wasserstein_cons_sub_le (ν : Measure X) [IsProbabilityMeasure ν] (hN : 0 < N)
    (x : Fin N → X) (y : X) :
    |((N + 1 : ℕ) : ℝ) * (wasserstein (empiricalMeasure (Fin.cons y x : Fin (N + 1) → X)) ν).toReal
      - N * (wasserstein (empiricalMeasure x) ν).toReal| ≤ diam (univ : Set X) := by
  set D := diam (univ : Set X)
  have hN1 : 0 < N + 1 := N.succ_pos
  set z : Fin (N + 1) → X := Fin.cons y x with hz
  have := isProbabilityMeasure_empiricalMeasure hN x
  have := isProbabilityMeasure_empiricalMeasure hN1 z
  set A := (wasserstein (empiricalMeasure z) ν).toReal with hA
  set B := (wasserstein (empiricalMeasure x) ν).toReal
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1r : (0 : ℝ) < (N + 1 : ℕ) := by exact_mod_cast hN1
  have hfin : ∀ κ : Measure X, [IsProbabilityMeasure κ] → wasserstein κ ν ≠ ⊤ := fun κ _ ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top wasserstein_le_diam
  have hle : ∀ κ : Measure X, [IsProbabilityMeasure κ] → ∀ f : X → ℝ, LipschitzWith 1 f →
      ∫ t, f t ∂κ - ∫ t, f t ∂ν ≤ (wasserstein κ ν).toReal := fun κ _ f hf ↦
    (ENNReal.ofReal_le_iff_le_toReal (hfin κ)).1
      (FM.ofReal_integral_sub_le_wasserstein hf)
  -- the contribution of the new point
  have hnew : ∀ f : X → ℝ, LipschitzWith 1 f → |f y - ∫ t, f t ∂ν| ≤ D := by
    intro f hf
    have hi : Integrable f ν := hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have h1 : ∫ t, (f y - f t) ∂ν = f y - ∫ t, f t ∂ν := by
      rw [integral_sub (integrable_const _) hi]
      simp
    rw [← h1, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := D) (ae_of_all _ fun t ↦ ?_)).trans
      (by simp)
    refine (hf.dist_le_mul y t).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact dist_le_diam_of_mem isCompact_univ.isBounded trivial trivial
  have hsum : ∀ f : X → ℝ, LipschitzWith 1 f →
      ((N + 1 : ℕ) : ℝ) * (∫ t, f t ∂empiricalMeasure z - ∫ t, f t ∂ν) =
        N * (∫ t, f t ∂empiricalMeasure x - ∫ t, f t ∂ν) + (f y - ∫ t, f t ∂ν) := by
    intro f hf
    rw [integral_empiricalMeasure hf.continuous, integral_empiricalMeasure hf.continuous,
      mul_sub, mul_sub, mul_inv_cancel_left₀ hN1r.ne', mul_inv_cancel_left₀ hNr.ne',
      Fin.sum_univ_succ]
    simp only [hz, Fin.cons_zero, Fin.cons_succ, Nat.cast_add, Nat.cast_one]
    ring
  have h1 : A ≤ (N * B + D) / (N + 1 : ℕ) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (wasserstein_le_of_forall fun f hf ↦ ?_)
    rw [le_div_iff₀' hN1r, hsum f hf]
    exact add_le_add (mul_le_mul_of_nonneg_left (hle _ f hf) hNr.le)
      ((le_abs_self _).trans (hnew f hf))
  have h2 : B ≤ (((N + 1 : ℕ) : ℝ) * A + D) / N := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (wasserstein_le_of_forall fun f hf ↦ ?_)
    rw [le_div_iff₀' hNr]
    have h3 := mul_le_mul_of_nonneg_left (hle (empiricalMeasure z) f hf) hN1r.le
    rw [hsum f hf, ← hA] at h3
    have h4 := (abs_le.1 (hnew f hf)).1
    linarith
  rw [le_div_iff₀' hN1r] at h1
  rw [le_div_iff₀' hNr] at h2
  rw [abs_le]
  constructor <;> linarith

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- The transport estimate of p. 384: the complex measure `p = ∑ⱼ w j(x) dV(x) ⊗ δ_{xⱼ}(y)` has
marginals `g dV` and `N⁻¹ ∑ δ_{xⱼ}`. -/
theorem wasserstein_empiricalMeasure_le {V : Measure X} (hN : 0 < N)
    (x : Fin N → X) {w : Fin N → X → ℂ} {g : X → ℝ} (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y)
    (hw : ∀ j, Integrable (w j) V) (h1 : ∀ j, ∫ y, w j y ∂V = (N : ℂ)⁻¹)
    (h2 : ∀ y, ∑ j, w j y = (g y : ℂ)) :
    wasserstein (empiricalMeasure x) (V.withDensity fun y ↦ ENNReal.ofReal (g y)) ≤
      ENNReal.ofReal (∑ j, ∫ y, dist y (x j) * ‖w j y‖ ∂V) := by
  have := isProbabilityMeasure_empiricalMeasure hN x
  have hsumw : (fun y ↦ ∑ j, w j y) = fun y ↦ (g y : ℂ) := funext h2
  have hgi : Integrable g V := by
    have h : Integrable (fun y ↦ (g y : ℂ)) V :=
      hsumw ▸ integrable_finsetSum _ fun j _ ↦ hw j
    simpa using h.re
  have hg1 : ∫ y, g y ∂V = 1 := by
    have h : ∫ y, (g y : ℂ) ∂V = 1 := by
      rw [← hsumw, integral_finsetSum _ fun j _ ↦ hw j]
      simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (by exact_mod_cast hN.ne')
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  have : IsProbabilityMeasure (V.withDensity fun y ↦ ENNReal.ofReal (g y)) := by
    constructor
    rw [withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0), hg1, ENNReal.ofReal_one]
  refine wasserstein_le_of_forall fun f hf ↦ ?_
  have hfc := hf.continuous
  obtain ⟨M, hM⟩ := (isCompact_range hfc.norm).bddAbove
  have hfw : ∀ j, Integrable (fun y ↦ (f y : ℂ) * w j y) V := fun j ↦
    (hw j).bdd_mul (c := M) (Complex.continuous_ofReal.comp hfc).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by simpa using hM ⟨y, rfl⟩)
  have hμ : ∫ y, f y ∂empiricalMeasure x = (∑ j, (f (x j) : ℂ) * ∫ y, w j y ∂V).re := by
    simp only [h1]
    rw [integral_empiricalMeasure hfc, ← Finset.sum_mul, ← Complex.ofReal_sum,
      ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re,
      mul_comm]
  have hν : ∫ y, f y ∂(V.withDensity fun y ↦ ENNReal.ofReal (g y)) =
      (∑ j, ∫ y, (f y : ℂ) * w j y ∂V).re := by
    rw [← integral_finsetSum _ fun j _ ↦ hfw j]
    simp only [← Finset.mul_sum, h2, ← Complex.ofReal_mul]
    rw [integral_complex_ofReal, Complex.ofReal_re,
      integral_withDensity_eq_integral_toReal_smul hg.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [ENNReal.toReal_ofReal (hg0 y), smul_eq_mul, mul_comm]
  rw [hμ, hν, ← Complex.sub_re, ← Finset.sum_sub_distrib]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  rw [← integral_const_mul, ← integral_sub ((hw j).const_mul _) (hfw j)]
  have hdc : Continuous fun y ↦ dist y (x j) := continuous_id.dist continuous_const
  have hdw : Integrable (fun y ↦ dist y (x j) * ‖w j y‖) V := by
    obtain ⟨D, hD⟩ := (isCompact_range hdc).bddAbove
    exact (hw j).norm.bdd_mul (c := D) hdc.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg dist_nonneg]
        exact hD ⟨y, rfl⟩)
  refine norm_integral_le_of_norm_le hdw (ae_of_all _ fun y ↦ ?_)
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm, dist_comm y]
  gcongr
  simpa using hf.dist_le_mul (x j) y

end BetaEnsembles
