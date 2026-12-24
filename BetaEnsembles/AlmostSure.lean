/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Determinantal
public import BetaEnsembles.Transport
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# Almost sure convergence (Section 3)

Concentration of the distance `W(μ_k, ν)` and the lemma of Borel and Cantelli.

## Implementation notes

The theorem of Pemantle and Peres is proved in `Concentration.lean` for an orthonormal family of
measurable functions. A space of sections `IsSectionSpace H` only makes the products `s conj t`
continuous, so `exists_orthonormalFamily` multiplies an orthonormal basis by a phase at each point;
the law of the ensemble does not change.

NOTEBOOK: the last display of the proof of Corollary 3.1 (p. 386) has `√αₖ`; `αₖ` is meant. The
exponent `2` of `k⁻²` needs a large constant in front of `αₖ`; it is not the constant of
Theorem 1.2.
-/

public section

open MeasureTheory Metric Set Module Filter
open scoped ComplexConjugate ENNReal Topology

namespace BetaEnsembles

open FM (IsSectionSpace wasserstein)

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A space of sections has an orthonormal family of measurable functions that gives the same
moduli of the determinants as a basis: at each point the functions of an orthonormal basis are
multiplied by the phase of the conjugate of the first one that does not vanish. -/
private lemma exists_orthonormalFamily {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure]
    {H : Submodule ℂ (X → ℂ)} (hH : IsSectionSpace H) :
    ∃ (b : Basis (Fin (finrank ℂ H)) ℂ H) (ψ : Fin (finrank ℂ H) → X → ℂ),
      IsOrthonormalFamily V ψ ∧ ∀ x : Fin (finrank ℂ H) → X,
        ‖(evalMatrix ψ x).det‖ = ‖(evalMatrix (fun i ↦ (b i : X → ℂ)) x).det‖ := by
  classical
  obtain ⟨b, hb⟩ := FM.exists_isONB (V := V) hH
  set φ : Fin (finrank ℂ H) → X → ℂ := fun i ↦ (b i : X → ℂ) with hφ
  have hcont : ∀ i j, Continuous fun x ↦ φ i x * conj (φ j x) := fun i j ↦
    hH.continuous_mul_conj _ (b i).property _ (b j).property
  have hnorm : ∀ i, Continuous fun x ↦ ‖φ i x‖ := fun i ↦ hH.continuous_norm (b i).property
  set A : Fin (finrank ℂ H) → Set X := fun m ↦ {x | φ m x ≠ 0 ∧ ∀ l < m, φ l x = 0} with hA
  have hAm : ∀ m, MeasurableSet (A m) := fun m ↦ by
    have h0 : ∀ l, MeasurableSet {x | φ l x = 0} := fun l ↦ by
      have : {x | φ l x = 0} = {x | ‖φ l x‖ = 0} := by simp
      rw [this]
      exact (isClosed_eq (hnorm l) continuous_const).measurableSet
    have : A m = {x | φ m x = 0}ᶜ ∩ ⋂ l, ⋂ _ : l < m, {x | φ l x = 0} := by
      ext x
      simp [hA]
    rw [this]
    exact (h0 m).compl.inter (.iInter fun l ↦ .iInter fun _ ↦ h0 l)
  set ψ : Fin (finrank ℂ H) → X → ℂ := fun i x ↦
    ∑ m, (A m).indicator (fun y ↦ φ i y * conj (φ m y) * ((‖φ m y‖ : ℂ))⁻¹) x with hψ
  have hψm : ∀ i, Measurable (ψ i) := fun i ↦ Finset.measurable_fun_sum _ fun m _ ↦
    ((hcont i m).measurable.mul
      (Complex.continuous_ofReal.comp (hnorm m)).measurable.inv).indicator (hAm m)
  have hphase : ∀ x, ∃ g : ℂ, ‖g‖ = 1 ∧ ∀ i, ψ i x = φ i x * g := fun x ↦ by
    by_cases hx : ∃ m, φ m x ≠ 0
    swap
    · push Not at hx
      refine ⟨1, norm_one, fun i ↦ ?_⟩
      simp [hψ, hx, Set.indicator_apply]
    set m := Fin.find (fun m ↦ φ m x ≠ 0) hx
    have hm : φ m x ≠ 0 := Fin.find_spec (p := fun m ↦ φ m x ≠ 0) hx
    have hmA : x ∈ A m := ⟨hm, fun l hl ↦ not_not.1 (Fin.find_min (p := fun m ↦ φ m x ≠ 0) hx hl)⟩
    have huniq : ∀ l, x ∈ A l → l = m := fun l hl ↦ by
      rcases lt_trichotomy l m with h | h | h
      · exact absurd (hmA.2 l h) hl.1
      · exact h
      · exact absurd (hl.2 m h) hm
    refine ⟨conj (φ m x) * ((‖φ m x‖ : ℂ))⁻¹, by simp [hm], fun i ↦ ?_⟩
    simp only [hψ]
    rw [Finset.sum_eq_single m (fun l _ hl ↦ indicator_of_notMem (fun h ↦ hl (huniq l h)) _)
      (by simp), indicator_of_mem hmA, mul_assoc]
  choose g hg1 hg using hphase
  have hprod : ∀ i j x, ψ i x * conj (ψ j x) = φ i x * conj (φ j x) := fun i j x ↦ by
    rw [hg, hg, map_mul, mul_mul_mul_comm, Complex.mul_conj', hg1]
    simp
  refine ⟨b, ψ, ⟨hψm, fun i ↦ ?_, fun i j ↦ ?_⟩, fun x ↦ ?_⟩
  · obtain ⟨M, hM⟩ := (isCompact_range (hnorm i)).bddAbove
    refine MemLp.of_bound (hψm i).aestronglyMeasurable M (ae_of_all _ fun x ↦ ?_)
    rw [hg, norm_mul, hg1, mul_one]
    exact hM ⟨x, rfl⟩
  · simp_rw [hprod]
    exact hb i j
  · have : evalMatrix ψ x = evalMatrix φ x * Matrix.diagonal fun j ↦ g (x j) := by
      ext i j
      rw [Matrix.mul_diagonal]
      exact hg (x j) i
    rw [this, Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_prod]
    simp [hg1, hφ]

/-- The tail of the distance `W(μ, ν)` for `N` points of a determinantal ensemble (p. 386). Here
`D` is a bound of the diameter. -/
theorem measureReal_wasserstein_le {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure]
    {H : Submodule ℂ (X → ℂ)} (hH : IsSectionSpace H) {N : ℕ} (b : Basis (Fin N) ℂ H)
    (ν : Measure X) [IsProbabilityMeasure ν] {D : ℝ} (hdiam : diam (univ : Set X) ≤ D)
    {a : ℝ} (ha : 0 ≤ a) :
    (betaEnsemble V (fun i ↦ (b i : X → ℂ)) 2).real
      {x | a ≤ (wasserstein (empiricalMeasure x) ν).toReal -
        ∫ y, (wasserstein (empiricalMeasure y) ν).toReal
          ∂(betaEnsemble V (fun i ↦ (b i : X → ℂ)) 2)} ≤ Real.exp (-(N * a ^ 2) / (2 * D ^ 2)) := by
  have := isProbabilityMeasure_betaEnsemble (V := V) hH b (β := 2) two_pos
  rcases (diam_nonneg.trans hdiam).eq_or_lt with hD | hD
  · simp [← hD]
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  obtain rfl : N = finrank ℂ H := by rw [finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨b', ψ, hψ, hdet⟩ := exists_orthonormalFamily (V := V) hH
  have hlaw : betaEnsemble V (fun i ↦ (b i : X → ℂ)) 2 = betaEnsemble V ψ 2 := by
    rw [betaEnsemble_basis_eq b b']
    simp only [betaEnsemble, weightMeasure, hdet]
  set f : (Fin (finrank ℂ H) → X) → ℝ := fun x ↦ (wasserstein (empiricalMeasure x) ν).toReal
  have hf : IsSwapLipschitz f (D / finrank ℂ H) :=
    ⟨fun x σ ↦ by simp only [f, empiricalMeasure_comp_perm], fun x i y ↦
      (abs_wasserstein_update_sub_le ν x i y).trans
        (div_le_div_of_nonneg_right hdiam (Nat.cast_nonneg _))⟩
  rw [hlaw]
  refine (measureReal_betaEnsemble_two_le hψ
    (continuous_wasserstein_empiricalMeasure ν).measurable hf ha).trans_eq ?_
  have : (finrank ℂ H : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  congr 1
  field_simp

/-- The bound of the tail at level `k ≥ 1` with `a = B α / √k`, where `B = 2 D / √c` and
`α = √(log k)` if `n = 1`, `α = 1` otherwise: it is at most `k⁻²`. -/
private lemma exp_neg_le_inv_sq {n k : ℕ} (hn : 1 ≤ n) {c D N : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hk : 1 ≤ k) (hlog : 1 ≤ Real.log k) (hN : c * (k : ℝ) ^ n ≤ N) :
    Real.exp (-(N * (2 * D / √c * (if n = 1 then √(Real.log k) else 1) / √k) ^ 2) / (2 * D ^ 2))
      ≤ 1 / (k : ℝ) ^ 2 := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  set α : ℝ := if n = 1 then √(Real.log k) else 1 with hα
  set a := 2 * D / √c * α / √k with ha
  have hmain : 2 * Real.log k ≤ N * a ^ 2 / (2 * D ^ 2) := by
    have h1 : c * (k : ℝ) ^ n * a ^ 2 / (2 * D ^ 2) = 2 * ((k : ℝ) ^ n / k * α ^ 2) := by
      simp only [ha, div_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hkr.le]
      field_simp
    have h2 : Real.log k ≤ (k : ℝ) ^ n / k * α ^ 2 := by
      simp only [hα]
      split_ifs with h
      · rw [h, pow_one, div_self hkr.ne', one_mul, Real.sq_sqrt (zero_le_one.trans hlog)]
      · rw [one_pow, mul_one, le_div_iff₀ hkr]
        calc Real.log k * k ≤ k * k :=
              mul_le_mul_of_nonneg_right (Real.log_le_self hkr.le) hkr.le
          _ = (k : ℝ) ^ 2 := (sq _).symm
          _ ≤ (k : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hk) (by omega)
    calc 2 * Real.log k ≤ c * (k : ℝ) ^ n * a ^ 2 / (2 * D ^ 2) := by rw [h1]; linarith
      _ ≤ _ := by gcongr
  calc Real.exp (-(N * a ^ 2) / (2 * D ^ 2)) ≤ Real.exp (-(2 * Real.log k)) := by
        rw [neg_div]
        exact Real.exp_le_exp.2 (neg_le_neg hmain)
    _ = 1 / (k : ℝ) ^ 2 := by
        rw [Real.exp_neg, one_div, show (2 : ℝ) * Real.log k = Real.log k + Real.log k by ring,
          Real.exp_add, Real.exp_log hkr, sq]

/-- **Corollary 3.1 for a sequence of ensembles.** `N k` is the number of points and `P k` the law
at level `k`; the hypotheses are the expected value of Theorem 1.2 and the concentration. No
independence between the levels is needed. The measure `Q` is a probability by `hlaw`. -/
theorem ae_eventually_wasserstein_le {N : ℕ → ℕ} (P : ∀ k, Measure (Fin (N k) → X))
    [∀ k, IsProbabilityMeasure (P k)] (ν : Measure X) [IsProbabilityMeasure ν] {n : ℕ} (hn : 1 ≤ n)
    {A c D : ℝ} (hc : 0 < c) (hD : 0 < D) {k₀ : ℕ}
    (hN : ∀ k ≥ k₀, c * (k : ℝ) ^ n ≤ N k)
    (hmean : ∀ k ≥ k₀, ∫⁻ x, wasserstein (empiricalMeasure x) ν ∂(P k) ≤ ENNReal.ofReal (A / √k))
    (htail : ∀ k ≥ k₀, ∀ a : ℝ, 0 ≤ a → (P k).real
      {x | a ≤ (wasserstein (empiricalMeasure x) ν).toReal -
        ∫ y, (wasserstein (empiricalMeasure y) ν).toReal ∂(P k)} ≤
          Real.exp (-(N k * a ^ 2) / (2 * D ^ 2)))
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {x : ∀ k, Ω → Fin (N k) → X} (hx : ∀ k, AEMeasurable (x k) Q)
    (hlaw : ∀ k, Q.map (x k) = P k) :
    ∃ C : ℝ, ∀ᵐ ω ∂Q, ∀ᶠ k : ℕ in atTop, wasserstein (empiricalMeasure (x k ω)) ν ≤
      ENNReal.ofReal (if n = 1 then C * √(Real.log k) / √k else C / √k) := by
  set B := 2 * D / √c
  have hB0 : 0 < B := by positivity
  set α : ℕ → ℝ := fun k ↦ if n = 1 then √(Real.log k) else 1 with hα
  set a : ℕ → ℝ := fun k ↦ B * α k / √k with ha
  set f : ∀ k, (Fin (N k) → X) → ℝ := fun k x ↦ (wasserstein (empiricalMeasure x) ν).toReal
  set S : ∀ k, Set (Fin (N k) → X) := fun k ↦ {x | a k ≤ f k x - ∫ y, f k y ∂(P k)}
  set K := max k₀ 3
  have hfm : ∀ k, Measurable (f k) := fun k ↦
    (continuous_wasserstein_empiricalMeasure ν).measurable
  have hlog : ∀ k, K ≤ k → 1 ≤ Real.log k := fun k hk ↦ by
    have h3 : (3 : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact Real.exp_one_lt_three.le.trans h3
  have hα0 : ∀ k, 0 ≤ α k := fun k ↦ by
    simp only [hα]
    split_ifs <;> positivity
  have hα1 : ∀ k, K ≤ k → 1 ≤ α k := fun k hk ↦ by
    simp only [hα]
    split_ifs
    exacts [Real.one_le_sqrt.2 (hlog k hk), le_rfl]
  have htailk : ∀ k, K ≤ k → (P k).real (S k) ≤ 1 / (k : ℝ) ^ 2 := fun k hk ↦ by
    have hk0 : k₀ ≤ k := (le_max_left _ _).trans hk
    have hk3 : 3 ≤ k := (le_max_right _ _).trans hk
    have hak : 0 ≤ a k := div_nonneg (mul_nonneg hB0.le (hα0 k)) (Real.sqrt_nonneg _)
    refine (htail k hk0 (a k) hak).trans ?_
    exact exp_neg_le_inv_sq hn hc hD (by omega) (hlog k hk) (hN k hk0)
  set E : ℕ → Set Ω := fun k ↦ if K ≤ k then x k ⁻¹' S k else ∅
  have hE : ∀ k, Q (E k) ≤ ENNReal.ofReal (1 / (k : ℝ) ^ 2) := fun k ↦ by
    simp only [E]
    split_ifs with hk
    swap
    · simp
    have hS : MeasurableSet (S k) := measurableSet_le measurable_const ((hfm k).sub_const _)
    rw [← Measure.map_apply_of_aemeasurable (hx k) hS, hlaw k, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (htailk k hk)
  have hsum : ∑' k, Q (E k) ≠ ⊤ :=
    ne_top_of_le_ne_top (Real.summable_one_div_nat_pow.2 one_lt_two).tsum_ofReal_ne_top
      (tsum_le_tsum hE)
  refine ⟨|A| + B, ?_⟩
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, eventually_ge_atTop K] with k hk hkK
  have hk0 : k₀ ≤ k := (le_max_left _ _).trans hkK
  have hkr : (0 : ℝ) < k := by
    exact_mod_cast (show 0 < k from lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hkK))
  have hsq : (0 : ℝ) < √k := Real.sqrt_pos.2 hkr
  have hNk : 0 < N k := by
    exact_mod_cast lt_of_lt_of_le (mul_pos hc (pow_pos hkr n)) (hN k hk0)
  have hfin : ∀ y : Fin (N k) → X, wasserstein (empiricalMeasure y) ν ≠ ⊤ := fun y ↦ by
    have := isProbabilityMeasure_empiricalMeasure hNk y
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top wasserstein_le_diam
  have hEf : ∫ y, f k y ∂(P k) ≤ max A 0 / √k := by
    have h0 : 0 ≤ max A 0 / √(k : ℝ) := div_nonneg (le_max_right _ _) hsq.le
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
      (hfm k).aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal h0 ?_
    simp only [ENNReal.ofReal_toReal (hfin _)]
    exact (hmean k hk0).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_max_left _ _) hsq.le))
  have hlt : f k (x k ω) - ∫ y, f k y ∂(P k) < a k := by
    simp only [E, ite_eq_left hkK] at hk
    exact not_le.1 hk
  have hfle : f k (x k ω) ≤ (|A| + B) * α k / √k := by
    have h1 : max A 0 ≤ |A| * α k :=
      (max_le (le_abs_self A) (abs_nonneg A)).trans
        (le_mul_of_one_le_right (abs_nonneg A) (hα1 k hkK))
    have h2 : (|A| + B) * α k / √k = |A| * α k / √k + a k := by
      simp only [ha]; ring
    have h3 := div_le_div_of_nonneg_right h1 hsq.le
    linarith
  rw [← ENNReal.ofReal_toReal (hfin (x k ω))]
  refine ENNReal.ofReal_le_ofReal (hfle.trans_eq ?_)
  simp only [hα]
  split_ifs
  · rfl
  · rw [mul_one]

end BetaEnsembles
