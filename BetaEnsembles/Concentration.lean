/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Defs
public import BetaEnsembles.Domination
import TauCeti.MeasureTheory.Integral.Determinant.Andreief
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# The theorem of Pemantle and Peres (p. 386)

Concentration of Lipschitz functionals of a determinantal process of `N` points. The law is the
`β`-ensemble with `β = 2` of an orthonormal family `φ₁, …, φ_N` of `L²(μ)`: a determinantal process
with exactly `N` points has the kernel of a projection of rank `N`.

The exponential moments are bounded by induction on the number of points: the first point is
integrated with Hoeffding's lemma, by `abs_condMean_sub_le`. For homogeneous processes this gives
`exp (-a² / (8 N))`, better than the bound `3 exp (-a² / (16 (a + 2 N)))` quoted in the paper.

## Implementation notes

The induction step eliminates the first point by row operations (`sqDet_cons`): if `v x i₀ ≠ 0`,
the density given `x₀ = x` is `‖v x i₀‖²` times the density of the vectors
`v z i - (v x i / v x i₀) v z i₀`, `i ≠ i₀`.
-/

@[expose] public noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped ComplexConjugate ENNReal

namespace BetaEnsembles

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Fubini for the first point of a configuration. -/
private theorem integral_pi_cons [SigmaFinite μ] {m : ℕ} {F : (Fin (m + 1) → X) → ℝ}
    (hF : Integrable F (Measure.pi fun _ ↦ μ)) :
    Integrable (fun p : X × (Fin m → X) ↦ F (Fin.cons p.1 p.2))
        (μ.prod (Measure.pi fun _ ↦ μ)) ∧
      ∫ x, F x ∂(Measure.pi fun _ ↦ μ) =
        ∫ x, ∫ y, F (Fin.cons x y) ∂(Measure.pi fun _ ↦ μ) ∂μ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).symm
  have he : ∀ p : X × (Fin m → X),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) 0).symm p = Fin.cons p.1 p.2 :=
    fun p ↦ by simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hi := (h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  simp only [Function.comp_def, he] at hi
  refine ⟨hi, ?_⟩
  rw [← h.integral_comp' F]
  simp only [he]
  exact integral_prod _ hi

/-- Elimination of the first point: if `v x i₀ ≠ 0`, the density given `x₀ = x` is again the
density of a determinantal ensemble. -/
private theorem sqDet_cons {Y : Type*} {m : ℕ} (v : Y → Fin (m + 1) → ℂ) (x : Y)
    {i₀ : Fin (m + 1)} (h0 : v x i₀ ≠ 0) (y : Fin m → Y) :
    sqDet v (Fin.cons x y : Fin (m + 1) → Y) = ‖v x i₀‖ ^ 2 *
      sqDet (fun z i ↦ v z (i₀.succAbove i) - v x (i₀.succAbove i) / v x i₀ * v z i₀) y := by
  set A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of fun i j ↦ v ((Fin.cons x y : Fin (m + 1) → Y) j) i
  set r : Fin (m + 1) → ℂ := fun i ↦ if i = i₀ then 0 else v x i / v x i₀
  set B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i j ↦ A i j - r i * A i₀ j
  have hAB : A.det = B.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const r i₀ (by simp [r])
      fun i j ↦ by simp [B, r]
  have hB0 : ∀ i, i ≠ i₀ → B i 0 = 0 := fun i hi ↦ by
    simp [B, A, r, hi, h0]
  have hBi : B i₀ 0 = v x i₀ := by simp [B, A, r]
  have hsub : B.submatrix i₀.succAbove Fin.succ = Matrix.of fun i j ↦
      v (y j) (i₀.succAbove i) - v x (i₀.succAbove i) / v x i₀ * v (y j) i₀ := by
    ext i j
    simp [B, A, r, Fin.succAbove_ne]
  have hdet : B.det = (-1) ^ (i₀ : ℕ) * v x i₀ * (B.submatrix i₀.succAbove Fin.succ).det := by
    rw [Matrix.det_succ_column_zero, Finset.sum_eq_single i₀, hBi]
    · exact fun i _ hi ↦ by rw [hB0 i hi]; ring
    · simp
  change ‖A.det‖ ^ 2 = _
  rw [hAB, hdet, hsub, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    mul_pow]
  rfl

/-- **Hoeffding's lemma** for a density `J` with respect to `μ` and a function that takes its values
in an interval of length `2 c` where `J` does not vanish. -/
private theorem integral_mul_exp_le [IsFiniteMeasure μ] {J g : X → ℝ} (hJm : Measurable J)
    (hJ0 : ∀ x, 0 ≤ J x) (hJ : Integrable J μ) (hgm : Measurable g) {c : ℝ}
    (hg : ∀ x y, J x ≠ 0 → J y ≠ 0 → |g x - g y| ≤ 2 * c) (hc : 0 ≤ c) (t : ℝ) :
    ∫ x, J x * Real.exp (t * g x) ∂μ ≤ (∫ x, J x ∂μ) *
      Real.exp (t * ((∫ x, J x * g x ∂μ) / ∫ x, J x ∂μ) + c ^ 2 * t ^ 2 / 2) := by
  set Z := ∫ x, J x ∂μ with hZ
  rcases (integral_nonneg hJ0 : 0 ≤ Z).eq_or_lt with h0 | hZ0
  · have hae := (integral_eq_zero_iff_of_nonneg hJ0 hJ).1 h0.symm
    rw [show Z = 0 from h0.symm, zero_mul]
    refine (integral_eq_zero_of_ae ?_).le
    filter_upwards [hae] with x hx
    simp [show J x = 0 from hx]
  set ρ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (J x / Z)
  have hρm : Measurable ρ := (hJm.div_const _).ennreal_ofReal
  set P := μ.withDensity ρ
  have hint : ∀ h : X → ℝ, ∫ x, h x ∂P = (∫ x, J x * h x ∂μ) / Z := by
    intro h
    rw [integral_withDensity_eq_integral_toReal_smul hρm
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [ρ, smul_eq_mul, div_eq_mul_inv]
    rw [ENNReal.toReal_ofReal (mul_nonneg (hJ0 x) (inv_nonneg.2 hZ0.le))]
    ring
  have : IsProbabilityMeasure P := by
    constructor
    rw [withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hJ.div_const _)
        (ae_of_all _ fun x ↦ div_nonneg (hJ0 x) hZ0.le), integral_div, ← hZ, div_self hZ0.ne',
      ENNReal.ofReal_one]
  -- `g` takes its values in an interval
  have hne : (g '' {x | J x ≠ 0}).Nonempty := by
    by_contra h
    refine hZ0.ne' (integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_))
    by_contra hx
    exact h ⟨g x, x, hx, rfl⟩
  have hbdd : BddBelow (g '' {x | J x ≠ 0}) := by
    obtain ⟨-, a, ha, rfl⟩ := hne
    refine ⟨g a - 2 * c, ?_⟩
    rintro - ⟨b, hb, rfl⟩
    linarith [(abs_le.1 (hg a b ha hb)).2]
  set I := sInf (g '' {x | J x ≠ 0})
  have hmem : ∀ᵐ x ∂P, g x ∈ Icc I (I + 2 * c) := by
    refine (ae_withDensity_iff hρm).2 (ae_of_all _ fun x hx ↦ ?_)
    have hx' : J x ≠ 0 := fun h ↦ hx (by simp [ρ, h])
    refine ⟨csInf_le hbdd ⟨x, hx', rfl⟩, ?_⟩
    have : g x - 2 * c ≤ I := le_csInf hne <| by
      rintro - ⟨b, hb, rfl⟩
      linarith [(abs_le.1 (hg x b hx' hb)).2]
    linarith
  have h := (hasSubgaussianMGF_of_mem_Icc hgm.aemeasurable hmem).mgf_le t
  rw [add_sub_cancel_left, hint g] at h
  set E := (∫ x, J x * g x ∂μ) / Z
  have hc2 : ((((‖2 * c‖₊ / 2) ^ 2 : NNReal)) : ℝ) = c ^ 2 := by
    rw [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_of_nonneg (by positivity)]
    push_cast
    ring
  rw [hc2, mgf, hint] at h
  have hsplit : ∫ x, J x * Real.exp (t * (g x - E)) ∂μ =
      (∫ x, J x * Real.exp (t * g x) ∂μ) * Real.exp (-(t * E)) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [hsplit, div_le_iff₀ hZ0, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at h
  refine h.trans_eq ?_
  rw [Real.exp_add]
  ring

/-- The mass and the mean given the first point are measurable. -/
private theorem measurable_condMass_condMean [IsFiniteMeasure μ] {m : ℕ}
    {v : X → Fin (m + 1) → ℂ} (hv : Measurable v) {f : (Fin (m + 1) → X) → ℝ}
    (hfm : Measurable f) : Measurable (condMass μ v) ∧ Measurable (condMean μ v f) := by
  have hcons : Measurable fun p : X × (Fin m → X) ↦ (Fin.cons p.1 p.2 : Fin (m + 1) → X) :=
    .of_eval fun i ↦ by
      cases i using Fin.cases with
      | zero => exact measurable_fst
      | succ i => exact measurable_snd.eval
  have hJm : Measurable (condMass μ v) :=
    (((measurable_sqDet hv).comp hcons).stronglyMeasurable.integral_prod_right'
      (ν := Measure.pi fun _ : Fin m ↦ μ)).measurable
  refine ⟨hJm, ?_⟩
  exact
    ((((hfm.comp hcons).mul ((measurable_sqDet hv).comp
      hcons)).stronglyMeasurable.integral_prod_right'
        (ν := Measure.pi fun _ : Fin m ↦ μ)).measurable).div hJm

/-- The mass times the mean is the integral, also where the mass vanishes. -/
private theorem condMass_mul_condMean [IsFiniteMeasure μ] {m : ℕ} {v : X → Fin (m + 1) → ℂ}
    (hv : Measurable v) {R : ℝ} (hR : ∀ x i, ‖v x i‖ ≤ R) (f : (Fin (m + 1) → X) → ℝ) (x : X) :
    condMass μ v x * condMean μ v f x = ∫ y : Fin m → X, f (Fin.cons x y) *
      sqDet v (Fin.cons x y : Fin (m + 1) → X) ∂(Measure.pi fun _ ↦ μ) := by
  rcases eq_or_ne (condMass μ v x) 0 with h0 | h0
  · have hy : Integrable (fun y : Fin m → X ↦ sqDet v (Fin.cons x y : Fin (m + 1) → X))
        (Measure.pi fun _ ↦ μ) :=
      .of_bound ((measurable_sqDet hv).comp
        (measurable_cons x measurable_id)).aestronglyMeasurable _
        (ae_of_all _ fun y ↦ norm_sqDet_le hR _)
    have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ sq_nonneg _) hy).1 h0
    rw [h0, zero_mul]
    refine (integral_eq_zero_of_ae ?_).symm
    filter_upwards [hae] with y hy
    rw [show sqDet v (Fin.cons x y : Fin (m + 1) → X) = 0 from hy, mul_zero, Pi.zero_apply]
  · exact mul_div_cancel₀ _ h0

/-- The mean given the first point of a bounded function is bounded. -/
private theorem abs_condMean_le [IsFiniteMeasure μ] {m : ℕ} {v : X → Fin (m + 1) → ℂ}
    (hv : Measurable v) {R : ℝ} (hR : ∀ x i, ‖v x i‖ ≤ R) {f : (Fin (m + 1) → X) → ℝ} {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (x : X) : |condMean μ v f x| ≤ max B 0 := by
  have hJ0 : 0 ≤ condMass μ v x := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_ne (condMass μ v x) 0 with h0 | h0
  · simp [condMean, show condMass μ v x = 0 from h0]
  have hpos := hJ0.lt_of_ne' h0
  refine le_of_mul_le_mul_left ?_ hpos
  rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, condMass_mul_condMean hv hR,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := fun y : Fin m → X ↦ max B 0 *
    sqDet v (Fin.cons x y : Fin (m + 1) → X)) ?_ (ae_of_all _ fun y ↦ ?_)).trans_eq ?_
  · exact (Integrable.of_bound ((measurable_sqDet hv).comp
      (measurable_cons x measurable_id)).aestronglyMeasurable _
      (ae_of_all _ fun y ↦ norm_sqDet_le hR _)).const_mul _
  · have h0 : 0 ≤ sqDet v (Fin.cons x y : Fin (m + 1) → X) := sq_nonneg _
    rw [norm_mul, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right ((hB _).trans (le_max_left _ _)) h0
  · rw [integral_const_mul, mul_comm]
    rfl

/-- The induction step of the bound of the exponential moments: the integral over the other
points, when the first one is `x`. -/
private theorem integral_exp_cons_le [IsFiniteMeasure μ] {m : ℕ} {v : X → Fin (m + 1) → ℂ}
    (hv : Measurable v) {R : ℝ} (hR : ∀ x i, ‖v x i‖ ≤ R) {f : (Fin (m + 1) → X) → ℝ}
    (hfm : Measurable f) {c : ℝ} (hf : IsSwapLipschitz f c) (t : ℝ)
    (ih : ∀ {v' : X → Fin m → ℂ}, Measurable v' → ∀ {R' : ℝ}, (∀ x i, ‖v' x i‖ ≤ R') →
      ∀ {f' : (Fin m → X) → ℝ}, Measurable f' → IsSwapLipschitz f' c →
      ∫ x, Real.exp (t * f' x) * sqDet v' x ∂(Measure.pi fun _ ↦ μ) ≤
        (∫ x, sqDet v' x ∂(Measure.pi fun _ ↦ μ)) *
          Real.exp (t * ((∫ x, f' x * sqDet v' x ∂(Measure.pi fun _ ↦ μ)) /
            ∫ x, sqDet v' x ∂(Measure.pi fun _ ↦ μ)) + m * c ^ 2 * t ^ 2 / 2)) (x : X) :
    ∫ y : Fin m → X, Real.exp (t * f (Fin.cons x y)) *
        sqDet v (Fin.cons x y : Fin (m + 1) → X) ∂(Measure.pi fun _ ↦ μ) ≤
      condMass μ v x * Real.exp (t * condMean μ v f x + m * c ^ 2 * t ^ 2 / 2) := by
    by_cases h0 : ∀ i, v x i = 0
    · have hz : ∀ y : Fin m → X, sqDet v (Fin.cons x y : Fin (m + 1) → X) = 0 := fun y ↦ by
        have : (Matrix.of fun i j ↦ v ((Fin.cons x y : Fin (m + 1) → X) j) i).det = 0 :=
          Matrix.det_eq_zero_of_column_eq_zero 0 fun i ↦ by simp [h0]
        simp [sqDet, this]
      simp [condMass, hz]
    obtain ⟨i₀, hi₀⟩ := not_forall.1 h0
    set v' : X → Fin m → ℂ := fun z i ↦
      v z (i₀.succAbove i) - v x (i₀.succAbove i) / v x i₀ * v z i₀
    have hv' : Measurable v' := .of_eval fun i ↦
      (hv.eval.sub (hv.eval.const_mul _))
    have hR' : ∀ z i, ‖v' z i‖ ≤ R + R / ‖v x i₀‖ * R := by
      intro z i
      have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR x i₀)
      refine (norm_sub_le _ _).trans (add_le_add (hR _ _) ?_)
      rw [norm_mul, norm_div]
      gcongr
      · exact hR _ _
      · exact hR _ _
    have hf' : IsSwapLipschitz (fun y : Fin m → X ↦ f (Fin.cons x y)) c := by
      refine ⟨fun y σ ↦ ?_, fun y i z ↦ ?_⟩
      · have : (Fin.cons x (y ∘ σ) : Fin (m + 1) → X) =
            Fin.cons x y ∘ Equiv.Perm.decomposeFin.symm (0, σ) := by
          funext i
          cases i using Fin.cases <;> simp
        rw [this, hf.comp_perm]
      · rw [Fin.cons_update]
        exact hf.abs_update_sub_le _ _ _
    have h := ih hv' hR' (hfm.comp (measurable_cons x measurable_id)) hf'
    have ha : (0 : ℝ) < ‖v x i₀‖ ^ 2 := by positivity
    have hsq := sqDet_cons v x hi₀
    have hJ : condMass μ v x = ‖v x i₀‖ ^ 2 * ∫ y, sqDet v' y ∂(Measure.pi fun _ ↦ μ) := by
      simp only [condMass, hsq, integral_const_mul, v']
    have hg : condMean μ v f x = (∫ y, f (Fin.cons x y) * sqDet v' y ∂(Measure.pi fun _ ↦ μ)) /
        ∫ y, sqDet v' y ∂(Measure.pi fun _ ↦ μ) := by
      change _ / condMass μ v x = _
      simp only [hJ, hsq, mul_left_comm _ (‖v x i₀‖ ^ 2), integral_const_mul]
      exact mul_div_mul_left _ _ ha.ne'
    simp only [hsq, mul_left_comm _ (‖v x i₀‖ ^ 2), integral_const_mul]
    rw [hJ, hg, mul_assoc]
    exact mul_le_mul_of_nonneg_left h ha.le

/-- Bound of the exponential moments, for bounded generators and a finite measure. -/
theorem integral_exp_mul_sqDet_le [IsFiniteMeasure μ] {m : ℕ} {v : X → Fin m → ℂ}
    (hv : Measurable v) {R : ℝ} (hR : ∀ x i, ‖v x i‖ ≤ R) {f : (Fin m → X) → ℝ}
    (hfm : Measurable f) {c : ℝ} (hf : IsSwapLipschitz f c) (t : ℝ) :
    ∫ x, Real.exp (t * f x) * sqDet v x ∂(Measure.pi fun _ ↦ μ) ≤
      (∫ x, sqDet v x ∂(Measure.pi fun _ ↦ μ)) *
        Real.exp (t * ((∫ x, f x * sqDet v x ∂(Measure.pi fun _ ↦ μ)) /
          ∫ x, sqDet v x ∂(Measure.pi fun _ ↦ μ)) + m * c ^ 2 * t ^ 2 / 2) := by
  induction m generalizing R with
  | zero =>
    have h1 : ∀ x : Fin 0 → X, sqDet v x = 1 := fun x ↦ by simp [sqDet]
    simp [Measure.pi_of_empty (fun _ : Fin 0 ↦ μ) isEmptyElim, h1]
  | succ m ih =>
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x₁⟩⟩
    · simp [Measure.eq_zero_of_isEmpty (Measure.pi fun _ : Fin (m + 1) ↦ μ)]
    have hc : 0 ≤ c := (abs_nonneg _).trans (hf.abs_update_sub_le (fun _ ↦ x₁) 0 x₁)
    obtain ⟨B, hB⟩ := hf.exists_norm_le
    have hD : Integrable (sqDet v) (Measure.pi fun _ ↦ μ) :=
      .of_bound (measurable_sqDet hv).aestronglyMeasurable _ (ae_of_all _ (norm_sqDet_le hR))
    have hfD : Integrable (fun x ↦ f x * sqDet v x) (Measure.pi fun _ ↦ μ) :=
      hD.bdd_mul (c := B) hfm.aestronglyMeasurable (ae_of_all _ hB)
    have heD : Integrable (fun x ↦ Real.exp (t * f x) * sqDet v x) (Measure.pi fun _ ↦ μ) := by
      refine hD.bdd_mul (c := Real.exp (|t| * B)) (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)
    obtain ⟨hJm, hgm⟩ := measurable_condMass_condMean (μ := μ) hv hfm
    set J := condMass μ v
    set g := condMean μ v f
    have inner := integral_exp_cons_le (μ := μ) hv hR hfm hf t ih
    obtain ⟨iD, eD⟩ := integral_pi_cons hD
    obtain ⟨-, efD⟩ := integral_pi_cons hfD
    obtain ⟨ieD, eeD⟩ := integral_pi_cons heD
    have hJi : Integrable J μ := iD.integral_prod_left
    have hJg : ∀ x, J x * g x = ∫ y : Fin m → X, f (Fin.cons x y) *
        sqDet v (Fin.cons x y : Fin (m + 1) → X) ∂(Measure.pi fun _ ↦ μ) :=
      condMass_mul_condMean (μ := μ) hv hR f
    have hgB : ∀ x, |g x| ≤ max B 0 := abs_condMean_le (μ := μ) hv hR hB
    have hJe : Integrable (fun x ↦ J x * Real.exp (t * g x)) μ := by
      refine hJi.mul_bdd (c := Real.exp (|t| * max B 0)) (by fun_prop)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hgB x) (abs_nonneg _)
    have hH := integral_mul_exp_le hJm (fun x ↦ integral_nonneg fun _ ↦ sq_nonneg _) hJi hgm
      (fun x y hx hy ↦ abs_condMean_sub_le hv hR hfm hf hx hy) hc t
    simp only [hJg] at hH
    rw [eeD, eD, efD]
    change _ ≤ (∫ x, J x ∂μ) * _
    calc _ ≤ ∫ x, J x * Real.exp (t * g x) * Real.exp (m * c ^ 2 * t ^ 2 / 2) ∂μ := by
          refine integral_mono ieD.integral_prod_left (hJe.mul_const _) fun x ↦ ?_
          rw [mul_assoc, ← Real.exp_add]
          exact inner x
      _ ≤ _ := by
          rw [integral_mul_const]
          refine (mul_le_mul_of_nonneg_right hH (Real.exp_pos _).le).trans_eq ?_
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          simp only [J, condMass]
          ring

/-- An orthonormal family of `L²(μ)`. -/
structure IsOrthonormalFamily {N : ℕ} (μ : Measure X) (φ : Fin N → X → ℂ) : Prop where
  measurable : ∀ i, Measurable (φ i)
  memLp : ∀ i, MemLp (φ i) 2 μ
  integral_eq : ∀ i j, ∫ x, φ i x * conj (φ j x) ∂μ = if i = j then 1 else 0

variable [SigmaFinite μ] {N : ℕ} {φ : Fin N → X → ℂ}

/-- For an orthonormal family `Z_N(2) = N!`. -/
theorem partitionFunction_two (hφ : IsOrthonormalFamily μ φ) :
    partitionFunction μ φ 2 = N.factorial := by
  have h : ∫ x : Fin N → X, ‖(evalMatrix φ x).det‖ ^ 2 ∂(Measure.pi fun _ ↦ μ) = N.factorial := by
    unfold evalMatrix
    rw [integral_norm_det_sq hφ.memLp hφ.integral_eq, Fintype.card_fin]
  have hi : Integrable (fun x : Fin N → X ↦ ‖(evalMatrix φ x).det‖ ^ 2)
      (Measure.pi fun _ ↦ μ) :=
    .of_integral_ne_zero (by rw [h]; exact_mod_cast N.factorial_ne_zero)
  rw [partitionFunction, weightMeasure, withDensity_apply _ .univ, Measure.restrict_univ]
  simp only [Real.rpow_two]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _), h,
    ENNReal.ofReal_natCast]

/-- A determinantal process of `N` points in a finite measure space with bounded generators: the
change of the measure `μ` to `K(x, x) dμ` does not change the law. -/
theorem exists_bounded_generators (hφ : IsOrthonormalFamily μ φ) :
    ∃ (μ' : Measure X) (v : X → Fin N → ℂ), IsFiniteMeasure μ' ∧ Measurable v ∧
      (∀ x i, ‖v x i‖ ≤ 1) ∧ weightMeasure μ φ 2 =
        (Measure.pi fun _ ↦ μ').withDensity fun x ↦ ENNReal.ofReal (sqDet v x) := by
  set k : X → ℝ := fun x ↦ ∑ i, ‖φ i x‖ ^ 2
  have hk0 : ∀ x, 0 ≤ k x := fun x ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hkm : Measurable k := Finset.measurable_sum _ fun i _ ↦ (hφ.measurable i).norm.pow_const 2
  have hki : Integrable k μ := integrable_finsetSum _ fun i _ ↦
    (hφ.memLp i).integrable_norm_pow two_ne_zero
  set v : X → Fin N → ℂ := fun x i ↦ φ i x / (√(k x) : ℂ)
  have hle : ∀ x i, ‖φ i x‖ ≤ √(k x) := fun x i ↦ Real.le_sqrt_of_sq_le <|
    Finset.single_le_sum (f := fun i ↦ ‖φ i x‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hmul : ∀ x i, φ i x = (√(k x) : ℂ) * v x i := by
    intro x i
    rcases eq_or_ne (√(k x)) 0 with h | h
    · have : φ i x = 0 := norm_le_zero_iff.1 (h ▸ hle x i)
      simp [v, this]
    · simp only [v]
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h)]
  have hv : Measurable v := .of_eval fun i ↦
    (hφ.measurable i).div (Complex.measurable_ofReal.comp hkm.sqrt)
  have : IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (k x)) :=
    isFiniteMeasure_withDensity_ofReal hki.2
  refine ⟨μ.withDensity fun x ↦ ENNReal.ofReal (k x), v, this, hv, fun x i ↦ ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_one_of_le₀ (hle x i) (Real.sqrt_nonneg _)
  have hdet : ∀ x : Fin N → X,
      ‖(evalMatrix φ x).det‖ ^ (2 : ℝ) = (∏ j, k (x j)) * sqDet v x := by
    intro x
    have h : evalMatrix φ x =
        Matrix.of fun i j ↦ (√(k (x j)) : ℂ) * (Matrix.of fun i j ↦ v (x j) i) i j :=
      Matrix.ext fun i j ↦ hmul (x j) i
    rw [Real.rpow_two, h, Matrix.det_mul_row, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hk0 _)]
  have hprod : Measurable fun x : Fin N → X ↦ ∏ j, ENNReal.ofReal (k (x j)) :=
    Finset.measurable_prod _ fun j _ ↦ (hkm.comp (measurable_pi_apply j)).ennreal_ofReal
  rw [TauCeti.pi_withDensity _ fun _ ↦ hkm.ennreal_ofReal,
    ← withDensity_mul _ hprod (measurable_sqDet hv).ennreal_ofReal, weightMeasure]
  congr 1
  funext x
  rw [Pi.mul_apply, hdet, ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ hk0 _),
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ hk0 _]

/-- The `β`-ensemble of an orthonormal family is a probability measure for `β = 2`. -/
private theorem isProbabilityMeasure_betaEnsemble_two (hφ : IsOrthonormalFamily μ φ) :
    IsProbabilityMeasure (betaEnsemble μ φ 2) := by
  have h : weightMeasure μ φ 2 univ = N.factorial := partitionFunction_two hφ
  constructor
  rw [betaEnsemble, normalize, smul_apply, h, smul_eq_mul,
    ENNReal.inv_mul_cancel (by exact_mod_cast N.factorial_ne_zero) (ENNReal.natCast_ne_top _)]

/-- **Pemantle–Peres** for a symmetric function that changes at most `c` when a point moves. -/
theorem measureReal_betaEnsemble_two_le (hφ : IsOrthonormalFamily μ φ) {f : (Fin N → X) → ℝ}
    (hfm : Measurable f) {c : ℝ} (hf : IsSwapLipschitz f c) {a : ℝ} (ha : 0 ≤ a) :
    (betaEnsemble μ φ 2).real {x | a ≤ f x - ∫ y, f y ∂(betaEnsemble μ φ 2)} ≤
      Real.exp (-a ^ 2 / (2 * N * c ^ 2)) := by
  have := isProbabilityMeasure_betaEnsemble_two hφ
  rcases eq_or_ne ((N : ℝ) * c ^ 2) 0 with h0 | h0
  · rw [mul_assoc, h0, mul_zero, div_zero, Real.exp_zero]
    exact measureReal_le_one
  have hNc : 0 < (N : ℝ) * c ^ 2 := lt_of_le_of_ne (by positivity) h0.symm
  set P := betaEnsemble μ φ 2 with hP
  set E := ∫ y, f y ∂P with hE
  set t := a / (N * c ^ 2)
  have ht : 0 ≤ t := div_nonneg ha hNc.le
  obtain ⟨μ', v, hμ', hv, hv1, hw⟩ := exists_bounded_generators hφ
  set ν := Measure.pi fun _ : Fin N ↦ μ'
  have hD0 : ∀ x : Fin N → X, 0 ≤ sqDet v x := fun _ ↦ sq_nonneg _
  have hDi : Integrable (sqDet v) ν :=
    .of_bound (measurable_sqDet hv).aestronglyMeasurable _ (ae_of_all _ (norm_sqDet_le hv1))
  have hZ : ∫ x, sqDet v x ∂ν = N.factorial := by
    have h : weightMeasure μ φ 2 univ = N.factorial := partitionFunction_two hφ
    rw [hw, withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hDi (ae_of_all _ hD0),
      ← ENNReal.ofReal_natCast] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hD0) (Nat.cast_nonneg _)).1 h
  have hint : ∀ h : (Fin N → X) → ℝ,
      ∫ x, h x ∂P = (∫ x, h x * sqDet v x ∂ν) / N.factorial := by
    intro h
    have hZ' : weightMeasure μ φ 2 univ = N.factorial := partitionFunction_two hφ
    rw [hP, betaEnsemble, normalize, integral_smul_measure, hZ', ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul, inv_mul_eq_div, hw,
      integral_withDensity_eq_integral_toReal_smul (measurable_sqDet hv).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [ENNReal.toReal_ofReal (hD0 x), smul_eq_mul, mul_comm]
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hmgf : mgf (fun x ↦ f x - E) P t ≤ Real.exp (N * c ^ 2 * t ^ 2 / 2) := by
    have h := integral_exp_mul_sqDet_le (μ := μ') hv hv1 hfm hf t
    rw [hZ, ← hint f, ← hE] at h
    have hsplit : mgf (fun x ↦ f x - E) P t =
        (∫ x, Real.exp (t * f x) * sqDet v x ∂ν) / N.factorial * Real.exp (-(t * E)) := by
      rw [mgf, ← hint, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [← Real.exp_add]
      ring_nf
    rw [hsplit, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), div_le_iff₀ hfac]
    refine h.trans_eq ?_
    rw [Real.exp_add]
    ring
  obtain ⟨B, hB⟩ := hf.exists_norm_le
  have hexp : Integrable (fun x ↦ Real.exp (t * (f x - E))) P := by
    refine .of_bound (by fun_prop) (Real.exp (t * (B + |E|))) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    refine mul_le_mul_of_nonneg_left ?_ ht
    have h1 := (le_abs_self _).trans (hB x)
    linarith [neg_le_abs E]
  refine (measure_ge_le_exp_mul_mgf a ht hexp).trans ?_
  refine (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  simp only [t]
  field_simp
  ring

open Classical in
/-- A functional of finite configurations is Lipschitz with constant `1` for the distance of total
variation of the counting measures, `#(S \ T) + #(T \ S)`. -/
def IsLipschitzOne (F : Multiset X → ℝ) : Prop :=
  ∀ S T : Multiset X, |F S - F T| ≤ (S - T).card + (T - S).card

omit [MeasurableSpace X] in
/-- The function of a tuple given by a functional of configurations changes at most `2` when one
point moves. -/
private theorem isSwapLipschitz_map {F : Multiset X → ℝ} (hF : IsLipschitzOne F) (N : ℕ) :
    IsSwapLipschitz (fun x : Fin N → X ↦ F (Finset.univ.val.map x)) 2 := by
  classical
  refine ⟨fun x σ ↦ ?_, fun x i y ↦ ?_⟩
  · rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  set R := (Finset.univ.val.erase i).map x
  have h1 : Finset.univ.val.map x = x i ::ₘ R := by
    rw [← Multiset.map_cons, Multiset.cons_erase (Finset.mem_univ_val i)]
  have h2 : Finset.univ.val.map (Function.update x i y) = y ::ₘ R := by
    conv_lhs => rw [← Multiset.cons_erase (Finset.mem_univ_val i), Multiset.map_cons,
      Function.update_self]
    congr 1
    refine Multiset.map_congr rfl fun j hj ↦ Function.update_of_ne ?_ _ _
    exact (Finset.univ.nodup.mem_erase_iff.1 hj).1
  have key : ∀ a b : X, ((a ::ₘ R) - (b ::ₘ R)).card ≤ 1 := by
    intro a b
    have : (a ::ₘ R) - (b ::ₘ R) ≤ {a} := by
      rw [tsub_le_iff_right, Multiset.singleton_add]
      exact Multiset.cons_le_cons _ (Multiset.le_cons_self _ _)
    exact Multiset.card_le_card this
  refine (hF _ _).trans ?_
  rw [h1, h2, ← one_add_one_eq_two]
  exact add_le_add (by exact_mod_cast key _ _) (by exact_mod_cast key _ _)

/-- The bound of `pemantle_peres_homogeneous`, which `pemantle_peres` uses. -/
private theorem measureReal_map_tail_le (hφ : IsOrthonormalFamily μ φ) {F : Multiset X → ℝ}
    (hF : IsLipschitzOne F) (hFm : Measurable fun x : Fin N → X ↦ F (Finset.univ.val.map x))
    {a : ℝ} (ha : 0 ≤ a) :
    (betaEnsemble μ φ 2).real {x | a ≤ F (Finset.univ.val.map x) -
        ∫ y, F (Finset.univ.val.map y) ∂(betaEnsemble μ φ 2)} ≤
      Real.exp (-a ^ 2 / (8 * N)) := by
  refine (measureReal_betaEnsemble_two_le hφ hFm (isSwapLipschitz_map hF N) ha).trans_eq ?_
  ring_nf

/-- **Theorem of Pemantle and Peres** (p. 386), as quoted in the paper. -/
theorem pemantle_peres (hφ : IsOrthonormalFamily μ φ) {F : Multiset X → ℝ}
    (hF : IsLipschitzOne F) (hFm : Measurable fun x : Fin N → X ↦ F (Finset.univ.val.map x))
    {a : ℝ} (ha : 0 ≤ a) :
    (betaEnsemble μ φ 2).real {x | a ≤ F (Finset.univ.val.map x) -
        ∫ y, F (Finset.univ.val.map y) ∂(betaEnsemble μ φ 2)} ≤
      3 * Real.exp (-a ^ 2 / (16 * (a + 2 * N))) := by
  have := isProbabilityMeasure_betaEnsemble_two hφ
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rcases ha.eq_or_lt with rfl | ha'
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
        Real.exp_zero, mul_one]
      exact measureReal_le_one.trans (by norm_num)
    have hconst : ∀ x : Fin 0 → X, F (Finset.univ.val.map x) = F 0 := fun x ↦ by simp
    simp only [hconst, integral_const, probReal_univ, one_smul, sub_self, not_le.2 ha',
      ofPred_false, measureReal_empty]
    positivity
  refine (measureReal_map_tail_le hφ hF hFm ha).trans ?_
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine le_trans (Real.exp_le_exp.2 ?_)
    (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

/-- The bound given by the proof, for a process with exactly `N` points (Theorem 3.4 of Pemantle and
Peres, for homogeneous processes). -/
theorem pemantle_peres_homogeneous (hφ : IsOrthonormalFamily μ φ) {F : Multiset X → ℝ}
    (hF : IsLipschitzOne F) (hFm : Measurable fun x : Fin N → X ↦ F (Finset.univ.val.map x))
    {a : ℝ} (ha : 0 ≤ a) :
    (betaEnsemble μ φ 2).real {x | a ≤ F (Finset.univ.val.map x) -
        ∫ y, F (Finset.univ.val.map y) ∂(betaEnsemble μ φ 2)} ≤
      Real.exp (-a ^ 2 / (8 * N)) :=
  measureReal_map_tail_le hφ hF hFm ha

end BetaEnsembles
