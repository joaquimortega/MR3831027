/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Defs
public import FeketeManifolds.Abstract.Kernel

/-!
# The β-ensemble of a space of sections and the Lagrange sections (Section 1.2)

`H` is a finite dimensional space of functions such that the products `s * conj t` are continuous
(`FM.IsSectionSpace`): the space `H⁰(X, Lᵏ)` in unit frames. The functions themselves may be not
measurable, so all the integrals are of moduli of determinants.

## Implementation notes

The exchange of `xⱼ` and `y` is the map `measurePreserving_exchange`, checked on rectangles.
`lintegral_norm_lagrange_rpow_le` states `𝔼 ‖ℓⱼ‖_β^β ≤ 1`; the paper writes an equality.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Module
open scoped ComplexConjugate ENNReal

namespace BetaEnsembles

open FM (IsSectionSpace)

variable {X : Type*} {N : ℕ}

/-- The Lagrange function `ℓⱼ` of p. 382: the quotient of the determinants, with `y` in the place of
`xⱼ` in the numerator. -/
def lagrange (s : Fin N → X → ℂ) (x : Fin N → X) (j : Fin N) (y : X) : ℂ :=
  (evalMatrix s (Function.update x j y)).det / (evalMatrix s x).det

/-- The definition of `ℓⱼ` with cofactors, p. 382. -/
theorem lagrange_eq_sum (s : Fin N → X → ℂ) (x : Fin N → X) (j : Fin N) (y : X) :
    lagrange s x j y = (evalMatrix s x).det⁻¹ * ∑ i, (evalMatrix s x).adjugate j i * s i y := by
  have h : evalMatrix s (Function.update x j y) =
      (evalMatrix s x).updateCol j fun i ↦ s i y := by
    ext i k
    simp only [evalMatrix, Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
    split_ifs <;> rfl
  rw [lagrange, h, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, div_eq_inv_mul]
  rfl

/-- `ℓⱼ` is in the space of the sections `sᵢ`. -/
theorem lagrange_mem {H : Submodule ℂ (X → ℂ)} {s : Fin N → X → ℂ} (hs : ∀ i, s i ∈ H)
    (x : Fin N → X) (j : Fin N) : lagrange s x j ∈ H := by
  have : lagrange s x j =
      (evalMatrix s x).det⁻¹ • ∑ i, (evalMatrix s x).adjugate j i • s i := by
    funext y
    simp [lagrange_eq_sum]
  rw [this]
  exact H.smul_mem _ (H.sum_mem fun i _ ↦ H.smul_mem _ (hs i))

/-- `ℓⱼ(xᵢ) = δᵢⱼ` (p. 382). -/
theorem lagrange_apply (s : Fin N → X → ℂ) {x : Fin N → X} (hx : (evalMatrix s x).det ≠ 0)
    (i j : Fin N) : lagrange s x j (x i) = if i = j then 1 else 0 := by
  unfold lagrange
  split_ifs with h
  · subst h
    rw [Function.update_eq_self, div_self hx]
  · rw [Matrix.det_zero_of_column_eq (Ne.symm h), zero_div]
    intro k
    simp [evalMatrix, h]

/-- The identity (1.5) before division. -/
theorem norm_lagrange_rpow_mul (s : Fin N → X → ℂ) {x : Fin N → X}
    (hx : (evalMatrix s x).det ≠ 0) (j : Fin N) (y : X) (β : ℝ) :
    ‖lagrange s x j y‖ ^ β * ‖(evalMatrix s x).det‖ ^ β =
      ‖(evalMatrix s (Function.update x j y)).det‖ ^ β := by
  rw [lagrange, norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _),
    div_mul_cancel₀]
  exact (Real.rpow_pos_of_pos (norm_pos_iff.2 hx) β).ne'

/-- The Lagrange functions reproduce the space: `s = ∑ⱼ s(xⱼ) ℓⱼ`. -/
theorem sum_mul_lagrange {H : Submodule ℂ (X → ℂ)} (b : Basis (Fin N) ℂ H) {x : Fin N → X}
    (hx : (evalMatrix (fun i ↦ (b i : X → ℂ)) x).det ≠ 0) {s : X → ℂ} (hs : s ∈ H) (y : X) :
    s y = ∑ j, s (x j) * lagrange (fun i ↦ (b i : X → ℂ)) x j y := by
  set t : Fin N → X → ℂ := fun i ↦ (b i : X → ℂ)
  set M := evalMatrix t x
  have hb : ∀ i, t i y = ∑ j, t i (x j) * lagrange t x j y := fun i ↦ by
    have hl : (fun j ↦ lagrange t x j y) = M⁻¹.mulVec fun l ↦ t l y := by
      funext j
      rw [lagrange_eq_sum, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec]
      rfl
    have h : M.mulVec (fun j ↦ lagrange t x j y) = fun l ↦ t l y := by
      rw [hl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hx),
        Matrix.one_mulVec]
    exact (congrFun h i).symm
  have hsum : ∀ z, s z = ∑ i, b.repr ⟨s, hs⟩ i * t i z := fun z ↦ by
    have h := congrArg (fun f : H ↦ (f : X → ℂ) z) (b.sum_repr ⟨s, hs⟩)
    simpa only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul,
      Pi.smul_apply, smul_eq_mul] using h.symm
  calc s y = ∑ i, ∑ j, b.repr ⟨s, hs⟩ i * (t i (x j) * lagrange t x j y) := by
        rw [hsum y]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hb i, Finset.mul_sum]
    _ = ∑ j, s (x j) * lagrange t x j y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsum (x j), Finset.sum_mul]
        simp_rw [mul_assoc]

section Ensemble

variable [MeasurableSpace X]

/-- A constant factor of a measure disappears after normalization. -/
private theorem normalize_smul {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ⊤) : normalize (c • μ) = normalize μ := by
  rw [normalize, normalize, smul_apply, smul_eq_mul, smul_smul,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hc), mul_right_comm, ENNReal.inv_mul_cancel hc0 hc,
    one_mul]

/-- The exchange of `xⱼ` and a new point `y` preserves `V^N ⊗ V`. -/
private theorem measurePreserving_exchange (V : Measure X) [IsFiniteMeasure V] (j : Fin N) :
    MeasurePreserving (fun p : (Fin N → X) × X ↦ (Function.update p.1 j p.2, p.1 j))
      ((Measure.pi fun _ ↦ V).prod V) ((Measure.pi fun _ ↦ V).prod V) := by
  have hm : Measurable fun p : (Fin N → X) × X ↦ (Function.update p.1 j p.2, p.1 j) :=
    measurable_update'.prodMk ((measurable_pi_apply j).comp measurable_fst)
  refine ⟨hm, (Measure.prod_eq_generateFrom (μ := Measure.pi fun _ : Fin N ↦ V) (ν := V)
    generateFrom_pi MeasurableSpace.generateFrom_measurableSet isPiSystem_pi
    MeasurableSpace.isPiSystem_measurableSet
    (Measure.FiniteSpanningSetsIn.pi fun _ ↦ V.toFiniteSpanningSetsIn)
    V.toFiniteSpanningSetsIn ?_).symm⟩
  rintro _ ⟨s, hs, rfl⟩ u hu
  replace hs : ∀ i, MeasurableSet (s i) := fun i ↦ hs i (mem_univ i)
  have hpre : (fun p : (Fin N → X) × X ↦ (Function.update p.1 j p.2, p.1 j)) ⁻¹'
      (univ.pi s ×ˢ u) = univ.pi (Function.update s j u) ×ˢ s j := by
    ext ⟨x, y⟩
    simp only [mem_preimage, mem_prod, mem_univ_pi]
    constructor
    · rintro ⟨h, hxu⟩
      refine ⟨fun i ↦ ?_, by simpa using h j⟩
      rcases eq_or_ne i j with rfl | hi
      · simpa using hxu
      · simpa [hi] using h i
    · rintro ⟨h, hy⟩
      refine ⟨fun i ↦ ?_, by simpa using h j⟩
      rcases eq_or_ne i j with rfl | hi
      · simpa using hy
      · simpa [hi] using h i
  rw [Measure.map_apply hm ((MeasurableSet.univ_pi hs).prod hu), hpre, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi]
  have h1 : ∀ i, V (Function.update s j u i) = Function.update (fun i ↦ V (s i)) j (V u) i :=
    fun i ↦ Function.apply_update (fun _ ↦ V) s j u i
  simp_rw [h1]
  rw [Finset.prod_update_of_mem (Finset.mem_univ j),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j) fun i ↦ V (s i)]
  ring

/-- The β-ensemble does not see a constant factor of the reference measure. -/
theorem betaEnsemble_smul_measure (V : Measure X) [IsFiniteMeasure V] (s : Fin N → X → ℂ) (β : ℝ)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤) : betaEnsemble (c • V) s β = betaEnsemble V s β := by
  have := Measure.smul_finite V hc
  have hpi : (Measure.pi fun _ : Fin N ↦ c • V) = c ^ N • Measure.pi fun _ ↦ V := by
    refine Measure.pi_eq fun t _ ↦ ?_
    simp [Measure.pi_pi, Finset.prod_mul_distrib]
  rw [betaEnsemble, betaEnsemble, weightMeasure, weightMeasure, hpi, withDensity_smul_measure,
    normalize_smul _ (pow_ne_zero _ hc0) (ENNReal.pow_ne_top hc)]

variable [MetricSpace X] [CompactSpace X] [BorelSpace X] {V : Measure X} [IsFiniteMeasure V]
  [V.IsOpenPosMeasure] {H : Submodule ℂ (X → ℂ)}

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
/-- The modulus of the determinant is a continuous function of the configuration. -/
theorem continuous_norm_det (hH : IsSectionSpace H) {s : Fin N → X → ℂ} (hs : ∀ i, s i ∈ H) :
    Continuous fun x ↦ ‖(evalMatrix s x).det‖ := by
  -- The proof of `FM.exists_isFeketeSet` (`FeketeManifolds/Abstract/Fekete.lean`).
  have h : (fun x ↦ ‖(evalMatrix s x).det‖) = fun x ↦ √(∑ σ : Equiv.Perm (Fin N),
      ∑ τ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ j, s (σ j) (x j) * conj (s (τ j) (x j))).re := by
    funext x
    have : (evalMatrix s x).det * conj (evalMatrix s x).det = ∑ σ : Equiv.Perm (Fin N),
        ∑ τ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ j, s (σ j) (x j) * conj (s (τ j) (x j)) := by
      rw [Matrix.det_apply', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
      simp only [map_mul, map_intCast, map_prod, Finset.prod_mul_distrib, evalMatrix,
        Matrix.of_apply]
      ring
    rw [← this, Complex.mul_conj, Complex.ofReal_re, ← Complex.norm_def]
  rw [h]
  refine (Complex.continuous_re.comp ?_).sqrt
  refine continuous_finsetSum _ fun σ _ ↦ continuous_finsetSum _ fun τ _ ↦
    continuous_const.mul (continuous_finsetProd _ fun j _ ↦ ?_)
  exact (hH.continuous_mul_conj _ (hs (σ j)) _ (hs (τ j))).comp (continuous_apply j)

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [MetricSpace X] in
/-- The determinant of a basis is not identically zero. -/
theorem exists_det_ne_zero (b : Basis (Fin N) ℂ H) :
    ∃ x, (evalMatrix (fun i ↦ (b i : X → ℂ)) x).det ≠ 0 := by
  -- Copied from the private `FM.exists_det_ne_zero` (`FeketeManifolds/Abstract/Fekete.lean`).
  set v : X → Fin N → ℂ := fun p i ↦ (b i : X → ℂ) p with hv
  have htop : Submodule.span ℂ (range v) = ⊤ := by
    by_contra h
    obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
      (lt_top_iff_ne_top.2 h) inferInstance
    let c : Fin N → ℂ := fun i ↦ φ (Pi.single i 1)
    have hφc : ∀ w : Fin N → ℂ, φ w = ∑ i, w i * c i := fun w ↦ by
      conv_lhs => rw [pi_eq_sum_univ' w]
      simp [c, map_sum]
    have h0 : ∑ i, c i • b i = 0 := by
      refine Subtype.ext (funext fun p ↦ ?_)
      have hp : φ (v p) = 0 := by
        have := Submodule.mem_map_of_mem (f := φ) (Submodule.subset_span (R := ℂ) ⟨p, rfl⟩ :
          v p ∈ Submodule.span ℂ (range v))
        rwa [hmap, Submodule.mem_bot] at this
      rw [hφc] at hp
      simpa [hv, mul_comm] using hp
    have hc := Fintype.linearIndependent_iff.1 b.linearIndependent c h0
    exact hφ (LinearMap.ext fun w ↦ by simp [hφc, hc])
  obtain ⟨t, ht, htspan, hli⟩ := exists_linearIndependent ℂ (range v)
  let bt : Basis t ℂ (Fin N → ℂ) := Basis.mk hli (by rw [Subtype.range_coe, htspan, htop])
  have : Finite t := Module.Finite.finite_basis bt
  have := Fintype.ofFinite t
  have hcard : Fintype.card t = N := by
    rw [← Module.finrank_eq_card_basis bt, Module.finrank_fin_fun]
  let e : Fin N ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  choose y hy using fun j : Fin N ↦ ht (e j).property
  refine ⟨y, ?_⟩
  have hcols : LinearIndependent ℂ (evalMatrix (fun i ↦ (b i : X → ℂ)) y).col := by
    have : (evalMatrix (fun i ↦ (b i : X → ℂ)) y).col = fun j ↦ ((e j : t) : Fin N → ℂ) := by
      funext j
      rw [← hy j]
      rfl
    rw [this]
    exact hli.comp e e.injective
  rw [Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hcols
  exact hcols.ne_zero

/-- The normalization constant `Z_N(β)` is positive and finite. -/
theorem partitionFunction_ne (hH : IsSectionSpace H) (b : Basis (Fin N) ℂ H) {β : ℝ}
    (hβ : 0 < β) : partitionFunction V (fun i ↦ (b i : X → ℂ)) β ≠ 0 ∧
      partitionFunction V (fun i ↦ (b i : X → ℂ)) β ≠ ⊤ := by
  have hc : Continuous fun x ↦ ‖(evalMatrix (fun i ↦ (b i : X → ℂ)) x).det‖ ^ β :=
    (continuous_norm_det hH fun i ↦ (b i).property).rpow_const fun _ ↦ Or.inr hβ.le
  rw [partitionFunction, weightMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_det_ne_zero b
    refine (lintegral_pos_iff_support hc.measurable.ennreal_ofReal).2 ?_ |>.ne'
    refine (hc.isOpen_preimage _ isOpen_Ioi).measure_pos (Measure.pi fun _ ↦ V)
      ⟨x, show (0 : ℝ) < _ from Real.rpow_pos_of_pos (norm_pos_iff.2 hx) β⟩ |>.trans_le
      (measure_mono fun y hy ↦ ?_)
    exact (ENNReal.ofReal_pos.2 hy).ne'
  · exact (hc.integrable_of_hasCompactSupport (μ := Measure.pi fun _ ↦ V)
      (HasCompactSupport.of_compactSpace _)).lintegral_lt_top.ne

/-- The law (1.1) is a probability measure. -/
theorem isProbabilityMeasure_betaEnsemble (hH : IsSectionSpace H) (b : Basis (Fin N) ℂ H) {β : ℝ}
    (hβ : 0 < β) : IsProbabilityMeasure (betaEnsemble V (fun i ↦ (b i : X → ℂ)) β) := by
  obtain ⟨h0, htop⟩ := partitionFunction_ne (V := V) hH b hβ
  constructor
  rw [betaEnsemble, normalize, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 htop

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- "The random point process is independent of the choice of basis" (p. 378). -/
theorem betaEnsemble_basis_eq (b b' : Basis (Fin N) ℂ H) (β : ℝ) :
    betaEnsemble V (fun i ↦ (b i : X → ℂ)) β = betaEnsemble V (fun i ↦ (b' i : X → ℂ)) β := by
  set P := b.toMatrix b' with hP
  have hdet : P.det ≠ 0 := by
    have h := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip b')
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have hM : ∀ x : Fin N → X, evalMatrix (fun i ↦ (b' i : X → ℂ)) x =
      P.transpose * evalMatrix (fun i ↦ (b i : X → ℂ)) x := fun x ↦ by
    ext i j
    have h := congrArg (fun f : H ↦ (f : X → ℂ) (x j)) (b.sum_repr (b' i))
    simpa only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul,
      Pi.smul_apply, smul_eq_mul, evalMatrix, Matrix.of_apply, Matrix.mul_apply,
      Matrix.transpose_apply, hP, Basis.toMatrix_apply] using h.symm
  set c : ℝ≥0∞ := ENNReal.ofReal (‖P.det‖ ^ β)
  have hc0 : c ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 hdet) β)).ne'
  have h : weightMeasure V (fun i ↦ (b' i : X → ℂ)) β =
      c • weightMeasure V (fun i ↦ (b i : X → ℂ)) β := by
    rw [weightMeasure, weightMeasure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext x
    rw [Pi.smul_apply, smul_eq_mul, hM, Matrix.det_mul, Matrix.det_transpose, norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ENNReal.ofReal_mul (by positivity)]
  rw [betaEnsemble, betaEnsemble, h, normalize_smul _ hc0 ENNReal.ofReal_ne_top]

omit [V.IsOpenPosMeasure] in
/-- The exchange of `xⱼ` and a new point `y`, used twice in the paper (p. 382 and p. 385): by (1.5)
`∫ (∫ |ℓⱼ(y)|^β g(xⱼ, y) dV(y)) ρ(x) dV^N(x) ≤ ∫ (∫ g(y, xⱼ) dV(y)) ρ(x) dV^N(x)`. -/
theorem lintegral_lintegral_lagrange_le (hH : IsSectionSpace H) (b : Basis (Fin N) ℂ H) {β : ℝ}
    (hβ : 0 < β) (j : Fin N) {g : X → X → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖lagrange (fun i ↦ (b i : X → ℂ)) x j y‖ ^ β) * g (x j) y ∂V
        ∂(betaEnsemble V (fun i ↦ (b i : X → ℂ)) β) ≤
      ∫⁻ x, ∫⁻ y, g y (x j) ∂V ∂(betaEnsemble V (fun i ↦ (b i : X → ℂ)) β) := by
  set t : Fin N → X → ℂ := fun i ↦ (b i : X → ℂ)
  set G : (Fin N → X) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖(evalMatrix t x).det‖ ^ β) with hG
  have hGc : Continuous G := ENNReal.continuous_ofReal.comp
    ((continuous_norm_det hH fun i ↦ (b i).property).rpow_const fun _ ↦ Or.inr hβ.le)
  have hw : ∀ F : (Fin N → X) → ℝ≥0∞, ∫⁻ x, F x ∂(betaEnsemble V t β) =
      (weightMeasure V t β univ)⁻¹ * ∫⁻ x, G x * F x ∂(Measure.pi fun _ ↦ V) := fun F ↦ by
    rw [betaEnsemble, normalize, lintegral_smul_measure, weightMeasure,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ hGc.measurable
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    rfl
  rw [hw, hw]
  refine mul_le_mul' le_rfl ?_
  have hgx : Measurable fun p : (Fin N → X) × X ↦ g p.2 (p.1 j) :=
    hg.comp (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst))
  have hR : Measurable fun p : (Fin N → X) × X ↦ G p.1 * g p.2 (p.1 j) :=
    (hGc.measurable.comp measurable_fst).mul hgx
  have hT := measurePreserving_exchange V j
  calc ∫⁻ x, G x * ∫⁻ y, ENNReal.ofReal (‖lagrange t x j y‖ ^ β) * g (x j) y ∂V
        ∂(Measure.pi fun _ ↦ V)
      ≤ ∫⁻ x, ∫⁻ y, G (Function.update x j y) * g (x j) y ∂V ∂(Measure.pi fun _ ↦ V) := by
        refine lintegral_mono fun x ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun y ↦ ?_
        rw [← mul_assoc]
        gcongr
        by_cases hx : (evalMatrix t x).det = 0
        · simp [hG, hx, Real.zero_rpow hβ.ne']
        · simp only [hG]
          rw [← ENNReal.ofReal_mul (by positivity), mul_comm,
            norm_lagrange_rpow_mul t hx j y β]
    _ = ∫⁻ p, G p.1 * g p.2 (p.1 j) ∂((Measure.pi fun _ ↦ V).prod V) := by
        rw [← hT.lintegral_comp hR, lintegral_prod]
        · simp
        · exact (hR.comp hT.measurable).aemeasurable
    _ = ∫⁻ x, G x * ∫⁻ y, g y (x j) ∂V ∂(Measure.pi fun _ ↦ V) := by
        rw [lintegral_prod _ hR.aemeasurable]
        exact lintegral_congr fun x ↦ lintegral_const_mul' (G x) _ ENNReal.ofReal_ne_top

omit [IsFiniteMeasure V] in
/-- `𝔼 ‖ℓⱼ‖_β^β ≤ 1` (p. 382), for a probability measure `V`. -/
theorem lintegral_norm_lagrange_rpow_le [IsProbabilityMeasure V] (hH : IsSectionSpace H)
    (b : Basis (Fin N) ℂ H) {β : ℝ} (hβ : 0 < β) (j : Fin N) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖lagrange (fun i ↦ (b i : X → ℂ)) x j y‖ ^ β) ∂V
      ∂(betaEnsemble V (fun i ↦ (b i : X → ℂ)) β) ≤ 1 := by
  have := isProbabilityMeasure_betaEnsemble (V := V) hH b hβ
  simpa using lintegral_lintegral_lagrange_le (V := V) hH b hβ j (g := fun _ _ ↦ 1)
    measurable_const

end Ensemble

end BetaEnsembles
