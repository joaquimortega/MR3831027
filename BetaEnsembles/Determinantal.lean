/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Concentration
public import BetaEnsembles.Lagrange
public import TauCeti.Probability.Determinantal.Correlation

/-!
# The case `β = 2` (p. 378)

For `β = 2` the ensemble of a space of sections is determinantal: its correlation functions are the
determinants of the Bergman kernel.

## Implementation notes

The elements of `H` need not be measurable, so the Tau Ceti determinantal ensemble is applied to
an orthonormal basis multiplied by the unit function of `exists_measurable_frame`, which changes
neither the law nor the determinants of the kernel.

NOTEBOOK: the identity `|det (sᵢ(xⱼ))|² = det (K(xᵢ, xⱼ))` of p. 378 needs an orthonormal basis;
for another basis the two sides differ by a constant factor.
-/

public section

open MeasureTheory Metric Set Module
open scoped ComplexConjugate ENNReal

namespace BetaEnsembles

open FM (IsSectionSpace IsONB kernel)

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {H : Submodule ℂ (X → ℂ)} {N : ℕ}

omit [CompactSpace X] in
/-- There are unit frames in which all the sections are measurable. -/
theorem exists_measurable_frame (hH : IsSectionSpace H) :
    ∃ u : X → ℂ, (∀ x, ‖u x‖ = 1) ∧ ∀ s ∈ H, Measurable fun x ↦ u x * s x := by
  classical
  have := hH.finiteDimensional
  set b := Module.finBasis ℂ H
  set A : Fin (finrank ℂ H) → Set X :=
    fun j ↦ {x | ‖(b j : X → ℂ) x‖ ≠ 0 ∧ ∀ i < j, ‖(b i : X → ℂ) x‖ = 0}
  have hc : ∀ j, Continuous fun x ↦ ‖(b j : X → ℂ) x‖ :=
    fun j ↦ hH.continuous_norm (b j).property
  have hA : ∀ j, MeasurableSet (A j) := fun j ↦ by
    have : A j = {x | ‖(b j : X → ℂ) x‖ = 0}ᶜ ∩
        ⋂ i, ⋂ (_ : i < j), {x | ‖(b i : X → ℂ) x‖ = 0} := by
      ext x
      simp [A]
    rw [this]
    exact (measurableSet_eq_fun (hc j).measurable measurable_const).compl.inter
      (.iInter fun i ↦ .iInter fun _ ↦ measurableSet_eq_fun (hc i).measurable measurable_const)
  have huniq : ∀ x j k, x ∈ A j → x ∈ A k → j = k := fun x j k hj hk ↦ by
    rcases lt_trichotomy j k with h | h | h
    · exact absurd (hk.2 j h) hj.1
    · exact h
    · exact absurd (hj.2 k h) hk.1
  set u : X → ℂ := fun x ↦ if h : ∃ j, x ∈ A j then
    conj ((b h.choose : X → ℂ) x) / ‖(b h.choose : X → ℂ) x‖ else 1
  have hu : ∀ x j, x ∈ A j → u x = conj ((b j : X → ℂ) x) / ‖(b j : X → ℂ) x‖ := fun x j hj ↦ by
    have h : ∃ j, x ∈ A j := ⟨j, hj⟩
    simp only [u, dite_eq_left h, huniq x _ _ h.choose_spec hj]
  refine ⟨u, fun x ↦ ?_, fun s hs ↦ ?_⟩
  · by_cases h : ∃ j, x ∈ A j
    · obtain ⟨j, hj⟩ := h
      rw [hu x j hj, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self hj.1]
    · simp [u, dite_eq_right h]
  have h : (fun x ↦ u x * s x) = fun x ↦ ∑ j, (A j).indicator
      (fun y ↦ s y * conj ((b j : X → ℂ) y) / ‖(b j : X → ℂ) y‖) x := by
    funext x
    by_cases h : ∃ j, x ∈ A j
    · obtain ⟨j, hj⟩ := h
      rw [Finset.sum_eq_single j (fun k _ hk ↦ indicator_of_notMem
          (fun hk' ↦ hk (huniq x k j hk' hj)) _) (by simp), indicator_of_mem hj, hu x j hj]
      ring
    · have h0 : ∀ j, (b j : X → ℂ) x = 0 := by
        by_contra h0
        obtain ⟨j, hj⟩ := not_forall.1 h0
        set F := Finset.univ.filter fun j ↦ ‖(b j : X → ℂ) x‖ ≠ 0
        have hF : F.Nonempty := ⟨j, by simpa [F] using hj⟩
        refine h ⟨F.min' hF, (Finset.mem_filter.1 (F.min'_mem hF)).2, fun i hi ↦ ?_⟩
        by_contra hne
        exact (F.min'_le i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)).not_gt hi
      have hsx : s x = 0 := by
        have h1 := congrArg (fun f : H ↦ (f : X → ℂ) x) (b.sum_repr ⟨s, hs⟩)
        simpa only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul,
          Pi.smul_apply, smul_eq_mul, h0, mul_zero, Finset.sum_const_zero, eq_comm] using h1
      rw [hsx, mul_zero]
      exact (Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (fun hj ↦ h ⟨j, hj⟩) _).symm
  rw [h]
  refine Finset.measurable_sum _ fun j _ ↦ Measurable.indicator ?_ (hA j)
  exact (hH.continuous_mul_conj s hs _ (b j).property).measurable.div
    (Complex.measurable_ofReal.comp (hc j).measurable)

omit [V.IsOpenPosMeasure] in
/-- `|det (sᵢ(xⱼ))|² = det (K(xᵢ, xⱼ))` (p. 378). The basis must be orthonormal. -/
theorem norm_det_sq_eq_det_kernel (hH : IsSectionSpace H) {b : Basis (Fin (finrank ℂ H)) ℂ H}
    (hb : IsONB V H b) (x : Fin (finrank ℂ H) → X) :
    ((‖(evalMatrix (fun i ↦ (b i : X → ℂ)) x).det‖ ^ 2 : ℝ) : ℂ) =
      (Matrix.of fun i j ↦ kernel V H (x i) (x j)).det := by
  set M := evalMatrix (fun i ↦ (b i : X → ℂ)) x with hM
  have h : (Matrix.of fun i j ↦ kernel V H (x i) (x j)) =
      M.transpose * M.transpose.conjTranspose := by
    ext i j
    simp [FM.kernel_eq_sum hH hb, Matrix.mul_apply, hM, evalMatrix]
  rw [h, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_transpose, ← starRingEnd_apply,
    Complex.mul_conj', Complex.ofReal_pow]

/-- An orthonormal basis of `H` in a measurable unit frame `u`. -/
private theorem exists_frame_family (hH : IsSectionSpace H) (b : Basis (Fin N) ℂ H) :
    ∃ (φ : Fin N → X → ℂ) (u : X → ℂ), IsOrthonormalFamily V φ ∧
      betaEnsemble V (fun i ↦ (b i : X → ℂ)) 2 = betaEnsemble V φ 2 ∧ (∀ x, ‖u x‖ = 1) ∧
      ∀ x y, ∑ i, φ i x * conj (φ i y) = u x * conj (u y) * kernel V H x y := by
  obtain ⟨u, hu, hm⟩ := exists_measurable_frame hH
  obtain ⟨b₀, hb₀⟩ := FM.exists_isONB (V := V) hH
  have := hH.finiteDimensional
  have hN : finrank ℂ H = N := by rw [finrank_eq_card_basis b, Fintype.card_fin]
  set e : Fin (finrank ℂ H) ≃ Fin N := finCongr hN
  set b₁ := b₀.reindex e with hb₁
  have h1 : ∀ i, (b₁ i : X → ℂ) = b₀ (e.symm i) := fun i ↦ by rw [hb₁, Basis.reindex_apply]
  have huu : ∀ x, u x * conj (u x) = 1 := fun x ↦ by simp [Complex.mul_conj', hu]
  set φ : Fin N → X → ℂ := fun i x ↦ u x * (b₁ i : X → ℂ) x with hφ
  have hmeas : ∀ i, Measurable (φ i) := fun i ↦ hm _ (b₁ i).property
  refine ⟨φ, u, ⟨hmeas, fun i ↦ ?_, fun i j ↦ ?_⟩, ?_, hu, fun x y ↦ ?_⟩
  · obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (hH.continuous_norm (b₁ i).property).continuousOn
    refine MemLp.of_bound (hmeas i).aestronglyMeasurable C (.of_forall fun x ↦ ?_)
    simpa [hφ, hu] using hC x (mem_univ x)
  · have h : ∀ x, φ i x * conj (φ j x) = (b₁ i : X → ℂ) x * conj ((b₁ j : X → ℂ) x) := fun x ↦ by
      simp only [hφ, map_mul]
      linear_combination ((b₁ i : X → ℂ) x * conj ((b₁ j : X → ℂ) x)) * huu x
    simp_rw [h, h1]
    exact (hb₀ _ _).trans (by simp only [e.symm.injective.eq_iff])
  · rw [betaEnsemble_basis_eq b b₁, betaEnsemble, betaEnsemble, weightMeasure, weightMeasure]
    congr 2
    funext x
    have h : evalMatrix φ x = Matrix.of fun i j ↦
        u (x j) * evalMatrix (fun i ↦ (b₁ i : X → ℂ)) x i j := rfl
    rw [h, Matrix.det_mul_row, norm_mul, norm_prod]
    simp [hu]
  · rw [FM.kernel_eq_sum hH hb₀, Finset.mul_sum, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hφ, h1, map_mul]
    ring

/-- The ensemble with `β = 2` is the law of an orthonormal family of measurable functions. -/
theorem exists_isOrthonormalFamily (hH : IsSectionSpace H) (b : Basis (Fin N) ℂ H) :
    ∃ φ : Fin N → X → ℂ, IsOrthonormalFamily V φ ∧
      betaEnsemble V (fun i ↦ (b i : X → ℂ)) 2 = betaEnsemble V φ 2 ∧
      ∀ x y, ‖kernel V H x y‖ = ‖∑ i, φ i x * conj (φ i y)‖ := by
  obtain ⟨φ, u, hφ, he, hu, hK⟩ := exists_frame_family (V := V) hH b
  refine ⟨φ, hφ, he, fun x y ↦ ?_⟩
  rw [hK, norm_mul, norm_mul, RCLike.norm_conj, hu, hu, one_mul, one_mul]

/-- "When `β = 2` the process is determinantal" (p. 378): the correlation measure of order `k` has
the density `det (K(yᵢ, yⱼ))`. -/
theorem sum_map_betaEnsemble_two (hH : IsSectionSpace H) (b : Basis (Fin N) ℂ H) (k : ℕ) :
    ∑ a : Fin k ↪ Fin N, (betaEnsemble V (fun i ↦ (b i : X → ℂ)) 2).map (fun x ↦ x ∘ a) =
      (Measure.pi fun _ ↦ V).withDensity fun y ↦
        ENNReal.ofReal (Matrix.of fun i j ↦ kernel V H (y i) (y j)).det.re := by
  obtain ⟨φ, u, hφ, he, hu, hK⟩ := exists_frame_family (V := V) hH b
  have hdet : betaEnsemble V φ 2 = TauCeti.determinantalEnsemble V φ := by
    have hZ := partitionFunction_two hφ
    rw [partitionFunction] at hZ
    rw [betaEnsemble, normalize, hZ, weightMeasure, TauCeti.determinantalEnsemble_def,
      ← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 (by positivity))]
    congr 1
    funext x
    rw [Pi.smul_apply, smul_eq_mul, TauCeti.determinantalDensity_def, Fintype.card_fin,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul,
      Real.rpow_two]
    rfl
  rw [he, hdet, TauCeti.sum_map_comp_determinantalEnsemble hφ.memLp hφ.integral_eq k]
  congr 1
  funext y
  have h : (Matrix.of (TauCeti.finiteRankKernel φ)).submatrix y y =
      Matrix.of fun i j ↦ conj (u (y j)) * (u (y i) * kernel V H (y i) (y j)) := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply,
      TauCeti.finiteRankKernel_def]
    refine (hK _ _).trans ?_
    ring
  have h1 : (∏ i, conj (u (y i))) * ∏ i, u (y i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by simp [Complex.conj_mul', hu]
  have h2 := Matrix.det_mul_column (fun i ↦ u (y i))
    (Matrix.of fun i j ↦ kernel V H (y i) (y j))
  simp only [Matrix.of_apply] at h2
  rw [h, ← RCLike.re_eq_complex_re]
  have h3 := Matrix.det_mul_row (fun j ↦ conj (u (y j)))
    (Matrix.of fun i j ↦ u (y i) * kernel V H (y i) (y j))
  simp only [Matrix.of_apply] at h3
  rw [h3, h2, ← mul_assoc, h1, one_mul]

end BetaEnsembles
