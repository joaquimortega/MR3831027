/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Kernel

/-!
# Landau's inequalities (Section 5)

Lemmas 7 to 11 of the paper.

## Implementation notes

* The eigensections are obtained from the hermitian matrix of `⟨T_Ω s, t⟩` in an orthonormal
  basis (spectral theorem for matrices).
* Lemma 10: instead of the first `N + 1` eigensections, the dimension count uses all the
  eigensections with eigenvalue `> γ`; if there were more than `N` of them, one would vanish at
  the `N` points. The case `N ≥ dim H` needs no separate treatment.
* Lemma 11: the space `W` of minimal norm interpolants is the orthogonal complement, in the space
  of coefficients, of the kernel of the evaluation map; the min–max principle is again replaced by
  a dimension count.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {H : Submodule ℂ (X → ℂ)}

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The value at a point of a linear combination of sections is the combination of the values. -/
private theorem coe_sum_smul {ι : Type*} [Fintype ι] (b : ι → H) (c : ι → ℂ) (x : X) :
    ((∑ i, c i • b i : H) : X → ℂ) x = ∑ i, c i * (b i : X → ℂ) x := by
  simp [Finset.sum_apply]

omit [V.IsOpenPosMeasure] [IsFiniteMeasure V] in
/-- The scalar product of two linear combinations, expanded as a double sum. -/
private theorem ip_sum_sum (hH : IsSectionSpace H) (μ : Measure X) [IsFiniteMeasure μ]
    {ι : Type*} [Fintype ι] (b : ι → H) (c d : ι → ℂ) :
    ip μ (∑ p, c p • b p : H) (∑ q, d q • b q : H) =
      ∑ p, ∑ q, c p * conj (d q) * ip μ (b p) (b q) := by
  have hint (p q : ι) : Integrable
      (fun x ↦ c p * conj (d q) * ((b p : X → ℂ) x * conj ((b q : X → ℂ) x))) μ :=
    (hH.integrable_mul_conj μ (b p).property (b q).property).const_mul _
  have h (x : X) : ((∑ p, c p • b p : H) : X → ℂ) x *
      conj (((∑ q, d q • b q : H) : X → ℂ) x) =
        ∑ p, ∑ q, c p * conj (d q) * ((b p : X → ℂ) x * conj ((b q : X → ℂ) x)) := by
    rw [coe_sum_smul, coe_sum_smul, map_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      rw [map_mul]; ring
  simp only [ip, h]
  rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint p q]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ hint p q]
  exact Finset.sum_congr rfl fun q _ ↦ integral_const_mul _ _

/-- The integral of `|∑ cᵢ bᵢ|²` for a basis which is orthogonal for `μ`. -/
private theorem integral_norm_sq_sum (hH : IsSectionSpace H) (μ : Measure X) [IsFiniteMeasure μ]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → H) (l : ι → ℝ)
    (hb : ∀ i j, ip μ (b i) (b j) = if i = j then (l i : ℂ) else 0) (c : ι → ℂ) :
    ∫ x, ‖((∑ i, c i • b i : H) : X → ℂ) x‖ ^ 2 ∂μ = ∑ i, l i * ‖c i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← ip_self, ip_sum_sum hH, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hb, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Complex.mul_conj']
  push_cast
  ring

omit [V.IsOpenPosMeasure] in
/-- The orthonormal basis which diagonalizes the form `∫_Ω ⟨s, t⟩`. -/
private theorem exists_diagonal_onb (hH : IsSectionSpace H) (Ω : Set X)
    {b : Basis (Fin (finrank ℂ H)) ℂ H} (hb : IsONB V H b) :
    ∃ l : Fin (finrank ℂ H) → ℝ, Antitone l ∧ ∃ b', IsONB V H b' ∧
      ∀ i j, ip (V.restrict Ω) (b' i) (b' j) = if i = j then (l i : ℂ) else 0 := by
  have := hH.finiteDimensional
  let M : Matrix (Fin (finrank ℂ H)) (Fin (finrank ℂ H)) ℂ :=
    Matrix.of fun p q ↦ ip (V.restrict Ω) (b p) (b q)
  have hM : M.IsHermitian := by
    refine Matrix.IsHermitian.ext fun p q ↦ ?_
    simp only [M, Matrix.of_apply, ip, RCLike.star_def]
    rw [← integral_conj]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [mul_comm])
  let e := Fintype.card_fin (finrank ℂ H)
  let σ : Fin (finrank ℂ H) ≃ Fin (finrank ℂ H) :=
    (finCongr e.symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))
  let U : Matrix (Fin (finrank ℂ H)) (Fin (finrank ℂ H)) ℂ := hM.eigenvectorUnitary
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hD : star U * M * U = Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) := by
    have := hM.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply] at this
  let v : Fin (finrank ℂ H) → H := fun i ↦ ∑ p, conj (U p (σ i)) • b p
  have hv (μ : Measure X) [IsFiniteMeasure μ] (i j) : ip μ (v i) (v j) =
      (star U * (Matrix.of fun p q ↦ ip μ (b p) (b q)) * U) (σ i) (σ j) := by
    simp only [v]
    rw [ip_sum_sum hH, Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Matrix.of_apply,
      Finset.sum_mul, Complex.conj_conj]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  have hon (i j) : ip V (v i) (v j) = if i = j then 1 else 0 := by
    have h1 : (Matrix.of fun p q ↦ ip V (b p) (b q)) = 1 := by
      ext p q
      simp [hb p q, Matrix.one_apply]
    rw [hv, h1, mul_one, hU, Matrix.one_apply]
    simp [σ.injective.eq_iff]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := ip_sum_sum hH V v c (Pi.single j 1)
    have h0 (t : X → ℂ) : ip V ((0 : H) : X → ℂ) t = 0 := by simp [ip]
    rw [hc, h0] at this
    simpa [hon, Pi.single_apply, apply_ite conj, mul_ite, ite_mul] using this.symm
  refine ⟨fun i ↦ hM.eigenvalues₀ (finCongr e.symm i),
    fun i j hij ↦ hM.eigenvalues₀_antitone (by simpa using hij),
    Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp)).ge, ?_, ?_⟩
  · simpa [IsONB] using hon
  · intro i j
    simp only [Basis.coe_mk]
    rw [hv]
    change (star U * M * U) (σ i) (σ j) = _
    rw [hD, Matrix.diagonal_apply]
    simp only [σ.injective.eq_iff]
    refine if_congr Iff.rfl ?_ rfl
    simp [σ, Matrix.IsHermitian.eigenvalues]

/-- The spectral decomposition of the concentration operator: the eigenvalues lie in `[0, 1]`. -/
theorem exists_eigenbasis (hH : IsSectionSpace H) (Ω : Set X) :
    Antitone (concentrationEigenvalue V H Ω) ∧
      (∀ i, 0 ≤ concentrationEigenvalue V H Ω i ∧ concentrationEigenvalue V H Ω i ≤ 1) ∧
      ∃ b, IsONB V H b ∧ ∀ i j, ip (V.restrict Ω) (b i) (b j) =
        if i = j then (concentrationEigenvalue V H Ω i : ℂ) else 0 := by
  obtain ⟨b, hb⟩ := exists_isONB (V := V) hH
  have h := exists_diagonal_onb hH Ω hb
  have hl : concentrationEigenvalue V H Ω = h.choose := by
    rw [concentrationEigenvalue, dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨hanti, b', hb', hd⟩ := h.choose_spec
  rw [hl]
  refine ⟨hanti, fun i ↦ ?_, b', hb', hd⟩
  have hi : ∫ x in Ω, ‖(b' i : X → ℂ) x‖ ^ 2 ∂V = h.choose i := by
    apply Complex.ofReal_injective
    rw [← ip_self, hd, ite_eq_left rfl]
  have h1 : ∫ x, ‖(b' i : X → ℂ) x‖ ^ 2 ∂V = 1 := by
    apply Complex.ofReal_injective
    rw [← ip_self, hb', ite_eq_left rfl, Complex.ofReal_one]
  rw [← hi, ← h1]
  exact ⟨integral_nonneg fun x ↦ sq_nonneg _,
    setIntegral_le_integral (hH.integrable_norm_sq V (b' i).property)
      (.of_forall fun x ↦ sq_nonneg _)⟩

/-- Formula (28). -/
theorem sum_concentrationEigenvalue (hH : IsSectionSpace H) (Ω : Set X) :
    ∑ i, concentrationEigenvalue V H Ω i = ∫ x in Ω, ‖kernel V H x x‖ ∂V := by
  obtain ⟨-, -, b, hb, hd⟩ := exists_eigenbasis (V := V) hH Ω
  have hK (x : X) : ‖kernel V H x x‖ = ∑ i, ‖(b i : X → ℂ) x‖ ^ 2 := by
    have h : kernel V H x x = ((∑ i, ‖(b i : X → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
      rw [kernel_eq_sum hH hb]
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ Complex.mul_conj' _
    rw [h, Complex.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  simp only [hK]
  rw [integral_finsetSum _ fun i _ ↦ hH.integrable_norm_sq _ (b i).property]
  refine Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_injective ?_
  rw [← ip_self, hd, ite_eq_left rfl]

omit [V.IsOpenPosMeasure] in
/-- The double integral of `|Π|²` in terms of the matrices of the two restricted forms. -/
private theorem integral_integral_norm_kernel_sq (hH : IsSectionSpace H)
    {b : Basis (Fin (finrank ℂ H)) ℂ H} (hb : IsONB V H b) (A B : Set X) :
    ((∫ x in A, ∫ y in B, ‖kernel V H x y‖ ^ 2 ∂V ∂V : ℝ) : ℂ) =
      ∑ i, ∑ j, ip (V.restrict A) (b i) (b j) * conj (ip (V.restrict B) (b i) (b j)) := by
  let f (i j : Fin (finrank ℂ H)) (x : X) : ℂ := (b i : X → ℂ) x * conj ((b j : X → ℂ) x)
  have hf (μ : Measure X) [IsFiniteMeasure μ] (i j) : Integrable (f i j) μ :=
    hH.integrable_mul_conj μ (b i).property (b j).property
  have hfc (i j) : Integrable (fun y ↦ conj (f i j y)) (V.restrict B) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (hf _ i j)
  have hpt (x y : X) : ((‖kernel V H x y‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, f i j x * conj (f i j y) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', kernel_eq_sum hH hb, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, map_mul, Complex.conj_conj]
    ring
  have hin (x : X) : ((∫ y in B, ‖kernel V H x y‖ ^ 2 ∂V : ℝ) : ℂ) =
      ∑ i, ∑ j, f i j x * conj (ip (V.restrict B) (b i) (b j)) := by
    rw [← integral_complex_ofReal]
    simp only [hpt]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hfc i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hfc i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_conj]
    rfl
  rw [← integral_complex_ofReal]
  simp only [hin]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hf _ i j).mul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hf _ i j).mul_const _]
  exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _

/-- Formula (29). -/
theorem sum_concentrationEigenvalue_sq (hH : IsSectionSpace H) (Ω : Set X) :
    ∑ i, concentrationEigenvalue V H Ω i ^ 2 =
      ∫ x in Ω, ∫ y in Ω, ‖kernel V H x y‖ ^ 2 ∂V ∂V := by
  obtain ⟨-, -, b, hb, hd⟩ := exists_eigenbasis (V := V) hH Ω
  apply Complex.ofReal_injective
  rw [integral_integral_norm_kernel_sq hH hb, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hd, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Complex.conj_ofReal, sq, Complex.ofReal_mul]

/-- The difference of (28) and (29). -/
private theorem integral_integral_compl (hH : IsSectionSpace H) {Ω : Set X}
    (hΩ : MeasurableSet Ω) :
    ∫ x in Ω, ∫ y in Ωᶜ, ‖kernel V H x y‖ ^ 2 ∂V ∂V =
      ∑ i, concentrationEigenvalue V H Ω i * (1 - concentrationEigenvalue V H Ω i) := by
  obtain ⟨-, -, b, hb, hd⟩ := exists_eigenbasis (V := V) hH Ω
  have hc (i j) : ip (V.restrict Ωᶜ) (b i) (b j) =
      if i = j then ((1 - concentrationEigenvalue V H Ω i : ℝ) : ℂ) else 0 := by
    have h : ip (V.restrict Ω) (b i) (b j) + ip (V.restrict Ωᶜ) (b i) (b j) = ip V (b i) (b j) :=
      integral_add_compl hΩ (hH.integrable_mul_conj V (b i).property (b j).property)
    rw [hd, hb] at h
    split_ifs at h ⊢ with hij
    · push_cast
      linear_combination h
    · linear_combination h
  apply Complex.ofReal_injective
  rw [integral_integral_norm_kernel_sq hH hb, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hd, hc, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Complex.conj_ofReal, Complex.ofReal_mul]

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V]
  [V.IsOpenPosMeasure] in
/-- The number of eigenvalues larger than `γ` is the sum of the corresponding indicators. -/
private theorem eigenvalueCount_eq_sum (Ω : Set X) (γ : ℝ) :
    (eigenvalueCount V H Ω γ : ℝ) =
      ∑ i, if γ < concentrationEigenvalue V H Ω i then 1 else 0 := by
  rw [eigenvalueCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

/-- **Lemma 9**, lower bound (30). -/
theorem le_eigenvalueCount (hH : IsSectionSpace H) {Ω : Set X} (hΩ : MeasurableSet Ω) {γ : ℝ}
    (h1 : γ < 1) :
    ∫ x in Ω, ‖kernel V H x x‖ ∂V -
      1 / (1 - γ) * ∫ x in Ω, ∫ y in Ωᶜ, ‖kernel V H x y‖ ^ 2 ∂V ∂V ≤
        eigenvalueCount V H Ω γ := by
  obtain ⟨-, h01, -⟩ := exists_eigenbasis (V := V) hH Ω
  rw [← sum_concentrationEigenvalue hH, integral_integral_compl hH hΩ, eigenvalueCount_eq_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨h0, h1'⟩ := h01 i
  have hg : 0 < 1 - γ := by linarith
  rw [one_div_mul_eq_div, sub_le_iff_le_add]
  split_ifs with h
  · have : 0 ≤ concentrationEigenvalue V H Ω i * (1 - concentrationEigenvalue V H Ω i) / (1 - γ) :=
      div_nonneg (mul_nonneg h0 (by linarith)) hg.le
    linarith
  · rw [zero_add, le_div_iff₀ hg]
    exact mul_le_mul_of_nonneg_left (by linarith) h0

/-- **Lemma 9**, upper bound (31). -/
theorem eigenvalueCount_le (hH : IsSectionSpace H) {Ω : Set X} (hΩ : MeasurableSet Ω) {γ : ℝ}
    (h0 : 0 < γ) :
    (eigenvalueCount V H Ω γ : ℝ) ≤ ∫ x in Ω, ‖kernel V H x x‖ ∂V +
      1 / γ * ∫ x in Ω, ∫ y in Ωᶜ, ‖kernel V H x y‖ ^ 2 ∂V ∂V := by
  obtain ⟨-, h01, -⟩ := exists_eigenbasis (V := V) hH Ω
  rw [← sum_concentrationEigenvalue hH, integral_integral_compl hH hΩ, eigenvalueCount_eq_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨hl0, hl1⟩ := h01 i
  rw [one_div_mul_eq_div]
  have hn : 0 ≤ concentrationEigenvalue V H Ω i * (1 - concentrationEigenvalue V H Ω i) :=
    mul_nonneg hl0 (by linarith)
  split_ifs with h
  · have : 1 - concentrationEigenvalue V H Ω i ≤
        concentrationEigenvalue V H Ω i * (1 - concentrationEigenvalue V H Ω i) / γ := by
      rw [le_div_iff₀ h0, mul_comm]
      exact mul_le_mul_of_nonneg_right h.le (by linarith)
    linarith
  · exact add_nonneg hl0 (div_nonneg hn h0.le)

variable {S : SectionSystem X} {n : ℕ}

omit [V.IsOpenPosMeasure] in
/-- The sub-mean value property at `p = 2`, summed over separated points whose balls of radius
`(δ / 2) / √k` lie in `U`. -/
private theorem exists_sum_norm_sq_le_setIntegral (hS : S.IsRegular V n) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ Λ : Finset X, IsSeparatedAt δ k Λ → ∀ U : Set X,
      (∀ x ∈ Λ, ball x (δ / 2 / √k) ⊆ U) → ∀ s ∈ S.H k,
        ∑ x ∈ Λ, ‖s x‖ ^ 2 ≤ C * (k : ℝ) ^ n * ∫ x in U, ‖s x‖ ^ 2 ∂V := by
  obtain ⟨C, hC, h⟩ := hS.submean 2 one_le_two
  refine ⟨C * (2 / δ) ^ (2 * n), by positivity, fun k hk Λ hΛ U hU s hs ↦ ?_⟩
  have hint := (S.isSectionSpace k).integrable_norm_sq V hs
  have hpow : (√(k : ℝ) / (δ / 2)) ^ (2 * n) = (k : ℝ) ^ n * (2 / δ) ^ (2 * n) := by
    rw [div_div_eq_mul_div, mul_div_assoc, mul_pow, pow_mul, Real.sq_sqrt (Nat.cast_nonneg k)]
  have hdisj : (Λ : Set X).Pairwise (Function.onFun Disjoint fun x ↦ ball x (δ / 2 / √k)) := by
    intro x hx y hy hxy
    refine ball_disjoint_ball ?_
    have := hΛ x hx y hy hxy
    calc δ / 2 / √k + δ / 2 / √k = δ / √k := by ring
      _ ≤ dist x y := this
  have hsum : ∑ x ∈ Λ, ∫ y in ball x (δ / 2 / √k), ‖s y‖ ^ 2 ∂V ≤ ∫ y in U, ‖s y‖ ^ 2 ∂V := by
    rw [← integral_biUnion_finset Λ (fun _ _ ↦ measurableSet_ball) hdisj
      fun _ _ ↦ hint.integrableOn]
    exact setIntegral_mono_set hint.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
      (.of_forall (iUnion₂_subset hU))
  calc ∑ x ∈ Λ, ‖s x‖ ^ 2
      ≤ ∑ x ∈ Λ, C * (√k / (δ / 2)) ^ (2 * n) * ∫ y in ball x (δ / 2 / √k), ‖s y‖ ^ 2 ∂V := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have := h k hk s hs x (δ / 2) (by positivity) (by linarith)
        simpa only [Real.rpow_two] using this
    _ = C * (√k / (δ / 2)) ^ (2 * n) * ∑ x ∈ Λ, ∫ y in ball x (δ / 2 / √k), ‖s y‖ ^ 2 ∂V :=
        (Finset.mul_sum ..).symm
    _ ≤ C * (√k / (δ / 2)) ^ (2 * n) * ∫ y in U, ‖s y‖ ^ 2 ∂V := by gcongr
    _ = C * (2 / δ) ^ (2 * n) * (k : ℝ) ^ n * ∫ y in U, ‖s y‖ ^ 2 ∂V := by
        rw [hpow]; ring

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A linear map from `ℂ^ι` to `ℂ^κ` with `#κ < #ι` has a nonzero vector in its kernel. -/
private theorem exists_ne_zero_map_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (h : Fintype.card κ < Fintype.card ι) :
    ∃ c, c ≠ 0 ∧ f c = 0 := by
  have := LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by simpa using h)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp this
  exact ⟨c, hc0, hc⟩

/-- **Lemma 10.** -/
theorem eigenvalueCount_le_card (hS : S.IsRegular V n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, 1 ≤ k → ∀ (Λ : Finset X) (A B : ℝ), IsSeparatedAt δ k Λ →
      IsSamplingFor V (S.H k) ((k : ℝ) ^ n) Λ A B → ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
        1 / (1 - γ) ≤ K * max 1 B ∧ ∀ z : X, ∀ r : ℝ, 0 < r →
          (eigenvalueCount V (S.H k) (ball z (r / √k)) γ : ℕ∞) ≤
            ((Λ : Set X) ∩ ball z ((r + δ) / √k)).encard := by
  obtain ⟨C₀, hC₀, hsm⟩ := exists_sum_norm_sq_le_setIntegral hS hδ hδ1
  refine ⟨max C₀ 2, lt_max_of_lt_left hC₀, fun k hk Λ A B hΛ hsamp ↦ ?_⟩
  have hH := S.isSectionSpace k
  have hB : (1 : ℝ) ≤ max 1 B := le_max_left _ _
  have hKB : 2 ≤ max C₀ 2 * max 1 B := by
    nlinarith [le_max_right C₀ 2]
  have hKB0 : 0 < max C₀ 2 * max 1 B := by linarith
  have h1γ : 1 / (1 - (1 - 1 / (max C₀ 2 * max 1 B))) = max C₀ 2 * max 1 B := by
    rw [sub_sub_cancel, one_div_one_div]
  have hγ0 : 0 < 1 - 1 / (max C₀ 2 * max 1 B) := by
    rw [sub_pos, div_lt_one hKB0]; linarith
  refine ⟨1 - 1 / (max C₀ 2 * max 1 B), hγ0, sub_lt_self _ (by positivity), h1γ.le,
    fun z r _ ↦ ?_⟩
  classical
  set Ω := ball z (r / √k) with hΩ
  set γ := 1 - 1 / (max C₀ 2 * max 1 B) with hγ
  set near := Λ.filter fun x ↦ x ∈ ball z ((r + δ / 2) / √k) with hnear
  have hsub : (near : Set X) ⊆ (Λ : Set X) ∩ ball z ((r + δ) / √k) := by
    intro x hx
    rw [hnear, Finset.coe_filter] at hx
    refine ⟨hx.1, ball_subset_ball ?_ hx.right⟩
    gcongr
    linarith
  refine le_trans ?_ (encard_le_encard hsub)
  rw [encard_coe_eq_coe_finsetCard, Nat.cast_le]
  by_contra hlt
  rw [not_le, eigenvalueCount, Nat.card_eq_fintype_card] at hlt
  obtain ⟨-, -, b, hb, hd⟩ := exists_eigenbasis (V := V) hH Ω
  let v : {i // γ < concentrationEigenvalue V (S.H k) Ω i} → S.H k := fun i ↦ b i
  let E : ({i // γ < concentrationEigenvalue V (S.H k) Ω i} → ℂ) →ₗ[ℂ] (near → ℂ) :=
    LinearMap.pi fun x ↦ ∑ i, ((v i : X → ℂ) x) • LinearMap.proj i
  obtain ⟨c, hc0, hEc⟩ := exists_ne_zero_map_eq_zero E (by simpa using hlt)
  set s : S.H k := ∑ i, c i • v i with hs
  have hvan : ∀ x ∈ near, (s : X → ℂ) x = 0 := by
    intro x hx
    have := congrFun hEc ⟨x, hx⟩
    rw [hs, coe_sum_smul]
    simpa [E, mul_comm] using this
  have hV : ∫ x, ‖(s : X → ℂ) x‖ ^ 2 ∂V = ∑ i, ‖c i‖ ^ 2 := by
    rw [hs, integral_norm_sq_sum hH V v (fun _ ↦ 1) (fun i j ↦ by
      simp [v, hb (i : Fin _) j, Subtype.val_inj])]
    simp
  have hΩs : ∫ x in Ω, ‖(s : X → ℂ) x‖ ^ 2 ∂V =
      ∑ i, concentrationEigenvalue V (S.H k) Ω i.val * ‖c i‖ ^ 2 := by
    rw [hs, integral_norm_sq_sum hH _ v (fun i ↦ concentrationEigenvalue V (S.H k) Ω i.val)
      (fun i j ↦ by simp [v, hd (i : Fin _) j, Subtype.val_inj])]
  have hgt : γ * ∑ i, ‖c i‖ ^ 2 < ∑ i, concentrationEigenvalue V (S.H k) Ω i.val * ‖c i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc0
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum (fun j _ ↦ by gcongr; exact j.property.le) ⟨i, Finset.mem_univ _, ?_⟩
    exact mul_lt_mul_of_pos_right i.property (pow_pos (norm_pos_iff.mpr hi) 2)
  have hfar : ∑ x ∈ Λ, ‖(s : X → ℂ) x‖ ^ 2 =
      ∑ x ∈ Λ.filter fun x ↦ x ∉ ball z ((r + δ / 2) / √k), ‖(s : X → ℂ) x‖ ^ 2 := by
    refine (Finset.sum_filter_of_ne (s := Λ)
      (p := fun x ↦ x ∉ ball z ((r + δ / 2) / √k)) fun x hx hne hmem ↦ hne ?_).symm
    rw [hvan x (Finset.mem_filter.mpr ⟨hx, hmem⟩), norm_zero, zero_pow two_ne_zero]
  have hest := hsm k hk (Λ.filter fun x ↦ x ∉ ball z ((r + δ / 2) / √k))
    (fun x hx y hy ↦ hΛ x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1) Ωᶜ
    (fun x hx y hy hyΩ ↦ (Finset.mem_filter.mp hx).2 <| by
      rw [hΩ, mem_ball] at hyΩ
      rw [mem_ball] at hy ⊢
      rw [dist_comm] at hy
      calc dist x z ≤ dist x y + dist y z := dist_triangle ..
        _ < δ / 2 / √k + r / √k := add_lt_add hy hyΩ
        _ = (r + δ / 2) / √k := by ring) s s.property
  rw [← hfar] at hest
  have hmain : ∫ x, ‖(s : X → ℂ) x‖ ^ 2 ∂V ≤
      (max C₀ 2 * max 1 B) * ∫ x in Ωᶜ, ‖(s : X → ℂ) x‖ ^ 2 ∂V := by
    calc ∫ x, ‖(s : X → ℂ) x‖ ^ 2 ∂V
        ≤ B / (k : ℝ) ^ n * ∑ x ∈ Λ, ‖(s : X → ℂ) x‖ ^ 2 := (hsamp s s.property).2
      _ ≤ max 1 B / (k : ℝ) ^ n * (C₀ * (k : ℝ) ^ n * ∫ x in Ωᶜ, ‖(s : X → ℂ) x‖ ^ 2 ∂V) := by
          gcongr
          exact le_max_right _ _
      _ = (C₀ * max 1 B) * ∫ x in Ωᶜ, ‖(s : X → ℂ) x‖ ^ 2 ∂V := by
          field_simp
      _ ≤ _ := by
          gcongr
          exact le_max_left _ _
  have hsplit := integral_add_compl (μ := V) (s := Ω) measurableSet_ball
    (hH.integrable_norm_sq V s.property)
  rw [← div_le_iff₀' hKB0, div_eq_inv_mul, ← one_div] at hmain
  have hle : ∫ x in Ω, ‖(s : X → ℂ) x‖ ^ 2 ∂V ≤ γ * ∫ x, ‖(s : X → ℂ) x‖ ^ 2 ∂V := by
    rw [hγ, sub_mul, one_mul]
    linarith
  rw [hΩs, hV] at hle
  exact absurd hle (not_le.mpr hgt)

omit [V.IsOpenPosMeasure] in
/-- The interpolants of minimal norm (in coordinates in an orthonormal basis `b`): a linear map
which interpolates on `Λ`, with the norm controlled by the interpolation constant. -/
private theorem exists_interpolation_map (hH : IsSectionSpace H)
    {b : Basis (Fin (finrank ℂ H)) ℂ H} (hb : IsONB V H b) {K C : ℝ} (hK : 0 < K)
    {Λ : Finset X} (hint : IsInterpolationFor V H K Λ C) :
    ∃ g : (Λ → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ H)),
      (∀ v (x : Λ), ((∑ i, g v i • b i : H) : X → ℂ) x = v x) ∧
      ∀ v, ‖g v‖ ^ 2 ≤ max 1 C / K * ∑ x, ‖v x‖ ^ 2 := by
  classical
  let E : EuclideanSpace ℂ (Fin (finrank ℂ H)) →ₗ[ℂ] (Λ → ℂ) :=
    LinearMap.pi fun x ↦ ∑ i, ((b i : X → ℂ) x) • (EuclideanSpace.proj i).toLinearMap
  have hE (c) (x : Λ) : E c x = ((∑ i, c i • b i : H) : X → ℂ) x := by
    rw [coe_sum_smul]
    simp [E, mul_comm]
  have hnorm (c : EuclideanSpace ℂ (Fin (finrank ℂ H))) :
      ∫ x, ‖((∑ i, c i • b i : H) : X → ℂ) x‖ ^ 2 ∂V = ‖c‖ ^ 2 := by
    rw [integral_norm_sq_sum hH V b (fun _ ↦ 1) (fun i j ↦ by simp [hb i j]),
      EuclideanSpace.norm_sq_eq]
    simp
  have hlift (v : Λ → ℂ) : ∃ c, E c = v ∧ ‖c‖ ^ 2 ≤ max 1 C / K * ∑ x, ‖v x‖ ^ 2 := by
    let w : X → ℂ := fun x ↦ if h : x ∈ Λ then v ⟨x, h⟩ else 0
    have hw (x : Λ) : w x = v x := dite_eq_left x.property
    obtain ⟨s, hs, hsv, hsn⟩ := hint w
    let c : EuclideanSpace ℂ (Fin (finrank ℂ H)) := WithLp.toLp 2 (b.repr ⟨s, hs⟩)
    have hc : (∑ i, c i • b i : H) = ⟨s, hs⟩ := b.sum_repr _
    refine ⟨c, funext fun x ↦ ?_, ?_⟩
    · rw [hE, hc, ← hw]
      exact hsv x x.property
    · rw [← hnorm, hc]
      have hsum : ∑ x ∈ Λ, ‖w x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
        rw [← Finset.sum_coe_sort]
        simp only [hw]
      rw [hsum] at hsn
      exact hsn.trans (by gcongr; exact le_max_right _ _)
  -- the right inverse with values in the orthogonal complement of the kernel
  let W := (LinearMap.ker E)ᗮ
  have hproj (c) : E (W.starProjection c) = E c := by
    have h : c - W.starProjection c ∈ LinearMap.ker E := by
      have := W.sub_starProjection_mem_orthogonal c
      rwa [Submodule.orthogonal_orthogonal] at this
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
    exact h.symm
  have hbij : Function.Bijective (E.domRestrict W) := by
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      have h0 := Submodule.disjoint_def.mp (LinearMap.ker E).orthogonal_disjoint c.val hc c.property
      exact Subtype.ext h0
    · obtain ⟨c, hc, -⟩ := hlift v
      exact ⟨⟨W.starProjection c, W.starProjection_apply_mem c⟩, (hproj c).trans hc⟩
  let e := LinearEquiv.ofBijective (E.domRestrict W) hbij
  have he (v) : E (e.symm v : EuclideanSpace ℂ (Fin (finrank ℂ H))) = v := e.apply_symm_apply v
  refine ⟨W.subtype ∘ₗ e.symm.toLinearMap, fun v x ↦ ?_, fun v ↦ ?_⟩
  · rw [← hE]
    exact congrFun (he v) x
  · obtain ⟨c, hc, hcn⟩ := hlift v
    have h : W.starProjection c = (e.symm v : EuclideanSpace ℂ (Fin (finrank ℂ H))) := by
      have : (⟨W.starProjection c, W.starProjection_apply_mem c⟩ : W) = e.symm v :=
        e.injective (((hproj c).trans hc).trans (e.apply_symm_apply v).symm)
      exact congrArg Subtype.val this
    refine le_trans ?_ hcn
    change ‖(e.symm v : EuclideanSpace ℂ (Fin (finrank ℂ H)))‖ ^ 2 ≤ _
    rw [← h]
    gcongr
    exact W.norm_starProjection_apply_le c

/-- **Lemma 11.** -/
theorem card_le_eigenvalueCount (hS : S.IsRegular V n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, 1 ≤ k → ∀ (Λ : Finset X) (C : ℝ), IsSeparatedAt δ k Λ →
      IsInterpolationFor V (S.H k) ((k : ℝ) ^ n) Λ C → ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
        1 / γ ≤ K * max 1 C ∧ ∀ z : X, ∀ r : ℝ, 0 < r →
          ((Λ : Set X) ∩ ball z ((r - δ) / √k)).encard ≤
            (eigenvalueCount V (S.H k) (ball z (r / √k)) γ : ℕ∞) := by
  obtain ⟨C₀, hC₀, hsm⟩ := exists_sum_norm_sq_le_setIntegral hS hδ hδ1
  refine ⟨2 * max 1 C₀, by positivity, fun k hk Λ C hΛ hint ↦ ?_⟩
  have hH := S.isSectionSpace k
  have hC1 : (1 : ℝ) ≤ max 1 C := le_max_left _ _
  have hK1 : (1 : ℝ) ≤ max 1 C₀ := le_max_left _ _
  have hKC : 1 ≤ max 1 C₀ * max 1 C := one_le_mul_of_one_le_of_one_le hK1 hC1
  set γ : ℝ := 1 / (2 * max 1 C₀ * max 1 C) with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by
    rw [hγ, div_lt_one (by positivity)]
    linarith
  refine ⟨γ, hγ0, hγ1, (one_div_one_div _).le, fun z r _ ↦ ?_⟩
  classical
  set Ω := ball z (r / √k) with hΩ
  set near := Λ.filter fun x ↦ x ∈ ball z ((r - δ) / √k) with hnear
  have hset : (Λ : Set X) ∩ ball z ((r - δ) / √k) = near := by
    rw [hnear, Finset.coe_filter]
    rfl
  rw [hset, encard_coe_eq_coe_finsetCard, Nat.cast_le]
  by_contra hlt
  rw [not_le, eigenvalueCount, Nat.card_eq_fintype_card] at hlt
  obtain ⟨-, -, b, hb, hd⟩ := exists_eigenbasis (V := V) hH Ω
  have hk0 : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast hk) _
  obtain ⟨g, hg, hgn⟩ := exists_interpolation_map hH hb hk0 hint
  have hnearΛ : near ⊆ Λ := Finset.filter_subset _ _
  -- extension by zero of values on `near`
  let ext : (near → ℂ) →ₗ[ℂ] (Λ → ℂ) := LinearMap.pi fun x ↦
    if h : (x : X) ∈ near then LinearMap.proj ⟨x, h⟩ else 0
  let F : (near → ℂ) →ₗ[ℂ] ({i // γ < concentrationEigenvalue V (S.H k) Ω i} → ℂ) :=
    LinearMap.pi fun i ↦ (EuclideanSpace.proj i.val).toLinearMap ∘ₗ g ∘ₗ ext
  obtain ⟨u, hu0, hFu⟩ := exists_ne_zero_map_eq_zero F (by simpa using hlt)
  set c := g (ext u) with hc
  set s : S.H k := ∑ i, c i • b i with hs
  have hc0 : c ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hu0
    intro h0
    have := hg (ext u) ⟨x, hnearΛ x.property⟩
    rw [← hc, h0] at this
    simp [ext] at this
    exact hx this.symm
  have hΩs : ∫ x in Ω, ‖(s : X → ℂ) x‖ ^ 2 ∂V ≤ γ * ‖c‖ ^ 2 := by
    rw [hs, integral_norm_sq_sum hH _ b _ hd, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : γ < concentrationEigenvalue V (S.H k) Ω i
    · have : c i = 0 := congrFun hFu ⟨i, hi⟩
      simp [this]
    · exact mul_le_mul_of_nonneg_right (not_lt.mp hi) (sq_nonneg _)
  have hvals : ∑ x, ‖ext u x‖ ^ 2 = ∑ x ∈ near, ‖(s : X → ℂ) x‖ ^ 2 := by
    have h1 : ∑ x, ‖ext u x‖ ^ 2 = ∑ x ∈ Λ, ‖(s : X → ℂ) x‖ ^ 2 := by
      rw [← Finset.sum_coe_sort Λ]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hs, hg]
    rw [h1]
    refine (Finset.sum_subset hnearΛ fun x hx hxn ↦ ?_).symm
    have : (s : X → ℂ) x = 0 := by
      rw [hs, hg (ext u) ⟨x, hx⟩]
      simp [ext, hxn]
    rw [this, norm_zero, zero_pow two_ne_zero]
  have hest := hsm k hk near (fun x hx y hy ↦ hΛ x (hnearΛ hx) y (hnearΛ hy)) Ω
    (fun x hx y hy ↦ by
      have hxz := (Finset.mem_filter.mp hx).2
      rw [mem_ball] at hxz hy
      rw [hΩ, mem_ball]
      have hr : δ / 2 / √k + (r - δ) / √k ≤ r / √k := by
        rw [← add_div]
        gcongr
        linarith
      exact (dist_triangle y x z).trans_lt ((add_lt_add hy hxz).trans_le hr)) s s.property
  have hmain : ‖c‖ ^ 2 ≤ max 1 C₀ * max 1 C * ∫ x in Ω, ‖(s : X → ℂ) x‖ ^ 2 ∂V := by
    calc ‖c‖ ^ 2 ≤ max 1 C / (k : ℝ) ^ n * ∑ x, ‖ext u x‖ ^ 2 := hgn _
      _ ≤ max 1 C / (k : ℝ) ^ n * (C₀ * (k : ℝ) ^ n * ∫ x in Ω, ‖(s : X → ℂ) x‖ ^ 2 ∂V) := by
          rw [hvals]; gcongr
      _ = C₀ * max 1 C * ∫ x in Ω, ‖(s : X → ℂ) x‖ ^ 2 ∂V := by field_simp
      _ ≤ _ := by
          gcongr
          exact le_max_right _ _
  have h2 : max 1 C₀ * max 1 C * (γ * ‖c‖ ^ 2) = ‖c‖ ^ 2 / 2 := by
    rw [hγ]
    field_simp
  have h3 := hmain.trans (mul_le_mul_of_nonneg_left hΩs (by positivity))
  rw [h2] at h3
  have : 0 < ‖c‖ ^ 2 := pow_pos (norm_pos_iff.mpr hc0) 2
  linarith

/-- **Lemma 7**, inequality (26). -/
theorem landau_sampling (hS : S.IsRegular V n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, 1 ≤ k → ∀ (Λ : Finset X) (A B : ℝ), IsSeparatedAt δ k Λ →
      IsSamplingFor V (S.H k) ((k : ℝ) ^ n) Λ A B → ∀ z : X, ∀ r : ℝ, 0 < r →
        ∫ x in ball z (r / √k), ‖kernel V (S.H k) x x‖ ∂V - K * max 1 B *
          ∫ x in ball z (r / √k), ∫ y in (ball z (r / √k))ᶜ, ‖kernel V (S.H k) x y‖ ^ 2 ∂V ∂V ≤
            ((Λ : Set X) ∩ ball z ((r + δ) / √k)).ncard := by
  obtain ⟨K, hK, h⟩ := eigenvalueCount_le_card hS hδ hδ1
  refine ⟨K, hK, fun k hk Λ A B hΛ hsamp z r hr ↦ ?_⟩
  obtain ⟨γ, -, hγ1, hγK, hcount⟩ := h k hk Λ A B hΛ hsamp
  have h9 := le_eigenvalueCount (V := V) (S.isSectionSpace k)
    (measurableSet_ball (x := z) (ε := r / √k)) hγ1
  have hfin : ((Λ : Set X) ∩ ball z ((r + δ) / √k)).Finite := Λ.finite_toSet.inter_of_left _
  have hn := hcount z r hr
  rw [← hfin.cast_ncard_eq, Nat.cast_le] at hn
  refine le_trans ?_ (h9.trans (Nat.cast_le.mpr hn))
  gcongr

/-- **Lemma 8**, inequality (27). -/
theorem landau_interpolation (hS : S.IsRegular V n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, 1 ≤ k → ∀ (Λ : Finset X) (C : ℝ), IsSeparatedAt δ k Λ →
      IsInterpolationFor V (S.H k) ((k : ℝ) ^ n) Λ C → ∀ z : X, ∀ r : ℝ, 0 < r →
        (((Λ : Set X) ∩ ball z ((r - δ) / √k)).ncard : ℝ) ≤
          ∫ x in ball z (r / √k), ‖kernel V (S.H k) x x‖ ∂V + K * max 1 C *
            ∫ x in ball z (r / √k), ∫ y in (ball z (r / √k))ᶜ,
              ‖kernel V (S.H k) x y‖ ^ 2 ∂V ∂V := by
  obtain ⟨K, hK, h⟩ := card_le_eigenvalueCount hS hδ hδ1
  refine ⟨K, hK, fun k hk Λ C hΛ hint z r hr ↦ ?_⟩
  obtain ⟨γ, hγ0, -, hγK, hcount⟩ := h k hk Λ C hΛ hint
  have h9 := eigenvalueCount_le (V := V) (S.isSectionSpace k)
    (measurableSet_ball (x := z) (ε := r / √k)) hγ0
  have hfin : ((Λ : Set X) ∩ ball z ((r - δ) / √k)).Finite := Λ.finite_toSet.inter_of_left _
  have hn := hcount z r hr
  rw [← hfin.cast_ncard_eq, Nat.cast_le] at hn
  refine le_trans (Nat.cast_le.mpr hn) (h9.trans ?_)
  gcongr

end FM
