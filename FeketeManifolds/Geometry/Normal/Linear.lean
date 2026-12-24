/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Defs

import TauCeti.Analysis.Complex.LeviForm.Basic

/-!
# The linear and Taylor algebra of normal coordinates

For a real function `u` with positive Levi form at `a` there is a complex linear change of
variables `A` with `levi u a (A z) = ‖z‖²`, and there is a holomorphic polynomial `q` of degree two
such that `u (a + w) - 2 Re q w - levi u a w` is the Taylor remainder of order three.
-/

@[expose] public noncomputable section

open Set Metric Filter Module
open scoped ContDiff Topology ComplexConjugate

namespace FM

variable {n : ℕ}

/-- A positive hermitian form on `ℂⁿ` has an orthonormal basis: in suitable linear coordinates it
is the Euclidean one. -/
theorem exists_linearEquiv_form_eq_norm_sq (B : Cn n →ₗ⋆[ℂ] Cn n →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hpos : ∀ v, v ≠ 0 → 0 < (B v v).re) :
    ∃ A : Cn n ≃L[ℂ] Cn n, ∀ z, B (A z) (A z) = (‖z‖ ^ 2 : ℝ) := by
  set b := EuclideanSpace.basisFun (Fin n) ℂ with hb
  set T : Cn n →ₗ[ℂ] Cn n := ∑ k, (B (b k)).smulRight (b k) with hT
  have hTB : ∀ v w, inner ℂ v (T w) = B v w := fun v w ↦ by
    conv_rhs => rw [← b.sum_repr v]
    simp only [hT, LinearMap.sum_apply, LinearMap.smulRight_apply, inner_sum, inner_smul_right,
      map_sum, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [b.repr_apply_apply, inner_conj_symm, mul_comm]
  have hsym : T.IsSymmetric := fun v w ↦ by
    rw [← inner_conj_symm, hTB, hTB]
    exact hB.eq w v
  have hd : finrank ℂ (Cn n) = n := finrank_euclideanSpace_fin
  set e := hsym.eigenvectorBasis hd
  set μ := hsym.eigenvalues hd
  have hTe : ∀ k, T (e k) = (μ k : ℂ) • e k := hsym.apply_eigenvectorBasis hd
  have hμpos : ∀ k, 0 < μ k := fun k ↦ by
    have h1 := hpos (e k) (e.orthonormal.ne_zero k)
    rwa [← hTB, hTe, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 k,
      RCLike.ofReal_one, one_pow, mul_one, Complex.ofReal_re] at h1
  set c : Fin n → ℂˣ := fun k ↦ Units.mk0 (((√(μ k))⁻¹ : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 (hμpos k)).ne')) with hc
  set A := (b.toBasis.equiv (e.toBasis.unitsSMul c) (Equiv.refl _)).toContinuousLinearEquiv
    with hA
  refine ⟨A, fun z ↦ ?_⟩
  have hAz : A z = ∑ k, (z k * (((√(μ k))⁻¹ : ℝ) : ℂ)) • e k := by
    conv_lhs => rw [← b.sum_repr z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : A (b k) = (((√(μ k))⁻¹ : ℝ) : ℂ) • e k := by
      simp [hA, hc, ← OrthonormalBasis.coe_toBasis, Basis.unitsSMul_apply, Units.smul_def]
    rw [map_smul, h1, smul_smul, hb, EuclideanSpace.basisFun_repr]
  have hTA : T (A z) = ∑ k, (z k * (((√(μ k))⁻¹ : ℝ) : ℂ) * μ k) • e k := by
    rw [hAz, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hTe, smul_smul]
  rw [← hTB, hTA]
  nth_rw 1 [hAz]
  rw [e.orthonormal.inner_sum, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2 : ((√(μ k) : ℝ) : ℂ) ^ 2 = μ k := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hμpos k).le]
  have h3 : ((√(μ k) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hμpos k)).ne'
  rw [map_mul, Complex.conj_ofReal, Complex.ofReal_pow, ← Complex.mul_conj', ← h2,
    Complex.ofReal_inv]
  field_simp

/-- A hermitian form that agrees with the Euclidean one on the diagonal is the scalar product. -/
theorem form_eq_inner_of_diag {B : Cn n →ₗ⋆[ℂ] Cn n →ₗ[ℂ] ℂ}
    (h : ∀ v, B v v = (‖v‖ ^ 2 : ℝ)) (v w : Cn n) : B v w = inner ℂ v w := by
  set C : Cn n →ₗ⋆[ℂ] Cn n →ₗ[ℂ] ℂ := B - (innerₛₗ ℂ : Cn n →ₗ⋆[ℂ] Cn n →ₗ[ℂ] ℂ) with hC
  have h0 : ∀ u, C u u = 0 := fun u ↦ by
    simp [hC, h, inner_self_eq_norm_sq_to_K]
  have h1 : ∀ x y, C x y + C y x = 0 := fun x y ↦ by
    have := h0 (x + y)
    simp only [map_add, LinearMap.add_apply, h0] at this
    linear_combination this
  have h2 := h1 v (Complex.I • w)
  simp only [map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, Complex.conj_I,
    smul_eq_mul] at h2
  have h3 : C v w = 0 := by
    have h4 := h1 v w
    have h5 : Complex.I * (C v w - C w v) = 0 := by linear_combination h2
    have h6 := (mul_eq_zero.1 h5).resolve_left Complex.I_ne_zero
    linear_combination (h4 + h6) / 2
  have := sub_eq_zero.1 (show B v w - inner ℂ v w = 0 by simpa [hC] using h3)
  exact this

/-- The holomorphic quadratic part of the second derivative of `u` at `a`. -/
def holoHess (u : Cn n → ℝ) (a : Cn n) : Cn n →ₗ[ℂ] Cn n →ₗ[ℂ] ℂ :=
  letI D := fderiv ℝ (fderiv ℝ u) a
  letI Q : Cn n → Cn n → ℂ := fun v w ↦
    (((D v w - D (Complex.I • v) (Complex.I • w) : ℝ) : ℂ) -
      Complex.I * ((D (Complex.I • v) w + D v (Complex.I • w) : ℝ) : ℂ)) / 4
  have hadd : ∀ v v' w, Q (v + v') w = Q v w + Q v' w := fun v v' w ↦ by
    simp only [Q, smul_add, map_add, add_apply]
    push_cast
    ring
  have hadd' : ∀ v w w', Q v (w + w') = Q v w + Q v w' := fun v w w' ↦ by
    simp only [Q, smul_add, map_add]
    push_cast
    ring
  have hreal : ∀ (r : ℝ) v w, Q (r • v) w = r * Q v w ∧ Q v (r • w) = r * Q v w := fun r v w ↦ by
    have hI : ∀ x : Cn n, Complex.I • r • x = r • Complex.I • x := fun x ↦ smul_comm _ _ _
    simp only [Q, hI, map_smul, smul_apply, smul_eq_mul]
    constructor <;>
    · push_cast
      ring
  have hI : ∀ v w, Q (Complex.I • v) w = Complex.I * Q v w ∧
      Q v (Complex.I • w) = Complex.I * Q v w := fun v w ↦ by
    have h2 : ∀ x : Cn n, Complex.I • Complex.I • x = -x := fun x ↦ by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    simp only [Q, h2, map_neg, neg_apply]
    constructor <;>
    · push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
  have hsmul : ∀ (c : ℂ) v w, Q (c • v) w = c * Q v w ∧ Q v (c • w) = c * Q v w := fun c v w ↦ by
    have hc : ∀ x : Cn n, c • x = c.re • x + c.im • Complex.I • x := fun x ↦ by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    constructor
    · rw [hc, hadd, (hreal _ _ _).1, (hreal _ _ _).1, (hI _ _).1]
      conv_rhs => rw [← Complex.re_add_im c]
      ring
    · rw [hc, hadd', (hreal _ _ _).2, (hreal _ _ _).2, (hI _ _).2]
      conv_rhs => rw [← Complex.re_add_im c]
      ring
  LinearMap.mk₂ ℂ Q hadd (fun c v w ↦ (hsmul c v w).1) hadd' (fun c v w ↦ (hsmul c v w).2)

/-- The real part of the holomorphic quadratic part. -/
theorem re_holoHess_self (u : Cn n → ℝ) (a w : Cn n) :
    (holoHess u a w w).re = (hess u a w w - hess u a (Complex.I • w) (Complex.I • w)) / 4 := by
  simp [holoHess, hess]

/-- The holomorphic polynomial of the second order Taylor expansion of `u` at `a`. -/
def taylorPoly (u : Cn n → ℝ) (a w : Cn n) : ℂ :=
  (u a : ℂ) / 2 + StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ u a) w * 2⁻¹ + holoHess u a w w * 2⁻¹

/-- The Taylor polynomial is entire. -/
theorem differentiable_taylorPoly (u : Cn n → ℝ) (a : Cn n) :
    Differentiable ℂ (taylorPoly u a) := by
  have h1 : Differentiable ℂ fun w ↦ StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ u a) w :=
    (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ u a)).differentiable
  have h2 : Differentiable ℂ fun w ↦ holoHess u a w w :=
    ((holoHess u a).toContinuousBilinearMap.differentiable.clm_apply differentiable_id)
  exact ((h1.mul_const (2⁻¹ : ℂ)).const_add _).add (h2.mul_const (2⁻¹ : ℂ))

/-- The second order Taylor expansion, split into its pluriharmonic part and the Levi form. -/
theorem two_mul_re_taylorPoly_add_levi (u : Cn n → ℝ) (a w : Cn n) :
    2 * (taylorPoly u a w).re + levi u a w =
      u a + fderiv ℝ u a w + hess u a w w / 2 := by
  have h1 : (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ u a) w).re = fderiv ℝ u a w := by
    simp [StrongDual.extendRCLike_apply]
  have h2 : (taylorPoly u a w).re = u a / 2 + fderiv ℝ u a w / 2 +
      (holoHess u a w w).re / 2 := by
    simp [taylorPoly, h1, ← div_eq_mul_inv]
  rw [h2, re_holoHess_self, levi]
  ring

/-- Taylor's formula of order two with a remainder of order three, from a bound on the derivative
of the second derivative. -/
theorem abs_taylor_remainder_le {u : Cn n → ℝ} {a w : Cn n} {O : Set (Cn n)} (hO : IsOpen O)
    (hu : ContDiffOn ℝ ∞ u O) {T : ℝ} (hsub : closedBall a ‖w‖ ⊆ O)
    (hT : ∀ z ∈ closedBall a ‖w‖,
      ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) a‖ ≤ T * ‖w‖) (hT0 : 0 ≤ T) :
    |u (a + w) - u a - fderiv ℝ u a w - hess u a w w / 2| ≤ T * ‖w‖ ^ 3 := by
  have ha : a ∈ closedBall a ‖w‖ := mem_closedBall_self (norm_nonneg _)
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ u) O := hu.fderiv_of_isOpen hO (by simp)
  have hdiff : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Cn n → E},
      ContDiffOn ℝ ∞ f O → ∀ z ∈ closedBall a ‖w‖, DifferentiableAt ℝ f z := fun hf z hz ↦
    (hf.contDiffAt (hO.mem_nhds (hsub hz))).differentiableAt (by simp)
  set D := fderiv ℝ (fderiv ℝ u) a with hD
  have hD1 : ∀ z ∈ closedBall a ‖w‖,
      ‖fderiv ℝ u z - fderiv ℝ u a - D (z - a)‖ ≤ T * ‖w‖ * ‖w‖ := fun z hz ↦ by
    have := (convex_closedBall a ‖w‖).norm_image_sub_le_of_norm_fderiv_le' (φ := D)
      (hdiff h1) hT ha hz
    exact this.trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz)
      (mul_nonneg hT0 (norm_nonneg _)))
  set g : Cn n → ℝ := fun z ↦ u z - fderiv ℝ u a (z - a) - D (z - a) (z - a) / 2 with hg
  have h2le : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  have hsymm : ∀ x y, D x y = D y x :=
    ((hu.contDiffAt (hO.mem_nhds (hsub ha))).isSymmSndFDerivAt (by simp [h2le])).eq
  have hg' : ∀ z ∈ closedBall a ‖w‖,
      HasFDerivAt g (fderiv ℝ u z - fderiv ℝ u a - D (z - a)) z := fun z hz ↦ by
    have hs : HasFDerivAt (fun z : Cn n ↦ z - a) (ContinuousLinearMap.id ℝ (Cn n)) z :=
      (hasFDerivAt_id z).sub_const a
    have hl : HasFDerivAt (fun z ↦ fderiv ℝ u a (z - a)) (fderiv ℝ u a) z :=
      (fderiv ℝ u a).hasFDerivAt.comp z hs
    have hq := (D.hasFDerivAt.comp z hs).clm_apply hs
    refine (((hdiff hu z hz).hasFDerivAt.sub hl).sub (hq.mul_const (2⁻¹ : ℝ))).congr_fderiv ?_
    ext h
    simp [map_sub, hsymm h z, hsymm h a]
    ring
  have haw : a + w ∈ closedBall a ‖w‖ := by simp [dist_eq_norm]
  have := (convex_closedBall a ‖w‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ (hg' z hz).hasFDerivWithinAt) hD1 ha haw
  have e1 : g (a + w) - g a = u (a + w) - u a - fderiv ℝ u a w - hess u a w w / 2 := by
    simp only [hg, add_sub_cancel_left, sub_self, map_zero, hess, ← hD]
    ring
  rw [e1, Real.norm_eq_abs, add_sub_cancel_left] at this
  exact this.trans_eq (by ring)

/-- At a point of positive Levi form there are linear coordinates in which the Levi form is the
Euclidean one. -/
theorem exists_levi_eq_norm_sq {u : Cn n → ℝ} {a : Cn n} (hu : ContDiffAt ℝ 2 u a)
    (hpos : ∀ v, v ≠ 0 → 0 < levi u a v) :
    ∃ A : Cn n ≃L[ℂ] Cn n, ∀ z, levi u a (A z) = ‖z‖ ^ 2 := by
  have hre : ∀ v, levi u a v = (TauCeti.leviForm u a v v).re := fun v ↦ by simp [levi, hess]
  obtain ⟨A, hA⟩ := exists_linearEquiv_form_eq_norm_sq (TauCeti.leviForm u a)
    (TauCeti.isSymm_leviForm hu) fun v hv ↦ hre v ▸ hpos v hv
  exact ⟨A, fun z ↦ by rw [hre, hA, Complex.ofReal_re]⟩

/-- The linear change of variables of `exists_levi_eq_norm_sq` and its inverse are bounded in terms
of the bounds of the Levi form. -/
theorem norm_le_of_levi_eq_norm_sq {u : Cn n → ℝ} {a : Cn n} {A : Cn n ≃L[ℂ] Cn n}
    (hA : ∀ z, levi u a (A z) = ‖z‖ ^ 2) {B : ℝ} (hB : 1 ≤ B)
    (hlow : ∀ v, ‖v‖ ^ 2 ≤ B * levi u a v) (hup : ∀ v, levi u a v ≤ B * ‖v‖ ^ 2) :
    (∀ z, ‖A z‖ ≤ B * ‖z‖) ∧ ∀ v, ‖A.symm v‖ ≤ B * ‖v‖ := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have h : ∀ (x y : ℝ), 0 ≤ y → x ^ 2 ≤ B * y ^ 2 → x ≤ B * y := fun x y hy h ↦ by
    refine le_of_sq_le_sq ?_ (mul_nonneg hB0 hy)
    rw [mul_pow]
    exact h.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hB two_ne_zero) (sq_nonneg _))
  refine ⟨fun z ↦ h _ _ (norm_nonneg _) ?_, fun v ↦ h _ _ (norm_nonneg _) ?_⟩
  · have h1 := hlow (A z)
    rwa [hA] at h1
  · have h1 := hA (A.symm v)
    rw [A.apply_symm_apply] at h1
    rw [← h1]
    exact hup v

end FM
