/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Expectation
public import BetaEnsembles.Sphere.Stereographic

/-!
# The sections on the sphere (p. 379–380, p. 385)

The sections of `𝒪(d)` on `𝕊² = ℂℙ¹` are the polynomials of degree at most `d` in the stereographic
coordinate `z`, with the norm `|p(z)| (1 + |z|²)^{-d/2}`. They are written here as functions on the
sphere with a unit vector `(u₀, u₁) ∈ ℂ²` over each point, `z = u₀ / u₁`. For `N` points the degree
is `d = N - 1`, and the Bergman kernel is `|K(P, Q)| = N (1 - ‖P - Q‖² / 4)^{(N - 1) / 2}`.

## Implementation notes

The identity `u₀ conj u₁ = (a + i b) / 2`, valid also at the north pole, gives the continuity of the
products of monomials and the hermitian products of the vectors of two points. In (2.2) the integral
is decomposed in the shells `j / √N ≤ ‖P - Q‖ < (j + 1) / √N`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Module
open scoped ComplexConjugate ENNReal

namespace BetaEnsembles

open FM (IsSectionSpace IsONB kernel)

/-- The second homogeneous coordinate `u₁ = √((1 - h) / 2)` of the point `(a, b, h)`. -/
def homogTwo (P : S2) : ℂ := (√((1 - (P : EuclideanSpace ℝ (Fin 3)) 2) / 2) : ℝ)

/-- The first homogeneous coordinate `u₀ = (a + i b) / (2 u₁)`, and `u₀ = 1` at the north pole. -/
def homogOne (P : S2) : ℂ :=
  if homogTwo P = 0 then 1 else
    ((P : EuclideanSpace ℝ (Fin 3)) 0 + (P : EuclideanSpace ℝ (Fin 3)) 1 * Complex.I) /
      (2 * homogTwo P)

private theorem coord_le_one (P : S2) : (P : EuclideanSpace ℝ (Fin 3)) 2 ≤ 1 := by
  have := PiLp.norm_apply_le (P : EuclideanSpace ℝ (Fin 3)) 2
  rw [norm_eq_of_mem_sphere, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

private theorem neg_one_le_coord (P : S2) : -1 ≤ (P : EuclideanSpace ℝ (Fin 3)) 2 := by
  have := PiLp.norm_apply_le (P : EuclideanSpace ℝ (Fin 3)) 2
  rw [norm_eq_of_mem_sphere, Real.norm_eq_abs] at this
  exact (abs_le.1 this).1

private theorem sum_sq_coord (P : S2) :
    (P : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (P : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (P : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  have := EuclideanSpace.real_norm_sq_eq (P : EuclideanSpace ℝ (Fin 3))
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_three, one_pow] at this
  exact this.symm

private theorem conj_homogTwo (P : S2) : conj (homogTwo P) = homogTwo P := Complex.conj_ofReal _

private theorem homogTwo_sq (P : S2) :
    homogTwo P ^ 2 = (((1 - (P : EuclideanSpace ℝ (Fin 3)) 2) / 2 : ℝ) : ℂ) := by
  rw [homogTwo, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith [coord_le_one P])]

/-- The key identity `u₀ conj u₁ = (a + i b) / 2`, also at the north pole. -/
private theorem homogOne_mul_homogTwo (P : S2) :
    homogOne P * homogTwo P =
      ((P : EuclideanSpace ℝ (Fin 3)) 0 + (P : EuclideanSpace ℝ (Fin 3)) 1 * Complex.I) / 2 := by
  by_cases h : homogTwo P = 0
  · have h2 : (P : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
      have := homogTwo_sq P
      rw [h, zero_pow two_ne_zero, eq_comm, Complex.ofReal_eq_zero] at this
      linarith
    have h01 := sum_sq_coord P
    rw [h2] at h01
    have h0 : (P : EuclideanSpace ℝ (Fin 3)) 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg ((P : EuclideanSpace ℝ (Fin 3)) 0),
        sq_nonneg ((P : EuclideanSpace ℝ (Fin 3)) 1)])
    have h1 : (P : EuclideanSpace ℝ (Fin 3)) 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg ((P : EuclideanSpace ℝ (Fin 3)) 0),
        sq_nonneg ((P : EuclideanSpace ℝ (Fin 3)) 1)])
    simp [h, h0, h1]
  · rw [homogOne, ite_eq_right h]
    field_simp

private theorem norm_homogTwo_sq (P : S2) :
    ‖homogTwo P‖ ^ 2 = (1 - (P : EuclideanSpace ℝ (Fin 3)) 2) / 2 := by
  rw [homogTwo, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by linarith [coord_le_one P])]

private theorem norm_homogOne_sq (P : S2) :
    ‖homogOne P‖ ^ 2 = (1 + (P : EuclideanSpace ℝ (Fin 3)) 2) / 2 := by
  by_cases h : homogTwo P = 0
  · have h2 : (P : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
      have := norm_homogTwo_sq P
      rw [h, norm_zero] at this
      linarith
    rw [homogOne, ite_eq_left h, h2]
    norm_num
  · have h1 := congrArg (‖·‖ ^ 2) (homogOne_mul_homogTwo P)
    simp only [norm_mul, mul_pow, norm_div, div_pow, Complex.norm_ofNat] at h1
    rw [Complex.sq_norm (_ + _), Complex.normSq_add_mul_I, norm_homogTwo_sq] at h1
    have h3 : 1 - (P : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := fun h0 ↦ h <| by
      rw [homogTwo, h0, zero_div, Real.sqrt_zero, Complex.ofReal_zero]
    have h4 := sum_sq_coord P
    refine mul_right_cancel₀ (div_ne_zero h3 two_ne_zero) (h1.trans ?_)
    linear_combination (1 / 4 : ℝ) * h4

/-- The vector `(u₀, u₁)` is a unit vector. -/
theorem norm_homog (P : S2) : ‖homogOne P‖ ^ 2 + ‖homogTwo P‖ ^ 2 = 1 := by
  rw [norm_homogOne_sq, norm_homogTwo_sq]
  ring

private theorem re_cross (P Q : S2) :
    (homogOne P * conj (homogOne Q) * conj (homogTwo P * conj (homogTwo Q))).re =
      ((P : EuclideanSpace ℝ (Fin 3)) 0 * (Q : EuclideanSpace ℝ (Fin 3)) 0 +
        (P : EuclideanSpace ℝ (Fin 3)) 1 * (Q : EuclideanSpace ℝ (Fin 3)) 1) / 4 := by
  have h : homogOne P * conj (homogOne Q) * conj (homogTwo P * conj (homogTwo Q)) =
      (homogOne P * homogTwo P) * conj (homogOne Q * homogTwo Q) := by
    simp only [map_mul, conj_homogTwo]
    ring
  rw [h, homogOne_mul_homogTwo, homogOne_mul_homogTwo]
  simp only [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
    Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im]
  ring

private theorem dist_sq_S2 (P Q : S2) :
    dist P Q ^ 2 = 2 - 2 * ((P : EuclideanSpace ℝ (Fin 3)) 0 * (Q : EuclideanSpace ℝ (Fin 3)) 0 +
        (P : EuclideanSpace ℝ (Fin 3)) 1 * (Q : EuclideanSpace ℝ (Fin 3)) 1 +
        (P : EuclideanSpace ℝ (Fin 3)) 2 * (Q : EuclideanSpace ℝ (Fin 3)) 2) := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]
  linear_combination sum_sq_coord P + sum_sq_coord Q

/-- The hermitian product of the vectors of two points. -/
theorem norm_homog_mul_conj_add (P Q : S2) :
    ‖homogOne P * conj (homogOne Q) + homogTwo P * conj (homogTwo Q)‖ ^ 2 =
      1 - dist P Q ^ 2 / 4 := by
  rw [Complex.sq_norm, Complex.normSq_add, re_cross, ← Complex.sq_norm, ← Complex.sq_norm,
    norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_conj, Complex.norm_conj,
    norm_homogOne_sq, norm_homogOne_sq, norm_homogTwo_sq, norm_homogTwo_sq, dist_sq_S2]
  ring

/-- The determinant of the vectors of two points is half the distance. -/
theorem norm_homog_det (P Q : S2) :
    ‖homogOne P * homogTwo Q - homogOne Q * homogTwo P‖ = dist P Q / 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have h : (homogOne P * homogTwo Q * conj (homogOne Q * homogTwo P)).re =
      ((P : EuclideanSpace ℝ (Fin 3)) 0 * (Q : EuclideanSpace ℝ (Fin 3)) 0 +
        (P : EuclideanSpace ℝ (Fin 3)) 1 * (Q : EuclideanSpace ℝ (Fin 3)) 1) / 4 := by
    rw [← re_cross P Q]
    simp only [map_mul, conj_homogTwo]
    ring_nf
  rw [Complex.sq_norm, Complex.normSq_sub, h, ← Complex.sq_norm, ← Complex.sq_norm,
    norm_mul, norm_mul, mul_pow, mul_pow, norm_homogOne_sq, norm_homogOne_sq, norm_homogTwo_sq,
    norm_homogTwo_sq, div_pow, dist_sq_S2]
  ring

/-- The monomials `√((d+1) (d choose j)) u₀ʲ u₁^{d-j}`. -/
def sphereMonomial (d : ℕ) (j : Fin (d + 1)) (P : S2) : ℂ :=
  (√((d + 1) * d.choose j) : ℝ) * (homogOne P ^ (j : ℕ) * homogTwo P ^ (d - j))

/-- The space of sections of `𝒪(d)`. -/
def sphereSections (d : ℕ) : Submodule ℂ (S2 → ℂ) := Submodule.span ℂ (range (sphereMonomial d))

private theorem continuous_sphereMonomial_mul_conj_of_le (d : ℕ) {i j : Fin (d + 1)}
    (hij : i ≤ j) : Continuous fun P ↦ sphereMonomial d i P * conj (sphereMonomial d j P) := by
  have h : ∀ P : S2, sphereMonomial d i P * conj (sphereMonomial d j P) =
      (√((d + 1) * d.choose i) : ℝ) * (√((d + 1) * d.choose j) : ℝ) *
      ((((1 + (P : EuclideanSpace ℝ (Fin 3)) 2) / 2 : ℝ) : ℂ) ^ (i : ℕ) *
      ((((P : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) -
        (P : EuclideanSpace ℝ (Fin 3)) 1 * Complex.I) / 2) ^ ((j : ℕ) - i) *
      (((1 - (P : EuclideanSpace ℝ (Fin 3)) 2) / 2 : ℝ) : ℂ) ^ (d - j)) := by
    intro P
    have h1 : (((1 + (P : EuclideanSpace ℝ (Fin 3)) 2) / 2 : ℝ) : ℂ) =
        homogOne P * conj (homogOne P) := by
      rw [Complex.mul_conj', ← norm_homogOne_sq, Complex.ofReal_pow]
    have h2 : (((P : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) -
          (P : EuclideanSpace ℝ (Fin 3)) 1 * Complex.I) / 2 =
        conj (homogOne P) * homogTwo P := by
      have := congrArg conj (homogOne_mul_homogTwo P)
      simp only [map_mul, map_div₀, map_add, Complex.conj_ofReal, Complex.conj_I,
        map_ofNat, conj_homogTwo] at this
      rw [this]
      ring
    have : (j : ℕ) ≤ d := Nat.le_of_lt_succ j.isLt
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show (i : ℕ) ≤ j from hij)
    have hk1 : (j : ℕ) - i = k := by omega
    have hk2 : d - (i : ℕ) = (d - j) + k := by omega
    rw [h1, h2, ← homogTwo_sq, hk1]
    simp only [sphereMonomial, map_mul, map_pow, Complex.conj_ofReal, conj_homogTwo]
    rw [hk2, hk]
    ring
  simp only [h]
  fun_prop

private theorem continuous_sphereMonomial_mul_conj (d : ℕ) (i j : Fin (d + 1)) :
    Continuous fun P ↦ sphereMonomial d i P * conj (sphereMonomial d j P) := by
  rcases le_total i j with h | h
  · exact continuous_sphereMonomial_mul_conj_of_le d h
  · refine (Complex.continuous_conj.comp
      (continuous_sphereMonomial_mul_conj_of_le d h)).congr fun P ↦ ?_
    rw [Function.comp_apply, map_mul, Complex.conj_conj, mul_comm]

/-- The products of a section and a conjugate section are continuous on the sphere. -/
theorem isSectionSpace_sphereSections (d : ℕ) : IsSectionSpace (sphereSections d) := by
  refine ⟨FiniteDimensional.span_of_finite ℂ (finite_range _), fun s hs t ht ↦ ?_⟩
  induction hs using Submodule.span_induction with
  | mem s hs =>
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨i, rfl⟩ := hs
      obtain ⟨j, rfl⟩ := ht
      exact continuous_sphereMonomial_mul_conj d i j
    | zero => simpa using continuous_const
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, map_add, mul_add]
      exact hx.add hy
    | smul c x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm _ (conj c)]
      exact hx.const_mul _
  | zero => simpa using continuous_const
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, add_mul]
    exact hx.add hy
  | smul c x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact hx.const_mul _

private theorem homog_invStereo (z : ℂ) :
    homogTwo (invStereo z) = ((√(1 + ‖z‖ ^ 2) : ℝ) : ℂ)⁻¹ ∧
      homogOne (invStereo z) = z * ((√(1 + ‖z‖ ^ 2) : ℝ) : ℂ)⁻¹ := by
  have h : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hs : (0 : ℝ) < √(1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 h
  have h2 : homogTwo (invStereo z) = ((√(1 + ‖z‖ ^ 2) : ℝ) : ℂ)⁻¹ := by
    have : (1 - (invStereo z : EuclideanSpace ℝ (Fin 3)) 2) / 2 = (1 + ‖z‖ ^ 2)⁻¹ := by
      change (1 - (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)) / 2 = _
      field_simp
      ring
    rw [homogTwo, this, Real.sqrt_inv, Complex.ofReal_inv]
  refine ⟨h2, ?_⟩
  have hsC : ((√(1 + ‖z‖ ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hsq : ((√(1 + ‖z‖ ^ 2) : ℝ) : ℂ) ^ 2 = 1 + (‖z‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h.le]
    push_cast
    rfl
  have : (1 + (‖z‖ : ℂ) ^ 2) ≠ 0 := hsq ▸ pow_ne_zero 2 hsC
  have h3 := homogOne_mul_homogTwo (invStereo z)
  have h4 : ((invStereo z : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
      (invStereo z : EuclideanSpace ℝ (Fin 3)) 1 * Complex.I = 2 * z / (1 + (‖z‖ : ℂ) ^ 2) := by
    change ((2 * z.re / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) +
      ((2 * z.im / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I = _
    conv_rhs => rw [← Complex.re_add_im z]
    rw [Complex.re_add_im z]
    conv_rhs => arg 1; rw [← Complex.re_add_im z]
    push_cast
    ring
  rw [h2, h4, ← hsq] at h3
  field_simp at h3
  field_simp
  linear_combination h3

private theorem sphereMonomial_invStereo (d : ℕ) (j : Fin (d + 1)) (z : ℂ) :
    sphereMonomial d j (invStereo z) =
      (√((d + 1) * d.choose j) : ℝ) * (z ^ (j : ℕ) * ((√(1 + ‖z‖ ^ 2) : ℝ) : ℂ)⁻¹ ^ d) := by
  have hj : (j : ℕ) ≤ d := Nat.le_of_lt_succ j.isLt
  rw [sphereMonomial, (homog_invStereo z).1, (homog_invStereo z).2, mul_pow, mul_assoc (z ^ _),
    ← pow_add, Nat.add_sub_cancel' hj]

/-- The monomials are orthonormal. -/
theorem integral_sphereMonomial (d : ℕ) (i j : Fin (d + 1)) :
    ∫ P, sphereMonomial d i P * conj (sphereMonomial d j P) ∂sphereArea =
      if i = j then 1 else 0 := by
  have hz : ∀ z : ℂ, sphereMonomial d i (invStereo z) * conj (sphereMonomial d j (invStereo z)) =
      ((√((d + 1) * d.choose i) : ℝ) * (√((d + 1) * d.choose j) : ℝ) : ℂ) *
        (z ^ (i : ℕ) * conj z ^ (j : ℕ) / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ d) := by
    intro z
    have hsq : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) = ((√(1 + ‖z‖ ^ 2) : ℝ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    rw [sphereMonomial_invStereo, sphereMonomial_invStereo, hsq]
    simp only [map_mul, map_pow, map_inv₀, Complex.conj_ofReal, inv_pow]
    ring
  rw [← map_invStereo_planarArea, integral_map continuous_invStereo.aemeasurable
    (continuous_sphereMonomial_mul_conj d i j).aestronglyMeasurable]
  simp only [hz]
  rw [integral_const_mul]
  split_ifs with h
  · subst h
    have hi : (i : ℕ) ≤ d := Nat.le_of_lt_succ i.isLt
    have hr : ∀ z : ℂ, z ^ (i : ℕ) * conj z ^ (i : ℕ) / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ d =
        ((‖z‖ ^ (2 * (i : ℕ)) / (1 + ‖z‖ ^ 2) ^ d : ℝ) : ℂ) := fun z ↦ by
      rw [← mul_pow, Complex.mul_conj', ← pow_mul]
      push_cast
      rfl
    simp only [hr]
    rw [integral_complex_ofReal, integral_planarArea_pow hi, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_eq_one]
    have hf : (d.choose i : ℝ) * (i : ℕ).factorial * (d - i).factorial = d.factorial :=
      mod_cast Nat.choose_mul_factorial_mul_factorial hi
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    linear_combination hf
  · rw [integral_planarArea_mul_conj (Fin.val_injective.ne h), mul_zero]

/-- The monomials are a basis. -/
theorem exists_basis_sphereSections (d : ℕ) :
    ∃ b : Basis (Fin (d + 1)) ℂ (sphereSections d), ∀ j, (b j : S2 → ℂ) = sphereMonomial d j := by
  have hli : LinearIndependent ℂ (sphereMonomial d) := by
    refine Fintype.linearIndependent_iff.2 fun g hg j ↦ ?_
    have h : ∀ P, ∑ i, g i * (sphereMonomial d i P * conj (sphereMonomial d j P)) = 0 := by
      intro P
      have := congrFun hg P
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [← mul_assoc, ← Finset.sum_mul, this, zero_mul]
    have h2 := integral_finsetSum (μ := sphereArea) Finset.univ
      (f := fun i P ↦ g i * (sphereMonomial d i P * conj (sphereMonomial d j P))) fun i _ ↦
      ((continuous_sphereMonomial_mul_conj d i j).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _
    simp only [h, integral_zero, integral_const_mul, integral_sphereMonomial, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
    exact h2.symm
  exact ⟨Basis.span hli, fun j ↦ congrArg Subtype.val (Basis.span_apply hli j)⟩

private theorem kernel_sphereSections (d : ℕ) (P Q : S2) :
    kernel sphereArea (sphereSections d) P Q = ((d + 1 : ℕ) : ℂ) *
      (homogOne P * conj (homogOne Q) + homogTwo P * conj (homogTwo Q)) ^ d := by
  obtain ⟨b, hb⟩ := exists_basis_sphereSections d
  have hN : finrank ℂ (sphereSections d) = d + 1 := by
    rw [finrank_eq_card_basis b, Fintype.card_fin]
  set b' := b.reindex (finCongr hN.symm) with hb'
  have hcoe : ∀ i, (b' i : S2 → ℂ) = sphereMonomial d (finCongr hN i) := fun i ↦ by
    rw [hb', Basis.reindex_apply, hb]
    rfl
  have honb : IsONB sphereArea (sphereSections d) b' := fun i j ↦ by
    simp only [FM.ip, hcoe, integral_sphereMonomial, (finCongr hN).injective.eq_iff]
  rw [FM.kernel_eq_sum (isSectionSpace_sphereSections d) honb]
  simp only [hcoe]
  rw [Equiv.sum_comp (finCongr hN)
    fun j ↦ sphereMonomial d j P * conj (sphereMonomial d j Q), add_pow, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : ((√((d + 1) * d.choose j) : ℝ) : ℂ) ^ 2 = ((d + 1 : ℕ) : ℂ) * (d.choose j : ℕ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  simp only [sphereMonomial, map_mul, map_pow, Complex.conj_ofReal, mul_pow]
  linear_combination (homogOne P ^ (j : ℕ) * conj (homogOne Q) ^ (j : ℕ) *
    homogTwo P ^ (d - j) * conj (homogTwo Q) ^ (d - j)) * hc

/-- The Bergman kernel is explicit (p. 385). -/
theorem norm_kernel_sphereSections (d : ℕ) (P Q : S2) :
    ‖kernel sphereArea (sphereSections d) P Q‖ ^ 2 =
      ((d + 1 : ℕ) : ℝ) ^ 2 * (1 - dist P Q ^ 2 / 4) ^ d := by
  rw [kernel_sphereSections, norm_mul, Complex.norm_natCast, norm_pow, mul_pow, pow_right_comm,
    norm_homog_mul_conj_add]

/-- The Bergman kernel in the stereographic coordinate, as it is printed on p. 385, for `k = d + 1`
points. -/
theorem norm_kernel_invStereo (d : ℕ) (z w : ℂ) :
    ‖kernel sphereArea (sphereSections d) (invStereo z) (invStereo w)‖ ^ 2 =
      ((d + 1 : ℕ) : ℝ) ^ 2 * (1 - ‖z - w‖ ^ 2 / ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2))) ^ d := by
  have h : dist (invStereo z) (invStereo w) ^ 2 / 4 =
      ‖z - w‖ ^ 2 / ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
    rw [dist_invStereo, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    ring
  rw [norm_kernel_sphereSections, h]

/-- The Gaussian decay of the kernel (p. 385). -/
theorem norm_kernel_sphereSections_le (d : ℕ) (P Q : S2) :
    ‖kernel sphereArea (sphereSections d) P Q‖ ^ 2 ≤
      Real.exp 1 * ((d + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-((d + 1 : ℕ) * dist P Q ^ 2 / 4)) := by
  rw [norm_kernel_sphereSections, mul_comm (Real.exp 1), mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  set t := dist P Q ^ 2 / 4 with ht
  have h0 : 0 ≤ 1 - t := ht ▸ norm_homog_mul_conj_add P Q ▸ sq_nonneg _
  refine (pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg t) d).trans ?_
  rw [← Real.exp_natCast_mul, Real.exp_le_exp, mul_div_assoc, ← ht]
  push_cast
  linarith

/-- The Bergman measure is the area (p. 384). -/
theorem bergmanMeasure_sphereSections (d : ℕ) :
    bergmanMeasure sphereArea (sphereSections d) = sphereArea := by
  obtain ⟨b, -⟩ := exists_basis_sphereSections d
  have hN : finrank ℂ (sphereSections d) = d + 1 := by
    rw [finrank_eq_card_basis b, Fintype.card_fin]
  have h : ∀ P : S2, ‖kernel sphereArea (sphereSections d) P P‖ = (d + 1 : ℕ) := fun P ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ?_
    rw [norm_kernel_sphereSections, dist_self]
    simp
  have h1 : (fun P : S2 ↦ ENNReal.ofReal
      (‖kernel sphereArea (sphereSections d) P P‖ / finrank ℂ (sphereSections d))) = 1 := by
    funext P
    rw [h, hN, div_self (by positivity), ENNReal.ofReal_one, Pi.one_apply]
  rw [bergmanMeasure, h1, withDensity_one]

private theorem sphereArea_real_closedBall_le (Q : S2) {r : ℝ} (h0 : 0 ≤ r) :
    sphereArea.real (closedBall Q r) ≤ r ^ 2 / 4 := by
  rcases le_or_gt r 2 with h | h
  · exact (sphereArea_real_closedBall Q h0 h).le
  · refine (measureReal_le_one (μ := sphereArea) (s := closedBall Q r)).trans ?_
    nlinarith

private theorem summable_shells :
    Summable fun j : ℕ ↦ ((j : ℝ) + 1) ^ 3 * Real.exp (-(j : ℝ) ^ 2 / 8) := by
  set q := Real.exp (-(1 / 8)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq0.le, hq, Real.exp_lt_one_iff]
    norm_num
  have h := ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ 3 * q ^ n) 1).2
    (summable_pow_mul_geometric_of_norm_lt_one 3 hq1)).mul_right q⁻¹
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_) h
  rw [pow_succ q, mul_assoc, mul_assoc, mul_inv_cancel₀ hq0.ne', mul_one, Nat.cast_add_one, hq,
    ← Real.exp_natCast_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have : (j : ℝ) ≤ (j : ℝ) ^ 2 := mod_cast Nat.le_self_pow two_ne_zero j
  linarith

/-- The decomposition in shells `j / s ≤ ρ < (j + 1) / s`. -/
private theorem mul_exp_le_sum_shells {ρ s : ℝ} (h0 : 0 ≤ ρ) (hs : 0 < s) {M : ℕ}
    (hM : ρ * s < M) :
    ρ * Real.exp (-(s ^ 2 * ρ ^ 2) / 8) ≤ ∑ j ∈ Finset.range M,
      (Iic (((j : ℝ) + 1) / s)).indicator
        (fun _ ↦ ((j : ℝ) + 1) / s * Real.exp (-(j : ℝ) ^ 2 / 8)) ρ := by
  set k := ⌊ρ * s⌋₊
  have hk1 : (k : ℝ) ≤ ρ * s := Nat.floor_le (by positivity)
  have hk2 : ρ * s < k + 1 := Nat.lt_floor_add_one _
  have hkM : k ∈ Finset.range M :=
    Finset.mem_range.2 ((Nat.floor_lt (by positivity)).2 hM)
  have hρ : ρ ≤ ((k : ℝ) + 1) / s := (le_div_iff₀ hs).2 hk2.le
  refine le_trans ?_ (Finset.single_le_sum
    (fun j _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _) hkM)
  rw [indicator_of_mem (mem_Iic.2 hρ)]
  refine mul_le_mul hρ (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (by positivity)
  have : (k : ℝ) ^ 2 ≤ (ρ * s) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk1 2
  nlinarith

private theorem integral_dist_mul_exp_le (Q : S2) {s : ℝ} (hs : 0 < s) :
    ∫ P, dist P Q * Real.exp (-(s ^ 2 * dist P Q ^ 2) / 8) ∂sphereArea ≤
      (∑' j : ℕ, ((j : ℝ) + 1) ^ 3 * Real.exp (-(j : ℝ) ^ 2 / 8)) / (4 * s ^ 3) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * s)
  set c : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1) / s * Real.exp (-(j : ℝ) ^ 2 / 8) with hc
  have hint : ∀ j : ℕ, Integrable ((closedBall Q (((j : ℝ) + 1) / s)).indicator fun _ ↦ c j)
      sphereArea := fun j ↦ (integrable_const _).indicator measurableSet_closedBall
  have h1 : ∫ P, dist P Q * Real.exp (-(s ^ 2 * dist P Q ^ 2) / 8) ∂sphereArea ≤
      ∫ P, ∑ j ∈ Finset.range M,
        (closedBall Q (((j : ℝ) + 1) / s)).indicator (fun _ ↦ c j) P ∂sphereArea := by
    refine integral_mono ?_ (integrable_finsetSum _ fun j _ ↦ hint j) fun P ↦ ?_
    · exact (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _))
    have h2 : dist P Q ≤ 2 := by
      have := dist_le_norm_add_norm (P : EuclideanSpace ℝ (Fin 3)) Q
      rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere] at this
      rw [Subtype.dist_eq]
      linarith
    exact mul_exp_le_sum_shells dist_nonneg hs
      ((mul_le_mul_of_nonneg_right h2 hs.le).trans_lt hM)
  refine h1.trans ?_
  rw [integral_finsetSum _ fun j _ ↦ hint j]
  have h3 : ∀ j ∈ Finset.range M,
      ∫ P, (closedBall Q (((j : ℝ) + 1) / s)).indicator (fun _ ↦ c j) P ∂sphereArea ≤
        ((j : ℝ) + 1) ^ 3 * Real.exp (-(j : ℝ) ^ 2 / 8) / (4 * s ^ 3) := fun j _ ↦ by
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (sphereArea_real_closedBall_le Q (by positivity))
      (by positivity)).trans_eq ?_
    simp only [hc]
    ring
  refine (Finset.sum_le_sum h3).trans ?_
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right
    (summable_shells.sum_le_tsum _ fun j _ ↦ by positivity) (by positivity)

/-- The estimate (2.2) on the sphere. -/
theorem exists_integral_dist_mul_kernel_sphere_le :
    ∃ C : ℝ, ∀ (d : ℕ) (Q : S2), ∫ P, dist P Q * ‖kernel sphereArea (sphereSections d) P Q‖
      ∂sphereArea ≤ C / √(d + 1 : ℕ) := by
  set S := ∑' j : ℕ, ((j : ℝ) + 1) ^ 3 * Real.exp (-(j : ℝ) ^ 2 / 8)
  refine ⟨√(Real.exp 1) * S / 4, fun d Q ↦ ?_⟩
  set s := √(d + 1 : ℕ)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : ((d + 1 : ℕ) : ℝ) = s ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have hK : ∀ P, ‖kernel sphereArea (sphereSections d) P Q‖ ≤
      √(Real.exp 1) * s ^ 2 * Real.exp (-(s ^ 2 * dist P Q ^ 2) / 8) := fun P ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
      ((norm_kernel_sphereSections_le d P Q).trans_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (Real.exp_nonneg _), hs2, ← Real.exp_natCast_mul]
    ring_nf
  calc ∫ P, dist P Q * ‖kernel sphereArea (sphereSections d) P Q‖ ∂sphereArea
      ≤ ∫ P, √(Real.exp 1) * s ^ 2 *
          (dist P Q * Real.exp (-(s ^ 2 * dist P Q ^ 2) / 8)) ∂sphereArea := by
        refine integral_mono_of_nonneg (ae_of_all _ fun P ↦ by positivity) ?_
          (ae_of_all _ fun P ↦ ?_)
        · exact (Continuous.integrable_of_hasCompactSupport (by fun_prop)
            (HasCompactSupport.of_compactSpace _))
        · exact (mul_le_mul_of_nonneg_left (hK P) dist_nonneg).trans_eq (by ring)
    _ ≤ √(Real.exp 1) * s ^ 2 * (S / (4 * s ^ 3)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_dist_mul_exp_le Q hs) (by positivity)
    _ = √(Real.exp 1) * S / 4 / s := by
        field_simp

/-- The determinant of the monomials is a multiple of the product of the distances. -/
theorem exists_norm_det_sphereMonomial_eq (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Fin (d + 1) → S2, ‖(evalMatrix (sphereMonomial d) P).det‖ =
      c * ∏ i, ∏ j ∈ Finset.Ioi i, dist (P i) (P j) := by
  set a : Fin (d + 1) → ℝ := fun j ↦ √((d + 1) * d.choose j) with ha
  have hpos : ∀ j, 0 < a j := fun j ↦ by
    have := Nat.choose_pos (Nat.le_of_lt_succ j.isLt)
    exact Real.sqrt_pos.2 (by positivity)
  refine ⟨(∏ j, a j) * ∏ i : Fin (d + 1), ∏ _j ∈ Finset.Ioi i, (2⁻¹ : ℝ), ?_, fun P ↦ ?_⟩
  · exact mul_pos (Finset.prod_pos fun j _ ↦ hpos j)
      (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ by positivity)
  have hM : evalMatrix (sphereMonomial d) P = Matrix.diagonal (fun j ↦ (a j : ℂ)) *
      (Matrix.projVandermonde (fun i ↦ homogOne (P i)) fun i ↦ homogTwo (P i)).transpose := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.projVandermonde_apply]
    simp [evalMatrix, sphereMonomial, ha, Fin.val_rev]
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose, Matrix.det_projVandermonde,
    norm_mul, norm_prod, norm_prod, mul_assoc, ← Finset.prod_mul_distrib (s := Finset.univ)
      (f := fun i : Fin (d + 1) ↦ ∏ _j ∈ Finset.Ioi i, (2⁻¹ : ℝ))]
  congr 1
  · exact Finset.prod_congr rfl fun j _ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (hpos j).le]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [norm_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [norm_homog_det, dist_comm, div_eq_inv_mul]

/-- The spherical `β`-ensemble of `d + 1` points is the `β`-ensemble of `𝒪(d)`. -/
theorem sphericalEnsemble_eq (d : ℕ) (β : ℝ) :
    sphericalEnsemble (d + 1) β = betaEnsemble sphereArea (sphereMonomial d) β := by
  obtain ⟨c, hc, h⟩ := exists_norm_det_sphereMonomial_eq d
  have hw : weightMeasure sphereArea (sphereMonomial d) β =
      ENNReal.ofReal (c ^ β) • sphericalWeight (d + 1) β := by
    rw [weightMeasure, sphericalWeight, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext P
    have h0 : ∀ i : Fin (d + 1), 0 ≤ ∏ j ∈ Finset.Ioi i, dist (P i) (P j) := fun i ↦
      Finset.prod_nonneg fun _ _ ↦ dist_nonneg
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _), h,
      Real.mul_rpow hc.le (Finset.prod_nonneg fun i _ ↦ h0 i),
      ← Real.finsetProd_rpow _ _ fun i _ ↦ h0 i]
    simp only [← Real.finsetProd_rpow _ _ fun _ _ ↦ dist_nonneg]
  have h0 : ENNReal.ofReal (c ^ β) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hc _)).ne'
  rw [sphericalEnsemble, betaEnsemble, hw, normalize, normalize, smul_apply, smul_eq_mul,
    smul_smul, ENNReal.mul_inv (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top), mul_right_comm,
    ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]

end BetaEnsembles
