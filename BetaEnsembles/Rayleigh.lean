/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.FederMihail

/-!
# Determinantal weights are negatively dependent

For vectors `v e ∈ ℂᵐ`, `e ∈ E`, the weight `T ↦ |det (v e)_{e ∈ T}|²` on the subsets of `m`
elements is negatively dependent. The generating function `∑_T w(T) ∏_{e ∈ T} z_e` is
`m! det (∑ₑ z_e v_e v_e*)`, and the matrix determinant lemma gives the Rayleigh property.

## Implementation notes

The limit `λ → ∞`, where `λ` is the value of the variables in `A`, is taken in `μ = λ⁻¹ → 0⁺`:
then `μ ^ #A` times the generating function is a polynomial in `μ`.
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped ComplexConjugate ComplexOrder

namespace BetaEnsembles

variable {E : Type*} {m : ℕ}

/-- `|det (v (t 1), …, v (t m))|²`. -/
def sqDet (v : E → Fin m → ℂ) (t : Fin m → E) : ℝ :=
  ‖(Matrix.of fun i j ↦ v (t j) i).det‖ ^ 2

/-- `sqDet` is symmetric. -/
theorem sqDet_comp_perm (v : E → Fin m → ℂ) (t : Fin m → E) (σ : Equiv.Perm (Fin m)) :
    sqDet v (t ∘ σ) = sqDet v t := by
  have : (Matrix.of fun i j ↦ v ((t ∘ σ) j) i) =
      (Matrix.of fun i j ↦ v (t j) i).submatrix id σ := rfl
  rw [sqDet, sqDet, this, det_permute', norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- `sqDet` vanishes on tuples with a repetition. -/
theorem sqDet_eq_zero (v : E → Fin m → ℂ) {t : Fin m → E} (ht : ¬ Function.Injective t) :
    sqDet v t = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 ht
  rw [sqDet, det_zero_of_column_eq hne fun k ↦ by simp [hij]]
  simp

/-- The determinant of a rank two perturbation of a positive definite matrix. -/
private lemma det_add_two_of_posDef {G : Matrix (Fin m) (Fin m) ℂ} (hG : G.PosDef)
    (u v : Fin m → ℂ) :
    G.det.re * (G + vecMulVec u (star u) + vecMulVec v (star v)).det.re ≤
      (G + vecMulVec u (star u)).det.re * (G + vecMulVec v (star v)).det.re := by
  have hdet : IsUnit G.det := hG.det_pos.ne'.isUnit
  obtain ⟨-, him⟩ := Complex.pos_iff.1 hG.det_pos
  have hGd : G.det = (G.det.re : ℂ) := Complex.ext rfl (by simp [← him])
  have hGi : G⁻¹.PosSemidef := hG.inv.posSemidef
  set α : ℂ := star u ⬝ᵥ G⁻¹ *ᵥ u with hα
  set γ : ℂ := star v ⬝ᵥ G⁻¹ *ᵥ v with hγ
  set δ : ℂ := star u ⬝ᵥ G⁻¹ *ᵥ v with hδ
  have hδ' : star v ⬝ᵥ G⁻¹ *ᵥ u = conj δ := by
    rw [hδ, ← Complex.star_def, star_dotProduct, star_mulVec, hGi.isHermitian.eq,
      dotProduct_mulVec]
  have hreal : ∀ w : Fin m → ℂ, star w ⬝ᵥ G⁻¹ *ᵥ w = ((star w ⬝ᵥ G⁻¹ *ᵥ w).re : ℂ) := fun w ↦
    Complex.ext rfl (by simp [← (Complex.nonneg_iff.1 (hGi.dotProduct_mulVec_nonneg w)).2])
  have hone : ∀ w : Fin m → ℂ,
      (G + vecMulVec w (star w)).det = G.det * (1 + star w ⬝ᵥ G⁻¹ *ᵥ w) := by
    intro w
    rw [vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow hdet,
      ← replicateRow_vecMul, det_unique (n := Unit), dotProduct_mulVec]
    rfl
  let U : Matrix (Fin m) (Fin 2) ℂ := Matrix.of fun i j ↦ ![u, v] j i
  have hU : vecMulVec u (star u) + vecMulVec v (star v) = U * Uᴴ := by
    ext i j
    simp [U, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply]
  have hentry : ∀ i j, (Uᴴ * G⁻¹ * U) i j = star (![u, v] i) ⬝ᵥ G⁻¹ *ᵥ (![u, v] j) := by
    intro i j
    rw [dotProduct_mulVec]
    rfl
  have htwo : (G + vecMulVec u (star u) + vecMulVec v (star v)).det =
      G.det * ((1 + α) * (1 + γ) - δ * conj δ) := by
    rw [add_assoc, hU, det_add_mul U Uᴴ hdet, det_fin_two]
    simp only [Matrix.add_apply, hentry, one_apply_eq, one_apply_ne (zero_ne_one' (Fin 2)),
      one_apply_ne (one_ne_zero' (Fin 2)), cons_val_zero, cons_val_one, cons_val_fin_one,
      zero_add]
    rw [hδ', ← hα, ← hγ, ← hδ]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, α = a := ⟨_, hreal u⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, γ = c := ⟨_, hreal v⟩
  rw [htwo, hone u, hone v, ← hα, ← hγ, Complex.mul_conj, ha, hc, hGd]
  simp only [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.ofReal_re]
  have := mul_nonneg (mul_self_nonneg G.det.re) (Complex.normSq_nonneg δ)
  linear_combination this

/-- The Rayleigh inequality for rank one perturbations of a positive semidefinite matrix. -/
theorem det_mul_det_le_of_posSemidef {G : Matrix (Fin m) (Fin m) ℂ} (hG : G.PosSemidef)
    (u v : Fin m → ℂ) :
    G.det.re * (G + vecMulVec u (star u) + vecMulVec v (star v)).det.re ≤
      (G + vecMulVec u (star u)).det.re * (G + vecMulVec v (star v)).det.re := by
  have hcont : ∀ M : Matrix (Fin m) (Fin m) ℂ,
      Filter.Tendsto (fun ε : ℝ ↦ (G + (ε : ℂ) • 1 + M).det.re) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (G + M).det.re) := by
    intro M
    have : Continuous fun ε : ℝ ↦ (G + (ε : ℂ) • 1 + M).det.re :=
      Complex.continuous_re.comp (Continuous.matrix_det (by fun_prop))
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h0 := hcont 0
  simp only [add_zero] at h0
  have h2 := hcont (vecMulVec u (star u) + vecMulVec v (star v))
  simp only [← add_assoc] at h2
  refine le_of_tendsto_of_tendsto (h0.mul h2) ((hcont _).mul (hcont _)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact det_add_two_of_posDef
    (PosDef.posSemidef_add hG (PosDef.one.smul (Complex.zero_lt_real.2 hε))) u v

/-- The double expansion of the determinant over pairs of permutations. -/
private lemma sum_sign_mul_sum_sign (M : Matrix (Fin m) (Fin m) ℂ) :
    ∑ τ : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
      ((τ.sign : ℤ) : ℂ) * ((σ.sign : ℤ) : ℂ) * ∏ j, M (σ j) (τ j) = m.factorial * M.det := by
  have h : ∀ τ : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
      ((τ.sign : ℤ) : ℂ) * ((σ.sign : ℤ) : ℂ) * ∏ j, M (σ j) (τ j) = M.det := by
    intro τ
    simp_rw [mul_assoc, ← mul_sum]
    have : ∑ σ : Equiv.Perm (Fin m), ((σ.sign : ℤ) : ℂ) * ∏ j, M (σ j) (τ j) =
        ((τ.sign : ℤ) : ℂ) * M.det := by
      rw [← det_permute' τ M, det_apply']
      rfl
    rw [this, ← mul_assoc]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  rw [sum_congr rfl fun τ _ ↦ h τ, sum_const, nsmul_eq_mul, card_univ, Fintype.card_perm,
    Fintype.card_fin]

variable [Fintype E] [DecidableEq E]

/-- The weight of a set: the sum of `sqDet` over its enumerations. -/
def detWeight (v : E → Fin m → ℂ) (T : Finset E) : ℝ :=
  ∑ t : Fin m → E with univ.image t = T, sqDet v t

/-- Discrete Andréief identity: the generating function of the determinantal weight. -/
theorem sum_detWeight_mul_prod (v : E → Fin m → ℂ) (z : E → ℝ) :
    ∑ T, detWeight v T * ∏ e ∈ T, z e =
      m.factorial * (∑ e, (z e : ℂ) • vecMulVec (v e) (star (v e))).det.re := by
  have htuple : ∑ T, detWeight v T * ∏ e ∈ T, z e =
      ∑ t : Fin m → E, sqDet v t * ∏ j, z (t j) := by
    rw [← sum_fiberwise univ (fun t : Fin m → E ↦ univ.image t)]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [detWeight, sum_mul]
    refine sum_congr rfl fun t ht ↦ ?_
    by_cases hinj : Function.Injective t
    · rw [← (mem_filter.1 ht).2, prod_image hinj.injOn]
    · rw [sqDet_eq_zero v hinj, zero_mul, zero_mul]
  set M := ∑ e, (z e : ℂ) • vecMulVec (v e) (star (v e)) with hM
  have key : ((∑ t : Fin m → E, sqDet v t * ∏ j, z (t j) : ℝ) : ℂ) = m.factorial * M.det := by
    rw [← sum_sign_mul_sum_sign M]
    have hexp : ∀ t : Fin m → E, ((sqDet v t * ∏ j, z (t j) : ℝ) : ℂ) =
        ∑ τ : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
          ((τ.sign : ℤ) : ℂ) * ((σ.sign : ℤ) : ℂ) *
            ∏ j, (z (t j) : ℂ) * (v (t j) (σ j) * conj (v (t j) (τ j))) := by
      intro t
      rw [sqDet, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', det_apply',
        map_sum, sum_mul_sum, sum_comm, Complex.ofReal_prod, sum_mul]
      refine sum_congr rfl fun τ _ ↦ ?_
      rw [sum_mul]
      refine sum_congr rfl fun σ _ ↦ ?_
      simp only [of_apply, map_mul, map_intCast, map_prod, prod_mul_distrib]
      ring
    rw [Complex.ofReal_sum]
    simp_rw [hexp]
    rw [sum_comm]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [← mul_sum, ← Fintype.prod_sum fun j e ↦ (z e : ℂ) * (v e (σ j) * conj (v e (τ j)))]
    simp [hM, Matrix.sum_apply, vecMulVec_apply]
  rw [htuple]
  have hre := congrArg Complex.re key
  rwa [Complex.ofReal_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul] at hre

/-- The sum of `detWeight` over the sets with a prescribed membership of `e` and `f`, each with
the monomial of its other letters. -/
private def classSum (v : E → Fin m → ℂ) (e f : E) (x : E → ℝ) (P : Finset E → Prop)
    [DecidablePred P] : ℝ :=
  ∑ T with P T, detWeight v T * ∏ g ∈ (T.erase e).erase f, x g

/-- The Rayleigh inequality for the generating function of `detWeight`. -/
private lemma classSum_mul_le (v : E → Fin m → ℂ) {e f : E} (hef : e ≠ f) {x : E → ℝ}
    (hx : ∀ g, 0 ≤ x g) :
    classSum v e f x (fun T ↦ e ∈ T ∧ f ∈ T) * classSum v e f x (fun T ↦ e ∉ T ∧ f ∉ T) ≤
      classSum v e f x (fun T ↦ e ∈ T ∧ f ∉ T) *
        classSum v e f x (fun T ↦ e ∉ T ∧ f ∈ T) := by
  set q11 := classSum v e f x (fun T ↦ e ∈ T ∧ f ∈ T) with h11
  set q00 := classSum v e f x (fun T ↦ e ∉ T ∧ f ∉ T) with h00
  set q10 := classSum v e f x (fun T ↦ e ∈ T ∧ f ∉ T) with h10
  set q01 := classSum v e f x (fun T ↦ e ∉ T ∧ f ∈ T) with h01
  let y : ℝ → ℝ → E → ℝ := fun s t g ↦ if g = e then s else if g = f then t else x g
  set G := ∑ g, (y 0 0 g : ℂ) • vecMulVec (v g) (star (v g)) with hG
  have hmat : ∀ s t : ℝ, ∑ g, (y s t g : ℂ) • vecMulVec (v g) (star (v g)) =
      G + (s : ℂ) • vecMulVec (v e) (star (v e)) + (t : ℂ) • vecMulVec (v f) (star (v f)) := by
    intro s t
    have : ∀ g, (y s t g : ℂ) • vecMulVec (v g) (star (v g)) =
        (y 0 0 g : ℂ) • vecMulVec (v g) (star (v g)) +
          (if g = e then (s : ℂ) • vecMulVec (v e) (star (v e)) else 0) +
          (if g = f then (t : ℂ) • vecMulVec (v f) (star (v f)) else 0) := by
      intro g
      by_cases hge : g = e
      · subst hge
        simp [y, hef]
      by_cases hgf : g = f
      · subst hgf
        simp [y, hge]
      simp [y, hge, hgf]
    simp_rw [this, sum_add_distrib, sum_ite_eq' univ, mem_univ, ite_true, ← hG]
  have hgen : ∀ s t : ℝ, q00 + s * q10 + t * q01 + s * t * q11 = m.factorial *
      (G + (s : ℂ) • vecMulVec (v e) (star (v e)) +
        (t : ℂ) • vecMulVec (v f) (star (v f))).det.re := by
    intro s t
    rw [← hmat, ← sum_detWeight_mul_prod]
    simp only [h11, h00, h10, h01, classSum, sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun T _ ↦ ?_
    have hrest : ∏ g ∈ (T.erase e).erase f, y s t g = ∏ g ∈ (T.erase e).erase f, x g :=
      prod_congr rfl fun g hg ↦ by
        simp only [mem_erase] at hg
        simp [y, hg.1, hg.2.1]
    have hprod : ∏ g ∈ T, y s t g = (if e ∈ T then s else 1) * (if f ∈ T then t else 1) *
        ∏ g ∈ (T.erase e).erase f, x g := by
      have hye : y s t e = s := by simp [y]
      have hyf : y s t f = t := by simp [y, hef.symm]
      have h1 : ∀ (U : Finset E) (a : E),
          ∏ g ∈ U, y s t g = (if a ∈ U then y s t a else 1) * ∏ g ∈ U.erase a, y s t g := by
        intro U a
        split_ifs with ha
        · rw [mul_prod_erase U _ ha]
        · rw [erase_eq_of_notMem ha, one_mul]
      rw [h1 T e, h1 (T.erase e) f, hrest, hye, hyf, ← mul_assoc]
      simp only [mem_erase, ne_eq, hef.symm, not_false_eq_true, true_and]
    rw [hprod]
    by_cases he : e ∈ T <;> by_cases hf : f ∈ T <;> simp [he, hf] <;> ring
  have hGpsd : G.PosSemidef := by
    refine posSemidef_sum _ fun g _ ↦
      (posSemidef_vecMulVec_self_star (v g)).smul (Complex.zero_le_real.2 ?_)
    simp only [y]
    split_ifs
    exacts [le_rfl, le_rfl, hx g]
  have h := det_mul_det_le_of_posSemidef hGpsd (v e) (v f)
  have g00 := hgen 0 0
  have g10 := hgen 1 0
  have g01 := hgen 0 1
  have g11 := hgen 1 1
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul, add_zero, zero_mul,
    one_mul, mul_one] at g00 g10 g01 g11
  have := mul_le_mul_of_nonneg_left h (mul_self_nonneg (m.factorial : ℝ))
  rw [mul_mul_mul_comm, ← g00, ← g11, mul_mul_mul_comm, ← g10, ← g01] at this
  linear_combination this

/-- The Rayleigh inequality after conditioning, for letters outside the conditioning. -/
private lemma neg_corr_detWeight (v : E → Fin m → ℂ) {A B : Finset E} {e f : E} (hef : e ≠ f)
    (heA : e ∉ A) (heB : e ∉ B) (hfA : f ∉ A) (hfB : f ∉ B) :
    (∑ T with (A ⊆ T ∧ Disjoint B T) ∧ e ∈ T ∧ f ∈ T, detWeight v T) *
        (∑ T with (A ⊆ T ∧ Disjoint B T) ∧ e ∉ T ∧ f ∉ T, detWeight v T) ≤
      (∑ T with (A ⊆ T ∧ Disjoint B T) ∧ e ∈ T ∧ f ∉ T, detWeight v T) *
        (∑ T with (A ⊆ T ∧ Disjoint B T) ∧ e ∉ T ∧ f ∈ T, detWeight v T) := by
  let r : (P : Finset E → Prop) → [DecidablePred P] → ℝ → ℝ := fun P _ μ ↦
    ∑ T with P T, if Disjoint B T then detWeight v T * μ ^ (A \ T).card else 0
  have hlim : ∀ (P : Finset E → Prop) [DecidablePred P],
      Filter.Tendsto (r P) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ T with (A ⊆ T ∧ Disjoint B T) ∧ P T, detWeight v T)) := by
    intro P _
    have hc : Continuous (r P) := by
      refine continuous_finsetSum _ fun T _ ↦ ?_
      split_ifs <;> fun_prop
    have h0 : r P 0 = ∑ T with (A ⊆ T ∧ Disjoint B T) ∧ P T, detWeight v T := by
      simp only [r, sum_filter]
      refine sum_congr rfl fun T _ ↦ ?_
      simp only [zero_pow_eq, card_eq_zero, sdiff_eq_empty_iff_subset, mul_ite, mul_one,
        mul_zero, ite_and]
      split_ifs <;> rfl
    exact h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto ((hlim _).mul (hlim _)) ((hlim _).mul (hlim _)) ?_
  filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
  let x : E → ℝ := fun g ↦ if g ∈ B then 0 else if g ∈ A then μ⁻¹ else 1
  have hx : ∀ g, 0 ≤ x g := fun g ↦ by
    simp only [x]
    split_ifs
    exacts [le_rfl, inv_nonneg.2 hμ.le, zero_le_one]
  have hr : ∀ (P : Finset E → Prop) [DecidablePred P],
      r P μ = μ ^ A.card * classSum v e f x P := by
    intro P _
    simp only [r, classSum, mul_sum]
    refine sum_congr rfl fun T _ ↦ ?_
    have hmem : ∀ g, g ≠ e → g ≠ f → g ∈ T → g ∈ (T.erase e).erase f := fun g h1 h2 h3 ↦
      mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, h3⟩⟩
    have hsub : (T.erase e).erase f ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
    split_ifs with hBT
    · have hprod : ∏ g ∈ (T.erase e).erase f, x g = μ⁻¹ ^ (A ∩ T).card := by
        have h1 : ∀ g ∈ (T.erase e).erase f, x g = if g ∈ A then μ⁻¹ else 1 := fun g hg ↦
          ite_eq_right (disjoint_right.1 hBT (hsub hg))
        have h2 : ((T.erase e).erase f).filter (· ∈ A) = A ∩ T := by
          ext g
          rw [mem_filter, mem_inter, and_comm]
          exact and_congr_right fun hg ↦ ⟨fun h ↦ hsub h,
            hmem g (ne_of_mem_of_not_mem hg heA) (ne_of_mem_of_not_mem hg hfA)⟩
        rw [prod_congr rfl h1, prod_ite, prod_const_one, mul_one, prod_const, h2]
      rw [hprod, ← card_sdiff_add_card_inter A T, pow_add, inv_pow]
      field_simp
    · obtain ⟨g, hgB, hgT⟩ := not_disjoint_iff.1 hBT
      have h0 : ∏ g ∈ (T.erase e).erase f, x g = 0 :=
        prod_eq_zero (hmem g (ne_of_mem_of_not_mem hgB heB) (ne_of_mem_of_not_mem hgB hfB) hgT)
          (ite_eq_left hgB)
      rw [h0, mul_zero, mul_zero]
  rw [hr, hr, hr, hr]
  have := mul_le_mul_of_nonneg_left (classSum_mul_le v hef hx) (sq_nonneg (μ ^ A.card))
  linear_combination this

/-- Determinantal weights are negatively dependent. -/
theorem isNegDep_detWeight (v : E → Fin m → ℂ) : IsNegDep m (detWeight v) := by
  have hnn : ∀ T, 0 ≤ detWeight v T := fun T ↦ sum_nonneg fun t _ ↦ sq_nonneg _
  refine ⟨hnn, fun T hT ↦ ?_, fun A B e f hef ↦ ?_⟩
  · obtain ⟨t, ht, h0⟩ := exists_ne_zero_of_sum_ne_zero hT
    have hinj : Function.Injective t := by_contra fun h ↦ h0 (sqDet_eq_zero v h)
    rw [← (mem_filter.1 ht).2, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hsum : ∀ (P : Finset E → Prop) [DecidablePred P], 0 ≤ ∑ T with P T, detWeight v T :=
    fun P _ ↦ sum_nonneg fun T _ ↦ hnn T
  by_cases hgood : Disjoint A B ∧ e ∉ A ∧ e ∉ B ∧ f ∉ A ∧ f ∉ B
  · obtain ⟨-, heA, heB, hfA, hfB⟩ := hgood
    exact neg_corr_detWeight v hef heA heB hfA hfB
  refine le_of_eq_of_le (mul_eq_zero.2 ?_) (mul_nonneg (hsum _) (hsum _))
  have hzero : ∀ (P : Finset E → Prop) [DecidablePred P],
      (∀ T, A ⊆ T → Disjoint B T → ¬P T) →
        ∑ T with (A ⊆ T ∧ Disjoint B T) ∧ P T, detWeight v T = 0 := fun P _ h ↦
    sum_eq_zero fun T hT ↦
      (h T (mem_filter.1 hT).2.1.1 (mem_filter.1 hT).2.1.2 (mem_filter.1 hT).2.2).elim
  simp only [not_and_or, not_not] at hgood
  rcases hgood with hAB | heA | heB | hfA | hfB
  · obtain ⟨g, hgA, hgB⟩ := not_disjoint_iff.1 hAB
    exact Or.inl (hzero _ fun T hA hB _ ↦ disjoint_left.1 hB hgB (hA hgA))
  · exact Or.inr (hzero _ fun T hA _ h ↦ h.1 (hA heA))
  · exact Or.inl (hzero _ fun T _ hB h ↦ disjoint_left.1 hB heB h.1)
  · exact Or.inr (hzero _ fun T hA _ h ↦ h.2 (hA hfA))
  · exact Or.inl (hzero _ fun T _ hB h ↦ disjoint_left.1 hB hfB h.2)

end BetaEnsembles
