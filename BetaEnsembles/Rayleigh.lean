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
  sorry

/-- `sqDet` vanishes on tuples with a repetition. -/
theorem sqDet_eq_zero (v : E → Fin m → ℂ) {t : Fin m → E} (ht : ¬ Function.Injective t) :
    sqDet v t = 0 := by
  sorry

/-- The Rayleigh inequality for rank one perturbations of a positive semidefinite matrix. -/
theorem det_mul_det_le_of_posSemidef {G : Matrix (Fin m) (Fin m) ℂ} (hG : G.PosSemidef)
    (u v : Fin m → ℂ) :
    G.det.re * (G + vecMulVec u (star u) + vecMulVec v (star v)).det.re ≤
      (G + vecMulVec u (star u)).det.re * (G + vecMulVec v (star v)).det.re := by
  sorry

variable [Fintype E] [DecidableEq E]

/-- The weight of a set: the sum of `sqDet` over its enumerations. -/
def detWeight (v : E → Fin m → ℂ) (T : Finset E) : ℝ :=
  ∑ t : Fin m → E with univ.image t = T, sqDet v t

/-- Discrete Andréief identity: the generating function of the determinantal weight. -/
theorem sum_detWeight_mul_prod (v : E → Fin m → ℂ) (z : E → ℝ) :
    ∑ T, detWeight v T * ∏ e ∈ T, z e =
      m.factorial * (∑ e, (z e : ℂ) • vecMulVec (v e) (star (v e))).det.re := by
  sorry

/-- Determinantal weights are negatively dependent. -/
theorem isNegDep_detWeight (v : E → Fin m → ℂ) : IsNegDep m (detWeight v) := by
  sorry

end BetaEnsembles
