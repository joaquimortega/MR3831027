/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Negative dependence of finite homogeneous weights (Feder–Mihail)

A weight `w` on the subsets of a finite set `E` is *negatively dependent* here when it is supported
on the sets of `m` elements and, after any conditioning `A ⊆ T`, `B ∩ T = ∅`, the events `e ∈ T`,
`f ∈ T` are negatively correlated. The theorem of Feder and Mihail compares the law conditioned on
`e ∈ T` with the law conditioned on `e ∉ T` on increasing functions. It is the first step in the
proof of the theorem of Pemantle and Peres quoted on p. 386.

## References

* T. Feder, M. Mihail, *Balanced matroids*, STOC 1992.
* R. Lyons, *Determinantal probability measures*, Publ. Math. IHÉS 98 (2003), Section 6.
* R. Pemantle, Y. Peres, *Concentration of Lipschitz functionals of determinantal and other strong
  Rayleigh measures*, Combin. Probab. Comput. 23 (2014), 140–160.
-/

@[expose] public section

open Finset

namespace BetaEnsembles

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Homogeneous weights with negative correlations after every conditioning. -/
structure IsNegDep (m : ℕ) (w : Finset E → ℝ) : Prop where
  nonneg : ∀ T, 0 ≤ w T
  card_eq : ∀ T, w T ≠ 0 → T.card = m
  neg_corr : ∀ (A B : Finset E) (e f : E), e ≠ f →
    (∑ T with (A ⊆ T ∧ Disjoint B T) ∧ e ∈ T ∧ f ∈ T, w T) *
        (∑ T with (A ⊆ T ∧ Disjoint B T) ∧ e ∉ T ∧ f ∉ T, w T) ≤
      (∑ T with (A ⊆ T ∧ Disjoint B T) ∧ e ∈ T ∧ f ∉ T, w T) *
        (∑ T with (A ⊆ T ∧ Disjoint B T) ∧ e ∉ T ∧ f ∈ T, w T)

/-- Conditioning on `f ∈ T` keeps the negative dependence. -/
theorem IsNegDep.restrict_mem {m : ℕ} {w : Finset E → ℝ} (h : IsNegDep m w) (f : E) :
    IsNegDep m fun T ↦ if f ∈ T then w T else 0 := by
  sorry

/-- Conditioning on `f ∉ T` keeps the negative dependence. -/
theorem IsNegDep.restrict_notMem {m : ℕ} {w : Finset E → ℝ} (h : IsNegDep m w) (f : E) :
    IsNegDep m fun T ↦ if f ∈ T then 0 else w T := by
  sorry

/-- **Theorem of Feder and Mihail**, for a pair of functions `F₁`, `F₀` such that
`F₁ S ≤ F₀ (S ∪ {y})`: the mean of `F₁(T \ {e})` given `e ∈ T` is at most the mean of `F₀(T)` given
`e ∉ T`. -/
theorem IsNegDep.feder_mihail {m : ℕ} {w : Finset E → ℝ} (h : IsNegDep m w) (e : E)
    {F₀ F₁ : Finset E → ℝ}
    (hF : ∀ (S : Finset E) (y : E), e ∉ S → y ∉ S → y ≠ e → S.card + 1 = m →
      F₁ S ≤ F₀ (insert y S)) :
    (∑ T with e ∈ T, w T * F₁ (T.erase e)) * (∑ T with e ∉ T, w T) ≤
      (∑ T with e ∉ T, w T * F₀ T) * (∑ T with e ∈ T, w T) := by
  sorry

end BetaEnsembles
