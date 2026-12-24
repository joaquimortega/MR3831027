/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Rayleigh
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Conditional expectations of a determinantal ensemble

`μ` is a finite measure and `v : X → ℂᵐ⁺¹` is bounded and measurable; the ensemble has the density
`|det (v(x₀), …, v(x_m))|²`. The mean of a Lipschitz function given `x₀ = x` changes at most `2 c`
with `x`, where `c` bounds the change of the function when one point moves. In the language of
Pemantle and Peres this is the stochastic covering property. The inequality for finite sets is
applied to the points `x`, `x'` and a sample `ω₁, …, ω_M`, and is averaged over the sample: when
`M → ∞` almost all the pairs of tuples in the sums are disjoint.

## Implementation notes

The finite sample is indexed by `Option (Option (Fin M))`. The sums over sets of letters of the
theorem of Feder and Mihail become sums over tuples by `sum_detWeight_mem` and
`sum_ite_mem_range`: for a symmetric function that vanishes on tuples with a repetition, the sum
over the tuples of length `n + 1` that take the value `a` is `n + 1` times the sum over the tuples
that start with `a`.

The file also has facts on `sqDet`, on `Fin.cons` and on `IsSwapLipschitz` that
`Concentration.lean` uses.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter ProbabilityTheory Asymptotics
open scoped ComplexConjugate ENNReal Topology NNReal
open Finset (mem_image mem_image_of_mem mem_univ mem_filter sum_congr sum_mul sum_filter sum_comm
  sum_eq_single sum_eq_zero card_image_of_injective eq_of_subset_of_card_le insert_erase
  sum_mul_sum sum_sub_distrib sum_fiberwise)

namespace BetaEnsembles

variable {X : Type*} {m : ℕ}

/-- `f` is symmetric and changes at most `c` when one of the points moves. -/
structure IsSwapLipschitz {N : ℕ} (f : (Fin N → X) → ℝ) (c : ℝ) : Prop where
  comp_perm : ∀ x (σ : Equiv.Perm (Fin N)), f (x ∘ σ) = f x
  abs_update_sub_le : ∀ x i y, |f x - f (Function.update x i y)| ≤ c

/-- For a symmetric function that vanishes on tuples with a repetition, the sum over the tuples
that take the value `a` is `n + 1` times the sum over the tuples that start with `a`. -/
private theorem sum_ite_mem_range {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    (g : (Fin (n + 1) → E) → ℝ) (hperm : ∀ t (σ : Equiv.Perm (Fin (n + 1))), g (t ∘ σ) = g t)
    (h0 : ∀ t, ¬ Function.Injective t → g t = 0) (a : E) :
    (∑ t, if a ∈ Finset.univ.image t then g t else 0) =
      (n + 1) * ∑ s : Fin n → E, g (Fin.cons a s) := by
  have h1 : ∀ t : Fin (n + 1) → E,
      (if a ∈ Finset.univ.image t then g t else 0) = ∑ i, if t i = a then g t else 0 := by
    intro t
    by_cases ht : Function.Injective t
    · split_ifs with h
      · obtain ⟨i, -, hi⟩ := mem_image.1 h
        rw [sum_eq_single i (fun j _ hj ↦ ite_eq_right fun h ↦ hj (ht (h.trans hi.symm)))
          (by simp), ite_eq_left hi]
      · exact (sum_eq_zero fun i _ ↦ ite_eq_right fun hi ↦ h (mem_image.2 ⟨i, mem_univ _, hi⟩)).symm
    · simp [h0 t ht]
  have h2 : ∀ i : Fin (n + 1), (∑ t : Fin (n + 1) → E, if t i = a then g t else 0) =
      ∑ s : Fin n → E, g (Fin.cons a s) := by
    intro i
    rw [← (Fin.insertNthEquiv (fun _ ↦ E) i).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
    rw [sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [ite_eq_left rfl, ← Fin.cons_comp_cycleRange, hperm]
  simp only [h1]
  rw [sum_comm]
  simp [h2]

private theorem sum_detWeight_mul {E : Type*} [Fintype E] [DecidableEq E] (v : E → Fin m → ℂ)
    (h : Finset E → ℝ) : ∑ T, detWeight v T * h T = ∑ t, sqDet v t * h (Finset.univ.image t) := by
  rw [← sum_fiberwise Finset.univ (fun t : Fin m → E ↦ Finset.univ.image t)]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [detWeight, sum_mul]
  exact sum_congr rfl fun t ht ↦ by rw [(mem_filter.1 ht).2]

private theorem image_comp_perm {E : Type*} [DecidableEq E] {n : ℕ} (t : Fin n → E)
    (σ : Equiv.Perm (Fin n)) :
    Finset.image (t ∘ σ) Finset.univ = Finset.image t Finset.univ := by
  rw [← Finset.image_image, Finset.image_univ_equiv]

/-- A symmetric function of tuples of points, read on the sets of letters. -/
private theorem exists_setFun {E : Type*} [DecidableEq E] {n : ℕ} {f : (Fin n → X) → ℝ}
    (hf : ∀ x (σ : Equiv.Perm (Fin n)), f (x ∘ σ) = f x) (pt : E → X) :
    ∃ F : Finset E → ℝ, ∀ t : Fin n → E, Function.Injective t →
      F (Finset.image t Finset.univ) = f (pt ∘ t) := by
  classical
  refine ⟨fun T ↦ if h : T.card = n then f fun i ↦ pt ((T.equivFinOfCardEq h).symm i) else 0,
    fun t ht ↦ ?_⟩
  have h : (Finset.image t Finset.univ).card = n := by simp [card_image_of_injective _ ht]
  have hmem : ∀ i, t i ∈ Finset.image t Finset.univ := fun i ↦ mem_image_of_mem _ (mem_univ _)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective
    (fun i ↦ (Finset.image t Finset.univ).equivFinOfCardEq h ⟨t i, hmem i⟩) <|
    Finite.injective_iff_bijective.1 fun i j hij ↦
      ht (congrArg Subtype.val (((Finset.image t Finset.univ).equivFinOfCardEq h).injective hij))
  have hσ : pt ∘ t =
      (fun i ↦ pt (((Finset.image t Finset.univ).equivFinOfCardEq h).symm i)) ∘ σ := by
    ext i
    simp [σ]
  simp only [dite_eq_left h, hσ, hf]

/-- The sum over the sets that contain `o`, as a sum over the tuples that take the value `o`. -/
private theorem sum_detWeight_mem {E : Type*} [Fintype E] [DecidableEq E] (v : E → Fin m → ℂ)
    (o : E) (P : Finset E → Prop) [DecidablePred P] (k : Finset E → ℝ) :
    ∑ T with P T, (if o ∈ T then detWeight v T else 0) * k T =
      ∑ t : Fin m → E, if o ∈ Finset.image t Finset.univ then
        (if P (Finset.image t Finset.univ) then
          sqDet v t * k (Finset.image t Finset.univ) else 0) else 0 := by
  have := sum_detWeight_mul v fun T ↦ if o ∈ T then (if P T then k T else 0) else 0
  rw [sum_filter]
  refine Eq.trans (sum_congr rfl fun T _ ↦ ?_) (this.trans (sum_congr rfl fun t _ ↦ ?_))
  · split_ifs <;> ring
  · split_ifs <;> ring

/-- The sum over the sets that contain `o` and `e`, as a sum over tuples that start with them. -/
private theorem sum_detWeight_mem_mem
    {E : Type*} [Fintype E] [DecidableEq E] {M : ℕ} (v : E → Fin (m + 2) → ℂ) {o e : E}
    (hoe : o ≠ e) {ss : Fin M → E} (hss : Function.Injective ss)
    (hcover : ∀ a, a = o ∨ a = e ∨ ∃ i, ss i = a)
    (k : Finset E → ℝ) :
    ∑ T with e ∈ T, (if o ∈ T then detWeight v T else 0) * k T =
      (m + 2) * (m + 1) * ∑ u : Fin m → Fin M, sqDet v (Fin.cons o (Fin.cons e (ss ∘ u))) *
        k (Finset.image (Fin.cons o (Fin.cons e (ss ∘ u))) Finset.univ) := by
  let g : (Fin (m + 2) → E) → ℝ → ℝ := fun t r ↦ sqDet v t * r
  let G : (Fin (m + 2) → E) → ℝ := fun t ↦
    if e ∈ Finset.univ.image t then g t (k (Finset.univ.image t)) else 0
  have hGp : ∀ t (σ : Equiv.Perm (Fin (m + 2))), G (t ∘ σ) = G t := fun t σ ↦ by
    simp only [G, g, image_comp_perm, sqDet_comp_perm]
  have hG0 : ∀ t, ¬ Function.Injective t → G t = 0 := fun t ht ↦ by
    simp [G, g, sqDet_eq_zero _ ht]
  rw [sum_detWeight_mem v o, sum_ite_mem_range G hGp hG0]
  have hcons : ∀ s : Fin (m + 1) → E, G (Fin.cons o s) =
      if e ∈ Finset.univ.image s then
        g (Fin.cons o s) (k (Finset.univ.image (Fin.cons o s))) else 0 := by
    intro s
    simp [G, Fin.exists_fin_succ, hoe]
  simp only [hcons]
  let G' : (Fin (m + 1) → E) → ℝ := fun s ↦ g (Fin.cons o s) (k (Finset.univ.image (Fin.cons o s)))
  have hG'p : ∀ s (σ : Equiv.Perm (Fin (m + 1))), G' (s ∘ σ) = G' s := by
    intro s σ
    have : (Fin.cons o (s ∘ σ) : Fin (m + 2) → E) =
        Fin.cons o s ∘ Equiv.Perm.decomposeFin.symm (0, σ) := by
      ext i
      cases i using Fin.cases <;> simp
    simp only [G', g, this, image_comp_perm, sqDet_comp_perm]
  have hG'0 : ∀ s, ¬ Function.Injective s → G' s = 0 := fun s hs ↦ by
    have : ¬ Function.Injective (Fin.cons o s : Fin (m + 2) → E) := fun h ↦
      hs (Fin.cons_injective_iff.1 h).2
    simp [G', g, sqDet_eq_zero _ this]
  rw [sum_ite_mem_range G' hG'p hG'0, ← mul_assoc]
  push_cast
  rw [add_assoc, one_add_one_eq_two]
  congr 1
  symm
  refine Fintype.sum_of_injective (fun u ↦ ss ∘ u) (fun u u' h ↦ ?_) _ _ (fun r hr ↦ ?_)
    fun _ ↦ rfl
  · exact funext fun i ↦ hss (congrFun h i)
  · by_contra hne
    have hinj : Function.Injective (Fin.cons o (Fin.cons e r) : Fin (m + 2) → E) := by
      by_contra h
      exact hne (by simp [G', g, sqDet_eq_zero _ h])
    rw [Fin.cons_injective_iff, Fin.cons_injective_iff] at hinj
    have h' : ∀ i, ∃ j, ss j = r i := by
      intro i
      rcases hcover (r i) with h | h | h
      · exact absurd ⟨i.succ, by simp [h]⟩ hinj.1
      · exact absurd ⟨i, h⟩ hinj.2.1
      · exact h
    choose u hu using h'
    exact hr ⟨u, funext hu⟩

/-- The sum over the sets that contain `o` and not `e`, as a sum over tuples that start with
`o`. -/
private theorem sum_detWeight_mem_notMem
    {E : Type*} [Fintype E] [DecidableEq E] {M : ℕ} (v : E → Fin (m + 2) → ℂ) {o e : E}
    (hoe : o ≠ e) {ss : Fin M → E} (hss : Function.Injective ss)
    (hcover : ∀ a, a = o ∨ a = e ∨ ∃ i, ss i = a) (hes : ∀ i, ss i ≠ e)
    (k : Finset E → ℝ) :
    ∑ T with e ∉ T, (if o ∈ T then detWeight v T else 0) * k T =
      (m + 2) * ∑ s : Fin (m + 1) → Fin M, sqDet v (Fin.cons o (ss ∘ s)) *
        k (Finset.image (Fin.cons o (ss ∘ s)) Finset.univ) := by
  let g : (Fin (m + 2) → E) → ℝ → ℝ := fun t r ↦ sqDet v t * r
  let G : (Fin (m + 2) → E) → ℝ := fun t ↦
    if e ∉ Finset.univ.image t then g t (k (Finset.univ.image t)) else 0
  have hGp : ∀ t (σ : Equiv.Perm (Fin (m + 2))), G (t ∘ σ) = G t := fun t σ ↦ by
    simp only [G, g, image_comp_perm, sqDet_comp_perm]
  have hG0 : ∀ t, ¬ Function.Injective t → G t = 0 := fun t ht ↦ by
    simp [G, g, sqDet_eq_zero _ ht]
  rw [sum_detWeight_mem v o, sum_ite_mem_range G hGp hG0]
  push_cast
  rw [add_assoc, one_add_one_eq_two]
  congr 1
  symm
  refine Fintype.sum_of_injective (fun u ↦ ss ∘ u) (fun u u' h ↦ ?_) _ _ (fun r hr ↦ ?_)
    fun s ↦ ?_
  · exact funext fun i ↦ hss (congrFun h i)
  · by_contra hne
    have hinj : Function.Injective (Fin.cons o r : Fin (m + 2) → E) := by
      by_contra h
      exact hne (by simp [G, g, sqDet_eq_zero _ h])
    have he : e ∉ Finset.univ.image (Fin.cons o r : Fin (m + 2) → E) :=
      fun h ↦ hne (ite_eq_right (not_not.2 h))
    rw [Fin.cons_injective_iff] at hinj
    have h' : ∀ i, ∃ j, ss j = r i := by
      intro i
      rcases hcover (r i) with h | h | h
      · exact absurd ⟨i, h⟩ hinj.1
      · exact absurd (mem_image.2 ⟨i.succ, mem_univ _, by simp [h]⟩) he
      · exact h
    choose u hu using h'
    exact hr ⟨u, funext hu⟩
  · have : e ∉ Finset.image (Fin.cons o (ss ∘ s) : Fin (m + 2) → E) Finset.univ := by
      rw [Finset.mem_image]
      rintro ⟨i, -, hi⟩
      cases i using Fin.cases with
      | zero => exact hoe hi
      | succ j => exact hes _ hi
    exact (ite_eq_left this).symm

/-- The comparison for a finite sample `ω`: conditioning on the two points `x`, `x'` and on the
point `x` only. -/
theorem sum_sum_sqDet_mul_le (v : X → Fin (m + 2) → ℂ) {f : (Fin (m + 2) → X) → ℝ} {c : ℝ}
    (hf : IsSwapLipschitz f c) (x x' : X) {M : ℕ} (ω : Fin M → X) :
    ∑ u : Fin m → Fin M, ∑ s : Fin (m + 1) → Fin M,
      sqDet v (Fin.cons x (Fin.cons x' (ω ∘ u) : Fin (m + 1) → X) : Fin (m + 2) → X) *
        sqDet v (Fin.cons x (ω ∘ s) : Fin (m + 2) → X) *
        (f (Fin.cons x (Fin.cons x' (ω ∘ u) : Fin (m + 1) → X) : Fin (m + 2) → X) -
          f (Fin.cons x (ω ∘ s) : Fin (m + 2) → X) - c) ≤ 0 := by
  classical
  let E := Option (Option (Fin M))
  let pt : E → X := fun a ↦ a.elim x fun b ↦ b.elim x' ω
  let o : E := none
  let e : E := some none
  let ss : Fin M → E := fun i ↦ some (some i)
  have hoe : o ≠ e := by simp [o, e]
  obtain ⟨F, hF⟩ := exists_setFun (E := E) hf.comp_perm pt
  have hsq : ∀ t : Fin (m + 2) → E, sqDet (v ∘ pt) t = sqDet v (pt ∘ t) := fun _ ↦ rfl
  let w : Finset E → ℝ := detWeight (v ∘ pt)
  have hw : IsNegDep (m + 2) fun T ↦ if o ∈ T then w T else 0 :=
    (isNegDep_detWeight (v ∘ pt)).restrict_mem o
  have hFM := hw.feder_mihail e (F₀ := F) (F₁ := fun S ↦ F (insert e S) - c) <| by
    intro S y heS hyS _ hS
    have hS' : S.card = m + 1 := by omega
    let s : Fin (m + 1) → E := fun i ↦ (S.equivFinOfCardEq hS').symm i
    have hs : Function.Injective s := fun i j h ↦
      (S.equivFinOfCardEq hS').symm.injective (Subtype.val_injective h)
    have hsS : Finset.univ.image s = S := by
      refine eq_of_subset_of_card_le (fun a ha ↦ ?_) ?_
      · obtain ⟨i, -, rfl⟩ := mem_image.1 ha
        exact ((S.equivFinOfCardEq hS').symm i).property
      · simp [card_image_of_injective _ hs, hS']
    have key : ∀ a, a ∉ S → F (insert a S) = f (Fin.cons (pt a) (pt ∘ s)) := by
      intro a ha
      have hinj : Function.Injective (Fin.cons a s : Fin (m + 2) → E) := by
        refine Fin.cons_injective_iff.2 ⟨?_, hs⟩
        rintro ⟨i, rfl⟩
        exact ha (hsS ▸ mem_image_of_mem _ (mem_univ _))
      have himg : Finset.univ.image (Fin.cons a s : Fin (m + 2) → E) = insert a S := by
        rw [← hsS]
        ext b
        simp [Fin.exists_fin_succ, eq_comm]
      rw [← himg, hF _ hinj, Fin.comp_cons]
    have h := hf.abs_update_sub_le (Fin.cons (pt e) (pt ∘ s)) 0 (pt y)
    rw [Fin.update_cons_zero, ← key e heS, ← key y hyS] at h
    linarith [(abs_le.1 h).2]
  -- the sums over sets are sums over tuples
  have hss : Function.Injective ss := fun _ _ h ↦ Option.some_injective _
    (Option.some_injective _ h)
  have hcover : ∀ a : E, a = o ∨ a = e ∨ ∃ i, ss i = a := by
    rintro (_ | _ | i)
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨i, rfl⟩)
  have hes : ∀ i, ss i ≠ e := fun i h ↦ nomatch Option.some.inj h
  have hins : ∑ T with e ∈ T, (if o ∈ T then w T else 0) * (F (insert e (T.erase e)) - c) =
      ∑ T with e ∈ T, (if o ∈ T then w T else 0) * (F T - c) :=
    sum_congr rfl fun T hT ↦ by rw [insert_erase (mem_filter.1 hT).2]
  have one : ∀ (P : Finset E → Prop) [DecidablePred P],
      ∑ T with P T, (if o ∈ T then w T else 0) =
        ∑ T with P T, (if o ∈ T then w T else 0) * 1 := fun P _ ↦ by simp only [mul_one]
  simp only [w] at hFM
  rw [hins, one (fun T ↦ e ∈ T), one (fun T ↦ e ∉ T),
    sum_detWeight_mem_mem _ hoe hss hcover,
    sum_detWeight_mem_mem _ hoe hss hcover,
    sum_detWeight_mem_notMem _ hoe hss hcover hes,
    sum_detWeight_mem_notMem _ hoe hss hcover hes] at hFM
  -- the tuples of points
  have hpt1 : ∀ u : Fin m → Fin M, pt ∘ (Fin.cons o (Fin.cons e (ss ∘ u)) : Fin (m + 2) → E) =
      Fin.cons x (Fin.cons x' (ω ∘ u) : Fin (m + 1) → X) := fun u ↦ by
    rw [Fin.comp_cons, Fin.comp_cons]; rfl
  have hpt0 : ∀ s : Fin (m + 1) → Fin M, pt ∘ (Fin.cons o (ss ∘ s) : Fin (m + 2) → E) =
      Fin.cons x (ω ∘ s) := fun s ↦ by
    rw [Fin.comp_cons]; rfl
  have val : ∀ t : Fin (m + 2) → E,
      sqDet (v ∘ pt) t * F (Finset.image t Finset.univ) = sqDet (v ∘ pt) t * f (pt ∘ t) ∧
      sqDet (v ∘ pt) t * (F (Finset.image t Finset.univ) - c) =
        sqDet (v ∘ pt) t * (f (pt ∘ t) - c) := by
    intro t
    by_cases ht : Function.Injective t
    · rw [hF t ht]; exact ⟨rfl, rfl⟩
    · simp [sqDet_eq_zero _ ht]
  simp only [(val _).1, (val _).2] at hFM
  simp only [hsq, hpt1, hpt0, mul_one] at hFM
  set D1 : (Fin m → Fin M) → ℝ := fun u ↦
    sqDet v (Fin.cons x (Fin.cons x' (ω ∘ u) : Fin (m + 1) → X) : Fin (m + 2) → X)
  set D0 : (Fin (m + 1) → Fin M) → ℝ := fun s ↦ sqDet v (Fin.cons x (ω ∘ s) : Fin (m + 2) → X)
  set f1 : (Fin m → Fin M) → ℝ := fun u ↦
    f (Fin.cons x (Fin.cons x' (ω ∘ u) : Fin (m + 1) → X) : Fin (m + 2) → X)
  set f0 : (Fin (m + 1) → Fin M) → ℝ := fun s ↦ f (Fin.cons x (ω ∘ s) : Fin (m + 2) → X)
  have expand : ∑ u, ∑ s, D1 u * D0 s * (f1 u - f0 s - c) =
      (∑ u, D1 u * (f1 u - c)) * (∑ s, D0 s) - (∑ s, D0 s * f0 s) * (∑ u, D1 u) := by
    rw [mul_comm (∑ s, D0 s * f0 s), sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun s _ ↦ by ring
  change ∑ u, ∑ s, D1 u * D0 s * (f1 u - f0 s - c) ≤ 0
  rw [expand, sub_nonpos]
  have hk : (0 : ℝ) < (m + 2) * (m + 1) * (m + 2) := by positivity
  refine le_of_mul_le_mul_left ?_ hk
  linear_combination hFM

section Sample

variable [MeasurableSpace X] {μ : Measure X}

/-- The integral of a function of the points with distinct indices `u`, `s` of a sample. -/
private theorem integral_comp_sample [IsProbabilityMeasure μ] {a b M : ℕ}
    {Φ : (Fin a → X) → (Fin b → X) → ℝ} (hΦ : Measurable (Function.uncurry Φ)) {B : ℝ}
    (hB : ∀ u s, |Φ u s| ≤ B) {k : Fin a ⊕ Fin b → Fin M} (hk : Function.Injective k) :
    ∫ ω, Φ (fun i ↦ ω (k (.inl i))) (fun i ↦ ω (k (.inr i))) ∂(Measure.pi fun _ ↦ μ) =
      ∫ u, ∫ s, Φ u s ∂(Measure.pi fun _ ↦ μ) ∂(Measure.pi fun _ ↦ μ) := by
  have h1 : MeasurePreserving (fun (ω : Fin M → X) i ↦ ω (k i)) (Measure.pi fun _ ↦ μ)
      (Measure.pi fun _ ↦ μ) := by
    have hind : iIndepFun (fun (j : Fin M) (ω : Fin M → X) ↦ ω j) (Measure.pi fun _ ↦ μ) :=
      iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
    have h := (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦
      (measurable_pi_apply (k i)).aemeasurable)).1 (hind.precomp hk)
    refine ⟨by fun_prop, h.trans ?_⟩
    congr 1
    funext i
    exact (measurePreserving_eval (fun _ ↦ μ) (k i)).map_eq
  have h2 := (measurePreserving_sumPiEquivProdPi (X := fun _ : Fin a ⊕ Fin b ↦ X)
    (fun _ ↦ μ)).comp h1
  have hi : Integrable (Function.uncurry Φ)
      ((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ μ)) :=
    .of_bound hΦ.aestronglyMeasurable B (ae_of_all _ fun p ↦ hB p.1 p.2)
  rw [integral_integral hi, ← h2.map_eq]
  exact (integral_map h2.measurable.aemeasurable hΦ.aestronglyMeasurable).symm

private theorem integral_nonpos_of_sum_nonpos_prob [IsProbabilityMeasure μ] {a b : ℕ}
    {Φ : (Fin a → X) → (Fin b → X) → ℝ} (hΦ : Measurable (Function.uncurry Φ)) {B : ℝ}
    (hB : ∀ u s, |Φ u s| ≤ B)
    (h : ∀ (M : ℕ) (ω : Fin M → X), ∑ u : Fin a → Fin M, ∑ s : Fin b → Fin M,
      Φ (ω ∘ u) (ω ∘ s) ≤ 0) :
    ∫ u, ∫ s, Φ u s ∂(Measure.pi fun _ ↦ μ) ∂(Measure.pi fun _ ↦ μ) ≤ 0 := by
  set I := ∫ u, ∫ s, Φ u s ∂(Measure.pi fun _ ↦ μ) ∂(Measure.pi fun _ ↦ μ)
  set L := a + b
  -- the average over the samples of `M` points
  have key : ∀ M : ℕ, (M.descFactorial L : ℝ) * (I + B) ≤ B * (M : ℝ) ^ L := by
    intro M
    let J : (Fin a ⊕ Fin b → Fin M) → ℝ := fun k ↦
      ∫ ω, Φ (fun i ↦ ω (k (.inl i))) (fun i ↦ ω (k (.inr i))) ∂(Measure.pi fun _ ↦ μ)
    have hm : ∀ k : Fin a ⊕ Fin b → Fin M, Integrable (fun ω : Fin M → X ↦
        Φ (fun i ↦ ω (k (.inl i))) (fun i ↦ ω (k (.inr i)))) (Measure.pi fun _ ↦ μ) := by
      intro k
      refine .of_bound (Measurable.aestronglyMeasurable ?_) B (ae_of_all _ fun ω ↦ hB _ _)
      exact hΦ.comp (f := fun ω : Fin M → X ↦
        (fun i ↦ ω (k (.inl i)), fun i ↦ ω (k (.inr i)))) (by fun_prop)
    have hsum : ∑ k, J k ≤ 0 := by
      simp only [J]
      rw [← integral_finsetSum _ fun k _ ↦ hm k]
      refine integral_nonpos fun ω ↦ ?_
      rw [← (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) (Fin M)).symm.sum_comp,
        Fintype.sum_prod_type]
      exact h M ω
    have hJ : ∀ k, (if Function.Injective k then I + B else 0) ≤ J k + B := by
      intro k
      split_ifs with hk
      · exact (congrArg (· + B) (integral_comp_sample hΦ hB hk)).ge
      · have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin M ↦ μ) (C := B)
          (f := fun ω ↦ Φ (fun i ↦ ω (k (.inl i))) (fun i ↦ ω (k (.inr i))))
          (ae_of_all _ fun ω ↦ hB _ _)
        rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
        linarith [(abs_le.1 this).1]
    have hcard : (Finset.univ.filter fun k : Fin a ⊕ Fin b → Fin M ↦ Function.Injective k).card =
        M.descFactorial L := by
      rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
        Fintype.card_embedding_eq]
      simp [L]
    have := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hJ k
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard,
      nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, nsmul_eq_mul] at this
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_pow] at this
    rw [mul_comm B]
    exact this.trans (by simpa [L] using hsum)
  -- the limit `M → ∞`
  have hlim : Tendsto (fun M : ℕ ↦ (M.descFactorial L : ℝ) / (M : ℝ) ^ L) atTop (𝓝 1) := by
    refine (isEquivalent_iff_tendsto_one ?_).1 (isEquivalent_descFactorial L)
    filter_upwards [eventually_ne_atTop 0] with M hM
    positivity
  have hle : 1 * (I + B) ≤ B := by
    refine le_of_tendsto (hlim.mul_const (I + B)) ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hpos : (0 : ℝ) < (M : ℝ) ^ L := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    exact key M
  linarith

end Sample

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Averages over samples: if the sum of a bounded function over all the pairs of tuples of a sample
is never positive, its integral is not positive. -/
theorem integral_nonpos_of_sum_nonpos {a b : ℕ} {Φ : (Fin a → X) → (Fin b → X) → ℝ}
    (hΦ : Measurable (Function.uncurry Φ)) {B : ℝ} (hB : ∀ u s, |Φ u s| ≤ B)
    (h : ∀ (M : ℕ) (ω : Fin M → X), ∑ u : Fin a → Fin M, ∑ s : Fin b → Fin M,
      Φ (ω ∘ u) (ω ∘ s) ≤ 0) :
    ∫ u, ∫ s, Φ u s ∂(Measure.pi fun _ ↦ μ) ∂(Measure.pi fun _ ↦ μ) ≤ 0 := by
  rcases Nat.eq_zero_or_pos (a + b) with hab | hab
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 hab
    have h0 := h 0 Fin.elim0
    simp only [Fintype.sum_unique] at h0
    simp only [integral_unique, measureReal_def, Measure.pi_univ, Finset.univ_eq_empty,
      Finset.prod_empty, ENNReal.toReal_one, one_smul]
    convert h0 using 2
  rcases eq_or_ne μ 0 with rfl | hμ
  · have h0 : ∀ n : ℕ, 0 < n → Measure.pi (fun _ : Fin n ↦ (0 : Measure X)) = 0 := by
      intro n hn
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) (by simp)
    rcases Nat.eq_zero_or_pos a with ha | ha
    · simp [h0 b (by omega)]
    · simp [h0 a ha]
  have : NeZero μ := ⟨hμ⟩
  set P : Measure X := (μ univ)⁻¹ • μ with hP
  set t : ℝ≥0 := (μ univ).toNNReal
  have hμP : μ = t • P := by
    rw [hP, ENNReal.smul_def, ENNReal.coe_toNNReal (measure_ne_top _ _), smul_smul,
      ENNReal.mul_inv_cancel (NeZero.ne _) (measure_ne_top _ _), one_smul]
  have hpi : ∀ n : ℕ, Measure.pi (fun _ : Fin n ↦ μ) = t ^ n • Measure.pi fun _ : Fin n ↦ P := by
    intro n
    conv_lhs => rw [hμP]
    rw [Measure.pi_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpi a, hpi b]
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, integral_const_mul]
  have := integral_nonpos_of_sum_nonpos_prob (μ := P) hΦ hB h
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) this)

/-- The mass of the law given the first point. -/
def condMass (μ : Measure X) (v : X → Fin (m + 1) → ℂ) (x : X) : ℝ :=
  ∫ y : Fin m → X, sqDet v (Fin.cons x y : Fin (m + 1) → X) ∂(Measure.pi fun _ ↦ μ)

/-- The mean of `f` given the first point. -/
def condMean (μ : Measure X) (v : X → Fin (m + 1) → ℂ) (f : (Fin (m + 1) → X) → ℝ) (x : X) : ℝ :=
  (∫ y : Fin m → X, f (Fin.cons x y : Fin (m + 1) → X) * sqDet v (Fin.cons x y : Fin (m + 1) → X)
    ∂(Measure.pi fun _ ↦ μ)) / condMass μ v x

/-- `sqDet` of measurable vectors is measurable. -/
theorem measurable_sqDet {v : X → Fin m → ℂ} (hv : Measurable v) : Measurable (sqDet v) := by
  unfold sqDet
  simp only [Matrix.det_apply, Matrix.of_apply]
  fun_prop

/-- A bound of `sqDet` for bounded vectors. -/
theorem norm_sqDet_le {Y : Type*} {v : Y → Fin m → ℂ} {R : ℝ} (hR : ∀ x i, ‖v x i‖ ≤ R)
    (t : Fin m → Y) : ‖sqDet v t‖ ≤ (m.factorial * R ^ m) ^ 2 := by
  have h : ‖(Matrix.of fun i j ↦ v (t j) i).det‖ ≤ m.factorial * R ^ m := by
    simpa using Matrix.det_le (A := Matrix.of fun i j ↦ v (t j) i)
      (abv := NormedField.toAbsoluteValue ℂ) (x := R) fun i j ↦ hR (t j) i
  rw [sqDet, norm_pow, norm_norm]
  gcongr

/-- A symmetric function that changes at most `c` when a point moves has bounded oscillation. -/
theorem IsSwapLipschitz.abs_sub_le {Y : Type*} {N : ℕ} {f : (Fin N → Y) → ℝ} {c : ℝ}
    (hf : IsSwapLipschitz f c) (x y : Fin N → Y) : |f x - f y| ≤ N * c := by
  let z : ℕ → Fin N → Y := fun k i ↦ if (i : ℕ) < k then y i else x i
  have h : ∀ k ≤ N, |f x - f (z k)| ≤ k * c := by
    intro k hk
    induction k with
    | zero => simp [z]
    | succ k ih =>
      have hz : z (k + 1) = Function.update (z k) ⟨k, hk⟩ (y ⟨k, hk⟩) := by
        funext i
        rcases eq_or_ne i ⟨k, hk⟩ with rfl | hi
        · simp [z]
        · have : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
          rw [Function.update_of_ne hi]
          simp only [z, Nat.lt_succ_iff_lt_or_eq, this, or_false]
      have h1 := hf.abs_update_sub_le (z k) ⟨k, hk⟩ (y ⟨k, hk⟩)
      rw [← hz] at h1
      refine (_root_.abs_sub_le _ (f (z k)) _).trans ?_
      push_cast
      linarith [ih (by omega)]
  have hN : z N = y := funext fun i ↦ ite_eq_left i.isLt
  simpa [hN] using h N le_rfl

/-- A symmetric function that changes at most `c` when a point moves is bounded. -/
theorem IsSwapLipschitz.exists_norm_le {Y : Type*} {N : ℕ} {f : (Fin N → Y) → ℝ} {c : ℝ}
    (hf : IsSwapLipschitz f c) : ∃ B, ∀ x, ‖f x‖ ≤ B := by
  rcases isEmpty_or_nonempty (Fin N → Y) with h | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x ↦ (h.false x).elim⟩
  refine ⟨‖f x₀‖ + N * c, fun x ↦ ?_⟩
  have := hf.abs_sub_le x x₀
  have := norm_le_norm_add_norm_sub' (f x) (f x₀)
  rw [Real.norm_eq_abs (f x - f x₀)] at this
  linarith

/-- The opposite of a swap Lipschitz function. -/
theorem IsSwapLipschitz.neg {Y : Type*} {N : ℕ} {f : (Fin N → Y) → ℝ} {c : ℝ}
    (hf : IsSwapLipschitz f c) : IsSwapLipschitz (fun x ↦ -f x) c where
  comp_perm x σ := by rw [hf.comp_perm]
  abs_update_sub_le x i y := by
    rw [neg_sub_neg, abs_sub_comm]; exact hf.abs_update_sub_le x i y

/-- `Fin.cons` of a constant and a measurable tuple is measurable. -/
theorem measurable_cons {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {n : ℕ}
    (a : Y) {g : Z → Fin n → Y} (hg : Measurable g) :
    Measurable fun z ↦ (Fin.cons a (g z) : Fin (n + 1) → Y) :=
  .of_eval fun i ↦ by
    cases i using Fin.cases with
    | zero => exact measurable_const
    | succ i => exact hg.eval

/-- Bounded measurable functions of the other points are integrable. -/
private theorem integrable_cons {v : X → Fin (m + 1) → ℂ} (hv : Measurable v) {R : ℝ}
    (hR : ∀ x i, ‖v x i‖ ≤ R) {n : ℕ} {t : (Fin n → X) → Fin (m + 1) → X} (ht : Measurable t)
    {f : (Fin (m + 1) → X) → ℝ} (hfm : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
    Integrable (fun y ↦ sqDet v (t y)) (Measure.pi fun _ : Fin n ↦ μ) ∧
      Integrable (fun y ↦ f (t y) * sqDet v (t y)) (Measure.pi fun _ : Fin n ↦ μ) := by
  have h : Integrable (fun y ↦ sqDet v (t y)) (Measure.pi fun _ : Fin n ↦ μ) :=
    .of_bound ((measurable_sqDet hv).comp ht).aestronglyMeasurable _
      (ae_of_all _ fun y ↦ norm_sqDet_le hR _)
  exact ⟨h, h.bdd_mul (c := B) (hfm.comp ht).aestronglyMeasurable (ae_of_all _ fun y ↦ hB _)⟩

/-- The mean given two points is at most `c` above the mean given the first one. -/
private theorem condMean_two_le {v : X → Fin (m + 2) → ℂ} (hv : Measurable v) {R : ℝ}
    (hR : ∀ x i, ‖v x i‖ ≤ R) {f : (Fin (m + 2) → X) → ℝ} (hfm : Measurable f) {c : ℝ}
    (hf : IsSwapLipschitz f c) (x x' : X) (hx : 0 < condMass μ v x)
    (hq : 0 < ∫ u, sqDet v (Fin.cons x (Fin.cons x' u : Fin (m + 1) → X) : Fin (m + 2) → X)
      ∂(Measure.pi fun _ : Fin m ↦ μ)) :
    (∫ u, f (Fin.cons x (Fin.cons x' u : Fin (m + 1) → X) : Fin (m + 2) → X) *
        sqDet v (Fin.cons x (Fin.cons x' u : Fin (m + 1) → X) : Fin (m + 2) → X)
          ∂(Measure.pi fun _ : Fin m ↦ μ)) /
      (∫ u, sqDet v (Fin.cons x (Fin.cons x' u : Fin (m + 1) → X) : Fin (m + 2) → X)
          ∂(Measure.pi fun _ : Fin m ↦ μ)) - condMean μ v f x ≤ c := by
  obtain ⟨B, hB⟩ := hf.exists_norm_le
  set t1 : (Fin m → X) → Fin (m + 2) → X := fun u ↦
    Fin.cons x (Fin.cons x' u : Fin (m + 1) → X)
  set t0 : (Fin (m + 1) → X) → Fin (m + 2) → X := fun s ↦ Fin.cons x s
  have ht1 : Measurable t1 := measurable_cons x (measurable_cons x' measurable_id)
  have ht0 : Measurable t0 := measurable_cons x measurable_id
  obtain ⟨i1, j1⟩ := integrable_cons (μ := μ) hv hR ht1 hfm hB
  obtain ⟨i0, j0⟩ := integrable_cons (μ := μ) hv hR ht0 hfm hB
  set D1 := fun u ↦ sqDet v (t1 u)
  set D0 := fun s ↦ sqDet v (t0 s)
  set Φ : (Fin m → X) → (Fin (m + 1) → X) → ℝ := fun u s ↦
    D1 u * D0 s * (f (t1 u) - f (t0 s) - c)
  have hΦ : Measurable (Function.uncurry Φ) := by
    have hD := measurable_sqDet hv
    exact (((hD.comp (ht1.comp measurable_fst)).mul (hD.comp (ht0.comp measurable_snd))).mul
      (((hfm.comp (ht1.comp measurable_fst)).sub (hfm.comp (ht0.comp measurable_snd))).sub_const c))
  set K : ℝ := ((m + 2).factorial * R ^ (m + 2)) ^ 2
  have hbound : ∀ u s, |Φ u s| ≤ K * K * (B + B + ‖c‖) := by
    intro u s
    rw [← Real.norm_eq_abs, norm_mul, norm_mul]
    gcongr
    · exact norm_sqDet_le hR _
    · exact norm_sqDet_le hR _
    · exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (hB _) (hB _))) le_rfl)
  have h := integral_nonpos_of_sum_nonpos (μ := μ) hΦ hbound fun M ω ↦
    sum_sum_sqDet_mul_le v hf x x' ω
  have inner : ∀ u, ∫ s, Φ u s ∂(Measure.pi fun _ ↦ μ) =
      (f (t1 u) * D1 u - c * D1 u) * (∫ s, D0 s ∂(Measure.pi fun _ ↦ μ)) -
        D1 u * ∫ s, f (t0 s) * D0 s ∂(Measure.pi fun _ ↦ μ) := by
    intro u
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (i0.const_mul _) (j0.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by simp only [Φ, D0]; ring)
  have j1c : Integrable (fun u ↦ f (t1 u) * D1 u - c * D1 u) (Measure.pi fun _ ↦ μ) :=
    j1.sub (i1.const_mul c)
  simp only [inner] at h
  rw [integral_sub (j1c.mul_const _) (i1.mul_const _), integral_mul_const, integral_mul_const,
    integral_sub j1 (i1.const_mul c), integral_const_mul] at h
  change (∫ u, f (t1 u) * D1 u ∂(Measure.pi fun _ ↦ μ)) / (∫ u, D1 u ∂(Measure.pi fun _ ↦ μ)) -
    (∫ s, f (t0 s) * D0 s ∂(Measure.pi fun _ ↦ μ)) / (∫ s, D0 s ∂(Measure.pi fun _ ↦ μ)) ≤ c
  change 0 < ∫ s, D0 s ∂(Measure.pi fun _ ↦ μ) at hx
  change 0 < ∫ u, D1 u ∂(Measure.pi fun _ ↦ μ) at hq
  rw [div_sub_div _ _ hq.ne' hx.ne', div_le_iff₀ (mul_pos hq hx)]
  linear_combination h

/-- A point `x'` at which the two point density of `x`, `x'` vanishes: then `v x'` is a multiple of
`v x`. -/
private theorem exists_eq_smul_of_integral_eq_zero {v : X → Fin (m + 2) → ℂ} (hv : Measurable v)
    {R : ℝ} (hR : ∀ x i, ‖v x i‖ ≤ R) (x x' : X) (hx : condMass μ v x ≠ 0)
    (hq : ∫ u, sqDet v (Fin.cons x (Fin.cons x' u : Fin (m + 1) → X) : Fin (m + 2) → X)
      ∂(Measure.pi fun _ : Fin m ↦ μ) = 0) :
    ∃ α : ℂ, v x' = α • v x := by
  set D2 : (Fin m → X) → ℝ := fun u ↦
    sqDet v (Fin.cons x (Fin.cons x' u : Fin (m + 1) → X) : Fin (m + 2) → X)
  have ht : Measurable fun u : Fin m → X ↦
      (Fin.cons x (Fin.cons x' u : Fin (m + 1) → X) : Fin (m + 2) → X) :=
    measurable_cons x (measurable_cons x' measurable_id)
  have hD2 : D2 =ᵐ[Measure.pi fun _ ↦ μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun u ↦ sq_nonneg _)
      (.of_bound ((measurable_sqDet hv).comp ht).aestronglyMeasurable _
        (ae_of_all _ fun y ↦ norm_sqDet_le hR _))).1 hq
  have hae : ∀ᵐ y ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ),
      ∀ j : Fin (m + 1), D2 (y ∘ j.succAbove) = 0 := by
    refine ae_all_iff.2 fun j ↦ ?_
    have h : MeasureTheory.QuasiMeasurePreserving (fun y : Fin (m + 1) → X ↦ y ∘ j.succAbove)
        (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) :=
      Measure.quasiMeasurePreserving_snd.comp
        (measurePreserving_piFinSuccAbove (fun _ ↦ μ) j).quasiMeasurePreserving
    exact h.ae hD2
  obtain ⟨y, hy, hy'⟩ : ∃ y : Fin (m + 1) → X,
      sqDet v (Fin.cons x y : Fin (m + 2) → X) ≠ 0 ∧
        ∀ j : Fin (m + 1), D2 (y ∘ j.succAbove) = 0 := by
    by_contra h
    push Not at h
    refine hx (integral_eq_zero_of_ae ?_)
    filter_upwards [hae] with y hy
    by_contra h'
    obtain ⟨j, hj⟩ := h y h'
    exact hj (hy j)
  set M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
    Matrix.of fun i j ↦ v ((Fin.cons x y : Fin (m + 2) → X) j) i
  have hM : M.det ≠ 0 := fun h ↦ hy (by simp [sqDet, M, h])
  have hcr : ∀ j : Fin (m + 1), M.cramer (v x') j.succ = 0 := by
    intro j
    have h1 : sqDet v (Function.update (Fin.cons x y : Fin (m + 2) → X) j.succ x') = 0 := by
      have : Function.update (Fin.cons x y : Fin (m + 2) → X) j.succ x' =
          (Fin.cons x (Fin.cons x' (y ∘ j.succAbove) : Fin (m + 1) → X) : Fin (m + 2) → X) ∘
            Equiv.Perm.decomposeFin.symm (0, j.cycleRange) := by
        rw [← Fin.cons_update]
        funext i
        cases i using Fin.cases with
        | zero => simp
        | succ i =>
          have : Function.update y j x' = Fin.insertNth j x' (y ∘ j.succAbove) := by
            conv_lhs => rw [← Fin.insertNth_self_removeNth j y]
            rw [Fin.update_insertNth]
            rfl
          simp only [Function.comp_apply, Fin.cons_succ, Equiv.Perm.decomposeFin_symm_apply_succ,
            Equiv.swap_self, Equiv.refl_apply]
          rw [this, ← Fin.cons_comp_cycleRange]
          rfl
      rw [this, sqDet_comp_perm]
      exact hy' j
    have h2 : (Matrix.of fun i k ↦
        v (Function.update (Fin.cons x y : Fin (m + 2) → X) j.succ x' k) i) =
          M.updateCol j.succ (v x') := by
      ext i k
      rcases eq_or_ne k j.succ with rfl | hk
      · simp
      · simp [hk, M]
    rw [sqDet, h2] at h1
    rw [Matrix.cramer_apply]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  refine ⟨M.cramer (v x') 0 / M.det, ?_⟩
  funext i
  have h := congrFun (Matrix.mulVec_cramer M (v x')) i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
  simp only [hcr, mul_zero, Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul] at h
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hM, mul_comm, ← h, mul_comm]
  rfl

/-- The case where the two points `x`, `x'` cannot be both in the ensemble. -/
private theorem abs_condMean_sub_le_of_integral_eq_zero {v : X → Fin (m + 2) → ℂ}
    (hv : Measurable v) {R : ℝ} (hR : ∀ x i, ‖v x i‖ ≤ R) {f : (Fin (m + 2) → X) → ℝ}
    (hfm : Measurable f) {c : ℝ} (hf : IsSwapLipschitz f c) {x x' : X} (hx : condMass μ v x ≠ 0)
    (hx' : condMass μ v x' ≠ 0)
    (hq : ∫ u, sqDet v (Fin.cons x (Fin.cons x' u : Fin (m + 1) → X) : Fin (m + 2) → X)
      ∂(Measure.pi fun _ : Fin m ↦ μ) = 0) :
    |condMean μ v f x - condMean μ v f x'| ≤ c := by
  obtain ⟨α, hα⟩ := exists_eq_smul_of_integral_eq_zero hv hR x x' hx hq
  obtain ⟨B, hB⟩ := hf.exists_norm_le
  have hD : ∀ z : Fin (m + 1) → X, sqDet v (Fin.cons x' z : Fin (m + 2) → X) =
      ‖α‖ ^ 2 * sqDet v (Fin.cons x z : Fin (m + 2) → X) := by
    intro z
    set A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
      Matrix.of fun i j ↦ v ((Fin.cons x z : Fin (m + 2) → X) j) i
    have h : (Matrix.of fun i j ↦ v ((Fin.cons x' z : Fin (m + 2) → X) j) i) =
        A.updateCol 0 (α • fun i ↦ A i 0) := by
      ext i j
      cases j using Fin.cases with
      | zero => simp [A, hα]
      | succ j => simp [A, Fin.succ_ne_zero]
    rw [sqDet, h, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self, norm_mul, mul_pow]
    rfl
  have hα0 : ‖α‖ ^ 2 ≠ 0 := fun h ↦ hx' (by simp [condMass, hD, h])
  have hmass : condMass μ v x' = ‖α‖ ^ 2 * condMass μ v x := by
    simp only [condMass, hD, integral_const_mul]
  have hmean : condMean μ v f x' =
      (∫ z, f (Fin.cons x' z : Fin (m + 2) → X) * sqDet v (Fin.cons x z : Fin (m + 2) → X)
        ∂(Measure.pi fun _ ↦ μ)) / condMass μ v x := by
    rw [condMean, hmass]
    simp only [hD, mul_left_comm _ (‖α‖ ^ 2), integral_const_mul]
    rw [mul_div_mul_left _ _ hα0]
  have hcons : ∀ a : X, Measurable fun z : Fin (m + 1) → X ↦ (Fin.cons a z : Fin (m + 2) → X) :=
    fun a ↦ measurable_cons a measurable_id
  obtain ⟨i0, j0⟩ := integrable_cons (μ := μ) hv hR (hcons x) hfm hB
  have j1 : Integrable (fun z ↦ f (Fin.cons x' z : Fin (m + 2) → X) *
      sqDet v (Fin.cons x z : Fin (m + 2) → X)) (Measure.pi fun _ ↦ μ) :=
    i0.bdd_mul (c := B) (hfm.comp (hcons x')).aestronglyMeasurable (ae_of_all _ fun y ↦ hB _)
  have hpos : 0 < condMass μ v x := (integral_nonneg fun _ ↦ sq_nonneg _).lt_of_ne' hx
  rw [hmean, condMean, ← sub_div, ← integral_sub j0 j1, abs_div, abs_of_pos hpos,
    div_le_iff₀ hpos, condMass, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (i0.const_mul c) (ae_of_all _ fun z ↦ ?_)
  have h := hf.abs_update_sub_le (Fin.cons x z) 0 x'
  rw [Fin.update_cons_zero] at h
  have h0 : 0 ≤ sqDet v (Fin.cons x z : Fin (m + 2) → X) := sq_nonneg _
  rw [← sub_mul, norm_mul, Real.norm_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right h h0

/-- The mean given two points is at most `c` away from the mean given the first one. -/
private theorem abs_condMean_two_sub_le {v : X → Fin (m + 2) → ℂ} (hv : Measurable v) {R : ℝ}
    (hR : ∀ x i, ‖v x i‖ ≤ R) {c : ℝ} {h : (Fin (m + 2) → X) → ℝ} (hhm : Measurable h)
    (hh : IsSwapLipschitz h c) {a b : X} (ha : condMass μ v a ≠ 0)
    (hab : 0 < ∫ u, sqDet v (Fin.cons a (Fin.cons b u : Fin (m + 1) → X) : Fin (m + 2) → X)
      ∂(Measure.pi fun _ : Fin m ↦ μ)) :
    |(∫ u, h (Fin.cons a (Fin.cons b u : Fin (m + 1) → X) : Fin (m + 2) → X) *
        sqDet v (Fin.cons a (Fin.cons b u : Fin (m + 1) → X) : Fin (m + 2) → X)
          ∂(Measure.pi fun _ : Fin m ↦ μ)) /
      (∫ u, sqDet v (Fin.cons a (Fin.cons b u : Fin (m + 1) → X) : Fin (m + 2) → X)
          ∂(Measure.pi fun _ : Fin m ↦ μ)) - condMean μ v h a| ≤ c := by
  have hpos : 0 < condMass μ v a := (integral_nonneg fun _ ↦ sq_nonneg _).lt_of_ne' ha
  have h1 := condMean_two_le hv hR hhm hh a b hpos hab
  have h2 := condMean_two_le hv hR hhm.neg hh.neg a b hpos hab
  have h3 : condMean μ v (-h) a = -condMean μ v h a := by
    simp only [condMean, Pi.neg_apply, neg_mul, integral_neg, neg_div]
  simp only [h3, Pi.neg_apply, neg_mul, integral_neg, neg_div] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- **Stochastic covering**: the conditional means differ at most `2 c`. -/
theorem abs_condMean_sub_le {v : X → Fin (m + 1) → ℂ} (hv : Measurable v) {R : ℝ}
    (hR : ∀ x i, ‖v x i‖ ≤ R) {f : (Fin (m + 1) → X) → ℝ} (hfm : Measurable f) {c : ℝ}
    (hf : IsSwapLipschitz f c) {x x' : X} (hx : condMass μ v x ≠ 0) (hx' : condMass μ v x' ≠ 0) :
    |condMean μ v f x - condMean μ v f x'| ≤ 2 * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hf.abs_update_sub_le (fun _ ↦ x) 0 x)
  cases m with
  | zero =>
    have h : ∀ a : X, condMass μ v a ≠ 0 →
        condMean μ v f a = f (Fin.cons a (isEmptyElim : Fin 0 → X)) := by
      intro a ha
      simp only [condMass, condMean, Measure.pi_of_empty (fun _ : Fin 0 ↦ μ) isEmptyElim,
        integral_dirac] at ha ⊢
      rw [mul_div_cancel_right₀ _ ha]
    rw [h x hx, h x' hx']
    have h1 := hf.abs_update_sub_le (Fin.cons x (isEmptyElim : Fin 0 → X)) 0 x'
    rw [Fin.update_cons_zero] at h1
    linarith
  | succ m =>
    by_cases hq : ∫ u, sqDet v (Fin.cons x (Fin.cons x' u : Fin (m + 1) → X) : Fin (m + 2) → X)
        ∂(Measure.pi fun _ : Fin m ↦ μ) = 0
    · linarith [abs_condMean_sub_le_of_integral_eq_zero hv hR hfm hf hx hx' hq]
    have hq0 := (integral_nonneg fun u : Fin m → X ↦ sq_nonneg
      ‖(Matrix.of fun i j ↦ v ((Fin.cons x (Fin.cons x' u : Fin (m + 1) → X) :
        Fin (m + 2) → X) j) i).det‖).lt_of_ne' hq
    -- exchanging the two points changes neither the density nor `f`
    have hswap : ∀ u : Fin m → X,
        (Fin.cons x' (Fin.cons x u : Fin (m + 1) → X) : Fin (m + 2) → X) =
          (Fin.cons x (Fin.cons x' u : Fin (m + 1) → X) : Fin (m + 2) → X) ∘ Equiv.swap 0 1 := by
      intro u
      funext i
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        cases i using Fin.cases with
        | zero => simp
        | succ i =>
          rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)]
          · simp
          · exact fun h ↦ Fin.succ_ne_zero i (Fin.succ_injective _ h)
    have hs1 : ∀ u : Fin m → X,
        sqDet v (Fin.cons x' (Fin.cons x u : Fin (m + 1) → X) : Fin (m + 2) → X) =
          sqDet v (Fin.cons x (Fin.cons x' u : Fin (m + 1) → X) : Fin (m + 2) → X) :=
      fun u ↦ by rw [hswap, sqDet_comp_perm]
    have hs2 : ∀ u : Fin m → X,
        f (Fin.cons x' (Fin.cons x u : Fin (m + 1) → X) : Fin (m + 2) → X) =
          f (Fin.cons x (Fin.cons x' u : Fin (m + 1) → X) : Fin (m + 2) → X) :=
      fun u ↦ by rw [hswap, hf.comp_perm]
    have h1 := abs_condMean_two_sub_le hv hR hfm hf hx hq0
    have h2 := abs_condMean_two_sub_le (μ := μ) (a := x') (b := x) hv hR hfm hf hx'
      (by simp only [hs1]; exact hq0)
    simp only [hs1, hs2] at h2
    rw [abs_sub_comm] at h1
    exact (_root_.abs_sub_le _ _ _).trans (by linarith)

end BetaEnsembles
