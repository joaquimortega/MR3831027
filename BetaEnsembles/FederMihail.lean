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

omit [DecidableEq E] in
/-- A conditional summand is a second condition on the index. -/
private lemma sum_filter_ite (P Q : Finset E → Prop) [DecidablePred P] [DecidablePred Q]
    (g : Finset E → ℝ) :
    (∑ T with P T, if Q T then g T else 0) = ∑ T with P T ∧ Q T, g T := by
  rw [← sum_filter, filter_filter]

omit [DecidableEq E] in
/-- A sum over the sets with the property `P` is split by a second property `Q`. -/
private lemma sum_filter_and_add_sum_filter_and_not (P Q : Finset E → Prop) [DecidablePred P]
    [DecidablePred Q] (g : Finset E → ℝ) :
    (∑ T with P T ∧ Q T, g T) + (∑ T with P T ∧ ¬Q T, g T) = ∑ T with P T, g T := by
  simp_rw [← filter_filter]
  exact sum_filter_add_sum_filter_not _ _ _

/-- Homogeneous weights with negative correlations after every conditioning. -/
structure IsNegDep (m : ℕ) (w : Finset E → ℝ) : Prop where
  /-- The weight is nonnegative. -/
  nonneg : ∀ T, 0 ≤ w T
  /-- The weight is homogeneous of degree `m`. -/
  card_eq : ∀ T, w T ≠ 0 → T.card = m
  /-- Two letters are negatively correlated after every conditioning. -/
  neg_corr : ∀ (A B : Finset E) (e f : E), e ≠ f →
    (∑ T with (A ⊆ T ∧ Disjoint B T) ∧ e ∈ T ∧ f ∈ T, w T) *
        (∑ T with (A ⊆ T ∧ Disjoint B T) ∧ e ∉ T ∧ f ∉ T, w T) ≤
      (∑ T with (A ⊆ T ∧ Disjoint B T) ∧ e ∈ T ∧ f ∉ T, w T) *
        (∑ T with (A ⊆ T ∧ Disjoint B T) ∧ e ∉ T ∧ f ∈ T, w T)

/-- Conditioning on `f ∈ T` keeps the negative dependence. -/
theorem IsNegDep.restrict_mem {m : ℕ} {w : Finset E → ℝ} (h : IsNegDep m w) (f : E) :
    IsNegDep m fun T ↦ if f ∈ T then w T else 0 := by
  refine ⟨fun T ↦ ?_, fun T hT ↦ h.card_eq T (ite_ne_right_iff.1 hT).2, ?_⟩
  · split_ifs
    exacts [h.nonneg T, le_rfl]
  · intro A B e f' hef
    have key : ∀ (Q : Finset E → Prop) [DecidablePred Q],
        (∑ T with (A ⊆ T ∧ Disjoint B T) ∧ Q T, if f ∈ T then w T else 0) =
          ∑ T with (insert f A ⊆ T ∧ Disjoint B T) ∧ Q T, w T := by
      intro Q _
      rw [sum_filter_ite]
      exact sum_congr (filter_congr fun T _ ↦ by rw [insert_subset_iff]; tauto) fun _ _ ↦ rfl
    rw [key, key, key, key]
    exact h.neg_corr (insert f A) B e f' hef

/-- Conditioning on `f ∉ T` keeps the negative dependence. -/
theorem IsNegDep.restrict_notMem {m : ℕ} {w : Finset E → ℝ} (h : IsNegDep m w) (f : E) :
    IsNegDep m fun T ↦ if f ∈ T then 0 else w T := by
  refine ⟨fun T ↦ ?_, fun T hT ↦ h.card_eq T (Ne.symm (ite_ne_left_iff.1 hT).2), ?_⟩
  · split_ifs
    exacts [le_rfl, h.nonneg T]
  · intro A B e f' hef
    have key : ∀ (Q : Finset E → Prop) [DecidablePred Q],
        (∑ T with (A ⊆ T ∧ Disjoint B T) ∧ Q T, if f ∈ T then 0 else w T) =
          ∑ T with (A ⊆ T ∧ Disjoint (insert f B) T) ∧ Q T, w T := by
      intro Q _
      simp_rw [← ite_not (f ∈ _)]
      rw [sum_filter_ite]
      exact sum_congr (filter_congr fun T _ ↦ by rw [disjoint_insert_left]; tauto) fun _ _ ↦ rfl
    rw [key, key, key, key]
    exact h.neg_corr A (insert f B) e f' hef

/-- The letters other than `e` which are in some set of the support and out of another one. -/
private noncomputable def freeLetters (e : E) (w : Finset E → ℝ) : Finset E := by
  classical exact {f | f ≠ e ∧ (∃ T, f ∈ T ∧ w T ≠ 0) ∧ ∃ T, f ∉ T ∧ w T ≠ 0}

/-- The definition of `freeLetters` as a membership criterion. -/
private lemma mem_freeLetters {e f : E} {w : Finset E → ℝ} :
    f ∈ freeLetters e w ↔ f ≠ e ∧ (∃ T, f ∈ T ∧ w T ≠ 0) ∧ ∃ T, f ∉ T ∧ w T ≠ 0 := by
  simp [freeLetters]

/-- A weight with a smaller support for which `f` is no longer free has fewer free letters. -/
private lemma card_freeLetters_lt {e f : E} {w v : Finset E → ℝ} (hf : f ∈ freeLetters e w)
    (hv : ∀ T, v T ≠ 0 → w T ≠ 0) (hfv : f ∉ freeLetters e v) :
    (freeLetters e v).card < (freeLetters e w).card := by
  refine card_lt_card ⟨fun g hg ↦ ?_, fun hsub ↦ hfv (hsub hf)⟩
  obtain ⟨hge, ⟨T, hgT, hT⟩, ⟨T', hgT', hT'⟩⟩ := mem_freeLetters.1 hg
  exact mem_freeLetters.2 ⟨hge, ⟨T, hgT, hv T hT⟩, ⟨T', hgT', hv T' hT'⟩⟩

omit [Fintype E] [DecidableEq E] in
/-- A nonnegative weight of total mass zero on a family vanishes on it. -/
private lemma sum_mul_eq_zero_of_sum_eq_zero {w : Finset E → ℝ} (hw : ∀ T, 0 ≤ w T)
    {s : Finset (Finset E)} (hs : ∑ T ∈ s, w T = 0) (g : Finset E → ℝ) :
    ∑ T ∈ s, w T * g T = 0 :=
  sum_eq_zero fun T hT ↦ by
    rw [(sum_eq_zero_iff_of_nonneg fun T _ ↦ hw T).1 hs T hT, zero_mul]

/-- There is a letter with `0 < p(f) < 1` whose indicator has nonnegative covariance with `G`. -/
private lemma exists_covariance_nonneg {m : ℕ} {w : Finset E → ℝ} (h : IsNegDep m w) (e : E)
    (G : Finset E → ℝ)
    (hex : ∃ f, f ≠ e ∧ 0 < ∑ T with e ∈ T ∧ f ∈ T, w T ∧
      ∑ T with e ∈ T ∧ f ∈ T, w T < ∑ T with e ∈ T, w T) :
    ∃ f, f ≠ e ∧ 0 < ∑ T with e ∈ T ∧ f ∈ T, w T ∧
      ∑ T with e ∈ T ∧ f ∈ T, w T < ∑ T with e ∈ T, w T ∧
      (∑ T with e ∈ T, w T * G T) * (∑ T with e ∈ T ∧ f ∈ T, w T) ≤
        (∑ T with e ∈ T ∧ f ∈ T, w T * G T) * (∑ T with e ∈ T, w T) := by
  set a := ∑ T with e ∈ T, w T with ha
  set G₁ := ∑ T with e ∈ T, w T * G T with hG₁
  let c : E → ℝ := fun f ↦
    (∑ T with e ∈ T ∧ f ∈ T, w T * G T) * a - G₁ * ∑ T with e ∈ T ∧ f ∈ T, w T
  have hsum : ∀ g : Finset E → ℝ, ∑ f ∈ univ.erase e, ∑ T with e ∈ T ∧ f ∈ T, w T * g T =
      (m - 1 : ℕ) * ∑ T with e ∈ T, w T * g T := by
    intro g
    simp_rw [← filter_filter, sum_filter (s := univ.filter (e ∈ ·))]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun T hT ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rcases eq_or_ne (w T) 0 with h0 | h0
    · simp [h0]
    have : (univ.erase e).filter (· ∈ T) = T.erase e := by ext; simp
    rw [this, card_erase_of_mem (mem_filter.1 hT).2, h.card_eq T h0]
  have hc : ∑ f ∈ univ.erase e, c f = 0 := by
    have h1 := hsum fun _ ↦ 1
    simp only [mul_one] at h1
    rw [sum_sub_distrib, ← sum_mul, ← mul_sum, hsum G, h1, ← ha, ← hG₁]
    ring
  let I : Finset E := (univ.erase e).filter fun f ↦
    0 < ∑ T with e ∈ T ∧ f ∈ T, w T ∧ ∑ T with e ∈ T ∧ f ∈ T, w T < a
  have hI : ∑ f ∈ I, c f = 0 := by
    rw [← hc]
    refine sum_filter_of_ne fun f _ hcf ↦ ?_
    have hsplit : ∀ g : Finset E → ℝ, (∑ T with e ∈ T ∧ f ∈ T, g T) +
        (∑ T with e ∈ T ∧ f ∉ T, g T) = ∑ T with e ∈ T, g T :=
      sum_filter_and_add_sum_filter_and_not (e ∈ ·) (f ∈ ·)
    have hnn : ∀ s : Finset (Finset E), 0 ≤ ∑ T ∈ s, w T := fun s ↦
      sum_nonneg fun T _ ↦ h.nonneg T
    refine ⟨(hnn _).lt_of_ne fun h0 ↦ hcf ?_, ?_⟩
    · simp only [c]
      rw [sum_mul_eq_zero_of_sum_eq_zero h.nonneg h0.symm, ← h0]
      ring
    · have h1 := hsplit w
      rw [← ha] at h1
      refine lt_of_le_of_ne (by linarith [hnn (univ.filter fun T ↦ e ∈ T ∧ f ∉ T)])
        fun h0 ↦ hcf ?_
      have h2 := hsplit fun T ↦ w T * G T
      rw [sum_mul_eq_zero_of_sum_eq_zero h.nonneg (s := univ.filter fun T ↦ e ∈ T ∧ f ∉ T)
        (by linarith), add_zero, ← hG₁] at h2
      simp only [c]
      rw [h2, h0]
      ring
  have hne : I.Nonempty := by
    obtain ⟨f, hfe, hf⟩ := hex
    exact ⟨f, mem_filter.2 ⟨mem_erase.2 ⟨hfe, mem_univ _⟩, hf⟩⟩
  obtain ⟨f, hfI, hcf⟩ := exists_le_of_sum_le hne (f := fun _ ↦ (0 : ℝ)) (g := c)
    (by rw [sum_const_zero, hI])
  obtain ⟨hfe, hf0, hf1⟩ := mem_filter.1 hfI
  exact ⟨f, (mem_erase.1 hfe).1, hf0, hf1, sub_nonneg.1 hcf⟩

/-- The arithmetic of the induction step: `a, b` are masses, `a₁, b₁` the masses with the letter,
`G, g` the integrals of the first function, `H, k` those of the second one. -/
private lemma step_arith {a a₁ b b₁ G g H k : ℝ} (ha₁ : 0 < a₁) (ha : a₁ < a)
    (hb₁ : b₁ ≤ b) (hp : a₁ * b ≤ a * b₁) (hcov : G * a₁ ≤ g * a) (h₁ : g * b₁ ≤ k * a₁)
    (h₀ : (G - g) * (b - b₁) ≤ (H - k) * (a - a₁)) (htop : b₁ = b → H = k) :
    G * b ≤ H * a := by
  have ha0 : 0 < a := ha₁.trans ha
  have ha₂ : 0 < a - a₁ := sub_pos.2 ha
  set x := g / a₁ with hx
  set y := (G - g) / (a - a₁) with hy
  have hg : g = x * a₁ := by rw [hx]; field_simp
  have hG : G = x * a₁ + y * (a - a₁) := by rw [hy, ← hg]; field_simp; ring
  have hyx : y ≤ x := by
    rw [hy, hx, div_le_div_iff₀ ha₂ ha₁]
    linarith
  have hk : x * b₁ ≤ k := by
    refine le_of_mul_le_mul_right ?_ ha₁
    calc x * b₁ * a₁ = g * b₁ := by rw [hg]; ring
      _ ≤ k * a₁ := h₁
  have hHk : y * (b - b₁) ≤ H - k := by
    rcases hb₁.eq_or_lt with heq | _
    · rw [htop heq, heq]
      simp
    refine le_of_mul_le_mul_right ?_ ha₂
    have : y * (a - a₁) = G - g := by rw [hy]; field_simp
    calc y * (b - b₁) * (a - a₁) = (G - g) * (b - b₁) := by rw [← this]; ring
      _ ≤ (H - k) * (a - a₁) := h₀
  have hmix : G * b ≤ (x * b₁ + y * (b - b₁)) * a := by
    have := mul_nonneg (sub_nonneg.2 hyx) (sub_nonneg.2 hp)
    rw [hG]
    linarith
  exact hmix.trans (mul_le_mul_of_nonneg_right (by linarith) ha0.le)

/-- The case where every letter `f ≠ e` is in all or in none of the sets that contain `e`. -/
private lemma feder_mihail_point {m : ℕ} {w : Finset E → ℝ} (h : IsNegDep m w) (e : E)
    {F₀ F₁ : Finset E → ℝ}
    (hF : ∀ (S : Finset E) (y : E), e ∉ S → y ∉ S → y ≠ e → S.card + 1 = m →
      F₁ S ≤ F₀ (insert y S))
    (ha : 0 < ∑ T with e ∈ T, w T)
    (hpt : ∀ f, f ≠ e → 0 < ∑ T with e ∈ T ∧ f ∈ T, w T →
      ∑ T with e ∈ T ∧ f ∈ T, w T = ∑ T with e ∈ T, w T) :
    (∑ T with e ∈ T, w T * F₁ (T.erase e)) * (∑ T with e ∉ T, w T) ≤
      (∑ T with e ∉ T, w T * F₀ T) * (∑ T with e ∈ T, w T) := by
  set a := ∑ T with e ∈ T, w T with ha'
  set b := ∑ T with e ∉ T, w T with hb'
  let S : Finset E := (univ.erase e).filter fun f ↦ ∑ T with e ∈ T ∧ f ∈ T, w T = a
  have heS : e ∉ S := by simp [S]
  have hfull : ∀ (P Q : Finset E → Prop) [DecidablePred P] [DecidablePred Q],
      ∑ T with P T ∧ Q T, w T = ∑ T with P T, w T → ∀ T, P T → w T ≠ 0 → Q T := by
    intro P Q _ _ heq T hP hT
    by_contra hQ
    have h1 := sum_filter_and_add_sum_filter_and_not P Q w
    rw [heq, add_eq_left, sum_eq_zero_iff_of_nonneg fun T _ ↦ h.nonneg T] at h1
    exact hT (h1 T (by simp [hP, hQ]))
  have h1 : ∀ T, e ∈ T → w T ≠ 0 → T.erase e = S := by
    intro T heT hT
    ext f
    simp only [S, mem_erase, mem_filter, mem_univ, and_true]
    refine and_congr_right fun hfe ↦ ⟨fun hfT ↦ hpt f hfe ?_, fun hf ↦ ?_⟩
    · exact ((h.nonneg T).lt_of_ne' hT).trans_le
        (single_le_sum (fun T _ ↦ h.nonneg T) (by simp [heT, hfT]))
    · exact hfull (e ∈ ·) (f ∈ ·) hf T heT hT
  obtain ⟨T₁, hT₁, hwT₁⟩ := exists_ne_zero_of_sum_ne_zero ha.ne'
  have hcard : S.card + 1 = m := by
    have heT₁ := (mem_filter.1 hT₁).2
    rw [← h1 T₁ heT₁ hwT₁, card_erase_add_one heT₁, h.card_eq T₁ hwT₁]
  have h0 : ∀ T, e ∉ T → w T ≠ 0 → w T * F₁ S ≤ w T * F₀ T := by
    intro T heT hT
    refine mul_le_mul_of_nonneg_left ?_ (h.nonneg T)
    have hST : S ⊆ T := by
      intro f hf
      obtain ⟨hfe, hfa⟩ := mem_filter.1 hf
      have hfe := (mem_erase.1 hfe).1
      refine hfull (e ∉ ·) (f ∈ ·) ?_ T heT hT
      have hneg := h.neg_corr ∅ ∅ e f hfe.symm
      simp only [empty_subset, disjoint_empty_left, and_self, true_and] at hneg
      have hA := sum_filter_and_add_sum_filter_and_not (e ∈ ·) (f ∈ ·) w
      have hB := sum_filter_and_add_sum_filter_and_not (e ∉ ·) (f ∈ ·) w
      rw [← ha', hfa, add_eq_left] at hA
      rw [← hb'] at hB ⊢
      rw [hfa, hA, zero_mul] at hneg
      refine le_antisymm ?_ (le_of_not_gt fun hlt ↦ ?_)
      · rw [← hB]
        exact le_add_of_nonneg_right (sum_nonneg fun T _ ↦ h.nonneg T)
      · exact (mul_pos ha (sub_pos.2 hlt)).not_ge (by rwa [← hB, add_sub_cancel_left])
    have hsd : (T \ S).card = 1 := by
      rw [card_sdiff_of_subset hST, h.card_eq T hT]
      omega
    obtain ⟨y, hy⟩ := card_eq_one.1 hsd
    have hyT : y ∈ T \ S := hy ▸ mem_singleton_self y
    rw [mem_sdiff] at hyT
    have hT' : T = insert y S := by
      rw [insert_eq, ← hy, sdiff_union_of_subset hST]
    rw [hT']
    exact hF S y heS hyT.2 (fun hye ↦ heT (hye ▸ hyT.1)) hcard
  have hG₁ : ∑ T with e ∈ T, w T * F₁ (T.erase e) = a * F₁ S := by
    rw [ha', sum_mul]
    refine sum_congr rfl fun T hT ↦ ?_
    rcases eq_or_ne (w T) 0 with hw | hw
    · simp [hw]
    rw [h1 T (mem_filter.1 hT).2 hw]
  have hG₀ : b * F₁ S ≤ ∑ T with e ∉ T, w T * F₀ T := by
    rw [hb', sum_mul]
    refine sum_le_sum fun T hT ↦ ?_
    rcases eq_or_ne (w T) 0 with hw | hw
    · simp [hw]
    exact h0 T (mem_filter.1 hT).2 hw
  calc (∑ T with e ∈ T, w T * F₁ (T.erase e)) * b = b * F₁ S * a := by rw [hG₁]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hG₀ ha.le

/-- **Theorem of Feder and Mihail**, for a pair of functions `F₁`, `F₀` such that
`F₁ S ≤ F₀ (S ∪ {y})`: the mean of `F₁(T \ {e})` given `e ∈ T` is at most the mean of `F₀(T)` given
`e ∉ T`. -/
theorem IsNegDep.feder_mihail {m : ℕ} {w : Finset E → ℝ} (h : IsNegDep m w) (e : E)
    {F₀ F₁ : Finset E → ℝ}
    (hF : ∀ (S : Finset E) (y : E), e ∉ S → y ∉ S → y ≠ e → S.card + 1 = m →
      F₁ S ≤ F₀ (insert y S)) :
    (∑ T with e ∈ T, w T * F₁ (T.erase e)) * (∑ T with e ∉ T, w T) ≤
      (∑ T with e ∉ T, w T * F₀ T) * (∑ T with e ∈ T, w T) := by
  induction hn : (freeLetters e w).card using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  have hnn : ∀ s : Finset (Finset E), 0 ≤ ∑ T ∈ s, w T := fun s ↦ sum_nonneg fun T _ ↦ h.nonneg T
  rcases (hnn (univ.filter (e ∈ ·))).eq_or_lt with ha | ha
  · rw [sum_mul_eq_zero_of_sum_eq_zero h.nonneg ha.symm, ← ha, zero_mul, mul_zero]
  rcases (hnn (univ.filter (e ∉ ·))).eq_or_lt with hb | _
  · rw [sum_mul_eq_zero_of_sum_eq_zero h.nonneg hb.symm, ← hb, zero_mul, mul_zero]
  by_cases hex : ∃ f, f ≠ e ∧ 0 < ∑ T with e ∈ T ∧ f ∈ T, w T ∧
      ∑ T with e ∈ T ∧ f ∈ T, w T < ∑ T with e ∈ T, w T
  swap
  · refine feder_mihail_point h e hF ha fun f hfe hpos ↦ ?_
    refine le_antisymm ?_ (not_lt.1 fun hlt ↦ hex ⟨f, hfe, hpos, hlt⟩)
    exact sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun _ _ hT ↦ hT.1)
      fun T _ _ ↦ h.nonneg T
  obtain ⟨f, hfe, ha₁, haa, hcov⟩ :=
    exists_covariance_nonneg h e (fun T ↦ F₁ (T.erase e)) hex
  have hsplit : ∀ (P : Finset E → Prop) [DecidablePred P] (g : Finset E → ℝ),
      (∑ T with P T ∧ f ∈ T, g T) + (∑ T with P T ∧ f ∉ T, g T) = ∑ T with P T, g T :=
    fun P _ ↦ sum_filter_and_add_sum_filter_and_not P (f ∈ ·)
  have hfree : f ∈ freeLetters e w := by
    have h2 : 0 < ∑ T with e ∈ T ∧ f ∉ T, w T := by linarith [hsplit (e ∈ ·) w]
    obtain ⟨T, hT, hwT⟩ := exists_ne_zero_of_sum_ne_zero ha₁.ne'
    obtain ⟨T', hT', hwT'⟩ := exists_ne_zero_of_sum_ne_zero h2.ne'
    exact mem_freeLetters.2
      ⟨hfe, ⟨T, (mem_filter.1 hT).2.2, hwT⟩, ⟨T', (mem_filter.1 hT').2.2, hwT'⟩⟩
  have hIH₁ := ih _ (hn ▸ card_freeLetters_lt (v := fun T ↦ if f ∈ T then w T else 0) hfree
    (fun T hT ↦ (ite_ne_right_iff.1 hT).2)
    (fun hmem ↦ by
      obtain ⟨-, -, T, hfT, hT⟩ := mem_freeLetters.1 hmem
      exact hfT (ite_ne_right_iff.1 hT).1)) (h.restrict_mem f) rfl
  have hIH₀ := ih _ (hn ▸ card_freeLetters_lt (v := fun T ↦ if f ∈ T then 0 else w T) hfree
    (fun T hT ↦ (Ne.symm (ite_ne_left_iff.1 hT).2))
    (fun hmem ↦ by
      obtain ⟨-, ⟨T, hfT, hT⟩, -⟩ := mem_freeLetters.1 hmem
      exact (ite_ne_left_iff.1 hT).1 hfT)) (h.restrict_notMem f) rfl
  simp only [ite_mul, zero_mul, sum_filter_ite] at hIH₁
  simp only [← ite_not (f ∈ _), ite_mul, zero_mul, sum_filter_ite] at hIH₀
  have hneg := h.neg_corr ∅ ∅ e f hfe.symm
  simp only [empty_subset, disjoint_empty_left, and_self, true_and] at hneg
  have hA := hsplit (e ∈ ·) w
  have hB := hsplit (e ∉ ·) w
  refine step_arith (a₁ := ∑ T with e ∈ T ∧ f ∈ T, w T) (b₁ := ∑ T with e ∉ T ∧ f ∈ T, w T)
    (g := ∑ T with e ∈ T ∧ f ∈ T, w T * F₁ (T.erase e))
    (k := ∑ T with e ∉ T ∧ f ∈ T, w T * F₀ T) ha₁ haa ?_ ?_ hcov hIH₁ ?_ ?_
  · linarith [hnn (univ.filter fun T ↦ e ∉ T ∧ f ∉ T)]
  · rw [← hA, ← hB]
    linarith
  · rw [← hsplit (e ∈ ·) fun T ↦ w T * F₁ (T.erase e), ← hsplit (e ∉ ·) fun T ↦ w T * F₀ T,
      ← hA, ← hB]
    simpa only [add_sub_cancel_left] using hIH₀
  · intro heq
    rw [← hsplit (e ∉ ·) fun T ↦ w T * F₀ T, add_eq_left]
    exact sum_mul_eq_zero_of_sum_eq_zero h.nonneg (by linarith) _

end BetaEnsembles
