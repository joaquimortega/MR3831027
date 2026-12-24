/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Kernel

/-!
# Fekete points (Section 3) and the arrays `F_{(1±ε)k}` (Section 4)

Lemma 6 is stated with an integer `d` in the place of `ε k`.

## Implementation notes

In (19) the normalisation is bounded below by `d ^ (2 * n)` and the integral of the product of
the two kernels above by `d ^ n`. The estimates (19) and (20) are shared by both parts of Lemma 6
(`exists_kernel_prod_bounds`), as is the integrated form of (22).
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {H : Submodule ℂ (X → ℂ)}

omit [MetricSpace X] [MeasurableSpace X] in
/-- A basis of a space of functions is nonsingular on a suitable family of points. -/
private theorem exists_det_ne_zero {N : ℕ} (b : Basis (Fin N) ℂ H) :
    ∃ y : Fin N → X, (Matrix.of fun i j ↦ (b i : X → ℂ) (y j)).det ≠ 0 := by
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
  have hcols : LinearIndependent ℂ (Matrix.of fun i j ↦ (b i : X → ℂ) (y j)).col := by
    have : (Matrix.of fun i j ↦ (b i : X → ℂ) (y j)).col = fun j ↦ ((e j : t) : Fin N → ℂ) := by
      funext j
      rw [← hy j]
      rfl
    rw [this]
    exact hli.comp e e.injective
  rw [Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hcols
  exact hcols.ne_zero

omit [MetricSpace X] [MeasurableSpace X] in
/-- At a maximum of the determinant it does not vanish, so the points are distinct. -/
private theorem det_ne_zero_of_max {N : ℕ} (b : Basis (Fin N) ℂ H) (x : Fin N → X)
    (hx : ∀ y : Fin N → X, ‖(Matrix.of fun i j ↦ (b i : X → ℂ) (y j)).det‖ ≤
      ‖(Matrix.of fun i j ↦ (b i : X → ℂ) (x j)).det‖) :
    (Matrix.of fun i j ↦ (b i : X → ℂ) (x j)).det ≠ 0 ∧ Function.Injective x := by
  obtain ⟨y, hy⟩ := exists_det_ne_zero b
  have h0 : (Matrix.of fun i j ↦ (b i : X → ℂ) (x j)).det ≠ 0 :=
    norm_pos_iff.1 ((norm_pos_iff.2 hy).trans_le (hx y))
  refine ⟨h0, fun j k hjk ↦ ?_⟩
  by_contra h
  exact h0 (Matrix.det_zero_of_column_eq h fun i ↦ by simp [hjk])

omit [MeasurableSpace X] [BorelSpace X] in
/-- Fekete configurations exist. -/
theorem exists_isFeketeSet (hH : IsSectionSpace H) : ∃ F, IsFeketeSet H F := by
  classical
  have := hH.finiteDimensional
  let b := Module.finBasis ℂ H
  let M : (Fin (finrank ℂ H) → X) → Matrix (Fin (finrank ℂ H)) (Fin (finrank ℂ H)) ℂ :=
    fun x ↦ Matrix.of fun i j ↦ (b i : X → ℂ) (x j)
  have hne : Nonempty (Fin (finrank ℂ H) → X) := by
    rcases isEmpty_or_nonempty X with hX | hX
    · have : finrank ℂ H = 0 := Module.finrank_zero_of_subsingleton
      rw [this]
      exact ⟨Fin.elim0⟩
    · infer_instance
  have hcont : Continuous fun x ↦ ‖(M x).det‖ := by
    have h : (fun x ↦ ‖(M x).det‖) = fun x ↦ √(∑ σ : Equiv.Perm (Fin (finrank ℂ H)),
        ∑ τ : Equiv.Perm (Fin (finrank ℂ H)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ j, (b (σ j) : X → ℂ) (x j) * conj ((b (τ j) : X → ℂ) (x j))).re := by
      funext x
      have : (M x).det * conj (M x).det = ∑ σ : Equiv.Perm (Fin (finrank ℂ H)),
          ∑ τ : Equiv.Perm (Fin (finrank ℂ H)),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
              ∏ j, (b (σ j) : X → ℂ) (x j) * conj ((b (τ j) : X → ℂ) (x j)) := by
        rw [Matrix.det_apply', map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
        simp only [map_mul, map_intCast, map_prod, Finset.prod_mul_distrib, M, Matrix.of_apply]
        ring
      rw [← this, Complex.mul_conj, Complex.ofReal_re, ← Complex.norm_def]
    rw [h]
    refine (Complex.continuous_re.comp ?_).sqrt
    refine continuous_finsetSum _ fun σ _ ↦ continuous_finsetSum _ fun τ _ ↦
      continuous_const.mul (continuous_finsetProd _ fun j _ ↦ ?_)
    exact (hH.continuous_mul_conj _ (b (σ j)).property _ (b (τ j)).property).comp
      (continuous_apply j)
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
  exact ⟨Finset.univ.image x, b, x, by simp, fun y ↦ hx (mem_univ y)⟩

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A Fekete configuration has `dim H` points. -/
theorem IsFeketeSet.card_eq {F : Finset X} (hF : IsFeketeSet H F) :
    F.card = finrank ℂ H := by
  classical
  obtain ⟨b, x, hFx, hx⟩ := hF
  have hinj := (det_ne_zero_of_max b x hx).2
  have : F = Finset.univ.image x := Finset.coe_injective (by simpa using hFx)
  rw [this, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The Lagrange sections (12), (13), and the expansion of a section in terms of them. -/
theorem IsFeketeSet.exists_lagrange {F : Finset X} (hF : IsFeketeSet H F) :
    ∃ l : X → X → ℂ, (∀ a ∈ F, l a ∈ H) ∧ (∀ a ∈ F, l a a = 1) ∧
      (∀ a ∈ F, ∀ b ∈ F, b ≠ a → l a b = 0) ∧ (∀ a ∈ F, ∀ x, ‖l a x‖ ≤ 1) ∧
      ∀ s ∈ H, ∀ x, s x = ∑ a ∈ F, s a * l a x := by
  classical
  obtain ⟨b, x, hFx, hx⟩ := hF
  obtain ⟨hdet, hinj⟩ := det_ne_zero_of_max b x hx
  set M := Matrix.of fun i j ↦ (b i : X → ℂ) (x j) with hM
  set L : Fin (finrank ℂ H) → X → ℂ :=
    fun j z ↦ (M.updateCol j fun i ↦ (b i : X → ℂ) z).det / M.det with hL
  have hmem : ∀ j, L j ∈ H := by
    intro j
    have : L j = M.det⁻¹ • ∑ i, M.adjugate j i • (b i : X → ℂ) := by
      funext z
      change (M.updateCol j fun i ↦ (b i : X → ℂ) z).det / M.det = _
      rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, div_eq_inv_mul]
      simp [Matrix.mulVec, dotProduct]
    rw [this]
    exact H.smul_mem _ (H.sum_mem fun i _ ↦ H.smul_mem _ (b i).property)
  have hval : ∀ j k, L j (x k) = if j = k then 1 else 0 := by
    intro j k
    change (M.updateCol j fun i ↦ M i k).det / M.det = _
    split_ifs with h
    · subst h
      rw [Matrix.updateCol_eq_self, div_self hdet]
    · rw [Matrix.det_zero_of_column_eq h, zero_div]
      intro i
      rw [Matrix.updateCol_self, Matrix.updateCol_ne (Ne.symm h)]
  have hbound : ∀ j z, ‖L j z‖ ≤ 1 := by
    intro j z
    have : (M.updateCol j fun i ↦ (b i : X → ℂ) z) =
        Matrix.of fun i k ↦ (b i : X → ℂ) (Function.update x j z k) := by
      ext i k
      simp only [hM, Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
      split_ifs <;> rfl
    simp only [hL, this, norm_div]
    exact div_le_one_of_le₀ (hx _) (norm_nonneg _)
  set l : X → X → ℂ := fun a ↦ if h : ∃ j, x j = a then L h.choose else 0 with hl
  have hlx : ∀ j, l (x j) = L j := fun j ↦ by
    have h : ∃ i, x i = x j := ⟨j, rfl⟩
    simp only [hl, dite_eq_left h, hinj h.choose_spec]
  have hFimage : F = Finset.univ.image x := Finset.coe_injective (by simpa using hFx)
  have hF' : ∀ a ∈ F, ∃ j, x j = a := fun a ha ↦ by simpa [hFimage] using ha
  refine ⟨l, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, rfl⟩ := hF' a ha
    rw [hlx]
    exact hmem j
  · intro a ha
    obtain ⟨j, rfl⟩ := hF' a ha
    simp [hlx, hval]
  · intro a ha c hc hne
    obtain ⟨j, rfl⟩ := hF' a ha
    obtain ⟨k, rfl⟩ := hF' c hc
    have : j ≠ k := fun h ↦ hne (by rw [h])
    simp [hlx, hval, this]
  · intro a ha z
    obtain ⟨j, rfl⟩ := hF' a ha
    rw [hlx]
    exact hbound j z
  · intro s hs z
    set g : H := ⟨s, hs⟩ - ∑ j, s (x j) • ⟨L j, hmem j⟩ with hg
    have hgx : ∀ k, (g : X → ℂ) (x k) = 0 := fun k ↦ by
      simp [hg, hval]
    have hrepr : ∀ p, (g : X → ℂ) p = ∑ i, b.repr g i * (b i : X → ℂ) p := fun p ↦ by
      have h := congrArg (fun f : H ↦ (f : X → ℂ) p) (b.sum_repr g)
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul,
        Pi.smul_apply, smul_eq_mul] at h
      exact h.symm
    have hc : (fun i ↦ b.repr g i) = 0 := by
      refine Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun k ↦ ?_)
      rw [Pi.zero_apply, ← hgx k, hrepr]
      rfl
    have h0 : (g : X → ℂ) z = 0 := by
      rw [hrepr]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [congrFun hc i, Pi.zero_apply, zero_mul]
    rw [hFimage, Finset.sum_image hinj.injOn]
    simp only [hg, AddSubgroupClass.coe_sub, Pi.sub_apply, AddSubmonoidClass.coe_finsetSum,
      Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at h0
    simpa only [hlx] using h0

variable {S : SectionSystem X} {n : ℕ}

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- **Lemma 3.** Fekete arrays are separated. -/
theorem SectionSystem.IsRegular.exists_isSeparatedAt (hS : S.IsRegular V n) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ k : ℕ, 1 ≤ k → ∀ F, IsFeketeSet (S.H k) F → IsSeparatedAt δ k F := by
  obtain ⟨C, hC, hlip⟩ := hS.lipschitz
  refine ⟨min 1 C⁻¹, lt_min one_pos (inv_pos.2 hC), min_le_left _ _,
    fun k hk F hF a ha c hc hne ↦ ?_⟩
  obtain ⟨l, hmem, hone, hzero, hle, -⟩ := hF.exists_lagrange
  have h := hlip k hk (l a) (hmem a ha) 1 (hle a ha) a c
  rw [hone a ha, hzero a ha c hc hne.symm] at h
  simp only [norm_one, norm_zero, sub_zero, abs_one, mul_one] at h
  have hk0 : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  rw [div_le_iff₀ hk0]
  refine (min_le_right _ _).trans ?_
  rw [inv_le_iff_one_le_mul₀' hC]
  linarith

omit [V.IsOpenPosMeasure] in
/-- The integrated form of the estimate (22): a Schur test. -/
private theorem integral_norm_sq_le_of_le_sum {f : X → ℂ} (hf : Continuous fun x ↦ ‖f x‖)
    {Λ : Finset X} {v : X → ℂ} {q : X → X → ℝ} (hq : ∀ a ∈ Λ, Continuous (q a))
    (hq0 : ∀ a ∈ Λ, ∀ x, 0 ≤ q a x) (hfq : ∀ x, ‖f x‖ ≤ ∑ a ∈ Λ, ‖v a‖ * q a x)
    {P T : ℝ} (hP : 0 ≤ P) (hsum : ∀ x, ∑ a ∈ Λ, q a x ≤ P) (hint : ∀ a ∈ Λ, ∫ x, q a x ∂V ≤ T) :
    ∫ x, ‖f x‖ ^ 2 ∂V ≤ P * T * ∑ a ∈ Λ, ‖v a‖ ^ 2 := by
  have hi : ∀ g : X → ℝ, Continuous g → Integrable g V := fun g hg ↦
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ x, ‖f x‖ ^ 2 ≤ P * ∑ a ∈ Λ, ‖v a‖ ^ 2 * q a x := by
    intro x
    have hcs : (∑ a ∈ Λ, ‖v a‖ * q a x) ^ 2 ≤
        (∑ a ∈ Λ, ‖v a‖ ^ 2 * q a x) * ∑ a ∈ Λ, q a x :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Λ
        (fun a ha ↦ mul_nonneg (sq_nonneg _) (hq0 a ha x)) (fun a ha ↦ hq0 a ha x)
        fun a _ ↦ le_of_eq (by ring)
    refine (pow_le_pow_left₀ (norm_nonneg _) (hfq x) 2).trans (hcs.trans ?_)
    rw [mul_comm P]
    exact mul_le_mul_of_nonneg_left (hsum x)
      (Finset.sum_nonneg fun a ha ↦ mul_nonneg (sq_nonneg _) (hq0 a ha x))
  have hci : ∀ a ∈ Λ, Integrable (fun x ↦ ‖v a‖ ^ 2 * q a x) V := fun a ha ↦
    (hi _ (hq a ha)).const_mul _
  calc ∫ x, ‖f x‖ ^ 2 ∂V ≤ ∫ x, P * ∑ a ∈ Λ, ‖v a‖ ^ 2 * q a x ∂V :=
        integral_mono (hi _ (hf.pow 2)) ((integrable_finsetSum _ hci).const_mul _) hpt
    _ = P * ∑ a ∈ Λ, ‖v a‖ ^ 2 * ∫ x, q a x ∂V := by
        rw [integral_const_mul, integral_finsetSum _ hci]
        simp_rw [integral_const_mul]
    _ ≤ P * ∑ a ∈ Λ, ‖v a‖ ^ 2 * T :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha ↦
          mul_le_mul_of_nonneg_left (hint a ha) (sq_nonneg _)) hP
    _ = P * T * ∑ a ∈ Λ, ‖v a‖ ^ 2 := by rw [← Finset.sum_mul]; ring

/-- The estimates of the products `K_m(x, a) K_{d-m}(x, a)`, `m = ⌊d/2⌋`, used in the proof of
Lemma 6: the lower bound of the normalisation, (19) and (20). -/
private theorem exists_kernel_prod_bounds (hS : S.IsRegular V n) {β : X → ℝ}
    (hP : S.IsPositive V n β) :
    ∃ A B E : ℝ, 0 < A ∧ 0 < B ∧ 0 < E ∧ ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀,
      (∀ a, A * (d : ℝ) ^ (2 * n) ≤
        ‖kernel V (S.H (d / 2)) a a‖ * ‖kernel V (S.H (d - d / 2)) a a‖) ∧
      (∀ a, ∫ x, ‖kernel V (S.H (d / 2)) x a‖ * ‖kernel V (S.H (d - d / 2)) x a‖ ∂V ≤
        B * (d : ℝ) ^ n) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ L : ℕ, d ≤ L → ∀ Λ : Finset X, IsSeparatedAt δ L Λ → ∀ x,
        ∑ a ∈ Λ, ‖kernel V (S.H (d / 2)) x a‖ * ‖kernel V (S.H (d - d / 2)) x a‖ ≤
          E * (L : ℝ) ^ n * (d : ℝ) ^ n / δ ^ (2 * n) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, k₀, hk₀, hdiag⟩ := hP.diag
  obtain ⟨C₂, hC₂, hsum⟩ := hS.sum_le (p := 2) one_le_two
  refine ⟨c₁ ^ 2 / 9 ^ n, C₁, C₂ * C₁, by positivity, hC₁, by positivity, 2 * k₀ + 1,
    by omega, fun d hd ↦ ?_⟩
  have hm : k₀ ≤ d / 2 := by omega
  have hm' : k₀ ≤ d - d / 2 := by omega
  have hsym : ∀ m (x a : X), ‖kernel V (S.H m) x a‖ = ‖kernel V (S.H m) a x‖ := fun m x a ↦ by
    rw [← conj_kernel a x, RCLike.norm_conj]
  have hcont : ∀ m (a : X), Continuous fun x ↦ ‖kernel V (S.H m) x a‖ := fun m a ↦
    (continuous_norm_kernel (V := V) (S.isSectionSpace m)).comp
      (continuous_id.prodMk continuous_const)
  have hsq : ∀ m (a : X), ∫ x, ‖kernel V (S.H m) x a‖ ^ 2 ∂V = ‖kernel V (S.H m) a a‖ :=
    fun m a ↦ by
      simp_rw [hsym m _ a]
      exact integral_norm_kernel_sq (S.isSectionSpace m) a
  have hle : ∀ m, k₀ ≤ m → m ≤ d → ∀ a, ‖kernel V (S.H m) a a‖ ≤ C₁ * (d : ℝ) ^ n :=
    fun m h h' a ↦ (hdiag m h a).2.trans (by gcongr)
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun δ hδ hδ1 L hL Λ hΛ x ↦ ?_⟩
  · have h3 : ∀ m, k₀ ≤ m → d ≤ 3 * m → c₁ * ((d : ℝ) / 3) ^ n ≤ ‖kernel V (S.H m) a a‖ := by
      intro m h h'
      refine le_trans ?_ (hdiag m h a).1
      have : (d : ℝ) ≤ 3 * m := by exact_mod_cast h'
      gcongr
      linarith
    have h := mul_le_mul (h3 _ hm (by omega)) (h3 _ hm' (by omega)) (by positivity)
      (norm_nonneg _)
    refine le_of_eq_of_le ?_ h
    have h9 : (9 : ℝ) ^ n = 3 ^ n * 3 ^ n := by rw [← mul_pow]; norm_num
    rw [div_pow, two_mul, pow_add, h9]
    field_simp
  · have hLp : ∀ m, MemLp (fun x ↦ ‖kernel V (S.H m) x a‖) (ENNReal.ofReal 2) V := fun m ↦
      (hcont m a).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine (integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun _ ↦ norm_nonneg _) (hLp _)
      (hLp _)).trans ?_
    simp_rw [Real.rpow_two, hsq, ← Real.sqrt_eq_rpow]
    refine (mul_le_mul (Real.sqrt_le_sqrt (hle _ hm (by omega) a))
      (Real.sqrt_le_sqrt (hle _ hm' (by omega) a)) (by positivity) (by positivity)).trans_eq ?_
    exact Real.mul_self_sqrt (by positivity)
  · have h2 : ∀ m, k₀ ≤ m → m ≤ d → ∑ a ∈ Λ, ‖kernel V (S.H m) x a‖ ^ 2 ≤
        C₂ * C₁ * (L : ℝ) ^ n * (d : ℝ) ^ n / δ ^ (2 * n) := by
      intro m h h'
      have hm1 : 1 ≤ m := hk₀.trans h
      have hmL : m ≤ L := h'.trans hL
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
      have hL0 : (0 : ℝ) < L := by exact_mod_cast hm1.trans hmL
      set δ' := δ * (√m / √L) with hδ'
      have hδ'0 : 0 < δ' := by positivity
      have hδ'1 : δ' ≤ 1 := by
        refine (mul_le_mul hδ1 ((div_le_one (by positivity)).2 ?_) (by positivity)
          zero_le_one).trans_eq (one_mul 1)
        exact Real.sqrt_le_sqrt (by exact_mod_cast hmL)
      have hsep : IsSeparatedAt δ' m Λ := fun y hy z hz hyz ↦ by
        have : δ' / √m = δ / √L := by
          rw [hδ']
          field_simp
        rw [this]
        exact hΛ y hy z hz hyz
      have h2' := hsum m hm1 δ' hδ'0 hδ'1 Λ hsep (fun y ↦ kernel V (S.H m) y x) (kernel_mem x)
      simp only [Real.rpow_two, hsq] at h2'
      simp_rw [hsym m _ x] at h2'
      refine h2'.trans ?_
      have hpow : δ' ^ (2 * n) = δ ^ (2 * n) * ((m : ℝ) ^ n / (L : ℝ) ^ n) := by
        rw [hδ', mul_pow, div_pow, pow_mul (√(m : ℝ)), pow_mul (√(L : ℝ)),
          Real.sq_sqrt hm0.le, Real.sq_sqrt hL0.le]
      refine (mul_le_mul_of_nonneg_left (hdiag m h x).2
        (by positivity)).trans ?_
      have e : C₂ * (m : ℝ) ^ n / δ' ^ (2 * n) * (C₁ * (m : ℝ) ^ n) =
          C₂ * C₁ * (L : ℝ) ^ n * (m : ℝ) ^ n / δ ^ (2 * n) := by
        rw [hpow]
        field_simp
      rw [e]
      gcongr
    have hE : 0 ≤ C₂ * C₁ * (L : ℝ) ^ n * (d : ℝ) ^ n / δ ^ (2 * n) := by positivity
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    exact (mul_le_mul (Real.sqrt_le_sqrt (h2 _ hm (by omega)))
      (Real.sqrt_le_sqrt (h2 _ hm' (by omega))) (by positivity) (by positivity)).trans_eq
      (Real.mul_self_sqrt hE)

/-- The construction of Section 4.2, for any separated set with bounded Lagrange sections at a lower
level. It proves Lemma 6 and Proposition 4. -/
theorem isInterpolationFor_of_lagrange (hS : S.IsRegular V n) {β : X → ℝ}
    (hP : S.IsPositive V n β) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ k > d, ∀ Λ : Finset X, IsSeparatedAt δ k Λ →
      ∀ (l : X → X → ℂ) (M : ℝ), (∀ a ∈ Λ, l a ∈ S.H (k - d)) → (∀ a ∈ Λ, l a a = 1) →
        (∀ a ∈ Λ, ∀ b ∈ Λ, b ≠ a → l a b = 0) → (∀ a ∈ Λ, ∀ x, ‖l a x‖ ≤ M) →
          IsInterpolationFor V (S.H k) ((k : ℝ) ^ n) Λ (C * M ^ 2 * (k / d : ℝ) ^ (2 * n)) := by
  obtain ⟨A, B, E, hA, hB, hE, d₀, hd₀, h⟩ := exists_kernel_prod_bounds hS hP
  refine ⟨E * B / (A ^ 2 * δ ^ (2 * n)), by positivity, d₀, hd₀,
    fun d hd k hk Λ hΛ l M hmem hone hzero hle v ↦ ?_⟩
  obtain ⟨hlow, h19, h20⟩ := h d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd₀.trans hd
  have hk0 : (0 : ℝ) < k := hd0.trans (by exact_mod_cast hk)
  set K := fun x a ↦ kernel V (S.H (d / 2)) x a
  set K' := fun x a ↦ kernel V (S.H (d - d / 2)) x a
  set N : X → ℝ := fun a ↦ ‖K a a‖ * ‖K' a a‖ with hN
  have hN0 : ∀ a, 0 < N a := fun a ↦ lt_of_lt_of_le (by positivity) (hlow a)
  set Q : X → X → ℂ := fun a x ↦ (N a : ℂ)⁻¹ * (l a x * K x a * K' x a) with hQ
  have hQmem : ∀ a ∈ Λ, Q a ∈ S.H k := by
    intro a ha
    have h1 := S.mul_mem _ _ _ (S.mul_mem _ _ _ (hmem a ha) _
      (kernel_mem (V := V) (H := S.H (d / 2)) a)) _
      (kernel_mem (V := V) (H := S.H (d - d / 2)) a)
    rw [show k - d + d / 2 + (d - d / 2) = k by omega] at h1
    exact (S.H k).smul_mem (N a : ℂ)⁻¹ h1
  classical
  have hQQ : ∀ a ∈ Λ, ∀ c ∈ Λ, Q a c = if a = c then 1 else 0 := by
    intro a ha c hc
    split_ifs with hac
    · subst hac
      have h1 : K a a = (‖K a a‖ : ℂ) := kernel_self a
      have h2 : K' a a = (‖K' a a‖ : ℂ) := kernel_self a
      have : K a a * K' a a = (N a : ℂ) := by rw [h1, h2, hN, Complex.ofReal_mul]
      simp only [hQ, hone a ha, one_mul, this]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hN0 a).ne')
    · simp [hQ, hzero a ha c hc (Ne.symm hac)]
  set f : X → ℂ := ∑ a ∈ Λ, v a • Q a with hf
  have hfmem : f ∈ S.H k := (S.H k).sum_mem fun a ha ↦ (S.H k).smul_mem _ (hQmem a ha)
  have hQle : ∀ a ∈ Λ, ∀ x, ‖Q a x‖ ≤ M / (A * (d : ℝ) ^ (2 * n)) * (‖K x a‖ * ‖K' x a‖) := by
    intro a ha x
    simp only [hQ, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hN0 a).le]
    have h1 : (N a)⁻¹ ≤ (A * (d : ℝ) ^ (2 * n))⁻¹ := inv_anti₀ (by positivity) (hlow a)
    calc (N a)⁻¹ * (‖l a x‖ * ‖K x a‖ * ‖K' x a‖)
        ≤ (A * (d : ℝ) ^ (2 * n))⁻¹ * (M * ‖K x a‖ * ‖K' x a‖) := by
          gcongr
          exact hle a ha x
      _ = _ := by ring
  have hQc : ∀ a ∈ Λ, Continuous fun x ↦ ‖Q a x‖ := fun a ha ↦
    (S.isSectionSpace k).continuous_norm (hQmem a ha)
  refine ⟨f, hfmem, fun c hc ↦ ?_, ?_⟩
  · rw [hf, Finset.sum_apply, Finset.sum_eq_single_of_mem c hc]
    · simp [hQQ c hc c hc]
    · intro a ha hac
      simp [hQQ a ha c hc, hac]
  rcases Λ.eq_empty_or_nonempty with hΛ0 | ⟨a₀, ha₀⟩
  · simp [hf, hΛ0]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hle a₀ ha₀ a₀)
  set P := M / (A * (d : ℝ) ^ (2 * n)) * (E * (k : ℝ) ^ n * (d : ℝ) ^ n / δ ^ (2 * n)) with hPdef
  set T := M / (A * (d : ℝ) ^ (2 * n)) * (B * (d : ℝ) ^ n) with hTdef
  have hsum : ∀ x, ∑ a ∈ Λ, ‖Q a x‖ ≤ P := fun x ↦ by
    refine (Finset.sum_le_sum fun a ha ↦ hQle a ha x).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h20 δ hδ hδ1 k hk.le Λ hΛ x) (by positivity)
  have hint : ∀ a ∈ Λ, ∫ x, ‖Q a x‖ ∂V ≤ T := fun a ha ↦ by
    have hc : Continuous fun x ↦ ‖K x a‖ * ‖K' x a‖ :=
      ((continuous_norm_kernel (V := V) (S.isSectionSpace (d / 2))).comp
        (continuous_id.prodMk continuous_const)).mul
      ((continuous_norm_kernel (V := V) (S.isSectionSpace (d - d / 2))).comp
        (continuous_id.prodMk continuous_const))
    refine (integral_mono ((hQc a ha).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _) (hQle a ha)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h19 a) (by positivity)
  have hfle : ∀ x, ‖f x‖ ≤ ∑ a ∈ Λ, ‖v a‖ * ‖Q a x‖ := fun x ↦ by
    rw [hf, Finset.sum_apply]
    exact (norm_sum_le _ _).trans_eq (by simp)
  refine (integral_norm_sq_le_of_le_sum ((S.isSectionSpace k).continuous_norm hfmem) hQc
    (fun _ _ _ ↦ norm_nonneg _) hfle (by positivity) hsum hint).trans_eq ?_
  congr 1
  rw [hPdef, hTdef, div_pow, two_mul n, pow_add, pow_add, pow_add]
  field_simp

/-- **Lemma 6**, interpolation part, with `d = ε k`. -/
theorem isInterpolationFor_fekete (hS : S.IsRegular V n) {β : X → ℝ} (hP : S.IsPositive V n β) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ k > d, ∀ F, IsFeketeSet (S.H (k - d)) F →
      IsInterpolationFor V (S.H k) ((k : ℝ) ^ n) F (C * (k / d : ℝ) ^ (2 * n)) := by
  obtain ⟨δ, hδ, hδ1, hsep⟩ := hS.exists_isSeparatedAt
  obtain ⟨C, hC, d₀, _, h⟩ := isInterpolationFor_of_lagrange hS hP hδ hδ1
  refine ⟨C, hC, d₀, fun d hd k hk F hF ↦ ?_⟩
  obtain ⟨l, hmem, hone, hzero, hle, -⟩ := hF.exists_lagrange
  have hsepk : IsSeparatedAt δ k F := fun a ha c hc hne ↦ by
    refine le_trans ?_ (hsep (k - d) (by omega) F hF a ha c hc hne)
    have : (0 : ℝ) < √((k - d : ℕ) : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast (show 0 < k - d by omega))
    gcongr
    omega
  simpa using h d hd k hk F hsepk l 1 hmem hone hzero hle

/-- **Lemma 6**, sampling part, with `d = ε k ≤ D k`. -/
theorem isSamplingFor_fekete (hS : S.IsRegular V n) {β : X → ℝ} (hP : S.IsPositive V n β) (D : ℝ) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ k : ℕ, 1 ≤ k → (d : ℝ) ≤ D * k →
      ∀ F, IsFeketeSet (S.H (k + d)) F →
        IsSamplingFor V (S.H k) ((k : ℝ) ^ n) F A (C * (k / d : ℝ) ^ (2 * n)) := by
  obtain ⟨δ, hδ, hδ1, hsep⟩ := hS.exists_isSeparatedAt
  obtain ⟨A, B, E, hA, hB, hE, d₀, hd₀, h⟩ := exists_kernel_prod_bounds hS hP
  obtain ⟨C₂, hC₂, hsum2⟩ := hS.sum_le (p := 2) one_le_two
  set D' : ℝ := 1 + |D| with hD'
  have hD'1 : 1 ≤ D' := le_add_of_nonneg_right (abs_nonneg _)
  set δ' : ℝ := δ / √D' with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' ≤ 1 :=
    (div_le_self hδ.le (Real.one_le_sqrt.2 hD'1)).trans hδ1
  refine ⟨δ' ^ (2 * n) / C₂, E * D' ^ n * B / (A ^ 2 * δ ^ (2 * n)), by positivity,
    by positivity, d₀, fun d hd k hk hdk F hF f hf ↦ ?_⟩
  obtain ⟨hlow, h19, h20⟩ := h d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd₀.trans hd
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkd : ((k + d : ℕ) : ℝ) ≤ D' * k := by
    have := mul_le_mul_of_nonneg_right (le_abs_self D) hk0.le
    rw [hD', Nat.cast_add]
    linarith
  have hsepkd := hsep (k + d) (by omega) F hF
  refine ⟨?_, ?_⟩
  · have hsepk : IsSeparatedAt δ' k F := fun a ha c hc hne ↦ by
      refine le_trans ?_ (hsepkd a ha c hc hne)
      rw [hδ', div_div, ← Real.sqrt_mul (by positivity)]
      have : (0 : ℝ) < √((k + d : ℕ) : ℝ) :=
        Real.sqrt_pos.2 (by exact_mod_cast (show 0 < k + d by omega))
      exact div_le_div_of_nonneg_left hδ.le this (Real.sqrt_le_sqrt hkd)
    have h2 := hsum2 k hk δ' hδ'0 hδ'1 F hsepk f hf
    simp only [Real.rpow_two] at h2
    have e : δ' ^ (2 * n) / C₂ / (k : ℝ) ^ n = (C₂ * (k : ℝ) ^ n / δ' ^ (2 * n))⁻¹ := by
      field_simp
    rw [e, inv_mul_le_iff₀ (by positivity)]
    exact h2
  obtain ⟨l, -, -, -, hle, hexp⟩ := hF.exists_lagrange
  set K := fun x a ↦ kernel V (S.H (d / 2)) x a
  set K' := fun x a ↦ kernel V (S.H (d - d / 2)) x a
  set N : X → ℝ := fun a ↦ ‖K a a‖ * ‖K' a a‖ with hN
  have hN0 : ∀ a, 0 < N a := fun a ↦ lt_of_lt_of_le (by positivity) (hlow a)
  set q : X → X → ℝ := fun a x ↦ (N x)⁻¹ * (‖K x a‖ * ‖K' x a‖) with hq
  have hsym : ∀ m (x a : X), ‖kernel V (S.H m) x a‖ = ‖kernel V (S.H m) a x‖ := fun m x a ↦ by
    rw [← conj_kernel a x, RCLike.norm_conj]
  have hfq : ∀ x, ‖f x‖ ≤ ∑ a ∈ F, ‖f a‖ * q a x := by
    intro x
    set P : X → ℂ := fun y ↦ (N x : ℂ)⁻¹ * (f y * K y x * K' y x) with hPx
    have hPmem : P ∈ S.H (k + d) := by
      have h1 := S.mul_mem _ _ _ (S.mul_mem _ _ _ hf _
        (kernel_mem (V := V) (H := S.H (d / 2)) x)) _
        (kernel_mem (V := V) (H := S.H (d - d / 2)) x)
      rw [show k + d / 2 + (d - d / 2) = k + d by omega] at h1
      exact (S.H (k + d)).smul_mem (N x : ℂ)⁻¹ h1
    have hPxx : P x = f x := by
      have h1 : K x x = (‖K x x‖ : ℂ) := kernel_self x
      have h2 : K' x x = (‖K' x x‖ : ℂ) := kernel_self x
      have : K x x * K' x x = (N x : ℂ) := by rw [h1, h2, hN, Complex.ofReal_mul]
      simp only [hPx]
      rw [mul_assoc (f x), this, mul_comm (f x),
        inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 (hN0 x).ne')]
    rw [← hPxx, hexp P hPmem x]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
    have e : ‖P a‖ = ‖f a‖ * q a x := by
      simp only [hPx, hq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hN0 x).le]
      rw [show ‖K a x‖ = ‖K x a‖ from hsym _ a x, show ‖K' a x‖ = ‖K' x a‖ from hsym _ a x]
      ring
    rw [norm_mul, ← e]
    exact mul_le_of_le_one_right (norm_nonneg _) (hle a ha x)
  have hKc : ∀ m, Continuous fun p : X × X ↦ ‖kernel V (S.H m) p.1 p.2‖ := fun m ↦
    continuous_norm_kernel (S.isSectionSpace m)
  have hprod : ∀ a, Continuous fun x ↦ ‖K x a‖ * ‖K' x a‖ := fun a ↦
    ((hKc _).comp (continuous_id.prodMk continuous_const)).mul
      ((hKc _).comp (continuous_id.prodMk continuous_const))
  have hqc : ∀ a, Continuous (q a) := fun a ↦
    ((((hKc _).comp (continuous_id.prodMk continuous_id)).mul
      ((hKc _).comp (continuous_id.prodMk continuous_id))).inv₀
        fun x ↦ (hN0 x).ne').mul (hprod a)
  have hqle : ∀ a x, q a x ≤ (A * (d : ℝ) ^ (2 * n))⁻¹ * (‖K x a‖ * ‖K' x a‖) := fun a x ↦
    mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (hlow x)) (by positivity)
  set P := (A * (d : ℝ) ^ (2 * n))⁻¹ *
    (E * (D' * k) ^ n * (d : ℝ) ^ n / δ ^ (2 * n)) with hPdef
  set T := (A * (d : ℝ) ^ (2 * n))⁻¹ * (B * (d : ℝ) ^ n) with hTdef
  have hsum : ∀ x, ∑ a ∈ F, q a x ≤ P := fun x ↦ by
    refine (Finset.sum_le_sum fun a _ ↦ hqle a x).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((h20 δ hδ hδ1 (k + d) (by omega) F hsepkd x).trans ?_)
      (by positivity)
    gcongr
  have hint : ∀ a ∈ F, ∫ x, q a x ∂V ≤ T := fun a _ ↦ by
    refine (integral_mono ((hqc a).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (((hprod a).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _) (hqle a)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h19 a) (by positivity)
  refine (integral_norm_sq_le_of_le_sum (v := f) ((S.isSectionSpace k).continuous_norm hf)
    (fun a _ ↦ hqc a) (fun a _ x ↦ by positivity) hfq (by positivity) hsum hint).trans_eq ?_
  congr 1
  rw [hPdef, hTdef, div_pow, two_mul n, pow_add, pow_add, pow_add, mul_pow D']
  field_simp

end FM
