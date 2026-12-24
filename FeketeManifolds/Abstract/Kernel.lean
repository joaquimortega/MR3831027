/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Defs

/-!
# The Bergman kernel (Section 2.2) and Lemma 2

## Implementation notes

Orthonormal bases come from Mathlib's `stdOrthonormalBasis` for a local inner product on `H`.
Independence of the basis is the unitarity of the change of basis matrix.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {H : Submodule ℂ (X → ℂ)}

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The modulus of a section is continuous. -/
theorem IsSectionSpace.continuous_norm (hH : IsSectionSpace H) {s : X → ℂ} (hs : s ∈ H) :
    Continuous fun x ↦ ‖s x‖ := by
  have h : (fun x ↦ ‖s x‖) = fun x ↦ √(s x * conj (s x)).re := by
    funext x
    rw [Complex.mul_conj, Complex.ofReal_re, ← Complex.norm_def]
  rw [h]
  exact (Complex.continuous_re.comp (hH.continuous_mul_conj s hs s hs)).sqrt

omit [V.IsOpenPosMeasure] [IsFiniteMeasure V] in
/-- The product of a section and a conjugate section is integrable for every finite measure. -/
theorem IsSectionSpace.integrable_mul_conj (hH : IsSectionSpace H) (μ : Measure X)
    [IsFiniteMeasure μ] {s t : X → ℂ} (hs : s ∈ H) (ht : t ∈ H) :
    Integrable (fun x ↦ s x * conj (t x)) μ :=
  (hH.continuous_mul_conj s hs t ht).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [V.IsOpenPosMeasure] [IsFiniteMeasure V] in
/-- The square of the modulus of a section is integrable for every finite measure. -/
theorem IsSectionSpace.integrable_norm_sq (hH : IsSectionSpace H) (μ : Measure X)
    [IsFiniteMeasure μ] {s : X → ℂ} (hs : s ∈ H) : Integrable (fun x ↦ ‖s x‖ ^ 2) μ :=
  ((hH.continuous_norm hs).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The scalar product `ip` is Hermitian: conjugating it exchanges its arguments. -/
private theorem conj_ip (s t : X → ℂ) : conj (ip V s t) = ip V t s := by
  rw [ip, ip, ← integral_conj]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [mul_comm])

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The scalar product of a function with itself is the integral of the square of its modulus. -/
theorem ip_self (μ : Measure X) (s : X → ℂ) : ip μ s s = ((∫ x, ‖s x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [ip, ← integral_complex_ofReal]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [Complex.mul_conj'])

omit [V.IsOpenPosMeasure] in
/-- The scalar product `ip` is linear over finite sums in its first argument. -/
private theorem ip_sum_left (hH : IsSectionSpace H) {ι : Type*} (u : Finset ι) (c : ι → ℂ)
    (f : ι → H) {t : X → ℂ} (ht : t ∈ H) :
    ip V ((∑ i ∈ u, c i • f i : H) : X → ℂ) t = ∑ i ∈ u, c i * ip V (f i) t := by
  simp only [ip, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ ↦ (hH.integrable_mul_conj V (f i).property ht).const_mul (c i)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [Finset.sum_mul, mul_assoc]

omit [V.IsOpenPosMeasure] in
/-- The coefficients of a section in an orthonormal basis are its scalar products with it. -/
private theorem ip_eq_repr (hH : IsSectionSpace H) {b : Basis (Fin (finrank ℂ H)) ℂ H}
    (hb : IsONB V H b) (s : H) (j : Fin (finrank ℂ H)) : ip V s (b j) = b.repr s j := by
  conv_lhs => rw [← b.sum_repr s]
  rw [ip_sum_left hH _ _ _ (b j).property]
  simp [hb _ j]

omit [V.IsOpenPosMeasure] in
/-- A section is the sum of its coefficients in an orthonormal basis times the basis
elements, at every point. -/
private theorem expansion (hH : IsSectionSpace H) {b : Basis (Fin (finrank ℂ H)) ℂ H}
    (hb : IsONB V H b) {s : X → ℂ} (hs : s ∈ H) (x : X) :
    s x = ∑ j, ip V s (b j) * (b j : X → ℂ) x := by
  have h := congrArg (fun f : H ↦ (f : X → ℂ) x) (b.sum_repr ⟨s, hs⟩)
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul,
    Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← ip_eq_repr hH hb ⟨s, hs⟩ j]

/-- A space of sections has an orthonormal basis. -/
theorem exists_isONB (hH : IsSectionSpace H) : ∃ b, IsONB V H b := by
  have := hH.finiteDimensional
  let core : InnerProductSpace.Core ℂ H :=
    { inner := fun s t ↦ ip V t s
      conj_inner_symm := fun s t ↦ conj_ip _ _
      re_inner_nonneg := fun s ↦ by
        change 0 ≤ (ip V (s : X → ℂ) s).re
        rw [ip_self, Complex.ofReal_re]
        exact integral_nonneg fun x ↦ sq_nonneg _
      add_left := fun s t u ↦ by
        change ip V u ((s : X → ℂ) + t) = ip V u s + ip V u t
        simp only [ip]
        rw [← integral_add (hH.integrable_mul_conj V u.property s.property)
          (hH.integrable_mul_conj V u.property t.property)]
        exact integral_congr_ae (.of_forall fun x ↦ by simp [mul_add])
      smul_left := fun s t c ↦ by
        change ip V t (c • (s : X → ℂ)) = conj c * ip V t s
        simp only [ip, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring)
      definite := fun s hs ↦ by
        change ip V (s : X → ℂ) s = 0 at hs
        rw [ip_self, Complex.ofReal_eq_zero] at hs
        have hc : Continuous fun x ↦ ‖(s : X → ℂ) x‖ ^ 2 := (hH.continuous_norm s.property).pow 2
        rw [integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _)
          (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
          hc.ae_eq_iff_eq V continuous_zero] at hs
        refine Subtype.ext (funext fun x ↦ ?_)
        simpa using congrFun hs x }
  let : NormedAddCommGroup H := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ H := InnerProductSpace.ofCore core.toCore
  refine ⟨(stdOrthonormalBasis ℂ H).toBasis, fun i j ↦ ?_⟩
  simp only [OrthonormalBasis.coe_toBasis]
  change inner ℂ (stdOrthonormalBasis ℂ H j) (stdOrthonormalBasis ℂ H i) = _
  rw [(stdOrthonormalBasis ℂ H).inner_eq_ite]
  simp only [eq_comm]

omit [V.IsOpenPosMeasure] in
/-- Two orthonormal bases give the same sum `∑ⱼ bⱼ(x) conj bⱼ(y)`. -/
private theorem sum_eq_sum (hH : IsSectionSpace H) {b b' : Basis (Fin (finrank ℂ H)) ℂ H}
    (hb : IsONB V H b) (hb' : IsONB V H b') (x y : X) :
    ∑ j, (b' j : X → ℂ) x * conj ((b' j : X → ℂ) y) =
      ∑ j, (b j : X → ℂ) x * conj ((b j : X → ℂ) y) := by
  let U : Matrix (Fin (finrank ℂ H)) (Fin (finrank ℂ H)) ℂ :=
    Matrix.of fun i j ↦ ip V (b' i) (b j)
  have hexp : ∀ i z, (b' i : X → ℂ) z = ∑ j, U i j * (b j : X → ℂ) z :=
    fun i z ↦ expansion hH hb (b' i).property z
  have hU : U * U.conjTranspose = 1 := by
    ext i k
    have hrepr : ∀ j, b.repr (b' i) j = U i j := fun j ↦ (ip_eq_repr hH hb (b' i) j).symm
    have h := ip_sum_left (V := V) hH Finset.univ (b.repr (b' i)) b (b' k).property
    rw [b.sum_repr, hb' i k] at h
    rw [Matrix.one_apply, h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrepr, Matrix.conjTranspose_apply, ← conj_ip (b' k : X → ℂ) (b j)]
    simp [U]
  have hU' : ∀ j l, ∑ i, conj (U i j) * U i l = if j = l then 1 else 0 := fun j l ↦ by
    have h2 : U.conjTranspose * U = 1 := mul_eq_one_comm.1 hU
    have := congrArg (fun M : Matrix _ _ ℂ ↦ M j l) h2
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  calc ∑ i, (b' i : X → ℂ) x * conj ((b' i : X → ℂ) y)
      = ∑ i, ∑ l, ∑ j, conj (U i j) * U i l *
          ((b l : X → ℂ) x * conj ((b j : X → ℂ) y)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hexp i x, hexp i y, map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul]
        ring
    _ = ∑ l, ∑ j, (∑ i, conj (U i j) * U i l) *
          ((b l : X → ℂ) x * conj ((b j : X → ℂ) y)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
    _ = ∑ j, (b j : X → ℂ) x * conj ((b j : X → ℂ) y) := by
        simp [hU']

omit [V.IsOpenPosMeasure] in
/-- The kernel does not depend on the orthonormal basis. -/
theorem kernel_eq_sum (hH : IsSectionSpace H) {b : Basis (Fin (finrank ℂ H)) ℂ H}
    (hb : IsONB V H b) (x y : X) :
    kernel V H x y = ∑ j, (b j : X → ℂ) x * conj ((b j : X → ℂ) y) := by
  have h : ∃ b, IsONB V H b := ⟨b, hb⟩
  rw [kernel, dite_eq_left h]
  exact sum_eq_sum hH hb h.choose_spec x y

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] [MetricSpace X] in
/-- Formula (5). -/
theorem conj_kernel (x y : X) : conj (kernel V H x y) = kernel V H y x := by
  unfold kernel
  split_ifs
  · simp [mul_comm]
  · simp

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] [MetricSpace X] in
/-- **Lemma 1.** The function `x ↦ Π(x, y)` is a section `Φ_y`. -/
theorem kernel_mem (y : X) : (fun x ↦ kernel V H x y) ∈ H := by
  by_cases h : ∃ b, IsONB V H b
  · have : (fun x ↦ kernel V H x y) =
        ∑ j, conj ((h.choose j : X → ℂ) y) • (h.choose j : X → ℂ) := by
      funext x
      simp [kernel, dite_eq_left h, mul_comm]
    rw [this]
    exact H.sum_mem fun j _ ↦ H.smul_mem _ (h.choose j).property
  · simp only [kernel, dite_eq_right h]
    exact H.zero_mem

/-- The reproducing formula. -/
theorem reproducing (hH : IsSectionSpace H) {s : X → ℂ} (hs : s ∈ H) (x : X) :
    ∫ y, s y * kernel V H x y ∂V = s x := by
  obtain ⟨b, hb⟩ := exists_isONB (V := V) hH
  have h : ∀ y, s y * kernel V H x y =
      ∑ j, (b j : X → ℂ) x * (s y * conj ((b j : X → ℂ) y)) := fun y ↦ by
    rw [kernel_eq_sum hH hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [h]
  rw [integral_finsetSum _ fun j _ ↦ (hH.integrable_mul_conj V hs (b j).property).const_mul _,
    expansion hH hb hs x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, mul_comm, ip]

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] [MetricSpace X] in
/-- Formula (6): the Bergman function is `∑ |sⱼ|²`, in particular it is real and nonnegative. -/
theorem kernel_self (x : X) :
    kernel V H x x = (‖kernel V H x x‖ : ℂ) := by
  obtain ⟨r, hr, h⟩ : ∃ r : ℝ, 0 ≤ r ∧ kernel V H x x = (r : ℂ) := by
    unfold kernel
    split_ifs with h
    · refine ⟨∑ j, ‖(h.choose j : X → ℂ) x‖ ^ 2, Finset.sum_nonneg fun j _ ↦ sq_nonneg _, ?_⟩
      simp [Complex.mul_conj']
    · exact ⟨0, le_rfl, by simp⟩
  rw [h, Complex.norm_of_nonneg hr]

/-- Formula (7). -/
theorem integral_norm_kernel_sq (hH : IsSectionSpace H) (x : X) :
    ∫ y, ‖kernel V H x y‖ ^ 2 ∂V = ‖kernel V H x x‖ := by
  have h := reproducing (V := V) hH (kernel_mem (V := V) (H := H) x) x
  have h' : ∀ y, kernel V H y x * kernel V H x y = ((‖kernel V H x y‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    rw [← conj_kernel x y, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  simp_rw [h'] at h
  rw [integral_complex_ofReal, kernel_self x] at h
  exact_mod_cast h

/-- The modulus of the Bergman kernel is continuous on `X × X`. -/
theorem continuous_norm_kernel (hH : IsSectionSpace H) :
    Continuous fun p : X × X ↦ ‖kernel V H p.1 p.2‖ := by
  obtain ⟨b, hb⟩ := exists_isONB (V := V) hH
  have h : (fun p : X × X ↦ ‖kernel V H p.1 p.2‖) = fun p ↦
      √(∑ i, ∑ j, ((b i : X → ℂ) p.1 * conj ((b j : X → ℂ) p.1)) *
        conj ((b i : X → ℂ) p.2 * conj ((b j : X → ℂ) p.2))).re := by
    funext p
    have : kernel V H p.1 p.2 * conj (kernel V H p.1 p.2) =
        ∑ i, ∑ j, ((b i : X → ℂ) p.1 * conj ((b j : X → ℂ) p.1)) *
          conj ((b i : X → ℂ) p.2 * conj ((b j : X → ℂ) p.2)) := by
      rw [kernel_eq_sum hH hb, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_mul, Complex.conj_conj]
      ring
    rw [← this, Complex.mul_conj, Complex.ofReal_re, ← Complex.norm_def]
  rw [h]
  refine (Complex.continuous_re.comp ?_).sqrt
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  have hc := hH.continuous_mul_conj _ (b i).property _ (b j).property
  exact (hc.comp continuous_fst).mul (Complex.continuous_conj.comp (hc.comp continuous_snd))

omit [V.IsOpenPosMeasure] in
/-- The Bergman function is the sum of the squared moduli of the elements of an orthonormal
basis. -/
private theorem norm_kernel_self_eq_sum (hH : IsSectionSpace H)
    {b : Basis (Fin (finrank ℂ H)) ℂ H} (hb : IsONB V H b) (x : X) :
    ‖kernel V H x x‖ = ∑ j, ‖(b j : X → ℂ) x‖ ^ 2 := by
  have h : kernel V H x x = ((∑ j, ‖(b j : X → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    simp [kernel_eq_sum hH hb, Complex.mul_conj']
  rw [h, Complex.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]

/-- The dimension is the integral of the Bergman function. -/
theorem integral_norm_kernel_self (hH : IsSectionSpace H) :
    ∫ x, ‖kernel V H x x‖ ∂V = finrank ℂ H := by
  obtain ⟨b, hb⟩ := exists_isONB (V := V) hH
  have h1 : ∀ j, ∫ x, ‖(b j : X → ℂ) x‖ ^ 2 ∂V = 1 := fun j ↦ by
    have h := hb j j
    rw [ip_self, ite_eq_left rfl] at h
    exact_mod_cast h
  simp_rw [norm_kernel_self_eq_sum hH hb]
  rw [integral_finsetSum]
  · simp [h1]
  · exact fun j _ ↦ hH.integrable_norm_sq V (b j).property

/-- `|s(x)|² ≤ Π(x, x) ‖s‖²`. -/
theorem norm_sq_le_kernel (hH : IsSectionSpace H) {s : X → ℂ} (hs : s ∈ H) (x : X) :
    ‖s x‖ ^ 2 ≤ ‖kernel V H x x‖ * ∫ y, ‖s y‖ ^ 2 ∂V := by
  obtain ⟨b, hb⟩ := exists_isONB (V := V) hH
  have hnorm : ∫ y, ‖s y‖ ^ 2 ∂V = ∑ j, ‖ip V s (b j)‖ ^ 2 := by
    have h := ip_sum_left (V := V) hH Finset.univ (b.repr ⟨s, hs⟩) b hs
    rw [b.sum_repr, ip_self] at h
    have h' : ∀ j, b.repr ⟨s, hs⟩ j * ip V (b j) s = ((‖ip V s (b j)‖ ^ 2 : ℝ) : ℂ) := by
      intro j
      rw [← ip_eq_repr hH hb ⟨s, hs⟩ j, ← conj_ip s, Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [h'] at h
    exact_mod_cast h
  rw [norm_kernel_self_eq_sum hH hb, hnorm, mul_comm]
  have h1 : ‖s x‖ ≤ ∑ j, ‖ip V s (b j)‖ * ‖(b j : X → ℂ) x‖ := by
    conv_lhs => rw [expansion hH hb hs x]
    exact (norm_sum_le _ _).trans_eq (by simp)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

omit [V.IsOpenPosMeasure] in
/-- **Lemma 2** (Plancherel–Pólya). -/
theorem SectionSystem.IsRegular.sum_le {S : SectionSystem X} {n : ℕ} (hS : S.IsRegular V n) {p : ℝ}
    (hp : 1 ≤ p) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ Λ : Finset X,
      IsSeparatedAt δ k Λ → ∀ s ∈ S.H k,
        ∑ x ∈ Λ, ‖s x‖ ^ p ≤ C * (k : ℝ) ^ n / δ ^ (2 * n) * ∫ x, ‖s x‖ ^ p ∂V := by
  obtain ⟨C, hC, h⟩ := hS.submean p hp
  refine ⟨C * 4 ^ n, by positivity, fun k hk δ hδ hδ1 Λ hΛ s hs ↦ ?_⟩
  have hint : Integrable (fun x ↦ ‖s x‖ ^ p) V :=
    (((S.isSectionSpace k).continuous_norm hs).rpow_const
      fun _ ↦ Or.inr (by linarith)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdisj : (Λ : Set X).PairwiseDisjoint fun x ↦ ball x (δ / 2 / √k) := by
    intro x hx y hy hxy
    refine ball_disjoint_ball ?_
    have := hΛ x hx y hy hxy
    have e : δ / 2 / √k + δ / 2 / √k = δ / √k := by ring
    linarith
  have hsum : ∑ x ∈ Λ, ∫ y in ball x (δ / 2 / √k), ‖s y‖ ^ p ∂V ≤ ∫ y, ‖s y‖ ^ p ∂V := by
    rw [← integral_biUnion_finset Λ (fun _ _ ↦ measurableSet_ball) hdisj
      fun _ _ ↦ hint.integrableOn]
    exact setIntegral_le_integral hint
      (.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hconst : C * (√k / (δ / 2)) ^ (2 * n) = C * 4 ^ n * (k : ℝ) ^ n / δ ^ (2 * n) := by
    rw [div_pow, div_pow, pow_mul (√(k : ℝ)), Real.sq_sqrt (Nat.cast_nonneg k),
      pow_mul (2 : ℝ)]
    norm_num
    field_simp
  calc ∑ x ∈ Λ, ‖s x‖ ^ p
      ≤ ∑ x ∈ Λ, C * (√k / (δ / 2)) ^ (2 * n) * ∫ y in ball x (δ / 2 / √k), ‖s y‖ ^ p ∂V :=
        Finset.sum_le_sum fun x _ ↦ h k hk s hs x (δ / 2) (by positivity) (by linarith)
    _ ≤ C * 4 ^ n * (k : ℝ) ^ n / δ ^ (2 * n) * ∫ y, ‖s y‖ ^ p ∂V := by
        rw [← Finset.mul_sum, hconst]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)

end FM
