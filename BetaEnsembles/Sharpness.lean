/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.Transport
public import FeketeManifolds.Geometry.Volume

/-!
# The rate of convergence cannot be improved (Remark of p. 383)

For a measure with a positive continuous density and any set `E` with at most `D kⁿ` points the
distance from the empirical measure of `E` is at least `c / √k`. The proof is the one of the paper:
there are `2 #E` disjoint balls of radius `ε / √k` by a covering argument, half of them without
points of `E`, and the function `d(x, E)` is large on the concentric balls of half the radius.

## Implementation notes

For a set with fewer than `kⁿ` points the disjoint balls are taken for `max #E kⁿ` points.

NOTEBOOK: there is a shorter proof, that of `FM.le_wasserstein`: the set `{d(x, E) < c / √k}` has
measure at most `1 / 2`, with no covering argument.
-/

public section

open MeasureTheory Metric Set Bundle Filter
open scoped ContDiff ENNReal Manifold Topology

namespace BetaEnsembles

open FM (Cn IsVolume pointMeasure wasserstein)

section Abstract

open FM (VolumeBounds)

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V]

omit [MeasurableSpace X] [BorelSpace X] in
/-- A compact metric space has a finite maximal `δ`-separated set: its points are at distance at
least `δ` of each other and every point is at distance less than `δ` of one of them. -/
private lemma exists_maximal_separated {δ : ℝ} (hδ : 0 < δ) : ∃ F : Finset X,
    (F : Set X).Pairwise (fun a b ↦ δ ≤ dist a b) ∧ ∀ x, ∃ y ∈ F, dist x y < δ := by
  classical
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) (half_pos hδ)
  have hch : ∀ x : X, ∃ c ∈ t, dist x c < δ / 2 := fun x ↦ by
    simpa using hcov (mem_univ x)
  choose φ hφt hφ using hch
  have hbound : ∀ F : Finset X, (F : Set X).Pairwise (fun a b ↦ δ ≤ dist a b) →
      F.card ≤ ht.toFinset.card := by
    intro F hF
    refine Finset.card_le_card_of_injOn φ (fun x _ ↦ by simpa using hφt x) fun a ha b hb hab ↦ ?_
    by_contra hne
    have h1 := hF ha hb hne
    have h2 := dist_triangle_right a b (φ a)
    have h3 := hφ b
    rw [← hab] at h3
    linarith [hφ a]
  set P : ℕ → Prop := fun m ↦ ∃ F : Finset X,
    F.card = m ∧ (F : Set X).Pairwise (fun a b ↦ δ ≤ dist a b)
  obtain ⟨F, hFc, hF⟩ : P (Nat.findGreatest P ht.toFinset.card) :=
    Nat.findGreatest_spec (Nat.zero_le _) ⟨∅, rfl, by simp⟩
  refine ⟨F, hF, fun x ↦ ?_⟩
  by_contra! h
  have hx : x ∉ F := fun hx ↦ (h x hx).not_gt (by simpa using hδ)
  have hF' : ((insert x F : Finset X) : Set X).Pairwise (fun a b ↦ δ ≤ dist a b) := by
    rw [Finset.coe_insert]
    exact hF.insert fun y hy _ ↦ ⟨h y hy, by rw [dist_comm]; exact h y hy⟩
  have h1 : (insert x F).card ≤ Nat.findGreatest P ht.toFinset.card :=
    Nat.le_findGreatest (hbound _ hF') ⟨_, rfl, hF'⟩
  rw [Finset.card_insert_of_notMem hx, hFc] at h1
  omega

omit [BorelSpace X] [IsFiniteMeasure V] in
/-- The covering argument: for a small `ε` there are at least `2 M` disjoint balls of radius
`ε / √k`, if `M ≤ D kⁿ`. -/
theorem exists_disjoint_balls {n : ℕ} (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n))
    (hV0 : 0 < V.real univ) (D : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 ≤ k → ∀ M : ℕ, (M : ℝ) ≤ D * (k : ℝ) ^ n → ∃ F : Finset X,
      2 * M ≤ F.card ∧ (F : Set X).PairwiseDisjoint fun y ↦ ball y (ε / √k) := by
  obtain ⟨C, hC, hball⟩ := hV.ball_le
  set D' := max D 1
  have : 0 < D' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set t := min 1 (V.real univ / (2 * D' * C))
  have ht : 0 < t := lt_min one_pos (div_pos hV0 (by positivity))
  refine ⟨t / 2, half_pos ht, fun k hk M hM ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsq : (0 : ℝ) < √k := Real.sqrt_pos.2 hk0
  obtain ⟨F, hsep, hcov⟩ := exists_maximal_separated (X := X) (δ := t / √k) (div_pos ht hsq)
  refine ⟨F, ?_, fun a ha b hb hab ↦ ball_disjoint_ball ?_⟩
  swap
  · have h := hsep ha hb hab
    have h2 : t / 2 / √k + t / 2 / √k = t / √k := by ring
    rwa [h2]
  have htn : t ^ (2 * n) ≤ t := pow_le_of_le_one ht.le (min_le_left _ _) (by omega)
  have hpow : (t / √k) ^ (2 * n) = t ^ (2 * n) / (k : ℝ) ^ n := by
    rw [div_pow, pow_mul √(k : ℝ), Real.sq_sqrt hk0.le]
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  have hcover : V.real univ ≤ F.card * (C * (t ^ (2 * n) / (k : ℝ) ^ n)) := by
    have hU : (univ : Set X) = ⋃ y ∈ F, ball y (t / √k) := by
      refine (eq_univ_of_forall fun x ↦ ?_).symm
      obtain ⟨y, hy, hxy⟩ := hcov x
      exact mem_biUnion hy hxy
    calc V.real univ ≤ ∑ y ∈ F, V.real (ball y (t / √k)) :=
          hU ▸ measureReal_biUnion_finset_le F _
      _ ≤ ∑ _y ∈ F, C * (t ^ (2 * n) / (k : ℝ) ^ n) :=
          Finset.sum_le_sum fun y _ ↦ hpow ▸ hball y _ (div_pos ht hsq).le
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsmall : t * (2 * D' * C) ≤ V.real univ :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h1 : V.real univ * (k : ℝ) ^ n ≤ F.card * C * t := by
    have h2 := mul_le_mul_of_nonneg_right hcover hkn.le
    have h3 : (F.card : ℝ) * (C * (t ^ (2 * n) / (k : ℝ) ^ n)) * (k : ℝ) ^ n =
        F.card * C * t ^ (2 * n) := by field_simp
    exact h2.trans (h3.le.trans (mul_le_mul_of_nonneg_left htn (by positivity)))
  have h4 : (2 * D' * (k : ℝ) ^ n) * (C * t) ≤ F.card * (C * t) := by
    have := mul_le_mul_of_nonneg_right hsmall hkn.le
    linear_combination this + h1
  have h5 : 2 * D' * (k : ℝ) ^ n ≤ F.card := le_of_mul_le_mul_right h4 (mul_pos hC ht)
  have h6 : (M : ℝ) ≤ D' * (k : ℝ) ^ n :=
    hM.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hkn.le)
  exact_mod_cast (show (2 * M : ℝ) ≤ F.card by linarith)

omit [BorelSpace X] in
/-- A compact space with positive volume and the volume estimate of the small balls has positive
diameter. -/
private lemma diam_univ_pos {n : ℕ} (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n))
    (hV0 : 0 < V.real univ) : 0 < diam (univ : Set X) := by
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [univ_eq_empty_iff.2 h] at hV0
    simp at hV0
  refine diam_nonneg.lt_of_ne fun h ↦ ?_
  obtain ⟨C, -, hball⟩ := hV.ball_le
  obtain ⟨x⟩ := hne
  have hle : ∀ r : ℝ, 0 < r → V.real univ ≤ C * r ^ (2 * n) := fun r hr ↦ by
    refine (measureReal_mono fun y _ ↦ ?_).trans (hball x r hr.le)
    have := dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ y) (mem_univ x)
    exact mem_ball.2 (this.trans_lt (h ▸ hr))
  have hlim : Tendsto (fun r : ℝ ↦ C * r ^ (2 * n)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : C * (0 : ℝ) ^ (2 * n) = 0 := by rw [zero_pow (by omega), mul_zero]
    have hc : Continuous fun r : ℝ ↦ C * r ^ (2 * n) := by fun_prop
    exact (hc.tendsto' 0 0 h0).mono_left nhdsWithin_le_nhds
  exact hV0.not_ge (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hle))

/-- The function `d(x, E)` has a large integral if there are `2 M` disjoint balls of radius
`ε / √k` and `E` has at most `M` points, where `kⁿ ≤ M`. -/
private lemma le_integral_mul_infDist {n : ℕ} {g : X → ℝ} (hg : Continuous g) {g₀ : ℝ}
    (hg₀ : 0 < g₀) (hmin : ∀ x, g₀ ≤ g x) {c : ℝ} (hc : 0 ≤ c)
    (hball : ∀ (x : X) (r : ℝ), 0 ≤ r → r ≤ diam (univ : Set X) →
      c * r ^ (2 * n) ≤ V.real (ball x r))
    {ε : ℝ} (hε : 0 < ε) (hεd : ε ≤ diam (univ : Set X)) {k : ℕ} (hk : 1 ≤ k) {E F : Finset X}
    (hE : E.Nonempty) {M : ℕ} (hEM : E.card ≤ M) (hkM : k ^ n ≤ M) (hFM : 2 * M ≤ F.card)
    (hdisj : (F : Set X).PairwiseDisjoint fun y ↦ ball y (ε / √k)) :
    g₀ * c * (ε / 2) ^ (2 * n + 1) / √k ≤ ∫ x, g x * infDist x (E : Set X) ∂V := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsq : (0 : ℝ) < √k := Real.sqrt_pos.2 hk0
  have hsq1 : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hk)
  set r := ε / 2 / √k with hr
  have hr0 : 0 < r := div_pos (half_pos hε) hsq
  have h2r : ε / √k = 2 * r := by rw [hr]; ring
  classical
  set F' := F.filter fun y ↦ Disjoint (E : Set X) (ball y (ε / √k)) with hF'
  have hF'card : M ≤ F'.card := by
    have hbad : (F.filter fun y ↦ ¬ Disjoint (E : Set X) (ball y (ε / √k))).card ≤ E.card := by
      have hex : ∀ y ∈ F.filter fun y ↦ ¬ Disjoint (E : Set X) (ball y (ε / √k)),
          ∃ e ∈ E, e ∈ ball y (ε / √k) := fun y hy ↦ by
        simpa [not_disjoint_iff] using (Finset.mem_filter.1 hy).2
      choose! e heE heb using hex
      refine Finset.card_le_card_of_injOn e heE fun a ha b hb hab ↦ ?_
      by_contra hne'
      exact disjoint_left.1 (hdisj (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1 hne')
        (heb a ha) (hab ▸ heb b hb)
    have := F.card_filter_add_card_filter_not fun y ↦ Disjoint (E : Set X) (ball y (ε / √k))
    rw [← hF'] at *
    omega
  set f : X → ℝ := fun x ↦ infDist x (E : Set X)
  have hfl : LipschitzWith 1 f := lipschitz_infDist_pt _
  have hf0 : ∀ x, 0 ≤ f x := fun _ ↦ infDist_nonneg
  have hfg : Integrable (fun x ↦ g x * f x) V :=
    (hg.mul hfl.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hballs : ∀ y ∈ F', g₀ * r * (c * r ^ (2 * n)) ≤ ∫ x in ball y r, g x * f x ∂V := by
    intro y hy
    have hfar : ∀ x ∈ ball y r, r ≤ f x := fun x hx ↦ by
      refine (le_infDist (Finset.coe_nonempty.2 hE)).2 fun e he ↦ ?_
      have he' : e ∉ ball y (ε / √k) := disjoint_left.1 (Finset.mem_filter.1 hy).2 he
      rw [mem_ball, not_lt, h2r] at he'
      have := dist_triangle e x y
      rw [dist_comm e x] at this
      linarith [mem_ball.1 hx]
    have hrd : r ≤ diam (univ : Set X) :=
      ((div_le_self (half_pos hε).le hsq1).trans (half_le_self hε.le)).trans hεd
    calc g₀ * r * (c * r ^ (2 * n)) ≤ g₀ * r * V.real (ball y r) :=
          mul_le_mul_of_nonneg_left (hball y r hr0.le hrd) (mul_pos hg₀ hr0).le
      _ = ∫ _x in ball y r, g₀ * r ∂V := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := setIntegral_mono_on (integrable_const _).integrableOn hfg.integrableOn
          measurableSet_ball fun x hx ↦
            mul_le_mul (hmin x) (hfar x hx) hr0.le (hg₀.trans_le (hmin x)).le
  have hdisjr : (F' : Set X).PairwiseDisjoint fun y ↦ ball y r :=
    (hdisj.subset (Finset.coe_subset.2 (Finset.filter_subset _ _))).mono fun y ↦
      ball_subset_ball (by rw [h2r]; linarith)
  change g₀ * c * (ε / 2) ^ (2 * n + 1) / √k ≤ ∫ x, g x * f x ∂V
  have h1 : ∑ y ∈ F', ∫ x in ball y r, g x * f x ∂V ≤ ∫ x, g x * f x ∂V := by
    rw [← integral_biUnion_finset F' (fun _ _ ↦ measurableSet_ball) hdisjr
      fun _ _ ↦ hfg.integrableOn]
    exact setIntegral_le_integral hfg
      (ae_of_all _ fun x ↦ mul_nonneg (hg₀.trans_le (hmin x)).le (hf0 x))
  refine le_trans ?_ h1
  refine le_trans ?_ (Finset.card_nsmul_le_sum F' _ _ hballs)
  have hMk : (k : ℝ) ^ n ≤ F'.card := by
    exact_mod_cast hkM.trans hF'card
  have hrn : r ^ (2 * n) = (ε / 2) ^ (2 * n) / (k : ℝ) ^ n := by
    rw [hr, div_pow _ √(k : ℝ), pow_mul √(k : ℝ), Real.sq_sqrt hk0.le]
  rw [nsmul_eq_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hMk
    (mul_nonneg (mul_pos hg₀ hr0).le (mul_nonneg hc (pow_nonneg hr0.le _))))
  rw [hrn, hr, pow_succ]
  field_simp

/-- The lower bound for a measure with a positive continuous density on a space with the volume
estimates of a manifold of real dimension `2 n`. -/
theorem le_wasserstein_pointMeasure {n : ℕ} (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) {g : X → ℝ}
    (hg : Continuous g) (hg0 : ∀ x, 0 < g x) (hg1 : ∫ x, g x ∂V = 1) (D : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ E : Finset X, E.Nonempty →
      (E.card : ℝ) ≤ D * (k : ℝ) ^ n → ENNReal.ofReal (c / √k) ≤
        wasserstein (pointMeasure E) (V.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
  have hgi : Integrable g V := hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [integral_of_isEmpty] at hg1
    exact zero_ne_one hg1
  have hV0 : 0 < V.real univ := by
    refine measureReal_nonneg.lt_of_ne fun h ↦ ?_
    have : V = 0 := Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff).1 h.symm)
    simp [this] at hg1
  have hdiam : 0 < diam (univ : Set X) := diam_univ_pos hn hV hV0
  obtain ⟨ε₀, hε₀, hF⟩ := exists_disjoint_balls hn hV hV0 (max D 1)
  obtain ⟨c, hc, hball⟩ := hV.le_ball
  obtain ⟨x₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hg.continuousOn
  set g₀ := g x₀
  set ε := min ε₀ (diam (univ : Set X))
  have hε : 0 < ε := lt_min hε₀ hdiam
  have hg₀ : 0 < g₀ := hg0 x₀
  refine ⟨g₀ * c * (ε / 2) ^ (2 * n + 1), mul_pos (mul_pos hg₀ hc) (pow_pos (half_pos hε) _),
    fun k hk E hE hcard ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsq : (0 : ℝ) < √k := Real.sqrt_pos.2 hk0
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  set M := max E.card (k ^ n)
  have hM : (M : ℝ) ≤ max D 1 * (k : ℝ) ^ n := by
    rw [Nat.cast_max, Nat.cast_pow]
    exact max_le (hcard.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hkn.le))
      (le_mul_of_one_le_left hkn.le (le_max_right _ _))
  obtain ⟨F, hFM, hdisj⟩ := hF k hk M hM
  have hlow : g₀ * c * (ε / 2) ^ (2 * n + 1) / √k ≤ ∫ x, g x * infDist x (E : Set X) ∂V :=
    le_integral_mul_infDist hg hg₀ (fun x ↦ hmin (mem_univ x)) hc.le hball hε (min_le_right _ _)
      hk hE (le_max_left _ _) (le_max_right _ _) hFM
      (hdisj.mono fun y ↦ ball_subset_ball
        (div_le_div_of_nonneg_right (min_le_left _ _) hsq.le))
  set f : X → ℝ := fun x ↦ infDist x (E : Set X)
  have hfl : LipschitzWith 1 f := lipschitz_infDist_pt _
  have : IsProbabilityMeasure (pointMeasure E) := by
    constructor
    have h0 : (E.card : ℝ≥0∞) ≠ 0 := by simpa using hE.ne_empty
    simp only [pointMeasure, _root_.smul_apply, _root_.sum_apply,
      measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _)
  have : IsProbabilityMeasure (V.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
    constructor
    rw [withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun x ↦ (hg0 x).le), hg1,
      ENNReal.ofReal_one]
  have hzero : ∫ x, f x ∂(pointMeasure E) = 0 := by
    have hint : ∀ a ∈ E, Integrable f (Measure.dirac a) := fun a _ ↦
      hfl.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [pointMeasure, integral_smul_measure, integral_finsetSum_measure hint,
      Finset.sum_eq_zero, smul_zero]
    intro a ha
    rw [integral_dirac]
    exact infDist_zero_of_mem (Finset.mem_coe.2 ha)
  have hν : ∫ x, f x ∂(V.withDensity fun x ↦ ENNReal.ofReal (g x)) = ∫ x, g x * f x ∂V := by
    rw [integral_withDensity_eq_integral_toReal_smul hg.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hg0 _).le, smul_eq_mul]
  rw [wasserstein_eq_iSup]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_iSup₂ (f := fun (f : X → ℝ)
    (_ : LipschitzWith 1 f) ↦ ENNReal.ofReal |∫ x, f x ∂(pointMeasure E) -
      ∫ x, f x ∂(V.withDensity fun x ↦ ENNReal.ofReal (g x))|) f hfl)
  rw [hzero, hν, zero_sub, abs_neg]
  exact hlow.trans (le_abs_self _)

end Abstract

namespace Main

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X]
  [ChartedSpace (Cn n) X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

/-- **Remark** (p. 383): for a nowhere vanishing continuous probability density `g` on the manifold,
and sets `E` with at most `D kⁿ` points, `W(μ, g dV) ≥ c / √k`. -/
theorem remark_sharpness (hn : 1 ≤ n) (hV : IsVolume n V) {g : X → ℝ} (hg : Continuous g)
    (hg0 : ∀ x, 0 < g x) (hg1 : ∫ x, g x ∂V = 1) (D : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ E : Finset X, E.Nonempty →
      (E.card : ℝ) ≤ D * (k : ℝ) ^ n → ENNReal.ofReal (c / √k) ≤
        wasserstein (pointMeasure E) (V.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
  have := hV.isFiniteMeasure
  exact le_wasserstein_pointMeasure hn (hV.volumeBounds hn) hg hg0 hg1 D

end Main

end BetaEnsembles
