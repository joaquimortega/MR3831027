/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Defs
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables

/-!
# A finite atlas with uniform estimates

`X` is covered by finitely many coordinate balls. On larger concentric balls the distance is
comparable to the Euclidean one, and the volume has a density bounded above and below. All
constants in the geometric part depend only on such an atlas.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A finite atlas of `X` by coordinate balls. In the chart `j` the ball of centre `c j` and radius
`ρ` covers the part of `X` that belongs to `j`; everything is defined up to the radius `4ρ`. -/
structure GoodAtlas (n : ℕ) (X : Type*) [MetricSpace X] [MeasurableSpace X]
    [ChartedSpace (Cn n) X] (V : Measure X) where
  /-- The number of charts. -/
  N : ℕ
  /-- The charts. -/
  e : Fin N → OpenPartialHomeomorph X (Cn n)
  /-- The centres. -/
  c : Fin N → Cn n
  /-- The radius. -/
  ρ : ℝ
  /-- The density of the volume. -/
  w : Fin N → Cn n → ℝ
  /-- The constant. -/
  A : ℝ
  ρ_pos : 0 < ρ
  one_le_A : 1 ≤ A
  mem_atlas : ∀ j, e j ∈ atlas (Cn n) X
  closedBall_subset : ∀ j, closedBall (c j) (4 * ρ) ⊆ (e j).target
  cover : ∀ x, ∃ j, x ∈ (e j).source ∧ e j x ∈ ball (c j) ρ
  dist_le : ∀ j, ∀ z ∈ closedBall (c j) (4 * ρ), ∀ z' ∈ closedBall (c j) (4 * ρ),
    dist ((e j).symm z) ((e j).symm z') ≤ A * dist z z'
  le_dist : ∀ j, ∀ z ∈ closedBall (c j) (4 * ρ), ∀ z' ∈ closedBall (c j) (4 * ρ),
    dist z z' ≤ A * dist ((e j).symm z) ((e j).symm z')
  surj : ∀ j, ∀ z ∈ closedBall (c j) (3 * ρ), ∀ y, dist ((e j).symm z) y < ρ / A →
    ∃ z' ∈ ball (c j) (4 * ρ), (e j).symm z' = y
  contDiffOn_w : ∀ j, ContDiffOn ℝ ∞ (w j) (e j).target
  w_mem : ∀ j, ∀ z ∈ closedBall (c j) (4 * ρ), A⁻¹ ≤ w j z ∧ w j z ≤ A
  volume_eq : ∀ j, ∀ s ⊆ (e j).source, MeasurableSet s →
    V s = ∫⁻ z in e j '' s, ENNReal.ofReal (w j z)

section

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsRiemannianManifold 𝓘(ℝ, Cn n) X]
  [MeasurableSpace X] [BorelSpace X] in
/-- The density `√(det g)` of the volume in a chart is smooth and positive. -/
private theorem contDiffOn_sqrt_det_gram (a : X) :
    ContDiffOn ℝ ∞ (fun z ↦ √(gram n a z).det) (chartAt (Cn n) a).target ∧
      ∀ z ∈ (chartAt (Cn n) a).target, 0 < √(gram n a z).det := by
  have hon : Orthonormal ℝ (realVec n) := by
    have hre : ∀ v w : Cn n, inner ℝ v w = (inner ℂ v w).re := fun v w ↦ by
      simp only [PiLp.inner_apply, Complex.re_sum]
      rfl
    have key : ∀ j k : Fin n ⊕ Fin n, inner ℝ (realVec n j) (realVec n k) =
        if j = k then (1 : ℝ) else 0 := by
      intro j k
      rw [hre]
      rcases j with j | j <;> rcases k with k | k <;>
        simp only [realVec, Sum.elim_inl, Sum.elim_inr, inner_smul_left, inner_smul_right,
          EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul, Complex.conj_I,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false] <;>
        split_ifs <;> simp
    exact orthonormal_iff_ite.2 key
  have hcard : Fintype.card (Fin n ⊕ Fin n) = finrank ℝ (Cn n) := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin, Fintype.card_sum, Fintype.card_fin]
    omega
  let b : Basis (Fin n ⊕ Fin n) ℝ (Cn n) := Basis.mk hon.linearIndependent
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have hb : ⇑b = realVec n := Basis.coe_mk _ _
  let e := chartAt (Cn n) a
  have hdiff : e.MDifferentiable 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) :=
    mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, Cn n)) (chart_mem_atlas (Cn n) a)
  have hinj : ∀ z ∈ e.target, Function.Injective (mfderiv 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) e.symm z) :=
    fun z hz ↦ hdiff.symm.mfderiv_injective hz
  have hgram : ∀ z, gram n a z = Matrix.gram ℝ
      (fun j ↦ mfderiv 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) e.symm z (b j)) := by
    intro z
    ext j k
    rw [hb]
    rfl
  have heq : (fun z ↦ √(gram n a z).det) = riemannianJacobian (I := 𝓘(ℝ, Cn n)) b e.symm := by
    funext z
    rw [riemannianJacobian_eq_sqrt_det_gram, hgram]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [heq]
    exact contDiffOn_riemannianJacobian (m := ∞) (n := ∞) b contMDiffOn_chart_symm
      le_rfl e.open_target hinj
  · rw [hgram]
    exact Real.sqrt_pos.2 (det_gram_mfderiv_pos b (hinj z hz))

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [MeasurableSpace X] [BorelSpace X] in
/-- A chart is bi-Lipschitz on a compact subset of its target. -/
private theorem exists_lipschitz_chart (a : X) {K : Set (Cn n)} (hK : IsCompact K)
    (hKt : K ⊆ (chartAt (Cn n) a).target) :
    ∃ C : ℝ, ∀ z ∈ K, ∀ z' ∈ K,
      dist ((chartAt (Cn n) a).symm z) ((chartAt (Cn n) a).symm z') ≤ C * dist z z' ∧
      dist z z' ≤ C * dist ((chartAt (Cn n) a).symm z) ((chartAt (Cn n) a).symm z') := by
  have : IsManifold 𝓘(ℝ, Cn n) 1 X := IsManifold.of_le (n := ∞) (by simp)
  let e := chartAt (Cn n) a
  have : IsContinuousRiemannianBundle (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x) := by
    obtain ⟨g, hg, h⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB := 𝓘(ℝ, Cn n))
      (n := ∞) (F := Cn n) (E := fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)
    exact ⟨⟨g, hg.continuous, h⟩⟩
  have h1 : LocallyLipschitzOn e.target e.symm := by
    intro z hz
    -- compare with the chart at the image point
    set x := e.symm z
    let f := chartAt (Cn n) x
    obtain ⟨U, hU, hxU, h⟩ :=
      TauCeti.Manifold.exists_open_edist_le_mul_edist_extChartAt_tangentSpace
        (I := 𝓘(ℝ, Cn n)) x one_lt_two
    let T := (trivializationAt (Cn n) (fun w : X ↦ TangentSpace 𝓘(ℝ, Cn n) w) x).symmL ℝ x
    have htr : ContDiffAt ℝ 1 (f ∘ e.symm) z := by
      have h1 : ContMDiffAt 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) 1 e.symm z :=
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Cn n)) (n := ∞) (x := a)).contMDiffAt
          (e.open_target.mem_nhds hz)).of_le (by simp)
      have h2 : ContMDiffAt 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) 1 f (e.symm z) :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, Cn n)) (n := ∞) (x := x)).contMDiffAt
          (f.open_source.mem_nhds (mem_chart_source _ x))).of_le (by simp)
      exact (h2.comp z h1).contDiffAt
    obtain ⟨K, t, ht, hK⟩ := htr.exists_lipschitzOnWith
    have hUz : e.symm ⁻¹' U ∈ 𝓝 z := (e.continuousAt_symm hz).preimage_mem_nhds
      (hU.mem_nhds hxU)
    refine ⟨2 * (‖T‖₊ * K), t ∩ e.symm ⁻¹' U, mem_nhdsWithin_of_mem_nhds (inter_mem ht hUz),
      fun y hy y' hy' ↦ ?_⟩
    calc edist (e.symm y) (e.symm y')
        ≤ 2 * edist (T (f (e.symm y))) (T (f (e.symm y'))) := h _ hy.2 _ hy'.2
      _ ≤ 2 * (‖T‖₊ * edist (f (e.symm y)) (f (e.symm y'))) := by
          gcongr
          exact T.lipschitzWith _ _
      _ ≤ 2 * (‖T‖₊ * (K * edist y y')) := by
          gcongr
          exact hK hy.1 hy'.1
      _ = (2 * (‖T‖₊ * K) : NNReal) * edist y y' := by push_cast; ring
  have h2 : LocallyLipschitzOn e.source e := by
    have h := TauCeti.Manifold.locallyLipschitzOn_extChartAt (I := 𝓘(ℝ, Cn n)) a
    rw [extChartAt_source] at h
    simpa [e] using h
  obtain ⟨C1, hC1⟩ := (h1.mono hKt).exists_lipschitzOnWith_of_compact hK
  have hK' : IsCompact (e.symm '' K) := hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)
  have hKs : e.symm '' K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hKt hz)
  obtain ⟨C2, hC2⟩ := (h2.mono hKs).exists_lipschitzOnWith_of_compact hK'
  refine ⟨max C1 C2, fun z hz z' hz' ↦ ⟨?_, ?_⟩⟩
  · exact (hC1.dist_le_mul z hz z' hz').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · have h := hC2.dist_le_mul _ (mem_image_of_mem _ hz) _ (mem_image_of_mem _ hz')
    rw [e.right_inv (hKt hz), e.right_inv (hKt hz')] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [MeasurableSpace X] [BorelSpace X] in
/-- The constant of a good atlas for one coordinate ball. -/
private theorem exists_const (a : X) (c : Cn n) {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : closedBall c (4 * ρ) ⊆ (chartAt (Cn n) a).target) :
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → 1 ≤ A →
      (∀ z ∈ closedBall c (4 * ρ), ∀ z' ∈ closedBall c (4 * ρ),
        dist ((chartAt (Cn n) a).symm z) ((chartAt (Cn n) a).symm z') ≤ A * dist z z' ∧
        dist z z' ≤ A * dist ((chartAt (Cn n) a).symm z) ((chartAt (Cn n) a).symm z')) ∧
      (∀ z ∈ closedBall c (3 * ρ), ∀ y, dist ((chartAt (Cn n) a).symm z) y < ρ / A →
        ∃ z' ∈ ball c (4 * ρ), (chartAt (Cn n) a).symm z' = y) ∧
      ∀ z ∈ closedBall c (4 * ρ), A⁻¹ ≤ √(gram n a z).det ∧ √(gram n a z).det ≤ A := by
  let e := chartAt (Cn n) a
  obtain ⟨C, hC⟩ := exists_lipschitz_chart a (isCompact_closedBall c (4 * ρ)) hsub
  have h34 : closedBall c (3 * ρ) ⊆ ball c (4 * ρ) := closedBall_subset_ball (by linarith)
  have h3t : closedBall c (3 * ρ) ⊆ e.target :=
    h34.trans (ball_subset_closedBall.trans hsub)
  have hopen : IsOpen (e.symm '' ball c (4 * ρ)) :=
    e.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hsub)
  obtain ⟨δ, hδ, hthick⟩ := ((isCompact_closedBall c (3 * ρ)).image_of_continuousOn
    (e.continuousOn_symm.mono h3t)).exists_thickening_subset_open hopen (image_mono h34)
  have hw := contDiffOn_sqrt_det_gram (n := n) a
  have hwc : ContinuousOn (fun z ↦ √(gram n a z).det) (closedBall c (4 * ρ)) :=
    hw.1.continuousOn.mono hsub
  obtain ⟨M, hM⟩ := (isCompact_closedBall c (4 * ρ)).exists_bound_of_continuousOn hwc
  obtain ⟨M', hM'⟩ := (isCompact_closedBall c (4 * ρ)).exists_bound_of_continuousOn
    (hwc.inv₀ fun z hz ↦ (hw.2 z (hsub hz)).ne')
  refine ⟨max (max C (ρ / δ)) (max M M'), fun A hA hA1 ↦ ?_⟩
  simp only [max_le_iff] at hA
  obtain ⟨⟨hAC, hAδ⟩, hAM, hAM'⟩ := hA
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  refine ⟨fun z hz z' hz' ↦ ?_, fun z hz y hy ↦ ?_, fun z hz ↦ ⟨?_, ?_⟩⟩
  · exact ⟨(hC z hz z' hz').1.trans (mul_le_mul_of_nonneg_right hAC dist_nonneg),
      (hC z hz z' hz').2.trans (mul_le_mul_of_nonneg_right hAC dist_nonneg)⟩
  · have hρA : ρ / A ≤ δ := by
      rw [div_le_iff₀ hA0]
      rw [div_le_iff₀ hδ] at hAδ
      linarith
    exact hthick (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hz,
      by rw [dist_comm]; exact hy.trans_le hρA⟩)
  · have h := (Real.le_norm_self _).trans (hM' z hz)
    exact inv_le_of_inv_le₀ (hw.2 z (hsub hz)) (h.trans hAM')
  · exact (Real.le_norm_self _).trans ((hM z hz).trans hAM)

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] in
/-- A finite family of coordinate balls of one radius that covers `X`, subordinate to an open
cover. -/
private theorem exists_balls {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) :
    ∃ (N : ℕ) (a : Fin N → X) (i : Fin N → ι) (c : Fin N → Cn n) (ρ : ℝ), 0 < ρ ∧
      (∀ j, closedBall (c j) (4 * ρ) ⊆
        (chartAt (Cn n) (a j)).target ∩ (chartAt (Cn n) (a j)).symm ⁻¹' U (i j)) ∧
      ∀ x, ∃ j, x ∈ (chartAt (Cn n) (a j)).source ∧ chartAt (Cn n) (a j) x ∈ ball (c j) ρ := by
  have H : ∀ x : X, ∃ (i : ι) (r : ℝ), 0 < r ∧ closedBall (chartAt (Cn n) x x) r ⊆
      (chartAt (Cn n) x).target ∩ (chartAt (Cn n) x).symm ⁻¹' U i := by
    intro x
    obtain ⟨i, hi⟩ := hcov x
    have ho := (chartAt (Cn n) x).isOpen_inter_preimage_symm (hU i)
    have hmem : chartAt (Cn n) x x ∈
        (chartAt (Cn n) x).target ∩ (chartAt (Cn n) x).symm ⁻¹' U i :=
      ⟨mem_chart_target _ x, by
        rw [mem_preimage, (chartAt (Cn n) x).left_inv (mem_chart_source _ x)]; exact hi⟩
    obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds hmem)
    exact ⟨i, ε, hε, hsub⟩
  choose i r hr hsub using H
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ (chartAt (Cn n) x).source ∩
      chartAt (Cn n) x ⁻¹' ball (chartAt (Cn n) x x) (r x / 2))
    (fun x ↦ (chartAt (Cn n) x).isOpen_inter_preimage isOpen_ball)
    (fun x _ ↦ mem_iUnion.2 ⟨x, mem_chart_source _ x, mem_ball_self (half_pos (hr x))⟩)
  -- a common radius
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ t, 8 * ρ ≤ r x := by
    rcases t.eq_empty_or_nonempty with rfl | ht'
    · exact ⟨1, one_pos, by simp⟩
    · refine ⟨t.inf' ht' r / 8, ?_, fun x hx ↦ ?_⟩
      · exact div_pos ((Finset.lt_inf'_iff ht').2 fun x _ ↦ hr x) (by norm_num)
      · linarith [Finset.inf'_le r hx]
  have hsmall : ∀ x : X, ∃ s : Finset (Cn n), (∀ c ∈ s, c ∈ closedBall (chartAt (Cn n) x x)
      (r x / 2)) ∧ closedBall (chartAt (Cn n) x x) (r x / 2) ⊆ ⋃ c ∈ s, ball c ρ := by
    intro x
    obtain ⟨b, hb, hbf, hcb⟩ := finite_cover_balls_of_compact
      (isCompact_closedBall (chartAt (Cn n) x x) (r x / 2)) hρ
    exact ⟨hbf.toFinset, fun c hc ↦ hb (hbf.mem_toFinset.1 hc),
      by simpa only [Finite.mem_toFinset] using hcb⟩
  choose s hs hscov using hsmall
  let T := t.sigma s
  let p : Fin T.card → Σ _ : X, Cn n := fun j ↦ T.equivFin.symm j
  have hp : ∀ j, (p j).1 ∈ t ∧ (p j).2 ∈ s (p j).1 := fun j ↦
    Finset.mem_sigma.1 (T.equivFin.symm j).property
  refine ⟨T.card, fun j ↦ (p j).1, fun j ↦ i (p j).1, fun j ↦ (p j).2, ρ, hρ,
    fun j ↦ ?_, fun x ↦ ?_⟩
  · refine (closedBall_subset_closedBall' ?_).trans (hsub (p j).1)
    have h1 := mem_closedBall.1 (hs _ _ (hp j).2)
    have h2 := hρr _ (hp j).1
    linarith
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hscov y (ball_subset_closedBall hxy.2))
    have hmem : (⟨y, c⟩ : Σ _ : X, Cn n) ∈ T := Finset.mem_sigma.2 ⟨hy, hc⟩
    refine ⟨T.equivFin ⟨_, hmem⟩, ?_⟩
    have hpj : p (T.equivFin ⟨_, hmem⟩) = ⟨y, c⟩ := by simp [p]
    dsimp only
    rw [hpj]
    exact ⟨hxy.1, hxc⟩

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] [BorelSpace X] in
/-- Good atlases exist, subordinate to any open cover. -/
theorem exists_goodAtlas (hV : IsVolume n V) {ι : Type*} {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) :
    ∃ (𝒜 : GoodAtlas n X V) (i : Fin 𝒜.N → ι),
      ∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ U (i j) := by
  obtain ⟨N, a, i, c, ρ, hρ, hsub, hcovb⟩ := exists_balls (n := n) hU hcov
  have ht : ∀ j, closedBall (c j) (4 * ρ) ⊆ (chartAt (Cn n) (a j)).target := fun j ↦
    (hsub j).trans inter_subset_left
  choose A₀ hA₀ using fun j ↦ exists_const (a j) (c j) hρ (ht j)
  obtain ⟨A, hA1, hA⟩ : ∃ A : ℝ, 1 ≤ A ∧ ∀ j, A₀ j ≤ A := by
    refine ⟨1 + ∑ j, |A₀ j|, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      fun j ↦ ?_⟩
    have := Finset.single_le_sum (f := fun j ↦ |A₀ j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j)
    linarith [le_abs_self (A₀ j)]
  have H := fun j ↦ hA₀ j A (hA j) hA1
  let 𝒜 : GoodAtlas n X V :=
    { N := N
      e := fun j ↦ chartAt (Cn n) (a j)
      c := c
      ρ := ρ
      w := fun j z ↦ √(gram n (a j) z).det
      A := A
      ρ_pos := hρ
      one_le_A := hA1
      mem_atlas := fun j ↦ chart_mem_atlas _ _
      closedBall_subset := ht
      cover := hcovb
      dist_le := fun j z hz z' hz' ↦ ((H j).1 z hz z' hz').1
      le_dist := fun j z hz z' hz' ↦ ((H j).1 z hz z' hz').2
      surj := fun j ↦ (H j).2.1
      contDiffOn_w := fun j ↦ (contDiffOn_sqrt_det_gram (a j)).1
      w_mem := fun j ↦ (H j).2.2
      volume_eq := fun j s hs hsm ↦ hV (a j) s hsm hs }
  refine ⟨𝒜, i, fun j ↦ ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hsub j hz).2

end

end FM
