/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Defs
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# The section system of a line bundle

The values of the sections of `Lᵏ`, in the unit frames of `HermitianLineBundle.val`, form a
`SectionSystem`, and the definitions for line bundles are those for section systems.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]

namespace HermitianLineBundle

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The scalar product of the values, in the frame of any index. -/
theorem val_mul_conj_val (L : HermitianLineBundle n X) {s t : L.ι → X → ℂ} (hs : s ∈ L.sections)
    (ht : t ∈ L.sections) {i : L.ι} {x : X} (hx : x ∈ L.U i) :
    L.val s x * conj (L.val t x) = s i x * conj (t i x) * Real.exp (-L.φ i x) := by
  have hj : x ∈ L.U (L.idx x) := (L.exists_mem_U x).choose_spec
  have h : x ∈ L.U (L.idx x) ∩ L.U i := ⟨hj, hx⟩
  have hn : ‖L.g (L.idx x) i x‖ ≠ 0 := by simpa using L.g_ne_zero h
  have hφ : Real.exp (L.φ (L.idx x) x) =
      Real.exp (L.φ i x) * Complex.normSq (L.g (L.idx x) i x) := by
    rw [Complex.normSq_eq_norm_sq, ← Real.exp_log (show 0 < ‖L.g (L.idx x) i x‖ ^ 2 by positivity),
      ← Real.exp_add, ← L.φ_sub _ _ x h]
    ring_nf
  have he : Real.exp (-L.φ (L.idx x) x / 2) * Real.exp (-L.φ (L.idx x) x / 2) =
      Real.exp (-L.φ i x) / Complex.normSq (L.g (L.idx x) i x) := by
    rw [← Real.exp_add, show -L.φ (L.idx x) x / 2 + -L.φ (L.idx x) x / 2 = -L.φ (L.idx x) x by ring,
      Real.exp_neg, hφ, Real.exp_neg, mul_inv, div_eq_mul_inv]
  have hne : (Complex.normSq (L.g (L.idx x) i x) : ℂ) ≠ 0 := by
    simpa using L.g_ne_zero h
  unfold val
  rw [hs.2.1 _ _ x h, ht.2.1 _ _ x h]
  simp only [map_mul, Complex.conj_ofReal]
  calc _ = s i x * conj (t i x) *
        (L.g (L.idx x) i x * conj (L.g (L.idx x) i x)) *
        ((Real.exp (-L.φ (L.idx x) x / 2) * Real.exp (-L.φ (L.idx x) x / 2) : ℝ) : ℂ) := by
          push_cast; ring
    _ = _ := by
          rw [he, Complex.mul_conj]
          push_cast
          field_simp

/-- The values of sections, as a linear map. -/
def valₗ (L : HermitianLineBundle n X) : (L.ι → X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun := L.val
  map_add' s t := by ext x; simp [val, add_mul]
  map_smul' c s := by ext x; simp [val, mul_assoc]

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- A section is determined by its values. -/
theorem injOn_val (L : HermitianLineBundle n X) : InjOn L.val L.sections := by
  intro s hs t ht hst
  funext i x
  by_cases hx : x ∈ L.U i
  · have hj : x ∈ L.U (L.idx x) := (L.exists_mem_U x).choose_spec
    have h : s (L.idx x) x = t (L.idx x) x :=
      mul_right_cancel₀ (by simp) (congrFun hst x)
    rw [hs.2.1 i (L.idx x) x ⟨hx, hj⟩, ht.2.1 i (L.idx x) x ⟨hx, hj⟩, h]
  · rw [hs.2.2 i x hx, ht.2.2 i x hx]

omit [CompactSpace X] in
/-- A holomorphic function on an open set of `X`, read in a chart, is holomorphic. -/
private theorem differentiableOn_comp_chartAt_symm {f : X → ℂ} {U : Set X}
    (hf : MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) f U) (a : X) :
    DifferentiableOn ℂ (f ∘ (chartAt (Cn n) a).symm)
      ((chartAt (Cn n) a).target ∩ (chartAt (Cn n) a).symm ⁻¹' U) := by
  have : IsManifold 𝓘(ℂ, Cn n) 1 X := IsManifold.of_le (n := ∞) (by simp)
  rw [← mdifferentiableOn_iff_differentiableOn]
  exact hf.comp ((mdifferentiableOn_atlas_symm (chart_mem_atlas (Cn n) a)).mono
    inter_subset_left) inter_subset_right

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- A finite family of coordinate balls that covers `X`: in the chart at `a j` the ball of centre
`z j` and radius `2 r j` lies in the trivializing set `U (i j)`, and the balls of radius `r j`
cover. -/
private theorem exists_coordinate_balls (L : HermitianLineBundle n X) :
    ∃ (N : ℕ) (a : Fin N → X) (i : Fin N → L.ι) (z : Fin N → Cn n) (r : Fin N → ℝ),
      (∀ j, 0 < r j) ∧
      (∀ j, closedBall (z j) (2 * r j) ⊆
        (chartAt (Cn n) (a j)).target ∩ (chartAt (Cn n) (a j)).symm ⁻¹' L.U (i j)) ∧
      ∀ x, ∃ j, x ∈ (chartAt (Cn n) (a j)).source ∧
        chartAt (Cn n) (a j) x ∈ ball (z j) (r j) := by
  have H : ∀ x : X, ∃ (i : L.ι) (r : ℝ), 0 < r ∧
      closedBall (chartAt (Cn n) x x) (2 * r) ⊆
        (chartAt (Cn n) x).target ∩ (chartAt (Cn n) x).symm ⁻¹' L.U i := by
    intro x
    obtain ⟨i, hi⟩ := L.exists_mem_U x
    have ho := (chartAt (Cn n) x).isOpen_inter_preimage_symm (L.isOpen_U i)
    have hmem : chartAt (Cn n) x x ∈
        (chartAt (Cn n) x).target ∩ (chartAt (Cn n) x).symm ⁻¹' L.U i :=
      ⟨mem_chart_target _ x, by
        rw [mem_preimage, (chartAt (Cn n) x).left_inv (mem_chart_source _ x)]; exact hi⟩
    obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds hmem)
    exact ⟨i, ε / 2, by positivity, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
  choose i r hr hsub using H
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ (chartAt (Cn n) x).source ∩ chartAt (Cn n) x ⁻¹' ball (chartAt (Cn n) x x) (r x))
    (fun x ↦ (chartAt (Cn n) x).isOpen_inter_preimage isOpen_ball)
    (fun x _ ↦ mem_iUnion.2 ⟨x, mem_chart_source _ x, mem_ball_self (hr x)⟩)
  let a : Fin t.card → X := fun j ↦ t.equivFin.symm j
  refine ⟨t.card, a, fun j ↦ i (a j), fun j ↦ chartAt (Cn n) (a j) (a j), fun j ↦ r (a j),
    fun j ↦ hr _, fun j ↦ hsub _, fun x ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  refine ⟨t.equivFin ⟨y, hy⟩, ?_⟩
  simpa [a] using hxy

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- A sequence of sections that is uniformly bounded on the coordinate balls has, on each of
them, a bound on the balls of double radius. -/
private theorem exists_bound_of_cover (L : HermitianLineBundle n X) {N : ℕ} (a : Fin N → X)
    (i : Fin N → L.ι) (z : Fin N → Cn n) (r : Fin N → ℝ)
    (hsub : ∀ j, closedBall (z j) (2 * r j) ⊆
      (chartAt (Cn n) (a j)).target ∩ (chartAt (Cn n) (a j)).symm ⁻¹' L.U (i j))
    (hcov : ∀ x, ∃ j, x ∈ (chartAt (Cn n) (a j)).source ∧
      chartAt (Cn n) (a j) x ∈ ball (z j) (r j)) (hr : ∀ j, 0 < r j) :
    ∃ C : ℝ, ∀ s ∈ L.sections,
      (∀ j, ∀ w ∈ closedBall (z j) (r j), ‖s (i j) ((chartAt (Cn n) (a j)).symm w)‖ ≤ 1) →
      ∀ j, ∀ w ∈ closedBall (z j) (2 * r j),
        ‖s (i j) ((chartAt (Cn n) (a j)).symm w)‖ ≤ C := by
  let K : ℝ → Fin N → Set X := fun c j ↦
    (chartAt (Cn n) (a j)).symm '' closedBall (z j) (c * r j)
  have hsmall : ∀ j, closedBall (z j) (1 * r j) ⊆ closedBall (z j) (2 * r j) := fun j ↦
    closedBall_subset_closedBall (by nlinarith [hr j])
  have hK : ∀ c j, closedBall (z j) (c * r j) ⊆ closedBall (z j) (2 * r j) → IsCompact (K c j) :=
    fun c j h ↦ (isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt (Cn n) (a j)).continuousOn_symm.mono (h.trans fun w hw ↦ (hsub j hw).1))
  have hKU : ∀ c j, closedBall (z j) (c * r j) ⊆ closedBall (z j) (2 * r j) →
      K c j ⊆ L.U (i j) := by
    rintro c j h _ ⟨w, hw, rfl⟩
    exact (hsub j (h hw)).2
  have hg : ∀ j l, ∃ C : ℝ, ∀ x ∈ K 2 j ∩ K 1 l, ‖L.g (i j) (i l) x‖ ≤ C := by
    intro j l
    refine ((hK 2 j subset_rfl).inter (hK 1 l (hsmall l))).exists_bound_of_continuousOn ?_
    exact (L.mdifferentiableOn_g _ _).continuousOn.mono
      (inter_subset_inter (hKU 2 j subset_rfl) (hKU 1 l (hsmall l)))
  choose C hC using hg
  refine ⟨∑ j, ∑ l, |C j l|, fun s hs h1 j w hw ↦ ?_⟩
  set x := (chartAt (Cn n) (a j)).symm w
  obtain ⟨l, hxl, hl⟩ := hcov x
  have hxj : x ∈ K 2 j := ⟨w, hw, rfl⟩
  have hxl' : x ∈ K 1 l := ⟨chartAt (Cn n) (a l) x, by
    rw [one_mul]; exact ball_subset_closedBall hl, (chartAt (Cn n) (a l)).left_inv hxl⟩
  have hval : ‖s (i l) x‖ ≤ 1 := by
    have := h1 l _ (ball_subset_closedBall hl)
    rwa [(chartAt (Cn n) (a l)).left_inv hxl] at this
  rw [hs.2.1 (i j) (i l) x ⟨hKU 2 j subset_rfl hxj, hKU 1 l (hsmall l) hxl'⟩, norm_mul]
  calc ‖L.g (i j) (i l) x‖ * ‖s (i l) x‖
      ≤ |C j l| * 1 := mul_le_mul ((hC j l x ⟨hxj, hxl'⟩).trans (le_abs_self _)) hval
        (norm_nonneg _) (abs_nonneg _)
    _ ≤ ∑ l, |C j l| := by
        rw [mul_one]
        exact Finset.single_le_sum (f := fun l ↦ |C j l|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ l)
    _ ≤ ∑ j, ∑ l, |C j l| :=
        Finset.single_le_sum (f := fun j ↦ ∑ l, |C j l|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)

omit [CompactSpace X] in
/-- Montel's theorem in the coordinate balls: a sequence of sections that is uniformly bounded on
the coordinate balls has a subsequence that converges uniformly on them to holomorphic
functions. -/
private theorem exists_subseq_tendsto_coord (L : HermitianLineBundle n X) {N : ℕ} (a : Fin N → X)
    (i : Fin N → L.ι) (z : Fin N → Cn n) (r : Fin N → ℝ) (hr : ∀ j, 0 < r j)
    (hsub : ∀ j, closedBall (z j) (2 * r j) ⊆
      (chartAt (Cn n) (a j)).target ∩ (chartAt (Cn n) (a j)).symm ⁻¹' L.U (i j))
    (hcov : ∀ x, ∃ j, x ∈ (chartAt (Cn n) (a j)).source ∧
      chartAt (Cn n) (a j) x ∈ ball (z j) (r j))
    (s : ℕ → L.ι → X → ℂ) (hs : ∀ m, s m ∈ L.sections)
    (h1 : ∀ m j, ∀ w ∈ closedBall (z j) (r j),
      ‖s m (i j) ((chartAt (Cn n) (a j)).symm w)‖ ≤ 1) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ H : Fin N → Cn n → ℂ,
      (∀ j, DifferentiableOn ℂ (H j) (ball (z j) (2 * r j))) ∧
      ∀ j, TendstoUniformlyOn (fun m w ↦ s (ψ m) (i j) ((chartAt (Cn n) (a j)).symm w))
        (H j) atTop (closedBall (z j) (r j)) := by
  obtain ⟨C, hC⟩ := exists_bound_of_cover L a i z r hsub hcov hr
  let T : Fin N → Cn n → Cn n := fun j v ↦ z j + (r j : ℂ) • v
  have hT : ∀ j (c : ℝ), ∀ v ∈ closedBall (0 : Cn n) c, T j v ∈ closedBall (z j) (c * r j) := by
    intro j c v hv
    rw [mem_closedBall_zero_iff] at hv
    rw [mem_closedBall, dist_eq_norm]
    simp only [T, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hr j)]
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left hv (hr j).le
  let F : ℕ → Cn n → Fin N → ℂ := fun m v j ↦ s m (i j) ((chartAt (Cn n) (a j)).symm (T j v))
  have hF : ∀ m, DifferentiableOn ℂ (F m) (ball 0 2) := by
    intro m
    refine differentiableOn_pi.2 fun j ↦ ?_
    refine (differentiableOn_comp_chartAt_symm ((hs m).1 (i j)) (a j)).comp
      (f := T j) ?_ ?_
    · change DifferentiableOn ℂ (fun v : Cn n ↦ z j + (r j : ℂ) • v) (ball 0 2)
      fun_prop
    · exact fun v hv ↦ hsub j (hT j 2 v (ball_subset_closedBall hv))
  have hb : TauCeti.IsLocallyBoundedOn F (ball 0 2) := by
    refine TauCeti.isLocallyBoundedOn_def.2 fun K hK _ ↦ ⟨max C 0, fun m v hv ↦ ?_⟩
    refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun j ↦ ?_
    exact (hC _ (hs m) (h1 m) j _ (hT j 2 v (ball_subset_closedBall (hK hv)))).trans
      (le_max_left _ _)
  obtain ⟨ψ, G, hψ, hG, hlim⟩ := TauCeti.montel isOpen_ball hF hb
  have hunif : TendstoUniformlyOn (fun m ↦ F (ψ m)) G atTop (closedBall 0 1) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hlim _
      (closedBall_subset_ball one_lt_two) (isCompact_closedBall _ _)
  -- The inverse of the affine map `T j`.
  let S : Fin N → Cn n → Cn n := fun j w ↦ ((r j : ℂ))⁻¹ • (w - z j)
  have hr0 : ∀ j, (r j : ℂ) ≠ 0 := fun j ↦ by exact_mod_cast (hr j).ne'
  have hTS : ∀ j w, T j (S j w) = w := fun j w ↦ by
    change z j + (r j : ℂ) • (r j : ℂ)⁻¹ • (w - z j) = w
    rw [smul_inv_smul₀ (hr0 j), add_sub_cancel]
  have hS : ∀ j w, ‖S j w‖ = (r j)⁻¹ * dist w (z j) := fun j w ↦ by
    simp only [S, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr j),
      dist_eq_norm]
  refine ⟨ψ, hψ, fun j w ↦ G (S j w) j, fun j ↦ ?_, fun j ↦ ?_⟩
  · refine (differentiableOn_pi.1 hG j).comp (f := S j) ?_ fun w hw ↦ ?_
    · change DifferentiableOn ℂ (fun w : Cn n ↦ (r j : ℂ)⁻¹ • (w - z j)) _
      fun_prop
    · rw [mem_ball_zero_iff, hS, inv_mul_lt_iff₀ (hr j), mul_comm]
      exact hw
  have hmaps : MapsTo (S j) (closedBall (z j) (r j)) (closedBall 0 1) := fun w hw ↦ by
    rw [mem_closedBall_zero_iff, hS, inv_mul_le_iff₀ (hr j), mul_one]
    exact hw
  have h2 : TendstoUniformlyOn (fun m w ↦ F (ψ m) (S j w) j) (fun w ↦ G (S j w) j) atTop
      (closedBall (z j) (r j)) :=
    ((Pi.uniformContinuous_proj (fun _ : Fin N ↦ ℂ) j).comp_tendstoUniformlyOn
      (hunif.comp (S j))).mono hmaps
  exact h2.congr (Eventually.of_forall fun m w _ ↦ by simp only [F, hTS])

omit [CompactSpace X] in
/-- Holomorphic limits in the coordinate balls of a sequence of sections glue to a section. -/
private theorem exists_section_of_tendsto (L : HermitianLineBundle n X) {N : ℕ} (a : Fin N → X)
    (i : Fin N → L.ι) (z : Fin N → Cn n) (r : Fin N → ℝ) (hr : ∀ j, 0 < r j)
    (hsub : ∀ j, closedBall (z j) (2 * r j) ⊆
      (chartAt (Cn n) (a j)).target ∩ (chartAt (Cn n) (a j)).symm ⁻¹' L.U (i j))
    (hcov : ∀ x, ∃ j, x ∈ (chartAt (Cn n) (a j)).source ∧
      chartAt (Cn n) (a j) x ∈ ball (z j) (r j))
    (s : ℕ → L.ι → X → ℂ) (hs : ∀ m, s m ∈ L.sections) (H : Fin N → Cn n → ℂ)
    (hH : ∀ j, DifferentiableOn ℂ (H j) (ball (z j) (2 * r j)))
    (hlim : ∀ j, ∀ w ∈ closedBall (z j) (r j),
      Tendsto (fun m ↦ s m (i j) ((chartAt (Cn n) (a j)).symm w)) atTop (𝓝 (H j w))) :
    ∃ t ∈ L.sections, ∀ j, ∀ w ∈ closedBall (z j) (r j),
      t (i j) ((chartAt (Cn n) (a j)).symm w) = H j w := by
  have hex : ∀ j x, x ∈ (chartAt (Cn n) (a j)).source →
      chartAt (Cn n) (a j) x ∈ ball (z j) (r j) →
      Tendsto (fun m ↦ s m (i j) x) atTop (𝓝 (H j (chartAt (Cn n) (a j) x))) := by
    intro j x hx hxb
    simpa only [(chartAt (Cn n) (a j)).left_inv hx] using
      hlim j _ (ball_subset_closedBall hxb)
  have hxU : ∀ j x, x ∈ (chartAt (Cn n) (a j)).source →
      chartAt (Cn n) (a j) x ∈ ball (z j) (r j) → x ∈ L.U (i j) := by
    intro j x hx hxb
    have := (hsub j (closedBall_subset_closedBall (by nlinarith [hr j])
      (ball_subset_closedBall hxb))).2
    rwa [mem_preimage, (chartAt (Cn n) (a j)).left_inv hx] at this
  classical
  let t : L.ι → X → ℂ := fun k x ↦
    if x ∈ L.U k then limUnder atTop (fun m ↦ s m k x) else 0
  have ht : ∀ k x, x ∈ L.U k → ∀ j, x ∈ (chartAt (Cn n) (a j)).source →
      chartAt (Cn n) (a j) x ∈ ball (z j) (r j) →
      Tendsto (fun m ↦ s m k x) atTop
        (𝓝 (L.g k (i j) x * H j (chartAt (Cn n) (a j) x))) := by
    intro k x hk j hx hxb
    refine ((hex j x hx hxb).const_mul _).congr fun m ↦ ?_
    exact ((hs m).2.1 k (i j) x ⟨hk, hxU j x hx hxb⟩).symm
  have htlim : ∀ k x, x ∈ L.U k → Tendsto (fun m ↦ s m k x) atTop (𝓝 (t k x)) := by
    intro k x hk
    obtain ⟨j, hx, hxb⟩ := hcov x
    simp only [t, ite_eq_left hk]
    exact tendsto_nhds_limUnder ⟨_, ht k x hk j hx hxb⟩
  have htmem : t ∈ L.sections := by
    refine ⟨fun k x hk ↦ ?_, fun k l x hx ↦ ?_, fun k x hk ↦ ite_eq_right hk⟩
    · obtain ⟨j, hx, hxb⟩ := hcov x
      refine MDifferentiableAt.mdifferentiableWithinAt ?_
      let e := chartAt (Cn n) (a j)
      let W : Set X := e.source ∩ e ⁻¹' ball (z j) (r j) ∩ L.U k
      have hW : IsOpen W := (e.isOpen_inter_preimage isOpen_ball).inter (L.isOpen_U k)
      have hxW : x ∈ W := ⟨⟨hx, hxb⟩, hk⟩
      have hWU : W ⊆ L.U k ∩ L.U (i j) := fun y hy ↦ by
        have hy' : y ∈ e.source ∩ e ⁻¹' ball (z j) (r j) ∩ L.U k := hy
        exact ⟨hy'.2, hxU j y hy'.1.1 hy'.1.2⟩
      have heq : t k =ᶠ[𝓝 x] fun y ↦ L.g k (i j) y * H j (e y) := by
        filter_upwards [hW.mem_nhds hxW] with y hy
        have hy' : y ∈ e.source ∩ e ⁻¹' ball (z j) (r j) ∩ L.U k := hy
        exact tendsto_nhds_unique (htlim k y hy'.2) (ht k y hy'.2 j hy'.1.1 hy'.1.2)
      refine MDifferentiableAt.congr_of_eventuallyEq ?_ heq
      have : IsManifold 𝓘(ℂ, Cn n) 1 X := IsManifold.of_le (n := ∞) (by simp)
      refine MDifferentiableAt.mul ?_ ?_
      · exact ((L.mdifferentiableOn_g k (i j)).mono hWU x hxW).mdifferentiableAt
          (hW.mem_nhds hxW)
      · have hxb2 : e x ∈ ball (z j) (2 * r j) :=
          ball_subset_ball (by nlinarith [hr j]) hxb
        exact ((hH j).differentiableAt (isOpen_ball.mem_nhds hxb2)).mdifferentiableAt.comp x
          (mdifferentiableAt_atlas (chart_mem_atlas (Cn n) (a j)) hx)
    · refine tendsto_nhds_unique (htlim k x hx.1) ?_
      refine ((htlim l x hx.2).const_mul _).congr fun m ↦ ?_
      exact ((hs m).2.1 k l x hx).symm
  refine ⟨t, htmem, fun j w hw ↦ ?_⟩
  have hw2 : w ∈ closedBall (z j) (2 * r j) :=
    closedBall_subset_closedBall (by nlinarith [hr j]) hw
  exact tendsto_nhds_unique (htlim (i j) _ (hsub j hw2).2) (hlim j w hw)

/-- The space of sections is finite dimensional. -/
private theorem finiteDimensional_sections (L : HermitianLineBundle n X) :
    FiniteDimensional ℂ L.sections := by
  obtain ⟨N, a, i, z, r, hr, hsub, hcov⟩ := exists_coordinate_balls L
  have hsmall : ∀ j, closedBall (z j) (r j) ⊆ closedBall (z j) (2 * r j) := fun j ↦
    closedBall_subset_closedBall (by nlinarith [hr j])
  have hcont : ∀ (s : L.sections) (j : Fin N),
      Continuous fun w : closedBall (z j) (r j) ↦
        (s : L.ι → X → ℂ) (i j) ((chartAt (Cn n) (a j)).symm w) := by
    intro s j
    exact ((differentiableOn_comp_chartAt_symm (s.property.1 (i j)) (a j)).continuousOn.mono
      ((hsmall j).trans (hsub j))).domRestrict
  let T : L.sections →ₗ[ℂ] ∀ j : Fin N, C(closedBall (z j) (r j), ℂ) :=
    { toFun := fun s j ↦ ⟨_, hcont s j⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have (j : Fin N) : CompactSpace (closedBall (z j) (r j)) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun s hs ↦ ?_
    refine Subtype.ext (funext₂ fun k x ↦ ?_)
    by_cases hk : x ∈ L.U k
    · obtain ⟨j, hx, hxb⟩ := hcov x
      have h0 : (s : L.ι → X → ℂ) (i j) x = 0 := by
        have := congrArg (fun f : C(closedBall (z j) (r j), ℂ) ↦
          f ⟨_, ball_subset_closedBall hxb⟩) (congrFun hs j)
        simpa only [T, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, Pi.zero_apply,
          zero_apply, (chartAt (Cn n) (a j)).left_inv hx] using this
      have hj : x ∈ L.U (i j) := by
        have := (hsub j (hsmall j (ball_subset_closedBall hxb))).2
        rwa [mem_preimage, (chartAt (Cn n) (a j)).left_inv hx] at this
      rw [s.property.2.1 k (i j) x ⟨hk, hj⟩, h0, mul_zero]
      rfl
    · exact s.property.2.2 k x hk
  suffices FiniteDimensional ℂ (LinearMap.range T) from
    Module.Finite.equiv (LinearEquiv.ofInjective T hT).symm
  refine FiniteDimensional.of_isCompact_closedBall₀ ℂ zero_lt_one
    (IsSeqCompact.isCompact fun f hf ↦ ?_)
  choose s hs using fun m ↦ LinearMap.mem_range.1 (f m).property
  have h1 : ∀ m j, ∀ w ∈ closedBall (z j) (r j),
      ‖(s m : L.ι → X → ℂ) (i j) ((chartAt (Cn n) (a j)).symm w)‖ ≤ 1 := by
    intro m j w hw
    have h : ‖T (s m)‖ ≤ 1 := by
      rw [hs m]
      simpa using mem_closedBall_zero_iff.1 (hf m)
    exact ((T (s m) j).norm_coe_le_norm ⟨w, hw⟩).trans ((norm_le_pi_norm (T (s m)) j).trans h)
  obtain ⟨ψ, hψ, H, hH, hunif⟩ := exists_subseq_tendsto_coord L a i z r hr hsub hcov
    (fun m ↦ (s m : L.ι → X → ℂ)) (fun m ↦ (s m).property) h1
  obtain ⟨t, ht, htH⟩ := exists_section_of_tendsto L a i z r hr hsub hcov
    (fun m ↦ (s (ψ m) : L.ι → X → ℂ)) (fun m ↦ (s (ψ m)).property) H hH
    fun j w hw ↦ (hunif j).tendsto_at hw
  have hlim : ∀ j, TendstoUniformlyOn
      (fun m w ↦ (s (ψ m) : L.ι → X → ℂ) (i j) ((chartAt (Cn n) (a j)).symm w))
      (fun w ↦ t (i j) ((chartAt (Cn n) (a j)).symm w)) atTop (closedBall (z j) (r j)) :=
    fun j ↦ (hunif j).congr_right fun w hw ↦ (htH j w hw).symm
  have hTlim : Tendsto (fun m ↦ T (s (ψ m))) atTop (𝓝 (T ⟨t, ht⟩)) := by
    refine tendsto_pi_nhds.2 fun j ↦ ContinuousMap.tendsto_iff_tendstoUniformly.2 ?_
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.1 (hlim j)
  let g : LinearMap.range T := ⟨T ⟨t, ht⟩, LinearMap.mem_range_self _ _⟩
  have hg : Tendsto (fun m ↦ f (ψ m)) atTop (𝓝 g) := by
    refine tendsto_subtype_rng.2 (hTlim.congr fun m ↦ ?_)
    exact hs (ψ m)
  exact ⟨g, isClosed_closedBall.mem_of_tendsto hg (Eventually.of_forall fun m ↦ hf (ψ m)),
    ψ, hψ, hg⟩

/-- The space of sections is finite dimensional (Section 2.1), and scalar products are
continuous. -/
theorem isSectionSpace (L : HermitianLineBundle n X) :
    IsSectionSpace (L.sections.map L.valₗ) := by
  have := finiteDimensional_sections L
  refine ⟨inferInstance, ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨i, hi⟩ := L.exists_mem_U x
  have heq : (fun y ↦ L.val s y * conj (L.val t y)) =ᶠ[𝓝 x]
      fun y ↦ s i y * conj (t i y) * Real.exp (-L.φ i y) := by
    filter_upwards [(L.isOpen_U i).mem_nhds hi] with y hy
    exact L.val_mul_conj_val hs ht hy
  refine ContinuousAt.congr ?_ heq.symm
  have hcs := (hs.1 i).continuousOn.continuousAt ((L.isOpen_U i).mem_nhds hi)
  have hct := (ht.1 i).continuousOn.continuousAt ((L.isOpen_U i).mem_nhds hi)
  have hcφ := (L.contMDiffOn_φ i).continuousOn.continuousAt ((L.isOpen_U i).mem_nhds hi)
  exact (hcs.mul (Complex.continuous_conj.continuousAt.comp hct)).mul
    (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuous_exp.continuousAt.comp hcφ.neg))

/-- The section system of the powers of `L`. -/
def system (L : HermitianLineBundle n X) : SectionSystem X where
  H k := (L.pow k).sections.map (L.pow k).valₗ
  isSectionSpace k := (L.pow k).isSectionSpace
  mul_mem k l := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    refine ⟨fun i x ↦ s i x * t i x, ⟨fun i ↦ (hs.1 i).mul (ht.1 i), fun i j x hx ↦ ?_,
      fun i x hx ↦ ?_⟩, ?_⟩
    · have hs' : s i x = L.g i j x ^ k * s j x := hs.2.1 i j x hx
      have ht' : t i x = L.g i j x ^ l * t j x := ht.2.1 i j x hx
      change s i x * t i x = L.g i j x ^ (k + l) * (s j x * t j x)
      rw [hs', ht', pow_add]
      ring
    · change s i x * t i x = 0
      have h0 : s i x = 0 := hs.2.2 i x hx
      rw [h0, zero_mul]
    · funext x
      have he : Real.exp (-(((k + l : ℕ) : ℝ) * L.φ (L.idx x) x) / 2) =
          Real.exp (-((k : ℝ) * L.φ (L.idx x) x) / 2) *
            Real.exp (-((l : ℝ) * L.φ (L.idx x) x) / 2) := by
        rw [← Real.exp_add]
        push_cast
        ring_nf
      change s (L.idx x) x * t (L.idx x) x *
          (Real.exp (-(((k + l : ℕ) : ℝ) * L.φ (L.idx x) x) / 2) : ℂ) =
        (s (L.idx x) x * (Real.exp (-((k : ℝ) * L.φ (L.idx x) x) / 2) : ℂ)) *
          (t (L.idx x) x * (Real.exp (-((l : ℝ) * L.φ (L.idx x) x) / 2) : ℂ))
      rw [he, Complex.ofReal_mul]
      ring

variable (L : HermitianLineBundle n X)

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The two definitions of Fekete configurations agree. -/
theorem isFekete_iff (F : Finset X) : L.IsFekete F ↔ IsFeketeSet (L.sections.map L.valₗ) F := by
  have hinj : Function.Injective (L.valₗ.domRestrict L.sections) := fun s t h ↦
    Subtype.ext (L.injOn_val s.property t.property h)
  let e : L.sections ≃ₗ[ℂ] L.sections.map L.valₗ :=
    (LinearEquiv.ofInjective _ hinj).trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))
  have he : ∀ s : L.sections, (e s : X → ℂ) = L.val s := fun _ ↦ rfl
  have hr : finrank ℂ L.sections = finrank ℂ (L.sections.map L.valₗ) := e.finrank_eq
  let σ := finCongr hr
  have hdet : ∀ (b : Fin (finrank ℂ L.sections) → X → ℂ)
      (b' : Fin (finrank ℂ (L.sections.map L.valₗ)) → X → ℂ), (∀ i, b' (σ i) = b i) →
      ∀ y : Fin (finrank ℂ (L.sections.map L.valₗ)) → X,
        (Matrix.of fun i j ↦ b' i (y j)).det = (Matrix.of fun i j ↦ b i (y (σ j))).det := by
    intro b b' h y
    rw [← Matrix.det_submatrix_equiv_self σ]
    congr 1
    ext i j
    simp [h]
  constructor
  · rintro ⟨b, x, hF, hmax⟩
    let b' := (b.map e).reindex σ
    have hb : ∀ i, (b' (σ i) : X → ℂ) = L.val (b i) := fun i ↦ by
      simp only [b', Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply, he]
    refine ⟨b', x ∘ σ.symm, by rw [hF, σ.symm.surjective.range_comp], fun y ↦ ?_⟩
    rw [hdet _ _ hb y, hdet _ _ hb (x ∘ σ.symm)]
    simpa using hmax (y ∘ σ)
  · rintro ⟨b', x, hF, hmax⟩
    let b := (b'.reindex σ.symm).map e.symm
    have hb : ∀ i, (b' (σ i) : X → ℂ) = L.val (b i) := fun i ↦ by
      rw [← he]
      simp only [b, Basis.map_apply, Basis.reindex_apply, Equiv.symm_symm,
        LinearEquiv.apply_symm_apply]
    refine ⟨b, x ∘ σ, by rw [hF, σ.surjective.range_comp], fun y ↦ ?_⟩
    have h := hmax (y ∘ σ.symm)
    rw [hdet _ _ hb, hdet _ _ hb] at h
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The two definitions of sampling sets agree. -/
theorem isSamplingSet_iff [MeasurableSpace X] (V : Measure X) (k : ℕ) (Λ : Finset X) (A B : ℝ) :
    L.IsSamplingSet V k Λ A B ↔
      IsSamplingFor V ((L.pow k).sections.map (L.pow k).valₗ) ((k : ℝ) ^ n) Λ A B :=
  ⟨fun h _ ⟨s, hs, he⟩ ↦ he ▸ h s hs, fun h _ hs ↦ h _ (Submodule.mem_map_of_mem hs)⟩

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The two definitions of interpolation sets agree. -/
theorem isInterpolationSet_iff [MeasurableSpace X] (V : Measure X) (k : ℕ) (Λ : Finset X)
    (C : ℝ) : L.IsInterpolationSet V k Λ C ↔
      IsInterpolationFor V ((L.pow k).sections.map (L.pow k).valₗ) ((k : ℝ) ^ n) Λ C := by
  refine forall_congr' fun v ↦ ⟨fun ⟨s, hs, h⟩ ↦ ⟨_, Submodule.mem_map_of_mem hs, h⟩, ?_⟩
  rintro ⟨_, ⟨s, hs, rfl⟩, h⟩
  exact ⟨s, hs, h⟩

end HermitianLineBundle

end FM
