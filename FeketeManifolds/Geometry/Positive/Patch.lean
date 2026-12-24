/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Positive.Basic

/-!
# Coordinate patches of a good atlas

A patch is an affine coordinate `z ↦ (e j).symm (a + A z)` of a chart of a good atlas. A smooth
function of `z` with compact support gives a smooth section of any line bundle whose frame is
defined on the chart, and its energy is bounded by the integral of `‖∂̄h‖²` in the coordinate `z`,
with a constant that depends only on the atlas and on the bounds of `A`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X] [MeasurableSpace X]
  {V : Measure X}

/-- The affine coordinate `z ↦ (e j).symm (a + A z)` of a chart of a good atlas, defined on the
ball of radius `r`, with a linear map `A` bounded by `B`. -/
structure Patch (𝒜 : GoodAtlas n X V) (B : ℝ) where
  /-- The chart. -/
  j : Fin 𝒜.N
  /-- The centre. -/
  a : Cn n
  /-- The linear change of variables. -/
  A : Cn n ≃L[ℂ] Cn n
  /-- The radius. -/
  r : ℝ
  r_pos : 0 < r
  a_mem : a ∈ ball (𝒜.c j) 𝒜.ρ
  norm_A_le : ‖(A : Cn n →L[ℂ] Cn n)‖ ≤ B
  norm_A_symm_le : ‖(A.symm : Cn n →L[ℂ] Cn n)‖ ≤ B
  norm_A_apply : ∀ z ∈ ball (0 : Cn n) r, ‖A z‖ ≤ 𝒜.ρ

namespace Patch

variable {𝒜 : GoodAtlas n X V} {B : ℝ} (p : Patch 𝒜 B)

/-- The point of `ℂⁿ` of the chart with the coordinate `z`. -/
def aff (z : Cn n) : Cn n := p.a + p.A z

/-- The point of `X` with the coordinate `z`. -/
def map (z : Cn n) : X := (𝒜.e p.j).symm (p.aff z)

/-- The coordinate of a point of `X`. -/
def coord (y : X) : Cn n := p.A.symm (𝒜.e p.j y - p.a)

/-- The function on `X` that is `h` in the coordinate, and `0` outside the patch. -/
def fn (h : Cn n → ℂ) : X → ℂ :=
  open Classical in fun y ↦
    if y ∈ (𝒜.e p.j).source ∧ p.coord y ∈ ball 0 p.r then h (p.coord y) else 0

/-- The affine map takes the ball of the patch into the ball of radius `2ρ` of the chart. -/
theorem aff_mem {z : Cn n} (hz : z ∈ ball (0 : Cn n) p.r) :
    p.aff z ∈ closedBall (𝒜.c p.j) (2 * 𝒜.ρ) := by
  rw [mem_closedBall, dist_eq_norm]
  have h1 := p.norm_A_apply z hz
  have h2 := mem_ball_iff_norm.1 p.a_mem
  rw [show p.aff z - 𝒜.c p.j = (p.a - 𝒜.c p.j) + p.A z by simp only [aff]; abel]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- The affine map takes the ball of the patch into the ball of radius `4ρ` of the chart. -/
theorem aff_mem_four {z : Cn n} (hz : z ∈ ball (0 : Cn n) p.r) :
    p.aff z ∈ closedBall (𝒜.c p.j) (4 * 𝒜.ρ) :=
  closedBall_subset_closedBall (by linarith [𝒜.ρ_pos]) (p.aff_mem hz)

/-- The affine map takes the ball of the patch into the target of the chart. -/
theorem aff_mem_target {z : Cn n} (hz : z ∈ ball (0 : Cn n) p.r) :
    p.aff z ∈ (𝒜.e p.j).target :=
  𝒜.closedBall_subset p.j (p.aff_mem_four hz)

/-- The patch takes its ball into the source of the chart. -/
theorem map_mem_source {z : Cn n} (hz : z ∈ ball (0 : Cn n) p.r) :
    p.map z ∈ (𝒜.e p.j).source :=
  (𝒜.e p.j).map_target (p.aff_mem_target hz)

/-- The coordinate is a left inverse of the parametrization. -/
theorem coord_map {z : Cn n} (hz : z ∈ ball (0 : Cn n) p.r) : p.coord (p.map z) = z := by
  rw [coord, map, (𝒜.e p.j).right_inv (p.aff_mem_target hz), aff, add_sub_cancel_left,
    p.A.symm_apply_apply]

/-- The function of the patch, in the coordinate of the patch. -/
theorem fn_map {h : Cn n → ℂ} {z : Cn n} (hz : z ∈ ball (0 : Cn n) p.r) :
    p.fn h (p.map z) = h z := by
  rw [fn, ite_eq_left, p.coord_map hz]
  exact ⟨p.map_mem_source hz, by rwa [p.coord_map hz]⟩

/-- The affine map of a patch is continuous. -/
theorem continuous_aff : Continuous p.aff := by
  unfold aff
  fun_prop

/-- The parametrization of a patch is continuous. -/
theorem continuousOn_map : ContinuousOn p.map (ball 0 p.r) :=
  (𝒜.e p.j).continuousOn_symm.comp p.continuous_aff.continuousOn fun _ hz ↦ p.aff_mem_target hz

/-- The image of a smaller closed ball is compact. -/
theorem isCompact_image {M : ℝ} (hM : M < p.r) : IsCompact (p.map '' closedBall 0 M) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (p.continuousOn_map.mono (closedBall_subset_ball hM))

/-- The image of the ball lies in the source of the chart. -/
theorem image_subset_source : p.map '' ball 0 p.r ⊆ (𝒜.e p.j).source := by
  rintro _ ⟨z, hz, rfl⟩
  exact p.map_mem_source hz

/-- The function of the patch vanishes off the image of the support. -/
theorem fn_eq_zero {h : Cn n → ℂ} {M : ℝ} (h0 : ∀ z, M < ‖z‖ → h z = 0) {y : X}
    (hy : y ∉ p.map '' closedBall 0 M) : p.fn h y = 0 := by
  unfold fn
  split_ifs with hc
  · refine h0 _ (not_le.1 fun hle ↦ hy ⟨p.coord y, mem_closedBall_zero_iff.2 hle, ?_⟩)
    simp [map, aff, coord, (𝒜.e p.j).left_inv hc.1]
  · rfl

variable [IsManifold 𝓘(ℝ, Cn n) ∞ X] [T2Space X]

/-- The function on `X` given by a smooth function of compact support is smooth. -/
theorem contMDiff_fn {h : Cn n → ℂ} (hh : ContDiff ℝ ∞ h) {M : ℝ} (hM : M < p.r)
    (h0 : ∀ z, M < ‖z‖ → h z = 0) : ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ, ℂ) ∞ (p.fn h) := by
  intro y
  by_cases hy : y ∈ p.map '' closedBall 0 M
  · obtain ⟨z, hz, rfl⟩ := hy
    have hz' : z ∈ ball (0 : Cn n) p.r := closedBall_subset_ball hM hz
    have hsrc := p.map_mem_source hz'
    have hW : IsOpen ((𝒜.e p.j).source ∩ 𝒜.e p.j ⁻¹' ((fun u ↦ p.A.symm (u - p.a)) ⁻¹'
        ball 0 p.r)) :=
      (𝒜.e p.j).isOpen_inter_preimage (isOpen_ball.preimage (by fun_prop))
    have hmem : p.map z ∈ (𝒜.e p.j).source ∩ 𝒜.e p.j ⁻¹' ((fun u ↦ p.A.symm (u - p.a)) ⁻¹'
        ball 0 p.r) := by
      refine ⟨hsrc, ?_⟩
      change p.coord (p.map z) ∈ ball 0 p.r
      rwa [p.coord_map hz']
    have heq : p.fn h =ᶠ[𝓝 (p.map z)] fun w ↦ h (p.A.symm (𝒜.e p.j w - p.a)) := by
      filter_upwards [hW.mem_nhds hmem] with w hw
      rw [fn, ite_eq_left]
      · rfl
      · exact ⟨hw.1, hw.2⟩
    have he : ContMDiffAt 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) ∞ (𝒜.e p.j) (p.map z) :=
      (contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, Cn n)) (n := ∞)
        (IsManifold.subset_maximalAtlas (𝒜.mem_atlas p.j))).contMDiffAt
        ((𝒜.e p.j).open_source.mem_nhds hsrc)
    have hg : ContDiff ℝ ∞ fun u ↦ h (p.A.symm (u - p.a)) :=
      hh.comp ((p.A.symm.contDiff.restrict_scalars ℝ).comp (contDiff_id.sub contDiff_const))
    exact (hg.contDiffAt.comp_contMDiffAt he).congr_of_eventuallyEq heq
  · have h1 : p.fn h =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [(p.isCompact_image hM).isClosed.isOpen_compl.mem_nhds hy] with w hw
      exact p.fn_eq_zero h0 hw
    exact contMDiffAt_const.congr_of_eventuallyEq h1

end Patch

end FM
