/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Gluing.Basic
public import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# One step of the gluing iteration

Local holomorphic functions `h l` in the charts of a good atlas are glued by a partition of unity
`χ` into a smooth section. Its distance to a given smooth section `g`, and its `∂̄`-energy, are
bounded by the sum of the local distances between `g` and the `h l`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {V : Measure X}

/-- The local functions of `g` are smooth on the trivializing sets. -/
abbrev HermitianLineBundle.IsSmooth (E : HermitianLineBundle n X) (g : E.ι → X → ℂ) : Prop :=
  ∀ i, ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ, ℂ) ∞ (g i) (E.U i)

namespace GoodAtlas

variable (𝒜 : GoodAtlas n X V)

/-! ## Smoothness in the charts -/

omit [BorelSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- The inverses of the charts are holomorphic. -/
theorem mdifferentiableOn_symm (j : Fin 𝒜.N) :
    MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ, Cn n) (𝒜.e j).symm (𝒜.e j).target :=
  (contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (n := ∞) (𝒜.mem_atlas j))).mdifferentiableOn (by simp)

omit [BorelSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- The charts are holomorphic. -/
theorem mdifferentiableOn_chart (j : Fin 𝒜.N) :
    MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ, Cn n) (𝒜.e j) (𝒜.e j).source :=
  (contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (n := ∞) (𝒜.mem_atlas j))).mdifferentiableOn (by simp)

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The charts are smooth. -/
theorem contMDiffOn_chart (j : Fin 𝒜.N) :
    ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) ∞ (𝒜.e j) (𝒜.e j).source :=
  contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (𝒜.mem_atlas j))

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- A smooth function on an open set is smooth in the coordinates. -/
theorem contDiffOn_comp_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F}
    {U : Set X} (hf : ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ, F) ∞ f U) (j : Fin 𝒜.N) :
    ContDiffOn ℝ ∞ (f ∘ (𝒜.e j).symm) ((𝒜.e j).target ∩ (𝒜.e j).symm ⁻¹' U) := by
  have h : ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) ∞ (𝒜.e j).symm (𝒜.e j).target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (𝒜.mem_atlas j))
  exact (hf.comp (h.mono inter_subset_left) inter_subset_right).contDiffOn

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- The coordinate domain of a frame is open. -/
theorem isOpen_coord {U : Set X} (hU : IsOpen U) (j : Fin 𝒜.N) :
    IsOpen ((𝒜.e j).target ∩ (𝒜.e j).symm ⁻¹' U) :=
  (𝒜.e j).isOpen_inter_preimage_symm hU

/-! ## The partition of unity -/

/-- The compact set of `X` that carries the `l`-th function of the partition of unity. -/
def core (l : Fin 𝒜.N) : Set X := (𝒜.e l).symm '' closedBall (𝒜.c l) (3 * 𝒜.ρ / 2)

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- The core lies in the source of the chart, and its coordinates in the ball. -/
theorem mem_core {l : Fin 𝒜.N} {x : X} (hx : x ∈ 𝒜.core l) :
    x ∈ (𝒜.e l).source ∧ 𝒜.e l x ∈ closedBall (𝒜.c l) (3 * 𝒜.ρ / 2) := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hzt := 𝒜.closedBall_subset_target l (by linarith [𝒜.ρ_pos]) hz
  exact ⟨(𝒜.e l).map_target hzt, by rwa [(𝒜.e l).right_inv hzt]⟩

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- The cores are compact. -/
theorem isCompact_core (l : Fin 𝒜.N) : IsCompact (𝒜.core l) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((𝒜.e l).continuousOn_symm.mono (𝒜.closedBall_subset_target l (by linarith [𝒜.ρ_pos])))

/-- A smooth partition of unity subordinate to the cores. -/
structure Partition where
  /-- The functions. -/
  χ : Fin 𝒜.N → X → ℝ
  /-- Smoothness. -/
  smooth : ∀ l, ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ) ∞ (χ l)
  /-- The functions are nonnegative. -/
  nonneg : ∀ l x, 0 ≤ χ l x
  /-- The functions are at most `1`. -/
  le_one : ∀ l x, χ l x ≤ 1
  /-- They add up to `1`. -/
  sum_eq : ∀ x, ∑ l, χ l x = 1
  /-- Each one is supported in its core. -/
  tsupport_subset : ∀ l, tsupport (χ l) ⊆ 𝒜.core l

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- Smooth partitions of unity exist. -/
theorem nonempty_partition : Nonempty 𝒜.Partition := by
  classical
  have hρ := 𝒜.ρ_pos
  have hb : ∀ l, ∃ b : ContDiffBump (𝒜.c l), b.rIn = 𝒜.ρ ∧ b.rOut = 3 * 𝒜.ρ / 2 := fun l ↦
    ⟨⟨𝒜.ρ, 3 * 𝒜.ρ / 2, hρ, by linarith⟩, rfl, rfl⟩
  choose b hbi hbo using hb
  set β : Fin 𝒜.N → X → ℝ := fun l ↦ (𝒜.e l).source.indicator fun x ↦ b l (𝒜.e l x) with hβ
  have hβc : ∀ l, ∀ x ∉ 𝒜.core l, β l x = 0 := fun l x hx ↦ by
    by_cases hs : x ∈ (𝒜.e l).source
    · rw [hβ]
      simp only [indicator_of_mem hs]
      refine (b l).zero_of_le_dist (le_of_not_gt fun h ↦ hx ?_)
      rw [hbo] at h
      exact ⟨𝒜.e l x, mem_closedBall.2 h.le, (𝒜.e l).left_inv hs⟩
    · exact indicator_of_notMem hs _
  have hβs : ∀ l, ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ) ∞ (β l) := fun l x ↦ by
    by_cases hx : x ∈ 𝒜.core l
    · have hs := (𝒜.mem_core hx).1
      have hn := (𝒜.e l).open_source.mem_nhds hs
      refine (((b l).contDiff.contMDiff.contMDiffAt).comp x
        ((𝒜.contMDiffOn_chart l).contMDiffAt hn)).congr_of_eventuallyEq ?_
      filter_upwards [hn] with y hy using indicator_of_mem hy _
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(𝒜.isCompact_core l).isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact hβc l y hy
  have hβ0 : ∀ l x, 0 ≤ β l x := fun l x ↦
    indicator_nonneg (fun _ _ ↦ (b l).nonneg) x
  set S : X → ℝ := fun x ↦ ∑ l, β l x
  have hS : ∀ x, 0 < S x := fun x ↦ by
    obtain ⟨j, hs, hj⟩ := 𝒜.cover x
    have h1 : β j x = 1 := by
      rw [hβ]
      simp only [indicator_of_mem hs]
      exact (b j).one_of_mem_closedBall (hbi j ▸ ball_subset_closedBall hj)
    exact zero_lt_one.trans_le (h1 ▸ Finset.single_le_sum (fun l _ ↦ hβ0 l x)
      (Finset.mem_univ j))
  have hSs : ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ) ∞ S := ContMDiff.sum fun l _ ↦ hβs l
  refine ⟨⟨fun l x ↦ β l x / S x, fun l x ↦ ?_, fun l x ↦ div_nonneg (hβ0 l x) (hS x).le,
    fun l x ↦ ?_, fun x ↦ ?_, fun l ↦ ?_⟩⟩
  · exact (hβs l x).div₀ (hSs x) (hS x).ne'
  · exact (div_le_one (hS x)).2 (Finset.single_le_sum (fun k _ ↦ hβ0 k x) (Finset.mem_univ l))
  · rw [← Finset.sum_div]
    exact div_self (hS x).ne'
  · refine closure_minimal (fun x hx ↦ ?_) (𝒜.isCompact_core l).isClosed
    by_contra h
    exact hx (by simp only [hβc l x h, zero_div])

/-! ## Gluing local functions -/

variable (E : HermitianLineBundle n X) (i : Fin 𝒜.N → E.ι)

/-- The hypothesis that the frame `i j` is defined on the whole chart `j`. -/
def IsAdapted : Prop := ∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ E.U (i j)

variable {𝒜 E i}

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- The core lies in the domain of the frame. -/
theorem IsAdapted.core_subset (h : 𝒜.IsAdapted E i) (l : Fin 𝒜.N) : 𝒜.core l ⊆ E.U (i l) :=
  (image_mono (closedBall_subset_closedBall (by linarith [𝒜.ρ_pos]))).trans (h l)

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- The balls of the chart lie in the coordinate domain of the frame. -/
theorem IsAdapted.closedBall_subset_coord (h : 𝒜.IsAdapted E i) (j : Fin 𝒜.N) {t : ℝ}
    (ht : t ≤ 4 * 𝒜.ρ) :
    closedBall (𝒜.c j) t ⊆ (𝒜.e j).target ∩ (𝒜.e j).symm ⁻¹' E.U (i j) := fun _ hz ↦
  ⟨𝒜.closedBall_subset_target j ht hz,
    h j (mem_image_of_mem _ (closedBall_subset_closedBall ht hz))⟩

variable (𝒜 E i)

/-- The section obtained by gluing the functions `h l` of the coordinates of the charts. -/
def glue (P : 𝒜.Partition) (h : Fin 𝒜.N → Cn n → ℂ) : E.ι → X → ℂ :=
  fun a x ↦ ∑ l, P.χ l x • (E.g a (i l) x * h l (𝒜.e l x))

variable {𝒜 E i} (P : 𝒜.Partition) (h : Fin 𝒜.N → Cn n → ℂ)

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- The glued functions satisfy the transformation rule. -/
theorem glue_eq_mul (hA : 𝒜.IsAdapted E i) (a b : E.ι) :
    ∀ x ∈ E.U a ∩ E.U b, 𝒜.glue E i P h a x = E.g a b x * 𝒜.glue E i P h b x := by
  intro x hx
  simp only [glue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : x ∈ tsupport (P.χ l)
  · have hxl : x ∈ E.U (i l) := hA.core_subset l (P.tsupport_subset l hl)
    rw [mul_smul_comm, ← mul_assoc, E.g_mul a b (i l) x ⟨hx, hxl⟩]
  · rw [image_eq_zero_of_notMem_tsupport hl, zero_smul, zero_smul, mul_zero]

omit [BorelSpace X] in
/-- The glued functions are smooth. -/
theorem contMDiffOn_glue (hA : 𝒜.IsAdapted E i) (hh : ∀ l, Differentiable ℂ (h l)) (a : E.ι) :
    ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ, ℂ) ∞ (𝒜.glue E i P h a) (E.U a) := by
  intro x hx
  refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.sum fun l _ ↦ ?_)
  by_cases hl : x ∈ tsupport (P.χ l)
  · have hxl : x ∈ E.U (i l) := hA.core_subset l (P.tsupport_subset l hl)
    have hxs := (𝒜.mem_core (P.tsupport_subset l hl)).1
    have hm : ContDiff ℝ ∞ fun p : ℂ × ℂ ↦ p.1 * p.2 := contDiff_mul
    refine (P.smooth l x).smul (hm.contMDiff.contMDiffAt.comp x (ContMDiffAt.prodMk_space ?_ ?_))
    · have hg : ContMDiffOn 𝓘(ℂ, Cn n) 𝓘(ℂ) ∞ (E.g a (i l)) (E.U a ∩ E.U (i l)) :=
        (E.mdifferentiableOn_g a (i l)).contMDiffOn ((E.isOpen_U a).inter (E.isOpen_U _))
      have hg' : ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ, ℂ) ∞ (E.g a (i l)) (E.U a ∩ E.U (i l)) := by
        simpa only [modelWithCornersSelf_restrictScalars] using
          ContMDiffOn.restrictScalars ℝ hg
      exact hg'.contMDiffAt (((E.isOpen_U a).inter (E.isOpen_U _)).mem_nhds ⟨hx, hxl⟩)
    · have hc : ContDiff ℝ ∞ (h l) :=
        ((hh l).contDiff_of_finiteDimensional (n := ∞)).restrict_scalars ℝ
      exact hc.contMDiff.contMDiffAt.comp x
        ((𝒜.contMDiffOn_chart l).contMDiffAt ((𝒜.e l).open_source.mem_nhds hxs))
  · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hl] with y hy
    simp only [hy, Pi.zero_apply, zero_smul]

omit [BorelSpace X] in
/-- The glued functions are compatible with the transition functions. -/
theorem isCompatible_glue (hA : 𝒜.IsAdapted E i) (hh : ∀ l, Differentiable ℂ (h l)) :
    E.IsCompatible (𝒜.glue E i P h) :=
  ⟨fun a ↦ (contMDiffOn_glue P h hA hh a).continuousOn, glue_eq_mul P h hA⟩

/-! ## The distance of the glued section to a given one -/

variable (𝒜 E i)

/-- The pointwise distance between `g` and `h l`, on the core of the chart `l`. -/
def defect (g : E.ι → X → ℂ) (h : Fin 𝒜.N → Cn n → ℂ) (l : Fin 𝒜.N) : X → ℝ :=
  (𝒜.core l).indicator fun x ↦ ‖h l (𝒜.e l x) - g (i l) x‖ * Real.exp (-E.φ (i l) x / 2)

/-- The distance between `g` and `h l` in the coordinates of the chart `l`, on the ball of radius
`2ρ`. -/
def localError (g : E.ι → X → ℂ) (h : Fin 𝒜.N → Cn n → ℂ) (l : Fin 𝒜.N) : ℝ≥0∞ :=
  ∫⁻ z in ball (𝒜.c l) (2 * 𝒜.ρ), ENNReal.ofReal
    (‖g (i l) ((𝒜.e l).symm z) - h l z‖ ^ 2 * Real.exp (-E.φ (i l) ((𝒜.e l).symm z)))

variable {𝒜 E i} {g : E.ι → X → ℂ}

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- The defect is nonnegative. -/
theorem defect_nonneg (l : Fin 𝒜.N) (x : X) : 0 ≤ 𝒜.defect E i g h l x :=
  indicator_nonneg (fun _ _ ↦ by positivity) x

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- The defect is measurable. -/
theorem measurable_defect (hA : 𝒜.IsAdapted E i) (hg : E.IsCompatible g)
    (hh : ∀ l, Differentiable ℂ (h l)) (l : Fin 𝒜.N) : Measurable (𝒜.defect E i g h l) := by
  classical
  have hc : ContinuousOn (fun x ↦ ‖h l (𝒜.e l x) - g (i l) x‖ * Real.exp (-E.φ (i l) x / 2))
      (𝒜.core l) := by
    have he : ContinuousOn (𝒜.e l) (𝒜.core l) :=
      (𝒜.e l).continuousOn.mono fun x hx ↦ (𝒜.mem_core hx).1
    refine (((hh l).continuous.comp_continuousOn he).sub
      ((hg.continuousOn (i l)).mono (hA.core_subset l))).norm.mul ?_
    exact Real.continuous_exp.comp_continuousOn
      (((E.contMDiffOn_φ (i l)).continuousOn.mono (hA.core_subset l)).neg.div_const 2)
  exact hc.measurable_piecewise (g := fun _ ↦ 0) continuousOn_const
    (𝒜.isCompact_core l).measurableSet

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- The square of the defect is bounded by the local error. -/
theorem lintegral_defect_sq_le (hA : 𝒜.IsAdapted E i) (hg : E.IsCompatible g)
    (hh : ∀ l, Differentiable ℂ (h l)) (l : Fin 𝒜.N) :
    ∫⁻ x, ENNReal.ofReal (𝒜.defect E i g h l x ^ 2) ∂V ≤
      ENNReal.ofReal 𝒜.A * 𝒜.localError E i g h l := by
  have hρ := 𝒜.ρ_pos
  set F : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (𝒜.defect E i g h l x ^ 2)
  have hF : Measurable F := ((measurable_defect h hA hg hh l).pow_const 2).ennreal_ofReal
  have hsupp : F.support ⊆ 𝒜.core l := fun x hx ↦ by
    by_contra h'
    exact hx (by simp [F, defect, indicator_of_notMem h'])
  rw [← setLIntegral_eq_of_support_subset hsupp]
  refine (𝒜.setLIntegral_image_le l measurableSet_closedBall
    (closedBall_subset_closedBall (by linarith)) hF).trans (mul_le_mul_right ?_ _)
  refine (setLIntegral_mono' measurableSet_closedBall fun z hz ↦ ?_).trans
    (lintegral_mono_set (closedBall_subset_ball (show 3 * 𝒜.ρ / 2 < 2 * 𝒜.ρ by linarith)))
  have hzt := 𝒜.closedBall_subset_target l (by linarith) hz
  have hzc : (𝒜.e l).symm z ∈ 𝒜.core l := mem_image_of_mem _ hz
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [defect, indicator_of_mem hzc, (𝒜.e l).right_inv hzt, mul_pow, sq (Real.exp _),
    ← Real.exp_add, norm_sub_rev]
  ring_nf

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- Where `χ l` does not vanish, the term `l` of the glued section differs from `g` by the
defect. -/
theorem norm_term_le (hA : 𝒜.IsAdapted E i) (hg : E.IsCompatible g) {a : E.ι} {x : X}
    (hx : x ∈ E.U a) {l : Fin 𝒜.N} (hl : x ∈ tsupport (P.χ l)) :
    ‖E.g a (i l) x * h l (𝒜.e l x) - g a x‖ * Real.exp (-E.φ a x / 2) =
      𝒜.defect E i g h l x := by
  have hxc := P.tsupport_subset l hl
  have hxl : x ∈ E.U (i l) := hA.core_subset l hxc
  rw [defect, indicator_of_mem hxc, hg.eq_mul a (i l) x ⟨hx, hxl⟩, ← mul_sub, norm_mul,
    ← E.norm_g_mul_exp ⟨hx, hxl⟩]
  ring

omit [BorelSpace X] in
/-- The pointwise distance between the glued section and `g`. -/
theorem norm_val_glue_sub_le (hA : 𝒜.IsAdapted E i) (hg : E.IsCompatible g)
    (hh : ∀ l, Differentiable ℂ (h l)) (x : X) :
    ‖E.val (𝒜.glue E i P h - g) x‖ ≤ ∑ l, 𝒜.defect E i g h l x := by
  obtain ⟨a, ha⟩ := E.exists_mem_U x
  rw [E.norm_val_eq ((isCompatible_glue P h hA hh).sub hg) ha]
  have hsum : (𝒜.glue E i P h - g) a x =
      ∑ l, P.χ l x • (E.g a (i l) x * h l (𝒜.e l x) - g a x) := by
    simp only [Pi.sub_apply, glue, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      P.sum_eq, one_smul]
  rw [hsum]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (P.nonneg l x), mul_assoc]
  by_cases hl : x ∈ tsupport (P.χ l)
  · rw [norm_term_le P h hA hg ha hl]
    exact mul_le_of_le_one_left (defect_nonneg h l x) (P.le_one l x)
  · rw [image_eq_zero_of_notMem_tsupport hl, zero_mul]
    exact defect_nonneg h l x

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- The square of a sum of defects. -/
theorem ofReal_sum_defect_sq_le (x : X) :
    ENNReal.ofReal ((∑ l, 𝒜.defect E i g h l x) ^ 2) ≤
      𝒜.N * ∑ l, ENNReal.ofReal (𝒜.defect E i g h l x ^ 2) := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun l ↦ 𝒜.defect E i g h l x)

/-- The `L²` distance between the glued section and `g`. -/
theorem lintegral_glue_sub_le (hA : 𝒜.IsAdapted E i) (hg : E.IsCompatible g)
    (hh : ∀ l, Differentiable ℂ (h l)) :
    ∫⁻ x, ENNReal.ofReal (‖E.val (𝒜.glue E i P h - g) x‖ ^ 2) ∂V ≤
      𝒜.N * (ENNReal.ofReal 𝒜.A * ∑ l, 𝒜.localError E i g h l) := by
  have hm : ∀ l, Measurable fun x ↦ ENNReal.ofReal (𝒜.defect E i g h l x ^ 2) := fun l ↦
    ((measurable_defect h hA hg hh l).pow_const 2).ennreal_ofReal
  refine (lintegral_mono (g := fun x ↦
    (𝒜.N : ℝ≥0∞) * ∑ l, ENNReal.ofReal (𝒜.defect E i g h l x ^ 2)) fun x ↦ ?_).trans ?_
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (ofReal_sum_defect_sq_le h x)
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_val_glue_sub_le P h hA hg hh x) 2
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun l _ ↦ hm l),
    lintegral_finsetSum _ fun l _ ↦ hm l, Finset.mul_sum (a := ENNReal.ofReal 𝒜.A)]
  exact mul_le_mul_right (Finset.sum_le_sum fun l _ ↦ lintegral_defect_sq_le h hA hg hh l) _

/-! ## The `∂̄`-energy of the glued section -/

variable (𝒜 E i) in
/-- The `∂̄`-energy, as a lower Lebesgue integral. -/
def lenergy (g : E.ι → X → ℂ) : ℝ≥0∞ :=
  ∑ j, ∫⁻ z in ball (𝒜.c j) (3 * 𝒜.ρ), ENNReal.ofReal
    (‖conjWirtingerDeriv (g (i j) ∘ (𝒜.e j).symm) z‖ ^ 2 * Real.exp (-E.φ (i j) ((𝒜.e j).symm z)))

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The functions of the partition of unity are smooth in the coordinates. -/
theorem contDiffOn_partition (j l : Fin 𝒜.N) :
    ContDiffOn ℝ ∞ (fun z ↦ (P.χ l ((𝒜.e j).symm z) : ℂ)) (𝒜.e j).target := by
  have h := 𝒜.contDiffOn_comp_symm (U := univ) (P.smooth l).contMDiffOn j
  rw [preimage_univ, inter_univ] at h
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn h

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The `∂̄`-derivatives of the partition of unity are bounded. -/
theorem exists_bound_dbar_partition : ∃ M : ℝ, 0 ≤ M ∧ ∀ j l,
    ∀ z ∈ closedBall (𝒜.c j) (3 * 𝒜.ρ),
      ‖conjWirtingerDeriv (fun w ↦ (P.χ l ((𝒜.e j).symm w) : ℂ)) z‖ ≤ M := by
  have h : ∀ p : Fin 𝒜.N × Fin 𝒜.N, ∃ M : ℝ, ∀ z ∈ closedBall (𝒜.c p.1) (3 * 𝒜.ρ),
      ‖conjWirtingerDeriv (fun w ↦ (P.χ p.2 ((𝒜.e p.1).symm w) : ℂ)) z‖ ≤ M := fun p ↦ by
    have hsub := 𝒜.closedBall_subset_target p.1
      (show 3 * 𝒜.ρ ≤ 4 * 𝒜.ρ by linarith [𝒜.ρ_pos])
    set f : Cn n → ℂ := fun w ↦ (P.χ p.2 ((𝒜.e p.1).symm w) : ℂ)
    have hf : ContinuousOn (fderiv ℝ f) (𝒜.e p.1).target :=
      (contDiffOn_partition P p.1 p.2).continuousOn_fderiv_of_isOpen (𝒜.e p.1).open_target
        (by simp)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (𝒜.c p.1) (3 * 𝒜.ρ)).exists_bound_of_continuousOn
      (hf.mono hsub)
    refine ⟨C, fun z hz ↦ ?_⟩
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z hz)
    refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun v ↦ ?_
    refine (norm_conjWirtingerDeriv_apply_le _ _ v).trans ?_
    exact mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg v)
  choose M hM using h
  refine ⟨∑ p, |M p|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun j l z hz ↦ ?_⟩
  exact (hM (j, l) z hz).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun p ↦ |M p|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ (j, l))))

omit [BorelSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- The transported function `h l` is holomorphic in the coordinates of the chart `j`. -/
theorem differentiableAt_term (hh : ∀ l, Differentiable ℂ (h l)) {a b : E.ι} {j l : Fin 𝒜.N}
    {z : Cn n} (hz : z ∈ (𝒜.e j).target) (hab : (𝒜.e j).symm z ∈ E.U a ∩ E.U b)
    (hs : (𝒜.e j).symm z ∈ (𝒜.e l).source) :
    DifferentiableAt ℂ
      (fun w ↦ E.g a b ((𝒜.e j).symm w) * h l (𝒜.e l ((𝒜.e j).symm w))) z := by
  have hsymm : MDifferentiableAt 𝓘(ℂ, Cn n) 𝓘(ℂ, Cn n) (𝒜.e j).symm z :=
    (𝒜.mdifferentiableOn_symm j).mdifferentiableAt ((𝒜.e j).open_target.mem_nhds hz)
  have hg : MDifferentiableAt 𝓘(ℂ, Cn n) 𝓘(ℂ) (E.g a b) ((𝒜.e j).symm z) :=
    (E.mdifferentiableOn_g a b).mdifferentiableAt
      (((E.isOpen_U a).inter (E.isOpen_U b)).mem_nhds hab)
  have he : MDifferentiableAt 𝓘(ℂ, Cn n) 𝓘(ℂ, Cn n) (𝒜.e l) ((𝒜.e j).symm z) :=
    (𝒜.mdifferentiableOn_chart l).mdifferentiableAt ((𝒜.e l).open_source.mem_nhds hs)
  have h1 := mdifferentiableAt_iff_differentiableAt.1 (hg.comp z hsymm)
  have h2 := mdifferentiableAt_iff_differentiableAt.1 (he.comp z hsymm)
  exact h1.mul ((hh l _).comp z h2)

open Classical in
omit [BorelSpace X] in
/-- The `∂̄`-derivative of the glued section in the coordinates of the chart `j`. -/
theorem conjWirtingerDeriv_glue (hA : 𝒜.IsAdapted E i) (hg : E.IsSmooth g)
    (hh : ∀ l, Differentiable ℂ (h l)) (j : Fin 𝒜.N) {z : Cn n} (hz : z ∈ (𝒜.e j).target)
    (hza : (𝒜.e j).symm z ∈ E.U (i j)) :
    conjWirtingerDeriv (𝒜.glue E i P h (i j) ∘ (𝒜.e j).symm) z =
      ∑ l ∈ Finset.univ.filter fun l ↦ (𝒜.e j).symm z ∈ tsupport (P.χ l),
        (E.g (i j) (i l) ((𝒜.e j).symm z) * h l (𝒜.e l ((𝒜.e j).symm z)) -
          g (i j) ((𝒜.e j).symm z)) •
          conjWirtingerDeriv (fun w ↦ (P.χ l ((𝒜.e j).symm w) : ℂ)) z := by
  classical
  set x := (𝒜.e j).symm z
  set s := Finset.univ.filter fun l ↦ x ∈ tsupport (P.χ l)
  set c : Fin 𝒜.N → Cn n → ℂ := fun l w ↦ (P.χ l ((𝒜.e j).symm w) : ℂ)
  set H : Fin 𝒜.N → Cn n → ℂ :=
    fun l w ↦ E.g (i j) (i l) ((𝒜.e j).symm w) * h l (𝒜.e l ((𝒜.e j).symm w))
  set G : Cn n → ℂ := g (i j) ∘ (𝒜.e j).symm
  have hcont : ContinuousAt (𝒜.e j).symm z := (𝒜.e j).continuousAt_symm hz
  have hc : ∀ l, DifferentiableAt ℝ (c l) z := fun l ↦
    ((contDiffOn_partition P j l).contDiffAt ((𝒜.e j).open_target.mem_nhds hz)).differentiableAt
      (by simp)
  have hH : ∀ l ∈ s, DifferentiableAt ℂ (H l) z := fun l hl ↦ by
    have hl' := P.tsupport_subset l (Finset.mem_filter.1 hl).2
    exact differentiableAt_term h hh hz ⟨hza, hA.core_subset l hl'⟩ (𝒜.mem_core hl').1
  have hG : DifferentiableAt ℝ G z :=
    ((𝒜.contDiffOn_comp_symm (hg (i j)) j).contDiffAt
      ((𝒜.isOpen_coord (E.isOpen_U _) j).mem_nhds ⟨hz, hza⟩)).differentiableAt (by simp)
  have hzero : ∀ᶠ w in 𝓝 z, ∀ l ∉ s, P.χ l ((𝒜.e j).symm w) = 0 := by
    refine eventually_all.2 fun l ↦ ?_
    by_cases hl : l ∈ s
    · exact Eventually.of_forall fun _ h' ↦ (h' hl).elim
    have hl' : x ∉ tsupport (P.χ l) := fun h' ↦
      hl (Finset.mem_filter.2 ⟨Finset.mem_univ l, h'⟩)
    filter_upwards [hcont.eventually (notMem_tsupport_iff_eventuallyEq.1 hl')] with w hw _
    exact hw
  have hsum : ∀ᶠ w in 𝓝 z, ∑ l ∈ s, c l w = 1 := by
    filter_upwards [hzero] with w hw
    have h1 : ∑ l ∈ s, P.χ l ((𝒜.e j).symm w) = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ s) fun l _ hl ↦ hw l hl]
      exact P.sum_eq _
    simp only [c, ← Complex.ofReal_sum, h1, Complex.ofReal_one]
  have heq : 𝒜.glue E i P h (i j) ∘ (𝒜.e j).symm =ᶠ[𝓝 z]
      fun w ↦ G w + ∑ l ∈ s, c l w * (H l w - G w) := by
    filter_upwards [hzero, hsum] with w hw hw1
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul,
      add_sub_cancel, Function.comp_apply, glue]
    rw [← Finset.sum_subset (Finset.subset_univ s) fun l _ hl ↦ by rw [hw l hl, zero_smul]]
    exact Finset.sum_congr rfl fun l _ ↦ Complex.real_smul
  have hd : ∀ l ∈ s, DifferentiableAt ℝ (fun w ↦ H l w - G w) z := fun l hl ↦
    ((hH l hl).restrictScalars ℝ).sub hG
  have hp : ∀ l ∈ s, DifferentiableAt ℝ (fun w ↦ c l w * (H l w - G w)) z := fun l hl ↦
    (hc l).mul (hd l hl)
  have hterm : ∀ l ∈ s, conjWirtingerDeriv (fun w ↦ c l w * (H l w - G w)) z =
      (H l z - G z) • conjWirtingerDeriv (c l) z - c l z • conjWirtingerDeriv G z := fun l hl ↦ by
    rw [conjWirtingerDeriv_fun_mul (hc l) (hd l hl),
      conjWirtingerDeriv_fun_sub ((hH l hl).restrictScalars ℝ) hG,
      (hH l hl).conjWirtingerDeriv_eq_zero, zero_sub, smul_neg, add_comm, ← sub_eq_add_neg]
  rw [heq.conjWirtingerDeriv_eq, conjWirtingerDeriv_fun_add hG (DifferentiableAt.fun_sum hp),
    conjWirtingerDeriv_fun_sum hp, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    ← Finset.sum_smul, hsum.self_of_nhds, one_smul, add_sub_cancel]
  rfl

omit [BorelSpace X] in
/-- The pointwise bound for the `∂̄`-derivative of the glued section. -/
theorem norm_dbar_glue_le (hA : 𝒜.IsAdapted E i) (hg : E.IsSmooth g)
    (hgc : E.IsCompatible g) (hh : ∀ l, Differentiable ℂ (h l)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ j l, ∀ z ∈ closedBall (𝒜.c j) (3 * 𝒜.ρ),
      ‖conjWirtingerDeriv (fun w ↦ (P.χ l ((𝒜.e j).symm w) : ℂ)) z‖ ≤ M)
    (j : Fin 𝒜.N) {z : Cn n} (hz : z ∈ closedBall (𝒜.c j) (3 * 𝒜.ρ)) :
    ‖conjWirtingerDeriv (𝒜.glue E i P h (i j) ∘ (𝒜.e j).symm) z‖ *
        Real.exp (-E.φ (i j) ((𝒜.e j).symm z) / 2) ≤
      M * ∑ l, 𝒜.defect E i g h l ((𝒜.e j).symm z) := by
  classical
  have hzc := hA.closedBall_subset_coord j
    (show 3 * 𝒜.ρ ≤ 4 * 𝒜.ρ by linarith [𝒜.ρ_pos]) hz
  rw [conjWirtingerDeriv_glue P h hA hg hh j hzc.1 hzc.2]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_nonneg _)).trans ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_le_sum fun l hl ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun l _ _ ↦ mul_nonneg hM0 (defect_nonneg h l _))
  have hd := norm_term_le P h hA hgc hzc.2 (Finset.mem_filter.1 hl).2
  rw [norm_smul, ← hd]
  refine le_of_eq_of_le (by ring : _ = ‖conjWirtingerDeriv
    (fun w ↦ (P.χ l ((𝒜.e j).symm w) : ℂ)) z‖ * (‖E.g (i j) (i l) ((𝒜.e j).symm z) *
      h l (𝒜.e l ((𝒜.e j).symm z)) - g (i j) ((𝒜.e j).symm z)‖ *
        Real.exp (-E.φ (i j) ((𝒜.e j).symm z) / 2))) ?_
  exact mul_le_mul_of_nonneg_right (hM j l z hz) (by positivity)

/-- The `∂̄`-energy of the glued section. -/
theorem lenergy_glue_le (hA : 𝒜.IsAdapted E i) (hg : E.IsSmooth g) (hgc : E.IsCompatible g)
    (hh : ∀ l, Differentiable ℂ (h l)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ j l, ∀ z ∈ closedBall (𝒜.c j) (3 * 𝒜.ρ),
      ‖conjWirtingerDeriv (fun w ↦ (P.χ l ((𝒜.e j).symm w) : ℂ)) z‖ ≤ M) :
    𝒜.lenergy E i (𝒜.glue E i P h) ≤
      (𝒜.N : ℝ≥0∞) ^ 2 * ENNReal.ofReal (M ^ 2) * ENNReal.ofReal 𝒜.A ^ 2 *
        ∑ l, 𝒜.localError E i g h l := by
  have hρ := 𝒜.ρ_pos
  have hm : ∀ l, Measurable fun x ↦ ENNReal.ofReal (𝒜.defect E i g h l x ^ 2) := fun l ↦
    ((measurable_defect h hA hgc hh l).pow_const 2).ennreal_ofReal
  set F : X → ℝ≥0∞ := fun x ↦ ∑ l, ENNReal.ofReal (𝒜.defect E i g h l x ^ 2)
  have hF : Measurable F := Finset.measurable_fun_sum _ fun l _ ↦ hm l
  set C : ℝ≥0∞ := ENNReal.ofReal (M ^ 2) * 𝒜.N
  have hC : C ≠ (⊤ : ℝ≥0∞) := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
  have hFint : ∫⁻ x, F x ∂V ≤ ENNReal.ofReal 𝒜.A * ∑ l, 𝒜.localError E i g h l := by
    rw [lintegral_finsetSum _ fun l _ ↦ hm l, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ ↦ lintegral_defect_sq_le h hA hgc hh l
  have hj : ∀ j, ∫⁻ z in ball (𝒜.c j) (3 * 𝒜.ρ), ENNReal.ofReal
      (‖conjWirtingerDeriv (𝒜.glue E i P h (i j) ∘ (𝒜.e j).symm) z‖ ^ 2 *
        Real.exp (-E.φ (i j) ((𝒜.e j).symm z))) ≤
      C * (ENNReal.ofReal 𝒜.A * (ENNReal.ofReal 𝒜.A * ∑ l, 𝒜.localError E i g h l)) := by
    intro j
    refine (setLIntegral_mono' (g := fun z ↦ C * F ((𝒜.e j).symm z)) measurableSet_ball
      fun z hz ↦ ?_).trans ?_
    · have h1 := norm_dbar_glue_le P h hA hg hgc hh hM0 hM j (ball_subset_closedBall hz)
      have h2 := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) h1 2
      rw [mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves] at h2
      refine (ENNReal.ofReal_le_ofReal h2).trans ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
      exact mul_le_mul_right (ofReal_sum_defect_sq_le h _) _
    rw [lintegral_const_mul' _ _ hC]
    refine mul_le_mul_right ?_ _
    refine (𝒜.setLIntegral_coord_le j measurableSet_ball
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hF).trans ?_
    exact mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans hFint) _
  refine (Finset.sum_le_sum fun j _ ↦ hj j).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [C]
  ring

end GoodAtlas

end FM
