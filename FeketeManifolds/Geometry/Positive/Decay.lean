/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Kernel
public import FeketeManifolds.Geometry.Gluing
public import FeketeManifolds.Geometry.Positive.Energy
public import FeketeManifolds.Geometry.Positive.Approx
public import FeketeManifolds.Geometry.Positive.Levi
public import FeketeManifolds.Geometry.Positive.PeakFn
public import FeketeManifolds.Geometry.Positive.Weight
public import FeketeManifolds.Geometry.Regular
public import FeketeManifolds.Geometry.Volume

/-!
# The off-diagonal decay of the Bergman kernel

The estimate (9) of the paper, by a twisted weight: with `τ = ε √(1 + k |Φ - Φ(y)|²)`, the
difference between a peak section at `y` and a multiple of the kernel is orthogonal to the
holomorphic sections, hence it is small in `L²(e^τ)` by the gluing theorem for the metric
`k φ + τ`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ}

/-- The derivative of a smooth function is bounded on a compact set. -/
theorem exists_bound_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Cn n → F} {U K : Set (Cn n)} (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) : ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ K, ‖fderiv ℝ f z‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU)
  exact ⟨max 1 M, le_max_left _ _, fun z hz ↦ (hM z hz).trans (le_max_right _ _)⟩

/-- The first two derivatives of a smooth function are bounded on a compact set. -/
theorem exists_bound_fderiv_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Cn n → F} {U K : Set (Cn n)} (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ K, ‖fderiv ℝ f z‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M := by
  obtain ⟨M₁, hM₁, h1⟩ := exists_bound_fderiv hf hU hK hKU
  obtain ⟨M₂, -, h2⟩ := exists_bound_fderiv
    (hf.fderiv_of_isOpen (m := ∞) hU (by simp)) hU hK hKU
  exact ⟨max M₁ M₂, hM₁.trans (le_max_left _ _), fun z hz ↦
    ⟨(h1 z hz).trans (le_max_left _ _), (h2 z hz).trans (le_max_right _ _)⟩⟩

variable {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X]

/-- The value of a section at a point, in any frame there: up to a number of modulus one, which
does not depend on the section. -/
theorem HermitianLineBundle.exists_val_eq_unit_mul (E : HermitianLineBundle n X) {i : E.ι}
    {y : X} (hy : y ∈ E.U i) : ∃ μ : ℂ, ‖μ‖ = 1 ∧ ∀ s : E.ι → X → ℂ,
      (∀ l m, ∀ x ∈ E.U l ∩ E.U m, s l x = E.g l m x * s m x) →
        E.val s y = μ * (s i y * Real.exp (-E.φ i y / 2)) := by
  set t := E.extendFrame i (fun _ ↦ 1)
  have htr : ∀ l m, ∀ x ∈ E.U l ∩ E.U m, t l x = E.g l m x * t m x := fun l m x hx ↦
    E.extendFrame_trans l m x hx
  set μ : ℂ := E.val t y * Real.exp (E.φ i y / 2) with hμ
  have hti : t i y = 1 := E.extendFrame_self hy
  refine ⟨μ, ?_, fun s hs ↦ ?_⟩
  · rw [hμ, norm_mul, E.norm_val_of_trans htr hy, hti, norm_one, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hj : y ∈ E.U (E.idx y) := (E.exists_mem_U y).choose_spec
  have h1 : E.val s y = s i y * E.val t y := by
    change s (E.idx y) y * Real.exp (-E.φ (E.idx y) y / 2) =
      s i y * (t (E.idx y) y * Real.exp (-E.φ (E.idx y) y / 2))
    rw [hs (E.idx y) i y ⟨hj, hy⟩, htr (E.idx y) i y ⟨hj, hy⟩, hti]
    ring
  have h2 : (Real.exp (E.φ i y / 2) : ℂ) * Real.exp (-E.φ i y / 2) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show E.φ i y / 2 + -E.φ i y / 2 = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  rw [h1, hμ]
  linear_combination -(s i y * E.val t y) * h2

variable [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

/-- The data of the proof of the decay of the kernel: an atlas with frames, the embedding of `X`
and the bounds in the charts. -/
structure DecayData (L : HermitianLineBundle n X) (V : Measure X) where
  /-- The atlas. -/
  𝒜 : GoodAtlas n X V
  /-- The frames of the atlas. -/
  i : Fin 𝒜.N → L.ι
  image_subset : ∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ L.U (i j)
  /-- The dimension of the target of the embedding is `𝒜.N` times `2 n + 1`. -/
  Φ : X → PiLp 2 fun _ : Fin 𝒜.N ↦ WithLp 2 (ℝ × Cn n)
  smooth_Φ : ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ, PiLp 2 fun _ : Fin 𝒜.N ↦ WithLp 2 (ℝ × Cn n)) ∞ Φ
  /-- The constant of the lower bound of `|Φ x - Φ y|`. -/
  c : ℝ
  c_pos : 0 < c
  le_Φ : ∀ x y, c * dist x y ≤ ‖Φ x - Φ y‖
  /-- The lower bound of the Levi form of the weight. -/
  a₀ : ℝ
  a₀_pos : 0 < a₀
  le_levi : ∀ (i' : L.ι) (j : Fin 𝒜.N), ∀ z ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ),
    (𝒜.e j).symm z ∈ L.U i' → ∀ v, a₀ * ‖v‖ ^ 2 ≤ levi (L.φ i' ∘ (𝒜.e j).symm) z v
  /-- The bound of the derivatives. -/
  M : ℝ
  one_le_M : 1 ≤ M
  norm_Φ : ∀ j, ∀ z ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ),
    ‖fderiv ℝ (Φ ∘ (𝒜.e j).symm) z‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ (Φ ∘ (𝒜.e j).symm)) z‖ ≤ M
  norm_hess : ∀ j, ∀ z ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ),
    ‖fderiv ℝ (fderiv ℝ (L.φ (i j) ∘ (𝒜.e j).symm)) z‖ ≤ M
  norm_w : ∀ j, ∀ z ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ), ‖fderiv ℝ (𝒜.w j) z‖ ≤ M
  /-- The bound of `|Φ x - Φ y|`. -/
  R : ℝ
  R_pos : 0 ≤ R
  norm_sub_le : ∀ x y, ‖Φ x - Φ y‖ ≤ R

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- A smooth function on `X` is smooth in the charts of a good atlas. -/
private theorem contDiffOn_comp_chart [IsManifold 𝓘(ℝ, Cn n) ∞ X] (𝒜 : GoodAtlas n X V)
    (j : Fin 𝒜.N) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F}
    (hf : ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ, F) ∞ f) :
    ContDiffOn ℝ ∞ (f ∘ (𝒜.e j).symm) (𝒜.e j).target := by
  refine contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn ?_)
  exact contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, Cn n)) (n := ∞)
    (IsManifold.subset_maximalAtlas (𝒜.mem_atlas j))

/-- The data for the decay of the kernel exist. -/
theorem exists_decayData (hV : IsVolume n V) {L : HermitianLineBundle n X}
    (hL : L.IsPositive) : Nonempty (DecayData L V) := by
  have := hV.isFiniteMeasure
  obtain ⟨𝒜, i, hi⟩ := exists_goodAtlas hV L.isOpen_U L.exists_mem_U
  obtain ⟨Φ, hΦ, c, hc, hle⟩ := exists_embedding 𝒜
  obtain ⟨a₀, ha₀, hlev⟩ := HermitianLineBundle.IsPositive.exists_levi_lower (hE := hL) (hi := hi)
  have h1 : ∀ j, ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ),
      ‖fderiv ℝ (Φ ∘ (𝒜.e j).symm) z‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ (Φ ∘ (𝒜.e j).symm)) z‖ ≤ M :=
    fun j ↦ exists_bound_fderiv_two (contDiffOn_comp_chart 𝒜 j hΦ) (𝒜.e j).open_target
      (isCompact_closedBall _ _) (𝒜.closedBall_subset j)
  have h2 : ∀ j, ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ),
      ‖fderiv ℝ (L.φ (i j) ∘ (𝒜.e j).symm) z‖ ≤ M ∧
        ‖fderiv ℝ (fderiv ℝ (L.φ (i j) ∘ (𝒜.e j).symm)) z‖ ≤ M := fun j ↦ by
    refine exists_bound_fderiv_two (L.contDiffOn_weight (i j) (𝒜.mem_atlas j))
      ((𝒜.e j).isOpen_inter_preimage_symm (L.isOpen_U _)) (isCompact_closedBall _ _)
      fun z hz ↦ ⟨𝒜.closedBall_subset j hz, hi j ⟨z, hz, rfl⟩⟩
  have h3 : ∀ j, ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ),
      ‖fderiv ℝ (𝒜.w j) z‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ (𝒜.w j)) z‖ ≤ M :=
    fun j ↦ exists_bound_fderiv_two (𝒜.contDiffOn_w j) (𝒜.e j).open_target
      (isCompact_closedBall _ _) (𝒜.closedBall_subset j)
  choose M₁ hM₁ h1 using h1
  choose M₂ hM₂ h2 using h2
  choose M₃ hM₃ h3 using h3
  set M := 1 + ∑ j, (M₁ j + M₂ j + M₃ j)
  have hpos : ∀ j, 0 ≤ M₁ j + M₂ j + M₃ j := fun j ↦ by
    linarith [hM₁ j, hM₂ j, hM₃ j]
  have hMj : ∀ j, M₁ j ≤ M ∧ M₂ j ≤ M ∧ M₃ j ≤ M := fun j ↦ by
    have h := Finset.single_le_sum (fun l _ ↦ hpos l) (Finset.mem_univ j)
    refine ⟨?_, ?_, ?_⟩ <;> linarith [hM₁ j, hM₂ j, hM₃ j]
  have hΦc : Continuous Φ := hΦ.continuous
  obtain ⟨R, hR⟩ := (isCompact_univ.prod isCompact_univ).exists_bound_of_continuousOn
    (f := fun p : X × X ↦ Φ p.1 - Φ p.2)
    ((hΦc.comp continuous_fst).sub (hΦc.comp continuous_snd)).continuousOn
  refine ⟨⟨𝒜, i, hi, Φ, hΦ, c, hc, hle, a₀, ha₀, hlev, M,
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hpos j),
    fun j z hz ↦ ⟨(h1 j z hz).1.trans (hMj j).1, (h1 j z hz).2.trans (hMj j).1⟩,
    fun j z hz ↦ (h2 j z hz).2.trans (hMj j).2.1,
    fun j z hz ↦ (h3 j z hz).1.trans (hMj j).2.2, max R 0, le_max_right _ _,
    fun x y ↦ (hR (x, y) ⟨mem_univ _, mem_univ _⟩).trans (le_max_left _ _)⟩⟩

namespace DecayData

variable {L : HermitianLineBundle n X} (D : DecayData L V)

/-- The twisting function `ε √(1 + k |Φ x - Φ y|²)`. -/
def τ (ε : ℝ) (k : ℕ) (y x : X) : ℝ := ε * √(1 + k * ‖D.Φ x - D.Φ y‖ ^ 2)

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [BorelSpace X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The twisting function is smooth. -/
theorem contMDiff_τ (ε : ℝ) (k : ℕ) (y : X) : ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ) ∞ (D.τ ε k y) := by
  have h : ContDiff ℝ ∞ fun u : PiLp 2 (fun _ : Fin D.𝒜.N ↦ WithLp 2 (ℝ × Cn n)) ↦
      ε * √(1 + k * ‖u - D.Φ y‖ ^ 2) := by
    refine contDiff_const.mul ((contDiff_const.add (contDiff_const.mul
      ((contDiff_id.sub contDiff_const).norm_sq ℝ))).sqrt fun u ↦ ?_)
    positivity
  exact h.comp_contMDiff D.smooth_Φ

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The derivatives of the twisting function in the charts. -/
theorem abs_hess_τ_le {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) (y : X) (j : Fin D.𝒜.N) {z : Cn n}
    (hz : z ∈ closedBall (D.𝒜.c j) (4 * D.𝒜.ρ)) :
    ContDiffAt ℝ 2 (D.τ ε k y ∘ (D.𝒜.e j).symm) z ∧
      ‖fderiv ℝ (D.τ ε k y ∘ (D.𝒜.e j).symm) z‖ ≤ ε * (√k * D.M) ∧
      ∀ v, |fderiv ℝ (fderiv ℝ (D.τ ε k y ∘ (D.𝒜.e j).symm)) z v v| ≤
        ε * (k * (2 * D.M ^ 2 + D.R * D.M) * ‖v‖ ^ 2) := by
  have hzt := D.𝒜.closedBall_subset j hz
  set U : Cn n → _ := fun w ↦ D.Φ ((D.𝒜.e j).symm w) - D.Φ y
  have hUs : ContDiffOn ℝ ∞ U (D.𝒜.e j).target :=
    (contDiffOn_comp_chart D.𝒜 j D.smooth_Φ).sub contDiffOn_const
  have hU2 : ContDiffAt ℝ 2 U z :=
    (hUs.contDiffAt ((D.𝒜.e j).open_target.mem_nhds hzt)).of_le (WithTop.coe_le_coe.2 le_top)
  have h1 : fderiv ℝ U = fderiv ℝ (D.Φ ∘ (D.𝒜.e j).symm) := by
    funext w
    exact fderiv_sub_const (D.Φ y)
  obtain ⟨hb1, hb2⟩ := abs_hess_sqrt_le (k := k) (L := D.M) (L₂ := D.M) (R := D.R)
    (Nat.cast_nonneg k) hU2 (h1 ▸ (D.norm_Φ j z hz).1) (h1 ▸ (D.norm_Φ j z hz).2)
    (D.norm_sub_le _ _)
  set S : Cn n → ℝ := fun w ↦ √(1 + k * ‖U w‖ ^ 2)
  have hS2 : ContDiffAt ℝ 2 S z := by
    refine (contDiffAt_const.add (contDiffAt_const.mul (hU2.norm_sq ℝ))).sqrt ?_
    positivity
  have heq : D.τ ε k y ∘ (D.𝒜.e j).symm = fun w ↦ ε * S w := rfl
  have hd : fderiv ℝ (fun w ↦ ε * S w) =ᶠ[𝓝 z] fun w ↦ ε • fderiv ℝ S w := by
    filter_upwards [hS2.eventually (by simp)] with w hw
    exact fderiv_const_mul (hw.differentiableAt two_ne_zero) ε
  have hS1 : DifferentiableAt ℝ (fderiv ℝ S) z :=
    (hS2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [heq]
  refine ⟨contDiffAt_const.mul hS2, ?_, fun v ↦ ?_⟩
  · rw [hd.eq_of_nhds, norm_smul, Real.norm_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left hb1 hε
  · rw [hd.fderiv_eq, show (fun w ↦ ε • fderiv ℝ S w) = ε • fderiv ℝ S from rfl,
      fderiv_const_smul hS1, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, abs_mul, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left (hb2 v) hε

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The Levi form of the twisted weight is large for a small `ε`. -/
theorem le_levi_twist {ε : ℝ} (hε : 0 ≤ ε) (hεM : ε * (2 * D.M ^ 2 + D.R * D.M) ≤ D.a₀)
    (k : ℕ) (y : X) (j : Fin D.𝒜.N) {z : Cn n}
    (hz : z ∈ closedBall (D.𝒜.c j) (4 * D.𝒜.ρ)) (v : Cn n) :
    D.a₀ / 2 * k * ‖v‖ ^ 2 ≤
      levi (((L.pow k).twist (D.τ ε k y) (D.contMDiff_τ ε k y)).φ (D.i j) ∘
        (D.𝒜.e j).symm) z v := by
  have hzt := D.𝒜.closedBall_subset j hz
  have hzU : (D.𝒜.e j).symm z ∈ L.U (D.i j) := D.image_subset j ⟨z, hz, rfl⟩
  have hφ : ContDiffAt ℝ 2 (L.φ (D.i j) ∘ (D.𝒜.e j).symm) z := L.contDiffAt_weight D.𝒜 hzt hzU
  obtain ⟨hτ, -, hh⟩ := D.abs_hess_τ_le hε k y j hz
  have heq : ((L.pow k).twist (D.τ ε k y) (D.contMDiff_τ ε k y)).φ (D.i j) ∘ (D.𝒜.e j).symm =
      fun w ↦ (k : ℝ) * (L.φ (D.i j) ∘ (D.𝒜.e j).symm) w +
        (D.τ ε k y ∘ (D.𝒜.e j).symm) w := rfl
  have hkφ : ContDiffAt ℝ 2 (fun w ↦ (k : ℝ) * (L.φ (D.i j) ∘ (D.𝒜.e j).symm) w) z :=
    contDiffAt_const.mul hφ
  rw [heq, levi_add hkφ hτ, levi_const_mul hφ]
  have h1 := D.le_levi (D.i j) j z hz hzU v
  have h2 : -(ε * (k * (2 * D.M ^ 2 + D.R * D.M) * ‖v‖ ^ 2) / 2) ≤
      levi (D.τ ε k y ∘ (D.𝒜.e j).symm) z v := by
    have h3 := (abs_le.1 (hh v)).1
    have h4 := (abs_le.1 (hh (Complex.I • v))).1
    rw [norm_smul, Complex.norm_I, one_mul] at h4
    unfold levi hess
    linarith
  have h6 : ε * (k * (2 * D.M ^ 2 + D.R * D.M) * ‖v‖ ^ 2) ≤ D.a₀ * (k * ‖v‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hεM (show (0 : ℝ) ≤ k * ‖v‖ ^ 2 by positivity)
    exact le_of_eq_of_le (by ring) this
  have h7 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k)
  linarith

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- The points near a point of the ball of radius `ρ` stay in the chart. -/
theorem add_mem_closedBall {j : Fin D.𝒜.N} {a w : Cn n} (ha : a ∈ ball (D.𝒜.c j) D.𝒜.ρ)
    (hw : w ∈ ball (0 : Cn n) D.𝒜.ρ) : a + w ∈ closedBall (D.𝒜.c j) (4 * D.𝒜.ρ) := by
  rw [mem_closedBall, dist_eq_norm, add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [mem_ball_iff_norm] at ha
  rw [mem_ball_zero_iff] at hw
  linarith [D.𝒜.ρ_pos]

/-- The data of the local peak function at the point `a` of the chart `j`. -/
def peakData (j : Fin D.𝒜.N) {a : Cn n} (ha : a ∈ ball (D.𝒜.c j) D.𝒜.ρ) : PeakData n where
  φ := L.φ (D.i j) ∘ (D.𝒜.e j).symm
  W := D.𝒜.w j
  a := a
  r := D.𝒜.ρ
  B := max D.M D.𝒜.A
  r_pos := D.𝒜.ρ_pos
  one_le_B := D.one_le_M.trans (le_max_left _ _)
  smooth_φ w hw := by
    have h := D.add_mem_closedBall ha hw
    exact (L.contDiffOn_weight (D.i j) (D.𝒜.mem_atlas j)).contDiffAt
      (((D.𝒜.e j).isOpen_inter_preimage_symm (L.isOpen_U _)).mem_nhds
        ⟨D.𝒜.closedBall_subset j h, D.image_subset j ⟨_, h, rfl⟩⟩)
  smooth_W w hw := (D.𝒜.contDiffOn_w j).contDiffAt
    ((D.𝒜.e j).open_target.mem_nhds (D.𝒜.closedBall_subset j (D.add_mem_closedBall ha hw)))
  W_mem w hw := (inv_anti₀ (zero_lt_one.trans_le D.𝒜.one_le_A) (le_max_right _ _)).trans
    (D.𝒜.w_mem j _ (D.add_mem_closedBall ha hw)).1
  norm_fderiv_W w hw := (D.norm_w j _ (D.add_mem_closedBall ha hw)).trans (le_max_left _ _)
  norm_hess w hw := (D.norm_hess j _ (D.add_mem_closedBall ha hw)).trans (le_max_left _ _)

end DecayData

end FM
