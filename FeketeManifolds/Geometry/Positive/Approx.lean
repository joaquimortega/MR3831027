/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Normal
public import FeketeManifolds.Geometry.Positive.Cutoff
public import FeketeManifolds.Geometry.Positive.Energy
public import FeketeManifolds.Geometry.Positive.Levi

/-!
# Lemma 16 and peak sections for positive bundles

In the normal coordinates at `x` the function `χ(√k z) f(√k z) e^{k q(z)}` gives a smooth section of
`Lᵏ`; the gluing theorem gives a holomorphic section close to it.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [MeasurableSpace X] [BorelSpace X] {V : Measure X}

variable [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X]

/-- The data of the normal coordinates of a positive bundle and of its local model. -/
structure PositiveModel (L : HermitianLineBundle n X) (V : Measure X) where
  /-- The atlas. -/
  𝒜 : GoodAtlas n X V
  /-- The frames of the atlas. -/
  i : Fin 𝒜.N → L.ι
  /-- The normal coordinates. -/
  𝓒 : NormalCharts L 𝒜 univ
  /-- The local model. -/
  𝓜 : LocalModel L.system V n univ
  image_subset : ∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ L.U (i j)
  r₀_le : 𝓜.r₀ ≤ 𝓒.r₀
  T_eq : ∀ x z, 𝓜.T₀ x z = (𝒜.e (𝓒.j x)).symm (𝒜.e (𝓒.j x) x + 𝓒.A x z)
  frame_eq : ∀ x, ∀ z ∈ ball (0 : Cn n) 𝓜.r₀, ∀ k : ℕ, ∀ s ∈ (L.pow k).sections,
    𝓜.fr₀ x z ^ k * (L.pow k).val s (𝓜.T₀ x z) =
      s (𝓒.i x) (𝓜.T₀ x z) * Complex.exp (-k * 𝓒.q x z)

/-- A positive bundle has normal coordinates and a local model at all points. -/
theorem exists_positiveModel (hV : IsVolume n V) {L : HermitianLineBundle n X}
    (hL : L.IsPositive) : Nonempty (PositiveModel L V) := by
  obtain ⟨𝒜, i, hi⟩ := exists_goodAtlas hV L.isOpen_U L.exists_mem_U
  obtain ⟨𝓒⟩ := exists_normalCharts L 𝒜 hi isCompact_univ fun x _ ↦ hL x
  obtain ⟨𝓜, hr, hT, hfr⟩ := 𝓒.exists_localModel
  exact ⟨⟨𝒜, i, 𝓒, 𝓜, hi, hr, fun x z ↦ hT x (mem_univ x) z,
    fun x z hz k s hs ↦ hfr x (mem_univ x) z hz k s hs⟩⟩

namespace PositiveModel

variable {L : HermitianLineBundle n X} (P : PositiveModel L V)

/-- The patch of the normal coordinates at `x`. -/
def patch (x : X) : Patch P.𝒜 P.𝓒.C where
  j := P.𝓒.j x
  a := P.𝒜.e (P.𝓒.j x) x
  A := P.𝓒.A x
  r := P.𝓜.r₀
  r_pos := P.𝓜.r₀_pos
  a_mem := P.𝓒.mem_ball x (mem_univ x)
  norm_A_le := P.𝓒.norm_A_le x (mem_univ x)
  norm_A_symm_le := P.𝓒.norm_A_symm_le x (mem_univ x)
  norm_A_apply z hz := P.𝓒.norm_A_mul_r₀ x (mem_univ x) z (ball_subset_ball P.r₀_le hz)

omit [BorelSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The patch of the normal coordinates maps as the local model. -/
theorem map_patch (x : X) : (P.patch x).map = P.𝓜.T₀ x :=
  funext fun z ↦ (P.T_eq x z).symm

omit [BorelSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The image of the ball of the local model lies in the trivializing set of the frame. -/
theorem mem_U (x : X) {z : Cn n} (hz : z ∈ ball (0 : Cn n) P.𝓜.r₀) :
    P.𝓜.T₀ x z ∈ L.U (P.𝓒.i x) := by
  rw [← P.map_patch]
  exact P.𝓒.image_subset x (mem_univ x)
    (mem_image_of_mem _ ((P.patch x).aff_mem_four hz))

omit [BorelSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The weight in the normal coordinates: `k φ - 2 k Re q = k |z|² + O(k |z|³)`. -/
theorem weight_le (x : X) {z : Cn n} (hz : z ∈ ball (0 : Cn n) P.𝓜.r₀) (k : ℕ) :
    |(k : ℝ) * L.φ (P.𝓒.i x) (P.𝓜.T₀ x z) - 2 * (k * (P.𝓒.q x z).re) - ‖√k • z‖ ^ 2| ≤
      P.𝓒.C * ‖√k • z‖ ^ 3 / √k := by
  have h := (P.𝓒.weight x (mem_univ x) z (ball_subset_ball P.r₀_le hz)).1
  rw [← P.T_eq x z] at h
  have hk : ‖√(k : ℝ) • z‖ = √k * ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : (√(k : ℝ)) ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  have h1 : (k : ℝ) * L.φ (P.𝓒.i x) (P.𝓜.T₀ x z) - 2 * (k * (P.𝓒.q x z).re) - ‖√k • z‖ ^ 2 =
      k * (L.φ (P.𝓒.i x) (P.𝓜.T₀ x z) - 2 * (P.𝓒.q x z).re - ‖z‖ ^ 2) := by
    rw [hk, mul_pow, hsq]
    ring
  have h2 : P.𝓒.C * ‖√k • z‖ ^ 3 / √k = k * (P.𝓒.C * ‖z‖ ^ 3) := by
    rcases eq_or_ne (√(k : ℝ)) 0 with h0 | _
    · rw [← hsq, h0]
      simp
    · rw [hk]
      field_simp
      rw [hsq]
      ring
  rw [h1, h2, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

/-- The annulus integral of `|f|²` for the Gaussian weight. -/
def annulusInt (M : ℝ) (f : Cn n → ℂ) : ℝ :=
  ∫ w in closedBall (0 : Cn n) M \ ball 0 (M / 2), ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)

omit [BorelSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The weighted `L²` norm of `∂̄` of the cut-off in the normal coordinates. -/
private theorem integral_dbar_cutFun_le {Cχ M : ℝ}
    (hχ : ∀ w : Cn n, ‖fderiv ℝ (cutoff M) w‖ ≤ Cχ / M) (x : X) {k : ℕ} (hsk : 0 < √(k : ℝ))
    (hM0 : 0 < M) (hM3 : M ^ 3 ≤ √k) (hMr' : M < √k * P.𝓜.r₀) {f : Cn n → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 (2 * M))) :
    ∫ z in ball (0 : Cn n) (P.patch x).r,
        ‖conjWirtingerDeriv (cutFun M k f fun z ↦ Complex.exp (k * P.𝓒.q x z)) z‖ ^ 2 *
          Real.exp (-(L.pow k).φ (P.𝓒.i x) ((P.patch x).map z)) ≤
      (√k * (Cχ / M)) ^ 2 * Real.exp P.𝓒.C * (((k : ℝ) ^ n)⁻¹ * annulusInt M f) := by
  set C := P.𝓒.C
  have hC1 : 1 ≤ C := P.𝓒.one_le_C
  set p := P.patch x with hp
  set m : Cn n → ℂ := fun z ↦ Complex.exp (k * P.𝓒.q x z) with hm
  have hmd : Differentiable ℂ m := ((P.𝓒.differentiable_q x (mem_univ x)).const_mul _).cexp
  set h := cutFun M k f m
  set Λ := (√k * (Cχ / M)) ^ 2 * Real.exp C
  set a : Cn n → ℝ := (closedBall (0 : Cn n) M \ ball 0 (M / 2)).indicator
    fun w ↦ ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) with ha
  have hfc : ContinuousOn f (closedBall 0 M) :=
    hf.continuousOn.mono (closedBall_subset_ball (by linarith))
  have haint : IntegrableOn (fun w ↦ ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2))
      (closedBall (0 : Cn n) M \ ball 0 (M / 2)) :=
    (((hfc.norm.pow 2).mul (by fun_prop)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set sdiff_subset
  have hameas : MeasurableSet (closedBall (0 : Cn n) M \ ball 0 (M / 2)) :=
    measurableSet_closedBall.diff measurableSet_ball
  have hai : Integrable a := haint.integrable_indicator hameas
  have ha0 : ∀ w, 0 ≤ a w := fun w ↦ indicator_nonneg (fun _ _ ↦ by positivity) w
  set Λ := (√k * (Cχ / M)) ^ 2 * Real.exp C with hΛ
  have hpt : ∀ z ∈ ball (0 : Cn n) p.r,
      ‖conjWirtingerDeriv h z‖ ^ 2 * Real.exp (-(L.pow k).φ (P.𝓒.i x) (p.map z)) ≤
        Λ * a (√k • z) := by
    intro z hz
    by_cases hz' : √k • z ∈ closedBall (0 : Cn n) M \ ball 0 (M / 2)
    swap
    · rw [conjWirtingerDeriv_cutFun_eq_zero hM0 hf hmd.differentiableOn hz, norm_zero]
      · simpa using mul_nonneg (show 0 ≤ Λ by positivity) (ha0 _)
      rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_and_or, not_le,
        not_not] at hz'
      exact hz'.symm
    have hzM : ‖√k • z‖ ≤ M := mem_closedBall_zero_iff.1 hz'.1
    have h1 := norm_conjWirtingerDeriv_cutFun_le hM0 hf hmd.differentiableOn hχ hz hzM
      (k := k)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [ha, indicator_of_mem hz', hp, P.map_patch]
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans ?_
    have hw : ‖m z‖ ^ 2 * Real.exp (-(L.pow k).φ (P.𝓒.i x) (P.𝓜.T₀ x z)) ≤
        Real.exp C * Real.exp (-‖√k • z‖ ^ 2) := by
      have h3 := P.weight_le x hz k
      have h4 : C * ‖√k • z‖ ^ 3 / √k ≤ C := by
        rw [div_le_iff₀ hsk]
        exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (norm_nonneg _) hzM 3).trans hM3) (zero_le_one.trans hC1)
      have h5 := (abs_le.1 (h3.trans h4)).1
      change _ * Real.exp (-((k : ℝ) * L.φ (P.𝓒.i x) (P.𝓜.T₀ x z))) ≤ _
      rw [hm, Complex.norm_exp, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h6 : ((k : ℂ) * P.𝓒.q x z).re = k * (P.𝓒.q x z).re := by simp
      rw [h6]
      push_cast
      linarith
    rw [mul_pow, mul_pow (‖f (√k • z)‖), hΛ]
    calc (√k * (Cχ / M)) ^ 2 * (‖f (√k • z)‖ ^ 2 * ‖m z‖ ^ 2) *
          Real.exp (-(L.pow k).φ (P.𝓒.i x) (P.𝓜.T₀ x z))
        = (√k * (Cχ / M)) ^ 2 * ‖f (√k • z)‖ ^ 2 *
          (‖m z‖ ^ 2 * Real.exp (-(L.pow k).φ (P.𝓒.i x) (P.𝓜.T₀ x z))) := by ring
      _ ≤ (√k * (Cχ / M)) ^ 2 * ‖f (√k • z)‖ ^ 2 *
          (Real.exp C * Real.exp (-‖√k • z‖ ^ 2)) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  have haik : Integrable fun z : Cn n ↦ a (√k • z) := hai.comp_smul hsk.ne'
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
    (haik.const_mul Λ).integrableOn
    ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall hpt))).trans_eq ?_
  rw [integral_const_mul, setIntegral_ball_comp_sqrt hsk, ha, setIntegral_indicator hameas,
    inter_eq_right.2]
  · rfl
  exact sdiff_subset.trans (closedBall_subset_ball hMr')

omit [BorelSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The cut-off section vanishes off the image of the ball of radius `M / √k`. -/
private theorem val_extendFrame_patch_eq_zero (x : X) {k : ℕ} {M : ℝ}
    {h : Cn n → ℂ} (h0 : ∀ z : Cn n, M / √k ≤ ‖z‖ → h z = 0) {y : X}
    (hy : y ∉ P.𝓜.T₀ x '' ball 0 (M / √k)) :
    (L.pow k).val ((L.pow k).extendFrame (P.𝓒.i x) ((P.patch x).fn h)) y = 0 := by
  classical
  set p := P.patch x
  refine (L.pow k).val_extendFrame_eq_zero ?_
  by_cases hc : y ∈ (P.𝒜.e p.j).source ∧ p.coord y ∈ ball 0 p.r
  swap
  · exact ite_eq_right hc
  rw [Patch.fn, ite_eq_left hc]
  refine h0 _ (not_lt.1 fun hlt ↦ hy ⟨p.coord y, mem_ball_zero_iff.2 hlt, ?_⟩)
  rw [← P.map_patch]
  change (P.𝒜.e p.j).symm (p.a + p.A (p.A.symm (P.𝒜.e p.j y - p.a))) = y
  rw [p.A.apply_symm_apply, add_sub_cancel, (P.𝒜.e p.j).left_inv hc.1]

omit [CompactSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The Levi form of the weight of `Lᵏ`. -/
private theorem le_levi_pow {𝒜 : GoodAtlas n X V} {a₀ : ℝ}
    (hlow : ∀ (i' : L.ι) (j : Fin 𝒜.N), ∀ z ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ),
      (𝒜.e j).symm z ∈ L.U i' → ∀ v, a₀ * ‖v‖ ^ 2 ≤ levi (L.φ i' ∘ (𝒜.e j).symm) z v)
    {i' : Fin 𝒜.N → L.ι}
    (himg : ∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ L.U (i' j)) (k : ℕ) :
    ∀ j, ∀ z ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ), ∀ v,
      a₀ * k * ‖v‖ ^ 2 ≤ levi ((L.pow k).φ (i' j) ∘ (𝒜.e j).symm) z v := by
  intro j z hz v
  have hU : (𝒜.e j).symm z ∈ L.U (i' j) := himg j (mem_image_of_mem _ hz)
  have h1 := hlow (i' j) j z hz hU v
  have h2 := L.contDiffAt_weight 𝒜 (𝒜.closedBall_subset j hz) hU
  change _ ≤ levi (fun w ↦ (k : ℝ) * (L.φ (i' j) ∘ (𝒜.e j).symm) w) z v
  rw [levi_const_mul h2]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k))
  ring

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- **The approximation**: a smooth section `g` which is `χ f e^{kq}` in the normal coordinates,
and a holomorphic section close to it. -/
theorem exists_section_cutoff [IsFiniteMeasure V] (hL : L.IsPositive) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k ≥ k₁, ∀ M : ℝ, 1 ≤ M → M ^ 3 ≤ √k →
      2 * M < P.𝓜.r₀ * √k → ∀ (x : X) (f : Cn n → ℂ), DifferentiableOn ℂ f (ball 0 (2 * M)) →
      ∃ s ∈ (L.pow k).sections, ∃ g : (L.pow k).ι → X → ℂ,
        (∀ i j, ∀ y ∈ (L.pow k).U i ∩ (L.pow k).U j, g i y = (L.pow k).g i j y * g j y) ∧
        (∀ i, ContinuousOn (g i) ((L.pow k).U i)) ∧
        (∀ z ∈ ball (0 : Cn n) P.𝓜.r₀, g (P.𝓒.i x) (P.𝓜.T₀ x z) =
          cutFun M k f (fun z ↦ Complex.exp (k * P.𝓒.q x z)) z) ∧
        (∀ y ∉ P.𝓜.T₀ x '' ball 0 (M / √k), (L.pow k).val g y = 0) ∧
        (Continuous fun y ↦ ‖(L.pow k).val (g - s) y‖) ∧
        ∫ y, ‖(L.pow k).val (g - s) y‖ ^ 2 ∂V ≤ C / (M ^ 2 * (k : ℝ) ^ n) * annulusInt M f := by
  classical
  obtain ⟨Cχ, hCχ, hχ⟩ := exists_fderiv_cutoff_le n
  obtain ⟨Cg, K₀, hCg, _, hglue⟩ := GoodAtlas.exists_section_near P.𝒜
  obtain ⟨CE, hCE, henergy⟩ := P.𝒜.exists_energy_extendFrame_le P.𝓒.C
  obtain ⟨a₀, ha₀, hlow⟩ := HermitianLineBundle.IsPositive.exists_levi_lower P.𝒜 L hL
    P.image_subset
  set C := P.𝓒.C
  refine ⟨Cg / a₀ * CE * (Cχ ^ 2 * Real.exp C) + 1, by positivity, max 1 ⌈K₀ / a₀⌉₊,
    le_max_left _ _, fun k hk M hM hM3 hMr x f hf ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hsq : (√(k : ℝ)) ^ 2 = k := Real.sq_sqrt hk0.le
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hK : K₀ ≤ a₀ * k := by
    have h1 : K₀ / a₀ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
    rwa [div_le_iff₀' ha₀] at h1
  set p := P.patch x with hp
  set m : Cn n → ℂ := fun z ↦ Complex.exp (k * P.𝓒.q x z)
  have hmd : Differentiable ℂ m := ((P.𝓒.differentiable_q x (mem_univ x)).const_mul _).cexp
  set h := cutFun M k f m
  have hMr' : M < √k * P.𝓜.r₀ := by
    rw [mul_comm]
    linarith
  have hhs : ContDiff ℝ ∞ h := contDiff_cutFun hM0 hsk hMr' hf hmd.differentiableOn
  have hMk : M / √k < p.r := by
    change M / √k < P.𝓜.r₀
    rwa [div_lt_iff₀ hsk, mul_comm]
  have h0 : ∀ z : Cn n, M / √k ≤ ‖z‖ → h z = 0 := fun z hz ↦ by
    refine cutFun_eq_zero hM0 ?_
    rw [norm_smul, Real.norm_of_nonneg hsk.le, mul_comm]
    rwa [div_le_iff₀ hsk] at hz
  -- the smooth section
  set i' : Fin P.𝒜.N → L.ι := Function.update P.i (P.𝓒.j x) (P.𝓒.i x) with hi'
  have himg : ∀ j, (P.𝒜.e j).symm '' closedBall (P.𝒜.c j) (4 * P.𝒜.ρ) ⊆ L.U (i' j) := by
    intro j
    rcases eq_or_ne j (P.𝓒.j x) with rfl | hj
    · simp only [hi', Function.update_self]
      exact P.𝓒.image_subset x (mem_univ x)
    · simp only [hi', Function.update_of_ne hj]
      exact P.image_subset j
  have hi0 : i' p.j = P.𝓒.i x := Function.update_self (β := fun _ ↦ L.ι) _ _ _
  set g : (L.pow k).ι → X → ℂ := (L.pow k).extendFrame (P.𝓒.i x) (p.fn h) with hg
  have hfs := p.contMDiff_fn hhs hMk fun z hz ↦ h0 z hz.le
  have hcU : p.map '' closedBall 0 (M / √k) ⊆ (L.pow k).U (P.𝓒.i x) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hp, P.map_patch]
    exact P.mem_U x (closedBall_subset_ball hMk hz)
  have hgs : (L.pow k).IsSmoothSection g := (L.pow k).isSmoothSection_extendFrame hfs
    (p.isCompact_image hMk) hcU fun y hy ↦ p.fn_eq_zero (fun z hz ↦ h0 z hz.le) hy
  -- gluing
  have hlevi := le_levi_pow hlow himg k
  obtain ⟨s, hs, hle⟩ := hglue (L.pow k) i' himg (a₀ * k) hK hlevi g hgs
  have htr : ∀ a b, ∀ y ∈ (L.pow k).U a ∩ (L.pow k).U b,
      (g - s) a y = (L.pow k).g a b y * (g - s) b y := by
    intro a b y hy
    have h1 := hgs.2 a b y hy
    have h2 := hs.2.1 a b y hy
    simp only [Pi.sub_apply, h1, h2, mul_sub]
  have hcont : Continuous fun y ↦ ‖(L.pow k).val (g - s) y‖ :=
    (L.pow k).continuous_norm_val
      ⟨fun a ↦ (hgs.1 a).continuousOn.sub (hs.1 a).continuousOn, htr⟩
  refine ⟨s, hs, g, hgs.2, fun i ↦ (hgs.1 i).continuousOn, fun z hz ↦ ?_, fun y hy ↦ ?_, hcont, ?_⟩
  · have hU := P.mem_U x hz
    rw [hg, (L.pow k).extendFrame_self hU]
    rw [← P.map_patch]
    exact p.fn_map hz
  · exact P.val_extendFrame_patch_eq_zero x h0 hy
  -- the energy
  have hint : ∫ z in ball (0 : Cn n) p.r,
      ‖conjWirtingerDeriv h z‖ ^ 2 * Real.exp (-(L.pow k).φ (P.𝓒.i x) (p.map z)) ≤
        (√k * (Cχ / M)) ^ 2 * Real.exp C * (((k : ℝ) ^ n)⁻¹ * annulusInt M f) :=
    P.integral_dbar_cutFun_le (hχ M hM0) x hsk hM0 hM3 hMr' hf
  have hen := henergy (L.pow k) i' himg p h hhs (M / √k) hMk fun z hz ↦ h0 z hz.le
  rw [hi0, ← hg] at hen
  refine hle.trans ?_
  have hI0 : 0 ≤ annulusInt M f := integral_nonneg fun _ ↦ by positivity
  refine (mul_le_mul_of_nonneg_left (hen.trans (mul_le_mul_of_nonneg_left hint hCE.le))
    (by positivity)).trans ?_
  have heq : Cg / (a₀ * k) * (CE * ((√k * (Cχ / M)) ^ 2 * Real.exp C *
      (((k : ℝ) ^ n)⁻¹ * annulusInt M f))) =
      Cg / a₀ * CE * (Cχ ^ 2 * Real.exp C) / (M ^ 2 * (k : ℝ) ^ n) * annulusInt M f := by
    rw [mul_pow, div_pow, hsq]
    field_simp
  rw [heq]
  gcongr
  exact le_add_of_nonneg_right zero_le_one

end PositiveModel

end FM
