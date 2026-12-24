/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Positive.Decay

/-!
# The twisted estimate

The peak section `G` at `y`, the multiple `p` of `Π(·, y)` with the same scalar products with the
holomorphic sections, and the estimate of `G - p` in `L²(e^τ)`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

namespace DecayData

variable {L : HermitianLineBundle n X} (D : DecayData L V)

omit [CompactSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- A holomorphic function on a trivializing set is holomorphic in the chart. -/
theorem differentiableOn_comp_chart (j : Fin D.𝒜.N) {f : X → ℂ} {W : Set X}
    (hf : MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) f W) {S : Set (Cn n)} {a : Cn n}
    (hS : ∀ u ∈ S, a + u ∈ (D.𝒜.e j).target ∧ (D.𝒜.e j).symm (a + u) ∈ W) :
    DifferentiableOn ℂ (fun u ↦ f ((D.𝒜.e j).symm (a + u))) S := by
  refine mdifferentiableOn_iff_differentiableOn.1 ?_
  have h1 : MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ, Cn n) (D.𝒜.e j).symm (D.𝒜.e j).target :=
    mdifferentiableOn_atlas_symm (D.𝒜.mem_atlas j)
  have h2 : MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ, Cn n) (fun u : Cn n ↦ a + u) S :=
    (differentiableOn_id.const_add a).mdifferentiableOn
  exact (hf.comp (h1.comp h2 fun u hu ↦ (hS u hu).1) fun u hu ↦ (hS u hu).2)

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] [MeasurableSpace X] in
/-- The `∂̄` derivatives of a function that vanishes for `‖z‖ ≥ r` are zero for `‖z‖ > r`. -/
private theorem norm_dbar_eq_zero {h : Cn n → ℂ} {r : ℝ} (h0 : ∀ z, r ≤ ‖z‖ → h z = 0)
    {z : Cn n} (hz : r < ‖z‖) : conjWirtingerDeriv h z = 0 := by
  refine conjWirtingerDeriv_eq_zero_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with u hu
  exact h0 u (le_of_lt hu)

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- The twisting function is bounded near `y`. -/
theorem τ_le {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 0 < k) (j : Fin D.𝒜.N) {a u : Cn n}
    (ha : a ∈ ball (D.𝒜.c j) D.𝒜.ρ) (hu : u ∈ ball (0 : Cn n) D.𝒜.ρ) (huk : ‖u‖ ≤ (√k)⁻¹) :
    D.τ ε k ((D.𝒜.e j).symm a) ((D.𝒜.e j).symm (a + u)) ≤ ε * √(1 + D.M ^ 2) := by
  have hρ := D.𝒜.ρ_pos
  have h1 : a + u ∈ closedBall (D.𝒜.c j) (4 * D.𝒜.ρ) := D.add_mem_closedBall ha hu
  have h2 : a ∈ closedBall (D.𝒜.c j) (4 * D.𝒜.ρ) :=
    closedBall_subset_closedBall (by linarith) (ball_subset_closedBall ha)
  have h3 := (convex_closedBall (D.𝒜.c j) (4 * D.𝒜.ρ)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := D.Φ ∘ (D.𝒜.e j).symm) (C := D.M) (fun z hz ↦ ?_)
    (fun z hz ↦ (D.norm_Φ j z hz).1) h2 h1
  swap
  · refine (contMDiffAt_iff_contDiffAt.1 ?_).differentiableAt (n := ∞) (by simp)
    exact D.smooth_Φ.contMDiffAt.comp z ((contMDiffOn_symm_of_mem_maximalAtlas
      (I := 𝓘(ℝ, Cn n)) (n := ∞) (IsManifold.subset_maximalAtlas (D.𝒜.mem_atlas j))).contMDiffAt
      ((D.𝒜.e j).open_target.mem_nhds (D.𝒜.closedBall_subset j hz)))
  rw [add_sub_cancel_left] at h3
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add le_rfl ?_)) hε
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (h3.trans (mul_le_mul_of_nonneg_left huk
    (zero_le_one.trans D.one_le_M))) 2
  refine (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg k)).trans_eq ?_
  have : √(k : ℝ) ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  rw [mul_pow, inv_pow, this]
  field_simp

omit [CompactSpace X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The scalar product of a holomorphic section with a section given by the peak function in a
chart is the value of the holomorphic section at the centre. -/
private theorem integral_val_mul_conj_peak (j : Fin D.𝒜.N) {a : Cn n}
    (hyb : a ∈ ball (D.𝒜.c j) D.𝒜.ρ) {k : ℕ} (hk0 : 0 < k) (hkρ : (√k)⁻¹ < D.𝒜.ρ)
    {G : (L.pow k).ι → X → ℂ} (hGs : (L.pow k).IsSmoothSection G)
    (hGval : ∀ x ∉ (fun z ↦ (D.𝒜.e j).symm (a + z)) '' closedBall (0 : Cn n) (√k)⁻¹,
      (L.pow k).val G x = 0)
    (hGi : ∀ u ∈ ball (0 : Cn n) D.𝒜.ρ, G (D.i j) ((D.𝒜.e j).symm (a + u)) =
      (D.peakData j hyb).peak k (radialInt n / (k : ℝ) ^ n) u)
    {s : (L.pow k).ι → X → ℂ} (hs : s ∈ (L.pow k).sections) :
    ∫ x, (L.pow k).val s x * conj ((L.pow k).val G x) ∂V =
      s (D.i j) ((D.𝒜.e j).symm a) *
        Real.exp (-(k * L.φ (D.i j) ((D.𝒜.e j).symm a)) / 2) := by
  set P := D.peakData j hyb
  set h := P.peak k (radialInt n / (k : ℝ) ^ n)
  have hh0 : ∀ z, (√k)⁻¹ ≤ ‖z‖ → h z = 0 := fun z hz ↦ P.peak_eq_zero hk0 _ hz
  have hcont : Continuous fun x ↦ (L.pow k).val s x * conj ((L.pow k).val G x) :=
    (L.pow k).continuous_val_mul_conj hs.2.1 hGs.2 (fun i ↦ (hs.1 i).continuousOn)
      fun i ↦ (hGs.1 i).continuousOn
  have hsub : ball a D.𝒜.ρ ⊆ closedBall (D.𝒜.c j) (4 * D.𝒜.ρ) := fun z hz ↦ by
    have := D.add_mem_closedBall (w := z - a) hyb (mem_ball_zero_iff.2
      (by rwa [← dist_eq_norm]))
    rwa [add_sub_cancel] at this
  have h1 : ∫ x, (L.pow k).val s x * conj ((L.pow k).val G x) ∂V =
      ∫ x in (D.𝒜.e j).symm '' ball a D.𝒜.ρ,
        (L.pow k).val s x * conj ((L.pow k).val G x) ∂V := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    rw [hGval x fun hxK ↦ hx ?_, map_zero, mul_zero]
    obtain ⟨z, hz, rfl⟩ := hxK
    refine ⟨a + z, ?_, rfl⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.1 hz).trans_lt hkρ
  rw [h1, D.𝒜.setIntegral_image_symm j isOpen_ball hsub hcont,
    ← integral_indicator measurableSet_ball, ← integral_add_left_eq_self _ a]
  set F : Cn n → ℂ := fun u ↦ s (D.i j) ((D.𝒜.e j).symm (a + u))
  have hFd : DifferentiableOn ℂ F (ball 0 P.r) := by
    refine D.differentiableOn_comp_chart j (hs.1 (D.i j)) fun u hu ↦ ?_
    have h2 := D.add_mem_closedBall hyb hu
    exact ⟨D.𝒜.closedBall_subset j h2, D.image_subset j ⟨_, h2, rfl⟩⟩
  have h3 := P.integral_conj_peak hFd hk0 hkρ
  have hF0 : F 0 = s (D.i j) ((D.𝒜.e j).symm a) := by simp only [F, add_zero]
  have hPφ : P.φ P.a = L.φ (D.i j) ((D.𝒜.e j).symm a) := rfl
  rw [hF0, hPφ] at h3
  rw [← h3]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  change (ball a D.𝒜.ρ).indicator _ (a + u) = D.𝒜.w j (a + u) •
    (F (a + u - a) * conj (h u) * Real.exp (-(k * L.φ (D.i j) ((D.𝒜.e j).symm (a + u)))))
  rw [add_sub_cancel_left]
  by_cases hu : u ∈ ball (0 : Cn n) D.𝒜.ρ
  swap
  · have hu' : D.𝒜.ρ ≤ ‖u‖ := by simpa using hu
    rw [indicator_of_notMem, hh0 u (hkρ.le.trans hu'), map_zero, mul_zero, zero_mul, smul_zero]
    rwa [mem_ball_iff_norm, add_sub_cancel_left, not_lt]
  rw [indicator_of_mem (by
    rw [mem_ball_iff_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 hu)]
  have h2 := D.add_mem_closedBall hyb hu
  have hxU : (D.𝒜.e j).symm (a + u) ∈ L.U (D.i j) := D.image_subset j ⟨_, h2, rfl⟩
  have h4 := (L.pow k).val_mul_conj_val_of_trans hs.2.1 hGs.2 (i := D.i j) hxU
  rw [hGi u hu] at h4
  exact congrArg (D.𝒜.w j (a + u) • ·) h4

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The weighted `L²` norm of `∂̄` of the peak function is `O(k ^ (n + 1))`. -/
private theorem exists_integral_dbar_peak_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 0 < k →
    (√k)⁻¹ < D.𝒜.ρ → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ (j : Fin D.𝒜.N) (a : Cn n)
      (hyb : a ∈ ball (D.𝒜.c j) D.𝒜.ρ),
    ∫ z in ball (0 : Cn n) D.𝒜.ρ,
        ‖conjWirtingerDeriv ((D.peakData j hyb).peak k (radialInt n / (k : ℝ) ^ n)) z‖ ^ 2 *
          Real.exp (-((L.pow k).twist (fun x ↦ -D.τ ε k ((D.𝒜.e j).symm a) x)
            (D.contMDiff_τ ε k ((D.𝒜.e j).symm a)).neg).φ (D.i j) ((D.𝒜.e j).symm (a + z))) ≤
      C * (k : ℝ) ^ (n + 1) := by
  obtain ⟨Cr, hCr0, hCr⟩ := exists_fderiv_radial_le n
  set B := max D.M D.𝒜.A
  have hB0 : 0 < B := zero_lt_one.trans_le (D.one_le_M.trans (le_max_left _ _))
  set V₁ := volume.real (closedBall (0 : Cn n) 1)
  set Cd := (Cr * B + B ^ 2 + B ^ 3) ^ 2 * Real.exp B
  set Z₁ := radialInt n
  have hZ₁0 : 0 < Z₁ := radialInt_pos
  refine ⟨Cd * Real.exp (√(1 + D.M ^ 2)) * (Z₁⁻¹) ^ 2 * V₁, by positivity,
    fun k hk0 hkρ ε hε hε1 j a hyb ↦ ?_⟩
  set y := (D.𝒜.e j).symm a
  have hay : (D.𝒜.e j).symm a = y := rfl
  set P := D.peakData j hyb
  set h := P.peak k (Z₁ / (k : ℝ) ^ n)
  have hZ0 : 0 < Z₁ / (k : ℝ) ^ n := div_pos hZ₁0 (pow_pos (by exact_mod_cast hk0) n)
  have hh0 : ∀ z, (√k)⁻¹ ≤ ‖z‖ → h z = 0 := fun z hz ↦ P.peak_eq_zero hk0 _ hz
  set c₀ := Cd * k * ((Z₁ / (k : ℝ) ^ n)⁻¹) ^ 2 * Real.exp (√(1 + D.M ^ 2)) with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  have h2 : ∫ z in ball (0 : Cn n) D.𝒜.ρ, ‖conjWirtingerDeriv h z‖ ^ 2 *
        Real.exp (-((L.pow k).twist (fun x ↦ -D.τ ε k y x) (D.contMDiff_τ ε k y).neg).φ
          (D.i j) ((D.𝒜.e j).symm (a + z))) ≤ c₀ * volume.real (closedBall (0 : Cn n) (√k)⁻¹) := by
    have h3 : ∫ _ in closedBall (0 : Cn n) (√k)⁻¹, c₀ =
        c₀ * volume.real (closedBall (0 : Cn n) (√k)⁻¹) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← h3, ← integral_indicator measurableSet_closedBall]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
      ((integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall) (Eventually.of_forall fun z ↦ ?_)).trans
      (setIntegral_le_integral ((integrableOn_const (measure_closedBall_lt_top.ne)
        ).integrable_indicator measurableSet_closedBall)
        (Eventually.of_forall fun z ↦ indicator_nonneg (fun _ _ ↦ hc₀0) z))
    by_cases hz : z ∈ closedBall (0 : Cn n) (√k)⁻¹
    swap
    · rw [indicator_of_notMem hz, norm_dbar_eq_zero hh0 (by simpa using hz)]
      simp
    rw [indicator_of_mem hz]
    have hz' : z ∈ ball (0 : Cn n) D.𝒜.ρ := closedBall_subset_ball hkρ hz
    have hzk := mem_closedBall_zero_iff.1 hz
    have h4 := P.norm_dbar_peak_sq_le hCr hk0 hZ0 hz' hzk
    have h5 := D.τ_le hε hk0 j hyb hz' hzk
    rw [hay] at h5
    have h6 : D.τ ε k y ((D.𝒜.e j).symm (a + z)) ≤ √(1 + D.M ^ 2) :=
      h5.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hε1)
    have h7 : -((L.pow k).twist (fun x ↦ -D.τ ε k y x) (D.contMDiff_τ ε k y).neg).φ
        (D.i j) ((D.𝒜.e j).symm (a + z)) =
          -(k * P.φ (P.a + z)) + D.τ ε k y ((D.𝒜.e j).symm (a + z)) := by
      change -(k * L.φ (D.i j) ((D.𝒜.e j).symm (a + z)) +
        -D.τ ε k y ((D.𝒜.e j).symm (a + z))) = _
      rw [neg_add, neg_neg]
      rfl
    rw [h7, Real.exp_add, ← mul_assoc]
    exact mul_le_mul h4 (Real.exp_le_exp.2 h6) (Real.exp_nonneg _) (by positivity)
  refine h2.trans_eq ?_
  rw [volume_real_closedBall_sqrt hk0]
  rw [hc₀]
  field_simp
  ring

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- **The peak section** at `y`: a smooth section of `Lᵏ` supported at distance `O(1/√k)` of `y`,
whose scalar product with a holomorphic section is its value at `y`, and with small `∂̄`. -/
theorem exists_peakSection [IsFiniteMeasure V] : ∃ C : ℝ, 0 < C ∧ ∃ k₁ : ℕ, 1 ≤ k₁ ∧
    ∀ k ≥ k₁, ∀ y : X, ∃ i₀ : L.ι, y ∈ L.U i₀ ∧ ∃ G : (L.pow k).ι → X → ℂ,
      (L.pow k).IsSmoothSection G ∧
      (∀ x, D.𝒜.A * (√k)⁻¹ < dist x y → (L.pow k).val G x = 0) ∧
      (∀ s ∈ (L.pow k).sections,
        ∫ x, (L.pow k).val s x * conj ((L.pow k).val G x) ∂V =
          s i₀ y * Real.exp (-(k * L.φ i₀ y) / 2)) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        D.𝒜.energy ((L.pow k).twist (fun x ↦ -D.τ ε k y x) (D.contMDiff_τ ε k y).neg) D.i G ≤
          C * (k : ℝ) ^ (n + 1) := by
  obtain ⟨Ce, hCe, henergy⟩ := D.𝒜.exists_energy_extendFrame_le 1
  obtain ⟨C₂, hC₂, hdbar⟩ := D.exists_integral_dbar_peak_le
  set C := Ce * C₂ + 1
  have hC0 : 0 < C := by positivity
  have hρ := D.𝒜.ρ_pos
  refine ⟨C, hC0, ⌈(D.𝒜.ρ⁻¹) ^ 2⌉₊ + 1, le_add_self, fun k hk y ↦ ?_⟩
  have hk0 : 0 < k := lt_of_lt_of_le (Nat.succ_pos _) hk
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk0)
  have hkρ : (√k)⁻¹ < D.𝒜.ρ := by
    have h1 : (D.𝒜.ρ⁻¹) ^ 2 < k := (Nat.le_ceil _).trans_lt (by exact_mod_cast hk)
    have h2 : D.𝒜.ρ⁻¹ < √k := (Real.lt_sqrt (inv_nonneg.2 hρ.le)).2 h1
    exact (inv_lt_comm₀ hρ hsk).1 h2
  obtain ⟨j, hyj, hyb⟩ := D.𝒜.cover y
  set a := D.𝒜.e j y
  have hay : (D.𝒜.e j).symm a = y := (D.𝒜.e j).left_inv hyj
  have hyU : y ∈ L.U (D.i j) := by
    refine D.image_subset j ⟨a, ?_, hay⟩
    exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hyb)
  set P := D.peakData j hyb
  set h := P.peak k (radialInt n / (k : ℝ) ^ n)
  have hhs : ContDiff ℝ ∞ h := P.contDiff_peak hk0 _ hkρ
  have hh0 : ∀ z, (√k)⁻¹ ≤ ‖z‖ → h z = 0 := fun z hz ↦ P.peak_eq_zero hk0 _ hz
  have hh0' : ∀ z, (√k)⁻¹ < ‖z‖ → h z = 0 := fun z hz ↦ hh0 z hz.le
  let p : Patch D.𝒜 1 :=
    { j := j
      a := a
      A := ContinuousLinearEquiv.refl ℂ (Cn n)
      r := D.𝒜.ρ
      r_pos := hρ
      a_mem := hyb
      norm_A_le := ContinuousLinearMap.norm_id_le
      norm_A_symm_le := ContinuousLinearMap.norm_id_le
      norm_A_apply := fun z hz ↦ (mem_ball_zero_iff.1 hz).le }
  set f := p.fn h
  set G := (L.pow k).extendFrame (D.i j) f with hG
  have hfs : ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ, ℂ) ∞ f := p.contMDiff_fn hhs hkρ hh0'
  set K := p.map '' closedBall 0 (√k)⁻¹
  have hKc : IsCompact K := p.isCompact_image hkρ
  have hKU : K ⊆ L.U (D.i j) := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ ball (0 : Cn n) p.r := closedBall_subset_ball hkρ hz
    exact D.image_subset j ⟨_, p.aff_mem_four hz', rfl⟩
  have hf0 : ∀ x ∉ K, f x = 0 := fun x hx ↦ p.fn_eq_zero hh0' hx
  have hGs : (L.pow k).IsSmoothSection G :=
    (L.pow k).isSmoothSection_extendFrame hfs hKc hKU hf0
  have hGval : ∀ x ∉ K, (L.pow k).val G x = 0 := fun x hx ↦
    (L.pow k).val_extendFrame_eq_zero (hf0 x hx)
  refine ⟨D.i j, hyU, G, hGs, fun x hx ↦ hGval x fun hxK ↦ ?_, fun s hs ↦ ?_,
    fun ε hε hε1 ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hxK
    have hz' : z ∈ ball (0 : Cn n) p.r := closedBall_subset_ball hkρ hz
    have h1 := D.𝒜.dist_le j (a + z) (p.aff_mem_four hz') a
      (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hyb))
    rw [hay, dist_eq_norm (a + z), add_sub_cancel_left] at h1
    have h2 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz)
      (zero_le_one.trans D.𝒜.one_le_A)
    exact absurd (h1.trans h2) (not_le.2 hx)
  · refine D.integral_val_mul_conj_peak j hyb hk0 hkρ hGs (fun x hx ↦ hGval x hx)
      (fun u hu ↦ ?_) hs |>.trans (by rw [hay])
    rw [hG, (L.pow k).extendFrame_self (D.image_subset j
      ⟨_, D.add_mem_closedBall hyb hu, rfl⟩)]
    exact p.fn_map (h := h) hu
  · refine (henergy ((L.pow k).twist (fun x ↦ -D.τ ε k y x) (D.contMDiff_τ ε k y).neg) D.i
      D.image_subset p h hhs (√k)⁻¹ hkρ hh0').trans ?_
    have h2 := hdbar k hk0 hkρ ε hε hε1 j a hyb
    rw [hay] at h2
    refine (mul_le_mul_of_nonneg_left h2 hCe.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

/-- `‖∂̄(e^t (G - p))‖²` for a holomorphic `p`, pointwise. -/
private theorem norm_dbar_exp_mul_sq_le {t : Cn n → ℝ} {G p : Cn n → ℂ} {z : Cn n} {T φ : ℝ}
    (ht : DifferentiableAt ℝ t z) (hG : DifferentiableAt ℝ G z) (hp : DifferentiableAt ℂ p z)
    (hT : ‖fderiv ℝ t z‖ ≤ T) :
    ‖conjWirtingerDeriv (fun u ↦ (Real.exp (t u) : ℂ) * (G u - p u)) z‖ ^ 2 *
        Real.exp (-(φ + t z)) ≤
      2 * (‖conjWirtingerDeriv G z‖ ^ 2 * Real.exp (-(φ - t z))) +
        2 * T ^ 2 * (‖G z - p z‖ ^ 2 * Real.exp (-φ) * Real.exp (t z)) := by
  have hT0 : 0 ≤ T := (norm_nonneg _).trans hT
  have hf : DifferentiableAt ℝ (fun u ↦ G u - p u) z := hG.sub (hp.restrictScalars ℝ)
  have he : HasFDerivAt (fun u ↦ (Real.exp (t u) : ℂ))
      (Complex.ofRealCLM.comp (Real.exp (t z) • fderiv ℝ t z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z ht.hasFDerivAt.exp
  have h1 : ‖conjWirtingerDeriv (fun u ↦ G u - p u) z‖ = ‖conjWirtingerDeriv G z‖ := by
    congr 1
    ext v
    have h2 := congrArg (fun T : Cn n →L⋆[ℂ] ℂ ↦ T v)
      (conjWirtingerDeriv_eq_zero_of_holomorphic hp)
    simp only [conjWirtingerDeriv_apply, zero_apply] at h2
    rw [conjWirtingerDeriv_apply, conjWirtingerDeriv_apply,
      fderiv_fun_sub hG (hp.restrictScalars ℝ)]
    simp only [FunLike.coe_sub, Pi.sub_apply]
    linear_combination (norm := module) -h2
  have h3 : ‖conjWirtingerDeriv (fun u ↦ (Real.exp (t u) : ℂ) * (G u - p u)) z‖ ≤
      Real.exp (t z) * (‖conjWirtingerDeriv G z‖ + T * ‖G z - p z‖) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [conjWirtingerDeriv_fun_mul he.differentiableAt hf]
    have h4 : ‖conjWirtingerDeriv (fun u ↦ (Real.exp (t u) : ℂ)) z v‖ ≤
        Real.exp (t z) * T * ‖v‖ := by
      refine (norm_conjWirtingerDeriv_apply_le _ _ v).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
      rw [he.fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [Complex.ofRealCLM_norm, one_mul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left hT (Real.exp_nonneg _)
    have h5 : ‖conjWirtingerDeriv (fun u ↦ G u - p u) z v‖ ≤
        ‖conjWirtingerDeriv G z‖ * ‖v‖ := h1 ▸ ContinuousLinearMap.le_opNorm _ v
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (add_le_add (mul_le_mul_of_nonneg_left h5 (Real.exp_nonneg _))
      (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))).trans_eq ?_
    ring
  set b := ‖conjWirtingerDeriv G z‖
  set c := ‖G z - p z‖
  have h6 : (b + T * c) ^ 2 ≤ 2 * b ^ 2 + 2 * T ^ 2 * c ^ 2 := by
    nlinarith [sq_nonneg (b - T * c)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h3 2)
    (Real.exp_nonneg _)).trans ?_
  rw [mul_pow]
  have h7 : Real.exp (t z) ^ 2 * Real.exp (-(φ + t z)) = Real.exp (-(φ - t z)) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have h8 : Real.exp (-φ) * Real.exp (t z) = Real.exp (-(φ - t z)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [mul_right_comm, h7, mul_assoc (c ^ 2), h8]
  refine (mul_le_mul_of_nonneg_left h6 (Real.exp_nonneg _)).trans_eq ?_
  ring

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The energy of `e^τ (G - p)` for the twisted metric. -/
theorem energy_twist_le [IsFiniteMeasure V] {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (y : X)
    {G p : (L.pow k).ι → X → ℂ} (hG : (L.pow k).IsSmoothSection G) (hp : p ∈ (L.pow k).sections) :
    D.𝒜.energy ((L.pow k).twist (D.τ ε k y) (D.contMDiff_τ ε k y)) D.i
        (fun l x ↦ (Real.exp (D.τ ε k y x) : ℂ) * (G - p) l x) ≤
      2 * D.𝒜.energy ((L.pow k).twist (fun x ↦ -D.τ ε k y x) (D.contMDiff_τ ε k y).neg) D.i G +
        2 * D.𝒜.N * (ε * (√k * D.M)) ^ 2 * D.𝒜.A *
          ∫ x, ‖(L.pow k).val (G - p) x‖ ^ 2 * Real.exp (D.τ ε k y x) ∂V := by
  set I := ∫ x, ‖(L.pow k).val (G - p) x‖ ^ 2 * Real.exp (D.τ ε k y x) ∂V
  set T := ε * (√k * D.M)
  have hvt : ∀ i j, ∀ x ∈ (L.pow k).U i ∩ (L.pow k).U j,
      (G - p) i x = (L.pow k).g i j x * (G - p) j x := fun i j x hx ↦ by
    simp only [Pi.sub_apply, hG.2 i j x hx, hp.2.1 i j x hx, mul_sub]
  have hvc : Continuous fun x ↦ ‖(L.pow k).val (G - p) x‖ ^ 2 * Real.exp (D.τ ε k y x) :=
    (((L.pow k).continuous_norm_val
      ⟨fun i ↦ (hG.1 i).continuousOn.sub (hp.1 i).continuousOn, hvt⟩).pow 2).mul
      (Real.continuous_exp.comp (D.contMDiff_τ ε k y).continuous)
  have key : ∀ j, ∫ z in ball (D.𝒜.c j) (3 * D.𝒜.ρ),
        ‖conjWirtingerDeriv ((fun x ↦ (Real.exp (D.τ ε k y x) : ℂ) * (G - p) (D.i j) x) ∘
          (D.𝒜.e j).symm) z‖ ^ 2 *
          Real.exp (-((L.pow k).twist (D.τ ε k y) (D.contMDiff_τ ε k y)).φ (D.i j)
            ((D.𝒜.e j).symm z)) ≤
      2 * (∫ z in ball (D.𝒜.c j) (3 * D.𝒜.ρ),
        ‖conjWirtingerDeriv (G (D.i j) ∘ (D.𝒜.e j).symm) z‖ ^ 2 *
          Real.exp (-((L.pow k).twist (fun x ↦ -D.τ ε k y x) (D.contMDiff_τ ε k y).neg).φ (D.i j)
            ((D.𝒜.e j).symm z))) + 2 * T ^ 2 * (D.𝒜.A * I) := by
    intro j
    set S := ball (D.𝒜.c j) (4 * D.𝒜.ρ)
    have hSc : S ⊆ closedBall (D.𝒜.c j) (4 * D.𝒜.ρ) := ball_subset_closedBall
    have h3S : closedBall (D.𝒜.c j) (3 * D.𝒜.ρ) ⊆ S :=
      closedBall_subset_ball (by linarith [D.𝒜.ρ_pos])
    have hSt : S ⊆ (D.𝒜.e j).target := hSc.trans (D.𝒜.closedBall_subset j)
    have hSU : MapsTo (D.𝒜.e j).symm S (L.U (D.i j)) := fun z hz ↦ D.image_subset j ⟨z, hSc hz, rfl⟩
    have hsymm : ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) ∞ (D.𝒜.e j).symm S :=
      (contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, Cn n)) (n := ∞)
        (IsManifold.subset_maximalAtlas (D.𝒜.mem_atlas j))).mono hSt
    have hGS : ContDiffOn ℝ ∞ (G (D.i j) ∘ (D.𝒜.e j).symm) S :=
      contMDiffOn_iff_contDiffOn.1 ((hG.1 (D.i j)).comp hsymm hSU)
    have hpS : DifferentiableOn ℂ (p (D.i j) ∘ (D.𝒜.e j).symm) S := by
      have := D.differentiableOn_comp_chart j (hp.1 (D.i j)) (S := S) (a := 0) fun u hu ↦ by
        rw [zero_add]
        exact ⟨hSt hu, hSU hu⟩
      exact this.congr fun u _ ↦ by simp only [Function.comp_apply, zero_add]
    have htS : ContDiffOn ℝ ∞ (D.τ ε k y ∘ (D.𝒜.e j).symm) S :=
      contMDiffOn_iff_contDiffOn.1 ((D.contMDiff_τ ε k y).comp_contMDiffOn hsymm)
    have hpR : ContDiffOn ℝ ∞ (p (D.i j) ∘ (D.𝒜.e j).symm) S :=
      contMDiffOn_iff_contDiffOn.1 (ContMDiffOn.comp (fun x hx ↦
        (contMDiffAt_restrictScalars_of_mdifferentiableOn (L.isOpen_U _) (hp.1 (D.i j))
          hx).contMDiffWithinAt) hsymm hSU)
    have hgS : ContDiffOn ℝ ∞ ((fun x ↦ (Real.exp (D.τ ε k y x) : ℂ) * (G - p) (D.i j) x) ∘
        (D.𝒜.e j).symm) S :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn htS.exp).mul (hGS.sub hpR)
    have hφ : ContinuousOn (fun z ↦ (k : ℝ) * L.φ (D.i j) ((D.𝒜.e j).symm z)) S :=
      continuousOn_const.mul ((L.contDiffOn_weight (D.i j) (D.𝒜.mem_atlas j)).continuousOn.mono
        fun z hz ↦ ⟨hSt hz, hSU hz⟩)
    have hint : ∀ {f : Cn n → ℝ}, ContinuousOn f S →
        IntegrableOn f (ball (D.𝒜.c j) (3 * D.𝒜.ρ)) := fun hf ↦
      ((hf.mono h3S).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall
    have i1 : IntegrableOn (fun z ↦ ‖conjWirtingerDeriv (G (D.i j) ∘ (D.𝒜.e j).symm) z‖ ^ 2 *
        Real.exp (-(k * L.φ (D.i j) ((D.𝒜.e j).symm z) - D.τ ε k y ((D.𝒜.e j).symm z))))
        (ball (D.𝒜.c j) (3 * D.𝒜.ρ)) :=
      hint (((continuousOn_norm_conjWirtingerDeriv hGS isOpen_ball).pow 2).mul
        (hφ.sub htS.continuousOn).neg.rexp)
    have i2 : IntegrableOn (fun z ↦ ‖(L.pow k).val (G - p) ((D.𝒜.e j).symm z)‖ ^ 2 *
        Real.exp (D.τ ε k y ((D.𝒜.e j).symm z))) (ball (D.𝒜.c j) (3 * D.𝒜.ρ)) :=
      hint ((D.𝒜.continuousOn_comp_symm j hvc).mono hSc)
    have h5 := D.𝒜.setIntegral_comp_symm_le_integral j isOpen_ball
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [D.𝒜.ρ_pos])) :
        ball (D.𝒜.c j) (3 * D.𝒜.ρ) ⊆ closedBall (D.𝒜.c j) (4 * D.𝒜.ρ)) hvc
      fun x ↦ by positivity
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h5 (by positivity)))
    change _ ≤ 2 * (∫ z in ball (D.𝒜.c j) (3 * D.𝒜.ρ),
      ‖conjWirtingerDeriv (G (D.i j) ∘ (D.𝒜.e j).symm) z‖ ^ 2 *
        Real.exp (-(k * L.φ (D.i j) ((D.𝒜.e j).symm z) - D.τ ε k y ((D.𝒜.e j).symm z)))) + _
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2)
      (i2.const_mul _)]
    refine setIntegral_mono_on (hint (((continuousOn_norm_conjWirtingerDeriv hgS
      isOpen_ball).pow 2).mul (hφ.add htS.continuousOn).neg.rexp))
      ((i1.const_mul 2).add (i2.const_mul _)) measurableSet_ball fun z hz ↦ ?_
    have hzS : z ∈ S := h3S (ball_subset_closedBall hz)
    have hn := isOpen_ball.mem_nhds hzS
    have h6 := norm_dbar_exp_mul_sq_le (φ := k * L.φ (D.i j) ((D.𝒜.e j).symm z)) (T := T)
      ((htS.contDiffAt hn).differentiableAt (by simp))
      ((hGS.contDiffAt hn).differentiableAt (by simp)) (hpS.differentiableAt hn)
      (D.abs_hess_τ_le hε k y j (hSc hzS)).2.1
    have h7 : ‖(L.pow k).val (G - p) ((D.𝒜.e j).symm z)‖ ^ 2 =
        ‖G (D.i j) ((D.𝒜.e j).symm z) - p (D.i j) ((D.𝒜.e j).symm z)‖ ^ 2 *
          Real.exp (-(k * L.φ (D.i j) ((D.𝒜.e j).symm z))) := by
      rw [(L.pow k).norm_val_of_trans hvt (i := D.i j) (hSU hzS), mul_pow,
        ← Real.exp_natCast_mul]
      congr 2
      change (2 : ℕ) * (-(k * L.φ (D.i j) ((D.𝒜.e j).symm z)) / 2) = _
      push_cast
      ring
    rw [h7]
    exact h6
  refine (Finset.sum_le_sum fun j _ ↦ key j).trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, GoodAtlas.energy]
  ring

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- `G - p` is orthogonal to the holomorphic sections, if `p` is the right multiple of the
kernel. -/
private theorem integral_val_sub_mul_conj_eq_zero [IsFiniteMeasure V] [V.IsOpenPosMeasure]
    (k : ℕ) {y : X} {i₀ : L.ι} {μ : ℂ} {G p : (L.pow k).ι → X → ℂ}
    (hGs : (L.pow k).IsSmoothSection G) (hps : p ∈ (L.pow k).sections) (hμ : ‖μ‖ = 1)
    (hpval : ∀ x, (L.pow k).val p x = μ * kernel V (L.system.H k) x y)
    (hpair : ∀ s ∈ (L.pow k).sections, ∫ x, (L.pow k).val s x * conj ((L.pow k).val G x) ∂V =
      s i₀ y * Real.exp (-(k * L.φ i₀ y) / 2))
    (hval : ∀ s : (L.pow k).ι → X → ℂ,
      (∀ l m, ∀ x ∈ (L.pow k).U l ∩ (L.pow k).U m, s l x = (L.pow k).g l m x * s m x) →
        (L.pow k).val s y = μ * (s i₀ y * Real.exp (-(L.pow k).φ i₀ y / 2))) :
    ∀ s ∈ (L.pow k).sections,
      ∫ x, (L.pow k).val (G - p) x * conj ((L.pow k).val s x) ∂V = 0 := by
  have hH := L.system.isSectionSpace k
  set v := G - p
  intro s hs
  have hsc : ∀ i, ContinuousOn (s i) ((L.pow k).U i) := fun i ↦ (hs.1 i).continuousOn
  have hsH : (L.pow k).val s ∈ L.system.H k := Submodule.mem_map_of_mem hs
  have hint : ∀ {u : (L.pow k).ι → X → ℂ}, (∀ i j, ∀ x ∈ (L.pow k).U i ∩ (L.pow k).U j,
      u i x = (L.pow k).g i j x * u j x) → (∀ i, ContinuousOn (u i) ((L.pow k).U i)) →
      Integrable (fun x ↦ (L.pow k).val s x * conj ((L.pow k).val u x)) V := fun hu huc ↦
    ((L.pow k).continuous_val_mul_conj hs.2.1 hu hsc huc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : ∫ x, (L.pow k).val s x * conj ((L.pow k).val p x) ∂V =
      ∫ x, (L.pow k).val s x * conj ((L.pow k).val G x) ∂V := by
    rw [hpair s hs]
    have h2 : ∀ x, (L.pow k).val s x * conj ((L.pow k).val p x) =
        conj μ * ((L.pow k).val s x * kernel V (L.system.H k) y x) := fun x ↦ by
      rw [hpval, map_mul, conj_kernel]
      ring
    simp_rw [h2]
    rw [integral_const_mul, reproducing hH hsH y, hval s hs.2.1, ← mul_assoc,
      Complex.conj_mul', hμ, Complex.ofReal_one, one_pow, one_mul]
    change s i₀ y * Real.exp (-(k * L.φ i₀ y) / 2) = _
    rfl
  have h3 : ∫ x, (L.pow k).val s x * conj ((L.pow k).val v x) ∂V = 0 := by
    have h4 : ∀ x, (L.pow k).val s x * conj ((L.pow k).val v x) =
        (L.pow k).val s x * conj ((L.pow k).val G x) -
          (L.pow k).val s x * conj ((L.pow k).val p x) := fun x ↦ by
      have : (L.pow k).val v x = (L.pow k).val G x - (L.pow k).val p x :=
        congrFun (map_sub (L.pow k).valₗ G p) x
      rw [this, map_sub, mul_sub]
    simp_rw [h4]
    rw [integral_sub (hint hGs.2 fun i ↦ (hGs.1 i).continuousOn)
      (hint hps.2.1 fun i ↦ (hps.1 i).continuousOn), h1, sub_self]
  have h5 : ∀ x, (L.pow k).val v x * conj ((L.pow k).val s x) =
      conj ((L.pow k).val s x * conj ((L.pow k).val v x)) := fun x ↦ by
    rw [map_mul, Complex.conj_conj, mul_comm]
  simp_rw [h5]
  rw [integral_conj, h3, map_zero]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- `e^t (G - p)` is a smooth section for the twisted metric. -/
private theorem isSmoothSection_twist_exp_mul {E : HermitianLineBundle n X} {t : X → ℝ}
    (ht : ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ) ∞ t) {G p : E.ι → X → ℂ} (hG : E.IsSmoothSection G)
    (hp : p ∈ E.sections) :
    (E.twist t ht).IsSmoothSection fun l x ↦ (Real.exp (t x) : ℂ) * (G - p) l x := by
  refine ⟨fun i ↦ ?_, fun i j x hx ↦ ?_⟩
  · have h1 : ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ, ℂ) ∞ (fun x ↦ (Real.exp (t x) : ℂ)) (E.U i) :=
      ((Complex.ofRealCLM.contDiff.comp Real.contDiff_exp).comp_contMDiff ht).contMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ, ℂ) ∞ ((G - p) i) (E.U i) :=
      (hG.1 i).sub fun x hx ↦ (contMDiffAt_restrictScalars_of_mdifferentiableOn (E.isOpen_U _)
        (hp.1 i) hx).contMDiffWithinAt
    exact fun x hx ↦ (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ) (n := ∞)).contDiffAt.comp_contMDiffWithinAt
      ((h1.prodMk_space h2) x hx)
  · have h1 : G i x = E.g i j x * G j x := hG.2 i j x hx
    have h2 : p i x = E.g i j x * p j x := hp.2.1 i j x hx
    change (Real.exp (t x) : ℂ) * (G i x - p i x) =
      E.g i j x * ((Real.exp (t x) : ℂ) * (G j x - p j x))
    rw [h1, h2]
    ring

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- If `v` is orthogonal to `s`, then `‖v‖²` in `L²(e^t)` is at most the distance of `e^t v`
to `s` for the metric twisted by `t`. -/
private theorem integral_sq_exp_le_twist [IsFiniteMeasure V] (k : ℕ) {t : X → ℝ}
    (ht : ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ) ∞ t) {v s : (L.pow k).ι → X → ℂ}
    (hvt : ∀ i j, ∀ x ∈ (L.pow k).U i ∩ (L.pow k).U j, v i x = (L.pow k).g i j x * v j x)
    (hvc : ∀ i, ContinuousOn (v i) ((L.pow k).U i))
    (hgs : ((L.pow k).twist t ht).IsSmoothSection fun l x ↦ (Real.exp (t x) : ℂ) * v l x)
    (hsL : s ∈ (L.pow k).sections)
    (horth : ∫ x, (L.pow k).val v x * conj ((L.pow k).val s x) ∂V = 0) :
    ∫ x, ‖(L.pow k).val v x‖ ^ 2 * Real.exp (t x) ∂V ≤
      ∫ x, ‖((L.pow k).twist t ht).val
        ((fun l x ↦ (Real.exp (t x) : ℂ) * v l x : (L.pow k).ι → X → ℂ) - s) x‖ ^ 2 ∂V := by
  set E := (L.pow k).twist t ht
  set g : (L.pow k).ι → X → ℂ := fun l x ↦ (Real.exp (t x) : ℂ) * v l x
  have hg2 : ∀ i j, ∀ x ∈ (L.pow k).U i ∩ (L.pow k).U j,
      g i x = (L.pow k).g i j x * g j x := hgs.2
  set I := ∫ x, ‖(L.pow k).val v x‖ ^ 2 * Real.exp (t x) ∂V with hI
  set J := ∫ x, ‖E.val (g - s) x‖ ^ 2 ∂V with hJ
  have hsc : ∀ i, ContinuousOn (s i) ((L.pow k).U i) := fun i ↦ (hsL.1 i).continuousOn
  have hgc : ∀ i, ContinuousOn (g i) ((L.pow k).U i) := fun i ↦ (hgs.1 i).continuousOn
  have hgst : ∀ i j, ∀ x ∈ (L.pow k).U i ∩ (L.pow k).U j,
      (g - s) i x = (L.pow k).g i j x * (g - s) j x := fun i j x hx ↦ by
    have h1 : g i x = (L.pow k).g i j x * g j x := hg2 i j x hx
    simp only [Pi.sub_apply, h1, hsL.2.1 i j x hx, mul_sub]
  have hint : ∀ {u : X → ℂ}, Continuous u → Integrable u V := fun hu ↦
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintR : ∀ {u : X → ℝ}, Continuous u → Integrable u V := fun hu ↦
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgval : ∀ x, (L.pow k).val g x = Real.exp (t x) * (L.pow k).val v x :=
    fun x ↦ by
      change (Real.exp (t x) : ℂ) * v _ x * _ = _ * (v _ x * _)
      ring
  have hIc : (I : ℂ) = ∫ x, (L.pow k).val v x * conj ((L.pow k).val (g - s) x) ∂V := by
    have h1 : ∀ x, (L.pow k).val v x * conj ((L.pow k).val (g - s) x) =
        (L.pow k).val v x * conj ((L.pow k).val g x) -
          (L.pow k).val v x * conj ((L.pow k).val s x) := fun x ↦ by
      have : (L.pow k).val (g - s) x = (L.pow k).val g x - (L.pow k).val s x :=
        congrFun (map_sub (L.pow k).valₗ g s) x
      rw [this, map_sub, mul_sub]
    simp_rw [h1]
    rw [integral_sub (hint ((L.pow k).continuous_val_mul_conj hvt hg2 hvc hgc))
      (hint ((L.pow k).continuous_val_mul_conj hvt hsL.2.1 hvc hsc)), horth, sub_zero,
      hI, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change ((‖(L.pow k).val v x‖ ^ 2 * Real.exp (t x) : ℝ) : ℂ) =
      (L.pow k).val v x * conj ((L.pow k).val g x)
    rw [hgval, map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj']
    push_cast
    ring
  have hI0 : 0 ≤ I := integral_nonneg fun x ↦ by positivity
  have hvn := (L.pow k).continuous_norm_val ⟨hvc, hvt⟩
  have hgn := (L.pow k).continuous_norm_val
    ⟨fun i ↦ (hgc i).sub (hsc i), hgst⟩
  have hτc : Continuous t := ht.continuous
  have hJ' : ∀ x, ‖E.val (g - s) x‖ ^ 2 =
      ‖(L.pow k).val (g - s) x‖ ^ 2 * Real.exp (-t x) := fun x ↦ by
    have h0 : E.val (g - s) x = (L.pow k).val (g - s) x * Real.exp (-t x / 2) :=
      (L.pow k).val_twist _ ht (g - s) x
    rw [h0, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  have h2 : I ≤ (I + J) / 2 := by
    have h3 : I = ‖(I : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hI0]
    have hi1 : Integrable (fun x ↦ ‖(L.pow k).val v x‖ ^ 2 * Real.exp (t x)) V :=
      hintR ((hvn.pow 2).mul (Real.continuous_exp.comp hτc))
    have hi2 : Integrable (fun x ↦ ‖E.val (g - s) x‖ ^ 2) V := by
      simp_rw [hJ']
      exact hintR ((hgn.pow 2).mul (Real.continuous_exp.comp hτc.neg))
    nth_rw 1 [h3]
    rw [hIc, hI, hJ, ← integral_add hi1 hi2, ← integral_div]
    refine norm_integral_le_of_norm_le ((hi1.add hi2).div_const 2) (.of_forall fun x ↦ ?_)
    rw [norm_mul, Complex.norm_conj, hJ']
    set a := ‖(L.pow k).val v x‖
    set b := ‖(L.pow k).val (g - s) x‖
    set t := t x
    have h4 : Real.exp (t / 2) * Real.exp (-t / 2) = 1 := by
      rw [← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero]
    have h5 : Real.exp t = Real.exp (t / 2) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h6 : Real.exp (-t) = Real.exp (-t / 2) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h7 := two_mul_le_add_sq (a * Real.exp (t / 2)) (b * Real.exp (-t / 2))
    have h8 : 2 * (a * Real.exp (t / 2)) * (b * Real.exp (-t / 2)) = 2 * (a * b) := by
      linear_combination (2 * a * b) * h4
    rw [h8, mul_pow, mul_pow, ← h5, ← h6] at h7
    change a * b ≤ (a ^ 2 * Real.exp t + b ^ 2 * Real.exp (-t)) / 2
    linarith
  linarith

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- **The twisted estimate**: a multiple `p` of `Π(·, y)` is close to a section supported near
`y`, in `L²(e^τ)`. -/
theorem exists_twisted [IsFiniteMeasure V] [V.IsOpenPosMeasure] :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ y : X,
      ∃ p ∈ (L.pow k).sections, ∃ G : (L.pow k).ι → X → ℂ, (L.pow k).IsSmoothSection G ∧
        (∀ x, D.𝒜.A * (√k)⁻¹ < dist x y → (L.pow k).val G x = 0) ∧
        (∀ x, ‖(L.pow k).val p x‖ = ‖kernel V (L.system.H k) x y‖) ∧
        ∫ x, ‖(L.pow k).val (G - p) x‖ ^ 2 * Real.exp (D.τ ε k y x) ∂V ≤ C * (k : ℝ) ^ n := by
  obtain ⟨Ce, hCe, k₁, hk₁, hpeak⟩ := D.exists_peakSection
  obtain ⟨Cg, K₀, hCg, -, hglue⟩ := GoodAtlas.exists_section_near D.𝒜
  have ha₀ := D.a₀_pos
  have hA : 0 < D.𝒜.A := zero_lt_one.trans_le D.𝒜.one_le_A
  have hM : 0 < D.M := zero_lt_one.trans_le D.one_le_M
  have hR := D.R_pos
  set Q := 2 * D.M ^ 2 + D.R * D.M
  have hQ0 : 0 < Q := by positivity
  set Q' := 8 * Cg * D.𝒜.N * D.M ^ 2 * D.𝒜.A / D.a₀ with hQ'
  have hQ'0 : 0 ≤ Q' := by positivity
  set ε := min 1 (min (D.a₀ / Q) (Q' + 1)⁻¹)
  have hε0 : 0 < ε := lt_min one_pos (lt_min (div_pos ha₀ hQ0) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεQ : ε * Q ≤ D.a₀ :=
    (le_div_iff₀ hQ0).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hεQ' : Q' * ε ^ 2 ≤ 1 := by
    have h1 : ε ≤ (Q' + 1)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ε ^ 2 ≤ (Q' + 1)⁻¹ := by
      refine le_trans ?_ h1
      rw [sq]
      exact mul_le_of_le_one_left hε0.le hε1
    refine (mul_le_mul_of_nonneg_left h2 hQ'0).trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  refine ⟨ε, 8 * Cg * Ce / D.a₀, hε0, by positivity, max k₁ ⌈2 * K₀ / D.a₀⌉₊,
    le_max_of_le_left hk₁, fun k hk y ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₁.trans ((le_max_left _ _).trans hk)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  set K := D.a₀ / 2 * k with hK
  have hKK : K₀ ≤ K := by
    have h1 : 2 * K₀ / D.a₀ ≤ k := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right _ _).trans hk)
    rw [div_le_iff₀ ha₀] at h1
    rw [hK]
    linarith
  obtain ⟨i₀, hyU, G, hGs, hGsupp, hpair, henergy⟩ := hpeak k ((le_max_left _ _).trans hk) y
  obtain ⟨μ, hμ, hval⟩ := (L.pow k).exists_val_eq_unit_mul (i := i₀) hyU
  have hker : (fun x ↦ kernel V (L.system.H k) x y) ∈ L.system.H k := kernel_mem y
  obtain ⟨q, hq, hqk⟩ := Submodule.mem_map.1 hker
  set p := μ • q
  have hps : p ∈ (L.pow k).sections := Submodule.smul_mem _ μ hq
  have hpval : ∀ x, (L.pow k).val p x = μ * kernel V (L.system.H k) x y := fun x ↦ by
    have h1 : (L.pow k).val p = μ • (L.pow k).val q := map_smul (L.pow k).valₗ μ q
    rw [h1]
    exact congrArg (μ * ·) (congrFun hqk x)
  refine ⟨p, hps, G, hGs, hGsupp, fun x ↦ by rw [hpval, norm_mul, hμ, one_mul], ?_⟩
  have hvt : ∀ i j, ∀ x ∈ (L.pow k).U i ∩ (L.pow k).U j,
      (G - p) i x = (L.pow k).g i j x * (G - p) j x := fun i j x hx ↦ by
    simp only [Pi.sub_apply, hGs.2 i j x hx, hps.2.1 i j x hx, mul_sub]
  have hvc : ∀ i, ContinuousOn ((G - p) i) ((L.pow k).U i) := fun i ↦
    (hGs.1 i).continuousOn.sub (hps.1 i).continuousOn
  set v := G - p
  have horth : ∀ s ∈ (L.pow k).sections,
      ∫ x, (L.pow k).val v x * conj ((L.pow k).val s x) ∂V = 0 :=
    integral_val_sub_mul_conj_eq_zero k hGs hps hμ hpval hpair hval
  -- the gluing theorem for the twisted metric
  set E := (L.pow k).twist (D.τ ε k y) (D.contMDiff_τ ε k y)
  set g : (L.pow k).ι → X → ℂ := fun l x ↦ (Real.exp (D.τ ε k y x) : ℂ) * v l x
  have hτs := D.contMDiff_τ ε k y
  have hgs : E.IsSmoothSection g := isSmoothSection_twist_exp_mul hτs hGs hps
  have himg : ∀ j, (D.𝒜.e j).symm '' closedBall (D.𝒜.c j) (4 * D.𝒜.ρ) ⊆ E.U (D.i j) :=
    D.image_subset
  obtain ⟨s', hs, hle'⟩ := hglue E D.i himg K hKK
    (fun j z hz w ↦ D.le_levi_twist hε0.le hεQ k y j hz w) g hgs
  set s : (L.pow k).ι → X → ℂ := s'
  have hle : ∫ x, ‖E.val (g - s) x‖ ^ 2 ∂V ≤ Cg / K * D.𝒜.energy E D.i g := hle'
  have hsL : s ∈ (L.pow k).sections := hs
  set I := ∫ x, ‖(L.pow k).val v x‖ ^ 2 * Real.exp (D.τ ε k y x) ∂V
  set J := ∫ x, ‖E.val (g - s) x‖ ^ 2 ∂V
  have hIJ : I ≤ J := integral_sq_exp_le_twist k hτs hvt hvc hgs hsL (horth s hsL)
  -- conclusion
  have hen := D.energy_twist_le (V := V) hε0.le y (k := k) hGs hps
  have hGen := henergy ε hε0.le hε1
  have hI0 : 0 ≤ I := integral_nonneg fun x ↦ by positivity
  have h1 : I ≤ Cg / K * (2 * (Ce * (k : ℝ) ^ (n + 1)) +
      2 * D.𝒜.N * (ε * (√k * D.M)) ^ 2 * D.𝒜.A * I) := by
    refine hIJ.trans (hle.trans (mul_le_mul_of_nonneg_left (hen.trans ?_) (by positivity)))
    exact add_le_add (mul_le_mul_of_nonneg_left hGen two_pos.le) le_rfl
  have h2 : Cg / K * (2 * (Ce * (k : ℝ) ^ (n + 1)) +
      2 * D.𝒜.N * (ε * (√k * D.M)) ^ 2 * D.𝒜.A * I) =
        4 * Cg * Ce / D.a₀ * (k : ℝ) ^ n + Q' * ε ^ 2 * I / 2 := by
    rw [hK, hQ', mul_pow, mul_pow, Real.sq_sqrt hk0.le, pow_succ]
    field_simp
    ring
  have h3 : Q' * ε ^ 2 * I ≤ I := mul_le_of_le_one_left hI0 hεQ'
  have h4 : 8 * Cg * Ce / D.a₀ * (k : ℝ) ^ n = 2 * (4 * Cg * Ce / D.a₀ * (k : ℝ) ^ n) := by
    ring
  rw [h4]
  linarith

end DecayData

end FM
