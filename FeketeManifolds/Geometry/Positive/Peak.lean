/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Positive.Approx
import FeketeManifolds.Geometry.Regular

/-!
# The approximation property and the peak sections of the local model
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [MeasurableSpace X] [BorelSpace X] {V : Measure X}
  [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X]

namespace PositiveModel

variable {L : HermitianLineBundle n X} (P : PositiveModel L V)

omit [BorelSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The norm of a value of `Lᵏ` in the normal coordinates, against the Gaussian weight. -/
theorem norm_sq_frame (x : X) {z : Cn n} (hz : z ∈ ball (0 : Cn n) P.𝓜.r₀) (k : ℕ)
    {u : (L.pow k).ι → X → ℂ} (hu : ∀ i j, ∀ y ∈ L.U i ∩ L.U j, u i y = L.g i j y ^ k * u j y) :
    ‖u (P.𝓒.i x) (P.𝓜.T₀ x z) * Complex.exp (-k * P.𝓒.q x z)‖ ^ 2 *
        Real.exp (-‖√k • z‖ ^ 2) =
      ‖(L.pow k).val u (P.𝓜.T₀ x z)‖ ^ 2 *
        Real.exp ((k : ℝ) * L.φ (P.𝓒.i x) (P.𝓜.T₀ x z) - 2 * (k * (P.𝓒.q x z).re) -
          ‖√k • z‖ ^ 2) := by
  have hU := P.mem_U x hz
  have h : ‖(L.pow k).val u (P.𝓜.T₀ x z)‖ = ‖u (P.𝓒.i x) (P.𝓜.T₀ x z)‖ *
      Real.exp (-((k : ℝ) * L.φ (P.𝓒.i x) (P.𝓜.T₀ x z)) / 2) :=
    (L.pow k).norm_val_of_trans (i := P.𝓒.i x) hu hU
  have hre : (-(k : ℂ) * P.𝓒.q x z).re = -(k * (P.𝓒.q x z).re) := by simp
  rw [h, norm_mul, Complex.norm_exp, hre, mul_pow, mul_pow]
  simp only [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
  congr 2
  push_cast
  ring

omit [BorelSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The exponent of the error in the weight is bounded where `|√k z| ≤ M` and `M³ ≤ √k`. -/
theorem abs_weight_le (x : X) {z : Cn n} (hz : z ∈ ball (0 : Cn n) P.𝓜.r₀) {k : ℕ} {M : ℝ}
    (hk : 0 < √(k : ℝ)) (hzM : ‖√k • z‖ ≤ M) (hM : M ^ 3 ≤ √k) :
    |(k : ℝ) * L.φ (P.𝓒.i x) (P.𝓜.T₀ x z) - 2 * (k * (P.𝓒.q x z).re) - ‖√k • z‖ ^ 2| ≤
      P.𝓒.C := by
  refine (P.weight_le x hz k).trans ?_
  rw [div_le_iff₀ hk]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hzM 3).trans hM)
    (zero_le_one.trans P.𝓒.one_le_C)

omit [BorelSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- A point `w` with `‖w‖ < M < r₀√k` comes from a point of the ball of the chart. -/
private theorem mem_ball_of_scaled {k : ℕ} (hk : 0 < √(k : ℝ)) {M : ℝ}
    (hM : M < P.𝓜.r₀ * √k) {w : Cn n} (hw : ‖w‖ < M) :
    (√(k : ℝ))⁻¹ • w ∈ ball (0 : Cn n) P.𝓜.r₀ ∧ √(k : ℝ) • (√(k : ℝ))⁻¹ • w = w := by
  refine ⟨?_, smul_inv_smul₀ hk.ne' w⟩
  rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hk.le, inv_mul_lt_iff₀ hk,
    mul_comm]
  exact hw.trans hM

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The first estimate of an approximation: the error in the scaled coordinate. -/
theorem setIntegral_error_le [IsFiniteMeasure V] (x : X) {k : ℕ} (hk : 0 < √(k : ℝ)) {M : ℝ}
    (hM : M ^ 3 ≤ √k) (hMr : M < P.𝓜.r₀ * √k) {f : Cn n → ℂ} {g u : (L.pow k).ι → X → ℂ}
    (hg : ∀ z ∈ ball (0 : Cn n) P.𝓜.r₀, g (P.𝓒.i x) (P.𝓜.T₀ x z) =
      cutFun M k f (fun z ↦ Complex.exp (k * P.𝓒.q x z)) z)
    (hgt : ∀ i j, ∀ y ∈ L.U i ∩ L.U j, g i y = L.g i j y ^ k * g j y)
    (hu : u ∈ (L.pow k).sections) (hc : Continuous fun y ↦ ‖(L.pow k).val (g - u) y‖)
    (hM0 : 0 < M) (hf : DifferentiableOn ℂ f (ball 0 (2 * M))) :
    IntegrableOn (fun w ↦ ‖cutoff M w * f w - P.𝓜.loc x k ((L.pow k).val u) w‖ ^ 2 *
        Real.exp (-‖w‖ ^ 2)) (ball 0 M) ∧
      ∫ w in ball (0 : Cn n) M, ‖cutoff M w * f w - P.𝓜.loc x k ((L.pow k).val u) w‖ ^ 2 *
          Real.exp (-‖w‖ ^ 2) ≤
        Real.exp P.𝓒.C * (k : ℝ) ^ n * P.𝓜.C * ∫ y, ‖(L.pow k).val (g - u) y‖ ^ 2 ∂V := by
  set F : X → ℝ := fun y ↦ ‖(L.pow k).val (g - u) y‖ ^ 2
  have hFc : Continuous F := hc.pow 2
  set G : Cn n → ℝ := fun w ↦ F (P.𝓜.T₀ x ((√(k : ℝ))⁻¹ • w))
  have htr : ∀ i j, ∀ y ∈ L.U i ∩ L.U j, (g - u) i y = L.g i j y ^ k * (g - u) j y := by
    intro i j y hy
    have h1 : g i y = L.g i j y ^ k * g j y := hgt i j y hy
    have h2 : u i y = L.g i j y ^ k * u j y := hu.2.1 i j y hy
    change g i y - u i y = L.g i j y ^ k * (g j y - u j y)
    rw [h1, h2, mul_sub]
  have hpt : ∀ w ∈ ball (0 : Cn n) M,
      ‖cutoff M w * f w - P.𝓜.loc x k ((L.pow k).val u) w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) ≤
        Real.exp P.𝓒.C * G w := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    obtain ⟨hz, hzw⟩ := P.mem_ball_of_scaled hk hMr hw
    set z := (√(k : ℝ))⁻¹ • w
    have hfr := P.frame_eq x z hz k u hu
    have hloc : P.𝓜.loc x k ((L.pow k).val u) w =
        u (P.𝓒.i x) (P.𝓜.T₀ x z) * Complex.exp (-k * P.𝓒.q x z) := hfr
    have hchi : (cutoff M w : ℂ) * f w =
        g (P.𝓒.i x) (P.𝓜.T₀ x z) * Complex.exp (-k * P.𝓒.q x z) := by
      rw [hg z hz, cutFun, hzw, mul_assoc _ (Complex.exp _), ← Complex.exp_add]
      simp
    have hd : (cutoff M w : ℂ) * f w - P.𝓜.loc x k ((L.pow k).val u) w =
        (g - u) (P.𝓒.i x) (P.𝓜.T₀ x z) * Complex.exp (-k * P.𝓒.q x z) := by
      rw [hchi, hloc]
      exact (sub_mul _ _ _).symm
    rw [hd]
    conv_lhs => rw [← hzw]
    rw [P.norm_sq_frame x hz k htr, mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    exact (le_abs_self _).trans (P.abs_weight_le x hz hk (by rw [hzw]; exact hw.le) hM)
  have hMk : M / √k < P.𝓜.r₀ := by rwa [div_lt_iff₀ hk]
  have hFint : IntegrableOn (fun z ↦ F (P.𝓜.T₀ x z)) (ball 0 (M / √k)) := by
    refine (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : Cn n) (M / √k))
      (hFc.comp_continuousOn ((P.𝓜.continuousOn_T₀ (mem_univ x)).mono
        (closedBall_subset_ball hMk)))).mono_set ball_subset_closedBall
  have hGc : ContinuousOn G (closedBall 0 M) := by
    refine hFc.comp_continuousOn ((P.𝓜.continuousOn_T₀ (mem_univ x)).comp
      (continuous_const_smul _).continuousOn fun w hw ↦ ?_)
    rw [mem_closedBall_zero_iff] at hw
    exact (P.mem_ball_of_scaled hk (M := (M + P.𝓜.r₀ * √k) / 2) (by linarith)
      (by linarith)).1
  have hGint : IntegrableOn G (ball 0 M) :=
    (hGc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hscale : ∫ w in ball (0 : Cn n) M, G w =
      (k : ℝ) ^ n * ∫ z in ball (0 : Cn n) (M / √k), F (P.𝓜.T₀ x z) := by
    have h := setIntegral_ball_comp_sqrt hk (M / √k) G
    rw [mul_div_cancel₀ _ hk.ne'] at h
    have hGz : ∀ z, G (√k • z) = F (P.𝓜.T₀ x z) := fun z ↦ by
      simp only [G, inv_smul_smul₀ hk.ne']
    simp only [hGz] at h
    have hkn : (k : ℝ) ^ n ≠ 0 := by
      have : (0 : ℝ) < k := Real.sqrt_pos.1 hk
      positivity
    rw [h, mul_inv_cancel_left₀ hkn]
  have hmeas : AEStronglyMeasurable
      (fun w ↦ ‖cutoff M w * f w - P.𝓜.loc x k ((L.pow k).val u) w‖ ^ 2 * Real.exp (-‖w‖ ^ 2))
      (volume.restrict (ball (0 : Cn n) M)) := by
    have hloc : ContinuousOn (P.𝓜.loc x k ((L.pow k).val u)) (ball 0 M) := by
      have h1 := (P.𝓜.holo x (mem_univ x) k ((L.pow k).val u)
        (Submodule.mem_map_of_mem hu)).continuousOn
      refine h1.comp (continuous_const_smul (√(k : ℝ))⁻¹).continuousOn fun w hw ↦ ?_
      exact (P.mem_ball_of_scaled hk hMr (mem_ball_zero_iff.1 hw)).1
    have hfc : ContinuousOn (fun w ↦ (cutoff M w : ℂ) * f w) (ball 0 M) := by
      refine (Complex.continuous_ofReal.comp (contDiff_cutoff M).continuous).continuousOn.mul
        (hf.continuousOn.mono (ball_subset_ball ?_))
      linarith
    exact (((hfc.sub hloc).norm.pow 2).mul (by fun_prop)).aestronglyMeasurable measurableSet_ball
  have hint : IntegrableOn (fun w ↦ ‖cutoff M w * f w - P.𝓜.loc x k ((L.pow k).val u) w‖ ^ 2 *
      Real.exp (-‖w‖ ^ 2)) (ball 0 M) := by
    refine Integrable.mono' (hGint.const_mul (Real.exp P.𝓒.C)) hmeas
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun w hw ↦ ?_))
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt w hw
  refine ⟨hint, (setIntegral_mono_on hint (hGint.const_mul _) measurableSet_ball hpt).trans ?_⟩
  rw [integral_const_mul, hscale, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (Real.exp_nonneg _)
  exact P.𝓜.setIntegral_comp_le (mem_univ x) isOpen_ball (ball_subset_ball hMk.le) hFc
    (fun _ ↦ sq_nonneg _) hFint

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The integral over the annulus is at most the integral over the ball. -/
private theorem annulusInt_le {M : ℝ} (hM : 0 < M) {f : Cn n → ℂ}
    (hf : ContinuousOn f (closedBall 0 M)) :
    annulusInt M f ≤ ∫ w in ball (0 : Cn n) M, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) := by
  have hi : IntegrableOn (fun w ↦ ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) (closedBall (0 : Cn n) M) :=
    ((hf.norm.pow 2).mul (by fun_prop)).integrableOn_compact (isCompact_closedBall _ _)
  have hae : ball (0 : Cn n) M =ᵐ[volume] closedBall 0 M := by
    rcases subsingleton_or_nontrivial (Cn n) with h | h
    · have he : ball (0 : Cn n) M = closedBall 0 M := by
        refine ball_subset_closedBall.antisymm fun w _ ↦ ?_
        rw [Subsingleton.elim w 0]
        exact mem_ball_self hM
      rw [he]
    refine ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume _ _).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  rw [setIntegral_congr_set hae]
  exact setIntegral_mono_set hi (Eventually.of_forall fun _ ↦ by positivity)
    (Eventually.of_forall sdiff_subset)

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- **Lemma 16** in the local model. -/
theorem hasApprox [IsFiniteMeasure V] (hL : L.IsPositive) : P.𝓜.HasApprox := by
  obtain ⟨Cχ, hCχ, hχ⟩ := exists_fderiv_cutoff_le n
  obtain ⟨Ca, hCa, k₁, hk₁, happ⟩ := P.exists_section_cutoff hL
  have hCJ : 0 < P.𝓜.C := zero_lt_one.trans_le P.𝓜.one_le_C
  set C := max Cχ (Ca * (Real.exp P.𝓒.C * P.𝓜.C + 1))
  refine ⟨C, lt_of_lt_of_le hCχ (le_max_left _ _), fun M hM ↦ ?_⟩
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hr := P.𝓜.r₀_pos
  set N := ⌈(M ^ 3) ^ 2 + (2 * M / P.𝓜.r₀) ^ 2⌉₊ + 1
  refine ⟨max k₁ N, le_max_of_le_left hk₁, fun k hk ↦ ?_⟩
  have hNk : (M ^ 3) ^ 2 + (2 * M / P.𝓜.r₀) ^ 2 < k := by
    refine (Nat.le_ceil _).trans_lt ?_
    exact_mod_cast Nat.lt_of_succ_le ((le_max_right _ _).trans hk)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hNk
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hM3 : M ^ 3 ≤ √k := by
    refine Real.le_sqrt_of_sq_le ?_
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hNk.le
  have hMr : 2 * M < P.𝓜.r₀ * √k := by
    have h1 : 2 * M / P.𝓜.r₀ < √k := by
      refine Real.lt_sqrt_of_sq_lt ?_
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans_lt hNk
    rwa [div_lt_iff₀' hr] at h1
  refine ⟨hMr, cutoff M, (contDiff_cutoff M).continuous,
    fun w ↦ ⟨cutoff_nonneg M w, cutoff_le_one M w⟩, fun w hw ↦ cutoff_eq_one hM0 hw,
    fun w hw ↦ cutoff_eq_zero hM0 hw, fun w w' ↦ ?_, fun x _ f hf ↦ ?_⟩
  · refine (abs_cutoff_sub_le (hχ M hM0) w w').trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) hM0.le)
      dist_nonneg
  obtain ⟨u, hu, g, htr, -, hg, hg0, hc, hle⟩ :=
    happ k ((le_max_left _ _).trans hk) M hM hM3 hMr x f hf
  have hM2 : M < P.𝓜.r₀ * √k := by linarith
  obtain ⟨-, herr⟩ := P.setIntegral_error_le x hsk hM3 hM2 hg htr hu hc hM0 hf
  set F : X → ℝ := fun y ↦ ‖(L.pow k).val (g - u) y‖ ^ 2
  set I := ∫ w in ball (0 : Cn n) M, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  have haI : annulusInt M f ≤ I :=
    annulusInt_le hM0 (hf.continuousOn.mono (closedBall_subset_ball (by linarith)))
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  have hFI : (k : ℝ) ^ n * ∫ y, F y ∂V ≤ Ca / M ^ 2 * I := by
    refine (mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_left haI
      (by positivity))) hkn.le).trans_eq ?_
    field_simp
  have hfin : ∀ B : ℝ, 0 ≤ B → B ≤ Real.exp P.𝓒.C * P.𝓜.C + 1 →
      B * (Ca / M ^ 2 * I) ≤ C / M ^ 2 * I := by
    intro B _ hB
    have h1 : Ca * B ≤ C := (mul_le_mul_of_nonneg_left hB hCa.le).trans (le_max_right _ _)
    rw [show B * (Ca / M ^ 2 * I) = Ca * B / M ^ 2 * I by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (by positivity)) hI0
  refine ⟨(L.pow k).val u, Submodule.mem_map_of_mem hu, ?_, ?_⟩
  · refine herr.trans ?_
    have h1 : Real.exp P.𝓒.C * (k : ℝ) ^ n * P.𝓜.C * ∫ y, F y ∂V =
        (Real.exp P.𝓒.C * P.𝓜.C) * ((k : ℝ) ^ n * ∫ y, F y ∂V) := by ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_left hFI (by positivity)).trans
      (hfin _ (by positivity) (le_add_of_nonneg_right zero_le_one))
  · have himg : P.𝓜.T x k '' ball 0 M = P.𝓜.T₀ x '' ball 0 (M / √k) := by
      change (fun w ↦ P.𝓜.T₀ x ((√(k : ℝ))⁻¹ • w)) '' ball 0 M = _
      rw [← image_image (P.𝓜.T₀ x) (fun w : Cn n ↦ (√(k : ℝ))⁻¹ • w), image_smul,
        _root_.smul_ball (inv_ne_zero hsk.ne'), smul_zero, norm_inv,
        Real.norm_of_nonneg hsk.le, inv_mul_eq_div]
    have h1 : ∫ y in (P.𝓜.T x k '' ball 0 M)ᶜ, ‖(L.pow k).val u y‖ ^ 2 ∂V ≤ ∫ y, F y ∂V := by
      have hm : MeasurableSet (P.𝓜.T x k '' ball 0 M)ᶜ := by
        rw [himg]
        refine (P.𝓜.volume_image x (mem_univ x) _ (ball_subset_ball ?_)
          measurableSet_ball).1.compl
        rw [div_le_iff₀ hsk]
        exact hM2.le
      have h2 : ∫ y in (P.𝓜.T x k '' ball 0 M)ᶜ, ‖(L.pow k).val u y‖ ^ 2 ∂V =
          ∫ y in (P.𝓜.T x k '' ball 0 M)ᶜ, F y ∂V := by
        refine setIntegral_congr_fun hm fun y hy ↦ ?_
        rw [himg] at hy
        have h3 : (L.pow k).val (g - u) y = (L.pow k).val g y - (L.pow k).val u y :=
          congrFun (map_sub (L.pow k).valₗ g u) y
        simp only [F, h3, hg0 y hy, zero_sub, norm_neg]
      rw [h2]
      exact setIntegral_le_integral ((hc.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall fun _ ↦ sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left h1 hkn.le).trans (hFI.trans ?_)
    have := hfin 1 zero_le_one (le_add_of_nonneg_left (by positivity))
    rwa [one_mul] at this

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The annulus integral of the constant function `1` is exponentially small. -/
private theorem annulusInt_one_le {M : ℝ} (hM : 0 ≤ M) :
    annulusInt M (fun _ : Cn n ↦ 1) ≤
      Real.exp (-M ^ 2 / 8) * ∫ w : Cn n, Real.exp (-(1 / 2) * ‖w‖ ^ 2) := by
  have hi := integrable_exp_neg_mul_sq_norm (n := n) (one_half_pos (α := ℝ))
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
    (hi.const_mul (Real.exp (-M ^ 2 / 8))).integrableOn
    ((ae_restrict_iff' (measurableSet_closedBall.diff measurableSet_ball)).2
      (Eventually.of_forall fun w hw ↦ ?_))).trans ?_
  · have h2 : M / 2 ≤ ‖w‖ := not_lt.1 fun h ↦ hw.2 (mem_ball_zero_iff.2 h)
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    simp only [norm_one, one_pow, one_mul, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)) (Real.exp_nonneg _)

omit [BorelSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The pointwise estimate of the weight against the Gaussian, with the density of the volume. -/
private theorem density_le (x : X) {k : ℕ} (hk : 1 ≤ √(k : ℝ)) {M : ℝ} (hM : M ^ 3 ≤ √k)
    (hMr : M < P.𝓜.r₀ * √k) {w : Cn n} (hw : ‖w‖ < M) {t : ℝ}
    (ht : |t| ≤ P.𝓒.C * ‖w‖ ^ 3 / √k) :
    P.𝓜.J₀ x ((√(k : ℝ))⁻¹ • w) * Real.exp (-‖w‖ ^ 2 - t) ≤
      P.𝓜.D x * (Real.exp (-‖w‖ ^ 2) +
        (P.𝓒.C * Real.exp P.𝓒.C * (‖w‖ ^ 3 * Real.exp (-‖w‖ ^ 2)) +
          P.𝓜.C ^ 2 * (‖w‖ ^ 1 * Real.exp (-‖w‖ ^ 2)) +
          P.𝓒.C * Real.exp P.𝓒.C * P.𝓜.C ^ 2 * (‖w‖ ^ 4 * Real.exp (-‖w‖ ^ 2))) / √k) := by
  have hsk : 0 < √(k : ℝ) := zero_lt_one.trans_le hk
  have hC : 1 ≤ P.𝓒.C := P.𝓒.one_le_C
  have hC' : 1 ≤ P.𝓜.C := P.𝓜.one_le_C
  obtain ⟨hz, -⟩ := P.mem_ball_of_scaled hsk hMr hw
  set z := (√(k : ℝ))⁻¹ • w with hzdef
  have hzn : ‖z‖ = ‖w‖ / √k := by
    rw [hzdef, norm_smul, norm_inv, Real.norm_of_nonneg hsk.le, inv_mul_eq_div]
  have hJ := P.𝓜.J_mem x (mem_univ x) z hz
  have h0 := P.𝓜.J_mem x (mem_univ x) 0 (mem_ball_self P.𝓜.r₀_pos)
  have hD : P.𝓜.C⁻¹ ≤ P.𝓜.D x := h0.1
  have hD0 : 0 < P.𝓜.D x := lt_of_lt_of_le (by positivity) hD
  set β := P.𝓜.C ^ 2 with hβ
  set α := P.𝓒.C * Real.exp P.𝓒.C with hα
  have hJD : P.𝓜.J₀ x z ≤ P.𝓜.D x * (1 + β * ‖w‖ / √k) := by
    have h1 : P.𝓜.J₀ x z - P.𝓜.D x ≤ P.𝓜.C * ‖z‖ := (le_abs_self _).trans hJ.2.2
    have h2 : P.𝓜.C ≤ P.𝓜.D x * β := by
      have := mul_le_mul_of_nonneg_right hD (show 0 ≤ β by positivity)
      rwa [hβ, pow_two, inv_mul_cancel_left₀ (by positivity), ← pow_two, ← hβ] at this
    have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg z)
    rw [hzn] at h1 h3
    have : P.𝓜.D x * β * (‖w‖ / √k) = P.𝓜.D x * (β * ‖w‖ / √k) := by ring
    rw [mul_add, mul_one]
    linarith
  have htC : |t| ≤ P.𝓒.C := by
    refine ht.trans ?_
    rw [div_le_iff₀ hsk]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hw.le 3).trans hM)
      (by positivity)
  have hexp : Real.exp (-t) ≤ 1 + α * ‖w‖ ^ 3 / √k := by
    have h1 : Real.exp (-t) - 1 ≤ |t| * Real.exp |t| := by
      have h3 : Real.exp (-t) - 1 ≤ -t * Real.exp (-t) := by
        have h4 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_nonneg (-t))
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h4
        linarith
      refine h3.trans (mul_le_mul (neg_le_abs t) (Real.exp_le_exp.2 (neg_le_abs t))
        (Real.exp_nonneg _) (abs_nonneg _))
    have h5 : |t| * Real.exp |t| ≤ P.𝓒.C * ‖w‖ ^ 3 / √k * Real.exp P.𝓒.C :=
      mul_le_mul ht (Real.exp_le_exp.2 htC) (Real.exp_nonneg _) (by positivity)
    have : P.𝓒.C * ‖w‖ ^ 3 / √k * Real.exp P.𝓒.C = α * ‖w‖ ^ 3 / √k := by
      rw [hα]
      ring
    linarith
  rw [sub_eq_add_neg, Real.exp_add]
  have h1 : (1 + β * ‖w‖ / √k) * (1 + α * ‖w‖ ^ 3 / √k) ≤
      1 + (α * ‖w‖ ^ 3 + β * ‖w‖ + α * β * ‖w‖ ^ 4) / √k := by
    have h2 : α * β * ‖w‖ ^ 4 / √k / √k ≤ α * β * ‖w‖ ^ 4 / √k := div_le_self (by positivity) hk
    have h3 : (1 + β * ‖w‖ / √k) * (1 + α * ‖w‖ ^ 3 / √k) =
        1 + β * ‖w‖ / √k + α * ‖w‖ ^ 3 / √k + α * β * ‖w‖ ^ 4 / √k / √k := by ring
    rw [h3, add_div, add_div]
    linarith
  calc P.𝓜.J₀ x z * (Real.exp (-‖w‖ ^ 2) * Real.exp (-t))
      ≤ (P.𝓜.D x * (1 + β * ‖w‖ / √k)) *
          (Real.exp (-‖w‖ ^ 2) * (1 + α * ‖w‖ ^ 3 / √k)) :=
        mul_le_mul hJD (mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg _)) (by positivity)
          (by positivity)
    _ = P.𝓜.D x * (Real.exp (-‖w‖ ^ 2) *
          ((1 + β * ‖w‖ / √k) * (1 + α * ‖w‖ ^ 3 / √k))) := by ring
    _ ≤ P.𝓜.D x * (Real.exp (-‖w‖ ^ 2) *
          (1 + (α * ‖w‖ ^ 3 + β * ‖w‖ + α * β * ‖w‖ ^ 4) / √k)) := by
        gcongr
    _ = _ := by
        rw [pow_one]
        ring

/-- The integral of the majorant of the density of a peak section. -/
private theorem majorant_integral (D α β s : ℝ) :
    Integrable (fun w : Cn n ↦ D * (Real.exp (-‖w‖ ^ 2) +
      (α * (‖w‖ ^ 3 * Real.exp (-‖w‖ ^ 2)) + β * (‖w‖ ^ 1 * Real.exp (-‖w‖ ^ 2)) +
        α * β * (‖w‖ ^ 4 * Real.exp (-‖w‖ ^ 2))) / s)) ∧
    ∫ w : Cn n, D * (Real.exp (-‖w‖ ^ 2) +
      (α * (‖w‖ ^ 3 * Real.exp (-‖w‖ ^ 2)) + β * (‖w‖ ^ 1 * Real.exp (-‖w‖ ^ 2)) +
        α * β * (‖w‖ ^ 4 * Real.exp (-‖w‖ ^ 2))) / s) =
      D * (Real.pi ^ n + (α * (∫ w : Cn n, ‖w‖ ^ 3 * Real.exp (-‖w‖ ^ 2)) +
        β * (∫ w : Cn n, ‖w‖ ^ 1 * Real.exp (-‖w‖ ^ 2)) +
        α * β * ∫ w : Cn n, ‖w‖ ^ 4 * Real.exp (-‖w‖ ^ 2)) / s) := by
  have he := integrable_exp_neg_mul_sq_norm (n := n) (one_pos (α := ℝ))
  simp only [neg_mul, one_mul] at he
  have h3i := (integrable_pow_norm_mul_exp n 3).const_mul α
  have h1i := (integrable_pow_norm_mul_exp n 1).const_mul β
  have h4i := (integrable_pow_norm_mul_exp n 4).const_mul (α * β)
  have h31 : Integrable fun w : Cn n ↦ α * (‖w‖ ^ 3 * Real.exp (-‖w‖ ^ 2)) +
      β * (‖w‖ ^ 1 * Real.exp (-‖w‖ ^ 2)) := h3i.add h1i
  have hsum : Integrable fun w : Cn n ↦ α * (‖w‖ ^ 3 * Real.exp (-‖w‖ ^ 2)) +
      β * (‖w‖ ^ 1 * Real.exp (-‖w‖ ^ 2)) + α * β * (‖w‖ ^ 4 * Real.exp (-‖w‖ ^ 2)) :=
    h31.add h4i
  have hsd : Integrable fun w : Cn n ↦ (α * (‖w‖ ^ 3 * Real.exp (-‖w‖ ^ 2)) +
      β * (‖w‖ ^ 1 * Real.exp (-‖w‖ ^ 2)) + α * β * (‖w‖ ^ 4 * Real.exp (-‖w‖ ^ 2))) / s :=
    hsum.div_const _
  refine ⟨(he.add hsd).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add he hsd, integral_div, integral_add h31 h4i,
    integral_add h3i h1i, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_exp_neg_sq_norm]

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The norm of the cut-off section of the peak. -/
private theorem exists_integral_peak_le : ∃ m : ℝ, 0 ≤ m ∧
    ∀ (x : X) (k : ℕ) (M : ℝ), 1 ≤ √(k : ℝ) → M ^ 3 ≤ √k → M < P.𝓜.r₀ * √k →
      ∀ g : (L.pow k).ι → X → ℂ,
        (∀ z ∈ ball (0 : Cn n) P.𝓜.r₀, g (P.𝓒.i x) (P.𝓜.T₀ x z) =
          cutFun M k (fun _ ↦ 1) (fun z ↦ Complex.exp (k * P.𝓒.q x z)) z) →
        (∀ i j, ∀ y ∈ (L.pow k).U i ∩ (L.pow k).U j, g i y = (L.pow k).g i j y * g j y) →
        (∀ y ∉ P.𝓜.T₀ x '' ball 0 (M / √k), (L.pow k).val g y = 0) →
        (Continuous fun y ↦ ‖(L.pow k).val g y‖) →
        (k : ℝ) ^ n * ∫ y, ‖(L.pow k).val g y‖ ^ 2 ∂V ≤
          P.𝓜.D x * (Real.pi ^ n + m / √k) := by
  set α := P.𝓒.C * Real.exp P.𝓒.C
  set β := P.𝓜.C ^ 2
  have hC : 1 ≤ P.𝓒.C := P.𝓒.one_le_C
  have hC' : 1 ≤ P.𝓜.C := P.𝓜.one_le_C
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  set μ : ℕ → ℝ := fun j ↦ ∫ w : Cn n, ‖w‖ ^ j * Real.exp (-‖w‖ ^ 2)
  have hμ0 : ∀ j, 0 ≤ μ j := fun j ↦ integral_nonneg fun _ ↦ by positivity
  refine ⟨α * μ 3 + β * μ 1 + α * β * μ 4,
    add_nonneg (add_nonneg (mul_nonneg hα0 (hμ0 _)) (mul_nonneg hβ0 (hμ0 _)))
      (mul_nonneg (mul_nonneg hα0 hβ0) (hμ0 _)), ?_⟩
  intro x k M hk hM hMr g hg hgt hg0 hc
  have hsk : 0 < √(k : ℝ) := zero_lt_one.trans_le hk
  have hMk : M / √k < P.𝓜.r₀ := by rwa [div_lt_iff₀ hsk]
  set G : X → ℝ := fun y ↦ ‖(L.pow k).val g y‖ ^ 2
  have hGc : Continuous G := hc.pow 2
  set H : Cn n → ℝ := fun w ↦
    P.𝓜.J₀ x ((√(k : ℝ))⁻¹ • w) * G (P.𝓜.T₀ x ((√(k : ℝ))⁻¹ • w))
  have h1 : ∫ y, G y ∂V = ∫ y in P.𝓜.T₀ x '' ball 0 (M / √k), G y ∂V := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    simp only [G, hg0 y hy, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have h2 : (k : ℝ) ^ n * ∫ y, G y ∂V = ∫ w in ball (0 : Cn n) M, H w := by
    have h := setIntegral_ball_comp_sqrt hsk (M / √k) H
    rw [mul_div_cancel₀ _ hsk.ne'] at h
    have hHz : ∀ z, H (√k • z) = P.𝓜.J₀ x z * G (P.𝓜.T₀ x z) := fun z ↦ by
      simp only [H, inv_smul_smul₀ hsk.ne']
    simp only [hHz] at h
    have hkn : (k : ℝ) ^ n ≠ 0 := by
      have : (0 : ℝ) < k := Real.sqrt_pos.1 hsk
      positivity
    rw [h1, P.𝓜.setIntegral_image (mem_univ x) isOpen_ball (ball_subset_ball hMk.le) hGc, h,
      mul_inv_cancel_left₀ hkn]
  obtain ⟨R, hR, hRi, hRint⟩ : ∃ R : Cn n → ℝ, (R = fun w ↦ P.𝓜.D x * (Real.exp (-‖w‖ ^ 2) +
      (α * (‖w‖ ^ 3 * Real.exp (-‖w‖ ^ 2)) + β * (‖w‖ ^ 1 * Real.exp (-‖w‖ ^ 2)) +
        α * β * (‖w‖ ^ 4 * Real.exp (-‖w‖ ^ 2))) / √k)) ∧ Integrable R ∧
      ∫ w, R w = P.𝓜.D x * (Real.pi ^ n + (α * μ 3 + β * μ 1 + α * β * μ 4) / √k) :=
    ⟨_, rfl, majorant_integral (P.𝓜.D x) α β √k⟩
  have hD0 : 0 ≤ P.𝓜.D x := (inv_nonneg.2 (zero_le_one.trans hC')).trans
    (P.𝓜.J_mem x (mem_univ x) 0 (mem_ball_self P.𝓜.r₀_pos)).1
  have hR0 : ∀ w, 0 ≤ R w := fun w ↦ by
    rw [hR]
    exact mul_nonneg hD0 (add_nonneg (Real.exp_nonneg _) (div_nonneg (by positivity) hsk.le))
  have hpt : ∀ w ∈ ball (0 : Cn n) M, H w ≤ R w := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    obtain ⟨hz, hzw⟩ := P.mem_ball_of_scaled hsk hMr hw
    set z := (√(k : ℝ))⁻¹ • w
    set t := (k : ℝ) * L.φ (P.𝓒.i x) (P.𝓜.T₀ x z) - 2 * (k * (P.𝓒.q x z).re) - ‖√k • z‖ ^ 2
      with ht
    have htle : |t| ≤ P.𝓒.C * ‖w‖ ^ 3 / √k := by
      have := P.weight_le x hz k
      rw [hzw] at this
      rw [ht, hzw]
      exact this
    have hGle : G (P.𝓜.T₀ x z) ≤ Real.exp (-‖w‖ ^ 2 - t) := by
      have h4 := P.norm_sq_frame x hz k hgt
      rw [← ht, hzw] at h4
      have h5 : ‖g (P.𝓒.i x) (P.𝓜.T₀ x z) * Complex.exp (-k * P.𝓒.q x z)‖ ≤ 1 := by
        rw [hg z hz, cutFun, hzw, mul_one, mul_assoc, ← Complex.exp_add]
        simp only [neg_mul, add_neg_cancel, Complex.exp_zero, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (cutoff_nonneg _ _)]
        exact cutoff_le_one _ _
      have h6 := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) h5 (n := 2))
        (Real.exp_nonneg (-‖w‖ ^ 2))
      rw [h4, one_mul] at h6
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
      exact h6
    have hJ0 : 0 ≤ P.𝓜.J₀ x z := (inv_nonneg.2 (zero_le_one.trans hC')).trans
      (P.𝓜.J_mem x (mem_univ x) z hz).1
    rw [hR]
    exact (mul_le_mul_of_nonneg_left hGle hJ0).trans (P.density_le x hk hM hMr hw htle)
  have hHint : ∫ w in ball (0 : Cn n) M, H w ≤ ∫ w in ball (0 : Cn n) M, R w := by
    refine integral_mono_of_nonneg
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun w hw ↦ ?_))
      hRi.integrableOn
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall hpt))
    obtain ⟨hz, -⟩ := P.mem_ball_of_scaled hsk hMr (mem_ball_zero_iff.1 hw)
    exact mul_nonneg ((inv_nonneg.2 (zero_le_one.trans hC')).trans
      (P.𝓜.J_mem x (mem_univ x) _ hz).1) (sq_nonneg _)
  exact h2.trans_le (hHint.trans ((setIntegral_le_integral hRi
    (Eventually.of_forall hR0)).trans_eq hRint))

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The radius `M = k^(1/6)` of the peak sections. -/
private theorem exists_radius {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : (⌈2 / r⌉₊ + 4) ^ 6 ≤ k) :
    ∃ M : ℝ, 4 ≤ M ∧ M ^ 6 = k ∧ M ^ 3 = √k ∧ 2 * M < r * √k := by
  set N := ⌈2 / r⌉₊ + 4 with hN
  have hk0 : (0 : ℝ) < k := by
    exact_mod_cast lt_of_lt_of_le (pow_pos (by omega : 0 < N) 6) hk
  set M := (k : ℝ) ^ (6 : ℝ)⁻¹
  have hM6 : M ^ 6 = k := by
    exact_mod_cast Real.rpow_inv_natCast_pow hk0.le (n := 6) (by norm_num)
  have hM0 : 0 < M := Real.rpow_pos_of_pos hk0 _
  have hNM : (N : ℝ) ≤ M := by
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hM0.le (by norm_num : (6 : ℕ) ≠ 0)).1 ?_
    rw [hM6]
    exact_mod_cast hk
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast Nat.le_add_left 4 _
  have hM4 : 4 ≤ M := hN4.trans hNM
  have hM3s : M ^ 3 = √k := by
    rw [← hM6, show M ^ 6 = (M ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  refine ⟨M, hM4, hM6, hM3s, ?_⟩
  have h1 : 2 / r < M := by
    refine lt_of_lt_of_le ?_ hNM
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (2 / r)]
  have h2 : 2 < M ^ 2 * r := by
    refine ((div_lt_iff₀ hr).1 h1).trans_le (mul_le_mul_of_nonneg_right ?_ hr.le)
    exact le_self_pow₀ (by linarith) two_ne_zero
  have h3 := mul_lt_mul_of_pos_right h2 hM0
  rw [← hM3s]
  nlinarith

/-- The exponential smallness of the error of the peak sections. -/
private theorem pow_mul_error_le {n k : ℕ} {M Ca Z I δ : ℝ} (hM : 1 ≤ M) (hM6 : M ^ 6 = k)
    (hCa : 0 < Ca) (hZ : 0 ≤ Z) (hI : I ≤ Real.exp (-M ^ 2 / 8) * Z)
    (hδ : δ ≤ Ca / (M ^ 2 * (k : ℝ) ^ n) * I) :
    (k : ℝ) ^ n * δ ≤ 3072 * Ca * Z / k := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hk0 : (0 : ℝ) < k := hM6 ▸ pow_pos hM0 6
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  have h1 : δ ≤ Ca / (M ^ 2 * (k : ℝ) ^ n) * (Real.exp (-M ^ 2 / 8) * Z) :=
    hδ.trans (mul_le_mul_of_nonneg_left hI (by positivity))
  have h2 : Real.exp (-M ^ 2 / 8) ≤ 3072 / k := by
    have h3 := Real.pow_div_factorial_le_exp (M ^ 2 / 8) (by positivity) 3
    have h4 : (M ^ 2 / 8) ^ 3 / (Nat.factorial 3 : ℝ) = k / 3072 := by
      rw [← hM6, show Nat.factorial 3 = 6 from rfl]
      push_cast
      ring
    rw [h4] at h3
    rw [neg_div, Real.exp_neg]
    refine (inv_anti₀ (by positivity) h3).trans_eq ?_
    rw [inv_div]
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  refine (mul_le_mul_of_nonneg_left h1 hkn.le).trans ?_
  have h5 : (k : ℝ) ^ n * (Ca / (M ^ 2 * (k : ℝ) ^ n) * (Real.exp (-M ^ 2 / 8) * Z)) =
      Ca / M ^ 2 * (Real.exp (-M ^ 2 / 8) * Z) := by field_simp
  have h6 : 3072 * Ca * Z / k = Ca * (3072 / k * Z) := by ring
  rw [h5, h6]
  exact mul_le_mul (div_le_self hCa.le hM2) (mul_le_mul_of_nonneg_right h2 hZ)
    (by positivity) hCa.le

/-- The last computation of the norm of a peak section. -/
private theorem peak_algebra {S G d D P m E C τ a η c₁ c₂ q : ℝ} (hP : 0 < P) (hm : 0 ≤ m)
    (hE : 0 ≤ E) (hD : 0 < D) (hC : 0 < C) (hDC : 1 ≤ C * D) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hq : q * τ = 1) (hS0 : 0 ≤ S) (hS : S ≤ (1 + τ) * G + (1 + q) * d) (hd0 : 0 ≤ d)
    (hd : d ≤ E * τ ^ 2) (hG : G ≤ D * (P + m * τ))
    (hc₁ : c₁ = 1 + 2 * m / P + 2 * E * C / P) (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 2)
    (hηc : η ≤ c₂ * τ) (ha : 1 - η ≤ a) :
    (a ^ 2)⁻¹ * S ≤ P * D * (1 + (c₁ + 8 * c₂ + 8 * c₁ * c₂ + 1) * τ) := by
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  have hc₂0 : 0 ≤ c₂ := nonneg_of_mul_nonneg_left (hη0.trans hηc) hτ
  have htot : S ≤ D * P * (1 + c₁ * τ) := by
    have hq1 : 1 ≤ q := by
      have h := mul_le_of_le_one_right (a := q) (b := τ)
        (nonneg_of_mul_nonneg_left (hq ▸ zero_le_one) hτ) hτ1
      linarith
    have h2 : (1 + q) * d ≤ 2 * E * τ := by
      refine (mul_le_mul (show 1 + q ≤ 2 * q by linarith) hd hd0 (by linarith)).trans_eq ?_
      linear_combination (2 * E * τ) * hq
    have h4 : 2 * E * τ ≤ D * (2 * E * C * τ) := by
      have := mul_le_mul_of_nonneg_left hDC (show 0 ≤ 2 * E * τ by positivity)
      linarith
    have h5 : D * P * (1 + c₁ * τ) = D * (P * (1 + τ) + 2 * m * τ + 2 * E * C * τ) := by
      rw [hc₁]
      field_simp
      ring
    have h6 : (1 + τ) * (D * (P + m * τ)) ≤ D * (P * (1 + τ) + 2 * m * τ) := by
      have h7 : (1 + τ) * (m * τ) ≤ 2 * (m * τ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have := mul_le_mul_of_nonneg_left h7 hD.le
      nlinarith
    have h8 := mul_le_mul_of_nonneg_left hG (show 0 ≤ 1 + τ by positivity)
    rw [h5, mul_add D]
    linarith
  have h8 : (a ^ 2)⁻¹ ≤ 1 + 8 * c₂ * τ := by
    have h3 : (1 - η) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by linarith) ha 2
    have h9 : (a ^ 2)⁻¹ ≤ 1 + 8 * η := by
      refine (inv_anti₀ (pow_pos (by linarith) 2) h3).trans ?_
      rw [inv_le_iff_one_le_mul₀ (pow_pos (by linarith) 2)]
      nlinarith [mul_nonneg hη0 (mul_nonneg hη0 hη0), mul_le_mul_of_nonneg_left hη2 hη0]
    linarith
  have h9 : (1 + 8 * c₂ * τ) * (1 + c₁ * τ) ≤ 1 + (c₁ + 8 * c₂ + 8 * c₁ * c₂ + 1) * τ := by
    have h10 : 8 * c₁ * c₂ * τ * τ ≤ 8 * c₁ * c₂ * τ :=
      mul_le_of_le_one_right (by positivity) hτ1
    nlinarith
  calc (a ^ 2)⁻¹ * S ≤ (1 + 8 * c₂ * τ) * (D * P * (1 + c₁ * τ)) :=
        mul_le_mul h8 htot hS0 (by positivity)
    _ = P * D * ((1 + 8 * c₂ * τ) * (1 + c₁ * τ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h9 (by positivity)

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [ChartedSpace (Cn n) X] in
/-- `‖a‖² ≤ (1 + τ) ‖g‖² + (1 + 1/τ) ‖g - a‖²`, integrated. -/
private theorem integral_norm_sq_le_split [IsFiniteMeasure V] {s g : X → ℂ} {e : X → ℝ}
    (hs : Continuous fun y ↦ ‖s y‖) (hg : Continuous fun y ↦ ‖g y‖) (he : Continuous e)
    (h : ∀ y, ‖s y‖ ≤ ‖g y‖ + e y) {q : ℝ} (hq : 0 < q) :
    ∫ y, ‖s y‖ ^ 2 ∂V ≤ (1 + q⁻¹) * ∫ y, ‖g y‖ ^ 2 ∂V + (1 + q) * ∫ y, e y ^ 2 ∂V := by
  have hint : ∀ {f : X → ℝ}, Continuous f → Integrable f V := fun hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : ∀ y, ‖s y‖ ^ 2 ≤ (1 + q⁻¹) * ‖g y‖ ^ 2 + (1 + q) * e y ^ 2 := by
    intro y
    have h3 : (‖g y‖ + e y) ^ 2 ≤ (1 + q⁻¹) * ‖g y‖ ^ 2 + (1 + q) * e y ^ 2 := by
      have h4 : 0 ≤ q⁻¹ * (‖g y‖ - q * e y) ^ 2 :=
        mul_nonneg (inv_nonneg.2 hq.le) (sq_nonneg _)
      have h5 : q⁻¹ * (‖g y‖ - q * e y) ^ 2 =
          q⁻¹ * ‖g y‖ ^ 2 - 2 * ‖g y‖ * e y + q * e y ^ 2 := by
        field_simp
        ring
      nlinarith
    exact (pow_le_pow_left₀ (norm_nonneg _) (h y) 2).trans h3
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add]
  · exact integral_mono (hint (hs.pow 2))
      (hint ((continuous_const.mul (hg.pow 2)).add (continuous_const.mul (he.pow 2)))) h1
  · exact (hint (hg.pow 2)).const_mul _
  · exact (hint (he.pow 2)).const_mul _

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The value at `x` of the section close to the cut-off with `f = 1`. -/
private theorem exists_value_le [IsFiniteMeasure V] : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (x : X) (k : ℕ) (M : ℝ), 0 < √(k : ℝ) → 1 ≤ M → 2 ≤ M → M ^ 3 ≤ √k →
      2 * M < P.𝓜.r₀ * √k → ∀ g u : (L.pow k).ι → X → ℂ,
        (∀ z ∈ ball (0 : Cn n) P.𝓜.r₀, g (P.𝓒.i x) (P.𝓜.T₀ x z) =
          cutFun M k (fun _ ↦ 1) (fun z ↦ Complex.exp (k * P.𝓒.q x z)) z) →
        (∀ i j, ∀ y ∈ (L.pow k).U i ∩ (L.pow k).U j, g i y = (L.pow k).g i j y * g j y) →
        u ∈ (L.pow k).sections → (Continuous fun y ↦ ‖(L.pow k).val (g - u) y‖) →
        (1 - ‖(L.pow k).val u x‖) ^ 2 ≤ B * ((k : ℝ) ^ n * ∫ y, ‖(L.pow k).val (g - u) y‖ ^ 2 ∂V) ∨
          1 ≤ ‖(L.pow k).val u x‖ := by
  obtain ⟨Cs, hCs, hsub⟩ := norm_rpow_le_of_holomorphic n 0 2 2 two_pos one_le_two
  have hCJ0 : 0 < P.𝓜.C := zero_lt_one.trans_le P.𝓜.one_le_C
  refine ⟨Cs * Real.exp 1 * Real.exp P.𝓒.C * P.𝓜.C, by positivity, ?_⟩
  intro x k M hsk hM1 hM2 hM3 hMr g u hg hgt hu hc
  rcases le_or_gt 1 ‖(L.pow k).val u x‖ with h1x | h1x
  · exact Or.inr h1x
  left
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hMr' : M < P.𝓜.r₀ * √k := by linarith
  set δ := ∫ y, ‖(L.pow k).val (g - u) y‖ ^ 2 ∂V
  set w₀ := P.𝓜.loc x k ((L.pow k).val u)
  obtain ⟨hint, herr⟩ := P.setIntegral_error_le x hsk hM3 hMr' hg hgt hu hc hM0
    (differentiableOn_const (1 : ℂ))
  set F : Cn n → ℂ := fun w ↦ 1 - w₀ w
  have hr2 : (2 : ℝ) < P.𝓜.r₀ * √k := by linarith
  have hFd : DifferentiableOn ℂ F (ball 0 2) := by
    refine (differentiableOn_const _).sub ?_
    have h1 := P.𝓜.holo x (mem_univ x) k ((L.pow k).val u) (Submodule.mem_map_of_mem hu)
    have h2 : DifferentiableOn ℂ (fun w : Cn n ↦ ((√(k : ℝ) : ℂ))⁻¹ • w) (ball 0 2) := by
      fun_prop
    have h3 : ∀ w : Cn n, ((√(k : ℝ) : ℂ))⁻¹ • w = (√(k : ℝ))⁻¹ • w := fun w ↦ by
      rw [← Complex.ofReal_inv, Complex.coe_smul]
    simp only [h3] at h2
    refine h1.comp h2 fun w hw ↦ ?_
    exact (P.mem_ball_of_scaled hsk hr2 (mem_ball_zero_iff.1 hw)).1
  have hF1 : ∫ w in ball (0 : Cn n) 1, ‖F w‖ ^ 2 ≤
      Real.exp 1 * (Real.exp P.𝓒.C * (k : ℝ) ^ n * P.𝓜.C * δ) := by
    have h1 : ball (0 : Cn n) 1 ⊆ ball 0 M := ball_subset_ball hM1
    have h2 : ∀ w ∈ ball (0 : Cn n) 1, ‖F w‖ ^ 2 ≤ Real.exp 1 *
        (‖cutoff M w * 1 - w₀ w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      rw [cutoff_eq_one hM0 (by linarith), Complex.ofReal_one, one_mul, mul_left_comm,
        ← Real.exp_add]
      refine le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp ?_)
      have := pow_le_one₀ (norm_nonneg w) hw.le (n := 2)
      linarith
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hint.mono_set h1).const_mul _) ((ae_restrict_iff' measurableSet_ball).2
        (Eventually.of_forall h2))).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ herr) (Real.exp_nonneg _)
    exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall h1)
  have h2 : ∀ z ∈ ball (0 : Cn n) 2,
      ‖fderiv ℝ (fderiv ℝ fun _ : Cn n ↦ (0 : ℝ)) z‖ ≤ 0 := fun z _ ↦
    ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v ↦ by
      simp [fderiv_fun_const, Pi.zero_def]
  have h := hsub (fun _ ↦ 0) 0 contDiffOn_const h2 1 le_rfl F hFd 1 one_pos (by norm_num)
  simp only [Nat.cast_one, mul_zero, zero_div, Real.exp_zero, mul_one, one_pow,
    div_one, Real.rpow_two] at h
  have hw0 : ‖w₀ 0‖ = ‖(L.pow k).val u x‖ := by
    have h0 : (0 : Cn n) ∈ ball (0 : Cn n) P.𝓜.r₀ := mem_ball_self P.𝓜.r₀_pos
    obtain ⟨ε, hε, hε1, -⟩ := P.𝓜.norm_fr x (mem_univ x) 0 h0
    have hε0 : ε = 0 := by simpa using hε1
    have hfr : ‖P.𝓜.fr₀ x 0‖ = 1 := by simp [hε, hε0]
    change ‖P.𝓜.fr₀ x ((√(k : ℝ))⁻¹ • (0 : Cn n)) ^ k *
      (L.pow k).val u (P.𝓜.T₀ x ((√(k : ℝ))⁻¹ • (0 : Cn n)))‖ = _
    rw [smul_zero, norm_mul, norm_pow, hfr, one_pow, one_mul, P.𝓜.T_zero x (mem_univ x)]
  have h3 : 1 - ‖(L.pow k).val u x‖ ≤ ‖F 0‖ := by
    have h4 := norm_sub_norm_le (1 : ℂ) (w₀ 0)
    rwa [norm_one, hw0] at h4
  refine (pow_le_pow_left₀ (by linarith) h3 2).trans (h.trans
    ((mul_le_mul_of_nonneg_left hF1 hCs.le).trans_eq ?_))
  ring

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- Peak sections of the local model. -/
theorem hasPeak [IsFiniteMeasure V] (hL : L.IsPositive) : P.𝓜.HasPeak := by
  obtain ⟨Ca, hCa, k₁, hk₁, happ⟩ := P.exists_section_cutoff hL
  obtain ⟨m, hm, hmain⟩ := P.exists_integral_peak_le
  obtain ⟨B, hB, hvalue⟩ := P.exists_value_le
  have hCJ0 : 0 < P.𝓜.C := zero_lt_one.trans_le P.𝓜.one_le_C
  set Z := ∫ w : Cn n, Real.exp (-(1 / 2) * ‖w‖ ^ 2)
  have hZ0 : 0 ≤ Z := integral_nonneg fun _ ↦ Real.exp_nonneg _
  set E := 3072 * Ca * Z
  have hE0 : 0 ≤ E := by positivity
  set c₂ := √(B * E) with hc₂
  set c₁ := 1 + 2 * m / Real.pi ^ n + 2 * E * P.𝓜.C / Real.pi ^ n with hc₁
  have hpi : 0 < Real.pi ^ n := by positivity
  set N := ⌈2 / P.𝓜.r₀⌉₊ + 4
  refine ⟨c₁ + 8 * c₂ + 8 * c₁ * c₂ + 1, by positivity,
    max k₁ (max (N ^ 6) (⌈4 * c₂ ^ 2⌉₊ + 1)), le_max_of_le_left hk₁, fun k hk x _ ↦ ?_⟩
  have hkN : N ^ 6 ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hkc : 4 * c₂ ^ 2 < k := by
    refine (Nat.le_ceil _).trans_lt ?_
    exact_mod_cast Nat.lt_of_succ_le ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hkc
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 0 < k by exact_mod_cast hk0)
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hsk1 : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.2 hk1
  obtain ⟨M, hM4, hM6, hM3, hMr⟩ := exists_radius P.𝓜.r₀_pos hkN
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hMr' : M < P.𝓜.r₀ * √k := by linarith
  obtain ⟨u, hu, g, hgt, hgco, hg, hg0, hc, hle⟩ := happ k ((le_max_left _ _).trans hk) M hM1
    hM3.le hMr x (fun _ ↦ 1) (differentiableOn_const _)
  set δ := ∫ y, ‖(L.pow k).val (g - u) y‖ ^ 2 ∂V
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  have hδ0 : 0 ≤ (k : ℝ) ^ n * δ := mul_nonneg hkn.le (integral_nonneg fun _ ↦ sq_nonneg _)
  set τ := (√(k : ℝ))⁻¹ with hτ
  have hτ0 : 0 < τ := inv_pos.2 hsk
  have hτ2 : τ ^ 2 = (k : ℝ)⁻¹ := by rw [hτ, inv_pow, Real.sq_sqrt hk0.le]
  have hδE : (k : ℝ) ^ n * δ ≤ E * τ ^ 2 := by
    rw [hτ2, ← div_eq_mul_inv]
    exact pow_mul_error_le hM1 hM6 hCa hZ0 (annulusInt_one_le hM0.le) hle
  set s := (L.pow k).val u
  -- the value at `x`
  set η := max (1 - ‖s x‖) 0
  have hηc : η ≤ c₂ * τ := by
    have hc2 : 0 ≤ c₂ * τ := mul_nonneg (Real.sqrt_nonneg _) hτ0.le
    refine max_le ?_ hc2
    rcases hvalue x k M hsk hM1 (by linarith) hM3.le hMr g u hg hgt hu hc with h | h
    swap
    · exact (sub_nonpos.2 h).trans hc2
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ hc2)
    rw [mul_pow, hc₂, Real.sq_sqrt (mul_nonneg hB hE0), mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left hδE hB)
  have hη2 : η ≤ 1 / 2 := by
    have h1 : 2 * c₂ ≤ √k := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow]
      linarith
    refine hηc.trans ?_
    rw [hτ, ← div_eq_mul_inv, div_le_iff₀ hsk]
    linarith
  have ha : 1 - η ≤ ‖s x‖ := by
    have := le_max_left (1 - ‖s x‖) 0
    linarith
  have hsx : s x ≠ 0 := norm_pos_iff.1 (by linarith)
  -- the norm
  have hval : ∀ y, (L.pow k).val (g - u) y = (L.pow k).val g y - s y := fun y ↦
    congrFun (map_sub (L.pow k).valₗ g u) y
  have hsc : Continuous fun y ↦ ‖s y‖ := (L.pow k).continuous_norm_val
    ⟨fun i ↦ (hu.1 i).continuousOn, fun i j y hy ↦ hu.2.1 i j y hy⟩
  have hgc : Continuous fun y ↦ ‖(L.pow k).val g y‖ := (L.pow k).continuous_norm_val ⟨hgco, hgt⟩
  have hsum : ∫ y, ‖s y‖ ^ 2 ∂V ≤
      (1 + τ) * ∫ y, ‖(L.pow k).val g y‖ ^ 2 ∂V + (1 + √k) * δ := by
    refine integral_norm_sq_le_split hsc hgc hc (fun y ↦ ?_) hsk
    have : s y = (L.pow k).val g y - (L.pow k).val (g - u) y := by rw [hval, sub_sub_cancel]
    rw [this]
    exact norm_sub_le _ _
  set D := P.𝓜.D x
  have hDC : 1 ≤ P.𝓜.C * D := by
    have h1 : P.𝓜.C⁻¹ ≤ D :=
      (P.𝓜.J_mem x (mem_univ x) 0 (mem_ball_self P.𝓜.r₀_pos)).1
    have := mul_le_mul_of_nonneg_left h1 hCJ0.le
    rwa [mul_inv_cancel₀ hCJ0.ne'] at this
  have hD0 : 0 < D := pos_of_mul_pos_right (zero_lt_one.trans_le hDC) hCJ0.le
  have hG := hmain x k M hsk1 hM3.le hMr' g hg hgt hg0 hgc
  rw [div_eq_mul_inv, ← hτ] at hG
  refine ⟨(s x)⁻¹ • s, Submodule.smul_mem _ _ (Submodule.mem_map_of_mem hu), ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hsx, norm_one]
  have h1 : ∫ y, ‖((s x)⁻¹ • s) y‖ ^ 2 ∂V = (‖s x‖ ^ 2)⁻¹ * ∫ y, ‖s y‖ ^ 2 ∂V := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, mul_pow, inv_pow])
  rw [h1, mul_left_comm, div_eq_mul_inv _ (√(k : ℝ)), ← hτ]
  refine peak_algebra (G := (k : ℝ) ^ n * ∫ y, ‖(L.pow k).val g y‖ ^ 2 ∂V) (q := √k) hpi hm hE0
    hD0 hCJ0 hDC hτ0 (inv_le_one_of_one_le₀ hsk1) (mul_inv_cancel₀ hsk.ne')
    (mul_nonneg hkn.le (integral_nonneg fun _ ↦ sq_nonneg _)) ?_ hδ0 hδE hG hc₁
    (le_max_right _ _) hη2 hηc ha
  refine (mul_le_mul_of_nonneg_left hsum hkn.le).trans_eq ?_
  ring

end PositiveModel

end FM
