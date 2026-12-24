/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Defs
public import FockHypersurfaces.Hormander

/-!
# Local approximation of smooth functions by holomorphic functions

Hörmander's theorem on `ℂⁿ` gives a local statement: on a ball a smooth function `g` differs from a
holomorphic one by at most `K^{-1/2} ‖∂̄g‖`, in the weighted `L²` norms, if the weight has Levi form
`≥ K` on a larger ball. The constant is the one of Hörmander's theorem: it does not depend on the
weight.

## Implementation notes

The ball is not translated to the origin: the auxiliary weight is `θ₂ ψ + R κ (‖z - c‖²)`.
The holomorphic function `h` is entire. The `ε` of `exists_holomorphic_near` stands inside the
integral over the ball of radius `3ρ`, so it is multiplied by the volume of the ball; since
`ε > 0` is arbitrary this is equivalent.
-/

public section

open MeasureTheory Metric Set Filter TauCeti
open scoped ContDiff Topology

namespace FM

variable {n : ℕ}

/-- The two definitions of the Levi form agree. -/
theorem levi_eq (u : Cn n → ℝ) (z v : Cn n) : levi u z v = FH.levi u z v := (rfl)

/-- A smooth cut-off times a function that is smooth near its support is smooth. -/
private theorem contDiff_cutoff_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ : Cn n → ℝ} {f : Cn n → F} {W : Set (Cn n)} (hW : IsOpen W) (hχ : ContDiff ℝ ∞ χ)
    (hsupp : tsupport χ ⊆ W) (hf : ContDiffOn ℝ ∞ f W) : ContDiff ℝ ∞ fun z ↦ χ z • f z := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  by_cases hz : z ∈ tsupport χ
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hW.mem_nhds (hsupp hz)))
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with x hx
    simp [hx]

/-- A smooth, convex, nondecreasing function that vanishes on `(-∞, t₁]` and has slope `1` on
`[t₂, ∞)`. -/
private theorem exists_convex_ramp {t₁ t₂ : ℝ} (h : t₁ < t₂) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ t ≤ t₁, κ t = 0) ∧ (∀ t, 0 ≤ κ t) ∧ Monotone κ ∧
      0 < κ t₂ ∧ (∀ t, 0 ≤ deriv κ t) ∧ (∀ t, t₂ ≤ t → deriv κ t = 1) ∧
      ∀ t, 0 ≤ iteratedDeriv 2 κ t := by
  set σ : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s - t₁) / (t₂ - t₁))
  have h21 : 0 < t₂ - t₁ := sub_pos.2 h
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have hσ0 : ∀ s, 0 ≤ σ s := fun s ↦ Real.smoothTransition.nonneg _
  have hσz : ∀ s ≤ t₁, σ s = 0 := fun s hs ↦
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h21.le)
  have hσm : Monotone σ := fun a b hab ↦
    Real.smoothTransition.monotone (by gcongr)
  set κ : ℝ → ℝ := fun t ↦ ∫ s in t₁..t, σ s
  have hd : deriv κ = σ := funext fun t ↦ hσs.continuous.deriv_integral σ t₁ t
  have hκs : ContDiff ℝ ∞ κ := by
    refine contDiff_infty_iff_deriv.2 ⟨fun t ↦ ?_, hd ▸ hσs⟩
    exact (hσs.continuous.integral_hasStrictDerivAt t₁ t).hasDerivAt.differentiableAt
  have hzero : ∀ t ≤ t₁, κ t = 0 := fun t ht ↦ by
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun s hs ↦ hσz s ?_)
    rw [uIoc_of_ge ht] at hs
    exact hs.2
  have hmono : Monotone κ := monotone_of_deriv_nonneg (hκs.differentiable (by simp))
    fun t ↦ by rw [hd]; exact hσ0 t
  refine ⟨κ, hκs, hzero, fun t ↦ ?_, hmono, ?_, fun t ↦ hd ▸ hσ0 t, fun t ht ↦ ?_, fun t ↦ ?_⟩
  · rcases le_total t t₁ with ht | ht
    · rw [hzero t ht]
    · exact (hzero t₁ le_rfl).symm.le.trans (hmono ht)
  · refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hσs.continuous.intervalIntegrable _ _) (fun s hs ↦ ?_) h
    exact Real.smoothTransition.pos_of_pos (div_pos (by linarith [hs.1]) h21)
  · rw [hd]
    exact Real.smoothTransition.one_of_one_le ((one_le_div h21).2 (by linarith))
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
    exact hσm.deriv_nonneg

/-- The Levi form of a convex nondecreasing function of `‖z - c‖²`. -/
private theorem deriv_mul_sq_le_levi_comp {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (h2 : ∀ t, 0 ≤ iteratedDeriv 2 κ t) (c z v : Cn n) :
    deriv κ (‖z - c‖ ^ 2) * ‖v‖ ^ 2 ≤ FH.levi (fun x ↦ κ (‖x - c‖ ^ 2)) z v := by
  have hq : ContDiffAt ℝ 2 (fun x : Cn n ↦ ‖x - c‖ ^ 2) z :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
  have hκ2 : ContDiffAt ℝ 2 κ (‖z - c‖ ^ 2) := (contDiff_infty.1 hκ 2).contDiffAt
  have h := TauCeti.leviForm_scalar_comp_apply (f := fun x : Cn n ↦ ‖x - c‖ ^ 2) hκ2 hq v v
  rw [← FH.levi_norm_sub_sq c z v, FH.levi_eq_re_leviForm, FH.levi_eq_re_leviForm,
    show (fun x ↦ κ (‖x - c‖ ^ 2)) = κ ∘ fun x : Cn n ↦ ‖x - c‖ ^ 2 from rfl, h,
    Complex.add_re, Complex.re_ofReal_mul]
  refine le_add_of_nonneg_right ?_
  rw [Complex.re_ofReal_mul]
  refine mul_nonneg (h2 _) ?_
  rw [Complex.conj_mul', show (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  positivity

/-- The Levi form of a compactly supported `C²` function is bounded below. -/
private theorem exists_neg_le_levi {f : Cn n → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z v, -(C * ‖v‖ ^ 2) ≤ FH.levi f z v := by
  obtain ⟨C, hC⟩ := (hfc.iteratedFDeriv (𝕜 := ℝ) 2).exists_bound_of_continuous
    (hf.continuous_iteratedFDeriv (m := 2) le_rfl)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C, hC0, fun z v ↦ ?_⟩
  have key : ∀ w : Cn n, -(C * ‖w‖ ^ 2) ≤ fderiv ℝ (fderiv ℝ f) z w w := fun w ↦ by
    have h := (iteratedFDeriv ℝ 2 f z).le_of_opNorm_le (hC z) ![w, w]
    rw [iteratedFDeriv_two_apply, Fin.prod_univ_two, Real.norm_eq_abs] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← sq] at h
    exact neg_le_of_abs_le h
  have h1 := key v
  have h2 := key (Complex.I • v)
  rw [norm_smul, Complex.norm_I, one_mul] at h2
  have h3 : 0 ≤ C * ‖v‖ ^ 2 := by positivity
  unfold FH.levi
  linarith

/-- The complex-antilinear part is a continuous real-linear operation on the derivative. -/
private theorem exists_antilinearPartCLM (n : ℕ) :
    ∃ P : (Cn n →L[ℝ] ℂ) →L[ℝ] (Cn n →L⋆[ℂ] ℂ), ∀ a, P a = a.complexAntilinearPart := by
  let P : (Cn n →L[ℝ] ℂ) →ₗ[ℝ] (Cn n →L⋆[ℂ] ℂ) :=
    { toFun := ContinuousLinearMap.complexAntilinearPart
      map_add' := fun a b ↦ by
        ext v
        simp only [ContinuousLinearMap.complexAntilinearPart_apply, add_apply, smul_add]
        module
      map_smul' := fun t a ↦ by
        ext v
        simp only [ContinuousLinearMap.complexAntilinearPart_apply, RingHom.id_apply, smul_apply,
          Complex.real_smul, smul_eq_mul]
        ring }
  exact ⟨LinearMap.toContinuousLinearMap P, fun _ ↦ rfl⟩

/-- `∂̄g` is continuous where `g` is smooth. -/
theorem continuousOn_conjWirtingerDeriv {g : Cn n → ℂ} {W : Set (Cn n)} (hW : IsOpen W)
    (hg : ContDiffOn ℝ ∞ g W) : ContinuousOn (fun z ↦ conjWirtingerDeriv g z) W := by
  obtain ⟨P, hP⟩ := exists_antilinearPartCLM n
  have h := P.continuous.comp_continuousOn (hg.continuousOn_fderiv_of_isOpen hW (by simp))
  refine h.congr fun z _ ↦ ?_
  rw [Function.comp_apply, hP, conjWirtingerDeriv_eq_complexAntilinearPart]

/-- `∂̄G` is a closed `(0,1)`-form. -/
private theorem isClosedForm_conjWirtingerDeriv {G : Cn n → ℂ} (hG : ContDiff ℝ ∞ G) :
    FH.IsClosedForm fun z ↦ conjWirtingerDeriv G z := by
  refine ⟨?_, fun z v w ↦ ?_⟩
  · obtain ⟨P, hP⟩ := exists_antilinearPartCLM n
    have h : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
    simp only [conjWirtingerDeriv_eq_complexAntilinearPart, ← hP]
    exact P.contDiff.comp h
  · exact conjWirtingerDeriv_conjWirtingerDeriv_comm
      (contDiff_infty.1 hG 2).contDiffAt w v

/-- The Levi form only depends on the germ of the function. -/
private theorem levi_congr {u v : Cn n → ℝ} {z : Cn n} (h : u =ᶠ[𝓝 z] v) (w : Cn n) :
    FH.levi u z w = FH.levi v z w := by
  unfold FH.levi
  rw [h.fderiv.fderiv_eq]

/-- The Levi form of the modified weight `Γ + R κ(‖z - c‖²)`: `Γ` is the weight `ψ` near the ball
of radius `3ρ`, and outside this ball the convex term wins. -/
private theorem le_levi_weight {c : Cn n} {ρ K R C : ℝ} (hρ : 0 < ρ) {ψ Γ : Cn n → ℝ}
    {κ : ℝ → ℝ} {W : Set (Cn n)} (hW : IsOpen W) (hWc : closedBall c (4 * ρ) ⊆ W)
    (hψ : ContDiffOn ℝ ∞ ψ W) (hL : ∀ z ∈ closedBall c (4 * ρ), ∀ v, K * ‖v‖ ^ 2 ≤ levi ψ z v)
    (hΓs : ContDiff ℝ ∞ Γ) (hΓψ : ∀ z ∈ closedBall c (13 * ρ / 4), Γ z = ψ z)
    (hκs : ContDiff ℝ ∞ κ) (hκ' : ∀ t, 0 ≤ deriv κ t)
    (hκ1 : ∀ t, (5 * ρ / 2) ^ 2 ≤ t → deriv κ t = 1) (hκ2 : ∀ t, 0 ≤ iteratedDeriv 2 κ t)
    (hR0 : 0 ≤ R) (hRK : K + C ≤ R) (hC : ∀ z v, -(C * ‖v‖ ^ 2) ≤ FH.levi Γ z v) (z v : Cn n) :
    K * ‖v‖ ^ 2 ≤ FH.levi (fun x ↦ Γ x + R * κ (‖x - c‖ ^ 2)) z v := by
  set q : Cn n → ℝ := fun x ↦ κ (‖x - c‖ ^ 2)
  have hqs : ContDiff ℝ ∞ q := hκs.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hq2 : ContDiffAt ℝ 2 q z := (contDiff_infty.1 hqs 2).contDiffAt
  have hRq : ContDiffAt ℝ 2 (fun x ↦ R * q x) z := contDiffAt_const.mul hq2
  have hqlevi : deriv κ (‖z - c‖ ^ 2) * ‖v‖ ^ 2 ≤ FH.levi q z v :=
    deriv_mul_sq_le_levi_comp hκs hκ2 c z v
  by_cases hz : z ∈ closedBall c (3 * ρ)
  · have hev : (fun x ↦ Γ x + R * q x) =ᶠ[𝓝 z] fun x ↦ ψ x + R * q x := by
      have : ball c (13 * ρ / 4) ∈ 𝓝 z :=
        isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hz)
      filter_upwards [this] with x hx
      rw [hΓψ x (ball_subset_closedBall hx)]
    have hψ2 : ContDiffAt ℝ 2 ψ z :=
      (hψ.contDiffAt (hW.mem_nhds (hWc (closedBall_subset_closedBall (by linarith) hz)))).of_le
        (WithTop.coe_le_coe.2 le_top)
    rw [levi_congr hev, FH.levi_add hψ2 hRq, FH.levi_const_mul R hq2]
    have h1 : K * ‖v‖ ^ 2 ≤ FH.levi ψ z v :=
      hL z (closedBall_subset_closedBall (by linarith) hz) v
    have h2 : 0 ≤ FH.levi q z v := (mul_nonneg (hκ' _) (sq_nonneg _)).trans hqlevi
    linarith [mul_nonneg hR0 h2]
  · rw [mem_closedBall, not_le, dist_eq_norm] at hz
    rw [hκ1 _ (by nlinarith), one_mul] at hqlevi
    rw [FH.levi_add (contDiff_infty.1 hΓs 2).contDiffAt hRq, FH.levi_const_mul R hq2]
    have h1 := mul_le_mul_of_nonneg_left hqlevi hR0
    have h2 := mul_le_mul_of_nonneg_right hRK (sq_nonneg ‖v‖)
    linarith [hC z v]

/-- The two functions that bound the norm of `∂̄(θ g)` are integrable. -/
private theorem integrableOn_sq_exp {c : Cn n} {r : ℝ} {ψ : Cn n → ℝ} {g : Cn n → ℂ}
    {W : Set (Cn n)} (hW : IsOpen W) (hr : closedBall c r ⊆ W) (hψ : ContDiffOn ℝ ∞ ψ W)
    (hg : ContDiffOn ℝ ∞ g W) {F : Cn n → (Cn n →L⋆[ℂ] ℂ)} (hF : Continuous F) :
    IntegrableOn (fun z ↦ ‖conjWirtingerDeriv g z‖ ^ 2 * Real.exp (-ψ z)) (ball c r) ∧
      IntegrableOn (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-ψ z)) (closedBall c r) := by
  have hwψ : ContinuousOn (fun z ↦ Real.exp (-ψ z)) (closedBall c r) :=
    Real.continuous_exp.comp_continuousOn (hψ.continuousOn.mono hr).neg
  refine ⟨?_, ContinuousOn.integrableOn_compact (isCompact_closedBall c r)
    ((hF.continuousOn.norm.pow 2).mul hwψ)⟩
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall c r) ?_).mono_set
    ball_subset_closedBall
  exact (((continuousOn_conjWirtingerDeriv hW hg).mono hr).norm.pow 2).mul hwψ

/-- The norm of `∂̄(θ g)` in the modified weight: it is `∂̄g` where `θ = 1`, and elsewhere the
weight is very small. -/
private theorem integral_sq_exp_le {E : Type*} [NormedAddCommGroup E] {c : Cn n} {r s m δ : ℝ}
    {F G : Cn n → E} {ψ Ψ : Cn n → ℝ} (hF : Integrable fun z ↦ ‖F z‖ ^ 2 * Real.exp (-Ψ z))
    (hG : IntegrableOn (fun z ↦ ‖G z‖ ^ 2 * Real.exp (-ψ z)) (ball c r))
    (hFψ : IntegrableOn (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-ψ z)) (closedBall c r))
    (h0 : ∀ z ∉ closedBall c r, F z = 0) (hFG : ∀ z ∈ ball c s, F z = G z)
    (hin : ∀ z ∈ ball c s, ψ z ≤ Ψ z) (hout : ∀ z ∈ closedBall c r, z ∉ ball c s → ψ z + m ≤ Ψ z)
    (hsr : s ≤ r) (hδ : Real.exp (-m) * ∫ z in closedBall c r, ‖F z‖ ^ 2 * Real.exp (-ψ z) ≤ δ) :
    ∫ z, ‖F z‖ ^ 2 * Real.exp (-Ψ z) ≤
      (∫ z in ball c r, ‖G z‖ ^ 2 * Real.exp (-ψ z)) + δ := by
  have hi1 := hG.integrable_indicator measurableSet_ball
  have hi2 := (hFψ.integrable_indicator measurableSet_closedBall).const_mul (Real.exp (-m))
  refine (integral_mono hF (hi1.add hi2) fun z ↦ ?_).trans ?_
  · simp only [Pi.add_apply]
    have n1 : 0 ≤ (ball c r).indicator (fun z ↦ ‖G z‖ ^ 2 * Real.exp (-ψ z)) z :=
      indicator_nonneg (fun _ _ ↦ by positivity) z
    have n2 : 0 ≤ Real.exp (-m) *
        (closedBall c r).indicator (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-ψ z)) z :=
      mul_nonneg (Real.exp_nonneg _) (indicator_nonneg (fun _ _ ↦ by positivity) z)
    by_cases h1 : z ∈ ball c s
    · have hle : Real.exp (-Ψ z) ≤ Real.exp (-ψ z) :=
        Real.exp_le_exp.2 (neg_le_neg (hin z h1))
      refine le_add_of_le_of_nonneg ?_ n2
      rw [indicator_of_mem (ball_subset_ball hsr h1), hFG z h1]
      gcongr
    by_cases h3 : z ∈ closedBall c r
    · have hle : Real.exp (-Ψ z) ≤ Real.exp (-m) * Real.exp (-ψ z) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [hout z h3 h1])
      refine le_add_of_nonneg_of_le n1 ?_
      rw [indicator_of_mem h3, mul_left_comm]
      gcongr
    · rw [h0 z h3]
      simpa using add_nonneg n1 n2
  · rw [integral_add' hi1 hi2, integral_const_mul, integral_indicator measurableSet_ball,
      integral_indicator measurableSet_closedBall]
    exact add_le_add_right hδ _

/-- The local step: `2ρ`, `3ρ` and `4ρ` are the radii of the solution, of the energy and of the
domain of the weight. -/
theorem exists_holomorphic_near {c : Cn n} {ρ K ε : ℝ} (hρ : 0 < ρ) (hK : 0 < K) (hε : 0 < ε)
    {ψ : Cn n → ℝ} {W : Set (Cn n)} (hW : IsOpen W) (hWc : closedBall c (4 * ρ) ⊆ W)
    (hψ : ContDiffOn ℝ ∞ ψ W) (hL : ∀ z ∈ closedBall c (4 * ρ), ∀ v, K * ‖v‖ ^ 2 ≤ levi ψ z v)
    {g : Cn n → ℂ} (hg : ContDiffOn ℝ ∞ g W) :
    ∃ h : Cn n → ℂ, Differentiable ℂ h ∧
      ∫ z in ball c (2 * ρ), ‖g z - h z‖ ^ 2 * Real.exp (-ψ z) ≤
        K⁻¹ * (∫ z in ball c (3 * ρ), ‖conjWirtingerDeriv g z‖ ^ 2 * Real.exp (-ψ z) + ε) := by
  obtain ⟨θ, hθi, hθo⟩ : ∃ θ : ContDiffBump c, θ.rIn = 5 * ρ / 2 ∧ θ.rOut = 3 * ρ :=
    ⟨⟨5 * ρ / 2, 3 * ρ, by positivity, by linarith⟩, rfl, rfl⟩
  obtain ⟨θ₂, h2i, h2o⟩ : ∃ θ : ContDiffBump c, θ.rIn = 13 * ρ / 4 ∧ θ.rOut = 7 * ρ / 2 :=
    ⟨⟨13 * ρ / 4, 7 * ρ / 2, by positivity, by linarith⟩, rfl, rfl⟩
  set Γ : Cn n → ℝ := fun z ↦ θ₂ z • ψ z with hΓ
  set G : Cn n → ℂ := fun z ↦ θ z • g z with hG
  have hθW : tsupport θ ⊆ W := by
    rw [θ.tsupport_eq, hθo]
    exact (closedBall_subset_closedBall (by linarith)).trans hWc
  have hθ₂W : tsupport θ₂ ⊆ W := by
    rw [θ₂.tsupport_eq, h2o]
    exact (closedBall_subset_closedBall (by linarith)).trans hWc
  have hΓs : ContDiff ℝ ∞ Γ := contDiff_cutoff_smul hW θ₂.contDiff hθ₂W hψ
  have hGs : ContDiff ℝ ∞ G := contDiff_cutoff_smul hW θ.contDiff hθW hg
  have hΓc : HasCompactSupport Γ := θ₂.hasCompactSupport.smul_right
  have hΓψ : ∀ z ∈ closedBall c (13 * ρ / 4), Γ z = ψ z := fun z hz ↦ by
    simp only [hΓ, θ₂.one_of_mem_closedBall (h2i ▸ hz), one_smul]
  have hGg : ∀ z ∈ closedBall c (5 * ρ / 2), G z = g z := fun z hz ↦ by
    simp only [hG, θ.one_of_mem_closedBall (hθi ▸ hz), one_smul]
  obtain ⟨κ, hκs, hκ0, hκnn, hκm, hκpos, hκ', hκ1, hκ2⟩ :=
    exists_convex_ramp (t₁ := (9 * ρ / 4) ^ 2) (t₂ := (5 * ρ / 2) ^ 2) (by nlinarith)
  set q : Cn n → ℝ := fun z ↦ κ (‖z - c‖ ^ 2)
  have hqs : ContDiff ℝ ∞ q := hκs.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  obtain ⟨C, hC0, hC⟩ := exists_neg_le_levi (contDiff_infty.1 hΓs 2) hΓc
  set F : Cn n → (Cn n →L⋆[ℂ] ℂ) := fun z ↦ conjWirtingerDeriv G z
  have hFclosed : FH.IsClosedForm F := isClosedForm_conjWirtingerDeriv hGs
  have hFcont : Continuous F := hFclosed.contDiff.continuous
  have hFzero : ∀ z ∉ closedBall c (3 * ρ), F z = 0 := fun z hz ↦ by
    refine conjWirtingerDeriv_of_notMem_tsupport fun h ↦ hz ?_
    have := tsupport_smul_subset_left (θ : Cn n → ℝ) g h
    rwa [θ.tsupport_eq, hθo] at this
  have h3W : closedBall c (3 * ρ) ⊆ W :=
    (closedBall_subset_closedBall (by linarith)).trans hWc
  obtain ⟨hf1, hf2⟩ := integrableOn_sq_exp hW h3W hψ hg hFcont
  set M : ℝ := ∫ z in closedBall c (3 * ρ), ‖F z‖ ^ 2 * Real.exp (-ψ z)
  obtain ⟨R, hRK, hRε⟩ : ∃ R : ℝ, K + C ≤ R ∧
      Real.exp (-(R * κ ((5 * ρ / 2) ^ 2))) * M ≤ ε * volume.real (ball c (3 * ρ)) := by
    have hV : 0 < ε * volume.real (ball c (3 * ρ)) := mul_pos hε (ENNReal.toReal_pos
      (measure_ball_pos volume c (by positivity)).ne' measure_ball_lt_top.ne)
    have h : Tendsto (fun R : ℝ ↦ Real.exp (-(R * κ ((5 * ρ / 2) ^ 2))) * M) atTop
        (𝓝 (0 * M)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hκpos)).mul_const M
    rw [zero_mul] at h
    exact ((eventually_ge_atTop (K + C)).and (h.eventually_le_const hV)).exists
  have hR0 : 0 ≤ R := by linarith
  set Ψ : Cn n → ℝ := fun z ↦ Γ z + R * q z with hΨ
  have hΨs : ContDiff ℝ ∞ Ψ := hΓs.add (contDiff_const.mul hqs)
  have hΨψ : ∀ z ∈ closedBall c (13 * ρ / 4), Ψ z = ψ z + R * q z := fun z hz ↦ by
    simp only [hΨ, hΓψ z hz]
  have hΨlevi : ∀ z v, K * ‖v‖ ^ 2 ≤ FH.levi Ψ z v :=
    le_levi_weight hρ hW hWc hψ hL hΓs hΓψ hκs hκ' hκ1 hκ2 hR0 hRK hC
  have hΨexp : Continuous fun z ↦ Real.exp (-Ψ z) := Real.continuous_exp.comp hΨs.continuous.neg
  have hFint : Integrable fun z ↦ ‖F z‖ ^ 2 * Real.exp (-Ψ z) := by
    refine ((hFcont.norm.pow 2).mul hΨexp).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall c (3 * ρ)) fun z hz ↦ ?_)
    simp [hFzero z hz]
  obtain ⟨u, hus, hdu, huint, hu⟩ := FH.hormander hΨs hK hΨlevi hFclosed hFint
  have hFbound : ∫ z, ‖F z‖ ^ 2 * Real.exp (-Ψ z) ≤
      ∫ z in ball c (3 * ρ), (‖conjWirtingerDeriv g z‖ ^ 2 * Real.exp (-ψ z) + ε) := by
    rw [integral_add hf1 (integrableOn_const measure_ball_lt_top.ne), setIntegral_const,
      smul_eq_mul, mul_comm _ ε]
    refine integral_sq_exp_le (s := 5 * ρ / 2) (m := R * κ ((5 * ρ / 2) ^ 2)) hFint hf1 hf2 hFzero
      (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz hz' ↦ ?_) (by linarith) hRε
    · refine Filter.EventuallyEq.conjWirtingerDeriv_eq ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with x hx
      exact hGg x (ball_subset_closedBall hx)
    · have h := hΨψ z (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith)) hz)
      linarith [mul_nonneg hR0 (hκnn (‖z - c‖ ^ 2))]
    · have h := hΨψ z (closedBall_subset_closedBall (by linarith) hz)
      rw [mem_ball, not_lt, dist_eq_norm] at hz'
      have hm : κ ((5 * ρ / 2) ^ 2) ≤ q z := hκm (by gcongr)
      linarith [mul_le_mul_of_nonneg_left hm hR0]
  have hGd : Differentiable ℝ G := hGs.differentiable (by simp)
  have hud : Differentiable ℝ u := hus.differentiable (by simp)
  refine ⟨fun z ↦ G z - u z, fun z ↦ ?_, ?_⟩
  · refine (differentiableAt_iff_conjWirtingerDeriv_eq_zero ((hGd z).sub (hud z))).2 ?_
    rw [conjWirtingerDeriv_sub (hGd z) (hud z), hdu, sub_self]
  have heq : EqOn (fun z ↦ ‖g z - (G z - u z)‖ ^ 2 * Real.exp (-ψ z))
      (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-Ψ z)) (ball c (2 * ρ)) := fun z hz ↦ by
    have hz' : z ∈ closedBall c (2 * ρ) := ball_subset_closedBall hz
    have hq0 : q z = 0 := by
      refine hκ0 _ ?_
      have h : ‖z - c‖ < 2 * ρ := by rwa [mem_ball, dist_eq_norm] at hz
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have hΨz : Ψ z = ψ z := by
      rw [hΨψ z (closedBall_subset_closedBall (by linarith) hz'), hq0, mul_zero, add_zero]
    simp only [hGg z (closedBall_subset_closedBall (by linarith) hz'), hΨz, sub_sub_cancel]
  rw [setIntegral_congr_fun measurableSet_ball heq]
  refine (setIntegral_le_integral huint (ae_of_all _ fun z ↦ by positivity)).trans (hu.trans ?_)
  exact mul_le_mul_of_nonneg_left hFbound (inv_nonneg.2 hK.le)

end FM
