/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Gluing.Step
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Limits in the gluing iteration

A sequence of entire functions whose consecutive differences decay geometrically in `L²` of a ball
converges on a smaller ball to a holomorphic function; and a compatible family that is holomorphic
in the charts of a good atlas defines a holomorphic section.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ}

/-- A sequence of entire functions that is geometrically Cauchy in `L²` of the ball of radius `2ρ`
converges on the ball of radius `7ρ/4`, and the limit is holomorphic. -/
theorem exists_holomorphic_limit {c : Cn n} {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B)
    {F : ℕ → Cn n → ℂ} (hF : ∀ m, Differentiable ℂ (F m))
    (h : ∀ m, ∫⁻ z in ball c (2 * ρ), ENNReal.ofReal (‖F (m + 1) z - F m z‖ ^ 2) ≤
      ENNReal.ofReal (B * (1 / 2) ^ m)) :
    ∃ f : Cn n → ℂ, DifferentiableOn ℂ f (ball c (7 * ρ / 4)) ∧
      ∀ z ∈ ball c (7 * ρ / 4), Tendsto (fun m ↦ F m z) atTop (𝓝 (f z)) := by
  set v := volume.real (ball (0 : Cn n) (ρ / 4))
  have hv : 0 < v := ENNReal.toReal_pos (measure_ball_pos volume _ (by positivity)).ne'
    measure_ball_lt_top.ne
  set C := √(v⁻¹ * B)
  have hstep : ∀ z ∈ ball c (7 * ρ / 4), ∀ m,
      dist (F m z) (F (m + 1) z) ≤ C * (3 / 4) ^ m := by
    intro z hz m
    set D : Cn n → ℂ := fun w ↦ F (m + 1) w - F m w
    have hD : Differentiable ℂ D := (hF (m + 1)).sub (hF m)
    have hsub : ball z (ρ / 4) ⊆ ball c (2 * ρ) := by
      refine ball_subset_ball' ?_
      rw [mem_ball] at hz
      linarith
    have hint : IntegrableOn (fun w ↦ ‖D w‖ ^ 2) (ball z (ρ / 4)) :=
      ((hD.continuous.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have hI : ∫ w in ball z (ρ / 4), ‖D w‖ ^ 2 ≤ B * (1 / 2) ^ m := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact (lintegral_mono_set hsub).trans (h m)
    have hsq : ‖D z‖ ^ 2 ≤ (C * (3 / 4) ^ m) ^ 2 := by
      refine (norm_sq_le_setIntegral_ball hD z (by positivity : 0 < ρ / 4)).trans ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm m 2, pow_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left (hI.trans ?_) (inv_nonneg.2 hv.le)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) m) hB
    rw [dist_comm, dist_eq_norm]
    exact le_of_sq_le_sq hsq (by positivity)
  have hr : (3 / 4 : ℝ) < 1 := by norm_num
  have hlim : ∀ z ∈ ball c (7 * ρ / 4),
      Tendsto (fun m ↦ F m z) atTop (𝓝 (limUnder atTop fun m ↦ F m z)) := fun z hz ↦
    (cauchySeq_of_le_geometric _ C hr (hstep z hz)).tendsto_limUnder
  refine ⟨fun z ↦ limUnder atTop fun m ↦ F m z, ?_, hlim⟩
  have hunif : TendstoUniformlyOn F (fun z ↦ limUnder atTop fun m ↦ F m z) atTop
      (ball c (7 * ρ / 4)) := by
    have h0 : Tendsto (fun m : ℕ ↦ C * (3 / 4) ^ m / (1 - 3 / 4)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        hr).const_mul C).div_const (1 - 3 / 4)
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    filter_upwards [h0.eventually_lt_const hε] with m hm z hz
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto _ C hr (hstep z hz) (hlim z hz) m).trans_lt hm
  exact hunif.tendstoLocallyUniformlyOn.differentiableOn_of_locallyCompactSpace
    (Eventually.of_forall fun m ↦ (hF m).differentiableOn) isOpen_ball

variable {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X] [MeasurableSpace X] {V : Measure X}

namespace GoodAtlas

variable {𝒜 : GoodAtlas n X V} {E : HermitianLineBundle n X} {i : Fin 𝒜.N → E.ι}

/-- A compatible family that is holomorphic in the charts is a holomorphic section, after extension
by `0`. -/
theorem indicator_mem_sections (hA : 𝒜.IsAdapted E i) {f : E.ι → X → ℂ}
    (hf : E.IsCompatible f)
    (hd : ∀ l, DifferentiableOn ℂ (f (i l) ∘ (𝒜.e l).symm) (ball (𝒜.c l) 𝒜.ρ)) :
    (fun a ↦ (E.U a).indicator (f a)) ∈ E.sections := by
  refine ⟨fun a x hx ↦ ?_, fun a b x hx ↦ ?_, fun a x hx ↦ indicator_of_notMem hx _⟩
  · obtain ⟨j, hs, hj⟩ := 𝒜.cover x
    have hxj : x ∈ E.U (i j) := hA j ⟨𝒜.e j x,
      ball_subset_closedBall (ball_subset_ball (by linarith [𝒜.ρ_pos]) hj), (𝒜.e j).left_inv hs⟩
    have hg : MDifferentiableAt 𝓘(ℂ, Cn n) 𝓘(ℂ) (E.g a (i j)) x :=
      (E.mdifferentiableOn_g a (i j)).mdifferentiableAt
        (((E.isOpen_U a).inter (E.isOpen_U _)).mem_nhds ⟨hx, hxj⟩)
    have he : MDifferentiableAt 𝓘(ℂ, Cn n) 𝓘(ℂ, Cn n) (𝒜.e j) x :=
      (𝒜.mdifferentiableOn_chart j).mdifferentiableAt ((𝒜.e j).open_source.mem_nhds hs)
    have hh : MDifferentiableAt 𝓘(ℂ, Cn n) 𝓘(ℂ) (f (i j) ∘ (𝒜.e j).symm) (𝒜.e j x) :=
      mdifferentiableAt_iff_differentiableAt.2
        ((hd j).differentiableAt (isOpen_ball.mem_nhds hj))
    refine ((hg.mul (hh.comp x he)).congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    filter_upwards [(E.isOpen_U a).mem_nhds hx, (E.isOpen_U (i j)).mem_nhds hxj,
      (𝒜.e j).open_source.mem_nhds hs] with y hya hyj hys
    rw [indicator_of_mem hya, Pi.mul_apply, Function.comp_apply, Function.comp_apply,
      (𝒜.e j).left_inv hys, hf.eq_mul a (i j) y ⟨hya, hyj⟩]
  · change (E.U a).indicator (f a) x = E.g a b x * (E.U b).indicator (f b) x
    rw [indicator_of_mem hx.1, indicator_of_mem hx.2, hf.eq_mul a b x hx]

end GoodAtlas

end FM
