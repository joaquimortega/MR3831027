/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BetaEnsembles.AlmostSure
public import BetaEnsembles.Expectation
public import FeketeManifolds.Geometry.Positive
public import FeketeManifolds.Geometry.Volume
public import FeketeManifolds.Model.Bergman
import Mathlib.Analysis.Complex.ExponentialBounds
import FeketeManifolds.Abstract.Density

/-!
# Positive line bundles: Theorem 1.2 and Corollary 3.1

The standard estimates (2.1) and (2.3) of the Bergman kernel and the asymptotics of
`N_k = dim H⁰(X, Lᵏ)`, which the paper quotes, are proved in the formalization of MR3459956
(`FeketeManifolds/`). Here they are written for the normalized volume `σ`, and the two results of
the paper follow.

## Implementation notes

The estimate (2.1) is proved once for a system of sections (`exists_bergmanMeasure_close`), in
total variation and, by the total variation, for the distance `W`. The error in the asymptotics of
`N_k` is `O(k^{n-1/2})` instead of the `O(k^{n-1})` of the paper.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ComplexConjugate ContDiff ENNReal Topology Manifold

namespace BetaEnsembles

open FM (Cn HermitianLineBundle IsVolume kernel wasserstein)

/-- The space of the functions `L.val s`, for the holomorphic sections `s` of `L`: the sections read
in unit vectors of the fibres. -/
def sectionSpace {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X]
    (L : HermitianLineBundle n X) : Submodule ℂ (X → ℂ) :=
  L.sections.map L.valₗ

section Kernel

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {H : Submodule ℂ (X → ℂ)}

/-- The Bergman kernel for the measure `c V` is `c⁻¹` times the one for `V`. -/
theorem kernel_smul_measure (hH : FM.IsSectionSpace H) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (x y : X) : kernel (c • V) H x y = ((c.toReal : ℂ))⁻¹ * kernel V H x y := by
  obtain ⟨b, hb⟩ := FM.exists_isONB (V := V) hH
  have hr : 0 < c.toReal := ENNReal.toReal_pos hc0 hc
  have : IsFiniteMeasure (c • V) := Measure.smul_finite V hc
  have : (c • V).IsOpenPosMeasure := Measure.isOpenPosMeasure_smul V hc0
  set a : ℂ := ((√c.toReal : ℝ) : ℂ)⁻¹ with ha
  have ha0 : a ≠ 0 := by simpa [ha] using (Real.sqrt_pos.2 hr).ne'
  have haa : a * conj a = ((c.toReal : ℂ))⁻¹ := by
    rw [ha, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hr.le]
  set b' := b.unitsSMul fun _ ↦ Units.mk0 a ha0 with hb'
  have hval : ∀ i, (b' i : X → ℂ) = a • (b i : X → ℂ) := fun i ↦ by
    rw [hb', Module.Basis.unitsSMul_apply]
    rfl
  have hprod : ∀ (i j) (z w : X), (b' i : X → ℂ) z * conj ((b' j : X → ℂ) w) =
      ((c.toReal : ℂ))⁻¹ * ((b i : X → ℂ) z * conj ((b j : X → ℂ) w)) := fun i j z w ↦ by
    rw [← haa, hval, hval, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
    ring
  have hb'' : FM.IsONB (c • V) H b' := fun i j ↦ by
    have h := hb i j
    rw [FM.ip] at h ⊢
    rw [integral_smul_measure]
    simp_rw [hprod]
    rw [integral_const_mul, h, Complex.real_smul, mul_inv_cancel_left₀]
    exact_mod_cast hr.ne'
  rw [FM.kernel_eq_sum hH hb'', FM.kernel_eq_sum hH hb, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hprod j j x y

/-- The Bergman measure does not change when the reference measure is multiplied by a constant. -/
theorem bergmanMeasure_smul_measure (hH : FM.IsSectionSpace H) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : c ≠ ⊤) : bergmanMeasure (c • V) H = bergmanMeasure V H := by
  have hr : 0 < c.toReal := ENNReal.toReal_pos hc0 hc
  have hc' : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hc
  have hd : (fun y ↦ ENNReal.ofReal (‖kernel (c • V) H y y‖ / finrank ℂ H)) =
      c⁻¹ • fun y ↦ ENNReal.ofReal (‖kernel V H y y‖ / finrank ℂ H) := by
    funext y
    rw [kernel_smul_measure hH hc0 hc, norm_mul, norm_inv, Complex.norm_of_nonneg hr.le,
      mul_div_assoc, ENNReal.ofReal_mul (inv_nonneg.2 hr.le), ENNReal.ofReal_inv_of_pos hr, hc']
    rfl
  have hm : Measurable fun y ↦ ENNReal.ofReal (‖kernel V H y y‖ / finrank ℂ H) :=
    (((FM.continuous_norm_kernel hH).comp (continuous_id.prodMk continuous_id)).div_const
      _).measurable.ennreal_ofReal
  rw [bergmanMeasure, bergmanMeasure, hd, withDensity_smul _ hm, withDensity_smul_measure,
    smul_smul, ENNReal.inv_mul_cancel hc0 hc, one_smul]

end Kernel

section Aux

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure]
  {S : FM.SectionSystem X} {n : ℕ} {β : X → ℝ}

open FM

-- copied from `FeketeManifolds/Abstract/Wasserstein.lean` (MR3459956), where it is private
/-- The pointwise comparison of `N⁻¹ Π(y, y)` with the limit density, from (34) and (41). -/
private lemma exists_abs_bergman_div_finrank_sub_le [Nonempty X] (hP : S.IsPositive V n β)
    {ν : Measure X} (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    (hm : 0 < ν.real univ) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, 0 < finrank ℂ (S.H k) ∧ ∀ y,
      |‖kernel V (S.H k) y y‖ / finrank ℂ (S.H k) -
        β y / (criticalDensity n * ν.real univ)| ≤ C / √k := by
  obtain ⟨C₁, hC₁, k₁, hk₁, h₁⟩ := hP.asymptotics
  obtain ⟨C₂, hC₂, k₂, _, h₂⟩ := abs_finrank_sub_le hP hν
  obtain ⟨B, hB⟩ := (isCompact_range hP.continuous).bddAbove
  have hB0 : 0 < B := (hP.pos (Classical.arbitrary X)).trans_le (hB ⟨_, rfl⟩)
  have hcrit : 0 < criticalDensity n := DensityAux.crit_pos n
  set a := criticalDensity n * ν.real univ with ha
  have ha0 : 0 < a := mul_pos hcrit hm
  set k₃ := ⌈(2 * C₂ / a) ^ 2⌉₊
  refine ⟨2 * (C₁ * a + B * C₂) / a ^ 2, by positivity, max k₁ (max k₂ k₃),
    le_max_of_le_left hk₁, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₁.trans ((le_max_left _ _).trans hk)
  have hsq : 0 < √(k : ℝ) := by positivity
  set N : ℝ := (finrank ℂ (S.H k) : ℝ)
  set K : ℝ := (k : ℝ) ^ n with hK
  have hK0 : 0 < K := by positivity
  have h2 : |N - a * K| ≤ C₂ * K / √k := by
    have := h₂ k ((le_max_left _ _).trans ((le_max_right _ _).trans hk))
    rwa [mul_right_comm, ← ha] at this
  have hsmall : C₂ / √k ≤ a / 2 := by
    have h3 : 2 * C₂ / a ≤ √k := by
      refine Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans ?_)
      exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hk)
    rw [div_le_iff₀ ha0] at h3
    rw [div_le_iff₀ hsq]
    linarith
  have hNlow : a / 2 * K ≤ N := by
    have h4 : C₂ * K / √k ≤ a / 2 * K := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hsmall hK0.le
    have := (abs_le.1 h2).1
    linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hNlow
  refine ⟨Nat.cast_pos.1 hN0, fun y ↦ ?_⟩
  have h1 := h₁ k ((le_max_left _ _).trans hk) y
  rw [← hK] at h1
  set P := ‖kernel V (S.H k) y y‖
  have hnum : |P * a - N * β y| ≤ (C₁ * a + B * C₂) * K / √k := by
    have heq : P * a - N * β y = (P - β y * K) * a - β y * (N - a * K) := by ring
    have hβ : |β y| ≤ B := by
      rw [abs_of_pos (hP.pos y)]
      exact hB ⟨y, rfl⟩
    rw [heq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (P - β y * K), abs_mul (β y), abs_of_pos ha0]
    refine (add_le_add (mul_le_mul_of_nonneg_right h1 ha0.le)
      (mul_le_mul hβ h2 (abs_nonneg _) hB0.le)).trans_eq ?_
    ring
  rw [div_sub_div _ _ hN0.ne' ha0.ne', abs_div, abs_of_pos (mul_pos hN0 ha0),
    div_le_iff₀ (mul_pos hN0 ha0)]
  refine hnum.trans ?_
  have h5 : (C₁ * a + B * C₂) * K / √k =
      2 * (C₁ * a + B * C₂) / a ^ 2 / √k * (a / 2 * K * a) := by
    field_simp
  rw [h5]
  gcongr

/-- The estimate (2.1) for a system of sections: the Bergman measure and the normalized curvature
measure `ν` have densities whose difference is `O(1 / √k)`, hence they are close in total variation
and in the distance `W`. -/
private lemma exists_bergmanMeasure_close [Nonempty X] (hP : S.IsPositive V n β)
    {ν : Measure X} (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) :
    IsProbabilityMeasure (normalize ν) ∧ ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀,
      (∀ A : Set X, MeasurableSet A →
        |(bergmanMeasure V (S.H k)).real A - (normalize ν).real A| ≤ C / √k) ∧
      wasserstein (bergmanMeasure V (S.H k)) (normalize ν) ≤ ENNReal.ofReal (C / √k) := by
  have hcrit : 0 < criticalDensity n := DensityAux.crit_pos n
  have hint : ∀ {f : X → ℝ}, Continuous f → Integrable f V := fun hf ↦
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hβc : Continuous fun x ↦ β x / criticalDensity n := hP.continuous.div_const _
  have hβ0 : ∀ x, 0 < β x / criticalDensity n := fun x ↦ div_pos (hP.pos x) hcrit
  set m := ∫ x, β x / criticalDensity n ∂V with hm
  have hm0 : 0 < m :=
    hβc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (.of_compactSpace _)
      (fun x ↦ (hβ0 x).le) (hβ0 (Classical.arbitrary X)).ne'
  have hνu : ν univ = ENNReal.ofReal m := by
    rw [hν, withDensity_apply _ .univ, Measure.restrict_univ, hm,
      ofReal_integral_eq_lintegral_ofReal (hint hβc) (ae_of_all _ fun x ↦ (hβ0 x).le)]
  have hνr : ν.real univ = m := by rw [measureReal_def, hνu, ENNReal.toReal_ofReal hm0.le]
  set g : X → ℝ := fun x ↦ β x / (criticalDensity n * m) with hg
  have hgc : Continuous g := hP.continuous.div_const _
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ (div_pos (hP.pos x) (mul_pos hcrit hm0)).le
  have hg1 : ∫ x, g x ∂V = 1 := by
    have : g = fun x ↦ β x / criticalDensity n / m := by
      ext x
      rw [hg, div_div]
    rw [this, integral_div, ← hm, div_self hm0.ne']
  have hνn : normalize ν = V.withDensity fun x ↦ ENNReal.ofReal (g x) := by
    rw [normalize, hνu, hν, ← withDensity_smul _ hβc.measurable.ennreal_ofReal]
    congr 1
    ext x
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_inv_of_pos hm0,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hm0.le)]
    change _ = ENNReal.ofReal (β x / (criticalDensity n * m))
    rw [← div_div, inv_mul_eq_div]
  have hreal : ∀ {f : X → ℝ}, Continuous f → (∀ x, 0 ≤ f x) → ∀ A : Set X, MeasurableSet A →
      (V.withDensity fun x ↦ ENNReal.ofReal (f x)).real A = ∫ x in A, f x ∂V := by
    intro f hf hf0 A hA
    rw [measureReal_def, withDensity_apply _ hA,
      ← ofReal_integral_eq_lintegral_ofReal (hint hf).integrableOn (ae_of_all _ hf0),
      ENNReal.toReal_ofReal (integral_nonneg hf0)]
  refine ⟨⟨?_⟩, ?_⟩
  · rw [hνn, withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint hgc) (ae_of_all _ hg0), hg1, ENNReal.ofReal_one]
  obtain ⟨C, -, k₀, -, h⟩ := exists_abs_bergman_div_finrank_sub_le hP hν (hνr ▸ hm0)
  set D := diam (univ : Set X)
  have hD : 0 ≤ D := diam_nonneg
  refine ⟨max (C * V.real univ) (D * (C * V.real univ)), k₀, fun k hk ↦ ?_⟩
  obtain ⟨hN, hpt⟩ := h k hk
  set f : X → ℝ := fun y ↦ ‖kernel V (S.H k) y y‖ / finrank ℂ (S.H k) with hf
  have hfc : Continuous f :=
    ((continuous_norm_kernel (S.isSectionSpace k)).comp
      (continuous_id.prodMk continuous_id)).div_const _
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ by positivity
  have hf1 : ∫ x, f x ∂V = 1 := by
    rw [hf, integral_div, integral_norm_kernel_self (S.isSectionSpace k),
      div_self (Nat.cast_ne_zero.2 hN.ne')]
  have hfg : ∀ y, |f y - g y| ≤ C / √k := fun y ↦ by
    have := hpt y
    rwa [hνr] at this
  have hi : Integrable (fun y ↦ |f y - g y|) V := hint (hfc.sub hgc).abs
  have hL1 : ∫ y, |f y - g y| ∂V ≤ C * V.real univ / √k := by
    refine (integral_mono hi (integrable_const _) hfg).trans_eq ?_
    rw [integral_const, smul_eq_mul]
    ring
  have hb : bergmanMeasure V (S.H k) = V.withDensity fun x ↦ ENNReal.ofReal (f x) := rfl
  refine ⟨fun A hA ↦ ?_, ?_⟩
  · rw [hb, hνn, hreal hfc hf0 A hA, hreal hgc hg0 A hA,
      ← integral_sub (hint hfc).integrableOn (hint hgc).integrableOn]
    refine (abs_integral_le_integral_abs.trans (setIntegral_le_integral hi
      (ae_of_all _ fun _ ↦ abs_nonneg _))).trans (hL1.trans ?_)
    exact div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · rw [hb, hνn]
    refine (wasserstein_withDensity_le hfc hgc hf0 hg0 hf1 hg1).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_left hL1 hD).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

end Aux

namespace Main

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [ChartedSpace (Cn n) X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X]
  {V ν : Measure X} {L : HermitianLineBundle n X}

omit [CompactSpace X] [Nonempty X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] in
-- copied from `finrank_system` of `FeketeManifolds/Main.lean` (MR3459956), where it is private
/-- The space of the functions `L.val s` has the dimension of the space of sections. -/
private lemma finrank_sectionSpace (L : HermitianLineBundle n X) :
    finrank ℂ (sectionSpace L) = finrank ℂ L.sections := by
  have hinj : Function.Injective (L.valₗ.domRestrict L.sections) := fun s t h ↦
    Subtype.ext (L.injOn_val s.property t.property h)
  exact ((LinearEquiv.ofInjective _ hinj).trans
    (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))).finrank_eq.symm

/-- `N_k = c kⁿ + O(k^{n-1/2})` with `c = (2π)⁻ⁿ (n!)⁻¹ ∫ (i∂∂̄φ)ⁿ = c₁(L)ⁿ / n!` (p. 378).
The paper quotes the better error `O(k^{n-1})`, which is not needed. -/
theorem finrank_sections_asymptotics (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) :
    0 < ν.real univ ∧ ν univ ≠ ⊤ ∧ ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀,
      |(finrank ℂ (L.pow k).sections : ℝ) -
        ν.real univ / ((2 * Real.pi) ^ n * n.factorial) * (k : ℝ) ^ n| ≤ C * (k : ℝ) ^ n / √k := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  obtain ⟨𝓜, -, hPk, -, hD⟩ := hL.exists_localModel hV
  have hP := 𝓜.isPositive hPk (hL.kernel_decay hV)
  have hν' := hD ν hν
  have : IsFiniteMeasure ν :=
    ⟨(FM.DensityAux.measure_ne_top hP hν' univ).lt_top⟩
  have hac : V ≪ ν := by
    rw [hν']
    refine withDensity_absolutelyContinuous'
      (hP.continuous.div_const _).measurable.ennreal_ofReal.aemeasurable (ae_of_all _ fun x ↦ ?_)
    exact (ENNReal.ofReal_pos.2 (div_pos (hP.pos x) (FM.DensityAux.crit_pos n))).ne'
  have := hac.isOpenPosMeasure
  refine ⟨ENNReal.toReal_pos (isOpen_univ.measure_pos ν univ_nonempty).ne' (measure_ne_top _ _),
    measure_ne_top _ _, ?_⟩
  obtain ⟨C, -, k₀, -, h⟩ := FM.abs_finrank_sub_le hP hν'
  refine ⟨C, k₀, fun k hk ↦ ?_⟩
  have := h k hk
  rw [show finrank ℂ (L.system.H k) = finrank ℂ (L.pow k).sections from
    finrank_sectionSpace (L.pow k)] at this
  convert this using 3
  rw [FM.criticalDensity]; ring

/-- The estimate (2.1), p. 384: the total variation of `N_k⁻¹ K_k(x, x) dσ - ν`, here as
`sup_A |b_k(A) - ν(A)|`, which is half of the norm. -/
theorem bergmanMeasure_sub_le (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∀ A : Set X, MeasurableSet A →
      |(bergmanMeasure (normalize V) (sectionSpace (L.pow k))).real A - (normalize ν).real A| ≤
        C / √k := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have h0 : V univ ≠ 0 := (isOpen_univ.measure_pos V univ_nonempty).ne'
  have ht : V univ ≠ ⊤ := measure_ne_top _ _
  obtain ⟨𝓜, -, hPk, -, hD⟩ := hL.exists_localModel hV
  have hP := 𝓜.isPositive hPk (hL.kernel_decay hV)
  obtain ⟨-, C, k₀, h⟩ := exists_bergmanMeasure_close hP (hD ν hν)
  refine ⟨C, k₀, fun k hk A hA ↦ ?_⟩
  rw [normalize, bergmanMeasure_smul_measure (V := V) (H := sectionSpace (L.pow k))
    (L.system.isSectionSpace k) (ENNReal.inv_ne_zero.2 ht) (ENNReal.inv_ne_top.2 h0)]
  exact (h k hk).1 A hA

/-- The off-diagonal estimate (2.3), p. 385. -/
theorem norm_kernel_le (hV : IsVolume n V) (hL : L.IsPositive) :
    ∃ (c C : ℝ) (k₀ : ℕ), 0 < c ∧ ∀ k ≥ k₀, ∀ x y : X,
      ‖kernel (normalize V) (sectionSpace (L.pow k)) x y‖ ≤
        C * finrank ℂ (L.pow k).sections * Real.exp (-c * √k * dist x y) := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have h0 : V univ ≠ 0 := (isOpen_univ.measure_pos V univ_nonempty).ne'
  have ht : V univ ≠ ⊤ := measure_ne_top _ _
  obtain ⟨𝓜, -, hPk, -, -⟩ := hL.exists_localModel hV
  have hP := 𝓜.isPositive hPk (hL.kernel_decay hV)
  obtain ⟨c, C, hc, hC, k₀, -, h⟩ := hP.decay
  obtain ⟨c', C', hc', -, k₁, -, h'⟩ := hP.diag
  have hv : (0 : ℝ) < (V univ).toReal := ENNReal.toReal_pos h0 ht
  refine ⟨c, C / c', max k₀ k₁, hc, fun k hk x y ↦ ?_⟩
  have hS : FM.IsSectionSpace (sectionSpace (L.pow k)) := L.system.isSectionSpace k
  have hN : c' * (k : ℝ) ^ n * (V univ).toReal ≤ finrank ℂ (L.pow k).sections := by
    rw [← finrank_sectionSpace, ← FM.integral_norm_kernel_self (V := V) hS]
    calc _ = ∫ _x, c' * (k : ℝ) ^ n ∂V := by simp [mul_comm, Measure.real]
      _ ≤ _ := integral_mono (integrable_const _)
        (((FM.continuous_norm_kernel hS).comp (continuous_id.prodMk
          continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _))
        fun x ↦ (h' k ((le_max_right _ _).trans hk) x).1
  rw [normalize, kernel_smul_measure hS (ENNReal.inv_ne_zero.2 ht) (ENNReal.inv_ne_top.2 h0),
    norm_mul]
  have h1 : ‖kernel V (sectionSpace (L.pow k)) x y‖ ≤
      C * (k : ℝ) ^ n * Real.exp (-c * √k * dist x y) := h k ((le_max_left _ _).trans hk) x y
  have : ‖((((V univ)⁻¹).toReal : ℂ))⁻¹‖ = (V univ).toReal := by simp
  rw [this]
  calc _ ≤ (V univ).toReal * (C * (k : ℝ) ^ n * Real.exp (-c * √k * dist x y)) := by gcongr
    _ = C / c' * (c' * (k : ℝ) ^ n * (V univ).toReal) * Real.exp (-c * √k * dist x y) := by
      field_simp
    _ ≤ _ := by gcongr

/-- The estimate (2.2), p. 385. -/
theorem integral_dist_mul_norm_kernel_le (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∀ y : X,
      ∫ x, dist x y * ‖kernel (normalize V) (sectionSpace (L.pow k)) x y‖ ∂(normalize V) ≤
        C / √k := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have h0 : V univ ≠ 0 := (isOpen_univ.measure_pos V univ_nonempty).ne'
  have ht : V univ ≠ ⊤ := measure_ne_top _ _
  obtain ⟨𝓜, -, hPk, -, -⟩ := hL.exists_localModel hV
  have hP := 𝓜.isPositive hPk (hL.kernel_decay hV)
  obtain ⟨C, -, k₀, -, h⟩ := FM.integral_dist_mul_kernel_le (hV.volumeBounds hn) hP
  refine ⟨C, k₀, fun k hk y ↦ (le_of_eq ?_).trans (h k hk y)⟩
  have hs : sectionSpace (L.pow k) = L.system.H k := rfl
  rw [hs, normalize, integral_smul_measure, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only
  rw [kernel_smul_measure (L.system.isSectionSpace k) (ENNReal.inv_ne_zero.2 ht)
    (ENNReal.inv_ne_top.2 h0), dist_comm, ← FM.conj_kernel, norm_mul, RCLike.norm_conj]
  have : (0 : ℝ) < (V univ).toReal := ENNReal.toReal_pos h0 ht
  simp [abs_of_pos this]
  field_simp

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The normalized volume is a probability measure. -/
private lemma isProbabilityMeasure_normalize_volume (hV : IsVolume n V) :
    IsProbabilityMeasure (normalize V) := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have : NeZero V := ⟨Measure.measure_univ_pos.1 (isOpen_univ.measure_pos V univ_nonempty)⟩
  exact isProbabilityMeasureSMul

/-- **Theorem 1.2** (p. 380). The expected Kantorovich–Vaserstein distance from the empirical
measure of the `β`-ensemble of `Lᵏ` to the equilibrium measure is at most `C / √k`. The constant is
the same for all `β ≥ 1`. The bundle `Lᵏ` must have a nonzero section, which holds for large `k`:
see `finrank_sections_asymptotics`. -/
theorem theorem1_2 (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) :
    ∃ C : ℝ, ∀ β : ℝ, 1 ≤ β → ∀ k : ℕ, 1 ≤ k → 0 < finrank ℂ (L.pow k).sections →
      ∀ b : Basis (Fin (finrank ℂ (L.pow k).sections)) ℂ (L.pow k).sections,
        ∫⁻ x, wasserstein (empiricalMeasure x) (normalize ν)
          ∂(bundleEnsemble (L.pow k) (normalize V) b β) ≤ ENNReal.ofReal (C / √k) := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have := isProbabilityMeasure_normalize_volume hV
  have : (normalize V).IsOpenPosMeasure :=
    Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.2 (measure_ne_top V univ))
  have h0 : V univ ≠ 0 := (isOpen_univ.measure_pos V univ_nonempty).ne'
  obtain ⟨𝓜, -, hPk, -, hD⟩ := hL.exists_localModel hV
  have hP := 𝓜.isPositive hPk (hL.kernel_decay hV)
  obtain ⟨hprob, C₂, k₂, h₂⟩ := exists_bergmanMeasure_close hP (hD ν hν)
  obtain ⟨C₁, k₁, h₁⟩ := integral_dist_mul_norm_kernel_le hn hV hL
  set k₀ := max k₁ k₂
  set Δ := diam (univ : Set X)
  refine ⟨max (max C₁ 0 + max C₂ 0) (Δ * √k₀), fun β hβ k hk hN b ↦ ?_⟩
  have hsq : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hS : FM.IsSectionSpace (sectionSpace (L.pow k)) := (L.pow k).isSectionSpace
  have hinj : Function.Injective ((L.pow k).valₗ.domRestrict (L.pow k).sections) := fun s t h ↦
    Subtype.ext ((L.pow k).injOn_val s.property t.property h)
  let e : (L.pow k).sections ≃ₗ[ℂ] sectionSpace (L.pow k) :=
    (LinearEquiv.ofInjective _ hinj).trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))
  have hlaw : bundleEnsemble (L.pow k) (normalize V) b β =
      betaEnsemble (normalize V) (fun i ↦ (b.map e i : X → ℂ)) β := rfl
  rw [hlaw]
  have := isProbabilityMeasure_betaEnsemble (V := normalize V) hS (b.map e)
    (lt_of_lt_of_le one_pos hβ)
  have hemp := fun x : Fin (finrank ℂ (L.pow k).sections) → X ↦
    isProbabilityMeasure_empiricalMeasure hN x
  rcases lt_or_ge k k₀ with hkk | hkk
  · have hsmall : Δ ≤ max (max C₁ 0 + max C₂ 0) (Δ * √k₀) / √k := by
      rw [le_div_iff₀ hsq]
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hkk.le))
        diam_nonneg).trans (le_max_right _ _)
    refine (lintegral_mono fun x ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    exact wasserstein_le_diam.trans (ENNReal.ofReal_le_ofReal hsmall)
  have hN' : 0 < finrank ℂ (sectionSpace (L.pow k)) := by rwa [finrank_sectionSpace]
  have := isProbabilityMeasure_bergmanMeasure (V := normalize V) hS hN'
  have hmean := lintegral_wasserstein_bergmanMeasure_le (V := normalize V) hS (b.map e) hN hβ
    (h₁ k ((le_max_left _ _).trans hkk))
  have hbm : bergmanMeasure (normalize V) (sectionSpace (L.pow k)) =
      bergmanMeasure V (sectionSpace (L.pow k)) :=
    bergmanMeasure_smul_measure hS (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
      (ENNReal.inv_ne_top.2 h0)
  have hW : wasserstein (bergmanMeasure (normalize V) (sectionSpace (L.pow k))) (normalize ν) ≤
      ENNReal.ofReal (C₂ / √k) := by
    rw [hbm]
    exact (h₂ k ((le_max_right _ _).trans hkk)).2
  refine (lintegral_mono fun x ↦ (wasserstein_triangle (empiricalMeasure x)
    (bergmanMeasure (normalize V) (sectionSpace (L.pow k))) (normalize ν)).trans
      (add_le_add le_rfl hW)).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have hpos : ∀ C : ℝ, ENNReal.ofReal (C / √k) ≤ ENNReal.ofReal (max C 0 / √k) := fun C ↦
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_left _ _) hsq.le)
  refine (add_le_add (hmean.trans (hpos C₁)) (hpos C₂)).trans ?_
  rw [← ENNReal.ofReal_add (div_nonneg (le_max_right _ _) hsq.le)
    (div_nonneg (le_max_right _ _) hsq.le), ← add_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_left _ _) hsq.le)

/-- **Corollary 3.1** (p. 386), with `√(log k)` in dimension one. For each `k` the random
configuration `x k` has the law of the ensemble of `Lᵏ` with `β = 2`. The configurations need not be
independent. -/
theorem corollary3_1_sqrt_log (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν)
    (b : ∀ k, Basis (Fin (finrank ℂ (L.pow k).sections)) ℂ (L.pow k).sections)
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {x : ∀ k, Ω → Fin (finrank ℂ (L.pow k).sections) → X} (hx : ∀ k, AEMeasurable (x k) Q)
    (hlaw : ∀ k, Q.map (x k) = bundleEnsemble (L.pow k) (normalize V) (b k) 2) :
    ∃ C : ℝ, ∀ᵐ a ∂Q, ∀ᶠ k : ℕ in atTop, wasserstein (empiricalMeasure (x k a)) (normalize ν) ≤
      ENNReal.ofReal (if n = 1 then C * √(Real.log k) / √k else C / √k) := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have := isProbabilityMeasure_normalize_volume hV
  have : (normalize V).IsOpenPosMeasure :=
    Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.2 (measure_ne_top V univ))
  obtain ⟨𝓜, -, hPk, -, hD⟩ := hL.exists_localModel hV
  have hP := 𝓜.isPositive hPk (hL.kernel_decay hV)
  obtain ⟨hprob, -⟩ := exists_bergmanMeasure_close hP (hD ν hν)
  have hS : ∀ k, FM.IsSectionSpace (sectionSpace (L.pow k)) := fun k ↦ (L.pow k).isSectionSpace
  have hinj : ∀ k, Function.Injective ((L.pow k).valₗ.domRestrict (L.pow k).sections) :=
    fun k s t h ↦ Subtype.ext ((L.pow k).injOn_val s.property t.property h)
  let e : ∀ k, (L.pow k).sections ≃ₗ[ℂ] sectionSpace (L.pow k) := fun k ↦
    (LinearEquiv.ofInjective _ (hinj k)).trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))
  have hP2 : ∀ k, IsProbabilityMeasure (bundleEnsemble (L.pow k) (normalize V) (b k) 2) :=
    fun k ↦ isProbabilityMeasure_betaEnsemble (V := normalize V) (hS k) ((b k).map (e k)) two_pos
  obtain ⟨hm, -, C₀, k₁, hasym⟩ := finrank_sections_asymptotics hV hL hν
  obtain ⟨C, hC⟩ := theorem1_2 hn hV hL hν
  set c := ν.real univ / ((2 * Real.pi) ^ n * n.factorial)
  have hc0 : 0 < c := div_pos hm (by positivity)
  set k₀ := max (max k₁ 1) ⌈(2 * C₀ / c) ^ 2⌉₊
  have hN : ∀ k ≥ k₀, c / 2 * (k : ℝ) ^ n ≤ finrank ℂ (L.pow k).sections := fun k hk ↦ by
    have hk1 : 1 ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
    have hsq : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk1)
    have h1 := (abs_le.1 (hasym k ((le_max_left _ _).trans ((le_max_left _ _).trans hk)))).1
    have h2 : 2 * C₀ / c ≤ √(k : ℝ) := by
      refine Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans ?_)
      exact_mod_cast (le_max_right _ _).trans hk
    rw [div_le_iff₀ hc0] at h2
    have h3 : C₀ * (k : ℝ) ^ n / √k ≤ c / 2 * (k : ℝ) ^ n := by
      rw [div_le_iff₀ hsq]
      have := mul_le_mul_of_nonneg_right h2 (pow_nonneg (Nat.cast_nonneg (α := ℝ) k) n)
      linear_combination this / 2
    linarith
  refine ae_eventually_wasserstein_le (N := fun k ↦ finrank ℂ (L.pow k).sections)
    (fun k ↦ bundleEnsemble (L.pow k) (normalize V) (b k) 2) (normalize ν) hn (A := C)
    (c := c / 2) (D := diam (univ : Set X) + 1) (half_pos hc0)
    (by linarith [diam_nonneg (s := (univ : Set X))]) (k₀ := k₀) hN (fun k hk ↦ ?_)
    (fun k _ a ha ↦ ?_) hx hlaw
  · have hk1 : 1 ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
    have hpos : (0 : ℝ) < finrank ℂ (L.pow k).sections :=
      lt_of_lt_of_le (mul_pos (half_pos hc0) (pow_pos (by exact_mod_cast hk1) n)) (hN k hk)
    exact hC 2 one_le_two k hk1 (by exact_mod_cast hpos) (b k)
  · exact measureReal_wasserstein_le (V := normalize V) (hS k) ((b k).map (e k)) (normalize ν)
      (le_add_of_nonneg_right zero_le_one) ha

/-- **Corollary 3.1** (p. 386), first case: `W(μ_k, ν) = O(1 / √k)` almost surely if
`dim X > 1`. -/
theorem corollary3_1_of_one_lt (hn : 1 < n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν)
    (b : ∀ k, Basis (Fin (finrank ℂ (L.pow k).sections)) ℂ (L.pow k).sections)
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {x : ∀ k, Ω → Fin (finrank ℂ (L.pow k).sections) → X} (hx : ∀ k, AEMeasurable (x k) Q)
    (hlaw : ∀ k, Q.map (x k) = bundleEnsemble (L.pow k) (normalize V) (b k) 2) :
    ∃ C : ℝ, ∀ᵐ a ∂Q, ∀ᶠ k : ℕ in atTop, wasserstein (empiricalMeasure (x k a)) (normalize ν) ≤
      ENNReal.ofReal (C / √k) := by
  obtain ⟨C, h⟩ := corollary3_1_sqrt_log hn.le hV hL hν b hx hlaw
  exact ⟨C, by simpa only [ite_eq_right hn.ne'] using h⟩

/-- **Corollary 3.1** (p. 386), second case: `W(μ_k, ν) = O(log k / √k)` almost surely if
`dim X = 1`. -/
theorem corollary3_1_of_eq_one (hn : n = 1) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν)
    (b : ∀ k, Basis (Fin (finrank ℂ (L.pow k).sections)) ℂ (L.pow k).sections)
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {x : ∀ k, Ω → Fin (finrank ℂ (L.pow k).sections) → X} (hx : ∀ k, AEMeasurable (x k) Q)
    (hlaw : ∀ k, Q.map (x k) = bundleEnsemble (L.pow k) (normalize V) (b k) 2) :
    ∃ C : ℝ, ∀ᵐ a ∂Q, ∀ᶠ k : ℕ in atTop, wasserstein (empiricalMeasure (x k a)) (normalize ν) ≤
      ENNReal.ofReal (C * Real.log k / √k) := by
  obtain ⟨C, h⟩ := corollary3_1_sqrt_log hn.ge hV hL hν b hx hlaw
  refine ⟨|C|, ?_⟩
  filter_upwards [h] with a ha
  filter_upwards [ha, eventually_ge_atTop 3] with k hk h3
  have h3' : (3 : ℝ) ≤ k := by exact_mod_cast h3
  have hlog : 1 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact Real.exp_one_lt_three.le.trans h3'
  have hsqrt : √(Real.log k) ≤ Real.log k :=
    Real.sqrt_le_iff.2 ⟨zero_le_one.trans hlog, le_self_pow₀ hlog two_ne_zero⟩
  rw [ite_eq_left hn] at hk
  refine hk.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)))
  exact mul_le_mul (le_abs_self C) hsqrt (Real.sqrt_nonneg _) (abs_nonneg _)

end Main

end BetaEnsembles
