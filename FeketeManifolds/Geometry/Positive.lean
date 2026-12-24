/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Kernel
public import FeketeManifolds.Geometry.Gluing
public import FeketeManifolds.Geometry.Normal
public import FeketeManifolds.Geometry.Regular
import FeketeManifolds.Geometry.Curvature
import FeketeManifolds.Geometry.Positive.DecayMain
import FeketeManifolds.Geometry.Positive.Peak

/-!
# Positive line bundles: approximation (Lemma 16), peak sections and decay of the kernel (9)

The local lemmas are in the files of `FeketeManifolds/Geometry/Positive/`: smooth sections given
by a function in a chart and their `∂̄` (`Patch`, `Energy`), cut-offs (`Cutoff`), the gluing of
`f(√k z) e^{k q}` (`Approx`), peak sections (`Peak`) and the decay of the kernel (`Weight`,
`PeakFn`, `Decay`, `DecayMain`).

## Implementation notes

* Peak sections: the value at the centre of the section given by the gluing theorem is estimated
  by the sub-mean value property in the normal coordinates, at the scale `M = k ^ (1/6)`.
* The estimate (9) is proved with the weight `τ = ε √(1 + k |Φ x - Φ y|²)`, where `Φ` is a smooth
  embedding of `X` in a Euclidean space with `c d(x, y) ≤ |Φ x - Φ y|`; so no smoothness of the
  Riemannian distance is used. The estimate near the diagonal follows from `Π(x, x) ≤ C k ^ n`.
-/

public section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

/-- **Lemma 16** and peak sections for a positive line bundle, at all points. The measure
`(i∂∂̄φ)ⁿ` has density `β / criticalDensity` with `β = 1 / (πⁿ D)`. -/
theorem HermitianLineBundle.IsPositive.exists_localModel (hV : IsVolume n V)
    {L : HermitianLineBundle n X} (hL : L.IsPositive) :
    ∃ 𝓜 : LocalModel L.system V n univ, 𝓜.HasApprox ∧ 𝓜.HasPeak ∧
      (∀ x, ∀ z ∈ ball (0 : Cn n) 𝓜.r₀, MDifferentiableAt 𝓘(ℂ, Cn n) 𝓘(ℂ, Cn n) (𝓜.T₀ x) z) ∧
      ∀ ν : Measure X, L.IsCurvatureMeasure ν → ν = V.withDensity fun x ↦
        ENNReal.ofReal (1 / (Real.pi ^ n * 𝓜.D x) / criticalDensity n) := by
  have := hV.isFiniteMeasure
  obtain ⟨P⟩ := exists_positiveModel hV hL
  refine ⟨P.𝓜, P.hasApprox hL, P.hasPeak hL, fun x z hz ↦ ?_, fun ν hν ↦
    HermitianLineBundle.IsCurvatureMeasure.eq_withDensity hL hV hν
      fun x ↦ NormalCharts.D_eq hV P.𝓒 P.𝓜 (fun x _ z ↦ P.T_eq x z) (mem_univ x)⟩
  have hzt : P.𝒜.e (P.𝓒.j x) x + P.𝓒.A x z ∈ (P.𝒜.e (P.𝓒.j x)).target :=
    (P.patch x).aff_mem_target hz
  have h1 : MDifferentiableAt 𝓘(ℂ, Cn n) 𝓘(ℂ, Cn n) (P.𝒜.e (P.𝓒.j x)).symm
      (P.𝒜.e (P.𝓒.j x) x + P.𝓒.A x z) :=
    mdifferentiableAt_atlas_symm (P.𝒜.mem_atlas _) hzt
  have h2 : MDifferentiableAt 𝓘(ℂ, Cn n) 𝓘(ℂ, Cn n)
      (fun w : Cn n ↦ P.𝒜.e (P.𝓒.j x) x + P.𝓒.A x w) z :=
    ((P.𝓒.A x).differentiableAt.const_add _).mdifferentiableAt
  have heq : P.𝓜.T₀ x = (P.𝒜.e (P.𝓒.j x)).symm ∘
      fun w : Cn n ↦ P.𝒜.e (P.𝓒.j x) x + P.𝓒.A x w := funext fun w ↦ P.T_eq x w
  rw [heq]
  exact h1.comp z h2

omit [ChartedSpace (Cn n) X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- A sub-mean value estimate bounds the kernel on the diagonal. -/
private theorem norm_kernel_self_le [IsFiniteMeasure V] [V.IsOpenPosMeasure]
    {H : Submodule ℂ (X → ℂ)} (hH : IsSectionSpace H) {A r : ℝ} (hA : 0 ≤ A)
    (hmean : ∀ s ∈ H, ∀ z, ‖s z‖ ^ 2 ≤ A * ∫ w in ball z r, ‖s w‖ ^ 2 ∂V) (z : X) :
    ‖kernel V H z z‖ ≤ A := by
  set K := ‖kernel V H z z‖ with hK
  have h1 := hmean _ (kernel_mem (V := V) (H := H) z) z
  have h2 : ∫ w in ball z r, ‖kernel V H w z‖ ^ 2 ∂V ≤ K := by
    have h3 : ∀ w, ‖kernel V H w z‖ = ‖kernel V H z w‖ := fun w ↦ by
      rw [← conj_kernel z w, Complex.norm_conj]
    simp_rw [h3]
    rw [hK, ← integral_norm_kernel_sq hH z]
    refine setIntegral_le_integral ?_ (.of_forall fun _ ↦ sq_nonneg _)
    have hc : Continuous fun w ↦ ‖kernel V H z w‖ :=
      (continuous_norm_kernel hH).comp (continuous_const.prodMk continuous_id)
    exact (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 hA)
  rcases eq_or_lt_of_le (norm_nonneg (kernel V H z z)) with h | h
  · rw [hK, ← h]
    exact hA
  rw [sq] at h4
  exact le_of_mul_le_mul_right h4 h

omit [ChartedSpace (Cn n) X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The kernel is bounded by its bound on the diagonal. -/
private theorem norm_kernel_le_of_diag [IsFiniteMeasure V] [V.IsOpenPosMeasure]
    {H : Submodule ℂ (X → ℂ)} (hH : IsSectionSpace H) {A : ℝ} (hA : 0 ≤ A)
    (hdiag : ∀ z, ‖kernel V H z z‖ ≤ A) (x y : X) : ‖kernel V H x y‖ ≤ A := by
  have h2 := norm_sq_le_kernel (V := V) hH (kernel_mem (V := V) (H := H) y) x
  have h3 : ∫ w, ‖kernel V H w y‖ ^ 2 ∂V = ‖kernel V H y y‖ := by
    rw [← integral_norm_kernel_sq hH y]
    exact integral_congr_ae (.of_forall fun w ↦ by
      change ‖kernel V H w y‖ ^ 2 = ‖kernel V H y w‖ ^ 2
      rw [← conj_kernel y w, Complex.norm_conj])
  rw [h3] at h2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hA two_ne_zero).1 (h2.trans ?_)
  rw [sq]
  exact mul_le_mul (hdiag x) (hdiag y) (norm_nonneg _) hA

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- Far from the diagonal, the twisted estimate gives the exponential decay. -/
private theorem norm_val_le_of_twisted [IsFiniteMeasure V] {L : HermitianLineBundle n X}
    (D : DecayData L V) {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk1 : 1 ≤ k) {Cs C₁ : ℝ} (hCs : 0 ≤ Cs)
    (hC₁ : 0 ≤ C₁) {x y : X} {p G : (L.pow k).ι → X → ℂ}
    (hmean : ‖(L.pow k).val p x‖ ^ 2 ≤
      Cs * (k : ℝ) ^ n * ∫ w in ball x (1 / √k), ‖(L.pow k).val p w‖ ^ 2 ∂V)
    (hG : (L.pow k).IsSmoothSection G) (hp : p ∈ (L.pow k).sections)
    (hGsupp : ∀ z, D.𝒜.A * (√k)⁻¹ < dist z y → (L.pow k).val G z = 0)
    (hxy : (D.𝒜.A + 2) / √k ≤ dist x y)
    (hI : ∫ z, ‖(L.pow k).val (G - p) z‖ ^ 2 * Real.exp (D.τ ε k y z) ∂V ≤ C₁ * (k : ℝ) ^ n) :
    ‖(L.pow k).val p x‖ ≤ √(Cs * C₁ * Real.exp (ε * D.c)) * (k : ℝ) ^ n *
      Real.exp (-(ε * D.c / 2) * √k * dist x y) := by
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk1)
  have hDc := D.c_pos
  set c := ε * D.c / 2 with hc
  set R₀ := D.𝒜.A + 2 with hR₀
  set E := Real.exp (-(ε * D.c * (√k * dist x y - 1))) with hE
  set I := ∫ z, ‖(L.pow k).val (G - p) z‖ ^ 2 * Real.exp (D.τ ε k y z) ∂V
  have hball : ∀ z ∈ ball x (1 / √k), ‖(L.pow k).val p z‖ ^ 2 ≤
      E * (‖(L.pow k).val (G - p) z‖ ^ 2 * Real.exp (D.τ ε k y z)) := by
    intro z hz
    rw [mem_ball] at hz
    have hzy : dist x y - 1 / √k ≤ dist z y := by
      have := dist_triangle x z y
      rw [dist_comm x z] at this
      linarith
    have hfar : D.𝒜.A * (√k)⁻¹ < dist z y := by
      refine lt_of_lt_of_le ?_ hzy
      have h1 : R₀ / √k = D.𝒜.A * (√k)⁻¹ + 1 / √k + 1 / √k := by
        rw [hR₀]
        ring
      have h2 : (0 : ℝ) < 1 / √k := by positivity
      linarith
    have hval : (L.pow k).val (G - p) z = -(L.pow k).val p z := by
      have : (L.pow k).val (G - p) z = (L.pow k).val G z - (L.pow k).val p z :=
        congrFun (map_sub (L.pow k).valₗ G p) z
      rw [this, hGsupp z hfar, zero_sub]
    have hτ : ε * D.c * (√k * dist x y - 1) ≤ D.τ ε k y z := by
      have h1 : √k * ‖D.Φ z - D.Φ y‖ ≤ √(1 + k * ‖D.Φ z - D.Φ y‖ ^ 2) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
        exact le_add_of_nonneg_left zero_le_one
      have h2 : D.c * (√k * dist x y - 1) ≤ √k * ‖D.Φ z - D.Φ y‖ := by
        have h3 : √k * dist x y - 1 = √k * (dist x y - 1 / √k) := by
          field_simp
        rw [h3, mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hzy hDc.le).trans
          (D.le_Φ z y)) hsk.le
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h2.trans h1) hε
    rw [hval, norm_neg, mul_left_comm, hE, ← Real.exp_add]
    exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (by linarith))
  have hvc : Continuous fun z ↦ ‖(L.pow k).val (G - p) z‖ ^ 2 * Real.exp (D.τ ε k y z) := by
    refine (((L.pow k).continuous_norm_val ⟨fun i ↦
      (hG.1 i).continuousOn.sub (hp.1 i).continuousOn, fun i j z hz ↦ ?_⟩).pow 2).mul
      (Real.continuous_exp.comp (D.contMDiff_τ ε k y).continuous)
    simp only [Pi.sub_apply, hG.2 i j z hz, hp.2.1 i j z hz, mul_sub]
  have hvi : Integrable (fun z ↦ ‖(L.pow k).val (G - p) z‖ ^ 2 * Real.exp (D.τ ε k y z)) V :=
    hvc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint : ∫ z in ball x (1 / √k), ‖(L.pow k).val p z‖ ^ 2 ∂V ≤ E * I := by
    have h1 : ∫ z in ball x (1 / √k), ‖(L.pow k).val p z‖ ^ 2 ∂V ≤
        ∫ z in ball x (1 / √k),
          E * (‖(L.pow k).val (G - p) z‖ ^ 2 * Real.exp (D.τ ε k y z)) ∂V :=
      integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (hvi.const_mul E).integrableOn
        ((ae_restrict_iff' measurableSet_ball).2 (.of_forall hball))
    refine h1.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hvi
      (.of_forall fun _ ↦ by positivity)) (Real.exp_nonneg _)
  have h1 : ‖(L.pow k).val p x‖ ^ 2 ≤
      (√(Cs * C₁ * Real.exp (ε * D.c)) * (k : ℝ) ^ n * Real.exp (-c * √k * dist x y)) ^ 2 := by
    refine hmean.trans ((mul_le_mul_of_nonneg_left (hint.trans
      (mul_le_mul_of_nonneg_left hI (Real.exp_nonneg _))) (by positivity)).trans_eq ?_)
    have h2 : E = Real.exp (ε * D.c) * Real.exp (-c * √k * dist x y) ^ 2 := by
      rw [hE, ← Real.exp_natCast_mul, ← Real.exp_add, hc]
      congr 1
      push_cast
      ring
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), h2]
    ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

/-- The estimate (9). -/
theorem HermitianLineBundle.IsPositive.kernel_decay (hV : IsVolume n V)
    {L : HermitianLineBundle n X} (hL : L.IsPositive) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ x y,
      ‖kernel V (L.system.H k) x y‖ ≤ C * (k : ℝ) ^ n * Real.exp (-c * √k * dist x y) := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  obtain ⟨D⟩ := exists_decayData hV hL
  obtain ⟨ε, C₁, hε, hC₁, k₀, hk₀, htw⟩ := D.exists_twisted
  obtain ⟨Cs, hCs, hsub⟩ := (L.isRegular hV).submean 2 one_le_two
  have hDc := D.c_pos
  set c := ε * D.c / 2 with hc
  have hc0 : 0 < c := by positivity
  set R₀ := D.𝒜.A + 2
  refine ⟨c, max (Cs * Real.exp (c * R₀)) √(Cs * C₁ * Real.exp (ε * D.c)), hc0,
    lt_max_of_lt_left (by positivity), k₀, hk₀, fun k hk x y ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk1)
  have hH := L.system.isSectionSpace k
  have hkn : (√(k : ℝ) / 1) ^ (2 * n) = (k : ℝ) ^ n := by
    rw [div_one, pow_mul, Real.sq_sqrt (Nat.cast_nonneg k)]
  have hmean : ∀ s ∈ L.system.H k, ∀ z,
      ‖s z‖ ^ 2 ≤ Cs * (k : ℝ) ^ n * ∫ w in ball z (1 / √k), ‖s w‖ ^ 2 ∂V := by
    intro s hs z
    have h := hsub k hk1 s hs z 1 one_pos le_rfl
    simpa only [Real.rpow_two, hkn] using h
  have hdiag : ∀ z, ‖kernel V (L.system.H k) z z‖ ≤ Cs * (k : ℝ) ^ n := fun z ↦
    norm_kernel_self_le hH (by positivity) (fun s hs z ↦ hmean s hs z) z
  rcases le_or_gt (dist x y) (R₀ / √k) with hxy | hxy
  · -- near the diagonal
    have h1 := norm_kernel_le_of_diag hH (V := V) (by positivity) hdiag x y
    have h4 : 1 ≤ Real.exp (c * R₀) * Real.exp (-c * √k * dist x y) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h5 : √k * dist x y ≤ R₀ := by
        rw [mul_comm]
        exact (le_div_iff₀ hsk).1 hxy
      have := mul_le_mul_of_nonneg_left h5 hc0.le
      linarith
    refine h1.trans ((le_mul_of_one_le_right (by positivity) h4).trans ?_)
    have h6 : Cs * (k : ℝ) ^ n * (Real.exp (c * R₀) * Real.exp (-c * √k * dist x y)) =
        Cs * Real.exp (c * R₀) * (k : ℝ) ^ n * Real.exp (-c * √k * dist x y) := by ring
    rw [h6]
    gcongr
    exact le_max_left _ _
  -- away from the diagonal
  obtain ⟨p, hp, G, hG, hGsupp, hpK, hI⟩ := htw k hk y
  rw [← hpK x]
  have h1 := norm_val_le_of_twisted D hε.le hk1 hCs.le hC₁.le
    (hmean _ (Submodule.mem_map_of_mem hp) x) hG hp hGsupp hxy.le hI
  refine h1.trans ?_
  rw [← hc]
  gcongr
  exact le_max_right _ _

end FM
