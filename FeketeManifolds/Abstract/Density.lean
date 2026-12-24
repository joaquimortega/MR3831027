/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Decay
public import FeketeManifolds.Abstract.Landau

/-!
# Density of sampling and interpolation arrays (Section 6)

Lemma 13, Theorem 3 and Corollary 1. The measure `(i∂∂̄φ)ⁿ` is `ν`, and `β dV = ν / ((2π)ⁿ n!)`.
The inequality (39) of Lemma 13 needs `r ≥ 1`: as printed, for all `r > 0`, it is false.

## Implementation notes

* The estimates of the integral of the Bergman function on a ball (the common part of (38), (39)
  and (40)) are in the namespace `DensityAux`; Section 7 uses them too.
* (38) holds for all `r > 0` because for `r < 1` its left side is not positive, `K` being large.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure]
  {S : SectionSystem X} {n : ℕ} {β : X → ℝ} {ν : Measure X}

/-! ### The measure `ν` and the integral of the Bergman function on a ball -/

namespace DensityAux

/-- The critical density is positive. -/
theorem crit_pos (n : ℕ) : 0 < criticalDensity n := by
  rw [criticalDensity]; positivity

omit [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The density `β` is bounded below. -/
theorem exists_le_beta (hP : S.IsPositive V n β) : ∃ b : ℝ, 0 < b ∧ ∀ x, b ≤ β x := by
  cases isEmpty_or_nonempty X
  · exact ⟨1, one_pos, fun x ↦ isEmptyElim x⟩
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hP.continuous.continuousOn
  exact ⟨β x, hP.pos x, fun y ↦ hx (mem_univ y)⟩

omit [V.IsOpenPosMeasure] in
/-- `β` is integrable. -/
theorem integrable_beta (hP : S.IsPositive V n β) : Integrable β V :=
  hP.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [V.IsOpenPosMeasure] in
/-- `ν` as an integral. -/
theorem measure_eq (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    {s : Set X} (hs : MeasurableSet s) :
    ν s = ENNReal.ofReal (∫ x in s, β x / criticalDensity n ∂V) := by
  rw [hν, withDensity_apply _ hs,
    ofReal_integral_eq_lintegral_ofReal ((integrable_beta hP).div_const _).restrict
      (ae_of_all _ fun x ↦ div_nonneg (hP.pos x).le (crit_pos n).le)]

omit [V.IsOpenPosMeasure] in
/-- `ν` is a finite measure. -/
theorem measure_ne_top (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    (s : Set X) : ν s ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ s))
  rw [measure_eq hP hν MeasurableSet.univ]
  exact ENNReal.ofReal_ne_top

omit [V.IsOpenPosMeasure] in
/-- `(2π)ⁿ n! ∫_s dν⁻¹ = ∫_s β dV`. -/
theorem crit_mul_real (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    {s : Set X} (hs : MeasurableSet s) :
    criticalDensity n * ν.real s = ∫ x in s, β x ∂V := by
  have h0 : 0 ≤ ∫ x in s, β x / criticalDensity n ∂V :=
    integral_nonneg fun x ↦ div_nonneg (hP.pos x).le (crit_pos n).le
  rw [measureReal_def, measure_eq hP hν hs, ENNReal.toReal_ofReal h0, integral_div,
    mul_div_cancel₀ _ (crit_pos n).ne']

/-- Balls of positive radius have positive `ν`-measure. -/
theorem real_ball_pos (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    (z : X) {r : ℝ} (hr : 0 < r) : 0 < ν.real (ball z r) := by
  obtain ⟨b, hb, hbβ⟩ := exists_le_beta hP
  have hV : 0 < V.real (ball z r) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos V z hr).ne' (MeasureTheory.measure_ne_top V _)
  have h : b * V.real (ball z r) ≤ criticalDensity n * ν.real (ball z r) := by
    rw [crit_mul_real hP hν measurableSet_ball]
    refine le_of_eq_of_le ?_ (setIntegral_mono (integrable_const b).integrableOn
      (integrable_beta hP).integrableOn hbβ)
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  exact pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hb hV) h) (crit_pos n).le

/-- `(r / √k) ^ (2n) = r ^ (2n) / kⁿ`. -/
theorem div_sqrt_pow (r : ℝ) (k n : ℕ) : (r / √k) ^ (2 * n) = r ^ (2 * n) / (k : ℝ) ^ n := by
  rw [div_pow, pow_mul √(k : ℝ), Real.sq_sqrt (Nat.cast_nonneg k)]

omit [V.IsOpenPosMeasure] in
/-- The lower bound `kⁿ ν(B(z, r / √k)) ≳ r^(2n)`. -/
theorem exists_le_crit_mul_ball (hV : VolumeBounds V (2 * n)) (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, 1 ≤ k → ∀ z : X, ∀ r : ℝ, 0 ≤ r →
      r / √k ≤ diam (univ : Set X) →
        a * r ^ (2 * n) ≤ criticalDensity n * (k : ℝ) ^ n * ν.real (ball z (r / √k)) := by
  obtain ⟨b, hb, hbβ⟩ := exists_le_beta hP
  obtain ⟨c, hc, hcV⟩ := hV.le_ball
  refine ⟨b * c, mul_pos hb hc, fun k hk z r hr hrd ↦ ?_⟩
  have hk0 : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast hk) n
  have h1 := hcV z (r / √k) (by positivity) hrd
  rw [div_sqrt_pow, mul_div_assoc', div_le_iff₀ hk0] at h1
  have h2 : b * V.real (ball z (r / √k)) ≤ criticalDensity n * ν.real (ball z (r / √k)) := by
    rw [crit_mul_real hP hν measurableSet_ball]
    refine le_of_eq_of_le ?_ (setIntegral_mono (integrable_const b).integrableOn
      (integrable_beta hP).integrableOn hbβ)
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  calc b * c * r ^ (2 * n) = b * (c * r ^ (2 * n)) := by ring
    _ ≤ b * (V.real (ball z (r / √k)) * (k : ℝ) ^ n) := by gcongr
    _ = b * V.real (ball z (r / √k)) * (k : ℝ) ^ n := by ring
    _ ≤ criticalDensity n * ν.real (ball z (r / √k)) * (k : ℝ) ^ n := by gcongr
    _ = _ := by ring

/-- By (34), `∫_Ω Π_k(x, x) dV = kⁿ ν(Ω) / ((2π)ⁿ n!) + O(r^(2n-1))` for a ball `Ω` of radius
`r / √k`. -/
theorem exists_abs_integral_kernel_sub_le (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n))
    (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) :
    ∃ E : ℝ, 0 < E ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ z : X, ∀ r : ℝ, 1 ≤ r →
      r / √k ≤ diam (univ : Set X) →
        |∫ x in ball z (r / √k), ‖kernel V (S.H k) x x‖ ∂V -
          criticalDensity n * (k : ℝ) ^ n * ν.real (ball z (r / √k))| ≤ E * r ^ (2 * n - 1) := by
  obtain ⟨C, hC, k₀, hk₀, has⟩ := hP.asymptotics
  obtain ⟨Cv, hCv, hball⟩ := hV.ball_le
  set D := diam (univ : Set X)
  refine ⟨C * Cv * D + 1, by positivity, k₀, hk₀, fun k hk z r hr hrd ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₀.trans hk
  set Ω := ball z (r / √k)
  have hcont : Continuous fun x ↦ ‖kernel V (S.H k) x x‖ :=
    (continuous_norm_kernel (S.isSectionSpace k)).comp (continuous_id.prodMk continuous_id)
  have hi1 : IntegrableOn (fun x ↦ ‖kernel V (S.H k) x x‖) Ω V :=
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have hi2 : IntegrableOn (fun x ↦ β x * (k : ℝ) ^ n) Ω V :=
    ((integrable_beta hP).mul_const _).integrableOn
  have heq : criticalDensity n * (k : ℝ) ^ n * ν.real Ω = ∫ x in Ω, β x * (k : ℝ) ^ n ∂V := by
    rw [integral_mul_const, ← crit_mul_real hP hν measurableSet_ball]; ring
  rw [heq, ← integral_sub hi1 hi2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C * (k : ℝ) ^ n / √k)
    (ae_of_all _ fun x ↦ ?_)).trans ?_
  · exact has k hk x
  rw [measureReal_restrict_apply_univ]
  have hrk : 0 ≤ r / √k := by positivity
  have hvol := hball z (r / √k) hrk
  rw [div_sqrt_pow] at hvol
  calc C * (k : ℝ) ^ n / √k * V.real Ω
      ≤ C * (k : ℝ) ^ n / √k * (Cv * (r ^ (2 * n) / (k : ℝ) ^ n)) := by gcongr
    _ = C * Cv * (r / √k) * r ^ (2 * n - 1) := by
      rw [show r ^ (2 * n) = r * r ^ (2 * n - 1) by
        rw [← pow_succ']; congr 1; omega]
      field_simp
    _ ≤ (C * Cv * D + 1) * r ^ (2 * n - 1) := by
      have : C * Cv * (r / √k) ≤ C * Cv * D := by gcongr
      gcongr
      linarith

/-- If `R ≤ r √k`, `r ≤ D` and `D √N < R`, then `N ≤ k`: large radii `R` force large levels. -/
theorem le_of_mul_sqrt_lt {D R r : ℝ} {N k : ℕ} (hD : 0 ≤ D) (hN : D * √N < R)
    (hR : R ≤ r * √k) (hr : r ≤ D) : N ≤ k := by
  have h1 : D * √N < D * √k := hN.trans_le (hR.trans (by gcongr))
  have h2 := Real.sqrt_lt_sqrt_iff (Nat.cast_nonneg N) |>.1 (lt_of_mul_lt_mul_left h1 hD)
  exact_mod_cast h2.le

/-- The ratio (2) as a real quotient. -/
theorem densityRatio_eq (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    (Λ : ℕ → Finset X) {k : ℕ} (hk : 1 ≤ k) (x : X) {r : ℝ} (hr : 0 < r) :
    densityRatio n ν Λ k x r = ENNReal.ofReal
      (((Λ k : Set X) ∩ ball x r).ncard / ((k : ℝ) ^ n * ν.real (ball x r))) := by
  have hfin : ((Λ k : Set X) ∩ ball x r).Finite := (Λ k).finite_toSet.inter_of_left _
  have hk0 : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast hk) n
  have hpos := real_ball_pos hP hν x hr
  rw [densityRatio, ENNReal.ofReal_div_of_pos (mul_pos hk0 hpos), ENNReal.ofReal_mul hk0.le,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top hP hν _),
    ENNReal.ofReal_pow (Nat.cast_nonneg k), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ← hfin.cast_ncard_eq]
  rfl

end DensityAux

open DensityAux

/-- **Lemma 13**, inequality (38). -/
theorem density_sampling (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) (hS : S.IsRegular V n)
    (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ (Λ : Finset X) (A B : ℝ),
      IsSeparatedAt δ k Λ → IsSamplingFor V (S.H k) ((k : ℝ) ^ n) Λ A B → ∀ z : X, ∀ r : ℝ,
        0 < r → r / √k ≤ diam (univ : Set X) →
          criticalDensity n - K * max 1 B / r ≤
            ((Λ : Set X) ∩ ball z (r / √k)).ncard / ((k : ℝ) ^ n * ν.real (ball z (r / √k))) := by
  obtain ⟨K₀, hK₀, hland⟩ := landau_sampling hS hδ hδ1
  obtain ⟨C₁, -, k₁, hk₁, hdec⟩ := integral_kernel_sq_compl_le hn hV hP
  obtain ⟨C₂, hC₂, hshell⟩ := encard_shell_le hn hV hδ hδ1
  obtain ⟨E, hE, k₂, -, hint⟩ := exists_abs_integral_kernel_sub_le hn hV hP hν
  obtain ⟨a, ha, hlow⟩ := exists_le_crit_mul_ball hV hP hν
  have hc := crit_pos n
  set c := criticalDensity n
  set T := K₀ * C₁ + C₂ + E
  refine ⟨max c (T * c / a), lt_max_of_lt_left hc, max k₁ k₂, le_max_of_le_left hk₁,
    fun k hk Λ A B hsep hsamp z r hr hrd ↦ ?_⟩
  set K := max c (T * c / a)
  have hk1 : 1 ≤ k := hk₁.trans ((le_max_left _ _).trans hk)
  have hk0 : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast hk1) n
  have hK0 : 0 < K := lt_max_of_lt_left hc
  have hB : (1 : ℝ) ≤ max 1 B := le_max_left _ _
  rcases lt_or_ge r 1 with hr1 | hr1
  · have h1 : c ≤ K * max 1 B / r := by
      rw [le_div_iff₀ hr]
      calc c * r ≤ c * 1 := by gcongr
        _ ≤ K * max 1 B := mul_le_mul (le_max_left _ _) hB zero_le_one hK0.le
    exact (sub_nonpos.2 h1).trans (by positivity)
  set Ω := ball z (r / √k)
  have hν0 : 0 < ν.real Ω := real_ball_pos hP hν z (by positivity)
  have h1 := hland k hk1 Λ A B hsep hsamp z r hr
  have h2 := hdec k ((le_max_left _ _).trans hk) z r hr
  have h3 := hshell k hk1 Λ hsep z r hr1
  have h4 := hint k ((le_max_right _ _).trans hk) z r hr1 hrd
  have h5 := hlow k hk1 z r hr.le hrd
  have hsplit : ((Λ : Set X) ∩ ball z ((r + δ) / √k)).ncard ≤ ((Λ : Set X) ∩ Ω).ncard +
      ((Λ : Set X) ∩ (ball z ((r + δ) / √k) \ ball z ((r - δ) / √k))).ncard := by
    refine (ncard_le_ncard ?_ ((Λ.finite_toSet.inter_of_left _).union
      (Λ.finite_toSet.inter_of_left _))).trans (ncard_union_le _ _)
    rintro x ⟨hx, hxb⟩
    by_cases h : x ∈ Ω
    · exact Or.inl ⟨hx, h⟩
    refine Or.inr ⟨hx, hxb, fun h' ↦ h (ball_subset_ball ?_ h')⟩
    gcongr; linarith
  rw [← Nat.cast_le (α := ℝ), Nat.cast_add] at hsplit
  set N : ℝ := (((Λ : Set X) ∩ Ω).ncard : ℝ)
  set p := r ^ (2 * n - 1) with hp
  have key : c * (k : ℝ) ^ n * ν.real Ω - T * max 1 B * p ≤ N := by
    have h6 := (abs_le.1 h4).1
    have h7 : K₀ * max 1 B * ∫ x in Ω, ∫ y in Ωᶜ, ‖kernel V (S.H k) x y‖ ^ 2 ∂V ∂V ≤
        K₀ * max 1 B * (C₁ * p) := by gcongr
    have h8 : C₂ * p + E * p ≤ max 1 B * (C₂ * p + E * p) :=
      le_mul_of_one_le_left (by positivity) hB
    linarith
  have hrp : r ^ (2 * n) = r * p := by rw [hp, ← pow_succ']; congr 1; omega
  rw [le_div_iff₀ (mul_pos hk0 hν0)]
  refine le_trans ?_ key
  have h10 : T * max 1 B * p ≤ K * max 1 B / r * ((k : ℝ) ^ n * ν.real Ω) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    have h11 : T * c / a ≤ K := le_max_right _ _
    rw [div_le_iff₀ ha] at h11
    have h12 : T * (r * p) ≤ K * ((k : ℝ) ^ n * ν.real Ω) := by
      refine le_of_mul_le_mul_left ?_ (mul_pos ha hc)
      calc a * c * (T * (r * p)) = T * c * (a * r ^ (2 * n)) := by rw [hrp]; ring
        _ ≤ K * a * (c * (k : ℝ) ^ n * ν.real Ω) := by
          gcongr
        _ = a * c * (K * ((k : ℝ) ^ n * ν.real Ω)) := by ring
    calc T * max 1 B * p * r = max 1 B * (T * (r * p)) := by ring
      _ ≤ max 1 B * (K * ((k : ℝ) ^ n * ν.real Ω)) := by gcongr
      _ = K * max 1 B * ((k : ℝ) ^ n * ν.real Ω) := by ring
  linear_combination h10

/-- **Lemma 13**, inequality (39). -/
theorem density_interpolation (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) (hS : S.IsRegular V n)
    (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ (Λ : Finset X) (C : ℝ),
      IsSeparatedAt δ k Λ → IsInterpolationFor V (S.H k) ((k : ℝ) ^ n) Λ C → ∀ z : X, ∀ r : ℝ,
        1 ≤ r → r / √k ≤ diam (univ : Set X) →
          ((Λ : Set X) ∩ ball z (r / √k)).ncard / ((k : ℝ) ^ n * ν.real (ball z (r / √k))) ≤
            criticalDensity n + K * max 1 C / r := by
  obtain ⟨K₀, hK₀, hland⟩ := landau_interpolation hS hδ hδ1
  obtain ⟨C₁, hC₁, k₁, hk₁, hdec⟩ := integral_kernel_sq_compl_le hn hV hP
  obtain ⟨C₂, hC₂, hshell⟩ := encard_shell_le hn hV hδ hδ1
  obtain ⟨E, hE, k₂, -, hint⟩ := exists_abs_integral_kernel_sub_le hn hV hP hν
  obtain ⟨a, ha, hlow⟩ := exists_le_crit_mul_ball hV hP hν
  have hc := crit_pos n
  set c := criticalDensity n
  set T := K₀ * C₁ + C₂ + E
  have hT0 : 0 < T := by positivity
  refine ⟨T * c / a, by positivity, max k₁ k₂, le_max_of_le_left hk₁,
    fun k hk Λ C hsep hinterp z r hr1 hrd ↦ ?_⟩
  set K := T * c / a with hK
  have hr : 0 < r := by linarith
  have hk1 : 1 ≤ k := hk₁.trans ((le_max_left _ _).trans hk)
  have hk0 : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast hk1) n
  have hC : (1 : ℝ) ≤ max 1 C := le_max_left _ _
  set Ω := ball z (r / √k)
  have hν0 : 0 < ν.real Ω := real_ball_pos hP hν z (by positivity)
  have h1 := hland k hk1 Λ C hsep hinterp z r hr
  have h2 := hdec k ((le_max_left _ _).trans hk) z r hr
  have h3 := hshell k hk1 Λ hsep z r hr1
  have h4 := hint k ((le_max_right _ _).trans hk) z r hr1 hrd
  have h5 := hlow k hk1 z r hr.le hrd
  have hsplit : ((Λ : Set X) ∩ Ω).ncard ≤ ((Λ : Set X) ∩ ball z ((r - δ) / √k)).ncard +
      ((Λ : Set X) ∩ (ball z ((r + δ) / √k) \ ball z ((r - δ) / √k))).ncard := by
    refine (ncard_le_ncard ?_ ((Λ.finite_toSet.inter_of_left _).union
      (Λ.finite_toSet.inter_of_left _))).trans (ncard_union_le _ _)
    rintro x ⟨hx, hxb⟩
    by_cases h : x ∈ ball z ((r - δ) / √k)
    · exact Or.inl ⟨hx, h⟩
    refine Or.inr ⟨hx, ball_subset_ball ?_ hxb, h⟩
    gcongr; linarith
  rw [← Nat.cast_le (α := ℝ), Nat.cast_add] at hsplit
  set N : ℝ := (((Λ : Set X) ∩ Ω).ncard : ℝ)
  set p := r ^ (2 * n - 1) with hp
  have key : N ≤ c * (k : ℝ) ^ n * ν.real Ω + T * max 1 C * p := by
    have h6 := (abs_le.1 h4).2
    have h7 : K₀ * max 1 C * ∫ x in Ω, ∫ y in Ωᶜ, ‖kernel V (S.H k) x y‖ ^ 2 ∂V ∂V ≤
        K₀ * max 1 C * (C₁ * p) := by gcongr
    have h8 : C₂ * p + E * p ≤ max 1 C * (C₂ * p + E * p) :=
      le_mul_of_one_le_left (by positivity) hC
    linarith
  have hrp : r ^ (2 * n) = r * p := by rw [hp, ← pow_succ']; congr 1; omega
  rw [div_le_iff₀ (mul_pos hk0 hν0)]
  refine key.trans ?_
  have h10 : T * max 1 C * p ≤ K * max 1 C / r * ((k : ℝ) ^ n * ν.real Ω) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    have h11 : K * a = T * c := by rw [hK]; field_simp
    have h12 : T * (r * p) ≤ K * ((k : ℝ) ^ n * ν.real Ω) := by
      refine le_of_mul_le_mul_left ?_ (mul_pos ha hc)
      calc a * c * (T * (r * p)) = T * c * (a * r ^ (2 * n)) := by rw [hrp]; ring
        _ ≤ K * a * (c * (k : ℝ) ^ n * ν.real Ω) := by
          rw [h11]; gcongr
        _ = a * c * (K * ((k : ℝ) ^ n * ν.real Ω)) := by ring
    calc T * max 1 C * p * r = max 1 C * (T * (r * p)) := by ring
      _ ≤ max 1 C * (K * ((k : ℝ) ^ n * ν.real Ω)) := by gcongr
      _ = K * max 1 C * ((k : ℝ) ^ n * ν.real Ω) := by ring
  linear_combination h10

/-- **Theorem 3 (i)** for section systems. -/
theorem le_lowerCount (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) (hS : S.IsRegular V n)
    (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) (h : S.IsSamplingArray V n Λ) :
    ∃ M R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
      ENNReal.ofReal (criticalDensity n - M / R) ≤ lowerCount n ν Λ R := by
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  obtain ⟨k₀, A, B, -, -, hsamp⟩ := h
  have hδ' : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨K, hK, k₁, hk₁, hd⟩ := density_sampling hn hV hS hP hν hδ' (min_le_right _ _)
  set D := diam (univ : Set X)
  have hD0 : 0 ≤ D := diam_nonneg
  set N := max k₀ k₁
  have hR0 : 0 < D * √N + 1 := by positivity
  refine ⟨K * max 1 B, D * √N + 1, hR0, fun R hR ↦ ?_⟩
  refine le_iInf fun x ↦ le_iInf fun k ↦ le_iInf fun r ↦ le_iInf fun hk ↦
    le_iInf fun hRr ↦ le_iInf fun hrD ↦ ?_
  have hR1 : 0 < R := hR0.trans_le hR
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hr : 0 < r := lt_of_lt_of_le (div_pos hR1 hsk) hRr
  have hRr' : R ≤ r * √k := (div_le_iff₀ hsk).1 hRr
  have hNk : N ≤ k := le_of_mul_sqrt_lt hD0 (by linarith) hRr' hrD
  have hsep' : IsSeparatedAt (min δ 1) k (Λ k) := fun a ha b hb hab ↦
    le_trans (by gcongr; exact min_le_left _ _) (hsep k hk a ha b hb hab)
  have hrr : r * √k / √k = r := mul_div_cancel_right₀ _ hsk.ne'
  have h3 := hd k ((le_max_right _ _).trans hNk) (Λ k) A B hsep'
    (hsamp k ((le_max_left _ _).trans hNk)) x (r * √k) (mul_pos hr hsk) (by rwa [hrr])
  rw [hrr] at h3
  rw [densityRatio_eq hP hν Λ hk x hr]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ h3)
  gcongr

/-- **Theorem 3 (ii)** for section systems. -/
theorem upperCount_le (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) (hS : S.IsRegular V n)
    (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) (h : S.IsInterpolationArray V n Λ) :
    ∃ M R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
      upperCount n ν Λ R ≤ ENNReal.ofReal (criticalDensity n + M / R) := by
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  obtain ⟨k₀, C, -, hinterp⟩ := h
  have hδ' : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨K, hK, k₁, hk₁, hd⟩ := density_interpolation hn hV hS hP hν hδ' (min_le_right _ _)
  set D := diam (univ : Set X)
  have hD0 : 0 ≤ D := diam_nonneg
  set N := max k₀ k₁
  have hR0 : 0 < D * √N + 1 := by positivity
  refine ⟨K * max 1 C, D * √N + 1, hR0, fun R hR ↦ ?_⟩
  refine iSup_le fun x ↦ iSup_le fun k ↦ iSup_le fun r ↦ iSup_le fun hk ↦
    iSup_le fun hRr ↦ iSup_le fun hrD ↦ ?_
  have hR1 : 1 ≤ R := le_trans (le_add_of_nonneg_left (by positivity)) hR
  have hR2 : 0 < R := by linarith
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hr : 0 < r := lt_of_lt_of_le (div_pos hR2 hsk) hRr
  have hRr' : R ≤ r * √k := (div_le_iff₀ hsk).1 hRr
  have hNk : N ≤ k := le_of_mul_sqrt_lt hD0 (by linarith) hRr' hrD
  have hsep' : IsSeparatedAt (min δ 1) k (Λ k) := fun a ha b hb hab ↦
    le_trans (by gcongr; exact min_le_left _ _) (hsep k hk a ha b hb hab)
  have hrr : r * √k / √k = r := mul_div_cancel_right₀ _ hsk.ne'
  have h3 := hd k ((le_max_right _ _).trans hNk) (Λ k) C hsep'
    (hinterp k ((le_max_left _ _).trans hNk)) x (r * √k) (hR1.trans hRr') (by rwa [hrr])
  rw [hrr] at h3
  rw [densityRatio_eq hP hν Λ hk x hr]
  refine ENNReal.ofReal_le_ofReal (h3.trans ?_)
  gcongr

omit [CompactSpace X] [BorelSpace X] in
/-- The first step of Corollary 1. -/
theorem le_lowerDensity_of_le_lowerCount {n : ℕ} {ν : Measure X} {Λ : ℕ → Finset X} {M R₀ : ℝ}
    (h : ∀ R ≥ R₀, ENNReal.ofReal (criticalDensity n - M / R) ≤ lowerCount n ν Λ R) :
    ENNReal.ofReal (criticalDensity n) ≤ lowerDensity n ν Λ := by
  have ht : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (criticalDensity n - M / R)) atTop
      (𝓝 (ENNReal.ofReal (criticalDensity n))) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (a := M) tendsto_id)
  rw [← ht.liminf_eq, lowerDensity]
  exact liminf_le_liminf (eventually_atTop.2 ⟨R₀, h⟩)

omit [CompactSpace X] [BorelSpace X] in
/-- The second step of Corollary 1. -/
theorem upperDensity_le_of_upperCount_le {n : ℕ} {ν : Measure X} {Λ : ℕ → Finset X} {M R₀ : ℝ}
    (h : ∀ R ≥ R₀, upperCount n ν Λ R ≤ ENNReal.ofReal (criticalDensity n + M / R)) :
    upperDensity n ν Λ ≤ ENNReal.ofReal (criticalDensity n) := by
  have ht : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (criticalDensity n + M / R)) atTop
      (𝓝 (ENNReal.ofReal (criticalDensity n))) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (a := M) tendsto_id)
  rw [← ht.limsup_eq, upperDensity]
  exact limsup_le_limsup (eventually_atTop.2 ⟨R₀, h⟩)

end FM
