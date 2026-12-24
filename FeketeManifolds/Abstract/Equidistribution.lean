/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Decay
public import FeketeManifolds.Abstract.Fekete
import FeketeManifolds.Abstract.Density

/-!
# Equidistribution of Fekete points (Sections 7.1 and 7.2)

Lemma 15, Theorem 1, Lemma 5 and Corollary 3 for section systems.

## Implementation notes

* (40): in the proof of the paper the balls `B(a, δ / √k)` around the Fekete points are not
  disjoint if `δ` is the separation constant; the radius `δ / 2` is used. The sub-mean value
  property is applied to the section `y ↦ Π(y, x)` at `y = a`.
* (40) is proved for `r ≥ 1`, as is needed for the bound `r^(2n-1)` of the number of points in the
  shell (NOTEBOOK: the same restriction as in (39)).
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure]
  {H : Submodule ℂ (X → ℂ)} {S : SectionSystem X} {n : ℕ} {β : X → ℝ} {ν : Measure X}

/-- **Lemma 15.** With `Φ_a = Π(·, a)`, which satisfies (iii) by definition, `(i)` the integral of
`⟨ℓ_a, Φ_a⟩` is `1` and `(ii)` the sum of `⟨ℓ_a(x), Φ_a(x)⟩` is `Π(x, x)`. -/
theorem lagrange_dual (hH : IsSectionSpace H) {F : Finset X} {l : X → X → ℂ}
    (hl : ∀ a ∈ F, l a ∈ H) (h1 : ∀ a ∈ F, l a a = 1)
    (hexp : ∀ s ∈ H, ∀ x, s x = ∑ a ∈ F, s a * l a x) :
    (∀ a ∈ F, ip V (l a) (fun x ↦ kernel V H x a) = 1) ∧
      ∀ x, ∑ a ∈ F, l a x * conj (kernel V H x a) = kernel V H x x := by
  refine ⟨fun a ha ↦ ?_, fun x ↦ ?_⟩
  · simp only [ip, conj_kernel]
    rw [reproducing hH (hl a ha) a, h1 a ha]
  · rw [hexp _ (kernel_mem x) x]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [conj_kernel, mul_comm]

/-- The points of a separated set whose balls lie in `U`: the sum of `∫_W ‖Π(a, ·)‖` is at most
`≲ kⁿ ∫_W ∫_U ‖Π‖`, by the sub-mean value property. -/
private theorem sum_setIntegral_norm_kernel_le {C : ℝ} (hC : 0 ≤ C) {k : ℕ} {δ : ℝ}
    (hsub : ∀ s ∈ S.H k, ∀ z : X, ‖s z‖ ≤ C * (√k / δ) ^ (2 * n) *
      ∫ y in ball z (δ / √k), ‖s y‖ ∂V)
    (G : Finset X) (hG : (G : Set X).PairwiseDisjoint fun a ↦ ball a (δ / √k))
    {U : Set X} (hU : ∀ a ∈ G, ball a (δ / √k) ⊆ U) (W : Set X) (hδ : 0 ≤ δ) :
    ∑ a ∈ G, ∫ x in W, ‖kernel V (S.H k) a x‖ ∂V ≤
      C * (√k / δ) ^ (2 * n) * ∫ x in W, ∫ y in U, ‖kernel V (S.H k) y x‖ ∂V ∂V := by
  have hcont : Continuous fun p : X × X ↦ ‖kernel V (S.H k) p.1 p.2‖ :=
    continuous_norm_kernel (S.isSectionSpace k)
  have hint : ∀ (A : Set X) (x : X), IntegrableOn (fun y ↦ ‖kernel V (S.H k) y x‖) A V :=
    fun A x ↦ ((hcont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have hint' : ∀ a : X, IntegrableOn (fun x ↦ ‖kernel V (S.H k) a x‖) W V :=
    fun a ↦ ((hcont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have hint2 : ∀ A : Set X,
      Integrable (fun x ↦ ∫ y in A, ‖kernel V (S.H k) y x‖ ∂V) (V.restrict W) := fun A ↦
    ((hcont.comp continuous_swap).integrable_of_hasCompactSupport (μ := (V.restrict W).prod
      (V.restrict A)) (HasCompactSupport.of_compactSpace _)).integral_prod_left
  rw [← integral_finsetSum _ fun a _ ↦ hint' a, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun a _ ↦ hint' a)
    ((hint2 U).const_mul _) fun x ↦ ?_
  have h1 : ∀ a ∈ G, ‖kernel V (S.H k) a x‖ ≤
      C * (√k / δ) ^ (2 * n) * ∫ y in ball a (δ / √k), ‖kernel V (S.H k) y x‖ ∂V :=
    fun a _ ↦ hsub _ (kernel_mem x) a
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_biUnion_finset G (fun _ _ ↦ measurableSet_ball) hG fun a _ ↦ hint _ x]
  exact setIntegral_mono_set (hint U x) (ae_of_all _ fun _ ↦ norm_nonneg _)
    (ae_of_all _ (iUnion₂_subset hU))

/-- The identity `#(F ∩ Ω) - ∫_Ω Π(x, x) = A₁ - A₂` of the proof of (40), with the trivial bounds
of `A₁` and `A₂`. -/
private theorem abs_card_sub_integral_le (hH : IsSectionSpace H) {F : Finset X}
    (hF : IsFeketeSet H F) {Ω : Set X} (hΩ : MeasurableSet Ω) [DecidablePred (· ∈ Ω)] :
    |(((F : Set X) ∩ Ω).ncard : ℝ) - ∫ x in Ω, ‖kernel V H x x‖ ∂V| ≤
      ∑ a ∈ F, if a ∈ Ω then ∫ x in Ωᶜ, ‖kernel V H a x‖ ∂V
        else ∫ x in Ω, ‖kernel V H a x‖ ∂V := by
  obtain ⟨l, hl, h1, -, hbd, hexp⟩ := hF.exists_lagrange
  obtain ⟨hdual, hsum⟩ := lagrange_dual (V := V) hH hl h1 hexp
  have hcont : ∀ a ∈ F, Continuous fun x ↦ l a x * kernel V H a x := fun a ha ↦ by
    simpa only [conj_kernel] using hH.continuous_mul_conj _ (hl a ha) _ (kernel_mem (V := V) a)
  have hint : ∀ a ∈ F, Integrable (fun x ↦ l a x * kernel V H a x) V := fun a ha ↦
    (hcont a ha).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hone : ∀ a ∈ F, ∫ x, l a x * kernel V H a x ∂V = 1 := fun a ha ↦ by
    simpa only [ip, conj_kernel] using hdual a ha
  have hdiag : ((∫ x in Ω, ‖kernel V H x x‖ ∂V : ℝ) : ℂ) =
      ∑ a ∈ F, ∫ x in Ω, l a x * kernel V H a x ∂V := by
    rw [← integral_finsetSum _ fun a ha ↦ (hint a ha).integrableOn, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    beta_reduce
    rw [← kernel_self, ← hsum x]
    simp only [conj_kernel]
  have hcard : ((((F : Set X) ∩ Ω).ncard : ℝ) : ℂ) =
      ∑ a ∈ F, if a ∈ Ω then ∫ x, l a x * kernel V H a x ∂V else 0 := by
    have h2 : (F : Set X) ∩ Ω = (F.filter (· ∈ Ω) : Set X) := by ext; simp
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [hone a ha], Finset.sum_boole, h2,
      ncard_coe_finset, Complex.ofReal_natCast]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hcard, hdiag,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
  have hle : ∀ A : Set X, ‖∫ x in A, l a x * kernel V H a x ∂V‖ ≤
      ∫ x in A, ‖kernel V H a x‖ ∂V := fun A ↦ by
    refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (((continuous_norm_kernel (V := V) hH).comp (continuous_const.prodMk
        continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hbd a ha x)
  split_ifs
  · rw [← integral_add_compl hΩ (hint a ha), add_sub_cancel_left]
    exact hle _
  · rw [zero_sub, norm_neg]
    exact hle _

/-- Splitting of the sum of the bounds of `A₁` and `A₂` into the points far inside `Ω`, those far
outside `Ω`, and those of the shell. -/
private theorem sum_ite_le_of_subset {Y : Type*} (F : Finset Y) (g : Y → Set Y → ℝ)
    (huniv : ∀ a A, g a A ≤ g a univ) {Ω I O : Set Y} (hI : I ⊆ Ω)
    (hO : Ω ⊆ O) [DecidablePred (· ∈ Ω)] [DecidablePred (· ∈ I)] [DecidablePred (· ∈ O)]
    [DecidablePred (· ∈ O \ I)] :
    (∑ a ∈ F, if a ∈ Ω then g a Ωᶜ else g a Ω) ≤
      ∑ a ∈ F.filter (· ∈ I), g a Ωᶜ + ∑ a ∈ F.filter (· ∉ O), g a Ω +
        ∑ a ∈ F.filter (· ∈ O \ I), g a univ := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : a ∈ Ω
  · have haO : ¬a ∉ O := not_not_intro (hO ha)
    by_cases hin : a ∈ I
    · have hsh : a ∉ O \ I := fun h ↦ h.2 hin
      simp only [ha, hin, haO, hsh, ite_true, ite_false, add_zero, le_refl]
    · have hsh : a ∈ O \ I := ⟨hO ha, hin⟩
      simp only [ha, hin, haO, hsh, ite_true, ite_false, zero_add]
      exact huniv _ _
  · have hin : a ∉ I := fun h ↦ ha (hI h)
    by_cases hout : a ∈ O
    · have hsh : a ∈ O \ I := ⟨hout, hin⟩
      simp only [ha, hin, hout, hsh, not_true, ite_true, ite_false, zero_add]
      exact huniv _ _
    · have hsh : a ∉ O \ I := fun h ↦ hout h.1
      simp only [ha, hin, hout, hsh, not_false_eq_true, ite_true, ite_false, zero_add, add_zero,
        le_refl]

/-- Formula (40). -/
theorem abs_card_fekete_sub_le (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) (hS : S.IsRegular V n)
    (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ F, IsFeketeSet (S.H k) F → ∀ z : X, ∀ r : ℝ,
      1 ≤ r → r / √k ≤ diam (univ : Set X) →
        |(((F : Set X) ∩ ball z (r / √k)).ncard : ℝ) -
          criticalDensity n * (k : ℝ) ^ n * ν.real (ball z (r / √k))| ≤ C * r ^ (2 * n - 1) := by
  classical
  obtain ⟨δ, hδ, hδ1, hsep⟩ := hS.exists_isSeparatedAt
  obtain ⟨Cs, hCs, hsub⟩ := hS.submean 1 le_rfl
  obtain ⟨C₁, hC₁, k₁, hk₁, h14i⟩ := integral_kernel_le hV hP
  obtain ⟨C₂, hC₂, hshell⟩ := encard_shell_le hn hV hδ hδ1
  obtain ⟨C₃, hC₃, k₃, -, h14ii⟩ := integral_kernel_compl_le hn hV hP
  obtain ⟨E, hE, k₄, -, hdiag⟩ := DensityAux.exists_abs_integral_kernel_sub_le hn hV hP hν
  set C' := Cs / (δ / 2) ^ (2 * n) with hC'
  have hC'0 : 0 < C' := by positivity
  refine ⟨2 * C' * C₃ + C₁ * C₂ + E, by positivity, max k₁ (max k₃ k₄),
    le_max_of_le_left hk₁, fun k hk F hF z r hr hrd ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₁.trans ((le_max_left _ _).trans hk)
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk1)
  have hH := S.isSectionSpace k
  have hsepF := hsep k hk1 F hF
  set Ω := ball z (r / √k)
  have hcont : Continuous fun p : X × X ↦ ‖kernel V (S.H k) p.1 p.2‖ :=
    continuous_norm_kernel hH
  have hsymm : ∀ x y, ‖kernel V (S.H k) x y‖ = ‖kernel V (S.H k) y x‖ := fun x y ↦ by
    rw [← conj_kernel, RCLike.norm_conj]
  have hsub' : ∀ s ∈ S.H k, ∀ w : X, ‖s w‖ ≤ Cs * (√k / (δ / 2)) ^ (2 * n) *
      ∫ y in ball w (δ / 2 / √k), ‖s y‖ ∂V := fun s hs w ↦ by
    have h := hsub k hk1 s hs w (δ / 2) (by positivity) (by linarith)
    simpa only [Real.rpow_one] using h
  have hpow : Cs * (√k / (δ / 2)) ^ (2 * n) = C' * (k : ℝ) ^ n := by
    rw [hC', div_pow, pow_mul √(k : ℝ), Real.sq_sqrt (Nat.cast_nonneg k)]; ring
  have hdisj : ∀ G : Finset X, G ⊆ F →
      (G : Set X).PairwiseDisjoint fun a ↦ ball a (δ / 2 / √k) := fun G hG a ha b hb hab ↦ by
    refine ball_disjoint_ball ?_
    have := hsepF a (hG ha) b (hG hb) hab
    calc δ / 2 / √k + δ / 2 / √k = δ / √k := by ring
      _ ≤ dist a b := this
  set Gin := F.filter fun a ↦ a ∈ ball z ((r - δ) / √k)
  set Gout := F.filter fun a ↦ a ∉ ball z ((r + δ) / √k)
  set Gsh := F.filter fun a ↦ a ∈ ball z ((r + δ) / √k) \ ball z ((r - δ) / √k) with hGsh
  have hGinΩ : ∀ a ∈ Gin, ball a (δ / 2 / √k) ⊆ Ω := fun a ha ↦ by
    refine ball_subset_ball' ?_
    have h1 := mem_ball.1 (Finset.mem_filter.1 ha).2
    have h2 : δ / 2 / √k + (r - δ) / √k ≤ r / √k := by
      rw [← add_div]; gcongr; linarith
    linarith
  have hGoutΩ : ∀ a ∈ Gout, ball a (δ / 2 / √k) ⊆ Ωᶜ := fun a ha y hy hyΩ ↦ by
    refine (Finset.mem_filter.1 ha).2 (mem_ball.2 ?_)
    have h1 := dist_triangle a y z
    rw [dist_comm a y] at h1
    have h2 : δ / 2 / √k + r / √k ≤ (r + δ) / √k := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hsk.le
    linarith [mem_ball.1 hy, mem_ball.1 hyΩ]
  have hIn : ∑ a ∈ Gin, ∫ x in Ωᶜ, ‖kernel V (S.H k) a x‖ ∂V ≤ C' * (C₃ * r ^ (2 * n - 1)) := by
    refine (sum_setIntegral_norm_kernel_le hCs.le hsub' Gin (hdisj _ (Finset.filter_subset _ _))
      hGinΩ Ωᶜ (by positivity)).trans ?_
    rw [hpow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC'0.le
    have hswap : ∫ x in Ωᶜ, ∫ y in Ω, ‖kernel V (S.H k) y x‖ ∂V ∂V =
        ∫ y in Ω, ∫ x in Ωᶜ, ‖kernel V (S.H k) y x‖ ∂V ∂V :=
      integral_integral_swap ((hcont.comp continuous_swap).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    rw [hswap]
    exact h14ii k ((le_max_left _ _).trans ((le_max_right _ _).trans hk)) z r (by linarith)
  have hOut : ∑ a ∈ Gout, ∫ x in Ω, ‖kernel V (S.H k) a x‖ ∂V ≤ C' * (C₃ * r ^ (2 * n - 1)) := by
    refine (sum_setIntegral_norm_kernel_le hCs.le hsub' Gout (hdisj _ (Finset.filter_subset _ _))
      hGoutΩ Ω (by positivity)).trans ?_
    rw [hpow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC'0.le
    simp only [fun x y ↦ hsymm y x]
    exact h14ii k ((le_max_left _ _).trans ((le_max_right _ _).trans hk)) z r (by linarith)
  have hSh : ∑ a ∈ Gsh, ∫ x, ‖kernel V (S.H k) a x‖ ∂V ≤ C₁ * (C₂ * r ^ (2 * n - 1)) := by
    refine (Finset.sum_le_card_nsmul _ _ C₁ fun a _ ↦
      h14i k ((le_max_left _ _).trans hk) a).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    gcongr
    have h := hshell k hk1 F hsepF z r hr
    have h2 : (F : Set X) ∩ (ball z ((r + δ) / √k) \ ball z ((r - δ) / √k)) = (Gsh : Set X) := by
      rw [hGsh, Finset.coe_filter]; rfl
    rwa [h2, ncard_coe_finset] at h
  have hint : ∀ a : X, Integrable (fun x ↦ ‖kernel V (S.H k) a x‖) V := fun a ↦
    (hcont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum := sum_ite_le_of_subset F (fun a A ↦ ∫ x in A, ‖kernel V (S.H k) a x‖ ∂V)
    (fun a A ↦ (setIntegral_le_integral (hint a) (ae_of_all _ fun _ ↦ norm_nonneg _)).trans_eq
      setIntegral_univ.symm)
    (Ω := Ω) (I := ball z ((r - δ) / √k)) (O := ball z ((r + δ) / √k))
    (ball_subset_ball (by gcongr; linarith)) (ball_subset_ball (by gcongr; linarith))
  simp only [setIntegral_univ] at hsum
  have h1 := (abs_card_sub_integral_le (V := V) hH hF (Ω := Ω) measurableSet_ball).trans hsum
  have h2 := hdiag k ((le_max_right _ _).trans ((le_max_right _ _).trans hk)) z r hr hrd
  refine (abs_sub_le _ (∫ x in Ω, ‖kernel V (S.H k) x x‖ ∂V) _).trans ?_
  linear_combination h1 + h2 + hIn + hOut + hSh

/-- Formula (41), with the error `O(k^{-1/2})`. -/
theorem abs_finrank_sub_le (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀,
      |(finrank ℂ (S.H k) : ℝ) - criticalDensity n * (k : ℝ) ^ n * ν.real univ| ≤
        C * (k : ℝ) ^ n / √k := by
  obtain ⟨C, hC, k₀, hk₀, has⟩ := hP.asymptotics
  refine ⟨C * V.real univ + 1, by positivity, k₀, hk₀, fun k hk ↦ ?_⟩
  have hcont : Continuous fun x ↦ ‖kernel V (S.H k) x x‖ :=
    (continuous_norm_kernel (S.isSectionSpace k)).comp (continuous_id.prodMk continuous_id)
  have hi1 : Integrable (fun x ↦ ‖kernel V (S.H k) x x‖) V :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun x ↦ β x * (k : ℝ) ^ n) V := (DensityAux.integrable_beta hP).mul_const _
  have heq : criticalDensity n * (k : ℝ) ^ n * ν.real univ = ∫ x, β x * (k : ℝ) ^ n ∂V := by
    rw [integral_mul_const, ← setIntegral_univ,
      ← DensityAux.crit_mul_real hP hν MeasurableSet.univ]
    ring
  rw [heq, ← integral_norm_kernel_self (V := V) (S.isSectionSpace k), ← integral_sub hi1 hi2,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C * (k : ℝ) ^ n / √k)
    (ae_of_all _ fun x ↦ has k hk x)).trans ?_
  calc C * (k : ℝ) ^ n / √k * V.real univ = C * V.real univ * (k : ℝ) ^ n / √k := by ring
    _ ≤ (C * V.real univ + 1) * (k : ℝ) ^ n / √k := by gcongr; linarith

/-- If `a = A (1 + O(α))` and `N = M (1 + O(β))` with `β ≤ 1 / 2`, then
`a / N = (A / M) (1 + O(α + β))`. -/
private theorem abs_div_sub_div_le {a A N M α β : ℝ} (hA : 0 ≤ A) (hM : 0 < M)
    (ha : |a - A| ≤ α * A) (hN : |N - M| ≤ β * M) (hβ : β ≤ 1 / 2) :
    |a / N - A / M| ≤ 2 * (α + β) * (A / M) := by
  have h1 := (abs_le.1 hN).1
  have hN2 : M / 2 ≤ N := by nlinarith
  have hN0 : 0 < N := by linarith
  have hα : 0 ≤ α * A := (abs_nonneg _).trans ha
  have hβ0 : 0 ≤ β * M := (abs_nonneg _).trans hN
  rw [div_sub_div _ _ hN0.ne' hM.ne', abs_div, abs_of_pos (mul_pos hN0 hM),
    div_le_iff₀ (mul_pos hN0 hM)]
  have h2 : |a * M - N * A| ≤ (α * A) * M + A * (β * M) := by
    rw [show a * M - N * A = (a - A) * M - A * (N - M) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hM, abs_of_nonneg hA]
    gcongr
  refine h2.trans ?_
  have h3 : 2 * (α + β) * (A / M) * (N * M) = (α * A + β * A) * (2 * N) := by
    field_simp
  rw [h3]
  have h4 : 0 ≤ α * A + β * A :=
    add_nonneg hα (mul_nonneg (nonneg_of_mul_nonneg_left hβ0 hM) hA)
  calc (α * A) * M + A * (β * M) = (α * A + β * A) * M := by ring
    _ ≤ (α * A + β * A) * (2 * N) := by gcongr; linarith

/-- **Theorem 1** for section systems. The condition `1 / √k ≤ r` is implicit in the paper: it
holds for `k` large if `r` is fixed. -/
theorem fekete_equidistribution (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n))
    (hS : S.IsRegular V n) (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ F, IsFeketeSet (S.H k) F → ∀ x : X, ∀ r : ℝ,
      1 / √k ≤ r → |(((F : Set X) ∩ ball x r).ncard : ℝ) / F.card -
        ν.real (ball x r) / ν.real univ| ≤ C / (r * √k) * (ν.real (ball x r) / ν.real univ) := by
  have : IsFiniteMeasure ν := ⟨(DensityAux.measure_ne_top hP hν univ).lt_top⟩
  obtain ⟨C₅, hC₅, k₅, hk₅, h40⟩ := abs_card_fekete_sub_le hn hV hS hP hν
  obtain ⟨C₄, hC₄, k₄, -, h41⟩ := abs_finrank_sub_le hP hν
  obtain ⟨a₀, ha₀, hlow⟩ := DensityAux.exists_le_crit_mul_ball hV hP hν
  have hc := DensityAux.crit_pos n
  set c := criticalDensity n
  set D := diam (univ : Set X)
  cases isEmpty_or_nonempty X
  · exact ⟨1, one_pos, 1, le_rfl, fun _ _ _ _ x ↦ isEmptyElim x⟩
  have hνX : 0 < ν.real univ :=
    (DensityAux.real_ball_pos hP hν (Classical.arbitrary X) one_pos).trans_le
      (measureReal_mono (subset_univ _))
  set α := C₅ / a₀ with hα
  set β' := C₄ / (c * ν.real univ) with hβ'
  refine ⟨2 * (α + β' * D) + 1, by positivity, max k₅ (max k₄ (⌈(2 * β') ^ 2⌉₊)),
    le_max_of_le_left hk₅, fun k hk F hF x r hr ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₅.trans ((le_max_left _ _).trans hk)
  have hk0 : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast hk1) n
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk1)
  have hr0 : 0 < r := lt_of_lt_of_le (div_pos one_pos hsk) hr
  have hR1 : 1 ≤ r * √k := (div_le_iff₀ hsk).1 hr
  have hR0 : 0 < r * √k := mul_pos hr0 hsk
  have h2β : 2 * β' ≤ √k := by
    refine Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans ?_)
    exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hβk : β' / √k ≤ 1 / 2 := by rw [div_le_iff₀ hsk]; linarith
  set M := c * (k : ℝ) ^ n * ν.real univ with hM
  have hM0 : 0 < M := by positivity
  have hN : |(F.card : ℝ) - M| ≤ β' / √k * M := by
    rw [hF.card_eq]
    refine (h41 k ((le_max_left _ _).trans ((le_max_right _ _).trans hk))).trans_eq ?_
    rw [hβ', hM]; field_simp
  have hF0 : (0 : ℝ) < F.card := by
    have := (abs_le.1 hN).1
    nlinarith
  have hνB : 0 < ν.real (ball x r) := DensityAux.real_ball_pos hP hν x hr0
  rcases lt_or_ge D r with hrD | hrD
  · have hball : ball x r = univ := eq_univ_of_forall fun y ↦
      mem_ball.2 ((dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _)
        (mem_univ _)).trans_lt hrD)
    rw [hball, inter_univ, ncard_coe_finset, div_self hF0.ne', div_self hνX.ne', sub_self,
      abs_zero]
    positivity
  have hrr : r * √k / √k = r := mul_div_cancel_right₀ _ hsk.ne'
  have h1 := h40 k ((le_max_left _ _).trans hk) F hF x (r * √k) hR1 (by rwa [hrr])
  have h2 := hlow k hk1 x (r * √k) hR0.le (by rwa [hrr])
  rw [hrr] at h1 h2
  set A := c * (k : ℝ) ^ n * ν.real (ball x r) with hA
  have hA0 : 0 < A := by positivity
  have hrp : (r * √k) ^ (2 * n) = (r * √k) * (r * √k) ^ (2 * n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have ha : |(((F : Set X) ∩ ball x r).ncard : ℝ) - A| ≤ α / (r * √k) * A := by
    refine h1.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hR0, hα, div_mul_eq_mul_div, le_div_iff₀ ha₀]
    rw [hrp] at h2
    calc C₅ * (r * √k) ^ (2 * n - 1) * (r * √k) * a₀
        = C₅ * (a₀ * ((r * √k) * (r * √k) ^ (2 * n - 1))) := by ring
      _ ≤ C₅ * A := by gcongr
  have hquot : ν.real (ball x r) / ν.real univ = A / M := by
    rw [hA, hM, mul_div_mul_left _ _ (mul_pos hc hk0).ne']
  rw [hquot]
  refine (abs_div_sub_div_le hA0.le hM0 ha hN hβk).trans ?_
  gcongr
  have hβD : β' / √k ≤ β' * D / (r * √k) := by
    rw [div_le_div_iff₀ hsk hR0]
    calc β' * (r * √k) ≤ β' * (D * √k) := by gcongr
      _ = β' * D * √k := by ring
  calc 2 * (α / (r * √k) + β' / √k) ≤ 2 * (α / (r * √k) + β' * D / (r * √k)) := by gcongr
    _ = 2 * (α + β' * D) / (r * √k) := by ring
    _ ≤ (2 * (α + β' * D) + 1) / (r * √k) := by gcongr; linarith

/-- **Lemma 5** for section systems. -/
theorem exists_fekete_mem_ball (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) (hS : S.IsRegular V n)
    (hP : S.IsPositive V n β) :
    ∃ R : ℝ, 0 < R ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ F, IsFeketeSet (S.H k) F → ∀ x : X,
      ∃ a ∈ F, dist a x < R / √k := by
  set ν := V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n) with hν
  obtain ⟨C₅, hC₅, k₅, hk₅, h40⟩ := abs_card_fekete_sub_le hn hV hS hP hν
  obtain ⟨a₀, ha₀, hlow⟩ := DensityAux.exists_le_crit_mul_ball hV hP hν
  obtain ⟨c, C, hc, -, k₆, -, hdiag⟩ := hP.diag
  have hR1 : 1 ≤ C₅ / a₀ + 1 := le_add_of_nonneg_left (by positivity)
  set R := C₅ / a₀ + 1 with hR
  have hR0 : 0 < R := by linarith
  refine ⟨R, hR0, max k₅ k₆, le_max_of_le_left hk₅, fun k hk F hF x ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₅.trans ((le_max_left _ _).trans hk)
  have hk0 : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast hk1) n
  rcases le_or_gt (R / √k) (diam (univ : Set X)) with hrd | hrd
  · have h1 := (abs_le.1 (h40 k ((le_max_left _ _).trans hk) F hF x R hR1 hrd)).1
    have h2 := hlow k hk1 x R hR0.le hrd
    have hrp : R ^ (2 * n) = R * R ^ (2 * n - 1) := by rw [← pow_succ']; congr 1; omega
    have h3 : C₅ < a₀ * R := by
      rw [hR, mul_add, mul_div_cancel₀ _ ha₀.ne']; linarith
    have h4 : C₅ * R ^ (2 * n - 1) < a₀ * R ^ (2 * n) := by
      rw [hrp, ← mul_assoc]
      exact mul_lt_mul_of_pos_right h3 (pow_pos hR0 _)
    have h5 : 0 < (((F : Set X) ∩ ball x (R / √k)).ncard : ℝ) := by linarith
    obtain ⟨a, haF, hax⟩ := nonempty_of_ncard_ne_zero (Nat.cast_pos.1 h5).ne'
    exact ⟨a, haF, mem_ball.1 hax⟩
  · have hfin : finrank ℂ (S.H k) ≠ 0 := fun h0 ↦ by
      obtain ⟨b, hb⟩ := exists_isONB (V := V) (S.isSectionSpace k)
      have : IsEmpty (Fin (finrank ℂ (S.H k))) := by rw [h0]; infer_instance
      have h := (hdiag k ((le_max_right _ _).trans hk) x).1
      rw [kernel_eq_sum (S.isSectionSpace k) hb, Fintype.sum_empty, norm_zero] at h
      exact (mul_pos hc hk0).not_ge h
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [hF.card_eq]; exact Nat.pos_of_ne_zero hfin)
    exact ⟨a, ha, (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _)
      (mem_univ _)).trans_lt hrd⟩

omit [BorelSpace X] in
/-- A compact manifold of positive dimension has positive diameter. -/
private theorem diam_univ_pos [Nonempty X] (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) :
    0 < diam (univ : Set X) := by
  obtain ⟨C, hC, hball⟩ := hV.ball_le
  refine diam_nonneg.lt_of_ne fun h ↦ ?_
  have hpos : 0 < V.real univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (NeZero.ne (V univ)) (measure_ne_top V _)
  set ρ := min 1 (V.real univ / (2 * C))
  have hρ0 : 0 < ρ := lt_min one_pos (by positivity)
  obtain ⟨x⟩ := ‹Nonempty X›
  have huniv : ball x ρ = univ := eq_univ_of_forall fun y ↦ mem_ball.2 <|
    ((dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)).trans
      h.symm.le).trans_lt hρ0
  have h1 := hball x ρ hρ0.le
  rw [huniv] at h1
  have h2 : ρ ^ (2 * n) ≤ ρ := pow_le_of_le_one hρ0.le (min_le_left _ _) (by omega)
  have h3 : C * ρ ≤ V.real univ / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq ?_
    field_simp
  linarith [mul_le_mul_of_nonneg_left h2 hC.le]

/-- Uniformly in `x` and `r ≥ R / √k`, the ratios of `F_{⌊ρ k⌋}` are close to `ρⁿ` times the
critical density if `R` is large. -/
private theorem eventually_abs_fekete_ratio_sub_le (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n))
    (hS : S.IsRegular V n) (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) {ρ : ℝ} (hρ : 0 < ρ)
    {F : ℕ → Finset X} (hF : ∀ k, IsFeketeSet (S.H k) (F k)) (hD : 0 < diam (univ : Set X))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ (x : X) (k : ℕ) (r : ℝ), 1 ≤ k → R / √k ≤ r →
      r ≤ diam (univ : Set X) →
        |((F ⌊ρ * k⌋₊ : Set X) ∩ ball x r).ncard / ((k : ℝ) ^ n * ν.real (ball x r)) -
          ρ ^ n * criticalDensity n| ≤ η := by
  obtain ⟨C₅, hC₅, k₅, hk₅, h40⟩ := abs_card_fekete_sub_le hn hV hS hP hν
  obtain ⟨a₀, ha₀, hlow⟩ := DensityAux.exists_le_crit_mul_ball hV hP hν
  have hc := DensityAux.crit_pos n
  set c := criticalDensity n
  set D := diam (univ : Set X)
  set α := C₅ * c / a₀ with hα
  have hα0 : 0 < α := by positivity
  have h1 : Tendsto (fun k : ℕ ↦ ((⌊ρ * k⌋₊ : ℝ) / k) ^ n) atTop (𝓝 (ρ ^ n)) :=
    ((tendsto_nat_floor_mul_div_atTop hρ.le).comp tendsto_natCast_atTop_atTop).pow n
  have h2 : Tendsto (fun k : ℕ ↦ (⌊ρ * k⌋₊ : ℝ) / k) atTop (𝓝 ρ) :=
    (tendsto_nat_floor_mul_div_atTop hρ.le).comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun k : ℕ ↦ ⌊ρ * k⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hρ)
  have hev : ∀ᶠ k : ℕ in atTop, k₅ ≤ ⌊ρ * k⌋₊ ∧ ρ / 2 ≤ (⌊ρ * k⌋₊ : ℝ) / k ∧
      |((⌊ρ * k⌋₊ : ℝ) / k) ^ n - ρ ^ n| < min 1 (η / (2 * c)) := by
    refine (h3.eventually_ge_atTop k₅).and ((h2.eventually (eventually_ge_nhds
      (by linarith))).and ?_)
    exact (Metric.tendsto_nhds.1 h1 _ (lt_min one_pos (by positivity)))
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  set σ := √(ρ / 2) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 (by positivity)
  filter_upwards [eventually_ge_atTop (D * √K + 1), eventually_ge_atTop (1 / σ),
    eventually_ge_atTop (2 * (ρ ^ n + 1) * α / (η * σ))] with R hR1 hR2 hR3
  intro x k r hk hRr hrD
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR1
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : 0 < r := lt_of_lt_of_le (div_pos hR0 hsk) hRr
  have hRr' : R ≤ r * √k := (div_le_iff₀ hsk).1 hRr
  have hKk : K ≤ k := DensityAux.le_of_mul_sqrt_lt hD.le (by linarith) hRr' hrD
  obtain ⟨hk5, hkσ, hkt⟩ := hK k hKk
  set k' := ⌊ρ * k⌋₊
  set t := ((k' : ℝ) / k) ^ n with ht
  have hk'1 : 1 ≤ k' := hk₅.trans hk5
  have hk'0 : (0 : ℝ) < k' := by exact_mod_cast hk'1
  have hsk' : 0 < √(k' : ℝ) := Real.sqrt_pos.2 hk'0
  have hrr : r * √k' / √k' = r := mul_div_cancel_right₀ _ hsk'.ne'
  have hR' : R * σ ≤ r * √k' := by
    have h6 : σ * √k ≤ √k' := by
      rw [hσ, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ hk0).1 hkσ)
    calc R * σ ≤ r * √k * σ := by gcongr
      _ = r * (σ * √k) := by ring
      _ ≤ r * √k' := by gcongr
  set R' := r * √k'
  have hR'1 : 1 ≤ R' := le_trans ((div_le_iff₀ hσ0).1 hR2) hR'
  have hR'0 : 0 < R' := by positivity
  have h7 := h40 k' hk5 (F k') (hF k') x R' hR'1 (by rwa [hrr])
  have h8 := hlow k' hk'1 x R' hR'0.le (by rwa [hrr])
  rw [hrr] at h7 h8
  set ν₀ := ν.real (ball x r)
  have hν₀0 : 0 < ν₀ := DensityAux.real_ball_pos hP hν x hr
  set a : ℝ := (((F k' : Set X) ∩ ball x r).ncard : ℝ)
  have hden : 0 < (k' : ℝ) ^ n * ν₀ := mul_pos (pow_pos hk'0 n) hν₀0
  have h9 : |a / ((k' : ℝ) ^ n * ν₀) - c| ≤ α / R' := by
    rw [div_sub' hden.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden,
      show (k' : ℝ) ^ n * ν₀ * c = c * (k' : ℝ) ^ n * ν₀ by ring]
    refine h7.trans ?_
    have hrp : R' ^ (2 * n) = R' * R' ^ (2 * n - 1) := by rw [← pow_succ']; congr 1; omega
    rw [hrp] at h8
    rw [div_mul_eq_mul_div, le_div_iff₀ hR'0, hα, div_mul_eq_mul_div, le_div_iff₀ ha₀]
    calc C₅ * R' ^ (2 * n - 1) * R' * a₀ = C₅ * (a₀ * (R' * R' ^ (2 * n - 1))) := by ring
      _ ≤ C₅ * (c * (k' : ℝ) ^ n * ν₀) := by gcongr
      _ = C₅ * c * ((k' : ℝ) ^ n * ν₀) := by ring
  have hq : a / ((k : ℝ) ^ n * ν₀) = t * (a / ((k' : ℝ) ^ n * ν₀)) := by
    rw [ht, div_pow]; field_simp
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ ρ ^ n + 1 := by
    have := (abs_lt.1 (hkt.trans_le (min_le_left _ _))).2
    linarith
  have h10 : t * (α / R') ≤ η / 2 := by
    have h11 : 2 * (ρ ^ n + 1) * α ≤ η * R' := by
      rw [div_le_iff₀ (mul_pos hη hσ0)] at hR3
      calc 2 * (ρ ^ n + 1) * α ≤ R * (η * σ) := hR3
        _ = η * (R * σ) := by ring
        _ ≤ η * R' := by gcongr
    rw [mul_div_assoc', div_le_iff₀ hR'0]
    have := mul_le_mul_of_nonneg_right ht1 hα0.le
    linarith
  have h12 : |t - ρ ^ n| * c ≤ η / 2 := by
    refine (mul_le_mul_of_nonneg_right (hkt.le.trans (min_le_right _ _)) hc.le).trans_eq ?_
    field_simp
  rw [hq, show t * (a / ((k' : ℝ) ^ n * ν₀)) - ρ ^ n * c =
    t * (a / ((k' : ℝ) ^ n * ν₀) - c) + (t - ρ ^ n) * c by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_pos hc]
  have := mul_le_mul_of_nonneg_left h9 ht0
  linarith

/-- The density of the perturbed array `F_{ρ k}` (Section 7.2) is `ρⁿ` times the critical one. -/
theorem density_fekete [Nonempty X] (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n))
    (hS : S.IsRegular V n) (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) {ρ : ℝ} (hρ : 0 < ρ)
    {F : ℕ → Finset X} (hF : ∀ k, IsFeketeSet (S.H k) (F k)) :
    lowerDensity n ν (fun k ↦ F ⌊ρ * k⌋₊) = ENNReal.ofReal (ρ ^ n * criticalDensity n) ∧
      upperDensity n ν (fun k ↦ F ⌊ρ * k⌋₊) = ENNReal.ofReal (ρ ^ n * criticalDensity n) := by
  have hD := diam_univ_pos hn hV
  have hc := DensityAux.crit_pos n
  set D := diam (univ : Set X)
  set d := ρ ^ n * criticalDensity n
  have hd0 : 0 ≤ d := by positivity
  set G : ℕ → Finset X := fun k ↦ F ⌊ρ * k⌋₊ with hG
  have key : ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop,
      lowerCount n ν G R ∈ Icc (ENNReal.ofReal (d - η)) (ENNReal.ofReal (d + η)) ∧
      upperCount n ν G R ∈ Icc (ENNReal.ofReal (d - η)) (ENNReal.ofReal (d + η)) := by
    intro η hη
    filter_upwards [eventually_abs_fekete_ratio_sub_le hn hV hS hP hν hρ hF hD hη,
      eventually_gt_atTop 0] with R hR hR0
    have hmem : ∀ (x : X) (k : ℕ) (r : ℝ), 1 ≤ k → R / √k ≤ r → r ≤ D →
        densityRatio n ν G k x r ∈ Icc (ENNReal.ofReal (d - η)) (ENNReal.ofReal (d + η)) := by
      intro x k r hk hRr hrD
      have hr : 0 < r :=
        lt_of_lt_of_le (div_pos hR0 (Real.sqrt_pos.2 (by exact_mod_cast hk))) hRr
      have h := abs_le.1 (hR x k r hk hRr hrD)
      rw [DensityAux.densityRatio_eq hP hν G hk x hr]
      exact ⟨ENNReal.ofReal_le_ofReal (by simp only [hG]; linarith [h.1]),
        ENNReal.ofReal_le_ofReal (by simp only [hG]; linarith [h.2])⟩
    obtain ⟨x⟩ := ‹Nonempty X›
    set k := ⌈(R / D) ^ 2⌉₊ + 1 with hk
    have hk1 : 1 ≤ k := Nat.le_add_left 1 _
    have hRD : R / √k ≤ D := by
      have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk1)
      have h1 : R / D ≤ √k := by
        refine Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans ?_)
        rw [hk]; push_cast; linarith
      rw [div_le_iff₀ hsk, mul_comm]
      exact (div_le_iff₀ hD).1 h1
    have hx := hmem x k D hk1 hRD le_rfl
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact le_iInf fun x ↦ le_iInf fun k ↦ le_iInf fun r ↦ le_iInf fun hk ↦
        le_iInf fun hRr ↦ le_iInf fun hrD ↦ (hmem x k r hk hRr hrD).1
    · exact iInf_le_of_le x <| iInf_le_of_le k <| iInf_le_of_le D <| iInf_le_of_le hk1 <|
        iInf_le_of_le hRD <| iInf_le_of_le le_rfl hx.2
    · exact le_iSup_of_le x <| le_iSup_of_le k <| le_iSup_of_le D <| le_iSup_of_le hk1 <|
        le_iSup_of_le hRD <| le_iSup_of_le le_rfl hx.1
    · exact iSup_le fun x ↦ iSup_le fun k ↦ iSup_le fun r ↦ iSup_le fun hk ↦
        iSup_le fun hRr ↦ iSup_le fun hrD ↦ (hmem x k r hk hRr hrD).2
  have htend : ∀ f : ℝ → ℝ≥0∞, (∀ η : ℝ, 0 < η → ∀ᶠ R in atTop,
      f R ∈ Icc (ENNReal.ofReal (d - η)) (ENNReal.ofReal (d + η))) →
      Tendsto f atTop (𝓝 (ENNReal.ofReal d)) := by
    intro f hf
    refine (ENNReal.tendsto_nhds ENNReal.ofReal_ne_top).2 fun ε hε ↦ ?_
    have hfin : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hpos : 0 < (min ε 1).toReal := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' hfin
    filter_upwards [hf _ hpos] with R hR
    rw [ENNReal.ofReal_sub _ hpos.le, ENNReal.ofReal_add hd0 hpos.le,
      ENNReal.ofReal_toReal hfin] at hR
    exact ⟨(tsub_le_tsub_left (min_le_left _ _) _).trans hR.1,
      hR.2.trans (by gcongr; exact min_le_left _ _)⟩
  exact ⟨(htend _ fun η hη ↦ (key η hη).mono fun _ h ↦ h.1).liminf_eq,
    (htend _ fun η hη ↦ (key η hη).mono fun _ h ↦ h.2).limsup_eq⟩

/-- **Corollary 2** for section systems. -/
theorem fekete_arrays (hS : S.IsRegular V n) (hP : S.IsPositive V n β) {F : ℕ → Finset X}
    (hF : ∀ k, IsFeketeSet (S.H k) (F k)) {ε : ℝ} (hε : 0 < ε) :
    S.IsSamplingArray V n (fun k ↦ F ⌊(1 + ε) * k⌋₊) ∧
      (ε < 1 → S.IsInterpolationArray V n fun k ↦ F ⌊(1 - ε) * k⌋₊) := by
  constructor
  · obtain ⟨A, C, hA, hC, d₀, h⟩ := isSamplingFor_fekete hS hP ε
    refine ⟨max 1 ⌈(d₀ + 2) / ε⌉₊, A, C * (2 / ε) ^ (2 * n), hA, by positivity, fun k hk ↦ ?_⟩
    have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
    have hεk : (d₀ + 2 : ℝ) ≤ ε * k := by
      have h1 := (Nat.le_ceil ((d₀ + 2) / ε)).trans
        (Nat.cast_le.2 ((le_max_right _ _).trans hk))
      rwa [div_le_iff₀' hε] at h1
    set d := ⌊(1 + ε) * k⌋₊ - k with hd
    have hfl : k ≤ ⌊(1 + ε) * k⌋₊ := Nat.le_floor (by nlinarith)
    have hkd : k + d = ⌊(1 + ε) * k⌋₊ := by omega
    have hdR : (d : ℝ) = ⌊(1 + ε) * k⌋₊ - (k : ℝ) := by rw [hd, Nat.cast_sub hfl]
    have hdle : (d : ℝ) ≤ ε * k := by
      have := Nat.floor_le (a := (1 + ε) * k) (by positivity)
      rw [hdR]; linarith
    have hdge : ε * k - 1 ≤ d := by
      have := Nat.lt_floor_add_one ((1 + ε) * k)
      rw [hdR]; linarith
    have hd0 : d₀ ≤ d := by exact_mod_cast (by linarith : (d₀ : ℝ) ≤ d)
    have hdpos : (0 : ℝ) < d := by linarith [Nat.cast_nonneg (α := ℝ) d₀]
    have hs := h d hd0 k hk1 hdle (F (k + d)) (hF _)
    rw [hkd] at hs
    intro s hs'
    refine ⟨(hs s hs').1, (hs s hs').2.trans ?_⟩
    have hquot : (k : ℝ) / d ≤ 2 / ε := by
      rw [div_le_div_iff₀ hdpos hε]
      linarith [Nat.cast_nonneg (α := ℝ) d₀]
    gcongr
  · intro hε1
    obtain ⟨C, hC, d₀, h⟩ := isInterpolationFor_fekete hS hP
    refine ⟨max 1 (max ⌈(d₀ : ℝ) / ε⌉₊ ⌈1 / (1 - ε)⌉₊), C * (1 / ε) ^ (2 * n), by positivity,
      fun k hk ↦ ?_⟩
    have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hεk : (d₀ : ℝ) ≤ ε * k := by
      have h1 := (Nat.le_ceil ((d₀ : ℝ) / ε)).trans
        (Nat.cast_le.2 ((le_max_left _ _).trans ((le_max_right _ _).trans hk)))
      rwa [div_le_iff₀' hε] at h1
    have h1ε : 1 ≤ (1 - ε) * k := by
      have h1 := (Nat.le_ceil (1 / (1 - ε))).trans
        (Nat.cast_le.2 ((le_max_right _ _).trans ((le_max_right _ _).trans hk)))
      rwa [div_le_iff₀' (by linarith)] at h1
    set k' := ⌊(1 - ε) * k⌋₊
    have hk'1 : 1 ≤ k' := Nat.le_floor (by exact_mod_cast h1ε)
    have hk'le : (k' : ℝ) ≤ (1 - ε) * k := Nat.floor_le (by linarith)
    have hk'k : k' < k := by
      have : (k' : ℝ) < k := by nlinarith
      exact_mod_cast this
    set d := k - k' with hd
    have hdR : (d : ℝ) = k - k' := by rw [hd, Nat.cast_sub hk'k.le]
    have hdge : ε * k ≤ d := by rw [hdR]; linarith
    have hd0 : d₀ ≤ d := by exact_mod_cast hεk.trans hdge
    have hdpos : (0 : ℝ) < d := lt_of_lt_of_le (mul_pos hε hk0) hdge
    have hsub : k - d = k' := by omega
    have hs := h d hd0 k (by omega) (F (k - d)) (hF _)
    rw [hsub] at hs
    intro v
    obtain ⟨s, hsH, hsv, hsint⟩ := hs v
    refine ⟨s, hsH, hsv, hsint.trans ?_⟩
    have hquot : (k : ℝ) / d ≤ 1 / ε := by
      rw [div_le_div_iff₀ hdpos hε]; linarith
    gcongr

end FM
