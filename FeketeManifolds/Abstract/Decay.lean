/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Kernel

/-!
# Integrals of the Bergman kernel off the diagonal: Lemmas 12 and 14

## Implementation notes

The dyadic shells and the integration by parts of the paper are replaced by sums over annuli of
width `1 / √k`. The exponential factor in the distance to the complement is taken out first, so
that Lemmas 12 and 14 (ii) use the same integral over the ball.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure]
  {S : SectionSystem X} {n : ℕ} {β : X → ℝ}

omit [V.IsOpenPosMeasure] in
/-- A continuous real function on the compact space is integrable. -/
private theorem integrable_of_continuous {f : X → ℝ} (hf : Continuous f) : Integrable f V :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The function `y ↦ e^{-a s d(x, y)}` is continuous. -/
private theorem continuous_exp_dist (a s : ℝ) (x : X) :
    Continuous fun y ↦ Real.exp (-a * s * dist x y) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_const.dist continuous_id))

omit [V.IsOpenPosMeasure] in
/-- The integral of the exponential majorant of the kernel over the whole space, by summation
over the annuli of width `1 / √k`. -/
theorem exists_integral_exp_le (hV : VolumeBounds V (2 * n)) {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, 1 ≤ k → ∀ x : X,
      ∫ y, Real.exp (-a * √k * dist x y) ∂V ≤ M / (k : ℝ) ^ n := by
  obtain ⟨Cv, hCv, hball⟩ := hV.ball_le
  set u : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1) ^ (2 * n) * Real.exp (-a * j) with hu
  have husum : Summable u := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul (2 * n) ha)
    refine (h.mul_left (Real.exp a)).congr fun j ↦ ?_
    simp only [hu, Nat.cast_add, Nat.cast_one]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hu0 : ∀ j, 0 ≤ u j := fun j ↦ by positivity
  refine ⟨Cv * ∑' j, u j, mul_pos hCv (husum.tsum_pos hu0 0 (by simp [hu])), fun k hk x ↦ ?_⟩
  have hk0 : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  set N : ℕ := ⌊√(k : ℝ) * diam (univ : Set X)⌋₊ + 1 with hN
  set g : ℕ → X → ℝ := fun j ↦
    (ball x (((j : ℝ) + 1) / √k)).indicator fun _ ↦ Real.exp (-a * j) with hg
  have hgi : ∀ j, Integrable (g j) V := fun j ↦
    (integrable_const _).indicator measurableSet_ball
  have hpt : ∀ y, Real.exp (-a * √k * dist x y) ≤ ∑ j ∈ Finset.range N, g j y := by
    intro y
    set j := ⌊√(k : ℝ) * dist x y⌋₊
    have hjN : j ∈ Finset.range N := by
      rw [Finset.mem_range, hN, Nat.lt_succ_iff]
      exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left
        (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)) hk0.le)
    have hyb : y ∈ ball x (((j : ℝ) + 1) / √k) := by
      rw [mem_ball', lt_div_iff₀ hk0, mul_comm]
      exact Nat.lt_floor_add_one _
    refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ ?_) hjN)
    · simp only [hg, indicator_of_mem hyb]
      rw [Real.exp_le_exp, mul_assoc, neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) ha.le
    · exact indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
  have hterm : ∀ j, ∫ y, g j y ∂V ≤ Cv / (k : ℝ) ^ n * u j := by
    intro j
    simp only [hg]
    rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (hball x (((j : ℝ) + 1) / √k) (by positivity))
      (Real.exp_pos _).le).trans_eq ?_
    rw [div_pow, pow_mul (√(k : ℝ)), Real.sq_sqrt (Nat.cast_nonneg k)]
    ring
  calc ∫ y, Real.exp (-a * √k * dist x y) ∂V
      ≤ ∫ y, ∑ j ∈ Finset.range N, g j y ∂V :=
        integral_mono (integrable_of_continuous (continuous_exp_dist _ _ x))
          (integrable_finsetSum _ fun j _ ↦ hgi j) hpt
    _ = ∑ j ∈ Finset.range N, ∫ y, g j y ∂V := integral_finsetSum _ fun j _ ↦ hgi j
    _ ≤ ∑ j ∈ Finset.range N, Cv / (k : ℝ) ^ n * u j := Finset.sum_le_sum fun j _ ↦ hterm j
    _ ≤ Cv / (k : ℝ) ^ n * ∑' j, u j := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (husum.sum_le_tsum _ fun j _ ↦ hu0 j) (by positivity)
    _ = Cv * (∑' j, u j) / (k : ℝ) ^ n := by ring

omit [CompactSpace X] [BorelSpace X] [V.IsOpenPosMeasure] in
/-- The volume of the shells of width `1 / √k` inside `ball z (r / √k)`, by (37). -/
private theorem exists_volume_shell_le (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) :
    ∃ E : ℝ, 0 < E ∧ ∀ k : ℕ, 1 ≤ k → ∀ z : X, ∀ r : ℝ, 1 ≤ r → ∀ j : ℕ, (j : ℝ) < r →
      V.real (ball z ((r - j) / √k) \ ball z ((r - j - 1) / √k)) ≤
        E * r ^ (2 * n - 1) / (k : ℝ) ^ n := by
  obtain ⟨Cv, hCv, hball⟩ := hV.ball_le
  obtain ⟨Cs, hCs, hshell⟩ := hV.shell_le
  refine ⟨Cs + Cv, by positivity, fun k hk z r hr j hj ↦ ?_⟩
  have hk0 : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hkpow : (√(k : ℝ)) ^ (2 * n) = (k : ℝ) ^ n := by
    rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg k)]
  have hrpow : (1 : ℝ) ≤ r ^ (2 * n - 1) := one_le_pow₀ hr
  rcases le_or_gt 0 (r - j - 1) with h | h
  · have hs := hshell z ((r - j - 1) / √k) (1 / √k) (by positivity) (by positivity)
    have e : (r - j - 1) / √k + 1 / √k = (r - j) / √k := by ring
    rw [e] at hs
    refine hs.trans ?_
    have h1 : ((r - j) / √k) ^ (2 * n - 1) ≤ (r / √k) ^ (2 * n - 1) := by
      gcongr
      linarith
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have e2 : Cs * (1 / √k) * (r / √k) ^ (2 * n - 1) =
        Cs * r ^ (2 * n - 1) / (k : ℝ) ^ n := by
      have : (√(k : ℝ)) ^ (2 * n) = √k * √k ^ (2 * n - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [← hkpow, this, div_pow]
      field_simp
    rw [e2]
    gcongr
    linarith
  · have hrj : 0 ≤ (r - j) / √k := div_nonneg (by linarith) hk0.le
    refine (measureReal_mono sdiff_subset (measure_ne_top _ _)).trans
      ((hball z _ hrj).trans ?_)
    have h1 : ((r - j) / √k) ^ (2 * n) ≤ 1 / (k : ℝ) ^ n := by
      rw [div_pow, hkpow]
      gcongr
      exact pow_le_one₀ (by linarith) (by linarith)
    refine (mul_le_mul_of_nonneg_left h1 hCv.le).trans ?_
    rw [mul_one_div]
    gcongr
    calc Cv = Cv * 1 := (mul_one _).symm
      _ ≤ (Cs + Cv) * r ^ (2 * n - 1) := by gcongr; linarith

omit [V.IsOpenPosMeasure] in
/-- The integral over `ball z (r / √k)` of the exponential of minus the distance to the
complement: the common part of Lemmas 12 and 14 (ii). -/
private theorem exists_integral_exp_boundary_le (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n))
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ z : X, ∀ r : ℝ, 0 < r →
      ∫ x in ball z (r / √k), Real.exp (-a * (r - √k * dist x z)) ∂V ≤
        C * r ^ (2 * n - 1) / (k : ℝ) ^ n := by
  obtain ⟨Cv, hCv, hball⟩ := hV.ball_le
  obtain ⟨E, hE, hshell⟩ := exists_volume_shell_le hn hV
  have hq : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine ⟨Cv + E * (1 - Real.exp (-a))⁻¹, by positivity, fun k hk z r hr ↦ ?_⟩
  have hk0 : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hcont : Continuous fun x ↦ Real.exp (-a * (r - √k * dist x z)) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub (continuous_const.mul (continuous_id.dist continuous_const))))
  have hpos : ∀ x ∈ ball z (r / √k), 0 < r - √k * dist x z := fun x hx ↦ by
    rw [mem_ball, lt_div_iff₀ hk0, mul_comm] at hx
    linarith
  rcases le_or_gt r 1 with h1 | h1
  · have hle : ∫ x in ball z (r / √k), Real.exp (-a * (r - √k * dist x z)) ∂V ≤
        ∫ _ in ball z (r / √k), (1 : ℝ) ∂V := by
      refine setIntegral_mono_on (integrable_of_continuous hcont).integrableOn
        (integrable_const _).integrableOn measurableSet_ball fun x hx ↦ ?_
      rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
      exact mul_nonneg ha.le (hpos x hx).le
    rw [setIntegral_const, smul_eq_mul, mul_one] at hle
    refine hle.trans ((hball z _ (by positivity)).trans ?_)
    rw [div_pow, pow_mul (√(k : ℝ)), Real.sq_sqrt (Nat.cast_nonneg k), mul_div_assoc']
    gcongr ?_ / _
    have : r ^ (2 * n) ≤ r ^ (2 * n - 1) := pow_le_pow_of_le_one hr.le h1 (by omega)
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) this (by positivity)
      (by positivity)
  set N : ℕ := ⌈r⌉₊ with hN
  set T : ℕ → Set X := fun j ↦ ball z ((r - j) / √k) \ ball z ((r - j - 1) / √k)
  set g : ℕ → X → ℝ := fun j ↦ (T j).indicator fun _ ↦ Real.exp (-a) ^ j with hg
  have hTm : ∀ j, MeasurableSet (T j) := fun j ↦ measurableSet_ball.diff measurableSet_ball
  have hgi : ∀ j, Integrable (g j) V := fun j ↦ (integrable_const _).indicator (hTm j)
  have hg0 : ∀ j x, 0 ≤ g j x := fun j x ↦ indicator_nonneg (fun _ _ ↦ by positivity) _
  have hpt : ∀ x ∈ ball z (r / √k),
      Real.exp (-a * (r - √k * dist x z)) ≤ ∑ j ∈ Finset.range N, g j x := by
    intro x hx
    have ht := hpos x hx
    set t := r - √k * dist x z
    set j := ⌈t⌉₊ - 1
    have hj1 : j + 1 = ⌈t⌉₊ := by
      have := Nat.ceil_pos.2 ht
      omega
    have hjt : (j : ℝ) < t := Nat.lt_ceil.1 (by omega)
    have htj : t ≤ (j : ℝ) + 1 := by
      have := Nat.le_ceil t
      rw [← hj1] at this
      exact_mod_cast this
    have hjN : j ∈ Finset.range N := by
      rw [Finset.mem_range, hN, Nat.lt_ceil]
      exact hjt.trans_le (sub_le_self _ (by positivity))
    have hxT : x ∈ T j := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, lt_div_iff₀ hk0, mul_comm]
        linarith
      · rw [mem_ball, not_lt, div_le_iff₀ hk0, mul_comm (dist x z)]
        linarith
    refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ hg0 i x) hjN)
    simp only [hg, indicator_of_mem hxT]
    rw [← Real.exp_natCast_mul, Real.exp_le_exp, mul_comm (j : ℝ)]
    exact mul_le_mul_of_nonpos_left hjt.le (by linarith)
  have hterm : ∀ j ∈ Finset.range N, ∫ x, g j x ∂V ≤
      E * r ^ (2 * n - 1) / (k : ℝ) ^ n * Real.exp (-a) ^ j := by
    intro j hj
    simp only [hg]
    rw [integral_indicator_const _ (hTm j), smul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (hshell k hk z r h1.le j (Nat.lt_ceil.1 (Finset.mem_range.1 hj))) (by positivity)
  have hgeom : ∑ j ∈ Finset.range N, Real.exp (-a) ^ j ≤ (1 - Real.exp (-a))⁻¹ := by
    rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le hq]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le hq).sum_le_tsum _
      fun j _ ↦ by positivity
  have hsum : Integrable (fun x ↦ ∑ j ∈ Finset.range N, g j x) V :=
    integrable_finsetSum _ fun j _ ↦ hgi j
  calc ∫ x in ball z (r / √k), Real.exp (-a * (r - √k * dist x z)) ∂V
      ≤ ∫ x in ball z (r / √k), ∑ j ∈ Finset.range N, g j x ∂V :=
        setIntegral_mono_on (integrable_of_continuous hcont).integrableOn hsum.integrableOn
          measurableSet_ball hpt
    _ ≤ ∫ x, ∑ j ∈ Finset.range N, g j x ∂V :=
        setIntegral_le_integral hsum (.of_forall fun x ↦ Finset.sum_nonneg fun j _ ↦ hg0 j x)
    _ = ∑ j ∈ Finset.range N, ∫ x, g j x ∂V := integral_finsetSum _ fun j _ ↦ hgi j
    _ ≤ E * r ^ (2 * n - 1) / (k : ℝ) ^ n * (1 - Real.exp (-a))⁻¹ := by
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = E * (1 - Real.exp (-a))⁻¹ * r ^ (2 * n - 1) / (k : ℝ) ^ n := by ring
    _ ≤ (Cv + E * (1 - Real.exp (-a))⁻¹) * r ^ (2 * n - 1) / (k : ℝ) ^ n := by
        gcongr
        exact le_add_of_nonneg_left hCv.le

omit [V.IsOpenPosMeasure] in
/-- A bound `‖K(x, y)‖ ^ p ≤ B e^{-a√k d(x, y)}` integrated over the complement of a ball. -/
private theorem setIntegral_compl_le_of_le_exp {f : X → ℝ} (hf : Continuous f) {a B M s : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hs : 0 < s) {x z : X} {r : ℝ}
    (hfle : ∀ y, f y ≤ B * Real.exp (-(2 * a) * s * dist x y))
    (hM : ∫ y, Real.exp (-a * s * dist x y) ∂V ≤ M) :
    ∫ y in (ball z (r / s))ᶜ, f y ∂V ≤ B * M * Real.exp (-a * (r - s * dist x z)) := by
  have hg : Continuous fun y ↦
      B * Real.exp (-a * (r - s * dist x z)) * Real.exp (-a * s * dist x y) :=
    continuous_const.mul (continuous_exp_dist _ _ x)
  have h : ∫ y in (ball z (r / s))ᶜ, f y ∂V ≤ ∫ y in (ball z (r / s))ᶜ,
      B * Real.exp (-a * (r - s * dist x z)) * Real.exp (-a * s * dist x y) ∂V := by
    refine setIntegral_mono_on (integrable_of_continuous hf).integrableOn
      (integrable_of_continuous hg).integrableOn measurableSet_ball.compl fun y hy ↦ ?_
    rw [mem_compl_iff, mem_ball, not_lt, div_le_iff₀ hs] at hy
    have h1 : r - s * dist x z ≤ s * dist x y := by
      have := mul_le_mul_of_nonneg_left (dist_triangle_left y z x) hs.le
      linarith
    refine (hfle y).trans ?_
    rw [mul_assoc B, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB
    have := mul_le_mul_of_nonneg_left h1 ha.le
    linarith
  refine h.trans ((setIntegral_le_integral (integrable_of_continuous hg)
    (.of_forall fun y ↦ by positivity)).trans ?_)
  rw [integral_const_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hB) (Real.exp_pos _).le

/-- **Lemma 12.** -/
theorem integral_kernel_sq_compl_le (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n))
    (hP : S.IsPositive V n β) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ z : X, ∀ r : ℝ, 0 < r →
      ∫ x in ball z (r / √k), ∫ y in (ball z (r / √k))ᶜ, ‖kernel V (S.H k) x y‖ ^ 2 ∂V ∂V ≤
        C * r ^ (2 * n - 1) := by
  obtain ⟨c, C, hc, hC, k₀, hk₀, hdec⟩ := hP.decay
  obtain ⟨M, hM, hexp⟩ := exists_integral_exp_le hV hc
  obtain ⟨E, hE, hbd⟩ := exists_integral_exp_boundary_le hn hV hc
  refine ⟨C ^ 2 * M * E, by positivity, k₀, hk₀, fun k hk z r hr ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hk0 : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk1)
  have hinner : ∀ x, ∫ y in (ball z (r / √k))ᶜ, ‖kernel V (S.H k) x y‖ ^ 2 ∂V ≤
      C ^ 2 * M * (k : ℝ) ^ n * Real.exp (-c * (r - √k * dist x z)) := by
    intro x
    have hf : Continuous fun y ↦ ‖kernel V (S.H k) x y‖ ^ 2 :=
      ((continuous_norm_kernel (V := V) (S.isSectionSpace k)).comp
        (continuous_const.prodMk continuous_id)).pow 2
    have hfle : ∀ y, ‖kernel V (S.H k) x y‖ ^ 2 ≤
        (C * (k : ℝ) ^ n) ^ 2 * Real.exp (-(2 * c) * √k * dist x y) := fun y ↦ by
      refine (pow_le_pow_left₀ (norm_nonneg _) (hdec k hk x y) 2).trans_eq ?_
      rw [mul_pow, ← Real.exp_natCast_mul]
      congr 2
      push_cast
      ring
    refine (setIntegral_compl_le_of_le_exp hf hc (sq_nonneg _) hk0 hfle
      (hexp k hk1 x)).trans_eq ?_
    field_simp
  have hcont : Continuous fun x ↦
      C ^ 2 * M * (k : ℝ) ^ n * Real.exp (-c * (r - √k * dist x z)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub (continuous_const.mul (continuous_id.dist continuous_const)))))
  refine (integral_mono_of_nonneg (.of_forall fun x ↦ integral_nonneg fun y ↦ sq_nonneg _)
    (integrable_of_continuous hcont).integrableOn (.of_forall hinner)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hbd k hk1 z r hr) (by positivity)).trans_eq ?_
  field_simp

/-- **Lemma 14 (i).** -/
theorem integral_kernel_le (hV : VolumeBounds V (2 * n)) (hP : S.IsPositive V n β) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ x : X,
      ∫ y, ‖kernel V (S.H k) x y‖ ∂V ≤ C := by
  obtain ⟨c, C, hc, hC, k₀, hk₀, hdec⟩ := hP.decay
  obtain ⟨M, hM, hexp⟩ := exists_integral_exp_le hV hc
  refine ⟨C * M, by positivity, k₀, hk₀, fun k hk x ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hf : Continuous fun y ↦ ‖kernel V (S.H k) x y‖ :=
    (continuous_norm_kernel (V := V) (S.isSectionSpace k)).comp
      (continuous_const.prodMk continuous_id)
  refine (integral_mono (integrable_of_continuous hf) ((integrable_of_continuous
    (continuous_exp_dist _ _ x)).const_mul _) (hdec k hk x)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hexp k hk1 x) (by positivity)).trans_eq ?_
  field_simp

/-- **Lemma 14 (ii).** -/
theorem integral_kernel_compl_le (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n))
    (hP : S.IsPositive V n β) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ z : X, ∀ r : ℝ, 0 < r →
      (k : ℝ) ^ n * ∫ x in ball z (r / √k), ∫ y in (ball z (r / √k))ᶜ,
        ‖kernel V (S.H k) x y‖ ∂V ∂V ≤ C * r ^ (2 * n - 1) := by
  obtain ⟨c, C, hc, hC, k₀, hk₀, hdec⟩ := hP.decay
  obtain ⟨M, hM, hexp⟩ := exists_integral_exp_le hV (half_pos hc)
  obtain ⟨E, hE, hbd⟩ := exists_integral_exp_boundary_le hn hV (half_pos hc)
  refine ⟨C * M * E, by positivity, k₀, hk₀, fun k hk z r hr ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hk0 : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk1)
  have hinner : ∀ x, ∫ y in (ball z (r / √k))ᶜ, ‖kernel V (S.H k) x y‖ ∂V ≤
      C * M * Real.exp (-(c / 2) * (r - √k * dist x z)) := by
    intro x
    have hf : Continuous fun y ↦ ‖kernel V (S.H k) x y‖ :=
      (continuous_norm_kernel (V := V) (S.isSectionSpace k)).comp
        (continuous_const.prodMk continuous_id)
    have hfle : ∀ y, ‖kernel V (S.H k) x y‖ ≤
        C * (k : ℝ) ^ n * Real.exp (-(2 * (c / 2)) * √k * dist x y) := fun y ↦ by
      rw [mul_div_cancel₀ c two_ne_zero]
      exact hdec k hk x y
    refine (setIntegral_compl_le_of_le_exp hf (half_pos hc) (by positivity) hk0 hfle
      (hexp k hk1 x)).trans_eq ?_
    field_simp
  have hcont : Continuous fun x ↦ C * M * Real.exp (-(c / 2) * (r - √k * dist x z)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub (continuous_const.mul (continuous_id.dist continuous_const)))))
  have h := integral_mono_of_nonneg (μ := V.restrict (ball z (r / √k)))
    (.of_forall fun x ↦ integral_nonneg fun y ↦ norm_nonneg _)
    (integrable_of_continuous hcont).integrableOn (.of_forall hinner)
  rw [integral_const_mul] at h
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (hbd k hk1 z r hr)
    (by positivity))) (by positivity)).trans_eq ?_
  field_simp

/-- **Lemma 14 (iii).** -/
theorem integral_dist_mul_kernel_le (hV : VolumeBounds V (2 * n)) (hP : S.IsPositive V n β) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ x : X,
      ∫ y, dist x y * ‖kernel V (S.H k) x y‖ ∂V ≤ C / √k := by
  obtain ⟨c, C, hc, hC, k₀, hk₀, hdec⟩ := hP.decay
  obtain ⟨M, hM, hexp⟩ := exists_integral_exp_le hV (half_pos hc)
  refine ⟨C * M * (2 / c), by positivity, k₀, hk₀, fun k hk x ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hf : Continuous fun y ↦ dist x y * ‖kernel V (S.H k) x y‖ :=
    (continuous_const.dist continuous_id).mul
      ((continuous_norm_kernel (V := V) (S.isSectionSpace k)).comp
        (continuous_const.prodMk continuous_id))
  have hle : ∀ y, dist x y * ‖kernel V (S.H k) x y‖ ≤
      C * (k : ℝ) ^ n * (2 / c) / √k * Real.exp (-(c / 2) * √k * dist x y) := by
    intro y
    set u := √k * dist x y with hu
    have hue : u * Real.exp (-c * u) ≤ 2 / c * Real.exp (-(c / 2) * u) := by
      have h1 : c / 2 * u ≤ Real.exp (c / 2 * u) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      have h2 : u ≤ 2 / c * Real.exp (c / 2 * u) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        linarith
      refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    refine (mul_le_mul_of_nonneg_left (hdec k hk x y) dist_nonneg).trans ?_
    have e1 : dist x y * (C * (k : ℝ) ^ n * Real.exp (-c * √k * dist x y)) =
        C * (k : ℝ) ^ n / √k * (u * Real.exp (-c * u)) := by
      rw [hu, mul_assoc (-c)]
      field_simp
    rw [e1, mul_assoc (-(c / 2))]
    refine (mul_le_mul_of_nonneg_left hue (by positivity)).trans_eq ?_
    ring
  refine (integral_mono (integrable_of_continuous hf) ((integrable_of_continuous
    (continuous_exp_dist _ _ x)).const_mul _) hle).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hexp k hk1 x) (by positivity)).trans_eq ?_
  field_simp

omit [V.IsOpenPosMeasure] in
omit [CompactSpace X] [BorelSpace X] [V.IsOpenPosMeasure] in
/-- The volume of the thickened shells used in `encard_shell_le`. -/
private theorem exists_volume_thick_shell_le (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : ℝ, 0 < E ∧ ∀ k : ℕ, 1 ≤ k → ∀ z : X, ∀ r : ℝ, 1 ≤ r →
      V.real (ball z ((r + 2 * δ) / √k) \ ball z ((r - 2 * δ) / √k)) ≤
        E * r ^ (2 * n - 1) / (k : ℝ) ^ n := by
  obtain ⟨Cv, hCv, hball⟩ := hV.ball_le
  obtain ⟨Cs, hCs, hshell⟩ := hV.shell_le
  set E : ℝ := 3 ^ (2 * n) * (4 * Cs + 2 * Cv) with hEdef
  refine ⟨E, by positivity, fun k hk z r hr ↦ ?_⟩
  have hkpow : (√(k : ℝ)) ^ (2 * n) = (k : ℝ) ^ n := by
    rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg k)]
  have h3 : r + 2 * δ ≤ 3 * r := by linarith
  rcases le_or_gt 0 (r - 2 * δ) with h | h
  · have hs := hshell z ((r - 2 * δ) / √k) (4 * δ / √k) (by positivity) (by positivity)
    have e : (r - 2 * δ) / √k + 4 * δ / √k = (r + 2 * δ) / √k := by ring
    rw [e] at hs
    refine hs.trans ?_
    have h1 : ((r + 2 * δ) / √k) ^ (2 * n - 1) ≤ (3 * r / √k) ^ (2 * n - 1) := by gcongr
    have h4 : 4 * δ / √k ≤ 4 / √k := by gcongr; linarith
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h4 hCs.le) h1 (by positivity)
      (by positivity)).trans ?_
    have e2 : Cs * (4 / √k) * (3 * r / √k) ^ (2 * n - 1) =
        (3 ^ (2 * n - 1) * (4 * Cs)) * r ^ (2 * n - 1) / (k : ℝ) ^ n := by
      have : (√(k : ℝ)) ^ (2 * n) = √k * √k ^ (2 * n - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [← hkpow, this, div_pow, mul_pow]
      field_simp
    rw [e2, hEdef]
    gcongr ?_ * _ / _
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
      (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
  · have hr2 : r ≤ 2 := by linarith
    refine (measureReal_mono sdiff_subset (measure_ne_top _ _)).trans
      ((hball z _ (by positivity)).trans ?_)
    have h1 : ((r + 2 * δ) / √k) ^ (2 * n) ≤ (3 * r / √k) ^ (2 * n) := by gcongr
    refine (mul_le_mul_of_nonneg_left h1 hCv.le).trans ?_
    rw [div_pow, mul_pow, hkpow, mul_div_assoc']
    gcongr ?_ / _
    have h5 : r ^ (2 * n) ≤ 2 * r ^ (2 * n - 1) := by
      have : r ^ (2 * n) = r * r ^ (2 * n - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [this]
      gcongr
    calc Cv * (3 ^ (2 * n) * r ^ (2 * n))
        ≤ Cv * (3 ^ (2 * n) * (2 * r ^ (2 * n - 1))) := by gcongr
      _ = 3 ^ (2 * n) * (2 * Cv) * r ^ (2 * n - 1) := by ring
      _ ≤ E * r ^ (2 * n - 1) := by
          rw [hEdef]
          gcongr
          exact le_add_of_nonneg_left (by positivity)

omit [V.IsOpenPosMeasure] in
/-- The number of points of a separated set in a shell (used in the proofs of Lemma 13 and
Theorem 1). -/
theorem encard_shell_le (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ Λ : Finset X, IsSeparatedAt δ k Λ → ∀ z : X, ∀ r : ℝ,
      1 ≤ r → (((Λ : Set X) ∩ (ball z ((r + δ) / √k) \ ball z ((r - δ) / √k))).ncard : ℝ) ≤
        C * r ^ (2 * n - 1) := by
  classical
  obtain ⟨cv, hcv, hleball⟩ := hV.le_ball
  obtain ⟨E, _, hup⟩ := exists_volume_thick_shell_le hn hV hδ hδ1
  refine ⟨max 1 (E / (cv * (δ / 2) ^ (2 * n))), lt_max_of_lt_left one_pos,
    fun k hk Λ hΛ z r hr ↦ ?_⟩
  have hk0 : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hkpow : (√(k : ℝ)) ^ (2 * n) = (k : ℝ) ^ n := by
    rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg k)]
  have hrpow : (1 : ℝ) ≤ r ^ (2 * n - 1) := one_le_pow₀ hr
  set F := Λ.filter fun a ↦ a ∈ ball z ((r + δ) / √k) \ ball z ((r - δ) / √k) with hF
  have hFcard : ((Λ : Set X) ∩ (ball z ((r + δ) / √k) \ ball z ((r - δ) / √k))).ncard =
      F.card := by
    rw [← Set.ncard_coe_finset, hF, Finset.coe_filter]
    rfl
  rw [hFcard]
  set ρ : ℝ := δ / 2 / √k with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have h2ρ : ρ + ρ = δ / √k := by rw [hρ]; ring
  rcases lt_or_ge (diam (univ : Set X)) ρ with hbig | hsmall
  · have h1 : F.card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
      by_contra hab
      have h := hΛ a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab
      have := dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ a) (mem_univ b)
      linarith
    have : (F.card : ℝ) ≤ 1 := by exact_mod_cast h1
    exact this.trans (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hrpow)
  set T := ball z ((r + 2 * δ) / √k) \ ball z ((r - 2 * δ) / √k)
  have hsub : ∀ a ∈ F, ball a ρ ⊆ T := by
    intro a ha y hy
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ha
    rw [mem_ball] at hy h1
    rw [mem_ball, not_lt] at h2
    have hδk : 0 < δ / √k := div_pos hδ hk0
    refine ⟨mem_ball.2 ?_, fun h ↦ ?_⟩
    · have e : (r + 2 * δ) / √k = (r + δ) / √k + δ / √k := by ring
      linarith [dist_triangle y a z]
    · have e : (r - 2 * δ) / √k = (r - δ) / √k - δ / √k := by ring
      have h' := mem_ball.1 h
      linarith [dist_triangle a y z, dist_comm a y]
  have hdisj : (F : Set X).PairwiseDisjoint fun a ↦ ball a ρ := fun a ha b hb hab ↦
    ball_disjoint_ball (h2ρ.trans_le
      (hΛ a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab))
  have hlow : (F.card : ℝ) * (cv * ρ ^ (2 * n)) ≤ V.real T := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun a _ ↦ hleball a ρ hρ0 hsmall).trans ?_
    rw [← measureReal_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball]
    exact measureReal_mono (iUnion₂_subset hsub) (measure_ne_top _ _)
  have hρpow : ρ ^ (2 * n) = (δ / 2) ^ (2 * n) / (k : ℝ) ^ n := by rw [hρ, div_pow, hkpow]
  have h := hlow.trans (hup k hk z r hr)
  have hkpos : (0 : ℝ) < (k : ℝ) ^ n := by rw [← hkpow]; positivity
  rw [hρpow, mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hkpos] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact h

end FM
