/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Dbar.Local
public import FeketeManifolds.Geometry.Atlas
public import FeketeManifolds.Geometry.Gluing.Limit

/-!
# Approximation of smooth sections by holomorphic ones

This is the substitute, on a compact manifold and for a fixed atlas, of the theorem of Hörmander
for line bundles that the paper quotes. A smooth section `g` of a line bundle with curvature `≥ K`
in the charts, `K` large, is at distance `≲ K^{-1/2} ‖∂̄g‖` from a holomorphic section. The
constants depend only on the atlas.

The proof is in `Gluing/*`: one step of the iteration (`Step`) glues, with a partition of unity,
the local approximants given by `exists_holomorphic_near`; the energy of the result is at most a
constant times the local errors, which are `≤ K⁻¹` times the previous energy. So for `K` large
the energies decay geometrically, and the limit is holomorphic (`Limit`).

## Implementation notes

The case of energy `0` is treated apart. In the iteration the error of the `m`-th local step is
`2⁻ᵐ energy(g) / (N + 1)`, and the convergence in `L²(V)` is summed by the Cauchy–Schwarz
inequality with weights `(3/4)ᵏ`. The limit of the local approximants, and not of the glued
sections, is used to define the holomorphic section.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X]

/-- Smooth sections of a line bundle. -/
def HermitianLineBundle.IsSmoothSection (E : HermitianLineBundle n X) (g : E.ι → X → ℂ) : Prop :=
  (∀ i, ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ, ℂ) ∞ (g i) (E.U i)) ∧
    ∀ i j, ∀ x ∈ E.U i ∩ E.U j, g i x = E.g i j x * g j x

variable [MeasurableSpace X] {V : Measure X}

namespace GoodAtlas

/-- The energy `‖∂̄g‖²` of a smooth section, computed in the charts of the atlas. -/
def energy (𝒜 : GoodAtlas n X V) (E : HermitianLineBundle n X) (i : Fin 𝒜.N → E.ι)
    (g : E.ι → X → ℂ) : ℝ :=
  ∑ j, ∫ z in ball (𝒜.c j) (3 * 𝒜.ρ), ‖conjWirtingerDeriv (g (i j) ∘ (𝒜.e j).symm) z‖ ^ 2 *
    Real.exp (-E.φ (i j) ((𝒜.e j).symm z))

omit [MeasurableSpace X] in
/-- Smooth sections are compatible with the transition functions. -/
private theorem isCompatible_of_isSmoothSection {E : HermitianLineBundle n X} {g : E.ι → X → ℂ}
    (hg : E.IsSmoothSection g) : E.IsCompatible g :=
  ⟨fun a ↦ (hg.1 a).continuousOn, hg.2⟩

section Proof

variable [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] [BorelSpace X]
  {𝒜 : GoodAtlas n X V} {E : HermitianLineBundle n X} {i : Fin 𝒜.N → E.ι} {g : E.ι → X → ℂ}

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The integrand of the energy of a smooth section is integrable. -/
private theorem integrableOn_energy (hA : 𝒜.IsAdapted E i) (hg : E.IsSmoothSection g)
    (j : Fin 𝒜.N) :
    IntegrableOn (fun z ↦ ‖conjWirtingerDeriv (g (i j) ∘ (𝒜.e j).symm) z‖ ^ 2 *
      Real.exp (-E.φ (i j) ((𝒜.e j).symm z))) (ball (𝒜.c j) (3 * 𝒜.ρ)) := by
  have hsub := hA.closedBall_subset_coord j
    (show 3 * 𝒜.ρ ≤ 4 * 𝒜.ρ by linarith [𝒜.ρ_pos])
  have hW := 𝒜.isOpen_coord (E.isOpen_U (i j)) j
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) ?_).mono_set
    ball_subset_closedBall
  refine (((continuousOn_conjWirtingerDeriv hW
    (𝒜.contDiffOn_comp_symm (hg.1 (i j)) j)).mono hsub).norm.pow 2).mul ?_
  exact Real.continuous_exp.comp_continuousOn
    ((𝒜.contDiffOn_comp_symm (E.contMDiffOn_φ (i j)) j).continuousOn.mono hsub).neg

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] [BorelSpace X] in
/-- The energy is nonnegative. -/
private theorem energy_nonneg : 0 ≤ 𝒜.energy E i g :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The energy as a lower Lebesgue integral. -/
private theorem ofReal_energy (hA : 𝒜.IsAdapted E i) (hg : E.IsSmoothSection g) :
    ENNReal.ofReal (𝒜.energy E i g) = 𝒜.lenergy E i g := by
  rw [energy, lenergy, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ by positivity]
  exact Finset.sum_congr rfl fun j _ ↦ ofReal_integral_eq_lintegral_ofReal
    (integrableOn_energy hA hg j) (ae_of_all _ fun _ ↦ by positivity)

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The local step in all the charts. -/
private theorem exists_local_approx (hA : 𝒜.IsAdapted E i) (hg : E.IsSmoothSection g)
    {K η : ℝ} (hK : 0 < K) (hη : 0 < η)
    (hL : ∀ j, ∀ z ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ), ∀ v,
      K * ‖v‖ ^ 2 ≤ levi (E.φ (i j) ∘ (𝒜.e j).symm) z v) :
    ∃ h : Fin 𝒜.N → Cn n → ℂ, (∀ l, Differentiable ℂ (h l)) ∧
      ∑ l, 𝒜.localError E i g h l ≤
        ENNReal.ofReal (K⁻¹ * (𝒜.energy E i g + 𝒜.N * η)) := by
  have hρ := 𝒜.ρ_pos
  have hloc : ∀ l, ∃ h : Cn n → ℂ, Differentiable ℂ h ∧
      ∫⁻ z in ball (𝒜.c l) (2 * 𝒜.ρ), ENNReal.ofReal
        (‖g (i l) ((𝒜.e l).symm z) - h z‖ ^ 2 * Real.exp (-E.φ (i l) ((𝒜.e l).symm z))) ≤
      ENNReal.ofReal (K⁻¹ * ((∫ z in ball (𝒜.c l) (3 * 𝒜.ρ),
        ‖conjWirtingerDeriv (g (i l) ∘ (𝒜.e l).symm) z‖ ^ 2 *
          Real.exp (-E.φ (i l) ((𝒜.e l).symm z))) + η)) := by
    intro l
    have h4 := hA.closedBall_subset_coord l (le_refl (4 * 𝒜.ρ))
    have hW := 𝒜.isOpen_coord (E.isOpen_U (i l)) l
    set v := volume.real (ball (𝒜.c l) (3 * 𝒜.ρ))
    have hv : 0 < v := ENNReal.toReal_pos (measure_ball_pos volume _ (by positivity)).ne'
      measure_ball_lt_top.ne
    have hgs := 𝒜.contDiffOn_comp_symm (hg.1 (i l)) l
    have hφs := 𝒜.contDiffOn_comp_symm (E.contMDiffOn_φ (i l)) l
    obtain ⟨h, hh, hest⟩ := exists_holomorphic_near hρ hK (div_pos hη hv) hW h4 hφs (hL l) hgs
    refine ⟨h, hh, ?_⟩
    have h2 : closedBall (𝒜.c l) (2 * 𝒜.ρ) ⊆ closedBall (𝒜.c l) (4 * 𝒜.ρ) :=
      closedBall_subset_closedBall (by linarith)
    have hint : IntegrableOn (fun z ↦ ‖g (i l) ((𝒜.e l).symm z) - h z‖ ^ 2 *
        Real.exp (-E.φ (i l) ((𝒜.e l).symm z))) (ball (𝒜.c l) (2 * 𝒜.ρ)) := by
      refine (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) ?_).mono_set
        ball_subset_closedBall
      refine (((hgs.continuousOn.mono (h2.trans h4)).sub
        hh.continuous.continuousOn).norm.pow 2).mul ?_
      exact Real.continuous_exp.comp_continuousOn (hφs.continuousOn.mono (h2.trans h4)).neg
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal (hest.trans (le_of_eq ?_))
    rw [integral_add (by exact integrableOn_energy hA hg l)
      (integrableOn_const measure_ball_lt_top.ne), setIntegral_const, smul_eq_mul,
      mul_div_cancel₀ _ hv.ne']
    rfl
  choose h hh hest using hloc
  refine ⟨h, hh, (Finset.sum_le_sum fun l _ ↦ hest l).trans (le_of_eq ?_)⟩
  have h0 : ∀ l : Fin 𝒜.N, 0 ≤ ∫ z in ball (𝒜.c l) (3 * 𝒜.ρ),
      ‖conjWirtingerDeriv (g (i l) ∘ (𝒜.e l).symm) z‖ ^ 2 *
        Real.exp (-E.φ (i l) ((𝒜.e l).symm z)) := fun l ↦ integral_nonneg fun _ ↦ by positivity
  rw [← ENNReal.ofReal_sum_of_nonneg fun l _ ↦ mul_nonneg (inv_nonneg.2 hK.le)
    (add_nonneg (h0 l) hη.le), ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, energy]

/-- The data of the iteration: sections `G m` and local approximants `H m`. -/
private structure Iteration (P : 𝒜.Partition) (i : Fin 𝒜.N → E.ι) (g : E.ι → X → ℂ)
    (K : ℝ) where
  G : ℕ → E.ι → X → ℂ
  H : ℕ → Fin 𝒜.N → Cn n → ℂ
  zero : G 0 = g
  succ : ∀ m, G (m + 1) = 𝒜.glue E i P (H m)
  smooth : ∀ m, E.IsSmoothSection (G m)
  holo : ∀ m l, Differentiable ℂ (H m l)
  error : ∀ m, ∑ l, 𝒜.localError E i (G m) (H m) l ≤
    ENNReal.ofReal (2 * 𝒜.energy E i g * (1 / 2) ^ m / K)

/-- If `K` is large the iteration can be carried out: the energies decay geometrically. -/
private theorem nonempty_iteration (P : 𝒜.Partition) (hA : 𝒜.IsAdapted E i)
    (hg : E.IsSmoothSection g) (h0 : 0 < 𝒜.energy E i g) {M K : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ j l, ∀ z ∈ closedBall (𝒜.c j) (3 * 𝒜.ρ),
      ‖conjWirtingerDeriv (fun w ↦ (P.χ l ((𝒜.e j).symm w) : ℂ)) z‖ ≤ M)
    (hK : 0 < K) (hKM : 8 * ((𝒜.N : ℝ) ^ 2 * M ^ 2 * 𝒜.A ^ 2) ≤ K)
    (hL : ∀ j, ∀ z ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ), ∀ v,
      K * ‖v‖ ^ 2 ≤ levi (E.φ (i j) ∘ (𝒜.e j).symm) z v) :
    Nonempty (Iteration P i g K) := by
  set E₀ := 𝒜.energy E i g
  set η : ℕ → ℝ := fun m ↦ E₀ * (1 / 2) ^ m / (𝒜.N + 1) with hη
  have hη0 : ∀ m, 0 < η m := fun m ↦ by positivity
  have hstep : ∀ (m : ℕ) (f : {f // E.IsSmoothSection f}), ∃ h : Fin 𝒜.N → Cn n → ℂ,
      (∀ l, Differentiable ℂ (h l)) ∧ ∑ l, 𝒜.localError E i f.val h l ≤
        ENNReal.ofReal (K⁻¹ * (𝒜.energy E i f.val + 𝒜.N * η m)) := fun m f ↦
    exists_local_approx hA f.property hK (hη0 m) hL
  choose Φ hΦh hΦ using hstep
  have hsm : ∀ m f, E.IsSmoothSection (𝒜.glue E i P (Φ m f)) := fun m f ↦
    ⟨contMDiffOn_glue P _ hA (hΦh m f), glue_eq_mul P _ hA⟩
  let G : ℕ → {f // E.IsSmoothSection f} :=
    Nat.rec ⟨g, hg⟩ fun m f ↦ ⟨𝒜.glue E i P (Φ m f), hsm m f⟩
  have hbound : ∀ m, 𝒜.energy E i (G m).val ≤ E₀ * (1 / 2) ^ m →
      K⁻¹ * (𝒜.energy E i (G m).val + 𝒜.N * η m) ≤ 2 * E₀ * (1 / 2) ^ m / K := fun m hm ↦ by
    have hN : (𝒜.N : ℝ) * η m ≤ E₀ * (1 / 2) ^ m := by
      rw [hη]
      simp only
      rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm (E₀ * _)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith) hK.le
  have hen : ∀ m, 𝒜.energy E i (G m).val ≤ E₀ * (1 / 2) ^ m := fun m ↦ by
    induction m with
    | zero => simp [G, E₀]
    | succ m ih =>
      set C₁ := (𝒜.N : ℝ) ^ 2 * M ^ 2 * 𝒜.A ^ 2 with hC₁
      have hC0 : 0 ≤ C₁ := by positivity
      have hA0 : 0 ≤ 𝒜.A := zero_le_one.trans 𝒜.one_le_A
      have h1 := lenergy_glue_le P (Φ m (G m)) hA (G m).property.1
        (isCompatible_of_isSmoothSection (G m).property) (hΦh m (G m)) hM0 hM
      have h2 := h1.trans (mul_le_mul_right ((hΦ m (G m)).trans
        (ENNReal.ofReal_le_ofReal (hbound m ih))) _)
      have hcast : (𝒜.N : ℝ≥0∞) ^ 2 * ENNReal.ofReal (M ^ 2) * ENNReal.ofReal 𝒜.A ^ 2 =
          ENNReal.ofReal C₁ := by
        rw [hC₁, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow hA0]
      rw [hcast, ← ENNReal.ofReal_mul hC0, ← ofReal_energy hA (hsm m (G m))] at h2
      have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
      refine h3.trans ?_
      rw [mul_div_assoc', div_le_iff₀ hK, pow_succ]
      have h4 := mul_le_mul_of_nonneg_right hKM
        (show 0 ≤ E₀ * (1 / 2) ^ m by positivity)
      linarith [mul_nonneg hK.le (show 0 ≤ E₀ * (1 / 2) ^ m by positivity)]
  exact ⟨{
    G := fun m ↦ (G m).val
    H := fun m ↦ Φ m (G m)
    zero := rfl
    succ := fun _ ↦ rfl
    smooth := fun m ↦ (G m).property
    holo := fun m ↦ hΦh m (G m)
    error := fun m ↦ (hΦ m (G m)).trans (ENNReal.ofReal_le_ofReal (hbound m (hen m))) }⟩

namespace Iteration

variable {P : 𝒜.Partition} {K : ℝ}

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- Each term `G m` of the iteration is a compatible family. -/
private theorem compatible (J : Iteration P i g K) (m : ℕ) : E.IsCompatible (J.G m) :=
  isCompatible_of_isSmoothSection (J.smooth m)

/-- The distance between two consecutive sections of the iteration. -/
private theorem lintegral_succ_sub_le (J : Iteration P i g K) (hA : 𝒜.IsAdapted E i) (m : ℕ) :
    ∫⁻ x, ENNReal.ofReal (‖E.val (J.G (m + 1) - J.G m) x‖ ^ 2) ∂V ≤
      ENNReal.ofReal (2 * 𝒜.N * 𝒜.A * 𝒜.energy E i g * (1 / 2) ^ m / K) := by
  have hA0 : 0 ≤ 𝒜.A := zero_le_one.trans 𝒜.one_le_A
  rw [J.succ m]
  refine (lintegral_glue_sub_le P (J.H m) hA (J.compatible m) (J.holo m)).trans ?_
  refine (mul_le_mul_right (mul_le_mul_right (J.error m) _) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hA0,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/-- The distance of the sections of the iteration to `g`. -/
private theorem lintegral_sub_le (J : Iteration P i g K) (hA : 𝒜.IsAdapted E i)
    (hK : 0 < K) (m : ℕ) :
    ∫⁻ x, ENNReal.ofReal (‖E.val (g - J.G m) x‖ ^ 2) ∂V ≤
      ENNReal.ofReal (24 * 𝒜.N * 𝒜.A * 𝒜.energy E i g / K) := by
  have hA0 : 0 ≤ 𝒜.A := zero_le_one.trans 𝒜.one_le_A
  have hE : 0 ≤ 𝒜.energy E i g := energy_nonneg
  set d : ℕ → X → ℝ := fun k x ↦ ‖E.val (J.G (k + 1) - J.G k) x‖
  set c : ℝ := 2 * 𝒜.N * 𝒜.A * 𝒜.energy E i g / K with hc
  have hc0 : 0 ≤ c := by positivity
  have hsum : ∀ x, ‖E.val (g - J.G m) x‖ ^ 2 ≤
      4 * ∑ k ∈ Finset.range m, d k x ^ 2 * (4 / 3) ^ k := fun x ↦ by
    have h1 : ‖E.val (g - J.G m) x‖ ≤ ∑ k ∈ Finset.range m, d k x := by
      have htel : E.val (g - J.G m) x =
          -∑ k ∈ Finset.range m, E.val (J.G (k + 1) - J.G k) x := by
        simp only [E.val_sub]
        rw [Finset.sum_range_sub fun k ↦ E.val (J.G k) x, J.zero, neg_sub]
      rw [htel, norm_neg]
      exact norm_sum_le _ _
    have h2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range m)
      (r := fun k ↦ d k x) (f := fun k ↦ (3 / 4 : ℝ) ^ k)
      (g := fun k ↦ d k x ^ 2 * (4 / 3) ^ k) (fun _ _ ↦ by positivity)
      (fun _ _ ↦ by positivity) fun k _ ↦ by
        rw [mul_left_comm, ← mul_pow, show (3 / 4 : ℝ) * (4 / 3) = 1 by norm_num, one_pow,
          mul_one]
    have h3 : ∑ k ∈ Finset.range m, (3 / 4 : ℝ) ^ k ≤ 4 := by
      have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) (x := (3 / 4 : ℝ))
        (by norm_num) (by norm_num)
      rw [← Finset.range_eq_Ico] at h
      exact h.trans (by norm_num)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans ?_)
    exact mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hmeas : ∀ k, Measurable fun x ↦ ENNReal.ofReal (d k x ^ 2) := fun k ↦
    ((E.continuous_norm_val ((J.compatible (k + 1)).sub
      (J.compatible k))).measurable.pow_const 2).ennreal_ofReal
  have hterm : ∀ k, ∫⁻ x, ENNReal.ofReal (d k x ^ 2) * ENNReal.ofReal ((4 / 3) ^ k) ∂V ≤
      ENNReal.ofReal (c * (2 / 3) ^ k) := fun k ↦ by
    rw [lintegral_mul_const _ (hmeas k)]
    refine (mul_le_mul_left (J.lintegral_succ_sub_le hA k) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), show (2 / 3 : ℝ) = 1 / 2 * (4 / 3) by norm_num,
      mul_pow, hc]
    congr 1
    ring
  have hgeo : ∑ k ∈ Finset.range m, c * (2 / 3 : ℝ) ^ k ≤ c * 3 := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) (x := (2 / 3 : ℝ))
      (by norm_num) (by norm_num)
    rw [← Finset.range_eq_Ico] at h
    exact h.trans (by norm_num)
  refine (lintegral_mono (g := fun x ↦ ENNReal.ofReal 4 * ∑ k ∈ Finset.range m,
    ENNReal.ofReal (d k x ^ 2) * ENNReal.ofReal ((4 / 3) ^ k)) fun x ↦ ?_).trans ?_
  · refine (ENNReal.ofReal_le_ofReal (hsum x)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg
      fun _ _ ↦ by positivity]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ ENNReal.ofReal_mul (sq_nonneg _))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ fun k _ ↦ (hmeas k).mul_const _]
  refine (mul_le_mul_right (Finset.sum_le_sum fun k _ ↦ hterm k) _).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hgeo (by norm_num)).trans
    (le_of_eq ?_))
  rw [hc]
  ring

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The integrand of the local error is measurable. -/
private theorem aemeasurable_error (hA : 𝒜.IsAdapted E i) {f : E.ι → X → ℂ}
    (hf : E.IsSmoothSection f) {h : Cn n → ℂ} (hh : Continuous h) (l : Fin 𝒜.N) :
    AEMeasurable (fun z ↦ ENNReal.ofReal (‖f (i l) ((𝒜.e l).symm z) - h z‖ ^ 2 *
      Real.exp (-E.φ (i l) ((𝒜.e l).symm z))))
      (volume.restrict (ball (𝒜.c l) (2 * 𝒜.ρ))) := by
  have hsub := (ball_subset_closedBall (x := 𝒜.c l) (ε := 2 * 𝒜.ρ)).trans
    (hA.closedBall_subset_coord l (by linarith [𝒜.ρ_pos]))
  refine (ContinuousOn.aemeasurable ?_ measurableSet_ball).ennreal_ofReal
  refine ((((𝒜.contDiffOn_comp_symm (hf.1 (i l)) l).continuousOn.mono hsub).sub
    hh.continuousOn).norm.pow 2).mul ?_
  exact Real.continuous_exp.comp_continuousOn
    ((𝒜.contDiffOn_comp_symm (E.contMDiffOn_φ (i l)) l).continuousOn.mono hsub).neg

/-- The local approximants of consecutive steps are close in `L²`, in the weighted norm. -/
private theorem lintegral_diff_weighted_le (J : Iteration P i g K) (hA : 𝒜.IsAdapted E i)
    (hK : 0 < K)
    (l : Fin 𝒜.N) (m : ℕ) :
    ∫⁻ z in ball (𝒜.c l) (2 * 𝒜.ρ), ENNReal.ofReal
      (‖J.H (m + 1) l z - J.H m l z‖ ^ 2 * Real.exp (-E.φ (i l) ((𝒜.e l).symm z))) ≤
      ENNReal.ofReal ((9 + 6 * 𝒜.N * 𝒜.A ^ 2) * 𝒜.energy E i g / K * (1 / 2) ^ m) := by
  have hρ := 𝒜.ρ_pos
  have hA0 : 0 ≤ 𝒜.A := zero_le_one.trans 𝒜.one_le_A
  have hE : 0 ≤ 𝒜.energy E i g := energy_nonneg
  set F : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖E.val (J.G (m + 1) - J.G m) x‖ ^ 2)
  have hF : Measurable F := ((E.continuous_norm_val ((J.compatible (m + 1)).sub
    (J.compatible m))).measurable.pow_const 2).ennreal_ofReal
  set Q : ℕ → Cn n → ℝ≥0∞ := fun k z ↦ ENNReal.ofReal
    (‖J.G k (i l) ((𝒜.e l).symm z) - J.H k l z‖ ^ 2 *
      Real.exp (-E.φ (i l) ((𝒜.e l).symm z)))
  have hQm : ∀ k, AEMeasurable (Q k) (volume.restrict (ball (𝒜.c l) (2 * 𝒜.ρ))) := fun k ↦
    aemeasurable_error hA (J.smooth k) (J.holo k l).continuous l
  have hQ : ∀ k, ∫⁻ z in ball (𝒜.c l) (2 * 𝒜.ρ), Q k z ≤
      ENNReal.ofReal (2 * 𝒜.energy E i g * (1 / 2) ^ k / K) := fun k ↦
    (Finset.single_le_sum (f := fun l ↦ 𝒜.localError E i (J.G k) (J.H k) l)
      (fun _ _ ↦ zero_le) (Finset.mem_univ l)).trans (J.error k)
  have hmid : ∫⁻ z in ball (𝒜.c l) (2 * 𝒜.ρ), F ((𝒜.e l).symm z) ≤ ENNReal.ofReal
      (𝒜.A * (2 * 𝒜.N * 𝒜.A * 𝒜.energy E i g * (1 / 2) ^ m / K)) := by
    refine (𝒜.setLIntegral_coord_le l measurableSet_ball
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hF).trans ?_
    rw [ENNReal.ofReal_mul hA0]
    exact mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans
      (J.lintegral_succ_sub_le hA m)) _
  have hpt : ∀ z ∈ ball (𝒜.c l) (2 * 𝒜.ρ), ENNReal.ofReal
      (‖J.H (m + 1) l z - J.H m l z‖ ^ 2 * Real.exp (-E.φ (i l) ((𝒜.e l).symm z))) ≤
      3 * (Q (m + 1) z + F ((𝒜.e l).symm z) + Q m z) := fun z hz ↦ by
    have hzU : (𝒜.e l).symm z ∈ E.U (i l) := (hA.closedBall_subset_coord l
      (show 2 * 𝒜.ρ ≤ 4 * 𝒜.ρ by linarith) (ball_subset_closedBall hz)).2
    simp only [F, Q]
    rw [E.norm_val_sq ((J.compatible (m + 1)).sub (J.compatible m)) hzU,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← add_mul, ← add_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    set a := J.G (m + 1) (i l) ((𝒜.e l).symm z)
    set b := J.G m (i l) ((𝒜.e l).symm z)
    have h3 : ‖J.H (m + 1) l z - J.H m l z‖ ≤
        ‖a - J.H (m + 1) l z‖ + ‖a - b‖ + ‖b - J.H m l z‖ := by
      have h : J.H (m + 1) l z - J.H m l z =
          -(a - J.H (m + 1) l z) + (a - b) + (b - J.H m l z) := by ring
      rw [h]
      refine (norm_add₃_le).trans_eq ?_
      rw [norm_neg]
    change _ ≤ 3 * (‖a - J.H (m + 1) l z‖ ^ 2 + ‖a - b‖ ^ 2 + ‖b - J.H m l z‖ ^ 2)
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
    nlinarith [sq_nonneg (‖a - J.H (m + 1) l z‖ - ‖a - b‖),
      sq_nonneg (‖a - b‖ - ‖b - J.H m l z‖),
      sq_nonneg (‖a - J.H (m + 1) l z‖ - ‖b - J.H m l z‖)]
  have hFm : AEMeasurable (fun z ↦ F ((𝒜.e l).symm z))
      (volume.restrict (ball (𝒜.c l) (2 * 𝒜.ρ))) :=
    hF.comp_aemeasurable (((𝒜.e l).continuousOn_symm.mono (ball_subset_closedBall.trans
      (𝒜.closedBall_subset_target l (by linarith)))).aemeasurable measurableSet_ball)
  refine (setLIntegral_mono' measurableSet_ball hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left' ((hQm _).fun_add hFm),
    lintegral_add_left' (hQm _)]
  refine (mul_le_mul_right (add_le_add (add_le_add (hQ (m + 1)) hmid) (hQ m)) _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [pow_succ]
  ring

/-- The local approximants converge, and the limits are holomorphic. -/
private theorem exists_limit (J : Iteration P i g K) (hA : 𝒜.IsAdapted E i) (hK : 0 < K)
    (l : Fin 𝒜.N) :
    ∃ h : Cn n → ℂ, DifferentiableOn ℂ h (ball (𝒜.c l) (7 * 𝒜.ρ / 4)) ∧
      ∀ z ∈ ball (𝒜.c l) (7 * 𝒜.ρ / 4), Tendsto (fun m ↦ J.H m l z) atTop (𝓝 (h z)) := by
  have hρ := 𝒜.ρ_pos
  have hE : 0 ≤ 𝒜.energy E i g := energy_nonneg
  set w : Cn n → ℝ := fun z ↦ Real.exp (-E.φ (i l) ((𝒜.e l).symm z))
  have hw : ContinuousOn w (closedBall (𝒜.c l) (2 * 𝒜.ρ)) :=
    Real.continuous_exp.comp_continuousOn
      ((𝒜.contDiffOn_comp_symm (E.contMDiffOn_φ (i l)) l).continuousOn.mono
        (hA.closedBall_subset_coord l (by linarith))).neg
  obtain ⟨z₀, -, hmin⟩ := (isCompact_closedBall (𝒜.c l) (2 * 𝒜.ρ)).exists_isMinOn
    (nonempty_closedBall.2 (by positivity)) hw
  have hδ : 0 < w z₀ := Real.exp_pos _
  set B := (9 + 6 * 𝒜.N * 𝒜.A ^ 2) * 𝒜.energy E i g / K
  have hB : 0 ≤ B := by positivity
  refine exists_holomorphic_limit (B := (w z₀)⁻¹ * B) hρ (mul_nonneg (inv_nonneg.2 hδ.le) hB)
    (fun m ↦ J.holo m l)
    fun m ↦ ?_
  refine (setLIntegral_mono' (g := fun z ↦ ENNReal.ofReal (w z₀)⁻¹ * ENNReal.ofReal
    (‖J.H (m + 1) l z - J.H m l z‖ ^ 2 * w z)) measurableSet_ball fun z hz ↦ ?_).trans ?_
  · rw [← ENNReal.ofReal_mul (inv_nonneg.2 hδ.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_inv_mul_iff₀ hδ, mul_comm]
    exact mul_le_mul_of_nonneg_left (hmin (ball_subset_closedBall hz)) (sq_nonneg _)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc,
    ENNReal.ofReal_mul (inv_nonneg.2 hδ.le)]
  exact mul_le_mul_right (J.lintegral_diff_weighted_le hA hK l m) _

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- The functions glued from the limits of the local approximants are compatible. -/
private theorem isCompatible_glue_limit (P : 𝒜.Partition) (hA : 𝒜.IsAdapted E i)
    {h : Fin 𝒜.N → Cn n → ℂ}
    (hd : ∀ l, ContinuousOn (h l) (ball (𝒜.c l) (7 * 𝒜.ρ / 4))) :
    E.IsCompatible (𝒜.glue E i P h) := by
  refine ⟨fun a x hx ↦ ContinuousAt.continuousWithinAt ?_, glue_eq_mul P h hA⟩
  refine tendsto_finsetSum _ fun l _ ↦ ?_
  change ContinuousAt (fun y ↦ P.χ l y • (E.g a (i l) y * h l (𝒜.e l y))) x
  by_cases hl : x ∈ tsupport (P.χ l)
  · have hxc := P.tsupport_subset l hl
    have hxl : x ∈ E.U (i l) := hA.core_subset l hxc
    have hxs := (𝒜.mem_core hxc).1
    have hball : 𝒜.e l x ∈ ball (𝒜.c l) (7 * 𝒜.ρ / 4) :=
      closedBall_subset_ball (by linarith [𝒜.ρ_pos]) (𝒜.mem_core hxc).2
    have hg : ContinuousAt (E.g a (i l)) x :=
      ((E.mdifferentiableOn_g a (i l)).continuousOn).continuousAt
        (((E.isOpen_U a).inter (E.isOpen_U _)).mem_nhds ⟨hx, hxl⟩)
    exact (P.smooth l).continuous.continuousAt.smul (hg.mul
      (ContinuousAt.comp (g := h l) ((hd l).continuousAt (isOpen_ball.mem_nhds hball))
        ((𝒜.e l).continuousAt hxs)))
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hl] with y hy
    simp only [hy, Pi.zero_apply, zero_smul]

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The limit of the local approximants is the value of the glued limit. -/
private theorem glue_limit_eq (J : Iteration P i g K) (hA : 𝒜.IsAdapted E i)
    {h : Fin 𝒜.N → Cn n → ℂ}
    (hd : ∀ l, ContinuousOn (h l) (ball (𝒜.c l) (7 * 𝒜.ρ / 4)))
    (ht : ∀ l, ∀ z ∈ ball (𝒜.c l) (7 * 𝒜.ρ / 4), Tendsto (fun m ↦ J.H m l z) atTop (𝓝 (h l z)))
    (hG : ∀ a x, Tendsto (fun m ↦ J.G m a x) atTop (𝓝 (𝒜.glue E i P h a x)))
    (l : Fin 𝒜.N) : EqOn (𝒜.glue E i P h (i l) ∘ (𝒜.e l).symm) (h l)
      (ball (𝒜.c l) (3 * 𝒜.ρ / 2)) := by
  have hρ := 𝒜.ρ_pos
  set S := 𝒜.glue E i P h
  set w : Cn n → ℝ := fun z ↦ Real.exp (-E.φ (i l) ((𝒜.e l).symm z))
  set B := ball (𝒜.c l) (3 * 𝒜.ρ / 2)
  have hB2 : B ⊆ ball (𝒜.c l) (2 * 𝒜.ρ) := ball_subset_ball (by linarith)
  have hB7 : B ⊆ ball (𝒜.c l) (7 * 𝒜.ρ / 4) := ball_subset_ball (by linarith)
  have hcoord : B ⊆ (𝒜.e l).target ∩ (𝒜.e l).symm ⁻¹' E.U (i l) :=
    ball_subset_closedBall.trans (hA.closedBall_subset_coord l (by linarith))
  set F : ℕ → Cn n → ℝ≥0∞ := fun m z ↦ ENNReal.ofReal
    (‖J.G m (i l) ((𝒜.e l).symm z) - J.H m l z‖ ^ 2 * w z)
  have hFm : ∀ m, AEMeasurable (F m) (volume.restrict B) := fun m ↦
    (aemeasurable_error hA (J.smooth m) (J.holo m l).continuous l).mono_measure
      (Measure.restrict_mono hB2 le_rfl)
  have hlim : ∀ z ∈ B, Tendsto (fun m ↦ F m z) atTop
      (𝓝 (ENNReal.ofReal (‖S (i l) ((𝒜.e l).symm z) - h l z‖ ^ 2 * w z))) := fun z hz ↦
    ENNReal.tendsto_ofReal ((((hG _ _).sub (ht l z (hB7 hz))).norm.pow 2).mul_const _)
  have hsmall : Tendsto (fun m ↦ ∫⁻ z in B, F m z) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal
        (2 * 𝒜.energy E i g * (1 / 2) ^ m / K)) atTop (𝓝 0) := by
      have h1 := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (2 * 𝒜.energy E i g)).div_const K)
      simpa using ENNReal.tendsto_ofReal h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
      fun m ↦ (lintegral_mono_set hB2).trans ?_
    exact (Finset.single_le_sum (f := fun l ↦ 𝒜.localError E i (J.G m) (J.H m) l)
      (fun _ _ ↦ zero_le) (Finset.mem_univ l)).trans (J.error m)
  have hzero : ∫⁻ z in B, ENNReal.ofReal
      (‖S (i l) ((𝒜.e l).symm z) - h l z‖ ^ 2 * w z) = 0 := by
    refine le_antisymm ?_ zero_le
    rw [← hsmall.liminf_eq]
    refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_))
      (lintegral_liminf_le' hFm)
    exact (hlim z hz).liminf_eq.symm
  have hScont : ContinuousOn (S (i l) ∘ (𝒜.e l).symm) B :=
    ((isCompatible_glue_limit P hA hd).continuousOn (i l)).comp
      ((𝒜.e l).continuousOn_symm.mono (hcoord.trans inter_subset_left)) fun z hz ↦ (hcoord hz).2
  have hmeas : AEMeasurable (fun z ↦ ENNReal.ofReal
      (‖S (i l) ((𝒜.e l).symm z) - h l z‖ ^ 2 * w z)) (volume.restrict B) := by
    refine (ContinuousOn.aemeasurable ?_ measurableSet_ball).ennreal_ofReal
    refine ((hScont.sub ((hd l).mono hB7)).norm.pow 2).mul ?_
    exact Real.continuous_exp.comp_continuousOn
      ((𝒜.contDiffOn_comp_symm (E.contMDiffOn_φ (i l)) l).continuousOn.mono hcoord).neg
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_ball hScont ((hd l).mono hB7)
  filter_upwards [(lintegral_eq_zero_iff' hmeas).1 hzero] with z hz
  have h0 := ENNReal.ofReal_eq_zero.1 hz
  have h1 : ‖S (i l) ((𝒜.e l).symm z) - h l z‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_left h0 (Real.exp_pos _)) (sq_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))

/-- The limit of the iteration is a holomorphic section near `g`. -/
private theorem exists_section (J : Iteration P i g K) (hA : 𝒜.IsAdapted E i)
    (hg : E.IsSmoothSection g) (hK : 0 < K) :
    ∃ s ∈ E.sections, ∫⁻ x, ENNReal.ofReal (‖E.val (g - s) x‖ ^ 2) ∂V ≤
      ENNReal.ofReal (24 * 𝒜.N * 𝒜.A * 𝒜.energy E i g / K) := by
  have hρ := 𝒜.ρ_pos
  choose h hd ht using J.exists_limit hA hK
  have hc : ∀ l, ContinuousOn (h l) (ball (𝒜.c l) (7 * 𝒜.ρ / 4)) := fun l ↦ (hd l).continuousOn
  set S := 𝒜.glue E i P h
  have hS : E.IsCompatible S := isCompatible_glue_limit P hA hc
  have hG : ∀ a x, Tendsto (fun m ↦ J.G m a x) atTop (𝓝 (S a x)) := fun a x ↦ by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    simp only [J.succ]
    refine tendsto_finsetSum _ fun l _ ↦ ?_
    by_cases hl : x ∈ tsupport (P.χ l)
    · have hxc := P.tsupport_subset l hl
      exact ((ht l _ (closedBall_subset_ball (by linarith)
        (𝒜.mem_core hxc).2)).const_mul _).const_smul _
    · simp only [image_eq_zero_of_notMem_tsupport hl, zero_smul, tendsto_const_nhds]
  have hsec : (fun a ↦ (E.U a).indicator (S a)) ∈ E.sections := by
    refine indicator_mem_sections hA hS fun l ↦ ?_
    refine ((hd l).mono (ball_subset_ball (by linarith))).congr ?_
    exact (J.glue_limit_eq hA hc ht hG l).mono (ball_subset_ball (by linarith))
  refine ⟨_, hsec, ?_⟩
  have hval : ∀ x, E.val (g - fun a ↦ (E.U a).indicator (S a)) x = E.val (g - S) x := fun x ↦ by
    have hx : x ∈ E.U (E.idx x) := (E.exists_mem_U x).choose_spec
    simp only [HermitianLineBundle.val, Pi.sub_apply, indicator_of_mem hx]
  have hlim : ∀ x, Tendsto (fun m ↦ ENNReal.ofReal (‖E.val (g - J.G m) x‖ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (‖E.val (g - S) x‖ ^ 2))) := fun x ↦
    ENNReal.tendsto_ofReal (((((tendsto_const_nhds.sub (hG _ _)).mul_const _).norm).pow 2))
  have hm : ∀ m, Measurable fun x ↦ ENNReal.ofReal (‖E.val (g - J.G m) x‖ ^ 2) := fun m ↦
    ((E.continuous_norm_val ((isCompatible_of_isSmoothSection hg).sub
      (J.compatible m))).measurable.pow_const 2).ennreal_ofReal
  simp only [hval]
  rw [lintegral_congr fun x ↦ (hlim x).liminf_eq.symm]
  refine (lintegral_liminf_le hm).trans ?_
  exact liminf_le_of_frequently_le'
    (Frequently.of_forall fun m ↦ J.lintegral_sub_le hA hK m)

end Iteration

omit [BorelSpace X] in
/-- A smooth section of energy `0` is holomorphic. -/
private theorem exists_section_of_energy_eq_zero (hA : 𝒜.IsAdapted E i)
    (hg : E.IsSmoothSection g) (h0 : 𝒜.energy E i g = 0) :
    ∃ s ∈ E.sections, ∀ x, E.val (g - s) x = 0 := by
  have hρ := 𝒜.ρ_pos
  refine ⟨_, indicator_mem_sections hA (isCompatible_of_isSmoothSection hg) fun j ↦ ?_,
    fun x ↦ ?_⟩
  swap
  · have hx : x ∈ E.U (E.idx x) := (E.exists_mem_U x).choose_spec
    simp only [HermitianLineBundle.val, Pi.sub_apply, indicator_of_mem hx, sub_self, zero_mul]
  have hsub := hA.closedBall_subset_coord j (show 3 * 𝒜.ρ ≤ 4 * 𝒜.ρ by linarith)
  have hW := 𝒜.isOpen_coord (E.isOpen_U (i j)) j
  have hgs := 𝒜.contDiffOn_comp_symm (hg.1 (i j)) j
  set f : Cn n → ℝ := fun z ↦ ‖conjWirtingerDeriv (g (i j) ∘ (𝒜.e j).symm) z‖ ^ 2 *
    Real.exp (-E.φ (i j) ((𝒜.e j).symm z))
  have hfc : ContinuousOn f (ball (𝒜.c j) (3 * 𝒜.ρ)) := by
    refine ((((continuousOn_conjWirtingerDeriv hW hgs).norm.pow 2).mul ?_).mono
      (ball_subset_closedBall.trans hsub))
    exact Real.continuous_exp.comp_continuousOn
      (𝒜.contDiffOn_comp_symm (E.contMDiffOn_φ (i j)) j).continuousOn.neg
  have hint : ∫ z in ball (𝒜.c j) (3 * 𝒜.ρ), f z = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity).1
      h0 j (Finset.mem_univ j)
  have hf0 : EqOn f 0 (ball (𝒜.c j) (3 * 𝒜.ρ)) :=
    Measure.eqOn_open_of_ae_eq (μ := volume)
      ((integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity)
        (integrableOn_energy hA hg j)).1 hint) isOpen_ball hfc continuousOn_const
  intro z hz
  have hz3 : z ∈ ball (𝒜.c j) (3 * 𝒜.ρ) := ball_subset_ball (by linarith) hz
  have hzW := hsub (ball_subset_closedBall hz3)
  have hd : DifferentiableAt ℝ (g (i j) ∘ (𝒜.e j).symm) z :=
    (hgs.contDiffAt (hW.mem_nhds hzW)).differentiableAt (by simp)
  refine ((differentiableAt_iff_conjWirtingerDeriv_eq_zero hd).2 ?_).differentiableWithinAt
  have h1 := (mul_eq_zero.1 (hf0 hz3)).resolve_right (Real.exp_ne_zero _)
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)

end Proof

/-- **The gluing theorem.** -/
theorem exists_section_near [IsManifold 𝓘(ℂ, Cn n) ∞ X] [BorelSpace X]
    (𝒜 : GoodAtlas n X V) :
    ∃ C K₀ : ℝ, 0 < C ∧ 0 < K₀ ∧ ∀ (E : HermitianLineBundle n X) (i : Fin 𝒜.N → E.ι),
      (∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ E.U (i j)) → ∀ K ≥ K₀,
        (∀ j, ∀ z ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ), ∀ v,
          K * ‖v‖ ^ 2 ≤ levi (E.φ (i j) ∘ (𝒜.e j).symm) z v) →
        ∀ g : E.ι → X → ℂ, E.IsSmoothSection g → ∃ s ∈ E.sections,
          ∫ x, ‖E.val (g - s) x‖ ^ 2 ∂V ≤ C / K * 𝒜.energy E i g := by
  obtain ⟨hR⟩ : Nonempty (IsManifold 𝓘(ℝ, Cn n) ∞ X) :=
    ⟨(inferInstance : IsManifold 𝓘(ℂ, Cn n) ∞ X).restrictScalars_of_ne_zero ∞ (by simp)⟩
  obtain ⟨P⟩ := 𝒜.nonempty_partition
  obtain ⟨M, hM0, hM⟩ := exists_bound_dbar_partition P
  have hA0 : 0 ≤ 𝒜.A := zero_le_one.trans 𝒜.one_le_A
  set C₁ : ℝ := (𝒜.N : ℝ) ^ 2 * M ^ 2 * 𝒜.A ^ 2
  refine ⟨24 * 𝒜.N * 𝒜.A + 1, 8 * C₁ + 1, by positivity, by positivity,
    fun E i hA K hK hL g hg ↦ ?_⟩
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hE : 0 ≤ 𝒜.energy E i g := energy_nonneg
  have hC : 0 ≤ (24 * 𝒜.N * 𝒜.A + 1) / K * 𝒜.energy E i g := by positivity
  rcases hE.eq_or_lt with h0 | h0
  · obtain ⟨s, hs, hs0⟩ := exists_section_of_energy_eq_zero hA hg h0.symm
    exact ⟨s, hs, by simpa [hs0] using hC⟩
  obtain ⟨J⟩ := nonempty_iteration P hA hg h0 hM0 hM hK0
    (show 8 * C₁ ≤ K by linarith) hL
  obtain ⟨s, hs, hbound⟩ := J.exists_section hA hg hK0
  refine ⟨s, hs, ?_⟩
  have hcomp : E.IsCompatible (g - s) := (isCompatible_of_isSmoothSection hg).sub
    ⟨fun a ↦ (hs.1 a).continuousOn, hs.2.1⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    ((E.continuous_norm_val hcomp).pow 2).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hC (hbound.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hE) hK0.le

end GoodAtlas

end FM
