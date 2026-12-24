/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Curvature
public import FeketeManifolds.Geometry.Sections
public import FeketeManifolds.Model.Defs

import FeketeManifolds.Geometry.Normal.Linear
import TauCeti.Analysis.Complex.LeviForm.Basic

/-!
# Normal coordinates (Definition 3)

At each point `x` of a compact set `K` where the curvature is positive, an affine change of the
coordinates of a chart and a holomorphic change of frame give the weight `|z|² + O(|z|³)`, with
constants uniform in `x`.

The linear change of variables makes the Levi form at the point the Euclidean one, and the change of
frame is the holomorphic part of the second order Taylor polynomial of the weight
(`Geometry/Normal/Linear`). Uniformity comes from the compactness of the finitely many sets
`closedBall (c j) ρ ∩ (e j).symm ⁻¹' K`.

## Implementation notes

The density `J₀` of the local model is `w (j x) (e x + A z) * |det A|²`. The equality
`w = √(det gram)` is used only in `NormalCharts.D_eq`: `IsVolume.density_eq` of `Curvature`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

/-- Normal coordinates of `L` at the points of `K`, in the charts of a good atlas. The chart at `x`
is `z ↦ (e j).symm (e j x + A z)` and the frame is the one of index `i`, multiplied by `e^q`. -/
structure NormalCharts {n : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [ChartedSpace (Cn n) X] {V : Measure X} (L : HermitianLineBundle n X) (𝒜 : GoodAtlas n X V)
    (K : Set X) where
  /-- The chart used at `x`. -/
  j : X → Fin 𝒜.N
  /-- The frame used at `x`. -/
  i : X → L.ι
  /-- The linear change of variables. -/
  A : X → Cn n ≃L[ℂ] Cn n
  /-- The logarithm of the change of frame. -/
  q : X → Cn n → ℂ
  /-- The radius. -/
  r₀ : ℝ
  /-- The constant. -/
  C : ℝ
  r₀_pos : 0 < r₀
  one_le_C : 1 ≤ C
  mem_source : ∀ x ∈ K, x ∈ (𝒜.e (j x)).source
  mem_ball : ∀ x ∈ K, 𝒜.e (j x) x ∈ ball (𝒜.c (j x)) 𝒜.ρ
  image_subset : ∀ x ∈ K, (𝒜.e (j x)).symm '' closedBall (𝒜.c (j x)) (4 * 𝒜.ρ) ⊆ L.U (i x)
  norm_A_le : ∀ x ∈ K, ‖(A x : Cn n →L[ℂ] Cn n)‖ ≤ C
  norm_A_symm_le : ∀ x ∈ K, ‖((A x).symm : Cn n →L[ℂ] Cn n)‖ ≤ C
  norm_A_mul_r₀ : ∀ x ∈ K, ∀ z ∈ ball (0 : Cn n) r₀, ‖A x z‖ ≤ 𝒜.ρ
  differentiable_q : ∀ x ∈ K, Differentiable ℂ (q x)
  levi_eq : ∀ x ∈ K, ∀ z, levi (L.φ (i x) ∘ (𝒜.e (j x)).symm) (𝒜.e (j x) x) (A x z) = ‖z‖ ^ 2
  weight : ∀ x ∈ K, ∀ z ∈ ball (0 : Cn n) r₀,
    |L.φ (i x) ((𝒜.e (j x)).symm (𝒜.e (j x) x + A x z)) - 2 * (q x z).re - ‖z‖ ^ 2| ≤
        C * ‖z‖ ^ 3 ∧
      |L.φ (i x) ((𝒜.e (j x)).symm (𝒜.e (j x) x + A x z)) - 2 * (q x z).re - ‖z‖ ^ 2| ≤
        ‖z‖ ^ 2 / 4

variable {n : ℕ} in
/-- The estimate of the weight in the normal coordinates, from the Taylor expansion. -/
private theorem abs_weight_le {u : Cn n → ℝ} {a w z : Cn n} {B C : ℝ} (hC : 1 ≤ C) (hBC : B ≤ C)
    (hlevi : levi u a w = ‖z‖ ^ 2) (hw : ‖w‖ ≤ C * ‖z‖)
    (hrem : |u (a + w) - u a - fderiv ℝ u a w - hess u a w w / 2| ≤ B * ‖w‖ ^ 3)
    (hz : ‖z‖ ≤ 1 / (4 * C ^ 4)) :
    |u (a + w) - 2 * (taylorPoly u a w).re - ‖z‖ ^ 2| ≤ C ^ 4 * ‖z‖ ^ 3 ∧
      |u (a + w) - 2 * (taylorPoly u a w).re - ‖z‖ ^ 2| ≤ ‖z‖ ^ 2 / 4 := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have htaylor := two_mul_re_taylorPoly_add_levi u a w
  rw [hlevi] at htaylor
  have e1 : u (a + w) - 2 * (taylorPoly u a w).re - ‖z‖ ^ 2 =
      u (a + w) - u a - fderiv ℝ u a w - hess u a w w / 2 := by linarith
  have hbound : |u (a + w) - u a - fderiv ℝ u a w - hess u a w w / 2| ≤ C ^ 4 * ‖z‖ ^ 3 := by
    calc _ ≤ B * ‖w‖ ^ 3 := hrem
      _ ≤ C * (C * ‖z‖) ^ 3 := mul_le_mul hBC (pow_le_pow_left₀ (norm_nonneg _) hw 3)
          (by positivity) hC0.le
      _ = C ^ 4 * ‖z‖ ^ 3 := by ring
  rw [e1]
  refine ⟨hbound, hbound.trans ?_⟩
  have h2 : C ^ 4 * ‖z‖ ≤ 1 / 4 := by
    calc C ^ 4 * ‖z‖ ≤ C ^ 4 * (1 / (4 * C ^ 4)) := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = 1 / 4 := by field_simp
  calc C ^ 4 * ‖z‖ ^ 3 = (C ^ 4 * ‖z‖) * ‖z‖ ^ 2 := by ring
    _ ≤ 1 / 4 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = ‖z‖ ^ 2 / 4 := by ring

variable {n : ℕ} in
/-- Uniform estimates for a smooth function with positive Levi form on a compact set of centres. -/
private theorem exists_weight_bounds {u : Cn n → ℝ} {O S : Set (Cn n)} (hO : IsOpen O)
    (hu : ContDiffOn ℝ ∞ u O) (hS : IsCompact S) {c : Cn n} {ρ : ℝ} (hρ : 0 < ρ)
    (hSc : S ⊆ closedBall c ρ) (hO4 : closedBall c (4 * ρ) ⊆ O)
    (hpos : ∀ a ∈ S, ∀ v, v ≠ 0 → 0 < levi u a v) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ a ∈ S, (∀ v, ‖v‖ ^ 2 ≤ B * levi u a v) ∧
      (∀ v, levi u a v ≤ B * ‖v‖ ^ 2) ∧ ∀ w : Cn n, ‖w‖ ≤ ρ →
        |u (a + w) - u a - fderiv ℝ u a w - hess u a w w / 2| ≤ B * ‖w‖ ^ 3 := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ u)) O :=
    (hu.fderiv_of_isOpen hO (m := ∞) (by simp)).fderiv_of_isOpen hO (by simp)
  have hsub : closedBall c (2 * ρ) ⊆ O :=
    (closedBall_subset_closedBall (by linarith)).trans hO4
  have h1le : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  obtain ⟨T, hT⟩ := ((hD.mono hsub).of_le h1le).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall c (2 * ρ)) (isCompact_closedBall c (2 * ρ))
  have hSO : S ⊆ O := hSc.trans ((closedBall_subset_closedBall (by linarith)).trans hO4)
  have hcont : ContinuousOn (fun p : Cn n × Cn n ↦ levi u p.1 p.2) (S ×ˢ sphere (0 : Cn n) 1) := by
    have h2 : ContinuousOn (fun p : Cn n × Cn n ↦ fderiv ℝ (fderiv ℝ u) p.1)
        (S ×ˢ sphere (0 : Cn n) 1) :=
      hD.continuousOn.comp continuous_fst.continuousOn fun p hp ↦ hSO hp.1
    have hI : Continuous fun p : Cn n × Cn n ↦ Complex.I • p.2 :=
      (continuous_const_smul Complex.I).comp continuous_snd
    exact (((h2.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn).add
      ((h2.clm_apply hI.continuousOn).clm_apply hI.continuousOn)).div_const _
  have hcpt : IsCompact (S ×ˢ sphere (0 : Cn n) 1) := hS.prod (isCompact_sphere _ _)
  obtain ⟨m, hm, hmle⟩ := hcpt.exists_forall_le' (a := 0) hcont fun p hp ↦
    hpos p.1 hp.1 p.2 (ne_of_mem_sphere hp.2 one_ne_zero)
  obtain ⟨M, hM⟩ := hcpt.bddAbove_image hcont
  have hscale : ∀ a (t : ℝ) (v : Cn n), levi u a (t • v) = t ^ 2 * levi u a v := fun a t v ↦ by
    have hI : Complex.I • t • v = t • Complex.I • v := smul_comm _ _ _
    simp only [levi, hess, hI, map_smul, smul_apply, smul_eq_mul]
    ring
  have hbd : ∀ a ∈ S, ∀ v : Cn n, m * ‖v‖ ^ 2 ≤ levi u a v ∧ levi u a v ≤ M * ‖v‖ ^ 2 := by
    intro a ha v
    rcases eq_or_ne v 0 with rfl | hv
    · simp [levi, hess]
    have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hmem : (a, ‖v‖⁻¹ • v) ∈ S ×ˢ sphere (0 : Cn n) 1 :=
      ⟨ha, by simp [norm_smul, hv']⟩
    have e1 : levi u a v = ‖v‖ ^ 2 * levi u a (‖v‖⁻¹ • v) := by
      rw [hscale]
      field_simp
    rw [e1, mul_comm m, mul_comm M]
    exact ⟨mul_le_mul_of_nonneg_left (hmle _ hmem) (sq_nonneg _),
      mul_le_mul_of_nonneg_left (hM (mem_image_of_mem _ hmem)) (sq_nonneg _)⟩
  refine ⟨1 + m⁻¹ + |M| + T, ?_, fun a ha ↦ ?_⟩
  · have := inv_pos.2 hm
    linarith [abs_nonneg M, T.coe_nonneg]
  have hm' := inv_pos.2 hm
  refine ⟨fun v ↦ ?_, fun v ↦ (hbd a ha v).2.trans
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)), fun w hw ↦ ?_⟩
  · have h0 : 0 ≤ levi u a v := le_trans (by positivity) (hbd a ha v).1
    calc ‖v‖ ^ 2 = m⁻¹ * (m * ‖v‖ ^ 2) := by field_simp
      _ ≤ m⁻¹ * levi u a v := mul_le_mul_of_nonneg_left (hbd a ha v).1 hm'.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg M, T.coe_nonneg]) h0
  · linarith [le_abs_self M, T.coe_nonneg]
  have hac : dist a c ≤ ρ := hSc ha
  have hball : closedBall a ‖w‖ ⊆ closedBall c (2 * ρ) := fun z hz ↦ by
    have : dist z a ≤ ρ := le_trans hz hw
    exact mem_closedBall.2 (by linarith [dist_triangle z a c])
  refine (abs_taylor_remainder_le hO hu (hball.trans hsub) (T := T) (fun z hz ↦ ?_)
    T.coe_nonneg).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · refine (hT.norm_sub_le (hball hz) (hball (mem_closedBall_self (norm_nonneg _)))).trans
      (mul_le_mul_of_nonneg_left ?_ T.coe_nonneg)
    rwa [← dist_eq_norm]
  · linarith [abs_nonneg M]

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

omit [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- Normal coordinates exist, with uniform constants on compact sets of points of positive
curvature. -/
theorem exists_normalCharts (L : HermitianLineBundle n X) (𝒜 : GoodAtlas n X V)
    {i : Fin 𝒜.N → L.ι} (hi : ∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ L.U (i j))
    {K : Set X} (hK : IsCompact K) (hpos : ∀ x ∈ K, L.IsPositiveAt x) :
    Nonempty (NormalCharts L 𝒜 K) := by
  set u : Fin 𝒜.N → Cn n → ℝ := fun j ↦ L.φ (i j) ∘ (𝒜.e j).symm
  set S : Fin 𝒜.N → Set (Cn n) := fun j ↦ closedBall (𝒜.c j) 𝒜.ρ ∩ (𝒜.e j).symm ⁻¹' K
  have hρ := 𝒜.ρ_pos
  have hsub : ∀ j, closedBall (𝒜.c j) 𝒜.ρ ⊆ closedBall (𝒜.c j) (4 * 𝒜.ρ) := fun j ↦
    closedBall_subset_closedBall (by linarith)
  have htgt : ∀ j, ∀ a ∈ S j, a ∈ (𝒜.e j).target := fun j a ha ↦
    𝒜.closedBall_subset j (hsub j ha.1)
  have hU : ∀ j, ∀ a ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ), (𝒜.e j).symm a ∈ L.U (i j) :=
    fun j a ha ↦ hi j (mem_image_of_mem _ ha)
  have hB : ∀ j, ∃ B : ℝ, 1 ≤ B ∧ ∀ a ∈ S j, (∀ v, ‖v‖ ^ 2 ≤ B * levi (u j) a v) ∧
      (∀ v, levi (u j) a v ≤ B * ‖v‖ ^ 2) ∧ ∀ w : Cn n, ‖w‖ ≤ 𝒜.ρ →
        |u j (a + w) - u j a - fderiv ℝ (u j) a w - hess (u j) a w w / 2| ≤ B * ‖w‖ ^ 3 := by
    intro j
    refine exists_weight_bounds ((𝒜.e j).isOpen_inter_preimage_symm (L.isOpen_U (i j)))
      (fun a ha ↦ (contDiffAt_weight_chart L (𝒜.mem_atlas j) ha.1 ha.2).contDiffWithinAt)
      ?_ hρ inter_subset_left (fun a ha ↦ ⟨𝒜.closedBall_subset j ha, hU j a ha⟩) fun a ha v hv ↦ ?_
    · refine (isCompact_closedBall _ _).of_isClosed_subset ?_ inter_subset_left
      exact ((𝒜.e j).continuousOn_symm.mono ((hsub j).trans
        (𝒜.closedBall_subset j))).preimage_isClosed_of_isClosed isClosed_closedBall hK.isClosed
    · have ha' := htgt j a ha
      have h := (hpos _ ha.2).levi_pos (𝒜.mem_atlas j) ((𝒜.e j).map_target ha')
        (hU j a (hsub j ha.1)) hv
      rwa [(𝒜.e j).right_inv ha'] at h
  choose B hB1 hB using hB
  set C : ℝ := 1 + ∑ j, B j
  have hBC : ∀ j, B j ≤ C := fun j ↦ by
    have := Finset.single_le_sum (fun k _ ↦ zero_le_one.trans (hB1 k)) (Finset.mem_univ j)
    linarith
  have hC1 : 1 ≤ C := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ zero_le_one.trans (hB1 k)
    linarith
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  choose j hjs hjb using 𝒜.cover
  have haS : ∀ x ∈ K, 𝒜.e (j x) x ∈ S (j x) := fun x hx ↦
    ⟨ball_subset_closedBall (hjb x), by rwa [mem_preimage, (𝒜.e (j x)).left_inv (hjs x)]⟩
  have hA : ∀ x, ∃ A : Cn n ≃L[ℂ] Cn n,
      x ∈ K → ∀ z, levi (u (j x)) (𝒜.e (j x) x) (A z) = ‖z‖ ^ 2 := by
    intro x
    by_cases hx : x ∈ K
    swap
    · exact ⟨ContinuousLinearEquiv.refl ℂ _, fun h ↦ absurd h hx⟩
    have haS' := haS x hx
    have h2 : ContDiffAt ℝ 2 (u (j x)) (𝒜.e (j x) x) :=
      (contDiffAt_weight_chart L (𝒜.mem_atlas (j x)) (htgt _ _ haS')
        (hU _ _ (hsub _ haS'.1))).of_le (WithTop.coe_le_coe.2 le_top)
    obtain ⟨A, hA⟩ := exists_levi_eq_norm_sq h2 fun v hv ↦
      pos_of_mul_pos_right ((pow_pos (norm_pos_iff.2 hv) 2).trans_le ((hB (j x) _ haS').1 v))
        (zero_le_one.trans (hB1 _))
    exact ⟨A, fun _ ↦ hA⟩
  choose A hA using hA
  set r₀ : ℝ := min (𝒜.ρ / C) (1 / (4 * C ^ 4))
  have hnorm : ∀ x ∈ K, (∀ z, ‖A x z‖ ≤ C * ‖z‖) ∧ ∀ v, ‖(A x).symm v‖ ≤ C * ‖v‖ :=
    fun x hx ↦ norm_le_of_levi_eq_norm_sq (hA x hx) hC1
      (fun v ↦ ((hB _ _ (haS x hx)).1 v).trans (mul_le_mul_of_nonneg_right (hBC _)
        ((mul_nonneg_iff_of_pos_left (zero_lt_one.trans_le (hB1 (j x)))).1
          ((sq_nonneg _).trans ((hB _ _ (haS x hx)).1 v)))))
      fun v ↦ ((hB _ _ (haS x hx)).2.1 v).trans
        (mul_le_mul_of_nonneg_right (hBC _) (sq_nonneg _))
  have hAn : ∀ x ∈ K, ∀ z, ‖A x z‖ ≤ C * ‖z‖ := fun x hx ↦ (hnorm x hx).1
  have hr₀ρ : ∀ x ∈ K, ∀ z ∈ ball (0 : Cn n) r₀, ‖A x z‖ ≤ 𝒜.ρ := by
    intro x hx z hz
    have h1 : ‖z‖ ≤ 𝒜.ρ / C := (mem_ball_zero_iff.1 hz).le.trans (min_le_left _ _)
    calc ‖A x z‖ ≤ C * ‖z‖ := hAn x hx z
      _ ≤ C * (𝒜.ρ / C) := mul_le_mul_of_nonneg_left h1 hC0.le
      _ = 𝒜.ρ := mul_div_cancel₀ _ hC0.ne'
  refine ⟨{
    j := j
    i := fun x ↦ i (j x)
    A := A
    q := fun x z ↦ taylorPoly (u (j x)) (𝒜.e (j x) x) (A x z)
    r₀ := r₀
    C := C ^ 4
    r₀_pos := lt_min (div_pos hρ hC0) (by positivity)
    one_le_C := one_le_pow₀ hC1
    mem_source := fun x _ ↦ hjs x
    mem_ball := fun x _ ↦ hjb x
    image_subset := fun x _ ↦ hi (j x)
    norm_A_le := fun x hx ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦
      (hAn x hx z).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hC1 four_ne_zero)
        (norm_nonneg _))
    norm_A_symm_le := fun x hx ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
        ((hnorm x hx).2 v).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hC1 four_ne_zero)
          (norm_nonneg _))
    norm_A_mul_r₀ := hr₀ρ
    differentiable_q := fun x _ ↦ (differentiable_taylorPoly _ _).comp (A x).differentiable
    levi_eq := fun x hx z ↦ hA x hx z
    weight := fun x hx z hz ↦ abs_weight_le hC1 (hBC (j x))
      (hA x hx z) (hAn x hx z)
      ((hB _ _ (haS x hx)).2.2 _ (hr₀ρ x hx z hz))
      ((mem_ball_zero_iff.1 hz).le.trans (min_le_right _ _)) }⟩

/-- The determinants of linear maps that are bounded, with bounded inverses, are bounded above and
below. -/
private theorem exists_normSq_det_bounds (n : ℕ) (C : ℝ) : ∃ D : ℝ, 1 ≤ D ∧
    ∀ A : Cn n ≃L[ℂ] Cn n, ‖(A : Cn n →L[ℂ] Cn n)‖ ≤ C →
      ‖(A.symm : Cn n →L[ℂ] Cn n)‖ ≤ C →
      D⁻¹ ≤ Complex.normSq (LinearMap.det (A.toLinearEquiv : Cn n →ₗ[ℂ] Cn n)) ∧
        Complex.normSq (LinearMap.det (A.toLinearEquiv : Cn n →ₗ[ℂ] Cn n)) ≤ D := by
  have hK : IsCompact (closedBall (0 : Cn n →L[ℂ] Cn n) C) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hK.bddAbove_image (f := fun f ↦ Complex.normSq f.det)
    (Complex.continuous_normSq.comp ContinuousLinearMap.continuous_det).continuousOn
  refine ⟨1 + |M|, by linarith [abs_nonneg M], fun A hA hA' ↦ ?_⟩
  have h : ∀ f : Cn n →L[ℂ] Cn n, ‖f‖ ≤ C → Complex.normSq f.det ≤ 1 + |M| := fun f hf ↦ by
    have := hM (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hf))
    linarith [le_abs_self M]
  have h1 := h _ hA
  have h2 := h _ hA'
  have hprod : Complex.normSq (A : Cn n →L[ℂ] Cn n).det *
      Complex.normSq (A.symm : Cn n →L[ℂ] Cn n).det = 1 := by
    rw [← map_mul]
    have : (A : Cn n →L[ℂ] Cn n).det * (A.symm : Cn n →L[ℂ] Cn n).det = 1 := by
      change LinearMap.det (A.toLinearEquiv : Cn n →ₗ[ℂ] Cn n) *
        LinearMap.det (A.toLinearEquiv.symm : Cn n →ₗ[ℂ] Cn n) = 1
      exact A.toLinearEquiv.det_mul_det_symm
    rw [this, map_one]
  refine ⟨?_, h1⟩
  change (1 + |M|)⁻¹ ≤ Complex.normSq (A : Cn n →L[ℂ] Cn n).det
  have hpos : 0 < Complex.normSq (A : Cn n →L[ℂ] Cn n).det :=
    (Complex.normSq_nonneg _).lt_of_ne fun h0 ↦ by simp [← h0] at hprod
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  exact hprod.symm.le.trans (mul_le_mul_of_nonneg_left h2 hpos.le)

/-- The determinant of the complex Hessian, when the Levi form is Euclidean after the linear
change of variables `A`. -/
private theorem normSq_det_mul_det_complexHessian {u : Cn n → ℝ} {a : Cn n}
    {A : Cn n ≃L[ℂ] Cn n} (hu : ContDiffAt ℝ 2 u a) (h : ∀ z, levi u a (A z) = ‖z‖ ^ 2) :
    1 = Complex.normSq (LinearMap.det (A.toLinearEquiv : Cn n →ₗ[ℂ] Cn n)) *
      (complexHessian u a).det.re := by
  set Al : Cn n →L[ℂ] Cn n := (A : Cn n →L[ℂ] Cn n) with hAl
  have hform : ∀ v w, TauCeti.leviForm u a (Al v) (Al w) = inner ℂ v w := by
    set B : Cn n →ₗ⋆[ℂ] Cn n →ₗ[ℂ] ℂ :=
      ((TauCeti.leviForm u a).comp (Al : Cn n →ₗ[ℂ] Cn n)).compl₂ (Al : Cn n →ₗ[ℂ] Cn n)
    have hdiag : ∀ v, B v v = (‖v‖ ^ 2 : ℝ) := fun v ↦ by
      have h2 : levi u a (A v) = (TauCeti.leviForm u a (Al v) (Al v)).re := by
        simp [levi, hess, hAl]
      change TauCeti.leviForm u a (Al v) (Al v) = _
      rw [← h v, h2, TauCeti.leviForm_apply_self hu (Al v), Complex.ofReal_re]
    exact fun v w ↦ form_eq_inner_of_diag hdiag v w
  have hτ : ContDiffAt ℂ 2 (fun z ↦ a + Al z) 0 := (contDiff_const.add Al.contDiff).contDiffAt
  have hτ0 : a + Al 0 = a := by simp
  have hτd : fderiv ℂ (fun z ↦ a + Al z) 0 = Al := by
    rw [fderiv_const_add, Al.fderiv]
  have huτ : ContDiffAt ℝ 2 u ((fun z ↦ a + Al z) 0) := by
    change ContDiffAt ℝ 2 u (a + Al 0)
    rwa [hτ0]
  have hone : complexHessian (u ∘ fun z ↦ a + Al z) 0 = 1 := by
    ext j k
    have h2 : ContDiffAt ℝ 2 (u ∘ fun z ↦ a + Al z) 0 := huτ.comp 0 (hτ.restrict_scalars ℝ)
    have h3 : complexHessian (u ∘ fun z ↦ a + Al z) 0 j k =
        TauCeti.leviForm (u ∘ fun z ↦ a + Al z) 0 (EuclideanSpace.single k 1)
          (EuclideanSpace.single j 1) := by
      have hs := (h2.isSymmSndFDerivAt (by simp)).eq
      apply Complex.ext
      · simp [complexHessian, hess, hs (EuclideanSpace.single j 1),
          hs (Complex.I • EuclideanSpace.single j 1)]
      · simp [complexHessian, hess, hs (EuclideanSpace.single j 1),
          hs (Complex.I • EuclideanSpace.single j 1)]
    rw [h3, TauCeti.leviForm_comp_apply (g := fun z ↦ a + Al z) (b := 0) huτ hτ, hτd, hτ0, hform,
      Matrix.one_apply, EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]
    simp only [eq_comm]
  have hdet := det_complexHessian_comp (F := fun z ↦ a + Al z) (z := 0) huτ hτ
  rw [hone, Matrix.det_one, hτd, hτ0] at hdet
  have h' := congrArg Complex.re hdet
  rwa [Complex.one_re, Complex.re_ofReal_mul] at h'

/-- The bounds for the density of the volume in the normal coordinates. -/
private theorem jac_bounds {A D T C C' w w₀ j n m : ℝ} (hA : 0 < A) (hD : 1 ≤ D) (hT : 0 ≤ T)
    (hDA : D * A ≤ C') (hDT : D * T * C ≤ C') (hw : A⁻¹ ≤ w ∧ w ≤ A)
    (hj : D⁻¹ ≤ j ∧ j ≤ D) (hn : 0 ≤ n) (hm : m ≤ C * n)
    (hlip : |w - w₀| ≤ T * m) :
    C'⁻¹ ≤ w * j ∧ w * j ≤ C' ∧ |w * j - w₀ * j| ≤ C' * n := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hj0 : 0 ≤ j := (inv_nonneg.2 hD0.le).trans hj.1
  have hDA0 : 0 < D * A := mul_pos hD0 hA
  refine ⟨?_, ?_, ?_⟩
  · calc C'⁻¹ ≤ (D * A)⁻¹ := inv_anti₀ hDA0 hDA
      _ = A⁻¹ * D⁻¹ := mul_inv_rev _ _
      _ ≤ w * j := mul_le_mul hw.1 hj.1 (inv_nonneg.2 hD0.le) ((inv_nonneg.2 hA.le).trans hw.1)
  · calc w * j ≤ A * D := mul_le_mul hw.2 hj.2 hj0 hA.le
      _ ≤ C' := by rw [mul_comm]; exact hDA
  · rw [← sub_mul, abs_mul, abs_of_nonneg hj0]
    have h1 : |w - w₀| ≤ T * (C * n) := hlip.trans (mul_le_mul_of_nonneg_left hm hT)
    calc |w - w₀| * j ≤ (T * (C * n)) * D :=
          mul_le_mul h1 hj.2 hj0 ((abs_nonneg _).trans h1)
      _ = (D * T * C) * n := by ring
      _ ≤ C' * n := mul_le_mul_of_nonneg_right hDT hn

namespace NormalCharts

variable {L : HermitianLineBundle n X} {𝒜 : GoodAtlas n X V} {K : Set X}
  (𝓒 : NormalCharts L 𝒜 K)

/-- The inverse of the normal chart at `x`. -/
private def chart (x : X) (z : Cn n) : X :=
  (𝒜.e (𝓒.j x)).symm (𝒜.e (𝓒.j x) x + 𝓒.A x z)

/-- The real Jacobian of the linear change of variables. -/
private def jac (x : X) : ℝ :=
  Complex.normSq (LinearMap.det ((𝓒.A x).toLinearEquiv : Cn n →ₗ[ℂ] Cn n))

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- The points `e x + A x z` with `‖A x z‖ ≤ ρ` lie in the closed ball of radius `2ρ` of the
corresponding chart of the atlas. -/
private theorem mem_closedBall_of_norm_le {x : X} (hx : x ∈ K) {z : Cn n}
    (hz : ‖𝓒.A x z‖ ≤ 𝒜.ρ) :
    𝒜.e (𝓒.j x) x + 𝓒.A x z ∈ closedBall (𝒜.c (𝓒.j x)) (2 * 𝒜.ρ) := by
  have h1 := Metric.mem_ball.1 (𝓒.mem_ball x hx)
  rw [Metric.mem_closedBall]
  have h2 := dist_triangle (𝒜.e (𝓒.j x) x + 𝓒.A x z) (𝒜.e (𝓒.j x) x) (𝒜.c (𝓒.j x))
  rw [dist_self_add_left] at h2
  linarith

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The volume of the image of a set under the inverse of the normal chart. -/
private theorem volume_image_chart {x : X} (hx : x ∈ K) {r : ℝ}
    (hr : ∀ z ∈ ball (0 : Cn n) r, ‖𝓒.A x z‖ ≤ 𝒜.ρ) {s : Set (Cn n)} (hs : s ⊆ ball 0 r)
    (hsm : MeasurableSet s) : MeasurableSet (𝓒.chart x '' s) ∧
      V (𝓒.chart x '' s) = ∫⁻ z in s,
        ENNReal.ofReal (𝒜.w (𝓒.j x) (𝒜.e (𝓒.j x) x + 𝓒.A x z) * 𝓒.jac x) := by
  set e := 𝒜.e (𝓒.j x) with he
  set a := e x
  set τ : Cn n → Cn n := fun z ↦ a + 𝓒.A x z
  have hτd : ∀ z, HasFDerivAt τ ((𝓒.A x : Cn n →L[ℂ] Cn n).restrictScalars ℝ) z := fun z ↦
    (((𝓒.A x : Cn n →L[ℂ] Cn n).restrictScalars ℝ).hasFDerivAt).const_add a
  have hτi : InjOn τ s := fun z _ z' _ h ↦ (𝓒.A x).injective (add_left_cancel h)
  have hτm : MeasurableSet (τ '' s) :=
    hsm.image_of_continuousOn_injOn (continuousOn_const.add (𝓒.A x).continuous.continuousOn) hτi
  have hτt : τ '' s ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact 𝒜.closedBall_subset _ (closedBall_subset_closedBall (by linarith [𝒜.ρ_pos])
      (𝓒.mem_closedBall_of_norm_le hx (hr z (hs hz))))
  have himg : 𝓒.chart x '' s = e.symm '' (τ '' s) := by
    rw [image_image]; rfl
  have hm : MeasurableSet (𝓒.chart x '' s) := by
    rw [himg]
    exact hτm.image_of_continuousOn_injOn (e.continuousOn_symm.mono hτt) (e.symm.injOn.mono hτt)
  have hsrc : 𝓒.chart x '' s ⊆ e.source := by
    rw [himg]
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hτt hy)
  have hback : e '' (𝓒.chart x '' s) = τ '' s := by
    rw [himg, image_image]
    exact (image_congr fun y hy ↦ e.right_inv (hτt hy)).trans (image_id' _)
  refine ⟨hm, ?_⟩
  rw [𝒜.volume_eq _ _ hsrc hm, ← he, hback, lintegral_image_eq_lintegral_abs_det_fderiv_mul
    volume hsm (fun z _ ↦ (hτd z).hasFDerivWithinAt) hτi]
  refine setLIntegral_congr_fun hsm fun z _ ↦ ?_
  have hdet : ((𝓒.A x : Cn n →L[ℂ] Cn n).restrictScalars ℝ).det = 𝓒.jac x := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
      LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
    rfl
  have h0 : 0 ≤ 𝓒.jac x := Complex.normSq_nonneg _
  simp only [hdet, abs_of_nonneg h0]
  rw [← ENNReal.ofReal_mul h0, mul_comm]

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The density of the local model at the centre. -/
private theorem D_eq_density (𝓜 : LocalModel L.system V n K)
    (hT : ∀ x ∈ K, ∀ z, 𝓜.T₀ x z = (𝒜.e (𝓒.j x)).symm (𝒜.e (𝓒.j x) x + 𝓒.A x z)) {x : X}
    (hx : x ∈ K) : 𝓜.D x = 𝒜.w (𝓒.j x) (𝒜.e (𝓒.j x) x) * 𝓒.jac x := by
  set a := 𝒜.e (𝓒.j x) x
  set r : ℝ := min 𝓜.r₀ 𝓒.r₀
  have hr0 : 0 < r := lt_min 𝓜.r₀_pos 𝓒.r₀_pos
  have hAz : ∀ z ∈ ball (0 : Cn n) r, ‖𝓒.A x z‖ ≤ 𝒜.ρ := fun z hz ↦
    𝓒.norm_A_mul_r₀ x hx z (ball_subset_ball (min_le_right _ _) hz)
  set F : Cn n → ℝ := fun z ↦ 𝒜.w (𝓒.j x) (a + 𝓒.A x z) * 𝓒.jac x with hF
  have h4 : ∀ z ∈ ball (0 : Cn n) r, a + 𝓒.A x z ∈ closedBall (𝒜.c (𝓒.j x)) (4 * 𝒜.ρ) :=
    fun z hz ↦ closedBall_subset_closedBall (by linarith [𝒜.ρ_pos])
      (𝓒.mem_closedBall_of_norm_le hx (hAz z hz))
  have hFc : ContinuousOn F (ball 0 r) :=
    ((𝒜.contDiffOn_w _).continuousOn.comp (continuousOn_const.add
      (𝓒.A x).continuous.continuousOn) fun z hz ↦
        𝒜.closedBall_subset _ (h4 z hz)).mul_const _
  have hJc : ContinuousOn (𝓜.J₀ x) (ball 0 r) :=
    (𝓜.continuousOn_J x hx).mono (ball_subset_ball (min_le_left _ _))
  have hF0 : ∀ z ∈ ball (0 : Cn n) r, 0 ≤ F z := fun z hz ↦
    mul_nonneg ((inv_nonneg.2 (zero_le_one.trans 𝒜.one_le_A)).trans
      (𝒜.w_mem _ _ (h4 z hz)).1) (Complex.normSq_nonneg _)
  have hJ0 : ∀ z ∈ ball (0 : Cn n) r, 0 ≤ 𝓜.J₀ x z := fun z hz ↦
    (inv_nonneg.2 (zero_le_one.trans 𝓜.one_le_C)).trans
      (𝓜.J_mem x hx z (ball_subset_ball (min_le_left _ _) hz)).1
  have hae : (fun z ↦ ENNReal.ofReal (𝓜.J₀ x z)) =ᵐ[volume.restrict (ball (0 : Cn n) r)]
      fun z ↦ ENNReal.ofReal (F z) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
      ((hJc.aemeasurable measurableSet_ball).ennreal_ofReal)
      ((hFc.aemeasurable measurableSet_ball).ennreal_ofReal) fun s hs _ ↦ ?_
    rw [Measure.restrict_restrict hs]
    have hsr : s ∩ ball 0 r ⊆ ball (0 : Cn n) r := inter_subset_right
    have hsm : MeasurableSet (s ∩ ball (0 : Cn n) r) := hs.inter measurableSet_ball
    have h1 := (𝓜.volume_image x hx _ (hsr.trans (ball_subset_ball (min_le_left _ _))) hsm).2
    have h2 := (𝓒.volume_image_chart hx hAz hsr hsm).2
    have himg : 𝓜.T₀ x '' (s ∩ ball 0 r) = 𝓒.chart x '' (s ∩ ball 0 r) :=
      image_congr fun z _ ↦ hT x hx z
    rw [← h1, himg, h2]
  have h0 : (0 : Cn n) ∈ ball (0 : Cn n) r := mem_ball_self hr0
  have h := Measure.eqOn_open_of_ae_eq hae isOpen_ball
    (ENNReal.continuous_ofReal.comp_continuousOn hJc)
    (ENNReal.continuous_ofReal.comp_continuousOn hFc) h0
  have h' := (ENNReal.ofReal_eq_ofReal_iff (hJ0 _ h0) (hF0 _ h0)).1 h
  simpa [LocalModel.D, hF] using h'

/-- The frame of the normal coordinates. -/
private def frame (x : X) (z : Cn n) : ℂ :=
  L.g (𝓒.i x) (L.idx (𝓒.chart x z)) (𝓒.chart x z) *
    Complex.exp ((L.φ (L.idx (𝓒.chart x z)) (𝓒.chart x z) / 2 : ℝ) - 𝓒.q x z)

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- The point with coordinates `z`, `‖A x z‖ ≤ ρ`, lies in both trivializing open sets used
at it. -/
private theorem chart_mem {x : X} (hx : x ∈ K) {z : Cn n} (hz : ‖𝓒.A x z‖ ≤ 𝒜.ρ) :
    𝓒.chart x z ∈ L.U (𝓒.i x) ∧ 𝓒.chart x z ∈ L.U (L.idx (𝓒.chart x z)) :=
  ⟨𝓒.image_subset x hx (mem_image_of_mem _ (closedBall_subset_closedBall
      (by linarith [𝒜.ρ_pos]) (𝓒.mem_closedBall_of_norm_le hx hz))),
    (L.exists_mem_U _).choose_spec⟩

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- The value of a section of `Lᵏ` in the frame of the normal coordinates. -/
private theorem frame_pow_mul_val {x : X} (hx : x ∈ K) {z : Cn n} (hz : ‖𝓒.A x z‖ ≤ 𝒜.ρ)
    {k : ℕ} {s : L.ι → X → ℂ} (hs : s ∈ (L.pow k).sections) :
    𝓒.frame x z ^ k * (L.pow k).val s (𝓒.chart x z) =
      s (𝓒.i x) (𝓒.chart x z) * Complex.exp (-k * 𝓒.q x z) := by
  set y := 𝓒.chart x z with hy
  have htr : s (𝓒.i x) y = L.g (𝓒.i x) (L.idx y) y ^ k * s (L.idx y) y :=
    hs.2.1 (𝓒.i x) (L.idx y) y (𝓒.chart_mem hx hz)
  have hval : (L.pow k).val s y =
      s (L.idx y) y * Real.exp (-(k * L.φ (L.idx y) y) / 2) := rfl
  rw [hval, htr]
  simp only [frame, ← hy, mul_pow, ← Complex.exp_natCast_mul, Complex.ofReal_exp]
  have : Complex.exp (k * ((L.φ (L.idx y) y / 2 : ℝ) - 𝓒.q x z)) *
      Complex.exp ((-(k * L.φ (L.idx y) y) / 2 : ℝ)) = Complex.exp (-k * 𝓒.q x z) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← this]
  ring

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- The modulus of the frame. -/
private theorem norm_frame {x : X} (hx : x ∈ K) {z : Cn n} (hz : ‖𝓒.A x z‖ ≤ 𝒜.ρ)
    (hw1 : |L.φ (𝓒.i x) (𝓒.chart x z) - 2 * (𝓒.q x z).re - ‖z‖ ^ 2| ≤ 𝓒.C * ‖z‖ ^ 3)
    (hw2 : |L.φ (𝓒.i x) (𝓒.chart x z) - 2 * (𝓒.q x z).re - ‖z‖ ^ 2| ≤ ‖z‖ ^ 2 / 4) :
    ∃ ε : ℝ, ‖𝓒.frame x z‖ = Real.exp (‖z‖ ^ 2 / 2 + ε) ∧ |ε| ≤ 𝓒.C * ‖z‖ ^ 3 ∧
      |ε| ≤ ‖z‖ ^ 2 / 8 := by
  set y := 𝓒.chart x z with hy
  have hg : L.g (𝓒.i x) (L.idx y) y ≠ 0 := L.g_ne_zero (𝓒.chart_mem hx hz)
  have hsub := L.φ_sub (𝓒.i x) (L.idx y) y (𝓒.chart_mem hx hz)
  set E := L.φ (𝓒.i x) y - 2 * (𝓒.q x z).re - ‖z‖ ^ 2 with hE
  refine ⟨E / 2, ?_, ?_, ?_⟩
  · have h1 : ‖L.g (𝓒.i x) (L.idx y) y‖ =
        Real.exp ((L.φ (𝓒.i x) y - L.φ (L.idx y) y) / 2) := by
      rw [hsub, Real.log_pow, Nat.cast_two, mul_div_cancel_left₀ _ two_ne_zero,
        Real.exp_log (norm_pos_iff.2 hg)]
    simp only [frame, ← hy, norm_mul, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, h1,
      ← Real.exp_add, hE]
    congr 1
    ring
  · rw [abs_div, abs_two]
    linarith [abs_nonneg E]
  · rw [abs_div, abs_two]
    linarith

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- The image of the normal chart contains a metric ball. -/
private theorem exists_chart_eq {x : X} (hx : x ∈ K) {y : X} (hy : dist x y < 𝒜.ρ / 𝒜.A) :
    ∃ z, ‖z‖ ≤ 𝓒.C * 𝒜.A * dist x y ∧ 𝓒.chart x z = y := by
  have hρ := 𝒜.ρ_pos
  have hC0 : 0 ≤ 𝓒.C := zero_le_one.trans 𝓒.one_le_C
  set e := 𝒜.e (𝓒.j x) with he
  set a := e x with ha
  have hsym : e.symm a = x := e.left_inv (𝓒.mem_source x hx)
  have ha3 : a ∈ closedBall (𝒜.c (𝓒.j x)) (3 * 𝒜.ρ) :=
    closedBall_subset_closedBall (by linarith) (ball_subset_closedBall (𝓒.mem_ball x hx))
  obtain ⟨z', hz', hzy⟩ := 𝒜.surj _ a ha3 y (by rwa [← he, hsym])
  have h1 := 𝒜.le_dist _ a (closedBall_subset_closedBall (by linarith) ha3) z'
    (ball_subset_closedBall hz')
  rw [← he, hsym, hzy] at h1
  set z := (𝓒.A x).symm (z' - a)
  have hAz : 𝓒.A x z = z' - a := (𝓒.A x).apply_symm_apply _
  refine ⟨z, ?_, ?_⟩
  · have h2 : ‖z‖ ≤ 𝓒.C * ‖𝓒.A x z‖ := by
      have := ((𝓒.A x).symm : Cn n →L[ℂ] Cn n).le_of_opNorm_le (𝓒.norm_A_symm_le x hx) (𝓒.A x z)
      simpa using this
    refine h2.trans ?_
    rw [hAz, ← dist_eq_norm, dist_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hC0
  · simp only [chart, ← he, ← ha, hAz, add_sub_cancel]
    exact hzy

omit [CompactSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- The sections of `Lᵏ` are holomorphic in the frame of the normal coordinates. -/
private theorem differentiableOn_frame {x : X} (hx : x ∈ K) {r : ℝ}
    (hr : ∀ z ∈ ball (0 : Cn n) r, ‖𝓒.A x z‖ ≤ 𝒜.ρ) {k : ℕ} {s : L.ι → X → ℂ}
    (hs : s ∈ (L.pow k).sections) : DifferentiableOn ℂ
      (fun z ↦ 𝓒.frame x z ^ k * (L.pow k).val s (𝓒.chart x z)) (ball 0 r) := by
  set e := 𝒜.e (𝓒.j x)
  have hdiff : DifferentiableOn ℂ
      (fun z ↦ s (𝓒.i x) (𝓒.chart x z) * Complex.exp (-k * 𝓒.q x z)) (ball 0 r) := by
    intro z hz
    refine (DifferentiableAt.mul ?_ ?_).differentiableWithinAt
    · have htgt : e x + 𝓒.A x z ∈ e.target := 𝒜.closedBall_subset _
        (closedBall_subset_closedBall (by linarith [𝒜.ρ_pos])
          (𝓒.mem_closedBall_of_norm_le hx (hr z hz)))
      have h1 := (contDiffAt_comp_chart_symm (L.isOpen_U (𝓒.i x)) (hs.1 (𝓒.i x))
        (𝒜.mem_atlas _) htgt (𝓒.chart_mem hx (hr z hz)).1).differentiableAt two_ne_zero
      change DifferentiableAt ℂ ((s (𝓒.i x) ∘ e.symm) ∘ fun z ↦ e x + 𝓒.A x z) z
      exact h1.comp z ((𝓒.A x).differentiableAt.const_add (e x))
    · exact (((𝓒.differentiable_q x hx) z).const_mul _).cexp
  exact hdiff.congr fun z hz ↦ 𝓒.frame_pow_mul_val hx (hr z hz) hs

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- The normal chart is bi-Lipschitz. -/
private theorem dist_chart_le {x : X} (hx : x ∈ K) {z z' : Cn n} (hz : ‖𝓒.A x z‖ ≤ 𝒜.ρ)
    (hz' : ‖𝓒.A x z'‖ ≤ 𝒜.ρ) :
    dist (𝓒.chart x z) (𝓒.chart x z') ≤ 𝓒.C * 𝒜.A * dist z z' ∧
      dist z z' ≤ 𝓒.C * 𝒜.A * dist (𝓒.chart x z) (𝓒.chart x z') := by
  have hC0 : 0 ≤ 𝓒.C := zero_le_one.trans 𝓒.one_le_C
  have hA0 : 0 ≤ 𝒜.A := zero_le_one.trans 𝒜.one_le_A
  have h4 : ∀ w, ‖𝓒.A x w‖ ≤ 𝒜.ρ →
      𝒜.e (𝓒.j x) x + 𝓒.A x w ∈ closedBall (𝒜.c (𝓒.j x)) (4 * 𝒜.ρ) := fun w hw ↦
    closedBall_subset_closedBall (by linarith [𝒜.ρ_pos]) (𝓒.mem_closedBall_of_norm_le hx hw)
  constructor
  · refine (𝒜.dist_le _ _ (h4 z hz) _ (h4 z' hz')).trans ?_
    rw [dist_add_left, dist_eq_norm, ← map_sub, dist_eq_norm, mul_comm 𝓒.C, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((𝓒.A x : Cn n →L[ℂ] Cn n).le_of_opNorm_le (𝓒.norm_A_le x hx) _) hA0
  · have h1 := 𝒜.le_dist _ _ (h4 z hz) _ (h4 z' hz')
    rw [dist_add_left, dist_eq_norm, ← map_sub] at h1
    have h2 := ((𝓒.A x).symm : Cn n →L[ℂ] Cn n).le_of_opNorm_le (𝓒.norm_A_symm_le x hx)
      (𝓒.A x (z - z'))
    rw [ContinuousLinearEquiv.coe_coe, (𝓒.A x).symm_apply_apply] at h2
    rw [dist_eq_norm, mul_assoc]
    exact h2.trans (mul_le_mul_of_nonneg_left h1 hC0)

end NormalCharts

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X] [BorelSpace X] in
/-- The densities of a good atlas are uniformly Lipschitz on the balls of radius `2ρ`. -/
private theorem exists_lipschitz_density (𝒜 : GoodAtlas n X V) : ∃ T : ℝ, 0 ≤ T ∧
    ∀ j, ∀ z ∈ closedBall (𝒜.c j) (2 * 𝒜.ρ), ∀ z' ∈ closedBall (𝒜.c j) (2 * 𝒜.ρ),
      |𝒜.w j z - 𝒜.w j z'| ≤ T * ‖z - z'‖ := by
  have h1le : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  have h : ∀ j, ∃ T : NNReal, LipschitzOnWith T (𝒜.w j) (closedBall (𝒜.c j) (2 * 𝒜.ρ)) :=
    fun j ↦ (((𝒜.contDiffOn_w j).mono ((closedBall_subset_closedBall
      (by linarith [𝒜.ρ_pos])).trans (𝒜.closedBall_subset j))).of_le h1le).exists_lipschitzOnWith
      one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  choose T hT using h
  refine ⟨∑ j, (T j : ℝ), Finset.sum_nonneg fun j _ ↦ (T j).coe_nonneg, fun j z hz z' hz' ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact ((hT j).norm_sub_le hz hz').trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun k ↦ (T k : ℝ)) (fun k _ ↦ (T k).coe_nonneg)
      (Finset.mem_univ j)) (norm_nonneg _))

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- The local model given by the normal coordinates: the existence of the frame, with the
properties that are needed to approximate. -/
theorem NormalCharts.exists_localModel {L : HermitianLineBundle n X}
    {𝒜 : GoodAtlas n X V} {K : Set X} (𝓒 : NormalCharts L 𝒜 K) :
    ∃ 𝓜 : LocalModel L.system V n K, 𝓜.r₀ ≤ 𝓒.r₀ ∧
      (∀ x ∈ K, ∀ z, 𝓜.T₀ x z = (𝒜.e (𝓒.j x)).symm (𝒜.e (𝓒.j x) x + 𝓒.A x z)) ∧
      ∀ x ∈ K, ∀ z ∈ ball (0 : Cn n) 𝓜.r₀, ∀ k : ℕ, ∀ s ∈ (L.pow k).sections,
        𝓜.fr₀ x z ^ k * (L.pow k).val s (𝓜.T₀ x z) =
          s (𝓒.i x) (𝓜.T₀ x z) * Complex.exp (-k * 𝓒.q x z) := by
  have hρ := 𝒜.ρ_pos
  have hC1 := 𝓒.one_le_C
  have hC0 : 0 < 𝓒.C := zero_lt_one.trans_le hC1
  have hA0 := 𝒜.one_le_A
  have hA00 : 0 < 𝒜.A := zero_lt_one.trans_le hA0
  set r : ℝ := min 𝓒.r₀ 𝒜.ρ
  have hr0 : 0 < r := lt_min 𝓒.r₀_pos hρ
  obtain ⟨D, hD1, hD⟩ := exists_normSq_det_bounds n 𝓒.C
  obtain ⟨T, hT0, hT⟩ := exists_lipschitz_density 𝒜
  set C' : ℝ := 𝓒.C * 𝒜.A + D * 𝒜.A + D * T * 𝓒.C
  have hCA : 𝓒.C * 𝒜.A ≤ C' := by
    have h1 : 0 ≤ D * 𝒜.A := by positivity
    have h2 : 0 ≤ D * T * 𝓒.C := by positivity
    linarith
  have hDA : D * 𝒜.A ≤ C' := by
    have h1 : 0 ≤ 𝓒.C * 𝒜.A := by positivity
    have h2 : 0 ≤ D * T * 𝓒.C := by positivity
    linarith
  have hDT : D * T * 𝓒.C ≤ C' := by
    have h1 : 0 ≤ 𝓒.C * 𝒜.A := by positivity
    have h2 : 0 ≤ D * 𝒜.A := by positivity
    linarith
  have hCC : 𝓒.C ≤ C' := (le_mul_of_one_le_right hC0.le hA0).trans hCA
  have hAC : 𝒜.A ≤ C' := (le_mul_of_one_le_left hA00.le hC1).trans hCA
  have hC'1 : 1 ≤ C' := hC1.trans hCC
  have hmem : ∀ z ∈ ball (0 : Cn n) r, z ∈ ball (0 : Cn n) 𝓒.r₀ := fun z hz ↦
    ball_subset_ball (min_le_left _ _) hz
  have hAz : ∀ x ∈ K, ∀ z ∈ ball (0 : Cn n) r, ‖𝓒.A x z‖ ≤ 𝒜.ρ := fun x hx z hz ↦
    𝓒.norm_A_mul_r₀ x hx z (hmem z hz)
  have hA : ∀ x ∈ K, ∀ z, ‖𝓒.A x z‖ ≤ 𝓒.C * ‖z‖ := fun x hx z ↦
    (𝓒.A x : Cn n →L[ℂ] Cn n).le_of_opNorm_le (𝓒.norm_A_le x hx) z
  have h4 : ∀ x ∈ K, ∀ z ∈ ball (0 : Cn n) r,
      𝒜.e (𝓒.j x) x + 𝓒.A x z ∈ closedBall (𝒜.c (𝓒.j x)) (4 * 𝒜.ρ) := fun x hx z hz ↦
    closedBall_subset_closedBall (by linarith)
      (𝓒.mem_closedBall_of_norm_le hx (hAz x hx z hz))
  refine ⟨{
    T₀ := 𝓒.chart
    fr₀ := 𝓒.frame
    J₀ := fun x z ↦ 𝒜.w (𝓒.j x) (𝒜.e (𝓒.j x) x + 𝓒.A x z) * 𝓒.jac x
    r₀ := r
    C := C'
    r₀_pos := hr0
    one_le_C := hC'1
    T_zero := fun x hx ↦ by
      simp [NormalCharts.chart, (𝒜.e (𝓒.j x)).left_inv (𝓒.mem_source x hx)]
    dist_le := fun x hx z hz z' hz' ↦ ?_
    le_dist := fun x hx z hz z' hz' ↦ ?_
    surj := fun x hx y hy ↦ ?_
    holo := fun x hx k s hs ↦ ?_
    norm_fr := fun x hx z hz ↦ ?_
    continuousOn_J := fun x hx ↦ ?_
    volume_image := fun x hx s hs hsm ↦ 𝓒.volume_image_chart hx (hAz x hx) hs hsm
    J_mem := fun x hx z hz ↦ ?_ }, min_le_left _ _, fun _ _ _ ↦ rfl,
    fun x hx z hz k s hs ↦ 𝓒.frame_pow_mul_val hx (hAz x hx z hz) hs⟩
  · exact (𝓒.dist_chart_le hx (hAz x hx z hz) (hAz x hx z' hz')).1.trans
      (mul_le_mul_of_nonneg_right hCA dist_nonneg)
  · exact (𝓒.dist_chart_le hx (hAz x hx z hz) (hAz x hx z' hz')).2.trans
      (mul_le_mul_of_nonneg_right hCA dist_nonneg)
  · have hC'0 : 0 < C' := zero_lt_one.trans_le hC'1
    obtain ⟨z, hz, hzy⟩ := 𝓒.exists_chart_eq hx (y := y) (hy.trans_le
      (div_le_div₀ hρ.le (min_le_right _ _) hA00 hAC))
    refine ⟨z, mem_ball_zero_iff.2 ?_, hzy⟩
    calc ‖z‖ ≤ 𝓒.C * 𝒜.A * dist x y := hz
      _ ≤ C' * dist x y := mul_le_mul_of_nonneg_right hCA dist_nonneg
      _ < C' * (r / C') := mul_lt_mul_of_pos_left hy hC'0
      _ = r := mul_div_cancel₀ _ hC'0.ne'
  · obtain ⟨s', hs', rfl⟩ := Submodule.mem_map.1 hs
    exact 𝓒.differentiableOn_frame hx (hAz x hx) hs'
  · obtain ⟨hw1, hw2⟩ := 𝓒.weight x hx z (hmem z hz)
    obtain ⟨ε, h1, h2, h3⟩ := 𝓒.norm_frame hx (hAz x hx z hz) hw1 hw2
    exact ⟨ε, h1, h2.trans (mul_le_mul_of_nonneg_right hCC (by positivity)), h3⟩
  · have hc : ContinuousOn (fun z ↦ 𝒜.e (𝓒.j x) x + 𝓒.A x z) (ball 0 r) :=
      continuousOn_const.add (𝓒.A x).continuous.continuousOn
    exact ((𝒜.contDiffOn_w _).continuousOn.comp hc fun z hz ↦
      𝒜.closedBall_subset _ (h4 x hx z hz)).mul_const _
  · exact jac_bounds hA00 hD1 hT0 hDA hDT (𝒜.w_mem _ _ (h4 x hx z hz))
      (hD (𝓒.A x) (𝓒.norm_A_le x hx) (𝓒.norm_A_symm_le x hx)) (norm_nonneg _) (hA x hx z)
      (by
        have h2 := hT (𝓒.j x) _ (𝓒.mem_closedBall_of_norm_le hx (hAz x hx z hz)) _
          (𝓒.mem_closedBall_of_norm_le hx (hAz x hx 0 (mem_ball_self hr0)))
        rwa [add_sub_add_left_eq_sub, ← map_sub, sub_zero] at h2)

omit [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The density of the volume at the centre is the quotient of the volume and the curvature. -/
theorem NormalCharts.D_eq (hV : IsVolume n V) {L : HermitianLineBundle n X}
    {𝒜 : GoodAtlas n X V} {K : Set X} (𝓒 : NormalCharts L 𝒜 K) (𝓜 : LocalModel L.system V n K)
    (hT : ∀ x ∈ K, ∀ z, 𝓜.T₀ x z = (𝒜.e (𝓒.j x)).symm (𝒜.e (𝓒.j x) x + 𝓒.A x z)) {x : X}
    (hx : x ∈ K) : ∃ i, x ∈ L.U i ∧
      𝓜.D x * (complexHessian (L.φ i ∘ (chartAt (Cn n) x).symm) (chartAt (Cn n) x x)).det.re =
        √(gram n x (chartAt (Cn n) x x)).det := by
  set e := 𝒜.e (𝓒.j x) with he
  set a := e x with ha
  have hxs : x ∈ e.source := 𝓒.mem_source x hx
  have hxU : x ∈ L.U (𝓒.i x) := by
    have h := 𝓒.image_subset x hx (mem_image_of_mem (𝒜.e (𝓒.j x)).symm
      (closedBall_subset_closedBall (by linarith [𝒜.ρ_pos])
        (ball_subset_closedBall (𝓒.mem_ball x hx))))
    rwa [(𝒜.e (𝓒.j x)).left_inv hxs] at h
  refine ⟨𝓒.i x, hxU, ?_⟩
  have hsym : e.symm a = x := e.left_inv hxs
  have hat : a ∈ e.target := e.map_source hxs
  have ha4 : a ∈ closedBall (𝒜.c (𝓒.j x)) (4 * 𝒜.ρ) :=
    closedBall_subset_closedBall (by linarith [𝒜.ρ_pos])
      (ball_subset_closedBall (𝓒.mem_ball x hx))
  have heq := 𝓒.D_eq_density 𝓜 hT hx
  rw [← he, ← ha] at heq
  -- the density of the volume and the curvature in the chart at `x`
  have hxc := mem_chart_source (Cn n) x
  have hw := hV.density_eq (w := 𝒜.w (𝓒.j x)) (𝒜.mem_atlas _)
    (𝒜.contDiffOn_w _).continuousOn hxs
    ((inv_nonneg.2 (zero_le_one.trans 𝒜.one_le_A)).trans (𝒜.w_mem _ _ ha4).1)
    (fun s hs hsm ↦ 𝒜.volume_eq _ s hs hsm)
  have hH := det_complexHessian_chart_change L (𝒜.mem_atlas (𝓒.j x)) (chart_mem_atlas (Cn n) x)
    hxs hxc hxU hxU
  rw [← he, ← ha] at hw hH
  have hu2 : ContDiffAt ℝ 2 (L.φ (𝓒.i x) ∘ e.symm) a :=
    (contDiffAt_weight_chart L (𝒜.mem_atlas _) hat (by rwa [← he, hsym])).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hdet' : 1 = 𝓒.jac x * (complexHessian (L.φ (𝓒.i x) ∘ e.symm) a).det.re :=
    normSq_det_mul_det_complexHessian hu2 (𝓒.levi_eq x hx)
  have hH' := congrArg Complex.re hH
  rw [Complex.re_ofReal_mul] at hH'
  rw [heq, hw]
  linear_combination (-(√(gram n x (chartAt (Cn n) x x)).det)) * hdet' -
    (√(gram n x (chartAt (Cn n) x x)).det) * 𝓒.jac x * hH'

end FM
