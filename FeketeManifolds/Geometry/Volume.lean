/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Defs
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import TauCeti.Geometry.Manifold.Riemannian.Basic
import FeketeManifolds.Geometry.Volume.Balls

/-!
# The volume of the metric

The definition of the volume in coordinates agrees with the Riemannian volume of Tau Ceti, and the
estimates for the volume of balls and shells, among them (37).

## Implementation notes

* The comparison with the Riemannian volume of Tau Ceti and the estimates for balls and shells are
  taken from the project MR2956935 (commit `fdc4a0fb`): `isVolume_iff` follows
  `BeurlingLandau/Manifold/Bridge.lean`, with the change from the basis `Module.finBasis` to the
  orthonormal basis `realVec`; the estimates are in `Geometry/Volume/Balls.lean`.
* The shells are estimated as in that project (the exponential map read in a trivialization of the
  tangent bundle, and the area formula).
-/

public section

open MeasureTheory Metric Set Filter Module Bundle TauCeti TauCeti.Manifold Riemannian.Tensor
open scoped ContDiff ENNReal NNReal Topology Manifold InnerProductSpace ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The real orthonormal basis of `ℂⁿ` formed by the vectors `realVec`. -/
private theorem exists_orthonormalBasis_realVec :
    ∃ b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ (Cn n), ⇑b = realVec n := by
  have hon : Orthonormal ℝ (realVec n) := by
    have hinner (v w : Cn n) : inner ℝ v w = (inner ℂ v w).re := by
      simp [PiLp.inner_apply, Complex.inner, Complex.re_sum]
    rw [orthonormal_iff_ite]
    rintro (j | j) (k | k) <;>
      simp only [hinner, realVec, Sum.elim_inl, Sum.elim_inr, inner_smul_left, inner_smul_right,
        EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq, ite_false] <;>
      split_ifs <;> simp
  have hcard : Fintype.card (Fin n ⊕ Fin n) = finrank ℝ (Cn n) := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin, Fintype.card_sum, Fintype.card_fin,
      two_mul]
  refine ⟨OrthonormalBasis.mk hon (hon.linearIndependent.span_eq_top_of_card_eq_finrank'
    hcard).ge, OrthonormalBasis.coe_mk _ _⟩

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] in
/-- The determinant of `gram` is that of the Gram matrix of Tau Ceti (which uses the basis
`finBasis`), multiplied by the square of the determinant of the change of basis. -/
private theorem det_gram_eq (a : X) {z : Cn n} (hz : z ∈ (chartAt (Cn n) a).target)
    (e : Fin (finrank ℝ (Cn n)) ≃ Fin n ⊕ Fin n) :
    (gram n a z).det = (((finBasis ℝ (Cn n)).reindex e).toMatrix (realVec n)).det ^ 2 *
      (chartGramMatrix (I := 𝓘(ℝ, Cn n)) a ((chartAt (Cn n) a).symm z)).det := by
  set b := (finBasis ℝ (Cn n)).reindex e with hb
  set P := b.toMatrix (realVec n)
  set G := (chartGramMatrix (I := 𝓘(ℝ, Cn n)) a ((chartAt (Cn n) a).symm z)).submatrix
    e.symm e.symm with hG
  set D := mfderiv 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) (chartAt (Cn n) a).symm z
  have hframe (l : Fin n ⊕ Fin n) : D (b l) =
      chartLocalFrame (I := 𝓘(ℝ, Cn n)) a (e.symm l) ((chartAt (Cn n) a).symm z) := by
    have := mfderivWithin_extChartAt_symm_finBasis_reindex_eq_chartLocalFrame
      (I := 𝓘(ℝ, Cn n)) (Equiv.refl _) a (y := z) (by simpa using hz) (e.symm l)
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ, Basis.reindex_apply] at this
    rw [hb, Basis.reindex_apply]
    exact this
  have hD (j : Fin n ⊕ Fin n) : D (realVec n j) = ∑ l, P l j •
      chartLocalFrame (I := 𝓘(ℝ, Cn n)) a (e.symm l) ((chartAt (Cn n) a).symm z) := by
    conv_lhs => rw [← b.sum_toMatrix_smul_self (realVec n) j]
    refine (map_sum D _ _).trans (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [← hframe]
    exact map_smul D _ _
  have hmat : gram n a z = P.transpose * G * P := by
    ext j k
    change inner ℝ (D (realVec n j)) (D (realVec n k)) = _
    rw [hD, hD]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, hG, Matrix.submatrix_apply,
      chartGramMatrix_apply]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by
      rw [real_inner_comm]
      ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hG,
    Matrix.det_submatrix_equiv_self]
  ring

/-- The Haar measure of the basis `finBasis`, in terms of the Lebesgue measure of `ℂⁿ`. -/
private theorem addHaar_finBasis_eq (e : Fin (finrank ℝ (Cn n)) ≃ Fin n ⊕ Fin n) :
    (finBasis ℝ (Cn n)).addHaar =
      ENNReal.ofReal |(((finBasis ℝ (Cn n)).reindex e).toMatrix (realVec n)).det| •
        (volume : Measure (Cn n)) := by
  obtain ⟨c, hc⟩ := exists_orthonormalBasis_realVec (n := n)
  set b := (finBasis ℝ (Cn n)).reindex e
  have : SigmaFinite (ENNReal.ofReal |(b.toMatrix (realVec n)).det| • (volume : Measure (Cn n))) :=
    inferInstanceAs (SigmaFinite (|(b.toMatrix (realVec n)).det|.toNNReal • volume))
  rw [← Basis.addHaar_reindex (finBasis ℝ (Cn n)) e, Basis.addHaar_eq_iff, smul_apply,
    smul_eq_mul, ← c.addHaar_eq_volume, Basis.coe_parallelepiped,
    Measure.addHaar_parallelepiped, ← hc, Basis.det_apply,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, ← Matrix.det_mul, ← c.coe_toBasis,
    Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one, abs_one, ENNReal.ofReal_one]

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The integral of `√det gram` over the chart image is the Riemannian volume. -/
private theorem setLIntegral_sqrt_det_gram (a : X) {s : Set X} (hs : MeasurableSet s)
    (hsub : s ⊆ (chartAt (Cn n) a).source) :
    ∫⁻ z in chartAt (Cn n) a '' s, ENNReal.ofReal √(gram n a z).det =
      riemannianVolume 𝓘(ℝ, Cn n) X s := by
  have e : Fin (finrank ℝ (Cn n)) ≃ Fin n ⊕ Fin n :=
    (finCongr (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin, two_mul])).trans
      finSumFinEquiv.symm
  rw [riemannianVolume_apply_eq_setLIntegral_of_subset hsub hs]
  -- Tau Ceti uses its own Borel σ-algebra on `ℂⁿ`
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (Cn n), μ = volume := ⟨_, rfl⟩
  rw [← hμ]
  have hHaar (m : MeasurableSpace (Cn n)) (hm : BorelSpace (Cn n)) (f : Cn n → ℝ≥0∞)
      (t : Set (Cn n)) : (letI := m; haveI := hm; ∫⁻ y in t, f y ∂(finBasis ℝ (Cn n)).addHaar) =
        ENNReal.ofReal |(((finBasis ℝ (Cn n)).reindex e).toMatrix (realVec n)).det| *
          ∫⁻ y in t, f y ∂μ := by
    subst hμ
    obtain rfl : m = WithLp.measurableSpace 2 (Fin n → ℂ) :=
      hm.measurable_eq.trans BorelSpace.measurable_eq.symm
    rw [addHaar_finBasis_eq e, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  rw [hHaar extChartAtMeasurableSpaceE extChartAtBorelSpaceE,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have himage : chartAt (Cn n) a '' s =
      (chartAt (Cn n) a).target ∩ (chartAt (Cn n) a).symm ⁻¹' s :=
    (chartAt (Cn n) a).toPartialEquiv.image_eq_target_inter_inv_preimage hsub
  have hmeas : MeasurableSet (chartAt (Cn n) a '' s) := by
    have h : Measurable ((chartAt (Cn n) a).target.domRestrict (chartAt (Cn n) a).symm) :=
      (chartAt (Cn n) a).continuousOn_symm.domRestrict.measurable
    have : chartAt (Cn n) a '' s = Subtype.val ''
        ((chartAt (Cn n) a).target.domRestrict (chartAt (Cn n) a).symm ⁻¹' s) := by
      rw [himage, Set.domRestrict_eq, Set.preimage_comp, Subtype.image_preimage_coe]
    rw [this]
    exact (chartAt (Cn n) a).open_target.measurableSet.subtype_image (h hs)
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id]
  refine setLIntegral_congr_fun hmeas fun z hz ↦ ?_
  rw [himage] at hz
  rw [det_gram_eq a hz.1 e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    ENNReal.ofReal_mul (abs_nonneg _), chartVolumeDensity_def]

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- `IsVolume` characterizes the Riemannian volume of Tau Ceti. -/
private theorem isVolume_iff :
    IsVolume n V ↔ V = riemannianVolume 𝓘(ℝ, Cn n) X := by
  constructor
  · intro h
    rw [eq_riemannianVolume_iff]
    intro a
    ext s hs
    have hs' : MeasurableSet (s ∩ (chartAt (Cn n) a).source) :=
      hs.inter (chartAt (Cn n) a).open_source.measurableSet
    rw [Measure.restrict_apply hs, ← riemannianVolume_restrict_source, Measure.restrict_apply hs,
      h a _ hs' Set.inter_subset_right, setLIntegral_sqrt_det_gram a hs' Set.inter_subset_right]
  · rintro rfl a s hs hsub
    exact (setLIntegral_sqrt_det_gram a hs hsub).symm

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The volume exists and is unique. -/
theorem existsUnique_isVolume : ∃! V : Measure X, IsVolume n V :=
  ⟨riemannianVolume 𝓘(ℝ, Cn n) X, isVolume_iff.2 rfl, fun _ h ↦ isVolume_iff.1 h⟩

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The volume is finite. -/
theorem IsVolume.isFiniteMeasure (hV : IsVolume n V) : IsFiniteMeasure V := by
  rw [isVolume_iff.1 hV]
  infer_instance

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- Nonempty open sets have positive volume. -/
theorem IsVolume.isOpenPosMeasure (hV : IsVolume n V) : V.IsOpenPosMeasure := by
  rw [isVolume_iff.1 hV]
  infer_instance

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- Formula (37) and the size of the balls. -/
theorem IsVolume.volumeBounds (hn : 1 ≤ n) (hV : IsVolume n V) : VolumeBounds V (2 * n) := by
  have := hV.isFiniteMeasure
  obtain rfl := isVolume_iff.1 hV
  have hm : finrank ℝ (Cn n) = 2 * n := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  obtain ⟨C, hC, hshell⟩ := VolumeBalls.exists_volume_annulus_le 𝓘(ℝ, Cn n) X (by omega)
  set c₀ := (volume (ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ (Cn n)))) 1)).toReal
  have hc₀ : 0 < c₀ :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨r₀, hr₀, hsmall⟩ :=
    VolumeBalls.exists_volume_ball 𝓘(ℝ, Cn n) X (c₀ / 2) (half_pos hc₀)
  rw [hm] at hshell
  replace hsmall : ∀ r : ℝ, 0 < r → r < r₀ → ∀ z : X,
      |(riemannianVolume 𝓘(ℝ, Cn n) X).real (ball z r) - c₀ * r ^ (2 * n)| ≤
        c₀ / 2 * r ^ (2 * n) := by
    rwa [← hm]
  refine ⟨⟨C, hC, fun x r hr ↦ ?_⟩, ?_, ⟨C, hC, hshell⟩⟩
  · rcases hr.eq_or_lt with rfl | hr
    · rw [ball_zero, measureReal_empty, zero_pow (by omega), mul_zero]
    · have h := hshell x 0 r le_rfl hr
      rw [ball_zero, sdiff_empty, zero_add] at h
      rwa [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)] at h
  set D := diam (univ : Set X)
  set ρ := r₀ / 2 with hρ
  have hρ0 : 0 < ρ := half_pos hr₀
  have hlow (x : X) (r : ℝ) (hr : 0 < r) (hr' : r < r₀) :
      c₀ / 2 * r ^ (2 * n) ≤ (riemannianVolume 𝓘(ℝ, Cn n) X).real (ball x r) := by
    have h := (abs_le.1 (hsmall r hr hr' x)).1
    linarith
  set q := min 1 (ρ / (D + 1))
  refine ⟨c₀ / 2 * q ^ (2 * n), by positivity, fun x r hr hrD ↦ ?_⟩
  rcases hr.eq_or_lt with rfl | hr
  · rw [zero_pow (by omega), mul_zero]
    exact measureReal_nonneg
  have hqr : q * r ≤ min r ρ := by
    refine le_min (mul_le_of_le_one_left hr.le (min_le_left _ _)) ?_
    calc q * r ≤ ρ / (D + 1) * (D + 1) := mul_le_mul (min_le_right _ _) (by linarith) hr.le
          (div_nonneg hρ0.le (by linarith))
      _ = ρ := div_mul_cancel₀ _ (by linarith)
  have hmin : 0 < min r ρ := lt_min hr hρ0
  calc c₀ / 2 * q ^ (2 * n) * r ^ (2 * n) = c₀ / 2 * (q * r) ^ (2 * n) := by
        rw [mul_pow, mul_assoc]
    _ ≤ c₀ / 2 * min r ρ ^ (2 * n) := by gcongr
    _ ≤ (riemannianVolume 𝓘(ℝ, Cn n) X).real (ball x (min r ρ)) :=
        hlow x _ hmin ((min_le_right _ _).trans_lt (by linarith))
    _ ≤ (riemannianVolume 𝓘(ℝ, Cn n) X).real (ball x r) :=
        measureReal_mono (ball_subset_ball (min_le_left _ _))

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- Small balls have asymptotically the volume of Euclidean balls ([Blü90, Lemma 2]; the paper has
the error `O(r²)`, which is not needed). -/
theorem IsVolume.tendsto_volume_ball (hV : IsVolume n V) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → ∀ x : X,
      |V.real (ball x r) - volume.real (ball (0 : Cn n) r)| ≤
        ε * volume.real (ball (0 : Cn n) r) := by
  obtain rfl := isVolume_iff.1 hV
  set m := finrank ℝ (Cn n) with hm
  set v := volume.real (ball (0 : Cn n) 1) with hvdef
  have hv : 0 < v :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hvol (r : ℝ) (hr : 0 < r) : volume.real (ball (0 : Cn n) r) = v * r ^ m := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), mul_comm, ← measureReal_def]
  -- the Euclidean unit balls of `ℂⁿ` and of `ℝ^m` have the same volume
  have hunit : (volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal = v := by
    have h := (stdOrthonormalBasis ℝ (Cn n)).measurePreserving_repr.measure_preimage
      (s := ball (0 : EuclideanSpace ℝ (Fin m)) 1) isOpen_ball.measurableSet.nullMeasurableSet
    rw [LinearIsometryEquiv.preimage_ball, map_zero] at h
    rw [← h, hvdef, measureReal_def]
  obtain ⟨r₀, hr₀, hsmall⟩ :=
    VolumeBalls.exists_volume_ball 𝓘(ℝ, Cn n) X (ε * v) (mul_pos hε hv)
  refine ⟨r₀, hr₀, fun r hr hr' x ↦ ?_⟩
  have h := hsmall r hr hr' x
  rw [← hm, hunit] at h
  rw [hvol r hr, ← mul_assoc]
  exact h

end FM
