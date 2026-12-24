# D. The spherical ensemble (p. 379–380, 384–386)

`X=𝕊²⊂ℝ³` with the chordal distance, `σ` the normalized area. No manifold structure is used; the abstract results of A and C apply to the space of sections of `𝒪(d)`, `d=N-1`, for `N` points.

## D1 `Sphere/Stereographic.lean`
`invStereo z=(2z/(1+|z|²),(|z|²-1)/(1+|z|²))`; the north pole `(0,0,1)` is not reached.
* Instances: `Measure.toSphere` is finite and nonzero; positive on open sets (Mathlib `HaarToSphere`: look for the instance; `../MR3403969/BoundedPolynomials/Projective/Volume.lean` and `../MR2726443/FeketeSphere/Sphere/Surface.lean` have similar facts).
* `dist_invStereo`: `‖P-Q‖²=2-2P·Q`; field_simp and ring after squaring.
* `map_invStereo_planarArea`: `../MR2726443/FeketeSphere/SphereTwo/Coordinates.lean` proves `lintegral_surface_two`: the integral over the sphere in the coordinates `sphPt φ θ=(sinθcosφ,sinθsinφ,cosθ)`, density `sinθ`, total mass `4π`. Copy what is needed with provenance (also its dependencies in `FeketeSphere/Sphere/`). In polar coordinates `z=re^{iφ}`, `r=cot(θ/2)`: `dm=r dr dφ`, `1+r²=1/sin²(θ/2)`,
  `r dr/(1+r²)² = ½sin(θ/2)cos(θ/2)·… = ¼ sinθ dθ`. So `π⁻¹(1+r²)⁻²r dr dφ=(4π)⁻¹sinθ dθ dφ`. Lean: `integral_comp_polarCoord_symm`/`lintegral_comp_polarCoord_symm`, `lintegral_image_eq_lintegral_abs_deriv_mul` for `θ↦cot(θ/2)` on `(0,π)`. It is enough to prove equality of `∫⁻g` for `g` measurable.
  Alternative: the height `h` is uniform on `[-1,1]` and the angle is independent (Archimedes).
* `integral_planarArea_pow`: polar coordinates and `s=r²`: `∫₀^∞ sʲ(1+s)^{-d-2}ds=B(j+1,d-j+1)=j!(d-j)!/(d+1)!` (Mathlib's Beta integral on `(0,1)` after `s=t/(1-t)`; or induction on `j` by parts; or from the sphere: `|z|²/(1+|z|²)=(1+h)/2=:τ` is uniform on `[0,1]`, and `∫₀¹τʲ(1-τ)^{d-j}dτ`).
* `integral_planarArea_mul_conj`: invariance of `planarArea` under `z↦e^{iα}z`: `I=e^{i(i-j)α}I` with `α=1`… (choose `α=π/|i-j|`), so `I=0`.
* `sphereArea_real_closedBall`: `sphereArea_real_closedBall Q r`: by rotation `Q` is the south pole; `‖P-Q‖≤r` iff `(1+h)/2≤r²/4`. `../MR2726443` has `surface_two_real_cap` (`2π(1-cos r)` for geodesic caps): `‖P-Q‖=2sin(δ/2)`, `(1-cosδ)/2=sin²(δ/2)`. The lemma there is for the *open geodesic* cap; here the ball is closed and chordal: `‖P-Q‖≤r` iff `geoDist P Q≤δ`, `δ=2arcsin(r/2)`, and the boundary is null (or let the radius decrease to `δ`).

## D2 `Sphere/Sections.lean`
For `P=invStereo z`: `u₁=1/√(1+|z|²)`, `u₀=z/√(1+|z|²)`. North pole: `(1,0)`.
* `norm_homog`: `(1+h)/2+(1-h)/2`; `a²+b²=1-h²`. `norm_homog_mul_conj_add`: `|⟨u,u'⟩|²=(1+P·Q)/2`, `‖P-Q‖²=2-2P·Q`. `norm_homog_det`: `|⟨u,u'⟩|²+|det(u,u')|²=1`.
* `isSectionSpace_sphereSections`: the products `u₀ʲu₁^{d-j}conj(u₀ⁱu₁^{d-i})` are polynomials in `|u₀|²=(1+h)/2`, `|u₁|²=(1-h)/2`, `u₀conj u₁=(a+ib)/2`: for `i≤j`, `=|u₀|^{2i}(u₀conj u₁)^{j-i}|u₁|^{2(d-j)}`; at the north pole also (`u₁=0`, `a=b=0`). Then sesquilinearity over the span.
* `integral_sphereMonomial`: transport to the plane; `u₀ʲu₁^{d-j}conj(…)=zʲz̄ⁱ/(1+|z|²)^d`, then D1. `(d+1)C(d,j)j!(d-j)!/(d+1)!=1`.
* `exists_basis_sphereSections`: orthonormal implies linearly independent (`Basis.span`).
* `norm_kernel_sphereSections`: `FM.kernel_eq_sum` with this orthonormal basis (reindexed) and the binomial theorem: `K=(d+1)(u₀conj u₀'+u₁conj u₁')^d`. `norm_kernel_invStereo`: `dist_invStereo`.
* `norm_kernel_sphereSections_le`: `t=‖P-Q‖²/4∈[0,1]`: `(1-t)^d≤e^{-dt}≤e·e^{-(d+1)t}`.
* `bergmanMeasure_sphereSections`: `K(P,P)=d+1`.
* `exists_integral_dist_mul_kernel_sphere_le`: `|K|≤√e N e^{-Nρ²/8}`, `ρ=‖P-Q‖`. By `sphereArea_real_closedBall` `σ(ρ≤r)=r²/4` (the estimate `σ(B(y,s))≲s²` of the paper with `n=1`): for `r>2` trivially `σ≤1≤r²/4`; layer cake, or unit shells `j/√N≤ρ<(j+1)/√N`: `∫ρ|K| ≤ ∑ⱼ (j+1)/√N·√e N e^{-j²/8}(j+1)²/(4N) = C/√N`.
* `exists_norm_det_sphereMonomial_eq`: `Matrix.det_projVandermonde` and `norm_homog_det`; `c=∏ⱼ√((d+1)C(d,j))·2^{-d(d+1)/2}`. `sphericalEnsemble_eq`: a constant factor `c^β` in the density disappears in `normalize`.

## D3 `Sphere/Main.lean`. Uses A3, C2, D2; needs `import TauCeti.MeasureTheory.Constructions.HaarToSphere` for `LinearIsometryEquiv.map_toSphere`
* `map_planarEnsemble`: by `dist_invStereo`, `∏_{i<j}‖Pᵢ-Pⱼ‖²=4^{N(N-1)/2}∏_{i<j}|zᵢ-zⱼ|²∏ₗ(1+|zₗ|²)^{-(N-1)}` (each index appears in `N-1` pairs), and `σ` is the image of `π⁻¹(1+|z|²)⁻²dm`: exponent `-(N-1)-2=-(N+1)`. `Measure.pi_map_pi`, `withDensity` and map; constants disappear.
* `map_sphericalEnsemble`: `σ` is invariant (`LinearIsometryEquiv.map_toSphere` in Tau Ceti/siblings) and the density depends on distances only.
* `theorem1_2_sphere`: `sphericalEnsemble_eq`, `lintegral_wasserstein_bergmanMeasure_le`, `bergmanMeasure_sphereSections`, (2.2) on the sphere.
* `corollary3_1_sphere_sqrt_log`: `ae_eventually_wasserstein_le` with `n=1`, `N k=k`, `c=1`, `k₀=1`. For `k=0` the law is the unit mass on a point.
