import SurfacePushInExtendLocal

/-!
# The pushed conformal density extends to an open neighbourhood of `range ψ`

For an oriented cover `c` whose sources also cover the boundary, and an interior conformal
density `N` whose chart coefficients are smooth and positive definite up to the boundary (for
example `N = C.toInteriorConformalDensity …` for a smooth conductivity density `C`), there is a
push-in `ψ` with all the properties of `exists_pushIn_biholomorphism`, together with an open set
`U` of the interior containing the compact set `range ψ` and an `OpenConformalDensity c U` whose
coefficients agree with those of `pushDensity … N` on `ψ '' interior M`.

So `Y = ConformalOpen hA Q` is an open Riemann surface containing `Ω = range ψ`, and the
biholomorphism `pushMap` onto `ConformalOpen hA (pushDensity … N)` lands in `Y`.

Construction (`SurfacePushInExtendLocal`, `SurfacePushInExtendCover`, `SurfacePushInExtendGlue`):
near `ψ p`, `p ∈ ∂M`, the reading of `N` in a flow chart is extended across the flat boundary
(Seeley), kept positive definite, and pushed by the plane flow; these local positive densities,
together with `pushDensity` itself on `ψ '' interior M`, are glued along `range ψ` with a smooth
partition of unity (positive definiteness is convex, the transformation law is linear) and
normalized to determinant one.
-/

open Set Filter Matrix TopologicalSpace Function Topology
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus.SurfacePushIn

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- **Push-in biholomorphism with an extended density.** -/
theorem exists_pushIn_biholomorphism_extension [CompactSpace M] (hA : OrientedSurfaceCover c)
    (hcov : ∀ x ∈ (𝓡∂ 2).boundary M, ∃ k, x ∈ (c k).source)
    (N : InteriorConformalDensity c)
    (hNs : ∀ k a b, ContDiffOn ℝ ∞ (fun q => N.coeff k q a b) (c k).coordinateClosure)
    (hNp : ∀ k, ∀ q ∈ (c k).coordinateClosure, (N.coeff k q).PosDef) :
    ∃ (ψ : M → M) (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
      (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
      (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
      (hor : SurfaceOrientationPreserving c ψ),
      IsClosedEmbedding ψ ∧ IsCompact (range ψ) ∧
      ((pushOpens ψ hψ hbij : TopologicalSpace.Opens M) : Set M) = ψ '' (𝓡∂ 2).interior M ∧
      interior (range ψ) = ψ '' (𝓡∂ 2).interior M ∧
      frontier (range ψ) = ψ '' (𝓡∂ 2).boundary M ∧
      (∀ x, (pushMap hA hψ hinj hint hbij hor N x).val = ψ x.val) ∧
      Bijective (pushMap hA hψ hinj hint hbij hor N) ∧
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (pushMap hA hψ hinj hint hbij hor N) ∧
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (pullMap hA hψ hinj hint hbij hor N) ∧
      LeftInverse (pullMap hA hψ hinj hint hbij hor N) (pushMap hA hψ hinj hint hbij hor N) ∧
      RightInverse (pullMap hA hψ hinj hint hbij hor N) (pushMap hA hψ hinj hint hbij hor N) ∧
      ∃ U : Opens M, range ψ ⊆ (U : Set M) ∧ ∃ Q : OpenConformalDensity c U,
        ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
          Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q := by
  obtain ⟨ψ, hψ, hinj, hint, hbij, τ, hτ, Fl, hFlψ, hFl0, hFlint, hloc⟩ :=
    SurfaceInwardCollar.exists_inward_flow_embedding (M := M)
  obtain ⟨h1, h2, -, -, -, -⟩ := pushIn_topology hψ hinj hint hbij
  obtain ⟨h7, h8⟩ := interior_frontier_range hψ hinj hint hbij hτ hFlψ hloc
  have hor := orientationPreserving_of_flow hA hτ hFlψ hFl0 hFlint hloc
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := pushMap_biholomorphic hA hψ hinj hint hbij hor N
  set P := pushDensity hA hψ hinj hint hbij hor N
  have hext : ∀ y ∈ range ψ, LocalDensityExtension c P y := by
    rintro _ ⟨p, rfl⟩
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p with hp | hp
    · exact localDensityExtension_of_mem P ⟨p, hp, rfl⟩
    · obtain ⟨k, hk⟩ := hcov p hp
      exact localDensityExtension_of_flow hA hNs hNp hψ hinj hint hbij hor h1.isEmbedding hτ hFlψ
        hp hk (hloc p)
  obtain ⟨U, hU, Q, hQ⟩ := exists_extension_of_local hA P h2 hext
  refine ⟨ψ, hψ, hinj, hint, hbij, hor, h1, h2, rfl, h7, h8, b1, b2, b3, b4, b5, b6, U, hU, Q,
    fun i q hq => hQ i q ?_⟩
  refine image_mono (fun x hx => ?_) hq
  obtain ⟨hxs, z, hz, rfl⟩ := hx
  exact ⟨hxs, hU ⟨z, rfl⟩, z, hz, rfl⟩

/-- **The smooth-conductivity case.** For a smooth conductivity density `C`, the conformal part
`N = C.toInteriorConformalDensity …` is smooth and positive definite up to the boundary. -/
theorem exists_pushIn_extension_of_smooth [CompactSpace M] (hA : OrientedSurfaceCover c)
    (hcov : ∀ x ∈ (𝓡∂ 2).boundary M, ∃ k, x ∈ (c k).source)
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c) :
    let N := C.toInteriorConformalDensity hC hA.mem_atlas hA.orient
    ∃ (ψ : M → M) (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
      (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
      (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
      (hor : SurfaceOrientationPreserving c ψ),
      IsClosedEmbedding ψ ∧ IsCompact (range ψ) ∧
      ((pushOpens ψ hψ hbij : TopologicalSpace.Opens M) : Set M) = ψ '' (𝓡∂ 2).interior M ∧
      interior (range ψ) = ψ '' (𝓡∂ 2).interior M ∧
      frontier (range ψ) = ψ '' (𝓡∂ 2).boundary M ∧
      (∀ x, (pushMap hA hψ hinj hint hbij hor N x).val = ψ x.val) ∧
      Bijective (pushMap hA hψ hinj hint hbij hor N) ∧
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (pushMap hA hψ hinj hint hbij hor N) ∧
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (pullMap hA hψ hinj hint hbij hor N) ∧
      LeftInverse (pullMap hA hψ hinj hint hbij hor N) (pushMap hA hψ hinj hint hbij hor N) ∧
      RightInverse (pullMap hA hψ hinj hint hbij hor N) (pushMap hA hψ hinj hint hbij hor N) ∧
      ∃ U : Opens M, range ψ ⊆ (U : Set M) ∧ ∃ Q : OpenConformalDensity c U,
        ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
          Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q := by
  intro N
  exact exists_pushIn_biholomorphism_extension hA hcov N (fun k a b => hC.normalized_contDiffOn k a b)
    (fun k q hq => (C.splitting k hq).2.2.1)

end PLaplaceGenus.SurfacePushIn

#print axioms PLaplaceGenus.SurfacePushIn.exists_pushIn_biholomorphism_extension
#print axioms PLaplaceGenus.SurfacePushIn.exists_pushIn_extension_of_smooth
