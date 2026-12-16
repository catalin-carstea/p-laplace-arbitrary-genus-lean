import SurfacePushInFrontier

/-!
# The push-in as a biholomorphism onto an open Riemann surface

For an oriented cover `c` and an interior conformal density `N` of the compact surface `M`, there
is a push-in `ψ` (smooth, injective, into the interior, bijective differential, orientation
preserving, with `range ψ` compact, `interior (range ψ) = ψ '' interior M` and
`frontier (range ψ) = ψ '' boundary M`) such that `ψ` is a biholomorphism from the conformal
interior of `N` onto the Riemann surface `ConformalOpen hA (pushDensity … N)` carried by the open
set `ψ '' interior M`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus.SurfacePushIn

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- **Push-in biholomorphism.** -/
theorem exists_pushIn_biholomorphism [CompactSpace M] (hA : OrientedSurfaceCover c)
    (N : InteriorConformalDensity c) :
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
      RightInverse (pullMap hA hψ hinj hint hbij hor N) (pushMap hA hψ hinj hint hbij hor N) := by
  obtain ⟨ψ, hψ, hinj, hint, hbij, h1, h2, -, h7, h8, -, hor⟩ :=
    exists_inward_embedding_full (M := M)
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := pushMap_biholomorphic hA hψ hinj hint hbij (hor c hA) N
  exact ⟨ψ, hψ, hinj, hint, hbij, hor c hA, h1, h2, rfl, h7, h8, b1, b2, b3, b4, b5, b6⟩

end PLaplaceGenus.SurfacePushIn

#print axioms PLaplaceGenus.SurfacePushIn.exists_pushIn_biholomorphism
