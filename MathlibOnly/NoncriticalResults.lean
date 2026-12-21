import MathlibOnly.NoncriticalEquivalence
import Proof.Glue.Final12

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

open Set Function TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

-- Use Mathlib’s manifold instances in the public declaration type.
attribute [-instance] IsManifold.one_of_two IsManifold.two_of_three
  IsManifold.three_of_infty in
/-- Existence of a noncritical solution. -/
theorem theorem_1_2
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ} (hp : 1 < p)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (σ : M → ℝ) (hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x) :
    Theorem12 c hc horient hcover hbd hp g σ hσ hσpos := by
  unfold Theorem12
  simpa only [fluxVector_eq, coordinateDivergence_eq] using
    (PLaplaceGenus.Glue.existsNoncriticalSolution (fun i => (c i).toReleased) hc horient hcover hbd hp g σ hσ hσpos)

end PLaplaceGenus.MathlibOnly
