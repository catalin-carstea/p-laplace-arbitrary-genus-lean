import Topology.SurfaceCapNativeGenus
import SurfaceMeasuredWindingEuler

noncomputable section

open CategoryTheory AlgebraicTopology Module Set Topology TauCeti
open scoped ContDiff Manifold BigOperators

namespace PLaplaceGenus.SurfaceExtension

local notation "HS" => (𝓡∂ 2)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold HS ∞ M]

/-- Rewrite the measured winding of the actual field using the genus
of the closed cap and the number of original boundary components. -/
theorem Data.measuredWinding_eq_indexSum_sub_cappedGenus
    [Fintype (ConnectedComponents (Boundary M))]
    (d : Data M)
    (e : ConnectedComponents (Boundary M) → C(Circle, Boundary M))
    (he : ∀ i, Function.Injective (e i))
    (hd : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (hc : (⋃ i, range (e i)) = univ)
    (hl : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i))
    (o : Manifold.Orientation HS M (Fin 2))
    {κ Z : Type*} [Fintype κ] [Fintype Z] {z : κ → Circle}
    (m : ∀ i, Path (z i) (z i)) (index : Z → ℤ)
    (hWinding : ∃ hCW : FiniteCWType M,
      (∑ i, circleWinding (m i)) = (∑ x, index x) - @eulerChar M _ hCW) :
    (∑ i, circleWinding (m i)) =
      (∑ x, index x) - (2 - 2*(surfaceGenus (BoundaryCappedSpace capBoundaryInclusion e) : ℤ)
        - Fintype.card (ConnectedComponents (Boundary M))) := by
  obtain ⟨hCW, hw⟩ := hWinding
  obtain ⟨_, hχ⟩ := d.exists_eulerChar_eq_genus_cappedSurface e he hd hc hl o
  exact hw.trans (congrArg ((∑ x, index x) - ·) hχ)

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.measuredWinding_eq_indexSum_sub_cappedGenus
