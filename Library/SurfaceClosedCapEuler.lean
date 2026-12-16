import SurfaceCapOriented

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000

open Set Function TauCeti Topology
open scoped ContDiff Manifold

namespace PLaplaceGenus.SurfaceExtension

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => (𝓡∂ 2)
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "I" => (𝓡 2)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- For the supplied actual boundary parametrizations, the disk pushout
is a compact connected Hausdorff oriented smooth closed surface and its
Euler characteristic is that of the original surface plus the number of
connected boundary components. -/
theorem Data.exists_closed_cappedSurface_eulerChar
    [Fintype (ConnectedComponents (Boundary M))]
    (d : Data M) (e : ConnectedComponents (Boundary M) → C(Circle, Boundary M))
    (he : ∀ i, Injective (e i))
    (hd : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (hc : (⋃ i, range (e i)) = univ)
    (hl : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i))
    (o : Manifold.Orientation HS M (Fin 2)) :
    let Cap := BoundaryCappedSpace capBoundaryInclusion e
    ∃ (hM : FiniteCWType M) (hCap : FiniteCWType Cap),
      @eulerChar Cap _ hCap = @eulerChar M _ hM + Fintype.card (ConnectedComponents (Boundary M)) ∧
      CompactSpace Cap ∧ ConnectedSpace Cap ∧ T2Space Cap ∧
      ∃ charts : ChartedSpace E Cap,
        let _ := charts
        ∃ smooth : IsManifold I ∞ Cap,
          let _ := smooth
          Nonempty (Manifold.Orientation I Cap (Fin 2)) := by
  obtain ⟨hM,hCap,hχ⟩ := d.exists_cappedSurface_eulerChar e
  let a := boundaryCapMaps (capBoundaryInclusion (M := M)) e
  let charts := d.cappedSurfaceSmoothChartedSpace e he hd hc
  let smooth := d.isManifold_cappedSurface e he hd hc hl
  exact ⟨hM,hCap,hχ,compactSpace_attachDisks a,connectedSpace_attachDisks a,
    t2Space_attachDisks a,charts,smooth,d.exists_orientation_cappedSurface e he hd hc hl o⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_closed_cappedSurface_eulerChar
