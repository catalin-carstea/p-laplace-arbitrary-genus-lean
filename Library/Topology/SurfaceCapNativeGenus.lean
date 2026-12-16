import SurfaceCapNativeGenusConditional
import SurfaceCapGenusOfDuality
import CompactSupportCapMayerVietorisSign

noncomputable section

set_option maxHeartbeats 1500000

open CategoryTheory AlgebraicTopology Module Set Topology TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.SurfaceExtension

local notation "HS" => (𝓡∂ 2)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold HS ∞ M]

/-- Capping each actual boundary component gives a closed surface of
genus (g), and the original bordered surface has Euler characteristic
(2-2g-b). Parity uses the rational cap pairing on that same cap. -/
theorem Data.exists_eulerChar_eq_genus_cappedSurface
    [Fintype (ConnectedComponents (Boundary M))]
    (d : Data M)
    (e : ConnectedComponents (Boundary M) → C(Circle, Boundary M))
    (he : ∀ i, Function.Injective (e i))
    (hd : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (hc : (⋃ i, range (e i)) = univ)
    (hl : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i))
    (o : Manifold.Orientation HS M (Fin 2)) :
    ∃ hM : FiniteCWType M,
      @eulerChar M _ hM = 2 - 2*(surfaceGenus (BoundaryCappedSpace capBoundaryInclusion e) : ℤ) -
        Fintype.card (ConnectedComponents (Boundary M)) := by
  let Cap := BoundaryCappedSpace capBoundaryInclusion e
  let _ : T2Space Cap := t2Space_attachDisks (boundaryCapMaps capBoundaryInclusion e)
  let _ : CompactSpace Cap := compactSpace_attachDisks (boundaryCapMaps capBoundaryInclusion e)
  let _ := d.cappedSurfaceSmoothChartedSpace e he hd hc
  let _ := d.isManifold_cappedSurface e he hd hc hl
  refine d.exists_eulerChar_eq_genus_cappedSurface_of_rationalCap e he hd hc hl o ?_
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  change ∀ v : Manifold.Orientation (𝓡 2) Cap (Fin 2), RationalSurfaceCapInjective v hn
  intro v
  have hD := isIso_compactSupportCapDuality (v.toHomologicalOrientation (n := 1) hn)
    hn RationalCochains.QZ 1 1 rfl
  exact rationalSurfaceCapInjective_of_compactSupportDuality v hn hD

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_eulerChar_eq_genus_cappedSurface
