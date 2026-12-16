import SurfaceCapGenusConditional
import TauCeti.AlgebraicTopology.Singular.SurfaceGenus

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Module Set Topology TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "I" => (𝓡 2)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold HS ∞ M]

/-- Under injectivity of the degree-one rational cap map on the actual
oriented closed cap, the bordered Euler characteristic is expressed
using Tau Ceti's surface genus of that cap. -/
theorem Data.exists_eulerChar_eq_genus_cappedSurface_of_rationalCap
    [Fintype (ConnectedComponents (Boundary M))]
    (d : Data M)
    (e : ConnectedComponents (Boundary M) → C(Circle, Boundary M))
    (he : ∀ i, Function.Injective (e i))
    (hd : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (hc : (⋃ i, range (e i)) = univ)
    (hl : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i))
    (o : Manifold.Orientation HS M (Fin 2))
    (hcap :
      let Cap := BoundaryCappedSpace capBoundaryInclusion e
      let _ : T2Space Cap := t2Space_attachDisks (boundaryCapMaps capBoundaryInclusion e)
      let _ : CompactSpace Cap := compactSpace_attachDisks (boundaryCapMaps capBoundaryInclusion e)
      let _ := d.cappedSurfaceSmoothChartedSpace e he hd hc
      let _ := d.isManifold_cappedSurface e he hd hc hl
      ∀ v : Manifold.Orientation I Cap (Fin 2), RationalSurfaceCapInjective v (by simp)) :
    ∃ hM : FiniteCWType M,
      @eulerChar M _ hM = 2 - 2*(surfaceGenus (BoundaryCappedSpace capBoundaryInclusion e) : ℤ) -
        Fintype.card (ConnectedComponents (Boundary M)) := by
  let Cap := BoundaryCappedSpace capBoundaryInclusion e
  obtain ⟨hM,hχCap,hEuler,hComp,hConn,hT2,_,_,_⟩ :=
    d.exists_closed_cappedSurface_eulerChar e he hd hc hl o
  have : FiniteCWType Cap := hχCap
  have : CompactSpace Cap := hComp
  have : ConnectedSpace Cap := hConn
  have : T2Space Cap := hT2
  let _ := d.cappedSurfaceSmoothChartedSpace e he hd hc
  have := d.isManifold_cappedSurface e he hd hc hl
  obtain ⟨v⟩ := d.exists_orientation_cappedSurface e he hd hc hl o
  obtain ⟨g,hBetti,hG⟩ := exists_closedSurfaceHalfBetti_eulerChar_of_rationalCap v (by simp) (hcap v)
  have hgenus : surfaceGenus Cap = g := by
    rw [surfaceGenus_def,hBetti]
    omega
  refine ⟨hM,?_⟩
  change @eulerChar M _ hM = 2 - 2*(surfaceGenus Cap : ℤ) -
    Fintype.card (ConnectedComponents (Boundary M))
  rw [hgenus]
  linarith

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_eulerChar_eq_genus_cappedSurface_of_rationalCap
