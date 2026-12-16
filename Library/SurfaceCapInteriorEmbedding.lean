import SurfaceCapOpenChart
import SurfaceExtensionModels

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000

open Set Function Metric TauCeti Topology TauCeti.EuclideanHalfSpace
open scoped Manifold ContDiff

namespace PLaplaceGenus.SurfaceExtension

local notation "H₂" => EuclideanHalfSpace 2
local notation "HS" => (𝓡∂ 2)

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H₂ M] [IsManifold HS ∞ M]


variable (e : ConnectedComponents (Boundary M) → C(Circle,(Boundary M)))

private abbrev a := boundaryCapMaps (capBoundaryInclusion (M := M)) e
private abbrev Cap := BoundaryCappedSpace (capBoundaryInclusion (M := M)) e

/-- Inclusion of the original manifold interior in the topological pushout,
using the interior's boundaryless model. -/
def cappedInteriorInclusion (x : intCopy M) : Cap e :=
  attachDisksBase (a e) ((interiorDiffeomorph.symm x : Interior M) : M)

omit [T2Space M] in
theorem isOpenEmbedding_cappedInteriorInclusion :
    IsOpenEmbedding (cappedInteriorInclusion e) := by
  have ha : IsOpenEmbedding (fun x : Interior M => attachDisksBase (a e) x) := by
    apply isOpenEmbedding_attachDisksBase_of_avoids
    · exact (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)
    · intro i s
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).mp (e i (capDiskBoundaryCircle s)).property
  exact ha.comp (interiorDiffeomorph.symm.toHomeomorph.isOpenEmbedding)

omit [IsManifold HS ∞ M] in
theorem isOpen_range_boundaryCapParametrization [Fintype (ConnectedComponents (Boundary M))]
    (hd : Pairwise (fun j k => Disjoint (range (e j)) (range (e k))))
    (hcover : (⋃ i, range (e i)) = univ) (i : ConnectedComponents (Boundary M)) :
    IsOpen (range (e i)) := by
  have hcomp : (range (e i))ᶜ = ⋃ j : {j // j ≠ i}, range (e j.val) := by
    ext x
    constructor
    · intro hx
      have hh : x ∈ ⋃ j, range (e j) := hcover ▸ mem_univ x
      obtain ⟨j,hj⟩ := mem_iUnion.mp hh
      exact mem_iUnion.mpr ⟨⟨j,fun H => hx (H ▸ hj)⟩,hj⟩
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact fun hi => Set.disjoint_left.mp (hd j.property) hj hi
  apply isClosed_compl_iff.mp
  rw [hcomp]
  have : Finite {j // j ≠ i} := Finite.of_injective Subtype.val Subtype.val_injective
  exact isClosed_iUnion_of_finite fun j => (isCompact_range (e j.val).continuous).isClosed


end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.isOpenEmbedding_cappedInteriorInclusion
