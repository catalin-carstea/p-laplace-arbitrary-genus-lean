import ChartDiskRetraction

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace PLaplaceGenus.PeriodTopology

open SurfaceExtension SurfaceDouble

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [Nonempty (Boundary M)]

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [Nonempty (Boundary M)] in
theorem front_disjoint_backInterior (d : Data M) :
    Disjoint (range (front d)) (range (backInterior d)) := by
  rw [front_range, backInterior_range]
  exact Set.disjoint_left.mpr fun z hge hlt ↦
    (not_lt_of_ge (show 0 ≤ signedTime d z from hge)) hlt

/-- The actual punctured double has a compact connected core obtained by
deleting an open disk wholly in the back interior. The core contains
the entire original closed half and is a strong deformation retract. -/
theorem exists_compactCore_of_puncturedDouble (d : Data M) (b : Boundary M) :
    ∃ D : ChartDisk (backPoint d b) (range (backInterior d)),
      IsCompact D.core ∧ ConnectedSpace D.core ∧ range (front d) ⊆ D.core ∧
      D.retractCore.comp D.includeCore = ContinuousMap.id _ ∧
      Nonempty ((ContinuousMap.id (Punctured d b)).HomotopyRel
        (D.includeCore.comp D.retractCore) (range D.includeCore)) := by
  obtain ⟨D⟩ := exists_chartDisk (backInterior_openEmbedding d).isOpen_range
    (backPoint_mem_backInterior d b)
  have hr : Surjective D.retractCore := by
    intro x
    exact ⟨D.includeCore x, congrFun (congrArg (fun f : C(D.core,D.core) ↦ ⇑f)
      D.retractCore_includeCore) x⟩
  let : ConnectedSpace ↑({backPoint d b}ᶜ : Set (Space d)) :=
    inferInstanceAs (ConnectedSpace (Punctured d b))
  have hconn : IsConnected (range D.retractCore) :=
    isConnected_range D.retractCore.continuous
  rw [hr.range_eq] at hconn
  refine ⟨D, D.isCompact_core, connectedSpace_iff_univ.mpr hconn, ?_,
    D.retractCore_includeCore, ⟨D.coreHomotopy⟩⟩
  exact fun x hx ↦ D.keptOutside x (Set.disjoint_left.mp (front_disjoint_backInterior d) hx)

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.exists_compactCore_of_puncturedDouble
