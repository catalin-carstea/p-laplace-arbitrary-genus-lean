import Mathlib.Topology.OpenPartialHomeomorph.Basic

noncomputable section

open Filter Function Set Topology

namespace PLaplaceGenus.Wolff

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E] [Nonempty M]

/-- Injectivity on a prescribed physical patch glues the local open
developing branches to one inverse sheet on the entire patch. -/
theorem exists_coordinateRestrictedSheet
    (κ : M → E) (hκ : Continuous κ) {U : Set M} (hU : IsOpen U) (hInj : InjOn κ U)
    (hLocal : ∀ x ∈ U, ∃ v : OpenPartialHomeomorph M E, x ∈ v.source ∧ EqOn v κ v.source) :
    ∃ e : OpenPartialHomeomorph M E, e.source = U ∧ (e : M → E) = κ ∧ e.target = κ '' U := by
  let v := hInj.toPartialEquiv κ U
  have hOpen : IsOpenMap (U.domRestrict κ) := by
    intro S hS
    have hP : IsOpen (Subtype.val '' S : Set M) := hU.isOpenEmbedding_subtypeVal.isOpenMap _ hS
    have hPU : (Subtype.val '' S : Set M) ⊆ U := by
      rintro _ ⟨x,_,rfl⟩
      exact x.property
    have hImg : κ '' (Subtype.val '' S : Set M) = U.domRestrict κ '' S :=
      Set.image_image κ (Subtype.val : U → M) S
    rw [← hImg]
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨e,he,heκ⟩ := hLocal x (hPU hx)
    have ho : IsOpen (e '' ((Subtype.val '' S : Set M) ∩ e.source)) :=
      e.isOpen_image_of_subset_source (hP.inter e.open_source) inter_subset_right
    have hm : e x ∈ e '' ((Subtype.val '' S : Set M) ∩ e.source) :=
      mem_image_of_mem _ ⟨hx,he⟩
    have hsub : e '' ((Subtype.val '' S : Set M) ∩ e.source) ⊆ κ '' (Subtype.val '' S : Set M) := by
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨y,hy.1,(heκ hy.2).symm⟩
    exact mem_of_superset (heκ he ▸ ho.mem_nhds hm) hsub
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict v hκ.continuousOn hOpen hU,rfl,rfl,rfl⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_coordinateRestrictedSheet
