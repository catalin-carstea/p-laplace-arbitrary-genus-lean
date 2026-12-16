import Proof.CompactOpenFlowCircle
import Mathlib.Topology.Perfect

open Set Function
open scoped Topology

namespace PLaplaceGenus

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PerfectSpace M]

/-- Each orbit of a continuous real flow with open orbit maps is a
connected component. A positive time period parametrizes that component. -/
theorem exists_componentCircle_of_open_flow (Φ : Flow ℝ M)
    (hopen : ∀ x : M, IsOpenMap (fun t => Φ t x)) (x : M) :
    ∃ (p : ℝ) (_ : 0 < p) (e : AddCircle p ≃ₜ connectedComponent x),
      ∀ t : ℝ, (e t : M) = Φ t x := by
  let C := Φ.orbit x
  have hOpen (y : M) : IsOpen (Φ.orbit y) := by
    rw [Φ.orbit_eq_range]
    exact (hopen y).isOpen_range
  have hcomp : Cᶜ = ⋃ y : (Cᶜ : Set M), Φ.orbit (y : M) := by
    ext y
    constructor
    · intro hy
      exact mem_iUnion.mpr ⟨⟨y,hy⟩,Φ.mem_orbit_self y⟩
    · rintro hy
      obtain ⟨z,hz⟩ := mem_iUnion.mp hy
      obtain ⟨t,rfl⟩ := Φ.mem_orbit_iff.mp hz
      intro h
      have hr : Φ (-t) (Φ t z) = (z : M) := by
        rw [← Φ.map_add', neg_add_cancel, Φ.map_zero_apply]
      exact z.property (hr ▸ Φ.mem_orbit_of_mem_orbit (-t) h)
  have hClosed : IsClosed C := isOpen_compl_iff.mp (by
    rw [hcomp]
    exact isOpen_iUnion fun y => hOpen y)
  have hPre : IsPreconnected C := by
    change IsPreconnected (Φ.orbit x)
    rw [Φ.orbit_eq_range]
    exact isPreconnected_range (Φ.continuous continuous_id continuous_const)
  have hx : x ∈ C := Φ.mem_orbit_self x
  have hEq : C = connectedComponent x :=
    (hPre.subset_connectedComponent hx).antisymm
      ((show IsClopen C from ⟨hClosed,hOpen x⟩).connectedComponent_subset hx)
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hClosed.isCompact
  let _ : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hPre
  let _ : Nontrivial C := by
    by_contra hn
    have hSub := not_nontrivial_iff_subsingleton.mp hn
    have hC : C = {x} := eq_singleton_iff_unique_mem.mpr ⟨hx,fun y hy =>
      congrArg Subtype.val (hSub.elim ⟨y,hy⟩ ⟨x,hx⟩)⟩
    exact not_isOpen_singleton x (hC ▸ hOpen x)
  let Φ' := Φ.restrict (Φ.isInvariant_orbit x)
  have hOpen' (y : C) : IsOpenMap (fun t : ℝ => Φ' t y) :=
    (hopen y).subtype_mk (fun t => Φ.mem_orbit_of_mem_orbit t y.property)
  obtain ⟨p,hp,e,he⟩ := exists_circleHomeomorph_of_open_flow Φ' hOpen' ⟨x,hx⟩
  let j : C ≃ₜ connectedComponent x := Homeomorph.setCongr hEq
  exact ⟨p,hp,e.trans j,fun t => congrArg Subtype.val (he t)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_componentCircle_of_open_flow
