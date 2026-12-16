import Mathlib.Topology.Connected.Clopen

open Set Filter
open scoped Topology

namespace PLaplaceGenus

/-- A dense subset of a preconnected space is preconnected when every
ambient point has an open neighborhood with preconnected intersection
with the subset. -/
theorem isPreconnected_of_dense_of_locally_preconnected_inter
    {M : Type*} [TopologicalSpace M] [PreconnectedSpace M] {D : Set M} (hD : Dense D)
    (hlocal : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ IsPreconnected (U ∩ D)) :
    IsPreconnected D := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hcover hdisj
  let A := D ∩ u
  let B := D ∩ v
  have hAB : A ∪ B = D := by
    ext y
    exact ⟨fun h => h.elim And.left And.left, fun h =>
      (hcover h).elim (fun hu => Or.inl ⟨h,hu⟩) (fun hv => Or.inr ⟨h,hv⟩)⟩
  have htop : closure A ∪ closure B = univ := by
    rw [← closure_union, hAB, hD.closure_eq]
  have hsep : Disjoint (closure A) (closure B) := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    obtain ⟨W,hW,hxW,hpre⟩ := hlocal x
    obtain ⟨a,haW,haA⟩ := mem_closure_iff.mp hxA W hW hxW
    obtain ⟨b,hbW,hbB⟩ := mem_closure_iff.mp hxB W hW hxW
    have hwCover : W ∩ D ⊆ u ∪ v := fun y hy => hcover hy.2
    have hwSep : (W ∩ D) ∩ (u ∩ v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hh : y ∈ D ∩ (u ∩ v) := ⟨hy.1.2,hy.2⟩
      rwa [hdisj] at hh
    rcases (isPreconnected_iff_subset_of_disjoint.mp hpre) u v hu hv hwCover hwSep with h | h
    · have hb : b ∈ D ∩ (u ∩ v) := ⟨hbB.1,h ⟨hbW,hbB.1⟩,hbB.2⟩
      rwa [hdisj] at hb
    · have ha : a ∈ D ∩ (u ∩ v) := ⟨haA.1,haA.2,h ⟨haW,haA.1⟩⟩
      rwa [hdisj] at ha
  have hAopen : IsOpen (closure A) := by
    have he : (closure B)ᶜ = closure A := by
      ext y
      constructor
      · intro hy
        have h : y ∈ closure A ∪ closure B := htop.symm ▸ mem_univ y
        exact h.resolve_right hy
      · exact fun hy hB => Set.disjoint_left.mp hsep hy hB
    rw [← he]
    exact isClosed_closure.isOpen_compl
  rcases isClopen_iff.mp (show IsClopen (closure A) from ⟨isClosed_closure,hAopen⟩) with h | h
  · right
    intro x hx
    rcases hcover hx with hxU | hxV
    · have hAx : x ∈ closure A := subset_closure ⟨hx,hxU⟩
      rw [h] at hAx
      exact hAx.elim
    · exact hxV
  · left
    intro x hx
    rcases hcover hx with hxU | hxV
    · exact hxU
    · exact (Set.disjoint_left.mp hsep (h.symm ▸ mem_univ x) (subset_closure ⟨hx,hxV⟩)).elim

end PLaplaceGenus

#print axioms PLaplaceGenus.isPreconnected_of_dense_of_locally_preconnected_inter
