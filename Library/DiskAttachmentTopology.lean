import BoundaryCapEuler
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

noncomputable section

open Set Function CategoryTheory Limits Topology Topology.RelCWComplex TauCeti

universe u

namespace PLaplaceGenus

variable {X ι : Type u} [TopologicalSpace X]

theorem attachDisks_jointCover (a : ι → C(TopCat.diskBoundary.{u} 2, X)) :
    range (attachDisksBase a) ∪ (⋃ i, range (attachDisksDisk a i)) = univ := by
  let _ := sigmaDiskRelCWComplex (fun _ : ι => 2)
  let C := (univ.sigma fun _ : ι => (univ : Set (TopCat.disk.{u} 2)))
  let f := relCWBaseInclusion C
  let g := TopCat.ofHom (sigmaDiskAttachingMap (n := fun _ : ι => 2) a)
  apply eq_univ_of_forall
  intro p
  obtain ⟨j,y,hy⟩ := Concrete.colimit_exists_rep (span f g) p
  rcases j with (_ | _ | _)
  ·
    have hγ := ConcreteCategory.congr_hom (colimit.w (span f g) WalkingSpan.Hom.snd) y
    exact Or.inl ⟨g y, hγ.trans hy⟩
  ·
    obtain ⟨⟨i,x⟩,_⟩ := y
    exact Or.inr (mem_iUnion.mpr ⟨i,x,hy⟩)
  · exact Or.inl ⟨y,hy⟩

theorem compactSpace_attachDisks [Finite ι] [CompactSpace X]
    (a : ι → C(TopCat.diskBoundary.{u} 2, X)) : CompactSpace (AttachDisks a) := by
  refine ⟨?_⟩
  rw [← attachDisks_jointCover a]
  exact (isCompact_range (attachDisksBase a).continuous).union
    (isCompact_iUnion fun i => isCompact_range (attachDisksDisk a i).continuous)

theorem t2Space_attachDisks [T2Space X] (a : ι → C(TopCat.diskBoundary.{u} 2, X)) :
    T2Space (AttachDisks a) := by
  let _ := sigmaDiskRelCWComplex (fun _ : ι => 2)
  exact t2Space_relCWAdjunctionSpace (C := univ.sigma fun _ : ι => (univ : Set (TopCat.disk.{u} 2)))
    (a := sigmaDiskAttachingMap (n := fun _ : ι => 2) a)

theorem connectedSpace_attachDisks [ConnectedSpace X]
    (a : ι → C(TopCat.diskBoundary.{u} 2, X)) : ConnectedSpace (AttachDisks a) := by
  apply connectedSpace_iff_univ.mpr
  rw [← attachDisks_jointCover a]
  have hbase : IsConnected (range (attachDisksBase a)) :=
    isConnected_range (attachDisksBase a).continuous
  have hcap (i : ι) : IsConnected (range (attachDisksDisk a i)) :=
    isConnected_range (attachDisksDisk a i).continuous
  have hmeet (i : ι) : ((range (attachDisksBase a)) ∩ (range (attachDisksDisk a i))).Nonempty := by
    let s := capDiskBoundaryCircle.symm 1
    exact ⟨attachDisksBase a (a i s), ⟨a i s, rfl⟩,
      ⟨TopCat.diskBoundaryInclusion 2 s, attachDisksDisk_boundary a i s⟩⟩
  obtain ⟨x,hx⟩ := hbase.nonempty
  refine ⟨⟨x,Or.inl hx⟩, isPreconnected_of_forall x ?_⟩
  rintro y (hy | hy)
  · exact ⟨_, subset_union_left, hx, hy, hbase.isPreconnected⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact ⟨_, union_subset_union_right _ (subset_iUnion _ i), Or.inl hx, Or.inr hi,
      ((hbase.union (hmeet i)) (hcap i)).isPreconnected⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.attachDisks_jointCover
#print axioms PLaplaceGenus.compactSpace_attachDisks
#print axioms PLaplaceGenus.t2Space_attachDisks
#print axioms PLaplaceGenus.connectedSpace_attachDisks
