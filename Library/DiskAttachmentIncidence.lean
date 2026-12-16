import DiskAttachmentCharts

noncomputable section

open Set Function CategoryTheory Limits Topology Topology.RelCWComplex TauCeti

universe u

namespace PLaplaceGenus

variable {X ι : Type u} [TopologicalSpace X]

/-- A point of a cap coincides with a point of the base exactly at the
specified attaching point. -/
theorem attachDisksDisk_eq_base_iff (a : ι → C(TopCat.diskBoundary.{u} 2, X))
    (i : ι) (z : TopCat.disk.{u} 2) (x : X) :
    attachDisksDisk a i z = attachDisksBase a x ↔
      ∃ s : TopCat.diskBoundary.{u} 2, TopCat.diskBoundaryInclusion 2 s = z ∧ a i s = x := by
  let _ := sigmaDiskRelCWComplex (fun _ : ι => 2)
  let B := (univ.sigma fun _ : ι => (univ : Set (TopCat.disk.{u} 2)))
  let h := sigmaDiskAttachingMap (n := fun _ : ι => 2) a
  let f := relCWBaseInclusion B
  let g := TopCat.ofHom h
  let l := pushout.inl f g
  let r := pushout.inr f g
  have sq := (forget TopCat).map_isPushout (IsPushout.of_hasPushout f g)
  let p : B := ⟨⟨i,z⟩, mem_univ _, mem_univ _⟩
  change l p = r x ↔ _
  constructor
  · intro hp
    obtain ⟨q,hq,ha⟩ := (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
      sq.isColimit (isEmbedding_relCWBaseInclusion B).injective p x).mp hp
    let Q := sigmaDiskBoundaryHomeomorph (fun _ : ι => 2)
    obtain ⟨⟨j,s⟩,rfl⟩ := Q.symm.surjective q
    have hv : (⟨j, TopCat.diskBoundaryInclusion 2 s⟩ : Σ _ : ι, TopCat.disk.{u} 2) = ⟨i,z⟩ := by
      rw [← coe_sigmaDiskBoundaryHomeomorph_symm_apply (fun _ : ι => 2) ⟨j,s⟩]
      exact congrArg Subtype.val hq
    have hji : j = i := congrArg Sigma.fst hv
    subst j
    exact ⟨s,congrArg (fun t : Σ _ : ι, TopCat.disk.{u} 2 => t.2) hv,
      (sigmaDiskAttachingMap_apply a i s).symm.trans ha⟩
  · rintro ⟨s,rfl,rfl⟩
    exact attachDisksDisk_boundary a i s

/-- Under disjoint injective boundary attachments, the disjoint union of the
closed disks remains embedded in the cap. -/
theorem attachDisksDisk_eq_disk_iff (a : ι → C(TopCat.diskBoundary.{u} 2, X))
    (ha : Injective (fun q : Σ _ : ι, TopCat.diskBoundary.{u} 2 => a q.1 q.2))
    (i j : ι) (z w : TopCat.disk.{u} 2) :
    attachDisksDisk a i z = attachDisksDisk a j w ↔ i = j ∧ z = w := by
  let _ := sigmaDiskRelCWComplex (fun _ : ι => 2)
  let B := (univ.sigma fun _ : ι => (univ : Set (TopCat.disk.{u} 2)))
  let h := sigmaDiskAttachingMap (n := fun _ : ι => 2) a
  let f := relCWBaseInclusion B
  let g := TopCat.ofHom h
  let l := pushout.inl f g
  let Q := sigmaDiskBoundaryHomeomorph (fun _ : ι => 2)
  have hg : Injective g := by
    intro p q hpq
    obtain ⟨⟨k,s⟩,rfl⟩ := Q.symm.surjective p
    obtain ⟨⟨m,t⟩,rfl⟩ := Q.symm.surjective q
    apply congrArg Q.symm
    apply ha
    change a k s = a m t
    exact (sigmaDiskAttachingMap_apply a k s).symm.trans
      (hpq.trans (sigmaDiskAttachingMap_apply a m t))
  have sq := (forget TopCat).map_isPushout (IsPushout.of_hasPushout f g).flip
  have hl : Injective l := Types.pushoutCocone_inr_injective_of_isColimit sq.isColimit hg
  constructor
  · intro he
    have H := congrArg Subtype.val (hl he)
    exact ⟨congrArg Sigma.fst H,congrArg (fun t : Σ _ : ι, TopCat.disk.{u} 2 => t.2) H⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Away from the attaching locus, the original manifold interior embeds
as an open subset of the capped space. -/
theorem isOpenEmbedding_attachDisksBase_of_avoids
    (a : ι → C(TopCat.diskBoundary.{u} 2, X)) {V : Set X} (hV : IsOpen V)
    (havoid : ∀ i s, a i s ∉ V) :
    IsOpenEmbedding (fun x : V => attachDisksBase a x) := by
  have he := (isClosedEmbedding_attachDisksBase a).isEmbedding
  refine ⟨he.comp IsEmbedding.subtypeVal, ?_⟩
  rw [show range (fun x : V => attachDisksBase a x) = attachDisksBase a '' V from by
    exact range_domRestrict _ _]
  apply (isOpen_attachDisks_iff a _).mpr
  refine ⟨?_,fun i => ?_⟩
  · rwa [preimage_image_eq _ he.injective]
  · suffices attachDisksDisk a i ⁻¹' (attachDisksBase a '' V) = ∅ by rw [this]; exact isOpen_empty
    apply eq_empty_of_forall_notMem
    rintro z ⟨x,hx,heq⟩
    obtain ⟨s,_,rfl⟩ := (attachDisksDisk_eq_base_iff a i z x).mp heq.symm
    exact havoid i s hx

end PLaplaceGenus

#print axioms PLaplaceGenus.attachDisksDisk_eq_base_iff
#print axioms PLaplaceGenus.attachDisksDisk_eq_disk_iff
