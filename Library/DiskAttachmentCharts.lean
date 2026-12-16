import DiskAttachmentTopology
import TauCeti.Topology.Category.TopCat.ClosedEmbedding

noncomputable section

open Set CategoryTheory Limits Topology Topology.RelCWComplex TauCeti

universe u

namespace PLaplaceGenus

variable {X ι : Type u} [TopologicalSpace X]

private abbrev disks : Set (Σ _ : ι, TopCat.disk.{u} 2) :=
  univ.sigma fun _ : ι => univ

private theorem disks_eq_univ : (disks : Set (Σ _ : ι, TopCat.disk.{u} 2)) = univ :=
  eq_univ_of_forall fun _x => ⟨mem_univ _,mem_univ _⟩

/-- The actual cap has the final topology of its base and the disks. -/
theorem isOpen_attachDisks_iff (a : ι → C(TopCat.diskBoundary.{u} 2, X))
    (U : Set (AttachDisks a)) :
    IsOpen U ↔ IsOpen ((attachDisksBase a) ⁻¹' U) ∧
      ∀ i, IsOpen ((attachDisksDisk a i) ⁻¹' U) := by
  refine ⟨fun h => ⟨h.preimage (attachDisksBase a).continuous,
    fun i => h.preimage (attachDisksDisk a i).continuous⟩, ?_⟩
  rintro ⟨hX,hD⟩
  let _ := sigmaDiskRelCWComplex (fun _ : ι => 2)
  let f := relCWBaseInclusion (disks (ι := ι))
  let g := TopCat.ofHom (sigmaDiskAttachingMap (n := fun _ : ι => 2) a)
  let l := pushout.inl f g
  let r := pushout.inr f g
  have sq : IsPushout f g l r := IsPushout.of_hasPushout f g
  have hR : IsOpen (r ⁻¹' U) := hX
  have hL : IsOpen (l ⁻¹' U) := by
    let e : (Σ _ : ι, TopCat.disk.{u} 2) ≃ₜ (disks (ι := ι)) :=
      (Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr disks_eq_univ.symm)
    apply e.isOpen_preimage.mp
    refine isOpen_sigma_iff.mpr fun i => ?_
    have H (x : TopCat.disk.{u} 2) : l (e ⟨i,x⟩) = attachDisksDisk a i x := rfl
    change IsOpen {x : TopCat.disk.{u} 2 | l (e ⟨i,x⟩) ∈ U}
    simp only [H]
    exact hD i
  apply isClosed_compl_iff.mp
  apply (TauCeti.TopCat.isClosed_iff_of_isPushout sq Uᶜ).mpr
  simpa only [preimage_compl] using And.intro hL.isClosed_compl hR.isClosed_compl

/-- Complex coordinates on the actual disk used in the cap pushout. -/
def capDiskComplex : TopCat.disk.{u} 2 ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
  Complex.orthonormalBasisOneI.repr.closedBallHomeomorphDisk.{u}.symm

/-- The complex coordinates on the disk and its attaching circle agree at
each boundary point, with the same direction. -/
theorem capDiskComplex_boundary (s : TopCat.diskBoundary.{u} 2) :
    (capDiskComplex (TopCat.diskBoundaryInclusion 2 s) : ℂ) = (capDiskBoundaryCircle s : ℂ) := by
  rw [capDiskComplex, LinearIsometryEquiv.coe_closedBallHomeomorphDisk_symm_apply]
  change Complex.orthonormalBasisOneI.repr.symm (s.down : EuclideanSpace ℝ (Fin 2)) =
    (EuclideanSpace.sphereHomeomorphCircle s.down : ℂ)
  simp

end PLaplaceGenus

#print axioms PLaplaceGenus.isOpen_attachDisks_iff
#print axioms PLaplaceGenus.capDiskComplex_boundary
