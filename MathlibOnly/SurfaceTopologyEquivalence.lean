import MathlibOnly.SurfaceTopology
import BoundaryCapEuler
import TauCeti.AlgebraicTopology.Singular.SurfaceGenus

noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Module Set Topology Topology.RelCWComplex TauCeti

namespace PLaplaceGenus.MathlibOnly

universe u

theorem finiteCWType_iff (X : Type u) [TopologicalSpace X] :
    FiniteCWType X ↔ TauCeti.FiniteCWType X :=
  ⟨fun h ↦ ⟨h.exists_model⟩, fun h ↦ ⟨h.exists_homotopyEquiv⟩⟩

theorem eulerCharacteristic_eq (X : Type u) [TopologicalSpace X] [FiniteCWType X]
    [TauCeti.FiniteCWType X] : eulerCharacteristic X = TauCeti.eulerChar X := by
  obtain ⟨Y, _, _, C, _, _, ⟨e⟩, he⟩ := (hasCellCount X).choose_spec
  exact he.symm.trans (TauCeti.eulerChar_eq_cwEulerChar e).symm

private def releasedDiskHomeomorph : TopCat.disk.{0} 2 ≃ₜ ComplexDisk :=
  let e := Complex.orthonormalBasisOneI.repr.symm
  Homeomorph.ulift.trans ((e.toHomeomorph.image (Metric.closedBall 0 1)).trans
    (Homeomorph.setCongr (by
      change e '' Metric.closedBall 0 1 = Metric.closedBall 0 1
      rw [e.image_closedBall, map_zero])))

private theorem releasedDiskHomeomorph_boundary (s : TopCat.diskBoundary.{0} 2) :
    releasedDiskHomeomorph (TopCat.diskBoundaryInclusion 2 s) = circleInDisk (capDiskBoundaryCircle s) :=
  Subtype.ext rfl

/-- Both disk attachments satisfy the pushout identifications for the same parametrized circles. -/
def releasedCappedSurfaceHomeomorph {M B : Type} [TopologicalSpace M] [TopologicalSpace B]
    [DiscreteTopology (ConnectedComponents B)]
    (incl : C(B, M)) (e : ConnectedComponents B → C(Circle, B)) :
    BoundaryCappedSpace incl e ≃ₜ CappedSurface incl e := by
  let ι := ConnectedComponents B
  let n := fun _ : ι ↦ (2 : ℕ)
  let a := boundaryCapMaps incl e
  let D := TopCat.disk.{0} 2
  letI := TauCeti.sigmaDiskRelCWComplex n
  let C := (univ.sigma fun _ : ι ↦ (univ : Set D))
  let attach := TauCeti.sigmaDiskAttachingMap a
  let f := TauCeti.relCWBaseInclusion C
  let g := TopCat.ofHom attach
  let Q := CappedSurface incl e
  let q : M ⊕ (ι × ComplexDisk) → Q := Quot.mk (CapGlue incl e)
  let A : C(M, Q) := ⟨q ∘ Sum.inl, continuous_quot_mk.comp continuous_inl⟩
  let disks : (Σ _ : ι, D) → Q := fun x ↦ q (.inr (x.1, releasedDiskHomeomorph x.2))
  have disks_continuous : Continuous disks := by
    apply continuous_sigma
    intro i
    exact continuous_quot_mk.comp (continuous_inr.comp
      (continuous_const.prodMk releasedDiskHomeomorph.continuous))
  let F : C(C, Q) := ⟨disks ∘ Subtype.val, disks_continuous.comp continuous_subtype_val⟩
  have glued : f ≫ TopCat.ofHom F = g ≫ TopCat.ofHom A := by
    ext x
    obtain ⟨⟨i, s⟩, rfl⟩ := (TauCeti.sigmaDiskBoundaryHomeomorph n).symm.surjective x
    let x := (TauCeti.sigmaDiskBoundaryHomeomorph n).symm ⟨i, s⟩
    have h₁ : x.val = ⟨i, TopCat.diskBoundaryInclusion 2 s⟩ :=
      TauCeti.coe_sigmaDiskBoundaryHomeomorph_symm_apply n ⟨i, s⟩
    have h₂ : attach x = a i s := TauCeti.sigmaDiskAttachingMap_apply a i s
    change disks x.val = q (.inl (attach x))
    rw [h₁, h₂]
    change q (.inr (i, releasedDiskHomeomorph (TopCat.diskBoundaryInclusion 2 s))) =
      q (.inl (incl (e i (capDiskBoundaryCircle s))))
    rw [releasedDiskHomeomorph_boundary]
    exact (Quot.sound (CapGlue.glue (incl := incl) (e := e) i (capDiskBoundaryCircle s))).symm
  let toQ : pushout f g ⟶ TopCat.of Q := pushout.desc (TopCat.ofHom F) (TopCat.ofHom A) glued
  let fromSum : M ⊕ (ι × ComplexDisk) → BoundaryCappedSpace incl e :=
    Sum.elim (attachDisksBase a) (fun x ↦ attachDisksDisk a x.1 (releasedDiskHomeomorph.symm x.2))
  have related : ∀ x y, CapGlue incl e x y → fromSum x = fromSum y := by
    rintro _ _ ⟨i, z⟩
    obtain ⟨s, rfl⟩ := (capDiskBoundaryCircle.{0}).surjective z
    change attachDisksBase a _ = attachDisksDisk a i (releasedDiskHomeomorph.symm _)
    rw [← releasedDiskHomeomorph_boundary, releasedDiskHomeomorph.symm_apply_apply]
    exact (boundaryCapMaps_glue incl e i s).symm
  have cont : Continuous fromSum := by
    apply Continuous.sumElim (attachDisksBase a).continuous
    exact continuous_prod_of_discrete_left.mpr fun i ↦ (attachDisksDisk a i).continuous.comp
      releasedDiskHomeomorph.symm.continuous
  let fromQ : C(Q, BoundaryCappedSpace incl e) :=
    ⟨Quot.lift fromSum related, continuous_quot_lift related cont⟩
  have base (x : M) : toQ (attachDisksBase a x) = q (.inl x) := by
    exact ConcreteCategory.congr_hom (pushout.inr_desc (f := f) (g := g)
      (TopCat.ofHom F) (TopCat.ofHom A) glued) x
  have disk (i : ι) (x : D) : toQ (attachDisksDisk a i x) = q (.inr (i, releasedDiskHomeomorph x)) := by
    exact ConcreteCategory.congr_hom (pushout.inl_desc (f := f) (g := g)
      (TopCat.ofHom F) (TopCat.ofHom A) glued) ⟨⟨i, x⟩, mem_univ _, mem_univ _⟩
  have fo : toQ ≫ TopCat.ofHom fromQ = 𝟙 (pushout f g) := by
    apply pushout.hom_ext
    · ext ⟨⟨i, x⟩, hx⟩
      change fromQ (toQ (attachDisksDisk a i x)) = attachDisksDisk a i x
      rw [disk]
      change attachDisksDisk a i (releasedDiskHomeomorph.symm (releasedDiskHomeomorph x)) = _
      rw [releasedDiskHomeomorph.symm_apply_apply]
    · ext x
      change fromQ (toQ (attachDisksBase a x)) = attachDisksBase a x
      rw [base]
      rfl
  exact
    { toFun := toQ
      invFun := fromQ
      left_inv := fun x ↦ ConcreteCategory.congr_hom fo x
      right_inv := by
        intro x
        induction x using Quot.ind with
        | mk x =>
          rcases x with x | ⟨i, x⟩
          · exact base x
          · change toQ (attachDisksDisk a i (releasedDiskHomeomorph.symm x)) = _
            rw [disk, releasedDiskHomeomorph.apply_symm_apply]
      continuous_toFun := toQ.hom.continuous
      continuous_invFun := fromQ.continuous }

theorem cappedGenus_eq {M B : Type} [TopologicalSpace M] [TopologicalSpace B]
    [DiscreteTopology (ConnectedComponents B)]
    (incl : C(B, M)) (e : ConnectedComponents B → C(Circle, B)) :
    cappedGenus (CappedSurface incl e) = TauCeti.surfaceGenus (BoundaryCappedSpace incl e) := by
  let F := (singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)
  let H := F.mapIso (TopCat.isoOfHomeo (X := TopCat.of (BoundaryCappedSpace incl e))
    (Y := TopCat.of (CappedSurface incl e)) (releasedCappedSurfaceHomeomorph incl e))
  unfold cappedGenus TauCeti.surfaceGenus
  exact congrArg (fun n : ℕ ↦ n / 2) H.toLinearEquiv.finrank_eq.symm

end PLaplaceGenus.MathlibOnly
