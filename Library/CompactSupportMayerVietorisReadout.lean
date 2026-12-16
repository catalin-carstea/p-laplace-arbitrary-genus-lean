import CompactSupportMayerVietorisConnecting
import CompactSupportMayerVietorisRelativeExact

noncomputable section

set_option maxHeartbeats 850000
set_option linter.style.haveILetI false

open Set CategoryTheory Limits TopologicalSpace Topology Opens

namespace PLaplaceGenus.CompactSupportMV

universe v u

variable {C : Type u} [Category.{v} C] [HasCoproducts.{v} C] [Abelian C]
  (R : C) (k : Type v) [Ring k] [Linear k C] (M : C)
  {X : TopCat.{v}} [T2Space X] (U V : Opens X)

abbrev S (i : CompactSupportPair U V) := (compactOpenImage U i.left : Set X)
abbrev T (i : CompactSupportPair U V) := (compactOpenImage V i.right : Set X)
abbrev K (i : CompactSupportPair U V) := compactSupportIntersection U V i
abbrev A (i : CompactSupportPair U V) := compactSupportUnion U V i

abbrev Y (W : Opens X) := (Opens.toTopCat X).obj W

abbrev supportCohomology (S : Set X) (p : ℕ) :=
  (TopPair.ofSubset Sᶜ).singularCohomology R k M p

abbrev restrictSupport {S T : Set X} (h : S ⊆ T) (p : ℕ) :=
  TopCat.singularCohomologyComplRestrict R k M h p

abbrev δ (p q : ℕ) (h : p + 1 = q) (i : CompactSupportPair U V) :=
  cohomologySupportConnecting R k M (compactOpenImage U i.left).isCompact.isClosed
    (compactOpenImage V i.right).isCompact.isClosed p q h

abbrev excision (W : Opens X) (B : Compacts W) (n : ℕ) :=
  TopCat.singularCohomologyComplCompactsMapIso R k M
    (f := Opens.inclusion' W) W.isOpenEmbedding B n

abbrev interReadout (q : ℕ) (i : CompactSupportPair U V) :=
  restrictSupport R k M (compactOpenImage_compactSupportIntersection U V i).ge q ≫
    (excision R k M (U ⊓ V) (K U V i) q).hom

abbrev leftReadout (p : ℕ) (i : CompactSupportPair U V) :
    supportCohomology R k M (S U V i) p ⟶ (Y U).compactSupportCohomology R k M p :=
  (excision R k M U i.left p).hom ≫ TopCat.compactSupportCohomologyι
    (R := R) (k := k) (M := M) (X := Y U) p i.left

abbrev rightReadout (p : ℕ) (i : CompactSupportPair U V) :
    supportCohomology R k M (T U V i) p ⟶ (Y V).compactSupportCohomology R k M p :=
  (excision R k M V i.right p).hom ≫ TopCat.compactSupportCohomologyι
    (R := R) (k := k) (M := M) (X := Y V) p i.right

theorem biprodReadout_comp_fromBiprod (p : ℕ) (i : CompactSupportPair U V) :
    biprod.map (leftReadout R k M U V p i) (rightReadout R k M U V p i) ≫
      TopCat.compactSupportCohomologyMayerVietorisFromBiprod R k M U V p =
    cohomologySupportFromBiprod R k M (S U V i) (T U V i) p ≫
      TopCat.compactSupportCohomologyι p (A U V i) := by
  apply biprod.hom_ext'
  · rw [biprod.inl_map_assoc, TopCat.inl_compactSupportCohomologyMayerVietorisFromBiprod]
    unfold leftReadout excision cohomologySupportFromBiprod
    erw [biprod.inl_desc_assoc, Category.assoc, TopCat.singularCohomologyComplCompactsMapIso_hom,
      TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_comp_extend]
    exact (TopCat.singularCohomologyMap_comp_compactSupportCohomologyι p
      (le_sup_left : compactOpenImage U i.left ≤ A U V i)).symm
  · rw [biprod.inr_map_assoc, TopCat.inr_compactSupportCohomologyMayerVietorisFromBiprod]
    unfold rightReadout excision cohomologySupportFromBiprod
    erw [biprod.inr_desc_assoc, Category.assoc, TopCat.singularCohomologyComplCompactsMapIso_hom,
      TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_comp_extend]
    exact (TopCat.singularCohomologyMap_comp_compactSupportCohomologyι p
      (le_sup_right : compactOpenImage V i.right ≤ A U V i)).symm

theorem connecting_readout (hUV : U ⊔ V = ⊤)
    (p q : ℕ) (h : p + 1 = q) (i : CompactSupportPair U V) :
    TopCat.compactSupportCohomologyι p (A U V i) ≫
      compactSupportMayerVietorisConnecting R k M U V hUV p q h =
    δ R k M U V p q h i ≫ interReadout R k M U V q i ≫
      TopCat.compactSupportCohomologyι (R := R) (k := k) (M := M)
        (X := Y (U ⊓ V)) q (K U V i) := by
  unfold interReadout
  erw [Category.assoc]
  exact compactSupportCohomologyι_comp_connecting R k M U V hUV p q h i


omit [T2Space X] in
theorem restrictSupport_isIso {B B' : Set X} (hEq : B = B') (n : ℕ) :
    IsIso (restrictSupport R k M hEq.le n) := by
  subst B'
  have hId : TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl (Subset.rfl : B ⊆ B)) =
      𝟙 (TopPair.ofSubset Bᶜ) := by
    ext : 2 <;> rfl
  unfold restrictSupport TopCat.singularCohomologyComplRestrict
  rw [hId, TopPair.singularCohomologyMap_id]
  infer_instance

theorem interReadout_isIso (q : ℕ) (i : CompactSupportPair U V) :
    IsIso (interReadout R k M U V q i) := by
  exact IsIso.comp_isIso'
    (restrictSupport_isIso R k M (compactOpenImage_compactSupportIntersection U V i).symm q)
    (Iso.isIso_hom (excision R k M (U ⊓ V) (K U V i) q))

theorem interReadout_natural (q : ℕ) {i j : CompactSupportPair U V} (hij : i ≤ j) :
    interReadout R k M U V q i ≫
        restrictSupport R k M (monotone_compactSupportIntersection U V hij) q =
      restrictSupport R k M (inter_subset_inter (monotone_compactOpenImage U hij.left)
        (monotone_compactOpenImage V hij.right)) q ≫ interReadout R k M U V q j := by
  let hi := (compactOpenImage_compactSupportIntersection U V i).ge
  let hj := (compactOpenImage_compactSupportIntersection U V j).ge
  let hK := monotone_compactSupportIntersection U V hij
  have he := TopCat.singularCohomologyComplCompactsMapIso_hom_naturality
    (R := R) (k := k) (M := M) (U ⊓ V).isOpenEmbedding hK q
  change (restrictSupport R k M hi q ≫ (excision R k M (U ⊓ V) (K U V i) q).hom) ≫
      restrictSupport R k M hK q = _
  erw [Category.assoc, ← he, ← Category.assoc]
  unfold interReadout
  erw [← Category.assoc]
  apply congrArg (fun f => f ≫ (excision R k M (U ⊓ V) (K U V j) q).hom)
  apply ConcreteCategory.hom_ext
  intro x
  have hab := monotone_compactOpenImage (U ⊓ V) hK
  change restrictSupport R k M hab q (restrictSupport R k M hi q x) =
    restrictSupport R k M hj q (restrictSupport R k M
      (inter_subset_inter (monotone_compactOpenImage U hij.left)
        (monotone_compactOpenImage V hij.right)) q x)
  exact (TopCat.singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict hi hab q x).trans
    (TopCat.singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict
      (inter_subset_inter (monotone_compactOpenImage U hij.left)
        (monotone_compactOpenImage V hij.right)) hj q x).symm


end PLaplaceGenus.CompactSupportMV

#print axioms PLaplaceGenus.CompactSupportMV.biprodReadout_comp_fromBiprod
#print axioms PLaplaceGenus.CompactSupportMV.interReadout_natural
