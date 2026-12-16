import CompactSupportMayerVietorisRelative

noncomputable section

open Set CategoryTheory Limits TopologicalSpace

namespace PLaplaceGenus

universe w v u

set_option maxHeartbeats 2300000

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type v) [Ring k] [Linear k C] (M : C)
  {X : TopCat.{w}}

private abbrev supportCohomology (S : Set X) (p : ℕ) :=
  (TopPair.ofSubset Sᶜ).singularCohomology R k M p

private abbrev restrictSupport {S T : Set X} (h : S ⊆ T) (p : ℕ) :=
  TopCat.singularCohomologyComplRestrict R k M h p

variable (S T : Set X)

/-- At a pair of closed supports, the first support-form Mayer–Vietoris
map is extension to the two larger supports with opposite signs. -/
def cohomologySupportToBiprod (p : ℕ) :
    supportCohomology R k M (S ∩ T) p ⟶
      supportCohomology R k M S p ⊞ supportCohomology R k M T p :=
  biprod.lift (restrictSupport R k M (inter_subset_left : S ∩ T ⊆ S) p)
    (-restrictSupport R k M (inter_subset_right : S ∩ T ⊆ T) p)

/-- At a pair of closed supports, the second support-form Mayer–Vietoris
map is the sum of extensions to the union support. -/
def cohomologySupportFromBiprod (p : ℕ) :
    supportCohomology R k M S p ⊞ supportCohomology R k M T p ⟶
      supportCohomology R k M (S ∪ T) p :=
  biprod.desc (restrictSupport R k M (subset_union_left : S ⊆ S ∪ T) p)
    (restrictSupport R k M (subset_union_right : T ⊆ S ∪ T) p)

private def cohoIso {A B : TopPair.{w}} (e : A ≅ B) (p : ℕ) :
    B.singularCohomology R k M p ≅ A.singularCohomology R k M p :=
  { hom := TopPair.singularCohomologyMap (R := R) (k := k) (M := M) e.hom p
    inv := TopPair.singularCohomologyMap (R := R) (k := k) (M := M) e.inv p
    hom_inv_id := by rw [← TopPair.singularCohomologyMap_comp, e.inv_hom_id, TopPair.singularCohomologyMap_id]
    inv_hom_id := by rw [← TopPair.singularCohomologyMap_comp, e.hom_inv_id, TopPair.singularCohomologyMap_id] }

private abbrev coverOneIso (A : Set X) :
    TopPair.ofInclusion (supportSubsetUniv A) ≅ TopPair.ofSubset Aᶜ :=
  TopPair.ofInclusionIsoOfSubset (supportSubsetUniv A) mem_univ fun _ => Iff.rfl

private abbrev isoUnion (p : ℕ) :=
  cohoIso R k M (supportUnionIso S T) p

private abbrev isoInter (p : ℕ) :=
  cohoIso R k M (supportIntersectionIso S T) p

private def negIso {P Q : ModuleCat.{v} k} (e : P ≅ Q) : P ≅ Q where
  hom := -e.hom
  inv := -e.inv
  hom_inv_id := by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, e.hom_inv_id]
  inv_hom_id := by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, e.inv_hom_id]

private abbrev isoBiprod (p : ℕ) :=
  biprod.mapIso (cohoIso R k M (coverOneIso S) p) (negIso k (cohoIso R k M (coverOneIso T) p))

private abbrev rawFromBiprod (p : ℕ) :=
  TopCat.singularCohomologyPairMayerVietorisFromBiprod R k M (supportSubsetUniv S)
    (supportSubsetUniv T) p

private abbrev rawToBiprod (p : ℕ) :=
  TopCat.singularCohomologyPairMayerVietorisToBiprod R k M (supportSubsetUniv S)
    (supportSubsetUniv T) p

variable {S T}

private theorem support_fromBiprod_hom (p : ℕ) :
    cohomologySupportFromBiprod R k M S T p ≫ (isoUnion R k M S T p).hom =
      (isoBiprod R k M S T p).hom ≫ rawFromBiprod R k M S T p := by
  have leftSq : _ ≫ (coverOneIso S).hom = (supportUnionIso S T).hom ≫ _ :=
    TopPair.ofInclusionMap_inclusion_comp_ofInclusionIsoOfSubset_hom _ _ _ _
      Set.inter_subset_left (fun _ hx => Set.inter_subset_left hx)
      (TopCat.mapsTo_id_compl (S := S) (T := S ∪ T) Set.subset_union_left)
  have rightSq : _ ≫ (coverOneIso T).hom = (supportUnionIso S T).hom ≫ _ :=
    TopPair.ofInclusionMap_inclusion_comp_ofInclusionIsoOfSubset_hom _ _ _ _
      Set.inter_subset_right (fun _ hx => Set.inter_subset_right hx)
      (TopCat.mapsTo_id_compl (S := T) (T := S ∪ T) Set.subset_union_right)
  apply biprod.hom_ext'
  · change biprod.inl ≫ cohomologySupportFromBiprod R k M S T p ≫ (isoUnion R k M S T p).hom =
      biprod.inl ≫ (isoBiprod R k M S T p).hom ≫ rawFromBiprod R k M S T p
    unfold cohomologySupportFromBiprod
    rw [biprod.inl_desc_assoc, biprod.mapIso_hom, biprod.inl_map_assoc]
    rw [rawFromBiprod, TopCat.inl_singularCohomologyPairMayerVietorisFromBiprod]
    unfold isoUnion cohoIso restrictSupport TopCat.singularCohomologyComplRestrict
    rw [← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp, leftSq]
  · change biprod.inr ≫ cohomologySupportFromBiprod R k M S T p ≫ (isoUnion R k M S T p).hom =
      biprod.inr ≫ (isoBiprod R k M S T p).hom ≫ rawFromBiprod R k M S T p
    unfold cohomologySupportFromBiprod
    rw [biprod.inr_desc_assoc, biprod.mapIso_hom, biprod.inr_map_assoc]
    rw [rawFromBiprod, TopCat.inr_singularCohomologyPairMayerVietorisFromBiprod]
    unfold negIso
    rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
    unfold isoUnion cohoIso restrictSupport TopCat.singularCohomologyComplRestrict
    rw [← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp, rightSq]

private theorem support_toBiprod_hom (p : ℕ) :
    cohomologySupportToBiprod R k M S T p ≫ (isoBiprod R k M S T p).hom =
      (isoInter R k M S T p).hom ≫ rawToBiprod R k M S T p := by
  have leftSq : _ ≫ (supportIntersectionIso S T).hom = (coverOneIso S).hom ≫ _ :=
    TopPair.ofInclusionMap_inclusion_comp_ofInclusionIsoOfSubset_hom _ _ _ _
      Set.subset_union_left (fun _ hx => Set.subset_union_left hx)
      (TopCat.mapsTo_id_compl (S := S ∩ T) (T := S) Set.inter_subset_left)
  have rightSq : _ ≫ (supportIntersectionIso S T).hom = (coverOneIso T).hom ≫ _ :=
    TopPair.ofInclusionMap_inclusion_comp_ofInclusionIsoOfSubset_hom _ _ _ _
      Set.subset_union_right (fun _ hx => Set.subset_union_right hx)
      (TopCat.mapsTo_id_compl (S := S ∩ T) (T := T) Set.inter_subset_right)
  apply biprod.hom_ext
  · change (cohomologySupportToBiprod R k M S T p ≫ (isoBiprod R k M S T p).hom) ≫ biprod.fst =
      ((isoInter R k M S T p).hom ≫ rawToBiprod R k M S T p) ≫ biprod.fst
    unfold cohomologySupportToBiprod
    rw [Category.assoc, biprod.mapIso_hom, biprod.map_fst, biprod.lift_fst_assoc,
      Category.assoc,rawToBiprod,TopCat.singularCohomologyPairMayerVietorisToBiprod_fst]
    unfold isoInter cohoIso restrictSupport TopCat.singularCohomologyComplRestrict
    rw [← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp, leftSq]
  · change (cohomologySupportToBiprod R k M S T p ≫ (isoBiprod R k M S T p).hom) ≫ biprod.snd =
      ((isoInter R k M S T p).hom ≫ rawToBiprod R k M S T p) ≫ biprod.snd
    unfold cohomologySupportToBiprod
    rw [Category.assoc, biprod.mapIso_hom, biprod.map_snd, biprod.lift_snd_assoc,
      Category.assoc,rawToBiprod,TopCat.singularCohomologyPairMayerVietorisToBiprod_snd]
    unfold negIso
    rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
    unfold isoInter cohoIso restrictSupport TopCat.singularCohomologyComplRestrict
    rw [← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp, rightSq]

private theorem support_connecting_hom (hS : IsClosed S) (hT : IsClosed T)
    (p q : ℕ) (h : p + 1 = q) :
    cohomologySupportConnecting R k M hS hT p q h ≫ (isoInter R k M S T q).hom =
      (isoUnion R k M S T p).hom ≫ supportPairsConnecting R k M hS hT p q h := by
  change (isoUnion R k M S T p).hom ≫ supportPairsConnecting R k M hS hT p q h ≫
    (isoInter R k M S T q).inv ≫ (isoInter R k M S T q).hom = _
  rw [Iso.inv_hom_id,Category.comp_id]

variable (hS : IsClosed S) (hT : IsClosed T) (p q : ℕ) (h : p + 1 = q)

theorem cohomologySupportFromBiprod_connecting :
    cohomologySupportFromBiprod R k M S T p ≫ cohomologySupportConnecting R k M hS hT p q h = 0 := by
  rw [← cancel_mono (isoInter R k M S T q).hom,Category.assoc,zero_comp,
    support_connecting_hom,← Category.assoc,support_fromBiprod_hom,Category.assoc]
  simp only [rawFromBiprod,supportPairsConnecting,
    TopCat.singularCohomologyPairMayerVietorisFromBiprod_δ,comp_zero]

theorem cohomologySupportConnecting_toBiprod :
    cohomologySupportConnecting R k M hS hT p q h ≫ cohomologySupportToBiprod R k M S T q = 0 := by
  rw [← cancel_mono (isoBiprod R k M S T q).hom,Category.assoc,zero_comp,
    support_toBiprod_hom,← Category.assoc,support_connecting_hom,Category.assoc]
  simp only [rawToBiprod,supportPairsConnecting,
    TopCat.singularCohomologyPairMayerVietorisδ_toBiprod,comp_zero]

/-- The relative support-form sequence is exact at the union-support
term immediately before the connecting map. -/
theorem cohomologySupport_exact_at_union :
    (ShortComplex.mk _ _ (cohomologySupportFromBiprod_connecting R k M hS hT p q h)).Exact := by
  have hp := TopCat.singularCohomologyPairMayerVietoris_exact₃ R k M
    (supportSubsetUniv S) (supportSubsetUniv T) univ_open_union_univ univ_open_union_univ
    (hS.isOpen_compl.preimage continuous_subtype_val)
    (hT.isOpen_compl.preimage continuous_subtype_val) p q h
  refine (ShortComplex.exact_iff_of_iso ?_).2 hp
  exact ShortComplex.isoMk (isoBiprod R k M S T p) (isoUnion R k M S T p) (isoInter R k M S T q)
    (support_fromBiprod_hom R k M p).symm (support_connecting_hom R k M hS hT p q h).symm

/-- The relative support-form sequence is exact at the intersection-support
term immediately after the connecting map. -/
theorem cohomologySupport_exact_at_intersection :
    (ShortComplex.mk _ _ (cohomologySupportConnecting_toBiprod R k M hS hT p q h)).Exact := by
  have hp := TopCat.singularCohomologyPairMayerVietoris_exact₁ R k M
    (supportSubsetUniv S) (supportSubsetUniv T) univ_open_union_univ univ_open_union_univ
    (hS.isOpen_compl.preimage continuous_subtype_val)
    (hT.isOpen_compl.preimage continuous_subtype_val) p q h
  refine (ShortComplex.exact_iff_of_iso ?_).2 hp
  exact ShortComplex.isoMk (isoUnion R k M S T p) (isoInter R k M S T q) (isoBiprod R k M S T q)
    (support_connecting_hom R k M hS hT p q h).symm (support_toBiprod_hom R k M q).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.cohomologySupport_exact_at_union
#print axioms PLaplaceGenus.cohomologySupport_exact_at_intersection
