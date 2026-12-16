import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Pair

noncomputable section

open Set CategoryTheory Limits TopologicalSpace

namespace PLaplaceGenus

universe w v u

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type v) [Ring k] [Linear k C] (M : C) {X : TopCat.{w}}

abbrev supportSubsetUniv (S : Set X) : Sᶜ ⊆ (univ : Set X) := subset_univ _

def supportUnionIso (S T : Set X) :
    TopPair.ofInclusion (inter_subset_inter (supportSubsetUniv S) (supportSubsetUniv T)) ≅
      TopPair.ofSubset (S ∪ T)ᶜ :=
  TopPair.ofInclusionIsoOfSubset (t := (univ : Set X) ∩ univ)
    (inter_subset_inter (supportSubsetUniv S) (supportSubsetUniv T))
    (fun _ => ⟨mem_univ _,mem_univ _⟩)
    (fun _ => by rw [Set.compl_union])

def supportIntersectionIso (S T : Set X) :
    TopPair.ofInclusion (union_subset_union (supportSubsetUniv S) (supportSubsetUniv T)) ≅
      TopPair.ofSubset (S ∩ T)ᶜ :=
  TopPair.ofInclusionIsoOfSubset _ (fun _ => Or.inl (mem_univ _))
    (fun _ => by rw [Set.compl_inter])

theorem univ_open_union_univ :
    IsOpen ((↑) ⁻¹' (univ : Set X) : Set ↥((univ : Set X) ∪ univ)) := by simp

def supportPairsConnecting {S T : Set X} (hS : IsClosed S) (hT : IsClosed T)
    (p q : ℕ) (h : p + 1 = q) :=
  TopCat.singularCohomologyPairMayerVietorisδ R k M
    (supportSubsetUniv S) (supportSubsetUniv T) univ_open_union_univ univ_open_union_univ
    (hS.isOpen_compl.preimage continuous_subtype_val)
    (hT.isOpen_compl.preimage continuous_subtype_val) p q h

/-- The relative Mayer–Vietoris connecting morphism in support form. Its
source is supported in the union and its target in the intersection. -/
def cohomologySupportConnecting {S T : Set X} (hS : IsClosed S) (hT : IsClosed T)
    (p q : ℕ) (h : p + 1 = q) :
    (TopPair.ofSubset (S ∪ T)ᶜ).singularCohomology R k M p ⟶
      (TopPair.ofSubset (S ∩ T)ᶜ).singularCohomology R k M q :=
  TopPair.singularCohomologyMap (supportUnionIso S T).hom p ≫
    supportPairsConnecting R k M hS hT p q h ≫
    TopPair.singularCohomologyMap (supportIntersectionIso S T).inv q

private def supportPairInclusion {S T : Set X} (h : S ⊆ T) :
    TopPair.ofSubset Tᶜ ⟶ TopPair.ofSubset Sᶜ :=
  TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl h)

private def supportUnionsInclusion {S T S' T' : Set X}
    (hS : S ⊆ S') (hT : T ⊆ T') :
    TopPair.ofInclusion (inter_subset_inter (supportSubsetUniv S') (supportSubsetUniv T')) ⟶
      TopPair.ofInclusion (inter_subset_inter (supportSubsetUniv S) (supportSubsetUniv T)) :=
  TopPair.ofInclusionMap _ _ (ContinuousMap.inclusion subset_rfl) fun _ hx =>
    ⟨compl_subset_compl.mpr hS hx.1,compl_subset_compl.mpr hT hx.2⟩

private def supportIntersectionsInclusion {S T S' T' : Set X}
    (hS : S ⊆ S') (hT : T ⊆ T') :
    TopPair.ofInclusion (union_subset_union (supportSubsetUniv S') (supportSubsetUniv T')) ⟶
      TopPair.ofInclusion (union_subset_union (supportSubsetUniv S) (supportSubsetUniv T)) :=
  TopPair.ofInclusionMap _ _ (ContinuousMap.inclusion subset_rfl) fun _ hx =>
    by
      rcases hx with hs | ht
      · exact Or.inl (compl_subset_compl.mpr hS hs)
      · exact Or.inr (compl_subset_compl.mpr hT ht)

/-- Naturality of the connecting morphism under enlargement of both
closed supports. -/
theorem cohomologySupportConnecting_naturality {S T S' T' : Set X}
    (hS : IsClosed S) (hT : IsClosed T) (hS' : IsClosed S') (hT' : IsClosed T')
    (hSS' : S ⊆ S') (hTT' : T ⊆ T') (p q : ℕ) (h : p + 1 = q) :
    TopCat.singularCohomologyComplRestrict R k M (union_subset_union hSS' hTT') p ≫
        cohomologySupportConnecting R k M hS' hT' p q h =
      cohomologySupportConnecting R k M hS hT p q h ≫
        TopCat.singularCohomologyComplRestrict R k M (inter_subset_inter hSS' hTT') q := by
  have hUnion : supportUnionsInclusion hSS' hTT' ≫ (supportUnionIso S T).hom =
      (supportUnionIso S' T').hom ≫ supportPairInclusion (union_subset_union hSS' hTT') := by
    ext : 2 <;> rfl
  have hInter : (supportIntersectionIso S' T').inv ≫ supportIntersectionsInclusion hSS' hTT' =
      supportPairInclusion (inter_subset_inter hSS' hTT') ≫ (supportIntersectionIso S T).inv := by
    ext : 2 <;> rfl
  have hnat := TopCat.singularCohomologyPairMayerVietorisδ_naturality_of_subset R k M
    (supportSubsetUniv S') (supportSubsetUniv T') univ_open_union_univ univ_open_union_univ
    (hS'.isOpen_compl.preimage continuous_subtype_val)
    (hT'.isOpen_compl.preimage continuous_subtype_val)
    (supportSubsetUniv S) (supportSubsetUniv T) univ_open_union_univ univ_open_union_univ
    (hS.isOpen_compl.preimage continuous_subtype_val)
    (hT.isOpen_compl.preimage continuous_subtype_val)
    subset_rfl subset_rfl (compl_subset_compl.mpr hSS') (compl_subset_compl.mpr hTT') p q h
  change supportPairsConnecting R k M hS hT p q h ≫
      TopPair.singularCohomologyMap (supportIntersectionsInclusion hSS' hTT') q =
    TopPair.singularCohomologyMap (supportUnionsInclusion hSS' hTT') p ≫
      supportPairsConnecting R k M hS' hT' p q h at hnat
  change TopPair.singularCohomologyMap (supportPairInclusion (union_subset_union hSS' hTT')) p ≫
      cohomologySupportConnecting R k M hS' hT' p q h =
    cohomologySupportConnecting R k M hS hT p q h ≫
      TopPair.singularCohomologyMap (supportPairInclusion (inter_subset_inter hSS' hTT')) q
  simp only [cohomologySupportConnecting, Category.assoc]
  rw [← TopPair.singularCohomologyMap_comp_assoc, ← hUnion, TopPair.singularCohomologyMap_comp_assoc,
    ← reassoc_of% hnat, ← TopPair.singularCohomologyMap_comp, hInter,
    TopPair.singularCohomologyMap_comp]

end PLaplaceGenus

#print axioms PLaplaceGenus.cohomologySupportConnecting_naturality
