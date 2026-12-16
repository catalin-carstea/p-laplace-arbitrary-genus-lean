import CompactSupportMayerVietorisRelative
import RelativeCochainConnectingLifts
import RelativeCochainAmbientPull
import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative

noncomputable section

open Set CategoryTheory Limits HomologicalComplex TopologicalSpace

namespace PLaplaceGenus

universe w v u

attribute [local instance] TopPair.mono_toSSetPair_map_ofInclusionMap_inclusion_left
  TopPair.mono_toSSetPair_map_ofInclusionMap_inclusion_right

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type v) [Ring k] [Linear k C] (M : C)
  {X : TopCat.{w}} {S T : Set X}

private abbrev P (A : Set X) := TopPair.ofSubset Aᶜ

private abbrev pairPull {A B : TopPair.{w}} (f : A ⟶ B) :=
  TopPair.singularCochainComplexMap (R := R) (k := k) (M := M) f

private abbrev coRel (A : Set X) := (P A).singularCochainComplex R k M
private abbrev coAbs := X.singularCochainComplex R k M

private abbrev absPull (A : Set X) : coRel R k M A ⟶ coAbs (X := X) R k M :=
  ambientCochainPull R k M (P := TopPair.toSSetPair.obj (P A)) (𝟙 _)

private def coverPairIso (A : Set X) :
    TopPair.ofInclusion (supportSubsetUniv A) ≅ P A :=
  TopPair.ofInclusionIsoOfSubset (supportSubsetUniv A) mem_univ (fun _ => Iff.rfl)

/-- A class and its support connecting class have cocycles for which the
ambient cochain of the first is a difference of two supported cochains
with common differential the ambient cochain of the second. -/
theorem exists_cohomologySupportConnecting_cocycle_lifts
    (hS : IsClosed S) (hT : IsClosed T) (p q : ℕ) (h : p + 1 = q)
    (a : (coRel R k M (S ∪ T)).homology p) :
    ∃ (α : (coRel R k M (S ∪ T)).cycles p) (β : (coRel R k M (S ∩ T)).cycles q)
      (u : (coRel R k M S).X p) (v : (coRel R k M T).X p),
      (coRel R k M (S ∪ T)).homologyπ p α = a ∧
      (coRel R k M (S ∩ T)).homologyπ q β = cohomologySupportConnecting R k M hS hT p q h a ∧
      (absPull R k M S).f p u - (absPull R k M T).f p v =
        (absPull R k M (S ∪ T)).f p ((coRel R k M (S ∪ T)).iCycles p α) ∧
      (coAbs (X := X) R k M).d p q ((absPull R k M S).f p u) =
        (absPull R k M (S ∩ T)).f q ((coRel R k M (S ∩ T)).iCycles q β) ∧
      (coAbs (X := X) R k M).d p q ((absPull R k M T).f p v) =
        (absPull R k M (S ∩ T)).f q ((coRel R k M (S ∩ T)).iCycles q β) := by
  let hS' := supportSubsetUniv S
  let hT' := supportSubsetUniv T
  let i := supportUnionIso S T
  let j := supportIntersectionIso S T
  let m := TopCat.smallSingularPairToUnion hS' hT'
  let F := TopPair.toSSetPair
  let vS := (coverPairIso S).inv
  let vT := (coverPairIso T).inv
  let t := TopPair.ofInclusionMap (inter_subset_inter hS' hT') hS'
    (ContinuousMap.inclusion inter_subset_left) (fun _ hx => inter_subset_left hx)
  let l := TopPair.ofInclusionMap (inter_subset_inter hS' hT') hT'
    (ContinuousMap.inclusion inter_subset_right) (fun _ hx => inter_subset_right hx)
  let r := TopCat.toSmallSingularPair hS' hT' hS' (i := 0)
    (Matrix.cons_val_zero (univ : Set X) ![univ]).superset (Matrix.cons_val_zero Sᶜ ![Tᶜ]).superset
  let b := TopCat.toSmallSingularPair hS' hT' hT' (i := 1)
    ((Matrix.cons_val_one (univ : Set X) ![univ]).trans (Matrix.cons_val_zero univ ![])).superset
    ((Matrix.cons_val_one Sᶜ ![Tᶜ]).trans (Matrix.cons_val_zero Tᶜ ![])).superset
  let f₁ := (F.map i.inv).right
  let f₂ := (F.map vS).right
  let f₃ := (F.map vT).right
  have ht : f₁ ≫ (F.map t).right = f₂ := by
    change (F.map (i.inv ≫ t)).right = _
    erw [TopPair.toSSetPair_map_right]
    unfold f₂
    erw [TopPair.toSSetPair_map_right]
    congr 1
  have hl : f₁ ≫ (F.map l).right = f₃ := by
    change (F.map (i.inv ≫ l)).right = _
    erw [TopPair.toSSetPair_map_right]
    unfold f₃
    erw [TopPair.toSSetPair_map_right]
    congr 1
  have sqL := TopCat.isPushout_toSmallSingularPair_left hS' hT'
  have sqR := TopCat.isPushout_toSmallSingularPair_right hS' hT'
  have hr : f₂ ≫ r.right ≫ m.right ≫ (F.map j.hom).right = 𝟙 _ := by
    have he := TopCat.toSmallSingularPair_comp_smallSingularPairToUnion hS' hT' hS'
      (Matrix.cons_val_zero (univ : Set X) ![univ]).superset (Matrix.cons_val_zero Sᶜ ![Tᶜ]).superset
      Set.subset_union_left Set.subset_union_left
    change r ≫ m = _ at he
    have her := congrArg (fun f : F.obj (TopPair.ofInclusion hS') ⟶
      F.obj (TopPair.ofInclusion (union_subset_union hS' hT')) => f.right) he
    change r.right ≫ m.right = _ at her
    erw [reassoc_of% her]
    unfold f₂ F
    erw [TopPair.toSSetPair_map_right, TopPair.toSSetPair_map_right,
      TopPair.toSSetPair_map_right, ← Functor.map_comp, ← Functor.map_comp]
    change TopCat.toSSet.map (𝟙 X) = _
    exact CategoryTheory.Functor.map_id _ _
  have hb : f₃ ≫ b.right ≫ m.right ≫ (F.map j.hom).right = 𝟙 _ := by
    have he : (F.map l).right ≫ b.right = (F.map t).right ≫ r.right := sqR.w.symm
    erw [← hl, Category.assoc, reassoc_of% he, ← Category.assoc f₁, ht]
    exact hr
  obtain ⟨β,hβ⟩ := moduleCat_homologyπ_surjective (coRel R k M (S ∩ T)) q
    (cohomologySupportConnecting R k M hS hT p q h a)
  let β' := cyclesMap (pairPull R k M j.hom ≫
    SSetPair.cochainComplexMap (R := R) (k := k) (M := M) m) q β
  let a' := TopPair.singularCohomologyMap (R := R) (k := k) (M := M) i.hom p a
  have hδβ : SSetPair.mayerVietorisCochainδ R k M sqL sqR p q h a' =
      ((TopCat.smallSingularPair hS' hT').chainComplex R |>.linearYonedaObj k M).homologyπ q β' := by
    unfold β'
    have hβNat := ConcreteCategory.congr_hom (homologyπ_naturality (pairPull R k M j.hom ≫
      SSetPair.cochainComplexMap (R := R) (k := k) (M := M) m) q).symm β
    change ((TopCat.smallSingularPair hS' hT').chainComplex R |>.linearYonedaObj k M).homologyπ q β' =
      homologyMap (pairPull R k M j.hom ≫
        SSetPair.cochainComplexMap (R := R) (k := k) (M := M) m) q
          ((coRel R k M (S ∩ T)).homologyπ q β) at hβNat
    rw [hβ] at hβNat
    have hδ := TopCat.singularCohomologyPairMayerVietorisδ_comp_homologyMap R k M hS' hT'
      univ_open_union_univ univ_open_union_univ
      (hS.isOpen_compl.preimage continuous_subtype_val)
      (hT.isOpen_compl.preimage continuous_subtype_val) p q h
    let jInv := TopPair.singularCohomologyMap (R := R) (k := k) (M := M) j.inv q
    let jHom := TopPair.singularCohomologyMap (R := R) (k := k) (M := M) j.hom q
    have hiJ : jInv ≫ jHom = 𝟙 _ := by
      unfold jInv jHom
      rw [← TopPair.singularCohomologyMap_comp, j.hom_inv_id, TopPair.singularCohomologyMap_id]
    have hComp :
        cohomologySupportConnecting R k M hS hT p q h ≫
          homologyMap (pairPull R k M j.hom ≫
            SSetPair.cochainComplexMap (R := R) (k := k) (M := M) m) q =
        TopPair.singularCohomologyMap i.hom p ≫
          SSetPair.mayerVietorisCochainδ R k M sqL sqR p q h := by
      rw [homologyMap_comp]
      change (TopPair.singularCohomologyMap i.hom p ≫ _ ≫ jInv) ≫ jHom ≫ _ = _
      erw [Category.assoc, Category.assoc, ← Category.assoc jInv, hiJ, Category.id_comp]
      exact congrArg (TopPair.singularCohomologyMap i.hom p ≫ ·) hδ
    exact (ConcreteCategory.congr_hom hComp a).symm.trans hβNat.symm
  obtain ⟨u,v,α,hu,hv,huv,hα⟩ := exists_relative_mayerVietoris_cochain_lifts
    R k M sqL sqR p q h a' β' hδβ
  refine ⟨cyclesMap (pairPull R k M i.inv) p α, β,
    (pairPull R k M vS).f p u, (pairPull R k M vT).f p v, ?_,hβ,?_,?_,?_⟩
  · have hαNat := ConcreteCategory.congr_hom
      (homologyπ_naturality (pairPull R k M i.inv) p).symm α
    change (coRel R k M (S ∪ T)).homologyπ p (cyclesMap (pairPull R k M i.inv) p α) =
      homologyMap (pairPull R k M i.inv) p
        (((TopPair.ofInclusion (inter_subset_inter hS' hT')).singularCochainComplex R k M).homologyπ p α) at hαNat
    erw [hα] at hαNat
    erw [hαNat]
    change TopPair.singularCohomologyMap i.inv p (TopPair.singularCohomologyMap i.hom p a) = a
    rw [← TopPair.singularCohomologyMap_comp_apply, i.inv_hom_id,
      TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply]
  · have hs := congrArg (fun z => (ambientCochainPull R k M f₁).f p z) huv
    have hSu := ambientCochainPull_map_apply R k M (F.map vS) (𝟙 _) p u
    have hTu := ambientCochainPull_map_apply R k M (F.map vT) (𝟙 _) p v
    have hα' := ambientCochainPull_map_apply R k M (F.map i.inv) (𝟙 _) p
      (((TopPair.ofInclusion (inter_subset_inter hS' hT')).singularCochainComplex R k M).iCycles p α)
    have hLt := ambientCochainPull_map_apply R k M (F.map t) f₁ p u
    have hRt := ambientCochainPull_map_apply R k M (F.map l) f₁ p v
    erw [ht] at hLt
    erw [hl] at hRt
    have hi := ConcreteCategory.congr_hom (cyclesMap_i (pairPull R k M i.inv) p) α
    change (coRel R k M (S ∪ T)).iCycles p (cyclesMap (pairPull R k M i.inv) p α) =
      (pairPull R k M i.inv).f p (((TopPair.ofInclusion (inter_subset_inter hS' hT')).singularCochainComplex R k M).iCycles p α) at hi
    erw [Category.id_comp] at hSu hTu hα'
    erw [hi, hSu, hTu, ← hLt, ← hRt, ← map_sub]
    exact hs.trans hα'.symm
  · have hLeft := ambientCochainPull_map_apply R k M (F.map vS) (𝟙 _) p u
    have hr' := ambientCochainPull_map_apply R k M r f₂ q
      (((TopCat.smallSingularPair hS' hT').chainComplex R).linearYonedaObj k M |>.iCycles q β')
    have hβ' := ConcreteCategory.congr_hom (cyclesMap_i
      (pairPull R k M j.hom ≫ SSetPair.cochainComplexMap (R := R) (k := k) (M := M) m) q) β
    change _ = (pairPull R k M j.hom ≫
      SSetPair.cochainComplexMap (R := R) (k := k) (M := M) m).f q _ at hβ'
    erw [HomologicalComplex.comp_f,ConcreteCategory.comp_apply] at hβ'
    erw [hLeft, Category.id_comp, HomologicalComplex.Hom.comm_apply, hu, hr', hβ']
    erw [ambientCochainPull_map_apply, ambientCochainPull_map_apply,Category.assoc,Category.assoc,hr]
    rfl
  · have hRight := ambientCochainPull_map_apply R k M (F.map vT) (𝟙 _) p v
    have hb' := ambientCochainPull_map_apply R k M b f₃ q
      (((TopCat.smallSingularPair hS' hT').chainComplex R).linearYonedaObj k M |>.iCycles q β')
    have hβ' := ConcreteCategory.congr_hom (cyclesMap_i
      (pairPull R k M j.hom ≫ SSetPair.cochainComplexMap (R := R) (k := k) (M := M) m) q) β
    change _ = (pairPull R k M j.hom ≫
      SSetPair.cochainComplexMap (R := R) (k := k) (M := M) m).f q _ at hβ'
    erw [HomologicalComplex.comp_f,ConcreteCategory.comp_apply] at hβ'
    erw [hRight, Category.id_comp, HomologicalComplex.Hom.comm_apply, hv, hb', hβ']
    erw [ambientCochainPull_map_apply, ambientCochainPull_map_apply,Category.assoc,Category.assoc,hb]
    rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_cohomologySupportConnecting_cocycle_lifts
