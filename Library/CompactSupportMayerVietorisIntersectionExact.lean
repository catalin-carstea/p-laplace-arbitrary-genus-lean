import CompactSupportMayerVietorisReadout

noncomputable section

set_option maxHeartbeats 1800000
set_option linter.style.haveILetI false

open Set CategoryTheory Limits TopologicalSpace Topology Opens

namespace PLaplaceGenus

open CompactSupportMV

universe v u

variable {C : Type u} [Category.{v} C] [HasCoproducts.{v} C] [Abelian C]
  (R : C) (k : Type v) [Ring k] [Linear k C] (M : C)
  {X : TopCat.{v}} [T2Space X] (U V : Opens X)

private theorem interReadout_comp_toBiprod (q : ℕ) (i : CompactSupportPair U V) :
    interReadout R k M U V q i ≫ TopCat.compactSupportCohomologyι (R := R) (k := k) (M := M) (X := Y (U ⊓ V)) q (K U V i) ≫
      TopCat.compactSupportCohomologyMayerVietorisToBiprod R k M U V q =
    cohomologySupportToBiprod R k M (S U V i) (T U V i) q ≫
      biprod.map (leftReadout R k M U V q i) (rightReadout R k M U V q i) := by
  apply biprod.hom_ext
  · simp only [Category.assoc,TopCat.compactSupportCohomologyMayerVietorisToBiprod_fst,
      biprod.map_fst,cohomologySupportToBiprod,biprod.lift_fst_assoc]
    apply ConcreteCategory.hom_ext
    intro z
    unfold interReadout leftReadout excision
    erw [TopCat.singularCohomologyComplCompactsMapIso_hom, TopCat.singularCohomologyComplCompactsMapIso_hom]
    simp only [ConcreteCategory.comp_apply]
    let hA := (compactOpenImage_compactSupportIntersection U V i).ge
    let hB := (compactOpenImage_compactSupportIntersection U V i).trans_subset inter_subset_left
    have he := TopCat.compactSupportCohomologyExtend_compactSupportCohomologyι_singularCohomologyComplCompactsMap
      (R := R) (k := k) (M := M) U.isOpenEmbedding
      (isOpenEmbedding_toTopCat_map (homOfLE inf_le_left))
      (U ⊓ V).isOpenEmbedding (toTopCat_map_comp_inclusion' _) (K := i.left)
      hB (restrictSupport R k M hA q z)
    exact he.trans (congrArg (fun y =>
      TopCat.compactSupportCohomologyι (R := R) (k := k) (M := M) (X := Y U) q i.left
        (TopCat.singularCohomologyComplCompactsMap U.isOpenEmbedding.injective i.left q y))
      (TopCat.singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict hA hB q z))
  · simp only [Category.assoc, TopCat.compactSupportCohomologyMayerVietorisToBiprod_snd,
      biprod.map_snd, cohomologySupportToBiprod, biprod.lift_snd_assoc]
    apply ConcreteCategory.hom_ext
    intro z
    unfold interReadout rightReadout excision
    erw [TopCat.singularCohomologyComplCompactsMapIso_hom, TopCat.singularCohomologyComplCompactsMapIso_hom]
    simp only [ConcreteCategory.comp_apply, ModuleCat.hom_neg, LinearMap.neg_apply, map_neg, neg_inj]
    let hA := (compactOpenImage_compactSupportIntersection U V i).ge
    let hB := (compactOpenImage_compactSupportIntersection U V i).trans_subset inter_subset_right
    have he := TopCat.compactSupportCohomologyExtend_compactSupportCohomologyι_singularCohomologyComplCompactsMap
      (R := R) (k := k) (M := M) V.isOpenEmbedding
      (isOpenEmbedding_toTopCat_map (homOfLE inf_le_right))
      (U ⊓ V).isOpenEmbedding (toTopCat_map_comp_inclusion' _) (K := i.right)
      hB (restrictSupport R k M hA q z)
    exact he.trans (congrArg (fun y =>
      TopCat.compactSupportCohomologyι (R := R) (k := k) (M := M) (X := Y V) q i.right
        (TopCat.singularCohomologyComplCompactsMap V.isOpenEmbedding.injective i.right q y))
      (TopCat.singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict hA hB q z))

private theorem compactSupport_connecting_toBiprod (hUV : U ⊔ V = ⊤)
    (p q : ℕ) (h : p + 1 = q) :
    compactSupportMayerVietorisConnecting R k M U V hUV p q h ≫
      TopCat.compactSupportCohomologyMayerVietorisToBiprod R k M U V q = 0 := by
  haveI := final_compactSupportUnion U V hUV
  have hc := (Functor.Final.isColimitWhiskerEquiv (monotone_compactSupportUnion U V).functor
    (colimit.cocone (X.compactSupportCohomologyDiagram R k M p))).symm (colimit.isColimit _)
  apply hc.hom_ext
  intro i
  change TopCat.compactSupportCohomologyι p (A U V i) ≫ (_ ≫ _) = _ ≫ 0
  have hzero := cohomologySupportConnecting_toBiprod R k M
    (compactOpenImage U i.left).isCompact.isClosed (compactOpenImage V i.right).isCompact.isClosed p q h
  have hi := interReadout_comp_toBiprod R k M U V q i
  erw [← Category.assoc, connecting_readout R k M U V hUV p q h i,
    Category.assoc, Category.assoc, hi, comp_zero]
  exact ((reassoc_of% hzero) _).trans zero_comp

/-- Exactness of the compact-support sequence at the intersection term after its connecting map. -/
theorem compactSupportMayerVietoris_exact_at_intersection (hUV : U ⊔ V = ⊤)
    (p q : ℕ) (h : p + 1 = q) :
    (ShortComplex.mk _ _ (compactSupport_connecting_toBiprod R k M U V hUV p q h)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨B, -, x₀, rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq x ⊥
  obtain ⟨i, hBi⟩ := (Monotone.final_functor_iff (monotone_compactSupportIntersection U V)).mp
    (final_compactSupportIntersection U V) B
  rw [← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply q hBi] at hx ⊢
  haveI := interReadout_isIso R k M U V q i
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective (interReadout R k M U V q i)).mp inferInstance
    (restrictSupport R k M hBi q x₀)
  change (TopCat.compactSupportCohomologyMayerVietorisToBiprod R k M U V q)
    (TopCat.compactSupportCohomologyι (R := R) (k := k) (M := M) (X := Y (U ⊓ V)) q (K U V i) (restrictSupport R k M hBi q x₀)) = 0 at hx
  rw [← ha] at hx ⊢
  have hb := ConcreteCategory.congr_hom (interReadout_comp_toBiprod R k M U V q i) a
  simp only [ConcreteCategory.comp_apply, hx] at hb
  have hL := congrArg (fun m => (biprod.fst : (Y U).compactSupportCohomology R k M q ⊞
    (Y V).compactSupportCohomology R k M q ⟶ _) m) hb
  have hR := congrArg (fun m => (biprod.snd : (Y U).compactSupportCohomology R k M q ⊞
    (Y V).compactSupportCohomology R k M q ⟶ _) m) hb
  change (biprod.fst : (Y U).compactSupportCohomology R k M q ⊞
    (Y V).compactSupportCohomology R k M q ⟶ _) 0 = (biprod.map (leftReadout R k M U V q i)
    (rightReadout R k M U V q i) ≫ biprod.fst) (cohomologySupportToBiprod R k M
      (S U V i) (T U V i) q a) at hL
  change (biprod.snd : (Y U).compactSupportCohomology R k M q ⊞
    (Y V).compactSupportCohomology R k M q ⟶ _) 0 = (biprod.map (leftReadout R k M U V q i)
    (rightReadout R k M U V q i) ≫ biprod.snd) (cohomologySupportToBiprod R k M
      (S U V i) (T U V i) q a) at hR
  simp only [map_zero,biprod.map_fst,biprod.map_snd, cohomologySupportToBiprod,
    ConcreteCategory.comp_apply,leftReadout,rightReadout] at hL hR
  let rL := restrictSupport R k M (inter_subset_left : S U V i ∩ T U V i ⊆ S U V i) q
  let rR := restrictSupport R k M (inter_subset_right : S U V i ∩ T U V i ⊆ T U V i) q
  have hproj₁ := ConcreteCategory.congr_hom (biprod.lift_fst rL (-rR)) a
  have hproj₂ := ConcreteCategory.congr_hom (biprod.lift_snd rL (-rR)) a
  have hzL := (congrArg (fun x => leftReadout R k M U V q i x) hproj₁).symm.trans hL.symm
  have hzR := (congrArg (fun x => rightReadout R k M U V q i x) hproj₂).symm.trans hR.symm
  change leftReadout R k M U V q i (rL a) = 0 at hzL
  change rightReadout R k M U V q i ((-rR) a) = 0 at hzR
  have hzR' : rightReadout R k M U V q i (rR a) = 0 := by
    simpa only [ModuleCat.hom_neg, LinearMap.neg_apply, map_neg, neg_eq_zero] using hzR
  obtain ⟨B₁, hB₁, hz₁⟩ := (TopCat.compactSupportCohomologyι_eq_zero_iff _).mp hzL
  obtain ⟨B₂, hB₂, hz₂⟩ := (TopCat.compactSupportCohomologyι_eq_zero_iff _).mp hzR'
  let j : CompactSupportPair U V := ⟨B₁,B₂⟩
  have hij : i ≤ j := ⟨hB₁,hB₂⟩
  let a' := restrictSupport R k M (inter_subset_inter (monotone_compactOpenImage U hij.left)
        (monotone_compactOpenImage V hij.right)) q a
  have hab₁ := ConcreteCategory.congr_hom
    (TopCat.singularCohomologyComplCompactsMapIso_hom_naturality
      (R := R) (k := k) (M := M) U.isOpenEmbedding hB₁ q)
    (restrictSupport R k M inter_subset_left q a)
  have hab₂ := ConcreteCategory.congr_hom
    (TopCat.singularCohomologyComplCompactsMapIso_hom_naturality
      (R := R) (k := k) (M := M) V.isOpenEmbedding hB₂ q)
    (restrictSupport R k M inter_subset_right q a)
  simp only [ConcreteCategory.comp_apply] at hab₁ hab₂
  have hleft : restrictSupport R k M (inter_subset_left : S U V j ∩ T U V j ⊆ S U V j) q a' = 0 := by
    apply (ModuleCat.mono_iff_injective (excision R k M U B₁ q).hom).mp inferInstance
    have heq :
        restrictSupport R k M (inter_subset_left : S U V j ∩ T U V j ⊆ S U V j) q a' =
        restrictSupport R k M (monotone_compactOpenImage U hB₁) q
          (restrictSupport R k M inter_subset_left q a) := by
      exact (TopCat.singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict
        (inter_subset_inter (monotone_compactOpenImage U hij.left)
          (monotone_compactOpenImage V hij.right)) inter_subset_left q a).trans
        (TopCat.singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict
          inter_subset_left (monotone_compactOpenImage U hB₁) q a).symm
    exact (congrArg (fun z => (excision R k M U B₁ q).hom z) heq).trans
      (hab₁.trans (hz₁.trans (map_zero (excision R k M U B₁ q).hom.hom).symm))
  have hright : restrictSupport R k M (inter_subset_right : S U V j ∩ T U V j ⊆ T U V j) q a' = 0 := by
    apply (ModuleCat.mono_iff_injective (excision R k M V B₂ q).hom).mp inferInstance
    have heq :
        restrictSupport R k M (inter_subset_right : S U V j ∩ T U V j ⊆ T U V j) q a' =
        restrictSupport R k M (monotone_compactOpenImage V hB₂) q
          (restrictSupport R k M inter_subset_right q a) := by
      exact (TopCat.singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict
        (inter_subset_inter (monotone_compactOpenImage U hij.left)
          (monotone_compactOpenImage V hij.right)) inter_subset_right q a).trans
        (TopCat.singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict
          inter_subset_right (monotone_compactOpenImage V hB₂) q a).symm
    exact (congrArg (fun z => (excision R k M V B₂ q).hom z) heq).trans
      (hab₂.trans (hz₂.trans (map_zero (excision R k M V B₂ q).hom.hom).symm))
  have ha' : cohomologySupportToBiprod R k M (S U V j) (T U V j) q a' = 0 := by
    rw [← ModuleCat.biprod_inl_fst_add_inr_snd_apply
      (cohomologySupportToBiprod R k M (S U V j) (T U V j) q a')]
    have hf := ConcreteCategory.congr_hom (biprod.lift_fst
      (restrictSupport R k M (inter_subset_left : S U V j ∩ T U V j ⊆ S U V j) q)
      (-restrictSupport R k M (inter_subset_right : S U V j ∩ T U V j ⊆ T U V j) q)) a'
    have hs := ConcreteCategory.congr_hom (biprod.lift_snd
      (restrictSupport R k M (inter_subset_left : S U V j ∩ T U V j ⊆ S U V j) q)
      (-restrictSupport R k M (inter_subset_right : S U V j ∩ T U V j ⊆ T U V j) q)) a'
    simp only [cohomologySupportToBiprod, ConcreteCategory.comp_apply] at hf hs ⊢
    rw [hf, hs, hleft]
    simp [hright]
  have hExact := cohomologySupport_exact_at_intersection R k M
    (compactOpenImage U j.left).isCompact.isClosed (compactOpenImage V j.right).isCompact.isClosed
    p q h
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp hExact a' ha'
  refine ⟨TopCat.compactSupportCohomologyι p (A U V j) b, ?_⟩
  have hδ := ConcreteCategory.congr_hom (connecting_readout R k M U V hUV p q h j) b
  change δ R k M U V p q h j b = a' at hb
  change _ = TopCat.compactSupportCohomologyι (R := R) (k := k) (M := M) (X := Y (U ⊓ V))
    q (K U V j) (interReadout R k M U V q j (δ R k M U V p q h j b)) at hδ
  rw [hb] at hδ
  change compactSupportMayerVietorisConnecting R k M U V hUV p q h
    (TopCat.compactSupportCohomologyι p (A U V j) b) =
    TopCat.compactSupportCohomologyι (R := R) (k := k) (M := M) (X := Y (U ⊓ V))
      q (K U V i) (interReadout R k M U V q i a)
  have hNat := ConcreteCategory.congr_hom (interReadout_natural R k M U V q hij) a
  exact hδ.trans ((congrArg
    (fun z => TopCat.compactSupportCohomologyι (R := R) (k := k) (M := M) (X := Y (U ⊓ V))
      q (K U V j) z) hNat.symm).trans
    (TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply q
      (monotone_compactSupportIntersection U V hij) (interReadout R k M U V q i a)))


end PLaplaceGenus

#print axioms PLaplaceGenus.compactSupportMayerVietoris_exact_at_intersection
