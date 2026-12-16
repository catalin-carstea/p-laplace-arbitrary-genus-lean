import CompactSupportMayerVietorisReadout

noncomputable section

set_option maxHeartbeats 1800000
set_option linter.style.haveILetI false

open Set CategoryTheory Limits TopologicalSpace Topology Opens

namespace PLaplaceGenus.CompactSupportMV

universe v u

variable {C : Type u} [Category.{v} C] [HasCoproducts.{v} C] [Abelian C]
  (R : C) (k : Type v) [Ring k] [Linear k C] (M : C)
  {X : TopCat.{v}} [T2Space X] (U V : Opens X)

theorem compactSupport_fromBiprod_connecting (hUV : U ⊔ V = ⊤)
    (p q : ℕ) (h : p + 1 = q) :
    TopCat.compactSupportCohomologyMayerVietorisFromBiprod R k M U V p ≫
      compactSupportMayerVietorisConnecting R k M U V hUV p q h = 0 := by
  let g := TopCat.compactSupportCohomologyMayerVietorisFromBiprod R k M U V p
  let d := compactSupportMayerVietorisConnecting R k M U V hUV p q h
  have hh (i : CompactSupportPair U V) :
      biprod.map (leftReadout R k M U V p i) (rightReadout R k M U V p i) ≫ g ≫ d = 0 := by
    have hzero := cohomologySupportFromBiprod_connecting R k M
      (compactOpenImage U i.left).isCompact.isClosed
      (compactOpenImage V i.right).isCompact.isClosed p q h
    erw [← Category.assoc, biprodReadout_comp_fromBiprod, Category.assoc,
      connecting_readout R k M U V hUV p q h i]
    exact ((reassoc_of% hzero) _).trans zero_comp
  change g ≫ d = 0
  apply biprod.hom_ext'
  · erw [← Category.assoc,
      show biprod.inl ≫ g = TopCat.compactSupportCohomologyExtend U.isOpenEmbedding p from
        TopCat.inl_compactSupportCohomologyMayerVietorisFromBiprod R k M U V p, comp_zero]
    apply TopCat.compactSupportCohomology_hom_ext
    intro B
    let i : CompactSupportPair U V := ⟨B, ⊥⟩
    erw [← cancel_epi (excision R k M U i.left p).hom, comp_zero, ← Category.assoc]
    change leftReadout R k M U V p i ≫ TopCat.compactSupportCohomologyExtend U.isOpenEmbedding p ≫ d = 0
    have hL := congrArg (fun f => biprod.inl ≫ f) (hh i)
    simpa only [biprod.inl_map_assoc, comp_zero, g,
      TopCat.inl_compactSupportCohomologyMayerVietorisFromBiprod_assoc] using hL
  · erw [← Category.assoc,
      show biprod.inr ≫ g = TopCat.compactSupportCohomologyExtend V.isOpenEmbedding p from
        TopCat.inr_compactSupportCohomologyMayerVietorisFromBiprod R k M U V p, comp_zero]
    apply TopCat.compactSupportCohomology_hom_ext
    intro B
    let i : CompactSupportPair U V := ⟨⊥, B⟩
    erw [← cancel_epi (excision R k M V i.right p).hom, comp_zero, ← Category.assoc]
    change rightReadout R k M U V p i ≫ TopCat.compactSupportCohomologyExtend V.isOpenEmbedding p ≫ d = 0
    have hR := congrArg (fun f => biprod.inr ≫ f) (hh i)
    simpa only [biprod.inr_map_assoc, comp_zero, g,
      TopCat.inr_compactSupportCohomologyMayerVietorisFromBiprod_assoc] using hR

end PLaplaceGenus.CompactSupportMV

#print axioms PLaplaceGenus.CompactSupportMV.compactSupport_fromBiprod_connecting
