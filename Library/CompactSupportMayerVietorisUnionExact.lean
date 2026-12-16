import CompactSupportMayerVietorisReadoutZero

noncomputable section

set_option maxHeartbeats 1300000
set_option linter.style.haveILetI false

open Set CategoryTheory Limits TopologicalSpace Topology Opens

namespace PLaplaceGenus

open CompactSupportMV

universe v u

variable {C : Type u} [Category.{v} C] [HasCoproducts.{v} C] [Abelian C]
  (R : C) (k : Type v) [Ring k] [Linear k C] (M : C)
  {X : TopCat.{v}} [T2Space X] (U V : Opens X)

/-- Exactness of the compact-support sequence at the union term before its connecting map. -/
theorem compactSupportMayerVietoris_exact_at_union (hUV : U ⊔ V = ⊤)
    (p q : ℕ) (h : p + 1 = q) :
    (ShortComplex.mk _ _ (compactSupport_fromBiprod_connecting R k M U V hUV p q h)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨B, -, x₀, rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq x ⊥
  obtain ⟨i, hBi⟩ := (Monotone.final_functor_iff (monotone_compactSupportUnion U V)).mp
    (final_compactSupportUnion U V hUV) B
  rw [← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply p hBi] at hx ⊢
  let a := restrictSupport R k M hBi p x₀
  change compactSupportMayerVietorisConnecting R k M U V hUV p q h
    (TopCat.compactSupportCohomologyι p (A U V i) a) = 0 at hx
  have hx' : TopCat.compactSupportCohomologyι (X := Y (U ⊓ V)) q (K U V i)
      (interReadout R k M U V q i (δ R k M U V p q h i a)) = 0 := by
    have he := ConcreteCategory.congr_hom (connecting_readout R k M U V hUV p q h i) a
    exact he.symm.trans hx

  obtain ⟨F, hF, hvanish⟩ := (TopCat.compactSupportCohomologyι_eq_zero_iff _).mp hx'
  obtain ⟨j₀, hFj₀⟩ := (Monotone.final_functor_iff (monotone_compactSupportIntersection U V)).mp
    (final_compactSupportIntersection U V) F
  obtain ⟨j, hij, hj₀j⟩ := exists_ge_ge i j₀
  have hFj := hFj₀.trans (monotone_compactSupportIntersection U V hj₀j)
  have hvanish' :
      restrictSupport R k M (monotone_compactSupportIntersection U V hij) q
        (interReadout R k M U V q i (δ R k M U V p q h i a)) = 0 := by
    have hv := congrArg (restrictSupport R k M (X := Y (U ⊓ V)) hFj q) hvanish
    rw [map_zero] at hv
    exact (TopCat.singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict hF hFj q
      (interReadout R k M U V q i (δ R k M U V p q h i a))).symm.trans hv
  have hn := ConcreteCategory.congr_hom (interReadout_natural R k M U V q hij)
    (δ R k M U V p q h i a)
  simp only [ConcreteCategory.comp_apply, hvanish'] at hn
  have hd := ConcreteCategory.congr_hom (cohomologySupportConnecting_naturality R k M
    (compactOpenImage U i.left).isCompact.isClosed (compactOpenImage V i.right).isCompact.isClosed
    (compactOpenImage U j.left).isCompact.isClosed (compactOpenImage V j.right).isCompact.isClosed
    (monotone_compactOpenImage U hij.left) (monotone_compactOpenImage V hij.right) p q h) a
  haveI := interReadout_isIso R k M U V q j
  let b := restrictSupport R k M (monotone_compactSupportUnion U V hij) p a
  have hb : δ R k M U V p q h j b = 0 := by
    apply (ModuleCat.mono_iff_injective (interReadout R k M U V q j)).mp inferInstance
    rw [map_zero, show δ R k M U V p q h j b = _ from hd]
    exact hn.symm
  have hExact := cohomologySupport_exact_at_union R k M
    (compactOpenImage U j.left).isCompact.isClosed (compactOpenImage V j.right).isCompact.isClosed
    p q h
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp hExact b hb
  refine ⟨biprod.map (leftReadout R k M U V p j) (rightReadout R k M U V p j) y, ?_⟩
  have hy' := ConcreteCategory.congr_hom (biprodReadout_comp_fromBiprod R k M U V p j) y
  change cohomologySupportFromBiprod R k M (S U V j) (T U V j) p y = b at hy
  change _ = TopCat.compactSupportCohomologyι p (A U V j)
    (cohomologySupportFromBiprod R k M (S U V j) (T U V j) p y) at hy'
  rw [hy] at hy'
  change TopCat.compactSupportCohomologyMayerVietorisFromBiprod R k M U V p
    (biprod.map (leftReadout R k M U V p j) (rightReadout R k M U V p j) y) =
      TopCat.compactSupportCohomologyι p (A U V i) a
  exact hy'.trans (TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply p
    (monotone_compactSupportUnion U V hij) a)


end PLaplaceGenus

#print axioms PLaplaceGenus.compactSupportMayerVietoris_exact_at_union
