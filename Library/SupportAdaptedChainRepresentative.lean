import CompactSupportCapCover
import RelativeHomologyChainRepresentative

noncomputable section

open Set CategoryTheory Limits TopologicalSpace HomologicalComplex

namespace PLaplaceGenus

universe w v

variable {k : Type v} [Ring k] (L : ModuleCat.{v} k)
  [HasCoproducts.{w} (ModuleCat.{v} k)] {X : TopCat.{w}} (U V : Opens X) (S T : Set X)

private abbrev supportPair := TopPair.ofSubset (S ∪ T)ᶜ

private abbrev supportSmall := X.smallSingularSubcomplex (capSupportCover U V S T)

/-- A relative chain with support in the union of two compact supports
can be represented in the three-open refinement, with an ambient
boundary coming from the complement of both supports. -/
theorem exists_supportAdapted_chain_representative
    (hUV : U ⊔ V = ⊤) (hSU : S ⊆ U) (hTV : T ⊆ V)
    (hS : IsClosed S) (hT : IsClosed T) (n m : ℕ)
    (a : ↑((supportPair S T).singularHomology L n)) :
    ∃ (z : (((supportSmall U V S T) : SSet).chainComplex L).X n)
      (w : ((TopCat.toSSet.obj (supportPair S T).snd).chainComplex L).X m)
      (c : ((supportPair S T).singularChainComplex L).cycles n),
      ((supportPair S T).singularChainComplex L).homologyπ n c = a ∧
      ((supportPair S T).singularChainComplexπ L).f n
        ((SSet.chainComplexMap (supportSmall U V S T).ι L).f n z) =
          ((supportPair S T).singularChainComplex L).iCycles n c ∧
      (SSet.chainComplexMap (TopCat.toSSet.map (supportPair S T).map) L).f m w =
        ((TopCat.toSSet.obj X).chainComplex L).d n m
          ((SSet.chainComplexMap (supportSmall U V S T).ι L).f n z) := by
  let P := supportPair S T
  let K := supportSmall U V S T
  let Q := (TopPair.toSSetPair.obj P).restrict K
  let f : Q ⟶ TopPair.toSSetPair.obj P := (TopPair.toSSetPair.obj P).restrictι K
  have : IsIso (SSetPair.homologyMap f L n) :=
    isIso_homologyMap_capSupportCover U V S T L hUV hSU hTV hS hT n
  obtain ⟨a',ha'⟩ := (ModuleCat.epi_iff_surjective (SSetPair.homologyMap f L n)).mp inferInstance a
  obtain ⟨z,w,c,hc,hπ,hw⟩ := exists_ambientChain_of_relativeHomology L Q n m a'
  let c' := cyclesMap (SSetPair.chainComplexMap f L) n c
  let w' := (SSet.chainComplexMap f.left L).f m w
  refine ⟨z,w',c',?_,?_,?_⟩
  · change (P.singularChainComplex L).homologyπ n (cyclesMap (SSetPair.chainComplexMap f L) n c) = a
    rw [← ModuleCat.comp_apply,← homologyπ_naturality,ModuleCat.comp_apply,hc]
    exact ha'
  · have he := ConcreteCategory.congr_hom
      (congrArg (fun g => g.f n) (SSetPair.chainComplexπ_naturality L f)) z
    change _ = ((Q.chainComplexπ L).f n ≫ (SSetPair.chainComplexMap f L).f n) z at he
    rw [ModuleCat.comp_apply,hπ] at he
    exact he.trans (ConcreteCategory.congr_hom (cyclesMap_i (SSetPair.chainComplexMap f L) n) c).symm
  · have he := ConcreteCategory.congr_hom
      (congrArg (fun g => g.f m) (SSetPair.chainComplexMap_left_comp_chainComplexMap_hom L f)) w
    change _ = ((SSet.chainComplexMap Q.hom L).f m ≫ (SSet.chainComplexMap f.right L).f m) w at he
    rw [ModuleCat.comp_apply,hw, ← HomologicalComplex.Hom.comm_apply] at he
    exact he

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_supportAdapted_chain_representative
