import SingularChainClip
import TauCeti.Algebra.Homology.ModuleCat.Basic

noncomputable section

open Set CategoryTheory Limits TopologicalSpace HomologicalComplex

open scoped Simplicial

namespace PLaplaceGenus

universe w v

variable {k : Type v} [Ring k] (L : ModuleCat.{v} k)
  [HasCoproducts.{w} (ModuleCat.{v} k)] {X : TopCat.{w}} (U : Opens X) (A : Set X)

private abbrev localPair := TopPair.ofSubset (X := (Opens.toTopCat X).obj U) (Subtype.val ⁻¹' A : Set U)

private abbrev localInclusion : localPair U A ⟶ TopPair.ofSubset A :=
  TopPair.ofSubsetMap (Opens.inclusion' U) fun _ hx => hx

/-- A small representative of a relative class localizes to an open
containing every simplex that contributes to the relative chain.
The chain-level localization is given by clipping the ambient chain. -/
theorem exists_cycle_localized_from_small_relative
    (K : (TopCat.toSSet.obj X).Subcomplex) (n : ℕ)
    (hK : ∀ σ : (K : SSet) _⦋n⦌, Set.range (X.toSSetObjEquiv _ (K.ι.app _ σ)) ⊆ U ∨
      Set.range (X.toSSetObjEquiv _ (K.ι.app _ σ)) ⊆ A)
    (z : ((K : SSet).chainComplex L).X n)
    (c : ((TopPair.ofSubset A).singularChainComplex L).cycles n)
    (hc : ((TopPair.ofSubset A).singularChainComplexπ L).f n ((SSet.chainComplexMap K.ι L).f n z) =
      ((TopPair.ofSubset A).singularChainComplex L).iCycles n c) :
    ∃ cU : ((localPair U A).singularChainComplex L).cycles n,
      ((localPair U A).singularChainComplex L).iCycles n cU =
        ((localPair U A).singularChainComplexπ L).f n
          (singularChainClip L U n ((SSet.chainComplexMap K.ι L).f n z)) ∧
      TopPair.singularHomologyMap (localInclusion U A) L n
        (((localPair U A).singularChainComplex L).homologyπ n cU) =
        ((TopPair.ofSubset A).singularChainComplex L).homologyπ n c := by
  let P := TopPair.ofSubset A
  let Q := localPair U A
  let f := TopPair.singularChainComplexMap (localInclusion U A) L
  let zU := singularChainClip L U n ((SSet.chainComplexMap K.ι L).f n z)
  let w := (Q.singularChainComplexπ L).f n zU
  have hw : f.f n w = (P.singularChainComplex L).iCycles n c := by
    have he := ConcreteCategory.congr_hom (singularChainClip_recovers_small_relative L U A K n hK) z
    have hn := ConcreteCategory.congr_hom (congrArg (fun c => c.f n)
      (TopPair.singularChainComplexπ_pair_naturality (localInclusion U A) L)) zU
    change (P.singularChainComplexπ L).f n
        ((SSet.chainComplexMap (TopCat.toSSet.map (Opens.inclusion' U)) L).f n zU) =
        f.f n w at hn
    exact hn.symm.trans (he.trans hc)
  let m := (ComplexShape.down ℕ).next n
  have : IsSplitMono (f.f m) := isSplitMono_relativeChainMap_open L U A m
  have hwc : (Q.singularChainComplex L).d n m w = 0 := by
    apply (ModuleCat.mono_iff_injective (f.f m)).mp inferInstance
    rw [← HomologicalComplex.Hom.comm_apply,hw,← ModuleCat.comp_apply,iCycles_d]
    simp
  let cU := (Q.singularChainComplex L).moduleCatCyclesMk w m rfl hwc
  have hcU : (Q.singularChainComplex L).iCycles n cU = w :=
    (Q.singularChainComplex L).iCycles_moduleCatCyclesMk n w m rfl hwc
  have hcycles : cyclesMap f n cU = c := by
    apply (P.singularChainComplex L).moduleCat_iCycles_injective
    rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply,hcU,hw]
  refine ⟨cU,hcU,?_⟩
  change homologyMap f n ((Q.singularChainComplex L).homologyπ n cU) = _
  rw [← ModuleCat.comp_apply, homologyπ_naturality,ModuleCat.comp_apply,hcycles]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_cycle_localized_from_small_relative
