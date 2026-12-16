import SingularCapSmallSupport
import SingularCapPartialBoundary
import HomologyMayerVietorisCycleLifts

noncomputable section

open Set CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex TopologicalSpace Opens
open scoped Simplicial

namespace PLaplaceGenus

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

private abbrev Z₀ := ModuleCat.of ℤ (ULift.{0} ℤ)
private abbrev Y (X : TopCat.{0}) := TopCat.toSSet.obj X
private abbrev C (X : TopCat.{0}) (L : ModuleCat.{0} ℤ) := (Y X).chainComplex L
private abbrev ch {X Y₀ : TopCat.{0}} (f : X ⟶ Y₀) (L : ModuleCat.{0} ℤ) :=
  SSet.chainComplexMap (TopCat.toSSet.map f) L
private abbrev O {X : TopCat.{0}} (U : Opens X) := (Opens.toTopCat X).obj U

private abbrev splitCap (X : TopCat.{0}) (L : ModuleCat.{0} ℤ)
    (p q n : ℕ) (h : p + q = n) :=
  TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal (ρ_ Z₀).inv)
    ((Y X).chainComplexPairing (ρ_ L).hom) p q n h

/-- Splitting a cochain into two partial cochains with common
coboundary computes the Mayer–Vietoris boundary of its cap on small
chains. The common coboundary cap is read on the actual intersection. -/
theorem exists_singularCapCycle_of_MayerVietoris_chain_split
    (X : TopCat.{0}) (L : ModuleCat.{0} ℤ) (U V : Opens X) (hUV : U ⊔ V = ⊤)
    (S T A : Set X) (K : (Y X).Subcomplex) (p q n : ℕ) (h : p + q = n)
    (φS φT : (C X Z₀).X p ⟶ L) (β : (C X Z₀).X (p + 1) ⟶ L)
    (hβS : (C X Z₀).d (p + 1) p ≫ φS = β)
    (hβT : (C X Z₀).d (p + 1) p ≫ φT = β)
    (zK : ((K : SSet).chainComplex Z₀).X (n + 1)) (w : (C (TopCat.of A) Z₀).X n)
    (hz : (ch (TopCat.ofHom (ContinuousMap.subtypeVal A)) Z₀).f n w =
      (C X Z₀).d (n + 1) n ((SSet.chainComplexMap K.ι Z₀).f (n + 1) zK))
    (hφS : (ch (TopCat.ofHom (ContinuousMap.subtypeVal A)) Z₀).f p ≫ φS = 0)
    (hφT : (ch (TopCat.ofHom (ContinuousMap.subtypeVal A)) Z₀).f p ≫ φT = 0)
    (hSuppS : (ch (TopCat.ofHom (ContinuousMap.subtypeVal Sᶜ)) Z₀).f p ≫ φS = 0)
    (hSuppT : (ch (TopCat.ofHom (ContinuousMap.subtypeVal Tᶜ)) Z₀).f p ≫ φT = 0)
    (hSmallS : ∀ σ : (K : SSet) _⦋n + 1⦌, range (X.toSSetObjEquiv _ (K.ι.app _ σ)) ⊆ U ∨
      range (X.toSSetObjEquiv _ (K.ι.app _ σ)) ⊆ Sᶜ)
    (hSmallT : ∀ σ : (K : SSet) _⦋n + 1⦌, range (X.toSSetObjEquiv _ (K.ι.app _ σ)) ⊆ V ∨
      range (X.toSSetObjEquiv _ (K.ι.app _ σ)) ⊆ Tᶜ)
    (yW : (C (O (U ⊓ V)) L).cycles q)
    (hyW : (ch (Opens.inclusion' (U ⊓ V)) L).f q ((C (O (U ⊓ V)) L).iCycles q yW) =
      splitCap X L (p + 1) q (n + 1) (by omega) β ((SSet.chainComplexMap K.ι Z₀).f (n + 1) zK)) :
    ∃ zX : (C X L).cycles (q + 1),
      (C X L).iCycles (q + 1) zX =
        splitCap X L p (q + 1) (n + 1) (by omega) (φS - φT)
          ((SSet.chainComplexMap K.ι Z₀).f (n + 1) zK) ∧
      TopCat.mayerVietorisδ (X := X) L U.isOpen V.isOpen
        (congrArg (fun W : Opens X => (W : Set X)) hUV) (q + 1) q rfl
        ((C X L).homologyπ (q + 1) zX) =
          ((-1 : ℤ) ^ (p + 1)) • (C (O (U ⊓ V)) L).homologyπ q yW := by
  let hcap : p + (q + 1) = n + 1 := by omega
  let z := (SSet.chainComplexMap K.ι Z₀).f (n + 1) zK
  let ε : ℤ := (-1) ^ (p + 1)
  obtain ⟨s,hs⟩ := exists_capChain_factorization_of_small_support (k := ℤ) X U Sᶜ K
    (ρ_ Z₀).inv (ρ_ L).hom p (q + 1) (n + 1) hcap φS hSuppS hSmallS
  obtain ⟨t,ht⟩ := exists_capChain_factorization_of_small_support (k := ℤ) X V Tᶜ K
    (ρ_ Z₀).inv (ρ_ L).hom p (q + 1) (n + 1) hcap φT hSuppT hSmallT
  let aU := s zK
  let aV := t zK
  have hU : (ch (Opens.inclusion' U) L).f (q + 1) aU = splitCap X L p (q + 1) (n + 1) hcap φS z :=
    ConcreteCategory.congr_hom hs zK
  have hV : (ch (Opens.inclusion' V) L).f (q + 1) aV = splitCap X L p (q + 1) (n + 1) hcap φT z :=
    ConcreteCategory.congr_hom ht zK
  have hdU := supported_singularCapChain_partial_boundary X L U (U ⊓ V) inf_le_left A p q n h
    φS β hβS z w hφS hz aU ((C (O (U ⊓ V)) L).iCycles q yW) hU hyW
  have hdV := supported_singularCapChain_partial_boundary X L V (U ⊓ V) inf_le_right A p q n h
    φT β hβT z w hφT hz aV ((C (O (U ⊓ V)) L).iCycles q yW) hV hyW
  let Q := X.smallSingularSubcomplex ![(U : Set X),(V : Set X)]
  let sq := TopCat.isPushout_toSSet_inter_smallSingularSubcomplex (U : Set X) (V : Set X)
  have hW₁ : (C (O U) L).d (q + 1) q aU =
      (ch ((Opens.toTopCat X).map (homOfLE inf_le_left)) L).f q
        ((C (O (U ⊓ V)) L).iCycles q (ε • yW)) := by
    rw [map_zsmul,map_zsmul]
    exact hdU
  have hW₂ : (C (O V) L).d (q + 1) q (-aV) =
      -(ch ((Opens.toTopCat X).map (homOfLE inf_le_right)) L).f q
        ((C (O (U ⊓ V)) L).iCycles q (ε • yW)) := by
    rw [map_neg,map_zsmul,map_zsmul]
    exact congrArg Neg.neg hdV
  obtain ⟨c,hc,hδ⟩ := mayerVietorisδ_of_two_chain_lifts L sq (q + 1) q rfl aU (-aV) (ε • yW) hW₁ hW₂
  let f := SSet.chainComplexMap Q.ι L
  let zX := cyclesMap f (q + 1) c
  refine ⟨zX,?_,?_⟩
  · have hc' := ConcreteCategory.congr_hom (cyclesMap_i f (q + 1)) c
    change (C X L).iCycles (q + 1) zX = _ at hc'
    refine hc'.trans ?_
    change f.f (q + 1) (((Q : SSet).chainComplex L).iCycles (q + 1) c) = _
    have readPiece (W : Opens X) {j : Fin 2}
        (hW : (W : Set X) ⊆ ![(U : Set X), (V : Set X)] j)
        (a : (C (O W) L).X (q + 1)) :
        f.f (q + 1) ((SSet.chainComplexMap
          (TopCat.toSmallSingularSubcomplex ![(U : Set X), (V : Set X)] hW) L).f (q + 1) a) =
          (ch (Opens.inclusion' W) L).f (q + 1) a := by
      have hMap : SSet.chainComplexMap
          (TopCat.toSmallSingularSubcomplex ![(U : Set X), (V : Set X)] hW) L ≫ f =
          ch (Opens.inclusion' W) L := by
        unfold f ch Q
        erw [← Functor.map_comp, TopCat.toSmallSingularSubcomplex_ι]
        rfl
      exact ConcreteCategory.congr_hom (congrArg (fun g => g.f (q + 1)) hMap) a
    have pU : (U : Set X) ⊆ ![(U : Set X), (V : Set X)] (0 : Fin 2) := by simp
    have pV : (V : Set X) ⊆ ![(U : Set X), (V : Set X)] (1 : Fin 2) := by simp
    erw [hc, map_add, readPiece U pU aU, readPiece V pV (-aV), map_neg, hU, hV, map_sub]
    change _ =
      ((splitCap X L p (q + 1) (n + 1) hcap φS -
        splitCap X L p (q + 1) (n + 1) hcap φT).hom) z
    erw [ModuleCat.hom_sub, LinearMap.sub_apply, sub_eq_add_neg]
  · have hsets : (U : Set X) ∪ V = Set.univ := congrArg (fun W : Opens X => (W : Set X)) hUV
    have hδ' := ConcreteCategory.congr_hom
      (TopCat.homologyMap_ι_comp_mayerVietorisδ L U.isOpen V.isOpen hsets (q + 1) q rfl)
      (((Q : SSet).chainComplex L).homologyπ (q + 1) c)
    let δ := TopCat.mayerVietorisδ (X := X) L U.isOpen V.isOpen hsets (q + 1) q rfl
    have hj : (C X L).homologyπ (q + 1) zX =
        SSet.homologyMap Q.ι L (q + 1) (((Q : SSet).chainComplex L).homologyπ (q + 1) c) :=
      (ConcreteCategory.congr_hom (homologyπ_naturality f (q + 1)) c).symm
    have hk : (C (O (U ⊓ V)) L).homologyπ q (ε • yW) =
        ε • (C (O (U ⊓ V)) L).homologyπ q yW :=
      map_zsmul ((C (O (U ⊓ V)) L).homologyπ q).hom ε yW
    exact (congrArg (fun v => δ v) hj).trans (hδ'.trans (hδ.trans hk))

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_singularCapCycle_of_MayerVietoris_chain_split
