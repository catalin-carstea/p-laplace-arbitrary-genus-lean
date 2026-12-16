import CompactSupportRelativeCochainLifts
import SupportAdaptedChainRepresentative
import SmallRelativeCapLocalization
import SingularCapMayerVietorisChainSplit

noncomputable section

set_option maxHeartbeats 1600000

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
private abbrev P {X : TopCat.{0}} (A : Set X) := TopPair.ofSubset Aᶜ
private abbrev Q {X : TopCat.{0}} (U : Opens X) (A : Set X) :=
  TopPair.ofSubset (X := O U) (Subtype.val ⁻¹' Aᶜ : Set U)
private abbrev pullToOpen {X : TopCat.{0}} (U : Opens X) (A : Set X) : Q U A ⟶ P A :=
  TopPair.ofSubsetMap (Opens.inclusion' U) fun _ hx => hx
private abbrev supportRestriction {X : TopCat.{0}} {A B : Set X} (h : A ⊆ B) : P B ⟶ P A :=
  TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl h)
private abbrev co {X : TopCat.{0}} (A : Set X) (L : ModuleCat.{0} ℤ) :=
  (P A).singularCochainComplex Z₀ ℤ L
private abbrev supportRelativeCap {X : TopCat.{0}} (A : Set X) (L : ModuleCat.{0} ℤ)
    (p q n : ℕ) (h : p + q = n) :=
  (P A).singularCap ℤ (ρ_ Z₀).inv (ρ_ L).hom p q n h
private abbrev absPull {X : TopCat.{0}} (A : Set X) (L : ModuleCat.{0} ℤ) :
    co A L ⟶ X.singularCochainComplex Z₀ ℤ L :=
  ambientCochainPull Z₀ ℤ L (P := TopPair.toSSetPair.obj (P A)) (𝟙 _)

private theorem supportChainMap_id (Y : SSet.{0}) :
    SSet.chainComplexMap (𝟙 Y) Z₀ = 𝟙 (Y.chainComplex Z₀) :=
  CategoryTheory.Functor.map_id ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj Z₀) Y

private theorem absPull_readout {X : TopCat.{0}} (A : Set X) (L : ModuleCat.{0} ℤ)
    (p : ℕ) (u : (co A L).X p) :
    (absPull A L).f p u = ((P A).singularChainComplexπ Z₀).f p ≫ u := by
  unfold absPull
  erw [ambientCochainPull_f_apply, supportChainMap_id,
    HomologicalComplex.id_f, Category.id_comp]

private theorem absPull_vanishes {X : TopCat.{0}} (A B : Set X) (hB : B ⊆ Aᶜ)
    (L : ModuleCat.{0} ℤ) (p : ℕ) (u : (co A L).X p) :
    (ch (TopCat.ofHom (ContinuousMap.subtypeVal B)) Z₀).f p ≫ (absPull A L).f p u = 0 := by
  let P' := TopPair.toSSetPair.obj (P A)
  let i : TopCat.toSSet.obj (TopCat.of B) ⟶ TopCat.toSSet.obj X :=
    TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal B))
  let g : TopCat.toSSet.obj (TopCat.of B) ⟶ P'.left :=
    TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hB))
  have hg : i ≫ 𝟙 P'.right = g ≫ P'.hom := by
    erw [Category.comp_id]
  exact ambientCochainPull_vanishes Z₀ ℤ L (P := P') (𝟙 P'.right) i g hg p u

/-- For two compact supports in a two-open cover, capping with the
support connecting class computes the homological Mayer–Vietoris
boundary of the cap into the union, up to the boundary sign. The
homology class on the intersection is characterized by the restriction
of the given relative homology class. -/
theorem exists_relativeCap_supportConnecting_boundary
    (X : TopCat.{0}) [T2Space X] (L : ModuleCat.{0} ℤ)
    (U V : Opens X) (hUV : U ⊔ V = ⊤) (S T : Set X)
    (hS : IsCompact S) (hT : IsCompact T) (hSU : S ⊆ U) (hTV : T ⊆ V)
    (p q n : ℕ) (h : p + q = n)
    (a : (co (S ∪ T) L).homology p) (c : ↑((P (S ∪ T)).singularHomology Z₀ (n + 1))) :
    ∃ cW : ↑((Q (U ⊓ V) (S ∩ T)).singularHomology Z₀ (n + 1)),
      TopPair.singularHomologyMap (pullToOpen (U ⊓ V) (S ∩ T)) Z₀ (n + 1) cW =
        TopPair.singularHomologyMap (supportRestriction (inter_subset_left.trans subset_union_left))
          Z₀ (n + 1) c ∧
      TopCat.mayerVietorisδ (X := X) L U.isOpen V.isOpen
        (congrArg (fun W : Opens X => (W : Set X)) hUV) (q + 1) q rfl
        (supportRelativeCap (S ∪ T) L p (q + 1) (n + 1) (by omega) a c) =
      ((-1 : ℤ) ^ (p + 1)) •
        ((Q (U ⊓ V) (S ∩ T)).singularCap ℤ (ρ_ Z₀).inv (ρ_ L).hom (p + 1) q
          (n + 1) (by omega)
          (TopPair.singularCohomologyMap (pullToOpen (U ⊓ V) (S ∩ T)) (p + 1)
            (cohomologySupportConnecting Z₀ ℤ L hS.isClosed hT.isClosed p (p + 1) rfl a))
          cW) := by
  let K := X.smallSingularSubcomplex (capSupportCover U V S T)
  let W := U ⊓ V
  let hcap : p + (q + 1) = n + 1 := by omega
  let hcap' : (p + 1) + q = n + 1 := by omega
  obtain ⟨α,β,u,v,hα,hβ,hDiff,hDu,hDv⟩ :=
    exists_cohomologySupportConnecting_cocycle_lifts Z₀ ℤ L hS.isClosed hT.isClosed p (p + 1) rfl a
  obtain ⟨zK,w,c₀,hc,hzK,hw⟩ :=
    exists_supportAdapted_chain_representative Z₀ U V S T hUV hSU hTV hS.isClosed hT.isClosed (n+1) n c
  let z := (SSet.chainComplexMap K.ι Z₀).f (n + 1) zK
  let j := supportRestriction (inter_subset_left.trans subset_union_left : S ∩ T ⊆ S ∪ T)
  let c₁ := cyclesMap (TopPair.singularChainComplexMap j Z₀) (n + 1) c₀
  have hz₁ : ((P (S ∩ T)).singularChainComplexπ Z₀).f (n + 1) z =
      ((P (S ∩ T)).singularChainComplex Z₀).iCycles (n + 1) c₁ := by
    have hh := ConcreteCategory.congr_hom (congrArg (fun f => f.f (n + 1))
      (TopPair.singularChainComplexπ_pair_naturality j Z₀)) z
    change ((ch (𝟙 X) Z₀ ≫ (P (S ∩ T)).singularChainComplexπ Z₀).f (n + 1)) z =
      (((P (S ∪ T)).singularChainComplexπ Z₀ ≫ TopPair.singularChainComplexMap j Z₀).f (n + 1)) z at hh
    have hId : ch (𝟙 X) Z₀ = 𝟙 _ := by
      unfold ch
      erw [CategoryTheory.Functor.map_id, supportChainMap_id]
    have hzK' : ((P (S ∪ T)).singularChainComplexπ Z₀).f (n + 1) z =
        ((P (S ∪ T)).singularChainComplex Z₀).iCycles (n + 1) c₀ := hzK
    erw [hId, Category.id_comp, HomologicalComplex.comp_f, ConcreteCategory.comp_apply, hzK'] at hh
    exact hh.trans (ConcreteCategory.congr_hom (cyclesMap_i (TopPair.singularChainComplexMap j Z₀) (n+1)) c₀).symm
  have hSmall (σ : (K : SSet) _⦋n+1⦌) :
      (range (X.toSSetObjEquiv _ (K.ι.app _ σ)) ⊆ U ∨
        range (X.toSSetObjEquiv _ (K.ι.app _ σ)) ⊆ Sᶜ) ∧
      (range (X.toSSetObjEquiv _ (K.ι.app _ σ)) ⊆ V ∨
        range (X.toSSetObjEquiv _ (K.ι.app _ σ)) ⊆ Tᶜ) ∧
      (range (X.toSSetObjEquiv _ (K.ι.app _ σ)) ⊆ W ∨
        range (X.toSSetObjEquiv _ (K.ι.app _ σ)) ⊆ (S ∩ T)ᶜ) := by
    obtain ⟨i,hi⟩ := (TopCat.mem_smallSingularSubcomplex_iff X
      (capSupportCover U V S T) (K.ι.app _ σ)).1 σ.property
    obtain ⟨hu,hv,hw⟩ := capSupportCover_small U V S T i
    exact ⟨hu.imp (hi.trans) (hi.trans),hv.imp (hi.trans) (hi.trans),hw.imp (hi.trans) (hi.trans)⟩
  obtain ⟨cw, hcw, yW, hyW, hyW_class⟩ := exists_localized_relativeCap_cycle Z₀ X W (S ∩ T)ᶜ
    (ρ_ Z₀).inv (ρ_ L).hom (p + 1) q (n + 1) hcap' K (fun σ => (hSmall σ).2.2)
    zK c₁ hz₁ β
  obtain ⟨yX,hyX,hyX_class⟩ := exists_cycle_of_singularRelativeCap_ambient_lift (P (S ∪ T))
    (ρ_ Z₀).inv (ρ_ L).hom p (q + 1) (n + 1) hcap α c₀ z hzK
  let φS : (C X Z₀).X p ⟶ L := (absPull S L).f p u
  let φT : (C X Z₀).X p ⟶ L := (absPull T L).f p v
  let β' : (C X Z₀).X (p + 1) ⟶ L := (absPull (S ∩ T) L).f (p + 1) ((co (S ∩ T) L).iCycles (p+1) β)
  obtain ⟨y,hchain,hMV⟩ := exists_singularCapCycle_of_MayerVietoris_chain_split X L U V hUV S T
    (S ∪ T)ᶜ K p q n h φS φT β' hDu hDv zK w hw
    (absPull_vanishes S _ (compl_subset_compl.mpr subset_union_left) L p u)
    (absPull_vanishes T _ (compl_subset_compl.mpr subset_union_right) L p v)
    (absPull_vanishes S Sᶜ subset_rfl L p u) (absPull_vanishes T Tᶜ subset_rfl L p v)
    (fun σ => (hSmall σ).1) (fun σ => (hSmall σ).2.1) yW (by
      unfold β'
      erw [absPull_readout]
      exact hyW)
  have hY : y = yX := by
    apply (C X L).moduleCat_iCycles_injective
    erw [hchain, hyX, show φS - φT = _ from hDiff, absPull_readout]
    rfl
  let cW := ((Q W (S ∩ T)).singularChainComplex Z₀).homologyπ (n + 1) cw
  refine ⟨cW,?_,?_⟩
  · erw [hcw]
    change ((P (S ∩ T)).singularChainComplex Z₀).homologyπ (n+1)
        (cyclesMap (TopPair.singularChainComplexMap j Z₀) (n+1) c₀) =
      TopPair.singularHomologyMap j Z₀ (n+1) c
    have he := ConcreteCategory.congr_hom
      (homologyπ_naturality (TopPair.singularChainComplexMap j Z₀) (n + 1)).symm c₀
    change ((P (S ∩ T)).singularChainComplex Z₀).homologyπ (n + 1) c₁ =
      TopPair.singularHomologyMap j Z₀ (n + 1)
        (((P (S ∪ T)).singularChainComplex Z₀).homologyπ (n + 1) c₀) at he
    erw [hc] at he
    exact he
  · erw [hY,hyX_class,hα,hc,hyW_class,hβ] at hMV
    exact hMV

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_relativeCap_supportConnecting_boundary
