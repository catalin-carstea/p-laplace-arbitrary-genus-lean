import SmallRelativeChainLocalization
import SingularRelativeCapRepresentative
import SingularCapChainNaturality

noncomputable section

open Set CategoryTheory Limits TopologicalSpace HomologicalComplex MonoidalCategory

open scoped Simplicial

namespace PLaplaceGenus

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

universe w v u

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C] {k : Type*} [Ring k] [Linear k C] [MonoidalLinear k C]
  {R S T M N : C} [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorLeft M)]

private abbrev Q {X : TopCat.{w}} (U : Opens X) (A : Set X) :=
  TopPair.ofSubset (X := (Opens.toTopCat X).obj U) (Subtype.val ⁻¹' A : Set U)

private abbrev inclQ {X : TopCat.{w}} (U : Opens X) (A : Set X) :
    Q U A ⟶ TopPair.ofSubset A :=
  TopPair.ofSubsetMap (Opens.inclusion' U) fun _ hx => hx

private abbrev cAbs (X : TopCat.{w}) (L : C) := (TopCat.toSSet.obj X).chainComplex L

private abbrev cMap {X Y : TopCat.{w}} (f : X ⟶ Y) (L : C) :=
  SSet.chainComplexMap (TopCat.toSSet.map f) L

private abbrev capAbs (k : Type*) [Ring k] [Linear k C] [MonoidalLinear k C]
    (X : TopCat.{w}) (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n) :=
  TauCeti.ChainComplex.capChain k (X.alexanderWhitneyDiagonal u)
    ((TopCat.toSSet.obj X).chainComplexPairing μ) p q n h

/-- A relative cap on a chain subordinate to an open and the relative
subspace is read by capping the clipped chain in that open. The equality
is on actual chains, in addition to the relative and capped class
readouts. -/
theorem exists_localized_relativeCap_cycle
    (B : ModuleCat.{0} ℤ)
    [HasCoproducts.{w} (ModuleCat.{0} ℤ)]
    {R S M N : ModuleCat.{0} ℤ}
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorLeft M)]
    (X : TopCat.{w}) (U : Opens X) (A : Set X)
    (u : B ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n)
    (K : (TopCat.toSSet.obj X).Subcomplex)
    (hK : ∀ σ : (K : SSet) _⦋n⦌, Set.range (X.toSSetObjEquiv _ (K.ι.app _ σ)) ⊆ U ∨
      Set.range (X.toSSetObjEquiv _ (K.ι.app _ σ)) ⊆ A)
    (z : ((K : SSet).chainComplex B).X n)
    (c : ((TopPair.ofSubset A).singularChainComplex B).cycles n)
    (hc : ((TopPair.ofSubset A).singularChainComplexπ B).f n ((SSet.chainComplexMap K.ι B).f n z) =
      ((TopPair.ofSubset A).singularChainComplex B).iCycles n c)
    (φ : ((TopPair.ofSubset A).singularCochainComplex R ℤ M).cycles p) :
    ∃ cU : ((Q U A).singularChainComplex B).cycles n,
      TopPair.singularHomologyMap (inclQ U A) B n (((Q U A).singularChainComplex B).homologyπ n cU) =
        ((TopPair.ofSubset A).singularChainComplex B).homologyπ n c ∧
      ∃ w : (cAbs (Q U A).fst N).cycles q,
        (cMap (Opens.inclusion' U) N).f q ((cAbs (Q U A).fst N).iCycles q w) =
          capAbs ℤ X u μ p q n h (((TopPair.ofSubset A).singularChainComplexπ R).f p ≫
            ((TopPair.ofSubset A).singularCochainComplex R ℤ M).iCycles p φ)
              ((SSet.chainComplexMap K.ι B).f n z) ∧
        (cAbs (Q U A).fst N).homologyπ q w =
          (Q U A).singularCap ℤ u μ p q n h
            (TopPair.singularCohomologyMap (R := R) (k := ℤ) (M := M) (inclQ U A) p
              (((TopPair.ofSubset A).singularCochainComplex R ℤ M).homologyπ p φ))
            (((Q U A).singularChainComplex B).homologyπ n cU) := by
  let P := TopPair.ofSubset A
  let i := inclQ U A
  let zX := (SSet.chainComplexMap K.ι B).f n z
  let zU := singularChainClip B U n zX
  obtain ⟨cU,hcU,hcU_class⟩ := exists_cycle_localized_from_small_relative B U A K n hK z c hc
  let φU := cyclesMap (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := M) i) p φ
  obtain ⟨w,hw,hw'⟩ := exists_cycle_of_singularRelativeCap_ambient_lift
    (Q U A) u μ p q n h φU cU zU hcU.symm
  refine ⟨cU,hcU_class,w,?_,?_⟩
  · rw [hw]
    let α := (P.singularCochainComplex R ℤ M).iCycles p φ
    have hφU : ((Q U A).singularCochainComplex R ℤ M).iCycles p φU =
        (TopPair.singularChainComplexMap i R).f p ≫ α := by
      have he := ConcreteCategory.congr_hom
        (cyclesMap_i (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := M) i) p) φ
      exact he
    rw [hφU]
    have hπ := congrArg (fun f => f.f p) (TopPair.singularChainComplexπ_pair_naturality i R)
    have hπ' : ((Q U A).singularChainComplexπ R).f p ≫ (TopPair.singularChainComplexMap i R).f p =
      (cMap (Opens.inclusion' U) R).f p ≫ (P.singularChainComplexπ R).f p := hπ.symm
    erw [← Category.assoc,hπ',Category.assoc]
    have hn := ConcreteCategory.congr_hom (singularCapChain_naturality (k := ℤ)
      (Opens.inclusion' U) u μ p q n h ((P.singularChainComplexπ R).f p ≫ α)) zU
    refine hn.trans ?_
    let cRel := TauCeti.ChainComplex.capChain ℤ (P.alexanderWhitneyDiagonal u)
      ((TopCat.toSSet.obj X).chainComplexPairing μ) p q n h α
    have hRel := TopPair.singularChainComplexπ_capChain_alexanderWhitneyDiagonal P ℤ u μ p q n h α
    have hClip := ConcreteCategory.congr_hom (singularChainClip_recovers_small_relative B U A K n hK) z
    let g := (cMap (Opens.inclusion' U) B).f n
    have hcap₁ := ConcreteCategory.congr_hom hRel (g zU)
    have hcap₂ := ConcreteCategory.congr_hom hRel zX
    change (P.singularChainComplexπ B).f n (g zU) = (P.singularChainComplexπ B).f n zX at hClip
    exact hcap₁.symm.trans ((congrArg (fun x => cRel x) hClip).trans hcap₂)
  · have he := ConcreteCategory.congr_hom
      (homologyπ_naturality (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := M) i) p).symm φ
    exact hw'.trans (congrArg (fun a => (Q U A).singularCap ℤ u μ p q n h a
      (((Q U A).singularChainComplex B).homologyπ n cU)) he)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_localized_relativeCap_cycle
