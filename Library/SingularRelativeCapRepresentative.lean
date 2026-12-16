import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import TauCeti.CategoryTheory.Monoidal.Preadditive

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex

namespace PLaplaceGenus

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

universe w

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {R S T M N : ModuleCat.{0} ℤ}
  [HasCoproducts.{w} (ModuleCat.{0} ℤ)]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorLeft M)]

/-- The actual relative cap product on a relative cycle can be
computed on an ambient chain lifting the cycle and on the ambient
pullback of its relative cocycle. -/
theorem exists_cycle_of_singularRelativeCap_ambient_lift
    (P : TopPair.{w}) (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N)
    (p q n : ℕ) (h : p + q = n)
    (φ : (P.singularCochainComplex R ℤ M).cycles p)
    (z : (P.singularChainComplex T).cycles n)
    (x : ((TopCat.toSSet.obj P.fst).chainComplex T).X n)
    (hx : (P.singularChainComplexπ T).f n x = (P.singularChainComplex T).iCycles n z) :
    ∃ w : ((TopCat.toSSet.obj P.fst).chainComplex N).cycles q,
      ((TopCat.toSSet.obj P.fst).chainComplex N).iCycles q w =
        TauCeti.ChainComplex.capChain ℤ (P.fst.alexanderWhitneyDiagonal u)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing μ) p q n h
          ((P.singularChainComplexπ R).f p ≫ (P.singularCochainComplex R ℤ M).iCycles p φ) x ∧
      ((TopCat.toSSet.obj P.fst).chainComplex N).homologyπ q w =
        P.singularCap ℤ u μ p q n h ((P.singularCochainComplex R ℤ M).homologyπ p φ)
          ((P.singularChainComplex T).homologyπ n z) := by
  let w := TauCeti.ChainComplex.capCycles ℤ (P.alexanderWhitneyDiagonal u)
    ((TopCat.toSSet.obj P.fst).chainComplexPairing μ) p q n h φ z
  refine ⟨w,?_,?_⟩
  · have hz := ConcreteCategory.congr_hom
      (TauCeti.ChainComplex.capCycles_i (k := ℤ)
        (P.alexanderWhitneyDiagonal u) ((TopCat.toSSet.obj P.fst).chainComplexPairing μ)
        p q n h φ) z
    have hc := ConcreteCategory.congr_hom
      (TopPair.singularChainComplexπ_capChain_alexanderWhitneyDiagonal P ℤ u μ p q n h
        ((P.singularCochainComplex R ℤ M).iCycles p φ)) x
    change ((TopCat.toSSet.obj P.fst).chainComplex N).iCycles q w = _ at hz
    let d := TauCeti.ChainComplex.capChain ℤ (P.alexanderWhitneyDiagonal u)
      ((TopCat.toSSet.obj P.fst).chainComplexPairing μ) p q n h
      ((P.singularCochainComplex R ℤ M).iCycles p φ)
    change _ = d ((P.singularChainComplex T).iCycles n z) at hz
    change d ((P.singularChainComplexπ T).f n x) = _ at hc
    exact hz.trans ((congrArg (fun y => d y) hx).symm.trans hc)
  · exact (ConcreteCategory.congr_hom (TopPair.singularCap_homologyπ P ℤ u μ p q n h φ) z).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_cycle_of_singularRelativeCap_ambient_lift
