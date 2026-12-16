import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
import Mathlib.AlgebraicTopology.SingularHomology.Basic

noncomputable section

open CategoryTheory AlgebraicTopology HomologicalComplex

namespace PLaplaceGenus

/-- Forget the rational action and keep the same additive coefficient group. -/
abbrev rationalCoefficientRestriction : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom ℚ)

/-- The chain-level comparison between rational coefficients and their
underlying integral module. It preserves the actual singular generators. -/
def singularRationalCoefficientChainIso (L : ModuleCat.{0} ℚ) (X : TopCat.{0}) :
    (rationalCoefficientRestriction.mapHomologicalComplex (.down ℕ)).obj
      (((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj L).obj X) ≅
    ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (rationalCoefficientRestriction.obj L)).obj X :=
  (SSet.chainComplexFunctorObjCompMapIso rationalCoefficientRestriction L).app (TopCat.toSSet.obj X)

/-- Rational singular homology, viewed as an abelian group, is singular
homology with that same coefficient group over the integers. -/
def singularRationalCoefficientHomologyIso (L : ModuleCat.{0} ℚ) (X : TopCat.{0}) (n : ℕ) :
    rationalCoefficientRestriction.obj
      ((((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj L).obj X)) ≅
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (rationalCoefficientRestriction.obj L)).obj X := by
  let K := ((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj L).obj X
  let F := rationalCoefficientRestriction
  let i : ((F.mapHomologicalComplex (.down ℕ)).obj K).homology n ≅ F.obj (K.homology n) :=
    (K.sc n).mapHomologyIso F
  exact i.symm ≪≫ (HomologicalComplex.homologyFunctor _ _ n).mapIso
    (singularRationalCoefficientChainIso L X)

end PLaplaceGenus

#print axioms PLaplaceGenus.singularRationalCoefficientHomologyIso
