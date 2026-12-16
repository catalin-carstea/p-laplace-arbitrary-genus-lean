import SingularRationalCoefficientComparison
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Module TauCeti

namespace PLaplaceGenus

/-- Sending each integral chain coefficient to its rational value. -/
def rationalCoefficientCast :
    ModuleCat.of ℤ (ULift.{0} ℤ) ⟶
      rationalCoefficientRestriction.obj (𝟙_ (ModuleCat.{0} ℚ)) :=
  ModuleCat.ofHom {
    toFun := fun z => (z.down : ℚ)
    map_add' := by
      intro a b
      exact Int.cast_add a.down b.down
    map_smul' := by
      intro a b
      change ((a * b.down : ℤ) : ℚ) = (a : ℚ) * (b.down : ℚ)
      exact Int.cast_mul a b.down }

/-- The actual integral fundamental class, with coefficients changed to
the rational unit, and read in the rational singular chain model. -/
def rationalFundamentalClass
    {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n) :
    ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (𝟙_ (ModuleCat.{0} ℚ))).obj (TopCat.of M) :=
  (singularRationalCoefficientHomologyIso (𝟙_ (ModuleCat.{0} ℚ)) (TopCat.of M) n).inv
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map rationalCoefficientCast).app (TopCat.of M))
      (o.fundamentalClass hn))

end PLaplaceGenus

#print axioms PLaplaceGenus.rationalFundamentalClass
