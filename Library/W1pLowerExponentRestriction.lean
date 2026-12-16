import TauCeti.Analysis.Sobolev.W1p.Restriction

open Filter MeasureTheory TopologicalSpace TauCeti Set
open scoped ENNReal

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U V : Opens E} [IsFiniteMeasure (μ.restrict (U : Set E))] [IsFiniteMeasure (μ.restrict (V : Set E))]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Lowering the exponent and restricting commute on the same weak jet. -/
theorem W1p.ofExponentLEL_restrictL (hU : U ≤ V) (hpq : p ≤ q) (u : W1p μ V q) :
    W1p.ofExponentLEL hpq (W1p.restrictL hU u) = W1p.restrictL hU (W1p.ofExponentLEL hpq u) := by
  apply W1p.ext_value
  apply Lp.ext
  rw [W1p.value_ofExponentLEL, Lp.coeFn_ofExponentLEL]
  refine (W1p.value_restrictL_ae hU u).trans ?_
  refine EventuallyEq.trans ?_ (W1p.value_restrictL_ae hU (W1p.ofExponentLEL hpq u)).symm
  exact EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hU ((Filter.EventuallyEq.of_eq (W1p.coeFn_value_ofExponentLE hpq u))))

end PLaplaceGenus

#print axioms PLaplaceGenus.W1p.ofExponentLEL_restrictL
