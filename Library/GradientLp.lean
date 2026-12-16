import TauAdapterDirectMethod
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

open MeasureTheory
open scoped ENNReal NNReal

namespace PLaplaceGenus

/-- The gradient minimization theorem with a concrete reflexive Lp target.
The gradient can include pointwise linear factors encoding a metric and weight. -/
theorem exists_minimal_Lp_gradient_energy {Z X E : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [UniformConvexSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (D : Z →L[ℝ] Lp E p μ) {C : ℝ≥0} (hP : ∀ z, ‖z‖ ≤ (C : ℝ) * ‖D z‖)
    (liftGradient : Lp E p μ) :
    ∃ z : Z, ∀ w : Z,
      ‖liftGradient + D z‖ ^ p.toReal / p.toReal ≤
        ‖liftGradient + D w‖ ^ p.toReal / p.toReal :=
  exists_minimal_gradient_energy (Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) hp hp_top)
    D hP liftGradient (ENNReal.toReal_pos ((zero_lt_one.trans hp).ne') hp_top)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_minimal_Lp_gradient_energy
