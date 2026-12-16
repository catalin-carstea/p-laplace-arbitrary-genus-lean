import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace PLaplaceGenus

variable {N κ : Type*} [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]
    [Fintype κ]

/-- The specified circle densities define one physical measure, with the
standard parameter having period one and Lebesgue speed one. -/
def circleComponentMeasuredBoundary
    (e : κ → Circle → N) (density : κ → Circle → ℝ≥0) : Measure N :=
  ∑ i, Measure.map (e i ∘ (@AddCircle.toCircle 1))
    ((volume : Measure UnitAddCircle).withDensity
      (fun z => (density i (AddCircle.toCircle z) : ℝ≥0∞)))

set_option maxHeartbeats 5500000 in
/-- The same measure on a circle component is obtained on every choice
of fundamental interval, including intervals spanning an angular cut. -/
theorem circleComponentMeasuredBoundary_eq_period
    (e : κ → Circle → N) (he : ∀ i, Continuous (e i))
    (density : κ → Circle → ℝ≥0) (hdensity : ∀ i, Continuous (density i)) (b : κ → ℝ) :
    circleComponentMeasuredBoundary e density =
      ∑ i, Measure.map (fun t : ℝ => e i (Circle.exp ((2 * Real.pi) * t)))
        ((volume.restrict (Ioc (b i) (b i + 1))).withDensity
          (fun t => (density i (Circle.exp ((2 * Real.pi) * t)) : ℝ≥0∞))) := by
  unfold circleComponentMeasuredBoundary
  apply Finset.sum_congr rfl
  intro i _
  let Q : UnitAddCircle → N := e i ∘ AddCircle.toCircle
  let D : UnitAddCircle → ℝ≥0∞ := fun z => (density i (AddCircle.toCircle z) : ℝ≥0∞)
  let π : ℝ → UnitAddCircle := (↑)
  have hQ : Measurable Q := ((he i).comp AddCircle.continuous_toCircle).measurable
  have hD : Measurable D := ((hdensity i).comp AddCircle.continuous_toCircle).measurable.coe_nnreal_ennreal
  have hp := UnitAddCircle.measurePreserving_mk (b i)
  have hπ (t : ℝ) : AddCircle.toCircle (π t) = Circle.exp ((2 * Real.pi) * t) := by
    change AddCircle.toCircle (t : AddCircle (1 : ℝ)) = _
    rw [AddCircle.toCircle_apply_mk, div_one]
  have hQeq : (fun t : ℝ => e i (Circle.exp ((2 * Real.pi) * t))) = Q ∘ π := by
    funext t
    exact congrArg (e i) (hπ t).symm
  have hDeq : (fun t : ℝ => (density i (Circle.exp ((2 * Real.pi) * t)) : ℝ≥0∞)) = D ∘ π := by
    funext t
    exact congrArg (fun z => (density i z : ℝ≥0∞)) (hπ t).symm
  rw [hQeq, hDeq]
  change Measure.map Q (volume.withDensity D) =
    Measure.map (Q ∘ π) ((volume.restrict (Ioc (b i) (b i + 1))).withDensity (D ∘ π))
  ext W hW
  rw [Measure.map_apply hQ hW, Measure.map_apply (hQ.comp hp.measurable) hW,
    withDensity_apply _ (hQ hW), withDensity_apply _ ((hQ.comp hp.measurable) hW)]
  have h := setLIntegral_map (μ := (volume : Measure ℝ).restrict (Ioc (b i) (b i + 1))) (hQ hW) hD (show Measurable π from hp.measurable)
  rw [hp.map_eq] at h
  exact h

#print axioms circleComponentMeasuredBoundary_eq_period

end PLaplaceGenus
