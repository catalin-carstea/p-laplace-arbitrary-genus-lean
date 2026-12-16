import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
open MeasureTheory TauCeti TopologicalSpace
open scoped ENNReal
namespace PLaplaceGenus
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- Tau's graph norm uses the L² norm of the operator-norm Hessian field, rather
than the Hilbert–Schmidt coordinate Hessian norm. -/
theorem canonical_H2_norm_sq (u : Wkp mu Omega 2 2) :
    ‖u‖ ^ 2 = ‖Wkp.value 2 u‖ ^ 2 +
      ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ ^ 2 +
      ‖Wkp.iteratedGradient 1 u‖ ^ 2 := by
  have h1 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u
  have h0 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 (Wkp.lowerOrder 1 u)
  have hv : Wkp.lowerOrder 0 (Wkp.lowerOrder 1 u) = Wkp.value 2 u := by
    rw [Wkp.value_succ, Wkp.value_succ, Wkp.value_zero]
  rw [hv] at h0
  linarith

/-- Integral form of the canonical graph norm, with Hessian measured by its
pointwise operator norm. -/
theorem canonical_H2_norm_sq_integral (u : Wkp mu Omega 2 2) :
    ‖u‖ ^ 2 =
      (∫ x, ‖Wkp.value 2 u x‖ ^ 2 ∂mu.restrict Omega) +
      (∫ x, ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x‖ ^ 2 ∂mu.restrict Omega) +
      (∫ x, ‖Wkp.iteratedGradient 1 u x‖ ^ 2 ∂mu.restrict Omega) := by
  rw [canonical_H2_norm_sq, Lp.integral_norm_sq_eq_norm_sq,
    Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq]

#print axioms canonical_H2_norm_sq_integral
#print axioms canonical_H2_norm_sq
end PLaplaceGenus
