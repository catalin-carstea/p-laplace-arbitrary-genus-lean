import FactoredGradientFlux
import Mathlib.Analysis.Normed.Operator.NormedSpace
import RadialGradientSmoothness
import WeakDerivativeCompactChain
import Mathlib.MeasureTheory.SpecificCodomains.Pi

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped NNReal ENNReal Topology ContDiff

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Value and coefficient dependence of factored flux off the null
transformed-gradient locus. The exponent may be subquadratic. -/
theorem contDiffOn_factoredGradientFlux_off_zero {n : ℕ∞ω} (p : ℝ) :
    ContDiffOn ℝ n (fun w : (E →L[ℝ] E) × E => factoredGradientFlux (p - 2) w.1 w.2)
      {w | w.1 w.2 ≠ 0} := by
  let Z := fun w : (E →L[ℝ] E) × E => w.1 w.2
  have hZ : ContDiff ℝ n Z := contDiff_fst.clm_apply contDiff_snd
  have hRad : ContDiffOn ℝ n (radialGradientPower (p - 2) ∘ Z) {w | w.1 w.2 ≠ 0} :=
    (contDiffOn_radialGradientPower_ne_zero (p - 2)).comp hZ.contDiffOn (fun _ h => h)
  have hAdj : ContDiff ℝ n (fun w : (E →L[ℝ] E) × E => w.1.adjoint) := by
    let adj : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
    exact adj.contDiff.comp contDiff_fst
  exact hAdj.contDiffOn.clm_apply hRad

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_factoredGradientFlux_off_zero
