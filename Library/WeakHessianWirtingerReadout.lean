import WeakHessianGradientComponents
import WeakChartBeltrami
import ConjugateChartWirtinger

open Filter MeasureTheory TopologicalSpace TauCeti Set InnerProductSpace
open scoped ENNReal InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 3500000 in
/-- The Wirtinger derivatives of the weak conjugated gradient extracted
from an H² jet are exactly the conjugate-coordinate weak Hessian. -/
theorem exists_weakChartWirtinger_of_H2 {U : Opens E} (u : Wkp Vol U 2 2) :
    ∃ a b : ChartW12 U,
      (weakChartComplexField a b) =ᵐ[(Vol).restrict (U : Set E)]
        (fun x => conjugateChartIso (W1p.gradient (Wkp.firstOrder 1 u) x)) ∧
      (weakChartWirtingerZ a b) =ᵐ[(Vol).restrict (U : Set E)]
        (fun x => chartDerivativeZ (Wkp.iteratedGradient 1 u x)) ∧
      (weakChartWirtingerBarZ a b) =ᵐ[(Vol).restrict (U : Set E)]
        fun x => chartDerivativeBarZ (Wkp.iteratedGradient 1 u x) := by
  let R := innerSL ℝ (e 0)
  let I := -(innerSL ℝ (e 1))
  have hR (v : E) : R v = v 0 := EuclideanSpace.basisFun_inner (Fin 2) ℝ v 0
  have hI (v : E) : I v = -v 1 := by
    change -innerSL ℝ (e 1) v = _
    rw [innerSL_apply_apply, EuclideanSpace.basisFun_inner]
  have hC (v : E) : Complex.mk (R v) (I v) = conjugateChartIso v := by
    rw [hR, hI, conjugateChartIso_apply]
  obtain ⟨a, ha, haD⟩ := exists_Wkp_two_gradient_component u R
  obtain ⟨b, hb, hbD⟩ := exists_Wkp_two_gradient_component u I
  let ν := (Vol).restrict (U : Set E)
  have hᵢ (j : Fin 2) : (weakChartComplexPartial a b j) =ᵐ[ν]
      fun x => conjugateChartIso (Wkp.iteratedGradient 1 u x (e j)) := by
    filter_upwards [haD, hbD] with x hx hy
    rw [weakChartComplexPartial, hx, hy]
    exact hC _
  refine ⟨a, b, ?_, ?_, ?_⟩
  · filter_upwards [ha, hb] with x hx hy
    rw [weakChartComplexField, hx, hy]
    exact hC _
  · filter_upwards [hᵢ 0, hᵢ 1] with x hx hy
    rw [weakChartWirtingerZ, hx, hy]
    rfl
  · filter_upwards [hᵢ 0, hᵢ 1] with x hx hy
    rw [weakChartWirtingerBarZ, hx, hy]
    rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_weakChartWirtinger_of_H2
