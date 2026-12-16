
import WolffHalfSpaceReflectionChart
import WolffSemiclassicalWkpNormBounds


noncomputable section

open MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem semiclassical_norm_eq_weightTwo {U : Opens E} (h : ℝ)
    (u : AffineSobolevSpace U 2) :
    semiclassicalWkpNormSq h 2 u = wkpWeightTwo h u := by
  rw [semiclassicalWkpNormSq_two]
  unfold wkpWeightTwo
  rw [Wkp.value_succ, Wkp.value_one, Wkp.iteratedGradient_zero]

/-- The fixed chart reflection bounded in the norm used by the
order-two forcing graph. -/
theorem wolffChartHalfPlaneReflectionL_semiclassical_le {h : ℝ} (hh : 0 ≤ h)
    (u : AffineSobolevSpace wolffChartHalfPlane 2) :
    semiclassicalWkpNormSq h 2 (wolffChartHalfPlaneReflectionL u) ≤
      40 ^ 2 * semiclassicalWkpNormSq h 2 u := by
  rw [semiclassical_norm_eq_weightTwo, semiclassical_norm_eq_weightTwo]
  exact wolffChartHalfPlaneReflectionL_weighted_le hh u

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.wolffChartHalfPlaneReflectionL_semiclassical_le
