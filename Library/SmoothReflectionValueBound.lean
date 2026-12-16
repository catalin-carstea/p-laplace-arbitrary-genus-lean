import SmoothReflectionMap
import ReflectionScalarNorm
import CanonicalH2Norm
open MeasureTheory TauCeti TopologicalSpace
open scoped ENNReal
namespace PLaplaceGenus

/-- The reflected value component obeys the uniform L² estimate. -/
theorem smoothReflection_value_component_norm_le (u : halfSpaceSmoothSubmodule 0) :
    ‖Wkp.value 2 (smoothReflection u)‖ ≤ 10 * ‖Wkp.value 2 (u : Wkp (volume : Measure ReflectionPlane)
      (normalHalfSpace (E := ℝ) 0) 2 2)‖ := by
  let f : ℝ × ℝ → ℝ := fun z => smoothRep u (WithLp.toLp 2 z)
  have hf : Continuous f := ((smoothRep_smooth u).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff).continuous
  have hv : Wkp.value 2 (smoothReflection u) =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)]
      fun x => twoScaleScalar f 3 (-2) x.ofLp := by
    have h := smoothReflection_value u
    filter_upwards [h] with x hx
    rw [hx]
    exact congrFun (normalReflection_eq_twoScale f).symm x.ofLp
  have hw : Wkp.value 2 (u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2)
      =ᵐ[(volume : Measure ReflectionPlane).restrict (normalHalfSpace (E := ℝ) 0)] fun x => f x.ofLp := by
    simpa [f] using smoothRep_value u
  have hb := twoScaleScalar_canonical_norm_bound f hf 3 (-2) 10 (by norm_num) (by norm_num)
    (Wkp.value 2 (smoothReflection u))
    (Wkp.value 2 (u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2)) hv hw
  exact hb

theorem smoothReflection_value_norm_le (u : halfSpaceSmoothSubmodule 0) :
    ‖Wkp.value 2 (smoothReflection u)‖ ≤ 10 * ‖(u : Wkp (volume : Measure ReflectionPlane)
      (normalHalfSpace (E := ℝ) 0) 2 2)‖ := by
  have hn := canonical_H2_norm_sq (u : Wkp (volume : Measure ReflectionPlane)
    (normalHalfSpace (E := ℝ) 0) 2 2)
  have hval : ‖Wkp.value 2 (u : Wkp (volume : Measure ReflectionPlane)
    (normalHalfSpace (E := ℝ) 0) 2 2)‖ ≤ ‖(u : Wkp (volume : Measure ReflectionPlane)
    (normalHalfSpace (E := ℝ) 0) 2 2)‖ := by
    nlinarith [norm_nonneg (Wkp.value 2 (u : Wkp (volume : Measure ReflectionPlane)
      (normalHalfSpace (E := ℝ) 0) 2 2)),
      norm_nonneg (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (u : Wkp (volume : Measure ReflectionPlane)
        (normalHalfSpace (E := ℝ) 0) 2 2))),
      norm_nonneg (Wkp.iteratedGradient 1 (u : Wkp (volume : Measure ReflectionPlane)
        (normalHalfSpace (E := ℝ) 0) 2 2)), norm_nonneg (u : Wkp (volume : Measure ReflectionPlane)
        (normalHalfSpace (E := ℝ) 0) 2 2)]
  exact (smoothReflection_value_component_norm_le u).trans (mul_le_mul_of_nonneg_left hval (by norm_num))

#print axioms smoothReflection_value_norm_le
end PLaplaceGenus
