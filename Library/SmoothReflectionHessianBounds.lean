import SmoothReflectionSecondBound
open MeasureTheory TauCeti TopologicalSpace
open scoped ENNReal
namespace PLaplaceGenus

/-- All four reflected Hessian entries satisfy the uniform coordinate bound. -/
theorem smoothReflection_hessian_coordinate_bounds (u : halfSpaceSmoothSubmodule 0) :
    (‖(scalar0.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
      ((column0.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
        (Wkp.iteratedGradient 1 (smoothReflection u)))‖ ≤ 10 * ‖(u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2)‖) ∧
    (‖(scalar0.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
      ((column1.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
        (Wkp.iteratedGradient 1 (smoothReflection u)))‖ ≤ 10 * ‖(u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2)‖) ∧
    (‖(scalar1.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
      ((column0.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
        (Wkp.iteratedGradient 1 (smoothReflection u)))‖ ≤ 10 * ‖(u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2)‖) ∧
    (‖(scalar1.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
      ((column1.compLpL 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
        (Wkp.iteratedGradient 1 (smoothReflection u)))‖ ≤ 10 * ‖(u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2)‖) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply smoothReflection_second_coordinate_bound u (1,0) (1,0) scalar0 column0
      scalar0_norm_le column0_norm_le (a := 3) (b := -8)
    · intro v; simp [scalar0, WithLp.prod_inner_apply]
    · intro A; rfl
    · intro F x; rfl
    · norm_num
    · intro F hF z
      have h := normalReflectedBranch_normal_second F hF z
      linarith
  · apply smoothReflection_second_coordinate_bound u (1,0) (0,1) scalar0 column1
      scalar0_norm_le column1_norm_le (a := -3) (b := 4)
    · intro v; simp [scalar0, WithLp.prod_inner_apply]
    · intro A; rfl
    · intro F x; rfl
    · norm_num
    · intro F hF z
      exact normalReflectedBranch_tangential_normal F hF z
  · apply smoothReflection_second_coordinate_bound u (0,1) (1,0) scalar1 column0
      scalar1_norm_le column0_norm_le (a := -3) (b := 4)
    · intro v; simp [scalar1, WithLp.prod_inner_apply]
    · intro A; rfl
    · intro F x; rfl
    · norm_num
    · intro F hF z
      exact normalReflectedBranch_normal_tangential F hF 1 z
  · apply smoothReflection_second_coordinate_bound u (0,1) (0,1) scalar1 column1
      scalar1_norm_le column1_norm_le (a := 3) (b := -2)
    · intro v; simp [scalar1, WithLp.prod_inner_apply]
    · intro A; rfl
    · intro F x; rfl
    · norm_num
    · intro F hF z
      have h := normalReflectedBranch_tangential_second F hF 1 1 z
      linarith

#print axioms smoothReflection_hessian_coordinate_bounds
end PLaplaceGenus
