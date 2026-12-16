import SmoothReflectionHessianBounds
import ReflectionGraphNormAssembly
open MeasureTheory TauCeti TopologicalSpace
open scoped ENNReal
namespace PLaplaceGenus

/-- The concrete smooth 3,-2 reflection is bounded in the canonical graph norm. -/
theorem smoothReflection_norm_le (u : halfSpaceSmoothSubmodule 0) :
    ‖smoothReflectionLinear u‖ ≤ 70 * ‖(u : Wkp (volume : Measure MollifierNormalPlane)
      (normalHalfSpace (E := ℝ) 0) 2 2)‖ := by
  obtain ⟨h00, h01, h10, h11⟩ := smoothReflection_hessian_coordinate_bounds u
  have h := canonical_graph_norm_le_of_coordinate_bounds
    (u : Wkp (volume : Measure MollifierNormalPlane) (normalHalfSpace (E := ℝ) 0) 2 2)
    (smoothReflection u) 10 (by norm_num) (smoothReflection_value_norm_le u)
    (smoothReflection_gradient_normal_bound u) (smoothReflection_gradient_tangent_bound u)
    h00 h01 h10 h11
  norm_num at h ⊢
  exact h

/-- Bounded 3,-2 normal reflection from the half-plane to the full plane. -/
noncomputable def halfSpaceReflectionL :=
  completeSmoothReflection 0 smoothReflectionLinear

/-- The operator norm is at most 70 in Tau's canonical W²,² graph norm. -/
theorem halfSpaceReflectionL_norm_le : ‖halfSpaceReflectionL‖ ≤ 70 :=
  completeSmoothReflection_norm_le 0 smoothReflectionLinear 70 (by norm_num) smoothReflection_norm_le

/-- The full reflection agrees with the explicit smooth 3,-2 reflection on the
dense globally smooth submodule. -/
theorem halfSpaceReflectionL_apply_smooth (u : halfSpaceSmoothSubmodule 0) :
    halfSpaceReflectionL u = smoothReflectionLinear u :=
  completeSmoothReflection_apply 0 smoothReflectionLinear 70 smoothReflection_norm_le u

/-- Canonical restriction from the full plane to the positive half-plane. -/
noncomputable def halfSpaceRestrictionL :=
  Wkp.restrictL (mu := (volume : Measure MollifierNormalPlane)) (p := (2 : ℝ≥0∞))
    (le_top : normalHalfSpace (E := ℝ) 0 ≤ ⊤) 2

set_option maxHeartbeats 1600000 in
/-- Restriction to the original half-space is a left inverse to reflection. -/
theorem halfSpaceReflectionL_restrict
    (u : Wkp (volume : Measure MollifierNormalPlane) (normalHalfSpace (E := ℝ) 0) 2 2) :
    halfSpaceRestrictionL (halfSpaceReflectionL u) = u := by
  exact completeSmoothReflection_rightInverse 0 smoothReflectionLinear halfSpaceRestrictionL 70
    smoothReflection_norm_le smoothReflectionLinear_restrict u

#print axioms smoothReflection_norm_le
#print axioms halfSpaceReflectionL
#print axioms halfSpaceReflectionL_norm_le
#print axioms halfSpaceReflectionL_apply_smooth
#print axioms halfSpaceReflectionL_restrict
end PLaplaceGenus
