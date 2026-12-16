import SurfaceAmbientCoordinateCover
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

noncomputable section

open Set Filter Function Topology Bundle
open scoped Manifold ContDiff Topology Bundle

namespace PLaplaceGenus.SurfaceExtension

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- Locally invertible coordinate differentials give smooth inverse
frame fields on a manifold with corners. -/
theorem contMDiffAt_inverseCoordinateField {F : X → E} {x : X}
    (hF : ContMDiffAt I 𝓘(ℝ, E) ∞ F x)
    (hx : (mfderiv I 𝓘(ℝ, E) F x).IsInvertible) (v : E) :
    ContMDiffAt I I.tangent ∞
      (fun y ↦ TotalSpace.mk' E y ((mfderiv I 𝓘(ℝ, E) F y).inverse v)) x := by
  let L (y : X) : TangentSpace I y →L[ℝ] E := mfderiv I 𝓘(ℝ, E) F y
  let e := trivializationAt E (TangentSpace I) x
  let D := inTangentCoordinates I 𝓘(ℝ, E) id F L x
  have hD : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ D x := hF.mfderiv_const (by simp)
  have hDx (y : X) (hy : y ∈ e.baseSet) :
      D y = (L y).comp
        ((e.continuousLinearEquivAt ℝ y hy).symm : E →L[ℝ] TangentSpace I y) := by
    change inTangentCoordinates I 𝓘(ℝ, E) id F L x y = _
    rw [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      TangentBundle.continuousLinearMapAt_model_space]
    rw [Trivialization.symm_continuousLinearEquivAt_eq' _ hy]
    rfl
  have hb : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hi : (D x).IsInvertible := by
    rw [hDx x hb]
    exact ContinuousLinearMap.isInvertible_comp_equiv.mpr hx
  have hs : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y ↦ (D y).inverse v) x :=
    ((hi.contDiffAt_map_inverse.contMDiffAt.comp x hD).clm_apply contMDiffAt_const)
  apply (contMDiffAt_section_iff x).mpr
  apply hs.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hb] with y hy
  rw [hDx y hy, ContinuousLinearMap.inverse_comp_equiv]
  rfl

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.contMDiffAt_inverseCoordinateField
