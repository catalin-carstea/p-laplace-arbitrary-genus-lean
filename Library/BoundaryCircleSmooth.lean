import BoundaryEuclideanCircleCover
import Mathlib.Geometry.Manifold.Instances.Sphere
noncomputable section
open TauCeti
open scoped Manifold ContDiff Real
namespace PLaplaceGenus
local notation "E₁" => EuclideanSpace ℝ (Fin 1)

/-- A smooth map from the standard circle yields the actual smooth boundary
model parametrization used by the integration theorem. -/
theorem euclideanBoundaryCircleParam_contMDiff
    {N : Type*} [TopologicalSpace N] [ChartedSpace E₁ N]
    (e : Circle → N) (he : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) 2 e) :
    ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) 2
      (fun y : E₁ => e (standardBoundaryCircle (surfaceBoundaryCoordinate y))) := by
  have hscale : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ) 2
      (fun y : E₁ => (2 * Real.pi) * surfaceBoundaryCoordinate y) := by
    apply ContDiff.contMDiff
    exact contDiff_const.mul surfaceBoundaryCoordinate.contDiff
  exact he.comp (contMDiff_circleExp.comp hscale)

#print axioms euclideanBoundaryCircleParam_contMDiff
end PLaplaceGenus
