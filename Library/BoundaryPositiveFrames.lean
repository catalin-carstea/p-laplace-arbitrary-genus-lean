import BoundaryCircleSmooth
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
open Bundle Set TauCeti
open scoped Manifold ContDiff
namespace PLaplaceGenus
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
variable {N : Type*} [TopologicalSpace N] [ChartedSpace E₁ N] [IsManifold 𝓘(ℝ, E₁) ∞ N]

def standardBoundaryModelOrientation : Manifold.Orientation 𝓘(ℝ, E₁) E₁ (Fin 1) :=
  Manifold.Orientation.model surfaceBoundaryBasis.orientation (by simp)

/-- A smooth positively oriented parametrization determines the derivative
frames required by the boundary integration theorem. -/
theorem positiveBoundaryParametrization_exists_frames
    {κ : Type*} (lb : Manifold.OrientationLift 𝓘(ℝ, E₁) N (Fin 1))
    (Q : κ → E₁ → N) (hQ : ∀ i, ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) 2 (Q i))
    (hpos : ∀ i t, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation
      (Manifold.Orientation.mk lb) (Q i) t) :
    ∃ frame : ∀ i t, E₁ ≃L[ℝ] TangentSpace 𝓘(ℝ, E₁) (Q i t),
      (∀ i t, HasMFDerivAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) (Q i) t
        ((frame i t).toContinuousLinearMap.comp (NormedSpace.fromTangentSpace t).toContinuousLinearMap)) ∧
      (∀ i t, Orientation.map (Fin 1) (frame i t).toLinearEquiv surfaceBoundaryBasis.orientation =
        lb.orientationAt (Q i t)) := by
  classical
  choose D hD hori using fun i t => (Manifold.Orientation.isOrientationPreservingAt_iff
    standardBoundaryModelOrientation (Manifold.Orientation.mk lb) (Q i) t).mp (hpos i t)
  let frame (i : κ) (t : E₁) : E₁ ≃L[ℝ] TangentSpace 𝓘(ℝ, E₁) (Q i t) :=
    (NormedSpace.fromTangentSpace t).symm.trans (D i t)
  refine ⟨frame, ?_, ?_⟩
  · intro i t
    have hd := ((hQ i t).mdifferentiableAt (by norm_num)).hasMFDerivAt
    convert hd using 1
    ext v
    change D i t ((NormedSpace.fromTangentSpace t).symm (NormedSpace.fromTangentSpace t v)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg (fun L : TangentSpace 𝓘(ℝ, E₁) t →L[ℝ] TangentSpace 𝓘(ℝ, E₁) (Q i t) => L v) (hD i t)
  · intro i t
    have h := hori i t
    rw [standardBoundaryModelOrientation, Manifold.Orientation.orientationAt_model] at h
    change Orientation.map (Fin 1) (D i t).toLinearEquiv surfaceBoundaryBasis.orientation = _ at h
    exact h

#print axioms positiveBoundaryParametrization_exists_frames
end PLaplaceGenus
