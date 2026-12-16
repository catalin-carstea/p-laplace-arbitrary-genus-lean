import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped Matrix
namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
/-- Matrix of a chart derivative in the standard orthonormal basis. -/
noncomputable def euclideanJacobian (A : E →L[ℝ] E) :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis A.toLinearMap

theorem ofLp_adjoint_eq_transpose_mulVec (A : E →L[ℝ] E) (v : E) :
    WithLp.ofLp (A.adjoint v) = (euclideanJacobian A)ᵀ *ᵥ WithLp.ofLp v := by
  have h := LinearMap.toMatrix_mulVec_repr
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis A.adjoint.toLinearMap v
  have hm := LinearMap.toMatrix_adjoint (EuclideanSpace.basisFun (Fin 2) ℝ)
    (EuclideanSpace.basisFun (Fin 2) ℝ) A.toLinearMap
  rw [ContinuousLinearMap.adjoint_toLinearMap] at hm
  have hm' : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis A.adjoint.toLinearMap = (euclideanJacobian A)ᵀ := by
    simpa only [euclideanJacobian, Matrix.conjTranspose_eq_transpose_of_trivial] using hm
  rw [hm'] at h
  exact h.symm

theorem ofLp_eq_invTranspose_mulVec_adjoint (A : E →L[ℝ] E) (v : E) (hA : (euclideanJacobian A).det ≠ 0) :
    WithLp.ofLp v = (euclideanJacobian A)⁻¹ᵀ *ᵥ WithLp.ofLp (A.adjoint v) := by
  rw [ofLp_adjoint_eq_transpose_mulVec, Matrix.transpose_nonsing_inv, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (by simpa using (isUnit_iff_ne_zero.mpr hA : IsUnit (euclideanJacobian A).det)), Matrix.one_mulVec]

end PLaplaceGenus
