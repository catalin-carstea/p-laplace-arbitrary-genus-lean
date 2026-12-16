import Proof.WolffEuclideanModulatedAdaptation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

noncomputable section

open Function Matrix
open scoped Matrix ContDiff BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "matrixOperator" => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)

/-- The flat metric in the inverse adapted coordinates is positive
definite wherever the actual coordinate derivative is invertible. -/
theorem adaptedChartMetric_posDef {A : Mat₂} (hA : A.det ≠ 0) :
    (A⁻¹ᵀ * A⁻¹).PosDef := by
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.mpr hA)
  have hi := Matrix.isUnit_nonsing_inv_iff.mpr hu
  exact (Matrix.conjTranspose_eq_transpose_of_trivial A⁻¹) ▸
    Matrix.PosDef.conjTranspose_mul_self A⁻¹ (Matrix.mulVec_injective_of_isUnit hi)

/-- Smoothness of the two-dimensional flat metric in inverse
coordinates follows entrywise from a nonvanishing determinant. -/
theorem contDiffOn_adaptedChartMetric
    (A : E → Mat₂) {S : Set E}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) S)
    (hD : ∀ x ∈ S, (A x).det ≠ 0) :
    ∀ i j, ContDiffOn ℝ ∞ (fun x => ((A x)⁻¹ᵀ * (A x)⁻¹) i j) S := by
  have hdet : ContDiffOn ℝ ∞ (fun x => (A x).det) S := by
    simp only [Matrix.det_fin_two]
    exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))
  have hDetInv : ContDiffOn ℝ ∞ (fun x => (A x).det⁻¹) S := hdet.inv hD
  have hInv (i j : Fin 2) : ContDiffOn ℝ ∞ (fun x => ((A x)⁻¹) i j) S := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.adjugate_fin_two,Matrix.smul_apply,
      smul_eq_mul]
    fin_cases i <;> fin_cases j
    · simpa using hDetInv.mul (hA 1 1)
    · simpa using hDetInv.mul ((hA 0 1).neg)
    · simpa using hDetInv.mul ((hA 1 0).neg)
    · simpa using hDetInv.mul (hA 0 0)
  intro i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  exact ContDiffOn.sum fun k _ => (hInv k i).mul (hInv k j)

/-- Transposing an adapted coframe preserves its Euclidean operator norm. -/
theorem norm_matrixOperator_transpose (A : Mat₂) :
    ‖matrixOperator Aᵀ‖ = ‖matrixOperator A‖ := by
  let B := matrixOperator A
  have hL : matrixOperator Aᵀ = B.adjoint := by
    apply ContinuousLinearMap.ext
    intro x
    apply WithLp.ofLp_injective
    rw [Matrix.ofLp_toEuclideanCLM,ofLp_adjoint_eq_transpose_mulVec,
      show euclideanJacobian B = A from euclideanJacobian_matrixOperator A]

  rw [hL]
  exact ContinuousLinearMap.adjoint.norm_map B

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.adaptedChartMetric_posDef
#print axioms PLaplaceGenus.Wolff.contDiffOn_adaptedChartMetric
#print axioms PLaplaceGenus.Wolff.norm_matrixOperator_transpose
