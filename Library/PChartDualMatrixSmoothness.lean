import PChartDualFlux
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Matrix Set
open scoped ContDiff Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

/-- For the ordered quarter-turn the dual coefficient is the transpose
divided by the determinant. This includes the zero value under the
matrix inverse convention at a singular matrix. -/
theorem pChartDualMatrix_eq_inv_det_smul_transpose (A : Mat₂) :
    pChartDualMatrix A = A.det⁻¹ • Aᵀ := by
  rw [pChartDualMatrix, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pChartQuarterTurnMatrix, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]

theorem contDiffOn_pChartDualMatrix_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
    {A : E → Mat₂} {U : Set E} (hA : ContDiffOn ℝ n A U) (hdet : ∀ x ∈ U, (A x).det ≠ 0) :
    ContDiffOn ℝ n (pChartDualMatrix ∘ A) U := by
  have hA' : ∀ i j, ContDiffOn ℝ n (fun x => A x i j) U := fun i j =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hA i) j
  have hD : ContDiffOn ℝ n (fun x => (A x).det) U := by
    simp_rw [Matrix.det_fin_two]
    exact ((hA' 0 0).mul (hA' 1 1)).sub ((hA' 0 1).mul (hA' 1 0))
  have hT : ContDiffOn ℝ n (fun x => (A x)ᵀ) U := by
    apply contDiffOn_pi.2
    intro i
    apply contDiffOn_pi.2
    exact fun j => hA' j i
  rw [show pChartDualMatrix ∘ A = fun x => (A x).det⁻¹ • (A x)ᵀ from
    funext (fun x => pChartDualMatrix_eq_inv_det_smul_transpose (A x))]
  exact (hD.inv hdet).smul hT

end PLaplaceGenus

#print axioms PLaplaceGenus.pChartDualMatrix_eq_inv_det_smul_transpose
#print axioms PLaplaceGenus.contDiffOn_pChartDualMatrix_comp
