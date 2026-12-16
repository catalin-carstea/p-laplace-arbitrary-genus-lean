import WeightedChartPCell
import WeakChartDivergenceCurl

open Matrix
open scoped Matrix.Norms.Elementwise InnerProductSpace

noncomputable section

namespace PLaplaceGenus

/-- Counterclockwise rotation in the actual ordered chart coordinates. -/
def pChartQuarterTurnMatrix : Mat₂ := !![0, -1; 1, 0]

theorem pChartQuarterTurnMatrix_mulVec (v : Covector) :
    pChartQuarterTurnMatrix *ᵥ v = ![-v 1, v 0] := by
  funext i
  fin_cases i <;> simp [pChartQuarterTurnMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem pChartQuarterTurnMatrix_transpose_mul_self :
    pChartQuarterTurnMatrixᵀ * pChartQuarterTurnMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pChartQuarterTurnMatrix, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

theorem pChartQuarterTurnMatrix_mul_transpose :
    pChartQuarterTurnMatrix * pChartQuarterTurnMatrixᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pChartQuarterTurnMatrix, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

/-- Rotation of the inverse metric matrix in the conjugate equation. -/
def pChartDualMatrix (A : Mat₂) : Mat₂ :=
  pChartQuarterTurnMatrix * A⁻¹ * pChartQuarterTurnMatrixᵀ

theorem pChartDualMatrix_posDef {A : Mat₂} (hA : A.PosDef) :
    (pChartDualMatrix A).PosDef := by
  have hP : Function.Injective pChartQuarterTurnMatrixᵀ.mulVec := by
    intro x y h
    have h' := congrArg pChartQuarterTurnMatrix.mulVec h
    simpa only [Function.comp_apply, mulVec_mulVec, pChartQuarterTurnMatrix_mul_transpose,
      one_mulVec] using h'
  simpa only [pChartDualMatrix, conjTranspose_eq_transpose_of_trivial] using
    (hA.inv.mul_mul_conjTranspose_same (B := pChartQuarterTurnMatrix) (by
      intro x y h
      apply hP
      simpa only [← vecMul_transpose, transpose_transpose] using h))

private theorem pChartDualMatrix_mulVec_rotate {A : Mat₂} (v : Covector) :
    pChartDualMatrix A *ᵥ (pChartQuarterTurnMatrix *ᵥ v) =
      pChartQuarterTurnMatrix *ᵥ (A⁻¹ *ᵥ v) := by
  rw [pChartDualMatrix, mulVec_mulVec, mul_assoc, mul_assoc,
    pChartQuarterTurnMatrix_transpose_mul_self, mul_one, mulVec_mulVec]

private theorem dotProduct_pChartQuarterTurnMatrix (v w : Covector) :
    (pChartQuarterTurnMatrix *ᵥ v) ⬝ᵥ (pChartQuarterTurnMatrix *ᵥ w) = v ⬝ᵥ w := by
  simp only [pChartQuarterTurnMatrix_mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_mul_neg]
  ring

set_option maxHeartbeats 4500000 in
/-- The flux of the rotated current at the conjugate exponent is
exactly the rotated original gradient. This includes the critical
value and fixes the handedness for both weak equations. -/
theorem pChartFlux_dual_quarterTurn {p : ℝ} (hp : 1 < p) {A : Mat₂} (hA : A.PosDef)
    (v : Covector) :
    pChartFlux (p / (p - 1)) (pChartDualMatrix A)
      (pChartQuarterTurnMatrix *ᵥ pChartFlux p A v) = pChartQuarterTurnMatrix *ᵥ v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [pChartFlux, mulVec_zero, dotProduct_zero, smul_zero]
  let Qform := v ⬝ᵥ A *ᵥ v
  let R := pChartQuarterTurnMatrix
  let t := Qform ^ ((p - 2) / 2)
  let q := p / (p - 1)
  let J := pChartFlux p A v
  have hQform : 0 < Qform := by
    simpa only [Qform, star_trivial] using hA.dotProduct_mulVec_pos hv
  have hAinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hInvVec : A⁻¹ *ᵥ J = t • v := by
    change A⁻¹ *ᵥ (t • (A *ᵥ v)) = _
    rw [mulVec_smul, mulVec_mulVec, hAinv, one_mulVec]
  have hDual : pChartDualMatrix A *ᵥ (R *ᵥ J) = t • (R *ᵥ v) := by
    rw [show pChartDualMatrix A *ᵥ (R *ᵥ J) =
      R *ᵥ (A⁻¹ *ᵥ J) from pChartDualMatrix_mulVec_rotate J, hInvVec, mulVec_smul]
  have hqf : (R *ᵥ J) ⬝ᵥ pChartDualMatrix A *ᵥ (R *ᵥ J) = Qform ^ (p - 1) := by
    rw [hDual, dotProduct_smul, smul_eq_mul, show (R *ᵥ J) ⬝ᵥ (R *ᵥ v) = J ⬝ᵥ v from
      dotProduct_pChartQuarterTurnMatrix J v]
    change t * ((t • (A *ᵥ v)) ⬝ᵥ v) = _
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm (A *ᵥ v) v]
    change t * (t * Qform) = _
    dsimp only [t]
    rw [← mul_assoc, ← Real.rpow_add hQform]
    conv_lhs => enter [2]; rw [← Real.rpow_one Qform]
    rw [← Real.rpow_add hQform]
    congr 1
    ring
  change ( (R *ᵥ J) ⬝ᵥ pChartDualMatrix A *ᵥ (R *ᵥ J) ) ^ ((q - 2) / 2) •
    (pChartDualMatrix A *ᵥ (R *ᵥ J)) = _
  rw [hqf, hDual, smul_smul, ← Real.rpow_mul hQform.le]
  change (Qform ^ ((p - 1) * ((q - 2) / 2)) * Qform ^ ((p - 2) / 2)) • (R *ᵥ v) = _
  rw [← Real.rpow_add hQform, show (p - 1) * ((q - 2) / 2) + (p - 2) / 2 = 0 by
    dsimp only [q]
    field_simp [(sub_pos.mpr hp).ne']
    ring, Real.rpow_zero, one_smul]

theorem weakChartQuarterTurn_eq_mulVec (v : WeakChartPlane) :
    WithLp.ofLp (weakChartQuarterTurn v) = pChartQuarterTurnMatrix *ᵥ (WithLp.ofLp v) := by
  rw [weakChartQuarterTurn_apply, pChartQuarterTurnMatrix_mulVec]
  have hCoord (j : Fin 2) : ⟪EuclideanSpace.basisFun (Fin 2) ℝ j, v⟫_ℝ = v j :=
    ((EuclideanSpace.basisFun (Fin 2) ℝ).repr_apply_apply v j).symm.trans
      (EuclideanSpace.basisFun_repr (Fin 2) ℝ v j)
  funext i
  simp only [hCoord]
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

end PLaplaceGenus

#print axioms PLaplaceGenus.pChartDualMatrix_posDef
#print axioms PLaplaceGenus.pChartFlux_dual_quarterTurn
#print axioms PLaplaceGenus.weakChartQuarterTurn_eq_mulVec
