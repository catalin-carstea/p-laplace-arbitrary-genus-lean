import LinearDensityEncoding

namespace PLaplaceGenus

open Matrix

/-- The determinant-one density associated with a positive density. -/
noncomputable def normalizedDensity (C : Mat₂) : Mat₂ := (Real.sqrt C.det)⁻¹ • C

theorem normalizedDensity_det {C : Mat₂} (hC : C.PosDef) :
    (normalizedDensity C).det = 1 := by
  have hsq : (Real.sqrt C.det)^2 = C.det := Real.sq_sqrt hC.det_pos.le
  have hs : Real.sqrt C.det ≠ 0 := (Real.sqrt_pos.2 hC.det_pos).ne'
  unfold normalizedDensity
  rw [Matrix.det_smul]
  simp only [Fintype.card_fin]
  rw [inv_pow]
  calc
    (Real.sqrt C.det ^ 2)⁻¹ * C.det = (Real.sqrt C.det ^ 2)⁻¹ * (Real.sqrt C.det ^ 2) := by rw [hsq]
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ hs)

theorem normalizedDensity_change_coordinates {P C : Mat₂} (hP : 0 < P.det) :
    normalizedDensity (P.det⁻¹ • (P * C * Pᵀ)) =
      P.det⁻¹ • (P * normalizedDensity C * Pᵀ) := by
  unfold normalizedDensity
  rw [linearDensity_det_change_coordinates P C hP]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  ring

/-- A positively oriented conformal matrix obeys the real Cauchy–Riemann relations. -/
theorem conformalMatrix_cauchyRiemann {P : Mat₂}
    (hP : P * Pᵀ = P.det • (1 : Mat₂)) :
    P 0 0 = P 1 1 ∧ P 0 1 = - P 1 0 := by
  have h₀ := congrArg (fun A : Mat₂ => A 0 0) hP
  have h₁ := congrArg (fun A : Mat₂ => A 1 1) hP
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ite_true, mul_one] at h₀ h₁
  rw [Matrix.det_fin_two] at h₀ h₁
  have hsum : (P 0 0 - P 1 1)^2 + (P 0 1 + P 1 0)^2 = 0 := by nlinarith [h₀, h₁]
  constructor <;> nlinarith [sq_nonneg (P 0 0 - P 1 1), sq_nonneg (P 0 1 + P 1 0)]

#print axioms normalizedDensity_det
#print axioms normalizedDensity_change_coordinates
#print axioms conformalMatrix_cauchyRiemann

end PLaplaceGenus
