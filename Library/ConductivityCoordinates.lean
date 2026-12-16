import MetricSupport.Reconstruction

noncomputable section

namespace PLaplaceGenus

open Matrix

/-- Under an oriented chart change, the conductivity transforms as a contravariant tensor density. -/
theorem conductivity_change_coordinates (p : ℝ) (P G : Mat₂) (v : Covector)
    (hP : 0 < P.det) :
    conductivity p (P⁻¹ᵀ * G * P⁻¹) (P⁻¹ᵀ *ᵥ v) =
      P.det⁻¹ • (P * conductivity p G v * Pᵀ) := by
  have hunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.ne'
  have hleft : Pᵀ * P⁻¹ᵀ = 1 := by
    rw [← transpose_mul, P.nonsing_inv_mul hunit, transpose_one]
  have hinv : (P⁻¹ᵀ * G * P⁻¹)⁻¹ = P * G⁻¹ * Pᵀ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_nonsing_inv,
      Matrix.nonsing_inv_nonsing_inv _ hunit,
      Matrix.nonsing_inv_nonsing_inv _ (by simpa using hunit), Matrix.mul_assoc]
  have hw : (P⁻¹ᵀ * G * P⁻¹)⁻¹ *ᵥ (P⁻¹ᵀ *ᵥ v) = P *ᵥ (G⁻¹ *ᵥ v) := by
    rw [hinv, mulVec_mulVec, Matrix.mul_assoc, hleft, mul_one, ← mulVec_mulVec]
  have hlen : lengthSq (P⁻¹ᵀ * G * P⁻¹) (P⁻¹ᵀ *ᵥ v) = lengthSq G v := by
    unfold lengthSq
    rw [hw, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hleft, one_mulVec]
  have hdet : (P⁻¹ᵀ * G * P⁻¹).det = P.det⁻¹ ^ 2 * G.det := by
    simp only [det_mul, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv]
    ring
  have houter (w : Covector) : P * vecMulVec w w * Pᵀ = vecMulVec (P *ᵥ w) (P *ᵥ w) := by
    rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, transpose_transpose]
  unfold conductivity
  dsimp only
  rw [hw, hinv]
  simp only [hlen, hdet, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr hP.le), Matrix.mul_smul, Matrix.smul_mul, mul_add,
    add_mul, houter, smul_smul]
  rw [mul_assoc P.det⁻¹]

end PLaplaceGenus
