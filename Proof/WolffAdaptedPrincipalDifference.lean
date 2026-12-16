import Proof.WolffAdaptedMatrix

noncomputable section

open Matrix
open scoped Matrix

namespace PLaplaceGenus.Wolff

/-- A polynomial divided difference of the two-dimensional determinant. -/
def adaptedDetDifference (P P₀ Q : Mat₂) : ℝ :=
  Q 0 0 * P 1 1 + P₀ 0 0 * Q 1 1 - (Q 0 1 * P 1 0 + P₀ 0 1 * Q 1 0)

theorem det_sub_eq_mul_adaptedDetDifference (h : ℝ) (P P₀ Q : Mat₂)
    (hP : P - P₀ = h • Q) :
    P.det - P₀.det = h * adaptedDetDifference P P₀ Q := by
  have hRead (i j : Fin 2) : h * Q i j = P i j - P₀ i j := by
    have he := congrArg (fun M : Mat₂ => M i j) hP
    simpa only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] using he.symm
  simp only [adaptedDetDifference, det_fin_two]
  calc
    _ = (P 0 0 - P₀ 0 0) * P 1 1 + P₀ 0 0 * (P 1 1 - P₀ 1 1) -
        ((P 0 1 - P₀ 0 1) * P 1 0 + P₀ 0 1 * (P 1 0 - P₀ 1 0)) := by ring
    _ = _ := by simp only [← hRead]; ring

/-- The exact factor after taking the difference from the leading
normalized principal coefficient. The determinant denominator is that
of the physical chart Jacobian. -/
def adaptedPrincipalDifference (κ : ℝ) (P P₀ Q A A₀ C : Mat₂) : Mat₂ :=
  (κ * P.det)⁻¹ •
    (Q * A * Pᵀ + P₀ * C * Pᵀ + P₀ * A₀ * Qᵀ -
      (κ * adaptedDetDifference P P₀ Q) • (1 : Mat₂))

theorem normalized_adaptedPrincipal_sub_identity (κ h : ℝ) (P P₀ Q A A₀ C : Mat₂)
    (hκ : κ ≠ 0) (hdet : P.det ≠ 0)
    (hP : P - P₀ = h • Q) (hA : A - A₀ = h • C)
    (h₀ : P₀ * A₀ * P₀ᵀ = (κ * P₀.det) • (1 : Mat₂)) :
    (κ * P.det)⁻¹ • (P * A * Pᵀ) - 1 =
      h • adaptedPrincipalDifference κ P P₀ Q A A₀ C := by
  have ht : Pᵀ - P₀ᵀ = h • Qᵀ := by
    simpa only [transpose_sub, transpose_smul] using congrArg Matrix.transpose hP
  have htel :
      P * A * Pᵀ - P₀ * A₀ * P₀ᵀ =
        (P - P₀) * A * Pᵀ + P₀ * (A - A₀) * Pᵀ + P₀ * A₀ * (Pᵀ - P₀ᵀ) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hdet₀ := det_sub_eq_mul_adaptedDetDifference h P P₀ Q hP
  have hscale : P * A * Pᵀ - (κ * P.det) • (1 : Mat₂) =
      h • (Q * A * Pᵀ + P₀ * C * Pᵀ + P₀ * A₀ * Qᵀ -
        (κ * adaptedDetDifference P P₀ Q) • (1 : Mat₂)) := by
    calc
      _ = (P * A * Pᵀ - P₀ * A₀ * P₀ᵀ) -
          (κ * (P.det - P₀.det)) • (1 : Mat₂) := by
        rw [h₀, mul_sub, sub_smul]
        abel
      _ = _ := by
        rw [htel,hP,hA,ht,hdet₀]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_smul]
        rw [mul_left_comm κ h]
  have hc : (κ * P.det) ≠ 0 := mul_ne_zero hκ hdet
  calc
    _ = (κ * P.det)⁻¹ • (P * A * Pᵀ - (κ * P.det) • (1 : Mat₂)) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = _ := by
      rw [hscale, adaptedPrincipalDifference, smul_comm]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.normalized_adaptedPrincipal_sub_identity
