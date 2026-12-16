import FluxEffectiveMetric
import Mathlib.Algebra.Order.Star.Real

namespace PLaplaceGenus

open Matrix

/-- Multiplying the quadratic metric flux of the inverse conductivity by its
determinant weight recovers the conductivity pairing. -/
theorem weighted_fluxPair_two_inv {C : Mat₂} (hC : C.PosDef) (v w : Covector) :
    Real.sqrt C.det * fluxPair 2 C⁻¹ v w = w ⬝ᵥ C *ᵥ v := by
  have hdet := hC.det_pos
  have hinv := C.nonsing_inv_nonsing_inv (isUnit_iff_ne_zero.mpr hdet.ne')
  have hweight : Real.sqrt C.det * Real.sqrt C⁻¹.det = 1 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv, ← Real.sqrt_mul hdet.le,
      mul_inv_cancel₀ hdet.ne', Real.sqrt_one]
  unfold fluxPair
  norm_num only [sub_self, zero_div, Real.rpow_zero, mul_one]
  rw [hinv, ← mul_assoc, hweight, one_mul]

/-- In dimension two the conductivity density transformation preserves its determinant. -/
theorem linearDensity_det_change_coordinates (P C : Mat₂) (hP : 0 < P.det) :
    (P.det⁻¹ • (P * C * Pᵀ)).det = C.det := by
  simp only [det_smul, Fintype.card_fin, det_mul, det_transpose]
  field_simp [hP.ne']

/-- The inverse metric transforms by covariant pullback and a scalar factor. -/
theorem linearDensity_inv_change_coordinates (P C : Mat₂) (hP : 0 < P.det) :
    (P.det⁻¹ • (P * C * Pᵀ))⁻¹ = P.det • (P⁻¹ᵀ * C⁻¹ * P⁻¹) := by
  have hsmul (a : ℝ) (ha : a ≠ 0) (A : Mat₂) : (a • A)⁻¹ = a⁻¹ • A⁻¹ := by
    by_cases hA : IsUnit A.det
    · apply inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul,
        A.mul_nonsing_inv hA]
    · have hdet : ¬ IsUnit (a • A).det := by
        rw [isUnit_iff_ne_zero] at hA ⊢
        simp [not_ne_iff.mp hA]
      rw [nonsing_inv_apply_not_isUnit _ hdet, nonsing_inv_apply_not_isUnit _ hA,
        smul_zero]
  rw [hsmul _ (inv_ne_zero hP.ne'), inv_inv, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    ← transpose_nonsing_inv, Matrix.mul_assoc]

/-- The conductivity density transformation preserves positive definiteness
under orientation-preserving changes of coordinates. -/
theorem linearDensity_posDef_change_coordinates {P C : Mat₂} (hP : 0 < P.det)
    (hC : C.PosDef) : (P.det⁻¹ • (P * C * Pᵀ)).PosDef := by
  have hunit : IsUnit Pᵀ := (isUnit_iff_isUnit_det _).mpr
    (by simpa only [det_transpose] using isUnit_iff_ne_zero.mpr hP.ne')
  have hpos : (P * C * Pᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hC.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hunit)
  exact hpos.smul (inv_pos.mpr hP)

/-- Using the base metric density makes the inverse conductivity a covariant metric. -/
noncomputable def linearDensityMetric (G C : Mat₂) : Mat₂ :=
  Real.sqrt G.det • C⁻¹

theorem linearDensity_metric_change_coordinates {P G C : Mat₂} (hP : 0 < P.det) :
    linearDensityMetric (P⁻¹ᵀ * G * P⁻¹) (P.det⁻¹ • (P * C * Pᵀ)) =
      P⁻¹ᵀ * linearDensityMetric G C * P⁻¹ := by
  have hdet : (P⁻¹ᵀ * G * P⁻¹).det = P.det⁻¹ ^ 2 * G.det := by
    simp only [det_mul, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv]
    ring
  unfold linearDensityMetric
  rw [hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hP.le),
    linearDensity_inv_change_coordinates P C hP,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  rw [mul_assoc, mul_comm (Real.sqrt G.det), ← mul_assoc,
    inv_mul_cancel₀ hP.ne', one_mul]

theorem linearDensityMetric_posDef {G C : Mat₂} (hG : G.PosDef) (hC : C.PosDef) :
    (linearDensityMetric G C).PosDef :=
  hC.inv.smul (Real.sqrt_pos.2 hG.det_pos)

theorem weighted_fluxPair_two_linearDensityMetric {G C : Mat₂}
    (hG : G.PosDef) (hC : C.PosDef) (v w : Covector) :
    Real.sqrt C.det * fluxPair 2 (linearDensityMetric G C) v w = w ⬝ᵥ C *ᵥ v := by
  rw [linearDensityMetric, fluxPair_two_smul_metric (Real.sqrt_pos.2 hG.det_pos) hC.inv]
  exact weighted_fluxPair_two_inv hC v w

end PLaplaceGenus
