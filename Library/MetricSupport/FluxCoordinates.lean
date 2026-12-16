import MetricSupport.EnergyVariation

namespace PLaplaceGenus

open Matrix

/-- The coordinate energy density acquires the inverse Jacobian factor. -/
theorem energyDensity_change_coordinates (p : ℝ) (P G : Mat₂) (v : Covector)
    (hP : 0 < P.det) :
    energyDensity p (P⁻¹ᵀ * G * P⁻¹) (P⁻¹ᵀ *ᵥ v) =
      P.det⁻¹ * energyDensity p G v := by
  have hunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.ne'
  have hleft : Pᵀ * P⁻¹ᵀ = 1 := by
    rw [← transpose_mul, P.nonsing_inv_mul hunit, transpose_one]
  have hinv : (P⁻¹ᵀ * G * P⁻¹)⁻¹ = P * G⁻¹ * Pᵀ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_nonsing_inv,
      Matrix.nonsing_inv_nonsing_inv _ hunit, Matrix.nonsing_inv_nonsing_inv _ (by simpa using hunit), Matrix.mul_assoc]
  have hlen : lengthSq (P⁻¹ᵀ * G * P⁻¹) (P⁻¹ᵀ *ᵥ v) = lengthSq G v := by
    unfold lengthSq
    rw [hinv, mulVec_mulVec, Matrix.mul_assoc, hleft, mul_one, ← mulVec_mulVec,
      dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hleft, one_mulVec]
  have hdet : (P⁻¹ᵀ * G * P⁻¹).det = P.det⁻¹ ^ 2 * G.det := by
    simp only [det_mul, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv]
    ring
  unfold energyDensity
  rw [hlen, hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hP.le)]
  ring

/-- The weak flux pairing transforms by the same density factor as the
energy. The derivative argument covers both nonzero and zero covectors. -/
theorem fluxPair_change_coordinates {p : ℝ} (hp : 1 < p)
    {G P : Mat₂} (hG : G.PosDef) (hP : 0 < P.det) (v h : Covector) :
    fluxPair p (P⁻¹ᵀ * G * P⁻¹) (P⁻¹ᵀ *ᵥ v) (P⁻¹ᵀ *ᵥ h) =
      P.det⁻¹ * fluxPair p G v h := by
  have hinv : IsUnit P⁻¹.det := P.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hP.ne')
  have hG' : (P⁻¹ᵀ * G * P⁻¹).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hG.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hinv))
  have hderiv := hasDerivAt_normalizedEnergyDensity hp hG' (P⁻¹ᵀ *ᵥ v) (P⁻¹ᵀ *ᵥ h)
  have hscaled := (hasDerivAt_normalizedEnergyDensity hp hG v h).const_mul P.det⁻¹
  have hfun : (fun t : ℝ => energyDensity p (P⁻¹ᵀ * G * P⁻¹)
      (P⁻¹ᵀ *ᵥ v + t • (P⁻¹ᵀ *ᵥ h)) / p) =
      (fun t : ℝ => P.det⁻¹ * (energyDensity p G (v + t • h) / p)) := by
    funext t
    rw [← mulVec_smul, ← mulVec_add, energyDensity_change_coordinates p P G _ hP, mul_div_assoc]
  rw [hfun] at hderiv
  exact hderiv.unique hscaled

end PLaplaceGenus
