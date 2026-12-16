import MetricSupport.Reconstruction

noncomputable section

namespace PLaplaceGenus

open Matrix

/-- Local energy density before the common factor 1/p. -/
def energyDensity (p : ℝ) (G : Mat₂) (v : Covector) : ℝ :=
  Real.sqrt G.det * lengthSq G v ^ (p / 2)

/-- A positive scalar rescaling of a metric in dimension two multiplies
the energy density by the conformal factor to the power (1-p/2). -/
theorem energyDensity_smul {p c : ℝ} (hc : 0 < c)
    {G : Mat₂} (hG : G.PosDef) (v : Covector) :
    energyDensity p (c • G) v = c ^ (1 - p / 2) * energyDensity p G v := by
  have hdet : (c • G).det = c ^ 2 * G.det := by simp
  have hunit := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  let := invertibleOfNonzero hc.ne'
  have hinv : (c • G)⁻¹ = c⁻¹ • G⁻¹ := by rw [G.inv_smul c hunit, invOf_eq_inv]
  have hlength : lengthSq (c • G) v = c⁻¹ * lengthSq G v := by
    rw [lengthSq, hinv, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rfl
  have hq : 0 ≤ lengthSq G v := by
    by_cases hv : v = 0
    · simp [lengthSq, hv]
    · exact (by simpa [lengthSq] using hG.inv.dotProduct_mulVec_pos hv : 0 < lengthSq G v).le
  unfold energyDensity
  rw [hdet, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, hlength,
    Real.mul_rpow (inv_nonneg.mpr hc.le) hq, Real.inv_rpow hc.le,
    Real.rpow_sub hc, Real.rpow_one]
  ring

/-- The positive weight is absorbed by the effective metric of Theorem 1.3. -/
theorem energyDensity_effectiveMetric {p σ : ℝ} (hp : p ≠ 2) (hσ : 0 < σ)
    {G : Mat₂} (hG : G.PosDef) (v : Covector) :
    energyDensity p (σ ^ (2 / (2 - p)) • G) v = σ * energyDensity p G v := by
  rw [energyDensity_smul (Real.rpow_pos_of_pos hσ _) hG, ← Real.rpow_mul hσ.le]
  rw [show 2 / (2 - p) * (1 - p / 2) = 1 by
    field_simp [sub_ne_zero.mpr (Ne.symm hp)]]
  rw [Real.rpow_one]

end PLaplaceGenus
