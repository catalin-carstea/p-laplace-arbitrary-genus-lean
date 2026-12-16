import FluxFrechet

noncomputable section

open Matrix

namespace PLaplaceGenus

/-- A conformal metric rescaling in dimension two multiplies the full
coordinate flux density by the same scalar as the p-energy density. -/
theorem fluxVector_smul_metric {c : ℝ} (hc : 0 < c) (p : ℝ)
    {G : Mat₂} (hG : G.PosDef) (v : Covector) :
    fluxVector p (c • G) v = c ^ (1 - p / 2) • fluxVector p G v := by
  have hdet : (c • G).det = c ^ 2 * G.det := by simp
  have hunit := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  let _ := invertibleOfNonzero hc.ne'
  have hinv : (c • G)⁻¹ = c⁻¹ • G⁻¹ := by rw [G.inv_smul c hunit, invOf_eq_inv]
  have hlen : lengthSq (c • G) v = c⁻¹ * lengthSq G v := by
    rw [lengthSq, hinv, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rfl
  have hv : 0 ≤ lengthSq G v := by
    by_cases hz : v = 0
    · simp [lengthSq,hz]
    · exact (hG.inv.dotProduct_mulVec_pos hz).le
  unfold fluxVector
  rw [hdet,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le,hlen,
    Real.mul_rpow (inv_nonneg.mpr hc.le) hv,Real.inv_rpow hc.le,hinv,smul_mulVec,
    smul_smul,smul_smul]
  have hscale : c ^ (1 - p / 2) = (c ^ ((p - 2) / 2))⁻¹ := by
    rw [← Real.rpow_neg hc.le]
    congr 1
    ring
  rw [hscale]
  congr 1
  calc
    _ = (c * c⁻¹) * ((c ^ ((p - 2) / 2))⁻¹ *
        (Real.sqrt G.det * lengthSq G v ^ ((p - 2) / 2))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hc.ne',one_mul]

/-- The exponential form of the conformal weight applies to the exact
metric flux in an adapted sheet. -/
theorem fluxVector_exp_conformal {p l σ : ℝ} {G : Mat₂} (hG : G.PosDef) (v : Covector) :
    σ • fluxVector p (Real.exp (2*l) • G) v =
      (σ * Real.exp ((2-p)*l)) • fluxVector p G v := by
  rw [fluxVector_smul_metric (Real.exp_pos _) p hG, smul_smul, ← Real.exp_mul]
  congr 2
  ring

end PLaplaceGenus

#print axioms PLaplaceGenus.fluxVector_exp_conformal
