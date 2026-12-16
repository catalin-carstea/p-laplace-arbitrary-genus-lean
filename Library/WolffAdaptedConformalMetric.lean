import WolffAdaptedDevelopingJacobian
import WeightedChartPCell
import Proof.ConformalFluxVector
import Proof.WolffAdaptedChartMetric

noncomputable section

open Matrix

namespace PLaplaceGenus.Wolff

/-- The conformal metric expressed in the adapted phase has the inverse
Gram matrix of the intrinsic adaptation, with the original conformal factor. -/
theorem inverseGram_adapted_conformal
    {P Q G : Mat₂} (hP : P.det ≠ 0) {logFactor : ℝ}
    (hG : G = Real.exp (2 * logFactor) • (Pᵀ * P)) :
    (Q * P)⁻¹ᵀ * G * (Q * P)⁻¹ = Real.exp (2 * logFactor) • (Q⁻¹ᵀ * Q⁻¹) := by
  have hPP := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP)
  have hPt : P⁻¹ᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul,hPP,Matrix.transpose_one]
  rw [Matrix.mul_inv_rev,Matrix.transpose_mul,hG,Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  calc
    _ = Q⁻¹ᵀ * (P⁻¹ᵀ * Pᵀ) * (P * P⁻¹) * Q⁻¹ := by noncomm_ring
    _ = _ := by rw [hPt,hPP,Matrix.mul_one,Matrix.mul_one]

/-- The actual radial weak flux of the corrected solution uses the
effective conductivity from the unmodulated conformal chart. -/
theorem pChartFlux_adapted_conformal
    {p σ logFactor : ℝ} (hp : 1 < p) (hσ : 0 < σ)
    {Q : Mat₂} (hQ : Q.det ≠ 0) (w : Covector) :
    pChartFlux p (weightedPChartMatrix p σ (Real.exp (2 * logFactor) • (Q⁻¹ᵀ * Q⁻¹))) w =
      pChartFlux p (weightedPChartMatrix p (σ * Real.exp ((2-p)*logFactor)) (Q⁻¹ᵀ * Q⁻¹)) w := by
  have hG := adaptedChartMetric_posDef hQ
  rw [pChartFlux_weightedPChartMatrix hp hσ (hG.smul (Real.exp_pos _)),
    pChartFlux_weightedPChartMatrix hp (mul_pos hσ (Real.exp_pos _)) hG,
    fluxVector_exp_conformal hG w]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.inverseGram_adapted_conformal
#print axioms PLaplaceGenus.Wolff.pChartFlux_adapted_conformal
