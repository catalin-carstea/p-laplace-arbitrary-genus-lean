import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory MeasureTheory.Measure
open scoped ContDiff

namespace PLaplaceGenus

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dilation by an inverse length scale with the mass-preserving factor. -/
def scaledMollifier (r : ℝ) (ρ : E → ℝ) (x : E) : ℝ :=
  r ^ Module.finrank ℝ E * ρ (r • x)

theorem fderiv_scaledMollifier (r : ℝ) {ρ : E → ℝ} (hρ : Differentiable ℝ ρ) (x : E) :
    fderiv ℝ (scaledMollifier r ρ) x =
      (r ^ Module.finrank ℝ E * r) • fderiv ℝ ρ (r • x) := by
  let C := r • ContinuousLinearMap.id ℝ E
  have H := ((hρ (r • x)).hasFDerivAt.comp x C.hasFDerivAt).const_mul (r ^ Module.finrank ℝ E)
  change HasFDerivAt (scaledMollifier r ρ) _ x at H
  rw [H.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp [C, smul_eq_mul, ← mul_assoc]

theorem hasCompactSupport_scaledMollifier {r : ℝ} (hr : r ≠ 0) {ρ : E → ℝ}
    (hρ : HasCompactSupport ρ) : HasCompactSupport (scaledMollifier r ρ) := by
  change HasCompactSupport ((fun _ : E => r ^ Module.finrank ℝ E) • (fun x : E => ρ (r • x)))
  have hs : HasCompactSupport (fun x : E => ρ (r • x)) := hρ.comp_smul hr
  exact hs.smul_left

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

theorem integral_scaledMollifier {r : ℝ} (hr : 0 < r) (ρ : E → ℝ) :
    ∫ x, scaledMollifier r ρ x ∂μ = ∫ x, ρ x ∂μ := by
  simp only [scaledMollifier, integral_const_mul]
  rw [integral_comp_smul_of_nonneg μ ρ r (hR := hr.le), smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

/-- The first absolute moment of the derivative kernel is independent of
the mollification scale. This is the kernel used in the Lipschitz-coefficient
commutator with mollification. -/
theorem integral_norm_mul_norm_fderiv_scaledMollifier {r : ℝ} (hr : 0 < r)
    {ρ : E → ℝ} (hρ : Differentiable ℝ ρ) :
    ∫ x, ‖x‖ * ‖fderiv ℝ (scaledMollifier r ρ) x‖ ∂μ =
      ∫ x, ‖x‖ * ‖fderiv ℝ ρ x‖ ∂μ := by
  have he (x : E) : ‖x‖ * ‖fderiv ℝ (scaledMollifier r ρ) x‖ =
      r ^ Module.finrank ℝ E * (‖r • x‖ * ‖fderiv ℝ ρ (r • x)‖) := by
    rw [fderiv_scaledMollifier r hρ, norm_smul, norm_smul, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.le _) hr.le)]
    ring
  simp_rw [he, integral_const_mul]
  rw [integral_comp_smul_of_nonneg μ (fun x => ‖x‖ * ‖fderiv ℝ ρ x‖) r (hR := hr.le),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

/-- The first absolute moment of each directional derivative is preserved
by the same mass-preserving dilation. -/
theorem integral_norm_mul_norm_directional_scaledMollifier {r : ℝ} (hr : 0 < r)
    {ρ : E → ℝ} (hρ : Differentiable ℝ ρ) (v : E) :
    ∫ x, ‖x‖ * ‖fderiv ℝ (scaledMollifier r ρ) x v‖ ∂μ =
      ∫ x, ‖x‖ * ‖fderiv ℝ ρ x v‖ ∂μ := by
  have he (x : E) : ‖x‖ * ‖fderiv ℝ (scaledMollifier r ρ) x v‖ =
      r ^ Module.finrank ℝ E * (‖r • x‖ * ‖fderiv ℝ ρ (r • x) v‖) := by
    rw [fderiv_scaledMollifier r hρ, _root_.smul_apply, norm_smul, norm_smul,
      Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.le _) hr.le)]
    ring
  simp_rw [he, integral_const_mul]
  rw [integral_comp_smul_of_nonneg μ (fun x => ‖x‖ * ‖fderiv ℝ ρ x v‖) r (hR := hr.le),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

end

end PLaplaceGenus

#print axioms PLaplaceGenus.integral_scaledMollifier
#print axioms PLaplaceGenus.integral_norm_mul_norm_fderiv_scaledMollifier
#print axioms PLaplaceGenus.integral_norm_mul_norm_directional_scaledMollifier
