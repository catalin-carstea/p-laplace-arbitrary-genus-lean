import CauchyKernelIntegralNormMinkowski

open MeasureTheory Set Metric ENNReal

namespace PLaplaceGenus

/-- The planar Cauchy operator `L f z = ∫ w, (z - w)⁻¹ * f w` (equal to `π` times
`TauCeti.cauchyTransform f z`). -/
noncomputable def cauchyOp (f : ℂ → ℂ) (z : ℂ) : ℂ := ∫ w, (z - w)⁻¹ * f w

/-- Explicit column constant `A₁(R)`. -/
noncomputable def columnConst (R : ℝ) : ℝ :=
  4 * Real.pi * (2 * R) ^ (1 / 2 : ℝ) + Real.pi * R ^ 2 * (2 * R) ^ (-(3 / 2 : ℝ))

theorem columnConst_nonneg {R : ℝ} (hR : 0 < R) : 0 ≤ columnConst R := by
  unfold columnConst
  have h1 : 0 ≤ (2 * R) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h2 : 0 ≤ (2 * R) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  positivity

theorem enorm_inv_rpow (x : ℂ) :
    ‖x⁻¹‖ₑ ^ (3 / 2 : ℝ) = ENNReal.ofReal (‖x‖ ^ (-(3 / 2 : ℝ))) := by
  rw [← ofReal_norm, norm_inv,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]

/-- Column bound, `lintegral` form. -/
theorem lintegral_column_le (c : ℂ) {R : ℝ} (hR : 0 < R) (w : ℂ) :
    ∫⁻ z in closedBall c R, ‖(z - w)⁻¹‖ₑ ^ (3 / 2 : ℝ) ≤ ENNReal.ofReal (columnConst R) := by
  simp_rw [enorm_inv_rpow]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_column c hR w)
    (Filter.Eventually.of_forall (fun z => Real.rpow_nonneg (norm_nonneg _) _))]
  exact ENNReal.ofReal_le_ofReal (column_bound c hR w)

theorem measurable_cauchyKernel : Measurable (Function.uncurry fun z w : ℂ => (z - w)⁻¹) := by
  fun_prop

/-- **Boundedness** `L¹ → L^{3/2}(B)`: `‖L f‖_{L^{3/2}(B)} ≤ A₂ ‖f‖₁` with
`A₂ = (columnConst R)^{2/3}`. -/
theorem eLpNorm_cauchyOp_le (c : ℂ) {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (cauchyOp f) (3 / 2) (volume.restrict (closedBall c R)) ≤
      ENNReal.ofReal (columnConst R ^ (2 / 3 : ℝ)) * ∫⁻ w, ‖f w‖ₑ := by
  have h := eLpNorm_kernel_le (fun z w : ℂ => (z - w)⁻¹) measurable_cauchyKernel hf
    (s := closedBall c R) (lintegral_column_le c hR)
  rw [ENNReal.ofReal_rpow_of_nonneg (columnConst_nonneg hR) (by norm_num)] at h
  exact h

/-- Version with the real `L¹` norm. -/
theorem eLpNorm_cauchyOp_le_integral (c : ℂ) {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : Integrable f volume) :
    eLpNorm (cauchyOp f) (3 / 2) (volume.restrict (closedBall c R)) ≤
      ENNReal.ofReal (columnConst R ^ (2 / 3 : ℝ) * ∫ w, ‖f w‖) := by
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (columnConst_nonneg hR) _),
    ofReal_integral_norm_eq_lintegral_eNorm hf]
  exact eLpNorm_cauchyOp_le c hR hf.aestronglyMeasurable

end PLaplaceGenus

#print axioms PLaplaceGenus.eLpNorm_cauchyOp_le
#print axioms PLaplaceGenus.eLpNorm_cauchyOp_le_integral
