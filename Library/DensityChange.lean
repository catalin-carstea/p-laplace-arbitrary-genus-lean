import Mathlib.MeasureTheory.Function.Jacobian

open MeasureTheory Set

namespace PLaplaceGenus

/-- Integrating a chart density is invariant under an orientation-preserving
change of coordinates when the density transforms by the inverse Jacobian. -/
theorem integral_image_eq_of_coordinate_density
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} (hs : MeasurableSet s) {f : E → E} {D : E → E →L[ℝ] E}
    (hD : ∀ x ∈ s, HasFDerivWithinAt f (D x) s x) (hf : InjOn f s)
    (hpos : ∀ x ∈ s, 0 < (D x).det) (density density' : E → ℝ)
    (hcov : ∀ᵐ x ∂μ.restrict s, density' (f x) = (D x).det⁻¹ * density x) :
    (∫ y in f '' s, density' y ∂μ) = ∫ x in s, density x ∂μ := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hs hD hf density']
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hs, hcov] with x hx hcovx
  rw [abs_of_pos (hpos x hx), hcovx, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (hpos x hx).ne',
    one_mul]

/-- The same density law transports integrability between the two charts. -/
theorem integrableOn_image_iff_of_coordinate_density
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} (hs : MeasurableSet s) {f : E → E} {D : E → E →L[ℝ] E}
    (hD : ∀ x ∈ s, HasFDerivWithinAt f (D x) s x) (hf : InjOn f s)
    (hpos : ∀ x ∈ s, 0 < (D x).det) (density density' : E → ℝ)
    (hcov : ∀ᵐ x ∂μ.restrict s, density' (f x) = (D x).det⁻¹ * density x) :
    IntegrableOn density' (f '' s) μ ↔ IntegrableOn density s μ := by
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hs hD hf density']
  apply integrable_congr
  filter_upwards [ae_restrict_mem hs, hcov] with x hx hcovx
  rw [abs_of_pos (hpos x hx), hcovx, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (hpos x hx).ne',
    one_mul]

end PLaplaceGenus
