import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Transport along the push-in: integrals in charts (B5 step 1.3)

Chart-level `L¹` transport by an injective differentiable map `τ` (a chart reading of the
push-in `ψ`, or of a chart transition) with Jacobian determinant bounded above and below on a
measurable set `s` of chart coordinates. For a holomorphic `τ` the determinant is `|τ'|²`.

* `lintegral_comp_le_of_le_abs_det` : `∫⁻_s f ∘ τ ≤ κ⁻¹ ∫⁻_{τ s} f` when `κ ≤ |det Dτ|` on `s`.
* `lintegral_image_le_of_abs_det_le` : `∫⁻_{τ s} f ≤ K ∫⁻_s f ∘ τ` when `|det Dτ| ≤ K` on `s`.

Apply with `f = ‖g‖ₑ` for `L¹` norms; `E = ℂ` (or `ChartPlane`) with Lebesgue measure.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **`L¹` transport, lower Jacobian bound.** -/
theorem lintegral_comp_le_of_le_abs_det {s : Set E} (hs : MeasurableSet s) {τ : E → E}
    {τ' : E → E →L[ℝ] E} (hτ' : ∀ z ∈ s, HasFDerivWithinAt τ (τ' z) s z) (hinj : InjOn τ s)
    {κ : ℝ} (hκ : 0 < κ) (hdet : ∀ z ∈ s, κ ≤ |(τ' z).det|) (f : E → ℝ≥0∞) :
    ∫⁻ z in s, f (τ z) ∂μ ≤ ENNReal.ofReal κ⁻¹ * ∫⁻ w in τ '' s, f w ∂μ := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs hτ' hinj f]
  have hle : ENNReal.ofReal κ * ∫⁻ z in s, f (τ z) ∂μ ≤
      ∫⁻ z in s, ENNReal.ofReal |(τ' z).det| * f (τ z) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' hs fun z hz => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hdet z hz)) _
  have hk : ENNReal.ofReal κ⁻¹ * ENNReal.ofReal κ = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hκ.le), inv_mul_cancel₀ hκ.ne', ENNReal.ofReal_one]
  calc ∫⁻ z in s, f (τ z) ∂μ = ENNReal.ofReal κ⁻¹ * (ENNReal.ofReal κ * ∫⁻ z in s, f (τ z) ∂μ) := by
        rw [← mul_assoc, hk, one_mul]
    _ ≤ _ := by gcongr

/-- **`L¹` transport, upper Jacobian bound.** -/
theorem lintegral_image_le_of_abs_det_le {s : Set E} (hs : MeasurableSet s) {τ : E → E}
    {τ' : E → E →L[ℝ] E} (hτ' : ∀ z ∈ s, HasFDerivWithinAt τ (τ' z) s z) (hinj : InjOn τ s)
    {K : ℝ} (hdet : ∀ z ∈ s, |(τ' z).det| ≤ K) (f : E → ℝ≥0∞) :
    ∫⁻ w in τ '' s, f w ∂μ ≤ ENNReal.ofReal K * ∫⁻ z in s, f (τ z) ∂μ := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs hτ' hinj f,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' hs fun z hz => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hdet z hz)) _

end PLaplaceGenus

#print axioms PLaplaceGenus.lintegral_comp_le_of_le_abs_det
#print axioms PLaplaceGenus.lintegral_image_le_of_abs_det_le
