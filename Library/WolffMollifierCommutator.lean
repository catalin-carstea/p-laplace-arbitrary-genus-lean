import MollifierScaling
import TauCeti.Analysis.Convolution.Commutator

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal NNReal

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] in
theorem lintegral_enorm_mul_enorm_fderiv_apply {ρ : E → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hs : HasCompactSupport ρ) (v : E) :
    (∫⁻ t, ‖t‖ₑ * ‖fderiv ℝ ρ t v‖ₑ ∂μ) =
      ENNReal.ofReal (∫ t, ‖t‖ * ‖fderiv ℝ ρ t v‖ ∂μ) := by
  have hDv : Continuous (fun t => fderiv ℝ ρ t v) :=
    (hρ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hI : Integrable (fun t => ‖t‖ * ‖fderiv ℝ ρ t v‖) μ :=
    (continuous_norm.mul hDv.norm).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ v).norm.mul_left
  rw [ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall fun t => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  simp only [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]

/-- For every positive inverse scale, the derivative mollification
commutator has the same Lᵖ bound. In the Wolff regularity argument the
estimate applies to L² functions before they have a weak derivative. -/
theorem eLpNorm_scaledMollifier_directional_commutator_le [μ.IsNegInvariant]
    {r : ℝ} (hr : 0 < r)
    {ρ : E → ℝ} (hρ : ContDiff ℝ 1 ρ) (hs : HasCompactSupport ρ) (v : E)
    {a u : E → ℝ} {K : ℝ≥0} (ha : LipschitzWith K a) (hu : AEStronglyMeasurable u μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => ∫ t, (a (x - t) - a x) •
      fderiv ℝ (scaledMollifier r ρ) t v • u (x - t) ∂μ) p μ ≤
      K * (∫⁻ t, ‖t‖ₑ * ‖fderiv ℝ ρ t v‖ₑ ∂μ) * eLpNorm u p μ := by
  have hρr : ContDiff ℝ 1 (scaledMollifier r ρ) := by
    unfold scaledMollifier
    exact contDiff_const.mul (hρ.comp (contDiff_const.smul contDiff_id))
  have hκ : Continuous (fun t => fderiv ℝ (scaledMollifier r ρ) t v) :=
    (hρr.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := eLpNorm_integral_sub_smul_smul_le ha hκ.aestronglyMeasurable hu hp
  rw [lintegral_enorm_mul_enorm_fderiv_apply hρr (hasCompactSupport_scaledMollifier hr.ne' hs),
    integral_norm_mul_norm_directional_scaledMollifier μ hr (hρ.differentiable one_ne_zero),
    ← lintegral_enorm_mul_enorm_fderiv_apply hρ hs] at h
  exact h

#print axioms eLpNorm_scaledMollifier_directional_commutator_le

end PLaplaceGenus
