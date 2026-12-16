import CauchyTransformModulusRadial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set Metric

namespace PLaplaceGenus

theorem piece_small_eq (b : ℝ) (hb : 0 ≤ b) :
    ∫ r in Ioi (0 : ℝ), r * (Iio b).indicator (fun r : ℝ => r⁻¹) r = b ∧
    IntegrableOn (fun r : ℝ => r * (Iio b).indicator (fun r : ℝ => r⁻¹) r) (Ioi 0) := by
  have key : ∀ r ∈ Ioi (0:ℝ), r * (Iio b).indicator (fun r : ℝ => r⁻¹) r =
      (Ioo 0 b).indicator (fun _ => (1:ℝ)) r := by
    intro r hr
    have hr' : 0 < r := hr
    by_cases h : r < b
    · simp [indicator, h, hr', hr'.ne']
    · simp [indicator, h]
  have hI : IntegrableOn (fun r : ℝ => (Ioo 0 b).indicator (fun _ => (1:ℝ)) r) (Ioi 0) := by
    refine Integrable.integrableOn ((integrable_indicator_iff measurableSet_Ioo).2 ?_)
    simp
  refine ⟨?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi key, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo]
    have : Ioo 0 b ∩ Ioi 0 = Ioo 0 b := inter_eq_left.2 (fun x hx => hx.1)
    rw [this]
    simp [Measure.real, hb]
  · exact (integrableOn_congr_fun key measurableSet_Ioi).2 hI

theorem piece_large_eq (a ρ s : ℝ) (ha : 0 < a) (haρ : a ≤ ρ) :
    ∫ r in Ioi (0 : ℝ), r * (Icc a ρ).indicator (fun r : ℝ => s * (r ^ 2)⁻¹) r
      = s * Real.log (ρ / a) ∧
    IntegrableOn (fun r : ℝ => r * (Icc a ρ).indicator (fun r : ℝ => s * (r ^ 2)⁻¹) r) (Ioi 0) := by
  have key : ∀ r ∈ Ioi (0:ℝ), r * (Icc a ρ).indicator (fun r : ℝ => s * (r ^ 2)⁻¹) r =
      (Icc a ρ).indicator (fun r : ℝ => s * r⁻¹) r := by
    intro r hr
    have hr' : 0 < r := hr
    by_cases h : r ∈ Icc a ρ
    · simp only [indicator_of_mem h]; field_simp
    · simp [indicator_of_notMem h]
  have hint : IntegrableOn (fun r : ℝ => s * r⁻¹) (Icc a ρ) := by
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_const.mul (continuousOn_inv₀.mono (fun x hx => (ha.trans_le hx.1).ne'))
  refine ⟨?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi key, integral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc]
    have : Icc a ρ ∩ Ioi 0 = Icc a ρ := inter_eq_left.2 (fun x hx => ha.trans_le hx.1)
    rw [this, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le haρ,
      intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans_le haρ)]
  · refine (integrableOn_congr_fun key measurableSet_Ioi).2 ?_
    exact Integrable.integrableOn ((integrable_indicator_iff measurableSet_Icc).2 hint)

end PLaplaceGenus
