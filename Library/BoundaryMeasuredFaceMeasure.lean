import Mathlib.MeasureTheory.Function.JacobianOneDim

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal

namespace PLaplaceGenus

/-- Transport a prescribed circle density from the local circle parameter
to the rectangle face. The absolute Jacobian is the positive speed. -/
theorem boundaryMeasured_map_faceDensity
    {X : Type*} [MeasurableSpace X] {T I : Set ℝ}
    (hT : MeasurableSet T)
    {y speed : ℝ → ℝ} (hyI : y '' T = I) (hInj : InjOn y T)
    (hD : ∀ t ∈ T, HasDerivWithinAt y (-speed t) T t)
    (hSpeed : ∀ t ∈ T, 0 < speed t)
    (read readCircle : ℝ → X) (hRead : Measurable read) (hCircle : Measurable readCircle)
    (hSame : ∀ t ∈ T, read (y t) = readCircle t)
    (r ω : ℝ → ℝ≥0)
    (hRatio : ∀ t ∈ T, ENNReal.ofReal (speed t) * (r (y t) : ℝ≥0∞) = ω t) :
    Measure.map read ((volume.restrict I).withDensity (fun z => (r z : ℝ≥0∞))) =
      Measure.map readCircle ((volume.restrict T).withDensity (fun t => (ω t : ℝ≥0∞))) := by
  ext B hB
  rw [Measure.map_apply hRead hB, Measure.map_apply hCircle hB,
    withDensity_apply _ (hRead hB), withDensity_apply _ (hCircle hB),
    Measure.restrict_restrict (hRead hB), Measure.restrict_restrict (hCircle hB)]
  let T₀ := readCircle ⁻¹' B ∩ T
  have hT₀ : MeasurableSet T₀ := (hCircle hB).inter hT
  have hIm : y '' T₀ = read ⁻¹' B ∩ I := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by simpa only [mem_preimage, hSame t ht.2] using ht.1,
        hyI ▸ mem_image_of_mem _ ht.2⟩
    · rintro ⟨hzB, hzI⟩
      rw [← hyI] at hzI
      obtain ⟨t, ht, rfl⟩ := hzI
      exact ⟨t, ⟨by simpa only [mem_preimage, ← hSame t ht] using hzB, ht⟩, rfl⟩
  rw [← hIm, lintegral_image_eq_lintegral_abs_deriv_mul hT₀
    (fun t ht => (hD t ht.2).mono inter_subset_right) (hInj.mono inter_subset_right)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hT₀] with t ht
  rw [abs_neg, abs_of_pos (hSpeed t ht.2), hRatio t ht.2]

end PLaplaceGenus

#print axioms PLaplaceGenus.boundaryMeasured_map_faceDensity
