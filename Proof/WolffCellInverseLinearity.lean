import Proof.WolffJointCorrector

open Function MeasureTheory
open scoped Interval ContDiff

namespace PLaplaceGenus.Wolff

/-- Subtracting the Gram projection commutes with subtraction of smooth
sources. Continuity is enough to justify the weighted integrals. -/
theorem normalized_sub {p : ℝ} (hp : 1 < p) (F G : ℝ → ℝ)
    (hF : Continuous F) (hG : Continuous G) :
    normalized hp (F-G) = normalized hp F - normalized hp G := by
  have hw := (profile_smooth hp).continuous
  have hv := (velocity_smooth hp).continuous
  have hA : projectionA hp (F-G) = projectionA hp F - projectionA hp G := by
    unfold projectionA
    rw [cellPair_sub_left hp hF hG hw, cellPair_sub_left hp hF hG hv]
    ring
  have hB : projectionB hp (F-G) = projectionB hp F - projectionB hp G := by
    unfold projectionB
    rw [cellPair_sub_left hp hF hG hw, cellPair_sub_left hp hF hG hv]
    ring
  funext s
  simp only [normalized, Pi.sub_apply, hA, hB]
  ring

theorem normalized_const_mul {p : ℝ} (hp : 1 < p) (c : ℝ) (F : ℝ → ℝ) :
    normalized hp (fun s => c*F s) = fun s => c*normalized hp F s := by
  have hA : projectionA hp (fun s => c*F s) = c*projectionA hp F := by
    unfold projectionA
    rw [cellPair_const_mul_left, cellPair_const_mul_left]
    ring
  have hB : projectionB hp (fun s => c*F s) = c*projectionB hp F := by
    unfold projectionB
    rw [cellPair_const_mul_left, cellPair_const_mul_left]
    ring
  funext s
  simp only [normalized, Pi.sub_apply, hA, hB]
  ring

theorem variationSolution_sub {p : ℝ} (hp : 1 < p) (F G : ℝ → ℝ)
    (hF : Continuous F) (hG : Continuous G) :
    variationSolution hp (F-G) = variationSolution hp F - variationSolution hp G := by
  let k₁ (t : ℝ) := cellWeight hp t * velocity hp t / (p-1)
  let k₂ (t : ℝ) := -(cellWeight hp t * profile hp t) / (p-1)
  have hk₁ : Continuous k₁ :=
    ((cellWeight_smooth hp).continuous.mul (velocity_smooth hp).continuous).div_const _
  have hk₂ : Continuous k₂ :=
    (((cellWeight_smooth hp).continuous.mul (profile_smooth hp).continuous).neg).div_const _
  funext s
  have hi (k : ℝ → ℝ) (hk : Continuous k) :
      (∫ t in (0 : ℝ)..s, k t * (F-G) t) =
        (∫ t in (0 : ℝ)..s, k t * F t) - (∫ t in (0 : ℝ)..s, k t * G t) := by
    have h₀ : IntervalIntegrable (fun t => k t * F t) volume 0 s := (hk.mul hF).intervalIntegrable ..
    have h₁ : IntervalIntegrable (fun t => k t * G t) volume 0 s := (hk.mul hG).intervalIntegrable ..
    rw [← intervalIntegral.integral_sub h₀ h₁]
    apply intervalIntegral.integral_congr
    intro t _
    change k t * (F t - G t) = (k t * F t) - (k t * G t)
    ring
  change (∫ t in (0 : ℝ)..s, k₁ t * (F-G) t) * profile hp s +
    (∫ t in (0 : ℝ)..s, k₂ t * (F-G) t) * velocity hp s = _
  rw [hi k₁ hk₁, hi k₂ hk₂]
  change _ =
    ((∫ t in (0 : ℝ)..s, k₁ t * F t) * profile hp s +
      (∫ t in (0 : ℝ)..s, k₂ t * F t) * velocity hp s) -
    ((∫ t in (0 : ℝ)..s, k₁ t * G t) * profile hp s +
      (∫ t in (0 : ℝ)..s, k₂ t * G t) * velocity hp s)
  ring

theorem variationSolution_const_mul {p : ℝ} (hp : 1 < p) (c : ℝ) (F : ℝ → ℝ) :
    variationSolution hp (fun t => c*F t) = fun t => c*variationSolution hp F t := by
  funext s
  have he (k : ℝ → ℝ) :
      (∫ t in (0 : ℝ)..s, k t * (c*F t)) = c*(∫ t in (0 : ℝ)..s, k t * F t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  unfold variationSolution
  rw [he, he]
  ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.normalized_sub
#print axioms PLaplaceGenus.Wolff.variationSolution_sub
