import WolffLpRestriction
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace PLaplaceGenus.Wolff

variable {X : Type*} [MeasurableSpace X]

/-- Restricting a scalar L² section and the measure preserves any pairing
with a multiplier supported in the smaller domain. -/
theorem lpMeasureRestrictionL_pairing
    {μ : Measure X} {D₁ D : Set X} (hD : MeasurableSet D) (hsub : D₁ ⊆ D)
    (u : Lp ℝ 2 (μ.restrict D)) (φ : X → ℝ)
    (hφ : ∀ x ∉ D₁, φ x = 0) :
    (∫ x, (lpMeasureRestrictionL (Measure.restrict_mono_set μ hsub) u : X → ℝ) x *
      φ x ∂(μ.restrict D₁)) = ∫ x, (u : X → ℝ) x * φ x ∂(μ.restrict D) := by
  calc
    _ = ∫ x, (u : X → ℝ) x * φ x ∂(μ.restrict D₁) :=
      integral_congr_ae ((lpMeasureRestrictionL_apply_ae (Measure.restrict_mono_set μ hsub) u).mono
        fun x hx => congrArg (fun v : ℝ => v * φ x) hx)
    _ = _ := (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD hsub (fun x hx => by
      rw [hφ x hx.2, mul_zero])).symm

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.lpMeasureRestrictionL_pairing
