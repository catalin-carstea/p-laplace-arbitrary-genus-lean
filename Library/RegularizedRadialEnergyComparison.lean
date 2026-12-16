import RegularizedRadialEnergy
import Mathlib.Analysis.MeanInequalitiesPow

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E]

/-- The positive regularization of the p-energy for 1<p≤2 differs from
the unregularized energy by a uniform constant tending to zero. -/
theorem regularizedRadialEnergy_bounds {s ε : ℝ}
    (hε : 0 ≤ ε) (hs₀ : -1 < s) (hs₁ : s ≤ 0) (x : E) :
    0 ≤ regularizedRadialEnergy s ε x ∧
      regularizedRadialEnergy s ε x ≤ ‖x‖ ^ (2 * (s + 1)) / (2 * (s + 1)) ∧
      ‖x‖ ^ (2 * (s + 1)) / (2 * (s + 1)) ≤
        regularizedRadialEnergy s ε x + ε ^ (s + 1) / (2 * (s + 1)) := by
  have h₀ : 0 < s + 1 := by linarith
  have h₂ : 0 < 2 * (s + 1) := by positivity
  have h₁ : s + 1 ≤ 1 := by linarith
  have hpow : ‖x‖ ^ (2 * (s + 1)) = (‖x‖ ^ 2) ^ (s + 1) := by
    rw [Real.rpow_mul (norm_nonneg x), Real.rpow_two]
  rw [hpow]
  unfold regularizedRadialEnergy
  refine ⟨div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hε
    (le_add_of_nonneg_right (sq_nonneg _)) h₀.le)) h₂.le, ?_, ?_⟩
  · apply div_le_div_of_nonneg_right _ h₂.le
    have h := Real.rpow_add_le_add_rpow hε (sq_nonneg ‖x‖) h₀.le h₁
    linarith only [h]
  · rw [← add_div, sub_add_cancel]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (sq_nonneg _)
      (le_add_of_nonneg_left hε) h₀.le) h₂.le

end PLaplaceGenus

#print axioms PLaplaceGenus.regularizedRadialEnergy_bounds
