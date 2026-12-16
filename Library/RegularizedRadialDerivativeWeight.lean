import RegularizedRadialFluxDerivative
import Mathlib.Analysis.Calculus.MeanValue

open Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The operator norm of the regularized radial derivative divided by its
positive scalar weight stays bounded uniformly as the regularization vanishes. -/
theorem regularizedRadialFlux_fderiv_norm_le_weight
    {s ε : ℝ} (hε : 0 < ε) (x : E) :
    ‖fderiv ℝ (regularizedRadialFlux s ε) x‖ ≤ (1 + 2 * |s|) * (ε + ‖x‖ ^ 2) ^ s := by
  let r := ε + ‖x‖ ^ 2
  have hr₀ : 0 < r := by dsimp [r]; positivity
  have hR : r ^ (s - 1) * r = r ^ s := by
    calc
      _ = r ^ (s - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ ((s - 1) + 1) := (Real.rpow_add hr₀ _ _).symm
      _ = _ := by rw [sub_add_cancel]
  have hP : 0 ≤ (1 + 2 * |s|) * (ε + ‖x‖ ^ 2) ^ s := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hP
  intro v
  rw [(hasFDerivAt_regularizedRadialFlux hε x (s := s)).fderiv]
  change ‖r ^ s • v + ((2 * s * r ^ (s - 1)) * inner ℝ x v) • x‖ ≤ _
  calc
    _ ≤ ‖r ^ s • v‖ + ‖((2 * s * r ^ (s - 1)) * inner ℝ x v) • x‖ := norm_add_le _ _
    _ ≤ r ^ s * ‖v‖ + (2 * |s| * r ^ (s - 1)) * (‖x‖ * ‖v‖) * ‖x‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr₀.le _),
        abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      gcongr
      exact abs_real_inner_le_norm x v
    _ = r ^ s * ‖v‖ + (2 * |s| * r ^ (s - 1)) * ‖x‖ ^ 2 * ‖v‖ := by ring
    _ ≤ r ^ s * ‖v‖ + (2 * |s| * r ^ (s - 1)) * r * ‖v‖ := by
      gcongr
      dsimp [r]
      linarith
    _ = (1 + 2 * |s|) * r ^ s * ‖v‖ := by
      rw [show 2 * |s| * r ^ (s - 1) * r = 2 * |s| * (r ^ (s - 1) * r) by ring, hR]
      ring

end PLaplaceGenus

#print axioms PLaplaceGenus.regularizedRadialFlux_fderiv_norm_le_weight
