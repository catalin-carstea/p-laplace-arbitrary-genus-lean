-- Backport of declarations from Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727
-- `Mathlib/Analysis/SpecialFunctions/Complex/CircleMap.lean`:
--   `circleMap_zero_norm_arg`, `norm_circleMap_sub_circleMap_sq`, `mul_abs_sin_le_norm_circleMap_zero_sub`
-- missing from the project's Mathlib 2ddf59c8. Statements are copied; proofs re-derived/copied.
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

@[expose] public section

open Complex Function Metric Real

open scoped ComplexConjugate

@[simp] lemma circleMap_zero_norm_arg (z : ℂ) : circleMap 0 ‖z‖ z.arg = z := by
  rw [circleMap_zero, norm_mul_exp_arg_mul_I]

/-- Law of cosines for the chord between two points `circleMap c r θ` and `circleMap c s φ`.
(From Mathlib a7bad5ae.) -/
lemma norm_circleMap_sub_circleMap_sq (c : ℂ) (r s θ φ : ℝ) :
    ‖circleMap c r θ - circleMap c s φ‖ ^ 2 =
      r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (θ - φ) := by
  suffices ‖circleMap 0 r θ - circleMap 0 s φ‖ ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (θ - φ) by
    simpa [circleMap] using this ..
  rw [← normSq_eq_norm_sq, normSq_sub, conj_circleMap_zero]
  simp [circleMap_zero_mul, circleMap_zero_re, normSq_eq_norm_sq, sub_eq_add_neg, mul_assoc]

/-- Points of the circle `circleMap 0 r` keep distance at least `r * |sin ((θ - arg a) / 2)|` from
any point `a`. (From Mathlib a7bad5ae.) -/
theorem mul_abs_sin_le_norm_circleMap_zero_sub (r θ : ℝ) (a : ℂ) :
    r * |Real.sin ((θ - a.arg) / 2)| ≤ ‖circleMap 0 r θ - a‖ := by
  obtain hr | hr := le_total r 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hr (abs_nonneg _)).trans (norm_nonneg _)
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  conv_rhs => rw [← circleMap_zero_norm_arg a, norm_circleMap_sub_circleMap_sq]
  rw [mul_pow, sq_abs, Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
  nlinarith [Real.cos_le_one (θ - a.arg), Real.neg_one_le_cos (θ - a.arg), norm_nonneg a,
    sq_nonneg (r - ‖a‖), mul_nonneg hr (norm_nonneg a)]
