-- Backport of `Real.one_add_div_pow_le_exp`, which exists in `Mathlib/Analysis/Complex/Exponential.lean`
-- of Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727 (the Mathlib pinned by Tau Ceti 66dd4d8) but not
-- in the project's Mathlib 2ddf59c8. Statement and proof are the a7bad5ae ones.
module

public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

namespace Real

/-- From `Mathlib/Analysis/Complex/Exponential.lean` (Mathlib a7bad5ae). -/
lemma one_add_div_pow_le_exp {m : ℕ} {x : ℝ} (hx : -m ≤ x) : (1 + x / m) ^ m ≤ exp x := by
  simpa [neg_div, sub_neg_eq_add]
    using Real.one_sub_div_pow_le_exp_neg (n := m) (t := -x) (neg_le.1 hx)

end Real
