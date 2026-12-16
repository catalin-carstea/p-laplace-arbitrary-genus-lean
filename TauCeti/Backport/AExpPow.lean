-- Backport from Mathlib a7bad5ae `Mathlib/Analysis/Complex/Exponential.lean`:
-- `Real.one_add_div_pow_le_exp` (statement and proof as upstream).
module

public import Mathlib.Analysis.Complex.Exponential

public section

namespace Real

lemma one_add_div_pow_le_exp {m : ℕ} {x : ℝ} (hx : -m ≤ x) : (1 + x / m) ^ m ≤ exp x := by
  simpa [neg_div, sub_neg_eq_add]
    using Real.one_sub_div_pow_le_exp_neg (n := m) (t := -x) (neg_le.1 hx)

end Real
