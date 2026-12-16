-- Backport from Mathlib a7bad5ae `Mathlib/Basic/Sign/Basic.lean`:
-- `SignType.mul_self_eq_one_iff` (proved by case analysis for Mathlib 2ddf59c8).
module

public import Mathlib.Basic.Sign.Basic

public section

@[simp]
protected lemma SignType.mul_self_eq_one_iff {s : SignType} : s * s = 1 ↔ s ≠ 0 := by
  cases s <;> decide
