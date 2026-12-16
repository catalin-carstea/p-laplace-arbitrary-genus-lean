-- Backport of `ENNReal.rpow_sum_le_sum_rpow` from `Mathlib/Analysis/MeanInequalitiesPow.lean` of
-- Mathlib a7bad5ae (Tau Ceti 66dd4d8); absent from Mathlib 2ddf59c8.
module

public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

open scoped ENNReal NNReal
open Finset

namespace ENNReal

variable {ι : Type*} (s : Finset ι)

/-- For `0 < p ≤ 1`, the function `x ↦ x ^ p` is subadditive.
See `ENNReal.rpow_add_le_add_rpow` for two summands. -/
theorem rpow_sum_le_sum_rpow (f : ι → ℝ≥0∞) {p : ℝ} (hp_pos : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p :=
  Finset.le_sum_of_subadditive (· ^ p) (by simp [hp_pos])
    (fun a b ↦ rpow_add_le_add_rpow a b hp_pos.le hp1) s f

end ENNReal
