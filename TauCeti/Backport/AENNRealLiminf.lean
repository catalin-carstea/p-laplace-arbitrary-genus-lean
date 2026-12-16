-- Backport from Mathlib a7bad5ae `Mathlib/Order/Filter/ENNReal.lean`:
-- `ENNReal.le_liminf_add` (statement and proof as upstream).
module

public import Mathlib.Order.Filter.ENNReal

public section

open Filter ENNReal

namespace ENNReal

variable {α : Type*} {f : Filter α}

theorem le_liminf_add (u v : α → ℝ≥0∞) :
    f.liminf u + f.liminf v ≤ f.liminf (u + v) := by
  rw [liminf_eq (u := u), liminf_eq (u := v), sSup_eq_iSup, sSup_eq_iSup]
  refine biSup_add_biSup_le' ⟨0, by simp⟩ ⟨0, by simp⟩ fun _ ha _ hb ↦ ?_
  exact le_liminf_of_le (h := ha.mp <| hb.mono fun _ hb' ha' ↦ add_le_add ha' hb')

end ENNReal
