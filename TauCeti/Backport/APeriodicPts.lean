-- Backport from Mathlib a7bad5ae `Mathlib/Dynamics/PeriodicPts/Lemmas.lean`:
-- `Function.not_monotone_of_mem_periodicPts`, `Function.exists_apply_lt_of_mem_periodicPts`,
-- `Function.exists_lt_apply_of_mem_periodicPts` (proofs adapted to Mathlib 2ddf59c8).
module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Order.Monotone.Basic

public section

open Set

namespace Function
variable {α : Type*} {f : α → α} {x : α}

theorem not_monotone_of_mem_periodicPts [PartialOrder α]
    (hx : x ∈ periodicPts f) (hnfix : ¬IsFixedPt f x) :
    ¬Monotone (f^[·] x) := by
  intro h
  obtain ⟨n, hn, (hp : f^[n] x = x)⟩ := hx
  refine hnfix <| le_antisymm ?_ (h (Nat.zero_le 1))
  simpa [hp] using h hn

theorem exists_apply_lt_of_mem_periodicPts [LinearOrder α]
    (hx : x ∈ periodicPts f) (hnfix : ¬IsFixedPt f x) :
    ∃ b ∈ periodicOrbit f x, f b < b := by
  have h := not_monotone_of_mem_periodicPts hx hnfix
  by_contra hc
  push Not at hc
  refine h (monotone_nat_of_le_succ fun n => ?_)
  rw [iterate_succ']
  exact hc _ (iterate_mem_periodicOrbit hx n)

theorem exists_lt_apply_of_mem_periodicPts [LinearOrder α]
    (hx : x ∈ periodicPts f) (hnfix : ¬IsFixedPt f x) :
    ∃ b ∈ periodicOrbit f x, b < f b :=
  exists_apply_lt_of_mem_periodicPts (α := αᵒᵈ) hx hnfix

end Function
