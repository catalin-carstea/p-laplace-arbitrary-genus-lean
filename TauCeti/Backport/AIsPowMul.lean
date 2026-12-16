-- Backport from Mathlib a7bad5ae `Mathlib/Basic/Real/Basic.lean`: the generalised `IsPowMul`
-- (functions `R → S` between arbitrary power structures). In Mathlib 2ddf59c8 `IsPowMul` only
-- covers `f : R → ℝ`, so the general predicate is named `IsPowMul'` here; for `S = ℝ` it is
-- definitionally the old `IsPowMul`.
module

public import Mathlib.Basic.Real.Basic

@[expose] public section

/-- Generalised power-multiplicativity (Mathlib a7bad5ae `IsPowMul`). -/
def IsPowMul' {R S : Type*} [Pow R ℕ] [Pow S ℕ] (f : R → S) :=
  ∀ (a : R) {n : ℕ}, 1 ≤ n → f (a ^ n) = f a ^ n
