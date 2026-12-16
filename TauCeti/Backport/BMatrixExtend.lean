-- Backport of `dotProduct_extend_zero` and `Matrix.mulVec_extend_zero`, which exist in
-- `Mathlib/Data/Matrix/Mul.lean` of Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727
-- (the Mathlib pinned by Tau Ceti 66dd4d8) but not in the project's Mathlib 2ddf59c8.
-- Statements are copied from the cited file; proofs are as upstream, adapted where necessary.
module

public import Mathlib.Data.Matrix.Mul

@[expose] public section

open Matrix

section DotProduct

variable {m n : Type*} {α : Type*} [Fintype m] [Fintype n] [NonUnitalNonAssocSemiring α]

/-- From `Mathlib/Data/Matrix/Mul.lean` (Mathlib a7bad5ae).
Extending the right argument with zeros is the same as slicing the left argument. -/
@[simp]
theorem dotProduct_extend_zero {s : n → m} (hs : Function.Injective s) (u : m → α) (x : n → α) :
    u ⬝ᵥ s.extend x 0 = (u ∘ s) ⬝ᵥ x :=
  (Fintype.sum_of_injective s hs _ _ (by simp +contextual) (by simp [hs.extend_apply])).symm

end DotProduct

namespace Matrix

variable {m n o : Type*} {α : Type*} [NonUnitalNonAssocSemiring α]

/-- From `Mathlib/Data/Matrix/Mul.lean` (Mathlib a7bad5ae). -/
@[simp]
theorem mulVec_extend_zero [Fintype n] [Fintype o] {c : o → n} (hc : Function.Injective c)
    (M : Matrix m n α) (w : o → α) : M *ᵥ c.extend w 0 = M.submatrix id c *ᵥ w :=
  funext fun _ ↦ dotProduct_extend_zero hc _ _

end Matrix
