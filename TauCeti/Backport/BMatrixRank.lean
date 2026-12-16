-- Backport of `Matrix.finrank_range_mulVecLin`, which exists in
-- `Mathlib/LinearAlgebra/Matrix/Rank.lean` of Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727
-- (the Mathlib pinned by Tau Ceti 66dd4d8) but not in the project's Mathlib 2ddf59c8, where
-- `Matrix.rank` is defined directly as this `finrank`, so the statement holds by `rfl`.
module

public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace Matrix

variable {m n R : Type*}

/-- From `Mathlib/LinearAlgebra/Matrix/Rank.lean` (Mathlib a7bad5ae). -/
theorem finrank_range_mulVecLin [Fintype n] [CommSemiring R] (A : Matrix m n R) :
    Module.finrank R A.mulVecLin.range = A.rank :=
  rfl

end Matrix
