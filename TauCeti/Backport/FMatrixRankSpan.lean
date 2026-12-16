-- Backport of declarations from Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727 (the Mathlib pinned
-- by Tau Ceti 66dd4d8) that are absent from the project's Mathlib 2ddf59c8:
--  * `Matrix.finrank_span_range_col`, `Matrix.finrank_span_range_row`
--    (`Mathlib/LinearAlgebra/Matrix/Rank.lean`); in the old Mathlib they are the symmetric
--    statements `rank_eq_finrank_span_cols` and `rank_eq_finrank_span_row`. The new `Finite n`
--    hypothesis of the row version is strengthened to `Fintype n` because old `Matrix.rank` needs it.
module

public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace Matrix

variable {m n R : Type*}

theorem finrank_span_range_col [Fintype n] [CommSemiring R] (A : Matrix m n R) :
    Module.finrank R (Submodule.span R (Set.range A.col)) = A.rank :=
  (rank_eq_finrank_span_cols A).symm

theorem finrank_span_range_row [Fintype n] [Field R] [Finite m] (A : Matrix m n R) :
    Module.finrank R (Submodule.span R (Set.range A.row)) = A.rank :=
  (rank_eq_finrank_span_row A).symm

end Matrix
