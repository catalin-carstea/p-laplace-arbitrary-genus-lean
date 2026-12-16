-- Backport of `Matrix.toMatrix'_mulVecLin` from `Mathlib/LinearAlgebra/Matrix/ToLin.lean` of
-- Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727, missing from the project's Mathlib 2ddf59c8
-- (there only `LinearMap.toMatrix'_toLin'` exists). Statement copied; proof derived from it.
module

public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

variable {R : Type*} [CommSemiring R] {m n : Type*} [Fintype n] [DecidableEq n]

/-- From `Mathlib/LinearAlgebra/Matrix/ToLin.lean` (Mathlib a7bad5ae). -/
theorem Matrix.toMatrix'_mulVecLin (M : Matrix m n R) : M.mulVecLin.toMatrix' = M := by
  simpa [Matrix.toLin'_apply'] using LinearMap.toMatrix'_toLin' M
