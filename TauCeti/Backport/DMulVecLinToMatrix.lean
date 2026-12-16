-- Backport of `LinearMap.mulVecLin_toMatrix'` from Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727
-- `Mathlib/LinearAlgebra/Matrix/ToLin.lean` (the Mathlib pinned by Tau Ceti 66dd4d8); absent from
-- the project's Mathlib 2ddf59c8, where the same fact is `Matrix.toLin'_toMatrix'`.
module

public import Mathlib.LinearAlgebra.Matrix.ToLin

public section

@[simp]
theorem LinearMap.mulVecLin_toMatrix' {R m n : Type*} [CommSemiring R] [Fintype n] [Fintype m]
    [DecidableEq n] (f : (n → R) →ₗ[R] m → R) :
    (LinearMap.toMatrix' f).mulVecLin = f := by
  simpa only [← Matrix.toLin'_apply'] using Matrix.toLin'_toMatrix' f
