-- Backport of `Matrix.det_mulVecLin` from Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727
-- `Mathlib/LinearAlgebra/Determinant.lean` (the Mathlib pinned by Tau Ceti 66dd4d8), absent from
-- the project's Mathlib 2ddf59c8, where the same fact is `LinearMap.det_toLin'`.
module

public import Mathlib.LinearAlgebra.Determinant

public section

open Matrix

theorem Matrix.det_mulVecLin {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (f : Matrix ι ι R) : f.mulVecLin.det = Matrix.det f := by
  simp only [← f.toLin'_apply', LinearMap.det_toLin']
