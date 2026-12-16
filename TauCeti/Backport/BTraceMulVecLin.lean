-- Backport of `Matrix.trace_mulVecLin_eq`, which exists in `Mathlib/LinearAlgebra/Trace.lean` of
-- Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727 (the Mathlib pinned by Tau Ceti 66dd4d8) but
-- not in the project's Mathlib 2ddf59c8 (there only `Matrix.trace_toLin'_eq` exists).
-- The statement is copied from the cited file; the proof is derived from `trace_toLin'_eq`.
module

public import Mathlib.LinearAlgebra.Trace

@[expose] public section

variable {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι]

/-- From `Mathlib/LinearAlgebra/Trace.lean` (Mathlib a7bad5ae). -/
@[simp] theorem Matrix.trace_mulVecLin_eq (A : Matrix ι ι R) :
    LinearMap.trace R _ A.mulVecLin = A.trace := by
  classical
  simpa [Matrix.toLin'_apply'] using A.trace_toLin'_eq
