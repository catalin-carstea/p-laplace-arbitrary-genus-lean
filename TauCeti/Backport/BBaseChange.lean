-- Backport of `LinearMap.range_baseChange` and `Submodule.baseChange_map`, which exist in
-- `Mathlib/LinearAlgebra/TensorProduct/RightExactness.lean` of Mathlib
-- a7bad5ae42e320dcf36ebf887120108d5239c727 (the Mathlib pinned by Tau Ceti 66dd4d8) but not in the
-- project's Mathlib 2ddf59c8. Statements and proofs are copied from the cited file.
module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public section

open TensorProduct LinearMap

variable {R : Type*} [CommSemiring R] {M N : Type*}
  [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

/-- From `Mathlib/LinearAlgebra/TensorProduct/RightExactness.lean` (Mathlib a7bad5ae). -/
lemma LinearMap.range_baseChange {A : Type*} [Semiring A] [Algebra R A] (f : M →ₗ[R] N) :
    (f.baseChange A).range = f.range.baseChange A := by
  simp_rw [Submodule.baseChange, ← f.subtype_comp_rangeRestrict, baseChange_comp]
  rw [range_comp_of_range_eq_top]
  simp [range_eq_top.mpr, baseChange_surjective, f.surjective_rangeRestrict]

/-- From `Mathlib/LinearAlgebra/TensorProduct/RightExactness.lean` (Mathlib a7bad5ae). -/
lemma Submodule.baseChange_map {A : Type*} [Semiring A] [Algebra R A] (f : M →ₗ[R] N)
    (p : Submodule R M) : (p.map f).baseChange A = (p.baseChange A).map (f.baseChange A) := by
  conv_lhs => rw [← p.range_subtype, ← range_comp, ← range_baseChange]
  simp [baseChange, baseChange_comp, range_comp]
