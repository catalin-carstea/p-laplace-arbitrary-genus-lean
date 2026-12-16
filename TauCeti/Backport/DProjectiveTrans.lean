-- Backport of `Module.Projective.trans` from Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727
-- `Mathlib/Algebra/Module/Projective.lean` (the Mathlib pinned by Tau Ceti 66dd4d8); absent from
-- the project's Mathlib 2ddf59c8. Proof edit: supplies `Projective R (M →₀ S)` through
-- `finsuppLequivDFinsupp`, since old Mathlib has no `Projective.directSum` instance.
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public section

namespace Module

open LinearMap (restrictScalars)

/-- Projectivity is transitive along a scalar tower. -/
theorem Projective.trans (R S M : Type*) [Semiring R] [Semiring S]
    [Module R S] [IsScalarTower R S S]
    [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Projective R S] [Projective S M] : Projective R M := by
  classical
  obtain ⟨i, hi⟩ := (projective_def' (R := S) (P := M)).mp inferInstance
  have : Projective R (M →₀ S) :=
    .of_equiv' (finsuppLequivDFinsupp (M := S) (ι := M) R).symm
  exact .of_split (i.restrictScalars R)
    ((Finsupp.linearCombination S _root_.id).restrictScalars R)
    (congrArg (restrictScalars R) hi)

end Module
