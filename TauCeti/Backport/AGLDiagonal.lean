-- Backport from Mathlib a7bad5ae `Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Defs.lean`:
-- `Matrix.GeneralLinearGroup.diagonal`, `coe_diagonal_apply`, `coe_diagonal_apply_apply`,
-- `diagonal_injective`, `diagonal_inj` (statements and proofs as upstream).
module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [DecidableEq n] [Fintype n] {R : Type*}

/-- Coordinatewise units embed in the general linear group as diagonal matrices. -/
protected def diagonal [Semiring R] : (n → Rˣ) →* GL n R :=
  (Units.map (Matrix.diagonalRingHom n R).toMonoidHom).comp
    MulEquiv.piUnits.symm.toMonoidHom

@[simp]
lemma coe_diagonal_apply [Semiring R] (u : n → Rˣ) :
    (GeneralLinearGroup.diagonal u : Matrix n n R) = Matrix.diagonal fun i ↦ (u i : R) :=
  rfl

@[simp]
lemma coe_diagonal_apply_apply [Semiring R] (u : n → Rˣ) (i j : n) :
    ((GeneralLinearGroup.diagonal u : GL n R) : Matrix n n R) i j =
      if i = j then (u i : R) else 0 := by
  rw [coe_diagonal_apply, Matrix.diagonal_apply]

lemma diagonal_injective [Semiring R] :
    Function.Injective (GeneralLinearGroup.diagonal : (n → Rˣ) → GL n R) := by
  intro u v h
  ext i
  have := congr(($h : Matrix n n R) i i)
  simpa using this

@[simp]
lemma diagonal_inj [Semiring R] {u v : n → Rˣ} :
    GeneralLinearGroup.diagonal u = GeneralLinearGroup.diagonal v ↔ u = v :=
  diagonal_injective.eq_iff

end Matrix.GeneralLinearGroup
