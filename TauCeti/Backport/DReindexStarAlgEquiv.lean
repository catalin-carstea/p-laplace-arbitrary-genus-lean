-- Backport of `Matrix.reindexStarAlgEquiv` and its basic simp lemmas from Mathlib
-- a7bad5ae42e320dcf36ebf887120108d5239c727 `Mathlib/LinearAlgebra/Matrix/Reindex.lean`
-- (the Mathlib pinned by Tau Ceti 66dd4d8); absent from the project's Mathlib 2ddf59c8.
-- Declarations: `reindexStarAlgEquiv`, `coe_reindexStarAlgEquiv`, `toEquiv_reindexStarAlgEquiv`,
-- `toAddEquiv_reindexStarAlgEquiv`, `toRingEquiv_reindexStarAlgEquiv`, `symm_reindexStarAlgEquiv`,
-- `reindexStarAlgEquiv_refl`, `reindexStarAlgEquiv_trans_reindexStarAlgEquiv`,
-- `toAlgEquiv_reindexStarAlgEquiv`.
module

public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Algebra.Star.StarAlgHom

@[expose] public section

namespace Matrix

variable {m n o : Type*} (R A : Type*)

section StarAlgebra

variable [Semiring R] [Fintype n] [Fintype m] [Fintype o] [NonUnitalNonAssocSemiring A]
  [Module R A] [Star A]

/-- For square matrices with coefficients in a (non-unital, non-associative) semiring `A` with a
star operation and an `R`-module structure, the natural map that reindexes a matrix's rows and
columns with equivalent types, `Matrix.reindex`, is an equivalence of ⋆-algebras. -/
def reindexStarAlgEquiv (e : m ≃ n) : Matrix m m A ≃⋆ₐ[R] Matrix n n A where
  __ := reindexRingEquiv A e
  __ := reindexLinearEquiv R A e e
  map_star' _ := rfl

@[simp]
theorem coe_reindexStarAlgEquiv (e : m ≃ n) : ⇑(reindexStarAlgEquiv R A e) = reindex e e :=
  rfl

@[simp]
theorem toEquiv_reindexStarAlgEquiv (e : m ≃ n) :
    (reindexStarAlgEquiv R A e : Matrix m m A ≃ Matrix n n A) = reindex e e :=
  rfl

@[simp]
theorem toAddEquiv_reindexStarAlgEquiv (e : m ≃ n) :
    (reindexStarAlgEquiv R A e : Matrix m m A ≃+ Matrix n n A) = reindexAddEquiv A e e :=
  rfl

@[simp]
theorem toRingEquiv_reindexStarAlgEquiv (e : m ≃ n) :
    (reindexStarAlgEquiv R A e).toRingEquiv = reindexRingEquiv A e :=
  rfl

@[simp]
theorem symm_reindexStarAlgEquiv (e : m ≃ n) :
    (reindexStarAlgEquiv R A e).symm = reindexStarAlgEquiv R A e.symm :=
  rfl

@[simp]
theorem reindexStarAlgEquiv_refl :
    reindexStarAlgEquiv R A (Equiv.refl m) = StarAlgEquiv.refl .. :=
  rfl

@[simp]
theorem reindexStarAlgEquiv_trans_reindexStarAlgEquiv (e : m ≃ n) (e' : n ≃ o) :
    .trans (reindexStarAlgEquiv R A e) (reindexStarAlgEquiv R A e') =
      reindexStarAlgEquiv R A (.trans e e') :=
  rfl

end StarAlgebra

end Matrix
