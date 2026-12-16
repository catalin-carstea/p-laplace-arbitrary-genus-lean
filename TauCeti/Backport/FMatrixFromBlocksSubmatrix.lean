-- Backport of declarations from Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727 (the Mathlib pinned
-- by Tau Ceti 66dd4d8) that are absent from the project's Mathlib 2ddf59c8:
--  * `Matrix.fromBlocks_submatrix_sumMap` (`Mathlib/Data/Matrix/Block.lean`).
module

public import Mathlib.Data.Matrix.Block

public section

namespace Matrix

variable {l m n o p q α : Type*}

@[simp]
theorem fromBlocks_submatrix_sumMap {r s : Type*} (A : Matrix n l α) (B : Matrix n m α)
    (C : Matrix o l α) (D : Matrix o m α) (f₁ : p → n) (f₂ : q → o) (g₁ : r → l) (g₂ : s → m) :
    (fromBlocks A B C D).submatrix (Sum.map f₁ f₂) (Sum.map g₁ g₂) =
      fromBlocks
        (A.submatrix f₁ g₁) (B.submatrix f₁ g₂) (C.submatrix f₂ g₁) (D.submatrix f₂ g₂) := by
  ext (_ | _) (_ | _) <;> rfl

end Matrix
