-- Backport of `Matrix.norm_apply_le_l2_opNorm`
-- (`Mathlib/Analysis/CStarAlgebra/Matrix.lean` of Mathlib a7bad5ae), absent from the project's
-- Mathlib 2ddf59c8.  The proof is adapted to the old `Matrix.l2_opNorm_mulVec`, which takes a
-- vector of `EuclideanSpace`.
module

public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- From `Mathlib/Analysis/CStarAlgebra/Matrix.lean` (Mathlib a7bad5ae). -/
lemma norm_apply_le_l2_opNorm (A : Matrix m n 𝕜) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ := by
  have h := A.l2_opNorm_mulVec (EuclideanSpace.single j (1 : 𝕜))
  have h1 : ‖(EuclideanSpace.single j (1 : 𝕜))‖ = 1 := by simp
  rw [h1, mul_one] at h
  refine le_trans ?_ h
  refine le_trans ?_ (PiLp.norm_apply_le ((EuclideanSpace.equiv m 𝕜).symm
    (A *ᵥ (EuclideanSpace.single j (1 : 𝕜)))) i)
  simp

end Matrix
