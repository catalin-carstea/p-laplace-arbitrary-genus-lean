-- Backport from Mathlib a7bad5ae (absent from the project's Mathlib 2ddf59c8):
-- * `Matrix.isHermitian_iff_submatrix_finset` (`Mathlib/LinearAlgebra/Matrix/Hermitian.lean`);
-- * `Matrix.posSemidef_iff_submatrix_finset` (`Mathlib/LinearAlgebra/Matrix/PosDef.lean`).
module

public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace Matrix

variable {n R α : Type*}

/-- From `Mathlib/LinearAlgebra/Matrix/Hermitian.lean` (Mathlib a7bad5ae). -/
theorem isHermitian_iff_submatrix_finset [Star α] {M : Matrix n n α} :
    M.IsHermitian ↔ ∀ s : Finset n, (M.submatrix (↑) (↑) : Matrix s s α).IsHermitian := by
  classical
  refine ⟨fun hM s ↦ hM.submatrix _, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  exact (h {i, j}).apply ⟨i, by simp⟩ ⟨j, by simp⟩

variable [Ring R] [PartialOrder R] [StarRing R]

/-- From `Mathlib/LinearAlgebra/Matrix/PosDef.lean` (Mathlib a7bad5ae). A matrix `M : Matrix n n R`
is positive semidefinite iff every finite principal submatrix is positive semidefinite. -/
theorem posSemidef_iff_submatrix_finset {M : Matrix n n R} :
    M.PosSemidef ↔ ∀ s : Finset n, (M.submatrix (↑) (↑) : Matrix s s R).PosSemidef := by
  refine ⟨fun hM s ↦ hM.submatrix _, fun h ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · exact isHermitian_iff_submatrix_finset.mpr fun _ ↦ (h _).isHermitian
  · classical
    simpa [Finsupp.sum, ← Finset.sum_attach x.support] using (h x.support).2 (x.subtypeDomain _)

end Matrix
