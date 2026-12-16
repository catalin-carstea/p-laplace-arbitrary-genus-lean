-- Backport from Mathlib a7bad5ae `Mathlib/LinearAlgebra/Matrix/ToLin.lean`:
-- `Matrix.mulVecLin_injective` and `Matrix.finrank_range_mulVecLin`
-- (the latter is from `Mathlib/LinearAlgebra/Matrix/Rank.lean`; here it is `rfl`).
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank

public section

namespace Matrix

theorem mulVecLin_injective {m n R : Type*} [Fintype n] [CommSemiring R] :
    Function.Injective (Matrix.mulVecLin : Matrix m n R → _) := fun _ _ h ↦
  mulVec_injective (funext fun v ↦ by simpa using congr($h v))

theorem finrank_range_mulVecLin {m n R : Type*} [Fintype n] [CommSemiring R]
    (A : Matrix m n R) : Module.finrank R (LinearMap.range A.mulVecLin) = A.rank := rfl

end Matrix
