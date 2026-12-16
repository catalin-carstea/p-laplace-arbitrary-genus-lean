/-
Backport from Mathlib a7bad5ae, `Mathlib/Algebra/MonoidAlgebra/Grading.lean`:
`AddMonoidAlgebra.grade.decompose_apply`.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Grading

@[expose] public section

namespace AddMonoidAlgebra

open DirectSum

variable {ι : Type*} {R : Type*} [DecidableEq ι] [AddMonoid ι] [CommSemiring R]

/-- The component of degree `i` in the decomposition of `x` is its `i`-term. -/
@[simp] lemma grade.decompose_apply (x : R[ι]) (i : ι) :
    decompose (grade R) x i = single i (x.coeff i) := by
  induction x using induction_linear with
  | zero => simp
  | add _ _ h1 h2 => simp [h1, h2]
  | single _ _ => aesop (add simp [grade.decompose_single, coe_of_apply])

end AddMonoidAlgebra
