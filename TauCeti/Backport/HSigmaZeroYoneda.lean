/-
Backport from Mathlib a7bad5ae, `Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean`:
`SSet.σ_zero_eq_yonedaEquiv_const`.
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

@[expose] public section

open CategoryTheory Simplicial

namespace SSet

lemma σ_zero_eq_yonedaEquiv_const {X : SSet.{u}} (x : X _⦋0⦌) :
    X.σ 0 x = yonedaEquiv (const x) :=
  yonedaEquiv.symm.injective
    (by simp [← stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero])

end SSet
