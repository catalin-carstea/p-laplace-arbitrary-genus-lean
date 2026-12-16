module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

namespace PLaplaceGenus

/-- Equality of the diagonals of symmetric bounded pairings on a dense linear
space determines the pairings on the entire trace space. -/
public theorem eq_of_quadratic_response_on_dense_submodule
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : Submodule ℝ X) (hD : Dense (D : Set X)) (A B : X →L[ℝ] X →L[ℝ] ℝ)
    (hA : ∀ x y, A x y = A y x) (hB : ∀ x y, B x y = B y x)
    (hdiag : ∀ x ∈ D, A x x = B x x) : A = B := by
  apply DFunLike.ext'
  apply A.continuous.ext_on hD B.continuous
  intro x hx
  apply DFunLike.ext'
  apply (A x).continuous.ext_on hD (B x).continuous
  intro y hy
  have hsum := hdiag (x + y) (D.add_mem hx hy)
  simp only [map_add, add_apply] at hsum
  rw [hA y x, hB y x] at hsum
  linarith [hdiag x hx, hdiag y hy]

end PLaplaceGenus

#print axioms PLaplaceGenus.eq_of_quadratic_response_on_dense_submodule
