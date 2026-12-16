import BoundaryWindingIdentification
import Proof.CircleWindingAlgebra

noncomputable section

open unitInterval
open scoped BigOperators

namespace PLaplaceGenus

/-- Compare the measured loop to the gradient in the moving normal and
tangent frame. The fixed-frame winding already accounts for all interior
indices, while the winding of the outward unit normal is the frame term. -/
theorem sum_measuredWinding_eq_sum_index_sub_normalWinding
    {κ Z : Type*} [Fintype κ] [Fintype Z]
    (j a b : κ → C(I, ℝ))
    (hj : ∀ i, j i 0 = j i 1) (ha : ∀ i, a i 0 = a i 1) (hb : ∀ i, b i 0 = b i 1)
    (hsgn : ∀ i t, b i t ≠ 0 ∨ 0 < j i t * a i t)
    {n₀ x₀ v₀ m₀ : κ → Circle}
    (n : ∀ i, Path (n₀ i) (n₀ i)) (x : ∀ i, Path (x₀ i) (x₀ i))
    (v : ∀ i, Path (v₀ i) (v₀ i)) (m : ∀ i, Path (m₀ i) (m₀ i))
    (hx : ∀ i t, x i t = n i t * v i t)
    (hv : ∀ i t, (v i t : ℂ) =
      Complex.mk (a i t) (b i t) / ‖Complex.mk (a i t) (b i t)‖)
    (hm : ∀ i t, (m i t : ℂ) =
      Complex.mk (j i t) (b i t) / ‖Complex.mk (j i t) (b i t)‖)
    (index : Z → ℤ)
    (hindex : (∑ i, circleWinding (x i)) = ∑ z, index z) :
    (∑ i, circleWinding (m i)) = (∑ z, index z) - ∑ i, circleWinding (n i) := by
  have hper (i : κ) : circleWinding (x i) = circleWinding (n i) + circleWinding (m i) := by
    rw [circleWinding_eq_of_values (x i) ((n i).mul (v i)) (hx i), circleWinding_mul]
    rw [boundary_sign_winding_eq_of_readings (j i) (a i) (b i)
      (hj i) (ha i) (hb i) (hsgn i) (m i) (v i) (hm i) (hv i)]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hper i
  rw [hindex, Finset.sum_add_distrib] at hsum
  omega

end PLaplaceGenus

#print axioms PLaplaceGenus.sum_measuredWinding_eq_sum_index_sub_normalWinding
