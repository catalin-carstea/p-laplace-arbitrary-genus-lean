import SurfaceBoundaryCurveIndex
noncomputable section
open scoped BigOperators Real
namespace PLaplaceGenus

/-- Cancel the common angular normalization to recover an integer index sum. -/
theorem winding_sum_cancel_two_pi
    {κ ι : Type*} [Fintype κ] [Fintype ι] (boundary : κ → ℤ)
    (sign index : ι → ℤ)
    (h : (2 * Real.pi) * ∑ i, (boundary i : ℝ) =
      ∑ j, (sign j : ℝ) * ((2 * Real.pi) * (index j : ℝ))) :
    ∑ i, boundary i = ∑ j, sign j * index j := by
  have h' : (2 * Real.pi) * ∑ i, (boundary i : ℝ) =
      (2 * Real.pi) * ∑ j, (sign j : ℝ) * (index j : ℝ) := by
    calc
      _ = ∑ j, (sign j : ℝ) * ((2 * Real.pi) * (index j : ℝ)) := h
      _ = (2 * Real.pi) * ∑ j, (sign j : ℝ) * (index j : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
  have hc : (∑ i, (boundary i : ℝ)) = ∑ j, (sign j : ℝ) * (index j : ℝ) :=
    mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h'
  apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))
  simpa only [Int.cast_sum, Int.cast_mul] using hc

#print axioms winding_sum_cancel_two_pi
end PLaplaceGenus
