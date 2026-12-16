-- Backport from Mathlib a7bad5ae `Mathlib/Topology/Instances/AddCircle/Defs.lean`:
-- `AddCircle.injOn_coe_Ico` (statement as upstream; proof adapted to Mathlib 2ddf59c8).
module

public import Mathlib.Topology.Instances.AddCircle.Defs

public section

open Set Function

namespace AddCircle

variable {𝕜 : Type*} [AddCommGroup 𝕜] [LinearOrder 𝕜] [IsOrderedAddMonoid 𝕜] (p : 𝕜)

/-- The quotient map `𝕜 → AddCircle p` is injective on `[a, a + p)`. -/
theorem injOn_coe_Ico (a : 𝕜) : InjOn ((↑) : 𝕜 → AddCircle p) (Ico a (a + p)) := by
  rintro x ⟨hx₀, hx⟩ y ⟨hy₀, hy⟩ hxy
  have hp : 0 < p := by grind only
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n • p = x - y := by rw [← coe_eq_zero_iff, coe_sub, hxy, sub_self]
  have : |x - y| < p := by grind
  rw [← hn, abs_zsmul, abs_of_pos hp] at this
  simp_all [sub_eq_zero, eq_comm]

end AddCircle
