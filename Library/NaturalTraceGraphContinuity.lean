import NaturalTraceBiLipschitzShear

open Filter
open scoped Topology

noncomputable section

namespace PLaplaceGenus

/-- The shear graph is jointly continuous in its parameter and its natural
normal coordinate. The parameter bound is applied only at the fixed limit
coordinate, so no boundedness of the natural field is assumed. -/
theorem continuous_naturalTraceGraph {s : ℝ} (hs : 0 ≤ s) :
    Continuous fun x : ℝ × ℝ => naturalTraceGraph hs x.1 x.2 := by
  apply continuous_iff_continuousAt.2
  intro x
  let B := |x.1| + 1
  let C := (1 + s / 2) * ((1 + s) * (2 * |x.2| ^ (1 / (s + 1)) + 2 * B) ^ s)
  have hB : |x.1| ≤ B := by dsimp [B]; linarith
  have hnear : ∀ᶠ y : ℝ × ℝ in 𝓝 x, |y.1| ≤ B := by
    have h : ∀ᶠ y : ℝ × ℝ in 𝓝 x, |y.1| < B :=
      continuous_fst.abs.continuousAt.eventually (Iio_mem_nhds (by dsimp [B]; linarith))
    exact h.mono fun _ hy => hy.le
  let g := fun y : ℝ × ℝ => (s / 2) * |y.2 - x.2| + C * |y.1 - x.1|
  have hg : Tendsto g (𝓝 x) (𝓝 0) := by
    have hc : Continuous g := by dsimp only [g]; fun_prop
    have hcx : ContinuousAt g x := hc.continuousAt
    simpa only [g, sub_self, abs_zero, mul_zero, add_zero] using hcx.tendsto
  apply (tendsto_iff_dist_tendsto_zero).2
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hg
  filter_upwards [hnear] with y hy
  have hL := (lipschitz_naturalTraceGraph hs y.1).dist_le_mul y.2 x.2
  change dist (naturalTraceGraph hs y.1 y.2) (naturalTraceGraph hs y.1 x.2) ≤
    (s / 2) * dist y.2 x.2 at hL
  calc
    _ ≤ dist (naturalTraceGraph hs y.1 y.2) (naturalTraceGraph hs y.1 x.2) +
        dist (naturalTraceGraph hs y.1 x.2) (naturalTraceGraph hs x.1 x.2) := dist_triangle _ _ _
    _ ≤ g y := by
      dsimp only [g, C]
      rw [Real.dist_eq] at hL
      rw [Real.dist_eq, Real.dist_eq]
      refine add_le_add hL ?_
      convert naturalTraceGraph_parameter_bound_on hs hy hB x.2 using 1
      ring

end PLaplaceGenus

#print axioms PLaplaceGenus.continuous_naturalTraceGraph
