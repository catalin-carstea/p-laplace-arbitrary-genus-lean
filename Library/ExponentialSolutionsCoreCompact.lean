import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Order.Filter.Finite

open Filter Topology Metric Set

namespace PLaplaceGenus
namespace ExponentialSolutionsCore

variable {𝕜 : Type*} [RCLike 𝕜] {E F G ι : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Pointwise convergence plus eventual equiboundedness gives uniform smallness on a compact set. -/
theorem eventually_uniform_small_of_pointwise {l : Filter ι} {R : ι → F →L[𝕜] G} {C : ℝ}
    (hC : ∀ᶠ k in l, ‖R k‖ ≤ C) (hR : ∀ y, Tendsto (fun k => R k y) l (𝓝 0))
    {K : Set F} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ y ∈ K, ‖R k y‖ ≤ ε := by
  have hC0 : 0 < max C 0 + 1 := by positivity
  set δ : ℝ := ε / 2 / (max C 0 + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨t, htK, htfin, htcov⟩ := hK.finite_cover_balls hδ0
  have hall : ∀ᶠ k in l, ∀ y ∈ t, ‖R k y‖ ≤ ε / 2 := by
    rw [htfin.eventually_all]
    intro y _
    have h := (hR y).norm
    rw [norm_zero] at h
    exact (h.eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε / 2))).mono fun _ => le_of_lt
  filter_upwards [hC, hall] with k hk1 hk2 z hz
  obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.1 (htcov hz)
  have hzy' : ‖z - y‖ ≤ δ := by
    rw [← dist_eq_norm]; exact (mem_ball.1 hzy).le
  have h1 : ‖R k (z - y)‖ ≤ ‖R k‖ * ‖z - y‖ := (R k).le_opNorm _
  have h2 : ‖R k‖ * ‖z - y‖ ≤ (max C 0 + 1) * δ :=
    mul_le_mul (by linarith [le_max_left C 0]) hzy' (norm_nonneg _) hC0.le
  have h3 : (max C 0 + 1) * δ = ε / 2 := by rw [hδ]; field_simp
  have : R k z = R k y + R k (z - y) := by rw [← map_add]; congr 1; abel
  calc ‖R k z‖ = ‖R k y + R k (z - y)‖ := by rw [← this]
    _ ≤ ‖R k y‖ + ‖R k (z - y)‖ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hk2 y hy) (h1.trans (h2.trans h3.le))
    _ = ε := by ring

/-- Uniform convergence on the compact closure of `A (closedBall 0 1)` gives norm convergence of
`R k ∘ A`. -/
theorem tendsto_opNorm_comp_of_uniform {l : Filter ι} {A : E →L[𝕜] F} {R : ι → F →L[𝕜] G}
    (hR : ∀ ε > 0, ∀ᶠ k in l, ∀ y ∈ closure (A '' closedBall (0 : E) 1), ‖R k y‖ ≤ ε) :
    Tendsto (fun k => ‖(R k).comp A‖) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hR (ε / 2) (by positivity)] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have : ‖(R k).comp A‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx => ?_
    exact hk _ (subset_closure ⟨x, by simp [hx], rfl⟩)
  linarith

/-- **Compact then strongly-null implies norm-null.** -/
theorem tendsto_opNorm_comp_of_pointwise {l : Filter ι} {A : E →L[𝕜] F} {R : ι → F →L[𝕜] G}
    {C : ℝ} (hA : IsCompact (closure (A '' closedBall (0 : E) 1)))
    (hC : ∀ᶠ k in l, ‖R k‖ ≤ C) (hR : ∀ y, Tendsto (fun k => R k y) l (𝓝 0)) :
    Tendsto (fun k => ‖(R k).comp A‖) l (𝓝 0) :=
  tendsto_opNorm_comp_of_uniform fun _ hε =>
    eventually_uniform_small_of_pointwise hC hR hA hε

end ExponentialSolutionsCore
end PLaplaceGenus

#print axioms PLaplaceGenus.ExponentialSolutionsCore.tendsto_opNorm_comp_of_pointwise
#print axioms PLaplaceGenus.ExponentialSolutionsCore.tendsto_opNorm_comp_of_uniform
