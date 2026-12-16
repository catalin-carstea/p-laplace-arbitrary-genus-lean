import SurfaceBoundaryCutoff
import SurfaceSmoothTraceValues

noncomputable section

open Filter Function Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart

/-- A prescribed smooth surface datum has a globally smooth Euclidean
representative along the flat face on the chart's whole inner window. -/
theorem exists_smooth_flatTrace_read
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) :
    ∃ F : ChartPlane → ℝ, ContDiff ℝ ∞ F ∧
      ∀ y ∈ c.innerBoundaryWindow, F (chartToNormalPlane.symm (WithLp.toLp 2 (0, y))) =
        f (c.chart.symm (surfaceBoundaryModelPoint y)) := by
  let β : ContDiffBump c.center.val :=
    { rIn := c.radius / 2
      rOut := 3 * c.radius / 4
      rIn_pos := half_pos c.radius_pos
      rIn_lt_rOut := by linarith [c.radius_pos] }
  let U := surfaceBoundaryModelPoint ⁻¹' c.chart.target
  let K := surfaceBoundaryLine ⁻¹' closedBall c.center.val c.radius
  let g (y : ℝ) := f (c.chart.symm (surfaceBoundaryModelPoint y))
  let η (y : ℝ) := β (surfaceBoundaryLine y) * g y
  have hU : IsOpen U := c.chart.open_target.preimage continuous_surfaceBoundaryModelPoint
  have hK : IsClosed K :=
    isClosed_closedBall.preimage contDiff_surfaceBoundaryLine.continuous
  have hKU : K ⊆ U := fun _ hy => c.closedBall_subset_target hy
  have hβK : tsupport β ⊆ closedBall c.center.val c.radius := by
    rw [β.tsupport_eq]
    apply closedBall_subset_closedBall
    change 3 * c.radius / 4 ≤ c.radius
    linarith [c.radius_pos]
  have hη : ContDiff ℝ ∞ η := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ U
    · exact (β.contDiff.comp contDiff_surfaceBoundaryLine).contDiffAt.mul
        (((contDiffOn_surfaceBoundaryChartScalar hc hf) y hy).contDiffAt (hU.mem_nhds hy))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hK.isOpen_compl.mem_nhds (fun hyK => hy (hKU hyK))] with t ht
      exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (fun hb => ht (hβK hb))) _
  let t : ChartPlane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  refine ⟨η ∘ t, hη.comp t.contDiff, ?_⟩
  intro y hy
  have hball : surfaceBoundaryLine y ∈ closedBall c.center.val (c.radius / 2) :=
    ball_subset_closedBall (c.mem_innerBoundaryWindow_iff.mp hy)
  rw [← chartToNormalPlane_boundary, chartToNormalPlane.symm_apply_apply]
  change η (surfaceBoundaryLine y 1) = g y
  rw [surfaceBoundaryLine_tangent]
  change β (surfaceBoundaryLine y) * g y = g y
  rw [β.one_of_mem_closedBall hball, one_mul]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_smooth_flatTrace_read
