import SurfaceChartPullback

open Set
open scoped Manifold ContDiff

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

private theorem isBoundaryPoint_of_chart_eq_modelPoint (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) {x : M} (hx : x ∈ c.chart.source)
    {y : ℝ} (hxy : c.chart x = surfaceBoundaryModelPoint y) :
    (𝓡∂ 2).IsBoundaryPoint x := by
  apply (surfaceBoundaryPoint_iff_chart_zero hc hx).2
  rw [hxy]
  exact surfaceBoundaryLine_normal y

/-- A boundary-fixing homeomorphism leaves the first chart's whole inner boundary window
in the overlap with its pullback. -/
theorem innerBoundaryOverlap_pullbackChart_eq (c : RelativelyCompactSurfaceChart M)
    (e : M ≃ₜ M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hfix : ∀ x, (𝓡∂ 2).IsBoundaryPoint x → e x = x) :
    c.innerBoundaryOverlap (c.pullbackChart e) = c.innerBoundaryWindow := by
  refine Subset.antisymm (c.innerBoundaryOverlap_subset_window _) ?_
  rintro y ⟨x, hx, hxy⟩
  have hsrc := (c.mem_innerSource_iff.1 hx).1
  have hfixed := hfix x (c.isBoundaryPoint_of_chart_eq_modelPoint hc hsrc hxy)
  refine ⟨x, ⟨hx, ?_⟩, hxy⟩
  simpa only [pullbackChart_innerSource, mem_preimage, hfixed] using hx

/-- The boundary transition from a chart to its pullback is the identity throughout
the inner boundary window when the homeomorphism fixes the boundary pointwise. -/
theorem surfaceBoundaryTransition_pullbackChart_eqOn_id (c : RelativelyCompactSurfaceChart M)
    (e : M ≃ₜ M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hfix : ∀ x, (𝓡∂ 2).IsBoundaryPoint x → e x = x) :
    EqOn (surfaceBoundaryTransition c.chart (c.pullbackChart e).chart) id
      c.innerBoundaryWindow := by
  rintro y ⟨x, hx, hxy⟩
  have hsrc := (c.mem_innerSource_iff.1 hx).1
  have hfixed := hfix x (c.isBoundaryPoint_of_chart_eq_modelPoint hc hsrc hxy)
  unfold surfaceBoundaryTransition
  rw [← hxy, c.chart.left_inv hsrc, pullbackChart_chart_apply, hfixed, hxy]
  exact surfaceBoundaryLine_tangent y

end PLaplaceGenus.RelativelyCompactSurfaceChart
