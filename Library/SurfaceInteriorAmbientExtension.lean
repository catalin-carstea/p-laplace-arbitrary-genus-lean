import SurfaceMultiplier
import HalfBallTrace

open Set Metric Topology TopologicalSpace Filter TauCeti
open scoped Manifold ContDiff Distributions

namespace PLaplaceGenus
namespace RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- A smooth ambient function supported in the chart ball and strictly on the
interior side of the boundary extends to an interior test function on the surface. -/
theorem smooth_interior_ambientExtension (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {ψ : ChartPlane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hs : tsupport ψ ⊆ ball c.center.val c.radius)
    (hpos : ∀ q ∈ tsupport ψ, 0 < q 0) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (c.source.indicator (ψ ∘ c.coordinates)) ∧
      HasCompactSupport (c.source.indicator (ψ ∘ c.coordinates)) ∧
      tsupport (c.source.indicator (ψ ∘ c.coordinates)) ⊆ (𝓡∂ 2).interior M := by
  classical
  let f := c.source.indicator (ψ ∘ c.coordinates)
  obtain ⟨hf, hfsub⟩ := c.smooth_subordinate_ambientCutoff hc hψ hs
  refine ⟨hf, c.compact_closure_source.1.of_isClosed_subset (isClosed_tsupport _)
    (hfsub.trans subset_closure), ?_⟩
  intro x hx
  have hxsrc := hfsub hx
  have hq : c.coordinates x ∈ tsupport ψ := by
    by_contra hnq
    have hxe : x ∈ c.coordinates.source := by
      simpa only [OpenPartialHomeomorph.extend_source] using c.source_subset hxsrc
    have hcont : ContinuousAt (c.coordinates : M → ChartPlane) x :=
      (c.chart.continuousOn_extend (I := 𝓡∂ 2) x hxe).continuousAt
        (by simpa only [OpenPartialHomeomorph.extend_source] using
          c.chart.open_source.mem_nhds (c.source_subset hxsrc))
    have hnear : ∀ᶠ y in 𝓝 x, c.coordinates y ∈ (tsupport ψ)ᶜ :=
      hcont.eventually ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnq)
    have hzero : ∀ᶠ y in 𝓝 x, f y = 0 := by
      filter_upwards [hnear, c.isOpen_source.mem_nhds hxsrc] with y hy hys
      rw [show f y = ψ (c.coordinates y) from indicator_of_mem hys _]
      exact image_eq_zero_of_notMem_tsupport hy
    exact (notMem_tsupport_iff_eventuallyEq.2 hzero) hx
  apply ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).2
  intro hboundary
  exact (ne_of_gt (hpos _ hq))
    ((surfaceBoundaryPoint_iff_chart_zero hc (c.source_subset hxsrc)).1 hboundary)

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- Multiplying a test function in the normal half-space by a chart cutoff
gives a smooth ambient function supported on the interior side of that chart. -/
theorem chartCutoff_mul_normalTest (c : RelativelyCompactSurfaceChart M)
    {χ : ChartPlane → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ ball c.center.val c.radius)
    (φ : 𝓓(normalHalfSpace (E := ℝ) 0, ℝ)) :
    let ψ : ChartPlane → ℝ := fun q => χ q * φ (chartToNormalPlane q)
    ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ ball c.center.val c.radius ∧
      ∀ q ∈ tsupport ψ, 0 < q 0 := by
  dsimp only
  refine ⟨hχ.mul (φ.contDiff.comp chartToNormalPlane.toContinuousLinearEquiv.contDiff),
    tsupport_mul_subset_left.trans hχs, ?_⟩
  intro q hq
  have hs := tsupport_mul_subset_right hq
  have ht := tsupport_comp_subset_preimage (φ : NormalPlane → ℝ)
    chartToNormalPlane.continuous hs
  rw [← chartToNormalPlane_fst]
  exact
    (mem_normalHalfSpace 0 (chartToNormalPlane q)).1 (φ.tsupport_subset ht)

end RelativelyCompactSurfaceChart
end PLaplaceGenus
