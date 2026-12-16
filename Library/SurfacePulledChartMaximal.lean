import SurfaceChartPullback
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Diffeomorph

open Set
open scoped Manifold ContDiff

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace 2) M] [ChartedSpace (EuclideanHalfSpace 2) N]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- Pulling back a smooth chart by a diffeomorphism gives a chart in the maximal atlas. -/
theorem pullbackChart_mem_maximalAtlas (c : RelativelyCompactSurfaceChart N)
    (e : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ N)
    (hc : c.chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ N) :
    (c.pullbackChart e.toHomeomorph).chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M := by
  apply (IsManifold.mem_maximalAtlas_iff_contMDiffOn (I := 𝓡∂ 2) (n := ∞)
    (c.pullbackChart e.toHomeomorph).chart).mpr
  constructor
  · change ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (c.chart ∘ e)
      (c.pullbackChart e.toHomeomorph).chart.source
    refine (contMDiffOn_of_mem_maximalAtlas hc).comp e.contMDiff.contMDiffOn ?_
    intro x hx
    rw [pullbackChart_chart_source] at hx
    exact hx
  · change ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (e.symm ∘ c.chart.symm)
      (c.pullbackChart e.toHomeomorph).chart.target
    rw [pullbackChart_chart_target]
    exact e.symm.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc)

end PLaplaceGenus.RelativelyCompactSurfaceChart
