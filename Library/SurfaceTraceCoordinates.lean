import SurfaceBoundarySpace

open Function MeasureTheory Set TauCeti
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

section

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Vanishing of the surface trace can be checked by the scalar
representatives on every inner boundary window. -/
theorem surfaceBoundaryTraceL_eq_zero_iff_windows
    (u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) :
    surfaceBoundaryTraceL c hc horient hp hpTop u = 0 ↔
      ∀ i, ∀ᵐ y ∂volume.restrict (c i).innerBoundaryWindow,
        ((c i).chartFractionalTraceL hp hpTop (u.1 i)).1.1 y = 0 := by
  constructor
  · intro h i
    have hcoord := coe_surfaceBoundaryTraceL_ae c hc horient hp hpTop u i
    rw [h, map_zero] at hcoord
    exact hcoord.symm.trans (Lp.coeFn_zero ℝ p _)
  · intro h
    apply boundaryTraceCoordinatesL_injective (p := p) c hc
    rw [map_zero]
    funext i
    apply Lp.ext
    filter_upwards [coe_surfaceBoundaryTraceL_ae c hc horient hp hpTop u i, h i,
      Lp.coeFn_zero ℝ p (volume.restrict (c i).innerBoundaryWindow)] with y hy h0 hz
    exact hy.trans (h0.trans hz.symm)

end

#print axioms surfaceBoundaryTraceL_eq_zero_iff_windows

end PLaplaceGenus.RelativelyCompactSurfaceChart
