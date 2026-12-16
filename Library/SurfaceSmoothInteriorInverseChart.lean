import SurfaceIntrinsicMetric

open Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,SurfacePlane)

/-- The literal chart inverse is a smooth planar parametrization on the
open interior of its relative compact chart domain. -/
theorem contMDiffOn_coordinates_symm_domain
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas H M) :
    ContMDiffOn IE HS ∞ c.coordinates.symm c.domain := by
  have hSmooth := contMDiffOn_extend_symm (I := HS) (n := ∞) (IsManifold.subset_maximalAtlas hc)
  rw [← c.chart.extend_target' (I := HS)] at hSmooth
  have hTarget : (c.domain : Set SurfacePlane) ⊆ c.coordinates.target := by
    rw [← c.coordinates_image_source_interior hc]
    exact image_subset_iff.mpr (fun x hx => c.coordinates.map_source
      (by simpa only [coordinates,OpenPartialHomeomorph.extend_source] using c.source_subset hx.1))
  change ContMDiffOn IE HS ∞ c.coordinates.symm c.coordinates.target at hSmooth
  exact hSmooth.mono hTarget

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.contMDiffOn_coordinates_symm_domain
