import SurfaceJacobianWithinChainSource

/-!
# Positivity of one-sided transition Jacobians

At every point of a chart overlap, boundary points included, the one-sided Jacobian of the
transition map (derivative within the model range) has positive determinant under the
orientation hypothesis.
-/

open Set Filter Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Topology

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- The one-sided transition Jacobian is positive on the full chart overlap. -/
theorem transitionJacobianWithin_det_pos
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (i j : ι) {x : M} (hx : x ∈ (c i).chart.source ∩ (c j).chart.source) :
    0 < (euclideanJacobian (fderivWithin ℝ ((c i).coordinateChange (c j))
      (range (𝓡∂ 2)) ((c i).coordinates x))).det := by
  have hq : (c i).coordinates x ∈ ((c i).coordinateChange (c j)).source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact ⟨x, hx, rfl⟩
  have hn : ((c i).coordinateChange (c j)).source ∈ 𝓝[range (𝓡∂ 2)] ((c i).coordinates x) :=
    ModelWithCorners.extendCoordChange_source_mem_nhdsWithin hq
  have hsub : ((c i).coordinateChange (c j)).source ⊆ range (𝓡∂ 2) := by
    rw [ModelWithCorners.extendCoordChange_source]
    exact image_subset_range _ _
  have heq : fderivWithin ℝ ((c i).coordinateChange (c j)) (range (𝓡∂ 2))
      ((c i).coordinates x) = fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source ((c i).coordinates x) := by
    refine fderivWithin_congr_set ?_
    filter_upwards [mem_nhdsWithin_iff_eventually.mp hn] with y hy
    exact ⟨hy, fun h => hsub h⟩
  rw [heq, euclideanJacobian, LinearMap.det_toMatrix]
  exact horient i j _ hq

end PLaplaceGenus

#print axioms PLaplaceGenus.transitionJacobianWithin_det_pos
