import HolomorphicTraceLinkedFace

/-!
# Inner face points over the boundary

`exists_innerFacePoint_of_mem_boundary` : if the inner sources of the charts cover `M`, every
boundary point of `M` is the point `(0, y)` of some chart `k` with `InnerFacePoint c k y` (so the
inner faces cover `∂M`, and a bound at all inner face points is a bound on all of `∂M`).
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- **The inner faces cover `∂M`.** -/
theorem exists_innerFacePoint_of_mem_boundary {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ) {x : M} (hx : x ∈ (𝓡∂ 2).boundary M) :
    ∃ k y, InnerFacePoint c k y ∧
      (c k).coordinates.symm (chartProductCoordinates.symm (0, y)) = x := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hcover ▸ mem_univ x : x ∈ ⋃ i, (c i).innerSource)
  obtain ⟨hxs, hd⟩ := ((c k).mem_innerSource_iff).1 hk
  have hcx : (c k).coordinates x = ((c k).chart x).val := rfl
  have h0 : ((c k).chart x).val 0 = 0 := by
    by_contra hne
    have hpos : 0 < ((c k).chart x).val 0 := lt_of_le_of_ne ((c k).chart x).prop (Ne.symm hne)
    have hx' : x ∉ (𝓡∂ 2).interior M := by
      rw [← (𝓡∂ 2).compl_interior] at hx; exact hx
    apply hx'
    change (𝓡∂ 2).IsInteriorPoint x
    rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (hc k) hxs]
    change (c k).coordinates x ∈ interior (c k).coordinates.target
    rw [OpenPartialHomeomorph.extend_target, interior_inter,
      ((c k).chart.open_target.preimage (𝓡∂ 2).continuous_symm).interior_eq,
      interior_range_modelWithCornersEuclideanHalfSpace]
    refine ⟨?_, ?_⟩
    · show (𝓡∂ 2).symm ((c k).coordinates x) ∈ (c k).chart.target
      rw [hcx]
      convert (c k).chart.map_source hxs
      exact (𝓡∂ 2).left_inv _
    · rw [hcx]; exact hpos
  have heq : chartProductCoordinates.symm (0, ((c k).chart x).val 1) = ((c k).chart x).val := by
    apply chartProductCoordinates.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, chartProductCoordinates_apply, h0]
  refine ⟨k, ((c k).chart x).val 1, ?_, ?_⟩
  · show chartProductCoordinates.symm (0, ((c k).chart x).val 1) ∈
      closedBall (c k).center.val ((c k).radius / 2)
    rw [heq]; exact ball_subset_closedBall hd
  · rw [heq, ← hcx]
    exact (c k).coordinates.left_inv (by simpa using hxs)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_innerFacePoint_of_mem_boundary
