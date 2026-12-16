import SurfaceBoundaryCoordinates

open Function Set Metric Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace PLaplaceGenus
noncomputable section
variable {M : Type*} [TopologicalSpace M]
variable {e d : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}

/-- A boundary chart overlap contains a closed half-ball neighborhood
relative to the model half-plane. -/
theorem bulk_overlap_closedBall {x : M} (he : x ∈ e.source) (hd : x ∈ d.source) :
    ∃ r : ℝ, 0 < r ∧
      closedBall ((𝓡∂ 2) (e x)) r ∩ range (𝓡∂ 2) ⊆
        ((𝓡∂ 2).extendCoordChange e d).source := by
  have hn : ((𝓡∂ 2).extendCoordChange e d).source ∈
      𝓝[range (𝓡∂ 2)] ((𝓡∂ 2) (e x)) := by
    simpa only [OpenPartialHomeomorph.extend_coe, Function.comp_apply] using
      (𝓡∂ 2).extendCoordChange_source_mem_nhdsWithin' he hd
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨r / 2, half_pos hr, ?_⟩
  exact (inter_subset_inter_left _ (closedBall_subset_ball (half_lt_self hr))).trans
    ((inter_subset_inter_left _ hrU).trans hsub)
variable [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- On a smaller half-ball, the bulk chart change has uniform derivative
and positive determinant bounds. -/
theorem bulk_overlap_bounds {x : M} (hx : x ∈ e.source) (hy : x ∈ d.source)
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) (hd : d ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ z ∈ ((𝓡∂ 2).extendCoordChange e d).source,
      0 < (fderivWithin ℝ ((𝓡∂ 2).extendCoordChange e d)
        ((𝓡∂ 2).extendCoordChange e d).source z).det) :
    ∃ r B δ : ℝ, 0 < r ∧ 0 < δ ∧
      closedBall ((𝓡∂ 2) (e x)) r ∩ range (𝓡∂ 2) ⊆
        ((𝓡∂ 2).extendCoordChange e d).source ∧
      ∀ z ∈ ball ((𝓡∂ 2) (e x)) r, 0 < z 0 →
        DifferentiableAt ℝ ((𝓡∂ 2).extendCoordChange e d) z ∧
        ‖fderiv ℝ ((𝓡∂ 2).extendCoordChange e d) z‖ ≤ B ∧
        δ ≤ (fderiv ℝ ((𝓡∂ 2).extendCoordChange e d) z).det := by
  obtain ⟨r, hr, hsub⟩ := bulk_overlap_closedBall hx hy
  let K := closedBall ((𝓡∂ 2) (e x)) r ∩ range (𝓡∂ 2)
  let φ := (𝓡∂ 2).extendCoordChange e d
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (𝓡∂ 2).isClosed_range
  have hKsub : K ⊆ φ.source := hsub
  have hφ : ContDiffOn ℝ ∞ φ φ.source :=
    (𝓡∂ 2).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas he) (IsManifold.subset_maximalAtlas hd)
  have hD : ContinuousOn (fderivWithin ℝ φ φ.source) φ.source :=
    hφ.continuousOn_fderivWithin ((𝓡∂ 2).uniqueDiffOn_extendCoordChange_source) (by simp)
  have hdet : ContinuousOn (fun z => (fderivWithin ℝ φ φ.source z).det) K :=
    ContinuousLinearMap.continuous_det.comp_continuousOn (hD.mono hKsub)
  obtain ⟨δ, hδ, hδle⟩ := hK.exists_forall_le' hdet (fun z hz => horient z (hKsub hz))
  obtain ⟨B, hB⟩ := hK.bddAbove_image (hD.mono hKsub).norm
  refine ⟨r, B, δ, hr, hδ, hsub, ?_⟩
  intro z hz hzpos
  have hzrange : z ∈ interior (range (𝓡∂ 2)) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hzpos
  have hzK : z ∈ K := ⟨ball_subset_closedBall hz, interior_subset hzrange⟩
  have hn : φ.source ∈ 𝓝 z := Filter.mem_of_superset
    (inter_mem ((isOpen_ball).mem_nhds hz) (isOpen_interior.mem_nhds hzrange)) (by
      intro w hw
      exact hKsub ⟨ball_subset_closedBall hw.1, interior_subset hw.2⟩)
  have hdif : DifferentiableAt ℝ φ z :=
    ((hφ.differentiableOn (by simp)) z (hKsub hzK)).differentiableAt hn
  refine ⟨hdif, ?_⟩
  rw [← fderivWithin_of_mem_nhds hn]
  exact ⟨hB ⟨z, hzK, rfl⟩, hδle z hzK⟩

/-- A chart transition preserves positive normal coordinates within its
source, so a bulk pullback on the overlap lands in the target half-plane. -/
theorem bulk_overlap_normal_pos
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) (hd : d ∈ atlas (EuclideanHalfSpace 2) M)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ ((𝓡∂ 2).extendCoordChange e d).source)
    (hqpos : 0 < q 0) : 0 < ((𝓡∂ 2).extendCoordChange e d q) 0 := by
  rw [← OpenPartialHomeomorph.extend_image_source_inter] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  have hx' : x ∈ (e.extend (𝓡∂ 2)).source := by
    simpa only [OpenPartialHomeomorph.extend_source] using hx.1
  change 0 < ((d.extend (𝓡∂ 2)) ((e.extend (𝓡∂ 2)).symm ((e.extend (𝓡∂ 2)) x))) 0
  rw [(e.extend (𝓡∂ 2)).left_inv hx']
  change 0 < (d x).val 0
  by_contra h
  have hd₀ : (d x).val 0 = 0 := le_antisymm (le_of_not_gt h) (d x).property
  have he₀ := (surfaceBoundaryPoint_iff_chart_zero he hx.1).1
    ((surfaceBoundaryPoint_iff_chart_zero hd hx.2).2 hd₀)
  change 0 < (e x).val 0 at hqpos
  rw [he₀] at hqpos
  exact (lt_irrefl _ hqpos)

end
end PLaplaceGenus
