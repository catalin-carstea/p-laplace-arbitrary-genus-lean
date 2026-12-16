import SurfaceHolderApproximationGeometry

noncomputable section

open Set Filter Function Metric
open scoped NNReal ContDiff Manifold Topology

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (a b : RelativelyCompactSurfaceChart M)

private abbrev E := EuclideanSpace ℝ (Fin 2)

/-- The compact doubly covered part of the first closed chart core. -/
def coordinateClosedOverlap : Set E :=
  a.coordinates '' (closure a.source ∩ closure b.source)

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem coordinateClosedOverlap_subset_core :
    a.coordinateClosedOverlap b ⊆ a.coordinateClosure := image_mono inter_subset_left

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem isCompact_coordinateClosedOverlap : IsCompact (a.coordinateClosedOverlap b) :=
  (a.compact_closure_source.1.inter_right isClosed_closure).image_of_continuousOn
    (a.chart.continuousOn_extend.mono fun _ hx => by
      simpa only [OpenPartialHomeomorph.extend_source] using a.compact_closure_source.2 hx.1)

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem coordinateClosedOverlap_subset_changeSource :
    a.coordinateClosedOverlap b ⊆ (a.coordinateChange b).source := by
  rw [← OpenPartialHomeomorph.extend_image_source_inter]
  exact image_mono (inter_subset_inter a.compact_closure_source.2 b.compact_closure_source.2)

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem coordinateChange_mapsTo_coordinateClosedOverlap :
    MapsTo (a.coordinateChange b) (a.coordinateClosedOverlap b) (b.coordinateClosedOverlap a) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x, ⟨hx.2, hx.1⟩, ?_⟩
  change b.coordinates x = b.coordinates (a.coordinates.symm (a.coordinates x))
  rw [a.coordinates.left_inv]
  simpa only [OpenPartialHomeomorph.extend_source] using a.compact_closure_source.2 hx.1

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem mem_coordinateClosedOverlap_of_mem_core {x : E}
    (hx : x ∈ a.coordinateClosure) (hb : a.coordinates.symm x ∈ closure b.source) :
    x ∈ a.coordinateClosedOverlap b := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hys : y ∈ a.coordinates.source := by
    simpa only [OpenPartialHomeomorph.extend_source] using a.compact_closure_source.2 hy
  rw [a.coordinates.left_inv hys] at hb
  exact mem_image_of_mem _ ⟨hy, hb⟩

/-- The open overlap is dense at each first-core point whose preimage
lies inside the second trimmed manifold chart. -/
theorem mem_closure_overlapInterior_of_mem_core
    (ha : a.chart ∈ atlas (EuclideanHalfSpace 2) M) {x : E}
    (hx : x ∈ a.coordinateClosure) (hb : a.coordinates.symm x ∈ b.source) :
    x ∈ closure (a.overlapInterior b) := by
  have hxc : x ∈ closure (a.domain : Set E) :=
    a.coordinateClosure_eq_closure_domain ha ▸ hx
  have ht := a.coordinateClosure_subset_extendedTarget
  have ha' : (a.domain : Set E) ⊆ a.coordinates.target :=
    (a.domain_subset_coordinateClosure ha).trans ht
  have hn := (a.chart.continuousOn_extend_symm x (ht hx)).mono ha'
  have he : ∀ᶠ y in 𝓝[(a.domain : Set E)] x, a.coordinates.symm y ∈ b.source :=
    hn.eventually (b.isOpen_source.mem_nhds hb)
  have hov : a.overlapInterior b ∈ 𝓝[(a.domain : Set E)] x := by
    filter_upwards [he, self_mem_nhdsWithin] with y hy hd
    obtain ⟨z, hz, rfl⟩ := (a.coordinates_image_source_interior ha).symm ▸ hd
    have hsz : z ∈ a.coordinates.source := by
      simpa only [OpenPartialHomeomorph.extend_source] using a.source_subset hz.1
    rw [a.coordinates.left_inv hsz] at hy
    exact ⟨z, ⟨⟨hz.1, hy⟩, hz.2⟩, rfl⟩
  exact mem_closure_iff_nhdsWithin_neBot.mpr
    ((mem_closure_iff_nhdsWithin_neBot.mp hxc).mono (nhdsWithin_le_of_mem hov))

#print axioms mem_closure_overlapInterior_of_mem_core

end PLaplaceGenus.RelativelyCompactSurfaceChart
