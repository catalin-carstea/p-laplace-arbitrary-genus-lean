import SurfaceCharts
import MetricSupport.Reconstruction
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Set Topology
open scoped Manifold ContDiff

namespace PLaplaceGenus

section

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- A smooth partition subordinate to the trimmed surface chart cover. -/
theorem exists_surfaceChart_partition [CompactSpace M]
    (c : ι → RelativelyCompactSurfaceChart M) (hcover : (⋃ i, (c i).source) = univ) :
    ∃ ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ, ρ.IsSubordinate (fun i => (c i).source) :=
  SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 2) isClosed_univ
    (fun i => (c i).source) (fun i => (c i).isOpen_source) hcover.ge

/-- The smooth partition can be supported in the inner chart windows
when the inner sources cover the surface. -/
theorem exists_surfaceChart_inner_partition [CompactSpace M]
    (c : ι → RelativelyCompactSurfaceChart M) (hcover : (⋃ i, (c i).innerSource) = univ) :
    ∃ ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ, ρ.IsSubordinate (fun i => (c i).innerSource) :=
  SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 2) isClosed_univ
    (fun i => (c i).innerSource) (fun i => (c i).isOpen_innerSource) hcover.ge

omit [T2Space M] in
/-- The partition weights on a chart cover recover the original scalar
weight in any of the charts. -/
theorem surfaceChart_partition_sum [Fintype ι] (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun j => (c j).source)) (σ : M → ℝ)
    (i : ι) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (c i).domain) :
    ∑ j, ((c i).overlapInterior (c j)).indicator
      (fun q => ρ j ((c i).coordinates.symm q) * σ ((c i).coordinates.symm q)) x =
    σ ((c i).coordinates.symm x) := by
  classical
  have hdomain := (c i).coordinates_image_source_interior (hc i)
  change x ∈ ((c i).domain : Set _) at hx
  rw [← hdomain] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hysrc : y ∈ (c i).coordinates.source := by
    simpa only [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_source]
      using (c i).source_subset hy.1
  have hinv := (c i).coordinates.left_inv hysrc
  have hsum : (∑ j, ρ j y) = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ y)
  calc
    _ = ∑ j, ρ j y * σ y := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : y ∈ (c j).source
      · have hmem : (c i).coordinates y ∈ (c i).overlapInterior (c j) :=
          ⟨y, ⟨⟨hy.1, hj⟩, hy.2⟩, rfl⟩
        rw [indicator_of_mem hmem, hinv]
      · have hnot : (c i).coordinates y ∉ (c i).overlapInterior (c j) := by
          rintro ⟨z, hz, heq⟩
          have hzsrc : z ∈ (c i).coordinates.source := by
            simpa only [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_source]
              using (c i).source_subset hz.1.1
          have hzy := (c i).coordinates.injOn hzsrc hysrc heq
          exact hj (hzy ▸ hz.1.2)
        rw [indicator_of_notMem hnot, image_eq_zero_of_notMem_tsupport (fun h => hj (hρ j h)), zero_mul]
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul, hinv]

namespace RelativelyCompactSurfaceChart

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- The two inverse charts recover the same point on their interior overlap. -/
theorem symm_coordinateChange_eq {c d : RelativelyCompactSurfaceChart M}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ c.overlapInterior d) :
    d.coordinates.symm (c.coordinateChange d x) = c.coordinates.symm x := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hc : y ∈ c.coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using c.source_subset hy.1.1
  have hd : y ∈ d.coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using d.source_subset hy.1.2
  change d.coordinates.symm (d.coordinates (c.coordinates.symm (c.coordinates y))) =
    c.coordinates.symm (c.coordinates y)
  rw [c.coordinates.left_inv hc, d.coordinates.left_inv hd]

/-- The compact coordinate set that contains the trimmed chart. -/
noncomputable def coordinateClosure (c : RelativelyCompactSurfaceChart M) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  c.coordinates '' closure c.source

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem isCompact_coordinateClosure (c : RelativelyCompactSurfaceChart M) :
    IsCompact c.coordinateClosure :=
  c.compact_closure_source.1.image_of_continuousOn
    (c.chart.continuousOn_extend.mono fun _ hx => by
      simpa only [OpenPartialHomeomorph.extend_source] using c.compact_closure_source.2 hx)

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem continuousOn_coordinateClosure_inverse (c : RelativelyCompactSurfaceChart M) :
    ContinuousOn c.coordinates.symm c.coordinateClosure :=
  c.chart.continuousOn_extend_symm.mono (image_subset_iff.2 fun _ hx =>
    c.coordinates.map_source (by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source]
        using c.compact_closure_source.2 hx))

omit [T2Space M] in
theorem domain_subset_coordinateClosure (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) :
    (c.domain : Set _) ⊆ c.coordinateClosure := by
  rw [← c.coordinates_image_source_interior hc]
  exact image_mono fun _ hx => subset_closure hx.1

end RelativelyCompactSurfaceChart

/-- Positive continuous surface coefficients and positive-definite
chart metrics have one compact coefficient range for the finite cover. -/
theorem compact_surface_coefficients [Finite ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (G : ι → EuclideanSpace ℝ (Fin 2) → Mat₂)
    (hGcont : ∀ i, ContinuousOn (G i) (c i).coordinateClosure)
    (hGpos : ∀ i x, x ∈ (c i).coordinateClosure → (G i x).PosDef)
    (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ y, 0 < σ y) :
    ∃ K : Set (ℝ × Mat₂), IsCompact K ∧
      (∀ z ∈ K, 0 < z.1 ∧ z.2.PosDef) ∧
      ∀ i x, x ∈ (c i).domain → (σ ((c i).coordinates.symm x), G i x) ∈ K := by
  let coeff : ι → EuclideanSpace ℝ (Fin 2) → ℝ × Mat₂ :=
    fun i x => (σ ((c i).coordinates.symm x), G i x)
  let K := ⋃ i, coeff i '' (c i).coordinateClosure
  refine ⟨K, ?_, ?_, ?_⟩
  · apply isCompact_iUnion
    intro i
    exact (c i).isCompact_coordinateClosure.image_of_continuousOn
      ((hσ.comp_continuousOn (c i).continuousOn_coordinateClosure_inverse).prodMk (hGcont i))
  · intro z hz
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hz
    exact ⟨hσpos _, hGpos i x hx⟩
  · intro i x hx
    exact mem_iUnion_of_mem i ⟨x, (c i).domain_subset_coordinateClosure (hc i) hx, rfl⟩

end

end PLaplaceGenus
