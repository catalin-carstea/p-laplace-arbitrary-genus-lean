import SurfaceCharts
import SurfaceAtlasBoundaryTrace

open Set
open scoped Manifold

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

noncomputable section

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Pull a trimmed chart back along a homeomorphism, retaining the trim in model coordinates. -/
def pullbackChart (c : RelativelyCompactSurfaceChart N) (e : M ≃ₜ N) :
    RelativelyCompactSurfaceChart M where
  chart := e.toOpenPartialHomeomorph.trans c.chart
  center := c.center
  radius := c.radius
  radius_pos := c.radius_pos
  closedBall_subset_target := by
    rw [OpenPartialHomeomorph.trans_target]
    simpa using c.closedBall_subset_target

variable (c d : RelativelyCompactSurfaceChart N) (e : M ≃ₜ N)

@[simp] theorem pullbackChart_chart_target :
    (c.pullbackChart e).chart.target = c.chart.target := by
  simp [pullbackChart]

@[simp] theorem pullbackChart_chart_source :
    (c.pullbackChart e).chart.source = e ⁻¹' c.chart.source := by
  simp [pullbackChart]

@[simp] theorem pullbackChart_chart_apply (x : M) :
    (c.pullbackChart e).chart x = c.chart (e x) := rfl

@[simp] theorem pullbackChart_chart_symm_apply (x : EuclideanHalfSpace 2) :
    (c.pullbackChart e).chart.symm x = e.symm (c.chart.symm x) := rfl

@[simp] theorem pullbackChart_center : (c.pullbackChart e).center = c.center := rfl

@[simp] theorem pullbackChart_radius : (c.pullbackChart e).radius = c.radius := rfl

@[simp] theorem pullbackChart_domain : (c.pullbackChart e).domain = c.domain := rfl

@[simp] theorem pullbackChart_source : (c.pullbackChart e).source = e ⁻¹' c.source := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, (e.apply_symm_apply _).symm⟩
  · rintro ⟨y, hy, hxy⟩
    exact ⟨y, hy, e.injective (by simpa using hxy)⟩

@[simp] theorem pullbackChart_innerSource :
    (c.pullbackChart e).innerSource = e ⁻¹' c.innerSource := by
  ext x
  simp [mem_innerSource_iff]

@[simp] theorem pullbackChart_innerBoundaryWindow :
    (c.pullbackChart e).innerBoundaryWindow = c.innerBoundaryWindow := by
  ext x
  simp [mem_innerBoundaryWindow_iff]

@[simp] theorem pullbackChart_coordinates_apply (x : M) :
    (c.pullbackChart e).coordinates x = c.coordinates (e x) := rfl

@[simp] theorem pullbackChart_coordinates_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (c.pullbackChart e).coordinates.symm x = e.symm (c.coordinates.symm x) := rfl

@[simp] theorem pullbackChart_coordinateChange_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (c.pullbackChart e).coordinateChange (d.pullbackChart e) x =
      c.coordinateChange d x := by
  change (d.pullbackChart e).coordinates ((c.pullbackChart e).coordinates.symm x) =
    d.coordinates (c.coordinates.symm x)
  simp

@[simp] theorem pullbackChart_coordinateChange_source :
    ((c.pullbackChart e).coordinateChange (d.pullbackChart e)).source =
      (c.coordinateChange d).source := by
  rw [← OpenPartialHomeomorph.extend_image_source_inter,
    ← OpenPartialHomeomorph.extend_image_source_inter]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e y, by simpa using hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨e.symm y, ?_, ?_⟩
    · simpa using hy
    · simp

@[simp] theorem pullbackChart_innerBoundaryOverlap :
    (c.pullbackChart e).innerBoundaryOverlap (d.pullbackChart e) =
      c.innerBoundaryOverlap d := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨e y, by simpa using hy, by simpa using hxy⟩
  · rintro ⟨y, hy, hxy⟩
    exact ⟨e.symm y, by simpa using hy, by simpa using hxy⟩

theorem pullbackChart_overlapInterior
    [ChartedSpace (EuclideanHalfSpace 2) M] [ChartedSpace (EuclideanHalfSpace 2) N]
    (hinterior : e ⁻¹' (𝓡∂ 2).interior N = (𝓡∂ 2).interior M) :
    (c.pullbackChart e).overlapInterior (d.pullbackChart e) = c.overlapInterior d := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨e y, ⟨?_, ?_⟩, rfl⟩
    · simpa using hy.1
    · rw [← hinterior] at hy
      exact hy.2
  · rintro ⟨y, hy, rfl⟩
    refine ⟨e.symm y, ⟨?_, ?_⟩, ?_⟩
    · simpa using hy.1
    · rw [← hinterior, Set.mem_preimage, e.apply_symm_apply]
      exact hy.2
    · simp

end

end PLaplaceGenus.RelativelyCompactSurfaceChart
