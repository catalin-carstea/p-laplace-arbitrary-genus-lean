import SurfaceAtlasBoundaryTrace
import SurfaceBoundaryCutoff
import SurfaceBoundaryTransitionBounds
import BoundaryAECover

open MeasureTheory Set Metric TopologicalSpace
open scoped ContDiff Manifold

namespace PLaplaceGenus

/-- Boundary chart transitions preserve almost-everywhere equality on their overlaps. -/
theorem ae_eq_comp_surfaceBoundaryTransition {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {e d : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) (hd : d ∈ atlas (EuclideanHalfSpace 2) M)
    {s : Set ℝ} (hs : s ⊆ surfaceBoundaryOverlap e d) {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume] g) :
    f ∘ surfaceBoundaryTransition e d =ᵐ[volume.restrict s]
      g ∘ surfaceBoundaryTransition e d := by
  apply ae_eq_restrict_of_locally_closedBall
  intro y hy
  obtain ⟨r, R, L, K, hr, hR, hsub, ht, hmaps, hL, hK⟩ :=
    exists_lipschitz_surfaceBoundaryTransition he hd (hs hy)
  exact ⟨r, hr, ae_eq_boundaryPullback_restrict isClosed_closedBall.measurableSet
    ((contDiffOn_surfaceBoundaryTransition he hd).continuousOn.mono hsub) hmaps
    ((leftInvOn_surfaceBoundaryTransition he hd).mono hsub) hK (ae_restrict_of_ae hfg)⟩

namespace RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]

/-- Boundary coordinates in the inner source of the first chart and the trimmed source of the second. -/
noncomputable def innerSourceBoundaryOverlap (c d : RelativelyCompactSurfaceChart M) : Set ℝ :=
  surfaceBoundaryModelPoint ⁻¹' (c.chart '' (c.innerSource ∩ d.source))

theorem isOpen_innerSourceBoundaryOverlap (c d : RelativelyCompactSurfaceChart M) :
    IsOpen (c.innerSourceBoundaryOverlap d) :=
  (c.chart.isOpen_image_of_subset_source (c.isOpen_innerSource.inter d.isOpen_source)
    (fun _ hx => c.source_subset (c.innerSource_subset_source hx.1))).preimage
      continuous_surfaceBoundaryModelPoint

theorem innerSourceBoundaryOverlap_subset (c d : RelativelyCompactSurfaceChart M) :
    c.innerSourceBoundaryOverlap d ⊆ surfaceBoundaryOverlap c.chart d.chart := by
  rintro y ⟨x, hx, heq⟩
  have hxC := (c.mem_innerSource_iff.1 hx.1).1
  refine mem_surfaceBoundaryOverlap_iff.2 ⟨?_, ?_⟩
  · rw [← heq]
    exact c.chart.map_source hxC
  · rw [← heq, c.chart.left_inv hxC]
    exact d.source_subset hx.2

variable [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

theorem surfaceBoundaryTransition_mem_target_of_innerSourceBoundaryOverlap
    (c d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {y : ℝ} (hy : y ∈ c.innerSourceBoundaryOverlap d) :
    surfaceBoundaryModelPoint (surfaceBoundaryTransition c.chart d.chart y) ∈ d.chart.target := by
  have hy' := c.innerSourceBoundaryOverlap_subset d hy
  rw [surfaceBoundaryTransition_modelPoint hc hd hy']
  exact d.chart.map_source (mem_surfaceBoundaryOverlap_iff.1 hy').2

/-- Transport the cutoff times the boundary datum across a trimmed chart overlap. -/
theorem boundaryCutoff_mul_ae_eq (c d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {ρ : M → ℝ} {η f_i f_j : ℝ → ℝ}
    (hηzero : ∀ y ∉ surfaceBoundaryModelPoint ⁻¹' (d.chart '' d.innerSource), η y = 0)
    (hηchart : ∀ y ∈ surfaceBoundaryModelPoint ⁻¹' d.chart.target,
      η y = ρ (d.chart.symm (surfaceBoundaryModelPoint y)))
    (hagree : ∀ᵐ y ∂volume.restrict (c.innerBoundaryOverlap d),
      f_i y = f_j (surfaceBoundaryTransition c.chart d.chart y)) :
    ∀ᵐ y ∂volume.restrict (c.innerSourceBoundaryOverlap d),
      η (surfaceBoundaryTransition c.chart d.chart y) *
        f_j (surfaceBoundaryTransition c.chart d.chart y) =
        ρ (c.chart.symm (surfaceBoundaryModelPoint y)) * f_i y := by
  apply (ae_restrict_iff' (c.isOpen_innerSourceBoundaryOverlap d).measurableSet).2
  filter_upwards [(ae_restrict_iff' (c.isOpen_innerBoundaryOverlap d).measurableSet).1 hagree]
    with y hyagree hy
  have hy' := c.innerSourceBoundaryOverlap_subset d hy
  have hxD := (mem_surfaceBoundaryOverlap_iff.1 hy').2
  have hpoint := surfaceBoundaryTransition_modelPoint hc hd hy'
  have hcut : η (surfaceBoundaryTransition c.chart d.chart y) =
      ρ (c.chart.symm (surfaceBoundaryModelPoint y)) := by
    rw [hηchart _ (c.surfaceBoundaryTransition_mem_target_of_innerSourceBoundaryOverlap d hc hd hy),
      hpoint, d.chart.left_inv hxD]
  by_cases hzero : η (surfaceBoundaryTransition c.chart d.chart y) = 0
  · rw [← hcut, hzero, zero_mul, zero_mul]
  · have hwin : surfaceBoundaryTransition c.chart d.chart y ∈
        surfaceBoundaryModelPoint ⁻¹' (d.chart '' d.innerSource) := by
      by_contra hn
      exact hzero (hηzero _ hn)
    obtain ⟨z, hz, hzpoint⟩ := hwin
    have hzD := (d.mem_innerSource_iff.1 hz).1
    have hzx : z = c.chart.symm (surfaceBoundaryModelPoint y) := by
      rw [← d.chart.left_inv hzD, hzpoint, hpoint, d.chart.left_inv hxD]
    obtain ⟨x, hx, hxpoint⟩ := hy
    have hxC := (c.mem_innerSource_iff.1 hx.1).1
    have hxinner : x ∈ d.innerSource := by
      rwa [hzx, ← hxpoint, c.chart.left_inv hxC] at hz
    rw [hcut, hyagree ⟨x, ⟨hx.1, hxinner⟩, hxpoint⟩]

end RelativelyCompactSurfaceChart

end PLaplaceGenus
