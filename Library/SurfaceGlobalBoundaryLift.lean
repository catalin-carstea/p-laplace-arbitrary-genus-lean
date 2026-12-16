import SurfaceSupportedTrace

open Function MeasureTheory Set TauCeti
open scoped ENNReal ContDiff Manifold BigOperators

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M]
variable {ι : Type*} [Fintype ι] (c : ι → RelativelyCompactSurfaceChart M)
variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
  0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
    ((c i).coordinateChange (c j)).source q).det)
variable (hp : 1 < p) (hpTop : p ≠ ⊤)

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The sum of bounded lifts of the partition-weighted boundary data
is a bounded right inverse of the surface trace. -/
theorem surfaceBoundaryTraceL_rightInverse_sum
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (G : ι → BoundaryTraceSpace (p := p) c hc →L[ℝ]
      (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop)
    (hG : ∀ f i j, ∀ᵐ y ∂(volume.restrict (c i).innerBoundaryWindow),
      ((c i).chartFractionalTraceL hp hpTop ((G j f).1 i)).1.1 y =
        ρ j ((c i).chart.symm (surfaceBoundaryModelPoint y)) *
          boundaryTraceCoordinatesL (p := p) c hc f i y) :
    ∃ L : BoundaryTraceSpace (p := p) c hc →L[ℝ]
        (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop,
      (∀ f, L f = ∑ j, G j f) ∧
      RightInverse L (surfaceBoundaryTraceL c hc horient hp hpTop) := by
  let S := ∑ j, (G j).toLinearMap
  have hS (f : BoundaryTraceSpace (p := p) c hc) : S f = ∑ j, G j f :=
    LinearMap.sum_apply Finset.univ (fun j => (G j).toLinearMap) f
  let L : BoundaryTraceSpace (p := p) c hc →L[ℝ]
      (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop :=
    ⟨S, by
      have h : Continuous (fun f => ∑ j, G j f) := by
        let _ : ContinuousAdd ↥((toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) :=
          (Submodule.isTopologicalAddGroup ((toSobolevChartFamily c hc horient).compatibleSubmodule hpTop)).toContinuousAdd
        exact continuous_finsetSum Finset.univ (fun j _ => (G j).continuous)
      rwa [show (fun f => ∑ j, G j f) = ⇑S from funext (fun f => (hS f).symm)] at h⟩
  refine ⟨L, hS, fun f => ?_⟩
  apply boundaryTraceCoordinatesL_injective (p := p) c hc
  funext i
  let T := surfaceBoundaryTraceL c hc horient hp hpTop
  let B := boundaryTraceCoordinatesL (p := p) c hc
  change B (T (L f)) i = B f i
  rw [show L f = ∑ j, G j f from hS f,
    map_sum T (fun j => G j f) Finset.univ,
    map_sum B (fun j => T (G j f)) Finset.univ, Finset.sum_apply]
  apply Lp.ext
  have hlocal : ∀ᵐ y ∂(volume.restrict (c i).innerBoundaryWindow), ∀ j,
      B (T (G j f)) i y =
        ρ j ((c i).chart.symm (surfaceBoundaryModelPoint y)) * B f i y := by
    apply Filter.eventually_all.mpr
    intro j
    exact (coe_surfaceBoundaryTraceL_ae c hc horient hp hpTop (G j f) i).trans (hG f i j)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => B (T (G j f)) i), hlocal]
    with y hsum hy
  change (∑ j, B (T (G j f)) i) y = B f i y
  rw [hsum]
  simp_rw [hy]
  rw [← Finset.sum_mul, ρ.sum_finsupport' ((c i).chart.symm (surfaceBoundaryModelPoint y))
    (mem_univ _) (Finset.subset_univ _), one_mul]


set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The bounded surface trace for a finite trimmed atlas has a bounded
linear right inverse when its inner sources cover the surface. -/
theorem exists_surfaceBoundaryTrace_rightInverseL [CompactSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) :
    ∃ R : BoundaryTraceSpace (p := p) c hc →L[ℝ]
      (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop,
      RightInverse R (surfaceBoundaryTraceL c hc horient hp hpTop) := by
  obtain ⟨ρ, hρ⟩ := exists_surfaceChart_inner_partition c hcover
  choose G hG using fun j =>
    exists_supportedBoundaryLiftL c hc horient hp hpTop j ((ρ j).contMDiff) (hρ j)
  obtain ⟨R, _, hR⟩ := surfaceBoundaryTraceL_rightInverse_sum c hc horient hp hpTop ρ G (fun f i j => hG j f i)
  exact ⟨R, hR⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- A compact smooth bordered surface carries a finite fractional boundary
space, a bounded trace on compatible Sobolev sections, and a bounded linear
right inverse of that trace. -/
theorem exists_finite_surfaceBoundaryTrace_rightInverseL [CompactSpace M]
    (e : M → OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (hsource : ∀ x, x ∈ (e x).source) (hatlas : ∀ x, e x ∈ atlas (EuclideanHalfSpace 2) M)
    (horientAtlas : ∀ x y, ∀ q ∈ ((𝓡∂ 2).extendCoordChange (e x) (e y)).source,
      0 < (fderivWithin ℝ ((𝓡∂ 2).extendCoordChange (e x) (e y))
        ((𝓡∂ 2).extendCoordChange (e x) (e y)).source q).det)
    (anchor : M) :
    ∃ (s : Finset M) (charts : (i : s) → RelativelyCompactSurfaceChart M),
      anchor ∈ s ∧ (⋃ i, (charts i).innerSource) = univ ∧
      ∃ (ha : ∀ i, (charts i).chart ∈ atlas (EuclideanHalfSpace 2) M)
        (hsign : ∀ i j, ∀ q ∈ ((charts i).coordinateChange (charts j)).source,
          0 < (fderivWithin ℝ ((charts i).coordinateChange (charts j))
            ((charts i).coordinateChange (charts j)).source q).det),
      ∃ R : BoundaryTraceSpace (p := p) charts ha →L[ℝ]
          (toSobolevChartFamily charts ha hsign).compatibleSubmodule hpTop,
        RightInverse R (surfaceBoundaryTraceL charts ha hsign hp hpTop) := by
  obtain ⟨s, hs, charts, he, _, _, hcover⟩ :=
    exists_finite_surfaceCharts_innerSource e hsource anchor
  have ha (i : s) : (charts i).chart ∈ atlas (EuclideanHalfSpace 2) M :=
    he i ▸ hatlas i.val
  have hsign (i j : s) : ∀ q ∈ ((charts i).coordinateChange (charts j)).source,
      0 < (fderivWithin ℝ ((charts i).coordinateChange (charts j))
        ((charts i).coordinateChange (charts j)).source q).det := by
    simpa only [coordinateChange, he i, he j] using horientAtlas i.val j.val
  exact ⟨s, charts, hs, hcover, ha, hsign,
    exists_surfaceBoundaryTrace_rightInverseL charts ha hsign hp hpTop hcover⟩

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.surfaceBoundaryTraceL_rightInverse_sum

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_finite_surfaceBoundaryTrace_rightInverseL
