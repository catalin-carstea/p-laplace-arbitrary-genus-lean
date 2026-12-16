import LocalTraceExponent
import SurfaceExponentZeroTrace

open Function Filter MeasureTheory Set Metric TopologicalSpace Topology TauCeti
open scoped ENNReal ContDiff Gradient Manifold
namespace PLaplaceGenus.RelativelyCompactSurfaceChart
private abbrev H := normalHalfSpace (E := ℝ) 0

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem chartTrace_zero_of_value_ae_crossExponent
    {M : Type*} [TopologicalSpace M] (c : RelativelyCompactSurfaceChart M)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hq : 1 < q)
    (hpTop : p ≠ ⊤) (hqTop : q ≠ ⊤)
    (u : W1p volume c.domain p) (v : W1p volume c.domain q)
    (huv : W1p.value u =ᵐ[volume.restrict (c.domain : Set ChartPlane)] W1p.value v)
    (hu : ∀ᵐ y ∂((volume : Measure ℝ).restrict c.innerBoundaryWindow),
      (c.chartFractionalTraceL hp hpTop u).1.1 y = 0) :
    ∀ᵐ y ∂((volume : Measure ℝ).restrict c.innerBoundaryWindow),
      (c.chartFractionalTraceL hq hqTop v).1.1 y = 0 := by
  let i := chartToNormalPlane
  let O := ball (i c.center.val) (c.radius / 2)
  have hmp : MeasurePreserving (⇑i.symm) (volume.restrict (c.normalDomain : Set NormalPlane))
      (volume.restrict (c.domain : Set ChartPlane)) :=
    c.normalDomain_eq_preimage ▸ i.symm.toAffineIsometryEquiv.measurePreserving.restrict_preimage c.domain.isOpen.measurableSet
  have huv' := (ae_restrict_iff' c.normalDomain.isOpen.measurableSet).1 (hmp.quasiMeasurePreserving.ae_eq_comp huv)
  have hloc : ∀ᵐ w ∂(volume.restrict (H : Set NormalPlane)), w ∈ O →
      W1p.value (c.normalLocalizationInnerL p u) w = W1p.value (c.normalLocalizationInnerL q v) w := by
    filter_upwards [c.value_normalLocalizationInnerL_ae u, c.value_normalLocalizationInnerL_ae v,
      ae_restrict_of_ae (s := (H : Set NormalPlane)) huv', ae_restrict_mem H.isOpen.measurableSet]
      with w hpw hqw hvw hwH hwO
    have hwV : w ∈ c.normalDomain := ⟨hwH, ball_subset_ball (half_le_self c.radius_pos.le) hwO⟩
    exact (hpw (ball_subset_closedBall hwO)).trans ((hvw hwV).trans (hqw (ball_subset_closedBall hwO)).symm)
  have hsets : c.innerBoundaryWindow = {y : ℝ | WithLp.toLp 2 (0, y) ∈ O} := by
    ext y
    change y ∈ c.innerBoundaryWindow ↔ dist (WithLp.toLp 2 (0, y)) (i c.center.val) < c.radius / 2
    rw [← chartToNormalPlane_boundary, i.dist_map]
    exact c.mem_innerBoundaryWindow_iff
  have hu' : ∀ᵐ y ∂(volume.restrict {y : ℝ | WithLp.toLp 2 (0, y) ∈ O}),
      W1p.halfSpaceTrace hpTop 0 (c.normalLocalizationInnerL p u) y = 0 := by
    rw [← hsets]
    exact hu
  have h := halfSpaceTrace_zero_on_of_values_crossExponent hpTop hqTop isOpen_ball _ _ hloc hu'
  rw [← hsets] at h
  exact h

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem surfaceTrace_zero_of_included_zero
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [∀ i, IsFiniteMeasure (volume.restrict (((toSobolevChartFamily c hc horient).domain i) : Set ChartPlane))]
    (hp : 1 < p) (hq : 1 < q) (hpTop : p ≠ ⊤) (hqTop : q ≠ ⊤) (hpq : p ≤ q)
    (u : (toSobolevChartFamily c hc horient).compatibleSubmodule (p := q) hqTop)
    (hu : surfaceBoundaryTraceL c hc horient hp hpTop
      ((toSobolevChartFamily c hc horient).compatibleExponent hpTop hqTop hpq u) = 0) :
    surfaceBoundaryTraceL c hc horient hq hqTop u = 0 := by
  let a := toSobolevChartFamily c hc horient
  let v := a.compatibleExponent hpTop hqTop hpq u
  apply boundaryTraceCoordinatesL_injective (p := q) c hc
  rw [map_zero]
  funext i
  simp only [Pi.zero_apply]
  apply Lp.ext
  have hv := coe_surfaceBoundaryTraceL_ae c hc horient hp hpTop v i
  have hzero : (c i).chartFractionalTraceL hp hpTop (v.1 i) |>.1.1 =ᵐ[volume.restrict (c i).innerBoundaryWindow] 0 := by
    rw [hu, map_zero, Pi.zero_apply] at hv
    exact hv.symm.trans (Lp.coeFn_zero ℝ p _)
  have hlocal := chartTrace_zero_of_value_ae_crossExponent (c i) hp hq hpTop hqTop (v.1 i) (u.1 i)
    (a.compatibleExponent_value hpTop hqTop hpq u i) hzero
  filter_upwards [coe_surfaceBoundaryTraceL_ae c hc horient hq hqTop u i, hlocal,
    Lp.coeFn_zero ℝ q ((volume : Measure ℝ).restrict (c i).innerBoundaryWindow)] with y hy hz hz0
  rw [hy, hz, hz0]
  rfl

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem surfaceTrace_fiber_of_included_fiber
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [∀ i, IsFiniteMeasure (volume.restrict (((toSobolevChartFamily c hc horient).domain i) : Set ChartPlane))]
    (hp : 1 < p) (hq : 1 < q) (hpTop : p ≠ ⊤) (hqTop : q ≠ ⊤) (hpq : p ≤ q)
    (u w : (toSobolevChartFamily c hc horient).compatibleSubmodule (p := q) hqTop)
    (hu : surfaceBoundaryTraceL c hc horient hp hpTop
      ((toSobolevChartFamily c hc horient).compatibleExponent hpTop hqTop hpq u) =
      surfaceBoundaryTraceL c hc horient hp hpTop
      ((toSobolevChartFamily c hc horient).compatibleExponent hpTop hqTop hpq w)) :
    surfaceBoundaryTraceL c hc horient hq hqTop u = surfaceBoundaryTraceL c hc horient hq hqTop w := by
  have hz : surfaceBoundaryTraceL c hc horient hp hpTop
      ((toSobolevChartFamily c hc horient).compatibleExponent hpTop hqTop hpq (u - w)) = 0 := by
    rw [map_sub, map_sub, hu, sub_self]
  have h := surfaceTrace_zero_of_included_zero c hc horient hp hq hpTop hqTop hpq (u - w) hz
  rwa [map_sub, sub_eq_zero] at h

#print axioms chartTrace_zero_of_value_ae_crossExponent
#print axioms surfaceTrace_fiber_of_included_fiber
#print axioms surfaceTrace_zero_of_included_zero
end PLaplaceGenus.RelativelyCompactSurfaceChart
