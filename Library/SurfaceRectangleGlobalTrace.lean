import SurfaceHalfPlanePrimalTransport

open Filter Set MeasureTheory TopologicalSpace Matrix TauCeti Metric
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private abbrev Plane := ℝ × ℝ

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := (2 : ℝ≥0∞)) a (by simp)
local notation "T" => surfaceBoundaryTraceL c hc horient (p := (2 : ℝ≥0∞)) (by norm_num) (by simp)

def surfaceRectangleTraceProfile (d : RelativelyCompactSurfaceChart M) (f : ℝ → ℝ) (x : M) : ℝ :=
  d.source.indicator (fun z => f (chartProductCoordinates (d.coordinates z)).2) x

omit [T2Space M] [Fintype ι] in
include hc in
theorem surfaceRectangleTest_eq_traceProfile_on_boundary (j : ι)
    (φ : Plane → ℝ) (f : ℝ → ℝ) (hφ : ∀ y, φ (0, y) = f y)
    {x : M} (hx : (𝓡∂ 2).IsBoundaryPoint x) :
    surfaceRectangleTest (c := c) j φ x = surfaceRectangleTraceProfile (c j) f x := by
  by_cases hxs : x ∈ (c j).source
  · rw [surfaceRectangleTest, surfaceRectangleTraceProfile, indicator_of_mem hxs, indicator_of_mem hxs]
    have hN := (surfaceBoundaryPoint_iff_chart_zero (hc j) ((c j).source_subset hxs)).1 hx
    have hm : (chartProductCoordinates ((c j).coordinates x)).1 = 0 := hN
    let z := chartProductCoordinates ((c j).coordinates x)
    change φ z = f z.2
    have hz : z = (0, z.2) := Prod.ext hm rfl
    exact (congrArg φ hz).trans (hφ z.2)
  · rw [surfaceRectangleTest, surfaceRectangleTraceProfile, indicator_of_notMem hxs,
      indicator_of_notMem hxs]

omit [T2Space M] in
set_option maxHeartbeats 1700000 in
theorem isBoundaryPoint_chart_symm_surfaceBoundaryModelPoint
    (d : RelativelyCompactSurfaceChart M) (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {y : ℝ} (hy : y ∈ d.innerBoundaryWindow) :
    (𝓡∂ 2).IsBoundaryPoint (d.chart.symm (surfaceBoundaryModelPoint y)) := by
  let q := surfaceBoundaryModelPoint y
  have hb : q.val ∈ ball d.center.val (d.radius / 2) := d.mem_innerBoundaryWindow_iff.1 hy
  have hball := ball_subset_ball (half_le_self d.radius_pos.le) hb
  have ht := d.closedBall_subset_target (ball_subset_closedBall hball)
  have hxs := d.chart.map_target ht
  apply (surfaceBoundaryPoint_iff_chart_zero hd hxs).2
  rw [d.chart.right_inv ht]
  exact surfaceBoundaryLine_normal y

include hc horient in
set_option maxHeartbeats 3000000 in
/-- A compact rectangle trial with a prescribed local face profile has
that profile extended by zero on the whole boundary, in the true
fractional trace coordinates of every boundary chart. -/
theorem surfaceRectangleTrial_global_trace_at_exponent
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (j : ι) (r : SurfaceBoundaryRectangle (c j))
    (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ) (hφs : tsupport φ ⊆ r.ambient)
    (f : ℝ → ℝ) (hφf : ∀ y, φ (0, y) = f y)
    (w : (a).compatibleSubmodule (p := p) hpTop) (hw : ∀ i, W1p.value (w.val i) =ᵐ[(a).chartMeasure i]
      surfaceRectangleTest (c := c) j φ ∘ (c i).coordinates.symm) :
    ∀ i, ((boundaryTraceCoordinatesL (p := p) c hc (surfaceBoundaryTraceL c hc horient hp hpTop w) i : ℝ → ℝ) =ᵐ[
      volume.restrict (c i).innerBoundaryWindow] fun y =>
          surfaceRectangleTraceProfile (c j) f ((c i).chart.symm (surfaceBoundaryModelPoint y))) := by
  let e := chartProductCoordinates
  let ψ := φ ∘ e
  have hψ : ContDiff ℝ 1 ψ := hφ.comp e.contDiff
  have hψs : tsupport ψ ⊆ ball (c j).center.val (c j).radius := by
    intro q hq
    have hz : e q ∈ r.ambient := hφs (tsupport_comp_subset_preimage φ e.continuous hq)
    have h := r.inverse_maps_ambient hz
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h
  have hf : Continuous (surfaceRectangleTest (c := c) j φ) :=
    ((c j).contMDiffOne_subordinate_ambientCutoff (hc j) hψ hψs).1.continuous
  intro i
  have ht := surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc horient
    hp hpTop w hf hw i
  filter_upwards [ht, ae_restrict_mem (μ := (volume : Measure ℝ))
    (c i).isOpen_innerBoundaryWindow.measurableSet] with y hty hy
  rw [hty]
  exact surfaceRectangleTest_eq_traceProfile_on_boundary hc j φ f hφf
    (isBoundaryPoint_chart_symm_surfaceBoundaryModelPoint (c i) (hc i) hy)


include hc horient in
set_option maxHeartbeats 1400000 in
theorem surfaceRectangleTrial_global_trace
    (j : ι) (r : SurfaceBoundaryRectangle (c j))
    (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ) (hφs : tsupport φ ⊆ r.ambient)
    (f : ℝ → ℝ) (hφf : ∀ y, φ (0, y) = f y)
    (w : V) (hw : ∀ i, W1p.value (w.val i) =ᵐ[(a).chartMeasure i]
      surfaceRectangleTest (c := c) j φ ∘ (c i).coordinates.symm) :
    ∀ i, ((boundaryTraceCoordinatesL (p := 2) c hc (T w) i : ℝ → ℝ) =ᵐ[
      volume.restrict (c i).innerBoundaryWindow] fun y =>
          surfaceRectangleTraceProfile (c j) f ((c i).chart.symm (surfaceBoundaryModelPoint y))) :=
  surfaceRectangleTrial_global_trace_at_exponent hc horient (by norm_num : (1 : ℝ≥0∞) < 2)
    ENNReal.ofNat_ne_top j r φ hφ hφs f hφf w hw

omit [T2Space M] [Fintype ι] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem surfaceRectangleTraceProfile_coordinate (j : ι) (f : ℝ → ℝ)
    {y : ℝ} (hy : y ∈ (c j).innerBoundaryWindow) :
    surfaceRectangleTraceProfile (c j) f ((c j).chart.symm (surfaceBoundaryModelPoint y)) = f y := by
  let d := c j
  let q := surfaceBoundaryModelPoint y
  have hb : q.val ∈ ball d.center.val (d.radius / 2) := d.mem_innerBoundaryWindow_iff.1 hy
  have hball := ball_subset_ball (half_le_self d.radius_pos.le) hb
  have ht := d.closedBall_subset_target (ball_subset_closedBall hball)
  have hxs : d.chart.symm q ∈ d.source := ⟨q, hball, rfl⟩
  rw [surfaceRectangleTraceProfile, indicator_of_mem hxs]
  have hq : d.coordinates (d.chart.symm q) = q.val := by
    change (𝓡∂ 2) (d.chart (d.chart.symm q)) = q.val
    rw [d.chart.right_inv ht]
    rfl
  have he : chartProductCoordinates q.val = (0, y) := by simp [q, surfaceBoundaryModelPoint]
  change f (chartProductCoordinates (d.coordinates (d.chart.symm q))).2 = f y
  rw [hq, he]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceRectangleTrial_global_trace
