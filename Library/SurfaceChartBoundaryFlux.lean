import SurfaceChartFluxProduct

open Filter Function MeasureTheory Set Metric TopologicalSpace TauCeti
open scoped ENNReal Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

private abbrev Plane := ℝ × ℝ

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop

omit [Fintype ι] [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
private theorem rectangleTest_chart_support {j : ι} (r : SurfaceBoundaryRectangle (c j))
    {φ : Plane → ℝ} (hφs : tsupport φ ⊆ r.ambient) :
    tsupport (φ ∘ chartProductCoordinates) ⊆ ball (c j).center.val (c j).radius := by
  intro q hq
  have hz := hφs (tsupport_comp_subset_preimage φ chartProductCoordinates.continuous hq)
  have h := r.inverse_maps_ambient hz
  rwa [ContinuousLinearEquiv.symm_apply_apply] at h

omit [Fintype ι] in
include hc in
private theorem rectangleTest_smooth (j : ι) (r : SurfaceBoundaryRectangle (c j))
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ r.ambient) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (surfaceRectangleTest (c := c) j φ) :=
  ((c j).smooth_subordinate_ambientCutoff (hc j) (hφ.comp chartProductCoordinates.contDiff)
    (rectangleTest_chart_support r hφs)).1

omit [Fintype ι] in
private theorem rectangleTest_interior (j : ι) (r : SurfaceBoundaryRectangle (c j))
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ r.interior)
    (w : V)
    (hw : ∀ i, W1p.value (w.val i) =ᵐ[(a).chartMeasure i]
      surfaceRectangleTest (c := c) j φ ∘ (c i).coordinates.symm) :
    IsSmoothInteriorSection c hc horient hpTop w := by
  have hs : tsupport φ ⊆ r.ambient := hφs.trans (r.interior_eq.symm ▸ inter_subset_left)
  have hpos (q : ChartPlane) (hq : q ∈ tsupport (φ ∘ chartProductCoordinates)) : 0 < q 0 := by
    have hz : chartProductCoordinates q ∈ r.interior :=
      hφs (tsupport_comp_subset_preimage φ chartProductCoordinates.continuous hq)
    exact hz.1.1
  obtain ⟨hf, hfc, hfi⟩ := (c j).smooth_interior_ambientExtension (hc j)
    (hφ.comp chartProductCoordinates.contDiff) (rectangleTest_chart_support r hs) hpos
  exact ⟨surfaceRectangleTest (c := c) j φ, hf, hfc, hfi, hw⟩

set_option maxHeartbeats 3100000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The actual weighted p-flux of a weak surface solution is weakly
divergence free in an interior chart rectangle. -/
theorem surfaceChartFluxVector_weak_divergence_zero
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσ₀ : ∀ x, 0 ≤ σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : V)
    (hweak : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0)
    (j : ι) (r : SurfaceBoundaryRectangle (c j)) (v : ChartPlane → Covector)
    (hv : ∀ᵐ q ∂(a).chartMeasure j, WithLp.ofLp (W1p.gradient (u.val j) q) = v q) :
    ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ r.interior →
      (∫ z in r.interior, fderiv ℝ φ z (surfaceChartFluxVector p.toReal g σ j v z)) = 0 := by
  intro φ hφ _ hφs
  have hs : tsupport φ ⊆ r.ambient := hφs.trans (r.interior_eq.symm ▸ inter_subset_left)
  obtain ⟨w, hw, hF⟩ := exists_surfaceRectangleTestLift_metricFlux hc horient hp hpTop
    g σ hσ hσ₀ ρ hρ j r u v hv φ hφ hs
  have hw₀ : T w = 0 := surfaceBoundaryTraceL_eq_zero_of_isSmoothInteriorSection
    c hc horient hpTop hp (rectangleTest_interior hc horient hpTop j r hφ hφs w hw)
  exact hF.symm.trans (hweak w hw₀)

set_option maxHeartbeats 2900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The trace of a smooth rectangle lift reads the flat boundary value
on the portion of the inner chart window occupied by the rectangle. -/
theorem surfaceRectangleTest_trace_coordinate_ae
    (j : ι) (r : SurfaceBoundaryRectangle (c j))
    (hface : r.face ⊆ (c j).innerBoundaryWindow)
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ r.ambient)
    (w : V)
    (hw : ∀ i, W1p.value (w.val i) =ᵐ[(a).chartMeasure i]
      surfaceRectangleTest (c := c) j φ ∘ (c i).coordinates.symm) :
    ∀ᵐ y ∂volume.restrict r.face,
      (boundaryTraceCoordinatesL (p := p) c hc (T w) j : ℝ → ℝ) y = φ (0, y) := by
  have hf := rectangleTest_smooth hc j r hφ hφs
  have htrace := surfaceBoundaryTraceL_eq_boundary_value_of_continuous
    c hc horient hp hpTop w hf.continuous hw j
  filter_upwards [ae_mono (Measure.restrict_mono_set volume hface) htrace,
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with y hy hy'
  rw [hy]
  let q := surfaceBoundaryModelPoint y
  have hz : (0, y) ∈ r.ambient := ⟨⟨neg_lt_zero.mpr r.R_pos, r.R_pos⟩, hy'⟩
  have he : chartProductCoordinates q.val = (0, y) := by simp [q, surfaceBoundaryModelPoint]
  have hball := r.inverse_maps_ambient hz
  rw [← he, ContinuousLinearEquiv.symm_apply_apply] at hball
  have hs : (c j).chart.symm q ∈ (c j).source := ⟨q, hball, rfl⟩
  have ht := (c j).closedBall_subset_target (ball_subset_closedBall hball)
  have hcoords : (c j).coordinates ((c j).chart.symm q) = q.val := by
    change (𝓡∂ 2) ((c j).chart ((c j).chart.symm q)) = q.val
    rw [(c j).chart.right_inv ht]
    rfl
  rw [surfaceRectangleTest, indicator_of_mem hs]
  change φ (chartProductCoordinates ((c j).coordinates ((c j).chart.symm q))) = _
  rw [hcoords, he]

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 170000 in
/-- The surface boundary functional of a weak solution is integration
against the chart's outward normal density on the flat face. -/
theorem exists_surfaceBoundaryCurrent_rectangle_pairing
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσ₀ : ∀ x, 0 ≤ σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : V) (Λ : BoundaryTraceSpace (p := p) c hc →L[ℝ] ℝ)
    (hΛ : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      ∀ w : V, Λ (T w) = (a).metricFluxIntegral part.metric part.weighted u.val w.val)
    (j : ι) (r : SurfaceBoundaryRectangle (c j)) (v : ChartPlane → Covector)
    (hv : ∀ᵐ q ∂(a).chartMeasure j, WithLp.ofLp (W1p.gradient (u.val j) q) = v q)
    (hJ : ContinuousOn (surfaceChartFluxVector p.toReal g σ j v) r.closedPositive)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ r.ambient) :
    ∃ w : V,
      (∀ i, W1p.value (w.val i) =ᵐ[(a).chartMeasure i]
        surfaceRectangleTest (c := c) j φ ∘ (c i).coordinates.symm) ∧
      Λ (T w) = -(∫ y in r.face, φ (0, y) * (surfaceChartFluxVector p.toReal g σ j v (0, y)).1) := by
  let part := surfaceWeightedPartition c hc horient g σ ρ hρ
  have hweak (w : V) (hw : T w = 0) : (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0 := by
    rw [← hΛ w, hw, map_zero]
  have hdiv := surfaceChartFluxVector_weak_divergence_zero hc horient hp hpTop g σ hσ hσ₀
    ρ hρ u hweak j r v hv
  have hφc : HasCompactSupport φ :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport φ)
      (hφs.trans (fun _ hx => ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩))
  have hs : tsupport φ ⊆ Iio r.R ×ˢ Ioo r.lo r.hi := fun _ hx =>
    ⟨(hφs hx).1.2, (hφs hx).2⟩
  have hGreen := halfRectangle_green_of_weak_divergence_zero r.R_pos r.lo_lt_hi
    (surfaceChartFluxVector p.toReal g σ j v) hJ hdiv φ hφ hφc hs
  obtain ⟨w, hw, hF⟩ := exists_surfaceRectangleTestLift_metricFlux hc horient hp hpTop
    g σ hσ hσ₀ ρ hρ j r u v hv φ hφ hφs
  exact ⟨w, hw, (hΛ w).trans (hF.trans hGreen)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceChartFluxVector_weak_divergence_zero
#print axioms PLaplaceGenus.surfaceRectangleTest_trace_coordinate_ae
#print axioms PLaplaceGenus.exists_surfaceBoundaryCurrent_rectangle_pairing
