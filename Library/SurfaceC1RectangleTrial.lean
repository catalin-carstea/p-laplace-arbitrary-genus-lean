import SurfaceC1AtlasAssembly
import SurfaceQuadraticDensity
import SurfaceChartBoundaryFlux

open Filter Function Set MeasureTheory TopologicalSpace TauCeti Matrix Metric
open scoped Manifold ContDiff ENNReal NNReal BigOperators Topology Gradient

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

def rectangleTrialCovector (φ : Plane → ℝ) (z : Plane) : Covector :=
  ![fderiv ℝ φ z (1, 0), fderiv ℝ φ z (0, 1)]

theorem rectangleTrialCovector_read {φ : Plane → ℝ} (hφ : Differentiable ℝ φ) (x : ChartPlane) :
    (fun i => fderiv ℝ (φ ∘ chartProductCoordinates) x (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      rectangleTrialCovector φ (chartProductCoordinates x) := by
  have hderiv := ((hφ (chartProductCoordinates x)).hasFDerivAt.comp x
    chartProductCoordinates.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [hderiv]
  funext i
  fin_cases i <;> simp [rectangleTrialCovector, EuclideanSpace.basisFun_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

include hc horient in
set_option maxHeartbeats 3900000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Transport a compact C¹ trial in a boundary rectangle to the surface
Sobolev atlas. The conductivity cost is a single unweighted Cartesian
rectangle integral, and the face trace is exactly that of the physical trial. -/
theorem exists_surfaceRectangleC1Trial_densityEnergy
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (j : ι) (r : SurfaceBoundaryRectangle (c j)) (hface : r.face ⊆ (c j).innerBoundaryWindow)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ) (hφs : tsupport φ ⊆ r.ambient) :
    let f := surfaceRectangleTest (c := c) j φ
    ∃ w : V,
      (∀ i, W1p.value (w.val i) =ᵐ[(a).chartMeasure i] f ∘ (c i).coordinates.symm) ∧
      ((boundaryTraceCoordinatesL (p := 2) c hc (T w) j : ℝ → ℝ) =ᵐ[volume.restrict r.face]
        fun y => φ (0, y)) ∧
      surfaceDensityFlux hc horient C ρ w.val w.val =
        ∫ z in r.interior, rectangleTrialCovector φ z ⬝ᵥ
          C.coeff j (chartProductCoordinates.symm z) *ᵥ rectangleTrialCovector φ z := by
  intro f
  let e := chartProductCoordinates
  let ψ := φ ∘ e
  have hψ : ContDiff ℝ 1 ψ := hφ.comp e.contDiff
  have hψs : tsupport ψ ⊆ ball (c j).center.val (c j).radius := by
    intro q hq
    have hz : e q ∈ r.ambient := hφs (tsupport_comp_subset_preimage φ e.continuous hq)
    have h := r.inverse_maps_ambient hz
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h
  obtain ⟨hf', hfs'⟩ := (c j).contMDiffOne_subordinate_ambientCutoff (hc j) hψ hψs
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f := hf'
  have hfs : tsupport f ⊆ (c j).source := hfs'
  obtain ⟨w, hw, _⟩ := existsUnique_contMDiffOneAtlasSection c hc horient (p := 2) (by simp) hf
  refine ⟨w, hw, ?_, ?_⟩
  · have htrace := surfaceBoundaryTraceL_eq_boundary_value_of_continuous
      c hc horient (by norm_num : (1 : ℝ≥0∞) < 2) (by simp) w hf.continuous hw j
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
    change surfaceRectangleTest (c := c) j φ ((c j).chart.symm q) = _
    rw [surfaceRectangleTest, indicator_of_mem hs]
    change φ (chartProductCoordinates ((c j).coordinates ((c j).chart.symm q))) = _
    rw [hcoords, he]
  · obtain ⟨σ, hσC, hσP, hσcoord⟩ := exists_surfaceDensityWeight hc horient C ρ hρ
    let g' := C.realizingMetric hc horient g
    have hsupport := contMDiffOneAtlasSection_gradient_supported_in_chart hc horient (by simp) j hf hfs w hw
    rw [← surfaceDensityFlux_eq_quadraticMetricFlux hc horient C g hσcoord ρ w.val w.val]
    change (a).metricFluxIntegral (surfaceWeightedPartition c hc horient g' σ ρ hρ).metric
      (surfaceWeightedPartition c hc horient g' σ ρ hρ).weighted w.val w.val = _
    rw [surface_metricFlux_eq_single_chart_of_gradient_supported hc horient (p := 2)
      (by norm_num) (by simp) g' σ hσC (fun x => (hσP x).le) ρ hρ w w j hsupport]
    have hval (q : ChartPlane) (hq : q ∈ (c j).domain) : f ((c j).coordinates.symm q) = ψ q := by
      change q ∈ ((c j).domain : Set ChartPlane) at hq
      rw [← (c j).coordinates_image_source_interior (hc j)] at hq
      obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hq
      have hxs : x ∈ (c j).coordinates.source := by
        simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c j).source_subset hx
      rw [(c j).coordinates.left_inv hxs]
      exact indicator_of_mem hx _
    have hderiv (q : ChartPlane) (hq : q ∈ (c j).domain) :
        surfaceChartDifferential f (c j) q = fderiv ℝ ψ q := by
      have heq : f ∘ (c j).coordinates.symm =ᶠ[𝓝 q] ψ := by
        filter_upwards [(c j).domain.isOpen.mem_nhds hq] with y hy
        exact hval y hy
      rw [← (c j).fderiv_c1_coordinateWeight_eq_surfaceChartDifferential (hc j) hf hq, heq.fderiv_eq]
    let S : Set ChartPlane := e ⁻¹' r.interior
    have hSle : S ⊆ ((a).domain j : Set ChartPlane) := r.preimage_interior_subset
    let F := fun q : ChartPlane => rectangleTrialCovector φ (e q) ⬝ᵥ
        C.coeff j (e.symm (e q)) *ᵥ rectangleTrialCovector φ (e q)
    have heq : (fun q => σ ((c j).coordinates.symm q) * fluxPair (2 : ℝ≥0∞).toReal (g'.coeff j q)
        (WithLp.ofLp (W1p.gradient (w.val j) q)) (WithLp.ofLp (W1p.gradient (w.val j) q))) =ᵐ[(a).chartMeasure j] F := by
      filter_upwards [gradient_contMDiffOneAtlasSection_ae c hc horient (by simp) hf w hw j,
        ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c j).domain.isOpen.measurableSet]
        with q hq hqd
      have hco : surfaceChartCovector f (c j) q = rectangleTrialCovector φ (e q) := by
        change (fun i => surfaceChartDifferential f (c j) q (EuclideanSpace.basisFun (Fin 2) ℝ i)) = _
        rw [hderiv q hqd, rectangleTrialCovector_read (hφ.differentiable one_ne_zero)]
      have hq' := (c j).domain_subset_coordinateClosure (hc j) hqd
      rw [hq, hco, hσcoord j q hqd]
      change Real.sqrt (C.coeff j q).det * fluxPair (2 : ℝ≥0∞).toReal
        (linearDensityMetric (g.coeff j q) (C.coeff j q)) _ _ = _
      norm_num only [ENNReal.toReal_ofNat]
      rw [weighted_fluxPair_two_linearDensityMetric (g.posDef j q hq') (C.posDef j q hq')]
      simp only [F, ContinuousLinearEquiv.symm_apply_apply]
    have hFzero : ∀ᵐ q ∂(a).chartMeasure j, q ∉ S → F q = 0 := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ChartPlane))
        (c j).domain.isOpen.measurableSet] with q hq hn
      have hpq : 0 < (e q).1 := hq.2
      have hz : e q ∉ tsupport φ := by
        intro hs
        apply hn
        change e q ∈ r.interior
        rw [r.interior_eq]
        exact ⟨hφs hs, hpq⟩
      simp only [F, rectangleTrialCovector, fderiv_of_notMem_tsupport ℝ hz, _root_.zero_apply]
      simp [dotProduct, Fin.sum_univ_two]
    have hmp : MeasurePreserving (e : ChartPlane → Plane) (volume.restrict S) (volume.restrict r.interior) :=
      measurePreserving_chartProductCoordinates.restrict_preimage (measurableSet_Ioo.prod measurableSet_Ioo)
    have hemb : MeasurableEmbedding (e : ChartPlane → Plane) := e.toHomeomorph.measurableEmbedding
    calc
      _ = ∫ q, F q ∂(a).chartMeasure j := integral_congr_ae heq
      _ = ∫ q in S, F q ∂(a).chartMeasure j :=
        (setIntegral_eq_integral_of_ae_compl_eq_zero hFzero).symm
      _ = ∫ q in S, F q := by
        rw [SobolevChartFamily.chartMeasure, Measure.restrict_restrict_of_subset hSle]
      _ = _ := hmp.integral_comp hemb (fun z : Plane =>
        rectangleTrialCovector φ z ⬝ᵥ C.coeff j (chartProductCoordinates.symm z) *ᵥ
          rectangleTrialCovector φ z)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceRectangleC1Trial_densityEnergy
