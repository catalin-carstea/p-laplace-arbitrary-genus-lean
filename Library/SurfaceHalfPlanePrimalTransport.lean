import BoundaryDilationPlacement
import BoundaryHalfPlanePrimalTrial

open Filter Function Set MeasureTheory TopologicalSpace TauCeti Matrix Metric
open scoped Manifold ContDiff ENNReal NNReal BigOperators Topology Gradient Pointwise

noncomputable section

namespace PLaplaceGenus

private abbrev Plane := ℝ × ℝ

private theorem halfPlaneMeasure_eq_restrict :
    halfPlaneMeasure = (volume : Measure Plane).restrict positiveHalfPlane := by
  have he : positiveHalfPlane = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    ext q
    simp [positiveHalfPlane]
  rw [he, halfPlaneMeasure, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]

/-- Two-dimensional half-plane change of variables with a tangential center. -/
theorem integral_halfPlane_dilation {ε : ℝ} (hε : 0 < ε) (y₀ : ℝ) (F : Plane → ℝ) :
    (∫ q, F q ∂halfPlaneMeasure) =
      ε ^ 2 * ∫ q, F (ε • q + (0, y₀)) ∂halfPlaneMeasure := by
  let z₀ : Plane := (0, y₀)
  have htr : (fun q : Plane => q + z₀) ⁻¹' positiveHalfPlane = positiveHalfPlane := by
    ext q
    simp [positiveHalfPlane, z₀]
  have hmp : MeasurePreserving (fun q : Plane => q + z₀)
      ((volume : Measure Plane).restrict positiveHalfPlane) (volume.restrict positiveHalfPlane) := by
    have hp : MeasurableSet positiveHalfPlane := measurableSet_lt measurable_const measurable_fst
    have h := (measurePreserving_add_right (volume : Measure Plane) z₀).restrict_preimage hp
    rwa [htr] at h
  have htrI := hmp.integral_comp (MeasurableEquiv.addRight z₀).measurableEmbedding F
  have hset : ε • positiveHalfPlane = positiveHalfPlane := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      change 0 < ε * x.1
      exact mul_pos hε hx
    · intro hq
      refine ⟨ε⁻¹ • q, ?_, ?_⟩
      · change 0 < ε⁻¹ * q.1
        exact mul_pos (inv_pos.mpr hε) hq
      · change ε • (ε⁻¹ • q) = q
        rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  have hScale := Measure.setIntegral_comp_smul_of_pos (volume : Measure Plane)
    (fun q => F (q + z₀)) positiveHalfPlane hε
  rw [hset, htrI] at hScale
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Module.finrank_prod]
  rw [hdim, smul_eq_mul] at hScale
  rw [halfPlaneMeasure_eq_restrict, hScale]
  field_simp

private theorem rectangleTrialCovector_dilation_eval {φ : Plane → ℝ}
    (hφ : Differentiable ℝ φ) {ε : ℝ} (hε : 0 < ε) (y₀ : ℝ) (z : Plane) :
    rectangleTrialCovector (φ ∘ boundaryModelPullback ε y₀) (ε • z + (0, y₀)) =
      ε⁻¹ • rectangleTrialCovector φ z := by
  rw [rectangleTrialCovector_boundaryModelPullback hφ]
  rw [boundaryModelPullback, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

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

include hc horient in
set_option maxHeartbeats 2700000 in
/-- Actual rescaled Fourier primal trial transported into the Sobolev atlas.
The scale factor cancels in the exact density energy, leaving coefficients
read at the dilated physical points. -/
theorem eventually_exists_surfaceHalfPlanePrimalTrial
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (j : ι) (r : SurfaceBoundaryRectangle (c j)) (hface : r.face ⊆ (c j).innerBoundaryWindow)
    {y₀ : ℝ} (hy₀ : y₀ ∈ r.face)
    (η : SchwartzMap ℝ ℂ) {R : ℝ} (hR : 0 < R) (hη : ∀ y, R < |y| → η y = 0) :
    let q₀ := chartProductCoordinates.symm (0, y₀)
    let A₀ := C.coeff j q₀
    let φ₀ := halfPlaneRealPrimalTrial (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) (angularSchwartzFourier η) R
    ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0,
      ∃ w : V,
        (∀ i, W1p.value (w.val i) =ᵐ[(a).chartMeasure i]
          (surfaceRectangleTest (c := c) j (φ₀ ∘ boundaryModelPullback ε y₀)) ∘ (c i).coordinates.symm) ∧
        ((boundaryTraceCoordinatesL (p := 2) c hc (T w) j : ℝ → ℝ) =ᵐ[volume.restrict r.face]
          fun y => (η (ε⁻¹ * (y - y₀))).re) ∧
        surfaceDensityFlux hc horient C ρ w.val w.val =
          ∫ q : Plane, rectangleTrialCovector φ₀ q ⬝ᵥ C.coeff j
            (chartProductCoordinates.symm (ε • q + (0, y₀))) *ᵥ rectangleTrialCovector φ₀ q
            ∂halfPlaneMeasure := by
  intro q₀ A₀ φ₀
  have hz : (0, y₀) ∈ r.ambient := ⟨⟨neg_lt_zero.mpr r.R_pos, r.R_pos⟩, hy₀⟩
  have hq₀c : q₀ ∈ (c j).coordinateClosure := by
    let y := surfaceBoundaryModelPoint y₀
    have he : chartProductCoordinates y.val = (0, y₀) := by simp [y, surfaceBoundaryModelPoint]
    have hball := r.inverse_maps_ambient hz
    rw [← he, ContinuousLinearEquiv.symm_apply_apply] at hball
    have hs : (c j).chart.symm y ∈ (c j).source := ⟨y, hball, rfl⟩
    have ht := (c j).closedBall_subset_target (ball_subset_closedBall hball)
    refine ⟨(c j).chart.symm y, subset_closure hs, ?_⟩
    change (𝓡∂ 2) ((c j).chart ((c j).chart.symm y)) = q₀
    rw [(c j).chart.right_inv ht]
    exact (chartProductCoordinates.symm_apply_apply y.val).symm.trans (congrArg chartProductCoordinates.symm he)
  have hA : A₀.PosDef := C.posDef j q₀ hq₀c
  have hc₀ : 0 < A₀ 0 0 := hA.diag_pos
  let γ := angularSchwartzFourier η
  have hφ₀ := (halfPlaneRealPrimalTrial_contDiff_gradient hc₀ γ.integrable
    (schwartz_moment_tangent γ) (@schwartz_moment_inward (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) hc₀ γ) R).1
  have hφ₀c := halfPlaneRealPrimalTrial_hasCompactSupport hR (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) γ
  have hU : IsOpen r.ambient := isOpen_Ioo.prod isOpen_Ioo
  have hpos : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ε ∈ Ioi (0 : ℝ) := eventually_mem_nhdsWithin
  filter_upwards [eventually_boundaryModel_support_subset hφ₀c hU hz, hpos] with ε hε hεpos
  have hεpos' : 0 < ε := hεpos
  let φ := φ₀ ∘ boundaryModelPullback ε y₀
  have hφ : ContDiff ℝ 1 φ := hφ₀.comp (contDiff_boundaryModelPullback ε y₀)
  obtain ⟨w, hw, ht, hE⟩ := exists_surfaceRectangleC1Trial_densityEnergy hc horient C g ρ hρ j r hface φ hφ hε
  refine ⟨w, hw, ?_, ?_⟩
  · filter_upwards [ht] with y hy
    rw [hy]
    change φ₀ (ε⁻¹ • (((0 : ℝ), y) - (0, y₀))) = _
    have htail : ε⁻¹ • (((0 : ℝ), y) - (0, y₀)) = (0, ε⁻¹ * (y - y₀)) := by
      ext <;> simp
    rw [htail]
    exact halfPlaneRealPrimalTrial_hasTrace hR (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) η hη _
  · let F := fun z : Plane => rectangleTrialCovector φ z ⬝ᵥ
      C.coeff j (chartProductCoordinates.symm z) *ᵥ rectangleTrialCovector φ z
    have hFzero : ∀ᵐ z ∂halfPlaneMeasure, z ∉ r.interior → F z = 0 := by
      rw [halfPlaneMeasure_eq_restrict]
      filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane))
        (measurableSet_lt measurable_const measurable_fst)] with z hz hzr
      have hn : z ∉ tsupport φ := fun hz' => hzr (r.interior_eq ▸ ⟨hε hz', hz⟩)
      simp [F, rectangleTrialCovector, fderiv_of_notMem_tsupport ℝ hn, dotProduct, Fin.sum_univ_two]
    have hI : (∫ z in r.interior, F z) = ∫ z, F z ∂halfPlaneMeasure := by
      have h := setIntegral_eq_integral_of_ae_compl_eq_zero hFzero
      rw [halfPlaneMeasure_eq_restrict, Measure.restrict_restrict_of_subset (by
        rw [r.interior_eq]; exact inter_subset_right)] at h
      simpa only [halfPlaneMeasure_eq_restrict] using h
    have hF (q : Plane) : F (ε • q + (0, y₀)) = ε⁻¹ ^ 2 *
        (rectangleTrialCovector φ₀ q ⬝ᵥ C.coeff j
          (chartProductCoordinates.symm (ε • q + (0, y₀))) *ᵥ rectangleTrialCovector φ₀ q) := by
      have hd : rectangleTrialCovector φ (ε • q + (0, y₀)) = ε⁻¹ • rectangleTrialCovector φ₀ q :=
        rectangleTrialCovector_dilation_eval (hφ₀.differentiable one_ne_zero) hεpos' y₀ q
      dsimp only [F]
      rw [hd, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul]
      ring
    change surfaceDensityFlux hc horient C ρ w.val w.val = _
    calc
      _ = ∫ z in r.interior, F z := hE
      _ = ∫ z, F z ∂halfPlaneMeasure := hI
      _ = ε ^ 2 * ∫ q, F (ε • q + (0, y₀)) ∂halfPlaneMeasure :=
        integral_halfPlane_dilation hεpos' y₀ F
      _ = _ := by simp_rw [hF, integral_const_mul]; field_simp

end PLaplaceGenus

#print axioms PLaplaceGenus.integral_halfPlane_dilation
#print axioms PLaplaceGenus.eventually_exists_surfaceHalfPlanePrimalTrial
