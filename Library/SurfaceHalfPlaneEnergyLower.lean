import SurfaceDensityFenchel
import SurfaceHalfPlaneMatchedTrial

open Set Filter MeasureTheory TopologicalSpace Matrix TauCeti
open scoped Manifold ContDiff ENNReal InnerProductSpace ComplexConjugate Topology

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private abbrev Plane := ℝ × ℝ

private theorem halfPlaneMeasure_eq_restrict :
    halfPlaneMeasure = (volume : Measure Plane).restrict positiveHalfPlane := by
  rw [halfPlaneMeasure, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  congr 1
  ext q
  simp [positiveHalfPlane]

def cartesianColumn (q : Plane) : Fin 2 → ℝ :=
  WithLp.ofLp (chartProductCoordinates.symm q)

/-- The chart current is the unwrapped normal-first Cartesian current. -/
theorem chartCurrent_cartesian (J : Plane → Plane) (q : ChartPlane) :
    chartToNormalPlane.symm (toNormalPlaneCurrent J (chartToNormalPlane q)) =
      chartProductCoordinates.symm (J (chartProductCoordinates q)) := rfl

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

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
private theorem coordinateClosure_maps_closedHalfPlane (d : RelativelyCompactSurfaceChart M) :
    MapsTo chartProductCoordinates d.coordinateClosure closedPhysicalHalfPlane := by
  rintro _ ⟨x, _, rfl⟩
  exact (d.chart x).property

omit [Fintype ι] in
include hc horient in
set_option maxHeartbeats 2200000 in
/-- For a compact rescaled chart current, the quadratic dual cost in
physical coordinates is exactly its cost with the dilated coefficients. -/
theorem chartCurrent_matrixDualCost_dilation
    (j : ι) (r : SurfaceBoundaryRectangle (c j)) (A : ChartPlane → Mat₂)
    (J₀ : Plane → Plane) {y₀ ε : ℝ} (hε : 0 < ε)
    (hs : tsupport (J₀ ∘ boundaryModelPullback ε y₀) ⊆ r.ambient) :
    let J := fun q => chartToNormalPlane.symm
      (toNormalPlaneCurrent (boundaryModelCurrent J₀ ε y₀) (chartToNormalPlane q))
    let D := fun q => WithLp.ofLp (J q) ⬝ᵥ (A q)⁻¹ *ᵥ WithLp.ofLp (J q)
    (∫ q, D q ∂(a).chartMeasure j) =
      ∫ q, cartesianColumn (J₀ q) ⬝ᵥ (A
        (chartProductCoordinates.symm (ε • q + (0, y₀))))⁻¹ *ᵥ cartesianColumn (J₀ q)
        ∂halfPlaneMeasure := by
  intro J D
  let e := chartProductCoordinates
  let F := fun z : Plane => D (e.symm z)
  let S : Set ChartPlane := e ⁻¹' r.interior
  have hS : S ⊆ ((a).domain j : Set ChartPlane) := r.preimage_interior_subset
  have hZ (z : Plane) (hzH : z ∈ positiveHalfPlane) (hzI : z ∉ r.interior) : F z = 0 := by
    have hz : z ∉ tsupport (J₀ ∘ boundaryModelPullback ε y₀) := fun h => hzI (by
      rw [r.interior_eq]
      exact ⟨hs h, hzH⟩)
    have h0 : boundaryModelCurrent J₀ ε y₀ z = 0 := by
      change ε⁻¹ • (J₀ ∘ boundaryModelPullback ε y₀) z = 0
      rw [image_eq_zero_of_notMem_tsupport hz, smul_zero]
    unfold F D J
    rw [chartCurrent_cartesian, ContinuousLinearEquiv.apply_symm_apply, h0, map_zero]
    simp
  have hD : ∀ᵐ q ∂(a).chartMeasure j, q ∉ S → D q = 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ChartPlane))
      (c j).domain.isOpen.measurableSet] with q hq hqS
    have h := hZ (e q) hq.2 hqS
    simpa only [F, ContinuousLinearEquiv.symm_apply_apply] using h
  have hmp : MeasurePreserving (e : ChartPlane → Plane) (volume.restrict S) (volume.restrict r.interior) :=
    measurePreserving_chartProductCoordinates.restrict_preimage (measurableSet_Ioo.prod measurableSet_Ioo)
  have hI : (∫ z in r.interior, F z) = ∫ z, F z ∂halfPlaneMeasure := by
    have hw := setIntegral_eq_integral_of_ae_compl_eq_zero (μ := halfPlaneMeasure)
      (s := r.interior) (f := F) ?_
    · rw [halfPlaneMeasure_eq_restrict, Measure.restrict_restrict_of_subset (by
        rw [r.interior_eq]; exact inter_subset_right)] at hw
      rw [halfPlaneMeasure_eq_restrict]
      exact hw
    · rw [halfPlaneMeasure_eq_restrict]
      filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane))
        (measurableSet_lt measurable_const measurable_fst : MeasurableSet positiveHalfPlane)] with z hz
      exact hZ z hz
  have hF (q : Plane) : F (ε • q + (0, y₀)) = ε⁻¹ ^ 2 *
      (cartesianColumn (J₀ q) ⬝ᵥ (A (e.symm (ε • q + (0, y₀))))⁻¹ *ᵥ
        cartesianColumn (J₀ q)) := by
    let z := ε • q + (0, y₀)
    have hp : boundaryModelPullback ε y₀ z = q := by
      change ε⁻¹ • ((ε • q + (0, y₀)) - (0, y₀)) = q
      rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
    unfold F D J
    rw [chartCurrent_cartesian, ContinuousLinearEquiv.apply_symm_apply]
    let Z := WithLp.ofLp (e.symm (ε⁻¹ • J₀ (boundaryModelPullback ε y₀ z)))
    change Z ⬝ᵥ (A (e.symm z))⁻¹ *ᵥ Z = _
    dsimp only [Z]
    rw [hp, map_smul, WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul, cartesianColumn, e]
    ring
  calc
    _ = ∫ q in S, D q ∂(a).chartMeasure j := (setIntegral_eq_integral_of_ae_compl_eq_zero hD).symm
    _ = ∫ q in S, D q := by
      rw [SobolevChartFamily.chartMeasure, Measure.restrict_restrict_of_subset hS]
    _ = ∫ z in r.interior, F z := by
      have he := hmp.integral_comp e.toHomeomorph.measurableEmbedding F
      simpa only [Function.comp_def, F, ContinuousLinearEquiv.symm_apply_apply] using he
    _ = ∫ z, F z ∂halfPlaneMeasure := hI
    _ = ε ^ 2 * ∫ q, F (ε • q + (0, y₀)) ∂halfPlaneMeasure :=
      integral_halfPlane_dilation hε y₀ F
    _ = _ := by simp_rw [hF, integral_const_mul]; field_simp
                rfl

omit [Fintype ι] in
include hc horient in
theorem chartCurrent_dualCost_dilation
    (C : SurfaceConductivityDensity c) (j : ι) (r : SurfaceBoundaryRectangle (c j))
    (J₀ : Plane → Plane) {y₀ ε : ℝ} (hε : 0 < ε)
    (hs : tsupport (J₀ ∘ boundaryModelPullback ε y₀) ⊆ r.ambient) :
    let J := fun q => chartToNormalPlane.symm
      (toNormalPlaneCurrent (boundaryModelCurrent J₀ ε y₀) (chartToNormalPlane q))
    let D := fun q => WithLp.ofLp (J q) ⬝ᵥ (C.coeff j q)⁻¹ *ᵥ WithLp.ofLp (J q)
    (∫ q, D q ∂(a).chartMeasure j) =
      ∫ q, cartesianColumn (J₀ q) ⬝ᵥ (C.coeff j
        (chartProductCoordinates.symm (ε • q + (0, y₀))))⁻¹ *ᵥ cartesianColumn (J₀ q)
        ∂halfPlaneMeasure :=
  chartCurrent_matrixDualCost_dilation hc horient j r (C.coeff j) J₀ hε hs

include hc horient in
set_option maxHeartbeats 2700000 in
/-- Exact lower bound against the localized trace for all compatible
Sobolev competitors, with a variable inverse density in the scaled chart. -/
theorem eventually_surfaceHalfPlaneEnergy_ge_scaled_dual
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (j : ι) (r : SurfaceBoundaryRectangle (c j)) (hface : r.face ⊆ (c j).innerBoundaryWindow)
    {y₀ : ℝ} (hy₀ : y₀ ∈ r.face)
    (η : SchwartzMap ℝ ℂ) (hηr : ∀ y, conj (η y) = η y) {R : ℝ} (hR : 0 < R)
    (hη : ∀ y, R ≤ |y| → η y = 0) :
    let A₀ := C.coeff j (chartProductCoordinates.symm (0, y₀))
    let γ := angularSchwartzFourier η
    let J₀ := halfPlaneCutoffStreamRealCurrent (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) γ R
    ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ∀ w : V,
      ((boundaryTraceCoordinatesL (p := 2) c hc (T w) j : ℝ → ℝ) =ᵐ[volume.restrict r.face]
        fun y => (η (ε⁻¹ * (y - y₀))).re) →
      2 * (halfPlaneDetFactor (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) * ∫ ξ, |ξ| * ‖γ ξ‖ ^ (2 : ℕ)) -
        (∫ q, cartesianColumn (J₀ q) ⬝ᵥ (C.coeff j
          (chartProductCoordinates.symm (ε • q + (0, y₀))))⁻¹ *ᵥ cartesianColumn (J₀ q)
            ∂halfPlaneMeasure) ≤ surfaceDensityFlux hc horient C ρ w.val w.val := by
  intro A₀ γ J₀
  have hA : A₀.PosDef := C.posDef j _ (boundaryModelPoint_mem_coordinateClosure (c j) (hface hy₀))
  have hc₀ : 0 < A₀ 0 0 := hA.diag_pos
  have hcompact : HasCompactSupport J₀ := hasCompactSupport_halfPlaneCutoffStreamRealCurrent hR _ _ _ _
  have hJC : ContinuousOn J₀ closedPhysicalHalfPlane :=
    continuousOn_halfPlaneCutoffStreamRealCurrent hc₀ γ.integrable
      (schwartz_moment_tangent γ) (schwartz_moment_inward hc₀ γ) R
  have hz : (0, y₀) ∈ r.ambient := ⟨⟨neg_lt_zero.mpr r.R_pos, r.R_pos⟩, hy₀⟩
  have hO : IsOpen r.ambient := isOpen_Ioo.prod isOpen_Ioo
  have hfaceO : IsOpen r.face := isOpen_Ioo
  have hpair := eventually_surfaceHalfPlaneDualTrial_matchesTrace hc horient C j (hface hy₀)
    hfaceO hy₀ hface η hηr hR hη
  filter_upwards [hpair, eventually_boundaryModel_support_subset hcompact hO hz,
    (eventually_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ε ∈ Ioi (0 : ℝ))]
    with ε hpairε hs hε
  have hε' : 0 < ε := hε
  let J := fun q => chartToNormalPlane.symm
    (toNormalPlaneCurrent (boundaryModelCurrent J₀ ε y₀) (chartToNormalPlane q))
  have hJ : ContinuousOn J (c j).coordinateClosure := by
    have hJε : ContinuousOn (boundaryModelCurrent J₀ ε y₀) closedPhysicalHalfPlane := by
      exact (hJC.comp (contDiff_boundaryModelPullback ε y₀).continuous.continuousOn
        (boundaryModelPullback_maps_closed hε' y₀)).const_smul ε⁻¹
    have h := chartProductCoordinates.symm.continuous.comp_continuousOn
      (hJε.comp chartProductCoordinates.continuous.continuousOn (coordinateClosure_maps_closedHalfPlane (c j)))
    simpa only [Function.comp_def, J, chartCurrent_cartesian] using h
  intro w hw
  have hlo := (surfaceDensityFlux_ge_chart_current hc horient C g ρ hρ j J hJ w).2
  have hcost := chartCurrent_dualCost_dilation hc horient C j r J₀ hε' hs
  change (∫ q, WithLp.ofLp (J q) ⬝ᵥ (C.coeff j q)⁻¹ *ᵥ WithLp.ofLp (J q)
    ∂(a).chartMeasure j) = _ at hcost
  have hpw := hpairε w hw
  change (∫ q, ⟪J q, W1p.gradient (w.val j) q⟫_ℝ ∂(a).chartMeasure j) = _ at hpw
  rw [← hcost, ← hpw]
  exact hlo

end PLaplaceGenus

#print axioms PLaplaceGenus.eventually_surfaceHalfPlaneEnergy_ge_scaled_dual
