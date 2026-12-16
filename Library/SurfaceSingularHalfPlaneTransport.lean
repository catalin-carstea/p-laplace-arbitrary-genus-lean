import SurfaceSingularRectanglePrimal
import SurfaceSingularRectangleLower
import SurfaceHalfPlaneResponse

open Filter Function Set MeasureTheory TopologicalSpace Matrix TauCeti Metric
open scoped Manifold ContDiff ENNReal Topology Gradient InnerProductSpace BigOperators ComplexConjugate

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
private theorem one_lt_two : (1 : ℝ≥0∞) < 2 := by norm_num
private abbrev Plane := ℝ × ℝ

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "Vp" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "V₂" => SobolevChartFamily.compatibleSubmodule (p := 2) a two_ne_top
local notation "T" => surfaceBoundaryTraceL c hc horient (p := 2) one_lt_two two_ne_top

/-- The critical-set condition and finite singular chart costs used by the
actual projected W¹² variation problem. -/
def SurfaceSingularAdmissible (part : (a).WeightedPartition) (u : Vp) (z : V₂) : Prop :=
  (∀ i, ∀ᵐ x ∂(a).chartMeasure i, W1p.gradient (u.val i) x = 0 → W1p.gradient (z.val i) x = 0) ∧
  (∀ i, Integrable ((a).singularChartDensity hpTop part u z i) ((a).chartMeasure i))

def surfaceSingularEnergy (part : (a).WeightedPartition) (u : Vp) (z : V₂) : ℝ :=
  ∑ i, ∫ x, (a).singularChartDensity hpTop part u z i x ∂(a).chartMeasure i

private theorem halfPlaneMeasure_eq_restrict :
    halfPlaneMeasure = (volume : Measure Plane).restrict positiveHalfPlane := by
  rw [halfPlaneMeasure, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  congr 1
  ext q
  simp [positiveHalfPlane]

include hc horient in
set_option maxHeartbeats 3800000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The true singular energy of the compact Fourier upper trial is exactly
the rescaled rectangle cost, with full matched fractional boundary trace
and admissibility for the projected graph. -/
theorem eventually_exists_surfaceConductivityHalfPlanePrimalTrial (hp : 1 < p.toReal) (hne₂ : p.toReal ≠ 2)
    (u : Vp) {U : Set M} (v : SurfaceNoncriticalPatch hc horient hpTop u U)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (j : ι) (r : SurfaceBoundaryRectangle (c j))
    (hU : MapsTo ((c j).coordinates.symm ∘ chartProductCoordinates.symm) r.closedPositive U)
    {y₀ : ℝ} (hy₀ : y₀ ∈ r.face)
    (η : SchwartzMap ℝ ℂ) {R : ℝ} (hR : 0 < R) (hη : ∀ y, R < |y| → η y = 0) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let A := v.coeff g σ j
    let A₀ := A (chartProductCoordinates.symm (0, y₀))
    let φ₀ := halfPlaneRealPrimalTrial (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) (angularSchwartzFourier η) R
    ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ∃ z : V₂,
      (∀ i, W1p.value (z.val i) =ᵐ[(a).chartMeasure i]
        (surfaceRectangleTest (c := c) j (φ₀ ∘ boundaryModelPullback ε y₀)) ∘ (c i).coordinates.symm) ∧
      SurfaceSingularAdmissible hc horient hpTop part u z ∧
      HasSurfaceRectangleTrace hc horient j (fun y => (η (ε⁻¹ * (y - y₀))).re) z ∧
      surfaceSingularEnergy hc horient hpTop part u z =
        ∫ q, rectangleTrialCovector φ₀ q ⬝ᵥ
          A (chartProductCoordinates.symm (ε • q + (0, y₀))) *ᵥ rectangleTrialCovector φ₀ q
          ∂halfPlaneMeasure := by
  intro part A A₀ φ₀
  have hz : (0, y₀) ∈ r.ambient := ⟨⟨neg_lt_zero.mpr r.R_pos, r.R_pos⟩, hy₀⟩
  have hyC : ((0 : ℝ), y₀) ∈ r.closedPositive := ⟨⟨le_rfl, r.R_pos.le⟩, Ioo_subset_Icc_self hy₀⟩
  have hA : A₀.PosDef := v.posDef_coeff hp g σ hσpos j _
    (r.inverse_maps_closedPositive_coordinateClosure hyC) (hU hyC)
  have hc₀ : 0 < A₀ 0 0 := hA.diag_pos
  let γ := angularSchwartzFourier η
  have hφ₀ := (halfPlaneRealPrimalTrial_contDiff_gradient hc₀ γ.integrable
    (schwartz_moment_tangent γ) (@schwartz_moment_inward (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) hc₀ γ) R).1
  have hφK := halfPlaneRealPrimalTrial_hasCompactSupport hR (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) γ
  filter_upwards [eventually_boundaryModel_support_subset hφK (isOpen_Ioo.prod isOpen_Ioo) hz,
    (eventually_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ε ∈ Ioi (0 : ℝ))]
    with ε hs hε
  have hε' : 0 < ε := hε
  let φ := φ₀ ∘ boundaryModelPullback ε y₀
  have hφ : ContDiff ℝ 1 φ := hφ₀.comp (contDiff_boundaryModelPullback ε y₀)
  obtain ⟨z, hz, hvanish, hI, hE⟩ := exists_surfaceConductivityRectangleC1Trial_energy hc horient hpTop hp hne₂
    u v g σ hσ hσpos ρ hρ j r hU φ hφ hs
  refine ⟨z, hz, ⟨hvanish, hI⟩, ?_, ?_⟩
  · refine surfaceRectangleTrial_global_trace hc horient j r φ hφ hs _ ?_ z hz
    intro y
    have hq : boundaryModelPullback ε y₀ (0, y) = (0, ε⁻¹ * (y - y₀)) := by
      ext <;> simp [boundaryModelPullback]
    change φ₀ (boundaryModelPullback ε y₀ (0, y)) = _
    rw [hq]
    exact halfPlaneRealPrimalTrial_hasTrace hR _ _ _ η hη _
  · let F := fun (q : Plane) => rectangleTrialCovector φ q ⬝ᵥ
      A (chartProductCoordinates.symm q) *ᵥ rectangleTrialCovector φ q
    have hF (q : Plane) : F (ε • q + (0, y₀)) = ε⁻¹ ^ 2 *
        (rectangleTrialCovector φ₀ q ⬝ᵥ A (chartProductCoordinates.symm (ε • q + (0, y₀))) *ᵥ
          rectangleTrialCovector φ₀ q) := by
      have hd : rectangleTrialCovector φ (ε • q + (0, y₀)) = ε⁻¹ • rectangleTrialCovector φ₀ q := by
        rw [show φ = φ₀ ∘ boundaryModelPullback ε y₀ from rfl, rectangleTrialCovector_boundaryModelPullback
          (hφ₀.differentiable one_ne_zero)]
        simp only [boundaryModelPullback, add_sub_cancel_right, smul_smul,
          inv_mul_cancel₀ hε'.ne', one_smul]
        rfl
      dsimp only [F]
      rw [hd, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul]
      ring
    calc
      _ = ∫ q, F q ∂halfPlaneMeasure := hE
      _ = ε ^ 2 * ∫ q, F (ε • q + (0, y₀)) ∂halfPlaneMeasure :=
        integral_halfPlane_dilation hε' y₀ F
      _ = _ := by simp_rw [hF, integral_const_mul]; field_simp


include hc horient in
set_option maxHeartbeats 1700000 in
theorem eventually_exists_surfaceSingularHalfPlanePrimalTrial (hp : 1 < p.toReal) (hp₂ : p.toReal < 2)
    (u : Vp) {U : Set M} (v : SurfaceNoncriticalPatch hc horient hpTop u U)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (j : ι) (r : SurfaceBoundaryRectangle (c j))
    (hU : MapsTo ((c j).coordinates.symm ∘ chartProductCoordinates.symm) r.closedPositive U)
    {y₀ : ℝ} (hy₀ : y₀ ∈ r.face)
    (η : SchwartzMap ℝ ℂ) {R : ℝ} (hR : 0 < R) (hη : ∀ y, R < |y| → η y = 0) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let A := v.coeff g σ j
    let A₀ := A (chartProductCoordinates.symm (0, y₀))
    let φ₀ := halfPlaneRealPrimalTrial (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) (angularSchwartzFourier η) R
    ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ∃ z : V₂,
      SurfaceSingularAdmissible hc horient hpTop part u z ∧
      HasSurfaceRectangleTrace hc horient j (fun y => (η (ε⁻¹ * (y - y₀))).re) z ∧
      surfaceSingularEnergy hc horient hpTop part u z =
        ∫ q, rectangleTrialCovector φ₀ q ⬝ᵥ
          A (chartProductCoordinates.symm (ε • q + (0, y₀))) *ᵥ rectangleTrialCovector φ₀ q
          ∂halfPlaneMeasure := by
  intro part A A₀ φ₀
  filter_upwards [eventually_exists_surfaceConductivityHalfPlanePrimalTrial hc horient hpTop hp
    (ne_of_lt hp₂) u v g σ hσ hσpos ρ hρ j r hU hy₀ η hR hη] with ε h
  obtain ⟨z, _, hA, hT, hE⟩ := h
  exact ⟨z, hA, hT, hE⟩

include hc horient in
set_option maxHeartbeats 4100000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Every admissible singular-graph competitor with the full rescaled
rectangle trace obeys the actual divergence-free lower trial bound. -/
theorem eventually_surfaceConductivityHalfPlaneEnergy_ge_scaled_dual (hp : 1 < p.toReal) (hne₂ : p.toReal ≠ 2)
    (u : Vp) {U : Set M} (v : SurfaceNoncriticalPatch hc horient hpTop u U)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (j : ι) (r : SurfaceBoundaryRectangle (c j)) (hface : r.face ⊆ (c j).innerBoundaryWindow)
    (hU : MapsTo ((c j).coordinates.symm ∘ chartProductCoordinates.symm) r.closedPositive U)
    {y₀ : ℝ} (hy₀ : y₀ ∈ r.face)
    (η : SchwartzMap ℝ ℂ) (hηr : ∀ y, conj (η y) = η y) {R : ℝ} (hR : 0 < R)
    (hη : ∀ y, R ≤ |y| → η y = 0) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let A := v.coeff g σ j
    let A₀ := A (chartProductCoordinates.symm (0, y₀))
    let γ := angularSchwartzFourier η
    let J₀ := halfPlaneCutoffStreamRealCurrent (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) γ R
    ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ∀ z : V₂,
      (∀ i, Integrable ((a).singularChartDensity hpTop part u z i) ((a).chartMeasure i)) →
      HasSurfaceRectangleTrace hc horient j (fun y => (η (ε⁻¹ * (y - y₀))).re) z →
      2 * (halfPlaneDetFactor (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) * ∫ ξ, |ξ| * ‖γ ξ‖ ^ (2 : ℕ)) -
        (∫ q, cartesianColumn (J₀ q) ⬝ᵥ (A
          (chartProductCoordinates.symm (ε • q + (0, y₀))))⁻¹ *ᵥ cartesianColumn (J₀ q)
            ∂halfPlaneMeasure) ≤ surfaceSingularEnergy hc horient hpTop part u z := by
  intro part A A₀ γ J₀
  have hyC : ((0 : ℝ), y₀) ∈ r.closedPositive := ⟨⟨le_rfl, r.R_pos.le⟩, Ioo_subset_Icc_self hy₀⟩
  have hA : A₀.PosDef := v.posDef_coeff hp g σ hσpos j _
    (r.inverse_maps_closedPositive_coordinateClosure hyC) (hU hyC)
  have hc₀ : 0 < A₀ 0 0 := hA.diag_pos
  have hJK : HasCompactSupport J₀ := hasCompactSupport_halfPlaneCutoffStreamRealCurrent hR _ _ _ _
  have hJC : ContinuousOn J₀ closedPhysicalHalfPlane :=
    continuousOn_halfPlaneCutoffStreamRealCurrent hc₀ γ.integrable
      (schwartz_moment_tangent γ) (schwartz_moment_inward hc₀ γ) R
  have hz : (0, y₀) ∈ r.ambient := ⟨⟨neg_lt_zero.mpr r.R_pos, r.R_pos⟩, hy₀⟩
  have hpair := eventually_surfaceMatrixDualTrial_matchesTrace hc horient A₀ hA j (hface hy₀)
    (show IsOpen r.face from isOpen_Ioo) hy₀ hface η hηr hR hη
  filter_upwards [hpair, eventually_boundaryModel_support_subset hJK (isOpen_Ioo.prod isOpen_Ioo) hz,
    (eventually_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ε ∈ Ioi (0 : ℝ))]
    with ε hpairε hs hε
  have hε' : 0 < ε := hε
  let J := fun q => chartToNormalPlane.symm
    (toNormalPlaneCurrent (boundaryModelCurrent J₀ ε y₀) (chartToNormalPlane q))
  have hJ : ContinuousOn J (c j).coordinateClosure := by
    have hmap : MapsTo chartProductCoordinates (c j).coordinateClosure closedPhysicalHalfPlane := by
      rintro _ ⟨x, _, rfl⟩
      exact ((c j).chart x).property
    have hJε : ContinuousOn (boundaryModelCurrent J₀ ε y₀) closedPhysicalHalfPlane :=
      (hJC.comp (contDiff_boundaryModelPullback ε y₀).continuous.continuousOn
        (boundaryModelPullback_maps_closed hε' y₀)).const_smul ε⁻¹
    have h := chartProductCoordinates.symm.continuous.comp_continuousOn
      (hJε.comp chartProductCoordinates.continuous.continuousOn hmap)
    simpa only [Function.comp_def, J, chartCurrent_cartesian] using h
  have hJzero (q : ChartPlane) (hq : q ∈ (c j).domain)
      (hqC : chartProductCoordinates q ∉ r.closedPositive) : J q = 0 := by
    let b := chartProductCoordinates q
    have hqS : b ∉ tsupport (J₀ ∘ boundaryModelPullback ε y₀) := by
      intro ht
      have h := hs ht
      exact hqC ⟨⟨hq.2.le, h.1.2.le⟩, Ioo_subset_Icc_self h.2⟩
    unfold J
    rw [chartCurrent_cartesian]
    have hJ0 : boundaryModelCurrent J₀ ε y₀ b = 0 := by
      change ε⁻¹ • (J₀ ∘ boundaryModelPullback ε y₀) b = 0
      rw [image_eq_zero_of_notMem_tsupport hqS, smul_zero]
    rw [hJ0, map_zero]
  intro z hzA hzT
  have hzj := ae_mono (Measure.restrict_mono_set (volume : Measure ℝ) hface) (hzT j)
  have hzj' : (boundaryTraceCoordinatesL (p := 2) c hc (T z) j : ℝ → ℝ) =ᵐ[volume.restrict r.face]
      fun y => (η (ε⁻¹ * (y - y₀))).re := by
    filter_upwards [hzj, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with y hy hyf
    exact hy.trans (surfaceRectangleTraceProfile_coordinate j _ (hface hyf))
  have hlow := (surfaceConductivityEnergy_ge_rectangle_current hc horient hpTop hp hne₂ u v g σ hσ hσpos
    ρ hρ j r hU J hJ hJzero z hzA).2
  have hcost := chartCurrent_matrixDualCost_dilation hc horient j r A J₀ hε' hs
  change (∫ q, WithLp.ofLp (J q) ⬝ᵥ (A q)⁻¹ *ᵥ WithLp.ofLp (J q)
    ∂(a).chartMeasure j) = _ at hcost
  have hpairz := hpairε z hzj'
  change (∫ q, ⟪J q, W1p.gradient (z.val j) q⟫_ℝ ∂(a).chartMeasure j) = _ at hpairz
  rw [← hcost, ← hpairz]
  exact hlow

include hc horient in
set_option maxHeartbeats 1700000 in
theorem eventually_surfaceSingularHalfPlaneEnergy_ge_scaled_dual (hp : 1 < p.toReal) (hp₂ : p.toReal < 2)
    (u : Vp) {U : Set M} (v : SurfaceNoncriticalPatch hc horient hpTop u U)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (j : ι) (r : SurfaceBoundaryRectangle (c j)) (hface : r.face ⊆ (c j).innerBoundaryWindow)
    (hU : MapsTo ((c j).coordinates.symm ∘ chartProductCoordinates.symm) r.closedPositive U)
    {y₀ : ℝ} (hy₀ : y₀ ∈ r.face)
    (η : SchwartzMap ℝ ℂ) (hηr : ∀ y, conj (η y) = η y) {R : ℝ} (hR : 0 < R)
    (hη : ∀ y, R ≤ |y| → η y = 0) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let A := v.coeff g σ j
    let A₀ := A (chartProductCoordinates.symm (0, y₀))
    let γ := angularSchwartzFourier η
    let J₀ := halfPlaneCutoffStreamRealCurrent (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) γ R
    ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ∀ z : V₂,
      SurfaceSingularAdmissible hc horient hpTop part u z →
      HasSurfaceRectangleTrace hc horient j (fun y => (η (ε⁻¹ * (y - y₀))).re) z →
      2 * (halfPlaneDetFactor (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) * ∫ ξ, |ξ| * ‖γ ξ‖ ^ (2 : ℕ)) -
        (∫ q, cartesianColumn (J₀ q) ⬝ᵥ (A
          (chartProductCoordinates.symm (ε • q + (0, y₀))))⁻¹ *ᵥ cartesianColumn (J₀ q)
            ∂halfPlaneMeasure) ≤ surfaceSingularEnergy hc horient hpTop part u z := by
  intro part A A₀ γ J₀
  filter_upwards [eventually_surfaceConductivityHalfPlaneEnergy_ge_scaled_dual hc horient hpTop hp (ne_of_lt hp₂)
    u v g σ hσ hσpos ρ hρ j r hface hU hy₀ η hηr hR hη] with ε h z hz hT
  exact h z hz.2 hT

end PLaplaceGenus

#print axioms PLaplaceGenus.eventually_exists_surfaceSingularHalfPlanePrimalTrial
#print axioms PLaplaceGenus.eventually_surfaceSingularHalfPlaneEnergy_ge_scaled_dual
