import SurfaceHalfPlaneFrozenCost
import SurfaceRectangleGlobalTrace

open Filter Set MeasureTheory TopologicalSpace Matrix TauCeti Metric
open scoped Manifold ContDiff ENNReal ComplexConjugate Topology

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

/-- The prescribed profile in one chart, extended by zero on the whole
surface boundary, read through every fractional trace coordinate. -/
def HasSurfaceRectangleTrace (j : ι) (f : ℝ → ℝ) (w : V) : Prop :=
  ∀ i, ((boundaryTraceCoordinatesL (p := 2) c hc (T w) i : ℝ → ℝ) =ᵐ[
    volume.restrict (c i).innerBoundaryWindow] fun y =>
      surfaceRectangleTraceProfile (c j) f ((c i).chart.symm (surfaceBoundaryModelPoint y)))

/-- The surface Dirichlet infimum for a localized boundary trace. -/
def surfaceDensityRectangleInf (C : SurfaceConductivityDensity c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (j : ι) (f : ℝ → ℝ) : ℝ :=
  sInf {e | ∃ w : V, HasSurfaceRectangleTrace hc horient j f w ∧
    e = surfaceDensityFlux hc horient C ρ w.val w.val}

include hc horient in
set_option maxHeartbeats 3300000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- At any boundary chart point, the localized surface Dirichlet response
for a real compact Schwartz profile converges to the exact determinant
Fourier energy. The admissible sections have the prescribed full boundary
trace, including the zero extension away from the selected chart. -/
theorem tendsto_surfaceDensityRectangleInf_dilation
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (j : ι) (r : SurfaceBoundaryRectangle (c j)) (hface : r.face ⊆ (c j).innerBoundaryWindow)
    {y₀ : ℝ} (hy₀ : y₀ ∈ r.face)
    (η : SchwartzMap ℝ ℂ) (hηr : ∀ y, conj (η y) = η y) (R₀ : ℝ)
    (hη : ∀ y, R₀ ≤ |y| → η y = 0) :
    let A₀ := C.coeff j (chartProductCoordinates.symm (0, y₀))
    Tendsto (fun ε : ℝ => surfaceDensityRectangleInf hc horient C ρ j
        (fun y => (η (ε⁻¹ * (y - y₀))).re)) (𝓝[Ioi 0] 0)
      (𝓝 (Real.sqrt A₀.det * ∫ ξ, |ξ| * ‖angularSchwartzFourier η ξ‖ ^ (2 : ℕ))) := by
  intro A₀
  let E := Real.sqrt A₀.det * ∫ ξ, |ξ| * ‖angularSchwartzFourier η ξ‖ ^ (2 : ℕ)
  refine Metric.tendsto_nhds.2 (fun δ hδ => ?_)
  have hA : A₀.PosDef := C.posDef j _ (boundaryModelPoint_mem_coordinateClosure (c j) (hface hy₀))
  have hc₀ : 0 < A₀ 0 0 := hA.diag_pos
  let γ := angularSchwartzFourier η
  obtain ⟨R, hR, hEpr, hEdu⟩ := exists_frozen_halfPlane_costs_lt hA η R₀ hδ
  have hRp : 0 < R := (le_max_left _ _).trans_lt hR
  have hRη (y : ℝ) (hy : R ≤ |y|) : η y = 0 := hη y ((le_max_right _ _).trans (hR.le.trans hy))
  let φ₀ := halfPlaneRealPrimalTrial (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) γ R
  let J₀ := halfPlaneCutoffStreamRealCurrent (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) γ R
  have hγS := schwartz_moment_tangent γ
  have hγT := @schwartz_moment_inward (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) hc₀ γ
  have hφ₀ : ContDiff ℝ 1 φ₀ := (halfPlaneRealPrimalTrial_contDiff_gradient hc₀ γ.integrable hγS hγT R).1
  have hφK : HasCompactSupport φ₀ := halfPlaneRealPrimalTrial_hasCompactSupport hRp _ _ _ _
  have hJ₀ : ContinuousOn J₀ closedPhysicalHalfPlane :=
    continuousOn_halfPlaneCutoffStreamRealCurrent hc₀ γ.integrable hγS hγT R
  have hJK : HasCompactSupport J₀ := hasCompactSupport_halfPlaneCutoffStreamRealCurrent hRp _ _ _ _
  have hInv : ContinuousOn (fun q => (C.coeff j q)⁻¹) (c j).coordinateClosure := by
    intro q hq
    have hI : ContinuousAt Inv.inv (C.coeff j q) := by
      apply continuousAt_matrix_inv
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (C.posDef j q hq).det_pos.ne'
    exact hI.comp_continuousWithinAt (C.continuousOn j q hq)
  let P := fun (ε : ℝ) => ∫ q, rectangleTrialCovector φ₀ q ⬝ᵥ C.coeff j
    (chartProductCoordinates.symm (ε • q + (0, y₀))) *ᵥ rectangleTrialCovector φ₀ q ∂halfPlaneMeasure
  let D := fun (ε : ℝ) => ∫ q, cartesianColumn (J₀ q) ⬝ᵥ (C.coeff j
    (chartProductCoordinates.symm (ε • q + (0, y₀))))⁻¹ *ᵥ cartesianColumn (J₀ q) ∂halfPlaneMeasure
  have hP : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, P ε < E + δ := by
    have h := tendsto_surfaceChart_matrixCost_dilation r hy₀ (C.coeff j) (C.continuousOn j)
      (rectangleTrialCovector φ₀) (rectangleTrialCovector_continuous hφ₀).continuousOn
      (rectangleTrialCovector_hasCompactSupport hφK)
    exact h.eventually (gt_mem_nhds hEpr)
  have hD : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, D ε < E + δ := by
    have h := tendsto_surfaceChart_matrixCost_dilation r hy₀ (fun q => (C.coeff j q)⁻¹) hInv
      (cartesianColumn ∘ J₀) (continuous_cartesianColumn.comp_continuousOn hJ₀)
      (hJK.comp_left (g := cartesianColumn) cartesianColumn_zero)
    exact h.eventually (gt_mem_nhds hEdu)
  have hplus := eventually_exists_surfaceHalfPlanePrimalTrial hc horient C g ρ hρ j r hface
    hy₀ η hRp (fun y hy => hRη y hy.le)
  have hminus := eventually_surfaceHalfPlaneEnergy_ge_scaled_dual hc horient C g ρ hρ j r hface
    hy₀ η hηr hRp hRη
  have hz : (0, y₀) ∈ r.ambient := ⟨⟨neg_lt_zero.mpr r.R_pos, r.R_pos⟩, hy₀⟩
  have hS := eventually_boundaryModel_support_subset hφK (isOpen_Ioo.prod isOpen_Ioo) hz
  filter_upwards [hP, hD, hplus, hminus, hS] with ε hPε hDε hplusε hminusε hSε
  obtain ⟨w, hw, _, hwE⟩ := hplusε
  let f := fun y => (η (ε⁻¹ * (y - y₀))).re
  let φ := φ₀ ∘ boundaryModelPullback ε y₀
  have hφ : ContDiff ℝ 1 φ := hφ₀.comp (contDiff_boundaryModelPullback ε y₀)
  have hf (y : ℝ) : φ (0, y) = f y := by
    have hq : boundaryModelPullback ε y₀ (0, y) = (0, ε⁻¹ * (y - y₀)) := by
      ext <;> simp [boundaryModelPullback]
    change φ₀ (boundaryModelPullback ε y₀ (0, y)) = _
    rw [hq]
    exact halfPlaneRealPrimalTrial_hasTrace hRp _ _ _ η (fun y hy => hRη y hy.le) _
  have hwf : HasSurfaceRectangleTrace hc horient j f w :=
    surfaceRectangleTrial_global_trace hc horient j r φ hφ hSε f hf w hw
  let S := {e | ∃ v : V, HasSurfaceRectangleTrace hc horient j f v ∧
    e = surfaceDensityFlux hc horient C ρ v.val v.val}
  have hSmem : P ε ∈ S := ⟨w, hwf, hwE.symm⟩
  have hlower (x : ℝ) (hx : x ∈ S) : 2 * E - D ε ≤ x := by
    obtain ⟨v, hv, rfl⟩ := hx
    have hvj := ae_mono (Measure.restrict_mono_set (volume : Measure ℝ) hface) (hv j)
    have hj : (boundaryTraceCoordinatesL (p := 2) c hc (T v) j : ℝ → ℝ) =ᵐ[volume.restrict r.face] f := by
      filter_upwards [hvj, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with y hy hyf
      exact hy.trans (surfaceRectangleTraceProfile_coordinate j f (hface hyf))
    have h := hminusε v hj
    change 2 * (halfPlaneDetFactor (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) *
      ∫ ξ, |ξ| * ‖γ ξ‖ ^ (2 : ℕ)) - D ε ≤ _ at h
    rw [halfPlaneDetFactor, ← posDef_mat₂_det_formula hA] at h
    exact h
  have hle : sInf S ≤ P ε := csInf_le ⟨2 * E - D ε, hlower⟩ hSmem
  have hge : 2 * E - D ε ≤ sInf S := le_csInf ⟨_, hSmem⟩ hlower
  change dist (sInf S) E < δ
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end PLaplaceGenus

#print axioms PLaplaceGenus.tendsto_surfaceDensityRectangleInf_dilation
