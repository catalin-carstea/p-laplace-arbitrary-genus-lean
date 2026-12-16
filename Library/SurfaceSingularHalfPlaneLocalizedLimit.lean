import SurfaceSingularHalfPlaneTransport
import SurfaceSingularQuadraticProjection

open Filter Function Set MeasureTheory TopologicalSpace Matrix TauCeti Metric
open scoped Manifold ContDiff ENNReal Topology Gradient BigOperators ComplexConjugate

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

/-- The infimum in the true singular variation fiber, with the whole
boundary trace obtained by extending a rectangle profile by zero. -/
def surfaceSingularRectangleInf (part : (a).WeightedPartition) (u : Vp)
    (j : ι) (f : ℝ → ℝ) : ℝ :=
  sInf {e | ∃ z : V₂, SurfaceSingularAdmissible hc horient hpTop part u z ∧
    HasSurfaceRectangleTrace hc horient j f z ∧ e = surfaceSingularEnergy hc horient hpTop part u z}

include hc horient in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The localized singular response converges to the frozen determinant
at a noncritical boundary point. The graph critical-set constraint and
integrability are retained over the entire surface. -/
theorem tendsto_surfaceSingularRectangleInf_dilation (hp : 1 < p.toReal) (hp₂ : p.toReal < 2)
    (u : Vp) {U : Set M} (v : SurfaceNoncriticalPatch hc horient hpTop u U)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (j : ι) (r : SurfaceBoundaryRectangle (c j)) (hface : r.face ⊆ (c j).innerBoundaryWindow)
    (hU : MapsTo ((c j).coordinates.symm ∘ chartProductCoordinates.symm) r.closedPositive U)
    {y₀ : ℝ} (hy₀ : y₀ ∈ r.face)
    (η : SchwartzMap ℝ ℂ) (hηr : ∀ y, conj (η y) = η y) (R₀ : ℝ)
    (hη : ∀ y, R₀ ≤ |y| → η y = 0) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let A₀ := v.coeff g σ j (chartProductCoordinates.symm (0, y₀))
    Tendsto (fun ε : ℝ => surfaceSingularRectangleInf hc horient hpTop part u j
        (fun y => (η (ε⁻¹ * (y - y₀))).re)) (𝓝[Ioi 0] 0)
      (𝓝 (Real.sqrt A₀.det * ∫ ξ, |ξ| * ‖angularSchwartzFourier η ξ‖ ^ (2 : ℕ))) := by
  intro part A₀
  let E := Real.sqrt A₀.det * ∫ ξ, |ξ| * ‖angularSchwartzFourier η ξ‖ ^ (2 : ℕ)
  refine Metric.tendsto_nhds.2 (fun δ hδ => ?_)
  have hyC : ((0 : ℝ), y₀) ∈ r.closedPositive := ⟨⟨le_rfl, r.R_pos.le⟩, Ioo_subset_Icc_self hy₀⟩
  have hA₀ : A₀.PosDef := v.posDef_coeff hp g σ hσpos j _
    (r.inverse_maps_closedPositive_coordinateClosure hyC) (hU hyC)
  have hc₀ : 0 < A₀ 0 0 := hA₀.diag_pos
  let A := v.coeff g σ j
  let γ := angularSchwartzFourier η
  obtain ⟨R, hR, hEpr, hEdu⟩ := exists_frozen_halfPlane_costs_lt hA₀ η R₀ hδ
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
  let e := chartProductCoordinates
  have hRect : MapsTo e.symm r.closedPositive ((c j).coordinateClosure ∩ (c j).coordinates.symm ⁻¹' U) :=
    fun q hq => ⟨r.inverse_maps_closedPositive_coordinateClosure hq, hU hq⟩
  have hA : ContinuousOn (A ∘ e.symm) r.closedPositive :=
    (v.continuousOn_coeff g σ hσ j).comp e.symm.continuous.continuousOn hRect
  have hInv : ContinuousOn ((fun q => (A q)⁻¹) ∘ e.symm) r.closedPositive :=
    (v.continuousOn_inv_coeff hp g σ hσ hσpos j).comp e.symm.continuous.continuousOn hRect
  let P := fun (ε : ℝ) => ∫ q, rectangleTrialCovector φ₀ q ⬝ᵥ A
    (e.symm (ε • q + (0, y₀))) *ᵥ rectangleTrialCovector φ₀ q ∂halfPlaneMeasure
  let D := fun (ε : ℝ) => ∫ q, cartesianColumn (J₀ q) ⬝ᵥ (A
    (e.symm (ε • q + (0, y₀))))⁻¹ *ᵥ cartesianColumn (J₀ q) ∂halfPlaneMeasure
  have hP : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, P ε < E + δ := by
    have h := tendsto_surfaceChart_matrixCost_dilation_of_closedPositive r hy₀ A hA
      (rectangleTrialCovector φ₀) (rectangleTrialCovector_continuous hφ₀).continuousOn
      (rectangleTrialCovector_hasCompactSupport hφK)
    exact h.eventually (gt_mem_nhds hEpr)
  have hD : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, D ε < E + δ := by
    have h := tendsto_surfaceChart_matrixCost_dilation_of_closedPositive r hy₀ (fun q => (A q)⁻¹) hInv
      (cartesianColumn ∘ J₀) (continuous_cartesianColumn.comp_continuousOn hJ₀)
      (hJK.comp_left (g := cartesianColumn) cartesianColumn_zero)
    exact h.eventually (gt_mem_nhds hEdu)
  have hplus := eventually_exists_surfaceSingularHalfPlanePrimalTrial hc horient hpTop hp hp₂
    u v g σ hσ hσpos ρ hρ j r hU hy₀ η hRp (fun y hy => hRη y hy.le)
  have hminus := eventually_surfaceSingularHalfPlaneEnergy_ge_scaled_dual hc horient hpTop hp hp₂
    u v g σ hσ hσpos ρ hρ j r hface hU hy₀ η hηr hRp hRη
  filter_upwards [hP, hD, hplus, hminus] with ε hPε hDε hplusε hminusε
  obtain ⟨z, hzA, hzT, hzE⟩ := hplusε
  let f := fun y => (η (ε⁻¹ * (y - y₀))).re
  let S := {e | ∃ z : V₂, SurfaceSingularAdmissible hc horient hpTop part u z ∧
    HasSurfaceRectangleTrace hc horient j f z ∧ e = surfaceSingularEnergy hc horient hpTop part u z}
  have hSmem : P ε ∈ S := ⟨z, hzA, hzT, hzE.symm⟩
  have hlower (x : ℝ) (hx : x ∈ S) : 2 * E - D ε ≤ x := by
    obtain ⟨w, hwA, hwT, rfl⟩ := hx
    have h := hminusε w hwA hwT
    change 2 * (halfPlaneDetFactor (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) *
      ∫ ξ, |ξ| * ‖γ ξ‖ ^ (2 : ℕ)) - D ε ≤ _ at h
    rw [halfPlaneDetFactor, ← posDef_mat₂_det_formula hA₀] at h
    exact h
  have hle : sInf S ≤ P ε := csInf_le ⟨2 * E - D ε, hlower⟩ hSmem
  have hge : 2 * E - D ε ≤ sInf S := le_csInf ⟨_, hSmem⟩ hlower
  change dist (sInf S) E < δ
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

include hc horient in
set_option maxHeartbeats 2200000 in
/-- Projected singular responses compute the same admissible trace-fiber
infimum. The hypotheses are exactly the attainment and comparison
conclusions of the checked supplied-trace projection. -/
theorem surfaceSingularRectangleInf_eq_projected
    (part : (a).WeightedPartition) (u : Vp) (j : ι) (f : ℝ → ℝ)
    (w z : V₂) (hw : HasSurfaceRectangleTrace hc horient j f w)
    (hzA : SurfaceSingularAdmissible hc horient hpTop part u z)
    (hzT : T z = T w) (q : ℝ)
    (hq : q = surfaceSingularEnergy hc horient hpTop part u z)
    (hmin : ∀ z' : V₂, SurfaceSingularAdmissible hc horient hpTop part u z' →
      T z' = T w → q ≤ surfaceSingularEnergy hc horient hpTop part u z') :
    surfaceSingularRectangleInf hc horient hpTop part u j f = q := by
  let S := {e | ∃ z : V₂, SurfaceSingularAdmissible hc horient hpTop part u z ∧
    HasSurfaceRectangleTrace hc horient j f z ∧ e = surfaceSingularEnergy hc horient hpTop part u z}
  have hmem : q ∈ S := ⟨z, hzA, (hasSurfaceRectangleTrace_iff_eq hc horient j f w hw z).2 hzT, hq⟩
  have hlow (e : ℝ) (he : e ∈ S) : q ≤ e := by
    obtain ⟨v, hvA, hvT, rfl⟩ := he
    exact hmin v hvA ((hasSurfaceRectangleTrace_iff_eq hc horient j f w hw v).1 hvT)
  exact le_antisymm (csInf_le ⟨q, hlow⟩ hmem) (le_csInf ⟨q, hmem⟩ hlow)

end PLaplaceGenus

#print axioms PLaplaceGenus.tendsto_surfaceSingularRectangleInf_dilation
#print axioms PLaplaceGenus.surfaceSingularRectangleInf_eq_projected
