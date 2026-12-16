import SurfaceActualMinimizerBoundaryC1
import SurfaceReducedResponse

noncomputable section

open Set Filter Function MeasureTheory Bundle TopologicalSpace TauCeti
open scoped Manifold ENNReal ContDiff BigOperators

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]

local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := ENNReal.ofReal p) a ENNReal.ofReal_ne_top
local notation "T" => surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top

set_option maxHeartbeats 5200000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Fix an actual smooth lift. The canonical minimizer in its exact trace
fiber has global C¹ values and realizes the reduced energy on that trace. -/
theorem exists_canonicalSmoothTrace_minimizerC1
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    {σ : M → ℝ} (hσ : ContMDiff HS 𝓘(ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι HS M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {f : M → ℝ} (hf : ContMDiff HS 𝓘(ℝ) ∞ f) (z : V)
    (hz : ∀ i, (W1p.value (z.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      f ∘ (c i).coordinates.symm) :
    let g₀ := SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric
    let part := surfaceWeightedPartition c hc ho g₀ σ ρ hρ
    let E := surfaceReducedEnergy (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top c hc ho g₀ σ ρ hρ
    let bulk (v : V) := ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
      part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (v.1 i) x
    ∃ (u : V) (F : M → ℝ), T u = T z ∧ E (T z) = bulk u ∧
      (∀ w : V, T w = T z → bulk u ≤ bulk w) ∧
      (∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0) ∧
      ContMDiff HS 𝓘(ℝ) 1 F ∧
      ∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
        F ∘ (c i).coordinates.symm := by
  intro g₀ part E bulk
  obtain ⟨lift, hTl, hEl, hmin, _, hflux, _⟩ :=
    surfaceReducedEnergy_spec (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top c hc ho
      hcover root hroot g₀ σ hσ.continuous hσpos ρ hρ
  let u := lift (T z)
  have hu : T u = T z := hTl (T z)
  have hweak (w : V) (hw : T w = 0) : (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0 := by
    rw [← hflux (T z) w, hw, map_zero]
  obtain ⟨F, hF, hFu⟩ := exists_surfaceC1_of_actual_weakSolution_smoothBoundary c hc ho hp
    hcover g hσ hσpos ρ hρ hf u z hu hz hweak
  exact ⟨u, F, hu, hEl (T z), hmin (T z), hweak, hF, hFu⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_canonicalSmoothTrace_minimizerC1
