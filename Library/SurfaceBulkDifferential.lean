import SurfaceBulkProperties
import AtlasEnergyContinuity
import ReducedEnergySqueeze

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop

include hp in
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The bulk chart energy has a strict Fréchet derivative on compatible
sections, identified with the weighted weak flux integral. -/
theorem exists_surfaceBulk_hasStrictFDerivAt
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let E := surfaceBulk hpTop c hc horient g σ ρ hρ
    ∃ J : V → V →L[ℝ] ℝ,
      (∀ u v, J u (v - u) ≤ E v - E u) ∧
      (∀ u v, J u v = (a).metricFluxIntegral part.metric part.weighted u.1 v.1) ∧
      (∀ u, HasStrictFDerivAt E (J u) u) ∧ E 0 = 0 := by
  intro part E
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  obtain ⟨fields, hG, hw, hfields⟩ := exists_surfaceGradientFields_ae c hc horient p.toReal
    (ENNReal.toReal_pos hp₀ hpTop) g σ hσ (fun x => (hσpos x).le) ρ hρ
  let I : V →L[ℝ] (a).Sections (p := p) := ((a).compatibleSubmodule hpTop).subtypeL
  let J (u : V) : V →L[ℝ] ℝ := ((a).fieldFluxL hp hpTop fields u.1).comp I
  have hJ : Continuous J := ((a).continuous_fieldFluxL hp hpTop fields (fun i =>
    SobolevChartFamily.isFiniteMeasure_restrict_chart (c i).bounded_domain)).comp I.continuous
      |>.clm_comp_const I
  have he (v : V) : (a).fieldEnergy fields v.1 = E v := by
    rw [(a).fieldEnergy_eq_metricEnergy hp₀ hpTop fields v.1 part.metric part.weighted hG hw hfields]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_div_assoc _ _ _)
  have hs (u v : V) : J u (v - u) ≤ E v - E u := by
    rw [← he v, ← he u]
    exact (a).fieldFluxL_apply_le_fieldEnergy_sub hp hpTop fields part.metric part.weighted
      hG hw hfields u.1 v.1
  have hpair (u v : V) : J u v = (a).metricFluxIntegral part.metric part.weighted u.1 v.1 :=
    (a).fieldFluxL_apply_eq_metricFluxIntegral hp hpTop fields part.metric part.weighted
      hG hw hfields u.1 v.1
  refine ⟨J, hs, hpair, fun _ => hasStrictFDerivAt_of_continuous_support hJ.continuousAt hs, ?_⟩
  rw [← he, (a).fieldEnergy_eq_gradient hp₀ hpTop]
  simp [Real.zero_rpow (ENNReal.toReal_pos hp₀ hpTop).ne']

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceBulk_hasStrictFDerivAt
