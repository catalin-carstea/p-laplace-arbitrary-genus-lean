import SurfaceReducedResponse

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Manifold ContDiff BigOperators
namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

universe u
variable {M : Type*} {ι : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source x).det)
local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop

noncomputable def surfaceBulk (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) (v : V) : ℝ :=
  let part := surfaceWeightedPartition c hc horient g σ ρ hρ
  ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
    part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (v.1 i) x

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
omit [CompactSpace M] in
include hp in
theorem surfaceBulk_norm_representation
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
      (A : V →L[ℝ] Y), ∀ v, surfaceBulk hpTop c hc horient g σ ρ hρ v = ‖A v‖ ^ p.toReal / p.toReal := by
  let part := surfaceWeightedPartition c hc horient g σ ρ hρ
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpos := ENNReal.toReal_pos hp₀ hpTop
  obtain ⟨fields, hG, hw, hfields⟩ := exists_surfaceGradientFields_ae c hc horient p.toReal hpos g σ hσ (fun x => (hσpos x).le) ρ hρ
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let assemble := FiniteLpEmbedding.assemble (E := ChartPlane) (p := p) (a).chartMeasure hpos
  let D : V →L[ℝ] (∀ i, (a).ChartLp p i) := (a).transformedGradient fields |>.comp ((a).compatibleSubmodule hpTop).subtypeL
  let A := assemble.comp D
  refine ⟨_, inferInstance, inferInstance, A, fun v => ?_⟩
  change surfaceBulk hpTop c hc horient g σ ρ hρ v = ‖assemble ((a).transformedGradient fields v.1)‖ ^ p.toReal / p.toReal
  rw [FiniteLpEmbedding.assemble_energy hpos, ← (a).fieldEnergy_eq_gradient hp₀ hpTop]
  rw [(a).fieldEnergy_eq_metricEnergy hp₀ hpTop fields v.1 part.metric part.weighted hG hw hfields]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_div]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => (mul_div_assoc _ _ _).symm)

omit [CompactSpace M] in
include hp in
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem surfaceBulk_properties
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    Continuous (surfaceBulk hpTop c hc horient g σ ρ hρ) ∧
    (∀ v, 0 ≤ surfaceBulk hpTop c hc horient g σ ρ hρ v) ∧
    (∀ s > 0, ∀ v, surfaceBulk hpTop c hc horient g σ ρ hρ (s • v) =
      s ^ p.toReal * surfaceBulk hpTop c hc horient g σ ρ hρ v) := by
  obtain ⟨Y, hY, hY', A, hA⟩ := surfaceBulk_norm_representation hp hpTop c hc horient g σ hσ hσpos ρ hρ
  let := hY
  let := hY'
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpTop
  refine ⟨?_, ?_, ?_⟩
  · have he : surfaceBulk hpTop c hc horient g σ ρ hρ = fun v => ‖A v‖ ^ p.toReal / p.toReal := funext hA
    rw [he]
    exact ((A.continuous.norm.rpow_const fun _ => Or.inr hpos.le).div_const _)
  · intro v
    rw [hA]
    exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hpos.le
  · intro s hs v
    rw [hA, hA, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
      Real.mul_rpow hs.le (norm_nonneg _)]
    ring

#print axioms surfaceBulk_norm_representation
#print axioms surfaceBulk_properties
end PLaplaceGenus
