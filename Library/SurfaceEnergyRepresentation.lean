import SurfaceLiftContinuity

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Manifold ContDiff BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
open scoped Classical
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop

omit [CompactSpace M] in
include hinner root hroot in
set_option maxHeartbeats 4400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option backward.isDefEq.respectTransparency false in
/-- Represent a partition-weighted surface energy as one normalized norm power
of a bounded linear map. Its restriction to the trace kernel is coercive. -/
theorem exists_surfaceEnergy_normRepresentation
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let E (u : V) := ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
      part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (u.1 i) x
    ∃ (A : V →L[ℝ] Lp ChartPlane p (FiniteLpEmbedding.chartSum (a).chartMeasure)) (C : ℝ≥0),
      (∀ v, E v = ‖A v‖ ^ p.toReal / p.toReal) ∧
        (∀ v, T v = 0 → ‖v‖ ≤ (C : ℝ) * ‖A v‖) := by
  intro part E
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpos := ENNReal.toReal_pos hp₀ hpTop
  have hnonneg (x : M) := (hσpos x).le
  obtain ⟨fields, hG, hw, hfields⟩ :=
    exists_surfaceGradientFields_ae c hc horient p.toReal hpos g σ hσ hnonneg ρ hρ
  obtain ⟨K, hK, hKpos, hKmem⟩ :=
    compact_surface_coefficients c hc g.coeff g.continuousOn g.posDef σ hσ hσpos
  have hcoeff (i : ι) : ∀ᵐ x ∂(a).chartMeasure i, (part.original i x, part.metric i x) ∈ K := by
    filter_upwards [ae_restrict_mem (c i).domain.isOpen.measurableSet] with x hx
    exact hKmem i x hx
  obtain ⟨L, hL⟩ := (a).exists_partition_coercivity hpTop part hK hKpos hcoeff
  obtain ⟨C, hC⟩ := exists_poincare_of_surfaceTrace_zero hp hpTop c hc horient hinner root hroot
  let assemble := FiniteLpEmbedding.assemble (E := ChartPlane) (p := p) (a).chartMeasure hpos
  let D : V →L[ℝ] (∀ i, (a).ChartLp p i) := (a).transformedGradient fields |>.comp
    ((a).compatibleSubmodule hpTop).subtypeL
  let A := assemble.comp D
  let k : ℝ := ((L : ℝ) * (Fintype.card ι : ℝ) / p.toReal) ^ p.toReal⁻¹
  have hk : 0 ≤ k := Real.rpow_nonneg (div_nonneg (by positivity) hpos.le) _
  refine ⟨A, C * k.toNNReal, ?_, ?_⟩
  · intro v
    change E v = ‖assemble ((a).transformedGradient fields v.1)‖ ^ p.toReal / p.toReal
    rw [FiniteLpEmbedding.assemble_energy hpos, ← (a).fieldEnergy_eq_gradient hp₀ hpTop]
    rw [(a).fieldEnergy_eq_metricEnergy hp₀ hpTop fields v.1 part.metric part.weighted hG hw hfields]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => (mul_div_assoc _ _ _).symm)
  · intro v hv
    push_cast
    rw [Real.coe_toNNReal _ hk]
    calc
      ‖v‖ ≤ (C : ℝ) * ‖(fun i => W1p.gradient (v.1 i) : ∀ i, (a).ChartLp p i)‖ := hC v hv
      _ ≤ (C : ℝ) * (k * ‖D v‖) :=
        mul_le_mul_of_nonneg_left ((a).raw_gradient_le_transformed hpTop part fields
          hG hw hfields L hL v.1 v.2) C.coe_nonneg
      _ ≤ ((C : ℝ) * k) * ‖A v‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (FiniteLpEmbedding.norm_le_assemble_norm hpos (D v))
          (mul_nonneg C.coe_nonneg hk)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceEnergy_normRepresentation
