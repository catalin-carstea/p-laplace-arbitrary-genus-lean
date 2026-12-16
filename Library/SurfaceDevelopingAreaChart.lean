import SurfaceDevelopingVolume
import SurfacePiola
import AtlasQuadraticDensityTransport

noncomputable section

set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 185000
set_option backward.isDefEq.respectTransparency false

open Filter Set Function MeasureTheory Matrix TauCeti
open scoped ContDiff Manifold ENNReal BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
  (hρ : ρ.IsSubordinate (fun i => (c i).source))

local notation "dArea" => surfaceDevelopingAreaMeasure c κ ρ
local notation "a" => toSobolevChartFamily c hc horient

omit [MeasurableSpace M] [BorelSpace M] [Fintype ι] [T2Space M]
  [IsManifold (𝓡∂ 2) ∞ M] in
private theorem surfaceDevelopingChartDensity_reading (i : ι) :
    ∀ᵐ q ∂((volume : Measure E).restrict (c i).domain),
      (surfaceDevelopingChartDensity c κ ρ i q).toReal = surfaceDevelopingChartWeight c κ ρ i q := by
  classical
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) (c i).domain.isOpen.measurableSet]
    with q hq
  have hw : 0 ≤ surfaceDevelopingChartWeight c κ ρ i q := mul_nonneg (ρ.nonneg i _) (abs_nonneg _)
  rw [surfaceDevelopingChartDensity, piecewise_eq_of_mem _ _ _ hq, ENNReal.toReal_ofReal hw]

omit [MeasurableSpace M] [BorelSpace M] [Fintype ι] [T2Space M]
  [IsManifold (𝓡∂ 2) ∞ M] in
private theorem surfaceDevelopingChartDensity_finite (i : ι) (q : E) :
    surfaceDevelopingChartDensity c κ ρ i q < (⊤ : ℝ≥0∞) := by
  by_cases hq : q ∈ ((c i).domain : Set E) <;>
    simp [surfaceDevelopingChartDensity, Set.piecewise, hq]

include hc hκ in
/-- An integrable field on the adapted area pulls back to integrable
partition-weighted readings, even when it is only measurable. -/
theorem integrable_surfaceDevelopingChartWeight_mul_of_integrable
    {u : M → ℝ} (hu : Integrable u dArea) (i : ι) :
    Integrable (fun q => surfaceDevelopingChartWeight c κ ρ i q * u ((c i).coordinates.symm q))
      ((volume : Measure E).restrict (c i).domain) := by
  have hi := (integrable_finsetSum_measure.mp hu) i (Finset.mem_univ i)
  have hip := hi.comp_aemeasurable (aemeasurable_surfaceDevelopingChart_inverse c hc ρ i)
  change Integrable (u ∘ (c i).coordinates.symm) (surfaceDevelopingChartMeasure c κ ρ i) at hip
  have hdepth := (integrable_withDensity_iff_integrable_smul'
    (measurable_surfaceDevelopingChartDensity c hc hκ ρ i)
    (Eventually.of_forall (surfaceDevelopingChartDensity_finite c κ ρ i))).mp hip
  apply hdepth.congr
  filter_upwards [surfaceDevelopingChartDensity_reading c κ ρ i] with q hq
  simp [hq, smul_eq_mul]

include hc hκ in
/-- The defining sum of adapted area reads arbitrary integrable scalar
fields, including products of an L² solution and a smooth test. -/
theorem integral_surfaceDevelopingAreaMeasure_of_integrable
    {u : M → ℝ} (hu : Integrable u dArea) :
    (∫ x, u x ∂dArea) = ∑ i, ∫ q in ((c i).domain : Set E),
      surfaceDevelopingChartWeight c κ ρ i q * u ((c i).coordinates.symm q) := by
  classical
  have hi (i : ι) := (integrable_finsetSum_measure.mp hu) i (Finset.mem_univ i)
  unfold surfaceDevelopingAreaMeasure
  rw [integral_finsetSum_measure (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_map (aemeasurable_surfaceDevelopingChart_inverse c hc ρ i)
    (hi i).aestronglyMeasurable, surfaceDevelopingChartMeasure,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_surfaceDevelopingChartDensity c hc hκ ρ i)
      (Eventually.of_forall (surfaceDevelopingChartDensity_finite c κ ρ i))]
  apply integral_congr_ae
  filter_upwards [surfaceDevelopingChartDensity_reading c κ ρ i] with q hq
  simp [hq, smul_eq_mul]

omit [MeasurableSpace M] [BorelSpace M] [Fintype ι] in
theorem surfaceDevelopingAreaDensity_eq_flatMetric (i : ι) (q : E) :
    surfaceDevelopingAreaDensity κ (c i) q =
      Real.sqrt ((surfaceMetricInCharts_of_injectiveMfderiv c hc horient κ hκ hImm 1
        Matrix.PosDef.one).coeff i q).det := by
  let P := surfaceDevelopingJacobian κ (c i) q
  change |P.det| = Real.sqrt (Pᵀ * 1 * P).det
  rw [mul_one, Matrix.det_mul, Matrix.det_transpose, ← pow_two, Real.sqrt_sq_eq_abs]

include hc horient hκ hImm hρ in
/-- Any integrable scalar field supported on one physical chart is read
using the unpartitioned adapted density on that sheet. -/
theorem integral_surfaceDevelopingAreaMeasure_single_chart
    {u : M → ℝ} (hu : Integrable u dArea) (j : ι) (hs : support u ⊆ (c j).source) :
    (∫ x, u x ∂dArea) = ∫ q in ((c j).domain : Set E),
      surfaceDevelopingAreaDensity κ (c j) q * u ((c j).coordinates.symm q) := by
  classical
  let reference := surfaceMetricInCharts_of_injectiveMfderiv c hc horient κ hκ hImm 1 Matrix.PosDef.one
  let part := surfaceWeightedPartition c hc horient reference (fun _ => 1) ρ hρ
  let V (i : ι) (q : E) := surfaceDevelopingAreaDensity κ (c i) q * u ((c i).coordinates.symm q)
  have hReading (i : ι) (q : E) : surfaceDevelopingAreaDensity κ (c i) q =
      Real.sqrt (reference.coeff i q).det :=
    surfaceDevelopingAreaDensity_eq_flatMetric c hc horient κ hκ hImm i q
  have hCov (i k : ι) : let φ := (a).transition i k
      ∀ᵐ q ∂volume.restrict ((a).overlapSource i k : Set E),
        V k (φ.toFun q) = (φ.jacobianMatrix q).det⁻¹ * V i q := by
    intro φ
    filter_upwards [ae_restrict_mem ((a).overlapSource i k).isOpen.measurableSet] with q hq
    have hpos : 0 < (φ.jacobianMatrix q).det := by
      rw [φ.jacobianMatrix_det]
      exact φ.jacobianLower_pos.trans_le (φ.jacobian_bound q hq)
    have hvol : Real.sqrt (reference.coeff k (φ.toFun q)).det =
        (φ.jacobianMatrix q).det⁻¹ * Real.sqrt (reference.coeff i q).det := by
      change Real.sqrt (reference.coeff k ((c i).coordinateChange (c k) q)).det = _
      rw [reference.change_coordinates i k q hq]
      exact metricVolume_change_coordinates hpos
    change surfaceDevelopingAreaDensity κ (c k) (φ.toFun q) *
        u ((c k).coordinates.symm ((c i).coordinateChange (c k) q)) =
      (φ.jacobianMatrix q).det⁻¹ *
        (surfaceDevelopingAreaDensity κ (c i) q * u ((c i).coordinates.symm q))
    rw [hReading, hReading, hvol, symm_coordinateChange_eq hq, mul_assoc]
  have hSame (i : ι) (q : E) :
      part.weighted i q * V i q =
        surfaceDevelopingChartWeight c κ ρ i q * u ((c i).coordinates.symm q) := by
    change (ρ i ((c i).coordinates.symm q) * 1) * _ = _
    simp [V, surfaceDevelopingChartWeight, mul_assoc]
  have hI (i : ι) : Integrable (fun q => part.weighted i q * V i q) ((a).chartMeasure i) := by
    have hint := integrable_surfaceDevelopingChartWeight_mul_of_integrable c hc κ hκ ρ hu i
    exact hint.congr (Eventually.of_forall fun q => (hSame i q).symm)
  have hzero (i : ι) : ∀ᵐ q ∂(a).chartMeasure i,
      q ∉ (a).overlapTarget j i → part.weighted i q * V i q = 0 := by
    filter_upwards [ae_restrict_mem ((c i).domain).isOpen.measurableSet] with q hq hqnot
    have hzero' : u ((c i).coordinates.symm q) = 0 := by
      by_contra hn
      have hmem := hs hn
      change q ∈ ((c i).domain : Set E) at hq
      rw [← (c i).coordinates_image_source_interior (hc i)] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      have hsrc : z ∈ (c i).coordinates.source := by
        simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hz.1
      rw [(c i).coordinates.left_inv hsrc] at hmem
      exact hqnot ⟨z, ⟨⟨hz.1, hmem⟩, hz.2⟩, rfl⟩
    rw [hSame, hzero', mul_zero]
  have hj := ((a).chart_density_eq_sum_weighted_of_supported part V hCov hI j hzero).symm
  rw [integral_surfaceDevelopingAreaMeasure_of_integrable c hc κ hκ ρ hu]
  change (∑ i, ∫ q, surfaceDevelopingChartWeight c κ ρ i q * u ((c i).coordinates.symm q)
    ∂(a).chartMeasure i) = ∫ q, V j q ∂(a).chartMeasure j
  change _ = ∫ q, 1 * V j q ∂(a).chartMeasure j at hj
  simpa only [hSame, one_mul] using hj

end PLaplaceGenus

#print axioms PLaplaceGenus.integral_surfaceDevelopingAreaMeasure_single_chart
