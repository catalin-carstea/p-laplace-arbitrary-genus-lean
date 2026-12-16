import SurfaceSobolevAtlas
import SurfacePartition
import PartitionEnergy

open Set MeasureTheory TopologicalSpace Matrix
open scoped Manifold ContDiff ENNReal NNReal

namespace PLaplaceGenus

section

variable {M ι : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- A metric specified by its covariant matrices in the selected surface
charts, with elliptic continuous coefficients up to each trimmed closure. -/
structure SurfaceMetricInCharts (c : ι → RelativelyCompactSurfaceChart M) where
  coeff : ι → ChartPlane → Mat₂
  continuousOn : ∀ i, ContinuousOn (coeff i) (c i).coordinateClosure
  posDef : ∀ i x, x ∈ (c i).coordinateClosure → (coeff i x).PosDef
  change_coordinates : ∀ i j x, x ∈ (c i).overlapInterior (c j) →
    let J := euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c j)) x)
    coeff j ((c i).coordinateChange (c j) x) = J⁻¹ᵀ * coeff i x * J⁻¹

variable [Fintype ι] [T2Space M]
variable (c : ι → RelativelyCompactSurfaceChart M)
variable (hcharts : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
variable (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
  0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
    ((c i).coordinateChange (c j)).source x).det)

/-- A single partition on the surface supplies the weights in every
Sobolev chart and on every overlap. -/
noncomputable def surfaceWeightedPartition
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    (RelativelyCompactSurfaceChart.toSobolevChartFamily c hcharts horient).WeightedPartition where
  metric := g.coeff
  original i x := σ ((c i).coordinates.symm x)
  weighted i x := ρ i ((c i).coordinates.symm x) * σ ((c i).coordinates.symm x)
  transported i j x := ρ j ((c i).coordinates.symm x) * σ ((c i).coordinates.symm x)
  metric_overlap i j := by
    filter_upwards [ae_restrict_mem ((c i).isOpen_overlapInterior (c j) (hcharts i)).measurableSet]
      with x hx
    exact g.change_coordinates i j x hx
  weight_overlap i j := by
    filter_upwards [ae_restrict_mem ((c i).isOpen_overlapInterior (c j) (hcharts i)).measurableSet]
      with x hx
    change ρ j ((c j).coordinates.symm ((c i).coordinateChange (c j) x)) *
        σ ((c j).coordinates.symm ((c i).coordinateChange (c j) x)) = _
    rw [RelativelyCompactSurfaceChart.symm_coordinateChange_eq hx]
  sum_weight i := by
    filter_upwards [ae_restrict_mem (c i).domain.isOpen.measurableSet] with x hx
    exact surfaceChart_partition_sum c hcharts ρ hρ σ i hx

/-- The local factors of the partition-weighted metric give measurable
bounded operators on the chart gradient spaces. -/
theorem exists_surfaceGradientFields (q : ℝ) (hq : 0 < q)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let a := RelativelyCompactSurfaceChart.toSobolevChartFamily c hcharts horient
    let part := surfaceWeightedPartition c hcharts horient g σ ρ hρ
    ∃ fields : a.GradientFields,
      ∀ i x, fields.field i x = energyFactorCLM q (part.weighted i x) (part.metric i x) := by
  intro a part
  let F (i : ι) := fun x => energyFactorCLM q (part.weighted i x) (part.metric i x)
  have hF (i : ι) : ContinuousOn (F i) (c i).coordinateClosure := by
    have hw : ContinuousOn (part.weighted i) (c i).coordinateClosure :=
      ((ρ i).property.continuous.mul hσ).comp_continuousOn (c i).continuousOn_coordinateClosure_inverse
    intro x hx
    let coeff := fun y => (part.weighted i y, part.metric i y)
    let factor := fun z : ℝ × Mat₂ => energyFactorCLM q z.1 z.2
    have hcoeff : ContinuousWithinAt coeff (c i).coordinateClosure x :=
      (hw x hx).prodMk (g.continuousOn i x hx)
    have hfactor : ContinuousAt factor (coeff x) :=
      continuousAt_energyFactorCLM hq (g.posDef i x hx)
    change ContinuousWithinAt (factor ∘ coeff) (c i).coordinateClosure x
    exact hfactor.comp_continuousWithinAt hcoeff
  have hbound (i : ι) : ∃ B : ℝ, ∀ x ∈ (c i).coordinateClosure, ‖F i x‖ ≤ B := by
    obtain ⟨B, hB⟩ := (c i).isCompact_coordinateClosure.bddAbove_image (hF i).norm
    exact ⟨B, fun x hx => hB ⟨x, hx, rfl⟩⟩
  choose B hB using hbound
  refine ⟨{ field := F, measurable_field := ?_, upper := fun i => (B i).toNNReal, bound := ?_ },
    fun _ _ => rfl⟩
  · intro i
    exact ((hF i).mono ((c i).domain_subset_coordinateClosure (hcharts i))).aestronglyMeasurable
      (c i).domain.isOpen.measurableSet
  · intro i
    filter_upwards [ae_restrict_mem (c i).domain.isOpen.measurableSet] with x hx
    exact (hB i x ((c i).domain_subset_coordinateClosure (hcharts i) hx)).trans (Real.le_coe_toNNReal _)

/-- The surface factors agree almost everywhere with the chart metric and
nonnegative partition weights used by the atlas energy and flux. -/
theorem exists_surfaceGradientFields_ae (q : ℝ) (hq : 0 < q)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσnonneg : ∀ x, 0 ≤ σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let a := RelativelyCompactSurfaceChart.toSobolevChartFamily c hcharts horient
    let part := surfaceWeightedPartition c hcharts horient g σ ρ hρ
    ∃ fields : a.GradientFields,
      (∀ i, ∀ᵐ x ∂a.chartMeasure i, (part.metric i x).PosDef) ∧
      (∀ i, ∀ᵐ x ∂a.chartMeasure i, 0 ≤ part.weighted i x) ∧
      ∀ i, ∀ᵐ x ∂a.chartMeasure i,
        fields.field i x = energyFactorCLM q (part.weighted i x) (part.metric i x) := by
  intro a part
  obtain ⟨fields, hfields⟩ := exists_surfaceGradientFields c hcharts horient q hq g σ hσ ρ hρ
  refine ⟨fields, ?_, ?_, fun i => Filter.Eventually.of_forall (hfields i)⟩
  · intro i
    filter_upwards [ae_restrict_mem (c i).domain.isOpen.measurableSet] with x hx
    exact g.posDef i x ((c i).domain_subset_coordinateClosure (hcharts i) hx)
  · intro i
    exact Filter.Eventually.of_forall fun x => mul_nonneg (ρ.nonneg _ _) (hσnonneg _)

end

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceWeightedPartition
#print axioms PLaplaceGenus.exists_surfaceGradientFields

#print axioms PLaplaceGenus.exists_surfaceGradientFields_ae
