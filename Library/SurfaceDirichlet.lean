import AtlasPoincare
import SurfaceEnergyData

open MeasureTheory Set TauCeti TopologicalSpace
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus

set_option maxHeartbeats 1800000 in
/-- The weighted Dirichlet minimizer for an oriented surface chart cover
with a boundary map detecting constants on one chart. -/
theorem existsUnique_surfaceChartEnergy_minimizer
    {M ι Y : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) (∞ : ℕ∞ω) M]
    [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hcharts : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    (hcover : (⋃ i, (c i).source) = univ)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (root : ι) (boundary : W1p volume (c root).domain p →L[ℝ] Y)
    (hboundary : letI := SobolevChartFamily.isFiniteMeasure_restrict_chart (c root).bounded_domain
      boundary (W1p.const 1) ≠ 0) :
    let a := RelativelyCompactSurfaceChart.toSobolevChartFamily c hcharts horient
    ∀ (Z : Submodule ℝ (a.compatibleSubmodule hp_top))
      (_ : IsClosed (Z : Set (a.compatibleSubmodule hp_top)))
      (_ : ∀ z : Z, boundary (z.val.val root) = 0)
      (lift : a.compatibleSubmodule hp_top),
    ∃ ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ, ρ.IsSubordinate (fun i => (c i).source) ∧
      let E (u : a.Sections (p := p)) := ∑ i, ∫ x in (a.domain i : Set ChartPlane),
        (ρ i ((c i).coordinates.symm x) * σ ((c i).coordinates.symm x)) *
          SobolevChartFamily.chartEnergyDensity (g.coeff i) (u i) x
      ∃! z : Z, ∀ w : Z, E (lift + z.val).val ≤ E (lift + w.val).val := by
  intro a Z hZ hZboundary lift
  obtain ⟨ρ, hρ⟩ := exists_surfaceChart_partition c hcover
  obtain ⟨K, hK, hpositive, hKmem⟩ :=
    compact_surface_coefficients c hcharts g.coeff g.continuousOn g.posDef σ hσ hσpos
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
  obtain ⟨fields, hfield⟩ :=
    exists_surfaceGradientFields c hcharts horient p.toReal hp_pos g σ hσ ρ hρ
  obtain ⟨hdom, hpaths⟩ :=
    RelativelyCompactSurfaceChart.toSobolevChartFamily_poincareGeometry c hcharts horient hcover root
  let part := surfaceWeightedPartition c hcharts horient g σ ρ hρ
  have hcoeff (i : ι) : ∀ᵐ x ∂a.chartMeasure i, (part.original i x, part.metric i x) ∈ K := by
    filter_upwards [ae_restrict_mem (c i).domain.isOpen.measurableSet] with x hx
    exact hKmem i x hx
  have hw (i : ι) : ∀ᵐ x ∂a.chartMeasure i, 0 ≤ part.weighted i x :=
    Filter.Eventually.of_forall fun x => mul_nonneg (ρ.nonneg _ _) (hσpos _).le
  have hfields (i : ι) : ∀ᵐ x ∂a.chartMeasure i,
      fields.field i x = energyFactorCLM p.toReal (part.weighted i x) (part.metric i x) :=
    Filter.Eventually.of_forall (hfield i)
  refine ⟨ρ, hρ, ?_⟩
  exact a.existsUnique_partitionEnergy_minimizer hp hp_top
    (fun i j => volume (a.overlapSource i j : Set ChartPlane) ≠ 0) root hpaths
    (fun i => (hdom i).1) (fun i => (hdom i).2.1) (fun i => (hdom i).2.2)
    (fun _ _ h => h) boundary hboundary part fields hK hpositive hcoeff hw hfields
    Z hZ hZboundary lift

end PLaplaceGenus

#print axioms PLaplaceGenus.existsUnique_surfaceChartEnergy_minimizer
