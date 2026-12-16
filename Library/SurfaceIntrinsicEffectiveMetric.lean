import SurfaceEffectiveMetricFlux
import SurfaceIntrinsicMetric
import IntrinsicMetricRescale

open Set MeasureTheory TauCeti
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The positive scalar weight absorbed into the intrinsic metric in dimension two. -/
noncomputable def IntrinsicMetric.effectiveMetric (g : IntrinsicMetric M)
    (p : ℝ) (σ : M → ℝ) (hσ : Continuous σ) (hσ_pos : ∀ x, 0 < σ x) : IntrinsicMetric M :=
  g.rescale (fun x => σ x ^ (2 / (2 - p)))
    (hσ.rpow_const fun x => Or.inl (hσ_pos x).ne')
    (fun x => Real.rpow_pos_of_pos (hσ_pos x) _)

variable {ι : Type*} [T2Space M]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Passing to the intrinsic effective metric agrees exactly with passing to
the effective metric in every chart. -/
theorem ofIntrinsic_effectiveMetric (g : IntrinsicMetric M)
    (r : ℝ) (σ : M → ℝ) (hσ : Continuous σ) (hσ_pos : ∀ x, 0 < σ x) :
    SurfaceMetricInCharts.ofIntrinsic c hc (g.effectiveMetric r σ hσ hσ_pos) =
      (SurfaceMetricInCharts.ofIntrinsic c hc g).effectiveMetric r σ hσ hσ_pos := rfl

variable [Fintype ι]
/-- The weighted flux pairing equals the pairing of the intrinsic effective
metric with unit weight, including on every compatible section and test lift. -/
theorem surface_metricFlux_intrinsic_effectiveMetric (hp : 1 < p.toReal) (hp₂ : p.toReal ≠ 2)
    (g : IntrinsicMetric M) (σ : M → ℝ) (hσ : Continuous σ)
    (hσ_pos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (u w : (toSobolevChartFamily c hc horient).Sections (p := p)) :
    let a := toSobolevChartFamily c hc horient
    a.metricFluxIntegral (SurfaceMetricInCharts.ofIntrinsic c hc
        (g.effectiveMetric p.toReal σ hσ hσ_pos)).coeff
      (fun i x => ρ i ((c i).coordinates.symm x)) u w =
    a.metricFluxIntegral (SurfaceMetricInCharts.ofIntrinsic c hc g).coeff
      (fun i x => ρ i ((c i).coordinates.symm x) * σ ((c i).coordinates.symm x)) u w :=
  surface_metricFlux_effectiveMetric hc horient hp hp₂
    (SurfaceMetricInCharts.ofIntrinsic c hc g) σ hσ hσ_pos ρ u w

end PLaplaceGenus
