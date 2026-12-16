import SurfaceEnergyData
import AtlasVariation
import FluxEffectiveMetric

open Set MeasureTheory TauCeti Matrix
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- A positive continuous scalar on the surface rescales the metric in every chart. -/
noncomputable def SurfaceMetricInCharts.rescale (g : SurfaceMetricInCharts c)
    (a : M → ℝ) (ha : Continuous a) (ha_pos : ∀ x, 0 < a x) : SurfaceMetricInCharts c where
  coeff i x := a ((c i).coordinates.symm x) • g.coeff i x
  continuousOn i := (ha.comp_continuousOn (c i).continuousOn_coordinateClosure_inverse).smul
    (g.continuousOn i)
  posDef i x hx := (g.posDef i x hx).smul (ha_pos _)
  change_coordinates i j x hx := by
    dsimp only
    rw [symm_coordinateChange_eq hx, g.change_coordinates i j x hx,
      Matrix.mul_smul, Matrix.smul_mul]

/-- The effective metric of a positive continuous weight in dimension two. -/
noncomputable def SurfaceMetricInCharts.effectiveMetric (g : SurfaceMetricInCharts c)
    (p : ℝ) (σ : M → ℝ) (hσ : Continuous σ) (hσ_pos : ∀ x, 0 < σ x) :
    SurfaceMetricInCharts c :=
  g.rescale (fun x => σ x ^ (2 / (2 - p)))
    (hσ.rpow_const fun x => Or.inl (hσ_pos x).ne')
    (fun x => Real.rpow_pos_of_pos (hσ_pos x) _)

variable [Fintype ι]
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- With a fixed partition, the effective metric with unit weight gives the same
flux integral as the original metric with the prescribed weight. -/
theorem surface_metricFlux_effectiveMetric (hp : 1 < p.toReal) (hp₂ : p.toReal ≠ 2)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσ_pos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (u w : (toSobolevChartFamily c hc horient).Sections (p := p)) :
    let a := toSobolevChartFamily c hc horient
    a.metricFluxIntegral (g.effectiveMetric p.toReal σ hσ hσ_pos).coeff
      (fun i x => ρ i ((c i).coordinates.symm x)) u w =
    a.metricFluxIntegral g.coeff
      (fun i x => ρ i ((c i).coordinates.symm x) * σ ((c i).coordinates.symm x)) u w := by
  dsimp only
  unfold SobolevChartFamily.metricFluxIntegral
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (c i).domain.isOpen.measurableSet] with x hx
  have hG := g.posDef i x ((c i).domain_subset_coordinateClosure (hc i) hx)
  simp only [SurfaceMetricInCharts.effectiveMetric, SurfaceMetricInCharts.rescale]
  rw [fluxPair_effectiveMetric hp hp₂ (hσ_pos _) hG, mul_assoc]

end PLaplaceGenus
