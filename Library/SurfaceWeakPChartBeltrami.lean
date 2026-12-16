import SurfaceInteriorChartTestLift
import WeightedChartGradientBeltrami
import FluxFrechet

open Filter Function Set MeasureTheory TopologicalSpace Matrix TauCeti Metric
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop

include hc horient hp in
set_option maxHeartbeats 5100000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The weak surface equation gives the actual weighted planar
divergence-form law against every compact smooth test in an open
interior subchart. Neither noncriticality nor smoothness of the
differential is needed for this weak identity. -/
theorem surfacePChartFlux_weak_divergence_zero
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : V)
    (hweak : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0)
    (j : ι) (Ω : Set E) (hΩ : IsOpen Ω) (hΩj : Ω ⊆ (c j).domain)
    (v : E → Covector)
    (hv : ∀ᵐ q ∂(a).chartMeasure j, q ∈ Ω → WithLp.ofLp (W1p.gradient (u.val j) q) = v q)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ω) :
    let A := fun q => weightedPChartMatrix p.toReal (σ ((c j).coordinates.symm q)) (g.coeff j q)
    let J := fun q => WithLp.toLp 2 (pChartFlux p.toReal (A q) (v q))
    (∫ q in Ω, fderiv ℝ φ q (J q)) = 0 := by
  intro A J
  obtain ⟨w, hw0, _, _, _, hEq⟩ := exists_surfaceInteriorChartTestLift_metricFlux hc horient hp hpTop
    g σ hσ hσpos ρ hρ u j Ω hΩj v hv φ hφ hφs
  have hweak0 := hweak w hw0
  refine (integral_congr_ae ?_).trans (hEq.symm.trans hweak0)
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with q hq
  congr 1
  change WithLp.toLp 2 (pChartFlux p.toReal (A q) (v q)) =
    WithLp.toLp 2 (σ ((c j).coordinates.symm q) • fluxVector p.toReal (g.coeff j q) (v q))
  have hpR : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpTop hp
  rw [show A q = weightedPChartMatrix p.toReal (σ ((c j).coordinates.symm q)) (g.coeff j q) from rfl,
    pChartFlux_weightedPChartMatrix hpR (hσpos _) (g.posDef j q ((c j).domain_subset_coordinateClosure (hc j) (hΩj hq)))]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfacePChartFlux_weak_divergence_zero
