import SurfaceWeakPChartBeltrami
import WeightedChartPFluxRegularity
import ChartWeakDivergenceStrong

open Filter Function Set MeasureTheory TopologicalSpace Matrix TauCeti Metric Complex
open scoped Manifold ContDiff ENNReal Topology ComplexConjugate Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)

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
set_option maxHeartbeats 5500000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The actual surface weak equation yields the explicit planar generalized
Beltrami system on a noncritical patch where the potential is C² and the
weighted chart coefficient is C¹. -/
theorem surfacePChart_complexGradientBeltrami_of_weak
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : V)
    (hweak : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0)
    (j : ι) (Ω : Set E) (hΩ : IsOpen Ω) (hΩj : Ω ⊆ (c j).domain)
    (U : E → ℝ) (hU : ContDiffOn ℝ 2 U Ω)
    (hv : ∀ᵐ q ∂(a).chartMeasure j, q ∈ Ω →
      WithLp.ofLp (W1p.gradient (u.val j) q) = chartDifferential U q)
    (hn : ∀ q ∈ Ω, chartDifferential U q ≠ 0)
    (hA : ContDiffOn ℝ 1
      (fun q => weightedPChartMatrix p.toReal (σ ((c j).coordinates.symm q)) (g.coeff j q)) Ω) :
    let A := fun q => weightedPChartMatrix p.toReal (σ ((c j).coordinates.symm q)) (g.coeff j q)
    ∀ x ∈ Ω,
      let B := pChartPrincipal p.toReal (A x) (chartDifferential U x)
      let μ := gradientBeltramiCoeff B
      let f := chartComplexGradient U
      ‖μ‖ + ‖conj μ‖ < 1 ∧
        chartWirtingerBarZ f x =
          μ * chartWirtingerZ f x + conj μ * conj (chartWirtingerZ f x) -
            ((pChartScalarDrift p.toReal A U x / (B 0 0 + B 1 1) : ℝ) : ℂ) := by
  intro A
  let J := fun q => WithLp.toLp 2 (pChartFlux p.toReal (A q) (chartDifferential U q))
  have hAp (q : E) (hq : q ∈ Ω) : (A q).PosDef :=
    weightedPChartMatrix_posDef p.toReal (hσpos _)
      (g.posDef j q ((c j).domain_subset_coordinateClosure (hc j) (hΩj hq)))
  have hJ : ContDiffOn ℝ 1 J Ω := contDiffOn_pChartFlux_chartDifferential hΩ hA hAp hU hn
  have hD := continuousOn_coordinateDivergence_of_contDiffOn hΩ hJ
  have hdiv := coordinateDivergence_eq_zero_of_smooth_tests hΩ (hJ.differentiableOn one_ne_zero) hD
    (fun φ hφ _ hφΩ => surfacePChartFlux_weak_divergence_zero hc horient hp hpTop
      g σ hσ hσpos ρ hρ u hweak j Ω hΩ hΩj (chartDifferential U) hv φ hφ hφΩ)
  intro x hx
  have hF (i : Fin 2) :
      DifferentiableAt ℝ (fun q => pChartFlux p.toReal (A q) (chartDifferential U q) i) x := by
    have h := (contDiffOn_piLp (2 : ℝ≥0∞)).mp hJ i
    exact (h.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have hpR : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpTop hp
  exact weightedChart_complexGradientBeltrami_of_flux_divergence_zero hpR
    ((hA.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero) (hAp x hx)
    (hU.contDiffAt (hΩ.mem_nhds hx)) (hn x hx) hF (hdiv x hx)

end PLaplaceGenus

#print axioms PLaplaceGenus.surfacePChart_complexGradientBeltrami_of_weak
