import SurfaceStrongWeakResidual
import WolffSurfaceSobolevManifoldC1
import SurfaceNoncriticalCovectorFloor

noncomputable section

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

open Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "I" => 𝓡∂ 2

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M] [Fintype ι]

/-- The strong noncritical solution gives a smooth trace whose actual
Sobolev minimizer has the exact same value and differential. -/
theorem exists_noncriticalTraceSeed_of_strong
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι I M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f)
    (hdf : ∀ x, mfderiv I 𝓘(ℝ,ℝ) f x ≠ 0) :
    let P := weightedSurfaceChartFlux c p.toReal g σ (surfaceChartCovector f ∘ c)
    (∀ i, DifferentiableOn ℝ (P i) (c i).domain) →
    (∀ i q, q ∈ (c i).domain → coordinateDivergence (P i) q = 0) →
    let a := toSobolevChartFamily c hc ho
    let part := surfaceWeightedPartition c hc ho g σ ρ hρ
    let T : a.compatibleSubmodule hpTop →L[ℝ] BoundaryTraceSpace (p := p) c hc :=
      surfaceBoundaryTraceL c hc ho hp hpTop
    let bulk (u : a.compatibleSubmodule hpTop) := ∑ i, ∫ x in (a.domain i : Set ChartPlane),
      part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (u.val i) x
    ∃ u : a.compatibleSubmodule hpTop,
      (∀ i, (W1p.value (u.val i) : ChartPlane → ℝ) =ᵐ[a.chartMeasure i] f ∘ (c i).coordinates.symm) ∧
      (∀ i, ∀ᵐ q ∂a.chartMeasure i, WithLp.ofLp (W1p.gradient (u.val i) q) = surfaceChartCovector f (c i) q) ∧
      (∀ w : a.compatibleSubmodule hpTop, T w = T u → bulk u ≤ bulk w) ∧
      (∀ w : a.compatibleSubmodule hpTop, T w = 0 → a.metricFluxIntegral part.metric part.weighted u.val w.val = 0) ∧
      ∃ m : ℝ, 0 < m ∧ ∀ i q, q ∈ (c i).coordinateClosure →
        m ≤ Real.sqrt (lengthSq (g.coeff i q) (surfaceChartCovector f (c i) q)) := by
  intro P hFlux hDiv a part T bulk
  obtain ⟨u,hu,hDu⟩ := exists_compatibleSurfaceSobolev_of_contMDiff_one c hc ho hpTop f (hf.of_le (by simp))
  have hWeak := DirichletHolder.surfaceWeak_of_coordinateDivergence c hc ho hp hpTop g σ hσ hσpos
    ρ hρ hcover u (fun i => surfaceChartCovector f (c i)) hDu hFlux hDiv
  have hMin := (surfaceTrace_minimal_iff_weak hp hpTop c hc ho g σ hσ hσpos ρ hρ u).mpr hWeak
  exact ⟨u,hu,hDu,hMin,hWeak,(NoncriticalCovectors.ofSmoothFunction hc ho f hf hdf).exists_metricLength_floor g⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_noncriticalTraceSeed_of_strong
