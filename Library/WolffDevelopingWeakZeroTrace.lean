import WolffDevelopingGlobalWeakCorrection
import SurfaceTraceCurrent

noncomputable section

open Set Function TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal ContDiff Manifold

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The global compact-smooth-test pairing extends to zero-trace variations
once the compatible Sobolev section has the intrinsic metric flux read. -/
theorem surfaceTrace_weak_of_intrinsic_compactTests
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop)
    (L : SurfaceCompactSmoothTests ((𝓡∂ 2).interior M) → ℝ)
    (hWeak : ∀ φ, L φ = 0)
    (hRead : ∀ w : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop,
      ∀ φ : SurfaceCompactSmoothTests ((𝓡∂ 2).interior M),
      (∀ i, (W1p.value (w.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
        φ.val ∘ (c i).coordinates.symm) →
      (toSobolevChartFamily c hc horient).metricFluxIntegral
        (surfaceWeightedPartition c hc horient g σ ρ hρ).metric
        (surfaceWeightedPartition c hc horient g σ ρ hρ).weighted u.1 w.1 = L φ) :
    ∀ w : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop,
      surfaceBoundaryTraceL c hc horient hp hpTop w = 0 →
      (toSobolevChartFamily c hc horient).metricFluxIntegral
        (surfaceWeightedPartition c hc horient g σ ρ hρ).metric
        (surfaceWeightedPartition c hc horient g σ ρ hρ).weighted u.1 w.1 = 0 := by
  apply (surfaceTrace_weak_iff_smoothInteriorTests hp hpTop c hc horient g σ hσ hσpos ρ hρ hinner u).mpr
  intro w hw
  obtain ⟨f, hf, hfc, hfs, hfw⟩ := hw
  exact (hRead w ⟨f, hf, hfc, hfs⟩ hfw).trans (hWeak ⟨f, hf, hfc, hfs⟩)

#print axioms surfaceTrace_weak_of_intrinsic_compactTests
end PLaplaceGenus.Wolff
