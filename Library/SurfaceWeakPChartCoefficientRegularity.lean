import SurfaceWeakPChartInteriorRegularity
import WeightedChartPFluxRegularity
import SurfaceJetsFromSmooth

noncomputable section

open Set Function Matrix
open scoped ContDiff Manifold Matrix.Norms.Elementwise

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- A smooth weight and smooth chart matrices give the coefficient
regularity required to apply the actual weak interior theorem. -/
theorem contDiffOn_surface_weightedPChartMatrix {p : ℝ} {n : ℕ∞}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ,ℝ) ∞ σ)
    (hσp : ∀ x, 0 < σ x) (hg : ∀ i, ContDiffOn ℝ n (g.coeff i) (c i).domain)
    (i : ι) :
    ContDiffOn ℝ n (fun q => weightedPChartMatrix p
      (σ ((c i).coordinates.symm q)) (g.coeff i q)) (c i).domain := by
  have hσc : ContDiffOn ℝ n (σ ∘ (c i).coordinates.symm) (c i).domain :=
    ((DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hσ i).mono
      ((c i).domain_subset_coordinateClosure (hc i))).of_le (by simp)
  exact contDiffOn_weightedPChartMatrix hσc (fun q _ => hσp _)
    (hg i) (fun q hq => g.posDef i q ((c i).domain_subset_coordinateClosure (hc i) hq))

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_surface_weightedPChartMatrix
