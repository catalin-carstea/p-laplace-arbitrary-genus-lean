import SurfaceFlatTraceSolution
import SurfaceJetClosedRegularity

noncomputable section

open Set Function
open scoped ContDiff Manifold NNReal ENNReal

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}

/-- The variational solution's actual value function has C²,α chart readings
on the closed cores, including the physical boundary. -/
theorem SurfaceFlatFixedTraceSolution.chart_regular
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : 1 < p} {hfin : p ≠ ⊤}
    {ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ}
    {hρ : ρ.IsSubordinate (fun i => (c i).source)}
    {A : surfaceMetricCoefficientSpace c α} {z : SurfaceJets α c} {ℓ : M → ℝ}
    (u : SurfaceFlatFixedTraceSolution c hc horient hp hfin ρ hρ A z ℓ) (i : ι) :
    let K := (c i).coordinateClosure
    let g := u.value ∘ (c i).coordinates.symm
    ContDiffOn ℝ 2 g K ∧
      ∃ C : ℝ≥0, HolderOnWith C α (fderivWithin ℝ (fderivWithin ℝ g K) K) K :=
  surfaceJetValue_contDiffOn_two_and_holderWithin c hc z u.chart_value i

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.SurfaceFlatFixedTraceSolution.chart_regular
