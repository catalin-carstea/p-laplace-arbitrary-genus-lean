import SurfaceFluxPartition
import SurfaceTraceDirichlet

noncomputable section

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false

open Function Set MeasureTheory TauCeti
open scoped NNReal ENNReal Manifold ContDiff BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule a
local notation "T" => surfaceBoundaryTraceL c hc horient

/-- The minimizer is unique on the chosen trace fiber for every subordinate
partition defining the surface Dirichlet energy. -/
theorem eq_of_surfaceTraceEnergy_minimizers
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hfin : p ≠ ⊤)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (g : SurfaceMetricInCharts c) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u u₀ v : U hfin) (hu : T hp hfin u = T hp hfin u₀) (hv : T hp hfin v = T hp hfin u₀) :
    let part := surfaceWeightedPartition c hc horient g (fun _ => 1) ρ hρ
    let E (ξ : U hfin) := ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
      part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (ξ.val i) x
    (∀ w, T hp hfin w = T hp hfin u₀ → E u ≤ E w) →
    (∀ w, T hp hfin w = T hp hfin u₀ → E v ≤ E w) → v = u := by
  intro part E hMin hvMin
  obtain ⟨θ, hθ, huniq⟩ :=
    existsUnique_surfaceEnergy_traceFiber (p := p) hp hfin c hc horient hcover g (fun _ => 1)
      continuous_const (fun _ => zero_lt_one) root hroot (T hp hfin u₀)
  let E' (ξ : U hfin) := ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
    (surfaceWeightedPartition c hc horient g (fun _ => 1) θ hθ).weighted i x *
      SobolevChartFamily.chartEnergyDensity (g.coeff i) (ξ.val i) x
  have hpart (ξ : U hfin) : E ξ = E' ξ :=
    surface_energy_partition_independent_of_continuous c hc horient hp hfin g (fun _ => 1)
      continuous_const (fun _ => zero_le_one) ρ θ hρ hθ ξ
  obtain ⟨w, _, hUniq⟩ := huniq
  have hUeq : u = w := hUniq u ⟨hu, fun ξ hξ => by
    change E' u ≤ E' ξ
    rw [← hpart u, ← hpart ξ]
    exact hMin ξ hξ⟩
  have hVeq : v = w := hUniq v ⟨hv, fun ξ hξ => by
    change E' v ≤ E' ξ
    rw [← hpart v, ← hpart ξ]
    exact hvMin ξ hξ⟩
  exact hVeq.trans hUeq.symm

end PLaplaceGenus

#print axioms PLaplaceGenus.eq_of_surfaceTraceEnergy_minimizers
