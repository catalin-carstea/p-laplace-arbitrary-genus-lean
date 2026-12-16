import SurfaceCoverFluxTransport

open Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff

namespace PLaplaceGenus

namespace RelativelyCompactSurfaceChart

section

variable {M ι κ : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype ι] [Fintype κ]
  (c : ι ⊕ κ → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

local notation "cl" => (fun i => c (Sum.inl i))
local notation "cr" => (fun j => c (Sum.inr j))
local notation "hcl" => (fun i => hc (Sum.inl i))
local notation "hcr" => (fun j => hc (Sum.inr j))
local notation "hl" => (fun i j => horient (Sum.inl i) (Sum.inl j))
local notation "hr" => (fun i j => horient (Sum.inr i) (Sum.inr j))
local notation "a" => toSobolevChartFamily c hc horient
local notation "al" => toSobolevChartFamily cl hcl hl
local notation "ar" => toSobolevChartFamily cr hcr hr
set_option maxHeartbeats 2000000 in
/-- Flux pairings computed in two subfamilies agree when both sections restrict
from compatible sections on the combined atlas. -/
theorem metricFluxIntegral_eq_of_commonSections
    (hp : 1 < p)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσnonneg : ∀ x, 0 ≤ σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (θ : SmoothPartitionOfUnity κ (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c (Sum.inl i)).source))
    (hθ : θ.IsSubordinate (fun j => (c (Sum.inr j)).source))
    (u w : (al).compatibleSubmodule hpTop)
    (u' w' : (ar).compatibleSubmodule hpTop)
    (v z : (a).compatibleSubmodule hpTop)
    (hvL : ∀ i, v.1 (Sum.inl i) = u.1 i) (hzL : ∀ i, z.1 (Sum.inl i) = w.1 i)
    (hvR : ∀ j, v.1 (Sum.inr j) = u'.1 j) (hzR : ∀ j, z.1 (Sum.inr j) = w'.1 j) :
    let pl := surfaceWeightedPartition cl hcl hl (g.restrict Sum.inl) σ ρ hρ
    let pr := surfaceWeightedPartition cr hcr hr (g.restrict Sum.inr) σ θ hθ
    (al).metricFluxIntegral pl.metric pl.weighted u.1 w.1 =
      (ar).metricFluxIntegral pr.metric pr.weighted u'.1 w'.1 := by
  intro pl pr
  have h := surface_metricFlux_sum_cover_independent c hc horient hp hpTop
    g σ hσ hσnonneg ρ θ hρ hθ v z
  have ht :
      (al).metricFluxIntegral pl.metric pl.weighted (fun i => v.1 (Sum.inl i)) (fun i => z.1 (Sum.inl i)) =
      (ar).metricFluxIntegral pr.metric pr.weighted (fun j => v.1 (Sum.inr j)) (fun j => z.1 (Sum.inr j)) := h
  rwa [funext hvL, funext hzL, funext hvR, funext hzR] at ht

end

#print axioms metricFluxIntegral_eq_of_commonSections

end RelativelyCompactSurfaceChart
end PLaplaceGenus
