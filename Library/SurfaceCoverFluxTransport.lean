import SurfaceBoundaryCoverEquivalence
import SurfaceFluxCover
import BoundaryCurrentEquivalence

open Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff

namespace PLaplaceGenus

section

variable {M ι κ : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- Restrict the metric coefficients to a subfamily of charts. -/
def SurfaceMetricInCharts.restrict {c : ι → RelativelyCompactSurfaceChart M}
    (g : SurfaceMetricInCharts c) (k : κ → ι) : SurfaceMetricInCharts (fun j => c (k j)) where
  coeff j := g.coeff (k j)
  continuousOn j := g.continuousOn (k j)
  posDef j := g.posDef (k j)
  change_coordinates i j := g.change_coordinates (k i) (k j)

end

namespace RelativelyCompactSurfaceChart

section

variable {M ι κ : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype ι] [Fintype κ]
  (c : ι ⊕ κ → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "cl" => (fun i => c (Sum.inl i))
local notation "cr" => (fun j => c (Sum.inr j))
local notation "hcl" => (fun i => hc (Sum.inl i))
local notation "hcr" => (fun j => hc (Sum.inr j))
local notation "hl" => (fun i j => horient (Sum.inl i) (Sum.inl j))
local notation "hr" => (fun i j => horient (Sum.inr i) (Sum.inr j))
local notation "a" => toSobolevChartFamily c hc horient
local notation "al" => toSobolevChartFamily cl hcl hl
local notation "ar" => toSobolevChartFamily cr hcr hr
local notation "Tl" => surfaceBoundaryTraceL cl hcl hl hp hpTop
local notation "Tr" => surfaceBoundaryTraceL cr hcr hr hp hpTop

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The equivalences for two finite surface covers preserve the trace
and all metric flux pairings, with a single metric in the combined atlas.
The boundary current at each prescribed trace transports by the boundary equivalence. -/
theorem exists_atlasCoverFluxEquiv
    (hcoverL : (⋃ i, (c (Sum.inl i)).innerSource) = univ)
    (hcoverR : (⋃ j, (c (Sum.inr j)).innerSource) = univ)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσnonneg : ∀ x, 0 ≤ σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (θ : SmoothPartitionOfUnity κ (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c (Sum.inl i)).source))
    (hθ : θ.IsSubordinate (fun j => (c (Sum.inr j)).source)) :
    let pl := surfaceWeightedPartition cl hcl hl (g.restrict Sum.inl) σ ρ hρ
    let pr := surfaceWeightedPartition cr hcr hr (g.restrict Sum.inr) σ θ hθ
    ∃ (E : (al).compatibleSubmodule hpTop ≃L[ℝ] (ar).compatibleSubmodule hpTop)
      (D : BoundaryTraceSpace (p := p) cl hcl ≃L[ℝ] BoundaryTraceSpace (p := p) cr hcr),
      (∀ u, D (Tl u) = Tr (E u)) ∧
      (∀ u w, (al).metricFluxIntegral pl.metric pl.weighted u.1 w.1 =
        (ar).metricFluxIntegral pr.metric pr.weighted (E u).1 (E w).1) ∧
      (∀ f u (Λ : BoundaryTraceSpace (p := p) cl hcl →L[ℝ] ℝ),
        (Tl u = f ∧ ∀ w : (al).compatibleSubmodule hpTop,
          Λ (Tl w) = (al).metricFluxIntegral pl.metric pl.weighted u.1 w.1) ↔
        (Tr (E u) = D f ∧ ∀ w : (ar).compatibleSubmodule hpTop,
          (Λ.comp D.symm.toContinuousLinearMap) (Tr w) =
            (ar).metricFluxIntegral pr.metric pr.weighted (E u).1 w.1)) := by
  intro pl pr
  obtain ⟨E, D, hD, hcommon⟩ := exists_atlasCoverTraceEquiv c hc horient hp hpTop hcoverL hcoverR
  let F (u w : (al).compatibleSubmodule hpTop) :=
    (al).metricFluxIntegral pl.metric pl.weighted u.1 w.1
  let G (u w : (ar).compatibleSubmodule hpTop) :=
    (ar).metricFluxIntegral pr.metric pr.weighted u.1 w.1
  have hflux : ∀ u w, F u w = G (E u) (E w) := by
    intro u w
    obtain ⟨v, hvL, hvR⟩ := hcommon u
    obtain ⟨z, hzL, hzR⟩ := hcommon w
    have hlv : (fun i => v.1 (Sum.inl i)) = u.1 := funext hvL
    have hlz : (fun i => z.1 (Sum.inl i)) = w.1 := funext hzL
    have hrv : (fun j => v.1 (Sum.inr j)) = (E u).1 := funext hvR
    have hrz : (fun j => z.1 (Sum.inr j)) = (E w).1 := funext hzR
    have h := surface_metricFlux_sum_cover_independent c hc horient hp hpTop
      g σ hσ hσnonneg ρ θ hρ hθ v z
    suffices ht :
        (al).metricFluxIntegral pl.metric pl.weighted (fun i => v.1 (Sum.inl i)) (fun i => z.1 (Sum.inl i)) =
        (ar).metricFluxIntegral pr.metric pr.weighted (fun j => v.1 (Sum.inr j)) (fun j => z.1 (Sum.inr j)) by
      rwa [hlv, hlz, hrv, hrz] at ht
    exact h
  let V := (al).compatibleSubmodule hpTop
  let W := (ar).compatibleSubmodule hpTop
  refine ⟨E, D, hD, hflux, ?_⟩
  exact @boundaryCurrent_witness_iff_of_equiv ↥V ↥W (BoundaryTraceSpace (p := p) cl hcl)
    (BoundaryTraceSpace (p := p) cr hcr)
    V.addCommGroup V.module inferInstance W.addCommGroup W.module inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    E D Tl Tr F G hD hflux

end

#print axioms exists_atlasCoverFluxEquiv

end RelativelyCompactSurfaceChart
end PLaplaceGenus
