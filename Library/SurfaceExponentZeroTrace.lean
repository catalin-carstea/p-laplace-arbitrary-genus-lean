import AtlasExponent
import SurfaceZeroTrace

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal Manifold ContDiff
namespace PLaplaceGenus.RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  (hcover : (⋃ i, (c i).innerSource) = univ)
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [∀ i, IsFiniteMeasure (volume.restrict (((toSobolevChartFamily c hc horient).domain i) : Set ChartPlane))]
  (hp : 1 < p) (hq : 1 < q) (hpTop : p ≠ ⊤) (hqTop : q ≠ ⊤) (hpq : p ≤ q)

local notation "a" => toSobolevChartFamily c hc horient

omit [CompactSpace M] [Fintype ι] in
theorem compatibleExponent_smoothInterior
    (u : (a).compatibleSubmodule (p := q) hqTop)
    (hu : IsSmoothInteriorSection c hc horient hqTop u) :
    IsSmoothInteriorSection c hc horient hpTop ((a).compatibleExponent hpTop hqTop hpq u) := by
  obtain ⟨f, hf, hs, hi, hv⟩ := hu
  refine ⟨f, hf, hs, hi, fun i => ?_⟩
  exact ((a).compatibleExponent_value hpTop hqTop hpq u i).trans (hv i)

include hcover in
set_option synthInstance.maxHeartbeats 400000 in
theorem compatibleExponent_zeroTrace
    (u : (a).compatibleSubmodule (p := q) hqTop)
    (hu : surfaceBoundaryTraceL c hc horient hq hqTop u = 0) :
    surfaceBoundaryTraceL c hc horient hp hpTop ((a).compatibleExponent hpTop hqTop hpq u) = 0 := by
  have hu' : u ∈ closure {v | IsSmoothInteriorSection c hc horient hqTop v} := by
    rw [← ker_surfaceBoundaryTraceL_eq_closure_smoothInteriorSection c hc horient hcover hq hqTop]
    exact hu
  have hs : {v | IsSmoothInteriorSection c hc horient hqTop v} ⊆
      ((a).compatibleExponent hpTop hqTop hpq) ⁻¹' closure {v | IsSmoothInteriorSection c hc horient hpTop v} := by
    intro v hv
    exact subset_closure (compatibleExponent_smoothInterior c hc horient hpTop hqTop hpq v hv)
  have hc' : IsClosed (((a).compatibleExponent hpTop hqTop hpq) ⁻¹' closure {v | IsSmoothInteriorSection c hc horient hpTop v}) :=
    isClosed_closure.preimage ((a).compatibleExponent hpTop hqTop hpq).continuous
  have hmem := closure_minimal hs hc' hu'
  rw [← ker_surfaceBoundaryTraceL_eq_closure_smoothInteriorSection c hc horient hcover hp hpTop] at hmem
  exact hmem

#print axioms compatibleExponent_zeroTrace
end PLaplaceGenus.RelativelyCompactSurfaceChart
