import SurfaceExponentZeroTrace
import SurfaceSmoothSections

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal Manifold ContDiff
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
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
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

omit [CompactSpace M] [Fintype ι] in
theorem compatibleExponent_eq_of_common_values
    (wp : (a).compatibleSubmodule (p := p) hpTop)
    (wq : (a).compatibleSubmodule (p := q) hqTop)
    (ψ : M → ℝ)
    (hwp : ∀ i, W1p.value (wp.1 i) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)] ψ ∘ (c i).coordinates.symm)
    (hwq : ∀ i, W1p.value (wq.1 i) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)] ψ ∘ (c i).coordinates.symm) :
    (a).compatibleExponent hpTop hqTop hpq wq = wp := by
  apply Subtype.ext
  funext i
  apply W1p.ext_value
  apply Lp.ext
  exact (((a).compatibleExponent_value hpTop hqTop hpq wq i).trans (hwq i)).trans (hwp i).symm

include hcover in
 theorem exponentFiber_subset
    (wp : (a).compatibleSubmodule (p := p) hpTop)
    (wq : (a).compatibleSubmodule (p := q) hqTop)
    (hw : (a).compatibleExponent hpTop hqTop hpq wq = wp)
    (v : (a).compatibleSubmodule (p := q) hqTop)
    (hv : surfaceBoundaryTraceL c hc horient hq hqTop v = surfaceBoundaryTraceL c hc horient hq hqTop wq) :
    surfaceBoundaryTraceL c hc horient hp hpTop ((a).compatibleExponent hpTop hqTop hpq v) =
      surfaceBoundaryTraceL c hc horient hp hpTop wp := by
  have hz : surfaceBoundaryTraceL c hc horient hq hqTop (v - wq) = 0 := by rw [map_sub, hv, sub_self]
  have h := compatibleExponent_zeroTrace c hc horient hcover hp hq hpTop hqTop hpq (v - wq) hz
  rw [map_sub, hw, map_sub, sub_eq_zero] at h
  exact h

include hcover in
 theorem exponentFiber_dense
    (wp : (a).compatibleSubmodule (p := p) hpTop)
    (wq : (a).compatibleSubmodule (p := q) hqTop)
    (hw : (a).compatibleExponent hpTop hqTop hpq wq = wp)
    (u : (a).compatibleSubmodule (p := p) hpTop)
    (hu : surfaceBoundaryTraceL c hc horient hp hpTop u = surfaceBoundaryTraceL c hc horient hp hpTop wp) :
    u ∈ closure ((a).compatibleExponent hpTop hqTop hpq ''
      {v | surfaceBoundaryTraceL c hc horient hq hqTop v = surfaceBoundaryTraceL c hc horient hq hqTop wq}) := by
  have hz : surfaceBoundaryTraceL c hc horient hp hpTop (u - wp) = 0 := by rw [map_sub, hu, sub_self]
  have hz' : u - wp ∈ closure {v | IsSmoothInteriorSection c hc horient hpTop v} := by
    rw [← ker_surfaceBoundaryTraceL_eq_closure_smoothInteriorSection c hc horient hcover hp hpTop]
    exact hz
  have hcomp : ∀ z : (a).compatibleSubmodule (p := p) hpTop,
      IsSmoothInteriorSection c hc horient hpTop z →
      wp + z ∈ (a).compatibleExponent hpTop hqTop hpq ''
        {v | surfaceBoundaryTraceL c hc horient hq hqTop v = surfaceBoundaryTraceL c hc horient hq hqTop wq} := by
    intro z ⟨f, hf, hfc, hfI, hfz⟩
    obtain ⟨zq, hzq, _⟩ := existsUnique_smoothAtlasSection c hc horient hqTop hf
    have heq : (a).compatibleExponent hpTop hqTop hpq zq = z := by
      apply Subtype.ext
      funext i
      apply W1p.ext_value
      apply Lp.ext
      exact (((a).compatibleExponent_value hpTop hqTop hpq zq i).trans (hzq i)).trans (hfz i).symm
    have htest : IsSmoothInteriorSection c hc horient hqTop zq := ⟨f, hf, hfc, hfI, hzq⟩
    have htrace := surfaceBoundaryTraceL_eq_zero_of_isSmoothInteriorSection c hc horient hqTop hq htest
    refine ⟨wq + zq, ?_, ?_⟩
    · simp [htrace]
    · simp [map_add, hw, heq]
  have hclosure := map_mem_closure (continuous_const.add continuous_id) hz' hcomp
  simpa using hclosure

#print axioms compatibleExponent_eq_of_common_values
#print axioms exponentFiber_subset
#print axioms exponentFiber_dense
end PLaplaceGenus.RelativelyCompactSurfaceChart
