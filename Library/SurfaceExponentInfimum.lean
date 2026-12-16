import SurfaceExponentFibers

open Filter MeasureTheory Set TopologicalSpace TauCeti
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

include hcover in
theorem exponentFiber_energy_near
    (wp : (a).compatibleSubmodule (p := p) hpTop)
    (wq : (a).compatibleSubmodule (p := q) hqTop)
    (hw : (a).compatibleExponent hpTop hqTop hpq wq = wp)
    (u : (a).compatibleSubmodule (p := p) hpTop)
    (hu : surfaceBoundaryTraceL c hc horient hp hpTop u = surfaceBoundaryTraceL c hc horient hp hpTop wp)
    (A : (a).compatibleSubmodule (p := p) hpTop → ℝ) (hA : Continuous A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : (a).compatibleSubmodule (p := q) hqTop,
      surfaceBoundaryTraceL c hc horient hq hqTop v = surfaceBoundaryTraceL c hc horient hq hqTop wq ∧
      A ((a).compatibleExponent hpTop hqTop hpq v) < A u + ε := by
  have hd := exponentFiber_dense c hc horient hcover hp hq hpTop hqTop hpq wp wq hw u hu
  have hn : A ⁻¹' Set.Iio (A u + ε) ∈ nhds u :=
    hA.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (lt_add_of_pos_right _ hε))
  obtain ⟨x, hx, ⟨v, hv, rfl⟩⟩ := (mem_closure_iff_nhds.mp hd) _ hn
  exact ⟨v, hv, hx⟩

include hcover in
theorem exponentFiber_energy_isGLB
    (wp : (a).compatibleSubmodule (p := p) hpTop)
    (wq : (a).compatibleSubmodule (p := q) hqTop)
    (hw : (a).compatibleExponent hpTop hqTop hpq wq = wp)
    (u : (a).compatibleSubmodule (p := p) hpTop)
    (hu : surfaceBoundaryTraceL c hc horient hp hpTop u = surfaceBoundaryTraceL c hc horient hp hpTop wp)
    (A : (a).compatibleSubmodule (p := p) hpTop → ℝ) (hA : Continuous A)
    (hmin : ∀ v, surfaceBoundaryTraceL c hc horient hp hpTop v = surfaceBoundaryTraceL c hc horient hp hpTop wp → A u ≤ A v) :
    IsGLB (A '' ((a).compatibleExponent hpTop hqTop hpq ''
      {v | surfaceBoundaryTraceL c hc horient hq hqTop v = surfaceBoundaryTraceL c hc horient hq hqTop wq})) (A u) := by
  constructor
  · rintro y ⟨x, ⟨v, hv, rfl⟩, rfl⟩
    exact hmin _ (exponentFiber_subset c hc horient hcover hp hq hpTop hqTop hpq wp wq hw v hv)
  · intro b hb
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨v, hv, hlt⟩ := exponentFiber_energy_near c hc horient hcover hp hq hpTop hqTop hpq wp wq hw u hu A hA hε
    have hle := hb ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact le_trans hle hlt.le

#print axioms exponentFiber_energy_near
#print axioms exponentFiber_energy_isGLB
end PLaplaceGenus.RelativelyCompactSurfaceChart
