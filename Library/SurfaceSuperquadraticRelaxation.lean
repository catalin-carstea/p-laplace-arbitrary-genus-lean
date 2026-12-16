import SurfaceWeightedConductivity
import SurfaceQuadraticRelaxation
import SurfaceDifferentials
import ConductivityCritical

open Set Matrix MeasureTheory TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff InnerProductSpace BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "X" => BoundaryTraceSpace (p := p) c hc
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop

set_option maxHeartbeats 3400000 in
set_option synthInstance.maxHeartbeats 170000 in
set_option backward.isDefEq.respectTransparency false in
/-- The superquadratic conductivity energy of a continuous background covector field, with zero
conductivity at critical points, has a quadratic infimum on the boundary trace. -/
theorem exists_surfaceSuperquadraticTraceForm_of_continuousCovectors
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (h₂ : 2 < p) (g : SurfaceMetricInCharts c)
    (v : ι → ChartPlane → Covector) (hv : ∀ i, ContinuousOn (v i) (c i).coordinateClosure)
    (σ : M → ℝ) (hσ : Continuous σ) (hσnonneg : ∀ x, 0 ≤ σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) :
    let C (i : ι) (x : ChartPlane) :=
      conductivity p.toReal (g.coeff i x) (v i x)
    let E (w : V) := ∑ i, ∫ x,
      (ρ i ((c i).coordinates.symm x) * σ ((c i).coordinates.symm x)) *
      ((WithLp.ofLp (W1p.gradient (w.1 i) x)) ⬝ᵥ C i x *ᵥ
        (WithLp.ofLp (W1p.gradient (w.1 i) x))) ∂(a).chartMeasure i
    ∃ q : QuadraticForm ℝ X, ∀ k, IsGLB (E '' {w | T w = k}) (q k) := by
  intro C E
  have hpR : 2 < p.toReal := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono hpTop h₂
  have hC (i : ι) : ContinuousOn (C i) (c i).coordinateClosure :=
    continuousOn_conductivity_superquadratic hpR (g.continuousOn i)
      (hv i) (g.posDef i)
  have hval (i : ι) (x : ChartPlane) (hx : x ∈ (c i).coordinateClosure) :
      (C i x).PosDef ∨ C i x = 0 := conductivity_posDef_or_zero hpR (g.posDef i x hx) _
  obtain ⟨fields, hfields⟩ :=
    exists_surfaceWeightedConductivityFields hc horient C hC hval σ hσ hσnonneg ρ
  obtain ⟨q, _, _, _, hglb, _⟩ :=
    exists_surfaceWeightedQuadraticForm hc horient hp hpTop hinner h₂.le fields
  refine ⟨q, fun k => ?_⟩
  have henergy (w : V) :
      (∑ i, ∫ x, ‖fields.field i x (W1p.gradient (w.1 i) x)‖ ^ 2 ∂(a).chartMeasure i) = E w := by
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c i).domain.isOpen.measurableSet]
      with x hx
    exact hfields i x ((c i).domain_subset_coordinateClosure (hc i) hx) _
  simpa only [henergy] using hglb k

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceSuperquadraticTraceForm_of_continuousCovectors
