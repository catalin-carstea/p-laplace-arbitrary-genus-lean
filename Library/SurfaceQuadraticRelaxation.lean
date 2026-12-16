import WeightedChartGradient
import SurfaceGlobalBoundaryLift
import AtlasPoincare
import QuadraticTraceProjection
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set MeasureTheory TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff InnerProductSpace BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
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
local notation "H" => PiLp 2 (fun i => SobolevChartFamily.ChartLp a 2 i)

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The squared weighted-gradient norm on a trace fiber has a quadratic
infimum, realized by a unique weighted gradient in the completed affine class. -/
theorem exists_surfaceWeightedQuadraticForm [CompactSpace M]
    (hinner : (⋃ i, (c i).innerSource) = univ) (h₂ : 2 ≤ p)
    (fields : (a).GradientFields) :
    let Qenergy (w : V) := ∑ i, ∫ x,
      ‖fields.field i x (W1p.gradient (w.1 i) x)‖ ^ 2 ∂(a).chartMeasure i
    let G (w : V) := (a).weightedChartGradient h₂ fields
      (fun i => SobolevChartFamily.isFiniteMeasure_restrict_chart (c i).bounded_domain) w.1
    ∃ (q : QuadraticForm ℝ X) (P : X →L[ℝ] H),
      (∀ k, q k = ‖P k‖ ^ 2) ∧
      (∀ k, P k ∈ closure (G '' {w | T w = k})) ∧
      (∀ k, IsGLB (Qenergy '' {w | T w = k}) (q k)) ∧
      (∀ w : V, ⟪P (T w), G w⟫_ℝ = q (T w)) := by
  intro Qenergy Gvalue
  let incl : V →L[ℝ] (a).Sections (p := p) := ((a).compatibleSubmodule hpTop).subtypeL
  let G : V →L[ℝ] H := ((a).weightedChartGradient h₂ fields
    (fun i => SobolevChartFamily.isFiniteMeasure_restrict_chart (c i).bounded_domain)).comp incl
  obtain ⟨R, hR⟩ := exists_surfaceBoundaryTrace_rightInverseL c hc horient hp hpTop hinner
  obtain ⟨q, P, hval, hclosure, hglb, hpair⟩ := exists_quadraticTraceProjection T R hR G
  have henergy (w : V) : ‖G w‖ ^ 2 = Qenergy w :=
    (a).weightedChartGradient_norm_sq_eq_integral h₂ fields _ w.1
  refine ⟨q, P, hval, hclosure, ?_, hpair⟩
  simpa only [henergy] using hglb

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceWeightedQuadraticForm
