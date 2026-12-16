import SurfaceSmoothBoundaryDatumLift
import SurfaceSmoothTraceValues
import SurfaceSmoothSections

noncomputable section

open Set MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff Manifold ENNReal

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := ↥((𝓡∂ 2).boundary M)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι] [Nonempty (Bd M)]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc ho hp hpTop

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
/-- An intrinsic smooth boundary function determines an exact Sobolev trace.
All smooth lifts agreeing with it on the boundary give the same trace. -/
theorem exists_intrinsicSmoothDatum_trace {b : Bd M → ℝ}
    (hb : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ b) :
    ∃ (f : M → ℝ) (z : V), ContMDiff HS 𝓘(ℝ) ∞ f ∧
      (∀ x : Bd M, f x.val = b x) ∧
      (∀ i, (W1p.value (z.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i] f ∘ (c i).coordinates.symm) ∧
      ∀ (f' : M → ℝ) (z' : V), Continuous f' → (∀ x : Bd M, f' x.val = b x) →
        (∀ i, (W1p.value (z'.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i] f' ∘ (c i).coordinates.symm) →
        T z' = T z := by
  obtain ⟨f, hf, _, hfb⟩ := exists_smoothBoundaryDatum_lift_supported hb isOpen_univ
    (subset_univ (Subtype.val '' tsupport b))
  obtain ⟨z, hz, _⟩ := existsUnique_smoothAtlasSection c hc ho hpTop hf
  refine ⟨f, z, hf, hfb, hz, ?_⟩
  intro f' z' hf' hf'b hz'
  apply boundaryTraceCoordinatesL_injective (p := p) c hc
  funext i
  apply Lp.ext
  have hwin (y : ℝ) (hy : y ∈ (c i).innerBoundaryWindow) :
      (HS).IsBoundaryPoint ((c i).chart.symm (surfaceBoundaryModelPoint y)) := by
    have hyt : surfaceBoundaryModelPoint y ∈ (c i).chart.target :=
      (c i).closedBall_subset_target (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (half_le_self (c i).radius_pos.le)
          ((c i).mem_innerBoundaryWindow_iff.1 hy)))
    rw [surfaceBoundaryPoint_iff_chart_zero (hc i) ((c i).chart.map_target hyt),
      (c i).chart.right_inv hyt]
    exact surfaceBoundaryLine_normal y
  filter_upwards [surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc ho hp hpTop z'
      hf' hz' i, surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc ho hp hpTop z
      hf.continuous hz i, ae_restrict_mem (c i).isOpen_innerBoundaryWindow.measurableSet]
    with y hy' hy hyW
  let x : Bd M := ⟨_, hwin y hyW⟩
  exact hy'.trans ((hf'b x).trans ((hfb x).symm.trans hy.symm))

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_intrinsicSmoothDatum_trace
