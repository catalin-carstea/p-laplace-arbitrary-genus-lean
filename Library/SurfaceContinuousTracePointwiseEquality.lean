import SurfaceContinuousSobolevRepresentative
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal ContDiff Manifold

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤) (hp : 1 < p)

local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc ho hp hpTop

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
/-- Equality of the canonical Sobolev traces of two continuous bulk values
is pointwise equality of the same functions on the whole actual boundary. -/
theorem continuousSurface_eqOn_boundary_of_sameTrace
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (u z : V) (hT : T u = T z) {F f : M → ℝ}
    (hF : Continuous F) (hf : Continuous f)
    (hu : ∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      F ∘ (c i).coordinates.symm)
    (hz : ∀ i, (W1p.value (z.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      f ∘ (c i).coordinates.symm) :
    EqOn F f ((𝓡∂ 2).boundary M) := by
  have hT' : T (u - z) = 0 := (map_sub T u z).trans (sub_eq_zero.mpr hT)
  have hsub (i : ι) : (W1p.value ((u - z).1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      (F - f) ∘ (c i).coordinates.symm := by
    change (W1p.value (u.1 i - z.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i] _
    rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
    filter_upwards [Lp.coeFn_sub (W1p.value (u.1 i)) (W1p.value (z.1 i)), hu i, hz i]
      with q hq huq hzq
    rw [hq, Pi.sub_apply, huq, hzq]
    rfl
  intro x hx
  have hxI := ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).1 hx
  exact sub_eq_zero.mp (DirichletHolder.surface_eq_zero_at_boundary_of_zeroTrace c hc ho hpTop hp
    hcover (u - z) hT' (hF.sub hf) hsub x hxI)

end PLaplaceGenus

#print axioms PLaplaceGenus.continuousSurface_eqOn_boundary_of_sameTrace
