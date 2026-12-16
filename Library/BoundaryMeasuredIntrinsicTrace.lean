import SurfaceIntrinsicSmoothDatumTrace
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

noncomputable section

open Function MeasureTheory Set TauCeti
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

local notation "Test" => C^∞⟮𝓡 1, Bd M; 𝓘(ℝ), ℝ⟯
local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc ho hp hpTop

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic smooth boundary tests enter the actual weak trace
space linearly. The map agrees with every continuous bulk representative
that has the specified restriction. -/
theorem exists_intrinsicSmoothDatum_traceLinear :
    ∃ S : Test →ₗ[ℝ] BoundaryTraceSpace (p := p) c hc,
      ∀ (k : Test) (f : M → ℝ) (z : V), Continuous f →
        (∀ x : Bd M, f x.val = k x) →
        (∀ i, (W1p.value (z.val i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
          f ∘ (c i).coordinates.symm) → S k = T z := by
  classical
  choose f z hf hfb hz hUniq using fun k : Test =>
    exists_intrinsicSmoothDatum_trace c hc ho hp hpTop k.contMDiff
  have hadd (k l : Test) : T (z (k + l)) = T (z k) + T (z l) := by
    rw [← map_add]
    symm
    apply hUniq (k + l) (f k + f l) (z k + z l) ((hf k).continuous.add (hf l).continuous)
    · intro x
      change f k x.val + f l x.val = k x + l x
      rw [hfb k x, hfb l x]
    · intro i
      change (W1p.value ((z k).val i + (z l).val i) : ChartPlane → ℝ) =ᵐ[_] _
      rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
      filter_upwards [Lp.coeFn_add (W1p.value ((z k).val i)) (W1p.value ((z l).val i)),
        hz k i, hz l i] with q hsum hqk hql
      exact hsum.trans (congrArg₂ (· + ·) hqk hql)
  have hsmul (s : ℝ) (k : Test) : T (z (s • k)) = s • T (z k) := by
    rw [← map_smul]
    symm
    apply hUniq (s • k) (s • f k) (s • z k) ((hf k).continuous.const_smul s)
    · intro x
      change s • f k x.val = s • k x
      rw [hfb k x]
    · intro i
      change (W1p.value (s • (z k).val i) : ChartPlane → ℝ) =ᵐ[_] _
      rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
      filter_upwards [Lp.coeFn_smul s (W1p.value ((z k).val i)), hz k i] with q hsm hq
      exact hsm.trans (congrArg (s • ·) hq)
  refine ⟨{ toFun := fun k => T (z k), map_add' := hadd, map_smul' := hsmul }, ?_⟩
  intro k F z' hF hFk hRead
  exact (hUniq k F z' hF hFk hRead).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_intrinsicSmoothDatum_traceLinear
