import BoundaryGrowthNaturalGradientContinuity
import HalfBallTrace

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal InnerProductSpace ContDiff

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev F := WithLp 2 (ℝ × ℝ)
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The canonical vector pair built from two scalar coordinates of a
natural field. The default ordering is normal, then tangential. -/
def boundaryPairToChart (a b : ℝ) : E :=
  chartToNormalPlane.symm (WithLp.toLp 2 (a, b))

def boundaryPairToChartL : ℝ × ℝ →L[ℝ] E :=
  chartToNormalPlane.symm.toContinuousLinearMap.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap

set_option maxHeartbeats 2000000 in
/-- The actual weak vector jet associated with a pair of scalar W¹,²
fields, in the chart basis used by the Beltrami regularity theorem. -/
theorem boundaryPair_hasWeakFDerivOn {Ω : Opens E} (U V : W1p Vol Ω 2) :
    let N := fun x => boundaryPairToChart (W1p.value U x) (W1p.value V x)
    let D := fun x => boundaryPairToChartL.comp ((innerSL ℝ (W1p.gradient U x)).prod (innerSL ℝ (W1p.gradient V x)))
    HasWeakFDerivOn Vol Ω N D ∧ MemLp N 2 ((Vol).restrict (Ω : Set E)) ∧
      MemLp D 2 ((Vol).restrict (Ω : Set E)) := by
  intro N D
  have h := ((W1p.hasWeakFDerivOn U).prodMk (W1p.hasWeakFDerivOn V)).clm_comp boundaryPairToChartL
  refine ⟨h, ?_, ?_⟩
  · have hVal := MemLp.of_fst_snd (f := fun x : E => (W1p.value U x, W1p.value V x))
      ⟨Lp.memLp (W1p.value U), Lp.memLp (W1p.value V)⟩
    exact boundaryPairToChartL.comp_memLp' hVal
  · let j₀ := (ContinuousLinearMap.compL ℝ E ℝ (ℝ × ℝ)) (ContinuousLinearMap.inl ℝ ℝ ℝ)
    let j₁ := (ContinuousLinearMap.compL ℝ E ℝ (ℝ × ℝ)) (ContinuousLinearMap.inr ℝ ℝ ℝ)
    let J := ContinuousLinearMap.compL ℝ E (ℝ × ℝ) E boundaryPairToChartL
    let S := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
    have hsum := ((j₀.comp S).comp_memLp' (Lp.memLp (W1p.gradient U))).add
      ((j₁.comp S).comp_memLp' (Lp.memLp (W1p.gradient V)))
    have hD := J.comp_memLp' hsum
    convert hD using 1
    funext x
    apply ContinuousLinearMap.ext
    intro v
    change boundaryPairToChartL (inner ℝ (W1p.gradient U x) v, inner ℝ (W1p.gradient V x) v) =
      boundaryPairToChartL ((inner ℝ (W1p.gradient U x) v, 0) + (0, inner ℝ (W1p.gradient V x) v))
    simp

end PLaplaceGenus

#print axioms PLaplaceGenus.boundaryPair_hasWeakFDerivOn
