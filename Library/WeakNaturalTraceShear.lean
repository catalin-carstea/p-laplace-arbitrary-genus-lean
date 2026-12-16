import NaturalTraceGraphUniformDifference
import WeakFDerivBasisUniformDifference

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace Gradient

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The scalar graph term of the boundary shear is a W¹,² field for a
Sobolev normal component and compactly supported smooth trace parameter.
The whole-space argument uses difference quotients, including at the
singular value of the graph. -/
theorem exists_weakFDerivOn_naturalTraceGraph_comp
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {s : ℝ} (hs : 0 ≤ s) (n : W1p μ ⊤ 2)
    {B : E → ℝ} (hB : ContDiff ℝ 1 B) (hBc : HasCompactSupport B) :
    let f := fun x => naturalTraceGraph hs (B x) (W1p.value n x)
    ∃ D : E → E →L[ℝ] ℝ, HasWeakFDerivOn μ ⊤ f D ∧ MemLp f 2 μ ∧ MemLp D 2 μ := by
  intro f
  obtain ⟨hf, C, hCtop, hDiff⟩ := memLp_naturalTraceGraph_and_uniform_diffquot hs n hB hBc
  obtain ⟨D, hD, hD₂⟩ := exists_weakFDerivOn_of_uniform_diffquot e hf hCtop hDiff
  exact ⟨D, hD, hf, hD₂⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_weakFDerivOn_naturalTraceGraph_comp
