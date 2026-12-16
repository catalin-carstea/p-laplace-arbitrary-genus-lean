import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Convex.Uniform.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import WeakClusterFilter
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

noncomputable section

set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Set TopologicalSpace NormedSpace
open scoped ENNReal NNReal Topology

namespace PLaplaceGenus

open TauCeti

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- A strong L² limit of Sobolev values belongs to H¹ if the gradients
stay bounded. The same gradient bound passes to the limit. -/
theorem exists_W1p_of_tendsto_value_of_gradient_bound
    {l : Filter I} [l.NeBot] (u : I → W1p μ Ω 2)
    (f : Lp ℝ 2 (μ.restrict Ω)) (hf : Tendsto (fun i => W1p.value (u i)) l (𝓝 f))
    {R : ℝ} (hgrad : ∀ᶠ i in l, ‖W1p.gradient (u i)‖ ≤ R) :
    ∃ v : W1p μ Ω 2, W1p.value v = f ∧ ‖W1p.gradient v‖ ≤ R := by
  let V := W1p μ Ω 2
  let Y := Lp ℝ 2 (μ.restrict Ω)
  have hRef : Surjective (inclusionInDoubleDual ℝ V) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hV : ∀ᶠ i in l, ‖W1p.value (u i)‖ < ‖f‖ + 1 :=
    hf.norm.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
  have hBound : ∀ᶠ i in l, ‖u i‖ ≤ ‖f‖ + 1 + R := by
    filter_upwards [hV, hgrad] with i hi hi'
    exact (W1p.norm_le_norm_value_add_norm_gradient (u i)).trans (add_le_add hi.le hi')
  obtain ⟨v, l', hl', hne, hv⟩ := exists_weak_tendsto_subfilter_of_reflexive hRef u hBound
  let _ := hne
  have hWeak := weak_tendsto_clm_comp hv (W1p.valueL (mu := μ) (Omega := Ω) (p := 2))
  have hStrong := ((toWeakSpaceCLM ℝ Y).continuous.tendsto f).comp (hf.mono_left hl')
  have hEq : W1p.value v = f :=
    (toWeakSpace ℝ Y).injective (tendsto_nhds_unique hWeak hStrong)
  let G := W1p.gradientL (mu := μ) (Omega := Ω) (p := 2)
  let ball := Metric.closedBall (0 : Lp E 2 (μ.restrict Ω)) R
  have hClosed : IsClosed (G ⁻¹' ball) := Metric.isClosed_closedBall.preimage G.continuous
  have hConvex : Convex ℝ (G ⁻¹' ball) := (convex_closedBall _ _).linear_preimage G.toLinearMap
  have hMem : ∀ᶠ i in l', u i ∈ G ⁻¹' ball := by
    filter_upwards [hgrad.filter_mono hl'] with i hi
    simpa [ball, G] using hi
  have hGradV := mem_of_weak_tendsto_of_isClosed_convex hv hClosed hConvex hMem
  exact ⟨v, hEq, by simpa [ball, G] using hGradV⟩

#print axioms exists_W1p_of_tendsto_value_of_gradient_bound

end PLaplaceGenus
