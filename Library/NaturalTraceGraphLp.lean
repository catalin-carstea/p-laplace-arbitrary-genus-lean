import NaturalTraceGraphGrowth
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace Gradient

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem graph_secant_l2_bound {s : ℝ} (hs : 0 ≤ s) {M b c n m : ℝ}
    (hM : 0 ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) :
    |naturalTraceGraph hs b m - naturalTraceGraph hs c n| ≤
      (s / 2) * |m - n| +
        ((1 + s / 2) * (1 + s) * (2 + 2 * M) ^ s) * (1 + |n|) * |b - c| := by
  have hL := (lipschitz_naturalTraceGraph hs b).dist_le_mul m n
  change dist (naturalTraceGraph hs b m) (naturalTraceGraph hs b n) ≤ (s / 2) * dist m n at hL
  rw [Real.dist_eq, Real.dist_eq] at hL
  exact (abs_sub_le _ _ _).trans
    (add_le_add hL (naturalTraceGraph_parameter_linear_growth hs hM hb hc n))

set_option maxHeartbeats 1500000 in
/-- The graph term itself is square integrable before proving any shear
derivative. The free normal component is in L² and the smooth parameter
has compact support. -/
theorem memLp_naturalTraceGraph_comp
    {s : ℝ} (hs : 0 ≤ s) {N B : E → ℝ} (hNLp : MemLp N 2 μ)
    (hB : Continuous B) (hBc : HasCompactSupport B) :
    MemLp (fun x => naturalTraceGraph hs (B x) (N x)) 2 μ := by
  let G := fun y : ℝ × ℝ => naturalTraceGraph hs y.1 y.2
  have hG : Continuous G := continuous_naturalTraceGraph hs
  let H₀ := fun x => naturalTraceGraph hs (B x) 0
  have hH₀C : Continuous H₀ := by
    change Continuous (G ∘ fun x : E => (B x, (0 : ℝ)))
    exact hG.comp (hB.prodMk continuous_const)
  have hH₀c : HasCompactSupport H₀ := by
    have he : H₀ = (fun b : ℝ => naturalTraceGraph hs b 0) ∘ B := rfl
    rw [he]
    apply hBc.comp_left
    simpa [naturalTraceNormal, naturalTraceTangent] using naturalTraceGraph_read hs 0 0
  have hH₀ : MemLp H₀ 2 μ := hH₀C.memLp_of_hasCompactSupport hH₀c
  let f := fun x => naturalTraceGraph hs (B x) (N x)
  have hfAsm : AEStronglyMeasurable f μ := by
    change AEStronglyMeasurable (G ∘ fun x : E => (B x, N x)) μ
    exact hG.comp_aestronglyMeasurable (hB.aestronglyMeasurable.prodMk hNLp.aestronglyMeasurable)
  have hf : MemLp f 2 μ := by
    refine ((hNLp.norm.const_mul (s / 2)).add hH₀.norm).mono' hfAsm ?_
    filter_upwards with x
    have hL := (lipschitz_naturalTraceGraph hs (B x)).dist_le_mul (N x) 0
    change dist (f x) (H₀ x) ≤ (s / 2) * dist (N x) 0 at hL
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hL
    simpa only [Real.norm_eq_abs, sub_zero, Pi.add_apply] using
      ((abs_sub_le (f x) (H₀ x) 0).trans
        (add_le_add (by simpa only [sub_zero] using hL)
          (show |H₀ x - 0| ≤ |H₀ x| by rw [sub_zero])))
  exact hf

end PLaplaceGenus

#print axioms PLaplaceGenus.memLp_naturalTraceGraph_comp
