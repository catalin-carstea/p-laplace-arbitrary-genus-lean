import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace PLaplaceGenus

/-- A uniformly L²-bounded family cannot leave L² in a strong
lower-exponent limit. This uses an a.e. convergent subsequence and Fatou. -/
theorem memLp_two_of_tendsto_Lp_and_norm_bound
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {ν : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Lp F p ν} {u : ℕ → Lp F p ν} (hlim : Tendsto u atTop (𝓝 f))
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hBound : ∀ n, eLpNorm (u n : X → F) 2 ν ≤ C) :
    MemLp (f : X → F) 2 ν ∧ eLpNorm (f : X → F) 2 ν ≤ C := by
  obtain ⟨σ, _, hσ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have h := Lp.eLpNorm_le_of_ae_tendsto (p := 2) (u := atTop)
    (Eventually.of_forall fun n => hBound (σ n))
    (fun n => Lp.aestronglyMeasurable (u (σ n))) (Lp.aestronglyMeasurable f) hσ
  have hm : MemLp (f : X → F) 2 ν := lt_of_le_of_lt h (lt_top_iff_ne_top.2 hC)
  exact And.intro hm h

end PLaplaceGenus

#print axioms PLaplaceGenus.memLp_two_of_tendsto_Lp_and_norm_bound
