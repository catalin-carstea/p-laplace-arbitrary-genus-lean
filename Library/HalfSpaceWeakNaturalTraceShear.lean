import WeakNaturalTraceShear
import HalfSpaceNaturalShearTrace
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.Extension

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev F := WithLp 2 (ℝ × ℝ)
local notation "Vol" => (volume : Measure F)
local notation "H" => normalHalfSpace (E := ℝ) 0
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 2000000 in
/-- The graph term of a half-space Sobolev normal field is itself
Sobolev, with the expected value on the half-space. The even extension
is used solely for the whole-space difference-quotient argument. -/
theorem exists_halfSpace_weakNaturalTraceGraph
    {s : ℝ} (hs : 0 ≤ s) (u : W1p Vol H 2) {B : F → ℝ}
    (hB : ContDiff ℝ 1 B) (hBc : HasCompactSupport B) :
    ∃ g : W1p Vol H 2, (W1p.value g : F → ℝ) =ᵐ[(Vol).restrict (H : Set F)]
      fun x => naturalTraceGraph hs (B x) (W1p.value u x) := by
  let n := W1p.extendByReflectionL 0 u
  let e := stdOrthonormalBasis ℝ F
  obtain ⟨D, hD, hf, hD₂⟩ := exists_weakFDerivOn_naturalTraceGraph_comp e hs n hB hBc
  have hf' : MemLp (fun x => naturalTraceGraph hs (B x) (W1p.value n x)) 2
      ((Vol).restrict ((⊤ : Opens F) : Set F)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hf
  have hD₂' : MemLp D 2 ((Vol).restrict ((⊤ : Opens F) : Set F)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hD₂
  obtain ⟨g, hg, _⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hf' hD₂' hD
  let gH := W1p.restrictL (le_top : H ≤ ⊤) g
  have hres := W1p.value_restrictL_ae (le_top : H ≤ ⊤) n
  rw [show W1p.restrictL (le_top : H ≤ ⊤) n = u from W1p.restrictL_extendByReflectionL 0 u] at hres
  refine ⟨gH, ?_⟩
  filter_upwards [W1p.value_restrictL_ae (le_top : H ≤ ⊤) g, hres,
    hg.filter_mono (ae_mono (Measure.restrict_mono_set Vol (show (H : Set F) ⊆ (⊤ : Opens F) from le_top)))]
    with x h₁ h₂ h₃
  rw [show W1p.value gH x = W1p.value g x from h₁, h₃, ← h₂]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_halfSpace_weakNaturalTraceGraph
