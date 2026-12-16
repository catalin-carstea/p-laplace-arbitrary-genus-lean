/-
A.1 bridge for the Tau Ceti 66dd4d8 `W1p` API (immersion/build-gn-tauceti-66dd4d8.sh, step 4).

In the A.1 FoundationSupplement copy of `TauCeti.Analysis.Sobolev.W1p.Basic`, the value and gradient
projections are continuous linear maps `W1p.valueL`, `W1p.gradientL`, and `W1p.value`, `W1p.gradient`
are the functions `fun u ↦ W1p.valueL u`, `fun u ↦ W1p.gradientL u`. Tau Ceti 66dd4d8 makes
`W1p.value` and `W1p.gradient` themselves the continuous linear maps, with the same definitions as the
A.1 `W1p.valueL`, `W1p.gradientL` (`Sobolev1JetLp.value.comp (w1pSubmodule mu Omega p).toSubmodule.subtypeL`),
and drops the `L` names. The A.1 modules aliased to 66dd4d8 no longer provide these names, which A.1
modules and the paper modules on the GN import path still use.

This file restores those A.1 names, with their A.1 statements, as abbreviations of the 66dd4d8 maps,
and restores `W1p.toReal_eLpNorm_gradient_mono` of the A.1 `W1p.Basic` (statement and proof copied
from A.1 commit b14d2ca, `packages/conformal-poisson-lean/Proof/FoundationSupplement/TauCeti/
Analysis/Sobolev/W1p/Basic.lean`). It adds no new mathematics: each declaration is the A.1 one.
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic

@[expose] public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {mu : Measure E} {Omega : Opens E} {p : ENNReal} [Fact (1 <= p)]
  [OpensMeasurableSpace E] [mu.IsAddHaarMeasure]

/-- The continuous linear projection from `W1p` to its `Lᵖ` value component (A.1 name; in Tau Ceti
66dd4d8 this map is `W1p.value`). -/
def W1p.valueL : W1p mu Omega p →L[ℝ] Lp ℝ p (mu.restrict Omega) :=
  W1p.value

@[simp]
theorem W1p.valueL_apply (u : W1p mu Omega p) : W1p.valueL u = W1p.value u := (rfl)

/-- The continuous linear projection from `W1p` to its `Lᵖ` weak-gradient component (A.1 name; in
Tau Ceti 66dd4d8 this map is `W1p.gradient`). -/
def W1p.gradientL : W1p mu Omega p →L[ℝ] Lp E p (mu.restrict Omega) :=
  W1p.gradient

@[simp]
theorem W1p.gradientL_apply (u : W1p mu Omega p) : W1p.gradientL u = W1p.gradient u := (rfl)

/-- The `Lᵖ` norm of the weak gradient on subsets of `Ω` is monotone in the subset. -/
theorem W1p.toReal_eLpNorm_gradient_mono (u : W1p mu Omega p) {s t : Set E} (hst : s ⊆ t)
    (ht : t ⊆ (Omega : Set E)) :
    (eLpNorm (W1p.gradient u) p (mu.restrict s)).toReal ≤
      (eLpNorm (W1p.gradient u) p (mu.restrict t)).toReal :=
  ENNReal.toReal_mono
    ((eLpNorm_mono_measure _ (Measure.restrict_mono ht le_rfl)).trans_lt
      (Lp.eLpNorm_lt_top _)).ne
    (eLpNorm_mono_measure _ (Measure.restrict_mono hst le_rfl))

end TauCeti
