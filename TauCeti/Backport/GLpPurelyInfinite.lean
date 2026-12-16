-- Backport companion (not an upstream declaration): a `p ≠ 0` variant of the Tau Ceti 66dd4d8
-- theorem `MeasureTheory.MemLp.ae_eq_zero_restrict_of_forall_measure_eq_zero_or_top`
-- (`TauCeti/MeasureTheory/Function/Lp/Basic.lean`).  The upstream statement relies on the
-- Mathlib a7bad5ae meaning of `MemLp f 0 μ`; in the project's Mathlib 2ddf59c8 it is false at
-- `p = 0`, so the upstream theorem is omitted (see `README.md`).  This variant, under a different
-- name, carries the extra hypothesis `p ≠ 0`, which every caller in this backport has
-- (via `[Fact (1 ≤ p)]`).  The proof is the upstream proof, with the `AEFinStronglyMeasurable` lemma
-- applied by name (it is a plain `def` in the old Mathlib).
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp

public section

namespace MeasureTheory.MemLp

open scoped ENNReal

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [NormedAddCommGroup E]

/-- **Purely infinite sets carry no `Lᵖ` functions for `0 < p < ∞`.** A function in `Lᵖ`,
`0 < p < ∞`, vanishes almost everywhere on a null-measurable set `s` whose measurable subsets all
have measure `0` or `∞`. -/
theorem ae_eq_zero_restrict_of_forall_measure_eq_zero_or_top_of_ne_zero {f : α → E}
    (hf : MemLp f p μ) (hp0 : p ≠ 0) (hp : p ≠ ∞) {s : Set α} (hs : NullMeasurableSet s μ)
    (h : ∀ t ⊆ s, MeasurableSet t → μ t = 0 ∨ μ t = ∞) : f =ᵐ[μ.restrict s] 0 := by
  by_contra hne
  obtain ⟨t, ht, ht0, htfin⟩ :=
    AEFinStronglyMeasurable.exists_measurableSet_measure_pos_lt_top
      ((hf.restrict s).aefinStronglyMeasurable hp0 hp) hne
  rw [Measure.restrict_apply ht] at ht0 htfin
  obtain ⟨u, hut, hu, hμu⟩ := (ht.nullMeasurableSet.inter hs).exists_measurable_subset_ae_eq
  rw [← measure_congr hμu] at ht0 htfin
  exact (h u (hut.trans Set.inter_subset_right) hu).elim ht0.ne' htfin.ne

end MeasureTheory.MemLp
