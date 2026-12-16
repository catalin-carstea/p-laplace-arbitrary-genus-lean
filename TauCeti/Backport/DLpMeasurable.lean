-- Backport of declarations from Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727 (the Mathlib pinned
-- by Tau Ceti 66dd4d8) that are absent from the project's Mathlib 2ddf59c8
-- (`Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean`):
--  * `MeasureTheory.aestronglyMeasurable_of_eLpNorm_lt_top`;
--  * `MeasureTheory.memLp_iff_eLpNorm_of_isFiniteMeasure` (in the old Mathlib `MemLp f p μ` is by
--    definition `eLpNorm f p μ < ∞`, so it is `Iff.rfl`).
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

@[expose] public section

namespace MeasureTheory

open scoped ENNReal

variable {α ε : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}

theorem aestronglyMeasurable_of_eLpNorm_lt_top [TopologicalSpace ε] [ENorm ε]
    {f : α → ε} (h : eLpNorm f p μ < ∞) : AEStronglyMeasurable f μ :=
  aestronglyMeasurable_of_eLpNorm_ne_top h.ne

lemma memLp_iff_eLpNorm_of_isFiniteMeasure [TopologicalSpace ε] [ENorm ε] [IsFiniteMeasure μ] {f : α → ε} :
    MemLp f p μ ↔ eLpNorm f p μ < ∞ := Iff.rfl

end MeasureTheory
