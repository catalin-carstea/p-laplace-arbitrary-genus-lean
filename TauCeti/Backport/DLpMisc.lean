-- Backport of declarations from Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727 (the Mathlib pinned
-- by Tau Ceti 66dd4d8) that are absent from the project's Mathlib 2ddf59c8:
--  * `MeasureTheory.memLp_iff_eLpNorm_of_ne_zero`, `memLp_iff_eLpNorm_of_pos`
--    (`Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean`); in the old Mathlib `MemLp f p μ` is
--    by definition `eLpNorm f p μ < ∞`, so both are `Iff.rfl`.
--  * `MeasureTheory.Lp.norm_le_of_ae_bound_top` (`Mathlib/MeasureTheory/Function/LpSpace/Basic.lean`).
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

public section

namespace MeasureTheory

open scoped ENNReal

variable {α ε : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}

lemma memLp_iff_eLpNorm_of_ne_zero [TopologicalSpace ε] [ENorm ε] {f : α → ε} (_hp : p ≠ 0) :
    MemLp f p μ ↔ eLpNorm f p μ < ∞ := Iff.rfl

lemma memLp_iff_eLpNorm_of_pos [TopologicalSpace ε] [ENorm ε] {f : α → ε} (_hp : 0 < p) :
    MemLp f p μ ↔ eLpNorm f p μ < ∞ := Iff.rfl

theorem Lp.norm_le_of_ae_bound_top {E : Type*} [NormedAddCommGroup E] {f : Lp E ∞ μ} {C : ℝ}
    (hC : 0 ≤ C) (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound hfC)

end MeasureTheory
