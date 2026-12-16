-- Backport of `isInvertible_fderivWithin_writtenInExtChartAt` from
-- `Mathlib/Geometry/Manifold/MFDeriv/Basic.lean` of Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727,
-- missing from the project's Mathlib 2ddf59c8. Statement and proof copied (the proof uses
-- `mdifferentiableAt_of_mfderiv_injective`, which exists in the old Mathlib).
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic

@[expose] public section

open Function Set

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- From `Mathlib/Geometry/Manifold/MFDeriv/Basic.lean` (Mathlib a7bad5ae). -/
lemma isInvertible_fderivWithin_writtenInExtChartAt {f : M → M'} {p : M}
    (hf : (mfderiv I I' f p).IsInvertible) :
    (fderivWithin 𝕜 (writtenInExtChartAt I I' p f) (range I) (extChartAt I p p)).IsInvertible := by
  rw [mfderiv, ite_eq_left (mdifferentiableAt_of_mfderiv_injective hf.injective)] at hf
  exact hf
