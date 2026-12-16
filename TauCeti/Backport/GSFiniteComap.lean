-- Backport from Mathlib a7bad5ae (absent from the project's Mathlib 2ddf59c8):
-- * `MeasureTheory.nullMeasurableSet_sum` (`Mathlib/MeasureTheory/Measure/Sum.lean`);
-- * `MeasureTheory.Measure.comap_sum'`, `comap_sum` (`Mathlib/MeasureTheory/Measure/Comap.lean`);
-- * the instance `SFinite (μ.comap f)` (`Mathlib/MeasureTheory/Measure/Typeclasses/SFinite.lean`).
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Sum

@[expose] public section

open Set Function Filter

namespace MeasureTheory

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] {s : Set α} {μ : ι → Measure α}

/-- From `Mathlib/MeasureTheory/Measure/Sum.lean` (Mathlib a7bad5ae). -/
@[simp]
theorem nullMeasurableSet_sum [Countable ι] :
    NullMeasurableSet s (Measure.sum μ) ↔ ∀ i, NullMeasurableSet s (μ i) := by
  refine ⟨fun h i => h.mono (Measure.le_sum μ i), fun h ↦ ?_⟩
  refine ⟨⋂ i, toMeasurable (μ i) s, by measurability, ?_⟩
  simp_rw [eventuallyEqSet_iff, Measure.ae_sum_iff, ← eventuallyEqSet_iff]
  refine fun i ↦ EventuallySubset.antisymm ?_ ?_
  · exact (Set.subset_iInter fun i ↦ subset_toMeasurable (μ i) s).eventuallySubset
  · exact (Set.iInter_subset _ i).eventuallySubset.trans (h i).toMeasurable_ae_eq.subset

namespace Measure

variable {f : β → α}

/-- From `Mathlib/MeasureTheory/Measure/Comap.lean` (Mathlib a7bad5ae). -/
theorem comap_sum' {μ : ι → Measure α}
    (hf : ∀ s, MeasurableSet s → NullMeasurableSet (f '' s) (sum μ)) :
    comap f (sum μ) = sum fun i ↦ comap f (μ i) := by
  have hμ i s hs := (hf s hs).mono (le_sum μ i)
  by_cases hfi : Injective f
  · ext1 s hs
    simp +contextual [sum_apply₀, comap_apply₀, hs, hfi, hf, hμ]
  · simp [comap_undef, hfi]

/-- From `Mathlib/MeasureTheory/Measure/Comap.lean` (Mathlib a7bad5ae). -/
theorem comap_sum [Countable ι] {μ : ι → Measure α}
    (hf : ∀ i s, MeasurableSet s → NullMeasurableSet (f '' s) (μ i)) :
    comap f (sum μ) = sum fun i ↦ comap f (μ i) :=
  comap_sum' fun s hs ↦ nullMeasurableSet_sum.mpr fun i ↦ hf i s hs

/-- From `Mathlib/MeasureTheory/Measure/Typeclasses/SFinite.lean` (Mathlib a7bad5ae). -/
instance {μ : Measure α} [SFinite μ] (f : β → α) : SFinite (μ.comap f) := by
  by_cases hf : ∀ t, MeasurableSet t → NullMeasurableSet (f '' t) μ
  · rw [← sum_sfiniteSeq μ, comap_sum]
    · exact sfinite_sum_of_countable _
    · exact fun n t ht ↦ (hf t ht).mono (sfiniteSeq_le _ _)
  · rw [comap_undef (mt And.right hf)]
    infer_instance

end Measure

end MeasureTheory
