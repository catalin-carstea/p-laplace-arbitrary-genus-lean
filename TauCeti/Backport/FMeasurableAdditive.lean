-- Backport of declarations from Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727 (the Mathlib pinned
-- by Tau Ceti 66dd4d8) that are absent from the project's Mathlib 2ddf59c8:
--  * `MeasurableSpace (Additive α)`, `MeasurableSpace (Multiplicative α)`, `measurable_ofMul`,
--    `measurable_toMul`, `measurable_ofAdd`, `measurable_toAdd`
--    (`Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean`, section TypeTags);
--  * `OpensMeasurableSpace` and `BorelSpace` instances for `Additive α`, `Multiplicative α`
--    (`Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean`); the `BorelSpace` proofs go through
--    the measurable embeddings `Additive.toMul` / `Multiplicative.toAdd` instead of
--    `MeasurableEquiv.additive`.
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

public section

open MeasureTheory

variable {α : Type*}

section TypeTags
variable [MeasurableSpace α]

instance : MeasurableSpace (Additive α) := ‹MeasurableSpace α›.map Additive.ofMul
instance : MeasurableSpace (Multiplicative α) := ‹MeasurableSpace α›.map Multiplicative.ofAdd

lemma measurable_ofMul : Measurable (Additive.ofMul : α → Additive α) := fun _ ↦ id
lemma measurable_toMul : Measurable (Additive.toMul : Additive α → α) := fun _ ↦ id
lemma measurable_ofAdd : Measurable (Multiplicative.ofAdd : α → Multiplicative α) := fun _ ↦ id
lemma measurable_toAdd : Measurable (Multiplicative.toAdd : Multiplicative α → α) := fun _ ↦ id

@[simp] lemma measurableSet_preimage_toMul {s : Set α} :
    MeasurableSet (Additive.toMul ⁻¹' s) ↔ MeasurableSet s := Iff.rfl
@[simp] lemma measurableSet_preimage_toAdd {s : Set α} :
    MeasurableSet (Multiplicative.toAdd ⁻¹' s) ↔ MeasurableSet s := Iff.rfl

theorem measurableEmbedding_toMul : MeasurableEmbedding (Additive.toMul : Additive α → α) where
  injective := Additive.toMul.injective
  measurable := measurable_toMul
  measurableSet_image' s hs := by
    have : (Additive.toMul : Additive α → α) '' s = Additive.ofMul ⁻¹' s := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hx; exact ⟨Additive.ofMul x, hx, rfl⟩
    rw [this]; exact hs

theorem measurableEmbedding_toAdd :
    MeasurableEmbedding (Multiplicative.toAdd : Multiplicative α → α) where
  injective := Multiplicative.toAdd.injective
  measurable := measurable_toAdd
  measurableSet_image' s hs := by
    have : (Multiplicative.toAdd : Multiplicative α → α) '' s = Multiplicative.ofAdd ⁻¹' s := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hx; exact ⟨Multiplicative.ofAdd x, hx, rfl⟩
    rw [this]; exact hs

end TypeTags

section Borel
variable [MeasurableSpace α] [TopologicalSpace α]

instance [OpensMeasurableSpace α] : OpensMeasurableSpace (Additive α) :=
  ⟨MeasurableSpace.generateFrom_le fun _ hs ↦ (IsOpen.measurableSet (α := α) hs)⟩
instance [OpensMeasurableSpace α] : OpensMeasurableSpace (Multiplicative α) :=
  ⟨MeasurableSpace.generateFrom_le fun _ hs ↦ (IsOpen.measurableSet (α := α) hs)⟩

instance [BorelSpace α] : BorelSpace (Additive α) :=
  measurableEmbedding_toMul.borelSpace Topology.IsInducing.id
instance [BorelSpace α] : BorelSpace (Multiplicative α) :=
  measurableEmbedding_toAdd.borelSpace Topology.IsInducing.id

end Borel
