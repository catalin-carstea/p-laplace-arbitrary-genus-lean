/-
Backport from Mathlib a7bad5ae, `Mathlib/Topology/Sets/BaseChangeNhds.lean`:
`TopologicalSpace.Compacts.properPreimage` and `properPreimage_mono`.
-/
module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Sets.Compacts

@[expose] public section

namespace TopologicalSpace

open Set

namespace Compacts

variable {α : Type*} [TopologicalSpace α] {β : Type*} [TopologicalSpace β] {f : α → β}
  (proper_f : IsProperMap f)

/-- The preimage of a compact by a proper map as a compact -/
@[simps]
def properPreimage (K : Compacts β) : Compacts α :=
  ⟨f ⁻¹' K.carrier, IsProperMap.isCompact_preimage proper_f K.isCompact'⟩

lemma properPreimage_mono : Monotone (properPreimage proper_f) :=
  fun _ _ ↦ preimage_mono

end Compacts

end TopologicalSpace
