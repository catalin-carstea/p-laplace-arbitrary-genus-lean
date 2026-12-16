module

public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Analysis.Complex.Basic
import Proof.FoundationSupplement.TauCeti.Topology.Homotopy.Covering
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.Clopen

public section

open Set Function TopologicalSpace

noncomputable section

namespace PLaplaceGenus

/-- Every proper local homeomorphism of the plane is an actual homeomorphism. -/
theorem exists_homeomorph_of_proper_localHomeomorph {f : ℂ → ℂ}
    (hf : IsLocalHomeomorph f) (hp : IsProperMap f) :
    ∃ e : ℂ ≃ₜ ℂ, ⇑e = f := by
  have hCover : IsCoveringMap f := by
    apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
    apply hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn _ hf.isLocalHomeomorphOn
    intro x _
    exact (hp.isCompact_preimage isCompact_singleton).finite
      (hf.isLocalHomeomorphOn.isDiscrete_of_image
        (subsingleton_singleton.anti (image_preimage_subset _ _)).isDiscrete)
  have hRange : IsClopen (range f) := by
    rw [← image_univ]
    exact ⟨hp.isClosedMap _ isClosed_univ, hf.isOpenMap _ isOpen_univ⟩
  have hSurj : Surjective f := range_eq_univ.1 (hRange.eq_univ ⟨f 0, ⟨0, rfl⟩⟩)
  exact ⟨hf.toHomeomorphOfBijective ⟨hCover.injective, hSurj⟩, rfl⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_homeomorph_of_proper_localHomeomorph
