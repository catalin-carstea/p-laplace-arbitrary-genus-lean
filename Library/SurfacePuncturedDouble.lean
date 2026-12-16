import SurfaceDoublePuncture

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
set_option quotPrecheck false in
local notation "CP" => ((𝓡 1).prod 𝓘(ℝ))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [Nonempty (Boundary M)]

/-- The punctured compact smooth double retains an exact embedded front
half and a smooth open signed collar about its seam. The chosen puncture
lies in the back interior, outside the retained signed collar. -/
theorem exists_puncturedDouble :
    ∃ (d : Data M) (b : Boundary M),
      CompactSpace (Space d) ∧ ConnectedSpace (Space d) ∧ ConnectedSpace (Punctured d b) ∧
      backPoint d b ∈ range (backInterior d) ∧
      IsEmbedding (retainedFront d b) ∧ ContMDiff HS (𝓡 2) ∞ (retainedFront d b) ∧
      (∀ x, Injective (mfderiv HS (𝓡 2) (retainedFront d b) x)) ∧
      range (retainedFront d b) = {z | 0 ≤ signedTime d z.val} ∧
      IsOpenEmbedding (retainedCylinder d b) ∧ ContMDiff CP (𝓡 2) ∞ (retainedCylinder d b) ∧
      range (retainedCylinder d b) = {z | |signedTime d z.val| < d.a / 4} ∧
      ∀ q, signedTime d (retainedCylinder d b q).val = q.val.2 := by
  obtain ⟨d⟩ := nonempty_data (M := M)
  obtain ⟨b⟩ := ‹Nonempty (Boundary M)›
  exact ⟨d, b, inferInstance, inferInstance, inferInstance, backPoint_mem_backInterior d b,
    retainedFront_embedding d b, retainedFront_smooth d b, retainedFront_mfderiv_injective d b,
    retainedFront_range d b, retainedCylinder_openEmbedding d b, retainedCylinder_smooth d b,
    retainedCylinder_range d b, retainedCylinder_time d b⟩

end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.exists_puncturedDouble
