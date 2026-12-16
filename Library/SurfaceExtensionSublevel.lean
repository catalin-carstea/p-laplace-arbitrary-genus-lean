import SurfaceSmoothExtension

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace PLaplaceGenus.SurfaceExtension

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Nonempty (Boundary M)]

/-- A compact bordered surface is a compact regular sublevel in an actual
Hausdorff smooth boundaryless ambient surface. The signed cylinder reads
the defining function exactly and is a neighborhood of the zero level. -/
theorem exists_compactRegularSublevel :
    ∃ d : Data M,
      IsEmbedding d.inclusion ∧ ContMDiff (𝓡∂ 2) (𝓡 2) ∞ d.inclusion ∧
      IsCompact (range d.inclusion) ∧
      range d.inclusion = {z | d.signedDefiningFunction z ≤ 0} ∧
      ContMDiff (𝓡 2) 𝓘(ℝ) ∞ d.signedDefiningFunction ∧
      IsOpenEmbedding d.cylMap ∧
      (∀ z : d.Space, d.signedDefiningFunction z = 0 → z ∈ range d.cylMap) ∧
      (∀ p : Cylinder M d.a, d.signedDefiningFunction (d.cylMap p) = -p.val.2) ∧
      ∀ z ∈ range d.cylMap, mfderiv (𝓡 2) 𝓘(ℝ) d.signedDefiningFunction z ≠ 0 := by
  obtain ⟨d⟩ := nonempty_data (M := M)
  refine ⟨d, d.inclusion_embedding, d.smooth_inclusion, d.compact_inclusion,
    d.inclusion_sublevel, d.smooth_signedDefiningFunction, d.cyl_openEmbedding, ?_,
    d.signedDefiningFunction_cylinder, ?_⟩
  · intro z hz
    have ht : time z = 0 := neg_eq_zero.mp hz
    rw [d.cyl_range]
    change time z < d.a
    rw [ht]
    exact d.width_pos
  · intro z hz
    rw [d.cyl_range] at hz
    exact d.signedDefiningFunction_mfderiv_ne_zero hz

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.exists_compactRegularSublevel
