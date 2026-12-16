import SurfacePartition

noncomputable section

open Set
open scoped Manifold ContDiff

namespace PLaplaceGenus

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- Choose finitely many local forcing windows over the compact closure
and a smooth partition subordinate to those same windows. -/
theorem exists_surfaceForcing_finite_subordinate
    (D₁ : Set M) (hD₁ : IsCompact (closure D₁)) (W : ↥(closure D₁) → Set M)
    (hW : ∀ x, IsOpen (W x)) (hmem : ∀ x, x.val ∈ W x)
    (hComp : ∀ x, ∃ K, IsCompact K ∧ W x ⊆ K) :
    ∃ s : Finset (closure D₁ : Set M),
      ∃ χ : SmoothPartitionOfUnity s (𝓡∂ 2) M (closure D₁),
        χ.IsSubordinate (fun i => W i.val) ∧ ∀ i, HasCompactSupport (χ i) := by
  have hcover : closure D₁ ⊆ ⋃ x, W x := by
    intro x hx
    exact mem_iUnion_of_mem ⟨x, hx⟩ (hmem ⟨x, hx⟩)
  obtain ⟨s, hs⟩ := hD₁.elim_finite_subcover W hW hcover
  have hs' : closure D₁ ⊆ ⋃ i : s, W i.val := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hs hx)
    obtain ⟨his, hxi⟩ := mem_iUnion.1 hi
    exact mem_iUnion_of_mem ⟨i, his⟩ hxi
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 2)
    isClosed_closure (fun i : s => W i.val) (fun i => hW i.val) hs'
  refine ⟨s, χ, hχ, fun i => ?_⟩
  obtain ⟨K, hK, hWK⟩ := hComp i.val
  exact hK.of_isClosed_subset (isClosed_tsupport (χ i)) ((hχ i).trans hWK)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceForcing_finite_subordinate
