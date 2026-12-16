import SurfaceClosedOverlapJet
import CompactTransitionBounds

noncomputable section

set_option maxHeartbeats 4900000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function TauCeti
open scoped NNReal ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
private theorem exists_lipschitzOnWith_coordinateClosedOverlap
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i j : ι) {f : ChartPlane → V}
    (h : ContDiffOn ℝ 1 f ((c i).coordinateChange (c j)).source) :
    ∃ L : ℝ≥0, LipschitzOnWith L f ((c i).coordinateClosedOverlap (c j)) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((c i).isCompact_coordinateClosedOverlap (c j))
  intro x hx
  let F := (c i).coordinateChange (c j)
  have hsub := (c i).coordinateClosedOverlap_subset_changeSource (c j)
  have hs : F.source ∈ 𝓝[range (𝓡∂ 2)] x :=
    (𝓡∂ 2).extendCoordChange_source_mem_nhdsWithin (hsub hx)
  have hf := (h x (hsub hx)).mono_of_mem_nhdsWithin hs
  obtain ⟨L, s, hs, hL⟩ := hf.exists_lipschitzOnWith (𝓡∂ 2).convex_range
  have ht : F.source ⊆ range (𝓡∂ 2) :=
    (𝓡∂ 2).extendCoordChange_source.trans_subset (image_subset_range _ _)
  exact ⟨L, s, nhdsWithin_mono _ (hsub.trans ht) hs, hL⟩

include hc in
/-- The closed transition and both transition derivatives are Lipschitz
on the compact doubly covered set. The same bound controls the two
derivative suprema. -/
theorem exists_bound_surfaceClosedTransition (i j : ι) :
    let F := (c i).coordinateChange (c j)
    let D := surfaceTransitionFirst c i j
    let Q := surfaceTransitionSecond c i j
    let K := (c i).coordinateClosedOverlap (c j)
    ∃ L : ℝ≥0, 1 ≤ L ∧ LipschitzOnWith L F K ∧
      LipschitzOnWith L D K ∧ LipschitzOnWith L Q K ∧
      (∀ x ∈ K, ‖D x‖ ≤ L) ∧ ∀ x ∈ K, ‖Q x‖ ≤ L := by
  intro F D Q K
  have hF : ContDiffOn ℝ ∞ F F.source :=
    (𝓡∂ 2).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas (hc i))
      (IsManifold.subset_maximalAtlas (hc j))
  have hu : UniqueDiffOn ℝ F.source := (𝓡∂ 2).uniqueDiffOn_extendCoordChange_source
  have hD : ContDiffOn ℝ 2 D F.source := hF.fderivWithin hu (by simp)
  have hQ : ContDiffOn ℝ 1 Q F.source := hD.fderivWithin hu (by norm_num)
  obtain ⟨L₀, h₀⟩ := exists_lipschitzOnWith_coordinateClosedOverlap c i j
    (hF.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
  obtain ⟨L₁, h₁⟩ := exists_lipschitzOnWith_coordinateClosedOverlap c i j
    (hD.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num))
  obtain ⟨L₂, h₂⟩ := exists_lipschitzOnWith_coordinateClosedOverlap c i j hQ
  exact exists_jointLipschitzBound ((c i).isCompact_coordinateClosedOverlap (c j)) h₀ h₁ h₂

#print axioms exists_bound_surfaceClosedTransition

end PLaplaceGenus.DirichletHolder
