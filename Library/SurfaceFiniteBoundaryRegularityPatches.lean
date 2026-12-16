import SurfaceChartLocalCovector
import SurfaceBoundaryRegularityGluing

noncomputable section

open Set Metric TopologicalSpace
open scoped Manifold ContDiff

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]

/-- The surface patch on which the centered boundary regularity theorem
provides the Euclidean C¹ representative. -/
def RelativelyCompactSurfaceChart.boundaryRegularityPatch
    (c : RelativelyCompactSurfaceChart M) : Set M :=
  c.source ∩ c.coordinates ⁻¹' (chartToNormalPlane ⁻¹'
    ball (chartToNormalPlane c.center.val) (c.radius / 4096))

theorem RelativelyCompactSurfaceChart.isOpen_boundaryRegularityPatch
    (c : RelativelyCompactSurfaceChart M) : IsOpen c.boundaryRegularityPatch := by
  have hcoord : ContinuousOn c.coordinates c.source :=
    c.chart.continuousOn_extend.mono (fun _ hx => by
      simpa only [OpenPartialHomeomorph.extend_source] using c.source_subset hx)
  exact hcoord.isOpen_inter_preimage c.isOpen_source
    (isOpen_ball.preimage chartToNormalPlane.continuous)

theorem RelativelyCompactSurfaceChart.mem_boundaryRegularityPatch_of_center
    (c : RelativelyCompactSurfaceChart M) {x : M} (hx : x ∈ c.source)
    (hcenter : c.center = c.chart x) : x ∈ c.boundaryRegularityPatch :=
  ⟨hx, by
    change chartToNormalPlane (c.chart x).val ∈
      ball (chartToNormalPlane c.center.val) (c.radius / 4096)
    rw [← hcenter]
    exact mem_ball_self (div_pos c.radius_pos (by norm_num))⟩

/-- Patches meeting their actual boundary centers have a finite subcover,
also when the charts have been shrunk to protect coefficient extensions. -/
theorem exists_finite_boundaryRegularityPatches_subfamily [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (c : (𝓡∂ 2).boundary M → RelativelyCompactSurfaceChart M)
    (hmem : ∀ x, x.val ∈ (c x).boundaryRegularityPatch) :
    ∃ s : Finset ((𝓡∂ 2).boundary M),
      ((𝓡∂ 2).interior M) ∪ (⋃ i : ↑s, (c i.val).boundaryRegularityPatch) = univ := by
  classical
  let B := (𝓡∂ 2).boundary M
  have hB : IsCompact B := ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact
  obtain ⟨s, hs⟩ := hB.elim_finite_subcover (fun x : B => (c x).boundaryRegularityPatch)
    (fun x => (c x).isOpen_boundaryRegularityPatch) (fun x hx => mem_iUnion_of_mem ⟨x, hx⟩ (hmem ⟨x, hx⟩))
  refine ⟨s, Subset.antisymm (subset_univ _) ?_⟩
  intro x _
  by_cases hx : x ∈ (𝓡∂ 2).interior M
  · exact Or.inl hx
  · have hxB : x ∈ B := ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).2 hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hs hxB)
    obtain ⟨his, hxi⟩ := mem_iUnion.1 hi
    exact Or.inr (mem_iUnion_of_mem ⟨i, his⟩ hxi)

/-- Compactness of the actual boundary selects finitely many centered
charts whose radius/4096 patches already cover it. The preferred chart at
each center may be supplied, for example to retain a prescribed orientation. -/
theorem exists_finite_boundaryRegularityPatches [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (e : (𝓡∂ 2).boundary M → OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (hsrc : ∀ x, x.val ∈ (e x).source)
    (hatlas : ∀ x, e x ∈ atlas (EuclideanHalfSpace 2) M) :
    ∃ (s : Finset ((𝓡∂ 2).boundary M)) (c : (i : s) → RelativelyCompactSurfaceChart M),
      (∀ i, (c i).chart = e i.val ∧ (c i).center = (c i).chart i.val.val ∧
        (c i).center.val 0 = 0) ∧
      ((𝓡∂ 2).interior M) ∪ (⋃ i, (c i).boundaryRegularityPatch) = univ := by
  classical
  let B := (𝓡∂ 2).boundary M
  have hlocal (x : B) : ∃ c : RelativelyCompactSurfaceChart M,
      c.chart = e x ∧ c.center = c.chart x.val ∧ x.val ∈ c.innerSource :=
    exists_trimmedSurfaceChart (e x) (hsrc x)
  choose c hc hcenter hmem using hlocal
  have hpatch (x : B) : x.val ∈ (c x).boundaryRegularityPatch :=
    (c x).mem_boundaryRegularityPatch_of_center ((c x).innerSource_subset_source (hmem x)) (hcenter x)
  obtain ⟨s, hs⟩ := exists_finite_boundaryRegularityPatches_subfamily c hpatch
  refine ⟨s, fun i => c i.val, ?_, hs⟩
  · intro i
    refine ⟨hc i.val, hcenter i.val, ?_⟩
    exact (c i.val).center_on_model_boundary (hc i.val ▸ hatlas i.val)
      (hc i.val ▸ hsrc i.val) (hcenter i.val) i.val.property

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_finite_boundaryRegularityPatches

#print axioms PLaplaceGenus.exists_finite_boundaryRegularityPatches_subfamily
