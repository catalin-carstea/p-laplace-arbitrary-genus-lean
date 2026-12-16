import SurfaceJacobianWithinContinuous

/-!
# Boundary-fixing diffeomorphisms of a connected bordered surface preserve orientation

Let `Φ` be a smooth diffeomorphism of a connected bordered surface `M` fixing the
nonempty boundary pointwise. For an oriented chart family covering `M`, the one-sided
chart Jacobian of `Φ` has positive determinant everywhere:

* `boundaryFixingGlobal_det_pos_iff` : the sign of the one-sided chart Jacobian does not
  depend on the source and target charts (chain rules plus positive transitions);
* the set of points where it is positive is open and closed (continuity of the one-sided
  Jacobian plus invertibility), and contains the boundary
  (`surfaceMapJacobianWithin_det_pos_of_boundaryFixing`);
* `surfaceOrientationPreserving_of_boundaryFixing` : hence `SurfaceOrientationPreserving c Φ`.
-/

open Set Filter Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Topology

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

/-- **Chart independence of the sign** of the one-sided chart Jacobian. -/
theorem boundaryFixingGlobal_det_pos_iff
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) {i i' j j' : ι} {x : M}
    (hx : x ∈ (c i).chart.source) (hx' : x ∈ (c i').chart.source)
    (hj : Φ x ∈ (c j).chart.source) (hj' : Φ x ∈ (c j').chart.source) :
    0 < (surfaceMapJacobianWithin c Φ i j x).det ↔
      0 < (surfaceMapJacobianWithin c Φ i' j' x).det := by
  have hs := surfaceMapJacobianWithin_chain_source hc Φ hx hx' hj
  have ht := surfaceMapJacobianWithin_chain hc Φ hx' hj hj'
  have hTs := transitionJacobianWithin_det_pos horient i i' ⟨hx, hx'⟩
  have hTt := transitionJacobianWithin_det_pos horient j j' (x := Φ x) ⟨hj, hj'⟩
  rw [hs, ht, Matrix.det_mul, Matrix.det_mul, mul_pos_iff_of_pos_right hTs,
    mul_pos_iff_of_pos_left hTt]

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- A chart of the family around every point. -/
theorem boundaryFixingGlobal_exists_chart
    (hcover : (⋃ i, (c i).innerSource) = univ) (x : M) :
    ∃ i, x ∈ (c i).chart.source := by
  have hx : x ∈ ⋃ i, (c i).innerSource := hcover ▸ mem_univ x
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact ⟨i, (c i).source_subset ((c i).innerSource_subset_source hi)⟩

/-- The set of points where every one-sided chart Jacobian of `Φ` is positive. -/
def boundaryFixingGlobalPosSet (c : ι → RelativelyCompactSurfaceChart M) (Φ : M → M) : Set M :=
  {x | ∀ i j, x ∈ (c i).chart.source → Φ x ∈ (c j).chart.source →
    0 < (surfaceMapJacobianWithin c Φ i j x).det}

theorem mem_boundaryFixingGlobalPosSet_iff
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) {i j : ι} {x : M}
    (hx : x ∈ (c i).chart.source) (hj : Φ x ∈ (c j).chart.source) :
    x ∈ boundaryFixingGlobalPosSet c Φ ↔ 0 < (surfaceMapJacobianWithin c Φ i j x).det :=
  ⟨fun h => h i j hx hj, fun h _ _ hx' hj' =>
    (boundaryFixingGlobal_det_pos_iff hc horient Φ hx hx' hj hj').1 h⟩

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- Near a point lying in chart `i` with image in chart `j`, the same charts still work. -/
theorem boundaryFixingGlobal_eventually_charts (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) {i j : ι} {x : M}
    (hx : x ∈ (c i).chart.source) (hj : Φ x ∈ (c j).chart.source) :
    ∀ᶠ y in 𝓝 x, y ∈ (c i).chart.source ∧ Φ y ∈ (c j).chart.source :=
  Filter.Eventually.and ((c i).chart.open_source.mem_nhds hx)
    (Φ.continuous.continuousAt.preimage_mem_nhds ((c j).chart.open_source.mem_nhds hj))

theorem isClopen_boundaryFixingGlobalPosSet
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) :
    IsClopen (boundaryFixingGlobalPosSet c Φ) := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hxS
    obtain ⟨i, hx⟩ := boundaryFixingGlobal_exists_chart hcover x
    obtain ⟨j, hj⟩ := boundaryFixingGlobal_exists_chart hcover (Φ x)
    have hneg : (surfaceMapJacobianWithin c Φ i j x).det < 0 := by
      rw [mem_compl_iff, mem_boundaryFixingGlobalPosSet_iff hc horient Φ hx hj] at hxS
      exact lt_of_le_of_ne (not_lt.1 hxS) (surfaceMapJacobianWithin_det_ne_zero hc Φ hx hj)
    filter_upwards [boundaryFixingGlobal_eventually_charts Φ hx hj,
      (continuousAt_surfaceMapJacobianWithin_det hc Φ hx hj).eventually (gt_mem_nhds hneg)]
      with y hy hyneg
    rw [mem_compl_iff, mem_boundaryFixingGlobalPosSet_iff hc horient Φ hy.1 hy.2]
    exact not_lt.2 hyneg.le
  · rw [isOpen_iff_mem_nhds]
    intro x hxS
    obtain ⟨i, hx⟩ := boundaryFixingGlobal_exists_chart hcover x
    obtain ⟨j, hj⟩ := boundaryFixingGlobal_exists_chart hcover (Φ x)
    have hpos : 0 < (surfaceMapJacobianWithin c Φ i j x).det := hxS i j hx hj
    filter_upwards [boundaryFixingGlobal_eventually_charts Φ hx hj,
      (continuousAt_surfaceMapJacobianWithin_det hc Φ hx hj).eventually (lt_mem_nhds hpos)]
      with y hy hypos
    exact (mem_boundaryFixingGlobalPosSet_iff hc horient Φ hy.1 hy.2).2 hypos

/-- **Global positivity of the one-sided Jacobian** of a boundary-fixing diffeomorphism. -/
theorem surfaceMapJacobianWithin_det_pos_of_boundaryFixing_global [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    {i j : ι} {x : M} (hx : x ∈ (c i).chart.source) (hj : Φ x ∈ (c j).chart.source) :
    0 < (surfaceMapJacobianWithin c Φ i j x).det := by
  have hne : (boundaryFixingGlobalPosSet c Φ).Nonempty := by
    obtain ⟨b, hb⟩ := hbd
    obtain ⟨k, hk⟩ := boundaryFixingGlobal_exists_chart hcover b
    have hΦb : Φ b ∈ (c k).chart.source := by rw [hfix b hb]; exact hk
    exact ⟨b, (mem_boundaryFixingGlobalPosSet_iff hc horient Φ hk hΦb).2
      (surfaceMapJacobianWithin_det_pos_of_boundaryFixing hc Φ hfix hb hk)⟩
  have huniv := (isClopen_boundaryFixingGlobalPosSet hc horient hcover Φ).eq_univ hne
  have hxS : x ∈ boundaryFixingGlobalPosSet c Φ := huniv ▸ mem_univ x
  exact hxS i j hx hj

/-- **Boundary-fixing diffeomorphisms preserve orientation.** For an oriented chart family
covering a connected bordered surface with nonempty boundary, a smooth diffeomorphism fixing
the boundary pointwise has positive chart Jacobian at every interior point. -/
theorem surfaceOrientationPreserving_of_boundaryFixing [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) :
    SurfaceOrientationPreserving c Φ := by
  intro i j x hx hΦx hint
  have hxc : x ∈ (c i).chart.source := (c i).source_subset hx
  rw [← surfaceMapJacobianWithin_eq hc _ hxc hint]
  exact surfaceMapJacobianWithin_det_pos_of_boundaryFixing_global hc horient hcover hbd Φ hfix
    hxc ((c j).source_subset hΦx)

/-- The requested pointwise form. -/
theorem surfaceMapJacobian_det_pos_of_boundaryFixing [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (i j : ι) {x : M} (hx : x ∈ (c i).source) (hΦx : Φ x ∈ (c j).source)
    (hint : x ∈ (𝓡∂ 2).interior M) :
    0 < (surfaceMapJacobian c Φ i j x).det :=
  surfaceOrientationPreserving_of_boundaryFixing hc horient hcover hbd Φ hfix i j x hx hΦx hint

end PLaplaceGenus

#print axioms PLaplaceGenus.boundaryFixingGlobal_det_pos_iff
#print axioms PLaplaceGenus.isClopen_boundaryFixingGlobalPosSet
#print axioms PLaplaceGenus.surfaceMapJacobianWithin_det_pos_of_boundaryFixing_global
#print axioms PLaplaceGenus.surfaceOrientationPreserving_of_boundaryFixing
#print axioms PLaplaceGenus.surfaceMapJacobian_det_pos_of_boundaryFixing
