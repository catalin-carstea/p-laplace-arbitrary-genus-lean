import SurfaceSobolevAtlas

open Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

set_option maxHeartbeats 1300000 in
/-- Values in a covering subfamily determine every compatible atlas section. -/
theorem eq_of_covering_coordinates
    {M ι κ : Type*} [Fintype κ] [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (k : κ → ι) (hcover : (⋃ j, (c (k j)).source) = univ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)
    {u v : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop}
    (huv : ∀ j, u.1 (k j) = v.1 (k j)) : u = v := by
  let a := toSobolevChartFamily c hc horient
  apply Subtype.ext
  funext i
  apply W1p.ext_value
  apply Lp.ext
  have hlocal (j : κ) : ∀ᵐ q ∂(volume : Measure ChartPlane),
      q ∈ a.overlapSource i (k j) → W1p.value (u.1 i) q = W1p.value (v.1 i) q := by
    apply (ae_restrict_iff' (a.overlapSource i (k j)).isOpen.measurableSet).1
    filter_upwards [a.value_overlap_of_compatible hpTop u.1 u.2 i (k j),
      a.value_overlap_of_compatible hpTop v.1 v.2 i (k j)] with q huq hvq
    exact huq.trans ((congrArg (fun s : W1p volume (a.domain (k j)) p =>
      W1p.value s ((a.transition i (k j)).toFun q)) (huv j)).trans hvq.symm)
  have hlocal' (j : κ) := ae_restrict_of_ae (s := ((c i).domain : Set ChartPlane)) (hlocal j)
  filter_upwards [Filter.eventually_all.mpr hlocal',
    ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c i).domain.isOpen.measurableSet]
    with q hq hqd
  change q ∈ ((c i).domain : Set ChartPlane) at hqd
  rw [← (c i).coordinates_image_source_interior (hc i)] at hqd
  obtain ⟨x, ⟨hxs, hxI⟩, rfl⟩ := hqd
  have hxU : x ∈ ⋃ j, (c (k j)).source := hcover ▸ mem_univ x
  obtain ⟨j, hxj⟩ := mem_iUnion.1 hxU
  exact hq j ⟨x, ⟨⟨hxs, hxj⟩, hxI⟩, rfl⟩

#print axioms eq_of_covering_coordinates

end PLaplaceGenus.RelativelyCompactSurfaceChart
