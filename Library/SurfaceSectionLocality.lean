import SurfaceSupportedSection

open Function MeasureTheory Set TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

section

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

set_option maxHeartbeats 1300000 in
/-- A supported lift depends only on the input values where the weight is nonzero. -/
theorem supportedAtlasSection_eq_of_weightedValue_ae
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤) (j : ι)
    {ρ : M → ℝ} (hsupp : tsupport ρ ⊆ (c j).source)
    (G : W1p volume (c j).domain p →L[ℝ] (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop)
    (hG : ∀ u i, W1p.value ((G u).1 i) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
      fun q => ρ ((c i).coordinates.symm q) *
        W1p.value u ((c j).coordinates ((c i).coordinates.symm q)))
    {u v : W1p volume (c j).domain p}
    (huv : (fun q => ρ ((c j).coordinates.symm q) * W1p.value u q)
      =ᵐ[volume.restrict ((c j).domain : Set ChartPlane)]
        (fun q => ρ ((c j).coordinates.symm q) * W1p.value v q)) :
    G u = G v := by
  let a := toSobolevChartFamily c hc horient
  apply Subtype.ext
  funext i
  apply W1p.ext_value
  apply Lp.ext
  have htarget := ae_mono (Measure.restrict_mono_set volume (a.target_le i j)) huv
  have hpull := (ae_restrict_iff' (a.overlapSource i j).isOpen.measurableSet).1
    ((a.transition i j).ae_comp htarget)
  filter_upwards [hG u i, hG v i,
    ae_restrict_of_ae (s := ((c i).domain : Set ChartPlane)) hpull,
    ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c i).domain.isOpen.measurableSet]
    with q hqu hqv hqp hqd
  rw [hqu, hqv]
  by_cases hw : ρ ((c i).coordinates.symm q) = 0
  · rw [hw, zero_mul, zero_mul]
  · have hxj := hsupp (subset_tsupport _ hw)
    change q ∈ ((c i).domain : Set ChartPlane) at hqd
    rw [← (c i).coordinates_image_source_interior (hc i)] at hqd
    obtain ⟨x, ⟨hxi, hxInt⟩, rfl⟩ := hqd
    have hxC : x ∈ (c i).coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hxi
    have ho : (c i).coordinates x ∈ a.overlapSource i j := by
      refine ⟨x, ⟨⟨hxi, ?_⟩, hxInt⟩, rfl⟩
      rwa [(c i).coordinates.left_inv hxC] at hxj
    have h := hqp ho
    change ρ ((c j).coordinates.symm ((c i).coordinateChange (c j) ((c i).coordinates x))) *
        W1p.value u ((c i).coordinateChange (c j) ((c i).coordinates x)) =
      ρ ((c j).coordinates.symm ((c i).coordinateChange (c j) ((c i).coordinates x))) *
        W1p.value v ((c i).coordinateChange (c j) ((c i).coordinates x)) at h
    rw [symm_coordinateChange_eq ho] at h
    exact h

end

#print axioms supportedAtlasSection_eq_of_weightedValue_ae

end PLaplaceGenus.RelativelyCompactSurfaceChart
