import SurfaceInteriorTestTrace

open Function MeasureTheory Set TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Distributions

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

private abbrev H := normalHalfSpace (E := ℝ) 0

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Pulling back a half-space test whose weighted representative already extends to
a smooth interior function gives a smooth interior section of the atlas. -/
theorem isSmoothInteriorSection_supported_halfSpaceTest
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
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
    (φ : 𝓓(H, ℝ)) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hfI : tsupport f ⊆ (𝓡∂ 2).interior M)
    (hfval : ∀ x, f x = ρ x * φ (chartToNormalPlane ((c j).coordinates x))) :
    IsSmoothInteriorSection c hc horient hpTop
      (G ((c j).fromNormalHalfSpaceL p (W1p.ofTestFunctionₗ volume H p φ))) := by
  let a := toSobolevChartFamily c hc horient
  let d := c j
  let v := d.fromNormalHalfSpaceL p (W1p.ofTestFunctionₗ volume H p φ)
  refine ⟨f, hf, hfc, hfI, fun i => ?_⟩
  let e := chartToNormalPlane.toAffineIsometryEquiv
  have hν : MeasurePreserving (⇑e) (volume.restrict (d.domain : Set ChartPlane))
      (volume.restrict (d.normalDomain : Set NormalPlane)) :=
    d.domain_eq_preimage_normalDomain ▸ e.measurePreserving.restrict_preimage
      d.normalDomain.isOpen.measurableSet
  have hv := (d.value_fromNormalHalfSpaceL_ae (W1p.ofTestFunctionₗ volume H p φ)).trans
    (hν.quasiMeasurePreserving.ae_eq_comp (ae_mono
      (Measure.restrict_mono_set volume d.normalDomain_le)
      (W1p.value_ofTestFunctionₗ_ae (p := p) φ)))
  have htarget := ae_mono (Measure.restrict_mono_set volume (a.target_le i j)) hv
  have hpull := (ae_restrict_iff' (a.overlapSource i j).isOpen.measurableSet).1
    ((a.transition i j).ae_comp htarget)
  filter_upwards [hG v i, ae_restrict_of_ae (s := ((c i).domain : Set ChartPlane)) hpull,
    ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c i).domain.isOpen.measurableSet]
    with q hq hqp hqd
  change W1p.value ((G v).1 i) q = f ((c i).coordinates.symm q)
  rw [hq, hfval]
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
    exact congrArg (_ * ·) (hqp ho)

#print axioms isSmoothInteriorSection_supported_halfSpaceTest

end PLaplaceGenus.RelativelyCompactSurfaceChart
