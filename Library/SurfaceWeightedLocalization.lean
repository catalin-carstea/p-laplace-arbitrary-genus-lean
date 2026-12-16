import SurfaceLocalizedZeroTrace

open MeasureTheory Set Metric TopologicalSpace TauCeti
open scoped ENNReal ContDiff Gradient Manifold

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

/-- Pulling back a normal localization preserves the values weighted by a function
supported in the inner chart source, provided the cutoff is one on that support. -/
theorem weightedValue_fromNormalHalfSpaceL_contDiffSMulL_ae
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p volume c.domain p)
    {ρ : M → ℝ} (hρ : tsupport ρ ⊆ c.innerSource)
    {ψ : NormalPlane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψone : ∀ x ∈ tsupport ρ, ψ (chartToNormalPlane (c.coordinates x)) = 1)
    {B : ℝ} (hB : 0 ≤ B) (hψB : ∀ w, |ψ w| ≤ B) (hgradB : ∀ w, ‖∇ ψ w‖ ≤ B) :
    let v := c.fromNormalHalfSpaceL p (W1p.contDiffSMulL ψ hψ hB
      (fun w _ => hψB w) (fun w _ => hgradB w) (c.normalLocalizationInnerL p u))
    ∀ᵐ q ∂(volume.restrict (c.domain : Set ChartPlane)),
      ρ (c.coordinates.symm q) * W1p.value v q =
        ρ (c.coordinates.symm q) * W1p.value u q := by
  let i := chartToNormalPlane.toAffineIsometryEquiv
  have hi : MeasurePreserving (⇑i) (volume.restrict (c.domain : Set ChartPlane))
      (volume.restrict (c.normalDomain : Set NormalPlane)) :=
    c.domain_eq_preimage_normalDomain ▸
      i.measurePreserving.restrict_preimage c.normalDomain.isOpen.measurableSet
  have hle := Measure.restrict_mono_set (volume : Measure NormalPlane) c.normalDomain_le
  let w := W1p.contDiffSMulL ψ hψ hB
    (fun w _ => hψB w) (fun w _ => hgradB w) (c.normalLocalizationInnerL p u)
  have hmul : ∀ᵐ z ∂(volume.restrict (normalHalfSpace (E := ℝ) 0 : Set NormalPlane)),
      W1p.value w z = ψ z * W1p.value (c.normalLocalizationInnerL p u) z := by
    simpa only [w, W1p.contDiffSMulL_apply, smul_eq_mul] using
      W1p.value_contDiffSMul_ae hψ hB (fun z _ => hψB z) (fun z _ => hgradB z)
        (c.normalLocalizationInnerL p u)
  filter_upwards [c.value_fromNormalHalfSpaceL_ae w, hi.quasiMeasurePreserving.ae
        (ae_mono hle hmul), hi.quasiMeasurePreserving.ae
        (ae_mono hle (c.value_normalLocalizationInnerL_ae u)),
      ae_restrict_mem (μ := (volume : Measure ChartPlane)) c.domain.isOpen.measurableSet]
    with q hqv hqm hql hqd
  change ρ (c.coordinates.symm q) * W1p.value (c.fromNormalHalfSpaceL p w) q =
    ρ (c.coordinates.symm q) * W1p.value u q
  change W1p.value w (chartToNormalPlane q) =
    ψ (chartToNormalPlane q) * W1p.value (c.normalLocalizationInnerL p u) (chartToNormalPlane q) at hqm
  change chartToNormalPlane q ∈ closedBall (chartToNormalPlane c.center.val) (c.radius / 2) →
    W1p.value (c.normalLocalizationInnerL p u) (chartToNormalPlane q) =
      W1p.value u (chartToNormalPlane.symm (chartToNormalPlane q)) at hql
  by_cases hqρ : ρ (c.coordinates.symm q) = 0
  · simp only [hqρ, zero_mul]
  · have hsupp := subset_tsupport _ hqρ
    change q ∈ (c.domain : Set ChartPlane) at hqd
    rw [← c.coordinates_image_source_interior hc] at hqd
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hqd
    have hxs : x ∈ c.coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using c.source_subset hx
    rw [c.coordinates.left_inv hxs] at hsupp
    have hball : chartToNormalPlane (c.coordinates x) ∈
        closedBall (chartToNormalPlane c.center.val) (c.radius / 2) := by
      rw [mem_closedBall, chartToNormalPlane.dist_map]
      exact (c.mem_innerSource_iff.1 (hρ hsupp)).2.le
    rw [hqv, hqm]
    simp only [hψone x hsupp, one_mul, hql hball, chartToNormalPlane.symm_apply_apply]

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.weightedValue_fromNormalHalfSpaceL_contDiffSMulL_ae
