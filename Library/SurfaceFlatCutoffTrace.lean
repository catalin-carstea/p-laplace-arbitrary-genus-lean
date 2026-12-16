import SurfaceTraceCoordinates
import SurfaceLocalizedZeroTrace
import TauCeti.Analysis.Sobolev.W1p.Localization

noncomputable section
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function MeasureTheory TopologicalSpace TauCeti
open scoped NNReal ENNReal ContDiff Gradient Manifold
namespace PLaplaceGenus.RelativelyCompactSurfaceChart
private abbrev H := normalHalfSpace (E := ℝ) 0

/-- A chart section with zero trace on its inner window becomes H¹₀ on the
chart domain after any compactly supported smooth cutoff in the inner ball. -/
theorem chart_zeroTrace_cutoff_mem_w1p0
    {M : Type*} [TopologicalSpace M] (c : RelativelyCompactSurfaceChart M)
    (u : W1p volume c.domain 2)
    (hu : ∀ᵐ y ∂((volume : Measure ℝ).restrict c.innerBoundaryWindow),
      (c.chartFractionalTraceL (p := 2) (by norm_num) (by norm_num) u).1.1 y = 0)
    (ψ : ChartPlane → ℝ) (hψ : ContDiff ℝ ∞ ψ) (_hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ ball c.center.val (c.radius / 2)) :
    ∃ v : W1p0 volume c.domain 2,
      W1p.value v.val =ᵐ[volume.restrict c.domain] fun x => ψ x * W1p.value u x := by
  let i := chartToNormalPlane
  let η : NormalPlane → ℝ := ψ ∘ i.symm
  have hη : ContDiff ℝ ∞ η := hψ.comp i.symm.toContinuousLinearEquiv.contDiff
  have hηs : tsupport η ⊆ ball (i c.center.val) (c.radius / 2) := by
    intro w hw
    have h := hψs (tsupport_comp_subset_preimage ψ i.symm.continuous hw)
    rw [mem_ball, ← i.apply_symm_apply w, i.dist_map]
    exact h
  have hηc : HasCompactSupport η :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (hηs.trans ball_subset_closedBall)
  obtain ⟨B, hB, hηB, hgradB⟩ := (hη.of_le (by simp)).exists_abs_le_and_norm_gradient_le hηc
  let v : W1p (volume : Measure NormalPlane) H 2 :=
    W1p.contDiffSMulL η hη hB (fun w _ => hηB w) (fun w _ => hgradB w)
      (c.normalLocalizationInnerL 2 u)
  have hv : v ∈ w1p0Submodule volume H 2 :=
    c.contDiffSMul_normalLocalizationInnerL_mem_w1p0Submodule (by norm_num) (by norm_num) u hu
      hη hηs hB hηB hgradB
  have hv0 : ∀ᵐ x ∂(volume : Measure NormalPlane).restrict H, x ∉ tsupport η → W1p.value v x = 0 := by
    have hmul := W1p.value_contDiffSMul_ae hη hB (fun w _ => hηB w) (fun w _ => hgradB w)
      (c.normalLocalizationInnerL 2 u)
    rw [← W1p.contDiffSMulL_apply] at hmul
    filter_upwards [hmul] with x hx hxs
    rw [hx, image_eq_zero_of_notMem_tsupport hxs, zero_smul]
  have hηout : tsupport η ⊆ ball (i c.center.val) c.radius :=
    hηs.trans (ball_subset_ball (by linarith [c.radius_pos]))
  have hvres : W1p.restrictL c.normalDomain_le v ∈ w1p0Submodule volume c.normalDomain 2 := by
    exact W1p.restrictL_mem_w1p0Submodule_of_isCompact hηc hηout hv hv0
  let w := c.fromNormalHalfSpaceL 2 v
  have hw : w ∈ w1p0Submodule volume c.domain 2 := by
    exact W1p.compAffineIsometryEquivL_mem_w1p0Submodule
      i.toAffineIsometryEquiv c.domain_eq_preimage_normalDomain hvres
  refine ⟨⟨w, hw⟩, ?_⟩
  have hmul := W1p.value_contDiffSMul_ae hη hB (fun w _ => hηB w) (fun w _ => hgradB w)
    (c.normalLocalizationInnerL 2 u)
  rw [← W1p.contDiffSMulL_apply] at hmul
  have hnormal := c.value_normalLocalizationInnerL_ae u
  have hi : MeasurePreserving (⇑i.toAffineIsometryEquiv) (volume.restrict (c.domain : Set ChartPlane))
      (volume.restrict (c.normalDomain : Set NormalPlane)) :=
    c.domain_eq_preimage_normalDomain ▸ i.toAffineIsometryEquiv.measurePreserving.restrict_preimage
      c.normalDomain.isOpen.measurableSet
  have hmul' := hi.quasiMeasurePreserving.tendsto_ae.eventually
    (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr c.normalDomain_le) hmul)
  have hnormal' := hi.quasiMeasurePreserving.tendsto_ae.eventually
    (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr c.normalDomain_le) hnormal)
  filter_upwards [c.value_fromNormalHalfSpaceL_ae v, hmul', hnormal', ae_restrict_mem c.domain.isOpen.measurableSet]
    with x hx hm hn hxΩ
  change W1p.value v (i x) = η (i x) • W1p.value (c.normalLocalizationInnerL 2 u) (i x) at hm
  change i x ∈ closedBall (i c.center.val) (c.radius / 2) →
    W1p.value (c.normalLocalizationInnerL 2 u) (i x) = W1p.value u (i.symm (i x)) at hn
  rw [hx, hm]
  have hηx : η (i x) = ψ x := by simp [η, i]
  rw [hηx]
  by_cases hψx : ψ x = 0
  · simp [hψx]
  · have hxball : x ∈ ball c.center.val (c.radius / 2) := hψs (subset_tsupport _ hψx)
    have hiball : i x ∈ closedBall (i c.center.val) (c.radius / 2) := by
      apply ball_subset_closedBall
      rw [mem_ball, i.dist_map]
      exact hxball
    rw [hn hiball]
    simp [i, smul_eq_mul]

#print axioms chart_zeroTrace_cutoff_mem_w1p0
end PLaplaceGenus.RelativelyCompactSurfaceChart
