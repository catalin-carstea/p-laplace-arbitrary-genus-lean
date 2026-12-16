import HalfBallTrace
import FractionalTraceLift

open MeasureTheory Set Metric TopologicalSpace TauCeti
open scoped ENNReal ContDiff Gradient

namespace PLaplaceGenus

namespace RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]

private abbrev H := normalHalfSpace (E := ℝ) 0

/-- The trimmed chart interior in coordinates whose first component
is the inward normal coordinate. -/
noncomputable def normalDomain (c : RelativelyCompactSurfaceChart M) : Opens NormalPlane :=
  H ⊓ ⟨ball (chartToNormalPlane c.center.val) c.radius, isOpen_ball⟩

theorem normalDomain_le (c : RelativelyCompactSurfaceChart M) : c.normalDomain ≤ H :=
  inf_le_left

theorem normalDomain_eq_preimage (c : RelativelyCompactSurfaceChart M) :
    (c.normalDomain : Set NormalPlane) =
      chartToNormalPlane.symm.toAffineIsometryEquiv ⁻¹' (c.domain : Set ChartPlane) := by
  ext w
  have hfst : (chartToNormalPlane.symm w) 0 = w.fst :=
    congrArg WithLp.fst (chartToNormalPlane.apply_symm_apply w)
  have hdist : dist (chartToNormalPlane.symm w) c.center.val =
      dist w (chartToNormalPlane c.center.val) := by
    rw [← chartToNormalPlane.dist_map, chartToNormalPlane.apply_symm_apply]
  change 0 < w.fst ∧ dist w (chartToNormalPlane c.center.val) < c.radius ↔
    dist (chartToNormalPlane.symm w) c.center.val < c.radius ∧ 0 < (chartToNormalPlane.symm w) 0
  rw [hfst, hdist, and_comm]

theorem domain_eq_preimage_normalDomain (c : RelativelyCompactSurfaceChart M) :
    (c.domain : Set ChartPlane) =
      chartToNormalPlane.toAffineIsometryEquiv ⁻¹' (c.normalDomain : Set NormalPlane) := by
  rw [c.normalDomain_eq_preimage]
  ext q
  change q ∈ c.domain ↔ chartToNormalPlane.symm (chartToNormalPlane q) ∈ c.domain
  rw [chartToNormalPlane.symm_apply_apply]

set_option maxHeartbeats 650000 in
/-- A trimmed chart Sobolev section can be localized to the normal half-space,
with the cutoff times the transported section as its bulk representative. -/
theorem exists_normalLocalizationL (c : RelativelyCompactSurfaceChart M)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {χ : NormalPlane → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ ball (chartToNormalPlane c.center.val) c.radius) :
    ∃ L : W1p volume c.domain p →L[ℝ] W1p (volume : Measure NormalPlane) H p,
      ∀ u : W1p volume c.domain p,
        W1p.value (L u) =ᵐ[volume.restrict (H : Set NormalPlane)]
          fun w => χ w * W1p.value u (chartToNormalPlane.symm w) := by
  let V := c.normalDomain
  let g := chartToNormalPlane.symm.toAffineIsometryEquiv
  have hV : (V : Set NormalPlane) = g ⁻¹' (c.domain : Set ChartPlane) := c.normalDomain_eq_preimage
  obtain ⟨B, hB, hχB, hgradB⟩ := (hχ.of_le (by simp) : ContDiff ℝ 1 χ)
    |>.exists_abs_le_and_norm_gradient_le hχc
  have hVH : V ≤ H := c.normalDomain_le
  have hχV : (H : Set NormalPlane) ∩ tsupport χ ⊆ V := fun _ hw => ⟨hw.1, hχO hw.2⟩
  let P : W1p volume c.domain p →L[ℝ] W1p (volume : Measure NormalPlane) V p :=
    W1p.compAffineIsometryEquivL g hV
  let T : W1p (volume : Measure NormalPlane) V p →L[ℝ] W1p (volume : Measure NormalPlane) H p :=
    W1p.localizeL hVH χ hχ hB (fun w _ => hχB w) (fun w _ => hgradB w) hχV
  refine ⟨T.comp P, fun u => ?_⟩
  refine (W1p.value_localizeL_ae hVH hχ hB _ _ hχV (P u)).trans ?_
  have hu := W1p.value_compAffineIsometryEquivL_ae g hV u
  have hu' := (ae_restrict_iff' V.isOpen.measurableSet).1 hu
  filter_upwards [ae_restrict_of_ae (s := (H : Set NormalPlane)) hu',
    ae_restrict_mem H.isOpen.measurableSet] with w hw hwH
  by_cases hwV : w ∈ V
  · rw [indicator_of_mem hwV, hw hwV, smul_eq_mul]
    rfl
  · rw [indicator_of_notMem hwV,
      image_eq_zero_of_notMem_tsupport (fun hs => hwV (hχV ⟨hwH, hs⟩)), zero_mul]

/-- The chart localization preserves values on the inner half-radius ball.
The center may be on the boundary or in the interior. -/
theorem exists_normalLocalizationL_inner (c : RelativelyCompactSurfaceChart M)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ L : W1p volume c.domain p →L[ℝ] W1p (volume : Measure NormalPlane) H p,
      ∀ u : W1p volume c.domain p,
        ∀ᵐ w ∂(volume.restrict (H : Set NormalPlane)),
          w ∈ closedBall (chartToNormalPlane c.center.val) (c.radius / 2) →
            W1p.value (L u) w = W1p.value u (chartToNormalPlane.symm w) := by
  let z := chartToNormalPlane c.center.val
  have hr := c.radius_pos
  let χ : ContDiffBump z :=
    { rIn := c.radius / 2
      rOut := 3 * c.radius / 4
      rIn_pos := half_pos hr
      rIn_lt_rOut := by linarith }
  have hχO : tsupport (χ : NormalPlane → ℝ) ⊆ ball z c.radius := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by change 3 * c.radius / 4 < c.radius; linarith)
  obtain ⟨L, hL⟩ := c.exists_normalLocalizationL (p := p) χ.contDiff χ.hasCompactSupport hχO
  refine ⟨L, fun u => ?_⟩
  filter_upwards [hL u] with w hw hwB
  rw [hw, χ.one_of_mem_closedBall hwB, one_mul]

/-- A fixed chart localization whose cutoff is one on the inner ball. -/
noncomputable def normalLocalizationInnerL (c : RelativelyCompactSurfaceChart M)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    W1p volume c.domain p →L[ℝ] W1p (volume : Measure NormalPlane) H p :=
  (c.exists_normalLocalizationL_inner (p := p)).choose

theorem value_normalLocalizationInnerL_ae (c : RelativelyCompactSurfaceChart M)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p volume c.domain p) :
    ∀ᵐ w ∂(volume.restrict (H : Set NormalPlane)),
      w ∈ closedBall (chartToNormalPlane c.center.val) (c.radius / 2) →
        W1p.value (c.normalLocalizationInnerL p u) w =
          W1p.value u (chartToNormalPlane.symm w) :=
  (c.exists_normalLocalizationL_inner (p := p)).choose_spec u

/-- Restrict a half-space section to the chart interior and express it
in the original chart coordinates. -/
noncomputable def fromNormalHalfSpaceL (c : RelativelyCompactSurfaceChart M)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    W1p (volume : Measure NormalPlane) H p →L[ℝ] W1p volume c.domain p :=
  (W1p.compAffineIsometryEquivL chartToNormalPlane.toAffineIsometryEquiv c.domain_eq_preimage_normalDomain).comp
    (W1p.restrictL c.normalDomain_le)

theorem value_fromNormalHalfSpaceL_ae (c : RelativelyCompactSurfaceChart M)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p (volume : Measure NormalPlane) H p) :
    W1p.value (c.fromNormalHalfSpaceL p u) =ᵐ[volume.restrict (c.domain : Set ChartPlane)]
      fun q => W1p.value u (chartToNormalPlane q) := by
  let i := chartToNormalPlane.toAffineIsometryEquiv
  have h₁ := W1p.value_compAffineIsometryEquivL_ae i c.domain_eq_preimage_normalDomain
    (W1p.restrictL c.normalDomain_le u)
  have h₂ := W1p.value_restrictL_ae c.normalDomain_le u
  have hi : MeasurePreserving (⇑i) (volume.restrict (c.domain : Set ChartPlane))
      (volume.restrict (c.normalDomain : Set NormalPlane)) :=
    c.domain_eq_preimage_normalDomain ▸ i.measurePreserving.restrict_preimage c.normalDomain.isOpen.measurableSet
  exact h₁.trans (hi.quasiMeasurePreserving.ae_eq_comp h₂)

/-- The canonical fractional trace in the chart's tangential coordinate. -/
noncomputable def chartFractionalTraceL (c : RelativelyCompactSurfaceChart M)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤) :
    W1p volume c.domain p →L[ℝ] fractionalTraceGraph p :=
  (halfSpaceTraceGraphL hp hpTop).comp (c.normalLocalizationInnerL p)

end RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_normalLocalizationL_inner
#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.value_fromNormalHalfSpaceL_ae

end PLaplaceGenus
