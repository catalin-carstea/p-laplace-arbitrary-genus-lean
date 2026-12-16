import HalfSpaceLocalTraceValue

open Function Filter MeasureTheory Set Metric TopologicalSpace Topology TauCeti
open scoped ENNReal ContDiff

noncomputable section

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]

private abbrev H := normalHalfSpace (E := ℝ) 0

/-- Identify the chart trace near one face window from a local C¹
representative in normal coordinates. -/
theorem chartFractionalTraceL_eq_local_boundary_value
    (c : RelativelyCompactSurfaceChart M) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (u : W1p volume c.domain p)
    {W O K : Set NormalPlane} (hW : IsOpen W) (hO : IsOpen O)
    (hK : IsCompact K) (hOK : O ⊆ K) (hKW : K ⊆ W)
    (hOinner : O ⊆ ball (chartToNormalPlane c.center.val) (c.radius / 2))
    {f : NormalPlane → ℝ} (hf : ContDiffOn ℝ 1 f W)
    (hu : ∀ᵐ q ∂volume.restrict (c.domain : Set ChartPlane),
      chartToNormalPlane q ∈ O → W1p.value u q = f (chartToNormalPlane q)) :
    ∀ᵐ y ∂(volume.restrict {y : ℝ | WithLp.toLp 2 (0, y) ∈ O}),
      (c.chartFractionalTraceL hp hpTop u).1.1 y = f (WithLp.toLp 2 (0, y)) := by
  let i := chartToNormalPlane
  let w := c.normalLocalizationInnerL p u
  have hmp : MeasurePreserving (⇑i.symm) (volume.restrict (c.normalDomain : Set NormalPlane))
      (volume.restrict (c.domain : Set ChartPlane)) :=
    c.normalDomain_eq_preimage ▸ i.symm.toAffineIsometryEquiv.measurePreserving.restrict_preimage
      c.domain.isOpen.measurableSet
  have htrans : ∀ᵐ x ∂volume.restrict (c.normalDomain : Set NormalPlane),
      x ∈ O → W1p.value u (i.symm x) = f x := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hu] with x hx hxO
    change i (i.symm x) ∈ O → W1p.value u (i.symm x) = f (i (i.symm x)) at hx
    have h := hx (by simpa only [i.apply_symm_apply] using hxO)
    rwa [i.apply_symm_apply] at h
  have htrans' := ae_restrict_of_ae (s := (H : Set NormalPlane))
    ((ae_restrict_iff' c.normalDomain.isOpen.measurableSet).1 htrans)
  have hw : ∀ᵐ x ∂volume.restrict (H : Set NormalPlane), x ∈ O → W1p.value w x = f x := by
    filter_upwards [c.value_normalLocalizationInnerL_ae u, htrans',
      ae_restrict_mem (μ := (volume : Measure NormalPlane)) H.isOpen.measurableSet] with x hx hx' hxH hxO
    have hxB := hOinner hxO
    have hxD : x ∈ c.normalDomain := ⟨hxH, ball_subset_ball (half_le_self c.radius_pos.le) hxB⟩
    exact (hx (ball_subset_closedBall hxB)).trans (hx' hxD hxO)
  exact halfSpaceTrace_eq_local_boundary_value_of_contDiffOn hpTop hW hO hK hOK hKW w hf hw

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.chartFractionalTraceL_eq_local_boundary_value
