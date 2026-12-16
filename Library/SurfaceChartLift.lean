import SurfaceAtlasBoundaryTrace
import SurfaceChartLocalization
import BoundaryAECover

open Function Filter MeasureTheory Set Metric TopologicalSpace Topology TauCeti
open scoped ENNReal ContDiff Gradient

namespace PLaplaceGenus

private abbrev H := normalHalfSpace (E := ℝ) 0

/-- Half-space Sobolev traces agree on the boundary part of any open
neighborhood on which the interior representatives agree almost everywhere. -/
theorem halfSpaceTrace_ae_eq_of_values_open {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set NormalPlane} (hO : IsOpen O)
    {u v : W1p (volume : Measure NormalPlane) H p}
    (huv : ∀ᵐ w ∂(volume.restrict (H : Set NormalPlane)),
      w ∈ O → W1p.value u w = W1p.value v w) :
    ∀ᵐ y ∂(volume.restrict {y : ℝ | WithLp.toLp 2 (0, y) ∈ O}),
      W1p.halfSpaceTrace hp 0 u y = W1p.halfSpaceTrace hp 0 v y := by
  apply ae_eq_restrict_of_locally_closedBall
  intro y hy
  obtain ⟨ψ, hψO, hψc, hψ, _, hψy⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hO.mem_nhds hy)
  obtain ⟨B, _, hψB, hgradB⟩ := (hψ.of_le (by simp) : ContDiff ℝ 1 ψ)
    |>.exists_abs_le_and_norm_gradient_le hψc
  have hloc : ∀ᵐ w ∂(volume.restrict (H : Set NormalPlane)),
      ψ w ≠ 0 → W1p.value u w = W1p.value v w := by
    filter_upwards [huv] with w hw hnonzero
    exact hw (hψO (subset_tsupport _ hnonzero))
  have htrace := W1p.halfSpaceTrace_ae_eq_on_of_value_ae_eq_on hp 0 hψ hψB hgradB hloc
  have hline : Continuous (fun t : ℝ => ψ (WithLp.toLp 2 (0, t))) :=
    hψ.continuous.comp (by fun_prop)
  have hnbhd : {t : ℝ | ψ (WithLp.toLp 2 (0, t)) ≠ 0} ∈ 𝓝 y :=
    (isOpen_ne_fun hline continuous_const).mem_nhds (by
      change ψ (WithLp.toLp 2 (0, y)) ≠ 0
      rw [hψy]
      exact one_ne_zero)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnbhd
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [ae_restrict_of_ae (s := closedBall y (r / 2)) htrace,
    ae_restrict_mem (μ := (volume : Measure ℝ)) isClosed_closedBall.measurableSet]
    with t ht htr
  exact ht (hball ((closedBall_subset_ball (half_lt_self hr)) htr))

namespace RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]

set_option maxHeartbeats 800000 in
/-- Restricting a half-space Sobolev section to a trimmed chart preserves
its trace on the inner boundary window of the chart. -/
theorem chartTrace_fromNormalHalfSpaceL_ae (c : RelativelyCompactSurfaceChart M)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (u : W1p (volume : Measure NormalPlane) H p) :
    ∀ᵐ y ∂(volume.restrict c.innerBoundaryWindow),
      (c.chartFractionalTraceL hp hpTop (c.fromNormalHalfSpaceL p u)).1.1 y =
        W1p.halfSpaceTrace hpTop 0 u y := by
  let i := chartToNormalPlane
  let z := i c.center.val
  let O := ball z (c.radius / 2)
  let v := c.fromNormalHalfSpaceL p u
  have hmp : MeasurePreserving (⇑i.symm) (volume.restrict (c.normalDomain : Set NormalPlane))
      (volume.restrict (c.domain : Set ChartPlane)) :=
    c.normalDomain_eq_preimage ▸ i.symm.toAffineIsometryEquiv.measurePreserving.restrict_preimage
      c.domain.isOpen.measurableSet
  have h₁ : ∀ᵐ w ∂(volume.restrict (c.normalDomain : Set NormalPlane)),
      W1p.value v (i.symm w) = W1p.value u w := by
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp (c.value_fromNormalHalfSpaceL_ae u)]
      with w hw
    change W1p.value v (i.symm w) = W1p.value u (i (i.symm w)) at hw
    rwa [i.apply_symm_apply] at hw
  have h₁' := (ae_restrict_iff' c.normalDomain.isOpen.measurableSet).1 h₁
  have hloc : ∀ᵐ w ∂(volume.restrict (H : Set NormalPlane)),
      w ∈ O → W1p.value (c.normalLocalizationInnerL p v) w = W1p.value u w := by
    filter_upwards [c.value_normalLocalizationInnerL_ae v,
      ae_restrict_of_ae (s := (H : Set NormalPlane)) h₁',
      ae_restrict_mem H.isOpen.measurableSet] with w hw₀ hw₁ hwH hwO
    have hwV : w ∈ c.normalDomain := ⟨hwH, ball_subset_ball (half_le_self c.radius_pos.le) hwO⟩
    exact (hw₀ (ball_subset_closedBall hwO)).trans (hw₁ hwV)
  have hs : c.innerBoundaryWindow ⊆ {y : ℝ | WithLp.toLp 2 (0, y) ∈ O} := by
    intro y hy
    change dist (WithLp.toLp 2 (0, y)) z < c.radius / 2
    rw [← chartToNormalPlane_boundary, i.dist_map]
    exact c.mem_innerBoundaryWindow_iff.1 hy
  exact ae_mono (Measure.restrict_mono_set volume hs)
    (halfSpaceTrace_ae_eq_of_values_open hpTop isOpen_ball hloc)

/-- The half-space lift followed by chart restriction is a bounded chart
lift for boundary data on the inner window. -/
noncomputable def chartFractionalLiftL (c : RelativelyCompactSurfaceChart M)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤) :
    fractionalTraceGraph p →L[ℝ] W1p volume c.domain p :=
  (c.fromNormalHalfSpaceL p).comp (halfSpaceFractionalLiftL hp hpTop)

theorem chartFractionalTraceL_lift_ae (c : RelativelyCompactSurfaceChart M)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (f : fractionalTraceGraph p) :
    ∀ᵐ y ∂(volume.restrict c.innerBoundaryWindow),
      (c.chartFractionalTraceL hp hpTop (c.chartFractionalLiftL hp hpTop f)).1.1 y = f.1.1 y := by
  have h := c.chartTrace_fromNormalHalfSpaceL_ae hp hpTop (halfSpaceFractionalLiftL hp hpTop f)
  rw [halfSpaceTrace_fractionalLiftL hp hpTop f] at h
  exact h

end RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.chartFractionalTraceL_lift_ae

end PLaplaceGenus
