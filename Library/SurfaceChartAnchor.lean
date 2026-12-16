import SurfaceChartLift
import AtlasPoincare

open Function Filter MeasureTheory Set Metric TopologicalSpace Topology TauCeti
open scoped ENNReal ContDiff Distributions

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]

set_option maxHeartbeats 1200000 in
/-- The canonical chart trace agrees with the constant one on the inner window. -/
theorem chartFractionalTraceL_const_ae (c : RelativelyCompactSurfaceChart M)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤) :
    letI := SobolevChartFamily.isFiniteMeasure_restrict_chart c.bounded_domain
    ∀ᵐ y ∂(volume.restrict c.innerBoundaryWindow),
      (c.chartFractionalTraceL hp hpTop (W1p.const 1)).1.1 y = 1 := by
  let := SobolevChartFamily.isFiniteMeasure_restrict_chart c.bounded_domain
  let i := chartToNormalPlane
  let z := i c.center.val
  let O := ball z (c.radius / 2)
  let H := normalHalfSpace (E := ℝ) 0
  let u : W1p volume c.domain p := W1p.const 1
  let χ : ContDiffBump z :=
    { rIn := c.radius / 2
      rOut := c.radius
      rIn_pos := half_pos c.radius_pos
      rIn_lt_rOut := half_lt_self c.radius_pos }
  let φ : 𝓓((⊤ : Opens NormalPlane), ℝ) :=
    ⟨χ, χ.contDiff, χ.hasCompactSupport, subset_univ _⟩
  let v : W1p volume (⊤ : Opens NormalPlane) p := W1p.ofTestFunctionₗ volume ⊤ p φ
  let w : W1p volume H p := W1p.restrictL le_top v
  have hv : W1p.value v =ᵐ[(volume : Measure NormalPlane)] χ := by
    change W1p.value (W1p.ofTestFunctionₗ volume ⊤ p φ) =ᵐ[volume] φ
    rw [W1p.value_ofTestFunctionₗ]
    have h := testFunctionLp_apply_ae (mu := (volume : Measure NormalPlane)) p φ
    exact ae_mono (show (volume : Measure NormalPlane) ≤ volume.restrict ((⊤ : Opens NormalPlane) : Set NormalPlane) by
      rw [Opens.coe_top, Measure.restrict_univ]) h
  have hw : W1p.value w =ᵐ[volume.restrict (H : Set NormalPlane)] χ :=
    (W1p.value_restrictL_ae le_top v).trans (ae_restrict_of_ae hv)
  have ht : ∀ᵐ y ∂(volume : Measure ℝ),
      W1p.halfSpaceTrace hpTop 0 w y = χ (WithLp.toLp 2 (0, y)) :=
    W1p.halfSpaceTrace_apply_ae_of_continuousOn
    (E := ℝ) (u := w) (f := χ) hpTop 0 (χ.continuous.continuousOn) hw
  have hu : W1p.value u =ᵐ[volume.restrict (c.domain : Set ChartPlane)] fun _ => 1 := by
    rw [W1p.value_const]
    exact Lp.coeFn_const _ _ _
  have hmp : MeasurePreserving (⇑i.symm) (volume.restrict (c.normalDomain : Set NormalPlane))
      (volume.restrict (c.domain : Set ChartPlane)) :=
    c.normalDomain_eq_preimage ▸ i.symm.toAffineIsometryEquiv.measurePreserving.restrict_preimage
      c.domain.isOpen.measurableSet
  have huc : (fun x => W1p.value u (i.symm x)) =ᵐ[volume.restrict (c.normalDomain : Set NormalPlane)]
      fun _ => (1 : ℝ) := hmp.quasiMeasurePreserving.ae_eq_comp hu
  have hloc : ∀ᵐ x ∂(volume.restrict (H : Set NormalPlane)),
      x ∈ O → W1p.value (c.normalLocalizationInnerL p u) x = W1p.value w x := by
    filter_upwards [c.value_normalLocalizationInnerL_ae u, hw,
      ae_restrict_of_ae (s := (H : Set NormalPlane))
        ((ae_restrict_iff' c.normalDomain.isOpen.measurableSet).1 huc),
      ae_restrict_mem H.isOpen.measurableSet] with x hx₁ hx₂ hx₃ hxH hxO
    have hxB := ball_subset_closedBall hxO
    have hxV : x ∈ c.normalDomain := ⟨hxH, ball_subset_ball (half_le_self c.radius_pos.le) hxO⟩
    rw [hx₁ hxB, hx₃ hxV, hx₂, χ.one_of_mem_closedBall hxB]
  have hs : c.innerBoundaryWindow ⊆ {y : ℝ | WithLp.toLp 2 (0, y) ∈ O} := by
    intro y hy
    change dist (WithLp.toLp 2 (0, y)) z < c.radius / 2
    rw [← chartToNormalPlane_boundary, i.dist_map]
    exact c.mem_innerBoundaryWindow_iff.1 hy
  have hlocTrace := ae_mono (Measure.restrict_mono_set volume hs)
    (halfSpaceTrace_ae_eq_of_values_open hpTop isOpen_ball hloc)
  filter_upwards [hlocTrace, ae_restrict_of_ae (s := c.innerBoundaryWindow) ht,
    ae_restrict_mem c.isOpen_innerBoundaryWindow.measurableSet] with y hy₁ hy₂ hy
  change W1p.halfSpaceTrace hpTop 0 (c.normalLocalizationInnerL p u) y = 1
  rw [hy₁, hy₂, χ.one_of_mem_closedBall (ball_subset_closedBall (hs hy))]

/-- A boundary-centered chart has a positive-measure inner window, on
which an almost-everywhere constant-one trace is a nonzero Lp element. -/
theorem innerBoundaryWindow_lp_ne_zero_of_ae_eq_one
    (c : RelativelyCompactSurfaceChart M) (hc : c.center.val 0 = 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : Lp ℝ p ((volume : Measure ℝ).restrict c.innerBoundaryWindow))
    (hg : ∀ᵐ y ∂(volume.restrict c.innerBoundaryWindow), g y = 1) :
    g ≠ 0 := by
  have hcenter : surfaceBoundaryLine (c.center.val 1) = c.center.val :=
    congrArg Subtype.val (surfaceBoundaryModelPoint_tangent hc)
  have hne : c.innerBoundaryWindow.Nonempty :=
    ⟨c.center.val 1, c.mem_innerBoundaryWindow_iff.2 (by rw [hcenter, dist_self]; exact half_pos c.radius_pos)⟩
  have hpos := c.isOpen_innerBoundaryWindow.measure_pos (μ := (volume : Measure ℝ)) hne
  intro hz
  subst g
  have hfalse : ∀ᵐ y ∂((volume : Measure ℝ).restrict c.innerBoundaryWindow), False := by
    filter_upwards [hg, Lp.coeFn_zero ℝ p ((volume : Measure ℝ).restrict c.innerBoundaryWindow)]
      with y hy hy₀
    exact zero_ne_one (hy₀.symm.trans hy)
  have hμ := ae_iff.1 hfalse
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hμ
  exact hpos.ne' hμ

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.chartFractionalTraceL_const_ae

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.innerBoundaryWindow_lp_ne_zero_of_ae_eq_one
