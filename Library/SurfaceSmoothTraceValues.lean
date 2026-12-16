import SurfaceChartLift
import SurfaceBoundarySpace

open Function Filter MeasureTheory Set Metric TopologicalSpace Topology TauCeti
open scoped ENNReal Manifold ContDiff

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]

set_option maxHeartbeats 1800000 in
/-- The canonical chart trace of a continuous representative is its restriction
to the boundary on the inner window. -/
theorem chartFractionalTraceL_eq_boundary_value_of_continuous (c : RelativelyCompactSurfaceChart M)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (u : W1p volume c.domain p) {f : M → ℝ} (hf : Continuous f)
    (hu : W1p.value u =ᵐ[volume.restrict (c.domain : Set ChartPlane)] f ∘ c.coordinates.symm) :
    ∀ᵐ y ∂volume.restrict c.innerBoundaryWindow,
      (c.chartFractionalTraceL hp hpTop u).1.1 y =
        f (c.chart.symm (surfaceBoundaryModelPoint y)) := by
  let i := chartToNormalPlane
  let z := i c.center.val
  let O := ball z (c.radius / 2)
  let H := normalHalfSpace (E := ℝ) 0
  let S : Set NormalPlane := {w | 0 ≤ w.fst}
  let χ : ContDiffBump z :=
    { rIn := c.radius / 2, rOut := 3 * c.radius / 4
      rIn_pos := half_pos c.radius_pos
      rIn_lt_rOut := by linarith [c.radius_pos] }
  have hχO : tsupport χ ⊆ ball z c.radius := by
    rw [χ.tsupport_eq]
    apply closedBall_subset_ball
    change 3 * c.radius / 4 < c.radius
    linarith [c.radius_pos]
  let F : NormalPlane → ℝ := fun w => χ w * f (c.coordinates.symm (i.symm w))
  have hF : ContinuousOn F S := by
    have hrange : MapsTo i.symm (ball z c.radius ∩ S) (range (𝓡∂ 2)) := by
      intro w hw
      rw [range_modelWithCornersEuclideanHalfSpace]
      have hfst : (i.symm w) 0 = w.fst := congrArg WithLp.fst (i.apply_symm_apply w)
      change 0 ≤ (i.symm w) 0
      rw [hfst]
      exact hw.2
    have htarget : MapsTo (fun w => (𝓡∂ 2).symm (i.symm w)) (ball z c.radius ∩ S) c.chart.target := by
      intro w hw
      apply c.closedBall_subset_target
      change dist ((𝓡∂ 2).symm (i.symm w)).val c.center.val ≤ c.radius
      change dist ((𝓡∂ 2) ((𝓡∂ 2).symm (i.symm w))) c.center.val ≤ c.radius
      rw [(𝓡∂ 2).right_inv (hrange hw), ← i.dist_map, i.apply_symm_apply]
      exact le_of_lt hw.1
    have hFC : ContinuousOn F (ball z c.radius ∩ S) := by
      have hI := (𝓡∂ 2).continuousOn_symm.comp i.symm.continuous.continuousOn hrange
      have he := c.chart.symm.continuousOn.comp hI htarget
      exact χ.continuous.continuousOn.mul (hf.comp_continuousOn he)
    intro w hw
    by_cases hwb : w ∈ ball z c.radius
    · have h := hFC w ⟨hwb, hw⟩
      unfold ContinuousWithinAt at h ⊢
      rw [nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hwb))] at h
      exact h
    · have hws : w ∉ tsupport χ := fun h => hwb (hχO h)
      have hzero : F =ᶠ[𝓝[S] w] fun _ => 0 := by
        filter_upwards [nhdsWithin_le_nhds ((isClosed_closure : IsClosed (tsupport χ)).isOpen_compl.mem_nhds hws)] with x hx
        exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _
      exact continuousWithinAt_const.congr_of_eventuallyEq_of_mem hzero hw
  obtain ⟨L, hL⟩ := c.exists_normalLocalizationL (p := p) χ.contDiff χ.hasCompactSupport hχO
  have hmp : MeasurePreserving (⇑i.symm) (volume.restrict (c.normalDomain : Set NormalPlane))
      (volume.restrict (c.domain : Set ChartPlane)) :=
    c.normalDomain_eq_preimage ▸ i.symm.toAffineIsometryEquiv.measurePreserving.restrict_preimage
      c.domain.isOpen.measurableSet
  have huc := hmp.quasiMeasurePreserving.ae_eq_comp hu
  have hucH := ae_restrict_of_ae (s := (H : Set NormalPlane))
    ((ae_restrict_iff' c.normalDomain.isOpen.measurableSet).1 huc)
  have hval : W1p.value (L u) =ᵐ[volume.restrict (H : Set NormalPlane)] F := by
    filter_upwards [hL u, hucH, ae_restrict_mem H.isOpen.measurableSet] with w hw hwu hwH
    rw [hw]
    by_cases hs : w ∈ tsupport χ
    · have hV : w ∈ c.normalDomain := ⟨hwH, hχO hs⟩
      change χ w * W1p.value u (i.symm w) = χ w * f (c.coordinates.symm (i.symm w))
      exact congrArg (χ w * ·) (hwu hV)
    · change χ w * W1p.value u (i.symm w) = χ w * f (c.coordinates.symm (i.symm w))
      rw [image_eq_zero_of_notMem_tsupport hs, zero_mul, zero_mul]
  have ht := W1p.halfSpaceTrace_apply_ae_of_continuousOn
    (E := ℝ) (u := L u) (f := F) hpTop 0 hF hval
  have hloc : ∀ᵐ x ∂(volume.restrict (H : Set NormalPlane)),
      x ∈ O → W1p.value (c.normalLocalizationInnerL p u) x = W1p.value (L u) x := by
    filter_upwards [c.value_normalLocalizationInnerL_ae u, hL u] with x hx₁ hx₂ hxO
    have hxB : x ∈ closedBall z (c.radius / 2) := ball_subset_closedBall hxO
    rw [hx₁ hxB, hx₂, χ.one_of_mem_closedBall hxB, one_mul]
  have hs : c.innerBoundaryWindow ⊆ {y : ℝ | WithLp.toLp 2 (0, y) ∈ O} := by
    intro y hy
    change dist (WithLp.toLp 2 (0, y)) z < c.radius / 2
    rw [← chartToNormalPlane_boundary, i.dist_map]
    exact c.mem_innerBoundaryWindow_iff.1 hy
  have hlocTrace := ae_mono (Measure.restrict_mono_set volume hs)
    (halfSpaceTrace_ae_eq_of_values_open hpTop isOpen_ball hloc)
  filter_upwards [hlocTrace, ae_restrict_of_ae (s := c.innerBoundaryWindow) ht,
    ae_restrict_mem c.isOpen_innerBoundaryWindow.measurableSet] with y hy₁ hy₂ hy
  change W1p.halfSpaceTrace hpTop 0 (c.normalLocalizationInnerL p u) y = _
  rw [hy₁, hy₂]
  dsimp only [F]
  rw [χ.one_of_mem_closedBall (ball_subset_closedBall (hs hy)), one_mul,
    ← chartToNormalPlane_boundary, i.symm_apply_apply]
  change f (c.chart.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (surfaceBoundaryModelPoint y)))) = _
  rw [(𝓡∂ 2).left_inv]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The fractional atlas trace reads the same boundary values for any admissible
Sobolev exponent whenever the bulk section has a continuous representative. -/
theorem surfaceBoundaryTraceL_eq_boundary_value_of_continuous
    {ι : Type*} [Fintype ι] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop)
    {f : M → ℝ} (hf : Continuous f)
    (hu : ∀ i, W1p.value (u.1 i) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
      f ∘ (c i).coordinates.symm) (i : ι) :
    ∀ᵐ y ∂volume.restrict (c i).innerBoundaryWindow,
      (boundaryTraceCoordinatesL (p := p) c hc (surfaceBoundaryTraceL c hc horient hp hpTop u) i :
        ℝ → ℝ) y = f ((c i).chart.symm (surfaceBoundaryModelPoint y)) :=
  (coe_surfaceBoundaryTraceL_ae c hc horient hp hpTop u i).trans
    ((c i).chartFractionalTraceL_eq_boundary_value_of_continuous hp hpTop (u.1 i) hf (hu i))

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.chartFractionalTraceL_eq_boundary_value_of_continuous

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.surfaceBoundaryTraceL_eq_boundary_value_of_continuous
