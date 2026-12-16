import SurfaceChartLift
import SurfaceLocalizedZeroTrace
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ContDiff ENNReal Topology Gradient

noncomputable section

namespace PLaplaceGenus

/-- The chart-plane half-space with first coordinate positive. -/
def chartNormalHalfSpace : Opens ChartPlane :=
  ⟨{x | 0 < x 0}, isOpen_lt continuous_const (PiLp.continuous_apply 2 _ _)⟩

private abbrev H := normalHalfSpace (E := ℝ) 0
private abbrev i₀ := chartToNormalPlane

theorem chartNormalHalfSpace_eq_preimage :
    (chartNormalHalfSpace : Set ChartPlane) =
      i₀.toAffineIsometryEquiv ⁻¹' (H : Set NormalPlane) := rfl

theorem RelativelyCompactSurfaceChart.domain_le_chartNormalHalfSpace
    {M : Type*} [TopologicalSpace M] (c : RelativelyCompactSurfaceChart M) :
    c.domain ≤ chartNormalHalfSpace := fun _ hx => hx.2

namespace RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] (c : RelativelyCompactSurfaceChart M)
local notation "Vol" => (volume : Measure ChartPlane)
local notation "VolN" => (volume : Measure NormalPlane)

set_option maxHeartbeats 4800000 in
/-- Localize the actual chart section and its smooth trace lift into the invariant
half-space. The localized gradient agrees with the actual chart gradient on the
open half-ball on which the cutoff equals one. -/
theorem exists_chartHalfSpace_smooth_lift_localization
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (u : W1p Vol c.domain p) {f : ChartPlane → ℝ} (hf : ContDiff ℝ 2 f)
    (htrace : ∀ᵐ y ∂((volume : Measure ℝ).restrict c.innerBoundaryWindow),
      (c.chartFractionalTraceL hp hpTop u).1.1 y = f (i₀.symm (WithLp.toLp 2 (0, y)))) :
    let D : Opens ChartPlane := chartNormalHalfSpace ⊓ ⟨ball c.center.val (c.radius / 4), isOpen_ball⟩
    ∃ w lift : W1p Vol chartNormalHalfSpace p,
      w - lift ∈ w1p0Submodule Vol chartNormalHalfSpace p ∧
      (∃ g : ChartPlane → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
        (W1p.value lift : ChartPlane → ℝ) =ᵐ[(Vol).restrict (chartNormalHalfSpace : Set ChartPlane)] g) ∧
      (W1p.gradient w : ChartPlane → ChartPlane) =ᵐ[(Vol).restrict (D : Set ChartPlane)]
        W1p.gradient u := by
  intro D
  let z := i₀ c.center.val
  have hr := c.radius_pos
  let χ : ContDiffBump z := ⟨c.radius / 4, 3 * c.radius / 8, by positivity, by linarith⟩
  have hχ : ContDiff ℝ ∞ (χ : NormalPlane → ℝ) := χ.contDiff
  have hχsupp : tsupport (χ : NormalPlane → ℝ) ⊆ ball z (c.radius / 2) := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by change 3 * c.radius / 8 < c.radius / 2; linarith)
  obtain ⟨B, hB, hχB, hgB⟩ := ((hχ.of_le (by simp) : ContDiff ℝ 1 (χ : NormalPlane → ℝ)).exists_abs_le_and_norm_gradient_le χ.hasCompactSupport)
  let uN := c.normalLocalizationInnerL p u
  let wN := W1p.contDiffSMul (χ : NormalPlane → ℝ) hχ hB (fun x _ => hχB x) (fun x _ => hgB x) uN
  let gN := fun x : NormalPlane => χ x * f (i₀.symm x)
  have hgN : ContDiff ℝ 2 gN := (hχ.of_le (by simp)).mul
    (hf.comp i₀.symm.toContinuousLinearMap.contDiff)
  have hgNc : HasCompactSupport gN := χ.hasCompactSupport.mul_right
  have hgN₁ : ContDiff ℝ 1 gN := hgN.of_le (by norm_num)
  let ν := (VolN).restrict (H : Set NormalPlane)
  have hgLp : MemLp gN p ν := (hgN.continuous.memLp_of_hasCompactSupport hgNc).mono_measure
    Measure.restrict_le_self
  have hgGradC : Continuous (∇ gN) := (InnerProductSpace.toDual ℝ NormalPlane).symm.continuous.comp
    (hgN₁.continuous_fderiv one_ne_zero)
  have hgGradLp : MemLp (∇ gN) p ν := (hgGradC.memLp_of_hasCompactSupport
    ((hgNc.fderiv ℝ).comp_left (map_zero _))).mono_measure Measure.restrict_le_self
  obtain ⟨liftN, hLiftN, _⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn hgN₁.contDiffOn hgLp hgGradLp
  have hWTrace : W1p.halfSpaceTrace hpTop 0 wN = W1p.halfSpaceTrace hpTop 0 liftN := by
    apply Lp.ext
    have htrace' := (ae_restrict_iff' c.isOpen_innerBoundaryWindow.measurableSet).mp htrace
    filter_upwards [W1p.halfSpaceTrace_contDiffSMul_ae hpTop 0 hχ hχB hgB uN,
      W1p.halfSpaceTrace_apply_ae_of_continuousOn hpTop 0 hgN.continuous.continuousOn hLiftN,
      htrace'] with y hy hly htt
    have hyw : W1p.halfSpaceTrace hpTop 0 wN y =
        χ (WithLp.toLp 2 (0, y)) * W1p.halfSpaceTrace hpTop 0 uN y := hy
    rw [hyw, hly]
    dsimp only [gN]
    by_cases hz : χ (WithLp.toLp 2 (0, y)) = 0
    · rw [hz, zero_mul, zero_mul]
    have hyb := hχsupp (subset_tsupport _ hz)
    have hywin : y ∈ c.innerBoundaryWindow := by
      apply c.mem_innerBoundaryWindow_iff.2
      rw [← chartToNormalPlane.dist_map, chartToNormalPlane_boundary]
      exact hyb
    exact congrArg (χ (WithLp.toLp 2 (0, y)) * ·) (htt hywin)
  have hzN : wN - liftN ∈ w1p0Submodule VolN H p := by
    apply (W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero hpTop 0 _).2
    rw [map_sub, hWTrace, sub_self]
  let C := W1p.compAffineIsometryEquivL i₀.toAffineIsometryEquiv chartNormalHalfSpace_eq_preimage (p := p)
  let w := C wN
  let lift := C liftN
  have hz : w - lift ∈ w1p0Submodule Vol chartNormalHalfSpace p := by
    rw [show w - lift = C (wN - liftN) from (map_sub C wN liftN).symm]
    exact W1p.compAffineIsometryEquivL_mem_w1p0Submodule
      i₀.toAffineIsometryEquiv chartNormalHalfSpace_eq_preimage hzN
  have hMP : MeasurePreserving (i₀ : ChartPlane → NormalPlane)
      ((Vol).restrict (chartNormalHalfSpace : Set ChartPlane)) ν := by
    rw [chartNormalHalfSpace_eq_preimage]
    exact i₀.toAffineIsometryEquiv.measurePreserving.restrict_preimage H.isOpen.measurableSet
  refine ⟨w, lift, hz, ⟨gN ∘ i₀, hgN.comp i₀.toContinuousLinearMap.contDiff, ?_, ?_⟩, ?_⟩
  · exact hgNc.comp_homeomorph i₀.toHomeomorph
  · exact (W1p.value_compAffineIsometryEquivL_ae i₀.toAffineIsometryEquiv
      chartNormalHalfSpace_eq_preimage liftN).trans (hMP.quasiMeasurePreserving.ae_eq_comp hLiftN)
  have hDH : D ≤ chartNormalHalfSpace := inf_le_left
  have hDc : D ≤ c.domain := fun x hx => ⟨ball_subset_ball (by linarith) hx.2, hx.1⟩
  let wd := W1p.restrictL hDH w
  let ud := W1p.restrictL hDc u
  have hGradD : W1p.gradient wd = W1p.gradient ud := by
    apply congrArg W1p.gradient
    apply W1p.ext_value
    apply Lp.ext
    have hμ := Measure.restrict_mono_set Vol hDH
    have hwVal := (W1p.value_compAffineIsometryEquivL_ae i₀.toAffineIsometryEquiv
      chartNormalHalfSpace_eq_preimage wN)
    have hwN := hMP.quasiMeasurePreserving.ae_eq_comp
      (W1p.value_contDiffSMul_ae hχ hB (fun x _ => hχB x) (fun x _ => hgB x) uN)
    have huN := hMP.quasiMeasurePreserving.ae
      (c.value_normalLocalizationInnerL_ae u)
    filter_upwards [W1p.value_restrictL_ae hDH w, W1p.value_restrictL_ae hDc u,
      ae_mono hμ hwVal, ae_mono hμ hwN, ae_mono hμ huN,
      ae_restrict_mem (μ := Vol) D.isOpen.measurableSet] with x hw hu hread hwχ huχ hx
    have hxB : i₀ x ∈ closedBall z (c.radius / 4) := by
      rw [mem_closedBall, i₀.dist_map]
      exact (mem_ball.mp hx.2).le
    have hxB' : i₀ x ∈ closedBall z (c.radius / 2) := closedBall_subset_closedBall (by linarith) hxB
    change W1p.value wd x = W1p.value ud x
    rw [hw, hu, hread]
    change W1p.value wN (i₀ x) = W1p.value u x
    change W1p.value wN (i₀ x) = χ (i₀ x) • W1p.value uN (i₀ x) at hwχ
    rw [hwχ, χ.one_of_mem_closedBall hxB, one_smul, huχ hxB', i₀.symm_apply_apply]
  exact (W1p.gradient_restrictL_ae hDH w).symm.trans
    ((Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ChartPlane p ((Vol).restrict (D : Set ChartPlane)) => (g : ChartPlane → ChartPlane)) hGradD)).trans (W1p.gradient_restrictL_ae hDc u))

end RelativelyCompactSurfaceChart
end PLaplaceGenus

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_chartHalfSpace_smooth_lift_localization
