import SurfaceAtlasBoundaryTrace
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.Kernel
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.Multiplication

open MeasureTheory Set Metric TopologicalSpace TauCeti
open scoped ENNReal ContDiff Gradient

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

/-- A smooth cutoff supported in the inner chart ball localizes a section with vanishing
inner-window trace to a zero-boundary Sobolev section of the normal half-space. -/
theorem contDiffSMul_normalLocalizationInnerL_mem_w1p0Submodule
    {M : Type*} [TopologicalSpace M] (c : RelativelyCompactSurfaceChart M)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (u : W1p volume c.domain p)
    (hu : ∀ᵐ y ∂((volume : Measure ℝ).restrict c.innerBoundaryWindow),
      (c.chartFractionalTraceL hp hpTop u).1.1 y = 0)
    {ψ : NormalPlane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψsupp : tsupport ψ ⊆ ball (chartToNormalPlane c.center.val) (c.radius / 2))
    {B : ℝ} (hB : 0 ≤ B) (hψB : ∀ w, |ψ w| ≤ B) (hgradB : ∀ w, ‖∇ ψ w‖ ≤ B) :
    W1p.contDiffSMulL ψ hψ hB (fun w _ => hψB w) (fun w _ => hgradB w)
      (c.normalLocalizationInnerL p u) ∈ w1p0Submodule volume (normalHalfSpace (E := ℝ) 0) p := by
  rw [W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero hpTop, W1p.contDiffSMulL_apply]
  apply Lp.ext
  have hwindow := (ae_restrict_iff' c.isOpen_innerBoundaryWindow.measurableSet).1 hu
  filter_upwards [W1p.halfSpaceTrace_contDiffSMul_ae hpTop 0 hψ hψB hgradB
      (c.normalLocalizationInnerL p u), hwindow,
    Lp.coeFn_zero ℝ p (volume : Measure ℝ)] with y hy hzero hLp
  rw [hy]
  change _ = 0 at hLp
  rw [hLp]
  by_cases hψy : ψ (WithLp.toLp 2 (0, y)) = 0
  · rw [hψy, zero_mul]
  · have hyball := hψsupp (subset_tsupport _ hψy)
    have hywindow : y ∈ c.innerBoundaryWindow := by
      apply c.mem_innerBoundaryWindow_iff.2
      rw [← chartToNormalPlane.dist_map, chartToNormalPlane_boundary]
      exact hyball
    have htrace := hzero hywindow
    change W1p.halfSpaceTrace hpTop 0 (c.normalLocalizationInnerL p u) y = 0 at htrace
    rw [htrace, mul_zero]

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.contDiffSMul_normalLocalizationInnerL_mem_w1p0Submodule
