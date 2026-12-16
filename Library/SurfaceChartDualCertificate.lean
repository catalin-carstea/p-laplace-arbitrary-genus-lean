import HalfSpaceCurrentSobolev
import SurfaceTraceCoordinates
import SurfaceChartFluxProduct
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Function MeasureTheory Set Filter Metric Topology TopologicalSpace TauCeti
open scoped ENNReal Manifold ContDiff Gradient InnerProductSpace Distributions

noncomputable section

namespace PLaplaceGenus

namespace RelativelyCompactSurfaceChart

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev H := normalHalfSpace (E := ℝ) 0
private abbrev i₀ := chartToNormalPlane
private noncomputable abbrev ν := (volume : Measure NormalPlane).restrict H

variable {M : Type*} [TopologicalSpace M] (c : RelativelyCompactSurfaceChart M)

set_option maxHeartbeats 2300000 in
/-- Where the inner localization equals the original chart section, it
preserves the weak gradient after the isometric coordinate change. -/
theorem gradient_normalLocalizationInnerL_on_ball (u : W1p volume c.domain 2) :
    ∀ᵐ q ∂volume.restrict (c.domain : Set ChartPlane),
      i₀ q ∈ ball (i₀ c.center.val) (c.radius / 2) →
      W1p.gradient u q = i₀.symm (W1p.gradient (c.normalLocalizationInnerL 2 u) (i₀ q)) := by
  let v := c.normalLocalizationInnerL 2 u
  let w := c.fromNormalHalfSpaceL 2 v
  let I : Opens ChartPlane := ⟨i₀ ⁻¹' ball (i₀ c.center.val) (c.radius / 2),
    isOpen_ball.preimage i₀.continuous⟩
  let U := c.domain ⊓ I
  have hU : U ≤ c.domain := inf_le_left
  have hmp : MeasurePreserving (i₀ : ChartPlane → NormalPlane)
      (volume.restrict (c.domain : Set ChartPlane))
      (volume.restrict (c.normalDomain : Set NormalPlane)) :=
    c.domain_eq_preimage_normalDomain ▸ i₀.toAffineIsometryEquiv.measurePreserving.restrict_preimage
      c.normalDomain.isOpen.measurableSet
  have hnorm := ae_mono (Measure.restrict_mono_set volume c.normalDomain_le)
    (c.value_normalLocalizationInnerL_ae u)
  have hnv := hmp.quasiMeasurePreserving.ae hnorm
  have hwVal : W1p.value w =ᵐ[volume.restrict (c.domain : Set ChartPlane)]
      fun q => W1p.value v (i₀ q) := c.value_fromNormalHalfSpaceL_ae v
  have hUv : ∀ᵐ q ∂volume.restrict (U : Set ChartPlane), W1p.value (w - u) q = 0 := by
    have hr := Measure.restrict_mono_set volume hU
    filter_upwards [ae_mono hr hwVal, ae_mono hr hnv, ae_restrict_mem U.isOpen.measurableSet,
      ae_mono hr (Lp.coeFn_sub (W1p.value w) (W1p.value u))] with q hwq hvq hq hsub
    have hqi : i₀ q ∈ ball (i₀ c.center.val) (c.radius / 2) := hq.2
    rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, hsub, Pi.sub_apply, hwq]
    change W1p.value v (i₀ q) - W1p.value u q = 0
    have h := hvq (ball_subset_closedBall hqi)
    change W1p.value v (i₀ q) = W1p.value u (i₀.symm (i₀ q)) at h
    rw [i₀.symm_apply_apply] at h
    rw [h, sub_self]
  have hz := W1p.gradient_ae_eq_zero_of_value_ae_eq_zero hU hUv
  have hg := (W1p.gradient_compAffineIsometryEquivL_ae i₀.toAffineIsometryEquiv
    c.domain_eq_preimage_normalDomain (W1p.restrictL c.normalDomain_le v))
  have hgr := W1p.gradient_restrictL_ae c.normalDomain_le v
  have hgn := hmp.quasiMeasurePreserving.ae_eq_comp hgr
  have hwGrad : W1p.gradient w =ᵐ[volume.restrict (c.domain : Set ChartPlane)]
      fun q => i₀.symm (W1p.gradient v (i₀ q)) := by
    filter_upwards [hg, hgn] with q hq hq'
    change W1p.gradient w q = i₀.symm (W1p.gradient (W1p.restrictL c.normalDomain_le v) (i₀ q)) at hq
    rw [hq]
    exact congrArg i₀.symm (by simpa only [Function.comp_apply] using hq')
  have hlocal : ∀ᵐ q ∂volume.restrict (U : Set ChartPlane),
      W1p.gradient u q = i₀.symm (W1p.gradient v (i₀ q)) := by
    have hr := Measure.restrict_mono_set volume hU
    filter_upwards [hz, ae_mono hr hwGrad, ae_mono hr (Lp.coeFn_sub (W1p.gradient w) (W1p.gradient u))]
      with q hq hwq hs
    rw [map_sub, hs, Pi.sub_apply, hwq] at hq
    exact (sub_eq_zero.mp hq).symm
  have hUeq : (U : Set ChartPlane) = (c.domain : Set ChartPlane) ∩ (I : Set ChartPlane) := rfl
  rw [hUeq, inter_comm, ← Measure.restrict_restrict I.isOpen.measurableSet] at hlocal
  exact (ae_restrict_iff' I.isOpen.measurableSet).mp hlocal

set_option maxHeartbeats 3200000 in
/-- A compact normal-plane lower certificate supported in the inner ball
pairs with the actual chart weak gradient and chart fractional trace. -/
theorem chart_current_pairing_eq_fractionalTrace
    {J : NormalPlane → NormalPlane} {ψ : ℝ → ℝ}
    (hJ : MemLp J 2 ν) (hψ : MemLp ψ 2 volume)
    (hJs : ∀ q, q ∉ ball (i₀ c.center.val) (c.radius / 2) → J q = 0)
    (hψs : ∀ y, y ∉ c.innerBoundaryWindow → ψ y = 0)
    (hGreen : ∀ φ : 𝓓((⊤ : Opens NormalPlane), ℝ),
      (∫ q, ⟪J q, ∇ (φ : NormalPlane → ℝ) q⟫_ℝ ∂ν) =
        ∫ y, ψ y * φ (WithLp.toLp 2 (0, y)))
    (u : W1p volume c.domain 2) :
    (∫ q, ⟪i₀.symm (J (i₀ q)), W1p.gradient u q⟫_ℝ
      ∂volume.restrict (c.domain : Set ChartPlane)) =
      ∫ y in c.innerBoundaryWindow,
        ψ y * (c.chartFractionalTraceL (by norm_num : (1 : ℝ≥0∞) < 2) (by simp) u).1.1 y := by
  let v := c.normalLocalizationInnerL 2 u
  let F := fun w => ⟪J w, W1p.gradient v w⟫_ℝ
  have hmp : MeasurePreserving (i₀ : ChartPlane → NormalPlane)
      (volume.restrict (c.domain : Set ChartPlane))
      (volume.restrict (c.normalDomain : Set NormalPlane)) :=
    c.domain_eq_preimage_normalDomain ▸ i₀.toAffineIsometryEquiv.measurePreserving.restrict_preimage
      c.normalDomain.isOpen.measurableSet
  have he : MeasurableEmbedding (i₀ : ChartPlane → NormalPlane) :=
    i₀.toHomeomorph.measurableEmbedding
  have hpair : (fun q => ⟪i₀.symm (J (i₀ q)), W1p.gradient u q⟫_ℝ) =ᵐ[
      volume.restrict (c.domain : Set ChartPlane)] F ∘ i₀ := by
    filter_upwards [c.gradient_normalLocalizationInnerL_on_ball u] with q hq
    by_cases hqi : i₀ q ∈ ball (i₀ c.center.val) (c.radius / 2)
    · rw [hq hqi]
      exact i₀.symm.inner_map_map _ _
    · simp [F, hJs (i₀ q) hqi]
  have hfzero : ∀ᵐ w ∂ν, w ∉ (c.normalDomain : Set NormalPlane) → F w = 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure NormalPlane)) H.isOpen.measurableSet]
      with w hH hw
    have hno : w ∉ ball (i₀ c.center.val) (c.radius / 2) := by
      intro hB
      exact hw ⟨hH, ball_subset_ball (half_le_self c.radius_pos.le) hB⟩
    simp [F, hJs w hno]
  calc
    _ = ∫ q, F (i₀ q) ∂volume.restrict (c.domain : Set ChartPlane) := integral_congr_ae hpair
    _ = ∫ w in c.normalDomain, F w := hmp.integral_comp he F
    _ = ∫ w, F w ∂ν := by
      have h := setIntegral_eq_integral_of_ae_compl_eq_zero hfzero
      rwa [Measure.restrict_restrict_of_subset c.normalDomain_le] at h
    _ = ∫ y, ψ y * W1p.halfSpaceTrace (by simp) 0 v y :=
      halfSpace_current_pairing_of_smooth_tests hJ hψ hGreen v
    _ = ∫ y in c.innerBoundaryWindow, ψ y * W1p.halfSpaceTrace (by simp) 0 v y :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero
        (Eventually.of_forall fun y hy => by rw [hψs y hy, zero_mul])).symm
    _ = _ := rfl

end RelativelyCompactSurfaceChart
end PLaplaceGenus

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.chart_current_pairing_eq_fractionalTrace
