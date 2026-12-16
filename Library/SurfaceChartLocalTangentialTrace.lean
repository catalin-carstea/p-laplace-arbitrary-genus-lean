import SurfaceChartLocalTraceValue
import Mathlib.MeasureTheory.Measure.OpenPos

open Function Filter MeasureTheory Set Metric TopologicalSpace Topology TauCeti
open scoped ENNReal ContDiff

noncomputable section

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]

/-- Same chart Sobolev trace gives equal local continuous boundary values
and the same tangential derivative for their C¹ representatives. -/
theorem exists_common_boundary_tangential_derivative_of_local_chart_trace
    (c : RelativelyCompactSurfaceChart M) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (u₀ u₁ : W1p volume c.domain p)
    {W O K : Set NormalPlane} (hW : IsOpen W) (hO : IsOpen O)
    (hK : IsCompact K) (hOK : O ⊆ K) (hKW : K ⊆ W)
    (hOinner : O ⊆ ball (chartToNormalPlane c.center.val) (c.radius / 2))
    (htrace : ∀ᵐ y ∂(volume.restrict {y : ℝ | WithLp.toLp 2 (0, y) ∈ O}),
      (c.chartFractionalTraceL hp hpTop u₀).1.1 y = (c.chartFractionalTraceL hp hpTop u₁).1.1 y)
    {f₀ f₁ : NormalPlane → ℝ} (hf₀ : ContDiffOn ℝ 1 f₀ W) (hf₁ : ContDiffOn ℝ 1 f₁ W)
    (hu₀ : ∀ᵐ q ∂volume.restrict (c.domain : Set ChartPlane),
      chartToNormalPlane q ∈ O → W1p.value u₀ q = f₀ (chartToNormalPlane q))
    (hu₁ : ∀ᵐ q ∂volume.restrict (c.domain : Set ChartPlane),
      chartToNormalPlane q ∈ O → W1p.value u₁ q = f₁ (chartToNormalPlane q)) :
    ∃ b : ℝ → ℝ, ∀ y : ℝ, WithLp.toLp 2 (0, y) ∈ O →
      HasDerivAt b (fderiv ℝ f₀ (WithLp.toLp 2 (0, y)) (WithLp.toLp 2 (0, 1))) y ∧
        HasDerivAt b (fderiv ℝ f₁ (WithLp.toLp 2 (0, y)) (WithLp.toLp 2 (0, 1))) y := by
  let k := fun y : ℝ => (WithLp.toLp 2 (0,y) : NormalPlane)
  have hk : Continuous k := by fun_prop
  have hkD (y : ℝ) : HasDerivAt k (WithLp.toLp 2 (0,1)) y := by
    let L : (ℝ × ℝ) ≃L[ℝ] NormalPlane := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
    have hPair := (hasDerivAt_const y (0 : ℝ)).prodMk (hasDerivAt_id y)
    exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y hPair
  let S := k ⁻¹' O
  have hS : IsOpen S := hO.preimage hk
  have hmap : MapsTo k S W := fun y hy => hKW (hOK hy)
  have h₀ := c.chartFractionalTraceL_eq_local_boundary_value hp hpTop u₀ hW hO hK hOK hKW hOinner hf₀ hu₀
  have h₁ := c.chartFractionalTraceL_eq_local_boundary_value hp hpTop u₁ hW hO hK hOK hKW hOinner hf₁ hu₁
  have hAE : f₀ ∘ k =ᵐ[volume.restrict S] f₁ ∘ k := by
    filter_upwards [h₀, h₁, htrace] with y hy₀ hy₁ hy
    exact hy₀.symm.trans (hy.trans hy₁)
  have hEqual : EqOn (f₀ ∘ k) (f₁ ∘ k) S := Measure.eqOn_open_of_ae_eq hAE hS
    (hf₀.continuousOn.comp hk.continuousOn hmap) (hf₁.continuousOn.comp hk.continuousOn hmap)
  refine ⟨f₀ ∘ k, fun y hy => ?_⟩
  have hyS : y ∈ S := hy
  have hf₀D := ((hf₀.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds (hmap hyS))).hasFDerivAt
  have hf₁D := ((hf₁.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds (hmap hyS))).hasFDerivAt
  have h₀D := hf₀D.comp_hasDerivAt y (hkD y)
  have h₁D := hf₁D.comp_hasDerivAt y (hkD y)
  exact ⟨h₀D, h₁D.congr_of_eventuallyEq (hEqual.eventuallyEq_of_mem (hS.mem_nhds hyS))⟩

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_common_boundary_tangential_derivative_of_local_chart_trace

open scoped Manifold

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) (toSobolevChartFamily c hc horient) hpTop
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop

include hc horient hp in
set_option maxHeartbeats 3800000 in
/-- The same actual surface trace identifies the common tangential
derivative of two local C¹ chart representatives. -/
theorem exists_common_boundary_tangential_derivative_of_local_surface_trace
    (u₀ u₁ : V) (hbase : T u₀ = T u₁) (j : ι)
    {W O K : Set NormalPlane} (hW : IsOpen W) (hO : IsOpen O)
    (hK : IsCompact K) (hOK : O ⊆ K) (hKW : K ⊆ W)
    (hOinner : O ⊆ ball (chartToNormalPlane (c j).center.val) ((c j).radius / 2))
    {f₀ f₁ : NormalPlane → ℝ} (hf₀ : ContDiffOn ℝ 1 f₀ W) (hf₁ : ContDiffOn ℝ 1 f₁ W)
    (hu₀ : ∀ᵐ q ∂volume.restrict ((c j).domain : Set ChartPlane),
      chartToNormalPlane q ∈ O → W1p.value (u₀.val j) q = f₀ (chartToNormalPlane q))
    (hu₁ : ∀ᵐ q ∂volume.restrict ((c j).domain : Set ChartPlane),
      chartToNormalPlane q ∈ O → W1p.value (u₁.val j) q = f₁ (chartToNormalPlane q)) :
    ∃ b : ℝ → ℝ, ∀ y : ℝ, WithLp.toLp 2 (0, y) ∈ O →
      HasDerivAt b (fderiv ℝ f₀ (WithLp.toLp 2 (0, y)) (WithLp.toLp 2 (0, 1))) y ∧
        HasDerivAt b (fderiv ℝ f₁ (WithLp.toLp 2 (0, y)) (WithLp.toLp 2 (0, 1))) y := by
  have hface : {y : ℝ | WithLp.toLp 2 (0,y) ∈ O} ⊆ (c j).innerBoundaryWindow := by
    intro y hy
    apply (c j).mem_innerBoundaryWindow_iff.2
    have hd := hOinner hy
    change dist (WithLp.toLp 2 (0,y)) (chartToNormalPlane (c j).center.val) < (c j).radius / 2 at hd
    rwa [← chartToNormalPlane_boundary, chartToNormalPlane.dist_map] at hd
  have h₀ := coe_surfaceBoundaryTraceL_ae c hc horient hp hpTop u₀ j
  have h₁ := coe_surfaceBoundaryTraceL_ae c hc horient hp hpTop u₁ j
  rw [hbase] at h₀
  have htrace := ae_mono (Measure.restrict_mono_set volume hface) (h₀.symm.trans h₁)
  exact (c j).exists_common_boundary_tangential_derivative_of_local_chart_trace hp hpTop
    (u₀.val j) (u₁.val j) hW hO hK hOK hKW hOinner htrace hf₀ hf₁ hu₀ hu₁

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_common_boundary_tangential_derivative_of_local_surface_trace
