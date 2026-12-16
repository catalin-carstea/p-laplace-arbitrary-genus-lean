import SurfaceCartesianDualTrial

open Filter Function Set MeasureTheory TopologicalSpace TauCeti Matrix Metric
open scoped Manifold ContDiff ENNReal NNReal Topology Gradient InnerProductSpace Distributions

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev Plane := ℝ × ℝ
private abbrev Hspace := normalHalfSpace (E := ℝ) 0

set_option maxHeartbeats 2600000 in
/-- The compact real stream supplies continuous divergence data on the closed
half-plane and cancelling directional derivatives in the interior. -/
theorem halfPlaneCutoffStreamRealCurrent_hasGreenData {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * g ξ))
    (hgTS : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * ((Complex.I * (ξ : ℂ)) * g ξ)))
    (R : ℝ) :
    let J := halfPlaneCutoffStreamRealCurrent a b c g R
    let H := fun q => (halfPlaneCutoffMixedDerivative a b c
      (fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ) R q).re
    ContinuousOn H closedPhysicalHalfPlane ∧
      (∀ S ⦃T⦄, 0 < T → HasDerivAt (fun t => (J (t, S)).1) (-H (T, S)) T) ∧
      (∀ S ⦃T⦄, 0 < T → HasDerivAt (fun s => (J (T, s)).2) (H (T, S)) S) := by
  intro J H
  let m := fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ
  have hm := integrable_streamSymbol_mul a b c hg
  have hmS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * m ξ) := by
    simpa only [m, mul_assoc, mul_left_comm] using integrable_streamSymbol_mul a b c hgS
  have hmT : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * m ξ) := by
    simpa only [m, mul_assoc, mul_left_comm] using integrable_streamSymbol_mul a b c hgT
  have hmTS : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * ((Complex.I * (ξ : ℂ)) * m ξ)) := by
    simpa only [m, mul_assoc, mul_left_comm] using integrable_streamSymbol_mul a b c hgTS
  refine ⟨Complex.continuous_re.comp_continuousOn
    (continuousOn_halfPlaneCutoffMixedDerivative hc hm hmS hmT hmTS R), ?_, ?_⟩
  · intro S T hT
    have h := (halfPlaneCutoffStreamChartCurrent_div_free hc hg hgS hgT hgTS R S hT).1
    have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt T h
    simpa only [J, H, halfPlaneCutoffStreamRealCurrent, Complex.reCLM_apply, Function.comp_def,
      Complex.neg_re] using h'
  · intro S T hT
    have h := (halfPlaneCutoffStreamChartCurrent_div_free hc hg hgS hgT hgTS R S hT).2
    have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt S h
    simpa only [J, H, halfPlaneCutoffStreamRealCurrent, Complex.reCLM_apply, Function.comp_def] using h'

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := (2 : ℝ≥0∞)) a (by simp)
local notation "T" => surfaceBoundaryTraceL c hc horient (p := (2 : ℝ≥0∞)) (by norm_num) (by simp)


include hc horient in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A compact Cartesian current with divergence data transports to the
actual weak chart gradient, pairing with the surface boundary trace. -/
theorem eventually_surfaceCompactDualTrial_pairing
    (j : ι) {y₀ : ℝ} (hy₀ : y₀ ∈ (c j).innerBoundaryWindow)
    (J₀ : Plane → Plane) (H₀ : Plane → ℝ)
    (hJ₀K : HasCompactSupport J₀) (hJ₀C : ContinuousOn J₀ closedPhysicalHalfPlane)
    (hJ₀M : Measurable J₀) (hH₀ : ContinuousOn H₀ closedPhysicalHalfPlane)
    (hN₀ : ∀ S ⦃τ⦄, 0 < τ → HasDerivAt (fun t => (J₀ (t, S)).1) (-H₀ (τ, S)) τ)
    (hT₀ : ∀ S ⦃τ⦄, 0 < τ → HasDerivAt (fun s => (J₀ (τ, s)).2) (H₀ (τ, S)) S) :
    let J := fun ε => toNormalPlaneCurrent (boundaryModelCurrent J₀ ε y₀)
    let ψ := fun ε => cartesianOutwardComponent (boundaryModelCurrent J₀ ε y₀)
    ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ∀ w : V,
      (∫ q, ⟪chartToNormalPlane.symm (J ε (chartToNormalPlane q)), W1p.gradient (w.val j) q⟫_ℝ
        ∂(a).chartMeasure j) = ∫ y in (c j).innerBoundaryWindow,
          ψ ε y * (boundaryTraceCoordinatesL (p := 2) c hc (T w) j : ℝ → ℝ) y := by
  intro J ψ
  let d := c j
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
  let U := e ⁻¹' ball (chartToNormalPlane d.center.val) (d.radius / 2)
  have hU : IsOpen U := isOpen_ball.preimage e.continuous
  have hU₀ : (0, y₀) ∈ U := by
    change e (0, y₀) ∈ ball (chartToNormalPlane d.center.val) (d.radius / 2)
    change WithLp.toLp 2 ((0 : ℝ), y₀) ∈ _
    change dist (WithLp.toLp 2 ((0 : ℝ), y₀)) (chartToNormalPlane d.center.val) < d.radius / 2
    rw [← chartToNormalPlane_boundary, chartToNormalPlane.dist_map]
    exact d.mem_innerBoundaryWindow_iff.1 hy₀
  have hpos : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ε ∈ Ioi (0 : ℝ) := eventually_mem_nhdsWithin
  filter_upwards [eventually_boundaryModel_support_subset hJ₀K hU hU₀, hpos] with ε hs hε
  have hε' : 0 < ε := hε
  let Jp := boundaryModelCurrent J₀ ε y₀
  let L := boundaryModelPullback ε y₀
  have hLc := (contDiff_boundaryModelPullback ε y₀).continuous
  have hJp : ContinuousOn Jp closedPhysicalHalfPlane := by
    change ContinuousOn (ε⁻¹ • (J₀ ∘ L)) closedPhysicalHalfPlane
    exact (hJ₀C.comp hLc.continuousOn (boundaryModelPullback_maps_closed hε' y₀)).const_smul _
  have hJpm : Measurable Jp := by
    change Measurable (ε⁻¹ • (J₀ ∘ L))
    exact (hJ₀M.comp hLc.measurable).const_smul _
  have hJs : ∀ q ∉ U, Jp q = 0 := by
    intro q hq
    have hz : q ∉ tsupport (J₀ ∘ L) := fun h => hq (hs h)
    change ε⁻¹ • (J₀ ∘ L) q = 0
    rw [image_eq_zero_of_notMem_tsupport hz, smul_zero]
  have hJpK : HasCompactSupport Jp := by
    apply HasCompactSupport.intro
      (e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall (chartToNormalPlane d.center.val) (d.radius / 2)))
    exact fun q hq => hJs q (fun hx => hq (ball_subset_closedBall hx))
  have hJN := memLp_toNormalPlaneCurrent hJpm hJp hJpK
  have hψ := memLp_cartesianOutwardComponent hJp hJpK
  have hJN_s : ∀ q ∉ ball (chartToNormalPlane d.center.val) (d.radius / 2), J ε q = 0 := by
    intro q hq
    have hz : WithLp.ofLp q ∉ U := by
      intro h
      change e (WithLp.ofLp q) ∈ ball (chartToNormalPlane d.center.val) (d.radius / 2) at h
      exact hq h
    change WithLp.toLp 2 (Jp (WithLp.ofLp q)) = 0
    rw [hJs _ hz]
    rfl
  have hψs : ∀ y ∉ d.innerBoundaryWindow, ψ ε y = 0 := by
    intro y hy
    have hyU : ((0 : ℝ), y) ∉ U := by
      intro hyU
      apply hy
      apply d.mem_innerBoundaryWindow_iff.2
      change e (0, y) ∈ ball (chartToNormalPlane d.center.val) (d.radius / 2) at hyU
      change WithLp.toLp 2 ((0 : ℝ), y) ∈ _ at hyU
      change dist (WithLp.toLp 2 ((0 : ℝ), y)) (chartToNormalPlane d.center.val) < d.radius / 2 at hyU
      rwa [← chartToNormalPlane_boundary, chartToNormalPlane.dist_map] at hyU
    change -(Jp (0, y)).1 = 0
    simp [hJs _ hyU]
  have hG := normalPlane_green_of_cartesian Jp (fun φ hφ hφc =>
    boundaryModelCurrent_green J₀ _ hJ₀C hH₀ hN₀ hT₀ hε' y₀ φ hφ hφc)
  intro w
  have hpair := d.chart_current_pairing_eq_fractionalTrace hJN hψ hJN_s hψs hG (w.val j)
  have hcoord := coe_surfaceBoundaryTraceL_ae c hc horient
    (by norm_num : (1 : ℝ≥0∞) < 2) (by simp) w j
  calc
    _ = ∫ y in d.innerBoundaryWindow,
        ψ ε y * (d.chartFractionalTraceL (by norm_num : (1 : ℝ≥0∞) < 2) (by simp) (w.val j)).1.1 y := hpair
    _ = _ := integral_congr_ae (hcoord.symm.mono fun y h => congrArg (fun z : ℝ => ψ ε y * z) h)

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem boundaryModelPoint_mem_coordinateClosure (d : RelativelyCompactSurfaceChart M)
    {y₀ : ℝ} (hy₀ : y₀ ∈ d.innerBoundaryWindow) :
    chartProductCoordinates.symm (0, y₀) ∈ d.coordinateClosure := by
  let y := surfaceBoundaryModelPoint y₀
  have he : chartProductCoordinates y.val = (0, y₀) := by simp [y, surfaceBoundaryModelPoint]
  have hb : y.val ∈ ball d.center.val (d.radius / 2) := d.mem_innerBoundaryWindow_iff.1 hy₀
  have hball := ball_subset_ball (half_le_self d.radius_pos.le) hb
  have hs : d.chart.symm y ∈ d.source := ⟨y, hball, rfl⟩
  have ht := d.closedBall_subset_target (ball_subset_closedBall hball)
  refine ⟨d.chart.symm y, subset_closure hs, ?_⟩
  change (𝓡∂ 2) (d.chart (d.chart.symm y)) = chartProductCoordinates.symm (0, y₀)
  rw [d.chart.right_inv ht]
  exact (chartProductCoordinates.symm_apply_apply y.val).symm.trans (congrArg chartProductCoordinates.symm he)

include hc horient in
set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The rescaled compact Fourier stream is a genuine lower certificate on
the surface Sobolev atlas. It pairs with every compatible section through
its actual weak chart gradient and factors through the boundary trace. -/
theorem eventually_surfaceHalfPlaneDualTrial_pairing
    (C : SurfaceConductivityDensity c) (j : ι)
    {y₀ : ℝ} (hy₀ : y₀ ∈ (c j).innerBoundaryWindow)
    (η : SchwartzMap ℝ ℂ) {R : ℝ} (hR : 0 < R) :
    let q₀ := chartProductCoordinates.symm (0, y₀)
    let A₀ := C.coeff j q₀
    let J₀ := halfPlaneCutoffStreamRealCurrent (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) (angularSchwartzFourier η) R
    let J := fun ε => toNormalPlaneCurrent (boundaryModelCurrent J₀ ε y₀)
    let ψ := fun ε => cartesianOutwardComponent (boundaryModelCurrent J₀ ε y₀)
    ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ∀ w : V,
      (∫ q, ⟪chartToNormalPlane.symm (J ε (chartToNormalPlane q)), W1p.gradient (w.val j) q⟫_ℝ
        ∂(a).chartMeasure j) = ∫ y in (c j).innerBoundaryWindow,
          ψ ε y * (boundaryTraceCoordinatesL (p := 2) c hc (T w) j : ℝ → ℝ) y := by
  intro q₀ A₀ J₀ J ψ

  have hq₀c : q₀ ∈ (c j).coordinateClosure := boundaryModelPoint_mem_coordinateClosure (c j) hy₀
  have hc₀ : 0 < A₀ 0 0 := (C.posDef j q₀ hq₀c).diag_pos
  let γ := angularSchwartzFourier η
  let b₀ := A₀ 1 0
  let a₀ := A₀ 1 1
  let c₀ := A₀ 0 0
  have hγS := schwartz_moment_tangent γ
  have hγT := @schwartz_moment_inward a₀ b₀ c₀ hc₀ γ
  have hγTS := @schwartz_moment_mixed a₀ b₀ c₀ hc₀ γ
  have hJ₀K := hasCompactSupport_halfPlaneCutoffStreamRealCurrent hR a₀ b₀ c₀ γ
  have hJ₀C := continuousOn_halfPlaneCutoffStreamRealCurrent hc₀ γ.integrable hγS hγT R
  have hJ₀M := measurable_halfPlaneCutoffStreamRealCurrent a₀ b₀ c₀ γ.continuous.measurable R
  obtain ⟨hH₀, hN₀, hT₀⟩ := halfPlaneCutoffStreamRealCurrent_hasGreenData hc₀ γ.integrable hγS hγT hγTS R
  exact eventually_surfaceCompactDualTrial_pairing hc horient j hy₀ J₀ _ hJ₀K hJ₀C hJ₀M hH₀ hN₀ hT₀

end PLaplaceGenus

#print axioms PLaplaceGenus.eventually_surfaceHalfPlaneDualTrial_pairing
