import SurfaceHalfPlanePrimalTransport
import SurfaceHalfPlaneDualTransport
import Mathlib.Analysis.Fourier.LpSpace

open Function MeasureTheory Set Filter Metric TopologicalSpace TauCeti Matrix
open scoped ENNReal Manifold ContDiff ComplexConjugate Topology InnerProductSpace

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private abbrev Plane := ℝ × ℝ

theorem integral_cartesianOutwardComponent_dilation (J : Plane → Plane)
    {ε : ℝ} (hε : 0 < ε) (y₀ : ℝ) (f : ℝ → ℝ) :
    (∫ y, cartesianOutwardComponent (boundaryModelCurrent J ε y₀) y * f (ε⁻¹ * (y - y₀))) =
      ∫ y, cartesianOutwardComponent J y * f y := by
  let G := fun y => cartesianOutwardComponent J y * f y
  have hpt (y : ℝ) : cartesianOutwardComponent (boundaryModelCurrent J ε y₀) y *
      f (ε⁻¹ * (y - y₀)) = ε⁻¹ * G (ε⁻¹ * (y - y₀)) := by
    have hp : boundaryModelPullback ε y₀ (0, y) = (0, ε⁻¹ * (y - y₀)) := by
      ext <;> simp [boundaryModelPullback]
    simp [cartesianOutwardComponent, boundaryModelCurrent, hp, G]
    ring
  have htr := (measurePreserving_add_right (volume : Measure ℝ) (-y₀)).integral_comp
    (MeasurableEquiv.addRight (-y₀)).measurableEmbedding (fun y => G (ε⁻¹ * y))
  simp_rw [hpt, integral_const_mul]
  change ε⁻¹ * (∫ y, (fun x => G (ε⁻¹ * x)) (y + (-y₀))) = ∫ y, G y
  rw [htr, Measure.integral_comp_inv_mul_left G ε, abs_of_pos hε, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hε.ne', one_mul]

theorem halfPlaneCutoffStreamRealCurrent_outward_pairing {a b c R : ℝ}
    (hc : 0 < c) (hd : 0 ≤ a * c - b ^ 2) (hR : 0 < R)
    (η : SchwartzMap ℝ ℂ) (hηr : ∀ y, conj (η y) = η y) (hη : ∀ y, R ≤ |y| → η y = 0) :
    let g := angularSchwartzFourier η
    (∫ y, cartesianOutwardComponent (halfPlaneCutoffStreamRealCurrent a b c g R) y * (η y).re) =
      halfPlaneDetFactor a b c * ∫ ξ, |ξ| * ‖g ξ‖ ^ (2 : ℕ) := by
  intro g
  let φ := halfPlaneRealPrimalTrial a b c g R
  let J := halfPlaneCutoffStreamRealCurrent a b c g R
  have hgS := schwartz_moment_tangent g
  have hgT := @schwartz_moment_inward a b c hc g
  have hgTS := @schwartz_moment_mixed a b c hc g
  have hφ := (halfPlaneRealPrimalTrial_contDiff_gradient hc g.integrable hgS hgT R).1
  have hφc := halfPlaneRealPrimalTrial_hasCompactSupport hR a b c g
  have htrace := halfPlaneRealPrimalTrial_hasTrace hR a b c η (fun y hy => hη y hy.le)
  have h := halfPlaneCutoffStreamRealCurrent_test_pairing hc hd hR η hη φ hφ hφc
    (fun y => ((Complex.conj_eq_iff_re.mp (hηr y)).symm).trans
      (congrArg ((↑) : ℝ → ℂ) (htrace y).symm))
  change (∫ q, fderiv ℝ φ q (J q) ∂halfPlaneMeasure) =
    halfPlaneDetFactor a b c * ∫ ξ, |ξ| * ‖g ξ‖ ^ (2 : ℕ) at h
  rw [halfPlaneCutoffStreamRealCurrent_green hc g.integrable hgS hgT hgTS R φ hφ hφc] at h
  rw [← integral_neg] at h
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans h
  change -(J (0, y)).1 * (η y).re = -(φ (0, y) * (J (0, y)).1)
  have hy : φ (0, y) = (η y).re := htrace y
  rw [hy]
  ring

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
set_option maxHeartbeats 3500000 in
/-- If a surface Sobolev section has the rescaled local Schwartz trace, the
compact divergence-free certificate pairs exactly at the frozen Fourier
energy. The pairing does not depend on the section away from that trace. -/
theorem eventually_surfaceMatrixDualTrial_matchesTrace
    (A₀ : Mat₂) (hA : A₀.PosDef) (j : ι)
    {y₀ : ℝ} (hy₀ : y₀ ∈ (c j).innerBoundaryWindow)
    {W : Set ℝ} (hW : IsOpen W) (hyW : y₀ ∈ W) (hWi : W ⊆ (c j).innerBoundaryWindow)
    (η : SchwartzMap ℝ ℂ) (hηr : ∀ y, conj (η y) = η y) {R : ℝ} (hR : 0 < R)
    (hη : ∀ y, R ≤ |y| → η y = 0) :
    let g := angularSchwartzFourier η
    let J₀ := halfPlaneCutoffStreamRealCurrent (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) g R
    let J := fun ε => toNormalPlaneCurrent (boundaryModelCurrent J₀ ε y₀)
    ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ∀ w : V,
      ((boundaryTraceCoordinatesL (p := 2) c hc (T w) j : ℝ → ℝ) =ᵐ[volume.restrict W]
        fun y => (η (ε⁻¹ * (y - y₀))).re) →
      (∫ q, ⟪chartToNormalPlane.symm (J ε (chartToNormalPlane q)), W1p.gradient (w.val j) q⟫_ℝ
        ∂(a).chartMeasure j) =
          halfPlaneDetFactor (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) * ∫ ξ, |ξ| * ‖g ξ‖ ^ (2 : ℕ) := by
  intro g J₀ J
  let d := c j
  have hc₀ : 0 < A₀ 0 0 := hA.diag_pos
  have hd₀ : 0 < A₀ 1 1 * A₀ 0 0 - (A₀ 1 0) ^ 2 := by
    have hs := hA.isHermitian
    have heq : A₀ 0 1 = A₀ 1 0 := by
      have h := congrArg (fun x : Mat₂ => x 1 0) hs
      simpa only [Matrix.conjTranspose_apply, star_trivial] using h
    have hd := hA.det_pos
    rw [Matrix.det_fin_two, heq] at hd
    nlinarith
  have hcompact : HasCompactSupport J₀ := hasCompactSupport_halfPlaneCutoffStreamRealCurrent hR _ _ _ _
  let U : Set Plane := Prod.snd ⁻¹' W
  have hU : IsOpen U := hW.preimage continuous_snd
  have hU₀ : (0, y₀) ∈ U := hyW
  have hgS := schwartz_moment_tangent g
  have hgT := @schwartz_moment_inward (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) hc₀ g
  have hgTS := @schwartz_moment_mixed (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) hc₀ g
  have hJC : ContinuousOn J₀ closedPhysicalHalfPlane :=
    continuousOn_halfPlaneCutoffStreamRealCurrent hc₀ g.integrable hgS hgT R
  have hJM : Measurable J₀ := measurable_halfPlaneCutoffStreamRealCurrent _ _ _ g.continuous.measurable R
  obtain ⟨hH, hN, hT⟩ := halfPlaneCutoffStreamRealCurrent_hasGreenData hc₀ g.integrable hgS hgT hgTS R
  filter_upwards [eventually_surfaceCompactDualTrial_pairing hc horient j hy₀ J₀ _ hcompact hJC hJM hH hN hT,
    eventually_boundaryModel_support_subset hcompact hU hU₀,
    (eventually_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ε ∈ Ioi (0 : ℝ))]
    with ε hpair hs hε
  have hε' : 0 < ε := hε
  let ψ := cartesianOutwardComponent (boundaryModelCurrent J₀ ε y₀)
  have hψs (y : ℝ) (hy : y ∉ W) : ψ y = 0 := by
    have hq : ((0 : ℝ), y) ∉ tsupport (J₀ ∘ boundaryModelPullback ε y₀) :=
      fun h => hy (hs h)
    have hz := image_eq_zero_of_notMem_tsupport hq
    change -(ε⁻¹ • (J₀ ∘ boundaryModelPullback ε y₀) (0, y)).1 = 0
    rw [hz, smul_zero]
    rfl
  intro w hw
  let z := (boundaryTraceCoordinatesL (p := 2) c hc (T w) j : ℝ → ℝ)
  calc
    _ = ∫ y in d.innerBoundaryWindow, ψ y * z y := hpair w
    _ = ∫ y in W, ψ y * z y := by
      have he := setIntegral_eq_integral_of_ae_compl_eq_zero
        (μ := volume.restrict d.innerBoundaryWindow) (s := W)
        (f := fun y => ψ y * z y)
        (Eventually.of_forall fun y hy => by rw [hψs y hy, zero_mul])
      rw [Measure.restrict_restrict_of_subset hWi] at he
      exact he.symm
    _ = ∫ y in W, ψ y * (η (ε⁻¹ * (y - y₀))).re :=
      integral_congr_ae (hw.mono fun y h => congrArg (fun z : ℝ => ψ y * z) h)
    _ = ∫ y, ψ y * (η (ε⁻¹ * (y - y₀))).re :=
      setIntegral_eq_integral_of_ae_compl_eq_zero (Eventually.of_forall fun y hy => by rw [hψs y hy, zero_mul])
    _ = ∫ y, cartesianOutwardComponent J₀ y * (η y).re :=
      integral_cartesianOutwardComponent_dilation J₀ hε' y₀ (fun y => (η y).re)
    _ = _ := halfPlaneCutoffStreamRealCurrent_outward_pairing hc₀ hd₀.le hR η hηr hη

include hc horient in
set_option maxHeartbeats 3500000 in
/-- If a surface Sobolev section has the rescaled local Schwartz trace, the
compact divergence-free certificate pairs exactly at the frozen Fourier
energy. The pairing does not depend on the section away from that trace. -/
theorem eventually_surfaceHalfPlaneDualTrial_matchesTrace
    (C : SurfaceConductivityDensity c) (j : ι)
    {y₀ : ℝ} (hy₀ : y₀ ∈ (c j).innerBoundaryWindow)
    {W : Set ℝ} (hW : IsOpen W) (hyW : y₀ ∈ W) (hWi : W ⊆ (c j).innerBoundaryWindow)
    (η : SchwartzMap ℝ ℂ) (hηr : ∀ y, conj (η y) = η y) {R : ℝ} (hR : 0 < R)
    (hη : ∀ y, R ≤ |y| → η y = 0) :
    let q₀ := chartProductCoordinates.symm (0, y₀)
    let A₀ := C.coeff j q₀
    let g := angularSchwartzFourier η
    let J₀ := halfPlaneCutoffStreamRealCurrent (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) g R
    let J := fun ε => toNormalPlaneCurrent (boundaryModelCurrent J₀ ε y₀)
    ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0, ∀ w : V,
      ((boundaryTraceCoordinatesL (p := 2) c hc (T w) j : ℝ → ℝ) =ᵐ[volume.restrict W]
        fun y => (η (ε⁻¹ * (y - y₀))).re) →
      (∫ q, ⟪chartToNormalPlane.symm (J ε (chartToNormalPlane q)), W1p.gradient (w.val j) q⟫_ℝ
        ∂(a).chartMeasure j) =
          halfPlaneDetFactor (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) * ∫ ξ, |ξ| * ‖g ξ‖ ^ (2 : ℕ) := by
  intro q₀ A₀ g J₀ J
  have hA : A₀.PosDef := C.posDef j q₀ (boundaryModelPoint_mem_coordinateClosure (c j) hy₀)
  exact eventually_surfaceMatrixDualTrial_matchesTrace hc horient A₀ hA j hy₀ hW hyW hWi η hηr hR hη

end PLaplaceGenus

#print axioms PLaplaceGenus.eventually_surfaceHalfPlaneDualTrial_matchesTrace
