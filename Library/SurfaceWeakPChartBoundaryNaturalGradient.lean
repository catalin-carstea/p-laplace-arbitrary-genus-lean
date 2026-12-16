import SurfaceChartBoundaryNaturalGradient
import SurfaceWeakPChartBeltrami

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Matrix Metric
open scoped ContDiff ENNReal Manifold Gradient Distributions Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)

private theorem one_lt_boundary_exponent {p : ℝ} (hp : 2 ≤ p) : 1 < ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 (by linarith)

local notation "a" => toSobolevChartFamily c hc horient
local notation "E" => ChartPlane
local notation "Vol" => (volume : Measure E)

include hc horient in
set_option maxHeartbeats 7500000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Apply the boundary natural-gradient jet to the actual metric weak
solution and its actual chart trace. The ambient coefficient germ agrees
with the weighted chart coefficient where the weak equation is tested. -/
theorem surfacePChart_exists_boundary_naturalGradient_jet
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : (a).compatibleSubmodule (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top)
    (hweak : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      let T := surfaceBoundaryTraceL c hc horient (one_lt_boundary_exponent hp) ENNReal.ofReal_ne_top
      ∀ w : (a).compatibleSubmodule (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top,
        T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0)
    (j : ι) {W : Opens E} (hCW : closedBall (c j).center.val ((c j).radius / 2) ⊆ W)
    {A : E → Mat₂} (hA : ContDiffOn ℝ 3 A W) (hpos : ∀ x ∈ W, (A x).PosDef)
    (hRead : ∀ q ∈ (c j).domain, A q =
      weightedPChartMatrix p (σ ((c j).coordinates.symm q)) (g.coeff j q))
    {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (htrace : ∀ᵐ y ∂((volume : Measure ℝ).restrict (c j).innerBoundaryWindow),
      ((c j).chartFractionalTraceL (one_lt_boundary_exponent hp) ENNReal.ofReal_ne_top
        (u.val j)).1.1 y = f (chartToNormalPlane.symm (WithLp.toLp 2 (0, y)))) :
    let U : Opens E := chartNormalHalfSpace ⊓ ⟨ball (c j).center.val ((c j).radius / 32), isOpen_ball⟩
    let N := radialGradientPower ((p - 2) / 2) ∘ W1p.gradient (u.val j)
    ∃ G : E → E →L[ℝ] E, ∃ κ B : ℝ, 0 ≤ κ ∧ κ < 1 ∧ 0 ≤ B ∧
      HasWeakFDerivOn Vol U N G ∧
      MemLp N 2 ((Vol).restrict (U : Set E)) ∧ MemLp G 2 ((Vol).restrict (U : Set E)) ∧
      ∀ᵐ x ∂(Vol).restrict (U : Set E), ‖chartDerivativeBarZ (G x)‖ ≤
        κ * ‖chartDerivativeZ (G x)‖ + B * ‖conjugateChartIso (N x)‖ := by
  let C := (c j).domain
  have hpR : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hLaw (φ : 𝓓(C, ℝ)) : (∫ x in (C : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient (u.val j) x))))) = 0 := by
    have h := surfacePChartFlux_weak_divergence_zero hc horient (one_lt_boundary_exponent hp)
      ENNReal.ofReal_ne_top g σ hσ hσpos ρ hρ u hweak j C C.isOpen le_rfl
      (fun x => WithLp.ofLp (W1p.gradient (u.val j) x))
      (Eventually.of_forall fun _ _ => rfl) φ φ.contDiff φ.tsupport_subset
    simp only [hpR] at h
    refine (integral_congr_ae ?_).trans h
    filter_upwards [ae_restrict_mem (μ := Vol) C.isOpen.measurableSet] with x hx
    rw [hRead x hx]
  exact (c j).exists_boundary_naturalGradient_jet_of_smooth_trace hp hCW hA hpos (u.val j) hf htrace hLaw

end PLaplaceGenus

#print axioms PLaplaceGenus.surfacePChart_exists_boundary_naturalGradient_jet
