import SurfaceBoundarySmoothLiftLocalization
import ChartBoundaryJetConnector
import ChartBoundaryFactorExtension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Matrix
open scoped ContDiff ENNReal Topology Gradient Distributions Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "E" => ChartPlane
local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 6500000 in
/-- Smooth chart trace and the original weighted weak equation give a square
integrable natural-gradient jet and its weak Beltrami bound on the smaller
half-ball. Both derivatives are taken in the chart of the original section. -/
theorem exists_boundary_naturalGradient_jet_of_smooth_trace
    {M : Type*} [TopologicalSpace M] (c : RelativelyCompactSurfaceChart M)
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {W : Opens E} (hCW : closedBall c.center.val (c.radius / 2) ⊆ W)
    {A : E → Mat₂} (hA : ContDiffOn ℝ 3 A W) (hpos : ∀ x ∈ W, (A x).PosDef)
    (u : W1p Vol c.domain (ENNReal.ofReal p)) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (htrace : ∀ᵐ y ∂((volume : Measure ℝ).restrict c.innerBoundaryWindow),
      (c.chartFractionalTraceL
        (by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 (by linarith))
        ENNReal.ofReal_ne_top u).1.1 y =
      f (chartToNormalPlane.symm (WithLp.toLp 2 (0, y))))
    (hweak : ∀ φ : 𝓓(c.domain, ℝ), ∫ x in (c.domain : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x)))) ∂Vol = 0) :
    let U : Opens E := chartNormalHalfSpace ⊓ ⟨ball c.center.val (c.radius / 32), isOpen_ball⟩
    let N := radialGradientPower ((p - 2) / 2) ∘ W1p.gradient u
    ∃ G : E → E →L[ℝ] E, ∃ κ B : ℝ, 0 ≤ κ ∧ κ < 1 ∧ 0 ≤ B ∧
      HasWeakFDerivOn Vol U N G ∧
      MemLp N 2 ((Vol).restrict (U : Set E)) ∧ MemLp G 2 ((Vol).restrict (U : Set E)) ∧
      ∀ᵐ x ∂(Vol).restrict (U : Set E), ‖chartDerivativeBarZ (G x)‖ ≤
        κ * ‖chartDerivativeZ (G x)‖ + B * ‖conjugateChartIso (N x)‖ := by
  intro U N
  let z := c.center.val
  let r := c.radius
  have hr : 0 < r := c.radius_pos
  let H := chartNormalHalfSpace
  let D : Opens E := H ⊓ ⟨ball z (r / 4), isOpen_ball⟩
  let V : Opens E := H ⊓ ⟨ball z (r / 8), isOpen_ball⟩
  let K := closedBall z (r / 2)
  have hUV : U ≤ V := fun _ hx => ⟨hx.1, ball_subset_ball (by linarith) hx.2⟩
  have hVD : V ≤ D := fun _ hx => ⟨hx.1, ball_subset_ball (by linarith) hx.2⟩
  have hDO : D ≤ c.domain := fun _ hx => ⟨ball_subset_ball (by linarith) hx.2, hx.1⟩
  have hDH : D ≤ H := inf_le_left
  have hUK : (U : Set E) ⊆ K := fun _ hx =>
    closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx.2)
  have hDK (x : E) (hx : x ∈ D) : x ∈ closedBall z (r / 4) := ball_subset_closedBall hx.2
  have hK : IsCompact K := isCompact_closedBall z _
  have hKn : K.Nonempty := ⟨z, mem_closedBall_self (by positivity)⟩
  let _ : IsFiniteMeasure ((Vol).restrict (U : Set E)) :=
    isFiniteMeasure_restrict.2 ((measure_mono hUK).trans_lt hK.measure_lt_top).ne
  have hShift (x : E) (t : ℝ) : x + t • e 1 ∈ H ↔ x ∈ H := by
    change 0 < (x + t • e 1) 0 ↔ 0 < x 0
    simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.basisFun_apply]
  have htV : ∀ᶠ t in 𝓝[>] (0 : ℝ), MapsTo (· + t • e 1) V D := by
    have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Iio (r / 8) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < r / 8 from div_pos hr (by norm_num)))
    filter_upwards [hh, self_mem_nhdsWithin] with t ht hu x hx
    have ht₀ : 0 < t := hu
    have hx₀ : dist x z < r / 8 := mem_ball.mp hx.2
    refine ⟨(hShift x t).2 hx.1, mem_ball.2 ?_⟩
    have hc : dist (x + t • e 1) x = t := by
      rw [dist_eq_norm, add_comm x, add_sub_cancel_right, norm_smul, e.norm_eq_one,
        Real.norm_eq_abs, abs_of_pos ht₀, mul_one]
    have hd := dist_triangle (x + t • e 1) x z
    rw [hc] at hd
    have ht₁ : t < r / 8 := ht
    linarith
  have hp₁ : 1 < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 (by linarith)
  obtain ⟨w, lift, hz, ⟨g, hg, hgc, hgf⟩, hGradD⟩ :=
    c.exists_chartHalfSpace_smooth_lift_localization hp₁ ENNReal.ofReal_ne_top u hf htrace
  have hA₁ : ContDiffOn ℝ 1 A W := hA.of_le (by norm_num)
  obtain ⟨L, m, M', Λ, hLc, hm, hM, hΛ, hLD, hLM, hLL⟩ :=
    exists_chart_boundary_fluxFactor_extension (show 0 < r / 4 by positivity)
      (show r / 4 < r / 2 by linarith) W.isOpen hCW hA₁ hpos
  let η : ContDiffBump z := ⟨r / 32, r / 16, by positivity, by linarith⟩
  have hη : ContDiff ℝ ∞ (η : E → ℝ) := η.contDiff
  obtain ⟨B, hB, _, hgB⟩ := ((hη.of_le (by simp) : ContDiff ℝ 1 (η : E → ℝ))
    |>.exists_abs_le_and_norm_gradient_le η.hasCompactSupport)
  have hηV : tsupport (η : E → ℝ) ∩ (H : Set E) ⊆ V := by
    rw [η.tsupport_eq]
    exact fun _ hx => ⟨hx.2, closedBall_subset_ball (by change r / 16 < r / 8; linarith) hx.1⟩
  exact exists_chart_boundary_naturalGradient_jet_of_smooth_localization hp hUV hVD hDO hDH
    (fun t x hx => (hShift x t).2 hx) (fun t x hx => (hShift x t).1 hx) htV
    hK hKn hUK hCW hA hpos (fun x hx => hpos x (hCW (closedBall_subset_closedBall (by linarith) (hDK x hx))))
    hLc.continuousOn (fun x hx => hLD x (hDK x hx)) hm hM hΛ (fun x _ => hLM x)
    (fun x _ y _ => hLL x y) u hweak w lift hz hGradD hg hgc hgf hη η.hasCompactSupport
    (fun x => ⟨η.nonneg (x := x), η.le_one (x := x)⟩) (fun _ hx => η.one_of_mem_closedBall (ball_subset_closedBall hx.2))
    hηV hB hgB

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_boundary_naturalGradient_jet_of_smooth_trace
