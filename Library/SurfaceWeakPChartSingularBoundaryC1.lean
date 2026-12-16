import SingularChartBoundaryH2
import SurfaceSingularChartInteriorReadout
import OrdinaryH2WeakChartDistortion
import SurfaceBoundaryC1FromOrdinaryH2
import ChartDualGradientCriticalIndex

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Matrix
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Elementwise Gradient Distributions

noncomputable section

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

private theorem singular_boundary_exponent {p : ℝ} (hp : 1 < p) : 1 < ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 hp

local notation "a" => toSobolevChartFamily c hc horient
local notation "E" => ChartPlane
private abbrev facePoint (y : ℝ) : NormalPlane := WithLp.toLp 2 (0, y)
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

include hc horient in
set_option maxHeartbeats 8500000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The actual singular-range weak metric p-solution with smooth
nonconstant Dirichlet values extends C¹ across the local flat face.
The readout is the form consumed by the boundary sign homotopy. -/
theorem surfacePChart_exists_boundary_contDiffOn_one_of_smooth_trace_subquadratic
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2) [Fact (1 ≤ ENNReal.ofReal p)]
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : (a).compatibleSubmodule (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top)
    (hweak : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      let T := surfaceBoundaryTraceL c hc horient (singular_boundary_exponent hp) ENNReal.ofReal_ne_top
      ∀ w : (a).compatibleSubmodule (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top,
        T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0)
    (j : ι) (hz : (c j).center.val 0 = 0)
    (hInterior : ContDiffOn ℝ 3
      (fun q => weightedPChartMatrix p (σ ((c j).coordinates.symm q)) (g.coeff j q)) (c j).domain)
    {O : Opens E} (hCO : closedBall (c j).center.val ((c j).radius / 2) ⊆ O)
    {A : E → Mat₂} (hA : ContDiffOn ℝ ∞ A O) (hpos : ∀ x ∈ O, (A x).PosDef)
    (hRead : ∀ q ∈ (c j).domain, A q =
      weightedPChartMatrix p (σ ((c j).coordinates.symm q)) (g.coeff j q))
    {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (htrace : ∀ᵐ y ∂((volume : Measure ℝ).restrict (c j).innerBoundaryWindow),
      ((c j).chartFractionalTraceL (singular_boundary_exponent hp) ENNReal.ofReal_ne_top
        (u.val j)).1.1 y = f (chartToNormalPlane.symm (facePoint y))) :
    let S := ball (chartToNormalPlane (c j).center.val) ((c j).radius / 4096)
    ∃ F : NormalPlane → ℝ, ContDiffOn ℝ 1 F S ∧
      ∀ᵐ q ∂(Vol).restrict ((c j).domain : Set E), chartToNormalPlane q ∈ S →
        W1p.value (u.val j) q = F (chartToNormalPlane q) := by
  let c₀ := c j
  let Ω := c₀.domain
  let z := c₀.center.val
  let r := c₀.radius
  have hr : 0 < r := c₀.radius_pos
  let U := flatChartHalfBall z (r / 32)
  have hUΩ : U ≤ Ω := fun x hx => ⟨ball_subset_ball (by linarith) hx.2, hx.1⟩
  have hpR : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hChart {V : Opens E} (hV : V ≤ Ω) (φ : 𝓓(V, ℝ)) :
      ∫ x in (V : Set E), fderiv ℝ (φ : E → ℝ) x
        (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient (u.val j) x)))) = 0 := by
    have hh := surfacePChartFlux_weak_divergence_zero hc horient (singular_boundary_exponent hp)
      ENNReal.ofReal_ne_top g σ hσ hσpos ρ hρ u hweak j V V.isOpen hV
      (fun x => WithLp.ofLp (W1p.gradient (u.val j) x)) (Eventually.of_forall fun _ _ => rfl)
      φ φ.contDiff φ.tsupport_subset
    simp only [hpR] at hh
    refine (integral_congr_ae ?_).trans hh
    filter_upwards [ae_restrict_mem (μ := Vol) V.isOpen.measurableSet] with x hx
    rw [hRead x (hV hx)]
  obtain ⟨w, hw, hG⟩ := c₀.exists_chart_boundary_H2_of_smooth_trace_subquadratic hp hp₂
    hCO hA hpos (u.val j) hf htrace (hChart le_rfl)
  obtain ⟨v, hv, hvu, hv₃⟩ := surfacePChart_exists_singular_chart_interior_readout hc horient
    hp hp₂ g σ hσ hσpos ρ hρ u hweak j hInterior
  have hv₂ : ContDiffOn ℝ 2 v {x | x ∈ (U : Set E) ∧ chartDifferential v x ≠ 0} := by
    refine (hv₃.of_le (by norm_num)).mono fun x hx => ⟨hUΩ hx.1, ?_⟩
    exact (chartDifferential_zero_iff_gradient_zero v x).not.mp hx.2
  let K := closedBall z (r / 2)
  have hUK : (U : Set E) ⊆ K := fun x hx =>
    closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx.2)
  have hVal : (Wkp.value 2 w : E → ℝ) =ᵐ[(Vol).restrict (U : Set E)] v :=
    hw.trans (ae_restrict_of_ae_restrict_of_subset hUΩ hvu)
  have hWeakU (φ : 𝓓(U, ℝ)) : ∫ x in (U : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient (Wkp.firstOrder 1 w) x)))) = 0 := by
    refine (integral_congr_ae ?_).trans (hChart hUΩ φ)
    filter_upwards [hG] with x hx
    rw [hx]
    rfl
  obtain ⟨k, d, hk, hk₁, hd, hD⟩ := exists_ordinaryH2_chart_distortion hp w O.isOpen
    (isCompact_closedBall z (r / 2)) ⟨z, mem_closedBall_self (by positivity)⟩ hUK hCO
    (hA.of_le (by simp)) (fun x hx => hpos x (hCO hx)) (hv.mono hUΩ) hv₂ hVal hWeakU
  exact c₀.exists_boundaryC1_extension_of_ordinaryH2 hz (singular_boundary_exponent hp)
    ENNReal.ofReal_ne_top (u.val j) hv hvu hf htrace w hw hG hk hk₁ hd hD

end PLaplaceGenus

#print axioms PLaplaceGenus.surfacePChart_exists_boundary_contDiffOn_one_of_smooth_trace_subquadratic
