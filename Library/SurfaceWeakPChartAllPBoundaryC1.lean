import SurfaceWeakPChartNonconstantBoundaryC1
import SurfaceWeakPChartSingularBoundaryC1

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

private theorem all_p_boundary_exponent {p : ℝ} (hp : 1 < p) : 1 < ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 hp

local notation "a" => toSobolevChartFamily c hc horient
local notation "E" => ChartPlane
private abbrev facePoint (y : ℝ) : NormalPlane := WithLp.toLp 2 (0, y)
local notation "Vol" => (volume : Measure E)

include hc horient in
set_option maxHeartbeats 8500000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- A single local boundary readout for the actual weak metric solution
with smooth trace throughout the range 1 < p. -/
theorem surfacePChart_exists_boundary_contDiffOn_one_of_smooth_trace_all_p
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : (a).compatibleSubmodule (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top)
    (hweak : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      let T := surfaceBoundaryTraceL c hc horient (all_p_boundary_exponent hp) ENNReal.ofReal_ne_top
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
      ((c j).chartFractionalTraceL (all_p_boundary_exponent hp) ENNReal.ofReal_ne_top
        (u.val j)).1.1 y = f (chartToNormalPlane.symm (facePoint y))) :
    let S := ball (chartToNormalPlane (c j).center.val) ((c j).radius / 4096)
    ∃ F : NormalPlane → ℝ, ContDiffOn ℝ 1 F S ∧
      ∀ᵐ q ∂(Vol).restrict ((c j).domain : Set E), chartToNormalPlane q ∈ S →
        W1p.value (u.val j) q = F (chartToNormalPlane q) := by
  intro S
  by_cases hp₂ : p < 2
  · exact surfacePChart_exists_boundary_contDiffOn_one_of_smooth_trace_subquadratic
      hc horient hp hp₂ g σ hσ hσpos ρ hρ u hweak j hz hInterior hCO hA hpos hRead hf htrace
  · obtain ⟨F, hF, hFread⟩ :=
      surfacePChart_exists_boundary_contDiffOn_one_of_smooth_trace hc horient
        (le_of_not_gt hp₂) g σ hσ hσpos ρ hρ u hweak j hz
        (hInterior.of_le (by norm_num)) hCO (hA.of_le (by simp)) hpos hRead hf htrace
    have hsub : S ⊆ ball (chartToNormalPlane (c j).center.val) ((c j).radius / 2048) :=
      ball_subset_ball (by linarith [(c j).radius_pos])
    exact ⟨F, hF.mono hsub, hFread.mono fun _ h hx => h (hsub hx)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.surfacePChart_exists_boundary_contDiffOn_one_of_smooth_trace_all_p
