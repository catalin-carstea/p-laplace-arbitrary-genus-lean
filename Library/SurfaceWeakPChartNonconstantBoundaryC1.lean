import SurfaceBoundaryC1FromNaturalChartJet
import SurfaceWeakPChartBoundaryNaturalGradient
import SurfaceWeakPChartChartInteriorC1

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Elementwise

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

private theorem one_lt_boundary_p {p : ℝ} (hp : 2 ≤ p) : 1 < ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 (by linarith)

local notation "a" => toSobolevChartFamily c hc horient
local notation "E" => ChartPlane
local notation "Vol" => (volume : Measure E)
private abbrev facePoint (y : ℝ) : NormalPlane := WithLp.toLp 2 (0, y)

include hc horient in
set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Actual C¹ boundary values for a weak metric p-solution with smooth
nonconstant trace when p≥2. The local normal-plane readout is in the
form consumed by the boundary sign homotopy. -/
theorem surfacePChart_exists_boundary_contDiffOn_one_of_smooth_trace
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : (a).compatibleSubmodule (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top)
    (hweak : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      let T := surfaceBoundaryTraceL c hc horient (one_lt_boundary_p hp) ENNReal.ofReal_ne_top
      ∀ w : (a).compatibleSubmodule (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top,
        T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0)
    (j : ι) (hz : (c j).center.val 0 = 0)
    (hInterior : ContDiffOn ℝ 1
      (fun q => weightedPChartMatrix p (σ ((c j).coordinates.symm q)) (g.coeff j q)) (c j).domain)
    {W : Opens E} (hCW : closedBall (c j).center.val ((c j).radius / 2) ⊆ W)
    {A : E → Mat₂} (hA : ContDiffOn ℝ 3 A W) (hpos : ∀ x ∈ W, (A x).PosDef)
    (hRead : ∀ q ∈ (c j).domain, A q =
      weightedPChartMatrix p (σ ((c j).coordinates.symm q)) (g.coeff j q))
    {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (htrace : ∀ᵐ y ∂((volume : Measure ℝ).restrict (c j).innerBoundaryWindow),
      ((c j).chartFractionalTraceL (one_lt_boundary_p hp) ENNReal.ofReal_ne_top
        (u.val j)).1.1 y = f (chartToNormalPlane.symm (facePoint y))) :
    let O := ball (chartToNormalPlane (c j).center.val) ((c j).radius / 2048)
    ∃ F : NormalPlane → ℝ, ContDiffOn ℝ 1 F O ∧
      ∀ᵐ q ∂(Vol).restrict ((c j).domain : Set E), chartToNormalPlane q ∈ O →
        W1p.value (u.val j) q = F (chartToNormalPlane q) := by
  intro O
  let Ω := (c j).domain
  obtain ⟨v, hv, hvu⟩ := surfacePChart_exists_chart_contDiffOn_one hc horient hp
    g σ hσ hσpos ρ hρ u hweak j hInterior
  obtain ⟨D, κ, B, hκ, hκ', hB, hD, hN₂, hD₂, hI⟩ :=
    surfacePChart_exists_boundary_naturalGradient_jet hc horient hp
      g σ hσ hσpos ρ hρ u hweak j hCW hA hpos hRead hf htrace
  obtain ⟨V, hV, hVread⟩ := (c j).exists_boundaryC1_extension_of_naturalChartJet hz hp
    (u.val j) hv hvu hf htrace hκ hκ' hB ⟨hD, hN₂, hD₂, hI⟩
  let i := chartToNormalPlane
  refine ⟨V ∘ i.symm, hV.comp i.symm.toContinuousLinearMap.contDiff.contDiffOn ?_, ?_⟩
  · intro x hx
    change dist x (i (c j).center.val) < (c j).radius / 2048 at hx
    rw [mem_ball, ← i.dist_map, i.apply_symm_apply]
    exact hx
  filter_upwards [hvu, ae_restrict_mem (μ := Vol) Ω.isOpen.measurableSet] with x hx hxΩ hxO
  have hBall : x ∈ ball (c j).center.val ((c j).radius / 2048) := by
    change dist (i x) (i (c j).center.val) < (c j).radius / 2048 at hxO
    rw [i.dist_map] at hxO
    exact hxO
  have hread := hVread ⟨hxΩ.2, hBall⟩
  change W1p.value (u.val j) x = V (i.symm (i x))
  rwa [i.symm_apply_apply, hread]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfacePChart_exists_boundary_contDiffOn_one_of_smooth_trace
