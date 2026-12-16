import SurfaceWeakPChartInteriorC1
import Proof.FoundationSupplement.TauCeti.MeasureTheory.Function.LocalRepresentative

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

include hc horient in
set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Glue the interior C¹ representatives of a genuine metric weak
solution over the open domain of one chart. -/
theorem surfacePChart_exists_chart_contDiffOn_one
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
    (j : ι)
    (hInterior : ContDiffOn ℝ 1
      (fun q => weightedPChartMatrix p (σ ((c j).coordinates.symm q)) (g.coeff j q)) (c j).domain) :
    ∃ v : E → ℝ, ContDiffOn ℝ 1 v (c j).domain ∧
      (W1p.value (u.val j) : E → ℝ) =ᵐ[(Vol).restrict ((c j).domain : Set E)] v := by
  let Ω := (c j).domain
  exact exists_contDiffOn_ae_eq_of_locally (μ := Vol) (n := 1)
    (Ω := (Ω : Set E)) (u := (W1p.value (u.val j) : E → ℝ)) fun x hx => by
      obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
      obtain ⟨v, hv, hvu, _⟩ := surfacePChart_exists_interior_contDiffOn_one hc horient hp
        g σ hσ hσpos ρ hρ u hweak j Ω le_rfl hr hb hInterior
      exact ⟨ball x (r / 32), ball_mem_nhds _ (by positivity), v, hv, hvu⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.surfacePChart_exists_chart_contDiffOn_one
