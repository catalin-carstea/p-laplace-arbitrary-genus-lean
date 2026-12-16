import SurfaceWeakPChartSubquadraticOffCriticalC3
import Proof.FoundationSupplement.TauCeti.MeasureTheory.Function.LocalRepresentative

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Elementwise Gradient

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

private theorem one_lt_singular_boundary_p {p : ℝ} (hp : 1 < p) : 1 < ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 hp

local notation "a" => toSobolevChartFamily c hc horient
local notation "E" => ChartPlane
local notation "Vol" => (volume : Measure E)

include hc horient in
set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- One chart representative reads the actual weak solution throughout
the open chart and retains the stronger smoothness precisely on its own
noncritical set. -/
theorem surfacePChart_exists_singular_chart_interior_readout
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2) [Fact (1 ≤ ENNReal.ofReal p)]
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : (a).compatibleSubmodule (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top)
    (hweak : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      let T := surfaceBoundaryTraceL c hc horient (one_lt_singular_boundary_p hp) ENNReal.ofReal_ne_top
      ∀ w : (a).compatibleSubmodule (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top,
        T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0)
    (j : ι)
    (hInterior : ContDiffOn ℝ 3
      (fun q => weightedPChartMatrix p (σ ((c j).coordinates.symm q)) (g.coeff j q)) (c j).domain) :
    ∃ v : E → ℝ, ContDiffOn ℝ 1 v (c j).domain ∧
      (W1p.value (u.val j) : E → ℝ) =ᵐ[(Vol).restrict ((c j).domain : Set E)] v ∧
      ContDiffOn ℝ 3 v ((c j).domain ∩ {x | ∇ v x ≠ 0} : Set E) := by
  let Ω := (c j).domain
  let f := (W1p.value (u.val j) : E → ℝ)
  have hLocal (x : E) (hx : x ∈ Ω) :
      ∃ B : Set E, IsOpen B ∧ x ∈ B ∧ B ⊆ Ω ∧ ∃ v : E → ℝ, ContDiffOn ℝ 1 v B ∧
        f =ᵐ[(Vol).restrict B] v ∧ ContDiffOn ℝ 3 v (B ∩ {y | ∇ v y ≠ 0}) := by
    obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
    obtain ⟨v, hv, hvu, _, hC₃⟩ := surfacePChart_exists_interior_contDiffOn_three_offCritical_subquadratic
      hc horient hp hp₂ g σ hσ hσpos ρ hρ u hweak j Ω le_rfl hr hb hInterior
    refine ⟨ball x (r / 512), isOpen_ball, mem_ball_self (by positivity), ?_, v, hv, hvu, hC₃⟩
    exact ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hb)
  obtain ⟨v, hv, hvu⟩ := exists_contDiffOn_ae_eq_of_locally (μ := Vol) (n := 1)
    (Ω := (Ω : Set E)) (u := f) (fun x hx => by
      obtain ⟨B, hB, hxB, _, v, hv, hy, _⟩ := hLocal x hx
      exact ⟨B, hB.mem_nhds hxB, v, hv, hy⟩)
  refine ⟨v, hv, hvu, ?_⟩
  intro x hx
  obtain ⟨B, hB, hxB, hBΩ, v', hv', hv'u, hv'₃⟩ := hLocal x hx.1
  have hEq : EqOn v' v B := Measure.eqOn_open_of_ae_eq
    (hv'u.symm.trans (ae_restrict_of_ae_restrict_of_subset hBΩ hvu)) hB hv'.continuousOn
    (hv.continuousOn.mono hBΩ)
  have hN : v' =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem (hB.mem_nhds hxB) hEq
  have hg : ∇ v' x = ∇ v x := congrArg (InnerProductSpace.toDual ℝ E).symm hN.fderiv_eq
  have hg' : ContinuousOn (∇ v') B :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hv'.continuousOn_fderiv_of_isOpen hB le_rfl)
  have hO : IsOpen (B ∩ {y | ∇ v' y ≠ 0}) :=
    hg'.isOpen_inter_preimage hB isOpen_compl_singleton
  have hx' : ∇ v' x ≠ 0 := by rw [hg]; exact hx.2
  exact ((hv'₃.contDiffAt (hO.mem_nhds ⟨hxB, hx'⟩)).congr_of_eventuallyEq hN.symm).contDiffWithinAt

end PLaplaceGenus

#print axioms PLaplaceGenus.surfacePChart_exists_singular_chart_interior_readout
