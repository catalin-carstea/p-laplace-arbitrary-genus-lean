import SurfaceSingularChartInteriorReadout
import SurfaceSuperquadraticChartInteriorReadout
import SurfaceWeakPChartCriticalIndex
import ChartCriticalIndexDichotomy

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Elementwise Gradient InnerProductSpace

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

private theorem one_lt_index_exponent {p : ℝ} (hp : 1 < p) : 1 < ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 hp

local notation "a" => toSobolevChartFamily c hc horient
local notation "E" => ChartPlane
local notation "Vol" => (volume : Measure E)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

include hc horient in
set_option maxHeartbeats 6800000 in
set_option synthInstance.maxHeartbeats 170000 in
/-- For every p>1, the genuine weak surface p-solution has a single C¹
chart representative with the actual weak gradient. The representative
is C³ off its critical set. On the connected open chart its gradient
either vanishes everywhere or has only isolated zeros of negative
ordinary chart index. -/
theorem surfacePChart_exists_chart_interior_regular_and_critical_indices
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : (a).compatibleSubmodule (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top)
    (hweak : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      let T := surfaceBoundaryTraceL c hc horient (one_lt_index_exponent hp) ENNReal.ofReal_ne_top
      ∀ w : (a).compatibleSubmodule (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top,
        T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0)
    (j : ι)
    (hA : ContDiffOn ℝ 3
      (fun q => weightedPChartMatrix p (σ ((c j).coordinates.symm q)) (g.coeff j q)) (c j).domain) :
    let U := (c j).domain
    ∃ v : E → ℝ, ContDiffOn ℝ 1 v U ∧
      (W1p.value (u.val j) : E → ℝ) =ᵐ[(Vol).restrict (U : Set E)] v ∧
      (W1p.gradient (u.val j) : E → E) =ᵐ[(Vol).restrict (U : Set E)] ∇ v ∧
      ContDiffOn ℝ 3 v ((U : Set E) ∩ {x | ∇ v x ≠ 0}) ∧
      ((∀ x ∈ U, chartDifferential v x = 0) ∨
        ∀ x ∈ U, chartDifferential v x = 0 → HasNegativeChartCriticalIndex U v x) := by
  intro U
  have hRep : ∃ v : E → ℝ, ContDiffOn ℝ 1 v U ∧
      (W1p.value (u.val j) : E → ℝ) =ᵐ[(Vol).restrict (U : Set E)] v ∧
      ContDiffOn ℝ 3 v ((U : Set E) ∩ {x | ∇ v x ≠ 0}) := by
    by_cases hp₂ : 2 ≤ p
    · exact surfacePChart_exists_superquadratic_chart_interior_readout
        hc horient hp₂ g σ hσ hσpos ρ hρ u hweak j hA
    · exact surfacePChart_exists_singular_chart_interior_readout
        hc horient hp (lt_of_not_ge hp₂) g σ hσ hσpos ρ hρ u hweak j hA
  obtain ⟨v, hv, hVU, hv₃⟩ := hRep
  have hGrad := W1p.gradient_ae_eq_of_contDiffOn (u.val j) hv hVU
  have hCont : ContinuousOn (∇ v) U :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hv.continuousOn_fderiv_of_isOpen U.isOpen le_rfl)
  have hDiff (x : E) : WithLp.ofLp (∇ v x) = chartDifferential v x := by
    funext k
    change (∇ v x) k = fderiv ℝ v x (e k)
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm, EuclideanSpace.basisFun_inner]
  have hIndex (x : E) (hx : x ∈ U) (hx₀ : chartDifferential v x = 0)
      (hnonflat : ¬ ∀ᶠ y in 𝓝 x, chartDifferential v y = 0) :
      HasNegativeChartCriticalIndex U v x := by
    obtain ⟨R, hR, hKU⟩ := nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hx)
    let K := closedBall x R
    let B : Opens E := ⟨ball x R, isOpen_ball⟩
    have hBK : (B : Set E) ⊆ K := ball_subset_closedBall
    have hBU : B ≤ U := hBK.trans hKU
    have hvB : ContDiffOn ℝ 3 v {y | y ∈ (B : Set E) ∧ chartDifferential v y ≠ 0} :=
      hv₃.mono fun y hy => ⟨hBU hy.1, (chartDifferential_zero_iff_gradient_zero v y).not.mp hy.2⟩
    have hRead : ∀ᵐ y ∂(a).chartMeasure j, y ∈ (B : Set E) →
        WithLp.ofLp (W1p.gradient (u.val j) y) = chartDifferential v y := by
      change ∀ᵐ y ∂(Vol).restrict (U : Set E), _ 
      filter_upwards [hGrad] with y hy _
      rw [hy, hDiff]
    have hpR : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
    have hA' : ContDiffOn ℝ 1
        (fun q => weightedPChartMatrix (ENNReal.ofReal p).toReal (σ ((c j).coordinates.symm q)) (g.coeff j q)) U := by
      simpa only [hpR] using hA.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)
    obtain ⟨m, hm, r, hr, hrB, hIso, hWind⟩ :=
      surfacePChart_exists_local_critical_index hc horient (one_lt_index_exponent hp) ENNReal.ofReal_ne_top
        g σ hσ hσpos ρ hρ u hweak j U U.isOpen (show (U : Set E) ⊆ (c j).domain from Subset.rfl)
        K (isCompact_closedBall _ _) ⟨x, mem_closedBall_self hR.le⟩ hKU B hBK v (hv.mono hBU)
        hvB hRead hA' (mem_ball_self hR) hx₀ hnonflat
    exact ⟨m, hm, r, hr, hrB.trans hBU, hIso, hWind⟩
  exact ⟨v, hv, hVU, hGrad, hv₃, chartCriticalIndex_dichotomy U.isOpen
    (c j).convex_domain.isPreconnected hCont hIndex⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.surfacePChart_exists_chart_interior_regular_and_critical_indices
