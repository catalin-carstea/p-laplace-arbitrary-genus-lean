import SurfaceWeakPChartRemovableBeltrami
import BeltramiLocalOffCriticalEnergy

open Filter Function Set MeasureTheory TopologicalSpace Matrix TauCeti Metric Complex
open scoped Manifold ContDiff ENNReal Topology ComplexConjugate Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop

include hc horient hp in
set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 240000 in
/-- On a small genuine interior chart ball, the actual weak surface
p-equation gives the Beltrami system across critical points from C¹
potential regularity and C³ regularity only on the noncritical
locus. The classical L² differential bound is derived internally. -/
theorem surfacePChart_exists_local_weakBeltrami_of_contDiff_offCritical
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) (u : V)
    (hweak : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0)
    (j : ι) (O : Set E) (hO : IsOpen O) (hOj : O ⊆ (c j).domain)
    (K : Set E) (hK : IsCompact K) (hKn : K.Nonempty) (hKO : K ⊆ O)
    (Ω : Opens E) (hΩK : (Ω : Set E) ⊆ K)
    (U : E → ℝ) (hU : ContDiffOn ℝ 1 U Ω)
    (hU3 : ContDiffOn ℝ 3 U {x | x ∈ (Ω : Set E) ∧ chartDifferential U x ≠ 0})
    (hv : ∀ᵐ q ∂(a).chartMeasure j, q ∈ (Ω : Set E) →
      WithLp.ofLp (W1p.gradient (u.val j) q) = chartDifferential U q)
    (hA : ContDiffOn ℝ 1
      (fun q => weightedPChartMatrix p.toReal (σ ((c j).coordinates.symm q)) (g.coeff j q)) O)
    {x : E} (hx : x ∈ Ω) :
    ∃ r > 0, closedBall x r ⊆ (Ω : Set E) ∧
      let B : Opens E := ⟨ball x r, isOpen_ball⟩
      ∃ fr fi : ChartW12 B,
        weakChartComplexField fr fi =ᵐ[(volume : Measure E).restrict (B : Set E)] chartComplexGradient U ∧
        ∃ k d : ℝ, 0 ≤ k ∧ k < 1 ∧ 0 ≤ d ∧
          ∃ μ α : E → ℂ, Measurable μ ∧ Measurable α ∧
            ∀ᵐ y ∂(volume : Measure E).restrict (B : Set E),
              ‖μ y‖ ≤ k ∧ ‖α y‖ ≤ d ∧ weakChartWirtingerBarZ fr fi y =
                μ y * weakChartWirtingerZ fr fi y + α y * weakChartComplexField fr fi y := by
  let f := chartComplexGradient U
  have hfC : ContinuousOn f Ω := continuousOn_chartComplexGradient_of_contDiffOn_one Ω.isOpen hU
  let P := {q | q ∈ (Ω : Set E) ∧ chartDifferential U q ≠ 0}
  have hP : IsOpen P := by
    have he : P = (Ω : Set E) ∩ f ⁻¹' ({0} : Set ℂ)ᶜ := by
      ext q; simp [P, f, chartComplexGradient_eq_zero_iff]
    rw [he]
    exact hfC.isOpen_inter_preimage Ω.isOpen isOpen_compl_singleton
  have hF2 : ContDiffOn ℝ 2 f P := contDiffOn_chartComplexGradient_of_fderiv hP (by norm_num) hU3
  have hU2 : ContDiffOn ℝ 2 U P := hU3.of_le (by norm_num)
  obtain ⟨k, d, hk, hk1, hd, hI⟩ := surfacePChart_exists_Wirtinger_inequality hc horient hp hpTop
    g σ hσ hσpos ρ hρ u hweak j O hO hOj K hK hKn hKO Ω hΩK U hU hU2 hv hA
  have hn (q : E) (hq : f q ≠ 0) : chartDifferential U q ≠ 0 :=
    (chartComplexGradient_eq_zero_iff U q).not.mp hq
  obtain ⟨r, hr, hclosed, hDr⟩ := exists_memLp_fderiv_off_zero_of_Wirtinger_inequality Ω.isOpen hfC
    (fun q hq hq0 => hF2.contDiffAt (hP.mem_nhds ⟨hq, hn q hq0⟩)) hk hk1 hd
    (fun q hq hq0 => hI q hq (hn q hq0)) x hx
  refine ⟨r, hr, hclosed, ?_⟩
  let B : Opens E := ⟨ball x r, isOpen_ball⟩
  have hB : (B : Set E) ⊆ Ω := ball_subset_closedBall.trans hclosed
  have hbK := hB.trans hΩK
  have : IsFiniteMeasure ((volume : Measure E).restrict (B : Set E)) :=
    isFiniteMeasure_restrict.2 ((measure_mono (ball_subset_closedBall (x := x) (ε := r))).trans_lt
      (isCompact_closedBall x r).measure_lt_top).ne
  have hfL : MemLp f 2 ((volume : Measure E).restrict (B : Set E)) :=
    (hfC.mono hclosed).memLp_restrict_of_subset_isCompact (isCompact_closedBall x r)
      isOpen_ball.measurableSet ball_subset_closedBall 2
  have hDL : MemLp (fderiv ℝ f) 2
      ((volume : Measure E).restrict {q | q ∈ (B : Set E) ∧ chartDifferential U q ≠ 0}) := by
    have he : {y | y ∈ ball x r ∧ f y ≠ 0} =
        {q | q ∈ (B : Set E) ∧ chartDifferential U q ≠ 0} := by
      ext q
      change (q ∈ ball x r ∧ f q ≠ 0) ↔ (q ∈ ball x r ∧ chartDifferential U q ≠ 0)
      simp [f, chartComplexGradient_eq_zero_iff]
    exact he ▸ hDr
  exact surfacePChart_exists_weakBeltrami_of_finite_offCritical_energy hc horient hp hpTop g σ hσ hσpos
    ρ hρ u hweak j O hO hOj K hK hKn hKO B hbK U (hU.mono hB)
    (hU2.mono (fun _ hq => ⟨hB hq.1, hq.2⟩)) (hv.mono (fun _ hq hy => hq (hB hy))) hA hfL hDL

end PLaplaceGenus

#print axioms PLaplaceGenus.surfacePChart_exists_local_weakBeltrami_of_contDiff_offCritical
