import SurfaceWeakPChartCriticalBeltrami
import ChartBeltramiCriticalExtension
import ComplexCriticalSetSobolevRemoval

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
/-- The actual surface weak p-equation yields the across-critical
weak Beltrami equation under finite off-critical Dirichlet energy.
The potential is C¹ on the patch and C² only on its noncritical
open subset. -/
theorem surfacePChart_exists_weakBeltrami_of_finite_offCritical_energy
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) (u : V)
    (hweak : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0)
    (j : ι) (O : Set E) (hO : IsOpen O) (hOj : O ⊆ (c j).domain)
    (K : Set E) (hK : IsCompact K) (hKn : K.Nonempty) (hKO : K ⊆ O)
    (Ω : Opens E) [IsFiniteMeasure ((volume : Measure E).restrict (Ω : Set E))]
    (hΩK : (Ω : Set E) ⊆ K)
    (U : E → ℝ) (hU : ContDiffOn ℝ 1 U Ω)
    (hU2 : ContDiffOn ℝ 2 U {x | x ∈ (Ω : Set E) ∧ chartDifferential U x ≠ 0})
    (hv : ∀ᵐ q ∂(a).chartMeasure j, q ∈ (Ω : Set E) →
      WithLp.ofLp (W1p.gradient (u.val j) q) = chartDifferential U q)
    (hA : ContDiffOn ℝ 1
      (fun q => weightedPChartMatrix p.toReal (σ ((c j).coordinates.symm q)) (g.coeff j q)) O)
    (hfL : MemLp (chartComplexGradient U) 2 ((volume : Measure E).restrict (Ω : Set E)))
    (hDL : MemLp (fderiv ℝ (chartComplexGradient U)) 2
      ((volume : Measure E).restrict {x | x ∈ (Ω : Set E) ∧ chartDifferential U x ≠ 0})) :
    ∃ fr fi : ChartW12 Ω,
      weakChartComplexField fr fi =ᵐ[(volume : Measure E).restrict (Ω : Set E)] chartComplexGradient U ∧
      ∃ k d : ℝ, 0 ≤ k ∧ k < 1 ∧ 0 ≤ d ∧
        ∃ μ α : E → ℂ, Measurable μ ∧ Measurable α ∧
          ∀ᵐ x ∂(volume : Measure E).restrict (Ω : Set E),
            ‖μ x‖ ≤ k ∧ ‖α x‖ ≤ d ∧
              weakChartWirtingerBarZ fr fi x =
                μ x * weakChartWirtingerZ fr fi x + α x * weakChartComplexField fr fi x := by
  let f := chartComplexGradient U
  have hFc : ContinuousOn f Ω := continuousOn_chartComplexGradient_of_contDiffOn_one Ω.isOpen hU
  let P : Set E := {x | x ∈ (Ω : Set E) ∧ f x ≠ 0}
  have hP : P = {x | x ∈ (Ω : Set E) ∧ chartDifferential U x ≠ 0} := by
    ext x
    simp [P, f, chartComplexGradient_eq_zero_iff]
  have hPo : IsOpen P := by
    have eP : P = (Ω : Set E) ∩ f ⁻¹' ({0} : Set ℂ)ᶜ := by ext x; simp [P]
    rw [eP]
    exact hFc.isOpen_inter_preimage Ω.isOpen isOpen_compl_singleton
  have hU2P : ContDiffOn ℝ 2 U P := hP.symm ▸ hU2
  have hF1 := contDiffOn_chartComplexGradient hPo hU2P
  have hDl : MemLp (fderiv ℝ f) 2 ((volume : Measure E).restrict P) := hP.symm ▸ hDL
  obtain ⟨fr, fi, hfi⟩ := exists_complexChartW12_of_continuousOn_off_zero hFc
    (fun x hx hn => hF1.contDiffAt (hPo.mem_nhds ⟨hx, hn⟩)) hfL hDl
  refine ⟨fr, fi, hfi, ?_⟩
  exact surfacePChart_exists_weakBeltrami_of_complexGradient_W12 hc horient hp hpTop g σ hσ hσpos
    ρ hρ u hweak j O hO hOj K hK hKn hKO Ω hΩK U hU hU2 hv hA fr fi hfi

end PLaplaceGenus

#print axioms PLaplaceGenus.surfacePChart_exists_weakBeltrami_of_finite_offCritical_energy
