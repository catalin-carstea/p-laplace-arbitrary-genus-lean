import SurfaceWeakPChartBoundedBeltrami
import ChartBeltramiCriticalExtension
import WeakChartBeltrami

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
/-- The actual surface weak equation gives the almost-everywhere
Beltrami system across critical points provided the conjugated
complex gradient lies in W¹². C² regularity is required only where
the gradient is nonzero. -/
theorem surfacePChart_exists_weakBeltrami_of_complexGradient_W12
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
    (hU2 : ContDiffOn ℝ 2 U {x | x ∈ (Ω : Set E) ∧ chartDifferential U x ≠ 0})
    (hv : ∀ᵐ q ∂(a).chartMeasure j, q ∈ (Ω : Set E) →
      WithLp.ofLp (W1p.gradient (u.val j) q) = chartDifferential U q)
    (hA : ContDiffOn ℝ 1
      (fun q => weightedPChartMatrix p.toReal (σ ((c j).coordinates.symm q)) (g.coeff j q)) O)
    (fr fi : ChartW12 Ω)
    (hf : weakChartComplexField fr fi =ᵐ[(volume : Measure E).restrict (Ω : Set E)] chartComplexGradient U) :
    ∃ k d : ℝ, 0 ≤ k ∧ k < 1 ∧ 0 ≤ d ∧
      ∃ μ α : E → ℂ, Measurable μ ∧ Measurable α ∧
        ∀ᵐ x ∂(volume : Measure E).restrict (Ω : Set E),
          ‖μ x‖ ≤ k ∧ ‖α x‖ ≤ d ∧
            weakChartWirtingerBarZ fr fi x =
              μ x * weakChartWirtingerZ fr fi x + α x * weakChartComplexField fr fi x := by
  let f := chartComplexGradient U
  have hfC : ContinuousOn f Ω := continuousOn_chartComplexGradient_of_contDiffOn_one Ω.isOpen hU
  let P : Set E := {x | x ∈ (Ω : Set E) ∧ chartDifferential U x ≠ 0}
  have heP : P = (Ω : Set E) ∩ f ⁻¹' ({0} : Set ℂ)ᶜ := by
    ext x
    simp [P, f, chartComplexGradient_eq_zero_iff]
  have hoP : IsOpen P := by
    rw [heP]
    exact hfC.isOpen_inter_preimage Ω.isOpen isOpen_compl_singleton
  let W : Opens E := ⟨P, hoP⟩
  have hW : W ≤ Ω := fun x hx => hx.1
  obtain ⟨k, d, hk, hk1, hd, hI⟩ := surfacePChart_exists_Wirtinger_inequality hc horient hp hpTop
    g σ hσ hσpos ρ hρ u hweak j O hO hOj K hK hKn hKO Ω hΩK U hU hU2 hv hA
  have hfW : weakChartComplexField fr fi =ᵐ[(volume : Measure E).restrict (W : Set E)] f :=
    ae_restrict_of_ae_restrict_of_subset hW hf
  obtain ⟨hz, hbar⟩ := ae_weakChartWirtinger_eq_chartWirtinger_on_contDiff hW fr fi
    (contDiffOn_chartComplexGradient hoP hU2) hfW
  have hWI : ∀ᵐ x ∂(volume : Measure E).restrict (W : Set E),
      ‖weakChartWirtingerBarZ fr fi x‖ ≤
        k * ‖weakChartWirtingerZ fr fi x‖ + d * ‖weakChartComplexField fr fi x‖ := by
    filter_upwards [hz, hbar, hfW, ae_restrict_mem (μ := (volume : Measure E)) hoP.measurableSet]
      with x hxz hxbar hxf hx
    rw [hxz, hxbar, hxf]
    exact hI x hx.1 hx.2
  have hWI' := (ae_restrict_iff' hoP.measurableSet).1 hWI
  have hfin : ∀ᵐ x ∂(volume : Measure E).restrict (Ω : Set E), weakChartComplexField fr fi x ≠ 0 →
      ‖weakChartWirtingerBarZ fr fi x‖ ≤
        k * ‖weakChartWirtingerZ fr fi x‖ + d * ‖weakChartComplexField fr fi x‖ := by
    filter_upwards [ae_restrict_of_ae hWI', hf, ae_restrict_mem (μ := (volume : Measure E)) Ω.isOpen.measurableSet]
      with x hread hxf hx
    intro hne
    exact hread ⟨hx, (chartComplexGradient_eq_zero_iff U x).not.mp (hxf ▸ hne)⟩
  exact ⟨k, d, hk, hk1, hd, exists_weakChartBeltrami_factors_of_nonzero fr fi hk hd hfin⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.surfacePChart_exists_weakBeltrami_of_complexGradient_W12
