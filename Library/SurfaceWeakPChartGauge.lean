import SurfaceWeakPChartLocalEnergyBeltrami
import ChartWeakBeltramiGauge

open Filter Function Set MeasureTheory TopologicalSpace Matrix TauCeti Metric Complex
open scoped Manifold ContDiff NNReal ENNReal Topology ComplexConjugate Matrix.Norms.Elementwise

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
/-- Near each interior chart point, the genuine complex gradient of
the weak p-solution admits a continuous nonvanishing gauge whose
product has the original critical set and solves the homogeneous
measurable weak Beltrami equation. -/
theorem surfacePChart_exists_local_homogeneous_weakBeltrami_gauge_with_memLp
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
      let W := chartComplexOpens B
      let F := chartComplexGradient U ∘ chartComplexIso.symm
      ∃ k : ℝ≥0, k < 1 ∧ ∃ S A μ : ℂ → ℂ, Continuous S ∧ Measurable μ ∧
        (∀ᵐ z ∂(volume : Measure ℂ).restrict (W : Set ℂ), ‖μ z‖ ≤ (k : ℝ)) ∧
        (∀ z, Complex.exp (-S z) * F z = 0 ↔ F z = 0) ∧
        HasWeakFDerivOn (volume : Measure ℂ) W (fun z => Complex.exp (-S z) * F z)
          (fun z => wirtingerPartsCLM (A z) (μ z * A z)) ∧
        ∀ L : Set ℂ, IsCompact L → L ⊆ W → MemLp A 2 ((volume : Measure ℂ).restrict L) := by
  obtain ⟨r, hr, hclosed, fr, fi, hFae, k, d, hk, hk1, hd, μ, α, hμ, hα, he⟩ :=
    surfacePChart_exists_local_weakBeltrami_of_contDiff_offCritical hc horient hp hpTop
      g σ hσ hσpos ρ hρ u hweak j O hO hOj K hK hKn hKO Ω hΩK U hU hU3 hv hA hx
  let B : Opens E := ⟨ball x r, isOpen_ball⟩
  let W := chartComplexOpens B
  let ζ := chartComplexIso.symm
  have hB : (B : Set E) ⊆ Ω := ball_subset_closedBall.trans hclosed
  have hF : ContinuousOn (chartComplexGradient U) B :=
    (continuousOn_chartComplexGradient_of_contDiffOn_one Ω.isOpen hU).mono hB
  let k₀ : ℝ≥0 := ⟨k, hk⟩
  let d₀ : ℝ≥0 := ⟨d, hd⟩
  have hk₀ : k₀ < 1 := hk1
  obtain ⟨S, A, hS, hzero, hD, hAL⟩ := exists_chartWeakBeltrami_gauge_with_memLp fr fi hF hFae
    hμ hα (show (B : Set E) ⊆ closedBall x r from ball_subset_closedBall) hk₀
    (d := d₀) he
  have hT : MeasurePreserving ζ ((volume : Measure ℂ).restrict (W : Set ℂ))
      ((volume : Measure E).restrict (B : Set E)) := measurePreserving_chartComplexIso_symm B
  have hμb : ∀ᵐ z ∂(volume : Measure ℂ).restrict (W : Set ℂ), ‖(μ ∘ ζ) z‖ ≤ (k₀ : ℝ) :=
    (hT.quasiMeasurePreserving.ae he).mono fun _ h => h.1
  exact ⟨r, hr, hclosed, k₀, hk₀, S, A, μ ∘ ζ, hS, hμ.comp ζ.continuous.measurable, hμb, hzero, hD, hAL⟩

include hc horient hp in
set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 240000 in
/-- Near each interior chart point, the genuine complex gradient of
the weak p-solution admits a continuous nonvanishing gauge whose
product has the original critical set and solves the homogeneous
measurable weak Beltrami equation. -/
theorem surfacePChart_exists_local_homogeneous_weakBeltrami_gauge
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
      let W := chartComplexOpens B
      let F := chartComplexGradient U ∘ chartComplexIso.symm
      ∃ k : ℝ≥0, k < 1 ∧ ∃ S A μ : ℂ → ℂ, Continuous S ∧ Measurable μ ∧
        (∀ᵐ z ∂(volume : Measure ℂ).restrict (W : Set ℂ), ‖μ z‖ ≤ (k : ℝ)) ∧
        (∀ z, Complex.exp (-S z) * F z = 0 ↔ F z = 0) ∧
        HasWeakFDerivOn (volume : Measure ℂ) W (fun z => Complex.exp (-S z) * F z)
          (fun z => wirtingerPartsCLM (A z) (μ z * A z)) := by
  obtain ⟨r, hr, hclosed, k, hk, S, A, μ, hS, hμ, hμb, hzero, hD, _⟩ :=
    surfacePChart_exists_local_homogeneous_weakBeltrami_gauge_with_memLp hc horient hp hpTop
      g σ hσ hσpos ρ hρ u hweak j O hO hOj K hK hKn hKO Ω hΩK U hU hU3 hv hA hx
  exact ⟨r, hr, hclosed, k, hk, S, A, μ, hS, hμ, hμb, hzero, hD⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.surfacePChart_exists_local_homogeneous_weakBeltrami_gauge

#print axioms PLaplaceGenus.surfacePChart_exists_local_homogeneous_weakBeltrami_gauge_with_memLp
