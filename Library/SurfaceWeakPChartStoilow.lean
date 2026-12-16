import SurfaceWeakPChartGauge
import WeakStoilow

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
set_option maxHeartbeats 9000000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- Actual local Stoilow representation of the conjugated chart gradient
for the weighted weak surface p-equation. The required regularity is
C¹ across the critical set and C³ away from it. -/
theorem surfacePChart_exists_local_Stoilow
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
      ∃ (S : ℂ → ℂ) (e : ℂ ≃ₜ ℂ), Continuous S ∧
        Tendsto (fun z => e z - z) (Bornology.cobounded ℂ) (𝓝 0) ∧
        DifferentiableOn ℂ ((fun z => Complex.exp (-S z) * F z) ∘ e.symm)
          (e.symm ⁻¹' (W : Set ℂ)) := by
  obtain ⟨r, hr, hclosed, k, hk, S, A, μ, hS, hμ, hμb, _, hD, hAL⟩ :=
    surfacePChart_exists_local_homogeneous_weakBeltrami_gauge_with_memLp hc horient hp hpTop
      g σ hσ hσpos ρ hρ u hweak j O hO hOj K hK hKn hKO Ω hΩK U hU hU3 hv hA hx
  let B : Opens E := ⟨ball x r, isOpen_ball⟩
  let W := chartComplexOpens B
  let F := chartComplexGradient U ∘ chartComplexIso.symm
  let G := fun z => Complex.exp (-S z) * F z
  have hMap : MapsTo chartComplexIso.symm W B := fun _ hz => hz
  have hF : ContinuousOn F W :=
    ((continuousOn_chartComplexGradient_of_contDiffOn_one Ω.isOpen hU).mono
      (ball_subset_closedBall.trans hclosed)).comp chartComplexIso.symm.continuous.continuousOn hMap
  have hG : ContinuousOn G W := (Complex.continuous_exp.comp hS.neg).continuousOn.mul hF
  let R : ℝ≥0 := (‖chartComplexIso x‖ + r).toNNReal
  have hWR : (W : Set ℂ) ⊆ closedBall (0 : ℂ) R := by
    intro z hz
    have hd : dist z (chartComplexIso x) < r := by
      have hd' : dist (chartComplexIso.symm z) x < r := mem_ball.1 (hMap hz)
      rw [← chartComplexIso.symm.isometry.dist_eq, chartComplexIso.symm_apply_apply]
      exact hd'
    rw [mem_closedBall, dist_zero_right, show (R : ℝ) = ‖chartComplexIso x‖ + r from
      Real.coe_toNNReal _ (by positivity)]
    have ht := dist_triangle z (chartComplexIso x) 0
    simp only [dist_zero_right] at ht
    linarith
  obtain ⟨e, hInf, hHol⟩ := exists_weak_Stoilow_of_bounded_measurable_coefficient hG hμ hWR hk hμb hD hAL
  exact ⟨r, hr, hclosed, S, e, hS, hInf, hHol⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.surfacePChart_exists_local_Stoilow
