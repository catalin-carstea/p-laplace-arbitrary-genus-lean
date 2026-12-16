import SurfaceWeakPChartStoilow
import StoilowCriticalWinding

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

/-- Conjugation restores the ordinary coordinate gradient vector in the
normal-first, tangent-second complex ordering. -/
theorem conj_chartComplexGradient (U : E → ℝ) (x : E) :
    conj (chartComplexGradient U x) =
      Complex.mk (chartDifferential U x 0) (chartDifferential U x 1) := by
  apply Complex.ext <;> simp [chartComplexGradient]

include hc horient hp in
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- For an actual weak weighted p-solution with the stated chart
regularity, every critical point where the gradient germ is nonzero
has a punctured critical-point neighborhood and strictly negative
index of the ordinary ordered coordinate gradient. -/
theorem surfacePChart_exists_local_critical_index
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
    {x : E} (hx : x ∈ Ω) (hx0 : chartDifferential U x = 0)
    (hnonflat : ¬ ∀ᶠ y in 𝓝 x, chartDifferential U y = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ r > 0, closedBall x r ⊆ (Ω : Set E) ∧
      (∀ y ∈ closedBall x r, chartDifferential U y = 0 ↔ y = x) ∧
      ∀ s > 0, s ≤ r → ∃ f : C(unitInterval, ℂ),
        (∀ t, let y := chartComplexIso.symm (planarCirclePath (chartComplexIso x) s t)
          f t = Complex.mk (chartDifferential U y 0) (chartDifferential U y 1)) ∧
        ∃ hp : f 0 = f 1, ∃ h₀ : ∀ t, f t ≠ 0, complexLoopWinding f hp h₀ = -(m : ℤ) := by
  obtain ⟨R, hR, hclosed, S, e, hS, hInf, hHol⟩ :=
    surfacePChart_exists_local_Stoilow hc horient hp hpTop
      g σ hσ hσpos ρ hρ u hweak j O hO hOj K hK hKn hKO Ω hΩK U hU hU3 hv hA hx
  let B : Opens E := ⟨ball x R, isOpen_ball⟩
  let W := chartComplexOpens B
  let F := chartComplexGradient U ∘ chartComplexIso.symm
  let z := chartComplexIso x
  have hz : z ∈ W := by
    change chartComplexIso.symm (chartComplexIso x) ∈ ball x R
    rw [chartComplexIso.symm_apply_apply]
    exact mem_ball_self hR
  have hz0 : F z = 0 := by
    change chartComplexGradient U (chartComplexIso.symm (chartComplexIso x)) = 0
    rw [chartComplexIso.symm_apply_apply, chartComplexGradient_eq_zero_iff]
    exact hx0
  have hFnonflat : ¬ ∀ᶠ w in 𝓝 z, F w = 0 := by
    intro h
    apply hnonflat
    filter_upwards [chartComplexIso.continuous.continuousAt.tendsto.eventually h] with y hy
    change chartComplexGradient U (chartComplexIso.symm (chartComplexIso y)) = 0 at hy
    rwa [chartComplexIso.symm_apply_apply, chartComplexGradient_eq_zero_iff] at hy
  obtain ⟨m, hm, r, hr, hBall, hIsol, hWind⟩ :=
    exists_isolated_zero_negative_winding_of_Stoilow W.isOpen hS e hInf hHol hz hz0 hFnonflat
  have hIso (y : E) (hy : y ∈ closedBall x r) : chartComplexIso y ∈ closedBall z r := by
    simpa only [mem_closedBall, z, chartComplexIso.isometry.dist_eq] using hy
  refine ⟨m, hm, r, hr, ?_, ?_, ?_⟩
  · intro y hy
    have hm : chartComplexIso y ∈ W := hBall (hIso y hy)
    change chartComplexIso.symm (chartComplexIso y) ∈ ball x R at hm
    rw [chartComplexIso.symm_apply_apply] at hm
    exact hclosed (ball_subset_closedBall hm)
  · intro y hy
    have he := hIsol (chartComplexIso y) (hIso y hy)
    change chartComplexGradient U (chartComplexIso.symm (chartComplexIso y)) = 0 ↔ chartComplexIso y = chartComplexIso x at he
    rwa [chartComplexIso.symm_apply_apply, chartComplexGradient_eq_zero_iff, chartComplexIso.injective.eq_iff] at he
  · intro s hs hsr
    obtain ⟨f, hf, hloop, h₀, hw⟩ := hWind s hs hsr
    refine ⟨f, ?_, hloop, h₀, hw⟩
    intro t
    rw [hf t]
    exact conj_chartComplexGradient U _

end PLaplaceGenus

#print axioms PLaplaceGenus.conj_chartComplexGradient
#print axioms PLaplaceGenus.surfacePChart_exists_local_critical_index
