import WeakWeightedPChartInteriorStoilow
import SurfaceWeakPChartCriticalIndex

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Matrix Complex
open scoped ENNReal NNReal Topology ContDiff Distributions Gradient ComplexConjugate Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := WeakChartPlane
local notation "Vol" => (volume : Measure E)

/-- On a chart patch with the conjugated natural-gradient
factorization, the ordinary ordered gradient has strictly negative
local winding at each zero with nonzero germ. -/
theorem exists_local_critical_index_of_radial_stoilow
    {V : Opens E} {v : E → ℝ} (hv : ContDiffOn ℝ 1 v V) {S : ℂ → ℂ} (hS : Continuous S)
    (e : ℂ ≃ₜ ℂ) (he : Tendsto (fun w => e w - w) (Bornology.cobounded ℂ) (𝓝 0))
    (s : ℝ) (hHol : DifferentiableOn ℂ
      ((fun w => Complex.exp (-S w) * radialGradientPower s
        (chartComplexGradient v (chartComplexIso.symm w))) ∘ e.symm)
      (e.symm ⁻¹' (chartComplexOpens V : Set ℂ)))
    {x : E} (hx : x ∈ V) (hx₀ : chartDifferential v x = 0)
    (hxNonzero : ¬ ∀ᶠ y in 𝓝 x, chartDifferential v y = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ r > 0, closedBall x r ⊆ (V : Set E) ∧
      (∀ y ∈ closedBall x r, chartDifferential v y = 0 ↔ y = x) ∧
      ∀ ρ > 0, ρ ≤ r → ∃ f : C(unitInterval, ℂ),
        (∀ t, let y := chartComplexIso.symm (planarCirclePath (chartComplexIso x) ρ t)
          f t = Complex.mk (chartDifferential v y 0) (chartDifferential v y 1)) ∧
        ∃ hp : f 0 = f 1, ∃ h₀ : ∀ t, f t ≠ 0, complexLoopWinding f hp h₀ = -(m : ℤ) := by
  let O := chartComplexOpens V
  let G := chartComplexGradient v ∘ chartComplexIso.symm
  let z := chartComplexIso x
  have hG : ContinuousOn G O :=
    (continuousOn_chartComplexGradient_of_contDiffOn_one V.isOpen hv).comp
      chartComplexIso.symm.continuous.continuousOn (fun _ hz => hz)
  have hz : z ∈ O := by
    change chartComplexIso.symm (chartComplexIso x) ∈ V
    rwa [chartComplexIso.symm_apply_apply]
  have hz₀ : G z = 0 := by
    change chartComplexGradient v (chartComplexIso.symm (chartComplexIso x)) = 0
    rwa [chartComplexIso.symm_apply_apply, chartComplexGradient_eq_zero_iff]
  have hNz : ¬ ∀ᶠ w in 𝓝 z, G w = 0 := by
    intro h
    apply hxNonzero
    filter_upwards [chartComplexIso.continuous.continuousAt.tendsto.eventually h] with y hy
    change chartComplexGradient v (chartComplexIso.symm (chartComplexIso y)) = 0 at hy
    rwa [chartComplexIso.symm_apply_apply, chartComplexGradient_eq_zero_iff] at hy
  obtain ⟨m, hm, r, hr, hBall, hIso, hWind⟩ :=
    exists_isolated_zero_negative_winding_of_radialNaturalGradient_Stoilow O.isOpen hG hS s e he hHol hz hz₀ hNz
  have hBall' (y : E) (hy : y ∈ closedBall x r) : chartComplexIso y ∈ closedBall z r := by
    simpa only [mem_closedBall, z, chartComplexIso.isometry.dist_eq] using hy
  refine ⟨m, hm, r, hr, ?_, ?_, ?_⟩
  · intro y hy
    have h := hBall (hBall' y hy)
    change chartComplexIso.symm (chartComplexIso y) ∈ V at h
    rwa [chartComplexIso.symm_apply_apply] at h
  · intro y hy
    have h := hIso (chartComplexIso y) (hBall' y hy)
    change chartComplexGradient v (chartComplexIso.symm (chartComplexIso y)) = 0 ↔
      chartComplexIso y = chartComplexIso x at h
    rwa [chartComplexIso.symm_apply_apply, chartComplexGradient_eq_zero_iff, chartComplexIso.injective.eq_iff] at h
  · intro ρ hρ hρr
    obtain ⟨f, hf, hcl, h₀, hwin⟩ := hWind ρ hρ hρr
    exact ⟨f, fun t => (hf t).trans (conj_chartComplexGradient v _), hcl, h₀, hwin⟩

/-- The actual superquadratic weak solution has a classical chart
representative with negative local gradient index at each
critical point with nonzero germ. -/
theorem exists_contDiffOn_one_and_criticalIndex_of_weak_weightedPChartFlux
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens E} {A : E → Mat₂} (hA : ContDiffOn ℝ 1 A Ω)
    (hpos : ∀ x ∈ Ω, (A x).PosDef) (u : W1p Vol Ω (ENNReal.ofReal p))
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x)))) = 0)
    {z : E} {r : ℝ} (hr : 0 < r) (hBall : closedBall z r ⊆ Ω) :
    let V : Opens E := ⟨ball z (r / 32), isOpen_ball⟩
    ∃ v : E → ℝ, ContDiffOn ℝ 1 v V ∧
      (W1p.value u : E → ℝ) =ᵐ[(Vol).restrict (V : Set E)] v ∧
      (W1p.gradient u : E → E) =ᵐ[(Vol).restrict (V : Set E)] ∇ v ∧
      ∀ x ∈ V, chartDifferential v x = 0 →
        (¬ ∀ᶠ y in 𝓝 x, chartDifferential v y = 0) →
        ∃ m : ℕ, 0 < m ∧ ∃ t > 0, closedBall x t ⊆ (V : Set E) ∧
          (∀ y ∈ closedBall x t, chartDifferential v y = 0 ↔ y = x) ∧
          ∀ ρ > 0, ρ ≤ t → ∃ f : C(unitInterval, ℂ),
            (∀ a, let y := chartComplexIso.symm (planarCirclePath (chartComplexIso x) ρ a)
              f a = Complex.mk (chartDifferential v y 0) (chartDifferential v y 1)) ∧
            ∃ hp : f 0 = f 1, ∃ h₀ : ∀ a, f a ≠ 0, complexLoopWinding f hp h₀ = -(m : ℤ) := by
  intro V
  obtain ⟨v, hv, hval, hgrad, S, e, hS, he, hHol⟩ :=
    exists_contDiffOn_one_and_stoilow_of_weak_weightedPChartFlux hp hA hpos u hweak hr hBall
  exact ⟨v, hv, hval, hgrad, fun x hx h₀ hn =>
    exists_local_critical_index_of_radial_stoilow hv hS e he ((p - 2) / 2) hHol hx h₀ hn⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_local_critical_index_of_radial_stoilow
#print axioms PLaplaceGenus.exists_contDiffOn_one_and_criticalIndex_of_weak_weightedPChartFlux
