import WeakNaturalGradientContinuity
import WeakBeltramiSimilarity
import WeakStoilow

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Complex
open scoped ENNReal NNReal Topology ContDiff

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev M := E →L[ℝ] E

local notation "Vol" => (volume : Measure E)
local notation "CVol" => (volume : Measure ℂ)

set_option maxHeartbeats 6000000 in
/-- Stoilow factorization of the conjugated continuous natural
gradient obtained from a weak first jet. Only the weak differential
inequality and continuity of its representative are needed. -/
theorem weakNaturalGradient_exists_stoilow_of_continuousOn
    {Ω : Opens E} {N : E → E} {D : E → M}
    (h : HasWeakFDerivOn Vol Ω N D) (hN : MemLp N 2 ((Vol).restrict (Ω : Set E)))
    (hD : MemLp D 2 ((Vol).restrict (Ω : Set E))) (hNc : ContinuousOn N Ω)
    {k d : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1) (hd : 0 ≤ d)
    (hI : ∀ᵐ x ∂(Vol).restrict (Ω : Set E), ‖chartDerivativeBarZ (D x)‖ ≤
      k * ‖chartDerivativeZ (D x)‖ + d * ‖conjugateChartIso (N x)‖)
    {R : ℝ≥0} (hBall : (Ω : Set E) ⊆ closedBall (0 : E) R) :
    let O := chartComplexOpens Ω
    let F := conjugateChartIso ∘ N ∘ chartComplexIso.symm
    ∃ (S : ℂ → ℂ) (e : ℂ ≃ₜ ℂ), Continuous S ∧
      Tendsto (fun z => e z - z) (Bornology.cobounded ℂ) (𝓝 0) ∧
      DifferentiableOn ℂ ((fun z => Complex.exp (-S z) * F z) ∘ e.symm)
        (e.symm ⁻¹' (O : Set ℂ)) := by
  intro O F
  have hOc : (O : Set ℂ) ⊆ closedBall (0 : ℂ) R := by
    intro z hz
    have hz₀ := hBall (show chartComplexIso.symm z ∈ Ω from hz)
    rw [mem_closedBall, dist_zero_right, chartComplexIso.symm.norm_map] at hz₀
    exact mem_closedBall.2 (by rwa [dist_zero_right])
  obtain ⟨_, _, hDF, m, γ, hm, hγ, hEq⟩ := weakNaturalGradient_exists_complex_beltrami h hN hD hk hd hI
  obtain ⟨_, ha, hb, _⟩ := memLp_two_chartComplex_gradient_jet hN hD
  have hF : ContinuousOn F O := conjugateChartIso.continuous.comp_continuousOn
    (hNc.comp chartComplexIso.symm.continuous.continuousOn (fun z hz => hz))
  have hk' : (⟨k, hk⟩ : ℝ≥0) < 1 := hk₁
  obtain ⟨S, a, hS, hGrad, ha'⟩ := exists_continuous_weakBeltrami_gauge_with_memLp
    hOc hF hm hγ (d := ⟨d, hd⟩) hk' (hEq.mono fun z hz => ⟨hz.1, hz.2.1⟩)
    hDF ha hb (hEq.mono fun z hz => hz.2.2)
  let G := fun z => Complex.exp (-S z) * F z
  have hG : ContinuousOn G O := (Complex.continuous_exp.comp hS.neg).continuousOn.mul hF
  obtain ⟨e, heInf, he⟩ := exists_weak_Stoilow_of_bounded_measurable_coefficient hG hm hOc hk'
    (hEq.mono fun z hz => hz.1) hGrad ha'
  exact ⟨S, e, hS, heInf, he⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.weakNaturalGradient_exists_stoilow_of_continuousOn
