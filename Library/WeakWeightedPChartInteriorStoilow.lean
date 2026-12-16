import WeakWeightedPChartInteriorC1
import WeakNaturalGradientStoilow
import RadialNaturalGradientCriticalWinding
import ChartBeltramiCriticalExtension

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Matrix Complex
open scoped ENNReal NNReal Topology ContDiff Distributions Gradient ComplexConjugate Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := WeakChartPlane
local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 8500000 in
/-- Local Stoilow representation of the natural gradient obtained
directly from the superquadratic weak equation. The actual classical
gradient is recovered by inverse radial scaling. -/
theorem exists_contDiffOn_one_and_stoilow_of_weak_weightedPChartFlux
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens E} {A : E → Mat₂} (hA : ContDiffOn ℝ 1 A Ω)
    (hpos : ∀ x ∈ Ω, (A x).PosDef) (u : W1p Vol Ω (ENNReal.ofReal p))
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x)))) = 0)
    {z : E} {r : ℝ} (hr : 0 < r) (hBall : closedBall z r ⊆ Ω) :
    let V : Opens E := ⟨ball z (r / 32), isOpen_ball⟩
    let O := chartComplexOpens V
    ∃ v : E → ℝ, ContDiffOn ℝ 1 v V ∧
      (W1p.value u : E → ℝ) =ᵐ[(Vol).restrict (V : Set E)] v ∧
      (W1p.gradient u : E → E) =ᵐ[(Vol).restrict (V : Set E)] ∇ v ∧
      let G := chartComplexGradient v ∘ chartComplexIso.symm
      ∃ (S : ℂ → ℂ) (e : ℂ ≃ₜ ℂ), Continuous S ∧
        Tendsto (fun w => e w - w) (Bornology.cobounded ℂ) (𝓝 0) ∧
        DifferentiableOn ℂ
          ((fun w => Complex.exp (-S w) * radialGradientPower ((p - 2) / 2) (G w)) ∘ e.symm)
          (e.symm ⁻¹' (O : Set ℂ)) := by
  intro V O
  obtain ⟨v, hv, hval, hgrad, D, k, d, hk, hk₁, hd, hD, hN, hD₂, hI⟩ :=
    exists_contDiffOn_one_and_weakNaturalGradient_jet_of_weak_weightedPChartFlux hp hA hpos u hweak hr hBall
  let s := (p - 2) / 2
  let N := radialGradientPower s ∘ ∇ v
  let R : ℝ≥0 := (‖z‖ + r).toNNReal
  have hR : (V : Set E) ⊆ closedBall (0 : E) R := by
    intro x hx
    have h' : dist x z < r / 32 := mem_ball.1 hx
    have hDist := dist_triangle x z 0
    simp only [dist_zero_right] at hDist
    rw [mem_closedBall, dist_zero_right, Real.coe_toNNReal _ (by positivity)]
    linarith
  have hNcont : ContinuousOn N V := by
    have hg : ContinuousOn (∇ v) V := (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hv.continuousOn_fderiv_of_isOpen V.isOpen le_rfl)
    exact (continuous_radialGradientPower (by dsimp only [s]; linarith : -1 < s)).comp_continuousOn hg
  obtain ⟨S, e, hS, he, hHol⟩ :=
    weakNaturalGradient_exists_stoilow_of_continuousOn hD hN hD₂ hNcont hk hk₁ hd hI hR
  refine ⟨v, hv, hval, hgrad, S, e, hS, he, ?_⟩
  simpa only [Function.comp_apply, conjugateChartIso_radialGradientPower,
    chartComplexGradient_eq_conjugateChartIso_gradient] using hHol

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_contDiffOn_one_and_stoilow_of_weak_weightedPChartFlux
