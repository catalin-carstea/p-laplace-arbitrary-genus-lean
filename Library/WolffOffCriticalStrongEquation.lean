import WolffOffCriticalBootstrap
import WeightedChartPFluxRegularity
import ChartWeakDivergenceStrong

noncomputable section

open Filter Function Set MeasureTheory TopologicalSpace TauCeti Matrix
open scoped ContDiff Topology Distributions Gradient ENNReal Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- On the improved open chart the same tested weighted flux has
classical zero divergence, without changing the representative. -/
theorem coordinateDivergence_eq_zero_of_weightedChartTests
    {p : ℝ} {Ω : Opens E} {A : E → Mat₂} (hA : ContDiffOn ℝ 1 A Ω)
    (hPos : ∀ x ∈ Ω, (A x).PosDef) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f Ω)
    (hGrad : ∀ x ∈ Ω, ∇ f x ≠ 0)
    (hWeak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (∇ f x)))) = 0) :
    ∀ x ∈ Ω, coordinateDivergence
      (fun x => WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (∇ f x)))) x = 0 := by
  have hEq : (fun x => WithLp.ofLp (∇ f x)) = chartDifferential f := by
    funext x
    funext i
    unfold chartDifferential
    rw [← EuclideanSpace.inner_basisFun_real, ← toDual_gradient]
    rfl
  have hN : ∀ x ∈ Ω, chartDifferential f x ≠ 0 := by
    intro x hx h
    apply hGrad x hx
    apply WithLp.ofLp_injective
    exact (congrFun hEq x).trans h
  have hFEq : (fun x => WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (∇ f x)))) =
      fun x => WithLp.toLp 2 (pChartFlux p (A x) (chartDifferential f x)) := by
    funext x
    rw [show WithLp.ofLp (∇ f x) = chartDifferential f x from congrFun hEq x]
  rw [hFEq]

  have hFlux := contDiffOn_pChartFlux_chartDifferential Ω.isOpen hA hPos hf hN (p := p)
  refine coordinateDivergence_eq_zero_of_smooth_tests Ω.isOpen (hFlux.differentiableOn one_ne_zero)
    (continuousOn_coordinateDivergence_of_contDiffOn Ω.isOpen hFlux) ?_
  intro φ hφ hc hSupp
  refine (integral_congr_ae (Eventually.of_forall (fun x => ?_))).trans (hWeak ⟨φ, hφ, hc, hSupp⟩)
  exact congrArg (fderiv ℝ φ x) (congrFun hFEq x).symm

#print axioms coordinateDivergence_eq_zero_of_weightedChartTests
end PLaplaceGenus.Wolff
