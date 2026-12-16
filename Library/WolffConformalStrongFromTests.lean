import WolffConformalStrongTransfer
import WolffOffCriticalStrongEquation

noncomputable section

open Filter Function Matrix MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff Distributions Gradient Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane

/-- Pull the classical equation back to the original metric on a region whose
image lies in the smooth noncritical part of an actual tested chart. -/
theorem coordinateDivergence_conformal_adapted_of_tests
    {p : ℝ} (hp : 1 < p) {O U : Opens E}
    (φ : E → E) (hφ : ContDiffOn ℝ 2 φ O) (hMaps : MapsTo φ O U)
    (u v : E → ℝ) (hu : EqOn u (v ∘ φ) O)
    (hv : ContDiffOn ℝ 2 v U) (hNZ : ∀ y ∈ U, gradient v y ≠ 0)
    (P₀ Q G : E → Mat₂) (σ γ logFactor : E → ℝ)
    (hP : ∀ x ∈ O, (P₀ x).det ≠ 0) (hQ : ∀ y ∈ U, (Q y).det ≠ 0)
    (hPos : ∀ x ∈ O, (G x).PosDef)
    (hJ : ∀ x ∈ O, let P := euclideanJacobian (fderiv ℝ φ x)
      0 < P.det ∧ P = Q (φ x) * P₀ x)
    (hG : ∀ x ∈ O, G x = Real.exp (2 * logFactor x) • ((P₀ x)ᵀ * P₀ x))
    (hγ : ∀ x ∈ O, γ (φ x) = σ x * Real.exp ((2-p) * logFactor x))
    (hγpos : ∀ y ∈ U, 0 < γ y) :
    let A (y : E) := weightedPChartMatrix p (γ y) ((Q y)⁻¹ᵀ * (Q y)⁻¹)
    ContDiffOn ℝ 1 A U →
    (∀ f : 𝓓(U,ℝ), (∫ y in (U : Set E), fderiv ℝ (f : E → ℝ) y
      (WithLp.toLp 2 (pChartFlux p (A y) (WithLp.ofLp (gradient v y))))) = 0) →
    ∀ x ∈ O, coordinateDivergence
      (fun y => WithLp.toLp 2 (σ y • fluxVector p (G y) (WithLp.ofLp (gradient u y)))) x = 0 := by
  intro A hA hWeak
  let W (y : E) := WithLp.toLp 2 (γ y • fluxVector p ((Q y)⁻¹ᵀ * (Q y)⁻¹)
    (WithLp.ofLp (gradient v y)))
  let Z (y : E) := WithLp.toLp 2 (pChartFlux p (A y) (WithLp.ofLp (gradient v y)))
  have hAPos (y : E) (hy : y ∈ U) : (A y).PosDef :=
    weightedPChartMatrix_posDef p (hγpos y hy) (adaptedChartMetric_posDef (hQ y hy))
  have hWZ : EqOn W Z U := fun y hy =>
    congrArg (WithLp.toLp 2) (pChartFlux_weightedPChartMatrix hp (hγpos y hy)
      (adaptedChartMetric_posDef (hQ y hy)) (WithLp.ofLp (gradient v y))).symm
  have hGrad (y : E) : WithLp.ofLp (gradient v y) = chartDifferential v y := by
    funext i
    unfold chartDifferential
    rw [← EuclideanSpace.inner_basisFun_real, ← toDual_gradient]
    rfl
  have hG₀ (y : E) (hy : y ∈ U) : chartDifferential v y ≠ 0 := by
    rw [← hGrad]
    exact fun h => hNZ y hy (WithLp.ofLp_injective 2 h)
  have hZ : ContDiffOn ℝ 1 Z U := by
    simpa only [Z,hGrad] using contDiffOn_pChartFlux_chartDifferential U.isOpen hA hAPos hv hG₀ (p := p)
  have hZero (y : E) (hy : y ∈ U) : coordinateDivergence W y = 0 := by
    have hNear := hWZ.eventuallyEq_of_mem (U.isOpen.mem_nhds hy)
    have hDiv : coordinateDivergence W y = coordinateDivergence Z y := by
      simp only [coordinateDivergence_eq_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hCoord : (fun z => W z i) =ᶠ[𝓝 y] (fun z => Z z i) :=
        hNear.mono fun z hz => congrArg (fun w : E => w i) hz
      rw [hCoord.fderiv_eq]
    exact hDiv.trans (coordinateDivergence_eq_zero_of_weightedChartTests hA hAPos hv hNZ hWeak y hy)
  have hDiff (y : E) (hy : y ∈ U) : DifferentiableAt ℝ W y :=
    (((hZ y hy).contDiffAt (U.isOpen.mem_nhds hy)).differentiableAt one_ne_zero).congr_of_eventuallyEq
      (hWZ.eventuallyEq_of_mem (U.isOpen.mem_nhds hy))
  exact coordinateDivergence_conformal_adapted_zero hp φ hφ u v hu
    (fun x hx => ((hv _ (hMaps hx)).contDiffAt (U.isOpen.mem_nhds (hMaps hx))).differentiableAt (by decide))
    P₀ Q G σ γ logFactor hP (fun _ hx => hQ _ (hMaps hx)) hPos hJ hG hγ
    (fun _ hx => hDiff _ (hMaps hx)) (fun _ hx => hZero _ (hMaps hx))

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.coordinateDivergence_conformal_adapted_of_tests
