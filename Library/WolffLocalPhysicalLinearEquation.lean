import WolffLocalNormalizedLinearTest
import WolffLinearSheetCoefficientMatch

noncomputable section

open Function Set Matrix Filter MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal Distributions Matrix BigOperators Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "∂" => adaptedChartPartial

/-- On an open adapted window the same H⁴ correction supplies the
tested linear divergence and its normalized Cartesian transpose identity. -/
theorem wolff_local_physical_linear_equation
    {O : Opens E} {p h κ : ℝ} (hp : 1 < p) (hh : 0 < h) (hκ : 0 < κ)
    (γ : E → ℝ) (hγ : ContDiffOn ℝ ∞ γ O) (hγpos : ∀ x ∈ O, 0 < γ x)
    (Q : E → Mat₂) (a : E → E) (hQ : ∀ x ∈ O, 0 < (Q x).det)
    (ha : ∀ x ∈ O, a x ≠ 0)
    (A : E → Mat₂) (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) O)
    (hRead : ∀ x ∈ O, A x = (κ * (Q x).det)⁻¹ •
      (Q x * euclideanJacobian (fderiv ℝ (radialPFlux p) (a x)) * (Q x)ᵀ))
    {r : ChartH O 4} (jet : PhysicalClosedH4Jet O h r) :
    let D₁ := wolffAdaptedLinearFluxDivergenceDensity p h γ Q a r
    let n₁ := fun x => wolffAdaptedNormalization p h κ γ x * D₁ x
    let D : E → Fin 2 → Mat₂ := fun x k i j => ∂ k (fun y => A y i j) x
    let L : E → Covector := fun x i => ∂ i γ x / γ x
    let b := fun j x => correctionPhysicalDrift p h (A x) (D x) (L x) j
    let d := fun x => correctionPhysicalMass p h (A x) (D x) (L x)
    WolffTestedFluxDivergence O (wolffAdaptedLinearFlux p h γ Q a r) D₁ ∧
    (n₁ =ᵐ[(volume : Measure E).restrict O] fun x => wolffAdaptedNormalization p h κ γ x * D₁ x) ∧
    ∀ f : 𝓓(O, ℝ), (∫ x in (O : Set E),
      (h^2 * wolffSheetFlatTranspose (fun i j x => A x i j) b d f x) * Wkp.value 4 r x) =
      ∫ x in (O : Set E), f x * n₁ x := by
  intro D₁ n₁ D L b d
  obtain ⟨hB,hScaledA,hScaledB,hScaledMass⟩ :=
    wolffLinearSheet_scaled_coefficients hp hh hκ γ hγ hγpos Q a hQ ha A hA hRead
  have hLin : WolffTestedFluxDivergence O (wolffAdaptedLinearFlux p h γ Q a r) D₁ :=
    wolffAdaptedLinearFlux_testedDivergence jet p γ Q a hB
  refine ⟨hLin, EventuallyEq.rfl, fun f => ?_⟩
  apply wolff_actual_normalized_linear_test_on (fun i j x => A x i j) b d h
    (wolffAdaptedLinearFluxCoefficient p h γ Q a) hB (Wkp.value 4 r)
    (fun j => chartDirectionalRead 3 (chartAxis j) r) (wolffH4_hasWeakLineDerivOn_chartDirectionalRead r)
    (wolffAdaptedLinearFlux p h γ Q a r) D₁ n₁ (wolffAdaptedNormalization p h κ γ)
    (wolffAdaptedNormalization_contDiffOn hκ hγ hγpos) hLin EventuallyEq.rfl
    (wolffAdaptedLinearFlux_eq_sum jet p γ Q a) hScaledA ?_ hScaledMass
  intro j x hx
  rw [hScaledB j hx]
  ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.wolff_local_physical_linear_equation
