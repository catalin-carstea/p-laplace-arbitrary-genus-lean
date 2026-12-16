import WeakFluxDifferentiatedLaw
import WolffOffCriticalLinearizedData

noncomputable section

open Filter Function Set MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff Distributions

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Repeated classical constant-direction derivatives of a planar flux. -/
def chartFluxDirectionalDerivatives : List E → (E → E) → E → E
  | [], J => J
  | v :: vs, J => chartFluxDirectionalDerivatives vs (fun x => fderiv ℝ J x v)

/-- Arbitrarily many differentiated tests retain the exact zero divergence
law at every order supported by the regularity of the flux. -/
theorem chartFluxDirectionalDerivatives_tests_eq_zero
    {Ω : Opens E} (vs : List E) (J : E → E)
    (hJ : ContDiffOn ℝ (vs.length : ℕ∞ω) J Ω)
    (hWeak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x (J x) = 0) :
    ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (chartFluxDirectionalDerivatives vs J x) = 0 := by
  induction vs generalizing J with
  | nil => exact hWeak
  | cons v vs ih =>
    have hD : ContDiffOn ℝ (vs.length : ℕ∞ω) (fderiv ℝ J) Ω :=
      hJ.fderiv_of_isOpen Ω.isOpen (by simp)
    have hJ₁ : ContDiffOn ℝ 1 J Ω := hJ.of_le (by simp)
    have hWeakD (φ : 𝓓(Ω, ℝ)) : ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
        (fderiv ℝ J x v) = 0 :=
      integral_weakFlux_derivative_test_eq_zero (EuclideanSpace.basisFun (Fin 2) ℝ)
        (hJ₁.hasWeakFDerivOn_fderiv (μ := (volume : Measure E))) hWeak v φ
    exact ih (fun x => fderiv ℝ J x v) (hD.clm_apply contDiffOn_const) hWeakD

#print axioms chartFluxDirectionalDerivatives_tests_eq_zero
end PLaplaceGenus.Wolff
