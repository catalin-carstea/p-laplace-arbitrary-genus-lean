import DensityConformal
import ComplexRealJacobian
import Mathlib.Analysis.Complex.Conformal

open Matrix Set
open scoped Matrix

namespace PLaplaceGenus

/-- Preserving the identity conductivity density gives the
Cauchy–Riemann relations for the chart transition. -/
theorem complexLinear_of_identityDensity_push {D : ℂ →L[ℝ] ℂ}
    (hdet : 0 < (complexRealJacobian D).det)
    (h : let P := complexRealJacobian D; P.det⁻¹ • (P * Pᵀ) = 1) :
    D Complex.I = Complex.I • D 1 := by
  let P := complexRealJacobian D
  have hp : P * Pᵀ = P.det • (1 : Mat₂) := by
    have he := congrArg (P.det • ·) h
    change P.det • (P.det⁻¹ • (P * Pᵀ)) = P.det • (1 : Mat₂) at he
    rwa [smul_smul, mul_inv_cancel₀ hdet.ne', one_smul] at he
  obtain ⟨hd, hs⟩ := conformalMatrix_cauchyRiemann hp
  apply Complex.ext
  · simpa [P, complexRealJacobian, smul_eq_mul, Complex.mul_re] using hs
  · simpa [P, complexRealJacobian, smul_eq_mul, Complex.mul_im] using hd.symm

/-- Isothermal coordinate transitions preserving orientation are
holomorphic once the real derivative and density transformation are given. -/
theorem differentiableOn_isothermal_transition {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℝ f U)
    (hdet : ∀ z ∈ U, 0 < (complexRealJacobian (fderiv ℝ f z)).det)
    (h : ∀ z ∈ U, let P := complexRealJacobian (fderiv ℝ f z); P.det⁻¹ • (P * Pᵀ) = 1) :
    DifferentiableOn ℂ f U := by
  intro z hz
  let D := fderiv ℝ f z
  let K := D.complexOfReal (complexLinear_of_identityDensity_push (hdet z hz) (h z hz))
  have hFD : HasFDerivAt f D z := (hf z hz).differentiableAt (hU.mem_nhds hz) |>.hasFDerivAt
  have hK : K.restrictScalars ℝ = D := rfl
  exact (hasFDerivAt_of_restrictScalars ℝ hFD hK).differentiableAt.differentiableWithinAt

end PLaplaceGenus

#print axioms PLaplaceGenus.differentiableOn_isothermal_transition
