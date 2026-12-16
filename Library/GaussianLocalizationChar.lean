import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

open MeasureTheory Complex
open scoped InnerProductSpace

namespace PLaplaceGenus

theorem gaussian_charfun (w : ℂ) :
    ∫ ζ : ℂ, (Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2)) • Complex.exp (2 * I * ((ζ * w).im : ℝ)) =
      Complex.exp (-((‖w‖ : ℝ) ^ 2 : ℝ)) := by
  have key := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℂ) (b := 1) (by simp) (2 * I)
    (I * (starRingEnd ℂ) w)
  have hfin : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  rw [hfin] at key
  have h1 : ∀ ζ : ℂ, (Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2)) • Complex.exp (2 * I * ((ζ * w).im : ℝ))
      = (Real.pi⁻¹ : ℂ) * Complex.exp (-1 * (‖ζ‖ : ℂ) ^ 2 +
        2 * I * (⟪I * (starRingEnd ℂ) w, ζ⟫_ℝ : ℝ)) := by
    intro ζ
    have hin : ⟪I * (starRingEnd ℂ) w, ζ⟫_ℝ = (ζ * w).im := by
      rw [Complex.inner]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    rw [hin, Complex.exp_add, Complex.real_smul]
    push_cast
    rw [show -1 * (‖ζ‖ : ℂ) ^ 2 = -((‖ζ‖ : ℂ) ^ 2) by ring]
    ring
  simp_rw [h1]
  rw [integral_const_mul, key]
  have hn : ‖I * (starRingEnd ℂ) w‖ = ‖w‖ := by simp
  rw [hn]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : ((Real.pi : ℂ) / 1) ^ ((2 : ℕ) / 2 : ℂ) = Real.pi := by simp
  rw [this]
  have e : (2 * I) ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * 1) = -((‖w‖ : ℂ) ^ 2) := by
    ring_nf; simp [Complex.I_sq]
  rw [e]
  push_cast
  field_simp

#print axioms gaussian_charfun

end PLaplaceGenus
