import Proof.WolffPhaseIntegration
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Real MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

theorem angular_sin_sq : (∫ φ in (-(2 * Real.pi))..(0 : ℝ), Real.sin φ ^ 2) = Real.pi := by
  rw [integral_sin_sq]
  simp

theorem angular_cos_sq : (∫ φ in (-(2 * Real.pi))..(0 : ℝ), Real.cos φ ^ 2) = Real.pi := by
  rw [integral_cos_sq]
  simp

theorem angular_sin_cos : (∫ φ in (-(2 * Real.pi))..(0 : ℝ), Real.sin φ * Real.cos φ) = 0 := by
  rw [integral_sin_mul_cos₁]
  simp

theorem angular_sin_four : (∫ φ in (-(2 * Real.pi))..(0 : ℝ), Real.sin φ ^ 4) = 3 * Real.pi / 4 := by
  have h := (integral_sin_pow (a := -(2 * Real.pi)) (b := (0 : ℝ)) (n := 2))
  norm_num at h
  linarith

theorem angular_cos_four : (∫ φ in (-(2 * Real.pi))..(0 : ℝ), Real.cos φ ^ 4) = 3 * Real.pi / 4 := by
  have h := (integral_cos_pow (a := -(2 * Real.pi)) (b := (0 : ℝ)) (n := 2))
  norm_num at h
  linarith

theorem angular_mixed_square :
    (∫ φ in (-(2 * Real.pi))..(0 : ℝ), Real.sin φ ^ 2 * Real.cos φ ^ 2) = Real.pi / 4 := by
  have he : (fun φ : ℝ => Real.sin φ ^ 2 * Real.cos φ ^ 2) =
      fun φ => Real.sin φ ^ 2 - Real.sin φ ^ 4 := by
    funext φ
    have h := Real.sin_sq_add_cos_sq φ
    nlinarith [sq_nonneg (Real.sin φ ^ 2 + Real.cos φ ^ 2 - 1)]
  have h₂ : IntervalIntegrable (fun φ : ℝ => Real.sin φ ^ 2) volume (-(2 * Real.pi)) 0 := (Real.continuous_sin.pow 2).intervalIntegrable _ _
  have h₄ : IntervalIntegrable (fun φ : ℝ => Real.sin φ ^ 4) volume (-(2 * Real.pi)) 0 := (Real.continuous_sin.pow 4).intervalIntegrable _ _
  rw [he, intervalIntegral.integral_sub h₂ h₄, angular_sin_sq, angular_sin_four]
  ring

theorem angular_sin_cos_cube :
    (∫ φ in (-(2 * Real.pi))..(0 : ℝ), Real.sin φ * Real.cos φ ^ 3) = 0 := by
  have h := integral_sin_pow_mul_cos_pow_odd (a := -(2 * Real.pi)) (b := (0 : ℝ)) 1 1
  norm_num at h
  exact h

theorem angular_sin_cube_cos :
    (∫ φ in (-(2 * Real.pi))..(0 : ℝ), Real.sin φ ^ 3 * Real.cos φ) = 0 := by
  have h := integral_sin_pow_odd_mul_cos_pow (a := -(2 * Real.pi)) (b := (0 : ℝ)) 1 1
  norm_num at h
  exact h

#print axioms angular_sin_cos_cube
#print axioms angular_sin_cube_cos
#print axioms angular_mixed_square
#print axioms angular_sin_sq
#print axioms angular_cos_sq
#print axioms angular_sin_cos
#print axioms angular_sin_four
#print axioms angular_cos_four
end PLaplaceGenus.Wolff
