import TauCeti.Analysis.Complex.Pompeiu.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Group.Integral

open MeasureTheory Set Metric

namespace PLaplaceGenus

theorem radial_integral_complex (φ : ℝ → ℝ) (a : ℂ) :
    ∫ w : ℂ, φ ‖w - a‖ = 2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * φ r := by
  rw [integral_sub_right_eq_self (fun w : ℂ => φ ‖w‖) a,
    integral_fun_norm_addHaar (volume : Measure ℂ)]
  have h1 : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have h2 : (volume : Measure ℂ).real (ball (0 : ℂ) 1) = Real.pi := by
    rw [Measure.real, Complex.volume_ball]; simp
  rw [h1, h2]
  simp [smul_eq_mul, mul_assoc]

theorem radial_integrable_complex (φ : ℝ → ℝ) (a : ℂ)
    (h : IntegrableOn (fun r : ℝ => r * φ r) (Ioi 0)) :
    Integrable (fun w : ℂ => φ ‖w - a‖) := by
  have h1 : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have := (integrable_fun_norm_addHaar (volume : Measure ℂ) (f := φ)).2 (by
    simpa [h1] using h)
  exact (this.comp_sub_right a)

end PLaplaceGenus
