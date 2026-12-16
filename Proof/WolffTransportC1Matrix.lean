import Proof.WolffTransportAlgebra

open Real MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

/-- Exact C₁ transport matrix on the two fundamental modes. -/
theorem transportC1_fundamental_pair {p : ℝ} (hp : 1 < p) :
    cellPair hp (profile hp) (transportC1 hp (profile hp)) = Real.pi * p ∧
    cellPair hp (velocity hp) (transportC1 hp (velocity hp)) = Real.pi * p ∧
    cellPair hp (profile hp) (transportC1 hp (velocity hp)) = 0 ∧
    cellPair hp (velocity hp) (transportC1 hp (profile hp)) = 0 := by
  have hw : ContDiff ℝ (⊤ : ℕ∞) (profile hp) := (profile_smooth hp).of_le le_top
  have hv : ContDiff ℝ (⊤ : ℕ∞) (velocity hp) := (velocity_smooth hp).of_le le_top
  have hwd : deriv (profile hp) = velocity hp := funext fun s => (profile_hasDerivAt hp s).deriv
  have hvd : deriv (velocity hp) = acceleration hp := funext fun s => (velocity_hasDerivAt hp s).deriv
  rw [transportC1_pairing_integrated hp _ _ hw hw (profile_periodic hp) (profile_periodic hp),
      transportC1_pairing_integrated hp _ _ hv hv (velocity_periodic hp) (velocity_periodic hp),
      transportC1_pairing_integrated hp _ _ hw hv (profile_periodic hp) (velocity_periodic hp),
      transportC1_pairing_integrated hp _ _ hv hw (velocity_periodic hp) (profile_periodic hp)]
  have hww (s : ℝ) : cellWeight hp s * (p * (B11 hp s - B12 hp s ^ 2 / B22 hp s) * profile hp s * profile hp s + B12 hp s * (profile hp s * deriv (profile hp) s - deriv (profile hp) s * profile hp s)) =
      (p - 1) * (p * Real.cos (phase hp s) ^ 2) / denom p (phase hp s) := by
    have he : cellWeight hp s * (p * (B11 hp s - B12 hp s ^ 2 / B22 hp s) * profile hp s * profile hp s + B12 hp s * (profile hp s * deriv (profile hp) s - deriv (profile hp) s * profile hp s)) =
      p * Real.cos (phase hp s) ^ 2 * (cellWeight hp s * (B11 hp s - B12 hp s ^ 2 / B22 hp s) * amplitude hp s ^ 2) := by
        dsimp [profile]; ring
    rw [he, transportC1_scalar_reduction]
    ring
  have hvv (s : ℝ) : cellWeight hp s * (p * (B11 hp s - B12 hp s ^ 2 / B22 hp s) * velocity hp s * velocity hp s + B12 hp s * (velocity hp s * deriv (velocity hp) s - deriv (velocity hp) s * velocity hp s)) =
      (p - 1) * (p * Real.sin (phase hp s) ^ 2) / denom p (phase hp s) := by
    have he : cellWeight hp s * (p * (B11 hp s - B12 hp s ^ 2 / B22 hp s) * velocity hp s * velocity hp s + B12 hp s * (velocity hp s * deriv (velocity hp) s - deriv (velocity hp) s * velocity hp s)) =
      p * Real.sin (phase hp s) ^ 2 * (cellWeight hp s * (B11 hp s - B12 hp s ^ 2 / B22 hp s) * amplitude hp s ^ 2) := by
        dsimp [velocity]; ring
    rw [he, transportC1_scalar_reduction]
    ring
  have hwv (s : ℝ) : cellWeight hp s * (p * (B11 hp s - B12 hp s ^ 2 / B22 hp s) * profile hp s * velocity hp s + B12 hp s * (profile hp s * deriv (velocity hp) s - deriv (profile hp) s * velocity hp s)) =
      (p - 1) * (2 * (Real.sin (phase hp s) * Real.cos (phase hp s))) / denom p (phase hp s) := by
    rw [hwd, hvd]
    have he : cellWeight hp s * (p * (B11 hp s - B12 hp s ^ 2 / B22 hp s) * profile hp s * velocity hp s + B12 hp s * (profile hp s * acceleration hp s - velocity hp s * velocity hp s)) =
      p * Real.cos (phase hp s) * Real.sin (phase hp s) * (cellWeight hp s * (B11 hp s - B12 hp s ^ 2 / B22 hp s) * amplitude hp s ^ 2) +
      cellWeight hp s * B12 hp s * (profile hp s * acceleration hp s - velocity hp s ^ 2) := by
        dsimp [profile, velocity]; ring
    rw [he, transportC1_scalar_reduction, transportC1_skew_reduction]
    ring
  have hvw (s : ℝ) : cellWeight hp s * (p * (B11 hp s - B12 hp s ^ 2 / B22 hp s) * velocity hp s * profile hp s + B12 hp s * (velocity hp s * deriv (profile hp) s - deriv (velocity hp) s * profile hp s)) =
      (p - 1) * ((2 * (p - 1)) * (Real.sin (phase hp s) * Real.cos (phase hp s))) / denom p (phase hp s) := by
    rw [hwd, hvd]
    have he : cellWeight hp s * (p * (B11 hp s - B12 hp s ^ 2 / B22 hp s) * velocity hp s * profile hp s + B12 hp s * (velocity hp s * velocity hp s - acceleration hp s * profile hp s)) =
      p * Real.cos (phase hp s) * Real.sin (phase hp s) * (cellWeight hp s * (B11 hp s - B12 hp s ^ 2 / B22 hp s) * amplitude hp s ^ 2) -
      cellWeight hp s * B12 hp s * (profile hp s * acceleration hp s - velocity hp s ^ 2) := by
        dsimp [profile, velocity]; ring
    rw [he, transportC1_scalar_reduction, transportC1_skew_reduction]
    ring
  have hc1 : Continuous (fun φ : ℝ => p * Real.cos φ ^ 2) := continuous_const.mul (Real.continuous_cos.pow 2)
  have hc2 : Continuous (fun φ : ℝ => p * Real.sin φ ^ 2) := continuous_const.mul (Real.continuous_sin.pow 2)
  have hc3 : Continuous (fun φ : ℝ => 2 * (Real.sin φ * Real.cos φ)) := continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)
  have hc4 : Continuous (fun φ : ℝ => (2 * (p - 1)) * (Real.sin φ * Real.cos φ)) := continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)
  have hi1 := phase_denominator_cancel_integral hp _ hc1
  have hi2 := phase_denominator_cancel_integral hp _ hc2
  have hi3 := phase_denominator_cancel_integral hp _ hc3
  have hi4 := phase_denominator_cancel_integral hp _ hc4
  simp only [intervalIntegral.integral_const_mul, angular_cos_sq, angular_sin_sq, angular_sin_cos, mul_zero] at hi1 hi2 hi3 hi4
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ = ∫ s in (0 : ℝ)..period p, (p - 1) * (p * Real.cos (phase hp s) ^ 2) / denom p (phase hp s) := by
        apply intervalIntegral.integral_congr
        intro s _
        exact hww s
      _ = _ := by simpa only [mul_comm] using hi1
  · calc
      _ = ∫ s in (0 : ℝ)..period p, (p - 1) * (p * Real.sin (phase hp s) ^ 2) / denom p (phase hp s) := by
        apply intervalIntegral.integral_congr
        intro s _
        exact hvv s
      _ = _ := by simpa only [mul_comm] using hi2
  · calc
      _ = ∫ s in (0 : ℝ)..period p, (p - 1) * (2 * (Real.sin (phase hp s) * Real.cos (phase hp s))) / denom p (phase hp s) := by
        apply intervalIntegral.integral_congr
        intro s _
        exact hwv s
      _ = _ := hi3
  · calc
      _ = ∫ s in (0 : ℝ)..period p, (p - 1) * ((2 * (p - 1)) * (Real.sin (phase hp s) * Real.cos (phase hp s))) / denom p (phase hp s) := by
        apply intervalIntegral.integral_congr
        intro s _
        exact hvw s
      _ = _ := hi4

#print axioms transportC1_fundamental_pair
end PLaplaceGenus.Wolff
