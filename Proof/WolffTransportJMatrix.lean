import Proof.WolffTransportC1Matrix

open Real MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

noncomputable def profileCurrent1 {p : ℝ} (hp : 1 < p) (s : ℝ) : ℝ := amplitude hp s ^ (p - 2) * profile hp s
noncomputable def profileCurrent2 {p : ℝ} (hp : 1 < p) (s : ℝ) : ℝ := amplitude hp s ^ (p - 2) * velocity hp s

lemma angular_weighted_cos_sq (p : ℝ) :
    (∫ φ in (-(2 * Real.pi))..(0 : ℝ), Real.cos φ ^ 2 * denom p φ) = Real.pi * (p + 2) / 4 := by
  have he : (fun φ : ℝ => Real.cos φ ^ 2 * denom p φ) = fun φ => Real.cos φ ^ 4 + (p - 1) * (Real.sin φ ^ 2 * Real.cos φ ^ 2) := by
    funext φ
    dsimp [denom]
    ring
  have h₁ : IntervalIntegrable (fun φ : ℝ => Real.cos φ ^ 4) volume (-(2 * Real.pi)) 0 := (Real.continuous_cos.pow 4).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun φ : ℝ => (p - 1) * (Real.sin φ ^ 2 * Real.cos φ ^ 2)) volume (-(2 * Real.pi)) 0 :=
    (continuous_const.mul ((Real.continuous_sin.pow 2).mul (Real.continuous_cos.pow 2))).intervalIntegrable _ _
  rw [he, intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul, angular_cos_four, angular_mixed_square]
  ring

lemma angular_weighted_sin_sq (p : ℝ) :
    (∫ φ in (-(2 * Real.pi))..(0 : ℝ), Real.sin φ ^ 2 * denom p φ) = Real.pi * (3 * p - 2) / 4 := by
  have he : (fun φ : ℝ => Real.sin φ ^ 2 * denom p φ) = fun φ => Real.sin φ ^ 2 * Real.cos φ ^ 2 + (p - 1) * Real.sin φ ^ 4 := by
    funext φ
    dsimp [denom]
    ring
  have h₁ : IntervalIntegrable (fun φ : ℝ => Real.sin φ ^ 2 * Real.cos φ ^ 2) volume (-(2 * Real.pi)) 0 := ((Real.continuous_sin.pow 2).mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun φ : ℝ => (p - 1) * Real.sin φ ^ 4) volume (-(2 * Real.pi)) 0 :=
    (continuous_const.mul (Real.continuous_sin.pow 4)).intervalIntegrable _ _
  rw [he, intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul, angular_mixed_square, angular_sin_four]
  ring

lemma angular_weighted_sin_cos (p : ℝ) :
    (∫ φ in (-(2 * Real.pi))..(0 : ℝ), (Real.sin φ * Real.cos φ) * denom p φ) = 0 := by
  have he : (fun φ : ℝ => (Real.sin φ * Real.cos φ) * denom p φ) = fun φ => Real.sin φ * Real.cos φ ^ 3 + (p - 1) * (Real.sin φ ^ 3 * Real.cos φ) := by
    funext φ
    dsimp [denom]
    ring
  have h₁ : IntervalIntegrable (fun φ : ℝ => Real.sin φ * Real.cos φ ^ 3) volume (-(2 * Real.pi)) 0 := (Real.continuous_sin.mul (Real.continuous_cos.pow 3)).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun φ : ℝ => (p - 1) * (Real.sin φ ^ 3 * Real.cos φ)) volume (-(2 * Real.pi)) 0 :=
    (continuous_const.mul ((Real.continuous_sin.pow 3).mul Real.continuous_cos)).intervalIntegrable _ _
  rw [he, intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul, angular_sin_cos_cube, angular_sin_cube_cos]
  ring

/-- Exact weighted current pairings in the two null modes. -/
theorem profileCurrent_fundamental_pair {p : ℝ} (hp : 1 < p) :
    cellPair hp (profile hp) (profileCurrent1 hp) = Real.pi * (p + 2) / (4 * (p - 1)) ∧
    cellPair hp (velocity hp) (profileCurrent2 hp) = Real.pi * (3 * p - 2) / (4 * (p - 1)) ∧
    cellPair hp (profile hp) (profileCurrent2 hp) = 0 ∧
    cellPair hp (velocity hp) (profileCurrent1 hp) = 0 := by
  have hc (s : ℝ) : cellWeight hp s * profile hp s * profileCurrent1 hp s = Real.cos (phase hp s) ^ 2 := by
    have h := weighted_amplitude_cancellation hp s
    dsimp [profileCurrent1, profile]
    linear_combination Real.cos (phase hp s) ^ 2 * h
  have hs (s : ℝ) : cellWeight hp s * velocity hp s * profileCurrent2 hp s = Real.sin (phase hp s) ^ 2 := by
    have h := weighted_amplitude_cancellation hp s
    dsimp [profileCurrent2, velocity]
    linear_combination Real.sin (phase hp s) ^ 2 * h
  have hm (s : ℝ) : cellWeight hp s * profile hp s * profileCurrent2 hp s = Real.sin (phase hp s) * Real.cos (phase hp s) := by
    have h := weighted_amplitude_cancellation hp s
    dsimp [profileCurrent2, profile, velocity]
    linear_combination Real.sin (phase hp s) * Real.cos (phase hp s) * h
  have hm' (s : ℝ) : cellWeight hp s * velocity hp s * profileCurrent1 hp s = Real.sin (phase hp s) * Real.cos (phase hp s) := by
    have h := weighted_amplitude_cancellation hp s
    dsimp [profileCurrent1, profile, velocity]
    linear_combination Real.sin (phase hp s) * Real.cos (phase hp s) * h
  have hi₁ := phase_period_integral hp (fun φ => Real.cos φ ^ 2) (Real.continuous_cos.pow 2)
  have hi₂ := phase_period_integral hp (fun φ => Real.sin φ ^ 2) (Real.continuous_sin.pow 2)
  have hi₃ := phase_period_integral hp (fun φ => Real.sin φ * Real.cos φ) (Real.continuous_sin.mul Real.continuous_cos)
  have h₁ : (∫ s in (0 : ℝ)..period p, Real.cos (phase hp s) ^ 2) = Real.pi * (p + 2) / (4 * (p - 1)) := by
    rw [hi₁]
    have he : (fun φ : ℝ => Real.cos φ ^ 2 * (denom p φ / (p - 1))) = fun φ => (Real.cos φ ^ 2 * denom p φ) / (p - 1) := by funext φ; ring
    rw [he, intervalIntegral.integral_div, angular_weighted_cos_sq]
    have hn : p - 1 ≠ 0 := by linarith
    field_simp
  have h₂ : (∫ s in (0 : ℝ)..period p, Real.sin (phase hp s) ^ 2) = Real.pi * (3 * p - 2) / (4 * (p - 1)) := by
    rw [hi₂]
    have he : (fun φ : ℝ => Real.sin φ ^ 2 * (denom p φ / (p - 1))) = fun φ => (Real.sin φ ^ 2 * denom p φ) / (p - 1) := by funext φ; ring
    rw [he, intervalIntegral.integral_div, angular_weighted_sin_sq]
    have hn : p - 1 ≠ 0 := by linarith
    field_simp
  have h₃ : (∫ s in (0 : ℝ)..period p, Real.sin (phase hp s) * Real.cos (phase hp s)) = 0 := by
    rw [hi₃]
    have he : (fun φ : ℝ => (Real.sin φ * Real.cos φ) * (denom p φ / (p - 1))) = fun φ => ((Real.sin φ * Real.cos φ) * denom p φ) / (p - 1) := by funext φ; ring
    rw [he, intervalIntegral.integral_div, angular_weighted_sin_cos, zero_div]
  unfold cellPair
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ = ∫ s in (0 : ℝ)..period p, Real.cos (phase hp s) ^ 2 := by apply intervalIntegral.integral_congr; intro s _; exact hc s
      _ = _ := h₁
  · calc
      _ = ∫ s in (0 : ℝ)..period p, Real.sin (phase hp s) ^ 2 := by apply intervalIntegral.integral_congr; intro s _; exact hs s
      _ = _ := h₂
  · calc
      _ = ∫ s in (0 : ℝ)..period p, Real.sin (phase hp s) * Real.cos (phase hp s) := by apply intervalIntegral.integral_congr; intro s _; exact hm s
      _ = _ := h₃
  · calc
      _ = ∫ s in (0 : ℝ)..period p, Real.sin (phase hp s) * Real.cos (phase hp s) := by apply intervalIntegral.integral_congr; intro s _; exact hm' s
      _ = _ := h₃

#print axioms profileCurrent_fundamental_pair
#print axioms angular_weighted_cos_sq
#print axioms angular_weighted_sin_sq
#print axioms angular_weighted_sin_cos
end PLaplaceGenus.Wolff
