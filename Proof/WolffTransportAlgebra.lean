import Proof.WolffTrigIntegrals

open Real MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

/-- The weight cancels the two profile amplitudes and the coefficient amplitude. -/
lemma weighted_amplitude_cancellation {p : ℝ} (hp : 1 < p) (s : ℝ) :
    cellWeight hp s * amplitude hp s ^ (p - 2) * amplitude hp s ^ 2 = 1 := by
  have hpos := amplitude_pos hp s
  rw [← Real.rpow_natCast (amplitude hp s) 2]
  dsimp [cellWeight]
  rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
  have he : -p + (p - 2) + 2 = 0 := by ring
  rw [he, Real.rpow_zero]

/-- The scalar part of the first transport form after amplitude cancellation. -/
lemma transportC1_scalar_reduction {p : ℝ} (hp : 1 < p) (s : ℝ) :
    cellWeight hp s * (B11 hp s - B12 hp s ^ 2 / B22 hp s) * amplitude hp s ^ 2 =
      (p - 1) / denom p (phase hp s) := by
  have hd := Bdet hp s
  have hw := weighted_amplitude_cancellation hp s
  have hb : B22 hp s ≠ 0 := (B22_pos hp s).ne'
  have he : amplitude hp s ^ (2 * p - 4) = (amplitude hp s ^ (p - 2)) ^ 2 := by
    rw [← Real.rpow_natCast (amplitude hp s ^ (p - 2)) 2, ← Real.rpow_mul (amplitude_pos hp s).le]
    congr 1
    ring
  rw [he] at hd
  have hc : amplitude hp s ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos (amplitude_pos hp s) _).ne'
  have hn : denom p (phase hp s) ≠ 0 := (denom_pos hp _).ne'
  have hB : B22 hp s = amplitude hp s ^ (p - 2) * denom p (phase hp s) := rfl
  rw [hB] at hb hd ⊢
  field_simp
  linear_combination cellWeight hp s * amplitude hp s ^ 2 * hd + (p - 1) * amplitude hp s ^ (p - 2) * hw

/-- The skew term of the first transport form after amplitude cancellation. -/
lemma transportC1_skew_reduction {p : ℝ} (hp : 1 < p) (s : ℝ) :
    cellWeight hp s * B12 hp s *
      (profile hp s * acceleration hp s - velocity hp s ^ 2) =
      -((p - 1) * (p - 2) * Real.cos (phase hp s) * Real.sin (phase hp s)) /
        denom p (phase hp s) := by
  have hw := weighted_wronskian hp s
  have hB12 : B12 hp s = amplitude hp s ^ (p - 2) *
      ((p - 2) * Real.cos (phase hp s) * Real.sin (phase hp s)) := rfl
  have hB22 : B22 hp s = amplitude hp s ^ (p - 2) * denom p (phase hp s) := rfl
  have hc : amplitude hp s ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos (amplitude_pos hp s) _).ne'
  have hn : denom p (phase hp s) ≠ 0 := (denom_pos hp _).ne'
  rw [hB22] at hw
  rw [hB12]
  field_simp
  linear_combination (p - 2) * Real.cos (phase hp s) * Real.sin (phase hp s) * hw

/-- The profile Jacobian cancels the denominator in a first-transport integral. -/
theorem phase_denominator_cancel_integral {p : ℝ} (hp : 1 < p) (h : ℝ → ℝ) (hh : Continuous h) :
    (∫ s in (0 : ℝ)..period p, (p - 1) * h (phase hp s) / denom p (phase hp s)) =
      ∫ φ in (-(2 * Real.pi))..(0 : ℝ), h φ := by
  have hd : Continuous (denom p) := by change Continuous (fun φ => Real.cos φ ^ 2 + (p - 1) * Real.sin φ ^ 2); fun_prop
  have hg : Continuous (fun φ => (p - 1) * h φ / denom p φ) :=
    (continuous_const.mul hh).div hd (fun φ => (denom_pos hp φ).ne')
  have hs := phase_period_integral hp (fun φ => (p - 1) * h φ / denom p φ) hg
  calc
    _ = ∫ φ in (-(2 * Real.pi))..(0 : ℝ), ((p - 1) * h φ / denom p φ) * (denom p φ / (p - 1)) := hs
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro φ _
      have h1 : p - 1 ≠ 0 := by linarith
      have h2 : denom p φ ≠ 0 := (denom_pos hp φ).ne'
      field_simp

#print axioms phase_denominator_cancel_integral
#print axioms transportC1_skew_reduction
#print axioms transportC1_scalar_reduction
#print axioms weighted_amplitude_cancellation
end PLaplaceGenus.Wolff
