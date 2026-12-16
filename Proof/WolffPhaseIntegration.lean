import Proof.WolffTransportPairing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Filter Set MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

/-- Change variables from the profile period to its decreasing angular phase. -/
theorem phase_period_integral {p : ℝ} (hp : 1 < p) (h : ℝ → ℝ) (hh : Continuous h) :
    (∫ s in (0 : ℝ)..period p, h (phase hp s)) =
      ∫ φ in (-(2 * Real.pi))..(0 : ℝ), h φ * (denom p φ / (p - 1)) := by
  have ht0 : time p 0 = 0 := by simp [time]
  have hph0 : phase hp 0 = 0 := by simpa [ht0] using phase_time hp 0
  have hphT : phase hp (period p) = -(2 * Real.pi) := by
    have hh := phase_periodic hp 0
    simpa [hph0] using hh
  have htT : time p (-(2 * Real.pi)) = period p := by
    rw [← hphT, time_phase]
  have hd : Continuous (fun φ => -(denom p φ) / (p - 1)) := by
    dsimp [denom]
    fun_prop
  have hg : Continuous (fun s => h (phase hp s)) := hh.comp (phase_smooth hp).continuous
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := -(2 * Real.pi))
    (f := time p) (f' := fun φ => -(denom p φ) / (p - 1)) (g := fun s => h (phase hp s))
    (fun φ _ => time_hasDerivAt hp φ) hd.continuousOn hg
  simp only [Function.comp_apply, phase_time hp, ht0, htT] at hsub
  rw [← hsub, intervalIntegral.integral_symm]
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro φ _
  ring

#print axioms phase_period_integral
end PLaplaceGenus.Wolff
