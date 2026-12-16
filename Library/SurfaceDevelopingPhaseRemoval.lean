import SurfaceDevelopingPhaseConjugation
import SurfaceDevelopingCarlemanSlab

noncomputable section

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped ContDiff Manifold

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] {O : Set M}
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
  (hInj : Injective (surfaceCompactSmoothTestsToLp (O := O) μ))

local notation "V" => (SurfaceCompactSmoothTests O)
local notation "Eψ" => (surfaceDevelopingExpPhaseEnd (O := O) κ hκ)

/-- The real exponential phase is bounded above and below on the
actual testing region, with explicit constants from its first coordinate slab. -/
theorem surfaceDevelopingExpPhaseEnd_norm_bounds (L T₀ : ℝ)
    (hL : 0 ≤ L) (hT : 0 ≤ T₀) (hX : ∀ x ∈ O, |κ x 0| ≤ T₀) (f : V) :
    letI := surfaceCompactSmoothTestsNorm μ hInj
    ‖f‖ ≤ ‖Eψ L f‖ ∧ ‖Eψ L f‖ ≤ Real.exp (L * T₀ ^ 2 / 2) * ‖f‖ := by
  let _ := surfaceCompactSmoothTestsNorm μ hInj
  have hExp (x : M) : 0 < Real.exp (surfaceDevelopingQuadraticPhase κ L x) := Real.exp_pos _
  constructor
  · have h : ∀ x ∈ O, 1 ≤ |Real.exp (surfaceDevelopingQuadraticPhase κ L x)| := by
      intro x _
      rw [abs_of_pos (hExp x), ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      exact mul_nonneg (div_nonneg hL (by norm_num)) (sq_nonneg _)
    simpa only [surfaceDevelopingExpPhaseEnd, one_mul] using surfaceSmoothMultiplyTestEnd_norm_floor μ hInj _
      (contMDiff_exp_surfaceDevelopingQuadraticPhase κ hκ L) 1 (by norm_num) h f
  · have h : ∀ x ∈ O, |Real.exp (surfaceDevelopingQuadraticPhase κ L x)| ≤
        Real.exp (L * T₀ ^ 2 / 2) := by
      intro x hx
      rw [abs_of_pos (hExp x)]
      apply Real.exp_le_exp.mpr
      have hSq : (κ x 0) ^ 2 ≤ T₀ ^ 2 := by
        rw [← sq_abs (κ x 0)]
        exact (sq_le_sq₀ (abs_nonneg _) hT).mpr (hX x hx)
      calc
        surfaceDevelopingQuadraticPhase κ L x ≤ (L / 2) * T₀ ^ 2 :=
          mul_le_mul_of_nonneg_left hSq (div_nonneg hL (by norm_num))
        _ = L * T₀ ^ 2 / 2 := by ring
    exact surfaceSmoothMultiplyTestEnd_norm_le μ hInj _
      (contMDiff_exp_surfaceDevelopingQuadraticPhase κ hκ L) _ (Real.exp_pos _).le h f

/-- Remove the exponential conjugation from a zeroth-order estimate.
For fixed slab and convexification parameter the loss is independent
of wavelength. -/
theorem surfaceDevelopingExpPhaseEnd_remove_bound
    (L T₀ B : ℝ) (hL : 0 ≤ L) (hT : 0 ≤ T₀) (hB : 0 ≤ B)
    (hX : ∀ x ∈ O, |κ x 0| ≤ T₀) (P : Module.End ℝ V)
    (hBound : letI := surfaceCompactSmoothTestsNorm μ hInj
      ∀ f : V, ‖f‖ ≤ B * ‖(Eψ L * P * Eψ (-L)) f‖) (f : V) :
    letI := surfaceCompactSmoothTestsNorm μ hInj
    ‖f‖ ≤ (B * Real.exp (L * T₀ ^ 2 / 2)) * ‖P f‖ := by
  let _ := surfaceCompactSmoothTestsNorm μ hInj
  have hInv : Eψ (-L) * Eψ L = (1 : Module.End ℝ V) := by
    simpa only [neg_neg] using surfaceDevelopingExpPhaseEnd_mul_neg (O := O) κ hκ (-L)
  have hEq : (Eψ L * P * Eψ (-L)) (Eψ L f) = Eψ L (P f) := by
    change ((Eψ L * P * Eψ (-L)) * Eψ L) f = _
    rw [mul_assoc (Eψ L * P), hInv, mul_one]
    rfl
  have hf := surfaceDevelopingExpPhaseEnd_norm_bounds κ hκ μ hInj L T₀ hL hT hX f
  have hPf := surfaceDevelopingExpPhaseEnd_norm_bounds κ hκ μ hInj L T₀ hL hT hX (P f)
  calc
    ‖f‖ ≤ ‖Eψ L f‖ := hf.1
    _ ≤ B * ‖(Eψ L * P * Eψ (-L)) (Eψ L f)‖ := hBound (Eψ L f)
    _ = B * ‖Eψ L (P f)‖ := by rw [hEq]
    _ ≤ (B * Real.exp (L * T₀ ^ 2 / 2)) * ‖P f‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hPf.2 hB

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingExpPhaseEnd_norm_bounds
#print axioms PLaplaceGenus.surfaceDevelopingExpPhaseEnd_remove_bound
