import WolffAdaptedMetricFlux
import WolffWeakPiolaRead

noncomputable section

open Matrix
open scoped Matrix

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Recover the exact scalar factor in the physical metric flux from the
Wolff coframe scaling of the gradient. -/
theorem rpow_exp_over_wavelength (p h : ℝ) (hh : 0 < h) (x : E) :
    (h⁻¹ * Real.exp (x 0 / h)) ^ (p - 1) = physicalWolffFluxWeight p h x := by
  unfold physicalWolffFluxWeight
  rw [Real.mul_rpow (inv_nonneg.mpr hh.le) (Real.exp_pos _).le,
    Real.inv_rpow hh.le, ← Real.rpow_neg hh.le, ← Real.exp_mul]
  congr 1
  · congr 1
    ring
  · congr 1
    ring

/-- The full physical metric flux remainder in the adapted chart is
the weighted radial remainder times the exact Wolff exponential factor. -/
theorem physicalMetricRemainder_eq_weighted_radial {p : ℝ} (hp : 1 < p)
    {h : ℝ} (hh : 0 < h) {P : Mat₂} (hP : 0 < P.det)
    (γ : ℝ) {a : E} (z x : E) (ha : DifferentiableAt ℝ (radialPFlux p) a) :
    nonlinearRemainder (fun v : E => γ • fluxVector p (P⁻¹ᵀ * P⁻¹)
      (P⁻¹ᵀ *ᵥ WithLp.ofLp ((h⁻¹ * Real.exp (x 0 / h)) • v))) a z =
    (γ * P.det⁻¹) • (physicalWolffFluxWeight p h x •
      (P *ᵥ WithLp.ofLp (nonlinearRemainder (radialPFlux p) a z))) := by
  have hb : 0 < h⁻¹ * Real.exp (x 0 / h) := mul_pos (inv_pos.mpr hh) (Real.exp_pos _)
  rw [nonlinearRemainder_adapted_eq_piola_radial hp hP hb γ z ha,
    rpow_exp_over_wavelength p h hh x, smul_smul]

#print axioms physicalMetricRemainder_eq_weighted_radial
end PLaplaceGenus.Wolff
