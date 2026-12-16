import MetricSupport.EnergyVariation
import Mathlib.Algebra.Order.Star.Real

namespace PLaplaceGenus

open Matrix

/-- In dimension two, scalar metric rescaling changes the weak flux pairing by the
same factor as the energy density. -/
theorem fluxPair_smul_metric {p a : ℝ} (hp : 1 < p) (ha : 0 < a)
    {G : Mat₂} (hG : G.PosDef) (v w : Covector) :
    fluxPair p (a • G) v w = a ^ (1 - p / 2) * fluxPair p G v w := by
  have hscaled := (hasDerivAt_normalizedEnergyDensity hp hG v w).const_mul
    (a ^ (1 - p / 2))
  have hderiv := hasDerivAt_normalizedEnergyDensity hp (hG.smul ha) v w
  simp_rw [energyDensity_smul ha hG, mul_div_assoc] at hderiv
  exact hderiv.unique hscaled

/-- A positive weight is absorbed by the effective metric in the flux pairing. -/
theorem fluxPair_effectiveMetric {p σ : ℝ} (hp : 1 < p) (hp₂ : p ≠ 2) (hσ : 0 < σ)
    {G : Mat₂} (hG : G.PosDef) (v w : Covector) :
    fluxPair p (σ ^ (2 / (2 - p)) • G) v w = σ * fluxPair p G v w := by
  rw [fluxPair_smul_metric hp (Real.rpow_pos_of_pos hσ _) hG, ← Real.rpow_mul hσ.le]
  rw [show 2 / (2 - p) * (1 - p / 2) = 1 by
    field_simp [sub_ne_zero.mpr (Ne.symm hp₂)], Real.rpow_one]

/-- In dimension two the quadratic flux pairing is conformally invariant. -/
theorem fluxPair_two_smul_metric {a : ℝ} (ha : 0 < a)
    {G : Mat₂} (hG : G.PosDef) (v w : Covector) :
    fluxPair 2 (a • G) v w = fluxPair 2 G v w := by
  rw [fluxPair_smul_metric (by norm_num : (1 : ℝ) < 2) ha hG]
  norm_num

end PLaplaceGenus
