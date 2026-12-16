import FactoredGradientFlux
import Mathlib.Analysis.MeanInequalities

open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The unregularized p-current supports its convex p-energy at every
gradient, uniformly including the zero gradient in the singular range. -/
theorem radialPFlux_energy_support {p : ℝ} (hp : 1 < p) (a b : E) :
    ‖a‖ ^ p / p + ⟪radialGradientPower (p - 2) a, b - a⟫_ℝ ≤ ‖b‖ ^ p / p := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  by_cases ha : a = 0
  · subst a
    simp only [radialGradientPower, smul_zero, inner_zero_left, norm_zero, Real.zero_rpow hp₀.ne', zero_div, zero_add]
    positivity
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  let q := p / (p - 1)
  have hpq : Real.HolderConjugate p q := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hY := Real.young_inequality_of_nonneg (Real.rpow_nonneg hna.le (p - 1)) (norm_nonneg b) hpq.symm
  have hpow : (p - 1) * q = p := by dsimp only [q]; field_simp [sub_ne_zero.mpr hp.ne']
  rw [← Real.rpow_mul hna.le, hpow] at hY
  have hqinv : q⁻¹ = (p - 1) / p := by dsimp [q]; rw [inv_div]
  have hqdiv : ‖a‖ ^ p / q = ((p - 1) / p) * ‖a‖ ^ p := by
    rw [div_eq_inv_mul, hqinv]
  rw [hqdiv] at hY
  have hA₁ : ‖a‖ ^ (p - 2) * ‖a‖ = ‖a‖ ^ (p - 1) := by
    calc
      _ = ‖a‖ ^ (p - 2) * ‖a‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hna]
        congr 1
        ring
  have hA₂ : ‖a‖ ^ (p - 2) * ‖a‖ ^ 2 = ‖a‖ ^ p := by
    rw [← Real.rpow_two, ← Real.rpow_add hna, sub_add_cancel]
  rw [radialGradientPower, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, mul_sub, hA₂]
  have hI := mul_le_mul_of_nonneg_left (real_inner_le_norm a b) (Real.rpow_nonneg hna.le (p - 2))
  rw [← mul_assoc, hA₁] at hI
  have hCoef : ‖a‖ ^ p / p + ((p - 1) / p) * ‖a‖ ^ p = ‖a‖ ^ p := by
    field_simp [hp₀.ne']
    ring
  linarith only [hI, hY, hCoef]

theorem factoredPFlux_energy_support {p : ℝ} (hp : 1 < p) (A : E →L[ℝ] E) (a b : E) :
    ‖A a‖ ^ p / p + ⟪factoredGradientFlux (p - 2) A a, b - a⟫_ℝ ≤ ‖A b‖ ^ p / p := by
  unfold factoredGradientFlux
  rw [adjoint_inner_left, map_sub]
  exact radialPFlux_energy_support hp (A a) (A b)

end PLaplaceGenus

#print axioms PLaplaceGenus.factoredPFlux_energy_support
