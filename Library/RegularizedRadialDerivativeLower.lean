import RegularizedRadialFluxDerivative

open InnerProductSpace
open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A uniform lower quadratic bound after removing the positive radial weight. -/
theorem regularizedRadialFlux_fderiv_lower_weight
    {s ε : ℝ} (hε : 0 < ε) (hs : s ≤ 0) (x v : E) :
    (1 + 2 * s) * (ε + ‖x‖ ^ 2) ^ s * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (regularizedRadialFlux s ε) x v) v := by
  let r := ε + ‖x‖ ^ 2
  have hr : 0 < r := by dsimp [r]; positivity
  rw [(hasFDerivAt_regularizedRadialFlux hε x (s := s)).fderiv]
  change (1 + 2 * s) * r ^ s * ‖v‖ ^ 2 ≤ inner ℝ (r ^ s • v + ((2 * s * r ^ (s - 1)) * inner ℝ x v) • x) v
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hC : (inner ℝ x v) ^ 2 ≤ r * ‖v‖ ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg (inner ℝ x v)) (mul_nonneg (norm_nonneg x) (norm_nonneg v))).2
      (abs_real_inner_le_norm x v)
    rw [sq_abs, mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [r]; linarith) (sq_nonneg _))
  have hNeg : 2 * s * r ^ (s - 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hr.le _)
  have hMul := mul_le_mul_of_nonpos_left hC hNeg
  have hR : r ^ (s - 1) * r = r ^ s := by
    calc
      _ = r ^ (s - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ ((s - 1) + 1) := (Real.rpow_add hr _ _).symm
      _ = _ := by rw [sub_add_cancel]
  have hf : (2 * s * r ^ (s - 1)) * (r * ‖v‖ ^ 2) = (2 * s) * r ^ s * ‖v‖ ^ 2 := by
    calc
      _ = (2 * s) * (r ^ (s - 1) * r) * ‖v‖ ^ 2 := by ring
      _ = _ := by rw [hR]
  rw [hf] at hMul
  nlinarith only [hMul]

end PLaplaceGenus

#print axioms PLaplaceGenus.regularizedRadialFlux_fderiv_lower_weight
