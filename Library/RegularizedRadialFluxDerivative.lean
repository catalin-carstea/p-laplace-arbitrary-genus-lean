import TauCeti.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The positive regularization of the radial power in the p-current. -/
def regularizedRadialFlux (s ε : ℝ) (x : E) : E := (ε + ‖x‖ ^ 2) ^ s • x

theorem hasFDerivAt_regularizedRadialFlux {s ε : ℝ} (hε : 0 < ε) (x : E) :
    let r := ε + ‖x‖ ^ 2
    HasFDerivAt (regularizedRadialFlux s ε)
      (r ^ s • ContinuousLinearMap.id ℝ E +
        ((2 * s * r ^ (s - 1)) • innerSL ℝ x).smulRight x) x := by
  intro r
  have hr : 0 < r := by dsimp [r]; positivity
  have hQ : HasFDerivAt (fun y : E => ε + ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
    by simpa only [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add ε
  have hP : HasFDerivAt (fun y : E => (ε + ‖y‖ ^ 2) ^ s)
      ((2 * s * r ^ (s - 1)) • innerSL ℝ x) x := by
    have hp := (Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := s)).comp_hasFDerivAt x hQ
    change HasFDerivAt (fun y : E => (ε + ‖y‖ ^ 2) ^ s)
      ((s * r ^ (s - 1)) • (2 : ℝ) • innerSL ℝ x) x at hp
    rwa [smul_smul, mul_comm _ (2 : ℝ), ← mul_assoc] at hp
  exact hP.smul (hasFDerivAt_id x)

/-- The regularized radial derivative is positive semidefinite throughout
the singular range, uniformly including its zero-gradient point. -/
theorem regularizedRadialFlux_fderiv_nonnegative
    {s ε : ℝ} (hε : 0 < ε) (hs₀ : -(1 / 2 : ℝ) ≤ s) (hs₁ : s ≤ 0) (x v : E) :
    0 ≤ inner ℝ (fderiv ℝ (regularizedRadialFlux s ε) x v) v := by
  let r := ε + ‖x‖ ^ 2
  have hr : 0 < r := by dsimp [r]; positivity
  rw [(hasFDerivAt_regularizedRadialFlux hε x (s := s)).fderiv]
  change 0 ≤ inner ℝ (r ^ s • v + ((2 * s * r ^ (s - 1)) * inner ℝ x v) • x) v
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
  have hp := mul_nonneg (mul_nonneg (show 0 ≤ 1 + 2 * s by linarith) (Real.rpow_nonneg hr.le s)) (sq_nonneg ‖v‖)
  nlinarith only [hMul, hp]

end PLaplaceGenus

#print axioms PLaplaceGenus.hasFDerivAt_regularizedRadialFlux
#print axioms PLaplaceGenus.regularizedRadialFlux_fderiv_nonnegative
