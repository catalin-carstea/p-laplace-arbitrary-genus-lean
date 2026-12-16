import RegularizedRadialEnergy
import RegularizedFactoredFluxBounds

open Set InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The normalized positive regularization plus the viscosity energy. -/
def regularizedFactoredEnergy (s ε δ : ℝ) (A : E →L[ℝ] E) (z : E) : ℝ :=
  regularizedRadialEnergy s ε (A z) + (δ / 2) * ‖z‖ ^ 2

/-- The gradient of the energy equals the actual regularized flux map. -/
theorem hasFDerivAt_regularizedFactoredEnergy
    {s ε δ : ℝ} (hε : 0 < ε) (hs : -1 < s) (A : E →L[ℝ] E) (z : E) :
    HasFDerivAt (regularizedFactoredEnergy s ε δ A)
      (innerSL ℝ (regularizedFactoredFlux s ε δ A z)) z := by
  have h := (hasFDerivAt_regularizedRadialEnergy hε hs (A z)).comp z A.hasFDerivAt
  have hV := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_smul (δ / 2)
  convert h.add hV using 1
  · funext _
    rfl
  ·
    apply ContinuousLinearMap.ext
    intro v
    simp only [regularizedFactoredFlux, two_smul, add_apply, smul_apply, comp_apply,
      innerSL_apply_apply, inner_add_left, real_inner_smul_left, adjoint_inner_left, smul_eq_mul]
    ring

omit [CompleteSpace E] in
/-- The positive viscosity creates an exact quadratic midpoint deficit
without a lower bound on the nonlinear principal coefficient. -/
theorem regularizedFactoredEnergy_quadratic_midpoint
    {s ε δ : ℝ} (hε : 0 < ε) (hs₀ : -(1 / 2 : ℝ) ≤ s) (hs₁ : s ≤ 0)
    (A : E →L[ℝ] E) (x y : E) :
    regularizedFactoredEnergy s ε δ A ((1 / 2 : ℝ) • (x + y)) + (δ / 8) * ‖x - y‖ ^ 2 ≤
      (regularizedFactoredEnergy s ε δ A x + regularizedFactoredEnergy s ε δ A y) / 2 := by
  let F := fun t : ℝ => regularizedRadialEnergy s ε (A x + t • (A y - A x))
  have hF : ConvexOn ℝ univ F := convexOn_regularizedRadialEnergy_line hε hs₀ hs₁ (A x) (A y - A x)
  have hMid := hF.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  change F ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 1) ≤ (1 / 2 : ℝ) * F 0 + (1 / 2 : ℝ) * F 1 at hMid
  have hM : A x + (1 / 2 : ℝ) • (A y - A x) = A ((1 / 2 : ℝ) • (x + y)) := by
    rw [A.map_smul, A.map_add, smul_sub, smul_add]
    module
  have h₁ : A x + (1 : ℝ) • (A y - A x) = A y := by rw [one_smul]; abel
  have h₀ : A x + (0 : ℝ) • (A y - A x) = A x := by rw [zero_smul, add_zero]
  simp only [mul_zero, mul_one, zero_add, F, hM, h₀, h₁] at hMid
  have hP := parallelogram_law_with_norm ℝ x y
  have hVisc :
      (δ / 2) * ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 + (δ / 8) * ‖x - y‖ ^ 2 =
        ((δ / 2) * ‖x‖ ^ 2 + (δ / 2) * ‖y‖ ^ 2) / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)), mul_pow]
    nlinarith only [congrArg (fun t : ℝ => (δ / 8) * t) hP]
  dsimp only [regularizedFactoredEnergy]
  linarith only [hMid, hVisc]

end PLaplaceGenus

#print axioms PLaplaceGenus.hasFDerivAt_regularizedFactoredEnergy
#print axioms PLaplaceGenus.regularizedFactoredEnergy_quadratic_midpoint
