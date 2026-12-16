module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

public section

open Filter Set Function MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private theorem quadratic_absorption_two_crossings {c C a b d : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    c / 2 * a^2 - (4 * C^2 / c + C) * (b^2 + d^2) ≤
      c * a^2 - C * a * b - 2 * C * d * (a + b) := by
  have h₁ : C * a * b ≤ c / 4 * a^2 + C^2 / c * b^2 := by
    apply (mul_le_mul_iff_right₀ hc).1
    field_simp
    nlinarith [sq_nonneg (c * a / 2 - C * b)]
  have h₂ : 2 * C * d * a ≤ c / 4 * a^2 + 4 * C^2 / c * d^2 := by
    apply (mul_le_mul_iff_right₀ hc).1
    field_simp
    nlinarith [sq_nonneg (c * a / 2 - 2 * C * d)]
  have h₃ : 2 * C * d * b ≤ C * (d^2 + b^2) := by
    nlinarith [mul_nonneg hC (sq_nonneg (d - b))]
  let D := C^2 / c
  have hD : 0 ≤ D := by dsimp [D]; positivity
  rw [show 4 * C^2 / c = 4 * D by unfold D; ring]
  have h₂' : 2 * C * d * a ≤ c / 4 * a^2 + (4 * D) * d^2 := by
    simpa only [show 4 * C^2 / c = 4 * D by unfold D; ring] using h₂
  have h₄ : 0 ≤ (3 * D) * b^2 := by positivity
  change C * a * b ≤ c / 4 * a^2 + D * b^2 at h₁
  linarith only [h₁, h₂', h₃, h₄]

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise absorption for the nonlinear difference test
(\eta^2 (u(\cdot+h)-u)). The inputs are the weighted monotonicity
and flux-growth inequalities in the shifted and unshifted gradients. -/
theorem nonlinear_difference_test_pointwise_bound
    {c C η δ X Y W : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (_hW : 0 ≤ W) {J a g : E}
    (hm : c * X^2 - C * X * Y ≤ ⟪J, a⟫_ℝ)
    (hg : ‖J‖ ≤ C * W * (X + Y)) :
    c / 2 * (η * X)^2 - (4 * C^2 / c + C) *
        ((η * Y)^2 + (W * |δ| * ‖g‖)^2) ≤
      η^2 * ⟪J, a⟫_ℝ + 2 * η * δ * ⟪J, g⟫_ℝ := by
  have hInner : -(|δ| * (‖J‖ * ‖g‖)) ≤ δ * ⟪J, g⟫_ℝ := by
    have hab : |δ * ⟪J, g⟫_ℝ| ≤ |δ| * (‖J‖ * ‖g‖) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    exact (neg_le_neg hab).trans (neg_abs_le _)
  have hGrowth : |δ| * (‖J‖ * ‖g‖) ≤ |δ| * (C * W * (X + Y) * ‖g‖) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg (norm_nonneg _)) (abs_nonneg _)
  have hCross := mul_le_mul_of_nonneg_left ((neg_le_neg hGrowth).trans hInner)
    (show 0 ≤ 2 * η by positivity)
  have hMain := mul_le_mul_of_nonneg_left hm (sq_nonneg η)
  have hAbsorb := quadratic_absorption_two_crossings hc hC (a := η * X) (b := η * Y) (d := W * |δ| * ‖g‖)
  nlinarith

end Pointwise

/-- Integrating the pointwise difference-test estimate when the actual
tested flux integral vanishes gives the coercive energy bound. -/
theorem nonlinear_difference_energy_le
    {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    {η δ X Y W : α → ℝ} {J a g : α → E}
    (h : ∀ᵐ x ∂μ, 0 ≤ η x ∧ 0 ≤ W x ∧
      c * (X x)^2 - C * X x * Y x ≤ ⟪J x, a x⟫_ℝ ∧
      ‖J x‖ ≤ C * W x * (X x + Y x))
    (hX : Integrable (fun x => (η x * X x)^2) μ)
    (hY : Integrable (fun x => (η x * Y x)^2) μ)
    (hW : Integrable (fun x => (W x * |δ x| * ‖g x‖)^2) μ)
    (hJ : Integrable (fun x => (η x)^2 * ⟪J x, a x⟫_ℝ + 2 * η x * δ x * ⟪J x, g x⟫_ℝ) μ)
    (htest : ∫ x, ((η x)^2 * ⟪J x, a x⟫_ℝ + 2 * η x * δ x * ⟪J x, g x⟫_ℝ) ∂μ = 0) :
    c / 2 * (∫ x, (η x * X x)^2 ∂μ) ≤
      (4 * C^2 / c + C) * ((∫ x, (η x * Y x)^2 ∂μ) + ∫ x, (W x * |δ x| * ‖g x‖)^2 ∂μ) := by
  have hInt := integral_mono_ae ((hX.const_mul (c / 2)).sub ((hY.add hW).const_mul (4 * C^2 / c + C)))
    hJ (h.mono fun _ hx => nonlinear_difference_test_pointwise_bound hc hC hx.1 hx.2.1 hx.2.2.1 hx.2.2.2)
  let f := fun x => (η x * X x)^2
  let gY := fun x => (η x * Y x)^2
  let gW := fun x => (W x * |δ x| * ‖g x‖)^2
  let A := c / 2
  let B := 4 * C^2 / c + C
  have hL :
      (∫ x, A * f x - B * (gY x + gW x) ∂μ) =
        A * (∫ x, f x ∂μ) - B * ((∫ x, gY x ∂μ) + ∫ x, gW x ∂μ) := by
    rw [integral_sub (f := fun x => A * f x) (g := fun x => B * (gY x + gW x))
      (hX.const_mul A) ((hY.add hW).const_mul B), integral_const_mul, integral_const_mul,
      integral_add (f := gY) (g := gW) hY hW]
  rw [htest] at hInt
  change (∫ x, A * f x - B * (gY x + gW x) ∂μ) ≤ 0 at hInt
  rw [hL] at hInt
  exact sub_nonpos.1 hInt

end PLaplaceGenus

#print axioms PLaplaceGenus.nonlinear_difference_test_pointwise_bound
#print axioms PLaplaceGenus.nonlinear_difference_energy_le
