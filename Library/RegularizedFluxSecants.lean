import TauCeti.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic.Linarith

open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniform ellipticity and the parameter-Lipschitz bound for a regularized
flux give the actual pair of secant bounds used by the lifted weak test. -/
theorem regularizedFlux_secants {F : E → E → E} {m L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hmono : ∀ x a b, m * ‖b - a‖ ^ 2 ≤ ⟪F x b - F x a, b - a⟫_ℝ)
    (hLip : ∀ x a b, ‖F x b - F x a‖ ≤ L * ‖b - a‖)
    (hSpace : ∀ x y a, ‖F y a - F x a‖ ≤ M * ‖y - x‖ * ‖a‖)
    (x y a b : E) :
    let C := L + M
    let X := ‖b - a‖
    let Y := ‖y - x‖ * (‖a‖ + ‖b‖)
    m * X ^ 2 - C * X * Y ≤ ⟪F y b - F x a, b - a⟫_ℝ ∧
      ‖F y b - F x a‖ ≤ C * (X + Y) := by
  intro C X Y
  have hX : 0 ≤ X := norm_nonneg _
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hSa : ‖F y a - F x a‖ ≤ C * Y := by
    calc
      _ ≤ M * ‖y - x‖ * ‖a‖ := hSpace x y a
      _ ≤ M * ‖y - x‖ * (‖a‖ + ‖b‖) := by gcongr; exact le_add_of_nonneg_right (norm_nonneg b)
      _ = M * Y := by dsimp [Y]; ring
      _ ≤ C * Y := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL) hY
  have he : F y b - F x a = (F y b - F y a) + (F y a - F x a) := by abel
  constructor
  · rw [he, inner_add_left]
    have h := hmono y a b
    have h₀ := neg_le_of_abs_le (abs_real_inner_le_norm (F y a - F x a) (b - a))
    have h₁ := neg_le_neg (mul_le_mul_of_nonneg_right hSa hX)
    change m * X ^ 2 ≤ _ at h
    change -(‖F y a - F x a‖ * X) ≤ _ at h₀
    nlinarith only [h, h₀, h₁]
  · rw [he]
    calc
      _ ≤ ‖F y b - F y a‖ + ‖F y a - F x a‖ := norm_add_le _ _
      _ ≤ L * X + C * Y := add_le_add (hLip y a b) hSa
      _ ≤ _ := by rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM) hX) le_rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.regularizedFlux_secants
