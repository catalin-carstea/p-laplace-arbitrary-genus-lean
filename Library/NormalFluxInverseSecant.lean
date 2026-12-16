import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith

noncomputable section

namespace PLaplaceGenus

/-- Recover the derivative in the normal gradient variable from control of
the normal flux and tangential gradient. The spatial error has linear
growth in the original gradient, which is sufficient for local L²
difference quotients of a uniformly elliptic regularization. -/
theorem normalFluxInverse_secant
    {E : Type*} [NormedAddCommGroup E]
    {Φ : E → ℝ → ℝ → ℝ} {m L C : ℝ} (hm : 0 < m)
    (hmono : ∀ x a b t, m * |a - b| ≤ |Φ x a t - Φ x b t|)
    (htan : ∀ x a t v, |Φ x a t - Φ x a v| ≤ L * |t - v|)
    (hspace : ∀ x y a t, |Φ y a t - Φ x a t| ≤ C * ‖y - x‖ * (1 + |a| + |t|))
    (x y : E) (a b t v : ℝ) :
    |b - a| ≤ (|Φ y b v - Φ x a t| + L * |v - t| +
      C * ‖y - x‖ * (1 + |a| + |t|)) / m := by
  have h := hmono y b a v
  have h₁ := abs_sub_le (Φ y b v) (Φ x a t) (Φ y a v)
  have h₂ := abs_sub_le (Φ x a t) (Φ y a t) (Φ y a v)
  rw [abs_sub_comm (Φ x a t) (Φ y a t), abs_sub_comm (Φ y a t) (Φ y a v)] at h₂
  have h₃ := hspace x y a t
  have h₄ := htan y a v t
  apply (le_div_iff₀ hm).2
  linarith only [h, h₁, h₂, h₃, h₄]

end PLaplaceGenus

#print axioms PLaplaceGenus.normalFluxInverse_secant
