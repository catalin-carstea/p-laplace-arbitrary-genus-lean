import Proof.Glue.G17Winding

/-!
# Lift winding and the development's `circleWinding`

The reference winding `(θ 1 - θ 0) / 2π` of a continuous argument equals the development's
`circleWinding` of the normalised loop (as used in `CanonicalMeasuredMaximum`).
-/

noncomputable section

open Set Function Complex

namespace PLaplaceGenus.Genus17

theorem circleWinding_eq_of_isArgLift {z : Circle} (m : Path z z) {v : ℝ → ℂ}
    (hv : ∀ t, v t ≠ 0) {θ : ℝ → ℝ} (hθ : IsArgLift v θ)
    (hm : ∀ t : unitInterval, (m t : ℂ) = v t / (‖v t‖ : ℂ)) :
    (circleWinding m : ℝ) = (θ 1 - θ 0) / (2 * Real.pi) := by
  let f : C(unitInterval, ℝ) := ⟨fun t => θ t, hθ.1.comp continuous_subtype_val⟩
  have hf : Circle.exp ∘ f = m := by
    funext t
    apply Subtype.ext
    change (Circle.exp (θ t) : ℂ) = (m t : ℂ)
    have hnorm : (‖v t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hv t)
    rw [Circle.coe_exp, hm t, eq_div_iff hnorm, mul_comm]
    exact (hθ.2 t).symm
  rw [circleWinding_eq_increment m f hf]
  rfl

end PLaplaceGenus.Genus17
