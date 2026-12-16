import NonlinearDifferenceEnergy

open scoped InnerProductSpace
namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The lifted test has the same coercive main term. The difference of
lift gradients enters only through the displayed weighted square. -/
theorem lifted_difference_test_pointwise_bound
    {c C η δ X Y W : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hW : 0 ≤ W) {J a b g : E}
    (hm : c * X^2 - C * X * Y ≤ ⟪J, a⟫_ℝ)
    (hg : ‖J‖ ≤ C * W * (X + Y)) :
    c / 2 * (η * X)^2 - (4 * C^2 / c + 2 * C) *
        ((η * (Y + W * ‖b‖))^2 + (W * |δ| * ‖g‖)^2) ≤
      η^2 * ⟪J, a - b⟫_ℝ + 2 * η * δ * ⟪J, g⟫_ℝ := by
  let B := W * ‖b‖
  let Z := Y + B
  let D := W * |δ| * ‖g‖
  have hB : 0 ≤ B := mul_nonneg hW (norm_nonneg _)
  have hb : ⟪J,b⟫_ℝ ≤ C * (X + Y) * B := by
    calc
      _ ≤ ‖J‖ * ‖b‖ := real_inner_le_norm _ _
      _ ≤ (C * W * (X + Y)) * ‖b‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg _)
      _ = _ := by dsimp [B]; ring
  have hm' : c * X^2 - C * X * Z - C * Y * B ≤ ⟪J, a - b⟫_ℝ := by
    rw [inner_sub_right]
    dsimp only [Z]
    linarith only [hm, hb]
  have hbound : ‖J‖ ≤ C * W * (X + Z) :=
    hg.trans (mul_le_mul_of_nonneg_left (add_le_add_right (le_add_of_nonneg_right hB) X) (mul_nonneg hC hW))
  have hCross : -(2 * C * D * (η * X + η * Z)) ≤ 2 * η * δ * ⟪J,g⟫_ℝ := by
    have ha : |δ * ⟪J,g⟫_ℝ| ≤ |δ| * (‖J‖ * ‖g‖) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    have hh := mul_le_mul_of_nonneg_left
      ((neg_le_neg (ha.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbound (norm_nonneg _)) (abs_nonneg _)))).trans
        (neg_abs_le _)) (show 0 ≤ 2 * η by positivity)
    dsimp only [D]
    convert hh using 1 <;> ring
  have hA (v w : ℝ) : C * v * w ≤ c / 4 * v^2 + C^2 / c * w^2 := by
    apply (mul_le_mul_iff_right₀ hc).1
    field_simp
    nlinarith [sq_nonneg (c * v / 2 - C * w)]
  have hCrs : 2 * C * D * (η * Z) ≤ C * ((η * Z)^2 + D^2) := by
    nlinarith [mul_nonneg hC (sq_nonneg (D - η * Z))]
  have hExtra : η^2 * (C * Y * B) ≤ C * (η * Z)^2 := by
    dsimp only [Z]
    nlinarith only [mul_nonneg (mul_nonneg hC (sq_nonneg η)) (sq_nonneg (Y - B)),
      mul_nonneg hC (sq_nonneg (η * (Y + B)))]
  have hScaled := mul_le_mul_of_nonneg_left hm' (sq_nonneg η)
  have hCoeff : 0 ≤ C^2 / c := by positivity
  change c / 2 * (η * X)^2 - (4 * C^2 / c + 2 * C) * ((η * Z)^2 + D^2) ≤ _
  rw [show 4 * C ^ 2 / c = 4 * (C ^ 2 / c) by ring]
  nlinarith only [hScaled, hCross, hCrs, hExtra, hA (η * X) (η * Z),
    hA (η * X) (2 * D), mul_nonneg hCoeff (sq_nonneg (η * Z)), mul_nonneg hC (sq_nonneg D)]

end PLaplaceGenus

#print axioms PLaplaceGenus.lifted_difference_test_pointwise_bound
