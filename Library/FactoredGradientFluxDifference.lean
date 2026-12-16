module

public import FactoredGradientFlux

public section

open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A uniformly elliptic and Lipschitz family of factors gives precisely
the weighted monotonicity and growth inputs for the shifted weak test.
The constants depend only on the uniform factor bounds and p. -/
theorem exists_factoredGradientFlux_difference_constants
    {p m M Λ : ℝ} (hp : 2 ≤ p) (hm : 0 < m) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ (L P : E →L[ℝ] E) (v w : E) {τ : ℝ}, 0 ≤ τ →
      ‖L‖ ≤ M → ‖P‖ ≤ M → (∀ z : E, m * ‖z‖ ≤ ‖P z‖) → ‖P - L‖ ≤ Λ * τ →
      let J := factoredGradientFlux (p - 2) P w - factoredGradientFlux (p - 2) L v
      let D := ‖v‖ + ‖w‖
      let W := D ^ ((p - 2) / 2)
      let X := W * ‖w - v‖
      let Y := τ * D ^ (p / 2)
      c * X^2 - C * X * Y ≤ ⟪J, w - v⟫_ℝ ∧ ‖J‖ ≤ C * W * (X + Y) := by
  let a := p - 2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  let c := (2 * (2 : ℝ) ^ a)⁻¹ * m ^ (a + 2)
  let B := (1 + a) * M ^ (a + 2)
  let H := ((1 + (1 + a) * (2 : ℝ) ^ a) * M ^ (a + 1)) * Λ
  let C := B + H
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨c, C, by dsimp [c]; positivity, add_nonneg hB hH, fun L P v w τ hτ hL hP hPm hdiff => ?_⟩
  intro J D W X Y
  let F := factoredGradientFlux a P w - factoredGradientFlux a P v
  let R := factoredGradientFlux a P v - factoredGradientFlux a L v
  have hJ : J = F + R := by dsimp [J, F, R, a]; abel
  have hD : 0 ≤ D := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hW : 0 ≤ W := Real.rpow_nonneg hD _
  have hX : 0 ≤ X := mul_nonneg hW (norm_nonneg _)
  have hY : 0 ≤ Y := mul_nonneg hτ (Real.rpow_nonneg hD _)
  have hWs : W ^ (2 : ℕ) = D ^ a := by
    change (D ^ ((p - 2) / 2)) ^ (2 : ℕ) = D ^ (p - 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD]
    norm_num
  have hWY : W * D ^ (p / 2) = D ^ (a + 1) := by
    change D ^ ((p - 2) / 2) * D ^ (p / 2) = D ^ (p - 2 + 1)
    rw [← Real.rpow_add_of_nonneg hD (by linarith) (by linarith)]
    congr 1
    ring
  have hF : ‖F‖ ≤ B * (W * X) := by
    have hb := norm_factoredGradientFlux_sub_le ha hP v w
    change ‖F‖ ≤ B * (W * (W * ‖w - v‖))
    rw [← mul_assoc W, ← pow_two, hWs]
    simpa only [B, D, mul_assoc] using hb
  have hR : ‖R‖ ≤ H * (W * Y) := by
    have hfac := norm_factoredGradientFlux_change_factor_le ha hP hL v
    have hvD : ‖v‖ ≤ D := le_add_of_nonneg_right (norm_nonneg _)
    have h := Real.rpow_le_rpow (norm_nonneg _) hvD (by linarith : 0 ≤ a + 1)
    let k := ((1 + (1 + a) * (2 : ℝ) ^ a) * M ^ (a + 1))
    calc
      _ ≤ k * ‖P - L‖ * ‖v‖ ^ (a + 1) := hfac
      _ ≤ k * (Λ * τ) * D ^ (a + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdiff (by dsimp [k]; positivity)) h
          (Real.rpow_nonneg (norm_nonneg _) _) (by dsimp [k]; positivity)
      _ = _ := by
        change k * (Λ * τ) * D ^ (a + 1) = (k * Λ) * (W * (τ * D ^ (p / 2)))
        rw [← hWY]
        ring
  have hFI : c * X^2 ≤ ⟪F, w - v⟫_ℝ := by
    change c * (W * ‖w - v‖)^2 ≤ _
    rw [mul_pow, hWs]
    simpa only [c, D, mul_assoc] using inner_factoredGradientFlux_sub_ge ha hm.le hPm v w
  have hRI : -(H * X * Y) ≤ ⟪R, w - v⟫_ℝ := by
    have h := (abs_real_inner_le_norm R (w - v)).trans
      (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
    have h' : H * (W * Y) * ‖w - v‖ = H * X * Y := by dsimp [X]; ring
    rw [h'] at h
    exact (neg_le_neg h).trans (neg_abs_le _)
  constructor
  · rw [hJ, inner_add_left]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB : H ≤ C) hX) hY
    linarith only [h, hFI, hRI]
  · rw [hJ]
    refine (norm_add_le _ _).trans ((add_le_add hF hR).trans ?_)
    calc
      _ ≤ C * (W * X) + C * (W * Y) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hH) (mul_nonneg hW hX))
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (mul_nonneg hW hY))
      _ = _ := by ring

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_factoredGradientFlux_difference_constants
