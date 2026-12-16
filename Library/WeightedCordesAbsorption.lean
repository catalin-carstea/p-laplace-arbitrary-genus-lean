import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PLaplaceGenus

/-- The weighted integration-by-parts error combined with a Cordes bound
controls the weighted Hessian by the potential and the prescribed lift. -/
theorem weighted_hessian_le_of_energy_and_trace
    {X G U Y C B D : ℝ}
    (hG : 0 ≤ G) (hU : 0 ≤ U) (hY : 0 ≤ Y)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hCordes : X ≤ C * (G + U) + Y)
    (hIBP : G ^ 2 ≤ B * U * X + D * U * G) :
    X ≤ (C * (2 * B * C + D + 2 + B * (C + 1))) * U + 2 * Y := by
  have h₁ := mul_le_mul_of_nonneg_left hCordes (show 0 ≤ B * U by positivity)
  have h₂ : G ^ 2 ≤ (B * C + D) * U * G + B * C * U ^ 2 + B * U * Y := by
    nlinarith only [h₁, hIBP]
  let R := (B * C + D) * U
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have h₃ : G ^ 2 / 2 ≤ R ^ 2 / 2 + B * C * U ^ 2 + B * U * Y := by
    nlinarith only [h₂, sq_nonneg (G - R)]
  have hBC : 0 ≤ B * C := mul_nonneg hB hC
  have hRoot : G ≤ (2 * B * C + D + 1) * U + Y / (C + 1) + B * (C + 1) * U := by
    -- Choose a threshold large enough to dominate the two mixed error terms,
    -- then compare squares by positivity.
    have hco : 0 < C + 1 := by linarith
    have hMix : 2 * B * U * Y ≤ 2 * (B * (C + 1) * U) * (Y / (C + 1)) := by
      field_simp [hco.ne']
      ring_nf
      rfl
    have hS : 0 ≤ (2 * B * C + D + 1) * U + Y / (C + 1) + B * (C + 1) * U := by positivity
    apply (sq_le_sq₀ hG hS).1
    have hA : R ^ 2 + 2 * B * C * U ^ 2 ≤ ((2 * B * C + D + 1) * U) ^ 2 := by
      have h : 0 ≤ (B * C + 1) * U := by positivity
      have hh : 0 ≤ 2 * R * ((B * C + 1) * U) := by positivity
      have hbc2 : 2 * B * C * U ^ 2 ≤ ((B * C + 1) * U) ^ 2 := by
        nlinarith only [sq_nonneg (B * C * U), sq_nonneg U]
      dsimp [R] at hh ⊢
      nlinarith only [hbc2, hh]
    have ht₁ : 0 ≤ (2 * B * C + D + 1) * U := by positivity
    have ht₂ : 0 ≤ Y / (C + 1) := div_nonneg hY hco.le
    have ht₃ : 0 ≤ B * (C + 1) * U := by positivity
    have hpos₁ := mul_nonneg ht₁ (add_nonneg ht₂ ht₃)
    have hpos₂ := sq_nonneg (Y / (C + 1))
    have hpos₃ := sq_nonneg (B * (C + 1) * U)
    nlinarith only [h₃, hA, hMix, hpos₁, hpos₂, hpos₃]
  have hCroot := mul_le_mul_of_nonneg_left hRoot hC
  have hfrac : C * (Y / (C + 1)) ≤ Y := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < C + 1)).2
    nlinarith only [hY]
  nlinarith only [hCordes, hCroot, hfrac]

end PLaplaceGenus

#print axioms PLaplaceGenus.weighted_hessian_le_of_energy_and_trace
