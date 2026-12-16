import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PLaplaceGenus

theorem overlapScalarEstimate {L R T d α b c e : ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hα : α ≤ 1)
    (hb : b ≤ L * d) (hc : c ≤ R * (L * d)) (he : e ≤ L * d) :
    L ^ 2 * T + 2 * R * L * b + L * c + R * e ≤
      (3 * L ^ 2 + L + 1) * (T + R * d ^ α) := by
  have hdα : d ≤ d ^ α := by
    rcases eq_or_lt_of_le hd with h | h
    · rw [← h]
      exact Real.rpow_nonneg (le_refl 0) _
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h hd₁ hα
  have ha : 0 ≤ 2 * R * L := mul_nonneg (mul_nonneg (by norm_num) hR) hL
  have hK : 0 ≤ 3 * L ^ 2 + L := add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hL
  have hl : L ^ 2 ≤ 3 * L ^ 2 + L + 1 := by nlinarith only [sq_nonneg L, hL]
  calc
    _ ≤ L ^ 2 * T + 2 * R * L * (L * d) + L * (R * (L * d)) + R * (L * d) :=
      add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb ha))
        (mul_le_mul_of_nonneg_left hc hL)) (mul_le_mul_of_nonneg_left he hR)
    _ = L ^ 2 * T + (3 * L ^ 2 + L) * (R * d) := by ring
    _ ≤ (3 * L ^ 2 + L + 1) * T + (3 * L ^ 2 + L + 1) * (R * d ^ α) :=
      add_le_add (mul_le_mul_of_nonneg_right hl hT)
        (mul_le_mul (le_add_of_nonneg_right zero_le_one) (mul_le_mul_of_nonneg_left hdα hR)
          (mul_nonneg hR hd) (hK.trans (le_add_of_nonneg_right zero_le_one)))
    _ = _ := (mul_add ..).symm

end PLaplaceGenus
