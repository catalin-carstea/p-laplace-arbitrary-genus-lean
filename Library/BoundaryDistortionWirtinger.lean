import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PLaplaceGenus

/-- Inhomogeneous distortion implies a Wirtinger inequality with a uniformly
elliptic principal part. The lower-order quantity stays explicit. -/
theorem exists_wirtinger_bound_of_inhomogeneous_distortion {K C : ℝ}
    (hK : 0 < K) (hC : 0 ≤ C) :
    ∃ κ d : ℝ, 0 ≤ κ ∧ κ < 1 ∧ 0 ≤ d ∧
      ∀ X Y F : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ F →
        X ^ 2 + Y ^ 2 ≤ K * (X ^ 2 - Y ^ 2) + C * F ^ 2 →
        Y ≤ κ * X + d * F := by
  let u := max (K - 1) 0 / (K + 1)
  let v := C / (K + 1)
  have hK₁ : 0 < K + 1 := by linarith
  have hu : 0 ≤ u := div_nonneg (le_max_right _ _) hK₁.le
  have hv : 0 ≤ v := div_nonneg hC hK₁.le
  have hu₁ : u < 1 := (div_lt_one hK₁).2 (max_lt_iff.2 ⟨by linarith, hK₁⟩)
  let κ := Real.sqrt u
  let d := Real.sqrt v
  have hκ : 0 ≤ κ := Real.sqrt_nonneg _
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hκsq : κ ^ 2 = u := Real.sq_sqrt hu
  have hdsq : d ^ 2 = v := Real.sq_sqrt hv
  have hκ₁ : κ < 1 := (sq_lt_sq₀ hκ zero_le_one).1 (by rw [hκsq, one_pow]; exact hu₁)
  refine ⟨κ, d, hκ, hκ₁, hd, ?_⟩
  intro X Y F hX hY hF hI
  have hI₁ : (K + 1) * Y ^ 2 ≤ (K - 1) * X ^ 2 + C * F ^ 2 := by
    nlinarith only [hI]
  have hI₂ : (K + 1) * Y ^ 2 ≤ max (K - 1) 0 * X ^ 2 + C * F ^ 2 :=
    hI₁.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) le_rfl)
  have hI₃ : Y ^ 2 ≤ u * X ^ 2 + v * F ^ 2 := by
    apply (mul_le_mul_iff_right₀ hK₁).1
    convert hI₂ using 1
    dsimp [u, v]
    field_simp
  apply (sq_le_sq₀ hY (by positivity)).1
  calc
    _ ≤ u * X ^ 2 + v * F ^ 2 := hI₃
    _ = (κ * X) ^ 2 + (d * F) ^ 2 := by rw [mul_pow, mul_pow, hκsq, hdsq]
    _ ≤ (κ * X + d * F) ^ 2 := by nlinarith [mul_nonneg (mul_nonneg hκ hX) (mul_nonneg hd hF)]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_wirtinger_bound_of_inhomogeneous_distortion
