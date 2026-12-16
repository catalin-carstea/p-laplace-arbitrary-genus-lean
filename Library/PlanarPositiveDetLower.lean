import TauPlanarCordes

open Matrix
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace PLaplaceGenus

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- A planar symmetric quadratic form bounded below by ℓ times the
Euclidean norm squared has determinant at least ℓ squared. -/
theorem planar_det_ge_sq_of_quadratic_lower {A : Mat} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hSym : A 1 0 = A 0 1)
    (hA : ∀ x y : ℝ, ℓ * (x ^ 2 + y ^ 2) ≤ A 0 0 * x ^ 2 + 2 * A 0 1 * x * y + A 1 1 * y ^ 2) :
    ℓ ^ 2 ≤ A.det := by
  let a := A 0 0 - ℓ
  let b := A 0 1
  let c := A 1 1 - ℓ
  have hQ (x y : ℝ) : 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
    dsimp only [a, b, c]
    nlinarith only [hA x y]
  have ha : 0 ≤ a := by simpa using hQ 1 0
  have hc : 0 ≤ c := by simpa using hQ 0 1
  have hDisc : b ^ 2 ≤ a * c := by
    rcases eq_or_lt_of_le ha with ha₀ | ha₁
    · have hz : 0 ≤ -(c + 2) * b ^ 2 := by
        have hp := hQ (c + 1) (-b)
        rw [← ha₀, zero_mul, zero_add] at hp
        nlinarith only [hp]
      have hProd := mul_nonpos_of_nonpos_of_nonneg (by linarith : -(c + 2) ≤ 0) (sq_nonneg b)
      have hb : b = 0 := by
        have hzero := le_antisymm hProd hz
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left (by linarith))
      rw [hb, zero_pow (by decide), ← ha₀, zero_mul]
    · have hp := hQ (-b) a
      have hm : 0 ≤ a * (a * c - b ^ 2) := by nlinarith only [hp]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hm ha₁)
  have hRest : 0 ≤ ℓ * (a + c) := mul_nonneg hℓ (add_nonneg ha hc)
  rw [Matrix.det_fin_two, hSym]
  dsimp only [a, b, c] at hDisc hRest
  nlinarith only [hDisc, hRest]

end PLaplaceGenus

#print axioms PLaplaceGenus.planar_det_ge_sq_of_quadratic_lower
