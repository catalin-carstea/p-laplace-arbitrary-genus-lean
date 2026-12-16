import MetricSupport.Reconstruction
import Mathlib.Tactic.LinearCombination

open Matrix
open scoped BigOperators Matrix

namespace PLaplaceGenus.Wolff

/-- The weighted divergence of each column of the principal coefficient
matrix, divided by the weight. -/
def correctionColumnDivergence (B : Mat₂) (D : Fin 2 → Mat₂) (ℓ : Covector) : Covector :=
  fun j => ∑ i, (D i i j + ℓ i * B i j)

/-- The scaled conjugated linearized operator on the value, gradient and
Hessian of a variation in the adapted coframe. -/
def correctionScaledJet (p h : ℝ) (B : Mat₂) (D : Fin 2 → Mat₂) (ℓ : Covector)
    (u : ℝ) (v : Covector) (H : Mat₂) : ℝ :=
  let e : Covector := Pi.single 0 1
  let w : Covector := u • e + h • v
  (p - 1) * (B *ᵥ w) 0 +
    h * (∑ i, ∑ j, ((D i i j + ℓ i * B i j) * w j + B i j * (e j * v i + h * H i j)))

/-- The difference from the constant-coefficient operator has the exact
scaled coefficients of the manuscript. In the first-order term, symmetry
identifies the contribution from the first column with the first row. -/
theorem correctionScaledJet_sub_flat (p h : ℝ) (B : Mat₂) (D : Fin 2 → Mat₂) (ℓ : Covector)
    (hB : B 1 0 = B 0 1) (u : ℝ) (v : Covector) (H : Mat₂) :
    let C := correctionColumnDivergence B D ℓ
    let E := B - 1
    correctionScaledJet p h B D ℓ u v H -
        (h ^ 2 * (H 0 0 + H 1 1) + p * h * v 0 + (p - 1) * u) =
      h ^ 2 * (∑ i, ∑ j, E i j * H i j) +
        h * (∑ j, (p * E 0 j + h * C j) * v j) +
        ((p - 1) * E 0 0 + h * C 0) * u := by
  dsimp only
  simp [correctionScaledJet, correctionColumnDivergence, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, hB]
  ring

/-- The coefficients of the unscaled perturbation after division by the
square of the wavelength. -/
theorem correctionJet_sub_flat (p h : ℝ) (hh : h ≠ 0)
    (B : Mat₂) (D : Fin 2 → Mat₂) (ℓ : Covector)
    (hB : B 1 0 = B 0 1) (u : ℝ) (v : Covector) (H : Mat₂) :
    let C := correctionColumnDivergence B D ℓ
    let E := B - 1
    (correctionScaledJet p h B D ℓ u v H) / h ^ 2 -
        (H 0 0 + H 1 1 + (p / h) * v 0 + ((p - 1) / h ^ 2) * u) =
      (∑ i, ∑ j, E i j * H i j) +
        (∑ j, ((p / h) * E 0 j + C j) * v j) +
        (((p - 1) / h ^ 2) * E 0 0 + C 0 / h) * u := by
  intro C E
  have hEq := correctionScaledJet_sub_flat p h B D ℓ hB u v H
  change correctionScaledJet p h B D ℓ u v H -
      (h ^ 2 * (H 0 0 + H 1 1) + p * h * v 0 + (p - 1) * u) =
    h ^ 2 * (∑ i, ∑ j, E i j * H i j) +
      h * (∑ j, (p * E 0 j + h * C j) * v j) +
      ((p - 1) * E 0 0 + h * C 0) * u at hEq
  simp only [Fin.sum_univ_two] at hEq ⊢
  field_simp [hh]
  linear_combination hEq

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.correctionScaledJet_sub_flat
#print axioms PLaplaceGenus.Wolff.correctionJet_sub_flat
