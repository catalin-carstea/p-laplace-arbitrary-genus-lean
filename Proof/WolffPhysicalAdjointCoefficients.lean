import Proof.WolffCorrectionAdjointCoefficients

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace PLaplaceGenus.Wolff

/-- The physical drift in the linearization before taking its transpose. -/
def correctionPhysicalDrift (p h : ℝ) (B : Mat₂) (D : Fin 2 → Mat₂)
    (ℓ : Covector) (j : Fin 2) : ℝ :=
  (if j = 0 then p / h else 0) +
    (p / h) * (B - 1) 0 j + correctionColumnDivergence B D ℓ j

/-- The physical zeroth-order coefficient before taking the transpose. -/
def correctionPhysicalMass (p h : ℝ) (B : Mat₂) (D : Fin 2 → Mat₂)
    (ℓ : Covector) : ℝ :=
  (p - 1) / h ^ 2 + ((p - 1) / h ^ 2) * (B - 1) 0 0 +
    correctionColumnDivergence B D ℓ 0 / h

/-- The diagonal derivative of the drift, with the constant part removed. -/
def correctionPhysicalDriftDiagonalDeriv (p h : ℝ) (B : Mat₂) (D : Fin 2 → Mat₂)
    (DD : Fin 2 → Fin 2 → Mat₂) (ℓ : Covector) (Dℓ : Fin 2 → Covector) (j : Fin 2) : ℝ :=
  (p / h) * D j 0 j + ∑ i, (DD j i i j + Dℓ j i * B i j + ℓ i * D j i j)

/-- The common scaled errors occur in the transpose of the physical
linearization with the adjoint flat drift of sign minus. -/
theorem correctionPhysicalAdjoint_coefficients (p h : ℝ) (hh : h ≠ 0)
    (E B : Mat₂) (hE : B - 1 = h • E)
    (D : Fin 2 → Mat₂) (hD : ∀ k i j, D k i j = D k j i)
    (DD : Fin 2 → Fin 2 → Mat₂) (ℓ : Covector) (Dℓ : Fin 2 → Covector) :
    (∀ i j, B i j = (if i = j then 1 else 0) + h * E i j) ∧
    (∀ j, (∑ i, (D i j i + D i i j)) - correctionPhysicalDrift p h B D ℓ j =
      (if j = 0 then -(p / h) else 0) + (h * correctionAdjointDriftFactor p E B D ℓ j) / h) ∧
    (∑ i, ∑ j, DD j i i j) - (∑ j, correctionPhysicalDriftDiagonalDeriv p h B D DD ℓ Dℓ j) +
      correctionPhysicalMass p h B D ℓ =
        (p - 1) / h^2 + (h * correctionAdjointMassFactor p h E B D ℓ Dℓ) / h^2 := by
  obtain ⟨hβ,hc⟩ := correctionAdjointCoefficients_scaled p h hh E B hE D
    (fun k => hD k 1 0) DD ℓ Dℓ
  refine ⟨?_,?_,?_⟩
  · intro i j
    have he := congrArg (fun A : Mat₂ => A i j) hE
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at he
    linarith only [he]
  · intro j
    have he' : 2 * (∑ i, D i i j) - ((p/h) * (B-1) 0 j +
        correctionColumnDivergence B D ℓ j) = correctionAdjointDriftFactor p E B D ℓ j := by
      exact mul_left_cancel₀ hh (hβ j)
    rw [show (∑ i, (D i j i + D i i j)) = 2 * (∑ i, D i i j) by
      simp only [hD _ j _, two_mul, Finset.sum_add_distrib]]
    unfold correctionPhysicalDrift
    rw [show (h * correctionAdjointDriftFactor p E B D ℓ j) / h =
      correctionAdjointDriftFactor p E B D ℓ j by field_simp [hh]]
    split_ifs <;> linarith only [he']
  · have he' :
        ((∑ j, ∑ i, DD j i i j) - (∑ j, correctionPhysicalDriftDiagonalDeriv p h B D DD ℓ Dℓ j) +
          ((p - 1) / h^2) * (B - 1) 0 0 + correctionColumnDivergence B D ℓ 0 / h) =
        (h * correctionAdjointMassFactor p h E B D ℓ Dℓ) / h^2 := by
      apply (eq_div_iff (pow_ne_zero 2 hh)).2
      unfold correctionPhysicalDriftDiagonalDeriv
      rw [mul_comm]
      convert hc using 1
      ring
    rw [Finset.sum_comm]
    unfold correctionPhysicalMass
    linarith only [he']

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.correctionPhysicalAdjoint_coefficients
