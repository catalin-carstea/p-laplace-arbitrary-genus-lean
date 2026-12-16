import Proof.WolffCorrectionOperator
import Mathlib.Tactic.LinearCombination

open Matrix
open scoped BigOperators Matrix

namespace PLaplaceGenus.Wolff

/-- First-order coefficient of the adjoint perturbation divided by its
factor of h in the scaled operator. -/
def correctionAdjointDriftFactor (p : ℝ) (E B : Mat₂) (D : Fin 2 → Mat₂)
    (ℓ : Covector) (j : Fin 2) : ℝ :=
  (∑ i, (D i i j - ℓ i * B i j)) - p * E 0 j

/-- Zeroth-order coefficient divided by its factor of h. The two terms
with second derivatives of B cancel in the adjoint expansion. -/
def correctionAdjointMassFactor (p h : ℝ) (E B : Mat₂) (D : Fin 2 → Mat₂)
    (ℓ : Covector) (Dℓ : Fin 2 → Covector) : ℝ :=
  (p - 1) * E 0 0 + (1 - p) * (∑ i, D i i 0) +
    (∑ i, ℓ i * B i 0) -
    (∑ j, ∑ i, (h * Dℓ j i * B i j + h * ℓ i * D j i j))

/-- Coefficients of the actual transpose after placing scaled derivatives
on the right. The first derivative array is symmetric in the matrix indices
because the conductivity is symmetric. -/
theorem correctionAdjointCoefficients_scaled (p h : ℝ) (hh : h ≠ 0)
    (E B : Mat₂) (hB : B - 1 = h • E)
    (D : Fin 2 → Mat₂) (hD : ∀ k, D k 1 0 = D k 0 1)
    (DD : Fin 2 → Fin 2 → Mat₂) (ℓ : Covector) (Dℓ : Fin 2 → Covector) :
    let β (j : Fin 2) := (p / h) * (B - 1) 0 j + correctionColumnDivergence B D ℓ j
    let dβ (j : Fin 2) := (p / h) * D j 0 j +
      ∑ i, (DD j i i j + Dℓ j i * B i j + ℓ i * D j i j)
    let c₀ := ((p - 1) / h ^ 2) * (B - 1) 0 0 + correctionColumnDivergence B D ℓ 0 / h
    (∀ j, h * (2 * (∑ i, D i i j) - β j) =
      h * correctionAdjointDriftFactor p E B D ℓ j) ∧
    h ^ 2 * ((∑ j, ∑ i, DD j i i j) - (∑ j, dβ j) + c₀) =
      h * correctionAdjointMassFactor p h E B D ℓ Dℓ := by
  intro β dβ c₀
  constructor
  · intro j
    dsimp only [β]
    rw [hB]
    simp [correctionColumnDivergence, correctionAdjointDriftFactor, Fin.sum_univ_two]
    field_simp [hh]
    simp [hh]
    ring
  · dsimp only [dβ, c₀]
    rw [hB]
    simp [correctionColumnDivergence, correctionAdjointMassFactor, Fin.sum_univ_two, hD 1]
    field_simp [hh]
    ring

#print axioms correctionAdjointCoefficients_scaled

private theorem abs_fin_two_sum_le {f : Fin 2 → ℝ} {K : ℝ}
    (h : ∀ i, |f i| ≤ K) : |∑ i, f i| ≤ 2 * K := by
  rw [Fin.sum_univ_two]
  exact (abs_add_le _ _).trans (by linarith only [h 0, h 1])

private theorem abs_diff_le (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a 0 b

/-- Uniform pointwise bounds for the first- and zeroth-order adjoint
coefficients after the common factor of h has been extracted. -/
theorem correctionAdjointFactors_abs_le
    (p h K R : ℝ) (hh : |h| ≤ 1) (hK : 0 ≤ K)
    (E B : Mat₂) (D : Fin 2 → Mat₂) (ℓ : Covector) (Dℓ : Fin 2 → Covector)
    (hE : ∀ i j, |E i j| ≤ K) (hB : ∀ i j, |B i j| ≤ R)
    (hD : ∀ k i j, |D k i j| ≤ K) (hℓ : ∀ i, |ℓ i| ≤ K)
    (hDℓ : ∀ k i, |h * Dℓ k i| ≤ K) :
    (∀ j, |correctionAdjointDriftFactor p E B D ℓ j| ≤ (|p| + 2 + 2 * R) * K) ∧
    |correctionAdjointMassFactor p h E B D ℓ Dℓ| ≤
      (3 * |p - 1| + 6 * R + 4 * K) * K := by
  have hWeight (i j : Fin 2) : |ℓ i * B i j| ≤ K * R := by
    rw [abs_mul]
    exact mul_le_mul (hℓ i) (hB i j) (abs_nonneg _) hK
  constructor
  · intro j
    have hSum : |∑ i, (D i i j - ℓ i * B i j)| ≤ 2 * (K + K * R) := by
      apply abs_fin_two_sum_le
      intro i
      exact (abs_diff_le _ _).trans (add_le_add (hD i i j) (hWeight i j))
    have hpE : |p * E 0 j| ≤ |p| * K := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hE 0 j) (abs_nonneg p)
    unfold correctionAdjointDriftFactor
    exact (abs_diff_le _ _).trans (by nlinarith only [hSum, hpE])
  · have hArg : |1 - p| = |p - 1| := abs_sub_comm _ _
    have h₀ : |(p - 1) * E 0 0| ≤ |p - 1| * K := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hE 0 0) (abs_nonneg _)
    have h₁ : |(1 - p) * (∑ i, D i i 0)| ≤ |p - 1| * (2 * K) := by
      rw [abs_mul, hArg]
      exact mul_le_mul_of_nonneg_left (abs_fin_two_sum_le (fun i => hD i i 0)) (abs_nonneg _)
    have h₂ : |∑ i, ℓ i * B i 0| ≤ 2 * (K * R) :=
      abs_fin_two_sum_le fun i => hWeight i 0
    have h₃ : |∑ j, ∑ i, (h * Dℓ j i * B i j + h * ℓ i * D j i j)| ≤
        2 * (2 * (K * R + K * K)) := by
      apply abs_fin_two_sum_le
      intro j
      apply abs_fin_two_sum_le
      intro i
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul (hDℓ j i) (hB i j) (abs_nonneg _) hK
      · rw [abs_mul, abs_mul]
        have hUnit : |h| * |ℓ i| ≤ K := (mul_le_of_le_one_left (abs_nonneg _) hh).trans (hℓ i)
        exact mul_le_mul hUnit (hD j i j) (abs_nonneg _) hK
    unfold correctionAdjointMassFactor
    apply (abs_diff_le _ _).trans
    apply (add_le_add (abs_add_le _ _) (le_refl _)).trans
    apply (add_le_add (add_le_add (abs_add_le _ _) (le_refl _)) (le_refl _)).trans
    nlinarith only [h₀, h₁, h₂, h₃]

#print axioms correctionAdjointFactors_abs_le

end PLaplaceGenus.Wolff
