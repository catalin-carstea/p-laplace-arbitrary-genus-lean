import Proof.WolffCoframeAdjoint
import Mathlib.Tactic.Abel

open scoped BigOperators

namespace PLaplaceGenus.Wolff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type*} [Fintype ι]

/-- Replacing every derivative by its scaled version and applying the
matching powers to the drift and mass scales the whole operator by h². -/
theorem coframePerturbation_scaled (D : ι → Module.End ℝ V)
    (δ : ι → ι → Module.End ℝ V) (β : ι → Module.End ℝ V)
    (c : Module.End ℝ V) (h : ℝ) :
    coframePerturbation (fun i => h • D i) δ (fun i => h • β i) (h ^ 2 • c) =
      h ^ 2 • coframePerturbation D δ β c := by
  simp only [coframePerturbation, smul_add, Finset.smul_sum, smul_mul_assoc, mul_smul_comm,
    smul_smul, pow_two]

/-- The shifted constant-coefficient operator is the identity-principal
coframe operator with the corresponding drift and mass. -/
theorem coframePerturbation_shifted_constant (D : Fin 2 → Module.End ℝ V)
    (b freq : ℝ) :
    coframePerturbation D (fun i j => if i = j then 1 else 0)
        (fun i => if i = 0 then (2*b) • (1 : Module.End ℝ V) else 0)
        ((b ^ 2-freq) • (1 : Module.End ℝ V)) =
      (D 0 + b • (1 : Module.End ℝ V)) ^ 2 + D 1 ^ 2 - freq • (1 : Module.End ℝ V) := by
  norm_num [coframePerturbation, Fin.sum_univ_two]
  rw [two_mul, add_smul]
  simp [pow_two, add_mul, mul_add, smul_smul, add_smul, sub_eq_add_neg]
  abel

/-- The perturbative test operator can be read in the original, unscaled
frame by collecting the constant and perturbative coefficients. -/
theorem coframePerturbation_add_shifted_constant (D : Fin 2 → Module.End ℝ V)
    (δ : Fin 2 → Fin 2 → Module.End ℝ V) (β : Fin 2 → Module.End ℝ V)
    (c : Module.End ℝ V) (b freq h : ℝ) (hh : h ≠ 0) :
    (D 0 + b • (1 : Module.End ℝ V)) ^ 2 + D 1 ^ 2 - freq • (1 : Module.End ℝ V) +
        (h ^ 2)⁻¹ • coframePerturbation (fun i => h • D i) δ (fun i => h • β i) (h ^ 2 • c) =
      coframePerturbation D (fun i j => (if i = j then 1 else 0) + δ i j)
        (fun i => (if i = 0 then (2*b) • (1 : Module.End ℝ V) else 0) + β i)
        ((b ^ 2-freq) • (1 : Module.End ℝ V) + c) := by
  rw [coframePerturbation_scaled, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hh), one_smul,
    ← coframePerturbation_shifted_constant D b freq]
  simp only [coframePerturbation, add_mul, Finset.sum_add_distrib]
  abel

/-- Collect the derivatives of the coefficients in the formal transpose
by the single remaining derivative index. -/
theorem coframePerturbationTranspose_collected (D : ι → Module.End ℝ V)
    (a : ι → ι → Module.End ℝ V) (b : ι → Module.End ℝ V) (d : Module.End ℝ V)
    (a₁ : ι → ι → ι → Module.End ℝ V)
    (a₂ : ι → ι → ι → ι → Module.End ℝ V) (b₁ : ι → ι → Module.End ℝ V)
    (hD : ∀ i j, Commute (D i) (D j))
    (ha : ∀ k i j, D k * a i j - a i j * D k = a₁ k i j)
    (ha₁ : ∀ l k i j, D l * a₁ k i j - a₁ k i j * D l = a₂ l k i j)
    (hb : ∀ k j, D k * b j - b j * D k = b₁ k j) :
    coframePerturbationTranspose D a b d =
      coframePerturbation D a (fun j => (∑ i, (a₁ i j i + a₁ i i j)) - b j)
        ((∑ i, ∑ j, a₂ j i i j) - (∑ j, b₁ j j) + d) := by
  classical
  rw [coframePerturbationTranspose_expand D a b d a₁ a₂ b₁ hD ha ha₁ hb]
  have h₁ : (∑ i, ∑ j, a₁ j i j * D i) = ∑ i, (∑ j, a₁ j i j) * D i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
  have h₂ : (∑ i, ∑ j, a₁ i i j * D j) = ∑ j, (∑ i, a₁ i i j) * D j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
  simp only [coframePerturbation, Finset.sum_add_distrib, sub_mul, add_mul,
    Finset.sum_sub_distrib, h₁, h₂]
  abel

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.coframePerturbation_add_shifted_constant
#print axioms PLaplaceGenus.Wolff.coframePerturbationTranspose_collected
