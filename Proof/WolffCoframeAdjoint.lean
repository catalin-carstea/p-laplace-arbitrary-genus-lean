import Proof.WolffCoframeCarlemanH2

open scoped BigOperators InnerProductSpace

namespace PLaplaceGenus.Wolff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type*} [Fintype ι]

/-- Left-coefficient form of the second-order perturbation of the
conjugated Wolff linearization. -/
def coframePerturbation (D : ι → Module.End ℝ V)
    (δ : ι → ι → Module.End ℝ V) (β : ι → Module.End ℝ V)
    (c : Module.End ℝ V) : Module.End ℝ V :=
  (∑ i, ∑ j, δ i j * D i * D j) + (∑ j, β j * D j) + c

/-- The transpose with derivative operators on the left, before the
coefficient derivatives are collected. -/
def coframePerturbationTranspose (D : ι → Module.End ℝ V)
    (δ : ι → ι → Module.End ℝ V) (β : ι → Module.End ℝ V)
    (c : Module.End ℝ V) : Module.End ℝ V :=
  (∑ i, ∑ j, D j * D i * δ i j) - (∑ j, D j * β j) + c

/-- Two skew integrations by parts in the principal term and one in the
drift give the formal adjoint on the common test space. -/
theorem coframePerturbation_adjoint_pairing
    (D : ι → Module.End ℝ V) (δ : ι → ι → Module.End ℝ V)
    (β : ι → Module.End ℝ V) (c : Module.End ℝ V)
    (hD : ∀ i u v, ⟪D i u, v⟫_ℝ = -⟪u, D i v⟫_ℝ)
    (hδ : ∀ i j u v, ⟪δ i j u, v⟫_ℝ = ⟪u, δ i j v⟫_ℝ)
    (hβ : ∀ j u v, ⟪β j u, v⟫_ℝ = ⟪u, β j v⟫_ℝ)
    (hc : ∀ u v, ⟪c u, v⟫_ℝ = ⟪u, c v⟫_ℝ) (u v : V) :
    ⟪coframePerturbation D δ β c u, v⟫_ℝ =
      ⟪u, coframePerturbationTranspose D δ β c v⟫_ℝ := by
  simp only [coframePerturbation, coframePerturbationTranspose, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.sum_apply, mul_apply_eq_comp,
    inner_add_left, inner_add_right, inner_sub_right, sum_inner, inner_sum, hδ, hβ, hc, hD, neg_neg]
  rw [Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Expanding the formal adjoint by the product rule before using any
symmetry in the differentiated coefficient indices. -/
theorem coframePerturbationTranspose_expand
    (D : ι → Module.End ℝ V) (δ : ι → ι → Module.End ℝ V)
    (β : ι → Module.End ℝ V) (c : Module.End ℝ V)
    (dδ : ι → ι → ι → Module.End ℝ V)
    (ddδ : ι → ι → ι → ι → Module.End ℝ V)
    (dβ : ι → ι → Module.End ℝ V)
    (hD : ∀ i j, Commute (D i) (D j))
    (hδ : ∀ k i j, D k * δ i j - δ i j * D k = dδ k i j)
    (hδ' : ∀ l k i j, D l * dδ k i j - dδ k i j * D l = ddδ l k i j)
    (hβ : ∀ k j, D k * β j - β j * D k = dβ k j) :
    coframePerturbationTranspose D δ β c =
      (∑ i, ∑ j, δ i j * D i * D j) +
        (∑ i, ∑ j, (dδ j i j * D i + dδ i i j * D j)) - (∑ j, β j * D j) +
        ((∑ i, ∑ j, ddδ j i i j) - (∑ j, dβ j j) + c) := by
  have h₂ (i j : ι) : D j * D i * δ i j =
      δ i j * D i * D j + (dδ j i j * D i + dδ i i j * D j) + ddδ j i i j := by
    calc
      D j * D i * δ i j = D j * (δ i j * D i + dδ i i j) := by
        rw [mul_assoc, sub_eq_iff_eq_add.mp (hδ i i j), add_comm (dδ i i j)]
      _ = (δ i j * D j + dδ j i j) * D i +
          (dδ i i j * D j + ddδ j i i j) := by
        rw [mul_add, ← mul_assoc, sub_eq_iff_eq_add.mp (hδ j i j),
          sub_eq_iff_eq_add.mp (hδ' j i i j)]
        rw [add_comm (dδ j i j), add_comm (ddδ j i i j)]
      _ = δ i j * D i * D j + (dδ j i j * D i + dδ i i j * D j) + ddδ j i i j := by
        rw [add_mul, mul_assoc (δ i j), (hD j i).eq, ← mul_assoc]
        abel
  simp only [coframePerturbationTranspose, h₂,
    fun j => sub_eq_iff_eq_add.mp (hβ j j), Finset.sum_add_distrib]
  abel

#print axioms coframePerturbation_adjoint_pairing
#print axioms coframePerturbationTranspose_expand

end PLaplaceGenus.Wolff
