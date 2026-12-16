import ReconstructionSchauderG2Glue1

/-!
# Reconstruction, premise G2: algebra of the contraction and uniform constants

* linearity of `contractEllipticJet` in the jet;
* `rb_contract_RBHolderC`: `x ↦ contractEllipticJet (A x) (M x)` is `C^{k,γ}` when the entries of
  `A` and the jet `M` are;
* `rb_entries_constants`: common Hölder constants for the entries of a `C^{1,γ}` matrix field;
* `rb_RBHolderC_rbSym`: the entries of the symmetrised field are `C^{k,γ}`.
-/

noncomputable section

open Set Filter Metric Matrix
open scoped NNReal Topology ContDiff

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem rb_contract_add (A : Mat₂) (M N : E →L[ℝ] E →L[ℝ] ℝ) :
    contractEllipticJet A (M + N) = contractEllipticJet A M + contractEllipticJet A N := by
  simp only [contractEllipticJet, Fin.sum_univ_two, add_apply]
  ring

theorem rb_contract_sub (A : Mat₂) (M N : E →L[ℝ] E →L[ℝ] ℝ) :
    contractEllipticJet A (M - N) = contractEllipticJet A M - contractEllipticJet A N := by
  simp only [contractEllipticJet, Fin.sum_univ_two, sub_apply]
  ring

theorem rb_contract_smul (A : Mat₂) (c : ℝ) (M : E →L[ℝ] E →L[ℝ] ℝ) :
    contractEllipticJet A (c • M) = c * contractEllipticJet A M := by
  simp only [contractEllipticJet, Fin.sum_univ_two, smul_apply, smul_eq_mul]
  ring

theorem rb_contract_zero (A : Mat₂) :
    contractEllipticJet A (0 : E →L[ℝ] E →L[ℝ] ℝ) = 0 := by
  simp [contractEllipticJet]

/-- The contraction of a `C^{k,γ}` matrix field with a `C^{k,γ}` jet is `C^{k,γ}`. -/
theorem rb_contract_RBHolderC {γ : ℝ≥0} {S : Set E} (hSu : UniqueDiffOn ℝ S) (hSc : Convex ℝ S)
    {D : ℝ≥0} (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (hγ1 : γ ≤ 1) {k : ℕ} {A : E → Mat₂}
    {M : E → E →L[ℝ] E →L[ℝ] ℝ} (hA : ∀ i j, RBHolderC γ S k ℝ (fun x => A x i j))
    (hM : RBHolderC γ S k (E →L[ℝ] E →L[ℝ] ℝ) M) :
    RBHolderC γ S k ℝ (fun x => contractEllipticJet (A x) (M x)) := by
  have hMij : ∀ i j : Fin 2, RBHolderC γ S k ℝ
      (fun x => M x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    intro i j
    have hL := RBHolderC.clm hSu (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ)))
      (RBHolderC.clm hSu (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ)
        (EuclideanSpace.single i (1 : ℝ))) hM)
    exact hL
  have hP : ∀ i j : Fin 2, RBHolderC γ S k ℝ
      (fun x => A x i j * M x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
    fun i j => RBHolderC.bilinear hSu hSc hD hγ1 (ContinuousLinearMap.mul ℝ ℝ) (hA i j) (hMij i j)
  have h := ((hP 0 0).add hSu (hP 0 1)).add hSu ((hP 1 0).add hSu (hP 1 1))
  refine h.congr fun x _ => ?_
  simp only [contractEllipticJet, Fin.sum_univ_two]

/-- Common constants for the entries of a `C^{1,γ}` matrix field. -/
theorem rb_entries_constants {γ : ℝ≥0} {S : Set E} (hSc : Convex ℝ S) {D : ℝ≥0}
    (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (hγ1 : γ ≤ 1) {A : E → Mat₂}
    (hA : ∀ i j, RBHolderC γ S 1 ℝ (fun x => A x i j)) :
    ∃ Ka Ka1 Ma1 : ℝ≥0, ∀ i j, HolderOnWith Ka γ (fun x => A x i j) S ∧
      (∀ x ∈ S, HasFDerivWithinAt (fun y => A y i j)
        (fderivWithin ℝ (fun y => A y i j) S x) S x) ∧
      HolderOnWith Ka1 γ (fderivWithin ℝ (fun y => A y i j) S) S ∧
      ∀ x ∈ S, ‖fderivWithin ℝ (fun y => A y i j) S x‖ ≤ Ma1 := by
  have h0 : ∀ i j, ∃ K : ℝ≥0, HolderOnWith K γ (fun x => A x i j) S := fun i j =>
    ((hA i j).succ hSc hD hγ1).2
  have h1 : ∀ i j, ∃ K : ℝ≥0, HolderOnWith K γ (fderivWithin ℝ (fun y => A y i j) S) S :=
    fun i j => (hA i j).2.2.2
  have h2 : ∀ i j, ∃ M : ℝ≥0, ∀ x ∈ S, ‖fderivWithin ℝ (fun y => A y i j) S x‖ ≤ M :=
    fun i j => RBHolderC.bdd_nnreal (k := 0) (hA i j).2.2
  choose K0 hK0 using h0
  choose K1 hK1 using h1
  choose M1 hM1 using h2
  refine ⟨∑ i, ∑ j, K0 i j, ∑ i, ∑ j, K1 i j, ∑ i, ∑ j, M1 i j, fun i j => ⟨?_, ?_, ?_, ?_⟩⟩
  · refine rb_holder_const_mono (hK0 i j) ?_
    have : K0 i j ≤ ∑ i, ∑ j, K0 i j :=
      (Finset.single_le_sum (f := fun j => K0 i j) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, K0 i j) (fun _ _ => zero_le)
          (Finset.mem_univ i))
    exact_mod_cast this
  · exact fun x hx => ((hA i j).2.1 x hx).hasFDerivWithinAt
  · refine rb_holder_const_mono (hK1 i j) ?_
    have : K1 i j ≤ ∑ i, ∑ j, K1 i j :=
      (Finset.single_le_sum (f := fun j => K1 i j) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, K1 i j) (fun _ _ => zero_le)
          (Finset.mem_univ i))
    exact_mod_cast this
  · intro x hx
    refine (hM1 i j x hx).trans ?_
    have : M1 i j ≤ ∑ i, ∑ j, M1 i j :=
      (Finset.single_le_sum (f := fun j => M1 i j) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, M1 i j) (fun _ _ => zero_le)
          (Finset.mem_univ i))
    exact_mod_cast this

/-- The entries of the symmetrised field are `C^{k,γ}`. -/
theorem rb_RBHolderC_rbSym {γ : ℝ≥0} {S : Set E} (hSu : UniqueDiffOn ℝ S) {k : ℕ}
    {A : E → Mat₂} (hA : ∀ i j, RBHolderC γ S k ℝ (fun x => A x i j)) :
    ∀ i j, RBHolderC γ S k ℝ (fun x => rbSym (A x) i j) := by
  intro i j
  have h := ((hA i j).add hSu (hA j i)).clm hSu ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  refine h.congr fun x _ => ?_
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, rbSym]
  ring

end PLaplaceGenus

#print axioms PLaplaceGenus.rb_contract_add
#print axioms PLaplaceGenus.rb_contract_sub
#print axioms PLaplaceGenus.rb_contract_smul
#print axioms PLaplaceGenus.rb_contract_zero
#print axioms PLaplaceGenus.rb_contract_RBHolderC
#print axioms PLaplaceGenus.rb_entries_constants
#print axioms PLaplaceGenus.rb_RBHolderC_rbSym
