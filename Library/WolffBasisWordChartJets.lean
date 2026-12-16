import WolffFiniteNonlinearSchauderConsumer
import WolffBasisWordIteratedDeriv

noncomputable section

open Filter Function Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- A finite collection of basis-direction derivative reads of orders
strictly below n. -/
abbrev BasisWordJets (F : Type*) (n : ℕ) := (j : Fin n) → (Fin j.val → Fin 2) → F

def basisWordJetsRead {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (f : E → F) (x : E) : BasisWordJets F n :=
  fun _ i => basisWordDerivative i f x

theorem contDiffOn_basisWordJetsRead {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Opens E} {f : E → F} (n m : ℕ)
    (hf : ContDiffOn ℝ (n - 1 + m : ℕ) f Ω) :
    ContDiffOn ℝ (m : ℕ∞ω) (basisWordJetsRead n f) Ω := by
  apply contDiffOn_pi.mpr
  intro j
  apply contDiffOn_pi.mpr
  intro i
  have hj : ((j.val + m : ℕ) : ℕ∞ω) ≤ ((n - 1 + m : ℕ) : ℕ∞ω) := by
    exact_mod_cast (show j.val + m ≤ n - 1 + m by have := j.isLt; omega)
  exact contDiffOn_directionalWordRead ((List.ofFn i).map b) m
    (by simpa only [List.length_map, List.length_ofFn] using hf.of_le hj)

theorem iteratedFDeriv_apply_basisWord
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Opens E} {f : E → F} {j : ℕ} (hf : ContDiffOn ℝ (j : ℕ∞ω) f Ω)
    (i : Fin j → Fin 2) {x : E} (hx : x ∈ Ω) :
    iteratedFDeriv ℝ j f x (b ∘ i) = basisWordDerivative i f x := by
  simpa only [basisWordDerivative, List.map_ofFn] using
    iteratedFDeriv_apply_eq_directionalWordRead hf (b ∘ i) hx

theorem basisWordDerivative_gradient_eq
    {Ω : Opens E} {u : E → ℝ} {j : ℕ} (hu : ContDiffOn ℝ (j + 1 : ℕ) u Ω)
    (i : Fin j → Fin 2) {x : E} (hx : x ∈ Ω) :
    basisWordDerivative i (∇ u) x =
      ∑ t : Fin 2, basisWordDerivative (Fin.cons t i) u x • b t := by
  let J := basisWordDerivative i u
  have hEq : basisWordDerivative i (∇ u) x = ∇ J x := by
    exact directionalWordRead_gradient_eq ((List.ofFn i).map b)
      (by simpa using hu) hx
  rw [hEq]
  conv_lhs => rw [← (b).sum_repr (∇ J x)]
  simp only [(b).repr_apply_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [real_inner_comm, inner_gradient_left]
  simp only [basisWordDerivative, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    List.map_cons, directionalWordRead, J]

#print axioms contDiffOn_basisWordJetsRead
#print axioms iteratedFDeriv_apply_basisWord
#print axioms basisWordDerivative_gradient_eq
end PLaplaceGenus.Wolff
