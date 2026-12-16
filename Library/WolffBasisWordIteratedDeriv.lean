import WolffFiniteDirectionalJet
import Mathlib.Analysis.Calculus.ContDiff.Comp

noncomputable section

open Filter Function Set TopologicalSpace
open scoped ContDiff

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The weak-test directional word and the ordered arguments of
Mathlib's iterated derivative have the same read on an open chart. -/
theorem iteratedFDeriv_apply_eq_directionalWordRead
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Opens E} {u : E → F} {k : ℕ} (hu : ContDiffOn ℝ (k : ℕ∞ω) u W)
    (v : Fin k → E) :
    EqOn (fun x => iteratedFDeriv ℝ k u x v) (directionalWordRead (List.ofFn v) u) W := by
  induction k with
  | zero =>
    intro x hx
    change iteratedFDeriv ℝ 0 u x v = _
    rw [iteratedFDeriv_zero_apply, List.ofFn_zero, directionalWordRead]
  | succ k ih =>
    have hu₀ : ContDiffOn ℝ (k : ℕ∞ω) u W := hu.of_le (by simp)
    intro x hx
    have hu₁ : ContDiffAt ℝ (k + 1 : ℕ) u x := (hu x hx).contDiffAt (W.isOpen.mem_nhds hx)
    have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ k u) x :=
      (hu₁.iteratedFDeriv_right (m := 1) (by simp [add_comm])).differentiableAt (by decide)
    have hE := (ih hu₀ (Fin.tail v)).eventuallyEq_of_mem (W.isOpen.mem_nhds hx)
    change iteratedFDeriv ℝ (k + 1) u x v = _
    rw [hD.iteratedFDeriv_succ_apply_left', hE.fderiv_eq, List.ofFn_succ, directionalWordRead]
    rfl

#print axioms iteratedFDeriv_apply_eq_directionalWordRead
end PLaplaceGenus.Wolff
