import GNRungeExp

/-!
# Powers, constant multiples and negatives of holomorphic functions
-/

noncomputable section
open Set Function Filter Topology TauCeti
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)

namespace PLaplaceGenus.GNIntegrate

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace EM X]
  {Jf : X → EM →L[ℝ] EM}

theorem IsHolomorphicFun.pow {h : X → ℂ} (hh : IsHolomorphicFun Jf h) (n : ℕ) :
    IsHolomorphicFun Jf (h ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isHolomorphicFun_const (Jf := Jf) (1 : ℂ)
  | succ n ih => rw [pow_succ]; exact ih.mul hh

theorem IsHolomorphicFun.const_mul {h : X → ℂ} (hh : IsHolomorphicFun Jf h) (c : ℂ) :
    IsHolomorphicFun Jf (fun x => c * h x) :=
  (isHolomorphicFun_const (Jf := Jf) c).mul hh

theorem IsHolomorphicFun.neg {h : X → ℂ} (hh : IsHolomorphicFun Jf h) :
    IsHolomorphicFun Jf (-h) := by
  have := hh.const_mul (-1)
  convert this using 1
  funext x; simp

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.IsHolomorphicFun.pow
#print axioms PLaplaceGenus.GNIntegrate.IsHolomorphicFun.const_mul
#print axioms PLaplaceGenus.GNIntegrate.IsHolomorphicFun.neg
