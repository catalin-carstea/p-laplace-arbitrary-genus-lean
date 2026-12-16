import GNHolomorphicOps

/-!
# Polynomial expressions in a holomorphic function are holomorphic
-/

noncomputable section
open TauCeti

local notation "EM" => EuclideanSpace ℝ (Fin 2)

namespace PLaplaceGenus.GNIntegrate

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace EM X]
  {Jf : X → EM →L[ℝ] EM}

theorem IsHolomorphicFun.polynomial_eval {h : X → ℂ} (P : Polynomial ℂ)
    (hh : IsHolomorphicFun Jf h) : IsHolomorphicFun Jf (fun x => P.eval (h x)) := by
  induction P using Polynomial.induction_on with
  | C a => simpa using isHolomorphicFun_const (Jf := Jf) a
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial n a _ =>
    have := (hh.pow (n + 1)).const_mul a
    simpa [Polynomial.eval_monomial] using this

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.IsHolomorphicFun.polynomial_eval
