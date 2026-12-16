import GNRungeAlgebra

/-!
# Exponentials of holomorphic functions are holomorphic

* `IsHolomorphicFun.cexp`.
-/

noncomputable section
open Set Function Filter Topology TauCeti
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace EM X]
  {Jf : X → EM →L[ℝ] EM}

theorem IsHolomorphicFun.cexp {h : X → ℂ} (hh : IsHolomorphicFun Jf h) :
    IsHolomorphicFun Jf (fun x => Complex.exp (h x)) := by
  refine ⟨(Complex.contDiff_exp (𝕜 := ℝ)).comp_contMDiff hh.1, fun q v => ?_⟩
  have d : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) h q := (hh.1 q).mdifferentiableAt (by simp)
  rw [cDeriv_exp_comp d, cDeriv_exp_comp d, hh.2]
  ring

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.IsHolomorphicFun.cexp
