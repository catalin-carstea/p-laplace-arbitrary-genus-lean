import GNRungeBasic

/-!
# `RungeOn` as density and closure

* `const_mem_holRestrict`: restricted constants lie in `holRestrict Jf K`.
* `rungeOn_iff`: `RungeOn` unfolds to density of `holRestrict Jf K`.
* `rungeOn_iff_topologicalClosure_eq_top`: equivalently its topological closure is `⊤`.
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

theorem const_mem_holRestrict (K : Set X) [CompactSpace K] (c : ℂ) :
    ContinuousMap.const K c ∈ holRestrict Jf K :=
  ⟨fun _ => c, isHolomorphicFun_const c, fun _ => rfl⟩

theorem rungeOn_iff (K : Set X) [CompactSpace K] :
    RungeOn Jf K ↔ Dense (holRestrict Jf K : Set C(K, ℂ)) :=
  Iff.rfl

theorem rungeOn_iff_topologicalClosure_eq_top (K : Set X) [CompactSpace K] :
    RungeOn Jf K ↔ (holRestrict Jf K).topologicalClosure = ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.const_mem_holRestrict
#print axioms PLaplaceGenus.GNIntegrate.rungeOn_iff
#print axioms PLaplaceGenus.GNIntegrate.rungeOn_iff_topologicalClosure_eq_top
