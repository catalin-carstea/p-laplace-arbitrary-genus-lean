import WolffPhysicalDisplacement

noncomputable section

open Function TopologicalSpace
open scoped BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The physical weighted flux is the difference of its two nonlinear
remainders, so three perturbations satisfy the difference identity. -/
theorem physicalWeightedFluxDifference_sub {Ω : Opens E} (h p : ℝ) (a : E → E)
    (c P G : (Fin 2 × Fin 2) → E → ℝ) (r s t : ChartH Ω 4) (i : Fin 2) (x : E) :
    physicalWeightedFluxDifference h p a c P G r t i x -
      physicalWeightedFluxDifference h p a c P G s t i x =
      physicalWeightedFluxDifference h p a c P G r s i x := by
  unfold physicalWeightedFluxDifference
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  ring

#print axioms physicalWeightedFluxDifference_sub
end PLaplaceGenus.Wolff
