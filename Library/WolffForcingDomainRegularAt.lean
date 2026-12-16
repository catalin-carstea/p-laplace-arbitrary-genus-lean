import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Sets.Opens

open Set TopologicalSpace
open scoped ContDiff

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A source point is either interior or has a local regular defining
function for its boundary. The sign is positive on the source domain. -/
def ForcingDomainRegularAt (Ω : Opens E) (q : E) : Prop :=
  q ∈ Ω ∨ ∃ (W : Opens E) (g : E → ℝ) (i : Fin 2),
    q ∈ W ∧ ContDiffOn ℝ ∞ g W ∧ g q = 0 ∧ fderiv ℝ g q (EuclideanSpace.basisFun (Fin 2) ℝ i) ≠ 0 ∧
    ∀ x ∈ W, x ∈ Ω ↔ 0 < g x

end PLaplaceGenus.Wolff
