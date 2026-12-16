import ChartDiskRetraction
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

noncomputable section

open Set CategoryTheory
open scoped ContinuousMap

namespace PLaplaceGenus.PeriodTopology.ChartDisk

variable {X : Type*} [TopologicalSpace X] [T2Space X] {p : X} {V : Set X}
variable (D : ChartDisk p V)

/-- The core is homotopy equivalent to the actual punctured surface,
using the geometric inclusion and radial retraction. -/
def coreHomotopyEquiv : ↑({p}ᶜ : Set X) ≃ₕ D.core where
  toFun := D.retractCore
  invFun := D.includeCore
  left_inv := ⟨D.coreHomotopy.toHomotopy.symm⟩
  right_inv := by
    rw [D.retractCore_includeCore]

/-- The actual compact core models the fundamental groupoid of the
punctured surface. -/
def coreFundamentalGroupoidEquiv :
    FundamentalGroupoid ↑({p}ᶜ : Set X) ≌ FundamentalGroupoid D.core :=
  FundamentalGroupoidFunctor.equivOfHomotopyEquiv D.coreHomotopyEquiv

end PLaplaceGenus.PeriodTopology.ChartDisk

#print axioms PLaplaceGenus.PeriodTopology.ChartDisk.coreFundamentalGroupoidEquiv
