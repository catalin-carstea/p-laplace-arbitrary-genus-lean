import MathlibOnly.BoundaryTrace
import FractionalTraceGraph

open MeasureTheory
open scoped ENNReal

namespace PLaplaceGenus.MathlibOnly

/-- The actual pair of functions in the two trace graphs is identical. -/
theorem isTracePair_iff {p : ℝ≥0∞} (D : TracePair p) :
    IsTracePair D ↔ D ∈ PLaplaceGenus.fractionalTraceGraph p :=
  Iff.rfl

end PLaplaceGenus.MathlibOnly
