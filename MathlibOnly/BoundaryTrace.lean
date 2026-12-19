module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PLaplaceGenus.MathlibOnly

/-- Lebesgue measure in boundary coordinates and positive increments. The first coordinate is
the increment and the second is the boundary point. -/
def incrementMeasure : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).restrict (Ioi 0)).prod volume

/-- The graph variables for a boundary function and its fractional difference quotient. -/
abbrev TracePair (p : ℝ≥0∞) :=
  Lp ℝ p (volume : Measure ℝ) × Lp ℝ p incrementMeasure

/-- The local Sobolev trace graph of order `1 - 1/p`. The second coordinate records the
difference quotient. Its `L^p` integral has the kernel `r^(-p)` for positive increments `r`. -/
def IsTracePair {p : ℝ≥0∞} (D : TracePair p) : Prop :=
  ∀ᵐ z ∂incrementMeasure, D.2 z = (D.1 (z.2 + z.1) - D.1 z.2) / z.1

end PLaplaceGenus.MathlibOnly
