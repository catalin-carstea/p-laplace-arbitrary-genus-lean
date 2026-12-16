module

public import TauCeti.Analysis.Sobolev.Wkp.Basic

public section

noncomputable section
open MeasureTheory TopologicalSpace TauCeti

namespace PLaplaceGenus.Wolff

/-- The canonical planar scalar weak Sobolev graph used in the affine
transport and chart operators. -/
abbrev ChartH (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :=
  Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) Ω 2 k

end PLaplaceGenus.Wolff
