import WolffChartSobolevGraph

noncomputable section

open Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Squared semiclassical graph norm, including the single physical L²
reading and the finite sum of weighted chart-derivative norms. -/
def chartSobolevGraphNormSq (h : ℝ) {Ω : ι → Opens E} {k : ℕ}
    {J : ∀ i, V →L[ℝ] ChartValue (Ω i)}
    (f : ChartSobolevGraph Ω k J) : ℝ :=
  ‖f.val.1‖ ^ 2 + ∑ i, semiclassicalWkpNormSq h k (f.val.2 i)

end PLaplaceGenus.Wolff
