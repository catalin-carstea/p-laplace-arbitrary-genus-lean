import WolffPhysicalRightInverseTestAdapter

noncomputable section

open MeasureTheory TopologicalSpace TauCeti

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The semiclassical bound of the restricted H⁴ inverse persists in the
normalized graph norm used by the contraction. -/
theorem physicalRightInverse_normalized_bound_of_measures
    {M ι : Type*} [MeasurableSpace M] [Fintype ι] {μ ν : Measure M} {Ω V : ι → Opens E}
    {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}
    {K : ∀ i, Lp ℝ 2 ν →L[ℝ] ChartValue (V i)}
    (R₄ : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph V 4 K)
    {h C : ℝ} (hh : 0 < h)
    (hR : ∀ F, Real.sqrt (chartSobolevGraphNormSq h (R₄ F)) ≤
      (C / h) * Real.sqrt (chartSobolevGraphNormSq h F)) :
    ∀ F, normalizedSurfaceGraphNorm h (R₄ F) ≤ (C / h) * normalizedSurfaceGraphNorm h F := by
  intro F
  unfold normalizedSurfaceGraphNorm
  calc
    _ ≤ h⁻¹ * ((C / h) * Real.sqrt (chartSobolevGraphNormSq h F)) :=
      mul_le_mul_of_nonneg_left (hR F) (inv_nonneg.mpr hh.le)
    _ = _ := by ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.physicalRightInverse_normalized_bound_of_measures
