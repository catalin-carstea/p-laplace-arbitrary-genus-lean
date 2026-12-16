import WolffSurfaceRemainderGraphBound

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem semiclassicalGraphNormSq_zero {O : Opens E} (h : ℝ) (k : ℕ) :
    semiclassicalWkpNormSq h k (0 : AffineSobolevSpace O k) = 0 := by
  let z : AffineSobolevSpace O k := 0
  have hz : (0 : ℝ) • z = (0 : AffineSobolevSpace O k) := zero_smul ℝ z
  have hv := congrArg (semiclassicalWkpNormSq h k) hz
  have hs := semiclassicalWkpNormSq_smul h 0 k z
  exact hv.symm.trans (hs.trans (by ring))

theorem normalizedSurfaceGraphNorm_zero
    {M ι : Type*} [MeasurableSpace M] [Fintype ι] {μ : Measure M}
    {Ω : ι → Opens E} {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}
    (h : ℝ) (k : ℕ) :
    normalizedSurfaceGraphNorm h (0 : ChartSobolevGraph Ω k J) = 0 := by
  have hSq : chartSobolevGraphNormSq h (0 : ChartSobolevGraph Ω k J) = 0 := by
    change ‖(0 : Lp ℝ 2 μ)‖ ^ 2 + ∑ i, semiclassicalWkpNormSq h k (0 : AffineSobolevSpace (Ω i) k) = 0
    simp [semiclassicalGraphNormSq_zero]
  simp only [normalizedSurfaceGraphNorm, hSq, Real.sqrt_zero, mul_zero]

#print axioms normalizedSurfaceGraphNorm_zero
end PLaplaceGenus.Wolff
