import WolffPhysicalDisplacement
import WolffGlobalScaledDivergence

noncomputable section
set_option maxHeartbeats 1300000
open MeasureTheory Filter Function Set TopologicalSpace TauCeti
open scoped ENNReal ContDiff BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Bounds for the normalized background on a rescaled chart. -/
structure ChartRadialBackground (Ω : Opens E) (a : E → E) (A : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  range_first : ∀ x ∈ Ω,
    (1 / 2 : ℝ) ≤ ‖a x‖ ∧ ‖a x‖ ≤ 2 ∧ ‖iteratedFDeriv ℝ 1 a x‖ ≤ A
  high : ∀ n ∈ ({2,3} : Set ℕ),
    MemLp (iteratedFDeriv ℝ n a) 2 ((volume : Measure E).restrict Ω) ∧
      lpNorm (iteratedFDeriv ℝ n a) 2 ((volume : Measure E).restrict Ω) ≤ A

/-- The actual physical coefficient functions and their rescaled multiplier
operators. Each pointwise identification uses the same affine map as the
Sobolev pullback. -/
structure WolffRemainderChartCoefficients {Ω : Opens E} {h : ℝ}
    {ι : Type*} [Fintype ι] (Q : WolffAffineRemainderCover Ω h ι)
    (frame3 transpose weight frame2 divide : ℝ)
    (c P G : (Fin 2 × Fin 2) → E → ℝ) (q : E → ℝ) where
  forInput : ∀ i, ChartMultipliers (Q.rescaled i) 3 (Fin 2 × Fin 2) frame3
  forTranspose : ∀ i, ChartMultipliers (Q.rescaled i) 3 (Fin 2 × Fin 2) transpose
  forWeight : ∀ i, ChartMultipliers (Q.rescaled i) 3 (Fin 2 × Fin 2) weight
  forDivergence : ∀ i, ChartMultipliers (Q.rescaled i) 2 (Fin 2 × Fin 2) frame2
  forDivide : ∀ i, ChartMultipliers (Q.rescaled i) 2 Unit divide
  readInput : ∀ i j x, (forInput i).coefficient j x = c j (affineDilation (Q.center i) h x)
  readTranspose : ∀ i j x, (forTranspose i).coefficient j x = P j (affineDilation (Q.center i) h x)
  readWeight : ∀ i j x, (forWeight i).coefficient j x = G j (affineDilation (Q.center i) h x)
  readDivergence : ∀ i j x, (forDivergence i).coefficient j x = c j (affineDilation (Q.center i) h x)
  readDivide : ∀ i x, (forDivide i).coefficient () x = q (affineDilation (Q.center i) h x)

end PLaplaceGenus.Wolff
