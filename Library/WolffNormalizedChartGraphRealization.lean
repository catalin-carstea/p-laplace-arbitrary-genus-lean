import WolffChartSobolevGraphRealization
import WolffSurfaceRemainderGraphBound

noncomputable section

set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {ι M : Type*} [Fintype ι] [MeasurableSpace M] {μ : Measure M}
  {Ω : ι → Opens E} {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}

def normalizedChartGraphJet (h : ℝ) (k : ℕ) :
    ChartSobolevGraph Ω k J →L[ℝ] ChartGraphJetProduct Ω k (Lp ℝ 2 μ) :=
  h⁻¹ • weightedChartGraphJet h

theorem norm_normalizedChartGraphJet {h : ℝ} (hh : 0 < h) (k : ℕ)
    (u : ChartSobolevGraph Ω k J) :
    ‖normalizedChartGraphJet h k u‖ = normalizedSurfaceGraphNorm h u := by
  change ‖h⁻¹ • weightedChartGraphJet h u‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hh.le),
    normalizedSurfaceGraphNorm, ← norm_sq_weightedChartGraphJet hh.le,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

theorem antilipschitz_normalizedChartGraphJet {h : ℝ}
    (hh : 0 < h) (h₁ : h ≤ 1) (k : ℕ) :
    AntilipschitzWith ⟨h / h^k, by positivity⟩
      (normalizedChartGraphJet (Ω := Ω) (J := J) h k) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro u v
  let L := normalizedChartGraphJet (Ω := Ω) (J := J) h k
  change dist u v ≤ (h / h^k) * dist (L u) (L v)
  calc
    dist u v = ‖u-v‖ := by
      change dist u.val v.val = ‖u.val-v.val‖
      exact dist_eq_norm _ _
    _ ≤ (1 / h^k) * ‖weightedChartGraphJet h (u-v)‖ :=
      norm_le_weightedChartGraphJet hh h₁ (u-v)
    _ = (h / h^k) * ‖L (u-v)‖ := by
      change _ = (h / h^k) * ‖h⁻¹ • weightedChartGraphJet h (u-v)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ h⁻¹)]
      field_simp
    _ = _ := by
      have hs : L (u-v) = L u - L v := L.map_sub u v
      rw [dist_eq_norm (L u) (L v), hs]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.norm_normalizedChartGraphJet
#print axioms PLaplaceGenus.Wolff.antilipschitz_normalizedChartGraphJet
