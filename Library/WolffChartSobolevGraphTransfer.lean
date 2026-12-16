import WolffChartSobolevGraphNorm

noncomputable section

open TopologicalSpace TauCeti
open scoped BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {ι V W : Type*} [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Ω : ι → Opens E} {k : ℕ}
  {J : ∀ i, V →L[ℝ] ChartValue (Ω i)} {J' : ∀ i, W →L[ℝ] ChartValue (Ω i)}

/-- Change the physical reading without changing any chart representative
or weak derivative. Compatibility is the commutation of chart reads. -/
def chartSobolevGraphTransfer (T : V →L[ℝ] W) (hT : ∀ i u, J' i (T u) = J i u) :
    ChartSobolevGraph Ω k J →L[ℝ] ChartSobolevGraph Ω k J' := by
  let G := ChartSobolevProduct Ω k
  let S := (ChartSobolevGraph Ω k J).subtypeL
  let L : ChartSobolevGraph Ω k J →L[ℝ] W × G :=
    ((T.comp (ContinuousLinearMap.fst ℝ V G)).prod (ContinuousLinearMap.snd ℝ V G)).comp S
  have hL (z : ChartSobolevGraph Ω k J) : L z ∈ ChartSobolevGraph Ω k J' := by
    apply mem_chartSobolevGraph_iff.mpr
    intro i
    exact ((mem_chartSobolevGraph_iff.mp z.property) i).trans (hT i z.val.1).symm
  exact L.codRestrict _ hL

omit [Fintype ι] in
theorem chartSobolevGraphTransfer_apply (T : V →L[ℝ] W)
    (hT : ∀ i u, J' i (T u) = J i u) (z : ChartSobolevGraph Ω k J) :
    (chartSobolevGraphTransfer T hT z).val = (T z.val.1, z.val.2) := rfl

/-- A bound on the physical change of reading transfers to the single
physical L² term plus the unchanged sum of chart energies. -/
theorem chartSobolevGraphTransfer_normSq_le (T : V →L[ℝ] W)
    (hT : ∀ i u, J' i (T u) = J i u) {K : ℝ} (hK : 1 ≤ K)
    (hbound : ∀ u, ‖T u‖ ≤ K * ‖u‖) (h : ℝ) (z : ChartSobolevGraph Ω k J) :
    chartSobolevGraphNormSq h (chartSobolevGraphTransfer T hT z) ≤
      K^2 * chartSobolevGraphNormSq h z := by
  let s := ∑ i, semiclassicalWkpNormSq h k (z.val.2 i)
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => semiclassicalWkpNormSq_nonneg h k (z.val.2 i)
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hK₂ : 1 ≤ K^2 := by nlinarith [sq_nonneg (K - 1)]
  have hl := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK₀ (norm_nonneg z.val.1))).mpr
    (hbound z.val.1)
  change ‖T z.val.1‖ ^ 2 + s ≤ K^2 * (‖z.val.1‖ ^ 2 + s)
  calc
    _ ≤ (K * ‖z.val.1‖)^2 + K^2 * s :=
      add_le_add hl (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK₂ hs)
    _ = _ := by ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.chartSobolevGraphTransfer
#print axioms PLaplaceGenus.Wolff.chartSobolevGraphTransfer_normSq_le
