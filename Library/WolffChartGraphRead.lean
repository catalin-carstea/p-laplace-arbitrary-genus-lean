import WolffChartSobolevGraphNorm

noncomputable section

open MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {ι V : Type*} [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : ι → Opens E} {k : ℕ} {J : ∀ i, V →L[ℝ] ChartValue (Ω i)}

/-- Read one Sobolev chart section from the compatible graph. -/
def chartSobolevGraphReadL (i : ι) :
    ChartSobolevGraph Ω k J →L[ℝ] AffineSobolevSpace (Ω i) k :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ V (ChartSobolevProduct Ω k)).comp
      (ChartSobolevGraph Ω k J).subtypeL)

omit [Fintype ι] in
theorem chartSobolevGraphReadL_value (i : ι) (f : ChartSobolevGraph Ω k J) :
    Wkp.value k (chartSobolevGraphReadL (J := J) (k := k) i f) = J i f.val.1 :=
  mem_chartSobolevGraph_iff.mp f.prop i

theorem chartSobolevGraphReadL_semiclassical_le (h : ℝ) (i : ι) (f : ChartSobolevGraph Ω k J) :
    semiclassicalWkpNormSq h k (chartSobolevGraphReadL (J := J) (k := k) i f) ≤ chartSobolevGraphNormSq h f := by
  classical
  change semiclassicalWkpNormSq h k (f.val.2 i) ≤
    ‖f.val.1‖ ^ 2 + ∑ j, semiclassicalWkpNormSq h k (f.val.2 j)
  have hSingle :
      semiclassicalWkpNormSq h k (f.val.2 i) ≤ ∑ j, semiclassicalWkpNormSq h k (f.val.2 j) :=
    Finset.single_le_sum (f := fun j => semiclassicalWkpNormSq h k (f.val.2 j))
      (fun j _ => semiclassicalWkpNormSq_nonneg h k (f.val.2 j)) (Finset.mem_univ i)
  exact hSingle.trans (le_add_of_nonneg_left (sq_nonneg _))

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.chartSobolevGraphReadL_value
#print axioms PLaplaceGenus.Wolff.chartSobolevGraphReadL_semiclassical_le
