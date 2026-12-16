import WolffInverseSheetAreaRestriction
import WolffLpRestriction
import WolffChartSobolevGraph

noncomputable section

open Filter Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]

/-- Exact area on an inverse sheet gives a contractive physical L² read
on each of its open Euclidean subwindows. -/
theorem exists_inverseSheet_chartReadL
    (μ : Measure M) (e : OpenPartialHomeomorph M E)
    (hArea : Measure.map e.symm ((volume : Measure E).restrict e.target) = μ.restrict e.source)
    {O : Opens E} (hO : (O : Set E) ⊆ e.target) :
    ∃ J : Lp ℝ 2 μ →L[ℝ] ChartValue O,
      (∀ f, ‖J f‖ ≤ ‖f‖) ∧
      ∀ f, (J f : E → ℝ) =ᵐ[(volume : Measure E).restrict O] (f : M → ℝ) ∘ e.symm := by
  let P := e.symm '' (O : Set E)
  let r := developingBranchRead e
  have hAER : r =ᵐ[(volume : Measure E).restrict O] e.symm := by
    filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with x hx
    exact developingBranchRead_eq e (hO hx)
  have hMP : MeasurePreserving r ((volume : Measure E).restrict O) (μ.restrict P) :=
    ⟨measurable_developingBranchRead e,
      (Measure.map_congr hAER).trans (map_inverseSheet_area_restrict μ e hArea hO)⟩
  let R : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict P) := lpMeasureRestrictionL Measure.restrict_le_self
  let A : Lp ℝ 2 (μ.restrict P) →ₗᵢ[ℝ] ChartValue O :=
    Lp.compMeasurePreservingₗᵢ ℝ r hMP
  let J := A.toContinuousLinearMap.comp R
  refine ⟨J,fun f => ?_,fun f => ?_⟩
  · change ‖A (R f)‖ ≤ ‖f‖
    rw [LinearIsometry.norm_map]
    exact lpMeasureRestrictionL_norm_apply_le Measure.restrict_le_self f
  · change (A (R f) : E → ℝ) =ᵐ[_] _
    have hR := lpMeasureRestrictionL_apply_ae (show μ.restrict P ≤ μ from Measure.restrict_le_self) f
    exact (Lp.coeFn_compMeasurePreserving (R f) hMP).trans
      ((hMP.quasiMeasurePreserving.ae_eq_comp hR).trans (hAER.fun_comp (f : M → ℝ)))

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_inverseSheet_chartReadL
