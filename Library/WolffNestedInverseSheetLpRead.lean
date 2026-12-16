import WolffInverseSheetLpRead
import WolffDevelopingWindowAtlas

noncomputable section

open Filter Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]

/-- Two nested inverse-sheet windows read the same physical L² field on
the ambient solving subdomain, and both reads are contractive. -/
theorem exists_nestedInverseSheet_chartReadL
    (μ : Measure M) (e : OpenPartialHomeomorph M E)
    (hArea : Measure.map e.symm ((volume : Measure E).restrict e.target) = μ.restrict e.source)
    {D : Set M} (hD : e.source ⊆ D)
    {Ω U : Opens E} (hΩU : Ω ≤ U) (hU : (U : Set E) ⊆ e.target) :
    ∃ (J : Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue Ω)
      (J₀ : Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue U),
      (∀ f, ‖J f‖ ≤ ‖f‖) ∧ (∀ f, ‖J₀ f‖ ≤ ‖f‖) ∧
      (∀ f, (J f : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] (f : M → ℝ) ∘ e.symm) ∧
      (∀ f, (J₀ f : E → ℝ) =ᵐ[(volume : Measure E).restrict U] (f : M → ℝ) ∘ e.symm) ∧
      ∀ f, (J f : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] (J₀ f : E → ℝ) := by
  have hArea' : Measure.map e.symm ((volume : Measure E).restrict e.target) =
      (μ.restrict D).restrict e.source := by
    rw [Measure.restrict_restrict e.open_source.measurableSet,inter_eq_left.mpr hD]
    exact hArea
  obtain ⟨J,hJ,hJae⟩ := exists_inverseSheet_chartReadL (μ.restrict D) e hArea'
    (fun q hq => hU (hΩU hq))
  obtain ⟨J₀,hJ₀,hJ₀ae⟩ := exists_inverseSheet_chartReadL (μ.restrict D) e hArea' hU
  refine ⟨J,J₀,hJ,hJ₀,hJae,hJ₀ae,fun f => ?_⟩
  have hSub : (volume : Measure E).restrict Ω ≤ (volume : Measure E).restrict U :=
    Measure.restrict_mono_set _ hΩU
  exact (hJae f).trans (((hJ₀ae f).filter_mono (ae_mono hSub)).symm)

/-- Read an ambient L² field in a window whose physical image lies
in the domain of the field. The full inverse sheet can extend farther. -/
theorem exists_nestedInverseSheet_chartReadL_of_window
    (μ : Measure M) (e : OpenPartialHomeomorph M E)
    (hArea : Measure.map e.symm ((volume : Measure E).restrict e.target) = μ.restrict e.source)
    {D : Set M} {Ω U : Opens E} (hΩU : Ω ≤ U) (hU : (U : Set E) ⊆ e.target)
    (hUD : e.symm '' (U : Set E) ⊆ D) :
    ∃ (J : Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue Ω)
      (J₀ : Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue U),
      (∀ f, ‖J f‖ ≤ ‖f‖) ∧ (∀ f, ‖J₀ f‖ ≤ ‖f‖) ∧
      (∀ f, (J f : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] (f : M → ℝ) ∘ e.symm) ∧
      (∀ f, (J₀ f : E → ℝ) =ᵐ[(volume : Measure E).restrict U] (f : M → ℝ) ∘ e.symm) ∧
      ∀ f, (J f : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] (J₀ f : E → ℝ) := by
  let e' := developingWindowBranch e U
  have hT : e'.target = U := developingWindowBranch_target e U hU
  have hS : e'.source = e.symm '' (U : Set E) := developingWindowBranch_source e U hU
  have hArea' := map_developingWindowBranch e U hU hArea
  exact exists_nestedInverseSheet_chartReadL μ e' hArea'
    (hS.symm ▸ hUD) hΩU (hT.symm ▸ Subset.rfl)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_nestedInverseSheet_chartReadL
#print axioms PLaplaceGenus.Wolff.exists_nestedInverseSheet_chartReadL_of_window
