import BoundaryChartPairGrowthContinuity
import TauCeti.Analysis.Sobolev.Wkp.Basic

open Filter Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Two square-integrable weak Sobolev gradient components give the
actual second-order Sobolev jet of the same potential. -/
theorem exists_Wkp_two_of_planar_gradient_components
    {Ω : Opens E} (u a b : W1p Vol Ω 2)
    (hA : (fun x => boundaryPairToChart (W1p.value a x) (W1p.value b x)) =ᵐ[
      (Vol).restrict (Ω : Set E)] W1p.gradient u) :
    ∃ w : Wkp Vol Ω 2 2, Wkp.firstOrder 1 w = u := by
  obtain ⟨hD, _, hD₂⟩ := boundaryPair_hasWeakFDerivOn a b
  let D := fun x => boundaryPairToChartL.comp
    ((innerSL ℝ (W1p.gradient a x)).prod (innerSL ℝ (W1p.gradient b x)))
  have hD₂' : MemLp D 2 ((Vol).restrict (Ω : Set E)) := hD₂
  let d := hD₂'.toLp D
  have hW : HasWeakFDerivOn Vol Ω (Wkp.iteratedGradient 0 u) d :=
    (hD.congr_ae hA).congr_ae_deriv hD₂'.coeFn_toLp.symm
  exact ⟨Wkp.mk 0 u d hW, Wkp.lowerOrder_mk 0 u d hW⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_Wkp_two_of_planar_gradient_components
