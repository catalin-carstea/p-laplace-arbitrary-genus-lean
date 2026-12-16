import TauCeti.Analysis.Sobolev.Wkp.Basic

open MeasureTheory TauCeti TopologicalSpace Set InnerProductSpace
open scoped ENNReal

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A scalar component of the gradient of a second-order Sobolev
potential carries the corresponding row of its weak Hessian. -/
theorem exists_Wkp_two_gradient_component (u : Wkp μ U p 2) (ℓ : E →L[ℝ] ℝ) :
    ∃ v : W1p μ U p,
      (W1p.value v : E → ℝ) =ᵐ[μ.restrict (U : Set E)]
        (fun x => ℓ (W1p.gradient (Wkp.firstOrder 1 u) x)) ∧
      ∀ᵐ x ∂μ.restrict (U : Set E),
        innerSL ℝ (W1p.gradient v x) = ℓ.comp (Wkp.iteratedGradient 1 u x) := by
  have hH : HasWeakFDerivOn μ U (W1p.gradient (Wkp.firstOrder 1 u)) (Wkp.iteratedGradient 1 u) := by
    simpa only [Wkp.gradient_firstOrder_one] using Wkp.hasWeakFDerivOn_iteratedGradient 0 u
  let compℓ : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.compL ℝ E E ℝ ℓ
  obtain ⟨v, hv, hD⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (ℓ.comp_memLp' (Lp.memLp (W1p.gradient (Wkp.firstOrder 1 u))))
    (compℓ.comp_memLp' (Lp.memLp (Wkp.iteratedGradient 1 u))) (hH.clm_comp ℓ)
  refine ⟨v, hv, ?_⟩
  filter_upwards [hD] with x hx
  ext w
  rw [hx, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
  rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_Wkp_two_gradient_component
