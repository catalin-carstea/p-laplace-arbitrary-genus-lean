import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

open Filter MeasureTheory TauCeti TopologicalSpace Set
open scoped ENNReal

noncomputable section

namespace PLaplaceGenus

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {U U₀ : Opens E} {V V₀ : Opens F}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem W1p.compAffineIsometryEquivL_restrictL
    (i : E ≃ᵃⁱ[ℝ] F) (hUV : (U : Set E) = i ⁻¹' (V : Set F))
    (hUV₀ : (U₀ : Set E) = i ⁻¹' (V₀ : Set F))
    (hU : U₀ ≤ U) (hV : V₀ ≤ V)
    (u : W1p (volume : Measure F) V p) :
    W1p.compAffineIsometryEquivL i hUV₀ (W1p.restrictL hV u) =
      W1p.restrictL hU (W1p.compAffineIsometryEquivL i hUV u) := by
  let ν := (volume : Measure E).restrict (U₀ : Set E)
  let ξ := (volume : Measure F).restrict (V₀ : Set F)
  have hMP : MeasurePreserving i ν ξ := by
    change MeasurePreserving i ((volume : Measure E).restrict (U₀ : Set E)) _
    rw [hUV₀]
    exact i.measurePreserving.restrict_preimage V₀.isOpen.measurableSet
  apply W1p.ext_value
  apply Lp.ext
  have h₁ := W1p.value_compAffineIsometryEquivL_ae i hUV₀ (W1p.restrictL hV u)
  have h₂ := hMP.quasiMeasurePreserving.ae_eq_comp (W1p.value_restrictL_ae hV u)
  have h₃ := W1p.value_restrictL_ae hU (W1p.compAffineIsometryEquivL i hUV u)
  have h₄ := ae_restrict_of_ae_restrict_of_subset hU (W1p.value_compAffineIsometryEquivL_ae i hUV u)
  exact (h₁.trans h₂).trans (h₃.trans h₄).symm

theorem W1p.norm_value_compAffineIsometryEquivL
    (i : E ≃ᵃⁱ[ℝ] F) (hUV : (U : Set E) = i ⁻¹' (V : Set F))
    (u : W1p (volume : Measure F) V p) :
    ‖W1p.value (W1p.compAffineIsometryEquivL i hUV u)‖ = ‖W1p.value u‖ := by
  have hMP : MeasurePreserving i ((volume : Measure E).restrict (U : Set E))
      ((volume : Measure F).restrict (V : Set F)) := by
    rw [hUV]
    exact i.measurePreserving.restrict_preimage V.isOpen.measurableSet
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (W1p.value_compAffineIsometryEquivL_ae i hUV u)]
  exact congrArg ENNReal.toReal
    (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (W1p.value u)) hMP)

end PLaplaceGenus

#print axioms PLaplaceGenus.W1p.compAffineIsometryEquivL_restrictL
#print axioms PLaplaceGenus.W1p.norm_value_compAffineIsometryEquivL
