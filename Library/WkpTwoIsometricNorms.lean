import WkpTwoIsometryTransfer

open Filter MeasureTheory TopologicalSpace Set TauCeti ContinuousLinearMap
open scoped ENNReal

noncomputable section

namespace PLaplaceGenus

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {U : Opens E} {V : Opens F}
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 2300000 in
/-- Second-order representatives transported by a rigid linear coordinate
change have the same top-order operator seminorm. -/
theorem exists_Wkp_two_isometric_graph
    (i : E ≃ₗᵢ[ℝ] F) (hUV : (U : Set E) = i ⁻¹' (V : Set F))
    (u : Wkp (volume : Measure F) V 2 2) :
    ∃ w : Wkp (volume : Measure E) U 2 2,
      Wkp.firstOrder 1 w = W1p.compAffineIsometryEquivL i.toAffineIsometryEquiv
        hUV (Wkp.firstOrder 1 u) ∧ ‖w‖ ≤ ‖u‖ := by
  let ν := (volume : Measure E).restrict (U : Set E)
  let ξ := (volume : Measure F).restrict (V : Set F)
  have hMP : MeasurePreserving i ν ξ := by
    change MeasurePreserving i ((volume : Measure E).restrict (U : Set E)) _
    rw [hUV]
    exact i.measurePreserving.restrict_preimage V.isOpen.measurableSet
  obtain ⟨w, hw, hD⟩ := exists_Wkp_two_of_linearIsometryEquiv i hUV u
  refine ⟨w, hw, ?_⟩
  have hEq : ‖Wkp.iteratedGradient 1 w‖ = ‖Wkp.iteratedGradient 1 u‖ := by
    have hDm : ∀ᵐ x ∂ν, ‖Wkp.iteratedGradient 1 w x‖ = ‖Wkp.iteratedGradient 1 u (i x)‖ := by
      filter_upwards [hD] with x hx
      rw [hx]
      change ‖i.symm.toContinuousLinearMap ∘L Wkp.iteratedGradient 1 u (i x) ∘L i.toContinuousLinearMap‖ = _
      exact (opNorm_linearIsometryEquiv_comp i.symm _).trans
        (opNorm_comp_linearIsometryEquiv (Wkp.iteratedGradient 1 u (i x)) i)
    have hμ := (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 u)).comp_measurePreserving hMP
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae
      (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 w)) hμ hDm,
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 u)) hMP]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0,
    Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0,
    ← Wkp.firstOrder_one, ← Wkp.firstOrder_one, hw, hEq]
  exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _)
    (W1p.norm_compAffineIsometryEquivL_le (p := 2) i.toAffineIsometryEquiv hUV (Wkp.firstOrder 1 u)) 2) _

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_Wkp_two_isometric_graph
