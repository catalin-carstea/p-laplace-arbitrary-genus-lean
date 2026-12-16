import WolffSobolevDerivNorm

noncomputable section

set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 205000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A fixed directional gradient component has a W¹,² representative.
The graph bound involves only the first and second derivative norms. -/
theorem exists_W1p_gradient_component
    {Ω : Opens E} (u : Wkp (volume : Measure E) Ω 2 2) (v : E) :
    let w := Wkp.lowerOrder 1 u
    ∃ d : W1p (volume : Measure E) Ω 2,
      (W1p.value d : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
        (fun x => ⟪W1p.gradient w x, v⟫_ℝ) ∧
      ‖d‖ ≤ ‖v‖ * (‖W1p.gradient w‖ + ‖Wkp.iteratedGradient 1 u‖) := by
  intro w
  obtain ⟨d, hd, hD, _⟩ := exists_sobolev_lineDeriv_highest_norm v 0 u
  rw [Wkp.value_succ, Wkp.value_one w, Wkp.value_one d] at hd
  have hdu := ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn v)
  have hdread : (W1p.value d : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      (fun x => ⟪W1p.gradient w x, v⟫_ℝ) := by
    simpa only [innerSL_apply_apply] using hd.ae_eq hdu
  have hdVal : W1p.value d = (innerSL ℝ v).compLp (W1p.gradient w) := by
    apply Lp.ext
    refine hdread.trans ?_
    filter_upwards [(innerSL ℝ v).coeFn_compLp (W1p.gradient w)] with x hx
    rw [hx, innerSL_apply_apply, real_inner_comm]
  have hdN : ‖W1p.value d‖ ≤ ‖v‖ * ‖W1p.gradient w‖ := by
    rw [hdVal]
    simpa only [innerSL_apply_norm] using (innerSL ℝ v).norm_compLp_le (W1p.gradient w)
  have hdG : ‖W1p.gradient d‖ ≤ ‖v‖ * ‖Wkp.iteratedGradient 1 u‖ := by
    rw [← Wkp.iteratedGradient_zero d, hD]
    exact ((contractGradientL v 0).norm_compLp_le _).trans
      (mul_le_mul_of_nonneg_right (norm_contractGradientL_le v 0) (norm_nonneg _))
  refine ⟨d, hdread, (W1p.norm_le_norm_value_add_norm_gradient d).trans ?_⟩
  rw [mul_add]
  exact add_le_add hdN hdG

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_W1p_gradient_component
