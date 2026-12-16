import WolffGlobalScaledDivergence

noncomputable section
open MeasureTheory Filter Function Set TopologicalSpace TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The physical weak divergence and its lower-order term commute with taking
a flux difference, including the fixed final multiplier. -/
theorem physicalAfterFlux_sub_ae {Ω : Opens E} (h p : ℝ)
    (c : (Fin 2 × Fin 2) → E → ℝ) (q : E → ℝ)
    (u v : ChartVector Ω 3) :
    physicalAfterFlux h p c q (u - v) =ᵐ[(volume : Measure E).restrict Ω]
      fun x => physicalAfterFlux h p c q u x - physicalAfterFlux h p c q v x := by
  have hval : (Wkp.value 3 (u 0 - v 0) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      fun x => Wkp.value 3 (u 0) x - Wkp.value 3 (v 0) x := by
    rw [Wkp.value_sub]
    exact Lp.coeFn_sub _ _
  have hdir (i j : Fin 2) :
      chartDirectionalRead 2 (chartAxis j) (u i - v i) =ᵐ[(volume : Measure E).restrict Ω]
        fun x => chartDirectionalRead 2 (chartAxis j) (u i) x -
          chartDirectionalRead 2 (chartAxis j) (v i) x := by
    have hl := (chartDirectionalL_value_ae 2 (chartAxis j) (u i - v i)).symm
    rw [map_sub, Wkp.value_sub] at hl
    filter_upwards [hl, Lp.coeFn_sub
      (Wkp.value 2 (sobolevDirectionalL 2 (chartAxis j) (u i)))
      (Wkp.value 2 (sobolevDirectionalL 2 (chartAxis j) (v i))),
      chartDirectionalL_value_ae 2 (chartAxis j) (u i),
      chartDirectionalL_value_ae 2 (chartAxis j) (v i)] with x h hsub hu hv
    simp only [Pi.sub_apply] at hsub
    exact h.trans (hsub.trans (by rw [hu, hv]))
  have hd := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hdir i j
  filter_upwards [hval, hd] with x hx hd'
  simp only [physicalAfterFlux, Pi.sub_apply, hx, hd', mul_sub, Finset.sum_sub_distrib]
  ring

#print axioms physicalAfterFlux_sub_ae
end PLaplaceGenus.Wolff
