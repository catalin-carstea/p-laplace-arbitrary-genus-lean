import WolffGlobalScaledDivergence
import WolffPhysicalDisplacement

noncomputable section

open Filter Function Matrix Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal ContDiff BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Weak chart postprocessing is local on an adapted overlap. This applies
when the charts are two local branches of the same developing coordinates;
the overlap is restricted to points representing the same surface sheet. -/
theorem physicalAfterFlux_ae_eq_on_open_overlap
    {U V Ω : Opens E} (hU : Ω ≤ U) (hV : Ω ≤ V)
    (h p : ℝ) (c d : (Fin 2 × Fin 2) → E → ℝ) (q t : E → ℝ)
    (u : ChartVector U 3) (v : ChartVector V 3)
    (huv : ∀ i, (Wkp.value 3 (u i) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      (Wkp.value 3 (v i) : E → ℝ))
    (hc : ∀ i, c i =ᵐ[(volume : Measure E).restrict Ω] d i)
    (hq : q =ᵐ[(volume : Measure E).restrict Ω] t) :
    physicalAfterFlux h p c q u =ᵐ[(volume : Measure E).restrict Ω]
      physicalAfterFlux h p d t v := by
  have hcom (i : Fin 2) : Wkp.restrictL hU 3 (u i) = Wkp.restrictL hV 3 (v i) := by
    apply Wkp.ext 3
    exact Lp.ext ((Wkp.value_restrictL_ae hU 3 (u i)).trans
      ((huv i).trans (Wkp.value_restrictL_ae hV 3 (v i)).symm))
  have hdir (i j : Fin 2) :
      chartDirectionalRead 2 (chartAxis j) (u i) =ᵐ[(volume : Measure E).restrict Ω]
        chartDirectionalRead 2 (chartAxis j) (v i) := by
    have h₁ := chartDirectionalRead_restrictL_ae hU 2 (chartAxis j) (u i)
    have h₂ := chartDirectionalRead_restrictL_ae hV 2 (chartAxis j) (v i)
    rw [hcom i] at h₁
    exact h₁.symm.trans h₂
  filter_upwards [huv 0, ae_all_iff.mpr hc, hq,
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hdir i))] with x h0 hc' hq' hd
  simp only [physicalAfterFlux, h0, hc', hq', hd]

/-- The relative displacement is the same measurable vector on an
adapted overlap when the correction value and physical coefficients agree. -/
theorem physicalRelativeDisplacement_ae_eq_on_open_overlap
    {U V Ω : Opens E} (hU : Ω ≤ U) (hV : Ω ≤ V)
    (h : ℝ) (c d P Q : (Fin 2 × Fin 2) → E → ℝ)
    (u : ChartH U 4) (v : ChartH V 4)
    (huv : (Wkp.value 4 u : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      (Wkp.value 4 v : E → ℝ))
    (hc : ∀ i, c i =ᵐ[(volume : Measure E).restrict Ω] d i)
    (hP : ∀ i, P i =ᵐ[(volume : Measure E).restrict Ω] Q i) :
    physicalRelativeDisplacement h c P u =ᵐ[(volume : Measure E).restrict Ω]
      physicalRelativeDisplacement h d Q v := by
  have hcom : Wkp.restrictL hU 4 u = Wkp.restrictL hV 4 v := by
    apply Wkp.ext 4
    exact Lp.ext ((Wkp.value_restrictL_ae hU 4 u).trans
      (huv.trans (Wkp.value_restrictL_ae hV 4 v).symm))
  have hdir (j : Fin 2) :
      chartDirectionalRead 3 (chartAxis j) u =ᵐ[(volume : Measure E).restrict Ω]
        chartDirectionalRead 3 (chartAxis j) v := by
    have h₁ := chartDirectionalRead_restrictL_ae hU 3 (chartAxis j) u
    have h₂ := chartDirectionalRead_restrictL_ae hV 3 (chartAxis j) v
    rw [hcom] at h₁
    exact h₁.symm.trans h₂
  filter_upwards [huv, ae_all_iff.mpr hc, ae_all_iff.mpr hP, ae_all_iff.mpr hdir]
    with x h0 hc' hP' hd
  simp only [physicalRelativeDisplacement, h0, hc', hP', hd]

/-- The actual rough weighted radial flux remainder is local on the
adapted overlap. Its graph-valued postprocessor therefore has the same
weak scalar read there. -/
theorem physicalWeightedFluxDifference_ae_eq_on_open_overlap
    {U V Ω : Opens E} (hU : Ω ≤ U) (hV : Ω ≤ V)
    (h p : ℝ) (a b : E → E) (c d P Q G H : (Fin 2 × Fin 2) → E → ℝ)
    (r s : ChartH U 4) (u v : ChartH V 4)
    (hr : (Wkp.value 4 r : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] (Wkp.value 4 u : E → ℝ))
    (hs : (Wkp.value 4 s : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] (Wkp.value 4 v : E → ℝ))
    (ha : a =ᵐ[(volume : Measure E).restrict Ω] b)
    (hc : ∀ i, c i =ᵐ[(volume : Measure E).restrict Ω] d i)
    (hP : ∀ i, P i =ᵐ[(volume : Measure E).restrict Ω] Q i)
    (hG : ∀ i, G i =ᵐ[(volume : Measure E).restrict Ω] H i)
    (j : Fin 2) :
    physicalWeightedFluxDifference h p a c P G r s j =ᵐ[(volume : Measure E).restrict Ω]
      physicalWeightedFluxDifference h p b d Q H u v j := by
  have hR := physicalRelativeDisplacement_ae_eq_on_open_overlap hU hV h c d P Q r u hr hc hP
  have hS := physicalRelativeDisplacement_ae_eq_on_open_overlap hU hV h c d P Q s v hs hc hP
  filter_upwards [hR, hS, ha, ae_all_iff.mpr hG] with x hR' hS' ha' hG'
  simp only [physicalWeightedFluxDifference, hR', hS', ha', hG']

#print axioms physicalAfterFlux_ae_eq_on_open_overlap
#print axioms physicalRelativeDisplacement_ae_eq_on_open_overlap
#print axioms physicalWeightedFluxDifference_ae_eq_on_open_overlap
end PLaplaceGenus.Wolff
