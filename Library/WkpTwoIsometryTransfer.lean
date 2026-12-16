import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

open Filter Function Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal

noncomputable section

namespace PLaplaceGenus

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {U : Opens E} {V : Opens F}
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 4200000 in
/-- Change the Hilbert coordinates of a second-order planar Sobolev
potential while retaining the exact first-order Sobolev pullback. -/
theorem exists_Wkp_two_of_linearIsometryEquiv
    (i : E ≃ₗᵢ[ℝ] F) (hUV : (U : Set E) = i ⁻¹' (V : Set F))
    (u : Wkp (volume : Measure F) V 2 2) :
    ∃ w : Wkp (volume : Measure E) U 2 2,
      Wkp.firstOrder 1 w = W1p.compAffineIsometryEquivL i.toAffineIsometryEquiv
        hUV (Wkp.firstOrder 1 u) ∧
      (Wkp.iteratedGradient 1 w : E → E →L[ℝ] E) =ᵐ[(volume : Measure E).restrict (U : Set E)]
        fun x => i.symm.toContinuousLinearMap ∘L Wkp.iteratedGradient 1 u (i x) ∘L i.toContinuousLinearMap := by
  let ν := (volume : Measure E).restrict (U : Set E)
  let g := Wkp.firstOrder 1 u
  let v := W1p.compAffineIsometryEquivL i.toAffineIsometryEquiv hUV g
  let a := (W1p.gradient g : F → F)
  let D := Wkp.iteratedGradient 1 u
  let K : (F →L[ℝ] F) →L[ℝ] (E →L[ℝ] E) :=
    ((ContinuousLinearMap.compL ℝ E F E) i.symm.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ E F F).flip i.toContinuousLinearMap)
  have hMPV : MeasurePreserving i ν ((volume : Measure F).restrict (V : Set F)) := by
    change MeasurePreserving i ((volume : Measure E).restrict (U : Set E)) _
    rw [hUV]
    exact i.measurePreserving.restrict_preimage V.isOpen.measurableSet
  have hmaps : MapsTo i (U : Set E) (V : Set F) := fun x hx => show x ∈ i ⁻¹' (V : Set F) from hUV ▸ hx
  have ha : HasWeakFDerivOn volume V a D := by
    simpa only [a, D, g, Wkp.gradient_firstOrder_one] using Wkp.hasWeakFDerivOn_iteratedGradient 0 u
  have h := (ha.comp_measurePreserving (U := U) i.measurePreserving
    i.lipschitzWith.locallyLipschitz.locallyLipschitzOn hmaps).clm_comp i.symm.toContinuousLinearMap
  have hgrad := W1p.gradient_compAffineIsometryEquivL_ae (p := 2) i.toAffineIsometryEquiv hUV g
  have hDfy : ∀ x : E, fderiv ℝ (i : E → F) x = i.toContinuousLinearMap :=
    fun x => i.toContinuousLinearMap.hasFDerivAt.fderiv
  have hDv : HasWeakFDerivOn volume U (W1p.gradient v) (fun x => K (D (i x))) := by
    refine (h.congr_ae hgrad.symm).congr_ae_deriv (Eventually.of_forall fun x => ?_)
    change i.symm.toContinuousLinearMap ∘L D (i x) ∘L fderiv ℝ (i : E → F) x = K (D (i x))
    rw [hDfy]
    rfl
  have hMem : MemLp (fun x => K (D (i x))) 2 ν :=
    K.comp_memLp' ((Lp.memLp D).comp_measurePreserving hMPV)
  have hw : HasWeakFDerivOn volume U (Wkp.iteratedGradient 0 v) (hMem.toLp _) := by
    have hw₀ := Wkp.iteratedGradient_zero (mu := (volume : Measure E)) (Omega := U) (p := 2) v
    exact hw₀.symm ▸ hDv.congr_ae_deriv hMem.coeFn_toLp.symm
  let w := Wkp.mk 0 v (hMem.toLp _) hw
  refine ⟨w, ?_, ?_⟩
  · change Wkp.firstOrder 1 w = v
    exact (Wkp.firstOrder_one w).trans (Wkp.lowerOrder_mk 0 v _ hw)
  · have hi : Wkp.iteratedGradient 1 w = hMem.toLp _ := Wkp.iteratedGradient_mk 0 v _ hw
    exact (EventuallyEq.of_eq (congrArg (fun f : Lp (E →L[ℝ] E) 2 ν => (f : E → E →L[ℝ] E)) hi)).trans
      hMem.coeFn_toLp

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_Wkp_two_of_linearIsometryEquiv
