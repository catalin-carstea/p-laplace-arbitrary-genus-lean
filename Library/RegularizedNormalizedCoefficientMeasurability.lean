import NormalizedRegularizedCordesForcing
import RegularizedFactoredFluxWeakChainTwoBasis

open Filter MeasureTheory TauCeti InnerProductSpace ContinuousLinearMap
open scoped Matrix.Norms.Frobenius ContDiff

set_option maxHeartbeats 3000000

noncomputable section

namespace PLaplaceGenus

private abbrev E := NormalPlane
private abbrev End := E →L[ℝ] E

private theorem aestronglyMeasurable_compEnd {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B : X → End} (hA : AEStronglyMeasurable A μ) (hB : AEStronglyMeasurable B μ) :
    AEStronglyMeasurable (fun x => A x ∘L B x) μ :=
  (ContinuousLinearMap.compL ℝ E E E).aestronglyMeasurable_comp₂ hA hB

private theorem aestronglyMeasurable_end_apply {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : X → End} {a : X → E} (hA : AEStronglyMeasurable A μ) (ha : AEStronglyMeasurable a μ) :
    AEStronglyMeasurable (fun x => A x (a x)) μ :=
  (show Continuous (fun v : End × E => v.1 v.2) from continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hA.prodMk ha)

private theorem aestronglyMeasurable_endAdjoint {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : X → End} (hA : AEStronglyMeasurable A μ) :
    AEStronglyMeasurable (fun x => (A x).adjoint) μ :=
  (adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_aestronglyMeasurable hA

/-- The normalization and its scalar scale are measurable functions of
the coefficient factor and the actual Sobolev gradient. -/
theorem normalizedRegularizedPrincipal_measurable
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : X → End} {a : X → E}
    (hA : AEStronglyMeasurable A μ) (ha : AEStronglyMeasurable a μ)
    {s ε δ : ℝ} (hε : 0 < ε) :
    let w := fun x => (ε + ‖A x (a x)‖ ^ 2) ^ s
    let P := fun x => regularizedFactoredPrincipal s ε (A x) (a x)
    let γ := fun x => planarCordesScale (normalPlaneOperatorMatrixL (P x))
    let ρ := fun x => γ x / (1 + (δ / w x) * γ x) / w x
    AEStronglyMeasurable (fun x => normalizedRegularizedPrincipal s ε δ (A x) (a x)) μ ∧
      AEStronglyMeasurable ρ μ := by
  intro w P γ ρ
  have hAp := aestronglyMeasurable_end_apply hA ha
  have hw : AEStronglyMeasurable w μ := by
    have hSq : ContDiff ℝ ∞ (fun v : E => ε + ‖v‖ ^ 2) :=
      contDiff_const.add (contDiff_norm_sq ℝ)
    have hPow : ContDiff ℝ ∞ (fun v : E => (ε + ‖v‖ ^ 2) ^ s) :=
      hSq.rpow_const_of_ne (fun _ => ne_of_gt (by positivity))
    exact hPow.continuous.comp_aestronglyMeasurable hAp
  have hD : Continuous (fderiv ℝ (regularizedRadialFlux (E := E) s ε)) :=
    (contDiff_regularizedRadialFlux_twoBasis hε).continuous_fderiv (by simp)
  have hR := hD.comp_aestronglyMeasurable hAp
  have hraw := aestronglyMeasurable_compEnd
    (aestronglyMeasurable_compEnd (aestronglyMeasurable_endAdjoint hA) hR) hA
  have hP : AEStronglyMeasurable P μ := ((measurable_inv.comp_aemeasurable hw.aemeasurable).aestronglyMeasurable).smul hraw
  have hTr := ((traceCLM ℝ E).continuous.comp_aestronglyMeasurable hP)
  have hN := (normalPlaneOperatorMatrixL.continuous.norm.comp_aestronglyMeasurable hP)
  have hγ : AEStronglyMeasurable γ μ := by
    have h : AEMeasurable (fun x => (traceCLM ℝ E) (P x) / ‖normalPlaneOperatorMatrixL (P x)‖ ^ 2) μ :=
      hTr.aemeasurable.div (hN.aemeasurable.pow_const (2 : ℕ))
    have h := h.aestronglyMeasurable
    apply h.congr
    filter_upwards [] with x
    exact (congrArg (· / ‖normalPlaneOperatorMatrixL (P x)‖ ^ 2)
      (normalPlaneOperatorMatrix_trace (P x))).symm
  have hδ : AEStronglyMeasurable (fun x => δ / w x) μ := (aemeasurable_const.div hw.aemeasurable).aestronglyMeasurable
  have hγ' : AEStronglyMeasurable (fun x => γ x / (1 + (δ / w x) * γ x)) μ :=
    (hγ.aemeasurable.div (aemeasurable_const.add (hδ.aemeasurable.mul hγ.aemeasurable))).aestronglyMeasurable
  exact ⟨hγ'.smul (hP.add (hδ.smul aestronglyMeasurable_const)), (hγ'.aemeasurable.div hw.aemeasurable).aestronglyMeasurable⟩

/-- The lower-order geometric term in the actual strong equation is a
measurable field on the approximate solution's domain. -/
theorem regularizedFactoredGeometry_measurable {μ : Measure E}
    {a : E → E} (ha : AEStronglyMeasurable a μ) {A : E → End}
    (hA : ContDiff ℝ ∞ A) {s ε : ℝ} (hε : 0 < ε) :
    let B := fun x => (A x).adjoint
    let R := regularizedRadialFlux (E := E) s ε
    let S := fun x => fderiv ℝ R (A x (a x))
    AEStronglyMeasurable (fun x => B x ∘L S x ∘L (ContinuousLinearMap.apply ℝ E (a x)).comp (fderiv ℝ A x) +
      (ContinuousLinearMap.apply ℝ E (R (A x (a x)))).comp (fderiv ℝ B x)) μ := by
  intro B R S
  let J : End →L[ℝ] End :=
    (adjoint (𝕜 := ℝ) (E := E) (F := E)).toContinuousLinearEquiv.toContinuousLinearMap
  have hB : ContDiff ℝ ∞ B := J.contDiff.comp hA
  have hYa := aestronglyMeasurable_end_apply hA.continuous.aestronglyMeasurable ha
  have hR : Continuous R := (contDiff_regularizedRadialFlux_twoBasis hε).continuous
  have hS : AEStronglyMeasurable S μ :=
    (contDiff_regularizedRadialFlux_twoBasis hε).continuous_fderiv (by simp)
      |>.comp_aestronglyMeasurable hYa
  have hEval : Continuous (ContinuousLinearMap.apply ℝ E : E →L[ℝ] End →L[ℝ] E) :=
    ContinuousLinearMap.continuous _
  have hComp {f : E → End →L[ℝ] E} {g : E → E →L[ℝ] End}
      (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
      AEStronglyMeasurable (fun x => f x ∘L g x) μ := by
    have hL : Continuous (fun z : (End →L[ℝ] E) × (E →L[ℝ] End) => z.1 ∘L z.2) :=
      continuous_fst.clm_comp continuous_snd
    exact hL.comp_aestronglyMeasurable (hf.prodMk hg)
  exact (aestronglyMeasurable_compEnd
      (aestronglyMeasurable_compEnd hB.continuous.aestronglyMeasurable hS)
      (hComp (hEval.comp_aestronglyMeasurable ha)
        (hA.continuous_fderiv (by simp)).aestronglyMeasurable)).add
    (hComp (hEval.comp_aestronglyMeasurable (hR.comp_aestronglyMeasurable hYa))
      (hB.continuous_fderiv (by simp)).aestronglyMeasurable)

end PLaplaceGenus

#print axioms PLaplaceGenus.normalizedRegularizedPrincipal_measurable
#print axioms PLaplaceGenus.regularizedFactoredGeometry_measurable
