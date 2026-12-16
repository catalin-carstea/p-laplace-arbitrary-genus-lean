import BoundaryChartJetToDistortion
import BoundaryChartJetNormalLocalization

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff InnerProductSpace Gradient Topology

noncomputable section

namespace PLaplaceGenus

private abbrev E := ChartPlane
private abbrev F := NormalPlane
local notation "Vol" => (volume : Measure E)
local notation "NVol" => (volume : Measure F)
local notation "H" => normalHalfSpace (E := ℝ) 0
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 3800000 in
/-- Localized normal/tangent components of the actual chart natural
gradient retain continuous representatives, and satisfy the original
signed distortion on the common plateau. -/
theorem exists_boundaryChartNatural_components
    {Ω : Opens E} {O W : Opens F} (hO : (O : Set F) = chartToNormalPlane.symm ⁻¹' (Ω : Set E))
    (hOH : O ≤ H) (hWO : W ≤ O)
    {N : E → E} {D : E → E →L[ℝ] E} {P : F → F} (hP : ContinuousOn P O)
    (hRead : (fun x => chartToNormalPlane (N (chartToNormalPlane.symm x))) =ᵐ[
      (NVol).restrict (O : Set F)] P)
    (hD : HasWeakFDerivOn Vol Ω N D) (hN₂ : MemLp N 2 ((Vol).restrict (Ω : Set E)))
    (hD₂ : MemLp D 2 ((Vol).restrict (Ω : Set E)))
    {k d : ℝ} (hk : 0 ≤ k) (hk' : k < 1) (hd : 0 ≤ d)
    (hI : ∀ᵐ x ∂(Vol).restrict (Ω : Set E), ‖chartDerivativeBarZ (D x)‖ ≤
      k * ‖chartDerivativeZ (D x)‖ + d * ‖conjugateChartIso (N x)‖)
    {ψ : F → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hSupp : tsupport ψ ∩ (H : Set F) ⊆ O) (hOne : EqOn ψ 1 W) :
    ∃ a b : W1p NVol H 2, ∃ K C : ℝ, 0 < K ∧ 0 ≤ C ∧
      ContinuousOn (fun x => ψ x * (P x).fst) H ∧ ContinuousOn (fun x => ψ x * (P x).snd) H ∧
      (W1p.value a : F → ℝ) =ᵐ[(NVol).restrict (H : Set F)] (fun x => ψ x * (P x).fst) ∧
      (W1p.value b : F → ℝ) =ᵐ[(NVol).restrict (H : Set F)] (fun x => ψ x * (P x).snd) ∧
      ∀ᵐ x ∂(NVol).restrict (W : Set F),
        boundaryNaturalDistortion K C (W1p.value a x) (W1p.value b x)
          (W1p.gradient a x) (W1p.gradient b x) := by
  let i := chartToNormalPlane
  let L₀ := (WithLp.fstL 2 ℝ ℝ ℝ).comp i.toContinuousLinearMap
  let L₁ := (WithLp.sndL 2 ℝ ℝ ℝ).comp i.toContinuousLinearMap
  obtain ⟨a, ha, haEq, haD⟩ := exists_boundaryChartJet_normal_scalar_localization
    hO hOH hWO hD hN₂ hD₂ L₀ ((WithLp.fstL 2 ℝ ℝ ℝ).continuous.comp_continuousOn hP)
    (hRead.mono fun x hx => congrArg WithLp.fst hx) hψ hψc hSupp hOne
  obtain ⟨b, hb, hbEq, hbD⟩ := exists_boundaryChartJet_normal_scalar_localization
    hO hOH hWO hD hN₂ hD₂ L₁ ((WithLp.sndL 2 ℝ ℝ ℝ).continuous.comp_continuousOn hP)
    (hRead.mono fun x hx => congrArg WithLp.snd hx) hψ hψc hSupp hOne
  obtain ⟨K, C, hK, hC, hdist⟩ := exists_boundaryNaturalDistortion_of_chart_beltrami hk hk' hd
  have hmp := i.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  rw [← hO] at hmp
  have hpull := hmp.quasiMeasurePreserving.ae hI
  have hWH := hWO.trans hOH
  refine ⟨a, b, K, C, hK, hC, ha, hb, haEq, hbEq, ?_⟩
  filter_upwards [haD, hbD, hpull.filter_mono (ae_mono (Measure.restrict_mono_set NVol hWO)),
    hRead.filter_mono (ae_mono (Measure.restrict_mono_set NVol hWO)),
    haEq.filter_mono (ae_mono (Measure.restrict_mono_set NVol hWH)),
    hbEq.filter_mono (ae_mono (Measure.restrict_mono_set NVol hWH)),
    ae_restrict_mem (μ := NVol) W.isOpen.measurableSet] with x hx₀ hx₁ hxI hxP hax hbx hxW
  have hAB : boundaryPairToChart (W1p.value a x) (W1p.value b x) = N (i.symm x) := by
    have hψx : ψ x = 1 := hOne hxW
    rw [hax, hbx, hψx, one_mul, one_mul]
    change boundaryPairToChart (P x).fst (P x).snd = _
    rw [← hxP]
    change i.symm (WithLp.toLp 2 ((i (N (i.symm x))).fst, (i (N (i.symm x))).snd)) = _
    exact i.symm_apply_apply _
  refine hdist (D (i.symm x)) _ _ _ _ (boundaryNaturalWirtinger_of_chartDifferential _ _ _ hx₀ hx₁) ?_
  rwa [hAB]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_boundaryChartNatural_components
