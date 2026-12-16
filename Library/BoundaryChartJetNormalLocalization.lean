import WeakSobolevCutoffAcrossInteriorFace
import ContDiffCutoffRelativeSupport
import HalfBallTrace
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving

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

set_option maxHeartbeats 3300000 in
/-- Localize one linear component of the actual weak chart jet into the
normal half-space. The localized field has a continuous representative,
and its weak gradient reads the original differential on the plateau. -/
theorem exists_boundaryChartJet_normal_scalar_localization
    {Ω : Opens E} {O W : Opens F} (hO : (O : Set F) = chartToNormalPlane.symm ⁻¹' (Ω : Set E))
    (hOH : O ≤ H) (hWO : W ≤ O)
    {N : E → E} {D : E → E →L[ℝ] E}
    (hD : HasWeakFDerivOn Vol Ω N D) (hN₂ : MemLp N 2 ((Vol).restrict (Ω : Set E)))
    (hD₂ : MemLp D 2 ((Vol).restrict (Ω : Set E)))
    (L : E →L[ℝ] ℝ) {f : F → ℝ} (hf : ContinuousOn f O)
    (hRead : (fun x => L (N (chartToNormalPlane.symm x))) =ᵐ[(NVol).restrict (O : Set F)] f)
    {ψ : F → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hSupp : tsupport ψ ∩ (H : Set F) ⊆ O) (hOne : EqOn ψ 1 W) :
    ∃ w : W1p NVol H 2, ContinuousOn (fun x => ψ x * f x) H ∧
      (W1p.value w : F → ℝ) =ᵐ[(NVol).restrict (H : Set F)] (fun x => ψ x * f x) ∧
      ∀ᵐ x ∂(NVol).restrict (W : Set F),
        ∀ v : F, inner ℝ (W1p.gradient w x) v = L (D (chartToNormalPlane.symm x) (chartToNormalPlane.symm v)) := by
  let j := chartToNormalPlane.symm
  let jL := j.toContinuousLinearMap
  let G := fun x => L.comp ((D (j x)).comp jL)
  have hj := j.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  rw [← hO] at hj
  have hND : HasWeakFDerivOn NVol O (fun x => L (N (j x))) G :=
    (hD.comp_continuousLinearEquiv j.toContinuousLinearEquiv j.measurePreserving
      (fun x hx => by
        change j x ∈ Ω
        exact (show x ∈ j ⁻¹' (Ω : Set E) by rw [← hO]; exact hx))).clm_comp L
  have hF₂ : MemLp (fun x => L (N (j x))) 2 ((NVol).restrict (O : Set F)) :=
    (L.comp_memLp' hN₂).comp_measurePreserving hj
  let T := (ContinuousLinearMap.compL ℝ F E ℝ L).comp ((ContinuousLinearMap.compL ℝ F E E).flip jL)
  have hG₂ : MemLp G 2 ((NVol).restrict (O : Set F)) :=
    (T.comp_memLp' hD₂).comp_measurePreserving hj
  obtain ⟨u, hu, hGu⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hF₂ hG₂ hND
  obtain ⟨w, hw, hGw⟩ := exists_w1p_of_cutoff_relative_support hOH u hψ hψc hSupp
  have hψf : ContinuousOn (fun x => ψ x * f x) H := by
    exact contDiffOn_zero.1 (contDiffOn_smul_of_relative_support (hψ.of_le (by simp))
      (contDiffOn_zero.2 hf) hSupp)
  have hval : (W1p.value w : F → ℝ) =ᵐ[(NVol).restrict (H : Set F)] (fun x => ψ x * f x) := by
    filter_upwards [hw, (ae_imp_of_ae_restrict (hu.trans hRead)).filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (μ := NVol) (H).isOpen.measurableSet] with x hx hu' hxH
    rw [hx]
    by_cases hxO : x ∈ O
    · rw [hu' hxO]
    · have hzero := image_eq_zero_of_notMem_tsupport (fun h => hxO (hSupp ⟨h, hxH⟩))
      rw [hzero, zero_mul, zero_mul]
  refine ⟨w, hψf, hval, ?_⟩
  have hWH : W ≤ H := hWO.trans hOH
  filter_upwards [hGw.filter_mono (ae_mono (Measure.restrict_mono_set NVol hWH)),
    hGu.filter_mono (ae_mono (Measure.restrict_mono_set NVol hWO)),
    ae_restrict_mem (μ := NVol) W.isOpen.measurableSet] with x hx hy hxW
  have he : ψ =ᶠ[𝓝 x] (1 : F → ℝ) := by
    filter_upwards [W.isOpen.mem_nhds hxW] with y hy'
    exact hOne hy'
  have hGradψ : ∇ ψ x = 0 := by rw [gradient, he.fderiv_eq]; simp
  have hψx : ψ x = 1 := hOne hxW
  rw [hx, hGradψ, hψx, smul_zero, add_zero, one_smul, hy]
  intro v
  exact InnerProductSpace.toDual_symm_apply

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_boundaryChartJet_normal_scalar_localization
