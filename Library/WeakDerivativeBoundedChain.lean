module

public import WeakDerivativeMollificationL1
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue

public section

noncomputable section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ContDiff

namespace PLaplaceGenus

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {Ω : Opens E} {u : E → F} {Du : E → E →L[ℝ] F} {g : F → G}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace G] in
private theorem enorm_comp_sub_le
    (A B : F →L[ℝ] G) (P Q : E →L[ℝ] F) :
    ‖A.comp P - B.comp Q‖ₑ ≤ ‖A‖ₑ * ‖P - Q‖ₑ + ‖(A - B).comp Q‖ₑ := by
  have hid : A.comp P - B.comp Q = A.comp (P - Q) + (A - B).comp Q := by
    ext x
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [hid]
  exact (eNorm_add_le _ _).trans (add_le_add (A.opENorm_comp_le _) le_rfl)

set_option maxHeartbeats 7500000 in
private theorem hasWeakFDerivOn_bounded_chain_locally
    (hu : HasWeakFDerivOn μ Ω u Du) (hg : ContDiff ℝ 1 g) {M : ℝ≥0}
    (hM : ∀ x, ‖fderiv ℝ g x‖₊ ≤ M)
    (V : Opens E) (hV : IsCompact (closure (V : Set E))) (hVΩ : closure (V : Set E) ⊆ Ω) :
    HasWeakFDerivOn μ V (g ∘ u) (fun x => (fderiv ℝ g (u x)).comp (Du x)) := by
  let ν := μ.restrict (V : Set E)
  let Dg := fderiv ℝ g
  let _ := hu.completeSpace
  have hν : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hV.measure_lt_top).ne
  let _ := hν
  have hg' := hg.differentiable one_ne_zero
  have hDgc : Continuous Dg := hg.continuous_fderiv one_ne_zero
  have hLip := lipschitzWith_of_nnNorm_fderiv_le hg' hM
  obtain ⟨un, Dn, hunc, hDnc, hDn, huL, hDuL⟩ :=
    exists_smooth_approx_l1_of_isCompact_closure hu V hV hVΩ
  have hui : Integrable u ν :=
    (hu.locallyIntegrableOn.integrableOn_compact_subset hVΩ hV).mono_set subset_closure
  have hDui : Integrable Du ν :=
    (hu.locallyIntegrableOn_deriv.integrableOn_compact_subset hVΩ hV).mono_set subset_closure
  have hGi : Integrable (g ∘ u) ν := by
    refine ((hui.norm.const_mul (M : ℝ)).add (integrable_const ‖g 0‖)).mono'
      (hg.continuous.comp_aestronglyMeasurable hui.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    have h := hLip.dist_le_mul (u x) 0
    rw [dist_eq_norm, dist_zero_right] at h
    simpa only [Pi.add_apply, Function.comp_apply] using (norm_le_norm_sub_add (g (u x)) (g 0)).trans
      (add_le_add h le_rfl)
  have hDgau : AEStronglyMeasurable (fun x => Dg (u x)) ν :=
    hDgc.comp_aestronglyMeasurable hui.aestronglyMeasurable
  have hWi : Integrable (fun x => (Dg (u x)).comp (Du x)) ν := by
    refine (hDui.norm.const_mul (M : ℝ)).mono'
      ((ContinuousLinearMap.compL ℝ E F G).continuous₂.comp_aestronglyMeasurable₂
        hDgau hDui.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    exact (Dg (u x)).opNorm_comp_le (Du x) |>.trans
      (mul_le_mul_of_nonneg_right (hM (u x)) (norm_nonneg _))
  have hW (n : ℕ) : HasWeakFDerivOn μ V (g ∘ un n)
      (fun x => (Dg (un n x)).comp (Dn n x)) := by
    have hWc : Continuous (fun x => (Dg (un n x)).comp (Dn n x)) :=
      (hDgc.comp (hunc n)).clm_comp (hDnc n)
    refine hasWeakFDerivOn_iff.2 fun w => hasWeakLineDerivOn_of_hasLineDerivAt
      ((hg.continuous.comp (hunc n)).continuousOn.locallyIntegrableOn V.isOpen.measurableSet)
      ((hWc.clm_apply continuous_const).continuousOn.locallyIntegrableOn V.isOpen.measurableSet) ?_
    exact fun x hx => ((hg' (un n x)).hasFDerivAt.comp x (hDn n x hx)).hasLineDerivAt w
  have htM : TendstoInMeasure ν un atTop u := by
    apply tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    have he (n : ℕ) : eLpNorm (un n - u) 1 ν = ∫⁻ x, ‖un n x - u x‖ₑ ∂ν :=
      eLpNorm_one_eq_lintegral_eNorm ((hunc n).aestronglyMeasurable.sub hui.aestronglyMeasurable)
    simp_rw [he]
    exact huL
  obtain ⟨j, hj, hjU⟩ := htM.exists_seq_tendsto_ae
  let C := fun n x => ‖(Dg (un (j n) x) - Dg (u x)).comp (Du x)‖ₑ
  have hC : Tendsto (fun n => ∫⁻ x, C n x ∂ν) atTop (𝓝 0) := by
    have hCd : Tendsto (fun n => ∫⁻ x, C n x ∂ν) atTop (𝓝 (∫⁻ _ : E, (0 : ℝ≥0∞) ∂ν)) := by
      apply tendsto_lintegral_of_dominated_convergence' (fun x => (2 * (M : ℝ≥0∞)) * ‖Du x‖ₑ)
      · intro n
        exact (((ContinuousLinearMap.compL ℝ E F G).continuous₂.comp_aestronglyMeasurable₂
          ((hDgc.comp (hunc (j n))).aestronglyMeasurable.sub hDgau)
          hDui.aestronglyMeasurable).eNorm)
      · intro n
        filter_upwards with x
        have h₁ : ‖Dg (un (j n) x)‖ₑ ≤ (M : ℝ≥0∞) := ENNReal.coe_le_coe.2 (hM _)
        have h₂ : ‖Dg (u x)‖ₑ ≤ (M : ℝ≥0∞) := ENNReal.coe_le_coe.2 (hM _)
        refine ((Dg (un (j n) x) - Dg (u x)).opENorm_comp_le _).trans ?_
        have hs : ‖Dg (un (j n) x) - Dg (u x)‖ₑ ≤ ‖Dg (un (j n) x)‖ₑ + ‖Dg (u x)‖ₑ :=
          eNorm_sub_le
        have h := (hs.trans (add_le_add h₁ h₂)).trans_eq (two_mul _).symm
        gcongr
      · rw [lintegral_const_mul' _ _ (by finiteness)]
        exact ENNReal.mul_ne_top (by finiteness) hDui.hasFiniteIntegral.ne
      · filter_upwards [hjU] with x hx
        have hT : Tendsto (fun n => Dg (un (j n) x)) atTop (𝓝 (Dg (u x))) :=
          (hDgc.continuousAt (x := u x)).tendsto.comp hx
        have ht : Tendsto (fun n => Dg (un (j n) x) - Dg (u x)) atTop (𝓝 0) := by
          simpa only [sub_self] using hT.sub (tendsto_const_nhds (x := Dg (u x)))
        have hc := (((ContinuousLinearMap.compL ℝ E F G).flip (Du x)).continuous.tendsto _).comp ht
        have hz : ‖(0 : E →L[ℝ] G)‖ₑ = (0 : ℝ≥0∞) := by
          rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
        rw [← hz]
        simpa only [C, Function.comp_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.compL_apply, ContinuousLinearMap.zero_comp] using hc.eNorm
    simpa only [lintegral_zero] using hCd
  have hMe : Tendsto (fun n => ∫⁻ x, (M : ℝ≥0∞) * ‖Dn (j n) x - Du x‖ₑ ∂ν) atTop (𝓝 0) := by
    simp_rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    simpa only [mul_zero, Function.comp_apply] using (ENNReal.Tendsto.const_mul (hDuL.comp hj.tendsto_atTop)
      (Or.inr ENNReal.coe_ne_top))
  have hCL := hMe.add hC
  refine hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop) (Ω := V)
    (IntegrableOn.locallyIntegrableOn hGi)
    (fun v => IntegrableOn.locallyIntegrableOn ((ContinuousLinearMap.apply ℝ G v).integrable_comp hWi))
    (fun n => hW (j n)) ?_ ?_
  · have hUp : Tendsto (fun n => ∫⁻ x, (M : ℝ≥0∞) * ‖un (j n) x - u x‖ₑ ∂ν) atTop (𝓝 0) := by
      simp_rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      simpa only [mul_zero, Function.comp_apply] using (ENNReal.Tendsto.const_mul (huL.comp hj.tendsto_atTop)
        (Or.inr ENNReal.coe_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp
      (fun _ => zero_le) fun n => lintegral_mono fun x => ?_
    simpa only [eDist_eq_eNorm_sub, Function.comp_apply] using hLip.edist_le_mul (un (j n) x) (u x)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using hCL) (fun _ => zero_le) fun n => ?_
    have hCm : AEMeasurable (C n) ν :=
      ((ContinuousLinearMap.compL ℝ E F G).continuous₂.comp_aestronglyMeasurable₂
        ((hDgc.comp (hunc (j n))).aestronglyMeasurable.sub hDgau)
        hDui.aestronglyMeasurable).eNorm
    have hEq := lintegral_add_right' (fun x => (M : ℝ≥0∞) * ‖Dn (j n) x - Du x‖ₑ) hCm
    refine le_trans (lintegral_mono fun x => (enorm_comp_sub_le _ _ _ _).trans ?_) hEq.le
    have h : ‖Dg (un (j n) x)‖ₑ ≤ (M : ℝ≥0∞) := ENNReal.coe_le_coe.2 (hM _)
    exact add_le_add (by gcongr) le_rfl

/-- The bounded-differential weak chain rule applies to locally
integrable weak maps without assuming a continuous representative. -/
theorem hasWeakFDerivOn_contDiff_comp_of_bounded_fderiv
    (hu : HasWeakFDerivOn μ Ω u Du) (hg : ContDiff ℝ 1 g) {M : ℝ≥0}
    (hM : ∀ x, ‖fderiv ℝ g x‖₊ ≤ M) :
    HasWeakFDerivOn μ Ω (g ∘ u) (fun x => (fderiv ℝ g (u x)).comp (Du x)) :=
  hasWeakFDerivOn_iff_forall_isCompact_closure.2 fun V hV hVΩ =>
    hasWeakFDerivOn_bounded_chain_locally hu hg hM V hV hVΩ

end PLaplaceGenus

#print axioms PLaplaceGenus.hasWeakFDerivOn_contDiff_comp_of_bounded_fderiv
