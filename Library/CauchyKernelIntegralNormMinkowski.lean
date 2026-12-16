import CauchyKernelIntegralNormColumn
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open MeasureTheory Set Metric ENNReal

namespace PLaplaceGenus

/-- Hölder with exponents `(3/2, 3)` in the form `∫ a b ≤ (∫ a^{3/2} b)^{2/3} (∫ b)^{1/3}`. -/
theorem lintegral_mul_le_three_halves {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {a b : α → ℝ≥0∞} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    ∫⁻ x, a x * b x ∂μ ≤
      (∫⁻ x, a x ^ (3 / 2 : ℝ) * b x ∂μ) ^ (2 / 3 : ℝ) * (∫⁻ x, b x ∂μ) ^ (1 / 3 : ℝ) := by
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have h := lintegral_mul_le_Lp_mul_Lq μ hpq (f := fun x => a x * b x ^ (2 / 3 : ℝ))
    (g := fun x => b x ^ (1 / 3 : ℝ)) (ha.mul (hb.pow_const _)) (hb.pow_const _)
  have e1 : ∀ x, a x * b x = (a x * b x ^ (2 / 3 : ℝ)) * b x ^ (1 / 3 : ℝ) := by
    intro x
    rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e2 : ∀ x, (a x * b x ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = a x ^ (3 / 2 : ℝ) * b x := by
    intro x
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  have e3 : ∀ x, (b x ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = b x := by
    intro x
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [Pi.mul_apply, e2, e3] at h
  calc ∫⁻ x, a x * b x ∂μ = ∫⁻ x, (a x * b x ^ (2 / 3 : ℝ)) * b x ^ (1 / 3 : ℝ) ∂μ :=
        lintegral_congr (fun x => e1 x)
    _ ≤ _ := by
      have e4 : (1 / (3 / 2 : ℝ)) = 2 / 3 := by norm_num
      rw [e4] at h
      exact h

theorem toReal_three_halves : (3 / 2 : ℝ≥0∞).toReal = 3 / 2 := by
  rw [ENNReal.toReal_div]; norm_num

/-- Core estimate: `∫_s (∫ |K z w| |f w| dw)^{3/2} dz ≤ A ‖f‖₁^{3/2}`. -/
theorem lintegral_kernel_le (K : ℂ → ℂ → ℂ) (hK : Measurable (Function.uncurry K))
    {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume)
    {s : Set ℂ} {A : ℝ≥0∞}
    (hA : ∀ w, ∫⁻ z in s, ‖K z w‖ₑ ^ (3 / 2 : ℝ) ≤ A) :
    ∫⁻ z in s, (∫⁻ w, ‖K z w‖ₑ * ‖f w‖ₑ) ^ (3 / 2 : ℝ) ≤
      A * (∫⁻ w, ‖f w‖ₑ) ^ (3 / 2 : ℝ) := by
  set F : ℝ≥0∞ := ∫⁻ w, ‖f w‖ₑ with hF
  have hfm : AEMeasurable (fun w => ‖f w‖ₑ) volume := hf.eNorm
  have hKm : ∀ z, Measurable fun w => ‖K z w‖ₑ := fun z =>
    (hK.comp (measurable_const.prodMk measurable_id)).eNorm
  have hpt : ∀ z, (∫⁻ w, ‖K z w‖ₑ * ‖f w‖ₑ) ^ (3 / 2 : ℝ) ≤
      (∫⁻ w, ‖K z w‖ₑ ^ (3 / 2 : ℝ) * ‖f w‖ₑ) * F ^ (1 / 2 : ℝ) := by
    intro z
    have h := lintegral_mul_le_three_halves volume (hKm z).aemeasurable hfm
    calc (∫⁻ w, ‖K z w‖ₑ * ‖f w‖ₑ) ^ (3 / 2 : ℝ)
        ≤ ((∫⁻ w, ‖K z w‖ₑ ^ (3 / 2 : ℝ) * ‖f w‖ₑ) ^ (2 / 3 : ℝ) * F ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow h (by norm_num)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          norm_num
  have hjoint : AEMeasurable
      (Function.uncurry fun z w => ‖K z w‖ₑ ^ (3 / 2 : ℝ) * ‖f w‖ₑ)
      ((volume.restrict s).prod volume) := by
    refine AEMeasurable.mul ?_ ?_
    · exact (hK.eNorm.pow_const _).aemeasurable
    · exact hfm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  calc ∫⁻ z in s, (∫⁻ w, ‖K z w‖ₑ * ‖f w‖ₑ) ^ (3 / 2 : ℝ)
      ≤ ∫⁻ z in s, (∫⁻ w, ‖K z w‖ₑ ^ (3 / 2 : ℝ) * ‖f w‖ₑ) * F ^ (1 / 2 : ℝ) :=
        lintegral_mono (fun z => hpt z)
    _ = (∫⁻ z in s, ∫⁻ w, ‖K z w‖ₑ ^ (3 / 2 : ℝ) * ‖f w‖ₑ) * F ^ (1 / 2 : ℝ) :=
        lintegral_mul_const'' _ (hjoint.lintegral_prod_right')
    _ = (∫⁻ w, ∫⁻ z in s, ‖K z w‖ₑ ^ (3 / 2 : ℝ) * ‖f w‖ₑ) * F ^ (1 / 2 : ℝ) := by
        rw [lintegral_lintegral_swap hjoint]
    _ ≤ (∫⁻ w, A * ‖f w‖ₑ) * F ^ (1 / 2 : ℝ) := by
        gcongr with w
        have hm : Measurable fun z : ℂ => ‖K z w‖ₑ ^ (3 / 2 : ℝ) :=
          (hK.comp (measurable_id.prodMk measurable_const)).eNorm.pow_const _
        rw [lintegral_mul_const'' _ hm.aemeasurable]
        exact mul_le_mul' (hA w) le_rfl
    _ = A * F ^ (3 / 2 : ℝ) := by
        rw [lintegral_const_mul'' _ hfm, ← hF, mul_assoc]
        congr 1
        calc F * F ^ (1 / 2 : ℝ) = F ^ (1 : ℝ) * F ^ (1 / 2 : ℝ) := by rw [ENNReal.rpow_one]
          _ = F ^ (3 / 2 : ℝ) := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num

/-- Minkowski/Jensen-type `L¹ → L^{3/2}` bound for an integral operator with a kernel whose
`(3/2)`-power columns are uniformly integrable over `s`. -/
theorem eLpNorm_kernel_le (K : ℂ → ℂ → ℂ) (hK : Measurable (Function.uncurry K))
    {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume)
    {s : Set ℂ} {A : ℝ≥0∞}
    (hA : ∀ w, ∫⁻ z in s, ‖K z w‖ₑ ^ (3 / 2 : ℝ) ≤ A) :
    eLpNorm (fun z => ∫ w, K z w * f w) (3 / 2) (volume.restrict s) ≤
      A ^ (2 / 3 : ℝ) * ∫⁻ w, ‖f w‖ₑ := by
  set F : ℝ≥0∞ := ∫⁻ w, ‖f w‖ₑ with hF
  have hmeasL : AEStronglyMeasurable (fun z => ∫ w, K z w * f w) (volume.restrict s) := by
    refine AEStronglyMeasurable.integral_prod_right'
      (f := fun p : ℂ × ℂ => K p.1 p.2 * f p.2) ?_
    exact hK.aestronglyMeasurable.mul
      (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hmain : ∫⁻ z in s, ‖∫ w, K z w * f w‖ₑ ^ (3 / 2 : ℝ) ≤ A * F ^ (3 / 2 : ℝ) := by
    refine le_trans (lintegral_mono (fun z => ?_)) (lintegral_kernel_le K hK hf hA)
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    exact lintegral_congr (fun w => by rw [eNorm_mul])
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (ENNReal.div_ne_top (by simp) (by simp)),
    eLpNorm'_eq_lintegral_eNorm, toReal_three_halves]
  swap
  · exact hmeasL
  calc (∫⁻ z in s, ‖∫ w, K z w * f w‖ₑ ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ))
      ≤ (A * F ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) := ENNReal.rpow_le_rpow hmain (by norm_num)
    _ = A ^ (2 / 3 : ℝ) * F := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num

/-- If `f` is integrable and the columns are uniformly `(3/2)`-integrable, then
`w ↦ K z w * f w` is integrable for almost every `z ∈ s`. -/
theorem ae_integrable_kernel (K : ℂ → ℂ → ℂ) (hK : Measurable (Function.uncurry K))
    {f : ℂ → ℂ} (hf : Integrable f volume)
    {s : Set ℂ} {A : ℝ≥0∞} (hAt : A ≠ ⊤)
    (hA : ∀ w, ∫⁻ z in s, ‖K z w‖ₑ ^ (3 / 2 : ℝ) ≤ A) :
    ∀ᵐ z ∂(volume.restrict s), Integrable (fun w => K z w * f w) volume := by
  have hmain := lintegral_kernel_le K hK hf.aestronglyMeasurable hA
  have hF : (∫⁻ w, ‖f w‖ₑ) ≠ ⊤ := hf.hasFiniteIntegral.ne
  have hfin : ∫⁻ z in s, (∫⁻ w, ‖K z w‖ₑ * ‖f w‖ₑ) ^ (3 / 2 : ℝ) ≠ ⊤ :=
    (lt_of_le_of_lt hmain (ENNReal.mul_lt_top hAt.lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hF))).ne
  have hm : AEMeasurable (fun z => (∫⁻ w, ‖K z w‖ₑ * ‖f w‖ₑ) ^ (3 / 2 : ℝ))
      (volume.restrict s) := by
    refine AEMeasurable.pow_const ?_ _
    refine AEMeasurable.lintegral_prod_right' (f := fun p : ℂ × ℂ => ‖K p.1 p.2‖ₑ * ‖f p.2‖ₑ) ?_
    exact hK.eNorm.aemeasurable.mul
      (hf.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  filter_upwards [ae_lt_top' hm hfin] with z hz
  have hz' : (∫⁻ w, ‖K z w‖ₑ * ‖f w‖ₑ) < ⊤ := by
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h, ENNReal.top_rpow_of_pos (by norm_num)] at hz
    exact lt_irrefl _ hz
  refine ⟨?_, ?_⟩
  · exact ((hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  · refine lt_of_le_of_lt (le_of_eq ?_) hz'
    exact lintegral_congr (fun w => by rw [eNorm_mul])

end PLaplaceGenus

#print axioms PLaplaceGenus.eLpNorm_kernel_le
#print axioms PLaplaceGenus.ae_integrable_kernel
