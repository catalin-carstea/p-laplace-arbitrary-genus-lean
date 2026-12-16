import HardyAverages
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

open MeasureTheory Set
open scoped ENNReal

namespace PLaplaceGenus

/-- Hardy's averaging estimate on the positive half-line. -/
theorem hardy_average_le {p : ℝ} (hp : 1 < p)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t in Ioi (0 : ℝ), (∫⁻ s in Ioo (0 : ℝ) 1, f (t * s)) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (p / (p - 1)) * (∫⁻ t in Ioi (0 : ℝ), f t ^ p) ^ (1 / p) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let ν : Measure ℝ := volume.restrict (Ioo 0 1)
  have hjoint : AEMeasurable (Function.uncurry (fun t s => f (t * s))) (μ.prod ν) :=
    (hf.comp (measurable_fst.mul measurable_snd)).aemeasurable
  refine (TauCeti.lintegral_Lp_lintegral_le hjoint hp.le).trans_eq ?_
  have hweight : ∀ᵐ s ∂ν,
      (∫⁻ t, f (t * s) ^ p ∂μ) ^ (1 / p) =
        ENNReal.ofReal (s ^ (-(1 / p))) * (∫⁻ t, f t ^ p ∂μ) ^ (1 / p) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo]
      with s hs
    have hs₀ : 0 < s := hs.1
    simp only [μ, mul_comm _ s]
    rw [lintegral_dilation_Ioi s hs₀ (fun t => f t ^ p) (hf.pow_const _),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_pos (inv_pos.2 hs₀),
      ← Real.rpow_neg_eq_inv_rpow]
  have hmeas : AEMeasurable (fun s : ℝ => ENNReal.ofReal (s ^ (-(1 / p)))) ν :=
    ((measurable_id : Measurable (fun s : ℝ => s)).aemeasurable.pow_const _).ennreal_ofReal
  rw [lintegral_congr_ae hweight, lintegral_mul_const'' _ hmeas]
  exact congrArg (fun C : ℝ≥0∞ => C * (∫⁻ t, f t ^ p ∂μ) ^ (1 / p)) (lintegral_hardy_factor hp)

set_option maxHeartbeats 550000 in
/-- The normalized normal difference of a smooth function is controlled
in (L^p) by its derivative on the positive half-line. -/
theorem normalDifference_lintegral_le {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {p : ℝ} (hp : 1 < p) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (|u t - u 0| / t) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (p / (p - 1)) *
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal |deriv u t| ^ p) ^ (1 / p) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  let f := fun t : ℝ => ENNReal.ofReal |deriv u t|
  have hf : Measurable f := hu.continuous_deriv_one.abs.measurable.ennreal_ofReal
  have hmono : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (|u t - u 0| / t) ^ p) ≤
      ∫⁻ t in Ioi (0 : ℝ), (∫⁻ s in Ioo (0 : ℝ) 1, f (t * s)) ^ p := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with t ht
    exact ENNReal.rpow_le_rpow (ofReal_normalDifference_le_average hu ht) hp₀.le
  exact (ENNReal.rpow_le_rpow hmono (one_div_nonneg.mpr hp₀.le)).trans
    (hardy_average_le (f := f) hp hf)

set_option maxHeartbeats 550000 in
/-- Along a horizontal slice, the difference quotient has Lp seminorm at
most that of the tangential derivative, uniformly in the increment. -/
theorem tangentialDifference_lintegral_le {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {p t : ℝ} (hp : 1 ≤ p) (ht : 0 < t) :
    (∫⁻ y : ℝ, ENNReal.ofReal (|u (y + t) - u y| / t) ^ p) ≤
       ∫⁻ y : ℝ, ENNReal.ofReal |deriv u y| ^ p := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  let f := fun y : ℝ => ENNReal.ofReal |deriv u y|
  let ν : Measure ℝ := volume.restrict (Ioo 0 1)
  have hf : Measurable f := hu.continuous_deriv_one.abs.measurable.ennreal_ofReal
  have hpoint (y : ℝ) :
      ENNReal.ofReal (|u (y + t) - u y| / t) ≤ ∫⁻ s, f (y + t * s) ∂ν := by
    have hy : ContDiff ℝ 1 (fun q : ℝ => u (y + q)) := hu.comp (contDiff_const.add contDiff_id)
    simpa only [zero_add, add_zero, f, ν, deriv_comp_const_add] using
      ofReal_normalDifference_le_average hy ht
  have hjoint : AEMeasurable (Function.uncurry (fun (y s : ℝ) => f (y + t * s)))
      ((volume : Measure ℝ).prod ν) :=
    (hf.comp (measurable_fst.add (measurable_const.mul measurable_snd))).aemeasurable
  have hM := TauCeti.lintegral_Lp_lintegral_le hjoint hp
  have hInv (s : ℝ) : (∫⁻ y : ℝ, f (y + t * s) ^ p) = ∫⁻ y : ℝ, f y ^ p :=
    lintegral_add_right_eq_self (fun y => f y ^ p) (t * s)
  have hν : ν Set.univ = 1 := by
    simp [ν, Real.volume_Ioo]
  have h := (ENNReal.rpow_le_rpow
    (lintegral_mono fun y => ENNReal.rpow_le_rpow (hpoint y) hp₀.le)
      (one_div_nonneg.mpr hp₀.le)).trans hM
  simp only [hInv, lintegral_const, hν, mul_one] at h
  exact (ENNReal.rpow_le_rpow_iff (one_div_pos.mpr hp₀)).1 h

end PLaplaceGenus

#print axioms PLaplaceGenus.hardy_average_le
#print axioms PLaplaceGenus.normalDifference_lintegral_le

#print axioms PLaplaceGenus.tangentialDifference_lintegral_le
