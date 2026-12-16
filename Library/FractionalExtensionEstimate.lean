import FractionalBoundary
import HardyAverages
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open MeasureTheory Set
open scoped ENNReal

namespace PLaplaceGenus

/-- The positive-increment integral is the integral of the powered
norm of the difference quotient on the product half-plane. -/
theorem boundaryDifferenceIntegral_eq_lintegral_eNorm (p : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) :
    boundaryDifferenceIntegral p f =
      ∫⁻ z : ℝ × ℝ, ‖(f (z.2 + z.1) - f z.2) / z.1‖ₑ ^ p
        ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  let g : ℝ × ℝ → ℝ := fun z => (f (z.2 + z.1) - f z.2) / z.1
  have hg : Measurable g :=
    ((hf.comp (measurable_snd.add measurable_fst)).sub (hf.comp measurable_snd)).div measurable_fst
  change _ = ∫⁻ z, ‖g z‖ₑ ^ p ∂((volume.restrict (Ioi 0)).prod volume)
  have hm : Measurable (fun z : ℝ × ℝ => ‖g z‖ₑ ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp hg.eNorm
  rw [lintegral_prod _ hm.aemeasurable]
  unfold boundaryDifferenceIntegral
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  apply lintegral_congr
  intro y
  simp [g, Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos (show 0 < t from ht)]

theorem boundaryDifferenceIntegral_lt_top_iff_memLp (p : ℝ≥0∞) (f : ℝ → ℝ)
    (hf : Measurable f) (hp0 : p ≠ 0) (hpTop : p ≠ ∞) :
    boundaryDifferenceIntegral p.toReal f < ∞ ↔
      MemLp (fun z : ℝ × ℝ => (f (z.2 + z.1) - f z.2) / z.1) p
        ((volume.restrict (Ioi 0)).prod volume) := by
  let g : ℝ × ℝ → ℝ := fun z => (f (z.2 + z.1) - f z.2) / z.1
  have hg : Measurable g :=
    ((hf.comp (measurable_snd.add measurable_fst)).sub (hf.comp measurable_snd)).div measurable_fst
  have hi : boundaryDifferenceIntegral p.toReal f =
      ∫⁻ z, ‖g z‖ₑ ^ p.toReal ∂((volume.restrict (Ioi 0)).prod volume) :=
    boundaryDifferenceIntegral_eq_lintegral_eNorm p.toReal hf
  have hs : AEStronglyMeasurable g ((volume.restrict (Ioi 0)).prod volume) :=
    hg.aestronglyMeasurable
  change boundaryDifferenceIntegral p.toReal f < ∞ ↔
    MemLp g p ((volume.restrict (Ioi 0)).prod volume)
  simp [MemLp, hs, hi, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hpTop]


set_option maxHeartbeats 1200000 in
/-- Scaling the increment by a positive factor multiplies the powered
difference integral, with the original height as denominator, by `s^(p-1)`. -/
theorem lintegral_scaled_boundaryDifference (p : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    {s : ℝ} (hs : 0 < s) :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ,
      ENNReal.ofReal (|f (y + s * t) - f y| / t) ^ p) =
      ENNReal.ofReal (s ^ (p - 1)) * boundaryDifferenceIntegral p f := by
  let F : ℝ × ℝ → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (|f (z.2 + z.1) - f z.2| / z.1) ^ p
  let G : ℝ → ℝ≥0∞ := fun t => ∫⁻ y, F (t, y)
  have hd : Measurable (fun z : ℝ × ℝ => f (z.2 + z.1) - f z.2) :=
    (hf.comp (measurable_snd.add measurable_fst)).sub (hf.comp measurable_snd)
  have hF : Measurable F :=
    ENNReal.continuous_rpow_const.measurable.comp
      (((continuous_abs.measurable.comp hd).div measurable_fst).ennreal_ofReal)
  have hG : Measurable G := hF.lintegral_prod_right
  have hF_t (t : ℝ) : Measurable (fun y => F (t, y)) :=
    hF.comp (measurable_const.prodMk measurable_id :
      Measurable (fun y : ℝ => (t, y)))
  have hpoint {t : ℝ} (ht : 0 < t) (y : ℝ) :
      ENNReal.ofReal (|f (y + s * t) - f y| / t) ^ p =
        ENNReal.ofReal s ^ p * F (s * t, y) := by
    have heq : |f (y + s * t) - f y| / t = s * (|f (y + s * t) - f y| / (s * t)) := by
      field_simp [hs.ne', ht.ne']
    change _ = ENNReal.ofReal s ^ p *
      (ENNReal.ofReal (|f (y + s * t) - f y| / (s * t))) ^ p
    rw [heq, ENNReal.ofReal_mul hs.le,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top p]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal s ^ p * G (s * t) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      calc
        _ = ∫⁻ y : ℝ, ENNReal.ofReal s ^ p * F (s * t, y) := lintegral_congr (hpoint ht)
        _ = _ := lintegral_const_mul _ (hF_t (s * t))
    _ = ENNReal.ofReal s ^ p * (ENNReal.ofReal s⁻¹ * boundaryDifferenceIntegral p f) := by
      have hGs : Measurable (fun t => G (s * t)) := hG.comp (measurable_const_mul s)
      calc
        _ = ENNReal.ofReal s ^ p * (∫⁻ t in Ioi (0 : ℝ), G (s * t)) :=
          lintegral_const_mul _ hGs
        _ = _ := congrArg (ENNReal.ofReal s ^ p * ·) (lintegral_dilation_Ioi s hs G hG)
    _ = _ := by
      rw [← mul_assoc, ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_mul
        (Real.rpow_nonneg hs.le _), ← Real.rpow_neg_one, ← Real.rpow_add hs]
      congr 2

set_option maxHeartbeats 1200000 in
/-- Averaging the absolute difference quotient over positive unit-scale
increments is bounded in the bulk by the boundary fractional seminorm. -/
theorem lintegral_average_boundaryDifference_le {p : ℝ} (hp : 1 < p)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ,
      (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (|f (y + s * t) - f y| / t)) ^ p) ≤
      boundaryDifferenceIntegral p f := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : (ℝ × ℝ) × ℝ → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (|f (z.1.2 + z.2 * z.1.1) - f z.1.2| / z.1.1)
  have hF : Measurable F :=
    ((continuous_abs.measurable.comp
      ((hf.comp (measurable_snd.comp measurable_fst |>.add
        (measurable_snd.mul (measurable_fst.comp measurable_fst)))).sub
          (hf.comp (measurable_snd.comp measurable_fst)))).div
      (measurable_fst.comp measurable_fst)).ennreal_ofReal
  have hν : ν univ = 1 := by simp [ν, Real.volume_Ioo]
  have hav (z : ℝ × ℝ) : (∫⁻ s, F (z, s) ∂ν) ^ p ≤ ∫⁻ s, F (z, s) ^ p ∂ν := by
    have hz := hF.comp (measurable_const.prodMk measurable_id :
      Measurable (fun s : ℝ => (z, s)))
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν
      (Real.HolderConjugate.conjExponent hp) hz.aemeasurable
        (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
    have hp₀ := zero_lt_one.trans hp
    have h' : (∫⁻ s, F (z, s) ∂ν) ≤ (∫⁻ s, F (z, s) ^ p ∂ν) ^ (1 / p) := by
      simpa [hν, Pi.mul_apply] using h
    calc
      _ ≤ ((∫⁻ s, F (z, s) ^ p ∂ν) ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow h' hp₀.le
      _ = _ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one]
  have hm : Measurable (fun z => F z ^ p) := ENNReal.continuous_rpow_const.measurable.comp hF
  have houter : Measurable (fun z : ℝ × ℝ => (∫⁻ s, F (z, s) ∂ν) ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp hF.lintegral_prod_right
  calc
    _ = ∫⁻ z, (∫⁻ s, F (z, s) ∂ν) ^ p ∂μ.prod volume :=
      (lintegral_prod _ houter.aemeasurable).symm
    _ ≤ ∫⁻ z, ∫⁻ s, F (z, s) ^ p ∂ν ∂μ.prod volume := lintegral_mono hav
    _ = ∫⁻ s, ∫⁻ z, F (z, s) ^ p ∂μ.prod volume ∂ν :=
      lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ _ : ℝ, boundaryDifferenceIntegral p f ∂ν := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro s hs
      have hm_s : Measurable (fun z : ℝ × ℝ => F (z, s) ^ p) :=
        hm.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_prod _ hm_s.aemeasurable]
      change (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ,
        ENNReal.ofReal (|f (y + s * t) - f y| / t) ^ p) ≤ _
      rw [lintegral_scaled_boundaryDifference p hf hs.1]
      refine mul_le_of_le_one_left' ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one hs.1.le hs.2.le (sub_nonneg.mpr hp.le))
    _ = _ := by rw [lintegral_const, hν, mul_one]

set_option maxHeartbeats 1200000 in
/-- The same estimate applies to a bounded nonnegative kernel on the unit interval. -/
theorem lintegral_weighted_boundaryDifference_le {p : ℝ} (hp : 1 < p)
    {f : ℝ → ℝ} (hf : Measurable f) {w : ℝ → ℝ≥0∞} {M : ℝ≥0∞}
    (hM : M ≠ ∞) (hw : ∀ s ∈ Ioo (0 : ℝ) 1, w s ≤ M) :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ,
      (∫⁻ s in Ioo (0 : ℝ) 1, w s * ENNReal.ofReal (|f (y + s * t) - f y| / t)) ^ p) ≤
      M ^ p * boundaryDifferenceIntegral p f := by
  have hp₀ := (zero_lt_one.trans hp).le
  let D : ℝ → ℝ → ℝ → ℝ≥0∞ :=
    fun t y s => ENNReal.ofReal (|f (y + s * t) - f y| / t)
  have hpoint (t y : ℝ) :
      (∫⁻ s in Ioo (0 : ℝ) 1, w s * D t y s) ^ p ≤
        M ^ p * (∫⁻ s in Ioo (0 : ℝ) 1, D t y s) ^ p := by
    have hle : (∫⁻ s in Ioo (0 : ℝ) 1, w s * D t y s) ≤
        ∫⁻ s in Ioo (0 : ℝ) 1, M * D t y s :=
      setLIntegral_mono' measurableSet_Ioo (fun s hs => mul_le_mul_of_nonneg_right (hw s hs) (by positivity))
    rw [lintegral_const_mul' _ _ hM] at hle
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp₀]
    exact ENNReal.rpow_le_rpow hle hp₀
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ,
        M ^ p * (∫⁻ s in Ioo (0 : ℝ) 1, D t y s) ^ p :=
      lintegral_mono (fun t => lintegral_mono (hpoint t))
    _ ≤ _ := by
      simp only [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp₀ hM)]
      exact mul_le_mul_of_nonneg_left (lintegral_average_boundaryDifference_le hp hf) (by positivity)

end PLaplaceGenus


