import ExtensionKernel
import Mathlib.MeasureTheory.Integral.MeanInequalities

open Function MeasureTheory Set
open scoped ENNReal
namespace PLaplaceGenus

set_option maxHeartbeats 1200000 in
private theorem lintegral_average_value_le {p : ℝ} (hp : 1 < p)
    {f : ℝ → ℝ} (hf : Measurable f) (t : ℝ) :
    (∫⁻ y : ℝ, (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal |f (y + t * s)|) ^ p) ≤
      ∫⁻ y : ℝ, ENNReal.ofReal |f y| ^ p := by
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal |f (z.1 + t * z.2)|
  have hF : Measurable F :=
    (continuous_abs.measurable.comp (hf.comp (measurable_fst.add
      (measurable_const.mul measurable_snd)))).ennreal_ofReal
  have hν : ν univ = 1 := by simp [ν, Real.volume_Ioo]
  have hav (y : ℝ) : (∫⁻ s, F (y, s) ∂ν) ^ p ≤ ∫⁻ s, F (y, s) ^ p ∂ν := by
    have hy := hF.comp (measurable_const.prodMk measurable_id :
      Measurable (fun s : ℝ => (y, s)))
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν
      (Real.HolderConjugate.conjExponent hp) hy.aemeasurable
        (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
    have hp₀ := zero_lt_one.trans hp
    have h' : (∫⁻ s, F (y, s) ∂ν) ≤ (∫⁻ s, F (y, s) ^ p ∂ν) ^ (1 / p) := by
      simpa [hν, Pi.mul_apply] using h
    calc
      _ ≤ ((∫⁻ s, F (y, s) ^ p ∂ν) ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow h' hp₀.le
      _ = _ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one]
  have hm : Measurable (fun z => F z ^ p) := ENNReal.continuous_rpow_const.measurable.comp hF
  calc
    _ ≤ ∫⁻ y, ∫⁻ s, F (y, s) ^ p ∂ν := lintegral_mono hav
    _ = ∫⁻ s, (∫⁻ y, F (y, s) ^ p) ∂ν := lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ _ : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal |f y| ^ p) ∂ν := by
      apply lintegral_congr
      intro s
      simpa [F] using (lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun y : ℝ => ENNReal.ofReal |f y| ^ p) (t * s))
    _ = _ := by rw [lintegral_const, hν, mul_one]

set_option maxHeartbeats 1200000 in
/-- An Lp estimate for the boundary mollifier under a finite kernel bound. -/
theorem lintegral_boundaryMollify_value_le {p : ℝ} (hp : 1 < p)
    {f : ℝ → ℝ} (hf : Measurable f) (t : ℝ) {M : ℝ≥0∞}
    (hM : M ≠ ∞)
    (hker : ∀ s ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal |boundaryExtensionKernel s| ≤ M) :
    (∫⁻ y : ℝ, ENNReal.ofReal |boundaryMollify f t y| ^ p) ≤
      M ^ p * ∫⁻ y : ℝ, ENNReal.ofReal |f y| ^ p := by
  have hp₀ := (zero_lt_one.trans hp).le
  have hpoint (y : ℝ) : ENNReal.ofReal |boundaryMollify f t y| ≤
      M * (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal |f (y + t * s)|) := by
    calc
      _ ≤ ∫⁻ s in Ioo (0 : ℝ) 1,
          ENNReal.ofReal |boundaryExtensionKernel s * f (y + t * s)| := by
        simpa [boundaryMollify, Real.eNorm_eq_ofReal_abs] using
          (eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (Ioo (0 : ℝ) 1))
            (fun s => boundaryExtensionKernel s * f (y + t * s)))
      _ ≤ ∫⁻ s in Ioo (0 : ℝ) 1, M * ENNReal.ofReal |f (y + t * s)| := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro s hs
        rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hker s hs) (by positivity)
      _ = _ := lintegral_const_mul' _ _ hM
  calc
    _ ≤ ∫⁻ y : ℝ, M ^ p *
        (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal |f (y + t * s)|) ^ p := by
      apply lintegral_mono
      intro y
      dsimp only
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp₀]
      exact ENNReal.rpow_le_rpow (hpoint y) hp₀
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp₀ hM)]
      exact mul_le_mul_of_nonneg_left (lintegral_average_value_le hp hf t) (by positivity)

theorem measurable_boundaryMollify {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (uncurry (boundaryMollify f)) := by
  have h : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      boundaryExtensionKernel z.2 * f (z.1.2 + z.1.1 * z.2)) :=
    (((boundaryExtensionKernel_contDiff (n := 1)).continuous.measurable).comp measurable_snd).mul
      (hf.comp ((measurable_snd.comp measurable_fst).add
        ((measurable_fst.comp measurable_fst).mul measurable_snd)))
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioo (0 : ℝ) 1))).measurable

/-- A height weight with finite powered integral controls the bulk value
of the averaged extension. -/
theorem lintegral_weighted_boundaryMollify_value_le {p : ℝ} (hp : 1 < p)
    : ∃ M : ℝ, ∀ {f η : ℝ → ℝ}, Measurable f → Measurable η →
      (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ,
        ENNReal.ofReal |η t * boundaryMollify f t y| ^ p) ≤
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal |η t| ^ p) *
        (ENNReal.ofReal M ^ p * ∫⁻ y : ℝ, ENNReal.ofReal |f y| ^ p) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (boundaryExtensionKernel_contDiff (n := 1)).continuous.continuousOn
  refine ⟨M, fun {f η} hf hη => ?_⟩
  have hM' (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ENNReal.ofReal |boundaryExtensionKernel s| ≤ ENNReal.ofReal M :=
    ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using hM s (Ioo_subset_Icc_self hs))
  have hmeas : Measurable (fun t => ENNReal.ofReal |η t| ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp (continuous_abs.measurable.comp hη).ennreal_ofReal
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal |η t| ^ p *
        (ENNReal.ofReal M ^ p * ∫⁻ y : ℝ, ENNReal.ofReal |f y| ^ p) := by
      apply lintegral_mono
      intro t
      simp_rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg (η t)),
        ENNReal.mul_rpow_of_nonneg _ _ (zero_lt_one.trans hp).le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg
        (zero_lt_one.trans hp).le ENNReal.ofReal_ne_top)]
      exact mul_le_mul_of_nonneg_left
        (lintegral_boundaryMollify_value_le hp hf t ENNReal.ofReal_ne_top hM') (by positivity)
    _ = _ := lintegral_mul_const _ hmeas

end PLaplaceGenus
